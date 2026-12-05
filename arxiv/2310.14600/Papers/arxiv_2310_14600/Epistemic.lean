module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martha N. Kamkuemah, J. W. Sanders, "NFT
   formalised", arXiv:2310.14600 (v1), https://arxiv.org/abs/2310.14600v1. Original paper
   copyright (c) 2023 Martha N. Kamkuemah, J. W. Sanders, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.Modal.Defs
public import PaperLib.Logic.NeighborhoodModal.Semantics
public import Mathlib.Data.Fintype.Basic
public import Papers.arxiv_2310_14600.Ownership

/-!
# Epistemic Logic, Public Certifiability, Token Injections, and Trust Extension

This module formalizes Section 3, the epistemic group-ownership parallel
composition remark (`\label{sec.owns}`, lines 283–297), and Lemma 1 of
Section 4 of Martha N. Kamkuemah and J. W. Sanders, *"NFT formalised"*
(`arXiv:2310.14600v1`), on multi-agent relational Kripke frames `R : Agent → SetRel W W`
(`PaperLib.Logic.Modal.Defs`) and `MultiModal.Formula`
(`PaperLib.Logic.NeighborhoodModal.Semantics`):

- The knowledge operator $K_x \phi$ (`knows R x φ`), bridged to `MultiModal.Formula.kripkeTruthSet`
  and `MultiModal.Formula.KripkeSatisfies`, and the variable-value knowledge operator
  $K_x v := \exists w \in \mathbb{V},\, K_x (v = w)$ (`knowsVal R x v`), together with veridicality
  (`[(R x).IsRefl]`), positive introspection (`[(R x).IsTrans]`), and Axiom K (`knows_imp_mp`).
- First-order certification (`certified R A φ`) and Definition 2 (`\label{def.pc}`, Public
  certifiability, `publiclyCertified R A φ` and `publiclyCertifiedVal R A v`), together with
  veridicality consequences (`mem_knows_of_mem_publiclyCertified`, `mem_of_mem_publiclyCertified`,
  nonemptiness sharpness `exists_publiclyCertified_empty_not_mem`, and
  `mem_publiclyCertified_eq_of_mem_publiclyCertifiedVal`).
- The website-email-to-friends counterexample (Section 3, lines 416–421) on a 3-agent S5 Kripke
  frame (`exists_certified_not_publiclyCertified`): all friends know $\phi$, yet no friend knows
  that any other friend knows $\phi$.
- Injective token encodings $\tau$ into bitstrings `Bitstring := List Bool` and invariance of
  variable-value knowledge (`knowsVal_comp_of_injective`, `mem_knowsVal_token_iff`,
  `publiclyCertifiedVal_comp_of_injective`).
- Closure of $PC$ under agent subsets (`publiclyCertified_anti`), failure of closure under union
  (`exists_publiclyCertified_not_union`), honest communication (`HonestComm`, `HonestBroadcast`),
  Lemma 1 (`\label{lem.trust}`, `publiclyCertified_union_singleton_of_honestComm`,
  `publiclyCertified_union_singleton_of_comm`), and iterated network-to-population extension.
- Group-ownership accessibility `groupRel R S` (`S : GroupAgent Agent`), proving reflexivity from
  nonemptiness of $S$ and equivalence of `publiclyCertifiedVal` across `GroupAgent` and `Agent`.

## Main declarations

- `Papers.arxiv_2310_14600.knows`, `Papers.arxiv_2310_14600.knowsVal`: epistemic operators
  $K_x \phi$ and $K_x v$ on multi-agent Kripke frames `R : Agent → SetRel W W`, bridged to
  `MultiModal.Formula`.
- `Papers.arxiv_2310_14600.certified`, `Papers.arxiv_2310_14600.publiclyCertified`,
  `Papers.arxiv_2310_14600.publiclyCertifiedVal`: certification and public certifiability
  $PC(A, \phi)$ and $PC(A, v)$ (Definition 2).
- `Papers.arxiv_2310_14600.exists_certified_not_publiclyCertified`,
  `Papers.arxiv_2310_14600.publiclyCertified_anti`,
  `Papers.arxiv_2310_14600.exists_publiclyCertified_not_union`: separation of certification from
  public certifiability, subset closure, and failure of union closure.
- `Papers.arxiv_2310_14600.Bitstring`, `Papers.arxiv_2310_14600.knowsVal_comp_of_injective`,
  `Papers.arxiv_2310_14600.mem_knowsVal_token_iff`,
  `Papers.arxiv_2310_14600.publiclyCertifiedVal_comp_of_injective`: token function invariance
  $K_x \tau(v) \iff K_x v$.
- `Papers.arxiv_2310_14600.HonestComm`, `Papers.arxiv_2310_14600.HonestBroadcast`,
  `Papers.arxiv_2310_14600.publiclyCertified_union_singleton_of_comm`,
  `Papers.arxiv_2310_14600.publiclyCertified_union_singleton_of_honestComm`,
  `Papers.arxiv_2310_14600.publiclyCertified_univ_of_net_comm`,
  `Papers.arxiv_2310_14600.publiclyCertifiedVal_univ_of_net_comm`: Lemma 1
  and iterated extensions.
- `Papers.arxiv_2310_14600.groupRel`,
  `Papers.arxiv_2310_14600.publiclyCertifiedVal_groupRel_univ_iff`:
  epistemic parallel composition for `GroupAgent Agent`.

## Source correspondence

- `NFT3.tex` (`\label{sec.owns}`, lines 283–297):
  `groupRel`, `isRefl_groupRel`, `mem_knows_groupRel_iff`, `publiclyCertifiedVal_groupRel_univ_iff`.
- `NFT3.tex` (`\label{sec.nft}`, lines 416–431):
  `knows`, `knowsVal`, `knows_eq_kripkeTruthSet_box`, `mem_of_mem_knows`, `knows_subset_self`,
  `certified`, `exists_certified_not_publiclyCertified`.
- `NFT3.tex` (Definition 2 `\label{def.pc}`, lines 433–445):
  `publiclyCertified`, `publiclyCertifiedVal`, `mem_knows_of_mem_publiclyCertified`,
  `mem_of_mem_publiclyCertified`, `exists_publiclyCertified_empty_not_mem`,
  `mem_knowsVal_of_mem_publiclyCertifiedVal`,
  `mem_publiclyCertified_eq_of_mem_publiclyCertifiedVal`.
- `NFT3.tex` (`\label{sec.nft}`, lines 446–459, 480–482):
  `Bitstring`, `knowsVal_comp_of_injective`, `mem_knowsVal_token_iff`,
  `publiclyCertifiedVal_comp_of_injective`.
- `NFT3.tex` (`\label{sec.impl}`, lines 536–538, and Lemma 1
  `\label{lem.trust}`, lines 542–570, 759–766):
  `publiclyCertified_anti`, `exists_publiclyCertified_not_union`, `HonestComm`, `HonestBroadcast`,
  `publiclyCertified_union_singleton_of_comm`, `publiclyCertified_union_singleton_of_honestComm`,
  `publiclyCertified_insert_of_comm`, `publiclyCertifiedVal_union_singleton_of_comm`,
  `publiclyCertified_union_finset_of_comm`, `publiclyCertified_univ_of_net_comm`,
  `publiclyCertifiedVal_univ_of_net_comm`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_14600

universe u w v u'

variable {Agent : Type u} {W : Type w} {V : Type v} {U : Type u'}

/-! ### Multi-Agent Epistemic Operators $K_x \phi$ and $K_x v$ -/

/-- The epistemic knowledge operator $K_x \phi$ on a multi-agent Kripke frame
`R : Agent → SetRel W W`: world $w \in W$ belongs to `knows R x φ` if every epistemic
alternative $w' \in (R x).\mathrm{succ}(w)$ satisfies $w' \in \phi$ (Section 3, lines 423–425). -/
def knows (R : Agent → SetRel W W) (x : Agent) (φ : Set W) : Set W :=
  {w : W | (R x).succ w ⊆ φ}

/-- Definitional expansion of `knows`. -/
theorem knows_def (R : Agent → SetRel W W) (x : Agent) (φ : Set W) :
    knows R x φ = {w : W | (R x).succ w ⊆ φ} := by
  unfold knows
  rfl

/-- World $w$ satisfies $K_x \phi$ if and only if every $R_x$-accessible world $w'$ satisfies
$w' \in \phi$. -/
@[simp]
theorem mem_knows_iff {R : Agent → SetRel W W} {x : Agent} {φ : Set W} {w : W} :
    w ∈ knows R x φ ↔ ∀ w' : W, (w, w') ∈ R x → w' ∈ φ := Iff.rfl

/-- `knows R x φ` coincides with the relational core `(R x).core φ`. -/
theorem knows_eq_core (R : Agent → SetRel W W) (x : Agent) (φ : Set W) :
    knows R x φ = (R x).core φ := by
  unfold knows
  rfl

/-- Bridge connecting `knows` to `MultiModal.Formula.kripkeTruthSet` from
`PaperLib.Logic.NeighborhoodModal.Semantics`. -/
theorem knows_eq_kripkeTruthSet_box {P : Type*} (R : Agent → SetRel W W) (V : P → Set W)
    (x : Agent) (p : P) :
    (MultiModal.Formula.box x (MultiModal.Formula.var p)).kripkeTruthSet R V =
      knows R x (V p) := by
  unfold knows
  rfl

/-- Bridge connecting pointwise membership in `knows` to `MultiModal.Formula.KripkeSatisfies`. -/
theorem mem_knows_iff_kripkeSatisfies {P : Type*} (R : Agent → SetRel W W) (V : P → Set W)
    (x : Agent) (p : P) (w : W) :
    w ∈ knows R x (V p) ↔
      (MultiModal.Formula.box x (MultiModal.Formula.var p)).KripkeSatisfies R V w := Iff.rfl

/-- Monotonicity of knowledge: if $\phi \subseteq \psi$, then $K_x \phi \subseteq K_x \psi$. -/
theorem knows_mono {R : Agent → SetRel W W} {x : Agent} {φ ψ : Set W} (h : φ ⊆ ψ) :
    knows R x φ ⊆ knows R x ψ :=
  fun _ hw _ hww' ↦ h (hw hww')

/-- Distribution axiom (K) for knowledge: if $w \in K_x (\phi \to \psi)$ and $w \in K_x \phi$,
then $w \in K_x \psi$. -/
theorem knows_imp_mp {R : Agent → SetRel W W} {x : Agent} {φ ψ : Set W} {w : W}
    (hImp : w ∈ knows R x {w' : W | w' ∈ φ → w' ∈ ψ}) (hφ : w ∈ knows R x φ) :
    w ∈ knows R x ψ :=
  fun _ hww' ↦ hImp hww' (hφ hww')

/-- Every agent knows the tautological truth set `Set.univ`. -/
@[simp]
theorem knows_univ (R : Agent → SetRel W W) (x : Agent) :
    knows R x Set.univ = Set.univ := by
  ext w
  simp

/-- Knowledge distributes over binary intersection:
$K_x (\phi \cap \psi) = K_x \phi \cap K_x \psi$. -/
@[simp]
theorem knows_inter (R : Agent → SetRel W W) (x : Agent) (φ ψ : Set W) :
    knows R x (φ ∩ ψ) = knows R x φ ∩ knows R x ψ := by
  ext w
  simp [forall_and]

/-- Truth axiom (veridicality of knowledge, Section 3, lines 429–430: "In epistemic logic only
truths can be known: if $\vdash K_x \phi$ then $\vdash \phi$"): when $R_x$ is reflexive,
$w \in K_x \phi$ implies $w \in \phi$. -/
theorem mem_of_mem_knows {R : Agent → SetRel W W} {x : Agent} [(R x).IsRefl]
    {φ : Set W} {w : W} (h : w ∈ knows R x φ) : w ∈ φ :=
  h ((R x).refl w)

/-- Subset formulation of the truth axiom: $K_x \phi \subseteq \phi$ when $R_x$ is reflexive. -/
theorem knows_subset_self {R : Agent → SetRel W W} {x : Agent} [(R x).IsRefl] (φ : Set W) :
    knows R x φ ⊆ φ :=
  fun _ hw ↦ mem_of_mem_knows hw

/-- Positive introspection (Axiom 4): when $R_x$ is transitive,
$K_x \phi \subseteq K_x K_x \phi$. -/
theorem knows_subset_knows_knows {R : Agent → SetRel W W} {x : Agent} [(R x).IsTrans]
    (φ : Set W) :
    knows R x φ ⊆ knows R x (knows R x φ) :=
  fun _ hw _ hww' _ hw'w'' ↦ hw ((R x).trans hww' hw'w'')

/-- Pointwise positive introspection: when $R_x$ is transitive, $w \in K_x \phi$ implies
$w \in K_x K_x \phi$. -/
theorem mem_knows_knows_of_mem_knows {R : Agent → SetRel W W} {x : Agent} [(R x).IsTrans]
    {φ : Set W} {w : W} (h : w ∈ knows R x φ) :
    w ∈ knows R x (knows R x φ) :=
  knows_subset_knows_knows φ h

/-- Variable-value knowledge operator $K_x v$ for a state variable $v : W \to \mathbb{V}$
(Section 3, lines 425–427): $K_x v$ is shorthand for $\exists val \in \mathbb{V},\, K_x (v = val)$.
-/
def knowsVal (R : Agent → SetRel W W) (x : Agent) (v : W → V) : Set W :=
  {w : W | ∃ val : V, w ∈ knows R x {w' : W | v w' = val}}

/-- Definitional expansion of `knowsVal`. -/
theorem knowsVal_def (R : Agent → SetRel W W) (x : Agent) (v : W → V) :
    knowsVal R x v = {w : W | ∃ val : V, w ∈ knows R x {w' : W | v w' = val}} := by
  unfold knowsVal
  rfl

/-- Unfolding characterization of `knowsVal`. -/
@[simp]
theorem mem_knowsVal_iff {R : Agent → SetRel W W} {x : Agent} {v : W → V} {w : W} :
    w ∈ knowsVal R x v ↔ ∃ val : V, ∀ w' : W, (w, w') ∈ R x → v w' = val := Iff.rfl

/-- Rigid (world-independent) constants are known everywhere (`knowsVal R x (fun _ ↦ c) = univ`).
-/
@[simp]
theorem knowsVal_const (R : Agent → SetRel W W) (x : Agent) (c : V) :
    knowsVal R x (fun _ ↦ c) = Set.univ := by
  ext w
  simp only [mem_knowsVal_iff, Set.mem_univ, iff_true]
  exact ⟨c, fun _ _ ↦ rfl⟩

/-- Under reflexive accessibility `[(R x).IsRefl]`, agent $x$ knows the value of $v$ at world $w$
if and only if $v$ takes the actual value $v(w)$ on all $R_x$-accessible worlds $w'$. -/
theorem mem_knowsVal_iff_eq_on_succ {R : Agent → SetRel W W} {x : Agent} [(R x).IsRefl]
    {v : W → V} {w : W} :
    w ∈ knowsVal R x v ↔ ∀ w' : W, (w, w') ∈ R x → v w' = v w := by
  refine ⟨fun ⟨val, hval⟩ w' hww' ↦ (hval hww').trans (hval ((R x).refl w)).symm,
    fun h ↦ ⟨v w, h⟩⟩

/-- Under reflexive accessibility `[(R x).IsRefl]`, if $w \in K_x v$, then $x$ knows the true
equation $v = v(w)$ at world $w$. -/
theorem mem_knows_eq_of_mem_knowsVal {R : Agent → SetRel W W} {x : Agent} [(R x).IsRefl]
    {v : W → V} {w : W} (h : w ∈ knowsVal R x v) :
    w ∈ knows R x {w' : W | v w' = v w} :=
  mem_knowsVal_iff_eq_on_succ.mp h

/-- Positive introspection for variable-value knowledge: when $R_x$ is transitive,
$w \in K_x v$ implies $w \in K_x (K_x v)$. -/
theorem mem_knows_knowsVal_of_mem_knowsVal {R : Agent → SetRel W W} {x : Agent} [(R x).IsTrans]
    {v : W → V} {w : W} (h : w ∈ knowsVal R x v) :
    w ∈ knows R x (knowsVal R x v) := by
  rcases h with ⟨val, hval⟩
  intro w' hww'
  exact ⟨val, fun _ hw'w'' ↦ hval ((R x).trans hww' hw'w'')⟩

/-! ### Definition 2: Certification vs. Public Certifiability -/

/-- First-order certification of a fact $\phi$ amongst a set $A$ of agents: all agents in $A$ know
$\phi$, $\forall y \in A,\, K_y \phi$ (Section 3, lines 400–402, 444). -/
def certified (R : Agent → SetRel W W) (A : Set Agent) (φ : Set W) : Set W :=
  {w : W | ∀ y ∈ A, w ∈ knows R y φ}

/-- Definitional expansion of `certified`. -/
theorem certified_def (R : Agent → SetRel W W) (A : Set Agent) (φ : Set W) :
    certified R A φ = {w : W | ∀ y ∈ A, w ∈ knows R y φ} := by
  unfold certified
  rfl

/-- Unfolding characterization of `certified`. -/
@[simp]
theorem mem_certified_iff {R : Agent → SetRel W W} {A : Set Agent} {φ : Set W} {w : W} :
    w ∈ certified R A φ ↔ ∀ y ∈ A, w ∈ knows R y φ := Iff.rfl

/-- Definition 2 (`\label{def.pc}`, Public certifiability, Section 3, lines 433–441):
fact $\phi$ is publicly certified amongst a set $A$ of agents,
$PC(A, \phi) := \forall x, y \in A,\, K_x K_y \phi$. -/
def publiclyCertified (R : Agent → SetRel W W) (A : Set Agent) (φ : Set W) : Set W :=
  {w : W | ∀ x ∈ A, ∀ y ∈ A, w ∈ knows R x (knows R y φ)}

/-- Definitional expansion of `publiclyCertified`. -/
theorem publiclyCertified_def (R : Agent → SetRel W W) (A : Set Agent) (φ : Set W) :
    publiclyCertified R A φ = {w : W | ∀ x ∈ A, ∀ y ∈ A, w ∈ knows R x (knows R y φ)} := by
  unfold publiclyCertified
  rfl

/-- Unfolding characterization of `publiclyCertified`. -/
@[simp]
theorem mem_publiclyCertified_iff {R : Agent → SetRel W W} {A : Set Agent} {φ : Set W} {w : W} :
    w ∈ publiclyCertified R A φ ↔ ∀ x ∈ A, ∀ y ∈ A, w ∈ knows R x (knows R y φ) := Iff.rfl

/-- Bridge connecting `publiclyCertified` to `MultiModal.Formula.KripkeSatisfies` with nested modal
boxes $\Box_x \Box_y p$. -/
theorem mem_publiclyCertified_iff_kripkeSatisfies {P : Type*} (R : Agent → SetRel W W)
    (V : P → Set W) (A : Set Agent) (p : P) (w : W) :
    w ∈ publiclyCertified R A (V p) ↔
      ∀ x ∈ A, ∀ y ∈ A,
        (MultiModal.Formula.box x
          (MultiModal.Formula.box y (MultiModal.Formula.var p))).KripkeSatisfies R V w := by
  simp only [mem_publiclyCertified_iff, MultiModal.Formula.kripkeSatisfies_box,
    MultiModal.Formula.kripkeSatisfies_var, mem_knows_iff]

/-- Public certifiability $PC(A, v)$ of the value of a variable $v : W \to V$ amongst a set $A$ of
agents: $\forall x, y \in A,\, K_x K_y v$ (Section 3, Definition 3, and Section 4, lines 757–766).
-/
def publiclyCertifiedVal (R : Agent → SetRel W W) (A : Set Agent) (v : W → V) : Set W :=
  {w : W | ∀ x ∈ A, ∀ y ∈ A, w ∈ knows R x (knowsVal R y v)}

/-- Definitional expansion of `publiclyCertifiedVal`. -/
theorem publiclyCertifiedVal_def (R : Agent → SetRel W W) (A : Set Agent) (v : W → V) :
    publiclyCertifiedVal R A v =
      {w : W | ∀ x ∈ A, ∀ y ∈ A, w ∈ knows R x (knowsVal R y v)} := by
  unfold publiclyCertifiedVal
  rfl

/-- Unfolding characterization of `publiclyCertifiedVal`. -/
@[simp]
theorem mem_publiclyCertifiedVal_iff {R : Agent → SetRel W W} {A : Set Agent} {v : W → V}
    {w : W} :
    w ∈ publiclyCertifiedVal R A v ↔ ∀ x ∈ A, ∀ y ∈ A, w ∈ knows R x (knowsVal R y v) :=
  Iff.rfl

/-- Monotonicity of `publiclyCertified` in the proposition $\phi$: if $\phi \subseteq \psi$, then
$PC(A, \phi) \subseteq PC(A, \psi)$. -/
theorem publiclyCertified_mono {R : Agent → SetRel W W} {A : Set Agent} {φ ψ : Set W}
    (h : φ ⊆ ψ) :
    publiclyCertified R A φ ⊆ publiclyCertified R A ψ :=
  fun _ hw x hx y hy ↦ knows_mono (knows_mono h) (hw x hx y hy)

/-- Section 3 (lines 443–444): by the truth law of epistemic logic, $PC(A, \phi)$ implies
$\forall y \in A,\, K_y \phi$. -/
theorem mem_knows_of_mem_publiclyCertified {R : Agent → SetRel W W} [∀ x, (R x).IsRefl]
    {A : Set Agent} {φ : Set W} {w : W} (hPC : w ∈ publiclyCertified R A φ)
    {y : Agent} (hy : y ∈ A) :
    w ∈ knows R y φ :=
  mem_of_mem_knows (hPC y hy y hy)

/-- Section 3 (lines 443–444): under reflexive accessibility, public certifiability implies
first-order certification ($PC(A, \phi) \subseteq \mathrm{certified}(A, \phi)$). -/
theorem publiclyCertified_subset_certified {R : Agent → SetRel W W} [∀ x, (R x).IsRefl]
    (A : Set Agent) (φ : Set W) :
    publiclyCertified R A φ ⊆ certified R A φ :=
  fun _ hPC _ hy ↦ mem_knows_of_mem_publiclyCertified hPC hy

/-- Section 3 (lines 443–445): by the truth law of epistemic logic, if $PC(A, \phi)$ holds at $w$
for a nonempty set of agents $A$, then $\phi$ holds at $w$. -/
theorem mem_of_mem_publiclyCertified {R : Agent → SetRel W W} [∀ x, (R x).IsRefl]
    {A : Set Agent} {φ : Set W} {w : W} (hPC : w ∈ publiclyCertified R A φ)
    (hA : A.Nonempty) :
    w ∈ φ := by
  obtain ⟨y, hy⟩ := hA
  exact mem_of_mem_knows (mem_knows_of_mem_publiclyCertified hPC hy)

/-- Sharpness of `A.Nonempty` in `mem_of_mem_publiclyCertified`: when $A = \emptyset$,
$PC(\emptyset, \phi)$ holds vacuously even at worlds where $\phi$ is false. -/
theorem exists_publiclyCertified_empty_not_mem :
    ∃ (R : Unit → SetRel Bool Bool) (_ : ∀ a, (R a).IsRefl)
      (φ : Set Bool) (w : Bool),
      w ∈ publiclyCertified R ∅ φ ∧ w ∉ φ := by
  refine ⟨fun _ ↦ {p | p.1 = p.2}, fun _ ↦ ⟨fun _ ↦ rfl⟩, {true}, false, ?_, Bool.false_ne_true⟩
  intro x hx
  exact False.elim (Set.notMem_empty x hx)

/-- Under reflexive accessibility, $PC(A, v)$ implies that every agent $y \in A$ knows the value of
$v$ ($K_y v$, Section 3, lines 483–485). -/
theorem mem_knowsVal_of_mem_publiclyCertifiedVal {R : Agent → SetRel W W} [∀ x, (R x).IsRefl]
    {A : Set Agent} {v : W → V} {w : W} (hPC : w ∈ publiclyCertifiedVal R A v)
    {y : Agent} (hy : y ∈ A) :
    w ∈ knowsVal R y v :=
  mem_of_mem_knows (hPC y hy y hy)

/-- Under reflexive accessibility, if variable $v$ is publicly certified amongst $A$ at world $w$,
then the true equation `{w' | v w' = v w}` is publicly certified amongst $A$ at world $w$. -/
theorem mem_publiclyCertified_eq_of_mem_publiclyCertifiedVal
    {R : Agent → SetRel W W} [∀ x, (R x).IsRefl] {A : Set Agent} {v : W → V} {w : W}
    (hPC : w ∈ publiclyCertifiedVal R A v) :
    w ∈ publiclyCertified R A {w' : W | v w' = v w} := by
  intro x hx y hy w' hww' w'' hw'w''
  have hKx : w ∈ knowsVal R x v := mem_knowsVal_of_mem_publiclyCertifiedVal hPC hx
  have hv1 : v w' = v w := mem_knowsVal_iff_eq_on_succ.mp hKx w' hww'
  have hKy : w' ∈ knowsVal R y v := hPC x hx y hy hww'
  have hv2 : v w'' = v w' := mem_knowsVal_iff_eq_on_succ.mp hKy w'' hw'w''
  exact hv2.trans hv1

/-- Website-email-to-friends counterexample (Section 3, lines 416–421): there exists an S5
(reflexive, symmetric, transitive) multi-agent Kripke frame over three friends (`Fin 3`) and worlds
`Fin 3 → Bool` (recording which friends were individually emailed the website), together with a
proposition $\phi$ and actual world $w_0 = (\mathrm{fun}\, \_ \mapsto \mathrm{true})$, such that
every friend knows $\phi$ at $w_0$ ($w_0 \in \mathrm{certified}\, R\, \mathrm{univ}\, \phi$),
yet no friend knows that any other friend knows $\phi$
($\forall x \ne y,\, w_0 \notin K_x K_y \phi$), and hence
$w_0 \notin \mathrm{publiclyCertified}\, R\, \mathrm{univ}\, \phi$. -/
theorem exists_certified_not_publiclyCertified :
    ∃ (R : Fin 3 → SetRel (Fin 3 → Bool) (Fin 3 → Bool)) (_ : ∀ a, (R a).IsRefl)
      (_ : ∀ a, (R a).IsSymm) (_ : ∀ a, (R a).IsTrans)
      (φ : Set (Fin 3 → Bool)) (w₀ : Fin 3 → Bool),
      w₀ ∈ certified R Set.univ φ ∧
      (∀ x y : Fin 3, x ≠ y → w₀ ∉ knows R x (knows R y φ)) ∧
      w₀ ∉ publiclyCertified R Set.univ φ := by
  let R : Fin 3 → SetRel (Fin 3 → Bool) (Fin 3 → Bool) := fun a ↦ {p | p.1 a = p.2 a}
  have hRefl : ∀ a, (R a).IsRefl := fun _ ↦ ⟨fun _ ↦ rfl⟩
  have hSymm : ∀ a, (R a).IsSymm := fun _ ↦ ⟨fun _ _ h ↦ h.symm⟩
  have hTrans : ∀ a, (R a).IsTrans := fun _ ↦ ⟨fun _ _ _ h₁ h₂ ↦ h₁.trans h₂⟩
  let φ : Set (Fin 3 → Bool) := {w | ∃ i : Fin 3, w i = true}
  let w₀ : Fin 3 → Bool := fun _ ↦ true
  have hCert : w₀ ∈ certified R Set.univ φ := by
    intro a _ w hw
    exact ⟨a, hw.symm⟩
  have hNoneKnowsOther : ∀ x y : Fin 3, x ≠ y → w₀ ∉ knows R x (knows R y φ) := by
    intro x y hxy hK
    let w₁ : Fin 3 → Bool := fun j ↦ decide (j = x)
    have hw₀₁ : (w₀, w₁) ∈ R x := by simp [R, w₀, w₁]
    have hw₁y : (w₁, (fun _ ↦ false : Fin 3 → Bool)) ∈ R y := by
      simp [R, w₁, hxy.symm]
    obtain ⟨j, hj⟩ := hK hw₀₁ hw₁y
    exact Bool.false_ne_true hj
  have hNotPC : w₀ ∉ publiclyCertified R Set.univ φ := by
    intro hPC
    exact hNoneKnowsOther 0 1 (by decide) (hPC 0 (Set.mem_univ _) 1 (Set.mem_univ _))
  exact ⟨R, hRefl, hSymm, hTrans, φ, w₀, hCert, hNoneKnowsOther, hNotPC⟩

/-! ### Token Function $\tau$ into Bitstrings $\mathbb{B}^*$ (Section 3, lines 446–485) -/

/-- The type $\mathbb{B}^*$ of finite bitstrings, serving as the codomain of the injective token
function $\tau$ (Section 3, lines 448–452). -/
abbrev Bitstring : Type := List Bool

/-- If $\tau : V \to U$ is injective, the level set $\{w' \in W \mid \tau(v(w')) = \tau(val)\}$
coincides with $\{w' \in W \mid v(w') = val\}$. -/
theorem preimage_eq_comp_of_injective {τ : V → U} (hτ : Function.Injective τ)
    (v : W → V) (val : V) :
    {w' : W | τ (v w') = τ val} = {w' : W | v w' = val} := by
  ext w'
  simp [hτ.eq_iff]

/-- Section 3 (lines 480–482): for an injective token function $\tau : V \to U$, knowing the
tokenized value $\tau(v)$ is equivalent to knowing the underlying value $v$,
$K_x (\tau \circ v) = K_x v$. -/
@[simp]
theorem knowsVal_comp_of_injective {τ : V → U} (hτ : Function.Injective τ)
    (R : Agent → SetRel W W) (x : Agent) (v : W → V) :
    knowsVal R x (fun w' ↦ τ (v w')) = knowsVal R x v := by
  ext w
  simp only [mem_knowsVal_iff]
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨val, hval⟩ ↦ ⟨τ val, fun w' hw' ↦ congrArg τ (hval w' hw')⟩⟩
  by_cases hne : ((R x).succ w).Nonempty
  · obtain ⟨w₀, hw₀⟩ := hne
    refine ⟨v w₀, fun w' hw' ↦ hτ ?_⟩
    rw [hu w' hw', hu w₀ hw₀]
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact ⟨v w, fun w' hw' ↦ False.elim (Set.notMem_empty w' (hne ▸ hw'))⟩

/-- Pointwise equivalence $K_x \tau(v) \iff K_x v$
(Section 3, unnumbered display on lines 480–482). -/
theorem mem_knowsVal_token_iff {τ : V → U} (hτ : Function.Injective τ)
    (R : Agent → SetRel W W) (x : Agent) (v : W → V) (w : W) :
    w ∈ knowsVal R x (fun w' ↦ τ (v w')) ↔ w ∈ knowsVal R x v := by
  rw [knowsVal_comp_of_injective hτ]

/-- Public certifiability of a tokenized variable $\tau \circ v$ coincides with public
certifiability of $v$ whenever $\tau$ is injective: $PC(A, \tau \circ v) = PC(A, v)$. -/
@[simp]
theorem publiclyCertifiedVal_comp_of_injective {τ : V → U} (hτ : Function.Injective τ)
    (R : Agent → SetRel W W) (A : Set Agent) (v : W → V) :
    publiclyCertifiedVal R A (fun w' ↦ τ (v w')) = publiclyCertifiedVal R A v := by
  ext w
  simp [knowsVal_comp_of_injective hτ]

/-! ### Section 4: Closure Properties and Lemma 1 -/

/-- Section 4 (line 537): public certifiability is closed under subset of agents
(antitone in the agent set): if $B \subseteq A$, then $PC(A, \phi) \subseteq PC(B, \phi)$. -/
theorem publiclyCertified_anti {R : Agent → SetRel W W} {A B : Set Agent} (hBA : B ⊆ A)
    (φ : Set W) :
    publiclyCertified R A φ ⊆ publiclyCertified R B φ :=
  fun _ hPC x hx y hy ↦ hPC x (hBA hx) y (hBA hy)

/-- Pointwise subset closure of $PC$: if $w \in PC(A, \phi)$ and $B \subseteq A$, then
$w \in PC(B, \phi)$ (Section 4, line 537). -/
theorem mem_publiclyCertified_of_subset {R : Agent → SetRel W W} {A B : Set Agent}
    {φ : Set W} {w : W} (hPC : w ∈ publiclyCertified R A φ) (hBA : B ⊆ A) :
    w ∈ publiclyCertified R B φ :=
  publiclyCertified_anti hBA φ hPC

/-- Variable-value public certifiability $PC(A, v)$ is closed under subset of agents:
if $B \subseteq A$, then $PC(A, v) \subseteq PC(B, v)$. -/
theorem publiclyCertifiedVal_anti {R : Agent → SetRel W W} {A B : Set Agent} (hBA : B ⊆ A)
    (v : W → V) :
    publiclyCertifiedVal R A v ⊆ publiclyCertifiedVal R B v :=
  fun _ hPC x hx y hy ↦ hPC x (hBA hx) y (hBA hy)

/-- Section 4 (line 538): public certifiability is *not* closed under union of agent sets:
there exist an S5 (reflexive, symmetric, transitive) multi-agent Kripke frame, agent sets $A$ and
$B$, a proposition $\phi$, and a world $w_0$ such that $w_0 \in PC(A, \phi)$ and
$w_0 \in PC(B, \phi)$, yet $w_0 \notin PC(A \cup B, \phi)$. -/
theorem exists_publiclyCertified_not_union :
    ∃ (R : Fin 3 → SetRel (Fin 3 → Bool) (Fin 3 → Bool)) (_ : ∀ a, (R a).IsRefl)
      (_ : ∀ a, (R a).IsSymm) (_ : ∀ a, (R a).IsTrans)
      (A B : Set (Fin 3)) (φ : Set (Fin 3 → Bool)) (w₀ : Fin 3 → Bool),
      w₀ ∈ publiclyCertified R A φ ∧
      w₀ ∈ publiclyCertified R B φ ∧
      w₀ ∉ publiclyCertified R (A ∪ B) φ := by
  obtain ⟨R, hRefl, hSymm, hTrans, φ, w₀, hCert, hNone, _⟩ :=
    exists_certified_not_publiclyCertified
  refine ⟨R, hRefl, hSymm, hTrans, {0}, {1}, φ, w₀, ?_, ?_, ?_⟩
  · intro x hx y hy
    rcases Set.mem_singleton_iff.mp hx with rfl
    rcases Set.mem_singleton_iff.mp hy with rfl
    exact mem_knows_knows_of_mem_knows (hCert 0 (Set.mem_univ _))
  · intro x hx y hy
    rcases Set.mem_singleton_iff.mp hx with rfl
    rcases Set.mem_singleton_iff.mp hy with rfl
    exact mem_knows_knows_of_mem_knows (hCert 1 (Set.mem_univ _))
  · intro hUnion
    apply hNone 0 1 (by decide)
    exact hUnion 0 (Set.mem_union_left _ (Set.mem_singleton 0))
      1 (Set.mem_union_right _ (Set.mem_singleton 1))

/-- Honest communication $sender \to receiver : \psi$ (Lemma 1 `\label{lem.trust}`, lines 545–570):
sender tells only what it truthfully knows ($w_0 \in K_{sender} \psi$) and liveness guarantees
delivery to the receiver ($w_0 \in K_{receiver} \psi$). -/
def HonestComm (R : Agent → SetRel W W) (sender receiver : Agent)
    (ψ : Set W) (w₀ : W) : Prop :=
  w₀ ∈ knows R sender ψ ∧ w₀ ∈ knows R receiver ψ

/-- Definitional expansion of `HonestComm`. -/
theorem honestComm_def (R : Agent → SetRel W W) (sender receiver : Agent)
    (ψ : Set W) (w₀ : W) :
    HonestComm R sender receiver ψ w₀ =
      (w₀ ∈ knows R sender ψ ∧ w₀ ∈ knows R receiver ψ) := by
  unfold HonestComm
  rfl

/-- Unfolding characterization of `HonestComm`. -/
@[simp]
theorem honestComm_iff {R : Agent → SetRel W W} {sender receiver : Agent}
    {ψ : Set W} {w₀ : W} :
    HonestComm R sender receiver ψ w₀ ↔
      w₀ ∈ knows R sender ψ ∧ w₀ ∈ knows R receiver ψ := Iff.rfl

/-- Honest broadcast $sender \to A : \psi$ to every member of agent set $A$. -/
def HonestBroadcast (R : Agent → SetRel W W) (sender : Agent) (A : Set Agent)
    (ψ : Set W) (w₀ : W) : Prop :=
  ∀ receiver ∈ A, HonestComm R sender receiver ψ w₀

/-- Definitional expansion of `HonestBroadcast`. -/
theorem honestBroadcast_def (R : Agent → SetRel W W) (sender : Agent) (A : Set Agent)
    (ψ : Set W) (w₀ : W) :
    HonestBroadcast R sender A ψ w₀ =
      ∀ receiver ∈ A, HonestComm R sender receiver ψ w₀ := by
  unfold HonestBroadcast
  rfl

/-- Unfolding characterization of `HonestBroadcast`. -/
@[simp]
theorem honestBroadcast_iff {R : Agent → SetRel W W} {sender : Agent} {A : Set Agent}
    {ψ : Set W} {w₀ : W} :
    HonestBroadcast R sender A ψ w₀ ↔
      ∀ receiver ∈ A, HonestComm R sender receiver ψ w₀ := Iff.rfl

/-- Lemma 1 (`\label{lem.trust}`, Extending PC, Section 4, lines 542–570):
Let $A$ be a set of agents and $x$ an agent. If $PC(A, \phi)$ holds at world $w_0$ in a reflexive,
honest epistemic frame (with positive introspection for $x$), and for some contact node
$v_x \in A$:
1. $v_x \to x : PC(A, \phi)$ (so $x$ knows $PC(A, \phi)$ at $w_0$), and
2. $v_x \to A : K_x \phi$ (so every $v \in A$ knows $K_x \phi$ at $w_0$),
then $PC(A \cup \{x\}, \phi)$ holds at $w_0$. -/
theorem publiclyCertified_union_singleton_of_comm
    {R : Agent → SetRel W W} [∀ a, (R a).IsRefl] {A : Set Agent} {x : Agent} [(R x).IsTrans]
    {φ : Set W} {w₀ : W}
    (hPC : w₀ ∈ publiclyCertified R A φ)
    {vx : Agent} (hvx : vx ∈ A)
    (hCommToX : w₀ ∈ knows R x (publiclyCertified R A φ))
    (hCommToA : ∀ v ∈ A, w₀ ∈ knows R v (knows R x φ)) :
    w₀ ∈ publiclyCertified R (A ∪ {x}) φ := by
  have hKx : w₀ ∈ knows R x φ :=
    knows_mono (fun _ hw ↦ mem_of_mem_publiclyCertified hw ⟨vx, hvx⟩) hCommToX
  intro v hv w hw
  rcases hv with hvA | rfl <;> rcases hw with hwA | rfl
  · exact hPC v hvA w hwA
  · exact hCommToA v hvA
  · exact knows_mono (fun _ hw' ↦ mem_knows_of_mem_publiclyCertified hw' hwA) hCommToX
  · exact mem_knows_knows_of_mem_knows hKx

/-- Lemma 1 (`\label{lem.trust}`, Extending PC) stated directly with `HonestComm` and
`HonestBroadcast` for $x \notin A$, matching lines 542–552 verbatim. -/
theorem publiclyCertified_union_singleton_of_honestComm
    {R : Agent → SetRel W W} [∀ a, (R a).IsRefl] {A : Set Agent} {x : Agent} [(R x).IsTrans]
    (_hx : x ∉ A) {φ : Set W} {w₀ : W}
    (hPC : w₀ ∈ publiclyCertified R A φ)
    {vx : Agent} (hvx : vx ∈ A)
    (hCommToX : HonestComm R vx x (publiclyCertified R A φ) w₀)
    (hCommToA : HonestBroadcast R vx A (knows R x φ) w₀) :
    w₀ ∈ publiclyCertified R (A ∪ {x}) φ :=
  publiclyCertified_union_singleton_of_comm hPC hvx hCommToX.2 fun v hv ↦ (hCommToA v hv).2

/-- `insert` formulation of Lemma 1 (`\label{lem.trust}`, Extending PC). -/
theorem publiclyCertified_insert_of_comm
    {R : Agent → SetRel W W} [∀ a, (R a).IsRefl] {A : Set Agent} {x : Agent} [(R x).IsTrans]
    {φ : Set W} {w₀ : W}
    (hPC : w₀ ∈ publiclyCertified R A φ)
    {vx : Agent} (hvx : vx ∈ A)
    (hCommToX : w₀ ∈ knows R x (publiclyCertified R A φ))
    (hCommToA : ∀ v ∈ A, w₀ ∈ knows R v (knows R x φ)) :
    w₀ ∈ publiclyCertified R (insert x A) φ := by
  rw [← Set.union_singleton]
  exact publiclyCertified_union_singleton_of_comm hPC hvx hCommToX hCommToA

/-- Variable-value version of Lemma 1 (`\label{lem.trust}`, Extending PC) for
$PC(A \cup \{x\}, v)$. -/
theorem publiclyCertifiedVal_union_singleton_of_comm
    {R : Agent → SetRel W W} [∀ a, (R a).IsRefl] {A : Set Agent} {x : Agent} [(R x).IsTrans]
    {v : W → V} {w₀ : W}
    (hPC : w₀ ∈ publiclyCertifiedVal R A v)
    {vx : Agent} (hvx : vx ∈ A)
    (hCommToX : w₀ ∈ knows R x (publiclyCertifiedVal R A v))
    (hCommToA : ∀ u ∈ A, w₀ ∈ knows R u (knowsVal R x v)) :
    w₀ ∈ publiclyCertifiedVal R (A ∪ {x}) v := by
  have hKx : w₀ ∈ knowsVal R x v := mem_of_mem_knows (hCommToA vx hvx)
  intro u hu y hy
  rcases hu with huA | rfl <;> rcases hy with hyA | rfl
  · exact hPC u huA y hyA
  · exact hCommToA u huA
  · exact knows_mono (fun _ hw' ↦ mem_knowsVal_of_mem_publiclyCertifiedVal hw' hyA) hCommToX
  · exact mem_knows_knowsVal_of_mem_knowsVal hKx

/-- `insert` formulation of variable-value Lemma 1 (`\label{lem.trust}`, Extending PC). -/
theorem publiclyCertifiedVal_insert_of_comm
    {R : Agent → SetRel W W} [∀ a, (R a).IsRefl] {A : Set Agent} {x : Agent} [(R x).IsTrans]
    {v : W → V} {w₀ : W}
    (hPC : w₀ ∈ publiclyCertifiedVal R A v)
    {vx : Agent} (hvx : vx ∈ A)
    (hCommToX : w₀ ∈ knows R x (publiclyCertifiedVal R A v))
    (hCommToA : ∀ u ∈ A, w₀ ∈ knows R u (knowsVal R x v)) :
    w₀ ∈ publiclyCertifiedVal R (insert x A) v := by
  rw [← Set.union_singleton]
  exact publiclyCertifiedVal_union_singleton_of_comm hPC hvx hCommToX hCommToA

/-- Iterated application of Lemma 1 (`\label{lem.trust}`, Theorem 1 proof lines 759–765) along a
list `l : List Agent`. -/
theorem publiclyCertified_foldr_insert_of_comm
    {R : Agent → SetRel W W} [∀ a, (R a).IsRefl] [∀ a, (R a).IsTrans]
    {Net : Set Agent} {φ : Set W} {w₀ : W}
    (hPCNet : w₀ ∈ publiclyCertified R Net φ)
    (l : List Agent)
    (hStep : ∀ (x : Agent) (B : Set Agent), Net ⊆ B →
      w₀ ∈ publiclyCertified R B φ →
      ∃ vx ∈ B, w₀ ∈ knows R x (publiclyCertified R B φ) ∧
        ∀ v ∈ B, w₀ ∈ knows R v (knows R x φ)) :
    w₀ ∈ publiclyCertified R (l.foldr insert Net) φ := by
  induction l with
  | nil => exact hPCNet
  | cons x tl ih =>
    have hSub : Net ⊆ tl.foldr insert Net := by
      clear ih hStep
      induction tl with
      | nil => exact Set.Subset.rfl
      | cons y tl' ih' => exact ih'.trans (Set.subset_insert y _)
    obtain ⟨vx, hvx, hToX, hToB⟩ := hStep x (tl.foldr insert Net) hSub ih
    exact publiclyCertified_insert_of_comm ih hvx hToX hToB

/-- Iterated application of Lemma 1 (`\label{lem.trust}`, Theorem 1 proof lines 759–765) for any
finite set of agents $S : Finset Agent$. -/
theorem publiclyCertified_union_finset_of_comm
    {R : Agent → SetRel W W} [∀ a, (R a).IsRefl] [∀ a, (R a).IsTrans]
    {Net : Set Agent} {φ : Set W} {w₀ : W}
    (hPCNet : w₀ ∈ publiclyCertified R Net φ)
    (S : Finset Agent)
    (hStep : ∀ (x : Agent) (B : Set Agent), Net ⊆ B →
      w₀ ∈ publiclyCertified R B φ →
      ∃ vx ∈ B, w₀ ∈ knows R x (publiclyCertified R B φ) ∧
        ∀ v ∈ B, w₀ ∈ knows R v (knows R x φ)) :
    w₀ ∈ publiclyCertified R (Net ∪ ↑S) φ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [hPCNet]
  | @insert x S' _ ih =>
    have hEq : Net ∪ ↑(insert x S' : Finset Agent) = insert x (Net ∪ ↑S') := by
      ext a
      simp
    rw [hEq]
    obtain ⟨vx, hvx, hToX, hToB⟩ := hStep x (Net ∪ ↑S') Set.subset_union_left ih
    exact publiclyCertified_insert_of_comm ih hvx hToX hToB

/-- Finite-population corollary of iterated Lemma 1. -/
theorem publiclyCertified_univ_of_finite_comm [Finite Agent]
    {R : Agent → SetRel W W} [∀ a, (R a).IsRefl] [∀ a, (R a).IsTrans]
    {Net : Set Agent} {φ : Set W} {w₀ : W}
    (hPCNet : w₀ ∈ publiclyCertified R Net φ)
    (hStep : ∀ (x : Agent) (B : Set Agent), Net ⊆ B →
      w₀ ∈ publiclyCertified R B φ →
      ∃ vx ∈ B, w₀ ∈ knows R x (publiclyCertified R B φ) ∧
        ∀ v ∈ B, w₀ ∈ knows R v (knows R x φ)) :
    w₀ ∈ publiclyCertified R Set.univ φ := by
  have _ : Fintype Agent := Fintype.ofFinite Agent
  have hFin := publiclyCertified_union_finset_of_comm hPCNet Finset.univ hStep
  simpa using hFin

/-- Network-to-population extension of public certifiability $PC(Net, \phi) \implies
PC(Agent, \phi)$ (Theorem 1 proof, lines 759–766). -/
theorem publiclyCertified_univ_of_net_comm
    {R : Agent → SetRel W W} [∀ a, (R a).IsRefl] [∀ a, (R a).IsTrans]
    {Net : Set Agent} {φ : Set W}
    (hPCNet : ∀ w : W, w ∈ publiclyCertified R Net φ)
    (hWallet : ∀ (x : Agent) (w : W), ∃ vx ∈ Net,
      w ∈ knows R x (publiclyCertified R Net φ) ∧
      ∀ v ∈ Net, w ∈ knows R v (knows R x φ))
    (w₀ : W) :
    w₀ ∈ publiclyCertified R Set.univ φ := by
  intro u _ y _ w' _
  obtain ⟨vy, hvy, hToY, hToNet⟩ := hWallet y w'
  have hPCy : w' ∈ publiclyCertified R (Net ∪ {y}) φ :=
    publiclyCertified_union_singleton_of_comm (hPCNet w') hvy hToY hToNet
  exact mem_knows_of_mem_publiclyCertified hPCy (Set.mem_union_right Net (Set.mem_singleton y))

/-- Variable-value network-to-population extension $PC(Net, v) \implies PC(Agent, v)$
(Theorem 1 proof, lines 757–766). -/
theorem publiclyCertifiedVal_univ_of_net_comm
    {R : Agent → SetRel W W} [∀ a, (R a).IsRefl] [∀ a, (R a).IsTrans]
    {Net : Set Agent} {v : W → V}
    (hPCNet : ∀ w : W, w ∈ publiclyCertifiedVal R Net v)
    (hWallet : ∀ (x : Agent) (w : W), ∃ vx ∈ Net,
      w ∈ knows R x (publiclyCertifiedVal R Net v) ∧
      ∀ u ∈ Net, w ∈ knows R u (knowsVal R x v))
    (w₀ : W) :
    w₀ ∈ publiclyCertifiedVal R Set.univ v := by
  intro u _ y _ w' _
  obtain ⟨vy, hvy, hToY, hToNet⟩ := hWallet y w'
  have hPCy : w' ∈ publiclyCertifiedVal R (Net ∪ {y}) v :=
    publiclyCertifiedVal_union_singleton_of_comm (hPCNet w') hvy hToY hToNet
  exact mem_knowsVal_of_mem_publiclyCertifiedVal hPCy
    (Set.mem_union_right Net (Set.mem_singleton y))

/-! ### Epistemic Parallel Composition for Group Ownership (Section 2, lines 283–297) -/

/-- Epistemic accessibility relation `groupRel R S` for a nonempty group `S : GroupAgent Agent`
under parallel composition of its members: $(w, w') \in R_S$ iff $(w, w') \in R_a$ for some member
$a \in S$, so group knowledge $K_S \phi$ coincides with mutual knowledge among all members of $S$.
-/
def groupRel (R : Agent → SetRel W W) (S : GroupAgent Agent) : SetRel W W :=
  ⋃ a ∈ S.1, R a

/-- Definitional expansion of `groupRel`. -/
theorem groupRel_def (R : Agent → SetRel W W) (S : GroupAgent Agent) :
    groupRel R S = ⋃ a ∈ S.1, R a := by
  unfold groupRel
  rfl

/-- Membership characterization for `groupRel`. -/
@[simp]
theorem mem_groupRel_iff {R : Agent → SetRel W W} {S : GroupAgent Agent} {w w' : W} :
    (w, w') ∈ groupRel R S ↔ ∃ a ∈ S.1, (w, w') ∈ R a := by
  simp [groupRel]

/-- Because every `S : GroupAgent Agent` is nonempty, `groupRel R S` inherits reflexivity whenever
every individual relation `R a` is reflexive. -/
theorem isRefl_groupRel (R : Agent → SetRel W W) [∀ a, (R a).IsRefl]
    (S : GroupAgent Agent) : (groupRel R S).IsRefl := by
  refine ⟨fun w ↦ ?_⟩
  obtain ⟨a, ha⟩ := S.2
  exact mem_groupRel_iff.mpr ⟨a, ha, (R a).refl w⟩

/-- Group knowledge $K_S \phi$ under `groupRel R S` holds if and only if every member $a \in S$
knows $\phi$. -/
theorem mem_knows_groupRel_iff {R : Agent → SetRel W W} {S : GroupAgent Agent}
    {φ : Set W} {w : W} :
    w ∈ knows (groupRel R) S φ ↔ ∀ a ∈ S.1, w ∈ knows R a φ := by
  simp only [mem_knows_iff, mem_groupRel_iff]
  exact ⟨fun h a ha w' hww' ↦ h w' ⟨a, ha, hww'⟩,
    fun h w' ⟨a, ha, hww'⟩ ↦ h a ha w' hww'⟩

/-- Under reflexive individual frames, variable-value public certifiability over `GroupAgent Agent`
with `groupRel R` coincides with variable-value public certifiability over individual `Agent`s
(Section 2, lines 287–294). -/
theorem publiclyCertifiedVal_groupRel_univ_iff
    {R : Agent → SetRel W W} [∀ a, (R a).IsRefl] {v : W → V} {w : W} :
    w ∈ publiclyCertifiedVal (groupRel R) Set.univ v ↔
      w ∈ publiclyCertifiedVal R Set.univ v := by
  have : ∀ S : GroupAgent Agent, (groupRel R S).IsRefl := isRefl_groupRel R
  constructor
  · intro h x _ y _
    let Sx : GroupAgent Agent := ⟨{x}, Set.singleton_nonempty x⟩
    let Sy : GroupAgent Agent := ⟨{y}, Set.singleton_nonempty y⟩
    have hS := h Sx (Set.mem_univ _) Sy (Set.mem_univ _)
    intro w' hww'
    have hSy := mem_knows_groupRel_iff.mp hS x rfl hww'
    rw [mem_knowsVal_iff_eq_on_succ] at hSy ⊢
    intro w'' hw'w''
    exact hSy w'' (mem_groupRel_iff.mpr ⟨y, rfl, hw'w''⟩)
  · intro h S _ T _ w' hww'
    obtain ⟨a, ha, hww'a⟩ := mem_groupRel_iff.mp hww'
    have hPCeq : w ∈ publiclyCertified R Set.univ {w₁ : W | v w₁ = v w} :=
      mem_publiclyCertified_eq_of_mem_publiclyCertifiedVal h
    have hv1 : v w' = v w :=
      mem_knowsVal_iff_eq_on_succ.mp
        (mem_knowsVal_of_mem_publiclyCertifiedVal h (Set.mem_univ a)) w' hww'a
    refine ⟨v w', fun w'' hw'w'' ↦ ?_⟩
    obtain ⟨b, _, hw'w''b⟩ := mem_groupRel_iff.mp hw'w''
    have hv2 : v w'' = v w :=
      hPCeq a (Set.mem_univ _) b (Set.mem_univ _) hww'a hw'w''b
    exact hv2.trans hv1.symm

end Papers.arxiv_2310_14600
