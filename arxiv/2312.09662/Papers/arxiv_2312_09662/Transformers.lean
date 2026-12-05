module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lena Verscht, Benjamin Kaminski,
   "Hoare-Like Triples and Kleene Algebras with Top and Tests: Towards a Holistic Perspective on
   Hoare Logic, Incorrectness Logic, and Beyond", arXiv:2312.09662,
   https://arxiv.org/abs/2312.09662. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Nontrivial.Defs
public import Mathlib.Basic.Rel
public import Mathlib.Order.GaloisConnection.Defs

import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Order.GaloisConnection.Basic

/-!
# Relational Predicate Transformers

This module defines the eight relational predicate transformers underlying Verscht and Kaminski
(`arXiv:2312.09662`, Sections 2–5) on binary relations `p : SetRel α α` (`Mathlib.Basic.Rel`):

* The four Zhang–Kaminski transformers (angelic nonliberal, demonic liberal) appearing in
  Figure 1 (`main.tex:221-261`): `awp` (`SetRel.preimage`), `dwlp` (`SetRel.core`), `asp`
  (`SetRel.image`), and `dslp` (`SetRel.inv.core`).
* The four complementary nondeterministic transformers (`main.tex:105-130, 386-396, 429-436`):
  `dwp`, `awlp`, `dsp`, and `aslp`.

## Main definitions

* `dwlp`, `awp`, `dwp`, `awlp`: weakest (liberal) precondition transformers.
* `asp`, `dslp`, `dsp`, `aslp`: strongest (liberal) postcondition transformers.
* `IsDeterministic`, `IsReversible`: functional determinism and backwards determinism (injectivity)
  of a program relation (`main.tex:440`).

## Main results

* `gc_asp_dwlp` (`main.tex:271`, `†`) and `gc_awp_dslp` (`main.tex:318`, `‡`): the two Galois
  connections among the predicate transformers.
* `dwlp_compl_compl`, `awp_compl_compl`, `dslp_compl_compl`, `asp_compl_compl`,
  `dwp_compl_compl`, `awlp_compl_compl`, `dsp_compl_compl`, `aslp_compl_compl`: contrapositive
  (Boolean complement) dualities among all eight transformers (`main.tex:342-354`).
* `not_galoisConnection_dwp`, `not_galoisConnection_awlp`, `not_galoisConnection_dsp`,
  `not_galoisConnection_aslp`: none of the four remaining transformers admits a left or right
  adjoint in general on any nontrivial state space (`main.tex:390-391, 436`).
* Collapse theorems under totality, surjectivity, determinism, reversibility, and bijectivity
  (`main.tex:437-440`).
-/

public section

namespace Papers.arxiv_2312_09662

open Set
open scoped SetRel

universe u

section Definitions

variable {α : Type u}

/-- Demonic weakest liberal precondition `dwlp p c`: initial states whose terminating executions
under `p` all land in `c` (`main.tex:192, 390`). Equal to `SetRel.core p c`. -/
def dwlp (p : SetRel α α) (c : Set α) : Set α :=
  p.core c

/-- Angelic weakest precondition `awp p c`: initial states from which there exists a terminating
execution under `p` landing in `c` (`main.tex:196, 390`). Equal to `SetRel.preimage p c`. -/
def awp (p : SetRel α α) (c : Set α) : Set α :=
  p.preimage c

/-- Demonic weakest precondition `dwp p c`: initial states that have at least one terminating
execution under `p` and all of whose terminating executions land in `c` (`main.tex:176, 388`). -/
def dwp (p : SetRel α α) (c : Set α) : Set α :=
  p.dom ∩ p.core c

/-- Angelic weakest liberal precondition `awlp p c`: initial states that either diverge under `p` or
have a terminating execution landing in `c` (`main.tex:106, 430`). -/
def awlp (p : SetRel α α) (c : Set α) : Set α :=
  p.domᶜ ∪ p.preimage c

/-- Angelic strongest postcondition `asp p b`: final states reachable from some initial state in `b`
by executing `p` (`main.tex:264, 390`). Equal to `SetRel.image p b`. -/
def asp (p : SetRel α α) (b : Set α) : Set α :=
  p.image b

/-- Demonic strongest liberal postcondition `dslp p b`: final states all of whose predecessors under
`p` lie in `b`, vacuously including all unreachable final states (`main.tex:313, 318, 390`). Equal
to `SetRel.core p.inv b`. -/
def dslp (p : SetRel α α) (b : Set α) : Set α :=
  p.inv.core b

/-- Demonic strongest postcondition `dsp p b`: reachable final states all of whose predecessors
under `p` lie in `b` (`main.tex:124, 436`). -/
def dsp (p : SetRel α α) (b : Set α) : Set α :=
  p.cod ∩ p.inv.core b

/-- Angelic strongest liberal postcondition `aslp p b`: final states that are either unreachable
under `p` or reachable from some initial state in `b` (`main.tex:123, 328, 430`). -/
def aslp (p : SetRel α α) (b : Set α) : Set α :=
  p.codᶜ ∪ p.image b

/-- A program relation `p` is deterministic if every initial state relates to at most one final
state (`main.tex:440`). -/
def IsDeterministic (p : SetRel α α) : Prop :=
  ∀ ⦃s s₁ s₂ : α⦄, s ~[p] s₁ → s ~[p] s₂ → s₁ = s₂

/-- A program relation `p` is reversible (left-unique / backwards-deterministic) if every final
state is reachable from at most one initial state (`main.tex:440`). -/
def IsReversible (p : SetRel α α) : Prop :=
  ∀ ⦃s₁ s₂ s' : α⦄, s₁ ~[p] s' → s₂ ~[p] s' → s₁ = s₂

end Definitions

section MembershipAndBasicAPI

variable {α : Type u} {p q : SetRel α α} {b b₁ b₂ c c₁ c₂ : Set α} {s s' : α}

/-- Membership characterization of `dwlp`. -/
theorem mem_dwlp : s ∈ dwlp p c ↔ ∀ ⦃s'⦄, s ~[p] s' → s' ∈ c :=
  Iff.rfl

/-- Membership characterization of `awp`. -/
theorem mem_awp : s ∈ awp p c ↔ ∃ s' ∈ c, s ~[p] s' :=
  Iff.rfl

/-- Membership characterization of `dwp`. -/
theorem mem_dwp : s ∈ dwp p c ↔ (∃ s', s ~[p] s') ∧ ∀ ⦃s'⦄, s ~[p] s' → s' ∈ c :=
  Iff.rfl

/-- Membership characterization of `awlp`. -/
theorem mem_awlp : s ∈ awlp p c ↔ (∀ s', ¬ s ~[p] s') ∨ ∃ s' ∈ c, s ~[p] s' := by
  simp only [awlp, mem_union, mem_compl_iff, SetRel.mem_dom, not_exists, SetRel.mem_preimage]

/-- Alternative implicational characterization of `awlp`. -/
theorem mem_awlp_iff_imp : s ∈ awlp p c ↔ (∃ s', s ~[p] s') → ∃ s' ∈ c, s ~[p] s' := by
  simp only [mem_awlp, or_iff_not_imp_left, not_forall, not_not]

/-- Membership characterization of `asp`. -/
theorem mem_asp : s' ∈ asp p b ↔ ∃ s ∈ b, s ~[p] s' :=
  Iff.rfl

/-- Membership characterization of `dslp`. -/
theorem mem_dslp : s' ∈ dslp p b ↔ ∀ ⦃s⦄, s ~[p] s' → s ∈ b :=
  Iff.rfl

/-- Membership characterization of `dsp`. -/
theorem mem_dsp : s' ∈ dsp p b ↔ (∃ s, s ~[p] s') ∧ ∀ ⦃s⦄, s ~[p] s' → s ∈ b :=
  Iff.rfl

/-- Membership characterization of `aslp`. -/
theorem mem_aslp : s' ∈ aslp p b ↔ (∀ s, ¬ s ~[p] s') ∨ ∃ s ∈ b, s ~[p] s' := by
  simp only [aslp, mem_union, mem_compl_iff, SetRel.mem_cod, not_exists, SetRel.mem_image]

/-- Alternative implicational characterization of `aslp`. -/
theorem mem_aslp_iff_imp : s' ∈ aslp p b ↔ (∃ s, s ~[p] s') → ∃ s ∈ b, s ~[p] s' := by
  simp only [mem_aslp, or_iff_not_imp_left, not_forall, not_not]

/-- `dwlp` agrees with Mathlib's `SetRel.core`. -/
theorem dwlp_eq_core (p : SetRel α α) (c : Set α) : dwlp p c = p.core c := by rfl

/-- `awp` agrees with Mathlib's `SetRel.preimage`. -/
theorem awp_eq_preimage (p : SetRel α α) (c : Set α) : awp p c = p.preimage c := by rfl

/-- `asp` agrees with Mathlib's `SetRel.image`. -/
theorem asp_eq_image (p : SetRel α α) (b : Set α) : asp p b = p.image b := by rfl

/-- `dslp` agrees with Mathlib's `SetRel.core` on the inverse relation. -/
theorem dslp_eq_inv_core (p : SetRel α α) (b : Set α) : dslp p b = p.inv.core b := by rfl

/-- `dwp` is the intersection of the domain and `dwlp`. -/
theorem dwp_eq_dom_inter_dwlp (p : SetRel α α) (c : Set α) : dwp p c = p.dom ∩ dwlp p c := by rfl

/-- `awlp` is the union of the diverging states and `awp`. -/
theorem awlp_eq_compl_dom_union_awp (p : SetRel α α) (c : Set α) :
    awlp p c = p.domᶜ ∪ awp p c := by rfl

/-- `dsp` is the intersection of the codomain and `dslp`. -/
theorem dsp_eq_cod_inter_dslp (p : SetRel α α) (b : Set α) : dsp p b = p.cod ∩ dslp p b := by rfl

/-- `aslp` is the union of the unreachable states and `asp`. -/
theorem aslp_eq_compl_cod_union_asp (p : SetRel α α) (b : Set α) :
    aslp p b = p.codᶜ ∪ asp p b := by rfl

/-- Inversion symmetry between `asp` and `awp`. -/
@[simp]
theorem asp_inv (p : SetRel α α) (b : Set α) : asp p.inv b = awp p b := by rfl

/-- Inversion symmetry between `awp` and `asp`. -/
@[simp]
theorem awp_inv (p : SetRel α α) (c : Set α) : awp p.inv c = asp p c := by rfl

/-- Inversion symmetry between `dslp` and `dwlp`. -/
@[simp]
theorem dslp_inv (p : SetRel α α) (b : Set α) : dslp p.inv b = dwlp p b := by rfl

/-- Inversion symmetry between `dwlp` and `dslp`. -/
@[simp]
theorem dwlp_inv (p : SetRel α α) (c : Set α) : dwlp p.inv c = dslp p c := by rfl

/-- Inversion symmetry between `dsp` and `dwp`. -/
@[simp]
theorem dsp_inv (p : SetRel α α) (b : Set α) : dsp p.inv b = dwp p b := by rfl

/-- Inversion symmetry between `dwp` and `dsp`. -/
@[simp]
theorem dwp_inv (p : SetRel α α) (c : Set α) : dwp p.inv c = dsp p c := by rfl

/-- Inversion symmetry between `aslp` and `awlp`. -/
@[simp]
theorem aslp_inv (p : SetRel α α) (b : Set α) : aslp p.inv b = awlp p b := by rfl

/-- Inversion symmetry between `awlp` and `aslp`. -/
@[simp]
theorem awlp_inv (p : SetRel α α) (c : Set α) : awlp p.inv c = aslp p c := by rfl

/-- Characterization of `IsDeterministic`. -/
theorem isDeterministic_iff :
    IsDeterministic p ↔ ∀ ⦃s s₁ s₂ : α⦄, s ~[p] s₁ → s ~[p] s₂ → s₁ = s₂ :=
  Iff.rfl

/-- Characterization of `IsReversible`. -/
theorem isReversible_iff :
    IsReversible p ↔ ∀ ⦃s₁ s₂ s' : α⦄, s₁ ~[p] s' → s₂ ~[p] s' → s₁ = s₂ :=
  Iff.rfl

/-- `IsReversible p` is equivalent to `IsDeterministic p.inv`. -/
theorem isReversible_iff_isDeterministic_inv : IsReversible p ↔ IsDeterministic p.inv :=
  ⟨fun h _ _ _ h₁ h₂ ↦ h h₁ h₂, fun h _ _ _ h₁ h₂ ↦ h h₁ h₂⟩

/-- `dwlp` is monotone in its postcondition. -/
@[gcongr]
theorem dwlp_subset_dwlp (hc : c₁ ⊆ c₂) : dwlp p c₁ ⊆ dwlp p c₂ :=
  SetRel.core_subset_core hc

/-- `awp` is monotone in its postcondition. -/
@[gcongr]
theorem awp_subset_awp (hc : c₁ ⊆ c₂) : awp p c₁ ⊆ awp p c₂ :=
  SetRel.preimage_subset_preimage hc

/-- `dwp` is monotone in its postcondition. -/
@[gcongr]
theorem dwp_subset_dwp (hc : c₁ ⊆ c₂) : dwp p c₁ ⊆ dwp p c₂ :=
  inter_subset_inter_right _ (dwlp_subset_dwlp hc)

/-- `awlp` is monotone in its postcondition. -/
@[gcongr]
theorem awlp_subset_awlp (hc : c₁ ⊆ c₂) : awlp p c₁ ⊆ awlp p c₂ :=
  union_subset_union_right _ (awp_subset_awp hc)

/-- `asp` is monotone in its precondition. -/
@[gcongr]
theorem asp_subset_asp (hb : b₁ ⊆ b₂) : asp p b₁ ⊆ asp p b₂ :=
  SetRel.image_subset_image hb

/-- `dslp` is monotone in its precondition. -/
@[gcongr]
theorem dslp_subset_dslp (hb : b₁ ⊆ b₂) : dslp p b₁ ⊆ dslp p b₂ :=
  SetRel.core_subset_core hb

/-- `dsp` is monotone in its precondition. -/
@[gcongr]
theorem dsp_subset_dsp (hb : b₁ ⊆ b₂) : dsp p b₁ ⊆ dsp p b₂ :=
  inter_subset_inter_right _ (dslp_subset_dslp hb)

/-- `aslp` is monotone in its precondition. -/
@[gcongr]
theorem aslp_subset_aslp (hb : b₁ ⊆ b₂) : aslp p b₁ ⊆ aslp p b₂ :=
  union_subset_union_right _ (asp_subset_asp hb)

/-- `dwlp p` is monotone. -/
theorem dwlp_mono (p : SetRel α α) : Monotone (dwlp p) := fun _ _ ↦ dwlp_subset_dwlp

/-- `awp p` is monotone. -/
theorem awp_mono (p : SetRel α α) : Monotone (awp p) := fun _ _ ↦ awp_subset_awp

/-- `dwp p` is monotone. -/
theorem dwp_mono (p : SetRel α α) : Monotone (dwp p) := fun _ _ ↦ dwp_subset_dwp

/-- `awlp p` is monotone. -/
theorem awlp_mono (p : SetRel α α) : Monotone (awlp p) := fun _ _ ↦ awlp_subset_awlp

/-- `asp p` is monotone. -/
theorem asp_mono (p : SetRel α α) : Monotone (asp p) := fun _ _ ↦ asp_subset_asp

/-- `dslp p` is monotone. -/
theorem dslp_mono (p : SetRel α α) : Monotone (dslp p) := fun _ _ ↦ dslp_subset_dslp

/-- `dsp p` is monotone. -/
theorem dsp_mono (p : SetRel α α) : Monotone (dsp p) := fun _ _ ↦ dsp_subset_dsp

/-- `aslp p` is monotone. -/
theorem aslp_mono (p : SetRel α α) : Monotone (aslp p) := fun _ _ ↦ aslp_subset_aslp

/-- Ordering between `dwp` and `dwlp`. -/
theorem dwp_subset_dwlp (p : SetRel α α) (c : Set α) : dwp p c ⊆ dwlp p c :=
  inter_subset_right

/-- Ordering between `dwp` and `awp`. -/
theorem dwp_subset_awp (p : SetRel α α) (c : Set α) : dwp p c ⊆ awp p c := by
  rintro s ⟨⟨s', hs'⟩, hcore⟩
  exact ⟨s', hcore hs', hs'⟩

/-- Ordering between `awp` and `awlp`. -/
theorem awp_subset_awlp (p : SetRel α α) (c : Set α) : awp p c ⊆ awlp p c :=
  subset_union_right

/-- Ordering between `dwlp` and `awlp`. -/
theorem dwlp_subset_awlp (p : SetRel α α) (c : Set α) : dwlp p c ⊆ awlp p c := by
  intro s hcore
  rw [mem_awlp_iff_imp]
  rintro ⟨s', hs'⟩
  exact ⟨s', hcore hs', hs'⟩

/-- Ordering between `dsp` and `dslp`. -/
theorem dsp_subset_dslp (p : SetRel α α) (b : Set α) : dsp p b ⊆ dslp p b :=
  inter_subset_right

/-- Ordering between `dsp` and `asp`. -/
theorem dsp_subset_asp (p : SetRel α α) (b : Set α) : dsp p b ⊆ asp p b :=
  dwp_subset_awp p.inv b

/-- Ordering between `asp` and `aslp`. -/
theorem asp_subset_aslp (p : SetRel α α) (b : Set α) : asp p b ⊆ aslp p b :=
  subset_union_right

/-- Ordering between `dslp` and `aslp`. -/
theorem dslp_subset_aslp (p : SetRel α α) (b : Set α) : dslp p b ⊆ aslp p b :=
  dwlp_subset_awlp p.inv b

/-- `dwlp` at the empty relation is `univ`. -/
@[simp]
theorem dwlp_empty_left (c : Set α) : dwlp (∅ : SetRel α α) c = univ := by
  ext s
  simp only [mem_dwlp, mem_empty_iff_false, false_implies, implies_true, mem_univ]

/-- `awp` at the empty relation is `∅`. -/
@[simp]
theorem awp_empty_left (c : Set α) : awp (∅ : SetRel α α) c = ∅ :=
  SetRel.preimage_empty_left c

/-- `dwp` at the empty relation is `∅`. -/
@[simp]
theorem dwp_empty_left (c : Set α) : dwp (∅ : SetRel α α) c = ∅ := by
  simp only [dwp, SetRel.dom_empty, empty_inter]

/-- `awlp` at the empty relation is `univ`. -/
@[simp]
theorem awlp_empty_left (c : Set α) : awlp (∅ : SetRel α α) c = univ := by
  simp only [awlp, SetRel.dom_empty, compl_empty, univ_union]

/-- `asp` at the empty relation is `∅`. -/
@[simp]
theorem asp_empty_left (b : Set α) : asp (∅ : SetRel α α) b = ∅ :=
  SetRel.image_empty_left b

/-- `dslp` at the empty relation is `univ`. -/
@[simp]
theorem dslp_empty_left (b : Set α) : dslp (∅ : SetRel α α) b = univ :=
  dwlp_empty_left b

/-- `dsp` at the empty relation is `∅`. -/
@[simp]
theorem dsp_empty_left (b : Set α) : dsp (∅ : SetRel α α) b = ∅ :=
  dwp_empty_left b

/-- `aslp` at the empty relation is `univ`. -/
@[simp]
theorem aslp_empty_left (b : Set α) : aslp (∅ : SetRel α α) b = univ :=
  awlp_empty_left b

/-- `dwlp` at `SetRel.id` is the identity. -/
@[simp]
theorem dwlp_id (c : Set α) : dwlp SetRel.id c = c :=
  SetRel.core_id c

/-- `awp` at `SetRel.id` is the identity. -/
@[simp]
theorem awp_id (c : Set α) : awp SetRel.id c = c :=
  SetRel.preimage_id c

/-- `asp` at `SetRel.id` is the identity. -/
@[simp]
theorem asp_id (b : Set α) : asp SetRel.id b = b :=
  SetRel.image_id b

/-- `dslp` at `SetRel.id` is the identity. -/
@[simp]
theorem dslp_id (b : Set α) : dslp SetRel.id b = b := by
  simp only [dslp, SetRel.inv_id, SetRel.core_id]

/-- Composition law for `dwlp`. -/
theorem dwlp_comp (p q : SetRel α α) (c : Set α) : dwlp (p ○ q) c = dwlp p (dwlp q c) :=
  SetRel.core_comp p q c

/-- Composition law for `awp`. -/
theorem awp_comp (p q : SetRel α α) (c : Set α) : awp (p ○ q) c = awp p (awp q c) :=
  SetRel.preimage_comp p q c

/-- Composition law for `asp`. -/
theorem asp_comp (p q : SetRel α α) (b : Set α) : asp (p ○ q) b = asp q (asp p b) :=
  SetRel.image_comp p q b

/-- Composition law for `dslp`. -/
theorem dslp_comp (p q : SetRel α α) (b : Set α) : dslp (p ○ q) b = dslp q (dslp p b) := by
  simp only [dslp, SetRel.inv_comp, SetRel.core_comp]

end MembershipAndBasicAPI

section ComplementDualities

variable {α : Type u} (p : SetRel α α) (b c : Set α)

/-- Complement duality: `(dwlp p c)ᶜ = awp p cᶜ` (`main.tex:248-249, 349`). -/
@[simp]
theorem compl_dwlp : (dwlp p c)ᶜ = awp p cᶜ := by
  ext s
  simp only [mem_compl_iff, mem_dwlp, not_forall, mem_awp]
  constructor
  · rintro ⟨s', hs', hnc⟩
    exact ⟨s', hnc, hs'⟩
  · rintro ⟨s', hnc, hs'⟩
    exact ⟨s', hs', hnc⟩

/-- Complement duality: `(awp p c)ᶜ = dwlp p cᶜ` (`main.tex:248-249, 349`). -/
@[simp]
theorem compl_awp : (awp p c)ᶜ = dwlp p cᶜ := by
  rw [← compl_compl (dwlp p cᶜ), compl_dwlp, compl_compl]

/-- Double-complement duality: `(dwlp p cᶜ)ᶜ = awp p c`. -/
theorem compl_dwlp_compl : (dwlp p cᶜ)ᶜ = awp p c := by
  rw [compl_dwlp, compl_compl]

/-- Double-complement duality: `(awp p cᶜ)ᶜ = dwlp p c`. -/
theorem compl_awp_compl : (awp p cᶜ)ᶜ = dwlp p c := by
  rw [compl_awp, compl_compl]

/-- Complement duality: `(dslp p b)ᶜ = asp p bᶜ` (`main.tex:250-251`). -/
@[simp]
theorem compl_dslp : (dslp p b)ᶜ = asp p bᶜ :=
  compl_dwlp p.inv b

/-- Complement duality: `(asp p b)ᶜ = dslp p bᶜ` (`main.tex:250-251`). -/
@[simp]
theorem compl_asp : (asp p b)ᶜ = dslp p bᶜ :=
  compl_awp p.inv b

/-- Double-complement duality: `(dslp p bᶜ)ᶜ = asp p b`. -/
theorem compl_dslp_compl : (dslp p bᶜ)ᶜ = asp p b :=
  compl_dwlp_compl p.inv b

/-- Double-complement duality: `(asp p bᶜ)ᶜ = dslp p b`. -/
theorem compl_asp_compl : (asp p bᶜ)ᶜ = dslp p b :=
  compl_awp_compl p.inv b

/-- Complement duality between demonic `dwp` and angelic `awlp`. -/
@[simp]
theorem compl_dwp : (dwp p c)ᶜ = awlp p cᶜ := by
  rw [dwp_eq_dom_inter_dwlp, compl_inter, compl_dwlp, awlp_eq_compl_dom_union_awp]

/-- Complement duality between angelic `awlp` and demonic `dwp`. -/
@[simp]
theorem compl_awlp : (awlp p c)ᶜ = dwp p cᶜ := by
  rw [awlp_eq_compl_dom_union_awp, compl_union, compl_compl, compl_awp, dwp_eq_dom_inter_dwlp]

/-- Complement duality between demonic `dsp` and angelic `aslp`. -/
@[simp]
theorem compl_dsp : (dsp p b)ᶜ = aslp p bᶜ :=
  compl_dwp p.inv b

/-- Complement duality between angelic `aslp` and demonic `dsp`. -/
@[simp]
theorem compl_aslp : (aslp p b)ᶜ = dsp p bᶜ :=
  compl_awlp p.inv b

end ComplementDualities

section GaloisConnections

variable {α : Type u}

/-- Galois connection (`†`) between strongest postcondition and weakest liberal precondition
(`main.tex:271`, Figure 1 `main.tex:253`): `asp p b ⊆ c ↔ b ⊆ dwlp p c`. -/
theorem gc_asp_dwlp (p : SetRel α α) : GaloisConnection (asp p) (dwlp p) :=
  SetRel.image_core_gc

/-- Pointwise equivalence for Galois connection (`†`) (`main.tex:271`):
`b ⊆ dwlp p c ↔ asp p b ⊆ c`. -/
theorem subset_dwlp_iff_asp_subset (p : SetRel α α) (b c : Set α) :
    b ⊆ dwlp p c ↔ asp p b ⊆ c :=
  (gc_asp_dwlp p b c).symm

/-- Galois connection (`‡`) between angelic weakest precondition and demonic strongest liberal
postcondition (`main.tex:318`, Figure 1 `main.tex:254`): `awp p c ⊆ b ↔ c ⊆ dslp p b`. -/
theorem gc_awp_dslp (p : SetRel α α) : GaloisConnection (awp p) (dslp p) :=
  SetRel.image_core_gc (R := p.inv)

/-- Pointwise equivalence for Galois connection (`‡`) (`main.tex:318`):
`awp p c ⊆ b ↔ c ⊆ dslp p b`. -/
theorem awp_subset_iff_subset_dslp (p : SetRel α α) (b c : Set α) :
    awp p c ⊆ b ↔ c ⊆ dslp p b :=
  gc_awp_dslp p c b

/-- On any nontrivial state space, `dwp p` does not generally admit a right adjoint, because it
fails to preserve binary unions on nondeterministic relations (`main.tex:390-391, 436`). -/
theorem not_exists_rightAdjoint_dwp [Nontrivial α] :
    ¬ ∀ p : SetRel α α, ∃ u : Set α → Set α, GaloisConnection (dwp p) u := by
  intro h
  obtain ⟨x, y, hxy⟩ := exists_pair_ne α
  let p : SetRel α α := {(x, x), (x, y)}
  obtain ⟨u, hgc⟩ := h p
  have hsup := hgc.l_sup (a₁ := {x}) (a₂ := {y})
  have hx_lhs : x ∈ dwp p ({x} ∪ {y}) := by
    refine ⟨⟨x, Or.inl rfl⟩, ?_⟩
    rintro s (h1 | h2)
    · cases h1; exact Or.inl rfl
    · cases h2; exact Or.inr rfl
  have hx_rhs : x ∉ dwp p {x} ∪ dwp p {y} := by
    rintro (⟨_, hcore⟩ | ⟨_, hcore⟩)
    · exact hxy (hcore (Or.inr rfl)).symm
    · exact hxy (hcore (Or.inl rfl))
  exact hx_rhs (hsup ▸ hx_lhs)

/-- On any nonempty state space, `dwp p` does not generally admit a left adjoint, because it
fails to preserve `univ` on diverging relations (`main.tex:390-391, 436`). -/
theorem not_exists_leftAdjoint_dwp [Nonempty α] :
    ¬ ∀ p : SetRel α α, ∃ l : Set α → Set α, GaloisConnection l (dwp p) := by
  intro h
  obtain ⟨u, hgc⟩ := h (∅ : SetRel α α)
  have htop := hgc.u_top
  rw [dwp_empty_left] at htop
  exact Set.empty_ne_univ htop

/-- On any nonempty state space, `awlp p` does not generally admit a right adjoint, because it
fails to preserve `∅` on diverging relations (`main.tex:436`). -/
theorem not_exists_rightAdjoint_awlp [Nonempty α] :
    ¬ ∀ p : SetRel α α, ∃ u : Set α → Set α, GaloisConnection (awlp p) u := by
  intro h
  obtain ⟨u, hgc⟩ := h (∅ : SetRel α α)
  have hbot := hgc.l_bot
  rw [awlp_empty_left] at hbot
  exact Set.empty_ne_univ hbot.symm

/-- On any nontrivial state space, `awlp p` does not generally admit a left adjoint, because it
fails to preserve binary intersections on nondeterministic relations (`main.tex:436`). -/
theorem not_exists_leftAdjoint_awlp [Nontrivial α] :
    ¬ ∀ p : SetRel α α, ∃ l : Set α → Set α, GaloisConnection l (awlp p) := by
  intro h
  obtain ⟨x, y, hxy⟩ := exists_pair_ne α
  let p : SetRel α α := {(x, x), (x, y)}
  obtain ⟨l, hgc⟩ := h p
  have hinf := hgc.u_inf (b₁ := {x}) (b₂ := {y})
  have hx_rhs : x ∈ awlp p {x} ∩ awlp p {y} := by
    refine ⟨Or.inr ⟨x, rfl, Or.inl rfl⟩, Or.inr ⟨y, rfl, Or.inr rfl⟩⟩
  have hx_lhs : x ∉ awlp p ({x} ∩ {y}) := by
    rw [mem_awlp]
    rintro (hdiv | ⟨s', ⟨hsx, hsy⟩, _⟩)
    · exact hdiv x (Or.inl rfl)
    · exact hxy (hsx.symm.trans hsy)
  exact hx_lhs (hinf.symm ▸ hx_rhs)

/-- On any nontrivial state space, `dsp p` does not generally admit a right adjoint
(`main.tex:436`). -/
theorem not_exists_rightAdjoint_dsp [Nontrivial α] :
    ¬ ∀ p : SetRel α α, ∃ u : Set α → Set α, GaloisConnection (dsp p) u := by
  intro h
  exact not_exists_rightAdjoint_dwp (α := α) fun p ↦ by
    obtain ⟨u, hgc⟩ := h p.inv
    have heq : dsp p.inv = dwp p := funext (dsp_inv p)
    exact ⟨u, heq ▸ hgc⟩

/-- On any nonempty state space, `dsp p` does not generally admit a left adjoint
(`main.tex:436`). -/
theorem not_exists_leftAdjoint_dsp [Nonempty α] :
    ¬ ∀ p : SetRel α α, ∃ l : Set α → Set α, GaloisConnection l (dsp p) := by
  intro h
  exact not_exists_leftAdjoint_dwp (α := α) fun p ↦ by
    obtain ⟨l, hgc⟩ := h p.inv
    have heq : dsp p.inv = dwp p := funext (dsp_inv p)
    exact ⟨l, heq ▸ hgc⟩

/-- On any nonempty state space, `aslp p` does not generally admit a right adjoint
(`main.tex:436`). -/
theorem not_exists_rightAdjoint_aslp [Nonempty α] :
    ¬ ∀ p : SetRel α α, ∃ u : Set α → Set α, GaloisConnection (aslp p) u := by
  intro h
  exact not_exists_rightAdjoint_awlp (α := α) fun p ↦ by
    obtain ⟨u, hgc⟩ := h p.inv
    have heq : aslp p.inv = awlp p := funext (aslp_inv p)
    exact ⟨u, heq ▸ hgc⟩

/-- On any nontrivial state space, `aslp p` does not generally admit a left adjoint
(`main.tex:436`). -/
theorem not_exists_leftAdjoint_aslp [Nontrivial α] :
    ¬ ∀ p : SetRel α α, ∃ l : Set α → Set α, GaloisConnection l (aslp p) := by
  intro h
  exact not_exists_leftAdjoint_awlp (α := α) fun p ↦ by
    obtain ⟨l, hgc⟩ := h p.inv
    have heq : aslp p.inv = awlp p := funext (aslp_inv p)
    exact ⟨l, heq ▸ hgc⟩

end GaloisConnections

section ProgramAssumptions

variable {α : Type u} {p : SetRel α α} {b c : Set α}

/-- When every state has a terminating execution (`p.dom = univ`), `dwp` coincides with `dwlp`
(`main.tex:438`). -/
theorem dwp_eq_dwlp_of_dom_eq_univ (h : p.dom = univ) (c : Set α) : dwp p c = dwlp p c := by
  rw [dwp_eq_dom_inter_dwlp, h, univ_inter]

/-- When every state has a terminating execution (`p.dom = univ`), `awlp` coincides with `awp`
(`main.tex:438`). -/
theorem awlp_eq_awp_of_dom_eq_univ (h : p.dom = univ) (c : Set α) : awlp p c = awp p c := by
  rw [awlp_eq_compl_dom_union_awp, h, compl_univ, empty_union]

/-- Local termination on `b` (`b ⊆ p.dom`) makes `b ⊆ dwp p c` equivalent to `b ⊆ dwlp p c`
(`main.tex:438`). -/
theorem subset_dwp_iff_subset_dwlp_of_subset_dom (h : b ⊆ p.dom) :
    b ⊆ dwp p c ↔ b ⊆ dwlp p c := by
  rw [dwp_eq_dom_inter_dwlp, subset_inter_iff]
  exact and_iff_right h

/-- Local termination on `b` (`b ⊆ p.dom`) makes `b ⊆ awlp p c` equivalent to `b ⊆ awp p c`
(`main.tex:438`). -/
theorem subset_awlp_iff_subset_awp_of_subset_dom (h : b ⊆ p.dom) :
    b ⊆ awlp p c ↔ b ⊆ awp p c := by
  constructor
  · intro hb s hs
    have hdom := h hs
    rcases hb hs with hndom | hawp
    · exact absurd hdom hndom
    · exact hawp
  · exact fun hb ↦ hb.trans (awp_subset_awlp p c)

/-- When every state is reachable (`p.cod = univ`), `dsp` coincides with `dslp` (`main.tex:439`). -/
theorem dsp_eq_dslp_of_cod_eq_univ (h : p.cod = univ) (b : Set α) : dsp p b = dslp p b := by
  rw [dsp_eq_cod_inter_dslp, h, univ_inter]

/-- When every state is reachable (`p.cod = univ`), `aslp` coincides with `asp` (`main.tex:439`). -/
theorem aslp_eq_asp_of_cod_eq_univ (h : p.cod = univ) (b : Set α) : aslp p b = asp p b := by
  rw [aslp_eq_compl_cod_union_asp, h, compl_univ, empty_union]

/-- Local reachability of `c` (`c ⊆ p.cod`) makes `c ⊆ dsp p b` equivalent to `c ⊆ dslp p b`
(`main.tex:439`). -/
theorem subset_dsp_iff_subset_dslp_of_subset_cod (h : c ⊆ p.cod) :
    c ⊆ dsp p b ↔ c ⊆ dslp p b :=
  subset_dwp_iff_subset_dwlp_of_subset_dom (p := p.inv) h

/-- Local reachability of `c` (`c ⊆ p.cod`) makes `c ⊆ aslp p b` equivalent to `c ⊆ asp p b`
(`main.tex:439`). -/
theorem subset_aslp_iff_subset_asp_of_subset_cod (h : c ⊆ p.cod) :
    c ⊆ aslp p b ↔ c ⊆ asp p b :=
  subset_awlp_iff_subset_awp_of_subset_dom (p := p.inv) h

/-- For a deterministic program relation, demonic and angelic `wp` coincide (`main.tex:440`). -/
theorem dwp_eq_awp_of_isDeterministic (hp : IsDeterministic p) (c : Set α) :
    dwp p c = awp p c := by
  apply subset_antisymm (dwp_subset_awp p c)
  rintro s ⟨s', hs'c, hss'⟩
  refine ⟨⟨s', hss'⟩, fun s'' hss'' ↦ ?_⟩
  rw [hp hss'' hss']
  exact hs'c

/-- For a deterministic program relation, demonic and angelic `wlp` coincide (`main.tex:440`). -/
theorem dwlp_eq_awlp_of_isDeterministic (hp : IsDeterministic p) (c : Set α) :
    dwlp p c = awlp p c := by
  rw [← compl_compl (dwlp p c), ← compl_compl (awlp p c), compl_dwlp, compl_awlp,
    dwp_eq_awp_of_isDeterministic hp]

/-- For a reversible (left-unique) program relation, demonic and angelic `sp` coincide
(`main.tex:440`). -/
theorem dsp_eq_asp_of_isReversible (hp : IsReversible p) (b : Set α) : dsp p b = asp p b :=
  dwp_eq_awp_of_isDeterministic (p := p.inv) (isReversible_iff_isDeterministic_inv.mp hp) b

/-- For a reversible (left-unique) program relation, demonic and angelic `slp` coincide
(`main.tex:328, 440`). -/
theorem dslp_eq_aslp_of_isReversible (hp : IsReversible p) (b : Set α) : dslp p b = aslp p b :=
  dwlp_eq_awlp_of_isDeterministic (p := p.inv) (isReversible_iff_isDeterministic_inv.mp hp) b

/-- For a deterministic total program `Function.graph f`, all four weakest precondition
transformers equal `f ⁻¹' c` (`main.tex:438, 440`). -/
theorem wp_graph_eq_preimage (f : α → α) (c : Set α) :
    dwlp (Function.graph f) c = f ⁻¹' c ∧
    awp (Function.graph f) c = f ⁻¹' c ∧
    dwp (Function.graph f) c = f ⁻¹' c ∧
    awlp (Function.graph f) c = f ⁻¹' c := by
  have hdet : IsDeterministic (Function.graph f) := by
    intro s s₁ s₂ h₁ h₂
    exact h₁.symm.trans h₂
  have hdom : (Function.graph f).dom = univ := by
    ext s
    exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨f s, rfl⟩⟩
  have hdwlp : dwlp (Function.graph f) c = f ⁻¹' c := (Set.preimage_eq_core f c).symm
  have hawp : awp (Function.graph f) c = f ⁻¹' c := (Set.preimage_eq f c).symm
  refine ⟨hdwlp, hawp, ?_, ?_⟩
  · rw [dwp_eq_dwlp_of_dom_eq_univ hdom, hdwlp]
  · rw [awlp_eq_awp_of_dom_eq_univ hdom, hawp]

/-- For a bijective program `Function.graph e`, all four strongest postcondition transformers equal
`e '' b` (`main.tex:439-440`). -/
theorem sp_graph_equiv_eq_image (e : α ≃ α) (b : Set α) :
    asp (Function.graph e) b = e '' b ∧
    dslp (Function.graph e) b = e '' b ∧
    dsp (Function.graph e) b = e '' b ∧
    aslp (Function.graph e) b = e '' b := by
  have hrev : IsReversible (Function.graph e) := by
    intro s₁ s₂ s' h₁ h₂
    exact e.injective (h₁.trans h₂.symm)
  have hcod : (Function.graph e).cod = univ := by
    ext s'
    exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨e.symm s', e.apply_symm_apply s'⟩⟩
  have hasp : asp (Function.graph e) b = e '' b := (Set.image_eq e b).symm
  refine ⟨hasp, ?_, ?_, ?_⟩
  · rw [dslp_eq_aslp_of_isReversible hrev, aslp_eq_asp_of_cod_eq_univ hcod, hasp]
  · rw [dsp_eq_asp_of_isReversible hrev, hasp]
  · rw [aslp_eq_asp_of_cod_eq_univ hcod, hasp]

end ProgramAssumptions

end Papers.arxiv_2312_09662
