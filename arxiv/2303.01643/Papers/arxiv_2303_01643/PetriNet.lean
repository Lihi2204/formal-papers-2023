module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Merlin Bumpus, Sophie Libkind,
   Jordy Lopez Garcia, Layla Sorkatti, Samuel Tenka, "Additive Invariants of Open Petri Nets",
   arXiv:2303.01643, https://arxiv.org/abs/2303.01643, DOI:
   https://doi.org/10.46298/compositionality-7-4. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.Monoidal.DecoratedCospan.Pushout
public import Mathlib.Data.Finsupp.Basic

/-!
# Finite Petri Nets, Operations, Participation, and Isomorphisms

This module formalizes finite Petri nets `(S, T, s, t : T → ℕ^S)` over finite species sets
`S : FintypeCat.{0}` using `S →₀ ℕ` as the free commutative monoid on `S`, together with the
transitionless net `empty`, species pushforward `mapSpecies`, disjoint union `sum`, total
input/output arc counts, species participation predicates, and Petri net isomorphisms
(`FixedSpeciesIso` and `Iso`).

## Main declarations

* `Papers.arxiv_2303_01643.PetriNet`: finite Petri net over species `S : FintypeCat.{0}` with
  `transitions : FintypeCat.{0}` and `src, tgt : transitions → (S →₀ ℕ)`.
* `PetriNet.ofFinFun`, `PetriNet.ext_same`: helper for `Fin n → ℕ` multiplicity vectors over
  `finObj.{0} n` and transition-set-equality extensionality.
* `PetriNet.empty`, `PetriNet.mapSpecies`, `PetriNet.sum`: transitionless net `0_S`, pushforward
  along a species map `f : S ⟶ S'`, and disjoint union of Petri nets.
* `PetriNet.inputArcs`, `PetriNet.outputArcs`, `PetriNet.IsInputSpecies`,
  `PetriNet.IsOutputSpecies`, `PetriNet.Participates`: total input/output arc counts of a
  transition and input/output/participation predicates on species.
* `PetriNet.FixedSpeciesIso`, `PetriNet.Iso`, `PetriNet.IsIso`: fiber-preserving transition
  bijections over fixed species and general Petri net isomorphisms.

## Source correspondence

* `arXiv:2303.01643` (`01-intro.tex` and
  `02-opetri.tex`, version compiled February 9, 2024):
  - `01-intro.tex` (definition of Petri net `(S, T, s, t)`, input/output species): `PetriNet`,
    `PetriNet.IsInputSpecies`, `PetriNet.IsOutputSpecies`, `PetriNet.inputArcs`,
    `PetriNet.outputArcs`.
  - `02-opetri.tex` (pushforward along species maps in `\label{eq:composite-source}` and
    `\label{eq:composite-target}`, monoidal sum):
    `PetriNet.mapSpecies`, `PetriNet.sum`, `PetriNet.empty`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_01643

open CategoryTheory FintypeCat PaperLib.FintypeCat

/-- A finite Petri net over a finite species set `S : FintypeCat.{0}` consists of a finite set of
transitions together with source and target multiplicity maps `src, tgt : transitions → (S →₀ ℕ)`
valued in the free commutative monoid `ℕ^S`. -/
@[ext]
structure PetriNet (S : FintypeCat.{0}) : Type 1 where
  /-- Finite set of transitions of the Petri net. -/
  transitions : FintypeCat.{0}
  /-- Source map assigning input-arc multiplicities over species `S` to each transition. -/
  src : transitions → (S →₀ ℕ)
  /-- Target map assigning output-arc multiplicities over species `S` to each transition. -/
  tgt : transitions → (S →₀ ℕ)

namespace PetriNet

/-! ### Section 1: Empty Net, Pushforward, Disjoint Union, Arcs, and Participation -/

section CoreOperations

/-- Promote a function `f : Fin n → ℕ` to a finitely supported multiplicity vector on
`finObj.{0} n`. -/
noncomputable def ofFinFun {n : ℕ} (f : Fin n → ℕ) : finObj.{0} n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (f ∘ finObjEquiv.{0} n)

/-- Unfolding equation for `PetriNet.ofFinFun`. -/
theorem ofFinFun_def {n : ℕ} (f : Fin n → ℕ) :
    ofFinFun f = Finsupp.equivFunOnFinite.symm (f ∘ finObjEquiv.{0} n) := (rfl)

@[grind =]
theorem ofFinFun_eval {n : ℕ} (f : Fin n → ℕ) (σ : finObj.{0} n) :
    ofFinFun f σ = f (finObjEquiv.{0} n σ) := by
  rw [ofFinFun_def]
  change (f ∘ finObjEquiv.{0} n) σ = f (finObjEquiv.{0} n σ)
  rfl

@[grind =]
theorem ofFinFun_apply {n : ℕ} (f : Fin n → ℕ) (i : Fin n) :
    ofFinFun f ((finObjEquiv.{0} n).symm i) = f i := by
  rw [ofFinFun_eval, Equiv.apply_symm_apply]

@[grind =]
theorem sum_ofFinFun {n : ℕ} (f : Fin n → ℕ) :
    ((ofFinFun f).sum fun _ c ↦ c) = ∑ i : Fin n, f i := by
  rw [ofFinFun_def]
  let _ : Fintype (finObj.{0} n) := Fintype.ofEquiv (Fin n) (finObjEquiv.{0} n).symm
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
  simp only [Finsupp.coe_equivFunOnFinite_symm, Function.comp_apply]
  exact Equiv.sum_comp (finObjEquiv.{0} n) f

/-- Extensionality for two Petri nets over the same species set whose transition sets are equal. -/
theorem ext_same {S : FintypeCat.{0}} {P Q : PetriNet S}
    (ht : P.transitions = Q.transitions)
    (hs : ∀ τ : P.transitions, P.src τ = Q.src (ht ▸ τ))
    (hg : ∀ τ : P.transitions, P.tgt τ = Q.tgt (ht ▸ τ)) : P = Q := by
  rcases P with ⟨T₁, s₁, t₁⟩; rcases Q with ⟨T₂, s₂, t₂⟩
  dsimp only at ht hs hg; subst ht
  have hs' : s₁ = s₂ := funext hs; have hg' : t₁ = t₂ := funext hg
  subst hs' hg'; rfl

/-- The unique transitionless Petri net `0_S` on a finite set `S` of species. -/
@[expose]
def empty (S : FintypeCat.{0}) : PetriNet S where
  transitions := finObj.{0} 0
  src τ := IsEmpty.elim instIsEmptyFinObjZero τ
  tgt τ := IsEmpty.elim instIsEmptyFinObjZero τ

/-- Unfolding equation for `PetriNet.empty`. -/
theorem empty_def (S : FintypeCat.{0}) :
    empty S = ⟨finObj.{0} 0, fun τ ↦ IsEmpty.elim instIsEmptyFinObjZero τ,
      fun τ ↦ IsEmpty.elim instIsEmptyFinObjZero τ⟩ := rfl

@[simp, grind =]
theorem empty_transitions (S : FintypeCat.{0}) : (empty S).transitions = finObj.{0} 0 := rfl

/-- The transition set of `PetriNet.empty S` is empty. -/
instance instIsEmptyEmptyTransitions (S : FintypeCat.{0}) : IsEmpty (empty S).transitions :=
  instIsEmptyFinObjZero

/-- `PetriNet.empty S` has `0` transitions. -/
@[grind =]
theorem natCard_empty_transitions (S : FintypeCat.{0}) : Nat.card (empty S).transitions = 0 :=
  Nat.card_eq_zero.mpr (Or.inl instIsEmptyFinObjZero)

/-- Pushforward of a Petri net `P` along a species map `f : S ⟶ S'`, preserving transitions and
pushing forward `src` and `tgt` via `Finsupp.mapDomain f`. -/
@[expose]
noncomputable def mapSpecies {S S' : FintypeCat.{0}} (f : S ⟶ S') (P : PetriNet S) :
    PetriNet S' where
  transitions := P.transitions
  src τ := (P.src τ).mapDomain f
  tgt τ := (P.tgt τ).mapDomain f

/-- Unfolding equation for `PetriNet.mapSpecies`. -/
theorem mapSpecies_def {S S' : FintypeCat.{0}} (f : S ⟶ S') (P : PetriNet S) :
    P.mapSpecies f =
      ⟨P.transitions, fun τ ↦ (P.src τ).mapDomain f, fun τ ↦ (P.tgt τ).mapDomain f⟩ := rfl

@[simp, grind =] theorem mapSpecies_transitions {S S' : FintypeCat.{0}} (f : S ⟶ S')
    (P : PetriNet S) : (P.mapSpecies f).transitions = P.transitions := rfl
@[simp, grind =] theorem mapSpecies_src {S S' : FintypeCat.{0}} (f : S ⟶ S') (P : PetriNet S)
    (τ : P.transitions) : (P.mapSpecies f).src τ = (P.src τ).mapDomain f := rfl
@[simp, grind =] theorem mapSpecies_tgt {S S' : FintypeCat.{0}} (f : S ⟶ S') (P : PetriNet S)
    (τ : P.transitions) : (P.mapSpecies f).tgt τ = (P.tgt τ).mapDomain f := rfl

/-- Along an injective species map `f`, `(P.mapSpecies f).src τ (f σ) = P.src τ σ`. -/
@[grind =]
theorem mapSpecies_src_apply_of_injective {S S' : FintypeCat.{0}} {f : S ⟶ S'}
    (hf : Function.Injective f) (P : PetriNet S) (τ : P.transitions) (σ : S) :
    (P.mapSpecies f).src τ (f σ) = P.src τ σ := by
  rw [mapSpecies_src, Finsupp.mapDomain_apply_of_injective hf]

/-- Along an injective species map `f`, `(P.mapSpecies f).tgt τ (f σ) = P.tgt τ σ`. -/
@[grind =]
theorem mapSpecies_tgt_apply_of_injective {S S' : FintypeCat.{0}} {f : S ⟶ S'}
    (hf : Function.Injective f) (P : PetriNet S) (τ : P.transitions) (σ : S) :
    (P.mapSpecies f).tgt τ (f σ) = P.tgt τ σ := by
  rw [mapSpecies_tgt, Finsupp.mapDomain_apply_of_injective hf]

/-- Species outside the range of `f` have `0` source multiplicity in `P.mapSpecies f`. -/
theorem mapSpecies_src_apply_of_notMem_range {S S' : FintypeCat.{0}} (f : S ⟶ S')
    (P : PetriNet S) (τ : P.transitions) {σ' : S'} (hσ' : σ' ∉ Set.range f) :
    (P.mapSpecies f).src τ σ' = 0 := by
  rw [mapSpecies_src, Finsupp.mapDomain_of_notMem_range _ _ hσ']

/-- Species outside the range of `f` have `0` target multiplicity in `P.mapSpecies f`. -/
theorem mapSpecies_tgt_apply_of_notMem_range {S S' : FintypeCat.{0}} (f : S ⟶ S')
    (P : PetriNet S) (τ : P.transitions) {σ' : S'} (hσ' : σ' ∉ Set.range f) :
    (P.mapSpecies f).tgt τ σ' = 0 := by
  rw [mapSpecies_tgt, Finsupp.mapDomain_of_notMem_range _ _ hσ']

/-- Explicit fiber-sum formula for `(P.mapSpecies f).src τ σ'`. -/
theorem mapSpecies_src_apply_eq_sum {S S' : FintypeCat.{0}} [Fintype S] [DecidableEq S']
    (f : S ⟶ S') (P : PetriNet S) (τ : P.transitions) (σ' : S') :
    (P.mapSpecies f).src τ σ' = ∑ σ : S with f σ = σ', P.src τ σ := by
  rw [mapSpecies_src, Finsupp.mapDomain, Finsupp.sum_apply,
    Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  simp only [Finsupp.single_apply, Finset.sum_filter]

/-- Explicit fiber-sum formula for `(P.mapSpecies f).tgt τ σ'`. -/
theorem mapSpecies_tgt_apply_eq_sum {S S' : FintypeCat.{0}} [Fintype S] [DecidableEq S']
    (f : S ⟶ S') (P : PetriNet S) (τ : P.transitions) (σ' : S') :
    (P.mapSpecies f).tgt τ σ' = ∑ σ : S with f σ = σ', P.tgt τ σ := by
  rw [mapSpecies_tgt, Finsupp.mapDomain, Finsupp.sum_apply,
    Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  simp only [Finsupp.single_apply, Finset.sum_filter]

@[simp, grind =] theorem mapSpecies_id {S : FintypeCat.{0}} (P : PetriNet S) :
    P.mapSpecies (𝟙 S) = P :=
  ext_same rfl (fun _ ↦ Finsupp.mapDomain_id) (fun _ ↦ Finsupp.mapDomain_id)

@[simp, grind =] theorem mapSpecies_comp {S₁ S₂ S₃ : FintypeCat.{0}} (f : S₁ ⟶ S₂) (g : S₂ ⟶ S₃)
    (P : PetriNet S₁) : (P.mapSpecies f).mapSpecies g = P.mapSpecies (f ≫ g) :=
  ext_same rfl (fun _ ↦ (Finsupp.mapDomain_fun_comp f g).symm)
    (fun _ ↦ (Finsupp.mapDomain_fun_comp f g).symm)

@[simp, grind =] theorem mapSpecies_empty {S S' : FintypeCat.{0}} (f : S ⟶ S') :
    (empty S).mapSpecies f = empty S' :=
  ext_same rfl (fun τ ↦ IsEmpty.elim instIsEmptyFinObjZero τ)
    (fun τ ↦ IsEmpty.elim instIsEmptyFinObjZero τ)

/-- Disjoint union `P + Q` of two Petri nets `P : PetriNet S₁` and `Q : PetriNet S₂` over
`S₁ ⊕ S₂`. -/
@[expose]
noncomputable def sum {S₁ S₂ : FintypeCat.{0}} (P : PetriNet S₁) (Q : PetriNet S₂) :
    PetriNet (FintypeCat.of (S₁ ⊕ S₂)) where
  transitions := FintypeCat.of (P.transitions ⊕ Q.transitions)
  src := Sum.elim (fun τ ↦ (P.src τ).mapDomain Sum.inl) (fun τ ↦ (Q.src τ).mapDomain Sum.inr)
  tgt := Sum.elim (fun τ ↦ (P.tgt τ).mapDomain Sum.inl) (fun τ ↦ (Q.tgt τ).mapDomain Sum.inr)

/-- Unfolding equation for `PetriNet.sum`. -/
theorem sum_def {S₁ S₂ : FintypeCat.{0}} (P : PetriNet S₁) (Q : PetriNet S₂) :
    P.sum Q =
      ⟨FintypeCat.of (P.transitions ⊕ Q.transitions),
        Sum.elim (fun τ ↦ (P.src τ).mapDomain Sum.inl) (fun τ ↦ (Q.src τ).mapDomain Sum.inr),
        Sum.elim (fun τ ↦ (P.tgt τ).mapDomain Sum.inl) (fun τ ↦ (Q.tgt τ).mapDomain Sum.inr)⟩ :=
  rfl

@[simp, grind =] theorem sum_transitions {S₁ S₂ : FintypeCat.{0}} (P : PetriNet S₁)
    (Q : PetriNet S₂) : (P.sum Q).transitions = FintypeCat.of (P.transitions ⊕ Q.transitions) := rfl
@[simp, grind =] theorem sum_src_inl {S₁ S₂ : FintypeCat.{0}} (P : PetriNet S₁) (Q : PetriNet S₂)
    (τ : P.transitions) : (P.sum Q).src (Sum.inl τ) = (P.src τ).mapDomain Sum.inl := rfl
@[simp, grind =] theorem sum_src_inr {S₁ S₂ : FintypeCat.{0}} (P : PetriNet S₁) (Q : PetriNet S₂)
    (τ : Q.transitions) : (P.sum Q).src (Sum.inr τ) = (Q.src τ).mapDomain Sum.inr := rfl
@[simp, grind =] theorem sum_tgt_inl {S₁ S₂ : FintypeCat.{0}} (P : PetriNet S₁) (Q : PetriNet S₂)
    (τ : P.transitions) : (P.sum Q).tgt (Sum.inl τ) = (P.tgt τ).mapDomain Sum.inl := rfl
@[simp, grind =] theorem sum_tgt_inr {S₁ S₂ : FintypeCat.{0}} (P : PetriNet S₁) (Q : PetriNet S₂)
    (τ : Q.transitions) : (P.sum Q).tgt (Sum.inr τ) = (Q.tgt τ).mapDomain Sum.inr := rfl

@[grind =] theorem sum_src_inl_inl {S₁ S₂ : FintypeCat.{0}} (P : PetriNet S₁)
    (Q : PetriNet S₂) (τ : P.transitions) (σ : S₁) :
    (P.sum Q).src (Sum.inl τ) (Sum.inl σ) = P.src τ σ := by
  rw [sum_src_inl, Finsupp.mapDomain_apply_of_injective Sum.inl_injective]

@[grind =] theorem sum_src_inl_inr {S₁ S₂ : FintypeCat.{0}} (P : PetriNet S₁)
    (Q : PetriNet S₂) (τ : P.transitions) (σ : S₂) :
    (P.sum Q).src (Sum.inl τ) (Sum.inr σ) = 0 := by
  rw [sum_src_inl, Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨_, h⟩; cases h)]

@[grind =] theorem sum_src_inr_inl {S₁ S₂ : FintypeCat.{0}} (P : PetriNet S₁)
    (Q : PetriNet S₂) (τ : Q.transitions) (σ : S₁) :
    (P.sum Q).src (Sum.inr τ) (Sum.inl σ) = 0 := by
  rw [sum_src_inr, Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨_, h⟩; cases h)]

@[grind =] theorem sum_src_inr_inr {S₁ S₂ : FintypeCat.{0}} (P : PetriNet S₁)
    (Q : PetriNet S₂) (τ : Q.transitions) (σ : S₂) :
    (P.sum Q).src (Sum.inr τ) (Sum.inr σ) = Q.src τ σ := by
  rw [sum_src_inr, Finsupp.mapDomain_apply_of_injective Sum.inr_injective]

@[grind =] theorem sum_tgt_inl_inl {S₁ S₂ : FintypeCat.{0}} (P : PetriNet S₁)
    (Q : PetriNet S₂) (τ : P.transitions) (σ : S₁) :
    (P.sum Q).tgt (Sum.inl τ) (Sum.inl σ) = P.tgt τ σ := by
  rw [sum_tgt_inl, Finsupp.mapDomain_apply_of_injective Sum.inl_injective]

@[grind =] theorem sum_tgt_inl_inr {S₁ S₂ : FintypeCat.{0}} (P : PetriNet S₁)
    (Q : PetriNet S₂) (τ : P.transitions) (σ : S₂) :
    (P.sum Q).tgt (Sum.inl τ) (Sum.inr σ) = 0 := by
  rw [sum_tgt_inl, Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨_, h⟩; cases h)]

@[grind =] theorem sum_tgt_inr_inl {S₁ S₂ : FintypeCat.{0}} (P : PetriNet S₁)
    (Q : PetriNet S₂) (τ : Q.transitions) (σ : S₁) :
    (P.sum Q).tgt (Sum.inr τ) (Sum.inl σ) = 0 := by
  rw [sum_tgt_inr, Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨_, h⟩; cases h)]

@[grind =] theorem sum_tgt_inr_inr {S₁ S₂ : FintypeCat.{0}} (P : PetriNet S₁)
    (Q : PetriNet S₂) (τ : Q.transitions) (σ : S₂) :
    (P.sum Q).tgt (Sum.inr τ) (Sum.inr σ) = Q.tgt τ σ := by
  rw [sum_tgt_inr, Finsupp.mapDomain_apply_of_injective Sum.inr_injective]

/-- `PetriNet.mapSpecies` distributes over `PetriNet.sum` along `Sum.map f g`. -/
theorem mapSpecies_sum {S₁ S₁' S₂ S₂' : FintypeCat.{0}} (f : S₁ ⟶ S₁') (g : S₂ ⟶ S₂')
    (P : PetriNet S₁) (Q : PetriNet S₂) :
    (P.sum Q).mapSpecies (homMk (Sum.map f g) :
      FintypeCat.of (S₁ ⊕ S₂) ⟶ FintypeCat.of (S₁' ⊕ S₂')) =
      (P.mapSpecies f).sum (Q.mapSpecies g) := by
  refine ext_same rfl (fun τ ↦ ?_) (fun τ ↦ ?_)
  · rcases τ with τ₁ | τ₂
    · change ((P.src τ₁).mapDomain Sum.inl).mapDomain (Sum.map f g) =
        ((P.src τ₁).mapDomain f).mapDomain Sum.inl
      rw [← Finsupp.mapDomain_fun_comp, ← Finsupp.mapDomain_fun_comp]; rfl
    · change ((Q.src τ₂).mapDomain Sum.inr).mapDomain (Sum.map f g) =
        ((Q.src τ₂).mapDomain g).mapDomain Sum.inr
      rw [← Finsupp.mapDomain_fun_comp, ← Finsupp.mapDomain_fun_comp]; rfl
  · rcases τ with τ₁ | τ₂
    · change ((P.tgt τ₁).mapDomain Sum.inl).mapDomain (Sum.map f g) =
        ((P.tgt τ₁).mapDomain f).mapDomain Sum.inl
      rw [← Finsupp.mapDomain_fun_comp, ← Finsupp.mapDomain_fun_comp]; rfl
    · change ((Q.tgt τ₂).mapDomain Sum.inr).mapDomain (Sum.map f g) =
        ((Q.tgt τ₂).mapDomain g).mapDomain Sum.inr
      rw [← Finsupp.mapDomain_fun_comp, ← Finsupp.mapDomain_fun_comp]; rfl

/-- Total number of input arcs entering a transition `τ`, defined as `∑ σ, P.src τ σ`. -/
def inputArcs {S : FintypeCat.{0}} (P : PetriNet S) (τ : P.transitions) : ℕ :=
  (P.src τ).sum fun _ n ↦ n

/-- Total number of output arcs leaving a transition `τ`, defined as `∑ σ, P.tgt τ σ`. -/
def outputArcs {S : FintypeCat.{0}} (P : PetriNet S) (τ : P.transitions) : ℕ :=
  (P.tgt τ).sum fun _ n ↦ n

/-- Unfolding equation for `PetriNet.inputArcs`. -/
theorem inputArcs_def {S : FintypeCat.{0}} (P : PetriNet S) (τ : P.transitions) :
    P.inputArcs τ = (P.src τ).sum fun _ n ↦ n := (rfl)

/-- Unfolding equation for `PetriNet.outputArcs`. -/
theorem outputArcs_def {S : FintypeCat.{0}} (P : PetriNet S) (τ : P.transitions) :
    P.outputArcs τ = (P.tgt τ).sum fun _ n ↦ n := (rfl)

/-- Over any `Fintype S` instance, `P.inputArcs τ = ∑ σ : S, P.src τ σ`. -/
theorem inputArcs_eq_sum_univ {S : FintypeCat.{0}} [Fintype S] (P : PetriNet S)
    (τ : P.transitions) : P.inputArcs τ = ∑ σ : S, P.src τ σ :=
  Finsupp.sum_fintype (P.src τ) (fun _ n ↦ n) fun _ ↦ rfl

/-- Over any `Fintype S` instance, `P.outputArcs τ = ∑ σ : S, P.tgt τ σ`. -/
theorem outputArcs_eq_sum_univ {S : FintypeCat.{0}} [Fintype S] (P : PetriNet S)
    (τ : P.transitions) : P.outputArcs τ = ∑ σ : S, P.tgt τ σ :=
  Finsupp.sum_fintype (P.tgt τ) (fun _ n ↦ n) fun _ ↦ rfl

/-- A transition has `0` input arcs if and only if its source map is `0`. -/
theorem inputArcs_eq_zero_iff {S : FintypeCat.{0}} (P : PetriNet S) (τ : P.transitions) :
    P.inputArcs τ = 0 ↔ P.src τ = 0 := by
  let _ : Fintype S := S.fintype
  rw [inputArcs_eq_sum_univ, Finset.sum_eq_zero_iff]
  exact ⟨fun h ↦ Finsupp.ext fun σ ↦ h σ (Finset.mem_univ σ), fun h σ _ ↦ by simp [h]⟩

/-- A transition has `0` output arcs if and only if its target map is `0`. -/
theorem outputArcs_eq_zero_iff {S : FintypeCat.{0}} (P : PetriNet S) (τ : P.transitions) :
    P.outputArcs τ = 0 ↔ P.tgt τ = 0 := by
  let _ : Fintype S := S.fintype
  rw [outputArcs_eq_sum_univ, Finset.sum_eq_zero_iff]
  exact ⟨fun h ↦ Finsupp.ext fun σ ↦ h σ (Finset.mem_univ σ), fun h σ _ ↦ by simp [h]⟩

@[simp, grind =] theorem inputArcs_mapSpecies {S S' : FintypeCat.{0}} (f : S ⟶ S') (P : PetriNet S)
    (τ : P.transitions) : (P.mapSpecies f).inputArcs τ = P.inputArcs τ := by
  change ((P.src τ).mapDomain f).sum (fun _ n ↦ n) = _
  exact Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

@[simp, grind =] theorem outputArcs_mapSpecies {S S' : FintypeCat.{0}} (f : S ⟶ S') (P : PetriNet S)
    (τ : P.transitions) : (P.mapSpecies f).outputArcs τ = P.outputArcs τ := by
  change ((P.tgt τ).mapDomain f).sum (fun _ n ↦ n) = _
  exact Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

@[simp, grind =] theorem inputArcs_sum_inl {S₁ S₂ : FintypeCat.{0}} (P : PetriNet S₁)
    (Q : PetriNet S₂) (τ : P.transitions) : (P.sum Q).inputArcs (Sum.inl τ) = P.inputArcs τ := by
  change ((P.src τ).mapDomain Sum.inl).sum (fun _ n ↦ n) = _
  exact Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

@[simp, grind =] theorem inputArcs_sum_inr {S₁ S₂ : FintypeCat.{0}} (P : PetriNet S₁)
    (Q : PetriNet S₂) (τ : Q.transitions) : (P.sum Q).inputArcs (Sum.inr τ) = Q.inputArcs τ := by
  change ((Q.src τ).mapDomain Sum.inr).sum (fun _ n ↦ n) = _
  exact Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

@[simp, grind =] theorem outputArcs_sum_inl {S₁ S₂ : FintypeCat.{0}} (P : PetriNet S₁)
    (Q : PetriNet S₂) (τ : P.transitions) : (P.sum Q).outputArcs (Sum.inl τ) = P.outputArcs τ := by
  change ((P.tgt τ).mapDomain Sum.inl).sum (fun _ n ↦ n) = _
  exact Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

@[simp, grind =] theorem outputArcs_sum_inr {S₁ S₂ : FintypeCat.{0}} (P : PetriNet S₁)
    (Q : PetriNet S₂) (τ : Q.transitions) : (P.sum Q).outputArcs (Sum.inr τ) = Q.outputArcs τ := by
  change ((Q.tgt τ).mapDomain Sum.inr).sum (fun _ n ↦ n) = _
  exact Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

/-- A species `σ` is an input species of transition `τ` when `0 < P.src τ σ`. -/
def IsInputSpecies {S : FintypeCat.{0}} (P : PetriNet S) (τ : P.transitions) (σ : S) : Prop :=
  0 < P.src τ σ

/-- A species `σ` is an output species of transition `τ` when `0 < P.tgt τ σ`. -/
def IsOutputSpecies {S : FintypeCat.{0}} (P : PetriNet S) (τ : P.transitions) (σ : S) : Prop :=
  0 < P.tgt τ σ

/-- A species `σ` participates in transition `τ` when `P.src τ σ ≠ 0 ∨ P.tgt τ σ ≠ 0`. -/
def Participates {S : FintypeCat.{0}} (P : PetriNet S) (τ : P.transitions) (σ : S) : Prop :=
  P.src τ σ ≠ 0 ∨ P.tgt τ σ ≠ 0

@[simp, grind =] theorem isInputSpecies_iff {S : FintypeCat.{0}} (P : PetriNet S)
    (τ : P.transitions) (σ : S) : P.IsInputSpecies τ σ ↔ 0 < P.src τ σ := (Iff.rfl)
@[simp, grind =] theorem isOutputSpecies_iff {S : FintypeCat.{0}} (P : PetriNet S)
    (τ : P.transitions) (σ : S) : P.IsOutputSpecies τ σ ↔ 0 < P.tgt τ σ := (Iff.rfl)
@[simp, grind =] theorem participates_iff {S : FintypeCat.{0}} (P : PetriNet S)
    (τ : P.transitions) (σ : S) : P.Participates τ σ ↔ P.src τ σ ≠ 0 ∨ P.tgt τ σ ≠ 0 := (Iff.rfl)

/-- Participation is equivalent to being an input or output species. -/
theorem participates_iff_isInput_or_isOutput {S : FintypeCat.{0}} (P : PetriNet S)
    (τ : P.transitions) (σ : S) :
    P.Participates τ σ ↔ P.IsInputSpecies τ σ ∨ P.IsOutputSpecies τ σ := by
  simp [Nat.pos_iff_ne_zero]

/-- Along an injective species map `f`, `f σ` participates in `P.mapSpecies f` at `τ` if and only
if `σ` participates in `P` at `τ`. -/
theorem participates_mapSpecies_of_injective {S S' : FintypeCat.{0}} {f : S ⟶ S'}
    (hf : Function.Injective f) (P : PetriNet S) (τ : P.transitions) (σ : S) :
    (P.mapSpecies f).Participates τ (f σ) ↔ P.Participates τ σ := by
  change (P.src τ).mapDomain f (f σ) ≠ 0 ∨ (P.tgt τ).mapDomain f (f σ) ≠ 0 ↔
    P.src τ σ ≠ 0 ∨ P.tgt τ σ ≠ 0
  rw [Finsupp.mapDomain_apply_of_injective hf, Finsupp.mapDomain_apply_of_injective hf]

/-- Species outside the range of `f` do not participate in `P.mapSpecies f`. -/
theorem not_participates_mapSpecies_of_notMem_range {S S' : FintypeCat.{0}} (f : S ⟶ S')
    (P : PetriNet S) (τ : P.transitions) {σ' : S'} (hσ' : σ' ∉ Set.range f) :
    ¬ (P.mapSpecies f).Participates τ σ' := by
  change ¬ ((P.src τ).mapDomain f σ' ≠ 0 ∨ (P.tgt τ).mapDomain f σ' ≠ 0)
  rw [Finsupp.mapDomain_of_notMem_range _ _ hσ', Finsupp.mapDomain_of_notMem_range _ _ hσ']
  simp

@[simp, grind =] theorem participates_sum_inl_inl {S₁ S₂ : FintypeCat.{0}} (P : PetriNet S₁)
    (Q : PetriNet S₂) (τ : P.transitions) (σ : S₁) :
    (P.sum Q).Participates (Sum.inl τ) (Sum.inl σ) ↔ P.Participates τ σ := by
  change (P.src τ).mapDomain Sum.inl (Sum.inl σ) ≠ 0 ∨
    (P.tgt τ).mapDomain Sum.inl (Sum.inl σ) ≠ 0 ↔ P.src τ σ ≠ 0 ∨ P.tgt τ σ ≠ 0
  rw [Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
    Finsupp.mapDomain_apply_of_injective Sum.inl_injective]

@[simp, grind =] theorem participates_sum_inr_inr {S₁ S₂ : FintypeCat.{0}} (P : PetriNet S₁)
    (Q : PetriNet S₂) (τ : Q.transitions) (σ : S₂) :
    (P.sum Q).Participates (Sum.inr τ) (Sum.inr σ) ↔ Q.Participates τ σ := by
  change (Q.src τ).mapDomain Sum.inr (Sum.inr σ) ≠ 0 ∨
    (Q.tgt τ).mapDomain Sum.inr (Sum.inr σ) ≠ 0 ↔ Q.src τ σ ≠ 0 ∨ Q.tgt τ σ ≠ 0
  rw [Finsupp.mapDomain_apply_of_injective Sum.inr_injective,
    Finsupp.mapDomain_apply_of_injective Sum.inr_injective]

@[simp] theorem not_participates_sum_inl_inr {S₁ S₂ : FintypeCat.{0}} (P : PetriNet S₁)
    (Q : PetriNet S₂) (τ : P.transitions) (σ : S₂) :
    ¬ (P.sum Q).Participates (Sum.inl τ) (Sum.inr σ) := by
  change ¬ ((P.src τ).mapDomain Sum.inl (Sum.inr σ) ≠ 0 ∨
    (P.tgt τ).mapDomain Sum.inl (Sum.inr σ) ≠ 0)
  rw [Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨_, h⟩; cases h),
    Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨_, h⟩; cases h)]
  simp

@[simp] theorem not_participates_sum_inr_inl {S₁ S₂ : FintypeCat.{0}} (P : PetriNet S₁)
    (Q : PetriNet S₂) (τ : Q.transitions) (σ : S₁) :
    ¬ (P.sum Q).Participates (Sum.inr τ) (Sum.inl σ) := by
  change ¬ ((Q.src τ).mapDomain Sum.inr (Sum.inl σ) ≠ 0 ∨
    (Q.tgt τ).mapDomain Sum.inr (Sum.inl σ) ≠ 0)
  rw [Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨_, h⟩; cases h),
    Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨_, h⟩; cases h)]
  simp

end CoreOperations

/-! ### Section 2: Isomorphisms (`FixedSpeciesIso` and `Iso`) -/

section Isomorphisms

/-- Isomorphism between two Petri nets over a fixed species set `S`, given by a bijection of
transitions preserving `src` and `tgt`. -/
@[ext]
structure FixedSpeciesIso {S : FintypeCat.{0}} (P Q : PetriNet S) : Type where
  /-- Bijection between the transition sets. -/
  transEquiv : P.transitions ≃ Q.transitions
  /-- Preservation of source multiplicities. -/
  src_comm : ∀ τ : P.transitions, Q.src (transEquiv τ) = P.src τ
  /-- Preservation of target multiplicities. -/
  tgt_comm : ∀ τ : P.transitions, Q.tgt (transEquiv τ) = P.tgt τ

namespace FixedSpeciesIso

attribute [local simp, local grind =] src_comm tgt_comm

/-- Reflexivity of `FixedSpeciesIso`. -/
def refl {S : FintypeCat.{0}} (P : PetriNet S) : FixedSpeciesIso P P where
  transEquiv := Equiv.refl P.transitions
  src_comm _ := rfl
  tgt_comm _ := rfl

@[simp, grind =] theorem refl_transEquiv {S : FintypeCat.{0}} (P : PetriNet S) :
    (refl P).transEquiv = Equiv.refl P.transitions := (rfl)

/-- Symmetry of `FixedSpeciesIso`. -/
def symm {S : FintypeCat.{0}} {P Q : PetriNet S} (e : FixedSpeciesIso P Q) :
    FixedSpeciesIso Q P where
  transEquiv := e.transEquiv.symm
  src_comm τ' := (e.src_comm (e.transEquiv.symm τ')).symm.trans (by simp)
  tgt_comm τ' := (e.tgt_comm (e.transEquiv.symm τ')).symm.trans (by simp)

@[simp, grind =] theorem symm_transEquiv {S : FintypeCat.{0}} {P Q : PetriNet S}
    (e : FixedSpeciesIso P Q) : e.symm.transEquiv = e.transEquiv.symm := (rfl)

/-- Transitivity of `FixedSpeciesIso`. -/
def trans {S : FintypeCat.{0}} {P Q R : PetriNet S}
    (e₁ : FixedSpeciesIso P Q) (e₂ : FixedSpeciesIso Q R) : FixedSpeciesIso P R where
  transEquiv := e₁.transEquiv.trans e₂.transEquiv
  src_comm τ := by simp
  tgt_comm τ := by simp

@[simp, grind =] theorem trans_transEquiv {S : FintypeCat.{0}} {P Q R : PetriNet S}
    (e₁ : FixedSpeciesIso P Q) (e₂ : FixedSpeciesIso Q R) :
    (e₁.trans e₂).transEquiv = e₁.transEquiv.trans e₂.transEquiv := (rfl)

/-- `mapSpecies f` preserves `FixedSpeciesIso`. -/
noncomputable def mapSpecies {S S' : FintypeCat.{0}} (f : S ⟶ S') {P Q : PetriNet S}
    (e : FixedSpeciesIso P Q) : FixedSpeciesIso (P.mapSpecies f) (Q.mapSpecies f) where
  transEquiv := e.transEquiv
  src_comm τ := by
    let τ' : P.transitions := τ
    change (Q.src (e.transEquiv τ')).mapDomain f = (P.src τ').mapDomain f
    rw [e.src_comm τ']
  tgt_comm τ := by
    let τ' : P.transitions := τ
    change (Q.tgt (e.transEquiv τ')).mapDomain f = (P.tgt τ').mapDomain f
    rw [e.tgt_comm τ']

@[simp, grind =] theorem mapSpecies_transEquiv {S S' : FintypeCat.{0}} (f : S ⟶ S')
    {P Q : PetriNet S} (e : FixedSpeciesIso P Q) :
    (e.mapSpecies f).transEquiv = e.transEquiv := (rfl)

/-- `PetriNet.sum` preserves `FixedSpeciesIso`. -/
noncomputable def sum {S₁ S₂ : FintypeCat.{0}} {P₁ P₂ : PetriNet S₁} {Q₁ Q₂ : PetriNet S₂}
    (e₁ : FixedSpeciesIso P₁ P₂) (e₂ : FixedSpeciesIso Q₁ Q₂) :
    FixedSpeciesIso (P₁.sum Q₁) (P₂.sum Q₂) where
  transEquiv := Equiv.sumCongr e₁.transEquiv e₂.transEquiv
  src_comm τ := by
    rcases τ with τ₁ | τ₂
    · change (P₂.src (e₁.transEquiv τ₁)).mapDomain Sum.inl = (P₁.src τ₁).mapDomain Sum.inl
      rw [e₁.src_comm]
    · change (Q₂.src (e₂.transEquiv τ₂)).mapDomain Sum.inr = (Q₁.src τ₂).mapDomain Sum.inr
      rw [e₂.src_comm]
  tgt_comm τ := by
    rcases τ with τ₁ | τ₂
    · change (P₂.tgt (e₁.transEquiv τ₁)).mapDomain Sum.inl = (P₁.tgt τ₁).mapDomain Sum.inl
      rw [e₁.tgt_comm]
    · change (Q₂.tgt (e₂.transEquiv τ₂)).mapDomain Sum.inr = (Q₁.tgt τ₂).mapDomain Sum.inr
      rw [e₂.tgt_comm]

@[simp, grind =] theorem sum_transEquiv {S₁ S₂ : FintypeCat.{0}} {P₁ P₂ : PetriNet S₁}
    {Q₁ Q₂ : PetriNet S₂} (e₁ : FixedSpeciesIso P₁ P₂) (e₂ : FixedSpeciesIso Q₁ Q₂) :
    (e₁.sum e₂).transEquiv = Equiv.sumCongr e₁.transEquiv e₂.transEquiv := (rfl)

/-- Every transitionless Petri net over `S` is isomorphic (fixing `S`) to `PetriNet.empty S`. -/
def ofIsEmpty {S : FintypeCat.{0}} (P : PetriNet S) [IsEmpty P.transitions] :
    FixedSpeciesIso P (empty S) where
  transEquiv := Equiv.equivOfIsEmpty P.transitions (empty S).transitions
  src_comm τ := IsEmpty.elim ‹IsEmpty P.transitions› τ
  tgt_comm τ := IsEmpty.elim ‹IsEmpty P.transitions› τ

end FixedSpeciesIso
attribute [local simp, local grind =] FixedSpeciesIso.src_comm FixedSpeciesIso.tgt_comm

/-- General isomorphism between Petri nets `P : PetriNet S` and `Q : PetriNet S'`, consisting of
species and transition bijections compatible with pushforward of `src` and `tgt`. -/
@[ext]
structure Iso {S S' : FintypeCat.{0}} (P : PetriNet S) (Q : PetriNet S') : Type where
  /-- Bijection between the species sets. -/
  speciesEquiv : S ≃ S'
  /-- Bijection between the transition sets. -/
  transEquiv : P.transitions ≃ Q.transitions
  /-- Preservation of source maps via pushforward along `speciesEquiv`. -/
  src_comm : ∀ τ : P.transitions, Q.src (transEquiv τ) = (P.src τ).mapDomain speciesEquiv
  /-- Preservation of target maps via pushforward along `speciesEquiv`. -/
  tgt_comm : ∀ τ : P.transitions, Q.tgt (transEquiv τ) = (P.tgt τ).mapDomain speciesEquiv

namespace Iso

attribute [local simp, local grind =] src_comm tgt_comm

/-- Reflexivity of `PetriNet.Iso`. -/
noncomputable def refl {S : FintypeCat.{0}} (P : PetriNet S) : Iso P P where
  speciesEquiv := Equiv.refl S
  transEquiv := Equiv.refl P.transitions
  src_comm _ := Finsupp.mapDomain_id.symm
  tgt_comm _ := Finsupp.mapDomain_id.symm

@[simp, grind =] theorem refl_speciesEquiv {S : FintypeCat.{0}} (P : PetriNet S) :
    (refl P).speciesEquiv = Equiv.refl S := (rfl)
@[simp, grind =] theorem refl_transEquiv {S : FintypeCat.{0}} (P : PetriNet S) :
    (refl P).transEquiv = Equiv.refl P.transitions := (rfl)

/-- Symmetry of `PetriNet.Iso`. -/
noncomputable def symm {S S' : FintypeCat.{0}} {P : PetriNet S} {Q : PetriNet S'}
    (e : Iso P Q) : Iso Q P where
  speciesEquiv := e.speciesEquiv.symm
  transEquiv := e.transEquiv.symm
  src_comm τ' := by
    have h := congrArg (Finsupp.mapDomain e.speciesEquiv.symm) (e.src_comm (e.transEquiv.symm τ'))
    simp only [Equiv.apply_symm_apply] at h
    rw [← Finsupp.mapDomain_fun_comp] at h
    simpa [Finsupp.mapDomain_fun_id] using h.symm
  tgt_comm τ' := by
    have h := congrArg (Finsupp.mapDomain e.speciesEquiv.symm) (e.tgt_comm (e.transEquiv.symm τ'))
    simp only [Equiv.apply_symm_apply] at h
    rw [← Finsupp.mapDomain_fun_comp] at h
    simpa [Finsupp.mapDomain_fun_id] using h.symm

@[simp, grind =] theorem symm_speciesEquiv {S S' : FintypeCat.{0}} {P : PetriNet S}
    {Q : PetriNet S'} (e : Iso P Q) : e.symm.speciesEquiv = e.speciesEquiv.symm := (rfl)
@[simp, grind =] theorem symm_transEquiv {S S' : FintypeCat.{0}} {P : PetriNet S}
    {Q : PetriNet S'} (e : Iso P Q) : e.symm.transEquiv = e.transEquiv.symm := (rfl)

/-- Transitivity of `PetriNet.Iso`. -/
noncomputable def trans {S₁ S₂ S₃ : FintypeCat.{0}} {P : PetriNet S₁} {Q : PetriNet S₂}
    {R : PetriNet S₃} (e₁ : Iso P Q) (e₂ : Iso Q R) : Iso P R where
  speciesEquiv := e₁.speciesEquiv.trans e₂.speciesEquiv
  transEquiv := e₁.transEquiv.trans e₂.transEquiv
  src_comm τ := by
    change R.src (e₂.transEquiv (e₁.transEquiv τ)) =
      (P.src τ).mapDomain (e₂.speciesEquiv ∘ e₁.speciesEquiv)
    rw [e₂.src_comm, e₁.src_comm, ← Finsupp.mapDomain_fun_comp]; rfl
  tgt_comm τ := by
    change R.tgt (e₂.transEquiv (e₁.transEquiv τ)) =
      (P.tgt τ).mapDomain (e₂.speciesEquiv ∘ e₁.speciesEquiv)
    rw [e₂.tgt_comm, e₁.tgt_comm, ← Finsupp.mapDomain_fun_comp]; rfl

@[simp, grind =] theorem trans_speciesEquiv {S₁ S₂ S₃ : FintypeCat.{0}} {P : PetriNet S₁}
    {Q : PetriNet S₂} {R : PetriNet S₃} (e₁ : Iso P Q) (e₂ : Iso Q R) :
    (e₁.trans e₂).speciesEquiv = e₁.speciesEquiv.trans e₂.speciesEquiv := (rfl)
@[simp, grind =] theorem trans_transEquiv {S₁ S₂ S₃ : FintypeCat.{0}} {P : PetriNet S₁}
    {Q : PetriNet S₂} {R : PetriNet S₃} (e₁ : Iso P Q) (e₂ : Iso Q R) :
    (e₁.trans e₂).transEquiv = e₁.transEquiv.trans e₂.transEquiv := (rfl)

/-- Promote a `FixedSpeciesIso` to a `PetriNet.Iso`. -/
noncomputable def ofFixedSpeciesIso {S : FintypeCat.{0}} {P Q : PetriNet S}
    (e : FixedSpeciesIso P Q) : Iso P Q where
  speciesEquiv := Equiv.refl S
  transEquiv := e.transEquiv
  src_comm τ := (e.src_comm τ).trans Finsupp.mapDomain_id.symm
  tgt_comm τ := (e.tgt_comm τ).trans Finsupp.mapDomain_id.symm

@[simp, grind =] theorem ofFixedSpeciesIso_speciesEquiv {S : FintypeCat.{0}} {P Q : PetriNet S}
    (e : FixedSpeciesIso P Q) : (ofFixedSpeciesIso e).speciesEquiv = Equiv.refl S := (rfl)
@[simp, grind =] theorem ofFixedSpeciesIso_transEquiv {S : FintypeCat.{0}} {P Q : PetriNet S}
    (e : FixedSpeciesIso P Q) : (ofFixedSpeciesIso e).transEquiv = e.transEquiv := (rfl)

/-- Convert `e : Iso P Q` into a `FixedSpeciesIso` after pushing `P` forward along
`e.speciesEquiv`. -/
noncomputable def toFixedSpeciesIso {S S' : FintypeCat.{0}} {P : PetriNet S} {Q : PetriNet S'}
    (e : Iso P Q) : FixedSpeciesIso (P.mapSpecies (homMk e.speciesEquiv)) Q where
  transEquiv := e.transEquiv
  src_comm τ := e.src_comm τ
  tgt_comm τ := e.tgt_comm τ

@[simp, grind =] theorem toFixedSpeciesIso_transEquiv {S S' : FintypeCat.{0}} {P : PetriNet S}
    {Q : PetriNet S'} (e : Iso P Q) : e.toFixedSpeciesIso.transEquiv = e.transEquiv := (rfl)

/-- Build an `Iso P Q` from a species bijection `eS : S ≃ S'` and a `FixedSpeciesIso` after
pushing `P` forward along `eS`. -/
def ofMapSpeciesFixed {S S' : FintypeCat.{0}} {P : PetriNet S} {Q : PetriNet S'}
    (eS : S ≃ S') (eT : FixedSpeciesIso (P.mapSpecies (homMk eS)) Q) : Iso P Q where
  speciesEquiv := eS
  transEquiv := eT.transEquiv
  src_comm τ := eT.src_comm τ
  tgt_comm τ := eT.tgt_comm τ

@[simp, grind =] theorem ofMapSpeciesFixed_speciesEquiv {S S' : FintypeCat.{0}} {P : PetriNet S}
    {Q : PetriNet S'} (eS : S ≃ S') (eT : FixedSpeciesIso (P.mapSpecies (homMk eS)) Q) :
    (ofMapSpeciesFixed eS eT).speciesEquiv = eS := (rfl)
@[simp, grind =] theorem ofMapSpeciesFixed_transEquiv {S S' : FintypeCat.{0}} {P : PetriNet S}
    {Q : PetriNet S'} (eS : S ≃ S') (eT : FixedSpeciesIso (P.mapSpecies (homMk eS)) Q) :
    (ofMapSpeciesFixed eS eT).transEquiv = eT.transEquiv := (rfl)

/-- `PetriNet.sum` preserves `PetriNet.Iso`. -/
noncomputable def sum {S₁ S₁' S₂ S₂' : FintypeCat.{0}} {P₁ : PetriNet S₁} {P₁' : PetriNet S₁'}
    {P₂ : PetriNet S₂} {P₂' : PetriNet S₂'} (e₁ : Iso P₁ P₁') (e₂ : Iso P₂ P₂') :
    Iso (P₁.sum P₂) (P₁'.sum P₂') where
  speciesEquiv := Equiv.sumCongr e₁.speciesEquiv e₂.speciesEquiv
  transEquiv := Equiv.sumCongr e₁.transEquiv e₂.transEquiv
  src_comm τ := by
    rcases τ with τ₁ | τ₂
    · change (P₁'.sum P₂').src (Sum.inl (e₁.transEquiv τ₁)) =
        ((P₁.sum P₂).src (Sum.inl τ₁)).mapDomain (Sum.map e₁.speciesEquiv e₂.speciesEquiv)
      rw [sum_src_inl, sum_src_inl, e₁.src_comm τ₁, ← Finsupp.mapDomain_fun_comp,
        ← Finsupp.mapDomain_fun_comp]; rfl
    · change (P₁'.sum P₂').src (Sum.inr (e₂.transEquiv τ₂)) =
        ((P₁.sum P₂).src (Sum.inr τ₂)).mapDomain (Sum.map e₁.speciesEquiv e₂.speciesEquiv)
      rw [sum_src_inr, sum_src_inr, e₂.src_comm τ₂, ← Finsupp.mapDomain_fun_comp,
        ← Finsupp.mapDomain_fun_comp]; rfl
  tgt_comm τ := by
    rcases τ with τ₁ | τ₂
    · change (P₁'.sum P₂').tgt (Sum.inl (e₁.transEquiv τ₁)) =
        ((P₁.sum P₂).tgt (Sum.inl τ₁)).mapDomain (Sum.map e₁.speciesEquiv e₂.speciesEquiv)
      rw [sum_tgt_inl, sum_tgt_inl, e₁.tgt_comm τ₁, ← Finsupp.mapDomain_fun_comp,
        ← Finsupp.mapDomain_fun_comp]; rfl
    · change (P₁'.sum P₂').tgt (Sum.inr (e₂.transEquiv τ₂)) =
        ((P₁.sum P₂).tgt (Sum.inr τ₂)).mapDomain (Sum.map e₁.speciesEquiv e₂.speciesEquiv)
      rw [sum_tgt_inr, sum_tgt_inr, e₂.tgt_comm τ₂, ← Finsupp.mapDomain_fun_comp,
        ← Finsupp.mapDomain_fun_comp]; rfl

@[simp, grind =] theorem sum_speciesEquiv {S₁ S₁' S₂ S₂' : FintypeCat.{0}} {P₁ : PetriNet S₁}
    {P₁' : PetriNet S₁'} {P₂ : PetriNet S₂} {P₂' : PetriNet S₂'} (e₁ : Iso P₁ P₁')
    (e₂ : Iso P₂ P₂') :
    (e₁.sum e₂).speciesEquiv = Equiv.sumCongr e₁.speciesEquiv e₂.speciesEquiv := (rfl)
@[simp, grind =] theorem sum_transEquiv {S₁ S₁' S₂ S₂' : FintypeCat.{0}} {P₁ : PetriNet S₁}
    {P₁' : PetriNet S₁'} {P₂ : PetriNet S₂} {P₂' : PetriNet S₂'} (e₁ : Iso P₁ P₁')
    (e₂ : Iso P₂ P₂') :
    (e₁.sum e₂).transEquiv = Equiv.sumCongr e₁.transEquiv e₂.transEquiv := (rfl)

@[grind =] theorem src_apply {S S' : FintypeCat.{0}} {P : PetriNet S} {Q : PetriNet S'}
    (e : Iso P Q) (τ : P.transitions) (σ : S) :
    Q.src (e.transEquiv τ) (e.speciesEquiv σ) = P.src τ σ := by
  rw [e.src_comm τ, Finsupp.mapDomain_apply_of_injective e.speciesEquiv.injective]

@[grind =] theorem tgt_apply {S S' : FintypeCat.{0}} {P : PetriNet S} {Q : PetriNet S'}
    (e : Iso P Q) (τ : P.transitions) (σ : S) :
    Q.tgt (e.transEquiv τ) (e.speciesEquiv σ) = P.tgt τ σ := by
  rw [e.tgt_comm τ, Finsupp.mapDomain_apply_of_injective e.speciesEquiv.injective]

/-- Pointwise evaluation of `Q.src (e.transEquiv τ) σ'` via `e.speciesEquiv.symm`. -/
theorem src_apply_symm {S S' : FintypeCat.{0}} {P : PetriNet S} {Q : PetriNet S'} (e : Iso P Q)
    (τ : P.transitions) (σ' : S') :
    Q.src (e.transEquiv τ) σ' = P.src τ (e.speciesEquiv.symm σ') := by
  rw [e.src_comm τ, Finsupp.mapDomain_equiv_apply]

/-- Pointwise evaluation of `Q.tgt (e.transEquiv τ) σ'` via `e.speciesEquiv.symm`. -/
theorem tgt_apply_symm {S S' : FintypeCat.{0}} {P : PetriNet S} {Q : PetriNet S'} (e : Iso P Q)
    (τ : P.transitions) (σ' : S') :
    Q.tgt (e.transEquiv τ) σ' = P.tgt τ (e.speciesEquiv.symm σ') := by
  rw [e.tgt_comm τ, Finsupp.mapDomain_equiv_apply]

/-- Isomorphic Petri nets have equal species cardinalities. -/
theorem species_card_eq {S S' : FintypeCat.{0}} {P : PetriNet S} {Q : PetriNet S'}
    (e : Iso P Q) : Nat.card S = Nat.card S' := Nat.card_congr e.speciesEquiv

/-- Isomorphic Petri nets have equal transition cardinalities. -/
theorem transitions_card_eq {S S' : FintypeCat.{0}} {P : PetriNet S} {Q : PetriNet S'}
    (e : Iso P Q) : Nat.card P.transitions = Nat.card Q.transitions := Nat.card_congr e.transEquiv

@[simp, grind =] theorem inputArcs_eq {S S' : FintypeCat.{0}} {P : PetriNet S} {Q : PetriNet S'}
    (e : Iso P Q) (τ : P.transitions) : Q.inputArcs (e.transEquiv τ) = P.inputArcs τ := by
  rw [inputArcs_def, e.src_comm τ,
    Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), ← inputArcs_def]

@[simp, grind =] theorem outputArcs_eq {S S' : FintypeCat.{0}} {P : PetriNet S} {Q : PetriNet S'}
    (e : Iso P Q) (τ : P.transitions) : Q.outputArcs (e.transEquiv τ) = P.outputArcs τ := by
  rw [outputArcs_def, e.tgt_comm τ,
    Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), ← outputArcs_def]

@[grind =] theorem participates_iff {S S' : FintypeCat.{0}} {P : PetriNet S}
    {Q : PetriNet S'} (e : Iso P Q) (τ : P.transitions) (σ : S) :
    Q.Participates (e.transEquiv τ) (e.speciesEquiv σ) ↔ P.Participates τ σ := by
  simp [PetriNet.participates_iff]

end Iso
attribute [local simp, local grind =] Iso.src_comm Iso.tgt_comm

/-- Two Petri nets are isomorphic when `Nonempty (Iso P Q)`. -/
abbrev IsIso {S S' : FintypeCat.{0}} (P : PetriNet S) (Q : PetriNet S') : Prop :=
  Nonempty (Iso P Q)

/-- Reflexivity of `IsIso`. -/
theorem IsIso.refl {S : FintypeCat.{0}} (P : PetriNet S) : IsIso P P := ⟨Iso.refl P⟩

/-- Symmetry of `IsIso`. -/
theorem IsIso.symm {S S' : FintypeCat.{0}} {P : PetriNet S} {Q : PetriNet S'}
    (h : IsIso P Q) : IsIso Q P := h.elim fun e ↦ ⟨e.symm⟩

/-- Transitivity of `IsIso`. -/
theorem IsIso.trans {S₁ S₂ S₃ : FintypeCat.{0}} {P : PetriNet S₁} {Q : PetriNet S₂}
    {R : PetriNet S₃} (h₁ : IsIso P Q) (h₂ : IsIso Q R) : IsIso P R :=
  h₁.elim fun e₁ ↦ h₂.elim fun e₂ ↦ ⟨e₁.trans e₂⟩

end Isomorphisms

end PetriNet

end Papers.arxiv_2303_01643
