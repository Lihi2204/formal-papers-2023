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


public import PaperLib.CategoryTheory.Monoidal.DecoratedCospan.Cospan
public import Papers.arxiv_2303_01643.AtomicPetri

import Mathlib.Data.Fintype.Sum

/-!
# Open Petri Net Representatives and Isomorphisms

This module defines concrete open Petri net representatives `OpenPetriRep X Y` (a finite-set cospan
`X → S ← Y` decorated by a finite Petri net over `S`) and their isomorphisms `OpenPetriIso`,
together with identity, pushout composition, disjoint union, transitionless embeddings, monicity,
and invariance/additivity of arc-pair and body-type counts on representatives.

## Main declarations

* `Papers.arxiv_2303_01643.OpenPetriRep`: finite-set cospans decorated by finite Petri nets,
  with `id`, `ofCospan`, `comp`, `sum`, `IsMonic`, `IsTransitionless`, and `setoid`.
* `Papers.arxiv_2303_01643.OpenPetriIso`: apex and transition isomorphisms compatible with
  cospan legs and source/target maps, with `refl`, `symm`, `trans`, `comp`, `idComp`, `compId`,
  `assoc`, `sum`, `sumComp`, `ofCospanIso`, and counting invariance/additivity lemmas.

## Source correspondence

* `arXiv:2303.01643` (`02-opetri.tex` §2.1, version compiled
  February 9, 2024): open Petri net representatives, pushout composition (Equations 1–2),
  monoidal product, monic legs, and transitionless nets.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_01643

open CategoryTheory Category Limits MonoidalCategory FintypeCat PaperLib.FintypeCat

attribute [local simp, local grind =]
  PetriNet.FixedSpeciesIso.src_comm PetriNet.FixedSpeciesIso.tgt_comm
attribute [local simp, local grind =] PetriNet.Iso.src_comm PetriNet.Iso.tgt_comm
section OpenPetriReps

/-! ### Part 1: Open Petri Net Representatives and Isomorphisms -/

/-- Concrete representative of an open Petri net `(X → cospan.apex ← Y, net)`. -/
@[ext] structure OpenPetriRep (X Y : FintypeCat.{0}) : Type 1 where
  /-- Underlying finite-set cospan `X → apex ← Y`. -/
  cospan : CospanRep X Y
  /-- Decorating finite Petri net over `cospan.apex`. -/
  net : PetriNet cospan.apex

/-- Isomorphism between open Petri net representatives over fixed interfaces `X` and `Y`. -/
@[ext] structure OpenPetriIso {X Y : FintypeCat.{0}} (P Q : OpenPetriRep X Y) : Type where
  /-- Apex bijection commuting with both cospan legs. -/
  cospanIso : CospanIso P.cospan Q.cospan
  /-- Bijection between the transition sets. -/
  transEquiv : P.net.transitions ≃ Q.net.transitions
  /-- Source-map compatibility under `cospanIso.equiv`. -/
  src_comm : ∀ τ, Q.net.src (transEquiv τ) = (P.net.src τ).mapDomain cospanIso.equiv
  /-- Target-map compatibility under `cospanIso.equiv`. -/
  tgt_comm : ∀ τ, Q.net.tgt (transEquiv τ) = (P.net.tgt τ).mapDomain cospanIso.equiv

namespace OpenPetriIso

attribute [local simp, local grind =] src_comm tgt_comm

variable {X Y Z : FintypeCat.{0}}

/-- Forget the cospan legs of an `OpenPetriIso` to obtain a `PetriNet.Iso`. -/
noncomputable def toPetriIso {P Q : OpenPetriRep X Y} (e : OpenPetriIso P Q) :
    PetriNet.Iso P.net Q.net :=
  ⟨e.cospanIso.equiv, e.transEquiv, e.src_comm, e.tgt_comm⟩

theorem toPetriIso_def {P Q : OpenPetriRep X Y} (e : OpenPetriIso P Q) :
    e.toPetriIso = ⟨e.cospanIso.equiv, e.transEquiv, e.src_comm, e.tgt_comm⟩ := (rfl)
@[simp, grind =] theorem toPetriIso_speciesEquiv {P Q : OpenPetriRep X Y} (e : OpenPetriIso P Q) :
    e.toPetriIso.speciesEquiv = e.cospanIso.equiv := (rfl)
@[simp, grind =] theorem toPetriIso_transEquiv {P Q : OpenPetriRep X Y} (e : OpenPetriIso P Q) :
    e.toPetriIso.transEquiv = e.transEquiv := (rfl)

/-- Reflexive open Petri net isomorphism. -/
noncomputable def refl (P : OpenPetriRep X Y) : OpenPetriIso P P where
  cospanIso := CospanIso.refl P.cospan
  transEquiv := Equiv.refl P.net.transitions
  src_comm _ := by rw [CospanIso.refl_equiv]; exact Finsupp.mapDomain_id.symm
  tgt_comm _ := by rw [CospanIso.refl_equiv]; exact Finsupp.mapDomain_id.symm

@[simp, grind =] theorem refl_cospanIso (P : OpenPetriRep X Y) :
    (refl P).cospanIso = CospanIso.refl P.cospan := (rfl)
@[simp, grind =] theorem refl_transEquiv (P : OpenPetriRep X Y) :
    (refl P).transEquiv = Equiv.refl P.net.transitions := (rfl)

/-- Inverse of an open Petri net isomorphism. -/
noncomputable def symm {P Q : OpenPetriRep X Y} (e : OpenPetriIso P Q) : OpenPetriIso Q P where
  cospanIso := e.cospanIso.symm
  transEquiv := e.transEquiv.symm
  src_comm τ' := by simpa using e.toPetriIso.symm.src_comm τ'
  tgt_comm τ' := by simpa using e.toPetriIso.symm.tgt_comm τ'

@[simp, grind =] theorem symm_cospanIso {P Q : OpenPetriRep X Y} (e : OpenPetriIso P Q) :
    e.symm.cospanIso = e.cospanIso.symm := (rfl)
@[simp, grind =] theorem symm_transEquiv {P Q : OpenPetriRep X Y} (e : OpenPetriIso P Q) :
    e.symm.transEquiv = e.transEquiv.symm := (rfl)

/-- Composition of open Petri net isomorphisms. -/
noncomputable def trans {P Q R : OpenPetriRep X Y}
    (e₁ : OpenPetriIso P Q) (e₂ : OpenPetriIso Q R) : OpenPetriIso P R where
  cospanIso := e₁.cospanIso.trans e₂.cospanIso
  transEquiv := e₁.transEquiv.trans e₂.transEquiv
  src_comm τ := by simpa using (e₁.toPetriIso.trans e₂.toPetriIso).src_comm τ
  tgt_comm τ := by simpa using (e₁.toPetriIso.trans e₂.toPetriIso).tgt_comm τ

@[simp, grind =] theorem trans_cospanIso {P Q R : OpenPetriRep X Y}
    (e₁ : OpenPetriIso P Q) (e₂ : OpenPetriIso Q R) :
    (e₁.trans e₂).cospanIso = e₁.cospanIso.trans e₂.cospanIso := (rfl)
@[simp, grind =] theorem trans_transEquiv {P Q R : OpenPetriRep X Y}
    (e₁ : OpenPetriIso P Q) (e₂ : OpenPetriIso Q R) :
    (e₁.trans e₂).transEquiv = e₁.transEquiv.trans e₂.transEquiv := (rfl)

/-- Construct an `OpenPetriIso` from a categorical apex isomorphism and transition bijection. -/
def ofIso {P Q : OpenPetriRep X Y} (e : P.cospan.apex ≅ Q.cospan.apex)
    (hl : P.cospan.inl ≫ e.hom = Q.cospan.inl) (hr : P.cospan.inr ≫ e.hom = Q.cospan.inr)
    (eT : P.net.transitions ≃ Q.net.transitions)
    (hs : ∀ τ, Q.net.src (eT τ) = (P.net.src τ).mapDomain e.hom)
    (ht : ∀ τ, Q.net.tgt (eT τ) = (P.net.tgt τ).mapDomain e.hom) : OpenPetriIso P Q where
  cospanIso := CospanIso.ofIso e hl hr
  transEquiv := eT
  src_comm τ := by simpa using hs τ
  tgt_comm τ := by simpa using ht τ

@[simp, grind =] theorem ofIso_cospanIso {P Q : OpenPetriRep X Y}
    (e : P.cospan.apex ≅ Q.cospan.apex) (hl : P.cospan.inl ≫ e.hom = Q.cospan.inl)
    (hr : P.cospan.inr ≫ e.hom = Q.cospan.inr) (eT : P.net.transitions ≃ Q.net.transitions)
    (hs : ∀ τ, Q.net.src (eT τ) = (P.net.src τ).mapDomain e.hom)
    (ht : ∀ τ, Q.net.tgt (eT τ) = (P.net.tgt τ).mapDomain e.hom) :
    (ofIso e hl hr eT hs ht).cospanIso = CospanIso.ofIso e hl hr := (rfl)
@[simp, grind =] theorem ofIso_transEquiv {P Q : OpenPetriRep X Y}
    (e : P.cospan.apex ≅ Q.cospan.apex) (hl : P.cospan.inl ≫ e.hom = Q.cospan.inl)
    (hr : P.cospan.inr ≫ e.hom = Q.cospan.inr) (eT : P.net.transitions ≃ Q.net.transitions)
    (hs : ∀ τ, Q.net.src (eT τ) = (P.net.src τ).mapDomain e.hom)
    (ht : ∀ τ, Q.net.tgt (eT τ) = (P.net.tgt τ).mapDomain e.hom) :
    (ofIso e hl hr eT hs ht).transEquiv = eT := (rfl)

end OpenPetriIso
attribute [local simp, local grind =] OpenPetriIso.src_comm OpenPetriIso.tgt_comm

namespace OpenPetriRep

variable {X Y Z : FintypeCat.{0}}

/-- Setoid on `OpenPetriRep X Y` identifying representatives connected by an `OpenPetriIso`. -/
@[expose] def setoid (X Y : FintypeCat.{0}) : Setoid (OpenPetriRep X Y) where
  r P Q := Nonempty (OpenPetriIso P Q)
  iseqv := ⟨fun P ↦ ⟨OpenPetriIso.refl P⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩

@[simp, grind =] theorem setoid_rel_iff (P Q : OpenPetriRep X Y) :
    (setoid X Y).r P Q ↔ Nonempty (OpenPetriIso P Q) := Iff.rfl

/-- Identity open Petri net representative on `X`, with identity cospan and `PetriNet.empty X`. -/
@[expose] def id (X : FintypeCat.{0}) : OpenPetriRep X X := ⟨CospanRep.id X, PetriNet.empty X⟩
theorem id_def (X : FintypeCat.{0}) : id X = ⟨CospanRep.id X, PetriNet.empty X⟩ := rfl
@[simp, grind =] theorem id_cospan (X : FintypeCat.{0}) : (id X).cospan = CospanRep.id X := rfl
@[simp, grind =] theorem id_net (X : FintypeCat.{0}) : (id X).net = PetriNet.empty X := rfl

/-- Pushout composition `P.comp Q` of open Petri net representatives. -/
@[expose] noncomputable def comp (P : OpenPetriRep X Y) (Q : OpenPetriRep Y Z) :
    OpenPetriRep X Z where
  cospan := P.cospan.comp Q.cospan
  net :=
    { transitions := FintypeCat.of (P.net.transitions ⊕ Q.net.transitions)
      src := Sum.elim (fun τ ↦ (P.net.mapSpecies (pushoutInl P.cospan.inr Q.cospan.inl)).src τ)
        (fun τ ↦ (Q.net.mapSpecies (pushoutInr P.cospan.inr Q.cospan.inl)).src τ)
      tgt := Sum.elim (fun τ ↦ (P.net.mapSpecies (pushoutInl P.cospan.inr Q.cospan.inl)).tgt τ)
        (fun τ ↦ (Q.net.mapSpecies (pushoutInr P.cospan.inr Q.cospan.inl)).tgt τ) }

@[simp, grind =] theorem comp_cospan (P : OpenPetriRep X Y) (Q : OpenPetriRep Y Z) :
    (P.comp Q).cospan = P.cospan.comp Q.cospan := rfl
@[simp, grind =] theorem comp_net_transitions (P : OpenPetriRep X Y) (Q : OpenPetriRep Y Z) :
    (P.comp Q).net.transitions = FintypeCat.of (P.net.transitions ⊕ Q.net.transitions) := rfl
@[simp, grind =] theorem comp_net_src_map_inl (P : OpenPetriRep X Y) (Q : OpenPetriRep Y Z)
    (τ : P.net.transitions) : (P.comp Q).net.src (Sum.inl τ) =
      (P.net.src τ).mapDomain (pushoutInl P.cospan.inr Q.cospan.inl) := rfl
@[simp, grind =] theorem comp_net_src_map_inr (P : OpenPetriRep X Y) (Q : OpenPetriRep Y Z)
    (τ : Q.net.transitions) : (P.comp Q).net.src (Sum.inr τ) =
      (Q.net.src τ).mapDomain (pushoutInr P.cospan.inr Q.cospan.inl) := rfl
@[simp, grind =] theorem comp_net_tgt_map_inl (P : OpenPetriRep X Y) (Q : OpenPetriRep Y Z)
    (τ : P.net.transitions) : (P.comp Q).net.tgt (Sum.inl τ) =
      (P.net.tgt τ).mapDomain (pushoutInl P.cospan.inr Q.cospan.inl) := rfl
@[simp, grind =] theorem comp_net_tgt_map_inr (P : OpenPetriRep X Y) (Q : OpenPetriRep Y Z)
    (τ : Q.net.transitions) : (P.comp Q).net.tgt (Sum.inr τ) =
      (Q.net.tgt τ).mapDomain (pushoutInr P.cospan.inr Q.cospan.inl) := rfl

/-- Explicit fiber-sum source formula for left-factor transitions in `P.comp Q`. -/
theorem comp_net_src_inl (P : OpenPetriRep X Y) (Q : OpenPetriRep Y Z) [Fintype P.cospan.apex]
    [DecidableEq (pushoutObj P.cospan.inr Q.cospan.inl)] (τ : P.net.transitions)
    (σbar : pushoutObj P.cospan.inr Q.cospan.inl) : (P.comp Q).net.src (Sum.inl τ) σbar =
      ∑ σ : P.cospan.apex with pushoutInl P.cospan.inr Q.cospan.inl σ = σbar, P.net.src τ σ :=
  PetriNet.mapSpecies_src_apply_eq_sum _ P.net τ σbar

/-- Explicit fiber-sum source formula for right-factor transitions in `P.comp Q`. -/
theorem comp_net_src_inr (P : OpenPetriRep X Y) (Q : OpenPetriRep Y Z) [Fintype Q.cospan.apex]
    [DecidableEq (pushoutObj P.cospan.inr Q.cospan.inl)] (τ : Q.net.transitions)
    (σbar : pushoutObj P.cospan.inr Q.cospan.inl) : (P.comp Q).net.src (Sum.inr τ) σbar =
      ∑ σ' : Q.cospan.apex with pushoutInr P.cospan.inr Q.cospan.inl σ' = σbar, Q.net.src τ σ' :=
  PetriNet.mapSpecies_src_apply_eq_sum _ Q.net τ σbar

/-- Explicit fiber-sum target formula for left-factor transitions in `P.comp Q`. -/
theorem comp_net_tgt_inl (P : OpenPetriRep X Y) (Q : OpenPetriRep Y Z) [Fintype P.cospan.apex]
    [DecidableEq (pushoutObj P.cospan.inr Q.cospan.inl)] (τ : P.net.transitions)
    (σbar : pushoutObj P.cospan.inr Q.cospan.inl) : (P.comp Q).net.tgt (Sum.inl τ) σbar =
      ∑ σ : P.cospan.apex with pushoutInl P.cospan.inr Q.cospan.inl σ = σbar, P.net.tgt τ σ :=
  PetriNet.mapSpecies_tgt_apply_eq_sum _ P.net τ σbar

/-- Explicit fiber-sum target formula for right-factor transitions in `P.comp Q`. -/
theorem comp_net_tgt_inr (P : OpenPetriRep X Y) (Q : OpenPetriRep Y Z) [Fintype Q.cospan.apex]
    [DecidableEq (pushoutObj P.cospan.inr Q.cospan.inl)] (τ : Q.net.transitions)
    (σbar : pushoutObj P.cospan.inr Q.cospan.inl) : (P.comp Q).net.tgt (Sum.inr τ) σbar =
      ∑ σ' : Q.cospan.apex with pushoutInr P.cospan.inr Q.cospan.inl σ' = σbar, Q.net.tgt τ σ' :=
  PetriNet.mapSpecies_tgt_apply_eq_sum _ Q.net τ σbar

private lemma sum_mapDomain_nat {α β : Type*} (v : α →₀ ℕ) (f : α → β) :
    (v.mapDomain f).sum (fun _ n ↦ n) = v.sum (fun _ n ↦ n) :=
  Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

@[simp, grind =] theorem comp_inputArcs_inl (P : OpenPetriRep X Y) (Q : OpenPetriRep Y Z)
    (τ : P.net.transitions) : (P.comp Q).net.inputArcs (Sum.inl τ) = P.net.inputArcs τ :=
  (PetriNet.inputArcs_def _ _).trans ((sum_mapDomain_nat _ _).trans
    (PetriNet.inputArcs_def P.net τ).symm)
@[simp, grind =] theorem comp_inputArcs_inr (P : OpenPetriRep X Y) (Q : OpenPetriRep Y Z)
    (τ : Q.net.transitions) : (P.comp Q).net.inputArcs (Sum.inr τ) = Q.net.inputArcs τ :=
  (PetriNet.inputArcs_def _ _).trans ((sum_mapDomain_nat _ _).trans
    (PetriNet.inputArcs_def Q.net τ).symm)
@[simp, grind =] theorem comp_outputArcs_inl (P : OpenPetriRep X Y) (Q : OpenPetriRep Y Z)
    (τ : P.net.transitions) : (P.comp Q).net.outputArcs (Sum.inl τ) = P.net.outputArcs τ :=
  (PetriNet.outputArcs_def _ _).trans ((sum_mapDomain_nat _ _).trans
    (PetriNet.outputArcs_def P.net τ).symm)
@[simp, grind =] theorem comp_outputArcs_inr (P : OpenPetriRep X Y) (Q : OpenPetriRep Y Z)
    (τ : Q.net.transitions) : (P.comp Q).net.outputArcs (Sum.inr τ) = Q.net.outputArcs τ :=
  (PetriNet.outputArcs_def _ _).trans ((sum_mapDomain_nat _ _).trans
    (PetriNet.outputArcs_def Q.net τ).symm)

/-- Disjoint union of two open Petri net representatives. -/
@[expose] noncomputable def sum {X₁ Y₁ X₂ Y₂ : FintypeCat.{0}} (P : OpenPetriRep X₁ Y₁)
    (Q : OpenPetriRep X₂ Y₂) :
    OpenPetriRep (FintypeCat.of (X₁ ⊕ X₂)) (FintypeCat.of (Y₁ ⊕ Y₂)) :=
  ⟨P.cospan.sum Q.cospan, P.net.sum Q.net⟩

@[simp, grind =] theorem sum_cospan {X₁ Y₁ X₂ Y₂ : FintypeCat.{0}} (P : OpenPetriRep X₁ Y₁)
    (Q : OpenPetriRep X₂ Y₂) : (P.sum Q).cospan = P.cospan.sum Q.cospan := rfl
@[simp, grind =] theorem sum_net {X₁ Y₁ X₂ Y₂ : FintypeCat.{0}} (P : OpenPetriRep X₁ Y₁)
    (Q : OpenPetriRep X₂ Y₂) : (P.sum Q).net = P.net.sum Q.net := rfl

/-- Transitionless open Petri net representative decorating a cospan `c` with `PetriNet.empty`. -/
@[expose] def ofCospan (c : CospanRep X Y) : OpenPetriRep X Y := ⟨c, PetriNet.empty c.apex⟩
@[simp, grind =] theorem ofCospan_cospan (c : CospanRep X Y) : (ofCospan c).cospan = c := rfl
@[simp, grind =] theorem ofCospan_net (c : CospanRep X Y) :
    (ofCospan c).net = PetriNet.empty c.apex := rfl

/-- Predicate on `OpenPetriRep X Y` asserting that both cospan legs are injective. -/
def IsMonic (P : OpenPetriRep X Y) : Prop := P.cospan.IsMonic
@[simp, grind =] theorem isMonic_iff (P : OpenPetriRep X Y) :
    P.IsMonic ↔ Function.Injective P.cospan.inl ∧ Function.Injective P.cospan.inr :=
  CospanRep.isMonic_iff P.cospan

/-- Predicate on `OpenPetriRep X Y` asserting that the decorating Petri net has no transitions. -/
def IsTransitionless (P : OpenPetriRep X Y) : Prop := IsEmpty P.net.transitions
@[simp, grind =] theorem isTransitionless_iff (P : OpenPetriRep X Y) :
    P.IsTransitionless ↔ IsEmpty P.net.transitions := Iff.rfl

/-- Composition of monic open Petri nets preserves transition body types of the left factor. -/
theorem comp_bodyType_inl_of_isMonic {P : OpenPetriRep X Y} {Q : OpenPetriRep Y Z}
    (hQ : Q.IsMonic) (τ : P.net.transitions) :
    (P.comp Q).net.bodyType (Sum.inl τ) = P.net.bodyType τ :=
  (PetriNet.bodyType_congr (comp_net_src_map_inl P Q τ) (comp_net_tgt_map_inl P Q τ)).trans
    (PetriNet.bodyType_mapSpecies_of_injective
      (pushoutInl_injective_of_injective P.cospan.inr ((isMonic_iff Q).mp hQ).1) P.net τ)

/-- Composition of monic open Petri nets preserves transition body types of the right factor. -/
theorem comp_bodyType_inr_of_isMonic {P : OpenPetriRep X Y} {Q : OpenPetriRep Y Z}
    (hP : P.IsMonic) (τ : Q.net.transitions) :
    (P.comp Q).net.bodyType (Sum.inr τ) = Q.net.bodyType τ :=
  (PetriNet.bodyType_congr (comp_net_src_map_inr P Q τ) (comp_net_tgt_map_inr P Q τ)).trans
    (PetriNet.bodyType_mapSpecies_of_injective
      (pushoutInr_injective_of_injective ((isMonic_iff P).mp hP).2 Q.cospan.inl) Q.net τ)

end OpenPetriRep

private lemma mapDomain_comp_comm {α β γ δ : Type*} (v : α →₀ ℕ) (f₁ : α → β) (g₁ : β → δ)
    (f₂ : α → γ) (g₂ : γ → δ) (heq : ∀ x, g₁ (f₁ x) = g₂ (f₂ x)) :
    (v.mapDomain f₁).mapDomain g₁ = (v.mapDomain f₂).mapDomain g₂ := by
  rw [← Finsupp.mapDomain_fun_comp, ← Finsupp.mapDomain_fun_comp]
  exact congrArg v.mapDomain (funext heq)

private lemma mapDomain_two_eq_three {α β₁ β₂ γ δ : Type*} (v : α →₀ ℕ) (f₁ : α → β₁)
    (f₂ : β₁ → δ) (g₁ : α → β₂) (g₂ : β₂ → γ) (g₃ : γ → δ)
    (heq : ∀ x, g₃ (g₂ (g₁ x)) = f₂ (f₁ x)) :
    (v.mapDomain f₁).mapDomain f₂ = ((v.mapDomain g₁).mapDomain g₂).mapDomain g₃ := by
  rw [← Finsupp.mapDomain_fun_comp, ← Finsupp.mapDomain_fun_comp, ← Finsupp.mapDomain_fun_comp]
  exact congrArg v.mapDomain (funext fun x ↦ (heq x).symm)

private lemma mapDomain_comp_two {α β γ δ : Type*} (v : α →₀ ℕ) (f₁ : α → β) (f₂ : β → γ)
    (f₃ : γ → δ) {g : α → δ} (heq : ∀ x, f₃ (f₂ (f₁ x)) = g x) :
    ((v.mapDomain f₁).mapDomain f₂).mapDomain f₃ = v.mapDomain g := by
  rw [← Finsupp.mapDomain_fun_comp, ← Finsupp.mapDomain_fun_comp]
  exact congrArg v.mapDomain (funext heq)

private lemma mapDomain_comp_id {α β : Type*} (v : α →₀ ℕ) (f : α → β) (g : β → α)
    (heq : ∀ x, g (f x) = x) : (v.mapDomain f).mapDomain g = v := by
  rw [← Finsupp.mapDomain_fun_comp]
  exact (congrArg v.mapDomain (funext heq)).trans Finsupp.mapDomain_id

private def emptyOpenPetriIso {X Y : FintypeCat.{0}} {P Q : OpenPetriRep X Y}
    (hc : CospanIso P.cospan Q.cospan)
    (hP : IsEmpty P.net.transitions) (hQ : IsEmpty Q.net.transitions) :
    OpenPetriIso P Q where
  cospanIso := hc
  transEquiv := @Equiv.equivOfIsEmpty P.net.transitions Q.net.transitions hP hQ
  src_comm τ := hP.elim τ
  tgt_comm τ := hP.elim τ

private lemma isEmpty_ofCospan_sum {X₁ Y₁ X₂ Y₂ : FintypeCat.{0}} (c : CospanRep X₁ Y₁)
    (d : CospanRep X₂ Y₂) :
    IsEmpty ((OpenPetriRep.ofCospan c).sum (OpenPetriRep.ofCospan d)).net.transitions := by
  rw [OpenPetriRep.sum_net, PetriNet.sum_transitions, OpenPetriRep.ofCospan_net,
    OpenPetriRep.ofCospan_net, PetriNet.empty_transitions]
  exact instIsEmptySum

private lemma isEmpty_comp_ofCospan {X Y Z : FintypeCat.{0}} (c₁ : CospanRep X Y)
    (c₂ : CospanRep Y Z) :
    IsEmpty ((OpenPetriRep.ofCospan c₁).comp (OpenPetriRep.ofCospan c₂)).net.transitions := by
  rw [OpenPetriRep.comp_net_transitions, OpenPetriRep.ofCospan_net, OpenPetriRep.ofCospan_net,
    PetriNet.empty_transitions]
  exact instIsEmptySum

private lemma card_subtype_sum {T₁ T₂ : Type*} [Finite T₁] [Finite T₂] (p : T₁ ⊕ T₂ → Prop)
    (p₁ : T₁ → Prop) (p₂ : T₂ → Prop)
    (h₁ : ∀ x, p (Sum.inl x) ↔ p₁ x) (h₂ : ∀ y, p (Sum.inr y) ↔ p₂ y) :
    Nat.card { z : T₁ ⊕ T₂ // p z } =
      Nat.card { x : T₁ // p₁ x } + Nat.card { y : T₂ // p₂ y } := by
  let e : { z : T₁ ⊕ T₂ // p z } ≃ { x : T₁ // p₁ x } ⊕ { y : T₂ // p₂ y } :=
    { toFun := fun ⟨z, hz⟩ ↦ match z with
        | Sum.inl x => Sum.inl ⟨x, (h₁ x).mp hz⟩
        | Sum.inr y => Sum.inr ⟨y, (h₂ y).mp hz⟩
      invFun := Sum.elim (fun ⟨x, hx⟩ ↦ ⟨Sum.inl x, (h₁ x).mpr hx⟩)
        (fun ⟨y, hy⟩ ↦ ⟨Sum.inr y, (h₂ y).mpr hy⟩)
      left_inv := fun ⟨z, _⟩ ↦ by rcases z with _ | _ <;> rfl
      right_inv := fun s ↦ by rcases s with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl }
  rw [Nat.card_congr e, Nat.card_sum]

private def pushoutMap {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : FintypeCat.{0}}
    {f₁ : Y₁ ⟶ X₁} {g₁ : Y₁ ⟶ Z₁} {f₂ : Y₂ ⟶ X₂} {g₂ : Y₂ ⟶ Z₂}
    (eY : Y₁ → Y₂) (eX : X₁ → X₂) (eZ : Z₁ → Z₂)
    (hf : ∀ y, eX (f₁ y) = f₂ (eY y)) (hg : ∀ y, eZ (g₁ y) = g₂ (eY y)) :
    PushoutType f₁ g₁ → PushoutType f₂ g₂ :=
  Quot.lift (Sum.elim (fun x ↦ Quot.mk _ (Sum.inl (eX x)))
    (fun z ↦ Quot.mk _ (Sum.inr (eZ z)))) <| by
    rintro _ _ ⟨y, rfl, rfl⟩
    change Quot.mk _ (Sum.inl (eX (f₁ y))) = Quot.mk _ (Sum.inr (eZ (g₁ y)))
    rw [hf, hg]; exact pushout_sound f₂ g₂ (eY y)

private lemma pushoutMap_inl {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : FintypeCat.{0}}
    {f₁ : Y₁ ⟶ X₁} {g₁ : Y₁ ⟶ Z₁} {f₂ : Y₂ ⟶ X₂} {g₂ : Y₂ ⟶ Z₂}
    (eY : Y₁ → Y₂) (eX : X₁ → X₂) (eZ : Z₁ → Z₂) (hf hg) (x : X₁) :
    pushoutMap (f₁ := f₁) (g₁ := g₁) (f₂ := f₂) (g₂ := g₂) eY eX eZ hf hg
      (pushoutInl f₁ g₁ x) = pushoutInl f₂ g₂ (eX x) := by
  rw [pushoutInl_apply, pushoutInl_apply]; rfl

private lemma pushoutMap_inr {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : FintypeCat.{0}}
    {f₁ : Y₁ ⟶ X₁} {g₁ : Y₁ ⟶ Z₁} {f₂ : Y₂ ⟶ X₂} {g₂ : Y₂ ⟶ Z₂}
    (eY : Y₁ → Y₂) (eX : X₁ → X₂) (eZ : Z₁ → Z₂) (hf hg) (z : Z₁) :
    pushoutMap (f₁ := f₁) (g₁ := g₁) (f₂ := f₂) (g₂ := g₂) eY eX eZ hf hg
      (pushoutInr f₁ g₁ z) = pushoutInr f₂ g₂ (eZ z) := by
  rw [pushoutInr_apply, pushoutInr_apply]; rfl

private noncomputable def assocEquiv {W X Y Z : FintypeCat.{0}} (P : CospanRep W X)
    (Q : CospanRep X Y) (R : CospanRep Y Z) :
    PushoutType (P.comp Q).inr R.inl ≃ PushoutType P.inr (Q.comp R).inl :=
  let fwd₁ : (P.comp Q).apex → PushoutType P.inr (Q.comp R).inl :=
    Quot.lift (Sum.elim (fun p : P.apex ↦ (Quot.mk _ (Sum.inl p) : PushoutType _ _))
      (fun q : Q.apex ↦ Quot.mk _ (Sum.inr (Quot.mk _ (Sum.inl q))))) <| by
      rintro _ _ ⟨x, rfl, rfl⟩
      exact (pushout_sound P.inr (Q.comp R).inl x).trans
        (congrArg (fun t : (Q.comp R).apex ↦ (Quot.mk _ (Sum.inr t) : PushoutType _ _))
          (pushoutInl_apply Q.inr R.inl (Q.inl x)))
  let bwd₁ : (Q.comp R).apex → PushoutType (P.comp Q).inr R.inl :=
    Quot.lift (Sum.elim (fun q : Q.apex ↦
        (Quot.mk _ (Sum.inl (Quot.mk _ (Sum.inr q))) : PushoutType _ _))
      (fun z : R.apex ↦ Quot.mk _ (Sum.inr z))) <| by
      rintro _ _ ⟨y, rfl, rfl⟩
      exact (congrArg (fun t : (P.comp Q).apex ↦ (Quot.mk _ (Sum.inl t) : PushoutType _ _))
          (pushoutInr_apply P.inr Q.inl (Q.inr y)).symm).trans
        (pushout_sound (P.comp Q).inr R.inl y)
  { toFun := Quot.lift (Sum.elim fwd₁ fun z ↦ Quot.mk _ (Sum.inr (Quot.mk _ (Sum.inr z)))) <| by
      rintro _ _ ⟨y, rfl, rfl⟩
      change Quot.lift _ _ (pushoutInr P.inr Q.inl (Q.inr y)) =
        Quot.mk _ (Sum.inr (Quot.mk _ (Sum.inr (R.inl y))))
      rw [pushoutInr_apply]
      exact congrArg (fun t : PushoutType Q.inr R.inl ↦
        (Quot.mk _ (Sum.inr t) : PushoutType P.inr (Q.comp R).inl)) (pushout_sound Q.inr R.inl y)
    invFun :=
      Quot.lift (Sum.elim (fun p ↦ Quot.mk _ (Sum.inl (Quot.mk _ (Sum.inl p)))) bwd₁) <| by
        rintro _ _ ⟨x, rfl, rfl⟩
        change Quot.mk _ (Sum.inl (Quot.mk _ (Sum.inl (P.inr x)))) =
          Quot.lift _ _ (pushoutInl Q.inr R.inl (Q.inl x))
        rw [pushoutInl_apply]
        exact congrArg (fun t : PushoutType P.inr Q.inl ↦
          (Quot.mk _ (Sum.inl t) : PushoutType (P.comp Q).inr R.inl))
          (pushout_sound P.inr Q.inl x)
    left_inv q := by
      induction q using Quot.ind with
      | _ s => rcases s with pq | _
               · induction pq using Quot.ind with | _ t => rcases t with _ | _ <;> rfl
               · rfl
    right_inv q := by
      induction q using Quot.ind with
      | _ s => rcases s with _ | qr
               · rfl
               · induction qr using Quot.ind with | _ t => rcases t with _ | _ <;> rfl }

private lemma assocEquiv_inl_inl {W X Y Z : FintypeCat.{0}} (P : CospanRep W X)
    (Q : CospanRep X Y) (R : CospanRep Y Z) (p : P.apex) :
    assocEquiv P Q R (pushoutInl _ _ (pushoutInl P.inr Q.inl p : (P.comp Q).apex)) =
      pushoutInl _ _ p :=
  (congrArg (assocEquiv P Q R) (pushoutInl_apply (P.comp Q).inr R.inl
      (pushoutInl P.inr Q.inl p : (P.comp Q).apex))).trans
    ((congrArg (fun x : (P.comp Q).apex ↦ assocEquiv P Q R (Quot.mk _ (Sum.inl x)))
      (pushoutInl_apply P.inr Q.inl p)).trans (pushoutInl_apply P.inr (Q.comp R).inl p).symm)

private lemma assocEquiv_inl_inr {W X Y Z : FintypeCat.{0}} (P : CospanRep W X)
    (Q : CospanRep X Y) (R : CospanRep Y Z) (q : Q.apex) :
    assocEquiv P Q R (pushoutInl _ _ (pushoutInr P.inr Q.inl q : (P.comp Q).apex)) =
      pushoutInr _ _ (pushoutInl Q.inr R.inl q : (Q.comp R).apex) :=
  (congrArg (assocEquiv P Q R) (pushoutInl_apply (P.comp Q).inr R.inl
      (pushoutInr P.inr Q.inl q : (P.comp Q).apex))).trans
    ((congrArg (fun x : (P.comp Q).apex ↦ assocEquiv P Q R (Quot.mk _ (Sum.inl x)))
      (pushoutInr_apply P.inr Q.inl q)).trans
    ((congrArg (fun t : (Q.comp R).apex ↦
        (Quot.mk _ (Sum.inr t) : PushoutType P.inr (Q.comp R).inl))
      (pushoutInl_apply Q.inr R.inl q).symm).trans
    (pushoutInr_apply P.inr (Q.comp R).inl (pushoutInl Q.inr R.inl q)).symm))

private lemma assocEquiv_inr {W X Y Z : FintypeCat.{0}} (P : CospanRep W X)
    (Q : CospanRep X Y) (R : CospanRep Y Z) (z : R.apex) :
    assocEquiv P Q R (pushoutInr _ _ z) =
      pushoutInr _ _ (pushoutInr Q.inr R.inl z : (Q.comp R).apex) :=
  (congrArg (assocEquiv P Q R) (pushoutInr_apply (P.comp Q).inr R.inl z)).trans
    ((congrArg (fun t : (Q.comp R).apex ↦
        (Quot.mk _ (Sum.inr t) : PushoutType P.inr (Q.comp R).inl))
      (pushoutInr_apply Q.inr R.inl z).symm).trans
    (pushoutInr_apply P.inr (Q.comp R).inl (pushoutInr Q.inr R.inl z)).symm)

private def sumSumSumCommEquiv {A B C D : Type*} : (A ⊕ B) ⊕ (C ⊕ D) ≃ (A ⊕ C) ⊕ (B ⊕ D) where
  toFun := Sum.elim (Sum.elim (fun a ↦ Sum.inl (Sum.inl a)) (fun b ↦ Sum.inr (Sum.inl b)))
    (Sum.elim (fun c ↦ Sum.inl (Sum.inr c)) (fun d ↦ Sum.inr (Sum.inr d)))
  invFun := Sum.elim (Sum.elim (fun a ↦ Sum.inl (Sum.inl a)) (fun c ↦ Sum.inr (Sum.inl c)))
    (Sum.elim (fun b ↦ Sum.inl (Sum.inr b)) (fun d ↦ Sum.inr (Sum.inr d)))
  left_inv x := by rcases x with (_ | _) | (_ | _) <;> rfl
  right_inv x := by rcases x with (_ | _) | (_ | _) <;> rfl

private noncomputable def sumCompEquiv {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : FintypeCat.{0}}
    (P₁ : CospanRep X₁ Y₁) (P₂ : CospanRep X₂ Y₂) (Q₁ : CospanRep Y₁ Z₁) (Q₂ : CospanRep Y₂ Z₂) :
    PushoutType (P₁.sum P₂).inr (Q₁.sum Q₂).inl ≃
      PushoutType P₁.inr Q₁.inl ⊕ PushoutType P₂.inr Q₂.inl :=
  let bwd₁ : PushoutType P₁.inr Q₁.inl → PushoutType (P₁.sum P₂).inr (Q₁.sum Q₂).inl :=
    Quot.lift (Sum.elim (fun a₁ ↦ Quot.mk _ (Sum.inl (Sum.inl a₁)))
      (fun b₁ ↦ Quot.mk _ (Sum.inr (Sum.inl b₁)))) <| by
      rintro _ _ ⟨y₁, rfl, rfl⟩
      exact pushout_sound (P₁.sum P₂).inr (Q₁.sum Q₂).inl (Sum.inl y₁)
  let bwd₂ : PushoutType P₂.inr Q₂.inl → PushoutType (P₁.sum P₂).inr (Q₁.sum Q₂).inl :=
    Quot.lift (Sum.elim (fun a₂ ↦ Quot.mk _ (Sum.inl (Sum.inr a₂)))
      (fun b₂ ↦ Quot.mk _ (Sum.inr (Sum.inr b₂)))) <| by
      rintro _ _ ⟨y₂, rfl, rfl⟩
      exact pushout_sound (P₁.sum P₂).inr (Q₁.sum Q₂).inl (Sum.inr y₂)
  { toFun := Quot.lift (Sum.elim
      (Sum.map (fun a₁ ↦ Quot.mk _ (Sum.inl a₁)) (fun a₂ ↦ Quot.mk _ (Sum.inl a₂)))
      (Sum.map (fun b₁ ↦ Quot.mk _ (Sum.inr b₁)) (fun b₂ ↦ Quot.mk _ (Sum.inr b₂)))) <| by
      rintro _ _ ⟨y₁ | y₂, rfl, rfl⟩
      · exact congrArg Sum.inl (pushout_sound P₁.inr Q₁.inl y₁)
      · exact congrArg Sum.inr (pushout_sound P₂.inr Q₂.inl y₂)
    invFun := Sum.elim bwd₁ bwd₂
    left_inv q := by
      induction q using Quot.ind with | _ s => rcases s with (_ | _) | (_ | _) <;> rfl
    right_inv q := by
      rcases q with q₁ | q₂
      · induction q₁ using Quot.ind with | _ s => rcases s with _ | _ <;> rfl
      · induction q₂ using Quot.ind with | _ s => rcases s with _ | _ <;> rfl }

private lemma sumCompEquiv_inl_inl {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : FintypeCat.{0}} (P₁ : CospanRep X₁ Y₁)
    (P₂ : CospanRep X₂ Y₂) (Q₁ : CospanRep Y₁ Z₁) (Q₂ : CospanRep Y₂ Z₂) (a : P₁.apex) :
    sumCompEquiv P₁ P₂ Q₁ Q₂ (pushoutInl _ _ (Sum.inl a : (P₁.sum P₂).apex)) =
      Sum.inl (pushoutInl _ _ a) := by
  let s : (P₁.sum P₂).apex := Sum.inl a
  change sumCompEquiv P₁ P₂ Q₁ Q₂ (pushoutInl _ _ s) = Sum.inl (pushoutInl _ _ a)
  rw [pushoutInl_apply, pushoutInl_apply]; rfl

private lemma sumCompEquiv_inl_inr {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : FintypeCat.{0}} (P₁ : CospanRep X₁ Y₁)
    (P₂ : CospanRep X₂ Y₂) (Q₁ : CospanRep Y₁ Z₁) (Q₂ : CospanRep Y₂ Z₂) (a : P₂.apex) :
    sumCompEquiv P₁ P₂ Q₁ Q₂ (pushoutInl _ _ (Sum.inr a : (P₁.sum P₂).apex)) =
      Sum.inr (pushoutInl _ _ a) := by
  let s : (P₁.sum P₂).apex := Sum.inr a
  change sumCompEquiv P₁ P₂ Q₁ Q₂ (pushoutInl _ _ s) = Sum.inr (pushoutInl _ _ a)
  rw [pushoutInl_apply, pushoutInl_apply]; rfl

private lemma sumCompEquiv_inr_inl {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : FintypeCat.{0}} (P₁ : CospanRep X₁ Y₁)
    (P₂ : CospanRep X₂ Y₂) (Q₁ : CospanRep Y₁ Z₁) (Q₂ : CospanRep Y₂ Z₂) (b : Q₁.apex) :
    sumCompEquiv P₁ P₂ Q₁ Q₂ (pushoutInr _ _ (Sum.inl b : (Q₁.sum Q₂).apex)) =
      Sum.inl (pushoutInr _ _ b) := by
  let s : (Q₁.sum Q₂).apex := Sum.inl b
  change sumCompEquiv P₁ P₂ Q₁ Q₂ (pushoutInr _ _ s) = Sum.inl (pushoutInr _ _ b)
  rw [pushoutInr_apply, pushoutInr_apply]; rfl

private lemma sumCompEquiv_inr_inr {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : FintypeCat.{0}} (P₁ : CospanRep X₁ Y₁)
    (P₂ : CospanRep X₂ Y₂) (Q₁ : CospanRep Y₁ Z₁) (Q₂ : CospanRep Y₂ Z₂) (b : Q₂.apex) :
    sumCompEquiv P₁ P₂ Q₁ Q₂ (pushoutInr _ _ (Sum.inr b : (Q₁.sum Q₂).apex)) =
      Sum.inr (pushoutInr _ _ b) := by
  let s : (Q₁.sum Q₂).apex := Sum.inr b
  change sumCompEquiv P₁ P₂ Q₁ Q₂ (pushoutInr _ _ s) = Sum.inr (pushoutInr _ _ b)
  rw [pushoutInr_apply, pushoutInr_apply]; rfl

namespace OpenPetriIso

private lemma comp_map_comm {X Y Z : FintypeCat.{0}} {P₁ P₂ : OpenPetriRep X Y}
    {Q₁ Q₂ : OpenPetriRep Y Z} {eA : P₁.cospan.apex ≃ P₂.cospan.apex}
    {eB : Q₁.cospan.apex ≃ Q₂.cospan.apex}
    (fwd : PushoutType P₁.cospan.inr Q₁.cospan.inl → PushoutType P₂.cospan.inr Q₂.cospan.inl)
    (hL : ∀ a, fwd (pushoutInl P₁.cospan.inr Q₁.cospan.inl a) =
      pushoutInl P₂.cospan.inr Q₂.cospan.inl (eA a))
    (hR : ∀ b, fwd (pushoutInr P₁.cospan.inr Q₁.cospan.inl b) =
      pushoutInr P₂.cospan.inr Q₂.cospan.inl (eB b))
    {e₁ : P₁.net.transitions ≃ P₂.net.transitions} {e₂ : Q₁.net.transitions ≃ Q₂.net.transitions}
    {s₁ : P₁.net.transitions → P₁.cospan.apex →₀ ℕ}
    {s₂ : P₂.net.transitions → P₂.cospan.apex →₀ ℕ}
    {t₁ : Q₁.net.transitions → Q₁.cospan.apex →₀ ℕ}
    {t₂ : Q₂.net.transitions → Q₂.cospan.apex →₀ ℕ}
    (hs : ∀ τ, s₂ (e₁ τ) = (s₁ τ).mapDomain eA) (ht : ∀ τ, t₂ (e₂ τ) = (t₁ τ).mapDomain eB)
    (τ : P₁.net.transitions ⊕ Q₁.net.transitions) :
    Sum.elim (fun τ ↦ (s₂ τ).mapDomain (pushoutInl P₂.cospan.inr Q₂.cospan.inl))
      (fun τ ↦ (t₂ τ).mapDomain (pushoutInr P₂.cospan.inr Q₂.cospan.inl))
        (Equiv.sumCongr e₁ e₂ τ) =
      (Sum.elim (fun τ ↦ (s₁ τ).mapDomain (pushoutInl P₁.cospan.inr Q₁.cospan.inl))
        (fun τ ↦ (t₁ τ).mapDomain (pushoutInr P₁.cospan.inr Q₁.cospan.inl)) τ).mapDomain fwd := by
  rcases τ with τ₁ | τ₂
  · rw [Equiv.sumCongr_apply, Sum.map_inl, Sum.elim_inl, Sum.elim_inl, hs]
    exact mapDomain_comp_comm _ _ _ _ _ fun a ↦ (hL a).symm
  · rw [Equiv.sumCongr_apply, Sum.map_inr, Sum.elim_inr, Sum.elim_inr, ht]
    exact mapDomain_comp_comm _ _ _ _ _ fun b ↦ (hR b).symm

/-- Pushout composition of open Petri net representatives respects `OpenPetriIso`. -/
noncomputable def comp {X Y Z : FintypeCat.{0}} {P₁ P₂ : OpenPetriRep X Y}
    {Q₁ Q₂ : OpenPetriRep Y Z} (e₁ : OpenPetriIso P₁ P₂) (e₂ : OpenPetriIso Q₁ Q₂) :
    OpenPetriIso (P₁.comp Q₁) (P₂.comp Q₂) :=
  let fwd := pushoutMap id e₁.cospanIso.equiv e₂.cospanIso.equiv
    e₁.cospanIso.inr_comm e₂.cospanIso.inl_comm
  let bwd := pushoutMap id e₁.cospanIso.equiv.symm e₂.cospanIso.equiv.symm
    (fun y ↦ by simpa using e₁.cospanIso.symm.inr_comm y)
    (fun y ↦ by simpa using e₂.cospanIso.symm.inl_comm y)
  let eqv : PushoutType P₁.cospan.inr Q₁.cospan.inl ≃
      PushoutType P₂.cospan.inr Q₂.cospan.inl :=
    { toFun := fwd, invFun := bwd
      left_inv q := by
        induction q using Quot.ind with
        | _ s => rcases s with a | b
                 · exact congrArg (fun x ↦ Quot.mk _ (Sum.inl x))
                     (e₁.cospanIso.equiv.symm_apply_apply a)
                 · exact congrArg (fun x ↦ Quot.mk _ (Sum.inr x))
                     (e₂.cospanIso.equiv.symm_apply_apply b)
      right_inv q := by
        induction q using Quot.ind with
        | _ s => rcases s with a | b
                 · exact congrArg (fun x ↦ Quot.mk _ (Sum.inl x))
                     (e₁.cospanIso.equiv.apply_symm_apply a)
                 · exact congrArg (fun x ↦ Quot.mk _ (Sum.inr x))
                     (e₂.cospanIso.equiv.apply_symm_apply b) }
  have hL := pushoutMap_inl id e₁.cospanIso.equiv e₂.cospanIso.equiv
    e₁.cospanIso.inr_comm e₂.cospanIso.inl_comm
  have hR := pushoutMap_inr id e₁.cospanIso.equiv e₂.cospanIso.equiv
    e₁.cospanIso.inr_comm e₂.cospanIso.inl_comm
  { cospanIso :=
      { equiv := eqv
        inl_comm x := (hL (P₁.cospan.inl x)).trans (by rw [e₁.cospanIso.inl_comm]; rfl)
        inr_comm z := (hR (Q₁.cospan.inr z)).trans (by rw [e₂.cospanIso.inr_comm]; rfl) }
    transEquiv := Equiv.sumCongr e₁.transEquiv e₂.transEquiv
    src_comm τ := comp_map_comm fwd hL hR e₁.src_comm e₂.src_comm τ
    tgt_comm τ := comp_map_comm fwd hL hR e₁.tgt_comm e₂.tgt_comm τ }

private lemma idComp_pushout {X Y : FintypeCat.{0}} (P : OpenPetriRep X Y) (σ : P.cospan.apex) :
    (CospanIso.idComp P.cospan).equiv
      (pushoutInr (OpenPetriRep.id X).cospan.inr P.cospan.inl σ) = σ := by
  rw [CospanIso.idComp_equiv, pushoutInr_apply]; exact pushoutLeftIdEquiv_mk_inr _ _

/-- Left identity isomorphism `(OpenPetriRep.id X).comp P ≃ P`. -/
noncomputable def idComp {X Y : FintypeCat.{0}} (P : OpenPetriRep X Y) :
    OpenPetriIso ((OpenPetriRep.id X).comp P) P where
  cospanIso := CospanIso.idComp P.cospan
  transEquiv := Equiv.emptySum (finObj.{0} 0) P.net.transitions
  src_comm τ := by
    rcases τ with τ₀ | τ
    exacts [Fin.elim0 τ₀.down, (mapDomain_comp_id _ _ _ (idComp_pushout P)).symm]
  tgt_comm τ := by
    rcases τ with τ₀ | τ
    exacts [Fin.elim0 τ₀.down, (mapDomain_comp_id _ _ _ (idComp_pushout P)).symm]

private lemma compId_pushout {X Y : FintypeCat.{0}} (P : OpenPetriRep X Y) (σ : P.cospan.apex) :
    (CospanIso.compId P.cospan).equiv
      (pushoutInl P.cospan.inr (OpenPetriRep.id Y).cospan.inl σ) = σ := by
  rw [CospanIso.compId_equiv, pushoutInl_apply]; exact pushoutRightIdEquiv_mk_inl _ _

/-- Right identity isomorphism `P.comp (OpenPetriRep.id Y) ≃ P`. -/
noncomputable def compId {X Y : FintypeCat.{0}} (P : OpenPetriRep X Y) :
    OpenPetriIso (P.comp (OpenPetriRep.id Y)) P where
  cospanIso := CospanIso.compId P.cospan
  transEquiv := Equiv.sumEmpty P.net.transitions (finObj.{0} 0)
  src_comm τ := by
    rcases τ with τ | τ₀
    exacts [(mapDomain_comp_id _ _ _ (compId_pushout P)).symm, Fin.elim0 τ₀.down]
  tgt_comm τ := by
    rcases τ with τ | τ₀
    exacts [(mapDomain_comp_id _ _ _ (compId_pushout P)).symm, Fin.elim0 τ₀.down]

private lemma assoc_map_comm {W X Y Z : FintypeCat.{0}} (P : CospanRep W X) (Q : CospanRep X Y)
    (R : CospanRep Y Z) {T₁ T₂ T₃ : Type*} (s₁ : T₁ → P.apex →₀ ℕ) (s₂ : T₂ → Q.apex →₀ ℕ)
    (s₃ : T₃ → R.apex →₀ ℕ) (τ : (T₁ ⊕ T₂) ⊕ T₃) :
    Sum.elim (fun τ ↦ (s₁ τ).mapDomain (pushoutInl P.inr (Q.comp R).inl))
      (fun τ ↦ (Sum.elim (fun τ ↦ (s₂ τ).mapDomain (pushoutInl Q.inr R.inl))
          (fun τ ↦ (s₃ τ).mapDomain (pushoutInr Q.inr R.inl)) τ).mapDomain
        (pushoutInr P.inr (Q.comp R).inl)) (Equiv.sumAssoc T₁ T₂ T₃ τ) =
      (Sum.elim (fun τ ↦ (Sum.elim (fun τ ↦ (s₁ τ).mapDomain (pushoutInl P.inr Q.inl))
            (fun τ ↦ (s₂ τ).mapDomain (pushoutInr P.inr Q.inl)) τ).mapDomain
          (pushoutInl (P.comp Q).inr R.inl))
        (fun τ ↦ (s₃ τ).mapDomain (pushoutInr (P.comp Q).inr R.inl)) τ).mapDomain
        (assocEquiv P Q R) := by
  rcases τ with (τ₁ | τ₂) | τ₃
  · exact (mapDomain_comp_two _ _ _ _ (assocEquiv_inl_inl P Q R)).symm
  · exact mapDomain_two_eq_three _ _ _ _ _ _ (assocEquiv_inl_inr P Q R)
  · exact mapDomain_comp_comm _ _ _ _ _ fun z ↦ (assocEquiv_inr P Q R z).symm

/-- Associativity isomorphism `((P.comp Q).comp R) ≃ (P.comp (Q.comp R))`. -/
noncomputable def assoc {W X Y Z : FintypeCat.{0}} (P : OpenPetriRep W X)
    (Q : OpenPetriRep X Y) (R : OpenPetriRep Y Z) :
    OpenPetriIso ((P.comp Q).comp R) (P.comp (Q.comp R)) where
  cospanIso :=
    { equiv := assocEquiv P.cospan Q.cospan R.cospan
      inl_comm w := assocEquiv_inl_inl P.cospan Q.cospan R.cospan (P.cospan.inl w)
      inr_comm z := assocEquiv_inr P.cospan Q.cospan R.cospan (R.cospan.inr z) }
  transEquiv := Equiv.sumAssoc P.net.transitions Q.net.transitions R.net.transitions
  src_comm τ := assoc_map_comm P.cospan Q.cospan R.cospan P.net.src Q.net.src R.net.src τ
  tgt_comm τ := assoc_map_comm P.cospan Q.cospan R.cospan P.net.tgt Q.net.tgt R.net.tgt τ

private lemma sum_src_comm {X₁ Y₁ X₂ Y₂ : FintypeCat.{0}} {P₁ P₂ : OpenPetriRep X₁ Y₁}
    {Q₁ Q₂ : OpenPetriRep X₂ Y₂} (e₁ : OpenPetriIso P₁ P₂) (e₂ : OpenPetriIso Q₁ Q₂)
    (τ : P₁.net.transitions ⊕ Q₁.net.transitions) :
    (P₂.net.sum Q₂.net).src (Equiv.sumCongr e₁.transEquiv e₂.transEquiv τ) =
      ((P₁.net.sum Q₁.net).src τ).mapDomain
        (Equiv.sumCongr e₁.cospanIso.equiv e₂.cospanIso.equiv) := by
  rcases τ with τ₁ | τ₂
  · rw [Equiv.sumCongr_apply, Sum.map_inl, PetriNet.sum_src_inl, PetriNet.sum_src_inl,
      e₁.src_comm]
    exact mapDomain_comp_comm _ _ _ _ _ fun _ ↦ rfl
  · rw [Equiv.sumCongr_apply, Sum.map_inr, PetriNet.sum_src_inr, PetriNet.sum_src_inr,
      e₂.src_comm]
    exact mapDomain_comp_comm _ _ _ _ _ fun _ ↦ rfl

private lemma sum_tgt_comm {X₁ Y₁ X₂ Y₂ : FintypeCat.{0}} {P₁ P₂ : OpenPetriRep X₁ Y₁}
    {Q₁ Q₂ : OpenPetriRep X₂ Y₂} (e₁ : OpenPetriIso P₁ P₂) (e₂ : OpenPetriIso Q₁ Q₂)
    (τ : P₁.net.transitions ⊕ Q₁.net.transitions) :
    (P₂.net.sum Q₂.net).tgt (Equiv.sumCongr e₁.transEquiv e₂.transEquiv τ) =
      ((P₁.net.sum Q₁.net).tgt τ).mapDomain
        (Equiv.sumCongr e₁.cospanIso.equiv e₂.cospanIso.equiv) := by
  rcases τ with τ₁ | τ₂
  · rw [Equiv.sumCongr_apply, Sum.map_inl, PetriNet.sum_tgt_inl, PetriNet.sum_tgt_inl,
      e₁.tgt_comm]
    exact mapDomain_comp_comm _ _ _ _ _ fun _ ↦ rfl
  · rw [Equiv.sumCongr_apply, Sum.map_inr, PetriNet.sum_tgt_inr, PetriNet.sum_tgt_inr,
      e₂.tgt_comm]
    exact mapDomain_comp_comm _ _ _ _ _ fun _ ↦ rfl

/-- Disjoint union of open Petri net representatives respects `OpenPetriIso`. -/
noncomputable def sum {X₁ Y₁ X₂ Y₂ : FintypeCat.{0}} {P₁ P₂ : OpenPetriRep X₁ Y₁}
    {Q₁ Q₂ : OpenPetriRep X₂ Y₂} (e₁ : OpenPetriIso P₁ P₂) (e₂ : OpenPetriIso Q₁ Q₂) :
    OpenPetriIso (P₁.sum Q₁) (P₂.sum Q₂) where
  cospanIso := CospanIso.sum e₁.cospanIso e₂.cospanIso
  transEquiv := Equiv.sumCongr e₁.transEquiv e₂.transEquiv
  src_comm τ := by rw [CospanIso.sum_equiv]; exact sum_src_comm e₁ e₂ τ
  tgt_comm τ := by rw [CospanIso.sum_equiv]; exact sum_tgt_comm e₁ e₂ τ

private lemma sumComp_map_comm {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : FintypeCat.{0}}
    (P₁ : CospanRep X₁ Y₁) (P₂ : CospanRep X₂ Y₂) (Q₁ : CospanRep Y₁ Z₁) (Q₂ : CospanRep Y₂ Z₂)
    {T₁ T₂ T₃ T₄ : Type*} (s₁ : T₁ → P₁.apex →₀ ℕ) (s₂ : T₂ → P₂.apex →₀ ℕ)
    (s₃ : T₃ → Q₁.apex →₀ ℕ) (s₄ : T₄ → Q₂.apex →₀ ℕ) (τ : (T₁ ⊕ T₂) ⊕ (T₃ ⊕ T₄)) :
    Sum.elim (fun τ ↦ (Sum.elim (fun τ ↦ (s₁ τ).mapDomain (pushoutInl P₁.inr Q₁.inl))
          (fun τ ↦ (s₃ τ).mapDomain (pushoutInr P₁.inr Q₁.inl)) τ).mapDomain Sum.inl)
      (fun τ ↦ (Sum.elim (fun τ ↦ (s₂ τ).mapDomain (pushoutInl P₂.inr Q₂.inl))
          (fun τ ↦ (s₄ τ).mapDomain (pushoutInr P₂.inr Q₂.inl)) τ).mapDomain Sum.inr)
      (sumSumSumCommEquiv τ) =
      (Sum.elim (fun τ ↦ (Sum.elim (fun τ ↦ (s₁ τ).mapDomain Sum.inl)
            (fun τ ↦ (s₂ τ).mapDomain Sum.inr) τ).mapDomain
          (pushoutInl (P₁.sum P₂).inr (Q₁.sum Q₂).inl))
        (fun τ ↦ (Sum.elim (fun τ ↦ (s₃ τ).mapDomain Sum.inl)
            (fun τ ↦ (s₄ τ).mapDomain Sum.inr) τ).mapDomain
          (pushoutInr (P₁.sum P₂).inr (Q₁.sum Q₂).inl)) τ).mapDomain
        (sumCompEquiv P₁ P₂ Q₁ Q₂) := by
  rcases τ with (τ₁ | τ₂) | (τ₃ | τ₄)
  · exact mapDomain_two_eq_three _ _ _ _ _ _ (sumCompEquiv_inl_inl P₁ P₂ Q₁ Q₂)
  · exact mapDomain_two_eq_three _ _ _ _ _ _ (sumCompEquiv_inl_inr P₁ P₂ Q₁ Q₂)
  · exact mapDomain_two_eq_three _ _ _ _ _ _ (sumCompEquiv_inr_inl P₁ P₂ Q₁ Q₂)
  · exact mapDomain_two_eq_three _ _ _ _ _ _ (sumCompEquiv_inr_inr P₁ P₂ Q₁ Q₂)

/-- Interchange isomorphism `((P₁.sum P₂).comp (Q₁.sum Q₂)) ≃ ((P₁.comp Q₁).sum (P₂.comp Q₂))`.
-/
noncomputable def sumComp {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : FintypeCat.{0}} (P₁ : OpenPetriRep X₁ Y₁)
    (P₂ : OpenPetriRep X₂ Y₂) (Q₁ : OpenPetriRep Y₁ Z₁) (Q₂ : OpenPetriRep Y₂ Z₂) :
    OpenPetriIso ((P₁.sum P₂).comp (Q₁.sum Q₂)) ((P₁.comp Q₁).sum (P₂.comp Q₂)) where
  cospanIso :=
    { equiv := sumCompEquiv P₁.cospan P₂.cospan Q₁.cospan Q₂.cospan
      inl_comm x := by
        rcases x with x₁ | x₂
        exacts [sumCompEquiv_inl_inl P₁.cospan P₂.cospan Q₁.cospan Q₂.cospan (P₁.cospan.inl x₁),
          sumCompEquiv_inl_inr P₁.cospan P₂.cospan Q₁.cospan Q₂.cospan (P₂.cospan.inl x₂)]
      inr_comm z := by
        rcases z with z₁ | z₂
        exacts [sumCompEquiv_inr_inl P₁.cospan P₂.cospan Q₁.cospan Q₂.cospan (Q₁.cospan.inr z₁),
          sumCompEquiv_inr_inr P₁.cospan P₂.cospan Q₁.cospan Q₂.cospan (Q₂.cospan.inr z₂)] }
  transEquiv := sumSumSumCommEquiv
  src_comm τ := sumComp_map_comm P₁.cospan P₂.cospan Q₁.cospan Q₂.cospan
    P₁.net.src P₂.net.src Q₁.net.src Q₂.net.src τ
  tgt_comm τ := sumComp_map_comm P₁.cospan P₂.cospan Q₁.cospan Q₂.cospan
    P₁.net.tgt P₂.net.tgt Q₁.net.tgt Q₂.net.tgt τ

/-- Lift a `CospanIso` between cospans to an `OpenPetriIso` between transitionless open nets. -/
def ofCospanIso {X Y : FintypeCat.{0}} {c₁ c₂ : CospanRep X Y} (e : CospanIso c₁ c₂) :
    OpenPetriIso (OpenPetriRep.ofCospan c₁) (OpenPetriRep.ofCospan c₂) :=
  emptyOpenPetriIso e instIsEmptyFinObjZero instIsEmptyFinObjZero

/-- `OpenPetriIso` preserves and reflects monicity. -/
theorem isMonic_iff {X Y : FintypeCat.{0}} {P Q : OpenPetriRep X Y} (e : OpenPetriIso P Q) :
    P.IsMonic ↔ Q.IsMonic := by
  rw [OpenPetriRep.isMonic_iff, OpenPetriRep.isMonic_iff, ← CospanRep.isMonic_iff,
    ← CospanRep.isMonic_iff]
  exact CospanIso.isMonic_iff e.cospanIso

/-- `OpenPetriIso` preserves and reflects transitionlessness. -/
theorem isTransitionless_iff {X Y : FintypeCat.{0}} {P Q : OpenPetriRep X Y}
    (e : OpenPetriIso P Q) : P.IsTransitionless ↔ Q.IsTransitionless :=
  ⟨fun h ↦ @Equiv.isEmpty _ _ e.transEquiv.symm h, fun h ↦ @Equiv.isEmpty _ _ e.transEquiv h⟩

/-- `OpenPetriIso` preserves `PetriNet.countArcs`. -/
theorem countArcs_eq {X Y : FintypeCat.{0}} (m n : ℕ) {P Q : OpenPetriRep X Y}
    (e : OpenPetriIso P Q) : PetriNet.countArcs m n P.net = PetriNet.countArcs m n Q.net :=
  PetriNet.countArcs_eq_of_iso m n ⟨e.toPetriIso⟩

/-- `OpenPetriIso` preserves `PetriNet.countBodyType`. -/
theorem countBodyType_eq {X Y : FintypeCat.{0}} (β : PetriNet.BodyType)
    {P Q : OpenPetriRep X Y} (e : OpenPetriIso P Q) :
    PetriNet.countBodyType β P.net = PetriNet.countBodyType β Q.net :=
  PetriNet.countBodyType_eq_of_iso β ⟨e.toPetriIso⟩

/-- Arc-pair count is additive under composition of open Petri net representatives. -/
theorem countArcs_comp {X Y Z : FintypeCat.{0}} (m n : ℕ) (P : OpenPetriRep X Y)
    (Q : OpenPetriRep Y Z) : PetriNet.countArcs m n (P.comp Q).net =
      PetriNet.countArcs m n P.net + PetriNet.countArcs m n Q.net := by
  rw [PetriNet.countArcs_def, PetriNet.countArcs_def, PetriNet.countArcs_def]
  change Nat.card { z : P.net.transitions ⊕ Q.net.transitions //
      (P.comp Q).net.inputArcs z = m ∧ (P.comp Q).net.outputArcs z = n } = _
  exact card_subtype_sum _ _ _
    (fun τ ↦ by rw [OpenPetriRep.comp_inputArcs_inl, OpenPetriRep.comp_outputArcs_inl])
    (fun τ ↦ by rw [OpenPetriRep.comp_inputArcs_inr, OpenPetriRep.comp_outputArcs_inr])

/-- Body-type count is additive under composition of monic open Petri net representatives. -/
theorem countBodyType_comp_of_isMonic {X Y Z : FintypeCat.{0}} (β : PetriNet.BodyType)
    {P : OpenPetriRep X Y} {Q : OpenPetriRep Y Z} (hP : P.IsMonic) (hQ : Q.IsMonic) :
    PetriNet.countBodyType β (P.comp Q).net =
      PetriNet.countBodyType β P.net + PetriNet.countBodyType β Q.net := by
  rw [PetriNet.countBodyType_def, PetriNet.countBodyType_def, PetriNet.countBodyType_def]
  change Nat.card { z : P.net.transitions ⊕ Q.net.transitions //
      (P.comp Q).net.bodyType z = β } = _
  exact card_subtype_sum _ _ _
    (fun τ ↦ by rw [OpenPetriRep.comp_bodyType_inl_of_isMonic hQ τ])
    (fun τ ↦ by rw [OpenPetriRep.comp_bodyType_inr_of_isMonic hP τ])

end OpenPetriIso

end OpenPetriReps

end Papers.arxiv_2303_01643
