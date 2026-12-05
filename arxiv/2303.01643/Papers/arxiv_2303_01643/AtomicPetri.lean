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

public import Papers.arxiv_2303_01643.PetriNet

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Set.Finite.Range

/-!
# Atomic Petri Nets, Body Types, and Transition Counters

This module develops atomic Petri nets, the canonical families `pMN` (`P_{m,n}`) and `pBody`
(`P_β`), body types in `Multiset (ℕ × ℕ \ {(0, 0)})`, the 1-1 correspondence between body types
and isomorphism classes of atomic Petri nets, and isomorphism-invariant transition counters
`countArcs` and `countBodyType`.

## Main declarations

* `Papers.arxiv_2303_01643.PetriNet.IsAtomic`, `PetriNet.isAtomic_of_finFun`, `PetriNet.pMN`:
  atomic (single-transition, fully participating) Petri nets and the canonical representatives
  `P_{m,n}`.
* `PetriNet.BodyType`, `PetriNet.bodyTypeMN`, `PetriNet.bodyType`, `PetriNet.pBody`,
  `PetriNet.bodyType_bijection_atomic`: transition body types in `Multiset (ℕ × ℕ \ {(0, 0)})`,
  canonical representatives `P_β`, and the 1-1 correspondence between body types and isomorphism
  classes of atomic Petri nets.
* `PetriNet.countArcs`, `PetriNet.countBodyType`: isomorphism-invariant transition counters by
  arc-count pair `(m, n)` and by body type `β`, with finite-support and additivity APIs.

## Source correspondence

* `arXiv:2303.01643` (`02-opetri.tex`, version compiled February
  9, 2024):
  - Section 2.3 (atomic Petri nets, `P_{m,n}`): `PetriNet.IsAtomic`, `PetriNet.pMN`.
  - `\label{def:body-type}` and Remark 2.8: `PetriNet.BodyType`, `PetriNet.bodyType`,
    `PetriNet.bodyTypeMN`, `PetriNet.pBody`, `PetriNet.bodyType_bijection_atomic`,
    `PetriNet.countArcs`, `PetriNet.countBodyType`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_01643

open CategoryTheory FintypeCat PaperLib.FintypeCat

attribute [local simp, local grind =]
  PetriNet.FixedSpeciesIso.src_comm PetriNet.FixedSpeciesIso.tgt_comm
attribute [local simp, local grind =] PetriNet.Iso.src_comm PetriNet.Iso.tgt_comm
namespace PetriNet
attribute [local simp, local grind =] FixedSpeciesIso.src_comm FixedSpeciesIso.tgt_comm
attribute [local simp, local grind =] Iso.src_comm Iso.tgt_comm

/-! ### Section 3: Atomic Petri Nets and Canonical `P_{m,n}` -/

section AtomicAndPMN

/-- A Petri net is atomic when it has a unique transition and every species participates in that
transition. -/
def IsAtomic {S : FintypeCat.{0}} (P : PetriNet S) : Prop :=
  Nonempty (Unique P.transitions) ∧ ∀ (τ : P.transitions) (σ : S), P.Participates τ σ

/-- Unfolding equation for `PetriNet.IsAtomic`. -/
theorem isAtomic_def {S : FintypeCat.{0}} (P : PetriNet S) :
    P.IsAtomic ↔
      Nonempty (Unique P.transitions) ∧ ∀ (τ : P.transitions) (σ : S), P.Participates τ σ :=
  (Iff.rfl)

/-- Characterization of `IsAtomic` in terms of `Nat.card P.transitions = 1`. -/
theorem isAtomic_iff_natCard_eq_one {S : FintypeCat.{0}} (P : PetriNet S) :
    P.IsAtomic ↔
      Nat.card P.transitions = 1 ∧ ∀ (τ : P.transitions) (σ : S), P.Participates τ σ := by
  rw [isAtomic_def, Nat.card_eq_one_iff_unique]
  exact and_congr_left fun _ ↦
    ⟨fun ⟨u⟩ ↦ ⟨inferInstance, inferInstance⟩,
     fun ⟨_, ⟨τ₀⟩⟩ ↦ ⟨⟨⟨τ₀⟩, fun τ ↦ Subsingleton.elim τ τ₀⟩⟩⟩

/-- Characterization of `IsAtomic` via an explicit unique transition witness. -/
theorem isAtomic_iff_exists {S : FintypeCat.{0}} (P : PetriNet S) :
    P.IsAtomic ↔ ∃ τ₀ : P.transitions, (∀ τ, τ = τ₀) ∧ ∀ σ : S, P.Participates τ₀ σ := by
  rw [isAtomic_def]
  constructor
  · rintro ⟨⟨⟨⟨τ₀⟩, huniq⟩⟩, hp⟩; exact ⟨τ₀, huniq, hp τ₀⟩
  · rintro ⟨τ₀, huniq, hp⟩; exact ⟨⟨⟨⟨τ₀⟩, huniq⟩⟩, fun τ σ ↦ huniq τ ▸ hp σ⟩

/-- `IsAtomic` is invariant under `PetriNet.Iso`. -/
theorem Iso.isAtomic_iff {S S' : FintypeCat.{0}} {P : PetriNet S} {Q : PetriNet S'}
    (e : Iso P Q) : P.IsAtomic ↔ Q.IsAtomic := by
  rw [isAtomic_def, isAtomic_def]
  constructor
  · rintro ⟨⟨u⟩, hp⟩
    refine ⟨⟨Equiv.unique e.transEquiv.symm⟩, fun τ' σ' ↦ ?_⟩
    obtain ⟨τ, rfl⟩ := e.transEquiv.surjective τ'
    obtain ⟨σ, rfl⟩ := e.speciesEquiv.surjective σ'
    exact (e.participates_iff τ σ).mpr (hp τ σ)
  · rintro ⟨⟨u⟩, hp⟩
    refine ⟨⟨Equiv.unique e.transEquiv⟩, fun τ σ ↦ ?_⟩
    exact (e.participates_iff τ σ).mp (hp (e.transEquiv τ) (e.speciesEquiv σ))

/-- `IsAtomic` is preserved by Petri net isomorphism. -/
theorem isAtomic_iff_of_iso {S S' : FintypeCat.{0}} {P : PetriNet S} {Q : PetriNet S'}
    (h : IsIso P Q) : P.IsAtomic ↔ Q.IsAtomic := h.elim fun e ↦ e.isAtomic_iff

/-- A single-transition Petri net built from `Fin n → ℕ` source/target vectors is atomic when
every index has nonzero source or target multiplicity. -/
theorem isAtomic_of_finFun {n : ℕ} (f g : Fin n → ℕ)
    (h : ∀ i : Fin n, f i ≠ 0 ∨ g i ≠ 0) :
    ({ transitions := finObj.{0} 1, src := fun _ ↦ ofFinFun f,
       tgt := fun _ ↦ ofFinFun g } : PetriNet (finObj.{0} n)).IsAtomic := by
  rw [isAtomic_def]
  refine ⟨⟨instUniqueFinObjOne⟩, fun _ σ ↦ ?_⟩
  rw [participates_iff]
  obtain ⟨i, rfl⟩ := (finObjEquiv.{0} n).symm.surjective σ
  dsimp only
  simp only [ofFinFun_apply]
  exact h i

/-- Canonical atomic Petri net `P_{m,n}` with `m + n` species, a single transition, `m` distinct
input species (each with `1` input arc), and `n` distinct output species (each with `1` output
arc). -/
noncomputable def pMN (m n : ℕ) : PetriNet (finObj.{0} (m + n)) where
  transitions := finObj.{0} 1
  src _ := ofFinFun (Fin.addCases (fun _ ↦ 1) (fun _ ↦ 0))
  tgt _ := ofFinFun (Fin.addCases (fun _ ↦ 0) (fun _ ↦ 1))

/-- Unfolding equation for `PetriNet.pMN`. -/
theorem pMN_def (m n : ℕ) :
    pMN m n =
      ⟨finObj.{0} 1, fun _ ↦ ofFinFun (Fin.addCases (fun _ ↦ 1) (fun _ ↦ 0)),
        fun _ ↦ ofFinFun (Fin.addCases (fun _ ↦ 0) (fun _ ↦ 1))⟩ :=
  (rfl)

@[simp, grind =] theorem pMN_transitions (m n : ℕ) : (pMN m n).transitions = finObj.{0} 1 :=
  (rfl)

@[simp, grind =] theorem pMN_src (m n : ℕ) (τ : (pMN m n).transitions) :
    (pMN m n).src τ = ofFinFun (Fin.addCases (fun _ ↦ 1) (fun _ ↦ 0)) := (rfl)

@[simp, grind =] theorem pMN_tgt (m n : ℕ) (τ : (pMN m n).transitions) :
    (pMN m n).tgt τ = ofFinFun (Fin.addCases (fun _ ↦ 0) (fun _ ↦ 1)) := (rfl)

@[grind =]
theorem pMN_src_castAdd (m n : ℕ) (τ : (pMN m n).transitions) (i : Fin m) :
    (pMN m n).src τ ((finObjEquiv.{0} (m + n)).symm (Fin.castAdd n i)) = 1 := by
  rw [pMN_src, ofFinFun_apply]; simp

@[grind =]
theorem pMN_src_natAdd (m n : ℕ) (τ : (pMN m n).transitions) (j : Fin n) :
    (pMN m n).src τ ((finObjEquiv.{0} (m + n)).symm (Fin.natAdd m j)) = 0 := by
  rw [pMN_src, ofFinFun_apply]; simp

@[grind =]
theorem pMN_tgt_castAdd (m n : ℕ) (τ : (pMN m n).transitions) (i : Fin m) :
    (pMN m n).tgt τ ((finObjEquiv.{0} (m + n)).symm (Fin.castAdd n i)) = 0 := by
  rw [pMN_tgt, ofFinFun_apply]; simp

@[grind =]
theorem pMN_tgt_natAdd (m n : ℕ) (τ : (pMN m n).transitions) (j : Fin n) :
    (pMN m n).tgt τ ((finObjEquiv.{0} (m + n)).symm (Fin.natAdd m j)) = 1 := by
  rw [pMN_tgt, ofFinFun_apply]; simp

/-- Every species in `P_{m,n}` has at most one input arc. -/
theorem pMN_src_le_one (m n : ℕ) (τ : (pMN m n).transitions) (k : finObj.{0} (m + n)) :
    (pMN m n).src τ k ≤ 1 := by
  obtain ⟨i, rfl⟩ := (finObjEquiv.{0} (m + n)).symm.surjective k
  induction i using Fin.addCases with
  | left j => rw [pMN_src_castAdd]
  | right j => rw [pMN_src_natAdd]; omega

/-- Every species in `P_{m,n}` has at most one output arc. -/
theorem pMN_tgt_le_one (m n : ℕ) (τ : (pMN m n).transitions) (k : finObj.{0} (m + n)) :
    (pMN m n).tgt τ k ≤ 1 := by
  obtain ⟨i, rfl⟩ := (finObjEquiv.{0} (m + n)).symm.surjective k
  induction i using Fin.addCases with
  | left j => rw [pMN_tgt_castAdd]; omega
  | right j => rw [pMN_tgt_natAdd]

/-- No species in `P_{m,n}` is both an input species and an output species. -/
theorem pMN_src_eq_zero_or_tgt_eq_zero (m n : ℕ) (τ : (pMN m n).transitions)
    (k : finObj.{0} (m + n)) : (pMN m n).src τ k = 0 ∨ (pMN m n).tgt τ k = 0 := by
  obtain ⟨i, rfl⟩ := (finObjEquiv.{0} (m + n)).symm.surjective k
  induction i using Fin.addCases with
  | left j => exact Or.inr (pMN_tgt_castAdd m n τ j)
  | right j => exact Or.inl (pMN_src_natAdd m n τ j)

@[simp, grind =]
theorem pMN_inputArcs_eq (m n : ℕ) (τ : (pMN m n).transitions) : (pMN m n).inputArcs τ = m := by
  rw [inputArcs_def, pMN_src, sum_ofFinFun, Fin.sum_univ_add]; simp

@[simp, grind =]
theorem pMN_outputArcs_eq (m n : ℕ) (τ : (pMN m n).transitions) : (pMN m n).outputArcs τ = n := by
  rw [outputArcs_def, pMN_tgt, sum_ofFinFun, Fin.sum_univ_add]; simp

/-- `P_{m,n}` is atomic for all `m, n : ℕ`. -/
theorem pMN_isAtomic (m n : ℕ) : (pMN m n).IsAtomic := by
  rw [pMN_def]
  refine isAtomic_of_finFun _ _ fun k ↦ ?_
  induction k using Fin.addCases <;> simp

end AtomicAndPMN

/-! ### Section 4: Body Types, Canonical `P_β`, and Atomic Classification -/

section BodyTypes

/-- A body type is a finite multiset of nonzero input-output multiplicity pairs in
`ℕ × ℕ \ {(0, 0)}`, classifying the species participation profile of a single transition. -/
abbrev BodyType : Type := Multiset { p : ℕ × ℕ // p ≠ (0, 0) }

/-- The body type of `P_{m,n}`, consisting of `m` copies of `(1, 0)` and `n` copies of
`(0, 1)`. -/
def bodyTypeMN (m n : ℕ) : BodyType :=
  Multiset.replicate m ⟨(1, 0), by decide⟩ + Multiset.replicate n ⟨(0, 1), by decide⟩

/-- Unfolding equation for `PetriNet.bodyTypeMN`. -/
theorem bodyTypeMN_def (m n : ℕ) :
    bodyTypeMN m n =
      Multiset.replicate m ⟨(1, 0), by decide⟩ + Multiset.replicate n ⟨(0, 1), by decide⟩ := (rfl)

@[simp, grind =] theorem card_bodyTypeMN (m n : ℕ) : (bodyTypeMN m n).card = m + n := by
  simp [bodyTypeMN_def]

/-- The body type of a transition `τ` in `P : PetriNet S`, obtained as the multiset of pairs
`(P.src τ σ, P.tgt τ σ) ≠ (0, 0)` over all species `σ : S` participating in `τ`. -/
noncomputable def bodyType {S : FintypeCat.{0}} (P : PetriNet S) (τ : P.transitions) : BodyType :=
  let _ : Fintype S := S.fintype
  let _ : DecidablePred (P.Participates τ) := Classical.decPred _
  (Finset.univ (α := S)).val.filterMap fun σ ↦
    if h : P.Participates τ σ then
      some ⟨(P.src τ σ, P.tgt τ σ), fun h0 ↦ by
        rcases (participates_iff P τ σ).mp h with hs | ht
        · exact hs (congrArg Prod.fst h0)
        · exact ht (congrArg Prod.snd h0)⟩
    else none

/-- Unfolding equation for `PetriNet.bodyType`. -/
theorem bodyType_def {S : FintypeCat.{0}} (P : PetriNet S) (τ : P.transitions) :
    P.bodyType τ =
      let _ : Fintype S := S.fintype
      let _ : DecidablePred (P.Participates τ) := Classical.decPred _
      (Finset.univ (α := S)).val.filterMap fun σ ↦
        if h : P.Participates τ σ then
          some ⟨(P.src τ σ, P.tgt τ σ), fun h0 ↦ by
            rcases (participates_iff P τ σ).mp h with hs | ht
            · exact hs (congrArg Prod.fst h0)
            · exact ht (congrArg Prod.snd h0)⟩
        else none := (rfl)

/-- Characterization of `P.bodyType τ` as `Multiset.filterMap` over any `[Fintype S]` instance and
any compatible `Option`-valued function `g`. -/
theorem bodyType_eq_filterMap_of_eq {S : FintypeCat.{0}} [Fintype S]
    (P : PetriNet S) (τ : P.transitions) (g : S → Option { p : ℕ × ℕ // p ≠ (0, 0) })
    (hpos : ∀ σ (h : P.Participates τ σ),
      g σ = some ⟨(P.src τ σ, P.tgt τ σ), fun h0 ↦ by
        rcases (participates_iff P τ σ).mp h with hs | ht
        · exact hs (congrArg Prod.fst h0)
        · exact ht (congrArg Prod.snd h0)⟩)
    (hneg : ∀ σ, ¬ P.Participates τ σ → g σ = none) :
    P.bodyType τ = (Finset.univ (α := S)).val.filterMap g := by
  rw [bodyType_def]
  dsimp only
  have hUniv : (@Finset.univ S S.fintype) = (Finset.univ : Finset S) :=
    Finset.ext fun _ ↦ by simp
  rw [hUniv]; congr 1; funext σ
  split_ifs with h
  · exact (hpos σ h).symm
  · exact (hneg σ h).symm

/-- If two transitions over the same species set have equal `src` and `tgt`, they have equal body
types. -/
theorem bodyType_congr {S : FintypeCat.{0}} {P Q : PetriNet S}
    {τ₁ : P.transitions} {τ₂ : Q.transitions}
    (hs : P.src τ₁ = Q.src τ₂) (ht : P.tgt τ₁ = Q.tgt τ₂) :
    P.bodyType τ₁ = Q.bodyType τ₂ := by
  let _ : Fintype S := S.fintype
  classical
  let g : S → Option { p : ℕ × ℕ // p ≠ (0, 0) } := fun σ ↦
    if h : Q.Participates τ₂ σ then
      some ⟨(Q.src τ₂ σ, Q.tgt τ₂ σ), fun h0 ↦ by
        rcases (participates_iff Q τ₂ σ).mp h with hs' | ht'
        · exact hs' (congrArg Prod.fst h0)
        · exact ht' (congrArg Prod.snd h0)⟩
    else none
  have h1 : P.bodyType τ₁ = (Finset.univ (α := S)).val.filterMap g :=
    bodyType_eq_filterMap_of_eq P τ₁ g
      (fun σ h ↦ by
        dsimp only [g]; split_ifs with hQ
        · congr 1; ext <;> simp [hs, ht]
        · exact False.elim (hQ (by simpa [participates_iff, hs, ht] using h)))
      (fun σ h ↦ by
        dsimp only [g]; split_ifs with hQ
        · exact False.elim (h (by simpa [participates_iff, hs, ht] using hQ))
        · rfl)
  have h2 : Q.bodyType τ₂ = (Finset.univ (α := S)).val.filterMap g :=
    bodyType_eq_filterMap_of_eq Q τ₂ g
      (fun σ h ↦ by dsimp only [g]; split_ifs; rfl)
      (fun σ h ↦ by dsimp only [g]; split_ifs; rfl)
  exact h1.trans h2.symm

/-- Pushforward along an injective species map preserves transition body types. -/
theorem bodyType_mapSpecies_of_injective {S S' : FintypeCat.{0}} {f : S ⟶ S'}
    (hf : Function.Injective f) (P : PetriNet S) (τ : P.transitions) :
    (P.mapSpecies f).bodyType τ = P.bodyType τ := by
  let _ : Fintype S := S.fintype
  let _ : Fintype S' := S'.fintype
  classical
  let g : S' → Option { p : ℕ × ℕ // p ≠ (0, 0) } := fun σ' ↦
    if h : (P.mapSpecies f).Participates τ σ' then
      some ⟨((P.mapSpecies f).src τ σ', (P.mapSpecies f).tgt τ σ'), fun h0 ↦ by
        rcases (participates_iff (P.mapSpecies f) τ σ').mp h with hs | ht
        · exact hs (congrArg Prod.fst h0)
        · exact ht (congrArg Prod.snd h0)⟩
    else none
  have hg : (P.mapSpecies f).bodyType τ = (Finset.univ (α := S')).val.filterMap g :=
    bodyType_eq_filterMap_of_eq (P.mapSpecies f) τ g
      (fun _ h ↦ by simp [g, h]) (fun _ h ↦ by simp [g, h])
  let im : Finset S' := Finset.univ.map ⟨f, hf⟩
  let compl : Finset S' := Finset.univ.filter (· ∉ Set.range f)
  have hDisj : Disjoint im compl := by
    rw [Finset.disjoint_left]; intro σ' h1 h2
    simp only [im, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and] at h1
    simp only [compl, Finset.mem_filter, Finset.mem_univ, true_and] at h2
    exact h2 ⟨h1.choose, h1.choose_spec⟩
  have hUnion : im ∪ compl = Finset.univ := by
    ext σ'
    simp only [Finset.mem_union, im, Finset.mem_map, Finset.mem_univ,
      Function.Embedding.coeFn_mk, true_and, compl, Finset.mem_filter, iff_true]
    exact em (σ' ∈ Set.range f)
  have hUnivVal : (Finset.univ (α := S')).val = im.val + compl.val := by
    rw [← hUnion, ← Finset.disjUnion_eq_union im compl hDisj, Finset.disjUnion_val]
  have hComplZero : compl.val.filterMap g = 0 := by
    rw [Multiset.eq_zero_iff_forall_notMem]; intro x hx; rw [Multiset.mem_filterMap] at hx
    rcases hx with ⟨σ', hσ', hEq⟩
    have hNotPart := not_participates_mapSpecies_of_notMem_range f P τ (Finset.mem_filter.mp hσ').2
    have hNone : g σ' = none := by simp [g, hNotPart]
    rw [hNone] at hEq; cases hEq
  rw [hg, hUnivVal, Multiset.filterMap_add, hComplZero, add_zero]
  simp only [im, Finset.map_val, Function.Embedding.coeFn_mk, Multiset.filterMap_map]
  refine (bodyType_eq_filterMap_of_eq P τ (g ∘ f) (fun σ h ↦ ?_) (fun σ h ↦ ?_)).symm
  · have hMap := (participates_mapSpecies_of_injective hf P τ σ).mpr h
    change g (f σ) = _
    dsimp only [g]; split_ifs with h'
    · congr 1; ext <;> simp [Finsupp.mapDomain_apply_of_injective hf]
    · exact False.elim (h' hMap)
  · have hMap : ¬ (P.mapSpecies f).Participates τ (f σ) := by
      rwa [participates_mapSpecies_of_injective hf P τ σ]
    change g (f σ) = none
    dsimp only [g]; split_ifs with h'
    · exact False.elim (hMap h')
    · rfl

@[simp, grind =]
theorem bodyType_sum_inl {S₁ S₂ : FintypeCat.{0}} (P : PetriNet S₁) (Q : PetriNet S₂)
    (τ : P.transitions) : (P.sum Q).bodyType (Sum.inl τ) = P.bodyType τ :=
  (bodyType_congr (sum_src_inl P Q τ) (sum_tgt_inl P Q τ)).trans
    (bodyType_mapSpecies_of_injective (f := homMk Sum.inl) Sum.inl_injective P τ)

@[simp, grind =]
theorem bodyType_sum_inr {S₁ S₂ : FintypeCat.{0}} (P : PetriNet S₁) (Q : PetriNet S₂)
    (τ : Q.transitions) : (P.sum Q).bodyType (Sum.inr τ) = Q.bodyType τ :=
  (bodyType_congr (sum_src_inr P Q τ) (sum_tgt_inr P Q τ)).trans
    (bodyType_mapSpecies_of_injective (f := homMk Sum.inr) Sum.inr_injective Q τ)

/-- Isomorphisms preserve transition body types. -/
@[simp, grind =]
theorem Iso.bodyType_eq {S S' : FintypeCat.{0}} {P : PetriNet S} {Q : PetriNet S'}
    (e : Iso P Q) (τ : P.transitions) : Q.bodyType (e.transEquiv τ) = P.bodyType τ :=
  (bodyType_congr (e.src_comm τ) (e.tgt_comm τ)).trans
    (bodyType_mapSpecies_of_injective (f := homMk e.speciesEquiv) e.speciesEquiv.injective P τ)

/-- Helper rewriting `Multiset.filterMap` over `finObj.{0} n` to `Multiset.map` over `Fin n`. -/
private lemma filterMap_finObj_eq_map {n : ℕ} [Fintype (finObj.{0} n)]
    (elem : Fin n → { p : ℕ × ℕ // p ≠ (0, 0) }) :
    (Finset.univ (α := finObj.{0} n)).val.filterMap
        (fun σ ↦ some (elem (finObjEquiv.{0} n σ))) =
      (Finset.univ (α := Fin n)).val.map elem := by
  have hMap : (Finset.univ (α := finObj.{0} n)).val.filterMap
      (fun σ ↦ some (elem (finObjEquiv.{0} n σ))) =
      (Finset.univ (α := finObj.{0} n)).val.map (elem ∘ finObjEquiv.{0} n) := by
    change Multiset.filterMap (some ∘ (elem ∘ finObjEquiv.{0} n)) _ = _
    rw [Multiset.filterMap_eq_map]
  have hUniv : (Finset.univ : Finset (finObj.{0} n)) =
      Finset.univ.map (finObjEquiv.{0} n).symm.toEmbedding := by
    ext σ
    simp only [Finset.mem_univ, Finset.mem_map, Equiv.coe_toEmbedding, true_and, true_iff]
    exact ⟨finObjEquiv.{0} n σ, Equiv.symm_apply_apply _ _⟩
  rw [hMap, hUniv, Finset.map_val, Multiset.map_map]
  congr 1; funext i; exact congrArg elem ((finObjEquiv.{0} n).apply_symm_apply i)

/-- Canonical atomic Petri net `P_β` associated to a body type `β : BodyType`, with `β.card`
species and a single transition whose source and target multiplicities are read from
`β.toList`. -/
noncomputable def pBody (β : BodyType) : PetriNet (finObj.{0} β.card) where
  transitions := finObj.{0} 1
  src _ := ofFinFun fun i ↦ (β.toList.get (i.cast (Multiset.length_toList β).symm)).1.1
  tgt _ := ofFinFun fun i ↦ (β.toList.get (i.cast (Multiset.length_toList β).symm)).1.2

/-- Unfolding equation for `PetriNet.pBody`. -/
theorem pBody_def (β : BodyType) :
    pBody β =
      ⟨finObj.{0} 1,
        fun _ ↦ ofFinFun fun i ↦ (β.toList.get (i.cast (Multiset.length_toList β).symm)).1.1,
        fun _ ↦ ofFinFun fun i ↦ (β.toList.get (i.cast (Multiset.length_toList β).symm)).1.2⟩ :=
  (rfl)

@[simp, grind =] theorem pBody_transitions (β : BodyType) :
    (pBody β).transitions = finObj.{0} 1 := (rfl)

@[simp, grind =] theorem pBody_src (β : BodyType) (τ : (pBody β).transitions) :
    (pBody β).src τ =
      ofFinFun fun i ↦ (β.toList.get (i.cast (Multiset.length_toList β).symm)).1.1 := (rfl)

@[simp, grind =] theorem pBody_tgt (β : BodyType) (τ : (pBody β).transitions) :
    (pBody β).tgt τ =
      ofFinFun fun i ↦ (β.toList.get (i.cast (Multiset.length_toList β).symm)).1.2 := (rfl)

/-- Every species in `pBody β` participates in its unique transition. -/
theorem pBody_participates (β : BodyType) (τ : (pBody β).transitions) (σ : finObj.{0} β.card) :
    (pBody β).Participates τ σ := by
  rw [participates_iff, pBody_src, pBody_tgt]
  obtain ⟨i, rfl⟩ := (finObjEquiv.{0} β.card).symm.surjective σ
  have hNe := (β.toList.get (i.cast (Multiset.length_toList β).symm)).2
  simp only [ofFinFun_apply]
  by_contra h; push Not at h; exact hNe (Prod.ext h.1 h.2)

/-- `pBody β` is atomic for every body type `β`. -/
theorem pBody_isAtomic (β : BodyType) : (pBody β).IsAtomic := by
  rw [isAtomic_def]
  exact ⟨⟨instUniqueFinObjOne⟩, pBody_participates β⟩

/-- Recovering the body type of the unique transition of `pBody β` yields `β`. -/
@[simp, grind =]
theorem bodyType_pBody (β : BodyType) (τ : (pBody β).transitions) :
    (pBody β).bodyType τ = β := by
  let _ : Fintype (finObj.{0} β.card) :=
    Fintype.ofEquiv (Fin β.card) (finObjEquiv.{0} β.card).symm
  let elem : Fin β.card → { p : ℕ × ℕ // p ≠ (0, 0) } := fun i ↦
    β.toList.get (i.cast (Multiset.length_toList β).symm)
  have hEq := bodyType_eq_filterMap_of_eq (pBody β) τ
    (fun σ ↦ some (elem (finObjEquiv.{0} β.card σ)))
    (fun σ _ ↦ by
      have hs : (pBody β).src τ σ = (elem (finObjEquiv.{0} β.card σ)).1.1 := by
        rw [pBody_src, ofFinFun_eval]
      have ht : (pBody β).tgt τ σ = (elem (finObjEquiv.{0} β.card σ)).1.2 := by
        rw [pBody_tgt, ofFinFun_eval]
      exact congrArg some (Subtype.ext (Prod.ext hs.symm ht.symm)))
    (fun σ hi ↦ False.elim (hi (pBody_participates β τ σ)))
  rw [hEq, filterMap_finObj_eq_map, Finset.val_univ_fin, Multiset.map_coe]
  have hFin : (List.finRange β.card).map
      (fun i : Fin β.card ↦ i.cast (Multiset.length_toList β).symm) =
      List.finRange β.toList.length :=
    List.ext_get (by simp [Multiset.length_toList]) fun _ _ _ ↦ by ext; simp
  have hMapGet : (List.finRange β.card).map elem = β.toList := by
    have h := congrArg (List.map β.toList.get) hFin
    rw [List.map_map, List.map_get_finRange] at h; exact h
  rw [hMapGet, Multiset.coe_toList]

/-- The body type of `P_{m,n}` equals `bodyTypeMN m n`. -/
@[simp, grind =]
theorem bodyType_pMN (m n : ℕ) (τ : (pMN m n).transitions) :
    (pMN m n).bodyType τ = bodyTypeMN m n := by
  let _ : Fintype (finObj.{0} (m + n)) :=
    Fintype.ofEquiv (Fin (m + n)) (finObjEquiv.{0} (m + n)).symm
  let elem : Fin (m + n) → { p : ℕ × ℕ // p ≠ (0, 0) } :=
    Fin.addCases (fun _ ↦ ⟨(1, 0), by decide⟩) (fun _ ↦ ⟨(0, 1), by decide⟩)
  have hEq := bodyType_eq_filterMap_of_eq (pMN m n) τ
    (fun σ ↦ some (elem (finObjEquiv.{0} (m + n) σ)))
    (fun σ _ ↦ by
      have hs : (pMN m n).src τ σ = (elem (finObjEquiv.{0} (m + n) σ)).1.1 := by
        rw [pMN_src, ofFinFun_eval]
        induction finObjEquiv.{0} (m + n) σ using Fin.addCases with
        | left i => simp [elem]
        | right j => simp [elem]
      have ht : (pMN m n).tgt τ σ = (elem (finObjEquiv.{0} (m + n) σ)).1.2 := by
        rw [pMN_tgt, ofFinFun_eval]
        induction finObjEquiv.{0} (m + n) σ using Fin.addCases with
        | left i => simp [elem]
        | right j => simp [elem]
      exact congrArg some (Subtype.ext (Prod.ext hs.symm ht.symm)))
    (fun σ hk ↦ False.elim (hk ((pMN_isAtomic m n).2 τ σ)))
  rw [hEq, filterMap_finObj_eq_map]
  let s₁ : Finset (Fin (m + n)) := Finset.univ.map ⟨Fin.castAdd n, Fin.castAdd_injective m n⟩
  let s₂ : Finset (Fin (m + n)) := Finset.univ.map ⟨Fin.natAdd m, Fin.natAdd_injective n m⟩
  have hDisj : Disjoint s₁ s₂ := by
    rw [Finset.disjoint_left]; rintro k h1 h2
    simp only [s₁, s₂, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk,
      true_and] at h1 h2
    rcases h1 with ⟨i, rfl⟩; rcases h2 with ⟨j, hEq'⟩
    have hi : (Fin.castAdd n i).val < m := i.isLt
    have hj : m ≤ (Fin.natAdd m j).val := Nat.le_add_right m j.val
    have hv := congrArg Fin.val hEq'; omega
  have hUniv : (Finset.univ : Finset (Fin (m + n))) = s₁ ∪ s₂ := by
    ext k
    simp only [Finset.mem_union, s₁, s₂, Finset.mem_map, Finset.mem_univ,
      Function.Embedding.coeFn_mk, true_and, true_iff]
    induction k using Fin.addCases with
    | left i => exact Or.inl ⟨i, rfl⟩
    | right j => exact Or.inr ⟨j, rfl⟩
  have hVal : (Finset.univ : Finset (Fin (m + n))).val = s₁.val + s₂.val := by
    rw [hUniv, ← Finset.disjUnion_eq_union s₁ s₂ hDisj, Finset.disjUnion_val]
  rw [hVal, Multiset.map_add, bodyTypeMN_def]
  congr 1
  · rw [Multiset.eq_replicate]
    refine ⟨by simp [s₁], fun b hb ↦ ?_⟩
    simp only [s₁, Finset.map_val, Multiset.mem_map, Finset.mem_val, Finset.mem_univ,
      Function.Embedding.coeFn_mk, true_and] at hb
    rcases hb with ⟨_, ⟨i, rfl⟩, rfl⟩; simp [elem]
  · rw [Multiset.eq_replicate]
    refine ⟨by simp [s₂], fun b hb ↦ ?_⟩
    simp only [s₂, Finset.map_val, Multiset.mem_map, Finset.mem_val, Finset.mem_univ,
      Function.Embedding.coeFn_mk, true_and] at hb
    rcases hb with ⟨_, ⟨j, rfl⟩, rfl⟩; simp [elem]

/-- Every `List.Perm` induces a bijection on `Fin l.length` preserving `List.get`. -/
private lemma exists_perm_equiv_of_perm {α : Type*} :
    ∀ {l₁ l₂ : List α}, List.Perm l₁ l₂ →
      ∃ π : Fin l₁.length ≃ Fin l₂.length, ∀ i, l₁.get i = l₂.get (π i)
  | [], [], .nil => ⟨Equiv.refl _, fun i ↦ Fin.elim0 i⟩
  | _ :: _, _ :: _, .cons _ h => by
      obtain ⟨π, hπ⟩ := exists_perm_equiv_of_perm h
      refine ⟨
        { toFun := Fin.cases 0 (fun i ↦ (π i).succ)
          invFun := Fin.cases 0 (fun j ↦ (π.symm j).succ)
          left_inv := fun i ↦ by induction i using Fin.cases with | zero => rfl | succ => simp
          right_inv := fun j ↦ by induction j using Fin.cases with | zero => rfl | succ => simp },
        fun i ↦ ?_⟩
      induction i using Fin.cases with | zero => rfl | succ i => exact hπ i
  | _ :: _ :: l, _ :: _ :: _, .swap _ _ _ => by
      refine ⟨Equiv.swap 0 1, fun i ↦ ?_⟩
      induction i using Fin.cases with
      | zero => simp [Equiv.swap_apply_left]
      | succ i =>
        induction i using Fin.cases with
        | zero => simp [Fin.succ_zero_eq_one, Equiv.swap_apply_right]
        | succ i =>
          have hne0 : i.succ.succ ≠ 0 := Fin.succ_ne_zero _
          have hne1 : i.succ.succ ≠ 1 := fun h ↦ by
            have := congrArg Fin.val h; simp at this
          rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]; rfl
  | _, _, .trans h₁ h₂ => by
      obtain ⟨π₁, hπ₁⟩ := exists_perm_equiv_of_perm h₁
      obtain ⟨π₂, hπ₂⟩ := exists_perm_equiv_of_perm h₂
      exact ⟨π₁.trans π₂, fun i ↦ (hπ₁ i).trans (hπ₂ (π₁ i))⟩

/-- Every atomic Petri net `P` is isomorphic to `pBody (P.bodyType τ)` for its transition `τ`. -/
theorem iso_pBody_of_isAtomic {S : FintypeCat.{0}} {P : PetriNet S} (hP : P.IsAtomic)
    (τ : P.transitions) : IsIso P (pBody (P.bodyType τ)) := by
  let _ : Fintype S := S.fintype
  classical
  let lS : List S := (Finset.univ : Finset S).toList
  let eS : Fin lS.length ≃ S := List.Nodup.getEquivOfForallMemList lS (Finset.nodup_toList _)
    fun σ ↦ Finset.mem_toList.mpr (Finset.mem_univ σ)
  let f : S → { p : ℕ × ℕ // p ≠ (0, 0) } := fun σ ↦
    ⟨(P.src τ σ, P.tgt τ σ), fun h0 ↦ by
      rcases (participates_iff P τ σ).mp (hP.2 τ σ) with hs | ht
      · exact hs (congrArg Prod.fst h0)
      · exact ht (congrArg Prod.snd h0)⟩
  have hBodyEq : P.bodyType τ = (Finset.univ (α := S)).val.map f := by
    rw [← Multiset.filterMap_eq_map]
    exact bodyType_eq_filterMap_of_eq P τ (some ∘ f)
      (fun _ _ ↦ rfl) (fun σ h ↦ False.elim (h (hP.2 τ σ)))
  have hPerm : List.Perm (lS.map f) (P.bodyType τ).toList := by
    rw [← Multiset.coe_eq_coe, Multiset.coe_toList, hBodyEq, ← Multiset.map_coe]
    congr 1; exact Finset.coe_toList _
  obtain ⟨π, hπ⟩ := exists_perm_equiv_of_perm hPerm
  let speciesFin : S ≃ Fin (P.bodyType τ).card :=
    eS.symm.trans ((Fin.castOrderIso (List.length_map f)).toEquiv.symm.trans
      (π.trans (Fin.castOrderIso (Multiset.length_toList _)).toEquiv))
  let speciesEquiv : S ≃ finObj.{0} (P.bodyType τ).card :=
    speciesFin.trans (finObjEquiv.{0} (P.bodyType τ).card).symm
  have hUniq : ∀ τ' : P.transitions, τ' = τ := by
    obtain ⟨⟨u⟩, _⟩ := hP; intro τ'; exact (u.uniq τ').trans (u.uniq τ).symm
  let transEquiv : P.transitions ≃ (pBody (P.bodyType τ)).transitions :=
    { toFun := fun _ ↦ (default : finObj.{0} 1), invFun := fun _ ↦ τ
      left_inv := fun τ' ↦ (hUniq τ').symm
      right_inv := fun z ↦ Subsingleton.elim (α := finObj.{0} 1) _ z }
  have hPair : ∀ σ : S, f σ =
      ((P.bodyType τ).toList.get ((speciesFin σ).cast (Multiset.length_toList _).symm)) :=
    fun σ ↦ by
      have hGet : (lS.map f).get ((eS.symm σ).cast (List.length_map f).symm) = f σ := by simp [eS]
      simpa [speciesFin] using hGet.symm.trans (hπ ((eS.symm σ).cast (List.length_map f).symm))
  refine ⟨⟨speciesEquiv, transEquiv, fun τ' ↦ ?_, fun τ' ↦ ?_⟩⟩
  · ext i; obtain ⟨σ, rfl⟩ := speciesEquiv.surjective i
    rw [Finsupp.mapDomain_apply_of_injective speciesEquiv.injective, hUniq τ']
    have hApp : speciesEquiv σ = (finObjEquiv.{0} _).symm (speciesFin σ) := rfl
    rw [hApp, pBody_src, ofFinFun_apply]
    exact (congrArg (fun x : { p : ℕ × ℕ // p ≠ (0, 0) } ↦ x.1.1) (hPair σ)).symm
  · ext i; obtain ⟨σ, rfl⟩ := speciesEquiv.surjective i
    rw [Finsupp.mapDomain_apply_of_injective speciesEquiv.injective, hUniq τ']
    have hApp : speciesEquiv σ = (finObjEquiv.{0} _).symm (speciesFin σ) := rfl
    rw [hApp, pBody_tgt, ofFinFun_apply]
    exact (congrArg (fun x : { p : ℕ × ℕ // p ≠ (0, 0) } ↦ x.1.2) (hPair σ)).symm

/-- Two canonical atomic Petri nets `pBody β₁` and `pBody β₂` are isomorphic if and only if
`β₁ = β₂`. -/
theorem iso_pBody_iff (β₁ β₂ : BodyType) : IsIso (pBody β₁) (pBody β₂) ↔ β₁ = β₂ := by
  constructor
  · rintro ⟨e⟩
    let τ₁ : (pBody β₁).transitions := (default : finObj.{0} 1)
    let τ₂ : (pBody β₂).transitions := (default : finObj.{0} 1)
    have h := e.bodyType_eq τ₁
    have he0 : e.transEquiv τ₁ = τ₂ := Subsingleton.elim (α := finObj.{0} 1) _ _
    rw [he0, bodyType_pBody, bodyType_pBody] at h; exact h.symm
  · rintro rfl; exact ⟨Iso.refl _⟩

/-- `P_{m,n}` is isomorphic to `pBody (bodyTypeMN m n)`. -/
theorem iso_pMN_pBodyMN (m n : ℕ) : IsIso (pMN m n) (pBody (bodyTypeMN m n)) := by
  let τ₀ : (pMN m n).transitions := (default : finObj.{0} 1)
  have h := iso_pBody_of_isAtomic (pMN_isAtomic m n) τ₀
  rwa [bodyType_pMN] at h

/-- **1-1 Correspondence Between Body Types and Isomorphism Classes of Atomic Petri Nets**:
every atomic Petri net is isomorphic to `pBody β` for a unique body type `β`, and `pBody β₁` is
isomorphic to `pBody β₂` if and only if `β₁ = β₂`. -/
theorem bodyType_bijection_atomic :
    (∀ {S : FintypeCat.{0}} (P : PetriNet S),
      P.IsAtomic → ∃! β : BodyType, IsIso P (pBody β)) ∧
    (∀ β₁ β₂ : BodyType, IsIso (pBody β₁) (pBody β₂) ↔ β₁ = β₂) := by
  refine ⟨fun P hP ↦ ?_, iso_pBody_iff⟩
  obtain ⟨τ₀, _, _⟩ := (isAtomic_iff_exists P).mp hP
  refine ⟨P.bodyType τ₀, iso_pBody_of_isAtomic hP τ₀, fun β hβ ↦ ?_⟩
  have hIso : IsIso (pBody (P.bodyType τ₀)) (pBody β) := by
    obtain ⟨e₁⟩ := iso_pBody_of_isAtomic hP τ₀; obtain ⟨e₂⟩ := hβ; exact ⟨e₁.symm.trans e₂⟩
  exact ((iso_pBody_iff (P.bodyType τ₀) β).mp hIso).symm

end BodyTypes

/-! ### Section 5: Transition Counters by Arc Counts and Body Types -/

section TransitionCounters

private lemma card_subtype_sum_equiv {T₁ T₂ : Type*} [Finite T₁] [Finite T₂] (p : T₁ ⊕ T₂ → Prop)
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

private lemma card_subtype_equiv {T₁ T₂ : Type*} (e : T₁ ≃ T₂)
    (p₁ : T₁ → Prop) (p₂ : T₂ → Prop) (h : ∀ x, p₂ (e x) ↔ p₁ x) :
    Nat.card { x : T₁ // p₁ x } = Nat.card { y : T₂ // p₂ y } := by
  let eqv : { x : T₁ // p₁ x } ≃ { y : T₂ // p₂ y } :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨e x, (h x).mpr hx⟩
      invFun := fun ⟨y, hy⟩ ↦ ⟨e.symm y, (h (e.symm y)).mp (by simpa using hy)⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (e.symm_apply_apply x)
      right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (e.apply_symm_apply y) }
  exact Nat.card_congr eqv

/-- Number of transitions in `P` having `m` input arcs and `n` output arcs. -/
noncomputable def countArcs {S : FintypeCat.{0}} (m n : ℕ) (P : PetriNet S) : ℕ :=
  Nat.card { τ : P.transitions // P.inputArcs τ = m ∧ P.outputArcs τ = n }

/-- Number of transitions in `P` having body type `β`. -/
noncomputable def countBodyType {S : FintypeCat.{0}} (β : BodyType) (P : PetriNet S) : ℕ :=
  Nat.card { τ : P.transitions // P.bodyType τ = β }

/-- Unfolding equation for `PetriNet.countArcs`. -/
theorem countArcs_def {S : FintypeCat.{0}} (m n : ℕ) (P : PetriNet S) :
    countArcs m n P =
      Nat.card { τ : P.transitions // P.inputArcs τ = m ∧ P.outputArcs τ = n } :=
  (rfl)

/-- Unfolding equation for `PetriNet.countBodyType`. -/
theorem countBodyType_def {S : FintypeCat.{0}} (β : BodyType) (P : PetriNet S) :
    countBodyType β P = Nat.card { τ : P.transitions // P.bodyType τ = β } := (rfl)

/-- `countArcs m n P` is positive iff `P` contains a transition with `(m, n)` input/output
arcs. -/
theorem countArcs_pos_iff {S : FintypeCat.{0}} (m n : ℕ) (P : PetriNet S) :
    0 < countArcs m n P ↔ ∃ τ : P.transitions, P.inputArcs τ = m ∧ P.outputArcs τ = n := by
  rw [countArcs_def, Nat.card_pos_iff]
  exact ⟨fun ⟨⟨τ, h⟩, _⟩ ↦ ⟨τ, h⟩, fun ⟨τ, h⟩ ↦ ⟨⟨τ, h⟩, inferInstance⟩⟩

/-- `countBodyType β P` is positive iff `P` contains a transition of body type `β`. -/
theorem countBodyType_pos_iff {S : FintypeCat.{0}} (β : BodyType) (P : PetriNet S) :
    0 < countBodyType β P ↔ ∃ τ : P.transitions, P.bodyType τ = β := by
  rw [countBodyType_def, Nat.card_pos_iff]
  exact ⟨fun ⟨⟨τ, h⟩, _⟩ ↦ ⟨τ, h⟩, fun ⟨τ, h⟩ ↦ ⟨⟨τ, h⟩, inferInstance⟩⟩

/-- For any Petri net `P`, only finitely many pairs `(m, n)` satisfy `countArcs m n P ≠ 0`. -/
theorem finite_support_countArcs {S : FintypeCat.{0}} (P : PetriNet S) :
    (Function.support fun p : ℕ × ℕ ↦ countArcs p.1 p.2 P).Finite := by
  refine (Set.finite_range fun τ : P.transitions ↦ (P.inputArcs τ, P.outputArcs τ)).subset ?_
  intro p hp
  obtain ⟨τ, h1, h2⟩ := (countArcs_pos_iff p.1 p.2 P).mp (Nat.pos_of_ne_zero hp)
  exact ⟨τ, Prod.ext h1 h2⟩

/-- For any Petri net `P`, only finitely many body types `β` satisfy `countBodyType β P ≠ 0`. -/
theorem finite_support_countBodyType {S : FintypeCat.{0}} (P : PetriNet S) :
    (Function.support fun β : BodyType ↦ countBodyType β P).Finite := by
  refine (Set.finite_range P.bodyType).subset ?_
  intro β hβ
  exact (countBodyType_pos_iff β P).mp (Nat.pos_of_ne_zero hβ)

@[simp, grind =] theorem countArcs_empty {S : FintypeCat.{0}} (m n : ℕ) :
    countArcs m n (empty S) = 0 := by
  rw [countArcs_def]; exact Nat.card_eq_zero.mpr (Or.inl inferInstance)

@[simp, grind =] theorem countBodyType_empty {S : FintypeCat.{0}} (β : BodyType) :
    countBodyType β (empty S) = 0 := by
  rw [countBodyType_def]; exact Nat.card_eq_zero.mpr (Or.inl inferInstance)

@[simp, grind =] theorem countArcs_mapSpecies {S S' : FintypeCat.{0}} (m n : ℕ) (f : S ⟶ S')
    (P : PetriNet S) : countArcs m n (P.mapSpecies f) = countArcs m n P := by
  simp only [countArcs_def, mapSpecies_transitions, inputArcs_mapSpecies, outputArcs_mapSpecies]

/-- Pushforward along an injective species map preserves `countBodyType`. -/
theorem countBodyType_mapSpecies_of_injective {S S' : FintypeCat.{0}} (β : BodyType)
    {f : S ⟶ S'} (hf : Function.Injective f) (P : PetriNet S) :
    countBodyType β (P.mapSpecies f) = countBodyType β P := by
  simp only [countBodyType_def, mapSpecies_transitions, bodyType_mapSpecies_of_injective hf]

@[simp, grind =] theorem countArcs_sum {S₁ S₂ : FintypeCat.{0}} (m n : ℕ) (P : PetriNet S₁)
    (Q : PetriNet S₂) : countArcs m n (P.sum Q) = countArcs m n P + countArcs m n Q := by
  change Nat.card { τ : P.transitions ⊕ Q.transitions //
      (P.sum Q).inputArcs τ = m ∧ (P.sum Q).outputArcs τ = n } =
    countArcs m n P + countArcs m n Q
  exact card_subtype_sum_equiv _ _ _ (fun _ ↦ by simp) (fun _ ↦ by simp)

@[simp, grind =] theorem countBodyType_sum {S₁ S₂ : FintypeCat.{0}} (β : BodyType)
    (P : PetriNet S₁) (Q : PetriNet S₂) :
    countBodyType β (P.sum Q) = countBodyType β P + countBodyType β Q := by
  change Nat.card { τ : P.transitions ⊕ Q.transitions // (P.sum Q).bodyType τ = β } =
    countBodyType β P + countBodyType β Q
  exact card_subtype_sum_equiv _ _ _ (fun _ ↦ by simp) (fun _ ↦ by simp)

/-- `countArcs` is invariant under Petri net isomorphism. -/
theorem countArcs_eq_of_iso {S S' : FintypeCat.{0}} (m n : ℕ)
    {P : PetriNet S} {Q : PetriNet S'} (h : IsIso P Q) : countArcs m n P = countArcs m n Q := by
  rw [countArcs_def, countArcs_def]
  exact h.elim fun e ↦ card_subtype_equiv e.transEquiv _ _ (fun _ ↦ by simp)

/-- `countBodyType` is invariant under Petri net isomorphism. -/
theorem countBodyType_eq_of_iso {S S' : FintypeCat.{0}} (β : BodyType)
    {P : PetriNet S} {Q : PetriNet S'} (h : IsIso P Q) :
    countBodyType β P = countBodyType β Q := by
  rw [countBodyType_def, countBodyType_def]
  exact h.elim fun e ↦ card_subtype_equiv e.transEquiv _ _ (fun _ ↦ by simp)

/-- Evaluation of `countArcs m n` on `P_{m', n'}`. -/
theorem countArcs_pMN (m n m' n' : ℕ) :
    countArcs m n (pMN m' n') = if m = m' ∧ n = n' then 1 else 0 := by
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩
    let eqv : { τ : (pMN m n).transitions //
          (pMN m n).inputArcs τ = m ∧ (pMN m n).outputArcs τ = n } ≃ Fin 1 :=
      { toFun := fun _ ↦ 0
        invFun := fun _ ↦ ⟨(default : finObj.{0} 1),
          pMN_inputArcs_eq m n (default : finObj.{0} 1),
          pMN_outputArcs_eq m n (default : finObj.{0} 1)⟩
        left_inv := fun ⟨τ, _⟩ ↦ Subtype.ext (Subsingleton.elim (α := finObj.{0} 1) _ _)
        right_inv := fun z ↦ Subsingleton.elim _ z }
    rw [countArcs_def, Nat.card_congr eqv, Nat.card_fin]
  · have hEmpty : IsEmpty { τ : (pMN m' n').transitions //
        (pMN m' n').inputArcs τ = m ∧ (pMN m' n').outputArcs τ = n } := ⟨fun ⟨τ, hτ⟩ ↦ by
      rw [pMN_inputArcs_eq, pMN_outputArcs_eq] at hτ; exact h ⟨hτ.1.symm, hτ.2.symm⟩⟩
    rw [countArcs_def]
    exact Nat.card_eq_zero.mpr (Or.inl hEmpty)

@[simp, grind =] theorem countArcs_pMN_self (m n : ℕ) : countArcs m n (pMN m n) = 1 := by
  simp [countArcs_pMN]

/-- Evaluation of `countBodyType β` on `P_{β'}`. -/
theorem countBodyType_pBody (β β' : BodyType) :
    countBodyType β (pBody β') = if β = β' then 1 else 0 := by
  split_ifs with h
  · subst h
    let eqv : { τ : (pBody β).transitions // (pBody β).bodyType τ = β } ≃ Fin 1 :=
      { toFun := fun _ ↦ 0
        invFun := fun _ ↦ ⟨(default : finObj.{0} 1), bodyType_pBody β (default : finObj.{0} 1)⟩
        left_inv := fun ⟨τ, _⟩ ↦ Subtype.ext (Subsingleton.elim (α := finObj.{0} 1) _ _)
        right_inv := fun z ↦ Subsingleton.elim _ z }
    rw [countBodyType_def, Nat.card_congr eqv, Nat.card_fin]
  · have hEmpty : IsEmpty { τ : (pBody β').transitions // (pBody β').bodyType τ = β } :=
      ⟨fun ⟨τ, hτ⟩ ↦ by rw [bodyType_pBody] at hτ; exact h hτ.symm⟩
    rw [countBodyType_def]
    exact Nat.card_eq_zero.mpr (Or.inl hEmpty)

@[simp, grind =] theorem countBodyType_pBody_self (β : BodyType) :
    countBodyType β (pBody β) = 1 := by simp [countBodyType_pBody]

end TransitionCounters
end PetriNet
end Papers.arxiv_2303_01643
