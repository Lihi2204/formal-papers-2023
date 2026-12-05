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

public import Papers.arxiv_2303_01643.BoundaryAndBody

import Mathlib.Data.Fintype.Sigma

/-!
# Section 3 Decomposition Lemmas for `OPetri` and `MOPetri`

This module formalizes the Section 3 structural decomposition lemmas for open Petri nets and
monically open Petri nets:

1. `extract_net`, `lemma_extract_net`, `mope_extract_net` (Lemma 3.1): factoring out transitionless
   outer cospans and an identity-cospan middle net.
2. `lemma_decomp_atomic`, `mope_decomp_atomic`, `decomp_atomic_perm`, `mope_decomp_atomic_perm`
   (Lemma 3.2 and Remarks 3.3–3.5): factoring into single-transition identity-cospan nets up to
   permutation.
3. `bodyObjList`, `bodyNetMNList`, `lemma_decomp` (Lemma 3.7): factoring any open Petri net into
   transitionless cospans around a tensor product of an identity net and `𝒫_{m_i, n_i}` body nets.

## Main declarations

* `Papers.arxiv_2303_01643.extract_net`, `lemma_extract_net`, `mope_extract_net`.
* `Papers.arxiv_2303_01643.listComp`, `mopeListComp`, `lemma_decomp_atomic`,
  `mope_decomp_atomic`, `decomp_atomic_perm`, `mope_decomp_atomic_perm`.
* `Papers.arxiv_2303_01643.bodyObjList`, `bodyNetMNList`, `lemma_decomp`.

## Source correspondence

* `arXiv:2303.01643` (`03-decomposition.tex` §3, version compiled
  February 9, 2024):
  - `03-decomposition.tex`: decomposition lemmas.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_01643

open CategoryTheory Category Limits MonoidalCategory FintypeCat PaperLib.FintypeCat
  PaperLib.CategoryTheory

attribute [local simp, local grind =] OpenPetriIso.src_comm OpenPetriIso.tgt_comm
attribute [local simp, local grind =]
  PetriNet.FixedSpeciesIso.src_comm PetriNet.FixedSpeciesIso.tgt_comm
attribute [local simp, local grind =] PetriNet.Iso.src_comm PetriNet.Iso.tgt_comm
private lemma mapDomain_comp_eq {α β γ : Type*} (v : α →₀ ℕ) (f : α → β) (g : β → γ)
    (h : α → γ) (heq : ∀ x, g (f x) = h x) : (v.mapDomain f).mapDomain g = v.mapDomain h := by
  rw [← Finsupp.mapDomain_fun_comp]; exact congrArg v.mapDomain (funext heq)

private lemma mapDomain_comp_id {α β : Type*} (v : α →₀ ℕ) (f : α → β) (g : β → α)
    (heq : ∀ x, g (f x) = x) : (v.mapDomain f).mapDomain g = v :=
  (mapDomain_comp_eq v f g id heq).trans Finsupp.mapDomain_id

private lemma mapDomain_comp_two {α β γ δ : Type*} (v : α →₀ ℕ) (f : α → β) (g : β → γ)
    (h : γ → δ) (k : α → δ) (heq : ∀ x, h (g (f x)) = k x) :
    ((v.mapDomain f).mapDomain g).mapDomain h = v.mapDomain k := by
  rw [← Finsupp.mapDomain_fun_comp, ← Finsupp.mapDomain_fun_comp]
  exact congrArg v.mapDomain (funext heq)

private def finOneSumEquiv (k : ℕ) : Fin 1 ⊕ Fin k ≃ Fin (k + 1) where
  toFun := Sum.elim (fun _ ↦ 0) Fin.succ
  invFun := Fin.cases (Sum.inl 0) Sum.inr
  left_inv x := by
    rcases x with i | j
    · rw [Subsingleton.elim i 0]; rfl
    · simp
  right_inv i := by induction i using Fin.cases with | zero => rfl | succ j => simp

/-! ### Part 3: Section 3 Decomposition Lemmas -/

section ExtractNet

/-- Left transitionless factor `(X → S ← S, 0_S)` in Lemma `lem:extract-net`. -/
def extractLeft {X Y : FintypeCat.{0}} (P : OpenPetriRep X Y) : OpenPetriRep X P.cospan.apex :=
  OpenPetriRep.ofCospan ⟨P.cospan.apex, P.cospan.inl, 𝟙 P.cospan.apex⟩

/-- Middle identity-cospan factor `(S → S ← S, P)` in Lemma `lem:extract-net`. -/
def extractMid {X Y : FintypeCat.{0}} (P : OpenPetriRep X Y) :
    OpenPetriRep P.cospan.apex P.cospan.apex :=
  OPetri.idCospanRep P.net

/-- Right transitionless factor `(S → S ← Y, 0_S)` in Lemma `lem:extract-net`. -/
def extractRight {X Y : FintypeCat.{0}} (P : OpenPetriRep X Y) : OpenPetriRep P.cospan.apex Y :=
  OpenPetriRep.ofCospan ⟨P.cospan.apex, 𝟙 P.cospan.apex, P.cospan.inr⟩

theorem extractLeft_def {X Y : FintypeCat.{0}} (P : OpenPetriRep X Y) :
    extractLeft P = OpenPetriRep.ofCospan ⟨P.cospan.apex, P.cospan.inl, 𝟙 P.cospan.apex⟩ := (rfl)
theorem extractMid_def {X Y : FintypeCat.{0}} (P : OpenPetriRep X Y) :
    extractMid P = OPetri.idCospanRep P.net := (rfl)
theorem extractRight_def {X Y : FintypeCat.{0}} (P : OpenPetriRep X Y) :
    extractRight P = OpenPetriRep.ofCospan ⟨P.cospan.apex, 𝟙 P.cospan.apex, P.cospan.inr⟩ := (rfl)

theorem extractLeft_isTransitionless {X Y : FintypeCat.{0}} (P : OpenPetriRep X Y) :
    OPetri.isTransitionless (OPetri.mk (X := OPetri.of X) (Y := OPetri.of P.cospan.apex)
      (extractLeft P)) :=
  (OPetri.isTransitionless_mk _).mpr instIsEmptyFinObjZero

theorem extractRight_isTransitionless {X Y : FintypeCat.{0}} (P : OpenPetriRep X Y) :
    OPetri.isTransitionless (OPetri.mk (X := OPetri.of P.cospan.apex) (Y := OPetri.of Y)
      (extractRight P)) :=
  (OPetri.isTransitionless_mk _).mpr instIsEmptyFinObjZero

theorem extractLeft_isMonic_of_isMonic {X Y : FintypeCat.{0}} {P : OpenPetriRep X Y}
    (hP : P.IsMonic) : (extractLeft P).IsMonic :=
  (OpenPetriRep.isMonic_iff _).mpr ⟨((OpenPetriRep.isMonic_iff _).mp hP).1, Function.injective_id⟩

theorem extractMid_isMonic {X Y : FintypeCat.{0}} (P : OpenPetriRep X Y) :
    (extractMid P).IsMonic :=
  OPetri.idCospanRep_isMonic P.net

theorem extractRight_isMonic_of_isMonic {X Y : FintypeCat.{0}} {P : OpenPetriRep X Y}
    (hP : P.IsMonic) : (extractRight P).IsMonic :=
  (OpenPetriRep.isMonic_iff _).mpr ⟨Function.injective_id, ((OpenPetriRep.isMonic_iff _).mp hP).2⟩

/-- **Lemma `lem:extract-net` (representative form)**: every `OpenPetriRep P` factors as
`Q ≫ R ≫ Q'` with `Q, Q'` transitionless and `R` having identity cospan. -/
theorem extract_net {X Y : FintypeCat.{0}} (P : OpenPetriRep X Y) :
    OPetri.mk (X := OPetri.of X) (Y := OPetri.of Y) P =
      OPetri.mk (X := OPetri.of X) (Y := OPetri.of P.cospan.apex) (extractLeft P) ≫
        OPetri.mk (X := OPetri.of P.cospan.apex) (Y := OPetri.of P.cospan.apex) (extractMid P) ≫
        OPetri.mk (X := OPetri.of P.cospan.apex) (Y := OPetri.of Y) (extractRight P) := by
  rw [← Category.assoc, extractLeft_def, extractMid_def, OPetri.mk_inl_id_comp_mk,
    extractRight_def, OPetri.mk_comp_mk_id_inr]
  have hRep : (⟨⟨(OPetri.idCospanRep P.net).cospan.apex,
      P.cospan.inl ≫ (OPetri.idCospanRep P.net).cospan.inl,
      P.cospan.inr ≫ (OPetri.idCospanRep P.net).cospan.inr⟩,
      (OPetri.idCospanRep P.net).net⟩ : OpenPetriRep X Y) = P := by
    cases P with
    | mk c net =>
      cases c with
      | mk apex inl inr =>
        change (⟨⟨apex, inl ≫ 𝟙 apex, inr ≫ 𝟙 apex⟩, net⟩ : OpenPetriRep X Y) = _
        rw [Category.comp_id, Category.comp_id]
  rw [hRep]

/-- Composing the outer transitionless factors `Q ≫ Q'` recovers the underlying transitionless
open Petri net `(X → S ← Y, 0_S)`. -/
theorem extract_net_left_comp_right {X Y : FintypeCat.{0}} (P : OpenPetriRep X Y) :
    OPetri.mk (X := OPetri.of X) (Y := OPetri.of P.cospan.apex) (extractLeft P) ≫
        OPetri.mk (X := OPetri.of P.cospan.apex) (Y := OPetri.of Y) (extractRight P) =
      OPetri.mk (X := OPetri.of X) (Y := OPetri.of Y) (OpenPetriRep.ofCospan P.cospan) := by
  rw [extractLeft_def, extractRight_def, OPetri.mk_inl_id_comp_mk]
  have hRep : (⟨⟨P.cospan.apex, P.cospan.inl ≫ 𝟙 P.cospan.apex, P.cospan.inr⟩,
      PetriNet.empty P.cospan.apex⟩ : OpenPetriRep X Y) = OpenPetriRep.ofCospan P.cospan := by
    cases P with
    | mk c net =>
      cases c with
      | mk apex inl inr =>
        change (⟨⟨apex, inl ≫ 𝟙 apex, inr⟩, PetriNet.empty apex⟩ : OpenPetriRep X Y) = _
        rw [Category.comp_id]; rfl
  exact congrArg OPetri.mk hRep

/-- `MOPetri` version of `extract_net_left_comp_right`. -/
theorem mope_extract_net_left_comp_right {X Y : FintypeCat.{0}} (P : OpenPetriRep X Y)
    (hP : P.IsMonic) :
    MOPetri.mk (X := MOPetri.of X) (Y := MOPetri.of P.cospan.apex) (extractLeft P)
          (extractLeft_isMonic_of_isMonic hP) ≫
        MOPetri.mk (X := MOPetri.of P.cospan.apex) (Y := MOPetri.of Y) (extractRight P)
          (extractRight_isMonic_of_isMonic hP) =
      MOPetri.mk (X := MOPetri.of X) (Y := MOPetri.of Y) (OpenPetriRep.ofCospan P.cospan)
        ((OpenPetriRep.isMonic_iff _).mpr ((OpenPetriRep.isMonic_iff P).mp hP)) := by
  apply InducedWideCategory.Hom.ext
  have h1 : (MOPetri.mk (X := MOPetri.of X) (Y := MOPetri.of P.cospan.apex) (extractLeft P)
      (extractLeft_isMonic_of_isMonic hP)).hom = OPetri.mk (extractLeft P) :=
    MOPetri.inclusion_mk (X := MOPetri.of X) (Y := MOPetri.of P.cospan.apex) _ _
  have h2 : (MOPetri.mk (X := MOPetri.of P.cospan.apex) (Y := MOPetri.of Y) (extractRight P)
      (extractRight_isMonic_of_isMonic hP)).hom = OPetri.mk (extractRight P) :=
    MOPetri.inclusion_mk (X := MOPetri.of P.cospan.apex) (Y := MOPetri.of Y) _ _
  have h3 : (MOPetri.mk (X := MOPetri.of X) (Y := MOPetri.of Y) (OpenPetriRep.ofCospan P.cospan)
      ((OpenPetriRep.isMonic_iff _).mpr ((OpenPetriRep.isMonic_iff P).mp hP))).hom =
      OPetri.mk (OpenPetriRep.ofCospan P.cospan) :=
    MOPetri.inclusion_mk (X := MOPetri.of X) (Y := MOPetri.of Y) _ _
  exact (congrArg₂ (· ≫ ·) h1 h2).trans ((extract_net_left_comp_right P).trans h3.symm)

/-- **Lemma `lem:extract-net` in `OPetri`**: any morphism `f : X ⟶ Y` decomposes as `q ≫ R ≫ q'`
where `q, q'` are transitionless (and monic whenever `f` is monic) and `R` has identity cospan. -/
theorem lemma_extract_net {X Y : OPetri} (f : X ⟶ Y) :
    ∃ (S : FintypeCat.{0}) (q : X ⟶ OPetri.of S) (P : PetriNet S) (q' : OPetri.of S ⟶ Y),
      OPetri.isTransitionless q ∧ OPetri.isTransitionless q' ∧
        f = q ≫ OPetri.mk (X := OPetri.of S) (Y := OPetri.of S) (OPetri.idCospanRep P) ≫ q' ∧
        q ≫ q' = OPetri.ofCospan.map (OPetri.toCospan.map f) ∧
        (isMonicOpenPetri f → isMonicOpenPetri q ∧ isMonicOpenPetri q') := by
  obtain ⟨P, rfl⟩ := OPetri.exists_mk f
  refine ⟨P.cospan.apex,
    OPetri.mk (X := X) (Y := OPetri.of P.cospan.apex) (extractLeft P), P.net,
    OPetri.mk (X := OPetri.of P.cospan.apex) (Y := Y) (extractRight P),
    extractLeft_isTransitionless P, extractRight_isTransitionless P, extract_net P,
    extract_net_left_comp_right P, fun hf ↦ ?_⟩
  rw [isMonicOpenPetri_mk] at hf
  exact ⟨(isMonicOpenPetri_mk _).mpr (extractLeft_isMonic_of_isMonic hf),
    (isMonicOpenPetri_mk _).mpr (extractRight_isMonic_of_isMonic hf)⟩

/-- **Lemma `lem:extract-net` in `MOPetri`**: any mope net `f : X ⟶ Y` decomposes as `q ≫ R ≫ q'`
where `q, q'` are transitionless mope nets with `q ≫ q' = ofMonicCospan (toCospan f)` and `R` has
identity cospan. -/
theorem mope_extract_net {X Y : MOPetri} (f : X ⟶ Y) :
    ∃ (S : FintypeCat.{0}) (q : X ⟶ MOPetri.of S) (P : PetriNet S) (q' : MOPetri.of S ⟶ Y),
      MOPetri.isTransitionless q ∧ MOPetri.isTransitionless q' ∧
        f = q ≫ MOPetri.mk (X := MOPetri.of S) (Y := MOPetri.of S) (OPetri.idCospanRep P)
          (OPetri.idCospanRep_isMonic P) ≫ q' ∧
        q ≫ q' = MOPetri.ofMonicCospan.map (MOPetri.toCospan.map f) := by
  obtain ⟨P, hP, rfl⟩ := MOPetri.exists_mk f
  refine ⟨P.cospan.apex,
    MOPetri.mk (X := X) (Y := MOPetri.of P.cospan.apex) (extractLeft P)
      (extractLeft_isMonic_of_isMonic hP), P.net,
    MOPetri.mk (X := MOPetri.of P.cospan.apex) (Y := Y) (extractRight P)
      (extractRight_isMonic_of_isMonic hP),
    (MOPetri.isTransitionless_mk _ _).mpr instIsEmptyFinObjZero,
    (MOPetri.isTransitionless_mk _ _).mpr instIsEmptyFinObjZero, ?_, ?_⟩
  · apply InducedWideCategory.Hom.ext
    have hL : (MOPetri.mk (X := X) (Y := Y) P hP).hom = OPetri.mk P :=
      MOPetri.inclusion_mk (X := X) (Y := Y) P hP
    have h1 : (MOPetri.mk (X := X) (Y := MOPetri.of P.cospan.apex) (extractLeft P)
        (extractLeft_isMonic_of_isMonic hP)).hom = OPetri.mk (extractLeft P) :=
      MOPetri.inclusion_mk (X := X) (Y := MOPetri.of P.cospan.apex) _ _
    have h2 : (MOPetri.mk (X := MOPetri.of P.cospan.apex) (Y := MOPetri.of P.cospan.apex)
        (OPetri.idCospanRep P.net) (OPetri.idCospanRep_isMonic P.net)).hom =
        OPetri.mk (extractMid P) :=
      MOPetri.inclusion_mk (X := MOPetri.of P.cospan.apex) (Y := MOPetri.of P.cospan.apex) _ _
    have h3 : (MOPetri.mk (X := MOPetri.of P.cospan.apex) (Y := Y) (extractRight P)
        (extractRight_isMonic_of_isMonic hP)).hom = OPetri.mk (extractRight P) :=
      MOPetri.inclusion_mk (X := MOPetri.of P.cospan.apex) (Y := Y) _ _
    exact hL.trans ((extract_net P).trans
      (congrArg₂ (· ≫ ·) h1.symm (congrArg₂ (· ≫ ·) h2.symm h3.symm)))
  · apply InducedWideCategory.Hom.ext
    have h1 : (MOPetri.mk (X := X) (Y := MOPetri.of P.cospan.apex) (extractLeft P)
        (extractLeft_isMonic_of_isMonic hP)).hom = OPetri.mk (extractLeft P) :=
      MOPetri.inclusion_mk (X := X) (Y := MOPetri.of P.cospan.apex) _ _
    have h3 : (MOPetri.mk (X := MOPetri.of P.cospan.apex) (Y := Y) (extractRight P)
        (extractRight_isMonic_of_isMonic hP)).hom = OPetri.mk (extractRight P) :=
      MOPetri.inclusion_mk (X := MOPetri.of P.cospan.apex) (Y := Y) _ _
    have hR : (MOPetri.ofMonicCospan.map
        (MOPetri.toCospan.map (MOPetri.mk (X := X) (Y := Y) P hP))).hom =
        OPetri.mk (OpenPetriRep.ofCospan P.cospan) := by
      rw [MOPetri.ofMonicCospan_map_hom, MOPetri.toCospan_map_hom]
      have hL : (MOPetri.mk (X := X) (Y := Y) P hP).hom = OPetri.mk P :=
        MOPetri.inclusion_mk (X := X) (Y := Y) P hP
      rw [hL, OPetri.toCospan_mk]; rfl
    exact (congrArg₂ (· ≫ ·) h1 h3).trans ((extract_net_left_comp_right P).trans hR.symm)

end ExtractNet

section DecompAtomic

/-- Sequential composition of a list of endomorphisms in `OPetri`. -/
noncomputable def listComp {S : OPetri} : List (S ⟶ S) → (S ⟶ S)
  | [] => 𝟙 S
  | g :: gs => g ≫ listComp gs

@[simp, grind =] theorem listComp_nil {S : OPetri} : listComp ([] : List (S ⟶ S)) = 𝟙 S := (rfl)
@[simp, grind =] theorem listComp_cons {S : OPetri} (g : S ⟶ S) (gs : List (S ⟶ S)) :
    listComp (g :: gs) = g ≫ listComp gs := (rfl)

/-- Sequential composition of a list of endomorphisms in `MOPetri`. -/
noncomputable def mopeListComp {S : MOPetri} : List (S ⟶ S) → (S ⟶ S)
  | [] => 𝟙 S
  | g :: gs => g ≫ mopeListComp gs

@[simp, grind =] theorem mopeListComp_nil {S : MOPetri} :
    mopeListComp ([] : List (S ⟶ S)) = 𝟙 S := (rfl)
@[simp, grind =] theorem mopeListComp_cons {S : MOPetri} (g : S ⟶ S) (gs : List (S ⟶ S)) :
    mopeListComp (g :: gs) = g ≫ mopeListComp gs := (rfl)

/-- Underlying `OPetri` morphism of `mopeListComp gs`. -/
@[simp, grind =] theorem mopeListComp_hom {S : MOPetri} (gs : List (S ⟶ S)) :
    (mopeListComp gs).hom = listComp (gs.map (·.hom)) := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp only [mopeListComp_cons, List.map_cons, listComp_cons, ← ih]; rfl

/-- Restrict a Petri net `P : PetriNet S` to a single transition `τ`. -/
@[expose] def PetriNet.singleTrans {S : FintypeCat.{0}} (P : PetriNet S) (τ : P.transitions) :
    PetriNet S where
  transitions := finObj.{0} 1
  src _ := P.src τ
  tgt _ := P.tgt τ

@[simp, grind =] theorem PetriNet.singleTrans_transitions {S : FintypeCat.{0}}
    (P : PetriNet S) (τ : P.transitions) : (P.singleTrans τ).transitions = finObj.{0} 1 := (rfl)
@[simp, grind =] theorem PetriNet.singleTrans_src {S : FintypeCat.{0}} (P : PetriNet S)
    (τ : P.transitions) (u : finObj.{0} 1) : (P.singleTrans τ).src u = P.src τ := (rfl)
@[simp, grind =] theorem PetriNet.singleTrans_tgt {S : FintypeCat.{0}} (P : PetriNet S)
    (τ : P.transitions) (u : finObj.{0} 1) : (P.singleTrans τ).tgt u = P.tgt τ := (rfl)

/-- Single-transition identity-cospan open Petri net for `τ : P.transitions`. -/
noncomputable def OPetri.singleTransNet {S : FintypeCat.{0}} (P : PetriNet S)
    (τ : P.transitions) : OPetri.of S ⟶ OPetri.of S :=
  OPetri.mk (OPetri.idCospanRep (P.singleTrans τ))

/-- Single-transition identity-cospan mope net for `τ : P.transitions`. -/
noncomputable def MOPetri.singleTransNet {S : FintypeCat.{0}} (P : PetriNet S)
    (τ : P.transitions) : MOPetri.of S ⟶ MOPetri.of S :=
  MOPetri.mk (OPetri.idCospanRep (P.singleTrans τ)) (OPetri.idCospanRep_isMonic _)

@[simp, grind =] theorem MOPetri.singleTransNet_hom {S : FintypeCat.{0}} (P : PetriNet S)
    (τ : P.transitions) : (MOPetri.singleTransNet P τ).hom = OPetri.singleTransNet P τ :=
  MOPetri.inclusion_mk (OPetri.idCospanRep (P.singleTrans τ)) (OPetri.idCospanRep_isMonic _)

/-- Union of two Petri nets over the same species set `S`, taking disjoint union of transitions. -/
@[expose] def PetriNet.unionSame {S : FintypeCat.{0}} (P Q : PetriNet S) : PetriNet S where
  transitions := FintypeCat.of (P.transitions ⊕ Q.transitions)
  src := Sum.elim P.src Q.src
  tgt := Sum.elim P.tgt Q.tgt

/-- Composing two identity-cospan open Petri nets over `S` yields the identity-cospan net of
their transition union `PetriNet.unionSame P Q`. -/
theorem OPetri.mk_idCospanRep_comp {S : FintypeCat.{0}} (P Q : PetriNet S) :
    OPetri.mk (X := OPetri.of S) (Y := OPetri.of S) (OPetri.idCospanRep P) ≫
        OPetri.mk (X := OPetri.of S) (Y := OPetri.of S) (OPetri.idCospanRep Q) =
      OPetri.mk (X := OPetri.of S) (Y := OPetri.of S) (OPetri.idCospanRep (P.unionSame Q)) := by
  rw [OPetri.mk_comp_mk]
  have hInl : ∀ σ : S, pushoutLeftIdEquiv (𝟙 S) (pushoutInl (𝟙 S) (𝟙 S) σ) = σ := fun σ ↦ by
    rw [pushoutInl_apply]; exact pushoutLeftIdEquiv_mk_inl (𝟙 S) σ
  have hInr : ∀ σ : S, pushoutLeftIdEquiv (𝟙 S) (pushoutInr (𝟙 S) (𝟙 S) σ) = σ := fun σ ↦ by
    rw [pushoutInr_apply]; exact pushoutLeftIdEquiv_mk_inr (𝟙 S) σ
  refine (OPetri.mk_eq_mk_iff _ _).mpr ⟨⟨⟨pushoutLeftIdEquiv (𝟙 S), hInl, hInr⟩, Equiv.refl _,
    fun τ ↦ ?_, fun τ ↦ ?_⟩⟩
  · rcases τ with τ₁ | τ₂
    · exact (mapDomain_comp_id (P.src τ₁) (pushoutInl (𝟙 S) (𝟙 S))
        (pushoutLeftIdEquiv (𝟙 S)) hInl).symm
    · exact (mapDomain_comp_id (Q.src τ₂) (pushoutInr (𝟙 S) (𝟙 S))
        (pushoutLeftIdEquiv (𝟙 S)) hInr).symm
  · rcases τ with τ₁ | τ₂
    · exact (mapDomain_comp_id (P.tgt τ₁) (pushoutInl (𝟙 S) (𝟙 S))
        (pushoutLeftIdEquiv (𝟙 S)) hInl).symm
    · exact (mapDomain_comp_id (Q.tgt τ₂) (pushoutInr (𝟙 S) (𝟙 S))
        (pushoutLeftIdEquiv (𝟙 S)) hInr).symm

/-- Any two identity-cospan open Petri nets over `S` commute under composition. -/
theorem OPetri.mk_idCospanRep_comm {S : FintypeCat.{0}} (P Q : PetriNet S) :
    OPetri.mk (X := OPetri.of S) (Y := OPetri.of S) (OPetri.idCospanRep P) ≫
        OPetri.mk (X := OPetri.of S) (Y := OPetri.of S) (OPetri.idCospanRep Q) =
      OPetri.mk (X := OPetri.of S) (Y := OPetri.of S) (OPetri.idCospanRep Q) ≫
        OPetri.mk (X := OPetri.of S) (Y := OPetri.of S) (OPetri.idCospanRep P) := by
  rw [OPetri.mk_idCospanRep_comp, OPetri.mk_idCospanRep_comp]
  refine (OPetri.mk_eq_mk_iff _ _).mpr ⟨⟨⟨Equiv.refl _, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    Equiv.sumComm P.transitions Q.transitions, fun τ ↦ ?_, fun τ ↦ ?_⟩⟩
  · rcases τ with τ₁ | τ₂ <;> exact Finsupp.mapDomain_id.symm
  · rcases τ with τ₁ | τ₂ <;> exact Finsupp.mapDomain_id.symm

/-- Restrict `P : PetriNet S` to the indexed list `l : List P.transitions` of transitions. -/
private def restrictList {S : FintypeCat.{0}} (P : PetriNet S) (l : List P.transitions) :
    PetriNet S where
  transitions := finObj.{0} l.length
  src i := P.src (l.get (finObjEquiv.{0} l.length i))
  tgt i := P.tgt (l.get (finObjEquiv.{0} l.length i))

private theorem listComp_singleTransNet_eq_restrictList {S : FintypeCat.{0}} (P : PetriNet S)
    (l : List P.transitions) :
    listComp (l.map (OPetri.singleTransNet P)) =
      OPetri.mk (X := OPetri.of S) (Y := OPetri.of S) (OPetri.idCospanRep (restrictList P l)) := by
  induction l with
  | nil =>
    rw [List.map_nil, listComp_nil, OPetri.id_eq_mk]
    refine (OPetri.mk_eq_mk_iff _ _).mpr ⟨⟨⟨Equiv.refl _, fun _ ↦ rfl, fun _ ↦ rfl⟩, Equiv.refl _,
      fun τ ↦ Fin.elim0 τ.down, fun τ ↦ Fin.elim0 τ.down⟩⟩
  | cons τ rest ih =>
    rw [List.map_cons, listComp_cons, ih, OPetri.singleTransNet, OPetri.mk_idCospanRep_comp]
    let eT : FintypeCat.of (finObj.{0} 1 ⊕ finObj.{0} rest.length) ≃
        finObj.{0} (rest.length + 1) :=
      (Equiv.sumCongr (finObjEquiv.{0} 1) (finObjEquiv.{0} rest.length)).trans
        ((finOneSumEquiv rest.length).trans (finObjEquiv.{0} (rest.length + 1)).symm)
    refine (OPetri.mk_eq_mk_iff _ _).mpr ⟨⟨⟨Equiv.refl _, fun _ ↦ rfl, fun _ ↦ rfl⟩,
      eT, fun u ↦ ?_, fun u ↦ ?_⟩⟩
    · rcases u with u₁ | u₂
      · change P.src ((τ :: rest).get ((finObjEquiv.{0} (rest.length + 1)) (eT (Sum.inl u₁)))) =
          (P.src τ).mapDomain (Equiv.refl S)
        have hi : finObjEquiv.{0} (rest.length + 1) (eT (Sum.inl u₁)) = 0 := by
          dsimp only [eT, Equiv.trans_apply, Equiv.sumCongr_apply]
          rw [Equiv.apply_symm_apply]; rfl
        rw [hi, Equiv.coe_refl, Finsupp.mapDomain_id]; rfl
      · change P.src ((τ :: rest).get ((finObjEquiv.{0} (rest.length + 1)) (eT (Sum.inr u₂)))) =
          (P.src (rest.get (finObjEquiv.{0} rest.length u₂))).mapDomain (Equiv.refl S)
        have hi : finObjEquiv.{0} (rest.length + 1) (eT (Sum.inr u₂)) =
            (finObjEquiv.{0} rest.length u₂).succ := by
          dsimp only [eT, Equiv.trans_apply, Equiv.sumCongr_apply]
          rw [Equiv.apply_symm_apply]; rfl
        rw [hi, Equiv.coe_refl, Finsupp.mapDomain_id]; rfl
    · rcases u with u₁ | u₂
      · change P.tgt ((τ :: rest).get ((finObjEquiv.{0} (rest.length + 1)) (eT (Sum.inl u₁)))) =
          (P.tgt τ).mapDomain (Equiv.refl S)
        have hi : finObjEquiv.{0} (rest.length + 1) (eT (Sum.inl u₁)) = 0 := by
          dsimp only [eT, Equiv.trans_apply, Equiv.sumCongr_apply]
          rw [Equiv.apply_symm_apply]; rfl
        rw [hi, Equiv.coe_refl, Finsupp.mapDomain_id]; rfl
      · change P.tgt ((τ :: rest).get ((finObjEquiv.{0} (rest.length + 1)) (eT (Sum.inr u₂)))) =
          (P.tgt (rest.get (finObjEquiv.{0} rest.length u₂))).mapDomain (Equiv.refl S)
        have hi : finObjEquiv.{0} (rest.length + 1) (eT (Sum.inr u₂)) =
            (finObjEquiv.{0} rest.length u₂).succ := by
          dsimp only [eT, Equiv.trans_apply, Equiv.sumCongr_apply]
          rw [Equiv.apply_symm_apply]; rfl
        rw [hi, Equiv.coe_refl, Finsupp.mapDomain_id]; rfl

/-- Decomposition of an identity-cospan open Petri net into single-transition factors along any
duplicate-free exhaustive list `l` of its transitions. -/
theorem decomp_atomic_idCospan {S : FintypeCat.{0}} (P : PetriNet S)
    (l : List P.transitions) (hl : l.Nodup) (hmem : ∀ τ : P.transitions, τ ∈ l) :
    OPetri.mk (X := OPetri.of S) (Y := OPetri.of S) (OPetri.idCospanRep P) =
      listComp (l.map (OPetri.singleTransNet P)) := by
  classical
  rw [listComp_singleTransNet_eq_restrictList]
  let eL : Fin l.length ≃ P.transitions := List.Nodup.getEquivOfForallMemList l hl hmem
  let eT : P.transitions ≃ finObj.{0} l.length := eL.symm.trans (finObjEquiv.{0} l.length).symm
  refine (OPetri.mk_eq_mk_iff _ _).mpr ⟨⟨⟨Equiv.refl _, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    eT, fun τ ↦ ?_, fun τ ↦ ?_⟩⟩
  · change P.src (l.get (finObjEquiv.{0} l.length (eT τ))) = (P.src τ).mapDomain (Equiv.refl S)
    have hi : finObjEquiv.{0} l.length (eT τ) = eL.symm τ :=
      (finObjEquiv.{0} l.length).apply_symm_apply (eL.symm τ)
    rw [hi, Equiv.coe_refl, Finsupp.mapDomain_id]
    exact congrArg P.src (eL.apply_symm_apply τ)
  · change P.tgt (l.get (finObjEquiv.{0} l.length (eT τ))) = (P.tgt τ).mapDomain (Equiv.refl S)
    have hi : finObjEquiv.{0} l.length (eT τ) = eL.symm τ :=
      (finObjEquiv.{0} l.length).apply_symm_apply (eL.symm τ)
    rw [hi, Equiv.coe_refl, Finsupp.mapDomain_id]
    exact congrArg P.tgt (eL.apply_symm_apply τ)

/-- **Remark `rmk:decomp-order` in `OPetri`**: permuting the ordering of single-transition factors
does not change their composite. -/
theorem decomp_atomic_perm {S : FintypeCat.{0}} (P : PetriNet S)
    {l₁ l₂ : List P.transitions} (h : l₁.Perm l₂) :
    listComp (l₁.map (OPetri.singleTransNet P)) = listComp (l₂.map (OPetri.singleTransNet P)) := by
  induction h with
  | nil => rfl
  | cons τ _ ih => simp only [List.map_cons, listComp_cons, ih]
  | swap τ₁ τ₂ rest =>
    simp only [List.map_cons, listComp_cons, ← Category.assoc]
    exact congrArg (· ≫ listComp (rest.map (OPetri.singleTransNet P)))
      (OPetri.mk_idCospanRep_comm _ _)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **Remark `rmk:decomp-order` in `MOPetri`**: permuting the ordering of single-transition mope
factors does not change their composite. -/
theorem mope_decomp_atomic_perm {S : FintypeCat.{0}} (P : PetriNet S)
    {l₁ l₂ : List P.transitions} (h : l₁.Perm l₂) :
    mopeListComp (l₁.map (MOPetri.singleTransNet P)) =
      mopeListComp (l₂.map (MOPetri.singleTransNet P)) := by
  apply InducedWideCategory.Hom.ext
  rw [mopeListComp_hom, mopeListComp_hom, List.map_map, List.map_map]
  have hEq : ((fun x : MOPetri.of S ⟶ MOPetri.of S ↦ x.hom) ∘ MOPetri.singleTransNet P) =
      OPetri.singleTransNet P := funext fun τ ↦ MOPetri.singleTransNet_hom P τ
  rw [hEq]; exact decomp_atomic_perm P h

/-- **Lemma `lemma:decomp-atomic` in `OPetri`** (together with Remarks 3.4 and 3.5): every open
Petri net `f : X ⟶ Y` decomposes as `q ≫ g₁ ≫ ⋯ ≫ g_N ≫ q'` where `q, q'` are transitionless
(and monic when `f` is monic) and each `g_i` is an identity-cospan single-transition net
conjugated to a body net tensored with an identity net. -/
theorem lemma_decomp_atomic {X Y : OPetri} (f : X ⟶ Y) :
    ∃ (S : FintypeCat.{0}) (q : X ⟶ OPetri.of S) (gs : List (OPetri.of S ⟶ OPetri.of S))
      (q' : OPetri.of S ⟶ Y),
      OPetri.isTransitionless q ∧ OPetri.isTransitionless q' ∧
        f = q ≫ listComp gs ≫ q' ∧
        q ≫ q' = OPetri.ofCospan.map (OPetri.toCospan.map f) ∧
        (isMonicOpenPetri f → isMonicOpenPetri q ∧ isMonicOpenPetri q') ∧
        (∀ g ∈ gs,
          ∃ (G : PetriNet S),
            g = OPetri.mk (X := OPetri.of S) (Y := OPetri.of S) (OPetri.idCospanRep G) ∧
            Nat.card G.transitions = 1 ∧
            ∃ (β : PetriNet.BodyType) (S₀ : FintypeCat.{0})
              (e : (OPetri.of S : OPetri) ≃
                (OPetri.of (finObj.{0} β.card) ⊗ OPetri.of S₀ : OPetri)),
              g = (OPetri.isoOfEquiv (X := OPetri.of S)
                    (Y := OPetri.of (finObj.{0} β.card) ⊗ OPetri.of S₀) e).hom ≫
                  (OPetri.bodyNet β ⊗ₘ 𝟙 (OPetri.of S₀)) ≫
                  (OPetri.isoOfEquiv (X := OPetri.of S)
                    (Y := OPetri.of (finObj.{0} β.card) ⊗ OPetri.of S₀) e).inv) := by
  obtain ⟨S, q, P, q', hq, hq', hf, hqq', hmon⟩ := lemma_extract_net f
  let _ : Fintype P.transitions := P.transitions.fintype
  let l : List P.transitions := (Finset.univ : Finset P.transitions).toList
  refine ⟨S, q, l.map (OPetri.singleTransNet P), q', hq, hq', ?_, hqq', hmon, ?_⟩
  · rw [hf, decomp_atomic_idCospan P l (Finset.nodup_toList _)
      (fun τ ↦ Finset.mem_toList.mpr (Finset.mem_univ τ))]
  · intro g hg
    obtain ⟨τ, _, rfl⟩ := List.mem_map.mp hg
    let G := P.singleTrans τ
    let τ₀ : G.transitions := (default : finObj.{0} 1)
    have huniq : ∀ u : G.transitions, u = τ₀ := fun u ↦ Subsingleton.elim (α := finObj.{0} 1) u τ₀
    obtain ⟨e, he⟩ := OPetri.mk_idCospanRep_single_trans_eq_bodyNet_tensor_id G τ₀ huniq
    refine ⟨G, rfl, Nat.card_eq_one_iff_exists.mpr ⟨τ₀, huniq⟩, G.bodyType τ₀,
      FintypeCat.of { σ : S // ¬ G.Participates τ₀ σ }, e, he⟩

/-- **Lemma `lemma:decomp-atomic` in `MOPetri`** (together with Remarks 3.4 and 3.5): every mope
net `f : X ⟶ Y` decomposes as `q ≫ g₁ ≫ ⋯ ≫ g_N ≫ q'` in `MOPetri`, where `q, q'` are
transitionless mope nets with `q ≫ q' = ofMonicCospan (toCospan f)` and each `g_i` conjugates to
`MOPetri.bodyNet β ⊗ₘ 𝟙 S₀`. -/
theorem mope_decomp_atomic {X Y : MOPetri} (f : X ⟶ Y) :
    ∃ (S : FintypeCat.{0}) (q : X ⟶ MOPetri.of S) (gs : List (MOPetri.of S ⟶ MOPetri.of S))
      (q' : MOPetri.of S ⟶ Y),
      MOPetri.isTransitionless q ∧ MOPetri.isTransitionless q' ∧
        f = q ≫ mopeListComp gs ≫ q' ∧
        q ≫ q' = MOPetri.ofMonicCospan.map (MOPetri.toCospan.map f) ∧
        (∀ g ∈ gs,
          ∃ (G : PetriNet S),
            g = MOPetri.mk (X := MOPetri.of S) (Y := MOPetri.of S) (OPetri.idCospanRep G)
              (OPetri.idCospanRep_isMonic G) ∧
            Nat.card G.transitions = 1 ∧
            ∃ (β : PetriNet.BodyType) (S₀ : FintypeCat.{0})
              (e : (OPetri.of S : OPetri) ≃
                (OPetri.of (finObj.{0} β.card) ⊗ OPetri.of S₀ : OPetri)),
              g = (MOPetri.equivIso (X := MOPetri.of S)
                    (Y := MOPetri.of (finObj.{0} β.card) ⊗ MOPetri.of S₀) e).hom ≫
                  (MOPetri.bodyNet β ⊗ₘ 𝟙 (MOPetri.of S₀)) ≫
                  (MOPetri.equivIso (X := MOPetri.of S)
                    (Y := MOPetri.of (finObj.{0} β.card) ⊗ MOPetri.of S₀) e).inv) := by
  obtain ⟨S, q, P, q', hq, hq', hf, hqq'⟩ := mope_extract_net f
  let _ : Fintype P.transitions := P.transitions.fintype
  let l : List P.transitions := (Finset.univ : Finset P.transitions).toList
  refine ⟨S, q, l.map (MOPetri.singleTransNet P), q', hq, hq', ?_, hqq', ?_⟩
  · rw [hf]
    congr 1; congr 1
    apply InducedWideCategory.Hom.ext
    rw [mopeListComp_hom, List.map_map]
    have hEq : ((fun x : MOPetri.of S ⟶ MOPetri.of S ↦ x.hom) ∘ MOPetri.singleTransNet P) =
        OPetri.singleTransNet P := funext fun τ ↦ MOPetri.singleTransNet_hom P τ
    have hL : (MOPetri.mk (X := MOPetri.of S) (Y := MOPetri.of S)
        (OPetri.idCospanRep P) (OPetri.idCospanRep_isMonic P)).hom =
        OPetri.mk (OPetri.idCospanRep P) :=
      MOPetri.inclusion_mk (X := MOPetri.of S) (Y := MOPetri.of S) _ _
    rw [hEq, hL]
    exact decomp_atomic_idCospan P l (Finset.nodup_toList _)
      (fun τ ↦ Finset.mem_toList.mpr (Finset.mem_univ τ))
  · intro g hg
    obtain ⟨τ, _, rfl⟩ := List.mem_map.mp hg
    let G := P.singleTrans τ
    let τ₀ : G.transitions := (default : finObj.{0} 1)
    have huniq : ∀ u : G.transitions, u = τ₀ := fun u ↦ Subsingleton.elim (α := finObj.{0} 1) u τ₀
    obtain ⟨e, he⟩ := MOPetri.mk_idCospanRep_single_trans_eq_bodyNet_tensor_id G τ₀ huniq
    refine ⟨G, rfl, Nat.card_eq_one_iff_exists.mpr ⟨τ₀, huniq⟩, G.bodyType τ₀,
      FintypeCat.of { σ : S // ¬ G.Participates τ₀ σ }, e, he⟩

end DecompAtomic

section DecompPMN

/-- Iterated tensor object `finObj (m₁ + n₁) ⊗ ⋯ ⊗ finObj (m_N + n_N) ⊗ 0` in `OPetri`. -/
@[expose] noncomputable def bodyObjList : List (ℕ × ℕ) → OPetri
  | [] => 𝟙_ OPetri
  | (m, n) :: rest => OPetri.of (finObj.{0} (m + n)) ⊗ bodyObjList rest

@[simp, grind =] theorem bodyObjList_nil : bodyObjList [] = 𝟙_ OPetri := rfl
@[simp, grind =] theorem bodyObjList_cons (m n : ℕ) (rest : List (ℕ × ℕ)) :
    bodyObjList ((m, n) :: rest) = OPetri.of (finObj.{0} (m + n)) ⊗ bodyObjList rest := rfl

/-- Iterated tensor product `𝒫_{m₁,n₁} ⊗ₘ ⋯ ⊗ₘ 𝒫_{m_N,n_N} ⊗ₘ 𝟙 0` in `OPetri`. -/
noncomputable def bodyNetMNList : (dims : List (ℕ × ℕ)) → (bodyObjList dims ⟶ bodyObjList dims)
  | [] => 𝟙 (𝟙_ OPetri)
  | (m, n) :: rest => OPetri.bodyNetMN m n ⊗ₘ bodyNetMNList rest

@[simp, grind =] theorem bodyNetMNList_nil : bodyNetMNList [] = 𝟙 (𝟙_ OPetri) := (rfl)
@[simp, grind =] theorem bodyNetMNList_cons (m n : ℕ) (rest : List (ℕ × ℕ)) :
    bodyNetMNList ((m, n) :: rest) = OPetri.bodyNetMN m n ⊗ₘ bodyNetMNList rest := (rfl)

/-- Decorating Petri net corresponding to `bodyNetMNList dims`. -/
private noncomputable def bodyPetriList :
    (dims : List (ℕ × ℕ)) → PetriNet (bodyObjList dims).asFintype
  | [] => PetriNet.empty (finObj.{0} 0)
  | (m, n) :: rest => (PetriNet.pMN m n).sum (bodyPetriList rest)

private theorem bodyNetMNList_eq_mk_idCospanRep (dims : List (ℕ × ℕ)) :
    bodyNetMNList dims =
      OPetri.mk (X := bodyObjList dims) (Y := bodyObjList dims)
        (OPetri.idCospanRep (bodyPetriList dims)) := by
  induction dims with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨m, n⟩
    rw [bodyNetMNList_cons, ih, OPetri.bodyNetMN_def]
    exact OPetri.mk_idCospanRep_tensorHom (PetriNet.pMN m n) (bodyPetriList rest)

private noncomputable def pMNTransEquiv (m n : ℕ) : (PetriNet.pMN m n).transitions ≃ Fin 1 :=
  (Equiv.cast (congrArg (fun X : FintypeCat.{0} ↦ X.obj) (PetriNet.pMN_transitions m n))).trans
    (finObjEquiv.{0} 1)

private noncomputable def sigmaFinEquiv {S : FintypeCat.{0}} (v : S →₀ ℕ) (k : ℕ)
    (hk : (v.sum fun _ n ↦ n) = k) : (Σ σ : S, Fin (v σ)) ≃ Fin k := by
  let _ : Fintype S := S.fintype
  have hCard : Fintype.card (Σ σ : S, Fin (v σ)) = k := by
    rw [Fintype.card_sigma, ← hk, Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    simp only [Fintype.card_fin]
  exact (Fintype.equivFin (Σ σ : S, Fin (v σ))).trans (Fin.castOrderIso hCard).toEquiv

private noncomputable def transSpeciesEquiv {S : FintypeCat.{0}} (P : PetriNet S)
    (τ : P.transitions) :
    ((Σ σ : S, Fin (P.src τ σ)) ⊕ (Σ σ : S, Fin (P.tgt τ σ))) ≃
      finObj.{0} (P.inputArcs τ + P.outputArcs τ) :=
  (Equiv.sumCongr
    (sigmaFinEquiv (P.src τ) (P.inputArcs τ) (PetriNet.inputArcs_def P τ).symm)
    (sigmaFinEquiv (P.tgt τ) (P.outputArcs τ) (PetriNet.outputArcs_def P τ).symm)).trans
      ((finSumFinEquiv (m := P.inputArcs τ) (n := P.outputArcs τ)).trans
        (finObjEquiv.{0} (P.inputArcs τ + P.outputArcs τ)).symm)

private noncomputable def transSpeciesProj {S : FintypeCat.{0}} (P : PetriNet S)
    (τ : P.transitions) : finObj.{0} (P.inputArcs τ + P.outputArcs τ) ⟶ S :=
  homMk (Sum.elim (fun x : Σ σ : S, Fin (P.src τ σ) ↦ x.1)
    (fun y : Σ σ : S, Fin (P.tgt τ σ) ↦ y.1) ∘ (transSpeciesEquiv P τ).symm)

private theorem transSpeciesProj_mapDomain {S : FintypeCat.{0}} [Fintype S] [DecidableEq S]
    (P : PetriNet S) (τ : P.transitions)
    (v : finObj.{0} (P.inputArcs τ + P.outputArcs τ) →₀ ℕ) (w : S →₀ ℕ)
    (hEval : ∀ σ : S,
      ∑ y : (Σ σ' : S, Fin (P.src τ σ')) ⊕ (Σ σ' : S, Fin (P.tgt τ σ')),
        (if transSpeciesProj P τ (transSpeciesEquiv P τ y) = σ
          then v (transSpeciesEquiv P τ y) else 0) = w σ) :
    v.mapDomain (transSpeciesProj P τ) = w := by
  let m := P.inputArcs τ
  let n := P.outputArcs τ
  let e := transSpeciesEquiv P τ
  let h := transSpeciesProj P τ
  let _ : Fintype (finObj.{0} (m + n)) :=
    Fintype.ofEquiv (Fin (m + n)) (finObjEquiv.{0} (m + n)).symm
  ext σ
  rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  simp only [Finsupp.single_apply]
  have hReindex :
      ∑ x : finObj.{0} (m + n), (if h x = σ then v x else 0) =
        ∑ y : (Σ σ' : S, Fin (P.src τ σ')) ⊕ (Σ σ' : S, Fin (P.tgt τ σ')),
          (if h (e y) = σ then v (e y) else 0) :=
    (Equiv.sum_comp e fun x ↦ if h x = σ then v x else 0).symm
  exact hReindex.trans (hEval σ)

private theorem transSpeciesProj_mapDomain_src {S : FintypeCat.{0}} (P : PetriNet S)
    (τ : P.transitions) (u : (PetriNet.pMN (P.inputArcs τ) (P.outputArcs τ)).transitions) :
    ((PetriNet.pMN (P.inputArcs τ) (P.outputArcs τ)).src u).mapDomain (transSpeciesProj P τ) =
      P.src τ := by
  let _ : Fintype S := S.fintype
  classical
  refine transSpeciesProj_mapDomain P τ _ (P.src τ) fun σ ↦ ?_
  rw [Fintype.sum_sum_type]
  have hR : ∑ y : Σ σ' : S, Fin (P.tgt τ σ'),
      (if transSpeciesProj P τ (transSpeciesEquiv P τ (Sum.inr y)) = σ
        then (PetriNet.pMN (P.inputArcs τ) (P.outputArcs τ)).src u
          (transSpeciesEquiv P τ (Sum.inr y)) else 0) = 0 :=
    Finset.sum_eq_zero fun y _ ↦ by
      rw [show (PetriNet.pMN (P.inputArcs τ) (P.outputArcs τ)).src u
          (transSpeciesEquiv P τ (Sum.inr y)) = 0 from PetriNet.pMN_src_natAdd _ _ u _, ite_self]
  rw [hR, add_zero, Fintype.sum_sigma]
  have hL : ∑ σ' : S, ∑ k : Fin (P.src τ σ'),
      (if transSpeciesProj P τ (transSpeciesEquiv P τ (Sum.inl ⟨σ', k⟩)) = σ
        then (PetriNet.pMN (P.inputArcs τ) (P.outputArcs τ)).src u
          (transSpeciesEquiv P τ (Sum.inl ⟨σ', k⟩)) else 0) =
      ∑ σ' : S, ∑ _ : Fin (P.src τ σ'), if σ' = σ then 1 else 0 := by
    refine Finset.sum_congr rfl fun σ' _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    have hproj : transSpeciesProj P τ (transSpeciesEquiv P τ (Sum.inl ⟨σ', k⟩)) = σ' := by
      change Sum.elim _ _ ((transSpeciesEquiv P τ).symm
        (transSpeciesEquiv P τ (Sum.inl ⟨σ', k⟩))) = _
      rw [Equiv.symm_apply_apply]; rfl
    rw [hproj, show (PetriNet.pMN (P.inputArcs τ) (P.outputArcs τ)).src u
        (transSpeciesEquiv P τ (Sum.inl ⟨σ', k⟩)) = 1 from PetriNet.pMN_src_castAdd _ _ u _]
  rw [hL]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem transSpeciesProj_mapDomain_tgt {S : FintypeCat.{0}} (P : PetriNet S)
    (τ : P.transitions) (u : (PetriNet.pMN (P.inputArcs τ) (P.outputArcs τ)).transitions) :
    ((PetriNet.pMN (P.inputArcs τ) (P.outputArcs τ)).tgt u).mapDomain (transSpeciesProj P τ) =
      P.tgt τ := by
  let _ : Fintype S := S.fintype
  classical
  refine transSpeciesProj_mapDomain P τ _ (P.tgt τ) fun σ ↦ ?_
  rw [Fintype.sum_sum_type]
  have hL : ∑ x : Σ σ' : S, Fin (P.src τ σ'),
      (if transSpeciesProj P τ (transSpeciesEquiv P τ (Sum.inl x)) = σ
        then (PetriNet.pMN (P.inputArcs τ) (P.outputArcs τ)).tgt u
          (transSpeciesEquiv P τ (Sum.inl x)) else 0) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by
      rw [show (PetriNet.pMN (P.inputArcs τ) (P.outputArcs τ)).tgt u
          (transSpeciesEquiv P τ (Sum.inl x)) = 0 from PetriNet.pMN_tgt_castAdd _ _ u _, ite_self]
  rw [hL, zero_add, Fintype.sum_sigma]
  have hR : ∑ σ' : S, ∑ k : Fin (P.tgt τ σ'),
      (if transSpeciesProj P τ (transSpeciesEquiv P τ (Sum.inr ⟨σ', k⟩)) = σ
        then (PetriNet.pMN (P.inputArcs τ) (P.outputArcs τ)).tgt u
          (transSpeciesEquiv P τ (Sum.inr ⟨σ', k⟩)) else 0) =
      ∑ σ' : S, ∑ _ : Fin (P.tgt τ σ'), if σ' = σ then 1 else 0 := by
    refine Finset.sum_congr rfl fun σ' _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    have hproj : transSpeciesProj P τ (transSpeciesEquiv P τ (Sum.inr ⟨σ', k⟩)) = σ' := by
      change Sum.elim _ _ ((transSpeciesEquiv P τ).symm
        (transSpeciesEquiv P τ (Sum.inr ⟨σ', k⟩))) = _
      rw [Equiv.symm_apply_apply]; rfl
    rw [hproj, show (PetriNet.pMN (P.inputArcs τ) (P.outputArcs τ)).tgt u
        (transSpeciesEquiv P τ (Sum.inr ⟨σ', k⟩)) = 1 from PetriNet.pMN_tgt_natAdd _ _ u _]
  rw [hR]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem transSpeciesProj_hit {S : FintypeCat.{0}} (P : PetriNet S)
    (τ : P.transitions) {σ : S} (hpart : P.Participates τ σ) :
    ∃ x : finObj.{0} (P.inputArcs τ + P.outputArcs τ), transSpeciesProj P τ x = σ := by
  rcases (PetriNet.participates_iff P τ σ).mp hpart with hs | ht
  · refine ⟨transSpeciesEquiv P τ (Sum.inl ⟨σ, ⟨0, Nat.pos_of_ne_zero hs⟩⟩), ?_⟩
    change Sum.elim _ _ ((transSpeciesEquiv P τ).symm (transSpeciesEquiv P τ _)) = σ
    rw [Equiv.symm_apply_apply]; rfl
  · refine ⟨transSpeciesEquiv P τ (Sum.inr ⟨σ, ⟨0, Nat.pos_of_ne_zero ht⟩⟩), ?_⟩
    change Sum.elim _ _ ((transSpeciesEquiv P τ).symm (transSpeciesEquiv P τ _)) = σ
    rw [Equiv.symm_apply_apply]; rfl

private noncomputable def dimsOfList {S : FintypeCat.{0}} (P : PetriNet S)
    (l : List P.transitions) : List (ℕ × ℕ) :=
  l.map fun τ ↦ (P.inputArcs τ, P.outputArcs τ)

private noncomputable def projList {S : FintypeCat.{0}} (P : PetriNet S) :
    (l : List P.transitions) → ((bodyObjList (dimsOfList P l)).asFintype ⟶ S)
  | [] => initialHom S
  | τ :: rest => homMk (Sum.elim (transSpeciesProj P τ) (projList P rest))

private theorem projList_hit {S : FintypeCat.{0}} (P : PetriNet S) :
    ∀ {l : List P.transitions} {τ : P.transitions} (_ : τ ∈ l) {σ : S},
      P.Participates τ σ → ∃ x : (bodyObjList (dimsOfList P l)).asFintype, projList P l x = σ
  | [], _, hmem, _, _ => by cases hmem
  | τ' :: rest, τ, hmem, σ, hpart => by
    rcases List.mem_cons.mp hmem with rfl | hrest
    · obtain ⟨x, hx⟩ := transSpeciesProj_hit P τ hpart; exact ⟨Sum.inl x, hx⟩
    · obtain ⟨y, hy⟩ := projList_hit P hrest hpart; exact ⟨Sum.inr y, hy⟩

private noncomputable def mapSpecies_bodyPetriList_iso {S : FintypeCat.{0}} (P : PetriNet S) :
    (l : List P.transitions) →
      PetriNet.FixedSpeciesIso
        ((bodyPetriList (dimsOfList P l)).mapSpecies (projList P l))
        (restrictList P l)
  | [] =>
    { transEquiv := Equiv.refl _
      src_comm := fun u ↦ Fin.elim0 u.down
      tgt_comm := fun u ↦ Fin.elim0 u.down }
  | τ :: rest => by
    let ih := mapSpecies_bodyPetriList_iso P rest
    let eT : ((bodyPetriList (dimsOfList P (τ :: rest))).mapSpecies
          (projList P (τ :: rest))).transitions ≃ (restrictList P (τ :: rest)).transitions :=
      (Equiv.sumCongr (pMNTransEquiv (P.inputArcs τ) (P.outputArcs τ))
        (ih.transEquiv.trans (finObjEquiv.{0} rest.length))).trans
          ((finOneSumEquiv rest.length).trans (finObjEquiv.{0} (rest.length + 1)).symm)
    refine ⟨eT, fun u ↦ ?_, fun u ↦ ?_⟩
    · rcases u with u₁ | u₂
      · have h1 := mapDomain_comp_eq ((PetriNet.pMN (P.inputArcs τ) (P.outputArcs τ)).src u₁)
          Sum.inl (projList P (τ :: rest)) (transSpeciesProj P τ) fun _ ↦ rfl
        have h2 : (restrictList P (τ :: rest)).src (eT (Sum.inl u₁)) = P.src τ := by
          change P.src ((τ :: rest).get (finObjEquiv.{0} (rest.length + 1) (eT (Sum.inl u₁)))) = _
          have hi : finObjEquiv.{0} (rest.length + 1) (eT (Sum.inl u₁)) = 0 :=
            (finObjEquiv.{0} (rest.length + 1)).apply_symm_apply _
          rw [hi]; rfl
        exact h2.trans ((transSpeciesProj_mapDomain_src P τ u₁).symm.trans h1.symm)
      · have h1 := mapDomain_comp_eq ((bodyPetriList (dimsOfList P rest)).src u₂)
          Sum.inr (projList P (τ :: rest)) (projList P rest) fun _ ↦ rfl
        have h2 : (restrictList P (τ :: rest)).src (eT (Sum.inr u₂)) =
            (restrictList P rest).src (ih.transEquiv u₂) := by
          change P.src ((τ :: rest).get (finObjEquiv.{0} (rest.length + 1) (eT (Sum.inr u₂)))) = _
          have hi : finObjEquiv.{0} (rest.length + 1) (eT (Sum.inr u₂)) =
              (finObjEquiv.{0} rest.length (ih.transEquiv u₂)).succ :=
            (finObjEquiv.{0} (rest.length + 1)).apply_symm_apply _
          rw [hi]; rfl
        exact h2.trans ((ih.src_comm u₂).trans h1.symm)
    · rcases u with u₁ | u₂
      · have h1 := mapDomain_comp_eq ((PetriNet.pMN (P.inputArcs τ) (P.outputArcs τ)).tgt u₁)
          Sum.inl (projList P (τ :: rest)) (transSpeciesProj P τ) fun _ ↦ rfl
        have h2 : (restrictList P (τ :: rest)).tgt (eT (Sum.inl u₁)) = P.tgt τ := by
          change P.tgt ((τ :: rest).get (finObjEquiv.{0} (rest.length + 1) (eT (Sum.inl u₁)))) = _
          have hi : finObjEquiv.{0} (rest.length + 1) (eT (Sum.inl u₁)) = 0 :=
            (finObjEquiv.{0} (rest.length + 1)).apply_symm_apply _
          rw [hi]; rfl
        exact h2.trans ((transSpeciesProj_mapDomain_tgt P τ u₁).symm.trans h1.symm)
      · have h1 := mapDomain_comp_eq ((bodyPetriList (dimsOfList P rest)).tgt u₂)
          Sum.inr (projList P (τ :: rest)) (projList P rest) fun _ ↦ rfl
        have h2 : (restrictList P (τ :: rest)).tgt (eT (Sum.inr u₂)) =
            (restrictList P rest).tgt (ih.transEquiv u₂) := by
          change P.tgt ((τ :: rest).get (finObjEquiv.{0} (rest.length + 1) (eT (Sum.inr u₂)))) = _
          have hi : finObjEquiv.{0} (rest.length + 1) (eT (Sum.inr u₂)) =
              (finObjEquiv.{0} rest.length (ih.transEquiv u₂)).succ :=
            (finObjEquiv.{0} (rest.length + 1)).apply_symm_apply _
          rw [hi]; rfl
        exact h2.trans ((ih.tgt_comm u₂).trans h1.symm)

/-- **Lemma `lemma:decomp` (Decomposition of Open Petri Nets)**: every open Petri net `f : X ⟶ Y`
factors as `q ≫ (𝟙 S₀ ⊗ₘ (𝒫_{m₁,n₁} ⊗ₘ ⋯ ⊗ₘ 𝒫_{m_N,n_N} ⊗ₘ 𝟙 0)) ≫ q'`, where `q` and `q'`
are transitionless open Petri nets and `S₀` is the set of non-participating species. -/
theorem lemma_decomp {X Y : OPetri} (f : X ⟶ Y) :
    ∃ (S₀ : FintypeCat.{0}) (dims : List (ℕ × ℕ))
      (q : X ⟶ OPetri.of S₀ ⊗ bodyObjList dims)
      (q' : OPetri.of S₀ ⊗ bodyObjList dims ⟶ Y),
      OPetri.isTransitionless q ∧ OPetri.isTransitionless q' ∧
        f = q ≫ (𝟙 (OPetri.of S₀) ⊗ₘ bodyNetMNList dims) ≫ q' := by
  classical
  obtain ⟨P, rfl⟩ := OPetri.exists_mk f
  let S : FintypeCat.{0} := P.cospan.apex
  let _ : Fintype P.net.transitions := P.net.transitions.fintype
  let l : List P.net.transitions := (Finset.univ : Finset P.net.transitions).toList
  have hlNodup : l.Nodup := Finset.nodup_toList _
  have hlMem : ∀ τ : P.net.transitions, τ ∈ l := fun τ ↦
    Finset.mem_toList.mpr (Finset.mem_univ τ)
  let S₀ : FintypeCat.{0} :=
    FintypeCat.of { σ : S // ∀ τ : P.net.transitions, ¬ P.net.Participates τ σ }
  let dims := dimsOfList P.net l
  let STilde : FintypeCat.{0} := (OPetri.of S₀ ⊗ bodyObjList dims).asFintype
  let hTilde : STilde ⟶ S := homMk (Sum.elim Subtype.val (projList P.net l))
  have hSurj : Function.Surjective hTilde := by
    intro σ
    by_cases h : ∀ τ : P.net.transitions, ¬ P.net.Participates τ σ
    · exact ⟨Sum.inl ⟨σ, h⟩, rfl⟩
    · push Not at h; obtain ⟨τ, hpart⟩ := h
      obtain ⟨x, hx⟩ := projList_hit P.net (hlMem τ) hpart
      exact ⟨Sum.inr x, hx⟩
  let Q : OpenPetriRep X.asFintype STilde := OpenPetriRep.ofCospan ⟨S, P.cospan.inl, hTilde⟩
  let Q' : OpenPetriRep STilde Y.asFintype := OpenPetriRep.ofCospan ⟨S, hTilde, P.cospan.inr⟩
  refine ⟨S₀, dims, OPetri.mk Q, OPetri.mk Q',
    (OPetri.isTransitionless_mk Q).mpr instIsEmptyFinObjZero,
    (OPetri.isTransitionless_mk Q').mpr instIsEmptyFinObjZero, ?_⟩
  let G : PetriNet STilde := (PetriNet.empty S₀).sum (bodyPetriList dims)
  have hMid : (𝟙 (OPetri.of S₀) ⊗ₘ bodyNetMNList dims) =
      OPetri.mk (X := OPetri.of S₀ ⊗ bodyObjList dims) (Y := OPetri.of S₀ ⊗ bodyObjList dims)
        (OPetri.idCospanRep G) := by
    rw [OPetri.id_eq_mk, show OpenPetriRep.id S₀ = OPetri.idCospanRep (PetriNet.empty S₀) from rfl,
      bodyNetMNList_eq_mk_idCospanRep, OPetri.mk_idCospanRep_tensorHom]
  have hStep1 : OPetri.mk Q ≫ OPetri.mk (OPetri.idCospanRep G) =
      OPetri.mk (X := X) (Y := OPetri.of S₀ ⊗ bodyObjList dims)
        ⟨⟨S, P.cospan.inl, hTilde⟩, P.net⟩ := by
    rw [OPetri.mk_comp_mk]
    let eList := mapSpecies_bodyPetriList_iso P.net l
    let eL : Fin l.length ≃ P.net.transitions :=
      List.Nodup.getEquivOfForallMemList l hlNodup hlMem
    let eT : (Q.comp (OPetri.idCospanRep G)).net.transitions ≃ P.net.transitions :=
      (Equiv.emptySum (finObj.{0} 0) G.transitions).trans
        ((Equiv.emptySum (finObj.{0} 0) (bodyPetriList dims).transitions).trans
          (eList.transEquiv.trans ((finObjEquiv.{0} l.length).trans eL)))
    have hInl : ∀ σ : S, pushoutRightIdEquiv hTilde (pushoutInl hTilde (𝟙 STilde) σ) = σ :=
      fun σ ↦ by rw [pushoutInl_apply]; exact pushoutRightIdEquiv_mk_inl hTilde σ
    have hInr : ∀ s : STilde,
        pushoutRightIdEquiv hTilde (pushoutInr hTilde (𝟙 STilde) s) = hTilde s :=
      fun s ↦ by rw [pushoutInr_apply]; exact pushoutRightIdEquiv_mk_inr hTilde s
    refine (OPetri.mk_eq_mk_iff _ _).mpr ⟨⟨⟨pushoutRightIdEquiv hTilde,
      fun x ↦ hInl (P.cospan.inl x), fun y ↦ hInr y⟩, eT, fun u ↦ ?_, fun u ↦ ?_⟩⟩
    · rcases u with u₀ | (u₁ | u₂)
      · exact Fin.elim0 u₀.down
      · exact Fin.elim0 u₁.down
      · exact (eList.src_comm u₂).trans
          (mapDomain_comp_two ((bodyPetriList dims).src u₂) Sum.inr
            (pushoutInr hTilde (𝟙 STilde)) (pushoutRightIdEquiv hTilde) (projList P.net l)
            fun x ↦ hInr (Sum.inr x)).symm
    · rcases u with u₀ | (u₁ | u₂)
      · exact Fin.elim0 u₀.down
      · exact Fin.elim0 u₁.down
      · exact (eList.tgt_comm u₂).trans
          (mapDomain_comp_two ((bodyPetriList dims).tgt u₂) Sum.inr
            (pushoutInr hTilde (𝟙 STilde)) (pushoutRightIdEquiv hTilde) (projList P.net l)
            fun x ↦ hInr (Sum.inr x)).symm
  rw [hMid, ← Category.assoc, hStep1, OPetri.mk_comp_mk]
  have hSInl : ∀ σ : S, pushoutSurjectiveSelfEquiv hTilde hSurj (pushoutInl hTilde hTilde σ) = σ :=
    fun σ ↦ by rw [pushoutInl_apply]; exact pushoutSurjectiveSelfEquiv_mk_inl hTilde hSurj σ
  have hSInr : ∀ σ : S, pushoutSurjectiveSelfEquiv hTilde hSurj (pushoutInr hTilde hTilde σ) = σ :=
    fun σ ↦ by rw [pushoutInr_apply]; exact pushoutSurjectiveSelfEquiv_mk_inr hTilde hSurj σ
  refine ((OPetri.mk_eq_mk_iff _ _).mpr ⟨⟨⟨pushoutSurjectiveSelfEquiv hTilde hSurj,
    fun x ↦ hSInl (P.cospan.inl x), fun y ↦ hSInr (P.cospan.inr y)⟩,
    Equiv.sumEmpty P.net.transitions (finObj.{0} 0), fun u ↦ ?_, fun u ↦ ?_⟩⟩).symm
  · rcases u with τ | u₀
    · exact (mapDomain_comp_id (P.net.src τ) (pushoutInl hTilde hTilde)
        (pushoutSurjectiveSelfEquiv hTilde hSurj) hSInl).symm
    · exact Fin.elim0 u₀.down
  · rcases u with τ | u₀
    · exact (mapDomain_comp_id (P.net.tgt τ) (pushoutInl hTilde hTilde)
        (pushoutSurjectiveSelfEquiv hTilde hSurj) hSInl).symm
    · exact Fin.elim0 u₀.down

end DecompPMN

end Papers.arxiv_2303_01643
