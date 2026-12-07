module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tao Gu, Alexander V. Gheorghiu, David J.
   Pym, "Proof-theoretic Semantics for the Logic of Bunched Implications", arXiv:2311.16719
   (v2), https://arxiv.org/abs/2311.16719v2. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_16719.NBI
public import Papers.arxiv_2311_16719.Preliminary

import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.EquivFin

/-!
# Completeness of BI with Respect to Base-Extension Semantics

Formalization of Section 5 (`sec:completeness`) of *Proof-theoretic Semantics for the Logic of
Bunched Implications* (`arXiv:2311.16719v2`): atomic completeness (`AtComp`), subformula-closed
sets and atomizing maps `flat`/`nat`, the natural base `naturalBase`, the eight flat-connective
characterizations, flat equivalence (`Flat`) for formulas and bunches, sharpening (`Nat`) from
`naturalBase` to `NBIProves`, and completeness of `NBI` with respect to `Valid` over any infinite
atom type under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2311_16719.supportsCtx_map_atom_iff`: atomic completeness (`AtComp`).
- `Papers.arxiv_2311_16719.SubformulaClosed`,
  `Papers.arxiv_2311_16719.subformulaClosed_of_subformulas_subset`,
  `Papers.arxiv_2311_16719.subformulaClosed_finset`: subformula closure predicates and finitary
  subformula-closed sets `Γ.subformulas ∪ φ.subformulas`.
- `Papers.arxiv_2311_16719.exists_flat_nat`: existence of an atom-preserving injection `flat`
  and left inverse `nat` on any finite formula set over an infinite atom type.
- `Papers.arxiv_2311_16719.NaturalRule`, `Papers.arxiv_2311_16719.naturalBase`,
  `Papers.arxiv_2311_16719.mem_naturalBase_iff`: repaired natural base for a formula set `Ξ` and
  flattening map `flat`.
- `Papers.arxiv_2311_16719.naturalBase_mand_iff`, `naturalBase_wand_iff`,
  `naturalBase_mtop_iff`, `naturalBase_and_iff`, `naturalBase_imp_iff`, `naturalBase_top_iff`,
  `naturalBase_or_iff`, `naturalBase_bot_iff`: connective characterizations in extensions of
  `naturalBase`.
- `Papers.arxiv_2311_16719.supportsFormula_atom_flat_iff`,
  `Papers.arxiv_2311_16719.supportsBunch_map_atom_flat_iff`: flat equivalence (`Flat`).
- `Papers.arxiv_2311_16719.nbiProves_map_nat_of_baseDerives`: sharpening (`Nat`).
- `Papers.arxiv_2311_16719.completeness`: completeness of `NBI` for BI base-extension validity.

## Source correspondence

- `manuscript.tex` (`lem:atcomp`, lines 1888–1890, 1918–1939):
  `supportsCtx_map_atom_iff`.
- `fig:baseN` (lines 1816–1863, 1884): `NaturalRule`, `naturalBase`.
- `prop:flat-connective` (lines 1944–1985): `naturalBase_mand_iff`, `naturalBase_wand_iff`,
  `naturalBase_mtop_iff`, `naturalBase_and_iff`, `naturalBase_imp_iff`, `naturalBase_top_iff`,
  `naturalBase_or_iff`, `naturalBase_bot_iff`.
- `lem:flatequivalence` (lines 1892–1893, 1987–2047): `supportsFormula_atom_flat_iff`,
  `supportsBunch_map_atom_flat_iff`.
- `lem:sharpening` (lines 1895–1896, 2051–2069): `nbiProves_map_nat_of_baseDerives`.
- `thm:BI-BeS-completeness` (lines 1761–1763, 1910–1913): `completeness`.

## Formalization Notes

In Figure 5 (`fig:baseN`) and line 1884 of `arXiv:2311.16719v2`, the natural base is presented
with non-contextual `bot-elim` `(Δ♭ ▷ ⊥♭) ⇒ (Δ♭ ▷ p)` and with rule context bunches restricted to
`Bunches(Ξ)`. Here `naturalBase` uses the corrected contextual `bot-elim` schema
`(S ▷ ⊥♭) ⇒ (U(S) ▷ p)` and arbitrary `At`-bunch rule contexts `S, T, U` in place of the
`Bunches(Ξ)` restriction and non-contextual `bot-elim` in Figure 5 (`fig:baseN`).
-/

@[expose] public section

namespace Papers.arxiv_2311_16719

universe u

/-! ### Atomic Completeness (`AtComp`) -/

private theorem supportsCtx_map_atom_of_baseDerives {At : Type u} :
    ∀ (P : Bunch At) {B : Base At} (S : CtxBunch At) {p : At},
      BaseDerives B (S.plug P) p → SupportsCtx B S (P.map .atom) (.atom p)
  | .leaf q, B, S, p, hDer => by
    rw [supportsCtx_iff]
    intro X hBX U hU
    rw [Bunch.map_leaf, supportsBunch_leaf_iff, supportsFormula_atom_iff] at hU
    rw [supportsFormula_atom_iff]
    exact BaseDerives.cut S hU (BaseDerives.mono_base hBX hDer)
  | .aunit, B, S, p, hDer => by
    rw [supportsCtx_iff]
    intro X hBX U _
    rw [supportsFormula_atom_iff]
    have hW : BaseDerives X (S.plug (.acomma .aunit U)) p :=
      BaseDerives.weak S U (BaseDerives.mono_base hBX hDer)
    exact BaseDerives.exch S hW (BunchEquiv.aunit_acomma U)
  | .munit, B, S, p, hDer => by
    rw [supportsCtx_iff]
    intro X hBX U hU
    rw [Bunch.map_munit, supportsBunch_munit_iff] at hU
    rw [supportsFormula_atom_iff]
    exact BaseDerives.mono_bunchExt_ctx S hU (BaseDerives.mono_base hBX hDer)
  | .acomma P₁ P₂, B, S, p, hDer => by
    rw [supportsCtx_iff]
    intro X hBX U hU
    rw [Bunch.map_acomma, supportsBunch_acomma_iff_and] at hU
    rw [supportsFormula_atom_iff]
    have h1Ctx : SupportsCtx B (S.comp (.acommaLeft .hole P₂)) (P₁.map .atom) (.atom p) :=
      supportsCtx_map_atom_of_baseDerives P₁ (S.comp (.acommaLeft .hole P₂))
        (by rw [CtxBunch.plug_comp]; exact hDer)
    have h1 : BaseDerives X (S.plug (.acomma U P₂)) p := by
      have hf := supportsCtx_apply h1Ctx hBX hU.1
      rw [supportsFormula_atom_iff, CtxBunch.plug_comp] at hf
      exact hf
    have h2Ctx : SupportsCtx X (S.comp (.acommaRight U .hole)) (P₂.map .atom) (.atom p) :=
      supportsCtx_map_atom_of_baseDerives P₂ (S.comp (.acommaRight U .hole))
        (by rw [CtxBunch.plug_comp]; exact h1)
    have h2 : BaseDerives X (S.plug (.acomma U U)) p := by
      have hf := supportsCtx_apply h2Ctx Set.Subset.rfl hU.2
      rw [supportsFormula_atom_iff, CtxBunch.plug_comp] at hf
      exact hf
    exact BaseDerives.cont S h2
  | .mcomma P₁ P₂, B, S, p, hDer => by
    rw [supportsCtx_iff]
    intro X hBX U hU
    rw [Bunch.map_mcomma, supportsBunch_mcomma_iff] at hU
    rcases hU with ⟨Q₁, Q₂, hExt, hQ₁, hQ₂⟩
    rw [supportsFormula_atom_iff]
    have h1Ctx : SupportsCtx B (S.comp (.mcommaLeft .hole P₂)) (P₁.map .atom) (.atom p) :=
      supportsCtx_map_atom_of_baseDerives P₁ (S.comp (.mcommaLeft .hole P₂))
        (by rw [CtxBunch.plug_comp]; exact hDer)
    have h1 : BaseDerives X (S.plug (.mcomma Q₁ P₂)) p := by
      have hf := supportsCtx_apply h1Ctx hBX hQ₁
      rw [supportsFormula_atom_iff, CtxBunch.plug_comp] at hf
      exact hf
    have h2Ctx : SupportsCtx X (S.comp (.mcommaRight Q₁ .hole)) (P₂.map .atom) (.atom p) :=
      supportsCtx_map_atom_of_baseDerives P₂ (S.comp (.mcommaRight Q₁ .hole))
        (by rw [CtxBunch.plug_comp]; exact h1)
    have h2 : BaseDerives X (S.plug (.mcomma Q₁ Q₂)) p := by
      have hf := supportsCtx_apply h2Ctx Set.Subset.rfl hQ₂
      rw [supportsFormula_atom_iff, CtxBunch.plug_comp] at hf
      exact hf
    exact BaseDerives.mono_bunchExt_ctx S hExt h2

/-- Atomic completeness (`AtComp`): contextual support of an atomic bunch image `P.map .atom` for
an atom `p` in a contextual bunch `S` coincides with base derivability `S(P) ⊢_B p`. -/
theorem supportsCtx_map_atom_iff {At : Type u} (B : Base At) (S : CtxBunch At)
    (P : Bunch At) (p : At) :
    SupportsCtx B S (P.map .atom) (.atom p) ↔ BaseDerives B (S.plug P) p :=
  ⟨fun h => (supportsFormula_atom_iff B (S.plug P) p).mp
    (supportsCtx_apply h Set.Subset.rfl (supportsBunch_self B P)),
   fun h => supportsCtx_map_atom_of_baseDerives P S h⟩

/-! ### Subformula Closure and Atomizing Maps `flat` and `nat` -/

/-- Predicate expressing that a set of BI formulas `Ξ` is closed under immediate subformulas of
all binary connectives (`∧`, `∨`, `→`, `*`, `-*`). -/
def SubformulaClosed {At : Type u} (Ξ : Set (BIFormula At)) : Prop :=
  (∀ {φ ψ}, BIFormula.and φ ψ ∈ Ξ → φ ∈ Ξ ∧ ψ ∈ Ξ) ∧
  (∀ {φ ψ}, BIFormula.or φ ψ ∈ Ξ → φ ∈ Ξ ∧ ψ ∈ Ξ) ∧
  (∀ {φ ψ}, BIFormula.imp φ ψ ∈ Ξ → φ ∈ Ξ ∧ ψ ∈ Ξ) ∧
  (∀ {φ ψ}, BIFormula.mand φ ψ ∈ Ξ → φ ∈ Ξ ∧ ψ ∈ Ξ) ∧
  (∀ {φ ψ}, BIFormula.wand φ ψ ∈ Ξ → φ ∈ Ξ ∧ ψ ∈ Ξ)

/-- Any set of formulas containing `χ.subformulas` for each `χ ∈ Ξ` is subformula-closed. -/
theorem subformulaClosed_of_subformulas_subset {At : Type u} [DecidableEq At]
    {Ξ : Set (BIFormula At)}
    (hSub : ∀ {χ}, χ ∈ Ξ → (χ.subformulas : Set (BIFormula At)) ⊆ Ξ) :
    SubformulaClosed Ξ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro α β hmem
  · have hS := hSub hmem
    exact ⟨hS (by simp [BIFormula.self_mem_subformulas]),
      hS (by simp [BIFormula.self_mem_subformulas])⟩
  · have hS := hSub hmem
    exact ⟨hS (by simp [BIFormula.self_mem_subformulas]),
      hS (by simp [BIFormula.self_mem_subformulas])⟩
  · have hS := hSub hmem
    exact ⟨hS (by simp [BIFormula.self_mem_subformulas]),
      hS (by simp [BIFormula.self_mem_subformulas])⟩
  · have hS := hSub hmem
    exact ⟨hS (by simp [BIFormula.self_mem_subformulas]),
      hS (by simp [BIFormula.self_mem_subformulas])⟩
  · have hS := hSub hmem
    exact ⟨hS (by simp [BIFormula.self_mem_subformulas]),
      hS (by simp [BIFormula.self_mem_subformulas])⟩

private theorem bunch_subformulas_subset_of_mem {At : Type u} [DecidableEq At]
    {Γ : Bunch (BIFormula At)} {χ : BIFormula At}
    (h : χ ∈ Γ.subformulas) : χ.subformulas ⊆ Γ.subformulas := by
  induction Γ with
  | leaf ψ => exact BIFormula.subformulas_subset_of_mem h
  | aunit => simp at h
  | munit => simp at h
  | acomma Γ₁ Γ₂ ih₁ ih₂ =>
    simp only [Bunch.subformulas_acomma, Finset.mem_union] at h
    rcases h with h₁ | h₂
    · exact (ih₁ h₁).trans Finset.subset_union_left
    · exact (ih₂ h₂).trans Finset.subset_union_right
  | mcomma Γ₁ Γ₂ ih₁ ih₂ =>
    simp only [Bunch.subformulas_mcomma, Finset.mem_union] at h
    rcases h with h₁ | h₂
    · exact (ih₁ h₁).trans Finset.subset_union_left
    · exact (ih₂ h₂).trans Finset.subset_union_right

/-- The finite subformula union `Γ.subformulas ∪ φ.subformulas` is subformula-closed. -/
theorem subformulaClosed_finset {At : Type u} [DecidableEq At]
    (Γ : Bunch (BIFormula At)) (φ : BIFormula At) :
    SubformulaClosed
      ((Γ.subformulas ∪ φ.subformulas : Finset (BIFormula At)) : Set (BIFormula At)) := by
  refine subformulaClosed_of_subformulas_subset (fun {χ} hχ => ?_)
  simp only [Finset.mem_coe, Finset.mem_union] at hχ
  intro ψ hψ
  simp only [Finset.mem_coe, Finset.mem_union]
  rcases hχ with hΓ | hφ
  · exact Or.inl (bunch_subformulas_subset_of_mem hΓ hψ)
  · exact Or.inr (BIFormula.subformulas_subset_of_mem hφ hψ)

private def isAtom {At : Type u} : BIFormula At → Bool
  | .atom _ => true
  | _ => false

private def atomFinset {At : Type u} [DecidableEq At] (Ξ : Finset (BIFormula At)) : Finset At :=
  Ξ.biUnion fun
    | .atom p => {p}
    | _ => ∅

private theorem mem_atomFinset {At : Type u} [DecidableEq At] {Ξ : Finset (BIFormula At)}
    {p : At} : p ∈ atomFinset Ξ ↔ BIFormula.atom p ∈ Ξ := by
  simp only [atomFinset, Finset.mem_biUnion]
  constructor
  · rintro ⟨χ, hχ, hp⟩
    cases χ with
    | atom q =>
      simp only [Finset.mem_singleton] at hp
      subst hp
      exact hχ
    | _ => simp at hp
  · intro hp
    exact ⟨.atom p, hp, Finset.mem_singleton_self p⟩

private theorem exists_flat_nonAtom {At : Type u} [Infinite At]
    (avoid : Finset At) (S : Finset (BIFormula At))
    (hNonAtom : ∀ χ ∈ S, ∀ p : At, χ ≠ .atom p) :
    ∃ f : BIFormula At → At,
      (∀ p : At, f (.atom p) = p) ∧
      Set.InjOn f (S : Set (BIFormula At)) ∧
      (∀ χ ∈ S, f χ ∉ avoid) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨a₀, _⟩ := Infinite.exists_notMem_finset avoid
    refine ⟨fun χ => match χ with | .atom p => p | _ => a₀, ?_, ?_, ?_⟩
    · intro p; rfl
    · simp
    · simp
  | @insert ψ S hψ ih =>
    have hSub : ∀ χ ∈ S, ∀ p : At, χ ≠ .atom p :=
      fun χ hχ => hNonAtom χ (Finset.mem_insert_of_mem hχ)
    obtain ⟨f, hfAtom, hfInj, hfAvoid⟩ := ih hSub
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset (avoid ∪ S.image f)
    rw [Finset.mem_union, not_or, Finset.mem_image] at ha
    rcases ha with ⟨haAvoid, haImg⟩
    refine ⟨fun χ => if χ = ψ then a else f χ, ?_, ?_, ?_⟩
    · intro p
      have hne : BIFormula.atom p ≠ ψ := (hNonAtom ψ (Finset.mem_insert_self _ _) p).symm
      simp [hne, hfAtom p]
    · intro x hx y hy hxy
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
      by_cases hxψ : x = ψ <;> by_cases hyψ : y = ψ
      · exact hxψ.trans hyψ.symm
      · subst hxψ
        rcases hy with rfl | hyS
        · exact absurd rfl hyψ
        · simp only [↓reduceIte, hyψ] at hxy
          exact absurd ⟨y, hyS, hxy.symm⟩ haImg
      · subst hyψ
        rcases hx with rfl | hxS
        · exact absurd rfl hxψ
        · simp only [hxψ, ↓reduceIte] at hxy
          exact absurd ⟨x, hxS, hxy⟩ haImg
      · rcases hx with rfl | hxS
        · exact absurd rfl hxψ
        · rcases hy with rfl | hyS
          · exact absurd rfl hyψ
          · simp only [hxψ, hyψ, ↓reduceIte] at hxy
            exact hfInj hxS hyS hxy
    · intro χ hχ
      simp only [Finset.mem_insert] at hχ
      rcases hχ with rfl | hχS
      · simpa using haAvoid
      · by_cases hEq : χ = ψ
        · subst hEq; exact absurd hχS hψ
        · simp only [hEq, ↓reduceIte]
          exact hfAvoid χ hχS

/-- Given any finite set of BI formulas `Ξ` over an infinite atom type `At`, there exist maps
`flat : BIFormula At → At` and `nat : At → BIFormula At` such that `flat` fixes all atoms in `Ξ`,
`nat` is a left inverse to `flat` on `Ξ`, and `flat` is injective on `Ξ`. -/
theorem exists_flat_nat {At : Type u} [Infinite At] (Ξ : Finset (BIFormula At)) :
    ∃ (flat : BIFormula At → At) (nat : At → BIFormula At),
      (∀ p, .atom p ∈ Ξ → flat (.atom p) = p) ∧
      (∀ χ ∈ Ξ, nat (flat χ) = χ) ∧
      Set.InjOn flat (Ξ : Set (BIFormula At)) := by
  classical
  let nonAtoms : Finset (BIFormula At) := Ξ.filter (fun χ => !isAtom χ)
  have hNonAtom : ∀ χ ∈ nonAtoms, ∀ p : At, χ ≠ .atom p := by
    intro χ hχ p hEq
    subst hEq
    simp [nonAtoms, isAtom] at hχ
  obtain ⟨flat, hAtomAll, hInjNon, hAvoid⟩ :=
    exists_flat_nonAtom (atomFinset Ξ) nonAtoms hNonAtom
  have hInj : Set.InjOn flat (Ξ : Set (BIFormula At)) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe] at hx hy
    by_cases hxAtom : isAtom x <;> by_cases hyAtom : isAtom y
    · cases x <;> simp [isAtom] at hxAtom
      cases y <;> simp [isAtom] at hyAtom
      rw [hAtomAll _, hAtomAll _] at hxy
      exact congrArg BIFormula.atom hxy
    · cases x <;> simp [isAtom] at hxAtom
      have hyNon : y ∈ nonAtoms := by simp [nonAtoms, hy, hyAtom]
      have hpMem : _ ∈ atomFinset Ξ := mem_atomFinset.mpr hx
      rw [hAtomAll _] at hxy
      exact absurd (hxy ▸ hpMem) (hAvoid y hyNon)
    · cases y <;> simp [isAtom] at hyAtom
      have hxNon : x ∈ nonAtoms := by simp [nonAtoms, hx, hxAtom]
      have hqMem : _ ∈ atomFinset Ξ := mem_atomFinset.mpr hy
      rw [hAtomAll _] at hxy
      exact absurd (hxy.symm ▸ hqMem) (hAvoid x hxNon)
    · have hxNon : x ∈ nonAtoms := by simp [nonAtoms, hx, hxAtom]
      have hyNon : y ∈ nonAtoms := by simp [nonAtoms, hy, hyAtom]
      exact hInjNon hxNon hyNon hxy
  let nat : At → BIFormula At := fun a =>
    if h : ∃ χ ∈ Ξ, flat χ = a then h.choose else .atom a
  refine ⟨flat, nat, fun p _ => hAtomAll p, ?_, hInj⟩
  intro χ hχ
  have hex : ∃ χ' ∈ Ξ, flat χ' = flat χ := ⟨χ, hχ, rfl⟩
  have hChoose : nat (flat χ) = hex.choose := by
    simp only [nat, hex, ↓reduceDIte]
  rw [hChoose]
  exact hInj hex.choose_spec.1 hχ hex.choose_spec.2

/-! ### The Natural Base `naturalBase` -/

/-- Atomic rule schemas of the corrected natural base for a formula set `Ξ` and flattening map
`flat`, allowing arbitrary `At`-bunches `S, T` and `At`-contextual bunches `U` and contextualized
bottom elimination `(S ▷ flat ⊥) ⇒ (U(S) ▷ p)`. -/
inductive NaturalRule {At : Type u} (Ξ : Set (BIFormula At)) (flat : BIFormula At → At) :
    AtRule At → Prop
  /-- Multiplicative unit introduction `mtop-intro`. -/
  | mtopI :
      (.mtop : BIFormula At) ∈ Ξ →
      NaturalRule Ξ flat (AtRule.ofList [] ⟨.munit, flat .mtop⟩)
  /-- Multiplicative unit elimination `mtop-elim`. -/
  | mtopE (U : CtxBunch At) (S : Bunch At) (p : At) :
      (.mtop : BIFormula At) ∈ Ξ →
      NaturalRule Ξ flat (AtRule.ofList [⟨U.plug .munit, p⟩, ⟨S, flat .mtop⟩] ⟨U.plug S, p⟩)
  /-- Magic wand introduction `wand-intro`. -/
  | wandI {σ τ : BIFormula At} (S : Bunch At) :
      σ ∈ Ξ → τ ∈ Ξ → (.wand σ τ) ∈ Ξ →
      NaturalRule Ξ flat
        (AtRule.ofList [⟨.mcomma S (.leaf (flat σ)), flat τ⟩] ⟨S, flat (.wand σ τ)⟩)
  /-- Magic wand elimination `wand-elim`. -/
  | wandE {σ τ : BIFormula At} (S T : Bunch At) :
      σ ∈ Ξ → τ ∈ Ξ → (.wand σ τ) ∈ Ξ →
      NaturalRule Ξ flat
        (AtRule.ofList [⟨S, flat (.wand σ τ)⟩, ⟨T, flat σ⟩] ⟨.mcomma S T, flat τ⟩)
  /-- Multiplicative conjunction introduction `mand-intro`. -/
  | mandI {σ τ : BIFormula At} (S T : Bunch At) :
      σ ∈ Ξ → τ ∈ Ξ → (.mand σ τ) ∈ Ξ →
      NaturalRule Ξ flat
        (AtRule.ofList [⟨S, flat σ⟩, ⟨T, flat τ⟩] ⟨.mcomma S T, flat (.mand σ τ)⟩)
  /-- Multiplicative conjunction elimination `mand-elim`. -/
  | mandE {σ τ : BIFormula At} (U : CtxBunch At) (S : Bunch At) (p : At) :
      σ ∈ Ξ → τ ∈ Ξ → (.mand σ τ) ∈ Ξ →
      NaturalRule Ξ flat
        (AtRule.ofList
          [⟨U.plug (.mcomma (.leaf (flat σ)) (.leaf (flat τ))), p⟩, ⟨S, flat (.mand σ τ)⟩]
          ⟨U.plug S, p⟩)
  /-- Additive truth introduction `atop-intro`. -/
  | topI :
      (.top : BIFormula At) ∈ Ξ →
      NaturalRule Ξ flat (AtRule.ofList [] ⟨.aunit, flat .top⟩)
  /-- Additive truth elimination `atop-elim`. -/
  | topE (U : CtxBunch At) (S : Bunch At) (p : At) :
      (.top : BIFormula At) ∈ Ξ →
      NaturalRule Ξ flat (AtRule.ofList [⟨U.plug .aunit, p⟩, ⟨S, flat .top⟩] ⟨U.plug S, p⟩)
  /-- Intuitionistic implication introduction `to-intro`. -/
  | impI {σ τ : BIFormula At} (S : Bunch At) :
      σ ∈ Ξ → τ ∈ Ξ → (.imp σ τ) ∈ Ξ →
      NaturalRule Ξ flat
        (AtRule.ofList [⟨.acomma S (.leaf (flat σ)), flat τ⟩] ⟨S, flat (.imp σ τ)⟩)
  /-- Intuitionistic implication elimination `to-elim`. -/
  | impE {σ τ : BIFormula At} (S T : Bunch At) :
      σ ∈ Ξ → τ ∈ Ξ → (.imp σ τ) ∈ Ξ →
      NaturalRule Ξ flat
        (AtRule.ofList [⟨S, flat (.imp σ τ)⟩, ⟨T, flat σ⟩] ⟨.acomma S T, flat τ⟩)
  /-- Additive conjunction introduction `land-intro`. -/
  | andI {σ τ : BIFormula At} (S T : Bunch At) :
      σ ∈ Ξ → τ ∈ Ξ → (.and σ τ) ∈ Ξ →
      NaturalRule Ξ flat
        (AtRule.ofList [⟨S, flat σ⟩, ⟨T, flat τ⟩] ⟨.acomma S T, flat (.and σ τ)⟩)
  /-- Additive conjunction elimination `land-elim`. -/
  | andE {σ τ : BIFormula At} (U : CtxBunch At) (S : Bunch At) (p : At) :
      σ ∈ Ξ → τ ∈ Ξ → (.and σ τ) ∈ Ξ →
      NaturalRule Ξ flat
        (AtRule.ofList
          [⟨U.plug (.acomma (.leaf (flat σ)) (.leaf (flat τ))), p⟩, ⟨S, flat (.and σ τ)⟩]
          ⟨U.plug S, p⟩)
  /-- Left additive disjunction introduction `lor-intro` (`i = 1`). -/
  | orIL {σ₁ σ₂ : BIFormula At} (S : Bunch At) :
      σ₁ ∈ Ξ → σ₂ ∈ Ξ → (.or σ₁ σ₂) ∈ Ξ →
      NaturalRule Ξ flat (AtRule.ofList [⟨S, flat σ₁⟩] ⟨S, flat (.or σ₁ σ₂)⟩)
  /-- Right additive disjunction introduction `lor-intro` (`i = 2`). -/
  | orIR {σ₁ σ₂ : BIFormula At} (S : Bunch At) :
      σ₁ ∈ Ξ → σ₂ ∈ Ξ → (.or σ₁ σ₂) ∈ Ξ →
      NaturalRule Ξ flat (AtRule.ofList [⟨S, flat σ₂⟩] ⟨S, flat (.or σ₁ σ₂)⟩)
  /-- Additive disjunction elimination `lor-elim`. -/
  | orE {σ τ : BIFormula At} (U : CtxBunch At) (S : Bunch At) (p : At) :
      σ ∈ Ξ → τ ∈ Ξ → (.or σ τ) ∈ Ξ →
      NaturalRule Ξ flat
        (AtRule.ofList
          [⟨U.plug (.leaf (flat σ)), p⟩, ⟨U.plug (.leaf (flat τ)), p⟩, ⟨S, flat (.or σ τ)⟩]
          ⟨U.plug S, p⟩)
  /-- Contextualized additive falsity elimination `bot-elim`. -/
  | botE (U : CtxBunch At) (S : Bunch At) (p : At) :
      (.bot : BIFormula At) ∈ Ξ →
      NaturalRule Ξ flat (AtRule.ofList [⟨S, flat .bot⟩] ⟨U.plug S, p⟩)

/-- The corrected natural base associated to formula set `Ξ` and flattening map `flat`. -/
def naturalBase {At : Type u} (Ξ : Set (BIFormula At)) (flat : BIFormula At → At) : Base At :=
  { r : AtRule At | NaturalRule Ξ flat r }

/-- Membership characterization for `naturalBase`. -/
@[simp]
theorem mem_naturalBase_iff {At : Type u} (Ξ : Set (BIFormula At))
    (flat : BIFormula At → At) (r : AtRule At) :
    r ∈ naturalBase Ξ flat ↔ NaturalRule Ξ flat r :=
  Iff.rfl

/-! ### Flat Connective Characterizations (`prop:flat-connective`) -/

/-- Multiplicative conjunction (`*`) flat-connective characterization in any extension `M` of
`naturalBase Ξ flat`. -/
theorem naturalBase_mand_iff {At : Type u} {Ξ : Set (BIFormula At)} {flat : BIFormula At → At}
    {M : Base At} (hM : naturalBase Ξ flat ⊆ M)
    {σ τ : BIFormula At} (hσ : σ ∈ Ξ) (hτ : τ ∈ Ξ) (hMand : BIFormula.mand σ τ ∈ Ξ)
    (S : Bunch At) :
    BaseDerives M S (flat (.mand σ τ)) ↔
      ∀ ⦃X : Base At⦄, M ⊆ X → ∀ (U : CtxBunch At) (p : At),
        BaseDerives X (U.plug (.mcomma (.leaf (flat σ)) (.leaf (flat τ)))) p →
        BaseDerives X (U.plug S) p := by
  constructor
  · intro hS X hMX U p hU
    refine BaseDerives.of_rule_list (hMX (hM (NaturalRule.mandE U S p hσ hτ hMand))) ?_
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact hU
    · exact BaseDerives.mono_base hMX hS
  · intro hRHS
    refine hRHS Set.Subset.rfl .hole (flat (.mand σ τ)) ?_
    refine BaseDerives.of_rule_list
      (hM (NaturalRule.mandI (.leaf (flat σ)) (.leaf (flat τ)) hσ hτ hMand)) ?_
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> exact BaseDerives.taut _

/-- Magic wand (`-*`) flat-connective characterization in any extension `M` of
`naturalBase Ξ flat`. -/
theorem naturalBase_wand_iff {At : Type u} {Ξ : Set (BIFormula At)} {flat : BIFormula At → At}
    {M : Base At} (hM : naturalBase Ξ flat ⊆ M)
    {σ τ : BIFormula At} (hσ : σ ∈ Ξ) (hτ : τ ∈ Ξ) (hWand : BIFormula.wand σ τ ∈ Ξ)
    (S : Bunch At) :
    BaseDerives M S (flat (.wand σ τ)) ↔
      BaseDerives M (.mcomma S (.leaf (flat σ))) (flat τ) := by
  constructor
  · intro hS
    refine BaseDerives.of_rule_list
      (hM (NaturalRule.wandE S (.leaf (flat σ)) hσ hτ hWand)) ?_
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact hS
    · exact BaseDerives.taut (flat σ)
  · intro hPrem
    refine BaseDerives.of_rule_list (hM (NaturalRule.wandI S hσ hτ hWand)) ?_
    intro s hs
    simp only [List.mem_singleton] at hs
    subst hs
    exact hPrem

/-- Multiplicative unit (`⊤*`) flat-connective characterization in any extension `M` of
`naturalBase Ξ flat`. -/
theorem naturalBase_mtop_iff {At : Type u} {Ξ : Set (BIFormula At)} {flat : BIFormula At → At}
    {M : Base At} (hM : naturalBase Ξ flat ⊆ M)
    (hMtop : (.mtop : BIFormula At) ∈ Ξ) (S : Bunch At) :
    BaseDerives M S (flat .mtop) ↔
      ∀ ⦃X : Base At⦄, M ⊆ X → ∀ (U : CtxBunch At) (p : At),
        BaseDerives X (U.plug .munit) p → BaseDerives X (U.plug S) p := by
  constructor
  · intro hS X hMX U p hU
    refine BaseDerives.of_rule_list (hMX (hM (NaturalRule.mtopE U S p hMtop))) ?_
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact hU
    · exact BaseDerives.mono_base hMX hS
  · intro hRHS
    exact hRHS Set.Subset.rfl .hole (flat .mtop)
      (BaseDerives.of_axiom (hM (NaturalRule.mtopI hMtop)))

/-- Additive conjunction (`∧`) flat-connective characterization in any extension `M` of
`naturalBase Ξ flat`. -/
theorem naturalBase_and_iff {At : Type u} {Ξ : Set (BIFormula At)} {flat : BIFormula At → At}
    {M : Base At} (hM : naturalBase Ξ flat ⊆ M)
    {σ τ : BIFormula At} (hσ : σ ∈ Ξ) (hτ : τ ∈ Ξ) (hAnd : BIFormula.and σ τ ∈ Ξ)
    (S : Bunch At) :
    BaseDerives M S (flat (.and σ τ)) ↔
      ∀ ⦃X : Base At⦄, M ⊆ X → ∀ (U : CtxBunch At) (p : At),
        BaseDerives X (U.plug (.acomma (.leaf (flat σ)) (.leaf (flat τ)))) p →
        BaseDerives X (U.plug S) p := by
  constructor
  · intro hS X hMX U p hU
    refine BaseDerives.of_rule_list (hMX (hM (NaturalRule.andE U S p hσ hτ hAnd))) ?_
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact hU
    · exact BaseDerives.mono_base hMX hS
  · intro hRHS
    refine hRHS Set.Subset.rfl .hole (flat (.and σ τ)) ?_
    refine BaseDerives.of_rule_list
      (hM (NaturalRule.andI (.leaf (flat σ)) (.leaf (flat τ)) hσ hτ hAnd)) ?_
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> exact BaseDerives.taut _

/-- Intuitionistic implication (`→`) flat-connective characterization in any extension `M` of
`naturalBase Ξ flat`. -/
theorem naturalBase_imp_iff {At : Type u} {Ξ : Set (BIFormula At)} {flat : BIFormula At → At}
    {M : Base At} (hM : naturalBase Ξ flat ⊆ M)
    {σ τ : BIFormula At} (hσ : σ ∈ Ξ) (hτ : τ ∈ Ξ) (hImp : BIFormula.imp σ τ ∈ Ξ)
    (S : Bunch At) :
    BaseDerives M S (flat (.imp σ τ)) ↔
      BaseDerives M (.acomma S (.leaf (flat σ))) (flat τ) := by
  constructor
  · intro hS
    refine BaseDerives.of_rule_list
      (hM (NaturalRule.impE S (.leaf (flat σ)) hσ hτ hImp)) ?_
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact hS
    · exact BaseDerives.taut (flat σ)
  · intro hPrem
    refine BaseDerives.of_rule_list (hM (NaturalRule.impI S hσ hτ hImp)) ?_
    intro s hs
    simp only [List.mem_singleton] at hs
    subst hs
    exact hPrem

/-- Additive truth (`⊤`) flat-connective characterization in any extension `M` of
`naturalBase Ξ flat`. -/
theorem naturalBase_top_iff {At : Type u} {Ξ : Set (BIFormula At)} {flat : BIFormula At → At}
    {M : Base At} (hM : naturalBase Ξ flat ⊆ M)
    (hTop : (.top : BIFormula At) ∈ Ξ) (S : Bunch At) :
    BaseDerives M S (flat .top) ↔
      ∀ ⦃X : Base At⦄, M ⊆ X → ∀ (U : CtxBunch At) (p : At),
        BaseDerives X (U.plug .aunit) p → BaseDerives X (U.plug S) p := by
  constructor
  · intro hS X hMX U p hU
    refine BaseDerives.of_rule_list (hMX (hM (NaturalRule.topE U S p hTop))) ?_
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact hU
    · exact BaseDerives.mono_base hMX hS
  · intro hRHS
    exact hRHS Set.Subset.rfl .hole (flat .top)
      (BaseDerives.of_axiom (hM (NaturalRule.topI hTop)))

/-- Additive disjunction (`∨`) flat-connective characterization in any extension `M` of
`naturalBase Ξ flat`. -/
theorem naturalBase_or_iff {At : Type u} {Ξ : Set (BIFormula At)} {flat : BIFormula At → At}
    {M : Base At} (hM : naturalBase Ξ flat ⊆ M)
    {σ τ : BIFormula At} (hσ : σ ∈ Ξ) (hτ : τ ∈ Ξ) (hOr : BIFormula.or σ τ ∈ Ξ)
    (S : Bunch At) :
    BaseDerives M S (flat (.or σ τ)) ↔
      ∀ ⦃X : Base At⦄, M ⊆ X → ∀ (U : CtxBunch At) (p : At),
        BaseDerives X (U.plug (.leaf (flat σ))) p →
        BaseDerives X (U.plug (.leaf (flat τ))) p →
        BaseDerives X (U.plug S) p := by
  constructor
  · intro hS X hMX U p hσU hτU
    refine BaseDerives.of_rule_list (hMX (hM (NaturalRule.orE U S p hσ hτ hOr))) ?_
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact hσU
    · exact hτU
    · exact BaseDerives.mono_base hMX hS
  · intro hRHS
    refine hRHS Set.Subset.rfl .hole (flat (.or σ τ)) ?_ ?_
    · refine BaseDerives.of_rule_list (hM (NaturalRule.orIL (.leaf (flat σ)) hσ hτ hOr)) ?_
      intro s hs
      simp only [List.mem_singleton] at hs
      subst hs
      exact BaseDerives.taut (flat σ)
    · refine BaseDerives.of_rule_list (hM (NaturalRule.orIR (.leaf (flat τ)) hσ hτ hOr)) ?_
      intro s hs
      simp only [List.mem_singleton] at hs
      subst hs
      exact BaseDerives.taut (flat τ)

/-- Additive falsity (`⊥`) flat-connective characterization in any extension `M` of
`naturalBase Ξ flat`. -/
theorem naturalBase_bot_iff {At : Type u} {Ξ : Set (BIFormula At)} {flat : BIFormula At → At}
    {M : Base At} (hM : naturalBase Ξ flat ⊆ M)
    (hBot : (.bot : BIFormula At) ∈ Ξ) (S : Bunch At) :
    BaseDerives M S (flat .bot) ↔
      ∀ (U : CtxBunch At) (p : At), BaseDerives M (U.plug S) p := by
  constructor
  · intro hS U p
    refine BaseDerives.of_rule_list (hM (NaturalRule.botE U S p hBot)) ?_
    intro s hs
    simp only [List.mem_singleton] at hs
    subst hs
    exact hS
  · intro hRHS
    exact hRHS .hole (flat .bot)

/-! ### Flat Equivalence (`Flat`) -/

private theorem supportsFormula_atom_flat_iff_aux {At : Type u} {Ξ : Set (BIFormula At)}
    {flat : BIFormula At → At} (hClosed : SubformulaClosed Ξ)
    (hAtom : ∀ p, .atom p ∈ Ξ → flat (.atom p) = p) :
    ∀ (ξ : BIFormula At) {M : Base At}, naturalBase Ξ flat ⊆ M → ξ ∈ Ξ → ∀ (S : Bunch At),
      SupportsFormula M S (.atom (flat ξ)) ↔ SupportsFormula M S ξ
  | .atom p, M, _, hξ, S => by
    rw [hAtom p hξ]
  | .top, M, hM, hξ, S => by
    rw [supportsFormula_atom_iff, naturalBase_top_iff hM hξ S, supportsFormula_top_iff]
    simp only [supportsFormula_atom_iff]
  | .mtop, M, hM, hξ, S => by
    rw [supportsFormula_atom_iff, naturalBase_mtop_iff hM hξ S, supportsFormula_mtop_iff]
    simp only [supportsFormula_atom_iff]
  | .bot, M, hM, hξ, S => by
    rw [supportsFormula_atom_iff, naturalBase_bot_iff hM hξ S, supportsFormula_bot_iff]
    simp only [supportsFormula_atom_iff]
  | .and σ τ, M, hM, hξ, S => by
    rcases hClosed.1 hξ with ⟨hσ, hτ⟩
    rw [supportsFormula_atom_iff, naturalBase_and_iff hM hσ hτ hξ S, supportsFormula_and_iff]
    refine forall₂_congr fun X hMX => forall₂_congr fun U p => ?_
    have hCtx :
        BaseDerives X (U.plug (.acomma (.leaf (flat σ)) (.leaf (flat τ)))) p ↔
          SupportsCtx X U (.acomma (.leaf σ) (.leaf τ)) (.atom p) := by
      have hAt :=
        (supportsCtx_map_atom_iff X U (.acomma (.leaf (flat σ)) (.leaf (flat τ))) p).symm
      refine hAt.trans ?_
      rw [supportsCtx_iff, supportsCtx_iff]
      refine forall₂_congr fun Y hXY => forall_congr' fun V => ?_
      simp only [Bunch.map_acomma, Bunch.map_leaf, supportsBunch_acomma_iff_and,
        supportsBunch_leaf_iff]
      refine imp_congr_left (and_congr ?_ ?_)
      · exact supportsFormula_atom_flat_iff_aux hClosed hAtom σ (hM.trans (hMX.trans hXY)) hσ V
      · exact supportsFormula_atom_flat_iff_aux hClosed hAtom τ (hM.trans (hMX.trans hXY)) hτ V
    rw [hCtx, supportsFormula_atom_iff]
  | .mand σ τ, M, hM, hξ, S => by
    rcases hClosed.2.2.2.1 hξ with ⟨hσ, hτ⟩
    rw [supportsFormula_atom_iff, naturalBase_mand_iff hM hσ hτ hξ S, supportsFormula_mand_iff]
    refine forall₂_congr fun X hMX => forall₂_congr fun U p => ?_
    have hCtx :
        BaseDerives X (U.plug (.mcomma (.leaf (flat σ)) (.leaf (flat τ)))) p ↔
          SupportsCtx X U (.mcomma (.leaf σ) (.leaf τ)) (.atom p) := by
      have hAt :=
        (supportsCtx_map_atom_iff X U (.mcomma (.leaf (flat σ)) (.leaf (flat τ))) p).symm
      refine hAt.trans ?_
      rw [supportsCtx_iff, supportsCtx_iff]
      refine forall₂_congr fun Y hXY => forall_congr' fun V => ?_
      simp only [Bunch.map_mcomma, Bunch.map_leaf, supportsBunch_mcomma_iff,
        supportsBunch_leaf_iff]
      refine imp_congr_left (exists₂_congr fun Q₁ Q₂ => and_congr_right fun _ => and_congr ?_ ?_)
      · exact supportsFormula_atom_flat_iff_aux hClosed hAtom σ (hM.trans (hMX.trans hXY)) hσ Q₁
      · exact supportsFormula_atom_flat_iff_aux hClosed hAtom τ (hM.trans (hMX.trans hXY)) hτ Q₂
    rw [hCtx, supportsFormula_atom_iff]
  | .or σ τ, M, hM, hξ, S => by
    rcases hClosed.2.1 hξ with ⟨hσ, hτ⟩
    rw [supportsFormula_atom_iff, naturalBase_or_iff hM hσ hτ hξ S, supportsFormula_or_iff]
    refine forall₂_congr fun X hMX => forall₂_congr fun U p => ?_
    have hL :
        BaseDerives X (U.plug (.leaf (flat σ))) p ↔
          SupportsCtx X U (.leaf σ) (.atom p) := by
      refine (supportsCtx_map_atom_iff X U (.leaf (flat σ)) p).symm.trans ?_
      rw [supportsCtx_iff, supportsCtx_iff]
      refine forall₂_congr fun Y hXY => forall_congr' fun V => ?_
      simp only [Bunch.map_leaf, supportsBunch_leaf_iff]
      exact imp_congr_left
        (supportsFormula_atom_flat_iff_aux hClosed hAtom σ (hM.trans (hMX.trans hXY)) hσ V)
    have hR :
        BaseDerives X (U.plug (.leaf (flat τ))) p ↔
          SupportsCtx X U (.leaf τ) (.atom p) := by
      refine (supportsCtx_map_atom_iff X U (.leaf (flat τ)) p).symm.trans ?_
      rw [supportsCtx_iff, supportsCtx_iff]
      refine forall₂_congr fun Y hXY => forall_congr' fun V => ?_
      simp only [Bunch.map_leaf, supportsBunch_leaf_iff]
      exact imp_congr_left
        (supportsFormula_atom_flat_iff_aux hClosed hAtom τ (hM.trans (hMX.trans hXY)) hτ V)
    rw [hL, hR, supportsFormula_atom_iff]
  | .imp σ τ, M, hM, hξ, S => by
    rcases hClosed.2.2.1 hξ with ⟨hσ, hτ⟩
    rw [supportsFormula_atom_iff, naturalBase_imp_iff hM hσ hτ hξ S, supportsFormula_imp_iff]
    have hAt :=
      (supportsCtx_map_atom_iff M (.acommaRight S .hole) (.leaf (flat σ)) (flat τ)).symm
    dsimp only [CtxBunch.plug_acommaRight, CtxBunch.plug_hole] at hAt
    refine hAt.trans ?_
    rw [supportsCtx_iff, supportsCtx_iff]
    refine forall₂_congr fun X hMX => forall_congr' fun U => ?_
    simp only [Bunch.map_leaf, supportsBunch_leaf_iff, CtxBunch.plug_acommaRight,
      CtxBunch.plug_hole]
    exact imp_congr
      (supportsFormula_atom_flat_iff_aux hClosed hAtom σ (hM.trans hMX) hσ U)
      (supportsFormula_atom_flat_iff_aux hClosed hAtom τ (hM.trans hMX) hτ (.acomma S U))
  | .wand σ τ, M, hM, hξ, S => by
    rcases hClosed.2.2.2.2 hξ with ⟨hσ, hτ⟩
    rw [supportsFormula_atom_iff, naturalBase_wand_iff hM hσ hτ hξ S, supportsFormula_wand_iff]
    have hAt :=
      (supportsCtx_map_atom_iff M (.mcommaRight S .hole) (.leaf (flat σ)) (flat τ)).symm
    dsimp only [CtxBunch.plug_mcommaRight, CtxBunch.plug_hole] at hAt
    refine hAt.trans ?_
    rw [supportsCtx_iff, supportsCtx_iff]
    refine forall₂_congr fun X hMX => forall_congr' fun U => ?_
    simp only [Bunch.map_leaf, supportsBunch_leaf_iff, CtxBunch.plug_mcommaRight,
      CtxBunch.plug_hole]
    exact imp_congr
      (supportsFormula_atom_flat_iff_aux hClosed hAtom σ (hM.trans hMX) hσ U)
      (supportsFormula_atom_flat_iff_aux hClosed hAtom τ (hM.trans hMX) hτ (.mcomma S U))

/-- Flat equivalence (`Flat`) for formulas: in any extension `M` of `naturalBase Ξ flat`, an
atomic bunch `S` supports `.atom (flat ξ)` iff it supports `ξ`, for every `ξ ∈ Ξ`. -/
theorem supportsFormula_atom_flat_iff {At : Type u} {Ξ : Set (BIFormula At)}
    {flat : BIFormula At → At} (hClosed : SubformulaClosed Ξ)
    (hAtom : ∀ p, .atom p ∈ Ξ → flat (.atom p) = p)
    {M : Base At} (hM : naturalBase Ξ flat ⊆ M)
    {ξ : BIFormula At} (hξ : ξ ∈ Ξ) (S : Bunch At) :
    SupportsFormula M S (.atom (flat ξ)) ↔ SupportsFormula M S ξ :=
  supportsFormula_atom_flat_iff_aux hClosed hAtom ξ hM hξ S

/-- Flat equivalence (`Flat`) for bunches: in any extension `M` of `naturalBase Ξ flat`, an
atomic bunch `S` supports `(Δ.map flat).map .atom` iff it supports `Δ`, whenever all leaves of `Δ`
belong to `Ξ`. -/
theorem supportsBunch_map_atom_flat_iff {At : Type u} {Ξ : Set (BIFormula At)}
    {flat : BIFormula At → At} (hClosed : SubformulaClosed Ξ)
    (hAtom : ∀ p, .atom p ∈ Ξ → flat (.atom p) = p)
    {M : Base At} (hM : naturalBase Ξ flat ⊆ M)
    {Δ : Bunch (BIFormula At)} (hΔ : Δ.AllLeaves (· ∈ Ξ)) (S : Bunch At) :
    SupportsBunch M S ((Δ.map flat).map .atom) ↔ SupportsBunch M S Δ := by
  induction Δ generalizing S with
  | leaf ξ =>
    rw [Bunch.allLeaves_leaf] at hΔ
    simp only [Bunch.map_leaf, supportsBunch_leaf_iff]
    exact supportsFormula_atom_flat_iff hClosed hAtom hM hΔ S
  | aunit =>
    simp only [Bunch.map_aunit, supportsBunch_aunit_iff]
  | munit =>
    simp only [Bunch.map_munit, supportsBunch_munit_iff]
  | acomma Δ₁ Δ₂ ih₁ ih₂ =>
    rw [Bunch.allLeaves_acomma] at hΔ
    simp only [Bunch.map_acomma, supportsBunch_acomma_iff_and]
    exact and_congr (ih₁ hΔ.1 S) (ih₂ hΔ.2 S)
  | mcomma Δ₁ Δ₂ ih₁ ih₂ =>
    rw [Bunch.allLeaves_mcomma] at hΔ
    simp only [Bunch.map_mcomma, supportsBunch_mcomma_iff]
    refine exists₂_congr fun Q₁ Q₂ => and_congr_right fun _ => ?_
    exact and_congr (ih₁ hΔ.1 Q₁) (ih₂ hΔ.2 Q₂)

/-! ### Sharpening (`Nat`) and Completeness -/

private theorem nbiProves_map_nat_of_rule {At : Type u} {Ξ : Set (BIFormula At)}
    {flat : BIFormula At → At} {nat : At → BIFormula At}
    (hNat : ∀ {χ}, χ ∈ Ξ → nat (flat χ) = χ) {r : AtRule At}
    (hr : NaturalRule Ξ flat r)
    (ih : ∀ s ∈ r.premises, (s.ctx.map nat) ▷ (nat s.goal)) :
    (r.conclusion.ctx.map nat) ▷ (nat r.conclusion.goal) := by
  cases hr with
  | mtopI hMtop =>
    simpa [hNat hMtop] using (NBIProves.mtopI : (.munit : Bunch (BIFormula At)) ▷ .mtop)
  | mtopE U S q hMtop =>
    have h1 : (U.map nat).plug .munit ▷ nat q := by
      have hp := ih ⟨U.plug .munit, q⟩ (by simp)
      rwa [← CtxBunch.plug_map, Bunch.map_munit] at hp
    have h2 : S.map nat ▷ .mtop := by
      have hp := ih ⟨S, flat .mtop⟩ (by simp)
      rwa [hNat hMtop] at hp
    rw [AtRule.ofList_conclusion, ← CtxBunch.plug_map]
    exact NBIProves.mtopE (U.map nat) h1 h2
  | @wandI σ τ S hσ hτ hWand =>
    have hp := ih ⟨.mcomma S (.leaf (flat σ)), flat τ⟩ (by simp)
    rw [Bunch.map_mcomma, Bunch.map_leaf, hNat hσ, hNat hτ] at hp
    rw [AtRule.ofList_conclusion, hNat hWand]
    exact NBIProves.wandI hp
  | @wandE σ τ S T hσ hτ hWand =>
    have h1 : S.map nat ▷ (.wand σ τ) := by
      have hp := ih ⟨S, flat (.wand σ τ)⟩ (by simp)
      rwa [hNat hWand] at hp
    have h2 : T.map nat ▷ σ := by
      have hp := ih ⟨T, flat σ⟩ (by simp)
      rwa [hNat hσ] at hp
    rw [AtRule.ofList_conclusion, Bunch.map_mcomma, hNat hτ]
    exact NBIProves.wandE h1 h2
  | @mandI σ τ S T hσ hτ hMand =>
    have h1 : S.map nat ▷ σ := by
      have hp := ih ⟨S, flat σ⟩ (by simp)
      rwa [hNat hσ] at hp
    have h2 : T.map nat ▷ τ := by
      have hp := ih ⟨T, flat τ⟩ (by simp)
      rwa [hNat hτ] at hp
    rw [AtRule.ofList_conclusion, Bunch.map_mcomma, hNat hMand]
    exact NBIProves.mandI h1 h2
  | @mandE σ τ U S q hσ hτ hMand =>
    have h1 : (U.map nat).plug (.mcomma (.leaf σ) (.leaf τ)) ▷ nat q := by
      have hp := ih ⟨U.plug (.mcomma (.leaf (flat σ)) (.leaf (flat τ))), q⟩ (by simp)
      rwa [← CtxBunch.plug_map, Bunch.map_mcomma, Bunch.map_leaf, Bunch.map_leaf,
        hNat hσ, hNat hτ] at hp
    have h2 : S.map nat ▷ (.mand σ τ) := by
      have hp := ih ⟨S, flat (.mand σ τ)⟩ (by simp)
      rwa [hNat hMand] at hp
    rw [AtRule.ofList_conclusion, ← CtxBunch.plug_map]
    exact NBIProves.mandE (U.map nat) h1 h2
  | topI hTop =>
    simpa [hNat hTop] using (NBIProves.topI : (.aunit : Bunch (BIFormula At)) ▷ .top)
  | topE U S q hTop =>
    have h1 : (U.map nat).plug .aunit ▷ nat q := by
      have hp := ih ⟨U.plug .aunit, q⟩ (by simp)
      rwa [← CtxBunch.plug_map, Bunch.map_aunit] at hp
    have h2 : S.map nat ▷ .top := by
      have hp := ih ⟨S, flat .top⟩ (by simp)
      rwa [hNat hTop] at hp
    rw [AtRule.ofList_conclusion, ← CtxBunch.plug_map]
    exact NBIProves.topE (U.map nat) h1 h2
  | @impI σ τ S hσ hτ hImp =>
    have hp := ih ⟨.acomma S (.leaf (flat σ)), flat τ⟩ (by simp)
    rw [Bunch.map_acomma, Bunch.map_leaf, hNat hσ, hNat hτ] at hp
    rw [AtRule.ofList_conclusion, hNat hImp]
    exact NBIProves.impI hp
  | @impE σ τ S T hσ hτ hImp =>
    have h1 : S.map nat ▷ (.imp σ τ) := by
      have hp := ih ⟨S, flat (.imp σ τ)⟩ (by simp)
      rwa [hNat hImp] at hp
    have h2 : T.map nat ▷ σ := by
      have hp := ih ⟨T, flat σ⟩ (by simp)
      rwa [hNat hσ] at hp
    rw [AtRule.ofList_conclusion, Bunch.map_acomma, hNat hτ]
    exact NBIProves.impE h1 h2
  | @andI σ τ S T hσ hτ hAnd =>
    have h1 : S.map nat ▷ σ := by
      have hp := ih ⟨S, flat σ⟩ (by simp)
      rwa [hNat hσ] at hp
    have h2 : T.map nat ▷ τ := by
      have hp := ih ⟨T, flat τ⟩ (by simp)
      rwa [hNat hτ] at hp
    rw [AtRule.ofList_conclusion, Bunch.map_acomma, hNat hAnd]
    exact NBIProves.andI h1 h2
  | @andE σ τ U S q hσ hτ hAnd =>
    have h1 : (U.map nat).plug (.acomma (.leaf σ) (.leaf τ)) ▷ nat q := by
      have hp := ih ⟨U.plug (.acomma (.leaf (flat σ)) (.leaf (flat τ))), q⟩ (by simp)
      rwa [← CtxBunch.plug_map, Bunch.map_acomma, Bunch.map_leaf, Bunch.map_leaf,
        hNat hσ, hNat hτ] at hp
    have h2 : S.map nat ▷ (.and σ τ) := by
      have hp := ih ⟨S, flat (.and σ τ)⟩ (by simp)
      rwa [hNat hAnd] at hp
    rw [AtRule.ofList_conclusion, ← CtxBunch.plug_map]
    exact NBIProves.andE (U.map nat) h1 h2
  | @orIL σ₁ σ₂ S hσ₁ hσ₂ hOr =>
    have h1 : S.map nat ▷ σ₁ := by
      have hp := ih ⟨S, flat σ₁⟩ (by simp)
      rwa [hNat hσ₁] at hp
    rw [AtRule.ofList_conclusion, hNat hOr]
    exact NBIProves.orIL h1
  | @orIR σ₁ σ₂ S hσ₁ hσ₂ hOr =>
    have h2 : S.map nat ▷ σ₂ := by
      have hp := ih ⟨S, flat σ₂⟩ (by simp)
      rwa [hNat hσ₂] at hp
    rw [AtRule.ofList_conclusion, hNat hOr]
    exact NBIProves.orIR h2
  | @orE σ τ U S q hσ hτ hOr =>
    have h1 : (U.map nat).plug (.leaf σ) ▷ nat q := by
      have hp := ih ⟨U.plug (.leaf (flat σ)), q⟩ (by simp)
      rwa [← CtxBunch.plug_map, Bunch.map_leaf, hNat hσ] at hp
    have h2 : (U.map nat).plug (.leaf τ) ▷ nat q := by
      have hp := ih ⟨U.plug (.leaf (flat τ)), q⟩ (by simp)
      rwa [← CtxBunch.plug_map, Bunch.map_leaf, hNat hτ] at hp
    have h3 : S.map nat ▷ (.or σ τ) := by
      have hp := ih ⟨S, flat (.or σ τ)⟩ (by simp)
      rwa [hNat hOr] at hp
    rw [AtRule.ofList_conclusion, ← CtxBunch.plug_map]
    exact NBIProves.orE (U.map nat) h1 h2 h3
  | botE U S q hBot =>
    have h1 : S.map nat ▷ .bot := by
      have hp := ih ⟨S, flat .bot⟩ (by simp)
      rwa [hNat hBot] at hp
    rw [AtRule.ofList_conclusion, ← CtxBunch.plug_map]
    exact NBIProves.botE_ctx (U.map nat) (nat q) h1

/-- Sharpening (`Nat`): whenever `nat` is a left inverse of `flat` on `Ξ`, every derivation
`S ⊢_{naturalBase Ξ flat} p` lifts to an `NBI` derivation `S.map nat ▷ nat p`. -/
theorem nbiProves_map_nat_of_baseDerives {At : Type u} {Ξ : Set (BIFormula At)}
    {flat : BIFormula At → At} {nat : At → BIFormula At}
    (hNat : ∀ {χ}, χ ∈ Ξ → nat (flat χ) = χ)
    {S : Bunch At} {p : At} (hDer : BaseDerives (naturalBase Ξ flat) S p) :
    (S.map nat) ▷ (nat p) := by
  induction hDer with
  | taut q =>
    rw [Bunch.map_leaf]
    exact NBIProves.id (nat q)
  | initial hr hp =>
    exact nbiProves_map_nat_of_rule hNat hr
      (fun s hs => by rw [hp] at hs; exact absurd hs (Set.notMem_empty s))
  | rule hr _ ih =>
    exact nbiProves_map_nat_of_rule hNat hr ih
  | weak C Q' _ ih =>
    rw [← CtxBunch.plug_map] at ih ⊢
    rw [Bunch.map_acomma]
    exact NBIProves.weak (C.map nat) (Q'.map nat) ih
  | cont C _ ih =>
    rw [← CtxBunch.plug_map] at ih ⊢
    rw [Bunch.map_acomma] at ih
    exact NBIProves.cont (C.map nat) ih
  | exch C _ hEq ih =>
    exact NBIProves.exch_symm ih (BunchEquiv.map nat (BunchEquiv.cong C hEq))
  | cut C _ _ ih₁ ih₂ =>
    rw [← CtxBunch.plug_map] at ih₂ ⊢
    rw [Bunch.map_leaf] at ih₂
    exact NBIProves.cut (C.map nat) ih₂ ih₁

private theorem bunch_map_comp_eq_self {X : Type u} {Y : Type u} (f : X → Y) (g : Y → X) :
    ∀ {Δ : Bunch X}, Δ.AllLeaves (fun x => g (f x) = x) → (Δ.map f).map g = Δ
  | .leaf _, h => congrArg Bunch.leaf h
  | .aunit, _ => rfl
  | .munit, _ => rfl
  | .acomma _ _, ⟨h₁, h₂⟩ => by
    simp [bunch_map_comp_eq_self f g h₁, bunch_map_comp_eq_self f g h₂]
  | .mcomma _ _, ⟨h₁, h₂⟩ => by
    simp [bunch_map_comp_eq_self f g h₁, bunch_map_comp_eq_self f g h₂]

private theorem allLeaves_mono_set {X : Type u} {P Q : X → Prop} (h : ∀ x, P x → Q x) :
    ∀ {Δ : Bunch X}, Δ.AllLeaves P → Δ.AllLeaves Q
  | .leaf _, hp => h _ hp
  | .aunit, _ => trivial
  | .munit, _ => trivial
  | .acomma _ _, ⟨h₁, h₂⟩ => ⟨allLeaves_mono_set h h₁, allLeaves_mono_set h h₂⟩
  | .mcomma _ _, ⟨h₁, h₂⟩ => ⟨allLeaves_mono_set h h₁, allLeaves_mono_set h h₂⟩

/-- Completeness of `NBI` with respect to base-extension semantics over any infinite atom type:
every valid sequent `Valid Γ φ` is derivable in `NBI` (`Γ ▷ φ`). -/
theorem completeness {At : Type u} [Infinite At] {Γ : Bunch (BIFormula At)} {φ : BIFormula At}
    (hValid : Valid Γ φ) : Γ ▷ φ := by
  classical
  let Ξfin : Finset (BIFormula At) := Γ.subformulas ∪ φ.subformulas
  let Ξ : Set (BIFormula At) := (Ξfin : Set (BIFormula At))
  have hClosed : SubformulaClosed Ξ := subformulaClosed_finset Γ φ
  obtain ⟨flat, nat, hAtomFin, hNatFin, _⟩ := exists_flat_nat Ξfin
  have hAtom : ∀ p, BIFormula.atom p ∈ Ξ → flat (.atom p) = p :=
    fun p hp => hAtomFin p (Finset.mem_coe.mp hp)
  have hNat : ∀ {χ}, χ ∈ Ξ → nat (flat χ) = χ :=
    fun {χ} hχ => hNatFin χ (Finset.mem_coe.mp hχ)
  have hΓ : Γ.AllLeaves (· ∈ Ξ) :=
    allLeaves_mono_set (fun _ h => Finset.mem_coe.mpr (Finset.mem_union_left _ h))
      Γ.allLeaves_mem_subformulas
  have hφ : φ ∈ Ξ :=
    Finset.mem_coe.mpr (Finset.mem_union_right _ φ.self_mem_subformulas)
  let N : Base At := naturalBase Ξ flat
  have hSupp : SupportsCtx N .hole ((Γ.map flat).map .atom) (.atom (flat φ)) := by
    rw [supportsCtx_iff]
    intro X hNX U hU
    have hU' : SupportsBunch X U Γ :=
      (supportsBunch_map_atom_flat_iff hClosed hAtom hNX hΓ U).mp hU
    have hValidN : SupportsCtx N .hole Γ φ := (valid_iff Γ φ).mp hValid N
    have hForm : SupportsFormula X U φ := by
      simpa only [CtxBunch.plug_hole] using supportsCtx_apply hValidN hNX hU'
    simpa only [CtxBunch.plug_hole] using
      (supportsFormula_atom_flat_iff hClosed hAtom hNX hφ U).mpr hForm
  have hDer : BaseDerives N (Γ.map flat) (flat φ) := by
    simpa only [CtxBunch.plug_hole] using
      (supportsCtx_map_atom_iff N .hole (Γ.map flat) (flat φ)).mp hSupp
  have hNBI : ((Γ.map flat).map nat) ▷ (nat (flat φ)) :=
    nbiProves_map_nat_of_baseDerives hNat hDer
  have hLeft : (Γ.map flat).map nat = Γ :=
    bunch_map_comp_eq_self flat nat (allLeaves_mono_set (fun _ h => hNat h) hΓ)
  rwa [hLeft, hNat hφ] at hNBI

end Papers.arxiv_2311_16719
