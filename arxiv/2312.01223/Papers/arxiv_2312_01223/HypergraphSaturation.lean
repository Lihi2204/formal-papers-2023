module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gábor Damásdi, Zichao Dong, Manfred
   Scheucher, Ji Zeng, "Saturation results around the Erdős–Szekeres problem", arXiv:2312.01223,
   https://arxiv.org/abs/2312.01223, DOI: https://doi.org/10.1016/j.ejc.2025.104236. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.MonotonePath
public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2312_01223.SequenceSaturation

/-!
# Monotone Path Saturation in Ordered Uniform Hypergraphs

This module formalizes Section 1.4 and Section 3 of Damásdi, Dong, Scheucher, and Zeng,
*Saturation results around the Erdős–Szekeres problem* (`arXiv:2312.01223`,
`main.tex`), proving under standard Lean axioms that for every
uniformity `2 ≤ r` and path lengths `1 ≤ k`, `1 ≤ l`, the monotone path saturation number
`satPath r k l` of `2`-colored vertex-ordered complete `r`-uniform hypergraphs equals the
corresponding Ramsey number `ramPath r k l` (and the cardinality of the Moshkovitz–Shapira iterated
down-set poset tower `DownsetPosetTower r k l`).

## Main declarations

- **Monotone path Ramsey & saturation numbers and equivalences**:
  `Papers.arxiv_2312_01223.ramPath`, `Papers.arxiv_2312_01223.ramPath_eq_sSup`,
  `Papers.arxiv_2312_01223.ramPath_eq_sSup_card`, `Papers.arxiv_2312_01223.IsPathSaturated`,
  `Papers.arxiv_2312_01223.IsPathSaturated.congr_of_card_eq`,
  `Papers.arxiv_2312_01223.isPathSaturated_congr_of_card_eq`,
  `Papers.arxiv_2312_01223.isPathSaturated_comp_orderIso_iff`,
  `Papers.arxiv_2312_01223.isPathSaturated_iff_forall_fintype`,
  `Papers.arxiv_2312_01223.isPathSaturated_iff_forall_finset_eq`,
  `Papers.arxiv_2312_01223.isPathSaturated_iff_succ_card`,
  `Papers.arxiv_2312_01223.satPath`, `Papers.arxiv_2312_01223.satPath_eq_sInf_card`,
  `Papers.arxiv_2312_01223.ramPathSym`, `Papers.arxiv_2312_01223.satPathSym`.
- **Totalized-value guards, general bounds, and sequence-to-graph reduction**:
  `Papers.arxiv_2312_01223.bddAbove_setOf_isMonotonePathFree₂`,
  `Papers.arxiv_2312_01223.nonempty_setOf_isMonotonePathFree₂`,
  `Papers.arxiv_2312_01223.card_le_ramPath_of_isMonotonePathFree₂`,
  `Papers.arxiv_2312_01223.exists_isMonotonePathFree₂_fin_ramPath`,
  `Papers.arxiv_2312_01223.isPathSaturated_of_card_eq_ramPath`,
  `Papers.arxiv_2312_01223.exists_isPathSaturated_fin_ramPath`,
  `Papers.arxiv_2312_01223.nonempty_setOf_isPathSaturated`,
  `Papers.arxiv_2312_01223.satPath_le_ramPath`,
  `Papers.arxiv_2312_01223.seqHypergraphColoring`,
  `Papers.arxiv_2312_01223.isSeqFree_succ_iff_isMonotonePathFree₂`,
  `Papers.arxiv_2312_01223.IsSeqFree.isMonotonePathFree₂_seqHypergraphColoring`,
  `Papers.arxiv_2312_01223.ramSeq_succ_le_ramPath_two`,
  `Papers.arxiv_2312_01223.ramPath_two_eq_ramSeq_succ`.
- **Moshkovitz–Shapira labeling bounds and hypergraph path saturation**:
  `Papers.arxiv_2312_01223.tupleLabel_dropFirst_not_le_dropLast`,
  `Papers.arxiv_2312_01223.vertexLabel_ne_of_ne`,
  `Papers.arxiv_2312_01223.ramPath_le_card_downsetPosetTower`,
  `Papers.arxiv_2312_01223.ramPathSym_le_card_symDownsetPosetTower`,
  `Papers.arxiv_2312_01223.ramPath_eq_card_downsetPosetTower`,
  `Papers.arxiv_2312_01223.ramPathSym_eq_card_symDownsetPosetTower`,
  `Papers.arxiv_2312_01223.not_isPathSaturated_of_card_lt`,
  `Papers.arxiv_2312_01223.isPathSaturated_iff_card_eq`,
  `Papers.arxiv_2312_01223.isPathSaturated_iff_card_eq_ramPath`,
  `Papers.arxiv_2312_01223.satPath_eq_card_downsetPosetTower`,
  `Papers.arxiv_2312_01223.satPathSym_eq_card_symDownsetPosetTower`,
  `Papers.arxiv_2312_01223.satPath_eq_ramPath`,
  `Papers.arxiv_2312_01223.satPathSym_eq_ramPathSym`.
- **Concrete evaluations and non-vacuity / sharpness witnesses**:
  `Papers.arxiv_2312_01223.ramPath_two`, `Papers.arxiv_2312_01223.satPath_two`,
  `Papers.arxiv_2312_01223.ramPath_one_one`, `Papers.arxiv_2312_01223.satPath_one_one`,
  `Papers.arxiv_2312_01223.ramPath_three_two_two`,
  `Papers.arxiv_2312_01223.satPath_three_two_two`,
  `Papers.arxiv_2312_01223.exists_isPathSaturated_three_two_two_fin_six`,
  `Papers.arxiv_2312_01223.not_exists_isPathSaturated_three_two_two_fin_five`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2312.01223`):

- `\label{sec:intro}` (Section 1.4, lines 139–155): `ramPath`, `IsPathSaturated`, `satPath`,
  `seqHypergraphColoring`, `IsSeqFree.isMonotonePathFree₂_seqHypergraphColoring`,
  `ramSeq_succ_le_ramPath_two`, `ramPath_two_eq_ramSeq_succ`.
- `\label{thm:sat_p}` (lines 146–148): `satPath_eq_ramPath`.
- `\label{sec:hypergraph}` (lines 408–495): `ramPathSym`, `satPathSym`,
  `not_isPathSaturated_of_card_lt`, `isPathSaturated_iff_card_eq`,
  `satPath_eq_card_downsetPosetTower`, `satPathSym_eq_ramPathSym`.
- `\label{ms_injective}` (lines 428–433): `tupleLabel_dropFirst_not_le_dropLast`,
  `vertexLabel_ne_of_ne`, `ramPath_le_card_downsetPosetTower`,
  `ramPathSym_le_card_symDownsetPosetTower`.
- `\label{ms_bijective}` (lines 436–438): `ramPath_eq_card_downsetPosetTower`,
  `ramPathSym_eq_card_symDownsetPosetTower`.
- `\label{hypergraph}` (lines 442–444): `satPathSym_eq_card_symDownsetPosetTower`.

## Formalization Notes

None.
-/

public section

open Finset TauCeti.UniformHypergraph
open Hypergraph hiding vertexLabel vertexLabel_def

namespace Papers.arxiv_2312_01223

/-! ### 1. Monotone path Ramsey number, path saturation, and structural equivalences -/

section RamseyAndSaturationDefs

/-- The monotone tight-path Ramsey number $\mathrm{ram}_{\mathsf{p}}^{(r)}(k, \ell)$, defined as
`monotonePathRamseyNumber r k l`, the supremum of `N : ℕ` for which `Fin N` admits a
`(k, l)`-monotone-path-free `2`-coloring. -/
noncomputable def ramPath (r k l : ℕ) : ℕ :=
  monotonePathRamseyNumber r k l

lemma ramPath_def (r k l : ℕ) : ramPath r k l = monotonePathRamseyNumber r k l := by rfl

@[simp, grind =]
lemma ramPath_eq_monotonePathRamseyNumber (r k l : ℕ) :
    ramPath r k l = monotonePathRamseyNumber r k l := by rfl

/-- Characterization of `ramPath r k l` as the supremum of vertex counts `N` admitting a
`(k, l)`-monotone-path-free `2`-coloring on `Fin N`. -/
theorem ramPath_eq_sSup (r k l : ℕ) :
    ramPath r k l = sSup {N : ℕ | ∃ χ : Finset (Fin N) → Bool, IsMonotonePathFree₂ r k l χ} := by
  rw [ramPath_def, monotonePathRamseyNumber_def]

private def uliftOrderIso.{u} {α : Type*} [Preorder α] : ULift.{u} α ≃o α :=
  { Equiv.ulift with map_rel_iff' := Iff.rfl }

/-- Universe-polymorphic equivalence between `(k, l)`-monotone-path-free `2`-colorings on arbitrary
finite linearly ordered vertex types of cardinality `N` and on `Fin N`. -/
theorem exists_fintype_isMonotonePathFree₂_iff.{u} {r k l N : ℕ} :
    (∃ (V : Type u) (_ : LinearOrder V) (_ : Fintype V) (χ : Finset V → Bool),
      Fintype.card V = N ∧ IsMonotonePathFree₂ r k l χ) ↔
      ∃ χ : Finset (Fin N) → Bool, IsMonotonePathFree₂ r k l χ := by
  constructor
  · rintro ⟨V, _, _, χ, hcard, hfree⟩
    let iso : Fin N ≃o V := Fintype.orderIsoFinOfCardEq V hcard
    exact ⟨fun e ↦ χ (e.map iso.toOrderEmbedding.toEmbedding),
      hfree.of_orderEmbedding iso.toOrderEmbedding⟩
  · rintro ⟨χ, hfree⟩
    let iso : ULift.{u} (Fin N) ≃o Fin N := uliftOrderIso.{u}
    refine ⟨ULift.{u} (Fin N), inferInstance, inferInstance,
      fun e ↦ χ (e.map iso.toOrderEmbedding.toEmbedding), ?_,
      hfree.of_orderEmbedding iso.toOrderEmbedding⟩
    rw [Fintype.card_ulift, Fintype.card_fin]

/-- Universe-polymorphic characterization of `ramPath r k l` over all finite linearly ordered
vertex types `V : Type u`. -/
theorem ramPath_eq_sSup_card.{u} (r k l : ℕ) :
    ramPath r k l =
      sSup {N : ℕ | ∃ (V : Type u) (_ : LinearOrder V) (_ : Fintype V) (χ : Finset V → Bool),
        Fintype.card V = N ∧ IsMonotonePathFree₂ r k l χ} := by
  rw [ramPath_eq_sSup]
  congr 1
  ext N
  exact exists_fintype_isMonotonePathFree₂_iff.{u}.symm

/-- A `2`-coloring `χ : Finset V → Bool` on a finite linearly ordered vertex type `V` is
**`(k, l)`-path-saturated** for uniformity `r` if `χ` is `(k, l)`-monotone-path-free and no proper
order- and `r`-edge-color-preserving extension `(Fin M, χ')` (`Fintype.card V < M`) remains
`(k, l)`-monotone-path-free. -/
def IsPathSaturated (r k l : ℕ) {V : Type*} [LinearOrder V] [Fintype V]
    (χ : Finset V → Bool) : Prop :=
  IsMonotonePathFree₂ r k l χ ∧
    ∀ ⦃M : ℕ⦄, Fintype.card V < M → ∀ (emb : V ↪o Fin M) (χ' : Finset (Fin M) → Bool),
      (∀ e : Finset V, #e = r → χ' (e.map emb.toEmbedding) = χ e) →
        ¬ IsMonotonePathFree₂ r k l χ'

lemma isPathSaturated_def (r k l : ℕ) {V : Type*} [LinearOrder V] [Fintype V]
    (χ : Finset V → Bool) :
    IsPathSaturated r k l χ =
      (IsMonotonePathFree₂ r k l χ ∧
        ∀ ⦃M : ℕ⦄, Fintype.card V < M → ∀ (emb : V ↪o Fin M) (χ' : Finset (Fin M) → Bool),
          (∀ e : Finset V, #e = r → χ' (e.map emb.toEmbedding) = χ e) →
            ¬ IsMonotonePathFree₂ r k l χ') := by rfl

@[simp, grind =]
lemma isPathSaturated_iff {r k l : ℕ} {V : Type*} [LinearOrder V] [Fintype V]
    {χ : Finset V → Bool} :
    IsPathSaturated r k l χ ↔
      IsMonotonePathFree₂ r k l χ ∧
        ∀ ⦃M : ℕ⦄, Fintype.card V < M → ∀ (emb : V ↪o Fin M) (χ' : Finset (Fin M) → Bool),
          (∀ e : Finset V, #e = r → χ' (e.map emb.toEmbedding) = χ e) →
            ¬ IsMonotonePathFree₂ r k l χ' := by rfl

/-- Every `(k, l)`-path-saturated `2`-coloring is `(k, l)`-monotone-path-free. -/
theorem IsPathSaturated.isMonotonePathFree₂ {r k l : ℕ} {V : Type*} [LinearOrder V] [Fintype V]
    {χ : Finset V → Bool} (h : IsPathSaturated r k l χ) :
    IsMonotonePathFree₂ r k l χ := h.1

/-- Two `2`-colorings agreeing on all `r`-element subsets have the same `(k, l)`-path-saturation
property. -/
theorem IsPathSaturated.congr_of_card_eq {r k l : ℕ} {V : Type*} [LinearOrder V] [Fintype V]
    {χ₁ χ₂ : Finset V → Bool} (h : IsPathSaturated r k l χ₁)
    (hχ : ∀ e : Finset V, #e = r → χ₁ e = χ₂ e) :
    IsPathSaturated r k l χ₂ :=
  ⟨h.1.congr_of_card_eq hχ, fun _ hlt emb χ' hχ' ↦
    h.2 hlt emb χ' fun e he ↦ (hχ' e he).trans (hχ e he).symm⟩

/-- Equivalence form of `IsPathSaturated.congr_of_card_eq`. -/
theorem isPathSaturated_congr_of_card_eq {r k l : ℕ} {V : Type*} [LinearOrder V] [Fintype V]
    {χ₁ χ₂ : Finset V → Bool} (hχ : ∀ e : Finset V, #e = r → χ₁ e = χ₂ e) :
    IsPathSaturated r k l χ₁ ↔ IsPathSaturated r k l χ₂ :=
  ⟨fun h ↦ h.congr_of_card_eq hχ, fun h ↦ h.congr_of_card_eq fun e he ↦ (hχ e he).symm⟩

private lemma isPathSaturated_of_orderIso {r k l : ℕ} {U V : Type*}
    [LinearOrder U] [Fintype U] [LinearOrder V] [Fintype V]
    {χ : Finset V → Bool} (h : IsPathSaturated r k l χ) (iso : U ≃o V) :
    IsPathSaturated r k l (fun e ↦ χ (e.map iso.toOrderEmbedding.toEmbedding)) := by
  have hcard : Fintype.card U = Fintype.card V := Fintype.card_congr iso.toEquiv
  refine ⟨h.1.of_orderEmbedding iso.toOrderEmbedding, fun M hlt emb χ' hχ' ↦ ?_⟩
  rw [hcard] at hlt
  refine h.2 hlt (iso.symm.toOrderEmbedding.trans emb) χ' fun e he ↦ ?_
  let eU : Finset U := e.map iso.symm.toOrderEmbedding.toEmbedding
  have heU_card : #eU = r := (card_map _).trans he
  have hmap_emb : e.map (iso.symm.toOrderEmbedding.trans emb).toEmbedding =
      eU.map emb.toEmbedding := by
    rw [Finset.map_map]; rfl
  have hmap_iso : eU.map iso.toOrderEmbedding.toEmbedding = e := by
    ext x; simp [eU]
  rw [hmap_emb]
  exact (hχ' eU heU_card).trans (congrArg χ hmap_iso)

/-- Pulling back a `2`-coloring along an order isomorphism `iso : U ≃o V` preserves
`(k, l)`-path-saturation in both directions. -/
theorem isPathSaturated_comp_orderIso_iff {r k l : ℕ} {U V : Type*}
    [LinearOrder U] [Fintype U] [LinearOrder V] [Fintype V]
    (χ : Finset V → Bool) (iso : U ≃o V) :
    IsPathSaturated r k l (fun e ↦ χ (e.map iso.toOrderEmbedding.toEmbedding)) ↔
      IsPathSaturated r k l χ := by
  refine ⟨fun h ↦ ?_, fun h ↦ isPathSaturated_of_orderIso h iso⟩
  refine (isPathSaturated_of_orderIso h iso.symm).congr_of_card_eq fun e _ ↦ congrArg χ ?_
  ext x; simp

/-- Universe-polymorphic characterization of `IsPathSaturated` quantifying over all finite linearly
ordered extension vertex types `W : Type w` with `Fintype.card V < Fintype.card W`. -/
theorem isPathSaturated_iff_forall_fintype.{w, v} {r k l : ℕ}
    {V : Type v} [LinearOrder V] [Fintype V] {χ : Finset V → Bool} :
    IsPathSaturated r k l χ ↔
      IsMonotonePathFree₂ r k l χ ∧
        ∀ (W : Type w) [LinearOrder W] [Fintype W], Fintype.card V < Fintype.card W →
          ∀ (emb : V ↪o W) (χ' : Finset W → Bool),
            (∀ e : Finset V, #e = r → χ' (e.map emb.toEmbedding) = χ e) →
              ¬ IsMonotonePathFree₂ r k l χ' := by
  rw [isPathSaturated_iff]
  refine and_congr_right fun _ ↦ ⟨fun hfin W _ _ hlt emb χ' hχ' hfree' ↦ ?_,
    fun hall M hlt emb χ' hχ' hfree' ↦ ?_⟩
  · let iso : Fin (Fintype.card W) ≃o W := Fintype.orderIsoFinOfCardEq W rfl
    let emb₀ : V ↪o Fin (Fintype.card W) := emb.trans iso.symm.toOrderEmbedding
    let χ₀ : Finset (Fin (Fintype.card W)) → Bool :=
      fun s ↦ χ' (s.map iso.toOrderEmbedding.toEmbedding)
    refine hfin hlt emb₀ χ₀ (fun e he ↦ ?_) (hfree'.of_orderEmbedding iso.toOrderEmbedding)
    have hmap : (e.map emb₀.toEmbedding).map iso.toOrderEmbedding.toEmbedding =
        e.map emb.toEmbedding := by
      ext y; simp [emb₀]
    dsimp only [χ₀]
    rw [hmap, hχ' e he]
  · let iso : ULift.{w} (Fin M) ≃o Fin M := uliftOrderIso.{w}
    have hcardW : Fintype.card V < Fintype.card (ULift.{w} (Fin M)) := by
      rwa [Fintype.card_ulift, Fintype.card_fin]
    let embW : V ↪o ULift.{w} (Fin M) := emb.trans iso.symm.toOrderEmbedding
    let χW : Finset (ULift.{w} (Fin M)) → Bool :=
      fun s ↦ χ' (s.map iso.toOrderEmbedding.toEmbedding)
    refine hall (ULift.{w} (Fin M)) hcardW embW χW (fun e he ↦ ?_)
      (hfree'.of_orderEmbedding iso.toOrderEmbedding)
    have hmap : (e.map embW.toEmbedding).map iso.toOrderEmbedding.toEmbedding =
        e.map emb.toEmbedding := by
      ext y; simp [embW]
    dsimp only [χW]
    rw [hmap, hχ' e he]

/-- Characterization of `IsPathSaturated` requiring color preservation on all subsets of `V` rather
than only on `r`-element subsets. -/
theorem isPathSaturated_iff_forall_finset_eq {r k l : ℕ}
    {V : Type*} [LinearOrder V] [Fintype V] {χ : Finset V → Bool} :
    IsPathSaturated r k l χ ↔
      IsMonotonePathFree₂ r k l χ ∧
        ∀ ⦃M : ℕ⦄, Fintype.card V < M → ∀ (emb : V ↪o Fin M) (χ' : Finset (Fin M) → Bool),
          (∀ e : Finset V, χ' (e.map emb.toEmbedding) = χ e) →
            ¬ IsMonotonePathFree₂ r k l χ' := by
  classical
  rw [isPathSaturated_iff]
  refine and_congr_right fun _ ↦
    ⟨fun h M hlt emb χ' hχ' ↦ h hlt emb χ' fun e _ ↦ hχ' e,
      fun h M hlt emb χ' hχ' hfree' ↦ ?_⟩
  let rangeSet : Finset (Fin M) := univ.map emb.toEmbedding
  let preimg (s : Finset (Fin M)) : Finset V := univ.filter fun x : V ↦ emb x ∈ s
  let χ'' : Finset (Fin M) → Bool := fun s ↦ if s ⊆ rangeSet then χ (preimg s) else χ' s
  have hpre_map : ∀ e : Finset V, preimg (e.map emb.toEmbedding) = e := fun e ↦ by
    ext x
    simp [preimg, emb.injective.eq_iff]
  have hall_eq : ∀ e : Finset V, χ'' (e.map emb.toEmbedding) = χ e := fun e ↦ by
    have hsub : e.map emb.toEmbedding ⊆ rangeSet :=
      Finset.map_subset_map.mpr (subset_univ e)
    dsimp only [χ'']
    rw [ite_eq_left hsub, hpre_map e]
  have hcongr : ∀ s : Finset (Fin M), #s = r → χ' s = χ'' s := fun s hs_card ↦ by
    dsimp only [χ'']
    by_cases hsub : s ⊆ rangeSet
    · rw [ite_eq_left hsub]
      have hmap_pre : (preimg s).map emb.toEmbedding = s := by
        ext y
        simp only [preimg, mem_map, mem_filter, mem_univ, true_and]
        refine ⟨fun ⟨x, hxy, hEq⟩ ↦ hEq ▸ hxy, fun hy ↦ ?_⟩
        rcases mem_map.mp (hsub hy) with ⟨x, _, rfl⟩
        exact ⟨x, hy, rfl⟩
      have hpre_card : #(preimg s) = r := by
        rw [← card_map emb.toEmbedding, hmap_pre, hs_card]
      rw [← hχ' (preimg s) hpre_card, hmap_pre]
    · rw [ite_eq_right hsub]
  exact h hlt emb χ'' hall_eq (hfree'.congr_of_card_eq hcongr)

/-- Single-vertex extension characterization of `IsPathSaturated`: a `(k, l)`-monotone-path-free
`2`-coloring `χ` on `V` is `(k, l)`-path-saturated if and only if no one-vertex extension
`Fin (Fintype.card V + 1)` remains `(k, l)`-monotone-path-free. -/
theorem isPathSaturated_iff_succ_card {r k l : ℕ}
    {V : Type*} [LinearOrder V] [Fintype V] {χ : Finset V → Bool} :
    IsPathSaturated r k l χ ↔
      IsMonotonePathFree₂ r k l χ ∧
        ∀ (emb : V ↪o Fin (Fintype.card V + 1))
          (χ' : Finset (Fin (Fintype.card V + 1)) → Bool),
          (∀ e : Finset V, #e = r → χ' (e.map emb.toEmbedding) = χ e) →
            ¬ IsMonotonePathFree₂ r k l χ' := by
  classical
  rw [isPathSaturated_iff]
  refine and_congr_right fun _ ↦
    ⟨fun h emb χ' hχ' ↦ h (Nat.lt_succ_self _) emb χ' hχ',
      fun hsucc M hlt emb χ' hχ' hfree' ↦ ?_⟩
  let S₀ : Finset (Fin M) := univ.map emb.toEmbedding
  have hS₀_card : #S₀ = Fintype.card V := by
    rw [card_map, card_univ]
  have hdiff_ne : ((univ : Finset (Fin M)) \ S₀).Nonempty := by
    apply sdiff_nonempty.mpr
    intro hsub
    have hle := card_le_card hsub
    rw [card_univ, Fintype.card_fin, hS₀_card] at hle
    exact not_lt_of_ge hle hlt
  obtain ⟨p, hp_sdiff⟩ := hdiff_ne
  have hp_not_mem : p ∉ S₀ := (mem_sdiff.mp hp_sdiff).2
  let S₁ : Finset (Fin M) := insert p S₀
  have hS₁_card : #S₁ = Fintype.card V + 1 := by
    rw [card_insert_of_notMem hp_not_mem, hS₀_card]
  let ι : Fin (Fintype.card V + 1) ↪o Fin M := S₁.orderEmbOfFin hS₁_card
  have hex : ∀ x : V, ∃ i : Fin (Fintype.card V + 1), ι i = emb x := fun x ↦ by
    have hmem : emb x ∈ (S₁ : Set (Fin M)) :=
      mem_coe.mpr (mem_insert_of_mem (mem_map.mpr ⟨x, mem_univ x, rfl⟩))
    rwa [← Finset.range_orderEmbOfFin S₁ hS₁_card] at hmem
  let emb₁ : V ↪o Fin (Fintype.card V + 1) :=
    OrderEmbedding.ofStrictMono (fun x ↦ (hex x).choose) fun a b hab ↦
      ι.lt_iff_lt.mp (by rw [(hex a).choose_spec, (hex b).choose_spec]; exact emb.strictMono hab)
  have hemb₁ : ∀ x : V, ι (emb₁ x) = emb x := fun x ↦ (hex x).choose_spec
  let χ₁ : Finset (Fin (Fintype.card V + 1)) → Bool := fun s ↦ χ' (s.map ι.toEmbedding)
  refine hsucc emb₁ χ₁ (fun e he ↦ ?_) (hfree'.of_orderEmbedding ι)
  have hmap : (e.map emb₁.toEmbedding).map ι.toEmbedding = e.map emb.toEmbedding := by
    rw [Finset.map_map]
    congr 1
    exact Function.Embedding.ext hemb₁
  dsimp only [χ₁]
  rw [hmap, hχ' e he]

/-- The monotone tight-path saturation number $\mathrm{sat}_{\mathsf{p}}^{(r)}(k, \ell)$, defined
as the infimum of `N : ℕ` for which `Fin N` admits a `(k, l)`-path-saturated `2`-coloring. -/
noncomputable def satPath (r k l : ℕ) : ℕ :=
  sInf {N : ℕ | ∃ χ : Finset (Fin N) → Bool, IsPathSaturated r k l χ}

lemma satPath_def (r k l : ℕ) :
    satPath r k l = sInf {N : ℕ | ∃ χ : Finset (Fin N) → Bool, IsPathSaturated r k l χ} := by rfl

/-- Universe-polymorphic equivalence between `(k, l)`-path-saturated `2`-colorings on arbitrary
finite linearly ordered vertex types of cardinality `N` and on `Fin N`. -/
theorem exists_fintype_isPathSaturated_iff.{u} {r k l N : ℕ} :
    (∃ (V : Type u) (_ : LinearOrder V) (_ : Fintype V) (χ : Finset V → Bool),
      Fintype.card V = N ∧ IsPathSaturated r k l χ) ↔
      ∃ χ : Finset (Fin N) → Bool, IsPathSaturated r k l χ := by
  constructor
  · rintro ⟨V, _, _, χ, hcard, hsat⟩
    let iso : Fin N ≃o V := Fintype.orderIsoFinOfCardEq V hcard
    exact ⟨fun e ↦ χ (e.map iso.toOrderEmbedding.toEmbedding),
      (isPathSaturated_comp_orderIso_iff χ iso).mpr hsat⟩
  · rintro ⟨χ, hsat⟩
    let iso : ULift.{u} (Fin N) ≃o Fin N := uliftOrderIso.{u}
    refine ⟨ULift.{u} (Fin N), inferInstance, inferInstance,
      fun e ↦ χ (e.map iso.toOrderEmbedding.toEmbedding), ?_,
      (isPathSaturated_comp_orderIso_iff χ iso).mpr hsat⟩
    rw [Fintype.card_ulift, Fintype.card_fin]

/-- Universe-polymorphic characterization of `satPath r k l` over all finite linearly ordered
vertex types `V : Type u`. -/
theorem satPath_eq_sInf_card.{u} (r k l : ℕ) :
    satPath r k l =
      sInf {N : ℕ | ∃ (V : Type u) (_ : LinearOrder V) (_ : Fintype V) (χ : Finset V → Bool),
        Fintype.card V = N ∧ IsPathSaturated r k l χ} := by
  rw [satPath_def]
  congr 1
  ext N
  exact exists_fintype_isPathSaturated_iff.{u}.symm

/-- Symmetric monotone tight-path Ramsey number
$\mathrm{ram}_{\mathsf{p}}^{(r)}(n) = \mathrm{ram}_{\mathsf{p}}^{(r)}(n, n)$. -/
noncomputable def ramPathSym (r n : ℕ) : ℕ :=
  ramPath r n n

lemma ramPathSym_def (r n : ℕ) : ramPathSym r n = ramPath r n n := by rfl

@[simp, grind =]
lemma ramPathSym_eq (r n : ℕ) : ramPathSym r n = ramPath r n n := by rfl

/-- Symmetric monotone tight-path saturation number
$\mathrm{sat}_{\mathsf{p}}^{(r)}(n) = \mathrm{sat}_{\mathsf{p}}^{(r)}(n, n)$. -/
noncomputable def satPathSym (r n : ℕ) : ℕ :=
  satPath r n n

lemma satPathSym_def (r n : ℕ) : satPathSym r n = satPath r n n := by rfl

@[simp, grind =]
lemma satPathSym_eq (r n : ℕ) : satPathSym r n = satPath r n n := by rfl

end RamseyAndSaturationDefs

/-! ### 2. Totalized-value guards, general bounds, and sequence-to-graph reduction -/

section BoundsAndSequenceConnection

/-- For `2 ≤ r`, the set of vertex counts `N` admitting a `(k, l)`-monotone-path-free `2`-coloring
on `Fin N` is bounded above. -/
theorem bddAbove_setOf_isMonotonePathFree₂ {r : ℕ} (hr : 2 ≤ r) (k l : ℕ) :
    BddAbove {N : ℕ | ∃ χ : Finset (Fin N) → Bool, IsMonotonePathFree₂ r k l χ} :=
  bddAbove_monotonePathFree₂_set hr

/-- For `2 ≤ r`, `1 ≤ k`, and `1 ≤ l`, the set of vertex counts `N` admitting a
`(k, l)`-monotone-path-free `2`-coloring on `Fin N` is nonempty. -/
theorem nonempty_setOf_isMonotonePathFree₂ {r k l : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) (hl : 1 ≤ l) :
    {N : ℕ | ∃ χ : Finset (Fin N) → Bool, IsMonotonePathFree₂ r k l χ}.Nonempty :=
  ⟨Fintype.card (DownsetPosetTower r k l),
    exists_isMonotonePathFree₂_card_downsetPosetTower hr hk hl⟩

/-- Every finite linearly ordered vertex type `V` admitting a `(k, l)`-monotone-path-free
`2`-coloring for `2 ≤ r` has cardinality at most `ramPath r k l`. -/
theorem card_le_ramPath_of_isMonotonePathFree₂ {r k l : ℕ} (hr : 2 ≤ r)
    {V : Type*} [LinearOrder V] [Fintype V] {χ : Finset V → Bool}
    (hfree : IsMonotonePathFree₂ r k l χ) :
    Fintype.card V ≤ ramPath r k l := by
  rw [ramPath_eq_sSup]
  let iso : Fin (Fintype.card V) ≃o V := Fintype.orderIsoFinOfCardEq V rfl
  exact le_csSup (bddAbove_setOf_isMonotonePathFree₂ hr k l)
    ⟨fun e ↦ χ (e.map iso.toOrderEmbedding.toEmbedding),
      hfree.of_orderEmbedding iso.toOrderEmbedding⟩

/-- For `2 ≤ r`, `1 ≤ k`, and `1 ≤ l`, `Fin (ramPath r k l)` admits a `(k, l)`-monotone-path-free
`2`-coloring achieving the supremum `ramPath r k l`. -/
theorem exists_isMonotonePathFree₂_fin_ramPath {r k l : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k)
    (hl : 1 ≤ l) :
    ∃ χ : Finset (Fin (ramPath r k l)) → Bool, IsMonotonePathFree₂ r k l χ := by
  have hmem := Nat.sSup_mem (nonempty_setOf_isMonotonePathFree₂ hr hk hl)
    (bddAbove_setOf_isMonotonePathFree₂ hr k l)
  rwa [← ramPath_eq_sSup] at hmem

/-- For `2 ≤ r`, every `(k, l)`-monotone-path-free `2`-coloring `χ` on a finite linearly ordered
vertex type `V` of maximum cardinality `Fintype.card V = ramPath r k l` is automatically
`(k, l)`-path-saturated. -/
theorem isPathSaturated_of_card_eq_ramPath {r k l : ℕ} (hr : 2 ≤ r)
    {V : Type*} [LinearOrder V] [Fintype V] {χ : Finset V → Bool}
    (hfree : IsMonotonePathFree₂ r k l χ) (hcard : Fintype.card V = ramPath r k l) :
    IsPathSaturated r k l χ := by
  refine ⟨hfree, fun M hlt _ χ' _ hfree' ↦ ?_⟩
  have hle := card_le_ramPath_of_isMonotonePathFree₂ hr hfree'
  rw [Fintype.card_fin, ← hcard] at hle
  exact not_lt_of_ge hle hlt

/-- For `2 ≤ r`, `1 ≤ k`, and `1 ≤ l`, `Fin (ramPath r k l)` admits a `(k, l)`-path-saturated
`2`-coloring. -/
theorem exists_isPathSaturated_fin_ramPath {r k l : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) (hl : 1 ≤ l) :
    ∃ χ : Finset (Fin (ramPath r k l)) → Bool, IsPathSaturated r k l χ := by
  obtain ⟨χ, hfree⟩ := exists_isMonotonePathFree₂_fin_ramPath hr hk hl
  exact ⟨χ, isPathSaturated_of_card_eq_ramPath hr hfree (Fintype.card_fin _)⟩

/-- For `2 ≤ r`, `1 ≤ k`, and `1 ≤ l`, the set of vertex counts `N` admitting a
`(k, l)`-path-saturated `2`-coloring on `Fin N` is nonempty. -/
theorem nonempty_setOf_isPathSaturated {r k l : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) (hl : 1 ≤ l) :
    {N : ℕ | ∃ χ : Finset (Fin N) → Bool, IsPathSaturated r k l χ}.Nonempty :=
  ⟨ramPath r k l, exists_isPathSaturated_fin_ramPath hr hk hl⟩

/-- For `2 ≤ r`, `1 ≤ k`, and `1 ≤ l`, the monotone path saturation number is at most the
corresponding Ramsey number: `satPath r k l ≤ ramPath r k l`. -/
theorem satPath_le_ramPath {r k l : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) (hl : 1 ≤ l) :
    satPath r k l ≤ ramPath r k l := by
  rw [satPath_def]
  exact Nat.sInf_le (exists_isPathSaturated_fin_ramPath hr hk hl)

/-- The `2`-uniform hypergraph `2`-coloring on `Fin s.length` induced by a sequence `s : List ℝ`,
coloring each `2`-element edge `{u, v}` (`u < v`) by `false` (red) when `s[u] < s[v]` and `true`
(blue) otherwise. -/
noncomputable def seqHypergraphColoring (s : List ℝ) (e : Finset (Fin s.length)) : Bool :=
  if he : #e = 2 then !decide (s[e.orderEmbOfFin he 0] < s[e.orderEmbOfFin he 1]) else false

lemma seqHypergraphColoring_def (s : List ℝ) (e : Finset (Fin s.length)) :
    seqHypergraphColoring s e =
      if he : #e = 2 then !decide (s[e.orderEmbOfFin he 0] < s[e.orderEmbOfFin he 1])
      else false := by
  rfl

@[simp, grind =]
lemma seqHypergraphColoring_pair (s : List ℝ) {u v : Fin s.length} (huv : u < v) :
    seqHypergraphColoring s {u, v} = !decide (s[u] < s[v]) := by
  have he : #({u, v} : Finset (Fin s.length)) = 2 := card_pair huv.ne
  rw [seqHypergraphColoring_def, dite_eq_left he]
  have hw : ({u, v} : Finset (Fin s.length)).orderEmbOfFin he = pairOrderEmb huv := by
    symm
    refine Finset.orderEmbOfFin_unique' he fun i ↦ ?_
    cases i using Fin.cases with
    | zero => exact mem_insert_self u {v}
    | succ j =>
      obtain rfl : j = 0 := Subsingleton.elim j 0
      exact mem_insert_of_mem (mem_singleton_self v)
  have hw0 : ({u, v} : Finset (Fin s.length)).orderEmbOfFin he 0 = u :=
    congrArg (fun f : Fin 2 ↪o Fin s.length ↦ f 0) hw
  have hw1 : ({u, v} : Finset (Fin s.length)).orderEmbOfFin he 1 = v :=
    congrArg (fun f : Fin 2 ↪o Fin s.length ↦ f 1) hw
  simp only [hw0, hw1]

private lemma map_tightPathEdge_two_eq_pair {m i : ℕ} {V : Type*} [LinearOrder V]
    (hi : i < m) (v : Fin (m + 2 - 1) ↪o V) :
    (tightPathEdge 2 (m + 2 - 1) i).map v.toEmbedding =
      {v ⟨i, by omega⟩, v ⟨i + 1, by omega⟩} := by
  ext x
  simp only [mem_map, mem_tightPathEdge_iff, mem_insert, mem_singleton]
  constructor
  · rintro ⟨j, ⟨hij, hj2⟩, rfl⟩
    rcases (by omega : j.1 = i ∨ j.1 = i + 1) with h0 | h1
    · exact Or.inl (congrArg v (Fin.ext h0))
    · exact Or.inr (congrArg v (Fin.ext h1))
  · rintro (rfl | rfl)
    · exact ⟨⟨i, by omega⟩, ⟨le_rfl, by dsimp; omega⟩, rfl⟩
    · exact ⟨⟨i + 1, by omega⟩, ⟨by dsimp; omega, by dsimp; omega⟩, rfl⟩

/-- A sequence `s : List ℝ` contains a strictly increasing `(k + 1)`-subsequence if and only if
`seqHypergraphColoring s` contains a `false`-colored (red) monotone `k`-path of uniformity `2`. -/
theorem hasIncSubseq_succ_iff_hasMonotonePathOfColor_false {s : List ℝ} {k : ℕ} :
    HasIncSubseq s (k + 1) ↔ HasMonotonePathOfColor 2 k (seqHypergraphColoring s) false := by
  rw [hasIncSubseq_iff_exists_strictMono, hasMonotonePathOfColor_iff]
  let castIso : Fin (k + 1) ≃o Fin (k + 2 - 1) := Fin.castOrderIso (by omega)
  constructor
  · rintro ⟨f, hf⟩
    let g : Fin (k + 2 - 1) ↪o Fin s.length := castIso.symm.toOrderEmbedding.trans f
    refine ⟨g, fun i hi ↦ ?_⟩
    rw [map_tightPathEdge_two_eq_pair hi]
    have hlt_idx : g ⟨i, by omega⟩ < g ⟨i + 1, by omega⟩ :=
      g.strictMono (Fin.lt_def.mpr (by dsimp; omega))
    rw [seqHypergraphColoring_pair s hlt_idx, Bool.not_eq_false', decide_eq_true_iff]
    exact hf (Fin.lt_def.mpr (by dsimp [castIso]; omega))
  · rintro ⟨v, hv⟩
    let g : Fin (k + 1) ↪o Fin s.length := castIso.toOrderEmbedding.trans v
    refine ⟨g, ?_⟩
    rw [Fin.strictMono_iff_lt_succ]
    intro a
    have ha : a.1 < k := a.2
    have hva := hv a.1 ha
    rw [map_tightPathEdge_two_eq_pair ha] at hva
    have hlt_idx : v ⟨a.1, by omega⟩ < v ⟨a.1 + 1, by omega⟩ :=
      v.strictMono (Fin.lt_def.mpr (by dsimp; omega))
    rw [seqHypergraphColoring_pair s hlt_idx, Bool.not_eq_false', decide_eq_true_iff] at hva
    exact hva

/-- A nodup sequence `s : List ℝ` contains a strictly decreasing `(l + 1)`-subsequence if and only
if `seqHypergraphColoring s` contains a `true`-colored (blue) monotone `l`-path of uniformity
`2`. -/
theorem hasDecSubseq_succ_iff_hasMonotonePathOfColor_true {s : List ℝ} (hs : s.Nodup) {l : ℕ} :
    HasDecSubseq s (l + 1) ↔ HasMonotonePathOfColor 2 l (seqHypergraphColoring s) true := by
  rw [hasDecSubseq_iff_exists_strictAnti, hasMonotonePathOfColor_iff]
  let castIso : Fin (l + 1) ≃o Fin (l + 2 - 1) := Fin.castOrderIso (by omega)
  constructor
  · rintro ⟨f, hf⟩
    let g : Fin (l + 2 - 1) ↪o Fin s.length := castIso.symm.toOrderEmbedding.trans f
    refine ⟨g, fun i hi ↦ ?_⟩
    rw [map_tightPathEdge_two_eq_pair hi]
    have hlt_idx : g ⟨i, by omega⟩ < g ⟨i + 1, by omega⟩ :=
      g.strictMono (Fin.lt_def.mpr (by dsimp; omega))
    rw [seqHypergraphColoring_pair s hlt_idx, Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
    exact le_of_lt (hf (Fin.lt_def.mpr (by dsimp [castIso]; omega)))
  · rintro ⟨v, hv⟩
    let g : Fin (l + 1) ↪o Fin s.length := castIso.toOrderEmbedding.trans v
    refine ⟨g, ?_⟩
    rw [show StrictAnti (fun i ↦ s[g i]) ↔
        StrictMono (fun i ↦ OrderDual.toDual s[g i]) from Iff.rfl,
      Fin.strictMono_iff_lt_succ]
    intro a
    have ha : a.1 < l := a.2
    have hva := hv a.1 ha
    rw [map_tightPathEdge_two_eq_pair ha] at hva
    have hlt_idx : v ⟨a.1, by omega⟩ < v ⟨a.1 + 1, by omega⟩ :=
      v.strictMono (Fin.lt_def.mpr (by dsimp; omega))
    rw [seqHypergraphColoring_pair s hlt_idx, Bool.not_eq_true', decide_eq_false_iff_not,
      not_lt] at hva
    have hne : s[v ⟨a.1 + 1, by omega⟩] ≠ s[v ⟨a.1, by omega⟩] := fun hEq ↦
      hlt_idx.ne' ((hs.get_inj_iff).mp hEq)
    change s[v ⟨a.1 + 1, by omega⟩] < s[v ⟨a.1, by omega⟩]
    exact lt_of_le_of_ne hva hne

/-- For any nodup sequence `s : List ℝ`, `s` is `(k + 1, l + 1)`-sequence-free if and only if
`seqHypergraphColoring s` is `(k, l)`-monotone-path-free of uniformity `2`. -/
theorem isSeqFree_succ_iff_isMonotonePathFree₂ {s : List ℝ} (hs : s.Nodup) {k l : ℕ} :
    IsSeqFree s (k + 1) (l + 1) ↔ IsMonotonePathFree₂ 2 k l (seqHypergraphColoring s) := by
  simp only [isSeqFree_iff, hs, true_and, isMonotonePathFree₂_iff,
    hasIncSubseq_succ_iff_hasMonotonePathOfColor_false,
    hasDecSubseq_succ_iff_hasMonotonePathOfColor_true hs]

/-- Every `(k + 1, l + 1)`-sequence-free list `s : List ℝ` induces a `(k, l)`-monotone-path-free
`2`-uniform hypergraph coloring `seqHypergraphColoring s` on `Fin s.length`. -/
theorem IsSeqFree.isMonotonePathFree₂_seqHypergraphColoring {s : List ℝ} {k l : ℕ}
    (hs : IsSeqFree s (k + 1) (l + 1)) :
    IsMonotonePathFree₂ 2 k l (seqHypergraphColoring s) :=
  (isSeqFree_succ_iff_isMonotonePathFree₂ (isSeqFree_iff.mp hs).1).mp hs

/-- Sequence-to-ordered-graph Ramsey reduction: for all `k, l : ℕ`,
$\mathrm{ram}_{\mathsf{s}}(k + 1, \ell + 1) \le \mathrm{ram}_{\mathsf{p}}^{(2)}(k, \ell)$. -/
theorem ramSeq_succ_le_ramPath_two (k l : ℕ) :
    ramSeq (k + 1) (l + 1) ≤ ramPath 2 k l := by
  rw [ramSeq_def]
  refine csSup_le (nonempty_setOf_isSeqFree (Nat.le_add_left 1 k) (Nat.le_add_left 1 l)) ?_
  rintro _ ⟨s, rfl, hs⟩
  simpa using card_le_ramPath_of_isMonotonePathFree₂ (by decide)
    hs.isMonotonePathFree₂_seqHypergraphColoring

end BoundsAndSequenceConnection

/-! ### 3. Moshkovitz–Shapira labeling bounds and hypergraph path saturation -/

section MoshkovitzShapiraSaturation

/-- **Moshkovitz–Shapira tuple-label anti-dominance**: for `2 ≤ r`, any `(k, l)`-monotone-path-free
`2`-coloring `χ` on `Fin N`, `1 ≤ j ≤ r - 1`, and any strictly increasing `(j + 1)`-tuple
`w : Fin (j + 1) ↪o Fin N`, the label of `dropFirst w` never lies below the label of `dropLast w`
in `PosetTowerStep (r - 1 - j) k l`. -/
theorem tupleLabel_dropFirst_not_le_dropLast {r k l N : ℕ} (hr : 2 ≤ r)
    {χ : Finset (Fin N) → Bool} (hfree : IsMonotonePathFree₂ r k l χ)
    (j : ℕ) (hj1 : 1 ≤ j) (hjr : j ≤ r - 1) (w : Fin (j + 1) ↪o Fin N) :
    ¬ (tupleLabel hr hfree j hjr (dropFirst w) ≤
        tupleLabel hr hfree j hjr (dropLast w)) :=
  not_tupleLabel_dropFirst_le_dropLast hr hfree j hj1 hjr w

/-- **Distinctness of Moshkovitz–Shapira vertex labels**: for `2 ≤ r` and any
`(k, l)`-monotone-path-free `2`-coloring `χ` on `Fin N`, distinct vertices `u ≠ v` receive distinct
labels in `DownsetPosetTower r k l`. -/
theorem vertexLabel_ne_of_ne {r k l N : ℕ} (hr : 2 ≤ r)
    {χ : Finset (Fin N) → Bool} (hfree : IsMonotonePathFree₂ r k l χ)
    {u v : Fin N} (hne : u ≠ v) :
    Hypergraph.vertexLabel hr hfree u ≠
      Hypergraph.vertexLabel hr hfree v :=
  fun hEq ↦ hne (vertexLabel_injective hr hfree hEq)

/-- **Moshkovitz–Shapira Ramsey upper bound**: for `2 ≤ r`, `1 ≤ k`, and `1 ≤ l`,
`ramPath r k l ≤ Fintype.card (DownsetPosetTower r k l)`. -/
theorem ramPath_le_card_downsetPosetTower {r k l : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) (hl : 1 ≤ l) :
    ramPath r k l ≤ Fintype.card (DownsetPosetTower r k l) := by
  rw [ramPath_eq_sSup]
  exact csSup_le (nonempty_setOf_isMonotonePathFree₂ hr hk hl) fun _ ⟨_, hfree⟩ ↦ by
    simpa using card_le_of_isMonotonePathFree₂ hr hfree

/-- **Symmetric Moshkovitz–Shapira Ramsey upper bound**: for `2 ≤ r` and `1 ≤ n`,
$\mathrm{ram}_{\mathsf{p}}^{(r)}(n) \le |\mathcal{P}_r(n)|$. -/
theorem ramPathSym_le_card_symDownsetPosetTower {r n : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n) :
    ramPathSym r n ≤ Fintype.card (SymDownsetPosetTower r n) := by
  rw [ramPathSym_def]
  exact ramPath_le_card_downsetPosetTower hr hn hn

/-- **Exact Moshkovitz–Shapira Ramsey formula**: for `2 ≤ r`, `1 ≤ k`, and `1 ≤ l`,
`ramPath r k l = Fintype.card (DownsetPosetTower r k l)`. -/
theorem ramPath_eq_card_downsetPosetTower {r k l : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) (hl : 1 ≤ l) :
    ramPath r k l = Fintype.card (DownsetPosetTower r k l) := by
  rw [ramPath_def]
  exact monotonePathRamseyNumber_eq_card_downsetPosetTower hr hk hl

/-- **Symmetric Moshkovitz–Shapira Ramsey formula**: for `2 ≤ r` and `1 ≤ n`,
$\mathrm{ram}_{\mathsf{p}}^{(r)}(n) = |\mathcal{P}_r(n)|$. -/
theorem ramPathSym_eq_card_symDownsetPosetTower {r n : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n) :
    ramPathSym r n = Fintype.card (SymDownsetPosetTower r n) := by
  rw [ramPathSym_def]
  exact ramPath_eq_card_downsetPosetTower hr hn hn

/-- **Non-saturation below the poset-tower cardinality**: for `2 ≤ r`, `1 ≤ k`, `1 ≤ l`, and any
finite linearly ordered vertex type `V` with
`Fintype.card V < Fintype.card (DownsetPosetTower r k l)`, no `2`-coloring `χ` on `V` is
`(k, l)`-path-saturated. -/
theorem not_isPathSaturated_of_card_lt {r k l : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) (hl : 1 ≤ l)
    {V : Type*} [LinearOrder V] [Fintype V] {χ : Finset V → Bool}
    (hlt : Fintype.card V < Fintype.card (DownsetPosetTower r k l)) :
    ¬ IsPathSaturated r k l χ := by
  rintro ⟨hfree, hno_ext⟩
  obtain ⟨emb, χ', hχ', hfree'⟩ :=
    exists_orderEmbedding_extension_of_lt_card hr hk hl hfree hlt
  exact hno_ext (Nat.lt_succ_self (Fintype.card V)) emb χ' (fun e _ ↦ hχ' e) hfree'

/-- **Cardinality characterization of `(k, l)`-path-saturated colorings**: for `2 ≤ r`, `1 ≤ k`,
and `1 ≤ l`, a `2`-coloring `χ` on `V` is `(k, l)`-path-saturated if and only if `χ` is
`(k, l)`-monotone-path-free and `Fintype.card V = Fintype.card (DownsetPosetTower r k l)`. -/
theorem isPathSaturated_iff_card_eq {r k l : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) (hl : 1 ≤ l)
    {V : Type*} [LinearOrder V] [Fintype V] {χ : Finset V → Bool} :
    IsPathSaturated r k l χ ↔
      IsMonotonePathFree₂ r k l χ ∧ Fintype.card V = Fintype.card (DownsetPosetTower r k l) := by
  refine ⟨fun hsat ↦ ⟨hsat.1, le_antisymm (card_le_of_isMonotonePathFree₂ hr hsat.1)
    (not_lt.mp fun hlt ↦ not_isPathSaturated_of_card_lt hr hk hl hlt hsat)⟩, ?_⟩
  rintro ⟨hfree, hcard⟩
  exact isPathSaturated_of_card_eq_ramPath hr hfree
    (hcard.trans (ramPath_eq_card_downsetPosetTower hr hk hl).symm)

/-- For `2 ≤ r`, `1 ≤ k`, and `1 ≤ l`, a `2`-coloring `χ` on `V` is `(k, l)`-path-saturated if and
only if `χ` is `(k, l)`-monotone-path-free and `Fintype.card V = ramPath r k l`. -/
theorem isPathSaturated_iff_card_eq_ramPath {r k l : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) (hl : 1 ≤ l)
    {V : Type*} [LinearOrder V] [Fintype V] {χ : Finset V → Bool} :
    IsPathSaturated r k l χ ↔ IsMonotonePathFree₂ r k l χ ∧ Fintype.card V = ramPath r k l := by
  rw [isPathSaturated_iff_card_eq hr hk hl, ramPath_eq_card_downsetPosetTower hr hk hl]

/-- **Exact poset-tower evaluation of `satPath`**: for `2 ≤ r`, `1 ≤ k`, and `1 ≤ l`,
`satPath r k l = Fintype.card (DownsetPosetTower r k l)`. -/
theorem satPath_eq_card_downsetPosetTower {r k l : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) (hl : 1 ≤ l) :
    satPath r k l = Fintype.card (DownsetPosetTower r k l) := by
  apply le_antisymm
  · exact (satPath_le_ramPath hr hk hl).trans
      (le_of_eq (ramPath_eq_card_downsetPosetTower hr hk hl))
  · rw [satPath_def]
    refine le_csInf (nonempty_setOf_isPathSaturated hr hk hl) fun N ⟨χ, hsat⟩ ↦ ?_
    have hcard := ((isPathSaturated_iff_card_eq hr hk hl).mp hsat).2
    rw [Fintype.card_fin] at hcard
    exact le_of_eq hcard.symm

/-- **Symmetric hypergraph monotone path saturation formula**: for all `2 ≤ r` and `1 ≤ n`,
$\mathrm{sat}_{\mathsf{p}}^{(r)}(n) = |\mathcal{P}_r(n)|$. -/
theorem satPathSym_eq_card_symDownsetPosetTower {r n : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n) :
    satPathSym r n = Fintype.card (SymDownsetPosetTower r n) := by
  rw [satPathSym_def]
  exact satPath_eq_card_downsetPosetTower hr hn hn

/-- **Hypergraph monotone path saturation equals the Ramsey number**: for all integers `2 ≤ r`,
`1 ≤ k`, and `1 ≤ l`, $\mathrm{sat}_{\mathsf{p}}^{(r)}(k, \ell) =
\mathrm{ram}_{\mathsf{p}}^{(r)}(k, \ell)$. -/
theorem satPath_eq_ramPath {r k l : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) (hl : 1 ≤ l) :
    satPath r k l = ramPath r k l := by
  rw [satPath_eq_card_downsetPosetTower hr hk hl, ramPath_eq_card_downsetPosetTower hr hk hl]

/-- For all integers `2 ≤ r` and `1 ≤ n`, the symmetric monotone path saturation number equals the
symmetric Ramsey number: `satPathSym r n = ramPathSym r n`. -/
theorem satPathSym_eq_ramPathSym {r n : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n) :
    satPathSym r n = ramPathSym r n := by
  rw [satPathSym_eq_card_symDownsetPosetTower hr hn,
    ramPathSym_eq_card_symDownsetPosetTower hr hn]

end MoshkovitzShapiraSaturation

/-! ### 4. Concrete evaluations and non-vacuity / sharpness witnesses -/

section SpecializationsAndWitnesses

/-- Ordered-graph monotone path Ramsey number (`r = 2`): for `1 ≤ k` and `1 ≤ l`,
`ramPath 2 k l = k * l`. -/
theorem ramPath_two {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    ramPath 2 k l = k * l := by
  rw [ramPath_def]
  exact monotonePathRamseyNumber_two hk hl

/-- Exact equality between the ordered-graph monotone path Ramsey number and the Erdős–Szekeres
sequence Ramsey number: for `1 ≤ k` and `1 ≤ l`, `ramPath 2 k l = ramSeq (k + 1) (l + 1)`. -/
theorem ramPath_two_eq_ramSeq_succ {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    ramPath 2 k l = ramSeq (k + 1) (l + 1) := by
  rw [ramPath_two hk hl, ramSeq_eq (Nat.le_add_left 1 k) (Nat.le_add_left 1 l)]
  simp

/-- Ordered-graph monotone path saturation number (`r = 2`): for `1 ≤ k` and `1 ≤ l`,
`satPath 2 k l = k * l`. -/
theorem satPath_two {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    satPath 2 k l = k * l := by
  rw [satPath_eq_ramPath (by decide) hk hl, ramPath_two hk hl]

/-- Single-edge monotone path Ramsey number (`k = l = 1`): for `2 ≤ r`,
`ramPath r 1 1 = r - 1`. -/
theorem ramPath_one_one {r : ℕ} (hr : 2 ≤ r) :
    ramPath r 1 1 = r - 1 := by
  rw [ramPath_def]
  exact monotonePathRamseyNumber_one_one hr

/-- Single-edge monotone path saturation number (`k = l = 1`): for `2 ≤ r`,
`satPath r 1 1 = r - 1`. -/
theorem satPath_one_one {r : ℕ} (hr : 2 ≤ r) :
    satPath r 1 1 = r - 1 := by
  rw [satPath_eq_ramPath hr le_rfl le_rfl, ramPath_one_one hr]

/-- Three-uniform length-`2` monotone path Ramsey number: `ramPath 3 2 2 = 6`. -/
theorem ramPath_three_two_two : ramPath 3 2 2 = 6 := by
  rw [ramPath_def]
  exact monotonePathRamseyNumber_three_two_two

/-- Three-uniform length-`2` monotone path saturation number: `satPath 3 2 2 = 6`. -/
theorem satPath_three_two_two : satPath 3 2 2 = 6 := by
  rw [satPath_eq_ramPath (by decide) (by decide) (by decide), ramPath_three_two_two]

/-- Intended-domain non-vacuity witness on `Fin 6`: there exists a `(2, 2)`-path-saturated
`2`-coloring of the `3`-uniform complete ordered hypergraph on `6` vertices. -/
theorem exists_isPathSaturated_three_two_two_fin_six :
    ∃ χ : Finset (Fin 6) → Bool, IsPathSaturated 3 2 2 χ := by
  obtain ⟨χ, hfree⟩ := exists_isMonotonePathFree₂_three_two_two_fin_six
  refine ⟨χ, isPathSaturated_of_card_eq_ramPath (by decide) hfree ?_⟩
  rw [Fintype.card_fin, ramPath_three_two_two]

/-- Sharpness witness on `Fin 5`: no `2`-coloring of the `3`-uniform complete ordered hypergraph on
`5` vertices is `(2, 2)`-path-saturated, confirming that `satPath 3 2 2 = 6` is the exact minimum
size. -/
theorem not_exists_isPathSaturated_three_two_two_fin_five :
    ¬ ∃ χ : Finset (Fin 5) → Bool, IsPathSaturated 3 2 2 χ := by
  rintro ⟨χ, hsat⟩
  refine not_isPathSaturated_of_card_lt (r := 3) (k := 2) (l := 2)
    (by decide) (by decide) (by decide) ?_ hsat
  have hcard : Fintype.card (DownsetPosetTower 3 2 2) = 6 := card_symDownsetPosetTower_three_two
  rw [Fintype.card_fin, hcard]
  decide

end SpecializationsAndWitnesses

end Papers.arxiv_2312_01223

end
