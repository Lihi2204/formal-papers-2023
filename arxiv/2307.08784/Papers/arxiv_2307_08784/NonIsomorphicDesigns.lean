module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anamari Nakic, "The first example of a
   simple $2-(81,6,2)$ design", arXiv:2307.08784v1, https://arxiv.org/abs/2307.08784v1, DOI:
   https://doi.org/10.1016/j.exco.2021.100005. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2307_08784.GreigMullinDesign
public import Papers.arxiv_2307_08784.Introduction
public import Papers.arxiv_2307_08784.NakicDesign

/-!
# Lower Bound on Isomorphism Classes of `2-(81, 6, 2)` Designs

Proof of the main result of Anamari Nakic, *The first example of a simple $2-(81,6,2)$ design*
(`arXiv:2307.08784v1`, Section 2, lines 250–252): the number of pairwise non-isomorphic
`2-(81, 6, 2)` designs is at least `2`.

Specifically:
1. `Papers.arxiv_2307_08784.nakicIndexedBlocks` is a simple, strictly additive `(81, 6, 2)`-BIBD
   whose blocks are unions of two disjoint parallel lines of `AG(4, 3)`.
2. `Papers.arxiv_2307_08784.gmBlocks` (Greig–Mullin Example 2.7) is a non-simple `(81, 6, 2)`-BIBD
   with `16` pairs of repeated blocks.
3. Because simplicity is invariant under `BlockIncidence.Iso`, these two designs are not isomorphic
   (`Papers.arxiv_2307_08784.isEmpty_iso_nakic_gm`), giving at least two distinct isomorphism
   classes among all `(81, 6, 2)`-BIBDs
   (`Papers.arxiv_2307_08784.two_le_card_iso_classes_bibd_81_6_2`).

## Main declarations

- `Papers.arxiv_2307_08784.isEmpty_iso_nakic_gm`: no incidence isomorphism exists between
  `Papers.arxiv_2307_08784.nakicIndexedBlocks` and `Papers.arxiv_2307_08784.gmBlocks`.
- `Papers.arxiv_2307_08784.exists_two_non_isomorphic_bibd_81_6_2`: existence of two non-isomorphic
  `(81, 6, 2)`-BIBDs (one simple and strictly additive, one non-simple with `16` pairs of repeated
  blocks).
- `Papers.arxiv_2307_08784.BIBD8162`, `Papers.arxiv_2307_08784.bibd8162Setoid`,
  `Papers.arxiv_2307_08784.exists_iso_bibd8162_of_isBIBD`, `Papers.arxiv_2307_08784.nakicFin81`,
  `Papers.arxiv_2307_08784.gmFin81`, `Papers.arxiv_2307_08784.nakicFin81_not_equiv_gmFin81`,
  `Papers.arxiv_2307_08784.two_le_card_iso_classes_bibd_81_6_2`: canonical classification of all
  `(81, 6, 2)`-BIBDs up to incidence isomorphism on `Fin 81` and `Fin 432`, proving at least `2`
  distinct isomorphism classes (`Nat.card`, `ENat.card`, and `Cardinal.mk` forms).

## Source correspondence

- `main.tex` (Section 2, lines 190–194 and 247–252):
  - `Papers.arxiv_2307_08784.isEmpty_iso_nakic_gm`,
    `Papers.arxiv_2307_08784.exists_two_non_isomorphic_bibd_81_6_2`,
    `Papers.arxiv_2307_08784.two_le_card_iso_classes_bibd_81_6_2`: formalizes the main displayed
    theorem "The number of pairwise non-isomorphic $2-(81,6,2)$ designs is at least equal to $2$."
-/

@[expose] public section

namespace Papers.arxiv_2307_08784

open BlockIncidence

section NonIsomorphicDesigns

/-- Nakic's simple design `Papers.arxiv_2307_08784.nakicIndexedBlocks` and Greig–Mullin's
non-simple design `Papers.arxiv_2307_08784.gmBlocks` are not isomorphic. -/
theorem isEmpty_iso_nakic_gm : IsEmpty (Iso nakicIndexedBlocks gmBlocks) :=
  not_iso_of_isSimple_of_not_isSimple isSimple_nakicIndexedBlocks not_isSimple_gmBlocks

/-- There exist two non-isomorphic `(81, 6, 2)`-BIBDs: one simple and strictly additive (whose
blocks are unions of two parallel lines in `AG(4, 3)`), and one non-simple with `16` pairs of
repeated blocks. -/
theorem exists_two_non_isomorphic_bibd_81_6_2 :
    ∃ (P₁ B₁ P₂ B₂ : Type) (_ : Fintype P₁) (_ : Fintype B₁)
      (_ : Fintype P₂) (_ : Fintype B₂)
      (blocks₁ : B₁ → Finset P₁) (blocks₂ : B₂ → Finset P₂),
      IsBIBD blocks₁ 81 6 2 ∧ IsBIBD blocks₂ 81 6 2 ∧
      IsSimple blocks₁ ∧ IsStrictlyAdditiveDesign blocks₁ ∧
      ¬ IsSimple blocks₂ ∧ IsEmpty (Iso blocks₁ blocks₂) :=
  ⟨NakicPoint, ↥nakicDesignBlocks, GMPoint, GMBlockIdx,
    inferInstance, inferInstance, inferInstance, inferInstance,
    nakicIndexedBlocks, gmBlocks,
    isBIBD_nakicIndexedBlocks, isBIBD_gmBlocks,
    isSimple_nakicIndexedBlocks, isStrictlyAdditiveDesign_nakicIndexedBlocks,
    not_isSimple_gmBlocks, isEmpty_iso_nakic_gm⟩

/-- Canonical carrier type of all indexed `(81, 6, 2)`-BIBDs on `Fin 81` points and `Fin 432`
blocks. -/
abbrev BIBD8162 : Type := {blocks : Fin 432 → Finset (Fin 81) // IsBIBD blocks 81 6 2}

private lemma isBIBD_transport {P B : Type*} [Fintype P] [Fintype B]
    {blocks : B → Finset P} (hB : IsBIBD blocks 81 6 2)
    (eP : P ≃ Fin 81) (eB : B ≃ Fin 432) :
    let blocks' : Fin 432 → Finset (Fin 81) := fun i ↦ (blocks (eB.symm i)).map eP.toEmbedding
    IsBIBD blocks' 81 6 2 ∧ Nonempty (Iso blocks blocks') := by
  classical
  let blocks' : Fin 432 → Finset (Fin 81) := fun i ↦ (blocks (eB.symm i)).map eP.toEmbedding
  have hiso : Iso blocks blocks' :=
    Iso.mkOfEquivs eP eB fun x b ↦ by
      simp only [blocks', eB.symm_apply_apply, Finset.mem_map, Equiv.toEmbedding_apply]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ (eP.injective hyx) ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  exact ⟨hiso.isBIBD_iff.mp hB, ⟨hiso⟩⟩

/-- Setoid of incidence isomorphism on `Papers.arxiv_2307_08784.BIBD8162`. -/
def bibd8162Setoid : Setoid BIBD8162 where
  r b₁ b₂ := Nonempty (Iso b₁.1 b₂.1)
  iseqv :=
    ⟨fun b ↦ ⟨Configuration.Iso.refl (Fin 81) (Line b.1)⟩,
     fun ⟨e⟩ ↦ ⟨e.symm⟩,
     fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩

/-- Every indexed `(81, 6, 2)`-BIBD on arbitrary finite point and block types is isomorphic to a
canonical representative in `Papers.arxiv_2307_08784.BIBD8162`. -/
theorem exists_iso_bibd8162_of_isBIBD {P B : Type*} [Fintype P] [Fintype B]
    {blocks : B → Finset P} (hB : IsBIBD blocks 81 6 2) :
    ∃ d : BIBD8162, Nonempty (Iso blocks d.1) := by
  have hP : Fintype.card P = 81 := hB.card_points
  have hBcard : Fintype.card B = 432 := (bibd_81_6_2_params hB).2.1
  let eP : P ≃ Fin 81 := Fintype.equivFinOfCardEq hP
  let eB : B ≃ Fin 432 := Fintype.equivFinOfCardEq hBcard
  have ht := isBIBD_transport hB eP eB
  exact ⟨⟨_, ht.1⟩, ht.2⟩

/-- Canonical `Papers.arxiv_2307_08784.BIBD8162` representative of Nakic's simple design
`Papers.arxiv_2307_08784.nakicIndexedBlocks`. -/
noncomputable def nakicFin81 : BIBD8162 :=
  (exists_iso_bibd8162_of_isBIBD isBIBD_nakicIndexedBlocks).choose

/-- `Papers.arxiv_2307_08784.nakicIndexedBlocks` is isomorphic to
`Papers.arxiv_2307_08784.nakicFin81`. -/
theorem nonempty_iso_nakic_nakicFin81 : Nonempty (Iso nakicIndexedBlocks nakicFin81.1) :=
  (exists_iso_bibd8162_of_isBIBD isBIBD_nakicIndexedBlocks).choose_spec

/-- Canonical `Papers.arxiv_2307_08784.BIBD8162` representative of Greig–Mullin's non-simple design
`Papers.arxiv_2307_08784.gmBlocks`. -/
noncomputable def gmFin81 : BIBD8162 :=
  (exists_iso_bibd8162_of_isBIBD isBIBD_gmBlocks).choose

/-- `Papers.arxiv_2307_08784.gmBlocks` is isomorphic to `Papers.arxiv_2307_08784.gmFin81`. -/
theorem nonempty_iso_gm_gmFin81 : Nonempty (Iso gmBlocks gmFin81.1) :=
  (exists_iso_bibd8162_of_isBIBD isBIBD_gmBlocks).choose_spec

/-- `Papers.arxiv_2307_08784.nakicFin81` and `Papers.arxiv_2307_08784.gmFin81` represent distinct
isomorphism classes in `Papers.arxiv_2307_08784.bibd8162Setoid`. -/
theorem nakicFin81_not_equiv_gmFin81 :
    (Quotient.mk bibd8162Setoid nakicFin81) ≠ Quotient.mk bibd8162Setoid gmFin81 := by
  intro heq
  obtain ⟨e1⟩ := nonempty_iso_nakic_nakicFin81
  obtain ⟨e2⟩ := Quotient.eq.mp heq
  obtain ⟨e3⟩ := nonempty_iso_gm_gmFin81
  exact isEmpty_iso_nakic_gm.false ((e1.trans e2).trans e3.symm)

/-- **Main Theorem**: The number of pairwise non-isomorphic `2-(81, 6, 2)` designs (isomorphism
classes in `Quotient bibd8162Setoid`, classifying all `(81, 6, 2)`-BIBDs up to incidence
isomorphism) is at least `2`. -/
theorem two_le_card_iso_classes_bibd_81_6_2 :
    2 ≤ Nat.card (Quotient bibd8162Setoid) ∧
      2 ≤ ENat.card (Quotient bibd8162Setoid) ∧
      (2 : Cardinal) ≤ Cardinal.mk (Quotient bibd8162Setoid) := by
  classical
  have hfin : Finite (Quotient bibd8162Setoid) := Quotient.finite bibd8162Setoid
  let _ : Fintype (Quotient bibd8162Setoid) := Fintype.ofFinite _
  have h2 : 2 ≤ Fintype.card (Quotient bibd8162Setoid) := by
    have hpair :
        ({Quotient.mk bibd8162Setoid nakicFin81,
            Quotient.mk bibd8162Setoid gmFin81} :
          Finset (Quotient bibd8162Setoid)).card = 2 :=
      Finset.card_pair nakicFin81_not_equiv_gmFin81
    exact hpair ▸ Finset.card_le_univ _
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.card_eq_fintype_card]
    exact h2
  · rw [ENat.card_eq_coe_fintype_card]
    exact_mod_cast h2
  · rw [Cardinal.mk_fintype]
    exact_mod_cast h2

end NonIsomorphicDesigns

end Papers.arxiv_2307_08784
