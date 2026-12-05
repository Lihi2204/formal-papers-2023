module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey R. Chekhlov, Peter V. Danchev,
   "Solution to the Uniformly Fully Inert Subgroups Problem for Abelian Groups",
   arXiv:2307.15932, https://arxiv.org/abs/2307.15932v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Andrey R. Chekhlov and Peter V. Danchev,
"Solution to the Uniformly Fully Inert Subgroups Problem for Abelian Groups",
arXiv:2307.15932 (arXiv:2307.15932v1), https://arxiv.org/abs/2307.15932v1,
https://doi.org/10.48550/arXiv.2307.15932. Original paper copyright (c) 2023 Andrey R. Chekhlov
and Peter V. Danchev, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors or
licensors is implied. See Papers/arxiv_2307_15932/README.md.
-/

public import PaperLib.GroupTheory.Subgroup.InertSubgroup
public import Mathlib.Algebra.Field.Rat

import PaperLib.GroupTheory.Subgroup.InertSharpness

/-!
# Section 1: Preliminaries and the Group Classes $\mathcal{I}$ and $\mathcal{U}$

This module formalizes Section 1 (*Preliminaries*) and the opening definition of Section 2 of
Andrey R. Chekhlov and Peter V. Danchev, *Solution to the Uniformly Fully Inert Subgroups Problem
for Abelian Groups* (`arXiv:2307.15932v1`), inside `namespace Papers.arxiv_2307_15932`:

- All groups in the paper are written additively and are abelian (`[AddCommGroup G]`).
- Building on the shared subgroup predicates `AddSubgroup.IsFullyInvariant`,
  `AddSubgroup.IsFullyInert`, `AddSubgroup.IsCharacteristicallyInert`,
  `AddSubgroup.IsUniformlyFullyInert`, `AddSubgroup.IsUniformlyCharacteristicallyInert`, and
  `AddSubgroup.Commensurable` (together with their `(φ(S) + S) / S` quotient-group characterizations
  in `PaperLib.GroupTheory.Subgroup.InertSubgroup`), we define the two group classes studied in
  the paper:
  - `Papers.arxiv_2307_15932.InClassI G` ($\mathcal{I}$): abelian groups in which every fully
    inert subgroup is commensurable with some fully invariant subgroup.
  - `Papers.arxiv_2307_15932.InClassU G` ($\mathcal{U}$): abelian groups in which every uniformly
    fully inert subgroup is commensurable with some fully invariant subgroup.
- We establish the inclusion `InClassI.inClassU`, subsingleton base cases, additive-equivalence
  invariance (`inClassI_equiv_iff`, `inClassU_equiv_iff`), and the non-membership witnesses on `ℚ`
  (`exists_isFullyInert_not_commensurable_isFullyInvariant_rat`,
  `exists_isCharacteristicallyInert_not_commensurable_characteristic_rat`, `not_inClassI_rat`).

## Main declarations

- `Papers.arxiv_2307_15932.InClassI`, `Papers.arxiv_2307_15932.inClassI_def`,
  `Papers.arxiv_2307_15932.inClassI_iff`,
  `Papers.arxiv_2307_15932.inClassI_of_subsingleton`,
  `Papers.arxiv_2307_15932.inClassI_equiv_iff`: the class $\mathcal{I}$ of abelian groups whose
  fully inert subgroups are commensurable with fully invariant subgroups.
- `Papers.arxiv_2307_15932.InClassU`, `Papers.arxiv_2307_15932.inClassU_def`,
  `Papers.arxiv_2307_15932.inClassU_iff`, `Papers.arxiv_2307_15932.InClassI.inClassU`,
  `Papers.arxiv_2307_15932.inClassU_of_subsingleton`,
  `Papers.arxiv_2307_15932.inClassU_equiv_iff`: the class $\mathcal{U}$ of abelian groups whose
  uniformly fully inert subgroups are commensurable with fully invariant subgroups.
- `Papers.arxiv_2307_15932.exists_isFullyInert_not_commensurable_isFullyInvariant_rat`,
  `Papers.arxiv_2307_15932.exists_isCharacteristicallyInert_not_commensurable_characteristic_rat`,
  `Papers.arxiv_2307_15932.not_inClassI_rat`: Section 1 counterexamples on `ℚ`.

## Source correspondence

- `main.tex` (`arXiv:2307.15932v1`):
  - Section 1, lines 197–208 (fully invariant, characteristic, (uniformly) fully/characteristically
    inert, and commensurable subgroups): imported from
    `PaperLib.GroupTheory.Subgroup.InertSubgroup` (`AddSubgroup.IsFullyInvariant`,
    `AddSubgroup.Characteristic`, `AddSubgroup.IsFullyInert`,
    `AddSubgroup.IsCharacteristicallyInert`, `AddSubgroup.IsUniformlyFullyInert`,
    `AddSubgroup.IsUniformlyCharacteristicallyInert`, `AddSubgroup.Commensurable`,
    `AddSubgroup.commensurable_iff_finite_sup_quotient`,
    `AddSubgroup.isFullyInert_iff_finite_sup_quotient`,
    `AddSubgroup.isCharacteristicallyInert_iff_finite_sup_quotient`,
    `AddSubgroup.isUniformlyFullyInert_iff_card_sup_quotient_le`,
    `AddSubgroup.isUniformlyCharacteristicallyInert_iff_card_sup_quotient_le`).
  - Section 1, line 211 (class $\mathcal{I}$): `Papers.arxiv_2307_15932.InClassI`.
  - Section 1, lines 215–216 (non-commensurability examples):
    `exists_isFullyInert_not_commensurable_isFullyInvariant_rat`,
    `exists_isCharacteristicallyInert_not_commensurable_characteristic_rat`, and
    `not_inClassI_rat`.
  - Section 1, line 219 (`[DDR, Corollary 1.9]`):
    `AddSubgroup.IsUniformlyCharacteristicallyInert.exists_characteristic_commensurable`
    (from `PaperLib.GroupTheory.Subgroup.InertSharpness`).
  - Section 2, line 227 (class $\mathcal{U}$): `Papers.arxiv_2307_15932.InClassU`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_15932

section Classes

variable (G : Type*) [AddCommGroup G]

/-- An additive abelian group `G` belongs to the class $\mathcal{I}$ if every fully inert
subgroup of `G` is commensurable with some fully invariant subgroup of `G`. -/
def InClassI : Prop :=
  ∀ H : AddSubgroup G, H.IsFullyInert →
    ∃ F : AddSubgroup G, F.IsFullyInvariant ∧ H.Commensurable F

/-- Definitional specification of `Papers.arxiv_2307_15932.InClassI`. -/
theorem inClassI_def :
    InClassI G ↔
      ∀ H : AddSubgroup G, H.IsFullyInert →
        ∃ F : AddSubgroup G, F.IsFullyInvariant ∧ H.Commensurable F := by
  rfl

/-- Unfolding equivalence for `Papers.arxiv_2307_15932.InClassI`. -/
@[grind =]
theorem inClassI_iff :
    InClassI G ↔
      ∀ H : AddSubgroup G, H.IsFullyInert →
        ∃ F : AddSubgroup G, F.IsFullyInvariant ∧ H.Commensurable F := by
  rfl

/-- An additive abelian group `G` belongs to the class $\mathcal{U}$ if every uniformly fully inert
subgroup of `G` is commensurable with some fully invariant subgroup of `G`. -/
def InClassU : Prop :=
  ∀ H : AddSubgroup G, H.IsUniformlyFullyInert →
    ∃ F : AddSubgroup G, F.IsFullyInvariant ∧ H.Commensurable F

/-- Definitional specification of `Papers.arxiv_2307_15932.InClassU`. -/
theorem inClassU_def :
    InClassU G ↔
      ∀ H : AddSubgroup G, H.IsUniformlyFullyInert →
        ∃ F : AddSubgroup G, F.IsFullyInvariant ∧ H.Commensurable F := by
  rfl

/-- Unfolding equivalence for `Papers.arxiv_2307_15932.InClassU`. -/
@[grind =]
theorem inClassU_iff :
    InClassU G ↔
      ∀ H : AddSubgroup G, H.IsUniformlyFullyInert →
        ∃ F : AddSubgroup G, F.IsFullyInvariant ∧ H.Commensurable F := by
  rfl

variable {G}

/-- Every group in the class $\mathcal{I}$ also belongs to the class $\mathcal{U}$, since every
uniformly fully inert subgroup is fully inert. -/
theorem InClassI.inClassU (hG : InClassI G) : InClassU G :=
  fun H hH ↦ (inClassI_iff G).mp hG H hH.isFullyInert

/-- Every subsingleton additive abelian group belongs to the class $\mathcal{I}$. -/
@[simp]
theorem inClassI_of_subsingleton [Subsingleton G] : InClassI G := by
  rw [inClassI_iff]
  intro H _
  exact ⟨H, AddSubgroup.isFullyInvariant_iff_le_comap.mpr fun φ x _ ↦
    Subsingleton.elim x 0 ▸ (H.comap φ).zero_mem, AddSubgroup.Commensurable.refl H⟩

/-- Every subsingleton additive abelian group belongs to the class $\mathcal{U}$. -/
@[simp]
theorem inClassU_of_subsingleton [Subsingleton G] : InClassU G :=
  inClassI_of_subsingleton.inClassU

end Classes

section EquivTransfer

variable {G G' : Type*} [AddCommGroup G] [AddCommGroup G']

private lemma commensurable_map_equiv_iff (e : G ≃+ G') {A B : AddSubgroup G} :
    (A.map e.toAddMonoidHom).Commensurable (B.map e.toAddMonoidHom) ↔ A.Commensurable B := by
  constructor
  · intro h
    have hc : ((A.map e.toAddMonoidHom).comap e.toAddMonoidHom).Commensurable
        ((B.map e.toAddMonoidHom).comap e.toAddMonoidHom) :=
      ⟨h.1.comap e.toAddMonoidHom, h.2.comap e.toAddMonoidHom⟩
    rwa [AddSubgroup.comap_map_eq_self_of_injective e.injective,
      AddSubgroup.comap_map_eq_self_of_injective e.injective] at hc
  · intro h
    exact ⟨h.1.map e.toAddMonoidHom, h.2.map e.toAddMonoidHom⟩

/-- Additive group isomorphisms preserve membership in the class $\mathcal{I}$. -/
theorem inClassI_equiv_iff (e : G ≃+ G') :
    InClassI G ↔ InClassI G' := by
  rw [inClassI_iff, inClassI_iff]
  constructor
  · intro hG K hK
    have hK' : (K.map e.symm.toAddMonoidHom).IsFullyInert :=
      (e.symm.isFullyInert_map_iff).mpr hK
    obtain ⟨F, hF_fi, hKF⟩ := hG (K.map e.symm.toAddMonoidHom) hK'
    refine ⟨F.map e.toAddMonoidHom, (e.isFullyInvariant_map_iff).mpr hF_fi, ?_⟩
    have hmapK : (K.map e.symm.toAddMonoidHom).map e.toAddMonoidHom = K := by
      ext y; simp
    have hcomm := (commensurable_map_equiv_iff e).mpr hKF
    rwa [hmapK] at hcomm
  · intro hG' H hH
    have hH' : (H.map e.toAddMonoidHom).IsFullyInert := (e.isFullyInert_map_iff).mpr hH
    obtain ⟨F', hF'_fi, hHF'⟩ := hG' (H.map e.toAddMonoidHom) hH'
    refine ⟨F'.map e.symm.toAddMonoidHom, (e.symm.isFullyInvariant_map_iff).mpr hF'_fi, ?_⟩
    have hmapF : (F'.map e.symm.toAddMonoidHom).map e.toAddMonoidHom = F' := by
      ext y; simp
    rw [← hmapF] at hHF'
    exact (commensurable_map_equiv_iff e).mp hHF'

/-- Additive group isomorphisms preserve membership in the class $\mathcal{U}$. -/
theorem inClassU_equiv_iff (e : G ≃+ G') :
    InClassU G ↔ InClassU G' := by
  rw [inClassU_iff, inClassU_iff]
  constructor
  · intro hG K hK
    have hK' : (K.map e.symm.toAddMonoidHom).IsUniformlyFullyInert :=
      (e.symm.isUniformlyFullyInert_map_iff).mpr hK
    obtain ⟨F, hF_fi, hKF⟩ := hG (K.map e.symm.toAddMonoidHom) hK'
    refine ⟨F.map e.toAddMonoidHom, (e.isFullyInvariant_map_iff).mpr hF_fi, ?_⟩
    have hmapK : (K.map e.symm.toAddMonoidHom).map e.toAddMonoidHom = K := by
      ext y; simp
    have hcomm := (commensurable_map_equiv_iff e).mpr hKF
    rwa [hmapK] at hcomm
  · intro hG' H hH
    have hH' : (H.map e.toAddMonoidHom).IsUniformlyFullyInert :=
      (e.isUniformlyFullyInert_map_iff).mpr hH
    obtain ⟨F', hF'_fi, hHF'⟩ := hG' (H.map e.toAddMonoidHom) hH'
    refine ⟨F'.map e.symm.toAddMonoidHom, (e.symm.isFullyInvariant_map_iff).mpr hF'_fi, ?_⟩
    have hmapF : (F'.map e.symm.toAddMonoidHom).map e.toAddMonoidHom = F' := by
      ext y; simp
    rw [← hmapF] at hHF'
    exact (commensurable_map_equiv_iff e).mp hHF'

end EquivTransfer

section RationalCounterexamples

/-- There exists a fully inert subgroup of `ℚ` (`ℤ = AddSubgroup.zmultiples (1 : ℚ)`) that is not
commensurable with any fully invariant subgroup of `ℚ`. -/
theorem exists_isFullyInert_not_commensurable_isFullyInvariant_rat :
    ∃ H : AddSubgroup ℚ, H.IsFullyInert ∧
      ¬ ∃ F : AddSubgroup ℚ, F.IsFullyInvariant ∧ H.Commensurable F := by
  refine ⟨AddSubgroup.zmultiples (1 : ℚ), AddSubgroup.isFullyInert_zmultiples_one_rat, ?_⟩
  rintro ⟨F, hF_fi, hComm⟩
  exact AddSubgroup.not_exists_characteristic_commensurable_zmultiples_one_rat
    ⟨F, hF_fi.characteristic, hComm⟩

/-- There exists a characteristically inert subgroup of `ℚ` (`ℤ = AddSubgroup.zmultiples (1 : ℚ)`)
that is not commensurable with any characteristic subgroup of `ℚ`. -/
theorem exists_isCharacteristicallyInert_not_commensurable_characteristic_rat :
    ∃ H : AddSubgroup ℚ, H.IsCharacteristicallyInert ∧
      ¬ ∃ K : AddSubgroup ℚ, K.Characteristic ∧ H.Commensurable K :=
  ⟨AddSubgroup.zmultiples (1 : ℚ),
    AddSubgroup.isFullyInert_zmultiples_one_rat.isCharacteristicallyInert,
    AddSubgroup.not_exists_characteristic_commensurable_zmultiples_one_rat⟩

/-- The additive group `ℚ` does not belong to the class $\mathcal{I}$: `ℤ ≤ ℚ` is fully inert yet
not commensurable with any fully invariant subgroup of `ℚ`. -/
theorem not_inClassI_rat : ¬ InClassI ℚ := by
  intro hRat
  obtain ⟨H, hH_fi, hNo⟩ := exists_isFullyInert_not_commensurable_isFullyInvariant_rat
  exact hNo ((inClassI_iff ℚ).mp hRat H hH_fi)

end RationalCounterexamples

end Papers.arxiv_2307_15932
