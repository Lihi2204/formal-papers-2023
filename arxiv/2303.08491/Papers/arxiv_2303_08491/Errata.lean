module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klaas Pieter Hart, "Many subalgebras of
   $\mathcal{P}(\omega)/\mathit{fin}$", arXiv:2303.08491 (v4), https://arxiv.org/abs/2303.08491,
   DOI: https://doi.org/10.1016/j.topol.2025.109280. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_08491.CocountableSections

import Mathlib.Analysis.Real.Cardinality

/-!
# Formalization Discrepancy Analysis for `arXiv:2303.08491v4`

This module documents and formalizes a statement discrepancy in
`many-subalgebras.tex` (`arXiv:2303.08491v4`, Klaas Pieter Hart,
*Many subalgebras of $\mathcal{P}(\omega)/\mathit{fin}$*), pairing an explicit counterexample on
the paper's actual carrier with the corresponding repaired result:

1. **Unrestricted section `C(f) ⊆ dom(f)` (`many-subalgebras.tex`, Section 3, lines 234–235 and
   297)**:
   If `C(f)` is constrained only to be a subset of `f.dom` mapped bijectively onto `f[S(f)]`
   rather than a subset of `f.S`, then the tent map `errataTentMap` given by
   `x ↦ min x (1 - x)` on `[0, 1]` has `S(f) = (1/2, 1]`, `E(f) = [0, 1/2]`, and
   `f[S(f)] = [0, 1/2)` of cardinality `𝔠` (`errataTentMap_S`, `errataTentMap_E`,
   `errataTentMap_imageS`, `card_errataTentMap_imageS`). Taking `C_bad := errataTentMap.imageS`
   gives a bijection onto `errataTentMap.imageS` inside `errataTentMap.dom` on which every point is
   fixed (`errataTentMap_bijOn_imageS`, `errataTentMap_apply_eq_self_of_mem_imageS`), refuting
   `f(a) ≠ a` (`u_{α,β} ≠ a_{α,β}`). Choosing `C(f) ⊆ S(f)` via `chosenSection` restores
   `f(a) ≠ a` on `C(f)` (`cocountableIntervalMap_chosenSection_repaired`,
   `errataTentMap_chosenSection_repaired`).

## Main declarations

- `Papers.arxiv_2303_08491.errataTentMap`,
  `Papers.arxiv_2303_08491.errataTentMap_def`,
  `Papers.arxiv_2303_08491.dom_errataTentMap`,
  `Papers.arxiv_2303_08491.mem_dom_errataTentMap`,
  `Papers.arxiv_2303_08491.coe_apply_errataTentMap`,
  `Papers.arxiv_2303_08491.errataTentMap_apply_eq_self_of_le`,
  `Papers.arxiv_2303_08491.errataTentMap_apply_eq_symm_of_gt`,
  `Papers.arxiv_2303_08491.errataTentMap_S`,
  `Papers.arxiv_2303_08491.errataTentMap_E`,
  `Papers.arxiv_2303_08491.errataTentMap_imageS`,
  `Papers.arxiv_2303_08491.card_errataTentMap_imageS`,
  `Papers.arxiv_2303_08491.errataTentMap_imageS_subset_dom`,
  `Papers.arxiv_2303_08491.errataTentMap_apply_eq_self_of_mem_imageS`,
  `Papers.arxiv_2303_08491.errataTentMap_bijOn_imageS`,
  `Papers.arxiv_2303_08491.errataTentMap_unrestricted_section_fixes_all`,
  `Papers.arxiv_2303_08491.cocountableIntervalMap_chosenSection_repaired`,
  `Papers.arxiv_2303_08491.errataTentMap_chosenSection_repaired`.

## Source correspondence

- `many-subalgebras.tex` (`arXiv:2303.08491v4`):
  - Section 3, lines 234–235 and 297 (`C(f) ⊆ dom f`, `u_{α,β} ≠ a_{α,β}`):
    `errataTentMap` and `errataTentMap_unrestricted_section_fixes_all` vs.
    `CocountableIntervalMap.chosenSection`.
-/

@[expose] public section

namespace Papers.arxiv_2303_08491

open Set
open scoped Cardinal

/-! ### Unrestricted section `C(f) ⊆ dom(f)` -/

/-- The tent map $x \mapsto \min(x, 1 - x)$ on `[0, 1]` as a `CocountableIntervalMap` with
full domain `Set.univ`. -/
def errataTentMap : CocountableIntervalMap where
  dom := Set.univ
  compl_countable := by simp
  toContinuousMap :=
    ⟨fun x ↦ ⟨min (x.1 : ℝ) (1 - (x.1 : ℝ)),
        le_min x.1.2.1 (sub_nonneg.mpr x.1.2.2),
        min_le_of_left_le x.1.2.2⟩,
      Continuous.subtype_mk
        ((continuous_subtype_val.comp continuous_subtype_val).min
          (continuous_const.sub (continuous_subtype_val.comp continuous_subtype_val))) _⟩

/-- Definitional formula for `errataTentMap`. -/
theorem errataTentMap_def :
    errataTentMap =
      CocountableIntervalMap.mk Set.univ (by simp)
        ⟨fun x ↦ ⟨min (x.1 : ℝ) (1 - (x.1 : ℝ)),
            le_min x.1.2.1 (sub_nonneg.mpr x.1.2.2),
            min_le_of_left_le x.1.2.2⟩,
          Continuous.subtype_mk
            ((continuous_subtype_val.comp continuous_subtype_val).min
              (continuous_const.sub (continuous_subtype_val.comp continuous_subtype_val))) _⟩ :=
  rfl

/-- The domain of `errataTentMap` is `Set.univ`. -/
@[simp, grind =] theorem dom_errataTentMap : errataTentMap.dom = Set.univ := rfl

/-- Every point of `unitInterval` belongs to `errataTentMap.dom`. -/
theorem mem_dom_errataTentMap (x : unitInterval) : x ∈ errataTentMap.dom := Set.mem_univ x

/-- Real-valued pointwise evaluation of `errataTentMap`. -/
@[simp, grind =] theorem coe_apply_errataTentMap (x : unitInterval)
    (hx : x ∈ errataTentMap.dom) :
    (errataTentMap.apply x hx : ℝ) = min (x : ℝ) (1 - (x : ℝ)) :=
  rfl

/-- For `(x : ℝ) ≤ 1 / 2`, `errataTentMap` fixes `x`. -/
theorem errataTentMap_apply_eq_self_of_le {x : unitInterval} (hx : x ∈ errataTentMap.dom)
    (hle : (x : ℝ) ≤ 1 / 2) : errataTentMap.apply x hx = x := by
  apply Subtype.ext
  rw [coe_apply_errataTentMap, min_eq_left (by linarith)]

/-- For `(1 / 2 : ℝ) < x`, `errataTentMap` sends `x` to `1 - x`. -/
theorem errataTentMap_apply_eq_symm_of_gt {x : unitInterval} (hx : x ∈ errataTentMap.dom)
    (hlt : (1 / 2 : ℝ) < x) : errataTentMap.apply x hx = unitInterval.symm x := by
  apply Subtype.ext
  rw [coe_apply_errataTentMap, unitInterval.coe_symm_eq, min_eq_right (by linarith)]

/-- The moved-point locus `S(errataTentMap)` is `(1 / 2, 1]` inside `unitInterval`. -/
theorem errataTentMap_S :
    errataTentMap.S = {x : unitInterval | (1 / 2 : ℝ) < x} := by
  ext x
  rw [errataTentMap.mem_S_iff_of_mem_dom (mem_dom_errataTentMap x)]
  change _ ↔ (1 / 2 : ℝ) < (x : ℝ)
  constructor
  · intro hne
    by_contra hle
    push Not at hle
    exact hne (errataTentMap_apply_eq_self_of_le (mem_dom_errataTentMap x) hle)
  · intro hlt heq
    have hval := congrArg Subtype.val heq
    rw [coe_apply_errataTentMap, min_eq_right (by linarith)] at hval
    linarith

/-- The fixed-point locus `E(errataTentMap)` is `[0, 1 / 2]` inside `unitInterval`. -/
theorem errataTentMap_E :
    errataTentMap.E = {x : unitInterval | (x : ℝ) ≤ 1 / 2} := by
  ext x
  rw [errataTentMap.mem_E_iff_of_mem_dom (mem_dom_errataTentMap x)]
  change _ ↔ (x : ℝ) ≤ 1 / 2
  constructor
  · intro heq
    have hval := congrArg Subtype.val heq
    rw [coe_apply_errataTentMap] at hval
    linarith [min_le_right (x : ℝ) (1 - (x : ℝ))]
  · intro hle
    exact errataTentMap_apply_eq_self_of_le (mem_dom_errataTentMap x) hle

/-- The moved-point image `errataTentMap.imageS` is `[0, 1 / 2)` inside `unitInterval`. -/
theorem errataTentMap_imageS :
    errataTentMap.imageS = {y : unitInterval | (y : ℝ) < 1 / 2} := by
  ext y
  rw [CocountableIntervalMap.mem_imageS_iff]
  change _ ↔ (y : ℝ) < 1 / 2
  constructor
  · rintro ⟨x, hx, hne, rfl⟩
    have hlt : (1 / 2 : ℝ) < x := by
      have hxS : x ∈ errataTentMap.S :=
        (errataTentMap.mem_S_iff_of_mem_dom hx).mpr hne
      rw [errataTentMap_S] at hxS
      exact hxS
    rw [errataTentMap_apply_eq_symm_of_gt hx hlt, unitInterval.coe_symm_eq]
    linarith
  · intro hy
    refine ⟨unitInterval.symm y, mem_dom_errataTentMap _, ?_, ?_⟩
    · have hgt : (1 / 2 : ℝ) < (unitInterval.symm y : ℝ) := by
        rw [unitInterval.coe_symm_eq]
        linarith
      intro heq
      have hmem : unitInterval.symm y ∈ errataTentMap.S := by
        rw [errataTentMap_S]
        exact hgt
      exact (errataTentMap.mem_S_iff_of_mem_dom (mem_dom_errataTentMap _)).mp hmem heq
    · have hgt : (1 / 2 : ℝ) < (unitInterval.symm y : ℝ) := by
        rw [unitInterval.coe_symm_eq]
        linarith
      rw [errataTentMap_apply_eq_symm_of_gt (mem_dom_errataTentMap _) hgt,
        unitInterval.symm_symm]

/-- The moved-point image `errataTentMap.imageS` has cardinality continuum `𝔠`. -/
theorem card_errataTentMap_imageS : #errataTentMap.imageS = 𝔠 := by
  refine errataTentMap.mk_imageS_eq_continuum_iff.mpr fun hcnt ↦ ?_
  have hsub : Set.Icc (0 : ℝ) (1 / 3) ⊆ Subtype.val '' errataTentMap.imageS := by
    intro y hy
    have hy1 : y ≤ 1 := hy.2.trans (by norm_num)
    refine ⟨⟨y, hy.1, hy1⟩, ?_, rfl⟩
    rw [errataTentMap_imageS]
    exact hy.2.trans_lt (by norm_num)
  have hIcc : (Set.Icc (0 : ℝ) (1 / 3)).Countable :=
    (hcnt.image Subtype.val).mono hsub
  exact absurd (Cardinal.Real.Icc_countable_iff.mp hIcc) (by norm_num)

/-- The unrestricted section `C_bad := errataTentMap.imageS` is contained in
`errataTentMap.dom`. -/
theorem errataTentMap_imageS_subset_dom : errataTentMap.imageS ⊆ errataTentMap.dom := by
  intro _ _
  exact mem_dom_errataTentMap _

/-- On `C_bad := errataTentMap.imageS`, `errataTentMap` acts as the identity, so every point
`a ∈ C_bad` satisfies `errataTentMap.apply a ha = a`. -/
theorem errataTentMap_apply_eq_self_of_mem_imageS :
    ∀ a ∈ errataTentMap.imageS, ∀ ha : a ∈ errataTentMap.dom,
      errataTentMap.apply a ha = a := by
  intro a ha ha_dom
  rw [errataTentMap_imageS] at ha
  exact errataTentMap_apply_eq_self_of_le ha_dom (le_of_lt ha)

/-- `errataTentMap.toContinuousMap` restricts to a bijection from the preimage of
`C_bad := errataTentMap.imageS` in `errataTentMap.dom` onto `errataTentMap.imageS`. -/
theorem errataTentMap_bijOn_imageS :
    Set.BijOn errataTentMap.toContinuousMap
      (((↑) : errataTentMap.dom → unitInterval) ⁻¹' errataTentMap.imageS)
      errataTentMap.imageS := by
  refine ⟨fun z hz ↦ ?_, fun z₁ hz₁ z₂ hz₂ heq ↦ ?_, fun y hy ↦ ?_⟩
  · rw [CocountableIntervalMap.toContinuousMap_eq_apply,
      errataTentMap_apply_eq_self_of_mem_imageS z.1 hz z.2]
    exact hz
  · rw [CocountableIntervalMap.toContinuousMap_eq_apply,
      CocountableIntervalMap.toContinuousMap_eq_apply,
      errataTentMap_apply_eq_self_of_mem_imageS z₁.1 hz₁ z₁.2,
      errataTentMap_apply_eq_self_of_mem_imageS z₂.1 hz₂ z₂.2] at heq
    exact Subtype.ext heq
  · refine ⟨⟨y, mem_dom_errataTentMap y⟩, hy, ?_⟩
    rw [CocountableIntervalMap.toContinuousMap_eq_apply,
      errataTentMap_apply_eq_self_of_mem_imageS y hy (mem_dom_errataTentMap y)]

/-- Counterexample showing that constraining `C(f)` only to lie in `f.dom` rather than `f.S`
allows a map with `#f.imageS = 𝔠` and a section `C ⊆ f.dom` bijecting onto `f.imageS` on which
`f(a) = a` holds identically, refuting `f(a) ≠ a` (`u_{α,β} ≠ a_{α,β}`). -/
theorem errataTentMap_unrestricted_section_fixes_all :
    ∃ C ⊆ errataTentMap.dom,
      Set.BijOn errataTentMap.toContinuousMap
        (((↑) : errataTentMap.dom → unitInterval) ⁻¹' C) errataTentMap.imageS ∧
      #C = 𝔠 ∧
      ∀ a ∈ C, ∀ ha : a ∈ errataTentMap.dom, errataTentMap.apply a ha = a :=
  ⟨errataTentMap.imageS, errataTentMap_imageS_subset_dom, errataTentMap_bijOn_imageS,
    card_errataTentMap_imageS, errataTentMap_apply_eq_self_of_mem_imageS⟩

/-- Repaired section property for any `f : CocountableIntervalMap`: choosing `C(f)` via
`CocountableIntervalMap.chosenSection` ensures `C(f) ⊆ f.S`, a bijection onto `f.imageS`, and
`f(a) ≠ a` for every `a ∈ C(f)`. -/
theorem cocountableIntervalMap_chosenSection_repaired (f : CocountableIntervalMap) :
    f.chosenSection ⊆ f.S ∧
      Set.BijOn f.toContinuousMap
        (((↑) : f.dom → unitInterval) ⁻¹' f.chosenSection) f.imageS ∧
      ∀ a ∈ f.chosenSection, ∀ ha : a ∈ f.dom, f.apply a ha ≠ a :=
  ⟨f.chosenSection_subset_S, f.chosenSection_bijOn,
    fun _ ha ha_dom ↦ f.chosenSection_apply_ne_self ha ha_dom⟩

/-- Repaired section property specialized to `errataTentMap`: `errataTentMap.chosenSection` lies
in `(1 / 2, 1]` and satisfies `errataTentMap.apply a ha ≠ a` at every point. -/
theorem errataTentMap_chosenSection_repaired :
    errataTentMap.chosenSection ⊆ errataTentMap.S ∧
      Set.BijOn errataTentMap.toContinuousMap
        (((↑) : errataTentMap.dom → unitInterval) ⁻¹' errataTentMap.chosenSection)
        errataTentMap.imageS ∧
      ∀ a ∈ errataTentMap.chosenSection, ∀ ha : a ∈ errataTentMap.dom,
        errataTentMap.apply a ha ≠ a :=
  cocountableIntervalMap_chosenSection_repaired errataTentMap

end Papers.arxiv_2303_08491
