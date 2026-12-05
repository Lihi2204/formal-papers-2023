module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. H. Alqahtani, "C-open Sets on
   Topological Spaces", arXiv:2305.03166, https://arxiv.org/abs/2305.03166. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_03166.COpenSets
public import PaperLib.Topology.GeneralizedOpen.COpen
public import Mathlib.Topology.Instances.CantorSet

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# C-Operators on Topological Spaces

This module formalizes Section 3 (`main.tex` lines 165–382) of M. H. Alqahtani, "$C$-open Sets on
Topological Spaces" (`arXiv:2305.03166`), covering the $C$-interior, $C$-closure, $C$-derived
set, $C$-border, $C$-frontier, and $C$-exterior operators, their algebraic and duality properties,
and the accompanying counterexamples.

## Main declarations

- **$C$-interior and $C$-closure (`cInterior`, `cClosure`)**:
  - `mem_cInterior_iff_exists_isCOpen`, `cInterior_subset_interior_subset`,
    `subset_closure_subset_cClosure`.
  - `cInterior_excludedIrrational_eq_empty`, `cClosure_excludedIrrational_eq_univ`,
    `interior_rat_excludedIrrational`, `cInterior_rat_excludedIrrational`,
    `not_isFOpen_rat_excludedIrrational`, `cInterior_rat_excludedIrrational_ssubset`,
    `not_interior_subset_cInterior_rat_excludedIrrational`, `closure_irrational_excludedIrrational`,
    `cClosure_irrational_excludedIrrational`,
    `not_cClosure_subset_closure_irrational_excludedIrrational`.
  - `cInterior_univ`, `cInterior_subset`, `cInterior_mono`, `cInterior_idem`, `cInterior_inter`,
    `cInterior_union_subset`, `cInterior_rat_union_irrational_real`, `cInterior_rat_real`,
    `cInterior_rat_real_ssubset`, `cInterior_irrational_real`,
    `cInterior_irrational_real_ssubset`, `not_cInterior_rat_union_irrational_subset_real`.
  - `cClosure_empty`, `subset_cClosure`, `cClosure_mono`, `cClosure_union`, `cClosure_idem`,
    `cInterior_eq_sdiff_cClosure_compl`, `cClosure_eq_sdiff_cInterior_compl`.
- **$C$-derived set (`cDerivedSet`)**:
  - `derivedSet_subset_cDerivedSet`, `cDerivedSet_mono`, `cDerivedSet_union`,
    `cDerivedSet_inter_subset`.
  - `complHalfPoint`, `derivedSet_compl_half_particularPoint`,
    `cDerivedSet_compl_half_particularPoint`, `not_cDerivedSet_subset_derivedSet_particularPoint`.
  - `cDerivedSet_Ioo_real`, `cDerivedSet_Ioo_1_2_inter_2_3`,
    `cDerivedSet_Ioo_1_2_inter_cDerivedSet_Ioo_2_3`,
    `not_inter_cDerivedSet_subset_cDerivedSet_inter_real`, `isCOpen_Ioo_0_1_union_2_3_real`,
    `not_interval_or_compl_countable_Ioo_0_1_union_2_3_real`.
- **$C$-border (`cBorder`)**:
  - `border_subset_cBorder`, `cInterior_union_cBorder`, `cInterior_inter_cBorder_eq_empty`,
    `cBorder_eq_empty_of_isCOpen`, `cBorder_eq_empty_iff_cInterior_eq`,
    `cInterior_cBorder_eq_empty`, `cBorder_cBorder_eq`, `cBorder_eq_inter_cClosure_compl`.
  - `cBorder_range_inl_fortissimoSum_eq_empty`,
    `not_isCOpen_range_inl_fortissimoSum_counterexample`,
    `not_isCOpen_cInterior_range_inl_fortissimoSum`, `cBorder_compl_cantorSet_eq_empty`,
    `not_isCOpen_compl_cantorSet`, `not_isCOpen_cInterior_compl_cantorSet`,
    `not_isCClosed_cClosure_cantorSet`, `not_isCOpen_iff_cBorder_eq_empty`,
    `not_isCOpen_of_cBorder_eq_empty`, `complCantorSet_cBorder_eq_empty_not_isCOpen`,
    `fortissimoSum_cBorder_eq_empty_not_isCOpen`, `exists_isCOpen_and_cBorder_eq_empty_real`.
  - `border_rat_excludedIrrational`, `cBorder_rat_excludedIrrational`,
    `cBorder_rat_excludedIrrational_ne_empty`, `not_cBorder_subset_border_rat_excludedIrrational`.
- **$C$-frontier (`cFrontier`)**:
  - `frontier_subset_cFrontier`, `cInterior_union_cFrontier`, `cInterior_inter_cFrontier_eq_empty`,
    `cBorder_subset_cFrontier`, `cFrontier_eq_cClosure_inter_cClosure_compl`, `cFrontier_compl`,
    `cInterior_eq_sdiff_cFrontier`.
  - `frontier_rat_excludedIrrational`, `cFrontier_rat_excludedIrrational`,
    `not_cFrontier_subset_frontier_rat_excludedIrrational`, `cBorder_Ioc_1_2_real`,
    `cFrontier_Ioc_1_2_real`, `not_cFrontier_subset_cBorder_Ioc_real`.
- **$C$-exterior (`cExterior`)**:
  - `cExterior_subset_exterior`, `isOpen_cExterior`, `cExterior_eq_compl_cClosure`,
    `cExterior_cExterior`, `cExterior_antimono`, `cExterior_compl_cExterior`,
    `cInterior_subset_cExterior_cExterior`, `cExterior_union_eq_inter`, `cExterior_union_subset`,
    `union_cExterior_subset_cExterior_inter`, `inter_cExterior_subset_cExterior_inter`,
    `cInterior_union_cExterior_union_cFrontier`.
  - `interior_compl_irrational_excludedIrrational`, `cExterior_irrational_excludedIrrational`,
    `not_exterior_subset_cExterior_irrational_excludedIrrational`,
    `cExterior_Iio_2_union_Ioi_0_real`, `cExterior_Iio_2_real`, `cExterior_Ioi_0_real`,
    `not_union_cExterior_subset_cExterior_union_real`, `cExterior_Iic_2_inter_Ici_2_real`,
    `cExterior_Iic_2_real`, `cExterior_Ici_2_real`,
    `not_cExterior_inter_subset_inter_cExterior_real`.

## Source correspondence (`arXiv:2305.03166`, Section 3)

- `\label{13p7}` & unlabelled Definition (line 176): `TopologicalSpace.cInterior`,
  `TopologicalSpace.cClosure`, `mem_cInterior_iff_exists_isCOpen`.
- `\label{13p14}`: `cInterior_subset_interior_subset`, `subset_closure_subset_cClosure`.
- Example 12 (line 197): `interior_rat_excludedIrrational`, `cInterior_rat_excludedIrrational`,
  `not_isFOpen_rat_excludedIrrational`, `cInterior_rat_excludedIrrational_ssubset`,
  `not_interior_subset_cInterior_rat_excludedIrrational`, `closure_irrational_excludedIrrational`,
  `cClosure_irrational_excludedIrrational`,
  `not_cClosure_subset_closure_irrational_excludedIrrational`.
- `\label{13p13}` & unlabelled Theorem (line 206): `TopologicalSpace.cDerivedSet`,
  `derivedSet_subset_cDerivedSet`, `cDerivedSet_mono`, `cDerivedSet_union`,
  `cDerivedSet_inter_subset`.
- Example 15 (line 218): `complHalfPoint`, `derivedSet_compl_half_particularPoint`,
  `cDerivedSet_compl_half_particularPoint`, `not_cDerivedSet_subset_derivedSet_particularPoint`.
- Example 16 (line 223): `cDerivedSet_Ioo_real`, `cDerivedSet_Ioo_1_2_inter_2_3`,
  `cDerivedSet_Ioo_1_2_inter_cDerivedSet_Ioo_2_3`,
  `not_inter_cDerivedSet_subset_cDerivedSet_inter_real`, `isCOpen_Ioo_0_1_union_2_3_real`,
  `not_interval_or_compl_countable_Ioo_0_1_union_2_3_real`.
- `\label{13p16}`: `cInterior_univ`, `cInterior_subset`, `cInterior_mono`, `cInterior_idem`,
  `cInterior_inter`, `cInterior_union_subset`.
- Example 18 (line 245): `cInterior_rat_union_irrational_real`, `cInterior_rat_real`,
  `cInterior_rat_real_ssubset`, `cInterior_irrational_real`, `cInterior_irrational_real_ssubset`,
  `not_cInterior_rat_union_irrational_subset_real`.
- Unlabelled Theorem (line 251): `cClosure_empty`, `subset_cClosure`, `cClosure_mono`,
  `cClosure_union`, `cClosure_idem`.
- `\label{13p15}`: `cInterior_eq_sdiff_cClosure_compl`, `cClosure_eq_sdiff_cInterior_compl`.
- `\label{13p10}` & unlabelled Theorem (line 290): `TopologicalSpace.cBorder`,
  `border_subset_cBorder`, `cInterior_union_cBorder`, `cInterior_inter_cBorder_eq_empty`,
  `cBorder_eq_empty_of_isCOpen`, `cBorder_eq_empty_iff_cInterior_eq`,
  `cInterior_cBorder_eq_empty`, `cBorder_cBorder_eq`, `cBorder_eq_inter_cClosure_compl`,
  `exists_isCOpen_and_cBorder_eq_empty_real`; Theorem 22(iv) counterexamples and refutation:
  `not_isCOpen_iff_cBorder_eq_empty`, `not_isCOpen_of_cBorder_eq_empty`,
  `complCantorSet_cBorder_eq_empty_not_isCOpen`, `fortissimoSum_cBorder_eq_empty_not_isCOpen`.
- Example 23 (line 310): `border_rat_excludedIrrational`, `cBorder_rat_excludedIrrational`,
  `cBorder_rat_excludedIrrational_ne_empty`, `not_cBorder_subset_border_rat_excludedIrrational`.
- `\label{13p11}` & unlabelled Theorem (line 326, where item (vii) is labelled `(viii)` in source):
  `TopologicalSpace.cFrontier`, `frontier_subset_cFrontier`, `cInterior_union_cFrontier`,
  `cInterior_inter_cFrontier_eq_empty`, `cBorder_subset_cFrontier`,
  `cFrontier_eq_cClosure_inter_cClosure_compl`, `cFrontier_compl`, `cInterior_eq_sdiff_cFrontier`.
- Example 26 (line 345): `frontier_rat_excludedIrrational`, `cFrontier_rat_excludedIrrational`,
  `not_cFrontier_subset_frontier_rat_excludedIrrational`, `cBorder_Ioc_1_2_real`,
  `cFrontier_Ioc_1_2_real`, `not_cFrontier_subset_cBorder_Ioc_real`.
- `\label{13p12}` & unlabelled Theorem (line 357): `TopologicalSpace.cExterior`,
  `cExterior_subset_exterior`, `isOpen_cExterior`, `cExterior_eq_compl_cClosure`,
  `cExterior_cExterior`, `cExterior_antimono`, `cExterior_compl_cExterior`,
  `cInterior_subset_cExterior_cExterior`, `cExterior_union_eq_inter`, `cExterior_union_subset`,
  `union_cExterior_subset_cExterior_inter`, `inter_cExterior_subset_cExterior_inter`,
  `cInterior_union_cExterior_union_cFrontier`.
- Example 29 (line 379): `interior_compl_irrational_excludedIrrational`,
  `cExterior_irrational_excludedIrrational`,
  `not_exterior_subset_cExterior_irrational_excludedIrrational`, `cExterior_Iio_2_union_Ioi_0_real`,
  `cExterior_Iio_2_real`, `cExterior_Ioi_0_real`,
  `not_union_cExterior_subset_cExterior_union_real`, `cExterior_Iic_2_inter_Ici_2_real`,
  `cExterior_Iic_2_real`, `cExterior_Ici_2_real`,
  `not_cExterior_inter_subset_inter_cExterior_real`.

## Formalization notes

- **Definition 9(i), Theorem 11 proof, Theorem 17(v) proof, Theorem 20(i) proof, and Theorem
  22(iv) backward
  implication**: Definition 9(i) describes $\mathrm{int}^C(K)$ as "the largest $C$-open set
  contained in $K$", the proof of Theorem 11 treats $\mathrm{int}^C(K)$ as $C$-open and
  $\mathrm{cl}^C(K)$ as $C$-closed, the proof of Theorem 17(v) treats $\mathrm{int}^C(K \cap H)$
  as the largest $C$-open set in $K \cap H$, the proof of Theorem 20(i) assumes
  $X \setminus \mathrm{cl}^C(X \setminus K)$ is $C$-open, and Theorem 22(iv) claims $K$ is
  $C$-open if and only if $\mathrm{Bd}^C(K) = \emptyset$. Because $CO(X)$ is closed only under
  finite unions (not arbitrary unions), $\mathrm{int}^C(K)$ is always open—and
  $\mathrm{Bd}^C(K) = \emptyset \iff \mathrm{int}^C(K) = K$ holds sharply
  (`cBorder_eq_empty_iff_cInterior_eq`)—but $\mathrm{int}^C(K)$ need not be $C$-open and
  $\mathrm{Bd}^C(K) = \emptyset$ does not imply $K \in CO(X)$
  (`not_isCOpen_of_cBorder_eq_empty`, `not_isCOpen_iff_cBorder_eq_empty`). This is witnessed both
  on `WithTopology (ℕ ⊕ ℝ) fortissimoSumTopology` (`fortissimoSum_cBorder_eq_empty_not_isCOpen`,
  `cBorder_range_inl_fortissimoSum_eq_empty`, `not_isCOpen_range_inl_fortissimoSum_counterexample`,
  `not_isCOpen_cInterior_range_inl_fortissimoSum`) and in Euclidean $\mathbb{R}$ via
  `cantorSetᶜ` (`complCantorSet_cBorder_eq_empty_not_isCOpen`, `cBorder_compl_cantorSet_eq_empty`,
  `not_isCOpen_compl_cantorSet`, `not_isCOpen_cInterior_compl_cantorSet`,
  `not_isCClosed_cClosure_cantorSet`).
- **Example 16 prose characterization of $C$-open sets in $(\mathbb{R}, \mathcal{U})$**: The prose
  in Example 16 (line 224) asserts that every $C$-open subset of $(\mathbb{R}, \mathcal{U})$ is an
  open interval or $\mathbb{R} \setminus F$ for a countable closed set $F$. In fact,
  $(0, 1) \cup (2, 3)$ is $C$-open in $\mathbb{R}$ (`isCOpen_Ioo_0_1_union_2_3_real`) while being
  neither an open interval nor the complement of a countable closed set
  (`not_interval_or_compl_countable_Ioo_0_1_union_2_3_real`).
-/

@[expose] public section

namespace Papers.arxiv_2305_03166

open Set TopologicalSpace
open scoped Topology

section CInteriorAndCClosure

/-! ### $C$-interior, $C$-closure, and excluded-irrational witnesses -/

/-- A point $x \in X$ lies in $\mathrm{int}^C(K)$ if and only if there exists a $C$-open set
containing $x$ and contained in $K$. -/
theorem mem_cInterior_iff_exists_isCOpen {X : Type*} [TopologicalSpace X]
    {x : X} {K : Set X} :
    x ∈ cInterior K ↔ ∃ U : Set X, IsCOpen U ∧ x ∈ U ∧ U ⊆ K :=
  TopologicalSpace.mem_cInterior_iff

/-- For every subset $K \subseteq X$, $\mathrm{int}^C(K) \subseteq \mathrm{int}(K) \subseteq K$.
-/
theorem cInterior_subset_interior_subset {X : Type*} [TopologicalSpace X] {K : Set X} :
    cInterior K ⊆ interior K ∧ interior K ⊆ K :=
  ⟨TopologicalSpace.cInterior_subset_interior, interior_subset⟩

/-- For every subset $K \subseteq X$, $K \subseteq \mathrm{cl}(K) \subseteq \mathrm{cl}^C(K)$. -/
theorem subset_closure_subset_cClosure {X : Type*} [TopologicalSpace X] {K : Set X} :
    K ⊆ closure K ∧ closure K ⊆ cClosure K :=
  ⟨subset_closure, TopologicalSpace.closure_subset_cClosure⟩

/-- In `ExcludedIrrationalReal`, every proper subset `S ≠ Set.univ` has empty $C$-interior. -/
theorem cInterior_excludedIrrational_eq_empty {S : Set ExcludedIrrationalReal}
    (hS : S ≠ Set.univ) : cInterior S = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
  obtain ⟨U, hU, hxU, hUS⟩ := mem_cInterior_iff_exists_isCOpen.mp hx
  rcases eq_empty_or_univ_of_isCOpen_excludedIrrational hU with rfl | rfl
  · exact hxU
  · exact hS (Set.eq_univ_of_univ_subset hUS)

/-- In `ExcludedIrrationalReal`, every nonempty subset has $C$-closure equal to `Set.univ`. -/
theorem cClosure_excludedIrrational_eq_univ {S : Set ExcludedIrrationalReal} (hS : S.Nonempty) :
    cClosure S = Set.univ := by
  have hne : Sᶜ ≠ Set.univ := fun h ↦ hS.ne_empty
    (eq_empty_iff_forall_notMem.mpr fun x hx ↦ (Set.ext_iff.mp h x).mpr (mem_univ x) hx)
  rw [TopologicalSpace.cClosure_eq_compl_cInterior_compl,
    cInterior_excludedIrrational_eq_empty hne, compl_empty]

/-- In `ExcludedIrrationalReal`, the interior of `ratExcluded` is `ratExcluded`. -/
theorem interior_rat_excludedIrrational : interior ratExcluded = ratExcluded :=
  isOpen_rat_excludedIrrational.interior_eq

/-- In `ExcludedIrrationalReal`, the $C$-interior of `ratExcluded` is empty. -/
theorem cInterior_rat_excludedIrrational : cInterior ratExcluded = ∅ := by
  refine cInterior_excludedIrrational_eq_empty fun huniv ↦ ?_
  have hsqrt2 :
      WithTopology.toTopology excludedIrrationalTopology (Real.sqrt 2) ∈
        (Set.univ : Set ExcludedIrrationalReal) := trivial
  rw [← huniv, mem_ratExcluded_iff, WithTopology.ofTopology_toTopology] at hsqrt2
  exact hsqrt2 irrational_sqrt_two

/-- In `ExcludedIrrationalReal`, `ratExcluded` is not $F$-open. -/
theorem not_isFOpen_rat_excludedIrrational : ¬ IsFOpen ratExcluded :=
  fun h ↦ not_isCOpen_rat_excludedIrrational h.isCOpen

/-- In `ExcludedIrrationalReal`, `cInterior ratExcluded` is a proper subset of `ratExcluded`. -/
theorem cInterior_rat_excludedIrrational_ssubset : cInterior ratExcluded ⊂ ratExcluded := by
  rw [cInterior_rat_excludedIrrational, ssubset_iff_subset_ne]
  refine ⟨empty_subset _, fun heq ↦ ?_⟩
  have h0 : WithTopology.toTopology excludedIrrationalTopology 0 ∈ ratExcluded := by
    simp [not_irrational_zero]
  rw [← heq] at h0
  exact h0

/-- In `ExcludedIrrationalReal`, `interior ratExcluded` is not contained in
`cInterior ratExcluded`. -/
theorem not_interior_subset_cInterior_rat_excludedIrrational :
    ¬ interior ratExcluded ⊆ cInterior ratExcluded := by
  rw [interior_rat_excludedIrrational, cInterior_rat_excludedIrrational]
  intro hsub
  have h0 : WithTopology.toTopology excludedIrrationalTopology 0 ∈ ratExcluded := by
    simp [not_irrational_zero]
  exact hsub h0

/-- In `ExcludedIrrationalReal`, the closure of `irrationalExcluded` is `irrationalExcluded`. -/
theorem closure_irrational_excludedIrrational :
    closure irrationalExcluded = irrationalExcluded :=
  isClosed_irrational_excludedIrrational.closure_eq

/-- In `ExcludedIrrationalReal`, the $C$-closure of `irrationalExcluded` is `Set.univ`. -/
theorem cClosure_irrational_excludedIrrational : cClosure irrationalExcluded = Set.univ := by
  refine cClosure_excludedIrrational_eq_univ ⟨WithTopology.toTopology _ (Real.sqrt 2), ?_⟩
  simp [irrational_sqrt_two]

/-- In `ExcludedIrrationalReal`, `cClosure irrationalExcluded` is not contained in
`closure irrationalExcluded`. -/
theorem not_cClosure_subset_closure_irrational_excludedIrrational :
    ¬ cClosure irrationalExcluded ⊆ closure irrationalExcluded := by
  rw [cClosure_irrational_excludedIrrational, closure_irrational_excludedIrrational]
  intro hsub
  have h0 :
      WithTopology.toTopology excludedIrrationalTopology 0 ∈
        (Set.univ : Set ExcludedIrrationalReal) := trivial
  have hirr := hsub h0
  rw [mem_irrationalExcluded_iff, WithTopology.ofTopology_toTopology] at hirr
  exact not_irrational_zero hirr

end CInteriorAndCClosure

section CDerivedSet

/-! ### The $C$-derived set operator -/

/-- The ordinary derived set $D(K)$ is contained in the $C$-derived set $D^C(K)$. -/
theorem derivedSet_subset_cDerivedSet {X : Type*} [TopologicalSpace X] {K : Set X} :
    derivedSet K ⊆ cDerivedSet K :=
  TopologicalSpace.derivedSet_subset_cDerivedSet

/-- Monotonicity of $D^C$ with respect to set inclusion. -/
theorem cDerivedSet_mono {X : Type*} [TopologicalSpace X] {K H : Set X} (h : K ⊆ H) :
    cDerivedSet K ⊆ cDerivedSet H :=
  TopologicalSpace.cDerivedSet_mono h

/-- Binary union additivity of $D^C$: $D^C(K \cup H) = D^C(K) \cup D^C(H)$. -/
theorem cDerivedSet_union {X : Type*} [TopologicalSpace X] {K H : Set X} :
    cDerivedSet (K ∪ H) = cDerivedSet K ∪ cDerivedSet H :=
  TopologicalSpace.cDerivedSet_union

/-- Binary intersection sub-inclusion: $D^C(K \cap H) \subseteq D^C(K) \cap D^C(H)$. -/
theorem cDerivedSet_inter_subset {X : Type*} [TopologicalSpace X] {K H : Set X} :
    cDerivedSet (K ∩ H) ⊆ cDerivedSet K ∩ cDerivedSet H :=
  TopologicalSpace.cDerivedSet_inter_subset

/-- The complement of the particular point $1/2$ inside `ParticularPointReal (1 / 2)`. -/
noncomputable def complHalfPoint : Set (ParticularPointReal (1 / 2)) :=
  ({WithTopology.toTopology (particularPointRealTopology (1 / 2)) (1 / 2)} :
    Set (ParticularPointReal (1 / 2)))ᶜ

/-- Explicit equational unfolding of `complHalfPoint`. -/
lemma complHalfPoint_def :
    complHalfPoint =
      ({WithTopology.toTopology (particularPointRealTopology (1 / 2)) (1 / 2)} :
        Set (ParticularPointReal (1 / 2)))ᶜ :=
  rfl

/-- Membership characterization of `complHalfPoint`. -/
@[simp, grind =]
lemma mem_complHalfPoint_iff {x : ParticularPointReal (1 / 2)} :
    x ∈ complHalfPoint ↔
      x ≠ WithTopology.toTopology (particularPointRealTopology (1 / 2)) (1 / 2) :=
  Iff.rfl

/-- In `ParticularPointReal (1 / 2)`, the ordinary derived set of `complHalfPoint` is empty. -/
theorem derivedSet_compl_half_particularPoint : derivedSet complHalfPoint = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
  let p : ParticularPointReal (1 / 2) :=
    WithTopology.toTopology (particularPointRealTopology (1 / 2)) (1 / 2)
  have hUopen : IsOpen ({p, x} : Set (ParticularPointReal (1 / 2))) :=
    isOpen_particularPoint_iff.mpr (Or.inr (mem_insert p {x}))
  have hxU : x ∈ ({p, x} : Set (ParticularPointReal (1 / 2))) := mem_insert_of_mem p rfl
  obtain ⟨y, ⟨hyU, hyc⟩, hyx⟩ :=
    accPt_iff_nhds.mp (mem_derivedSet.mp hx) {p, x} (hUopen.mem_nhds hxU)
  rcases hyU with rfl | rfl
  · exact (mem_complHalfPoint_iff.mp hyc) rfl
  · exact hyx rfl

/-- In `ParticularPointReal (1 / 2)`, the $C$-derived set of `complHalfPoint` is `Set.univ`. -/
theorem cDerivedSet_compl_half_particularPoint : cDerivedSet complHalfPoint = Set.univ := by
  refine eq_univ_iff_forall.mpr fun x V hV hxV ↦ ?_
  let p : ParticularPointReal (1 / 2) :=
    WithTopology.toTopology (particularPointRealTopology (1 / 2)) (1 / 2)
  rcases isCOpen_particularPoint_iff.mp hV with rfl | ⟨_, hVcnt⟩
  · exact False.elim hxV
  · have hcov_cnt : (Vᶜ ∪ {p, x}).Countable :=
      hVcnt.union ((Set.finite_singleton x).insert p).countable
    have hne : Vᶜ ∪ {p, x} ≠ Set.univ := by
      intro huniv
      have hinj := WithTopology.toTopology_injective (particularPointRealTopology (1 / 2))
      have huniv_real : (Set.univ : Set ℝ).Countable := by
        simpa only [huniv, Set.preimage_univ] using hcov_cnt.preimage hinj
      exact not_countable_univ huniv_real
    obtain ⟨y, hy⟩ := (Set.ne_univ_iff_exists_notMem _).mp hne
    simp only [mem_union, mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or, not_not] at hy
    exact ⟨y, ⟨hy.1, mem_complHalfPoint_iff.mpr hy.2.1⟩, hy.2.2⟩

/-- In `ParticularPointReal (1 / 2)`, $D^C$ is not contained in $D$ on `complHalfPoint`. -/
theorem not_cDerivedSet_subset_derivedSet_particularPoint :
    ¬ cDerivedSet complHalfPoint ⊆ derivedSet complHalfPoint := by
  rw [cDerivedSet_compl_half_particularPoint, derivedSet_compl_half_particularPoint]
  intro hsub
  have h0 :
      WithTopology.toTopology (particularPointRealTopology (1 / 2)) 0 ∈
        (Set.univ : Set (ParticularPointReal (1 / 2))) := trivial
  exact hsub h0

/-- In Euclidean $\mathbb{R}$, if $a < b$, then $D^C((a, b)) = [a, b]$. -/
theorem cDerivedSet_Ioo_real {a b : ℝ} (hab : a < b) :
    cDerivedSet (Set.Ioo a b) = Set.Icc a b := by
  refine Subset.antisymm ?_ ?_
  · intro x hx
    have hcl : x ∈ cClosure (Set.Ioo a b) := by
      rw [TopologicalSpace.cClosure_eq_self_union_cDerivedSet]
      exact Or.inr hx
    have hsub : cClosure (Set.Ioo a b) ⊆ Set.Icc a b :=
      (TopologicalSpace.cClosure_mono Set.Ioo_subset_Icc_self).trans
        (isCClosed_Icc_real a b).cClosure_eq.subset
    exact hsub hcl
  · intro x hx
    refine derivedSet_subset_cDerivedSet (mem_derivedSet.mpr (accPt_iff_nhds.mpr fun U hU ↦ ?_))
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    rw [Real.ball_eq_Ioo] at hball
    rcases eq_or_lt_of_le hx.2 with rfl | hxb
    · let δ := min (ε / 2) ((x - a) / 2)
      have hδ : 0 < δ := lt_min (half_pos hε) (half_pos (sub_pos.mpr hab))
      refine ⟨x - δ, ⟨hball ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
      · linarith [min_le_left (ε / 2) ((x - a) / 2)]
      · linarith
      · linarith [min_le_right (ε / 2) ((x - a) / 2)]
      · linarith
      · linarith
    · let δ := min (ε / 2) ((b - x) / 2)
      have hδ : 0 < δ := lt_min (half_pos hε) (half_pos (sub_pos.mpr hxb))
      refine ⟨x + δ, ⟨hball ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
      · linarith
      · linarith [min_le_left (ε / 2) ((b - x) / 2)]
      · linarith [hx.1]
      · linarith [min_le_right (ε / 2) ((b - x) / 2)]
      · linarith

/-- In Euclidean $\mathbb{R}$, $D^C((1, 2) \cap (2, 3)) = \emptyset$. -/
theorem cDerivedSet_Ioo_1_2_inter_2_3 :
    cDerivedSet (Set.Ioo (1 : ℝ) 2 ∩ Set.Ioo 2 3) = ∅ := by
  have heq : Set.Ioo (1 : ℝ) 2 ∩ Set.Ioo 2 3 = ∅ := by
    ext x
    simp only [mem_inter_iff, mem_Ioo, mem_empty_iff_false, iff_false, not_and]
    intro h1 h2
    linarith
  rw [heq, TopologicalSpace.cDerivedSet_empty]

/-- In Euclidean $\mathbb{R}$, $D^C((1, 2)) \cap D^C((2, 3)) = \{2\}$. -/
theorem cDerivedSet_Ioo_1_2_inter_cDerivedSet_Ioo_2_3 :
    cDerivedSet (Set.Ioo (1 : ℝ) 2) ∩ cDerivedSet (Set.Ioo 2 3) = {2} := by
  rw [cDerivedSet_Ioo_real (by norm_num), cDerivedSet_Ioo_real (by norm_num), Set.Icc_inter_Icc,
    max_eq_right (by norm_num), min_eq_left (by norm_num), Set.Icc_self]

/-- In Euclidean $\mathbb{R}$, $D^C((1, 2)) \cap D^C((2, 3)) \nsubseteq D^C((1, 2) \cap (2, 3))$.
-/
theorem not_inter_cDerivedSet_subset_cDerivedSet_inter_real :
    ¬ cDerivedSet (Set.Ioo (1 : ℝ) 2) ∩ cDerivedSet (Set.Ioo 2 3) ⊆
      cDerivedSet (Set.Ioo (1 : ℝ) 2 ∩ Set.Ioo 2 3) := by
  rw [cDerivedSet_Ioo_1_2_inter_cDerivedSet_Ioo_2_3, cDerivedSet_Ioo_1_2_inter_2_3]
  intro hsub
  exact hsub rfl

/-- On Euclidean $\mathbb{R}$, $(0, 1) \cup (2, 3)$ is $C$-open. -/
theorem isCOpen_Ioo_0_1_union_2_3_real : IsCOpen (Set.Ioo (0 : ℝ) 1 ∪ Set.Ioo 2 3) :=
  (isCOpen_Ioo_real 0 1).union (isCOpen_Ioo_real 2 3)

/-- The $C$-open subset $(0, 1) \cup (2, 3)$ of Euclidean $\mathbb{R}$ is neither an open
interval nor of the form $F^c$ for a countable closed subset $F \subseteq \mathbb{R}$. -/
theorem not_interval_or_compl_countable_Ioo_0_1_union_2_3_real :
    (∀ a b : ℝ, Set.Ioo (0 : ℝ) 1 ∪ Set.Ioo 2 3 ≠ Set.Ioo a b) ∧
      (∀ a : ℝ, Set.Ioo (0 : ℝ) 1 ∪ Set.Ioo 2 3 ≠ Set.Ioi a) ∧
      (∀ b : ℝ, Set.Ioo (0 : ℝ) 1 ∪ Set.Ioo 2 3 ≠ Set.Iio b) ∧
      (Set.Ioo (0 : ℝ) 1 ∪ Set.Ioo 2 3 ≠ Set.univ) ∧
      (∀ F : Set ℝ, IsClosed F → F.Countable → Set.Ioo (0 : ℝ) 1 ∪ Set.Ioo 2 3 ≠ Fᶜ) := by
  have hmem1 : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∪ Set.Ioo 2 3 := Or.inl ⟨by norm_num, by norm_num⟩
  have hmem2 : (5 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∪ Set.Ioo 2 3 := Or.inr ⟨by norm_num, by norm_num⟩
  have hnot : (3 / 2 : ℝ) ∉ Set.Ioo (0 : ℝ) 1 ∪ Set.Ioo 2 3 := by
    rintro (⟨_, h⟩ | ⟨h, _⟩) <;> linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a b heq
    have h1 := heq ▸ hmem1
    have h2 := heq ▸ hmem2
    exact hnot (heq ▸ ⟨by linarith [h1.1], by linarith [h2.2]⟩)
  · intro a heq
    have h1 := heq ▸ hmem1
    exact hnot (heq ▸ show a < (3 / 2 : ℝ) by linarith [mem_Ioi.mp h1])
  · intro b heq
    have h2 := heq ▸ hmem2
    exact hnot (heq ▸ show (3 / 2 : ℝ) < b by linarith [mem_Iio.mp h2])
  · intro heq
    exact hnot (heq ▸ trivial)
  · intro F _ hFcnt heq
    have hsub : Set.Icc (1 : ℝ) 2 ⊆ F := by
      intro x hx
      by_contra hxF
      have hmem : x ∈ Set.Ioo (0 : ℝ) 1 ∪ Set.Ioo 2 3 := heq ▸ hxF
      rcases hmem with ⟨_, hlt⟩ | ⟨hgt, _⟩ <;> linarith [hx.1, hx.2]
    have hcnt : (Set.Icc (1 : ℝ) 2).Countable := hFcnt.mono hsub
    rw [Cardinal.Real.Icc_countable_iff] at hcnt
    norm_num at hcnt

end CDerivedSet

section CInteriorCClosureProperties

/-! ### Algebraic properties and complement duality of $\mathrm{int}^C$ and $\mathrm{cl}^C$ -/

/-- The $C$-interior of the whole space is the whole space. -/
theorem cInterior_univ {X : Type*} [TopologicalSpace X] :
    cInterior (Set.univ : Set X) = Set.univ :=
  TopologicalSpace.cInterior_univ

/-- For every subset $K \subseteq X$, $\mathrm{int}^C(K) \subseteq K$. -/
theorem cInterior_subset {X : Type*} [TopologicalSpace X] {K : Set X} : cInterior K ⊆ K :=
  TopologicalSpace.cInterior_subset

/-- Monotonicity of $\mathrm{int}^C$ with respect to set inclusion. -/
theorem cInterior_mono {X : Type*} [TopologicalSpace X] {K H : Set X} (h : K ⊆ H) :
    cInterior K ⊆ cInterior H :=
  TopologicalSpace.cInterior_mono h

/-- Idempotence of $\mathrm{int}^C$: $\mathrm{int}^C(\mathrm{int}^C(K)) = \mathrm{int}^C(K)$. -/
theorem cInterior_idem {X : Type*} [TopologicalSpace X] {K : Set X} :
    cInterior (cInterior K) = cInterior K :=
  TopologicalSpace.cInterior_idem

/-- Binary intersection preservation of $\mathrm{int}^C$. -/
theorem cInterior_inter {X : Type*} [TopologicalSpace X] {K H : Set X} :
    cInterior (K ∩ H) = cInterior K ∩ cInterior H :=
  TopologicalSpace.cInterior_inter

/-- Union super-inclusion of $\mathrm{int}^C$:
$\mathrm{int}^C(K) \cup \mathrm{int}^C(H) \subseteq \mathrm{int}^C(K \cup H)$. -/
theorem cInterior_union_subset {X : Type*} [TopologicalSpace X] {K H : Set X} :
    cInterior K ∪ cInterior H ⊆ cInterior (K ∪ H) :=
  TopologicalSpace.cInterior_union_subset

/-- On Euclidean $\mathbb{R}$, $\mathrm{int}^C(\mathbb{Q} \cup \mathbb{I}) = \mathbb{R}$. -/
theorem cInterior_rat_union_irrational_real :
    cInterior (irrationalRealᶜ ∪ irrationalReal) = Set.univ := by
  rw [compl_union_self, cInterior_univ]

/-- On Euclidean $\mathbb{R}$, $\mathrm{int}^C(\mathbb{Q}) = \emptyset$. -/
theorem cInterior_rat_real : cInterior irrationalRealᶜ = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
  have hint : x ∈ interior irrationalRealᶜ :=
    TopologicalSpace.cInterior_subset_interior hx
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
  obtain ⟨y, hyirr, hy1, hy2⟩ := exists_irrational_btwn (sub_lt_self x hε)
  have hyball : y ∈ Metric.ball x ε := by
    rw [Real.ball_eq_Ioo]
    exact ⟨hy1, hy2.trans (lt_add_of_pos_right x hε)⟩
  exact hball hyball hyirr

/-- On Euclidean $\mathbb{R}$, $\mathrm{int}^C(\mathbb{Q}) \subsetneq \mathbb{Q}$. -/
theorem cInterior_rat_real_ssubset : cInterior irrationalRealᶜ ⊂ irrationalRealᶜ := by
  rw [cInterior_rat_real, ssubset_iff_subset_ne]
  refine ⟨empty_subset _, fun heq ↦ ?_⟩
  have h0 : (0 : ℝ) ∈ irrationalRealᶜ := by simp [not_irrational_zero]
  rw [← heq] at h0
  exact h0

/-- On Euclidean $\mathbb{R}$, $\mathrm{int}^C(\mathbb{I}) = \emptyset$. -/
theorem cInterior_irrational_real : cInterior irrationalReal = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
  have hint : x ∈ interior irrationalReal :=
    TopologicalSpace.cInterior_subset_interior hx
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (sub_lt_self x hε)
  have hqball : (q : ℝ) ∈ Metric.ball x ε := by
    rw [Real.ball_eq_Ioo]
    exact ⟨hq1, hq2.trans (lt_add_of_pos_right x hε)⟩
  exact q.not_irrational (hball hqball)

/-- On Euclidean $\mathbb{R}$, $\mathrm{int}^C(\mathbb{I}) \subsetneq \mathbb{I}$. -/
theorem cInterior_irrational_real_ssubset : cInterior irrationalReal ⊂ irrationalReal := by
  rw [cInterior_irrational_real, ssubset_iff_subset_ne]
  refine ⟨empty_subset _, fun heq ↦ ?_⟩
  have hsqrt2 : Real.sqrt 2 ∈ irrationalReal :=
    mem_irrationalReal_iff.mpr irrational_sqrt_two
  rw [← heq] at hsqrt2
  exact hsqrt2

/-- On Euclidean $\mathbb{R}$,
$\mathrm{int}^C(\mathbb{Q} \cup \mathbb{I}) \nsubseteq
\mathrm{int}^C(\mathbb{Q}) \cup \mathrm{int}^C(\mathbb{I})$. -/
theorem not_cInterior_rat_union_irrational_subset_real :
    ¬ cInterior (irrationalRealᶜ ∪ irrationalReal) ⊆
      cInterior irrationalRealᶜ ∪ cInterior irrationalReal := by
  rw [cInterior_rat_union_irrational_real, cInterior_rat_real, cInterior_irrational_real,
    union_empty]
  intro hsub
  exact hsub (mem_univ (0 : ℝ))

/-- The $C$-closure of the empty set is empty. -/
theorem cClosure_empty {X : Type*} [TopologicalSpace X] : cClosure (∅ : Set X) = ∅ :=
  TopologicalSpace.cClosure_empty

/-- Every subset $K \subseteq X$ is contained in $\mathrm{cl}^C(K)$. -/
theorem subset_cClosure {X : Type*} [TopologicalSpace X] {K : Set X} : K ⊆ cClosure K :=
  TopologicalSpace.subset_cClosure

/-- Monotonicity of $\mathrm{cl}^C$ with respect to set inclusion. -/
theorem cClosure_mono {X : Type*} [TopologicalSpace X] {K H : Set X} (h : K ⊆ H) :
    cClosure K ⊆ cClosure H :=
  TopologicalSpace.cClosure_mono h

/-- Binary union additivity of $\mathrm{cl}^C$:
$\mathrm{cl}^C(K \cup H) = \mathrm{cl}^C(K) \cup \mathrm{cl}^C(H)$. -/
theorem cClosure_union {X : Type*} [TopologicalSpace X] {K H : Set X} :
    cClosure (K ∪ H) = cClosure K ∪ cClosure H :=
  TopologicalSpace.cClosure_union

/-- Idempotence of $\mathrm{cl}^C$: $\mathrm{cl}^C(\mathrm{cl}^C(K)) = \mathrm{cl}^C(K)$. -/
theorem cClosure_idem {X : Type*} [TopologicalSpace X] {K : Set X} :
    cClosure (cClosure K) = cClosure K :=
  TopologicalSpace.cClosure_idem

/-- Complement duality: $\mathrm{int}^C(K) = X \setminus \mathrm{cl}^C(K^c)$. -/
theorem cInterior_eq_sdiff_cClosure_compl {X : Type*} [TopologicalSpace X] {K : Set X} :
    cInterior K = Set.univ \ cClosure Kᶜ := by
  rw [← Set.compl_eq_univ_sdiff, TopologicalSpace.cInterior_eq_compl_cClosure_compl]

/-- Complement duality: $\mathrm{cl}^C(K) = X \setminus \mathrm{int}^C(K^c)$. -/
theorem cClosure_eq_sdiff_cInterior_compl {X : Type*} [TopologicalSpace X] {K : Set X} :
    cClosure K = Set.univ \ cInterior Kᶜ := by
  rw [← Set.compl_eq_univ_sdiff, TopologicalSpace.cClosure_eq_compl_cInterior_compl]

end CInteriorCClosureProperties

section CBorder

/-! ### The $C$-border operator, counterexamples, and Example 23 -/

/-- The ordinary border $K \setminus \mathrm{int}(K)$ is contained in $\mathrm{Bd}^C(K)$. -/
theorem border_subset_cBorder {X : Type*} [TopologicalSpace X] {K : Set X} :
    K \ interior K ⊆ cBorder K :=
  TopologicalSpace.border_subset_cBorder

/-- Decomposition $K = \mathrm{int}^C(K) \cup \mathrm{Bd}^C(K)$. -/
theorem cInterior_union_cBorder {X : Type*} [TopologicalSpace X] {K : Set X} :
    cInterior K ∪ cBorder K = K :=
  TopologicalSpace.cInterior_union_cBorder

/-- Disjointness of $\mathrm{int}^C(K)$ and $\mathrm{Bd}^C(K)$. -/
theorem cInterior_inter_cBorder_eq_empty {X : Type*} [TopologicalSpace X] {K : Set X} :
    cInterior K ∩ cBorder K = ∅ :=
  TopologicalSpace.disjoint_cInterior_cBorder.inter_eq

/-- Every $C$-open set has empty $C$-border. -/
theorem cBorder_eq_empty_of_isCOpen {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCOpen K) : cBorder K = ∅ :=
  hK.cBorder_eq_empty

/-- Sharp characterization of empty $C$-border: $\mathrm{Bd}^C(K) = \emptyset$ if and only if
$\mathrm{int}^C(K) = K$. -/
theorem cBorder_eq_empty_iff_cInterior_eq {X : Type*} [TopologicalSpace X] {K : Set X} :
    cBorder K = ∅ ↔ cInterior K = K :=
  TopologicalSpace.cBorder_eq_empty_iff

/-- The $C$-interior of any $C$-border is empty. -/
theorem cInterior_cBorder_eq_empty {X : Type*} [TopologicalSpace X] {K : Set X} :
    cInterior (cBorder K) = ∅ :=
  TopologicalSpace.cInterior_cBorder

/-- Idempotence of the $C$-border: $\mathrm{Bd}^C(\mathrm{Bd}^C(K)) = \mathrm{Bd}^C(K)$. -/
theorem cBorder_cBorder_eq {X : Type*} [TopologicalSpace X] {K : Set X} :
    cBorder (cBorder K) = cBorder K :=
  TopologicalSpace.cBorder_cBorder

/-- Intersection identity for $C$-border: $\mathrm{Bd}^C(K) = K \cap \mathrm{cl}^C(K^c)$. -/
theorem cBorder_eq_inter_cClosure_compl {X : Type*} [TopologicalSpace X] {K : Set X} :
    cBorder K = K ∩ cClosure Kᶜ :=
  TopologicalSpace.cBorder_eq_inter_cClosure_compl

/-- On `WithTopology (ℕ ⊕ ℝ) fortissimoSumTopology`, the $C$-border of the countable clopen-point
union `Set.range (fun n : ℕ ↦ WithTopology.toTopology fortissimoSumTopology (Sum.inl n))` is
empty. -/
theorem cBorder_range_inl_fortissimoSum_eq_empty :
    cBorder (Set.range (fun n : ℕ ↦
      WithTopology.toTopology fortissimoSumTopology (Sum.inl n))) = ∅ :=
  TopologicalSpace.cBorder_range_inl_withTopology_fortissimoSum

/-- On `WithTopology (ℕ ⊕ ℝ) fortissimoSumTopology`, the set `Set.range (fun n : ℕ ↦
WithTopology.toTopology fortissimoSumTopology (Sum.inl n))` is not $C$-open, refuting the converse
$\mathrm{Bd}^C(K) = \emptyset \implies K \in CO(X)$. -/
theorem not_isCOpen_range_inl_fortissimoSum_counterexample :
    ¬ IsCOpen (Set.range (fun n : ℕ ↦
      WithTopology.toTopology fortissimoSumTopology (Sum.inl n))) :=
  TopologicalSpace.not_isCOpen_range_inl_withTopology_fortissimoSum

/-- On `WithTopology (ℕ ⊕ ℝ) fortissimoSumTopology`, the $C$-interior of `Set.range (fun n : ℕ ↦
WithTopology.toTopology fortissimoSumTopology (Sum.inl n))` is not $C$-open. -/
theorem not_isCOpen_cInterior_range_inl_fortissimoSum :
    ¬ IsCOpen (cInterior (Set.range (fun n : ℕ ↦
      WithTopology.toTopology fortissimoSumTopology (Sum.inl n)))) := by
  have heq :
      cInterior (Set.range (fun n : ℕ ↦
        WithTopology.toTopology fortissimoSumTopology (Sum.inl n))) =
        Set.range (fun n : ℕ ↦
          WithTopology.toTopology fortissimoSumTopology (Sum.inl n)) :=
    cBorder_eq_empty_iff_cInterior_eq.mp cBorder_range_inl_fortissimoSum_eq_empty
  rw [heq]
  exact not_isCOpen_range_inl_fortissimoSum_counterexample

private lemma cInterior_eq_self_of_isOpen_real {U : Set ℝ} (hU : IsOpen U) : cInterior U = U := by
  refine Subset.antisymm cInterior_subset fun x hx ↦ ?_
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
  rw [Real.ball_eq_Ioo] at hball
  exact mem_cInterior_iff_exists_isCOpen.mpr
    ⟨Set.Ioo (x - ε) (x + ε), isCOpen_Ioo_real _ _,
      ⟨sub_lt_self x hε, lt_add_of_pos_right x hε⟩, hball⟩

private lemma length_le_of_Ioo_subset_preCantorSet
    (n : ℕ) {a b : ℝ} (h : Set.Ioo a b ⊆ preCantorSet n) : b - a ≤ (1 / 3 : ℝ) ^ n := by
  induction n generalizing a b with
  | zero =>
    by_contra hlt
    push Not at hlt
    rw [pow_zero] at hlt
    let δ : ℝ := (b - a - 1) / 4
    have hδ_def : δ = (b - a - 1) / 4 := rfl
    have hδ : 0 < δ := by linarith
    have ha : a + δ ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
    have hb : b - δ ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
    have ha01 : a + δ ∈ Set.Icc (0 : ℝ) 1 := by simpa only [preCantorSet_zero] using h ha
    have hb01 : b - δ ∈ Set.Icc (0 : ℝ) 1 := by simpa only [preCantorSet_zero] using h hb
    linarith [ha01.1, hb01.2, hδ_def]
  | succ n ih =>
    by_cases hab : a < b
    · have hhalf : (1 / 2 : ℝ) ∉ preCantorSet (n + 1) := by
        rintro (⟨y, hy, hyeq⟩ | ⟨y, hy, hyeq⟩)
        · have hy01 := preCantorSet_subset_unitInterval hy
          linarith [hy01.2]
        · have hy01 := preCantorSet_subset_unitInterval hy
          linarith [hy01.1]
      have hnotmem : (1 / 2 : ℝ) ∉ Set.Ioo a b := fun hmem ↦ hhalf (h hmem)
      simp only [mem_Ioo, not_and, not_lt] at hnotmem
      rcases le_or_gt (1 / 2 : ℝ) a with ha | ha
      · have hsub : Set.Ioo (3 * a - 2) (3 * b - 2) ⊆ preCantorSet n := by
          intro y hy
          have hy3 : (2 + y) / 3 ∈ Set.Ioo a b := ⟨by linarith [hy.1], by linarith [hy.2]⟩
          rcases h hy3 with ⟨z, hz, hz_eq⟩ | ⟨z, hz, hz_eq⟩
          · have hz01 := preCantorSet_subset_unitInterval hz
            linarith [hz01.2, hy3.1]
          · have heq : y = z := by linarith
            exact heq ▸ hz
        have hIH := ih hsub
        rw [pow_succ]
        linarith
      · have hb : b ≤ 1 / 2 := hnotmem ha
        have hsub : Set.Ioo (3 * a) (3 * b) ⊆ preCantorSet n := by
          intro y hy
          have hy3 : y / 3 ∈ Set.Ioo a b := ⟨by linarith [hy.1], by linarith [hy.2]⟩
          rcases h hy3 with ⟨z, hz, hz_eq⟩ | ⟨z, hz, hz_eq⟩
          · have heq : y = z := by linarith
            exact heq ▸ hz
          · have hz01 := preCantorSet_subset_unitInterval hz
            linarith [hz01.1, hy3.2]
        have hIH := ih hsub
        rw [pow_succ]
        linarith
    · have hle : b - a ≤ 0 := sub_nonpos.mpr (not_lt.mp hab)
      exact hle.trans (by positivity)

private lemma interior_cantorSet_eq_empty : interior cantorSet = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  rw [Real.ball_eq_Ioo] at hball
  obtain ⟨n, hn⟩ :=
    exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < 2 * ε) (by norm_num : (1 / 3 : ℝ) < 1)
  have hsub : Set.Ioo (x - ε) (x + ε) ⊆ preCantorSet n := fun y hy ↦
    Set.mem_iInter.mp (interior_subset (hball hy)) n
  have hlen := length_le_of_Ioo_subset_preCantorSet n hsub
  linarith

private lemma not_countable_cantorSet : ¬ cantorSet.Countable := by
  intro hcnt
  have : Countable cantorSet := hcnt.to_subtype
  have : Countable (ℕ → Bool) := Countable.of_equiv cantorSet cantorSetEquivNatToBool
  obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := hg fun k ↦ !(g k k)
  have hcontra := congrFun hn n
  cases hval : g n n <;> simp [hval] at hcontra

/-- On Euclidean $\mathbb{R}$, the open complement `cantorSetᶜ` of the ternary Cantor set has
empty $C$-border. -/
theorem cBorder_compl_cantorSet_eq_empty : cBorder cantorSetᶜ = ∅ := by
  rw [cBorder_eq_empty_iff_cInterior_eq]
  exact cInterior_eq_self_of_isOpen_real isClosed_cantorSet.isOpen_compl

/-- On Euclidean $\mathbb{R}$, `cantorSetᶜ` is not $C$-open, giving a Euclidean counterexample to
the converse $\mathrm{Bd}^C(K) = \emptyset \implies K \in CO(X)$. -/
theorem not_isCOpen_compl_cantorSet : ¬ IsCOpen cantorSetᶜ := by
  intro h
  have hcl : closure cantorSetᶜ = Set.univ := by
    rw [closure_compl, interior_cantorSet_eq_empty, compl_empty]
  have hsdiff : closure cantorSetᶜ \ cantorSetᶜ = cantorSet := by
    rw [hcl, sdiff_compl, univ_inter]
  exact not_countable_cantorSet (hsdiff ▸ (TopologicalSpace.isCOpen_iff.mp h).2)

/-- On Euclidean $\mathbb{R}$, `cInterior cantorSetᶜ` is not $C$-open. -/
theorem not_isCOpen_cInterior_compl_cantorSet : ¬ IsCOpen (cInterior cantorSetᶜ) := by
  have heq : cInterior cantorSetᶜ = cantorSetᶜ :=
    cBorder_eq_empty_iff_cInterior_eq.mp cBorder_compl_cantorSet_eq_empty
  rw [heq]
  exact not_isCOpen_compl_cantorSet

/-- On Euclidean $\mathbb{R}$, `cClosure cantorSet` is not $C$-closed. -/
theorem not_isCClosed_cClosure_cantorSet : ¬ IsCClosed (cClosure cantorSet) := by
  rw [TopologicalSpace.cClosure_eq_compl_cInterior_compl, isCClosed_compl_iff_isCOpen]
  exact not_isCOpen_cInterior_compl_cantorSet

/-- Disproof of the converse (and biconditional) in Theorem 22(iv) of `arXiv:2305.03166`:
there exist a topological space $X$ and a subset $K \subseteq X$ with
$\mathrm{Bd}^C(K) = \emptyset$ that is not $C$-open (witnessed by `cantorSetᶜ` on $\mathbb{R}$). -/
theorem not_isCOpen_iff_cBorder_eq_empty :
    ¬ (∀ (X : Type) [TopologicalSpace X] (K : Set X), IsCOpen K ↔ cBorder K = ∅) := by
  intro h
  exact not_isCOpen_compl_cantorSet ((h ℝ cantorSetᶜ).mpr cBorder_compl_cantorSet_eq_empty)

/-- Direct disproof of the converse implication in Theorem 22(iv) of `arXiv:2305.03166`:
$\mathrm{Bd}^C(K) = \emptyset$ does not imply $K \in CO(X)$ (witnessed by `cantorSetᶜ` on
$\mathbb{R}$). -/
theorem not_isCOpen_of_cBorder_eq_empty :
    ¬ (∀ (X : Type) [TopologicalSpace X] (K : Set X), cBorder K = ∅ → IsCOpen K) := by
  intro h
  exact not_isCOpen_compl_cantorSet (h ℝ cantorSetᶜ cBorder_compl_cantorSet_eq_empty)

/-- Euclidean counterexample witness for Theorem 22(iv): `cantorSetᶜ` in $\mathbb{R}$ has
empty $C$-border yet is not $C$-open. -/
theorem complCantorSet_cBorder_eq_empty_not_isCOpen :
    cBorder (cantorSetᶜ : Set ℝ) = ∅ ∧ ¬ IsCOpen (cantorSetᶜ : Set ℝ) :=
  ⟨cBorder_compl_cantorSet_eq_empty, not_isCOpen_compl_cantorSet⟩

/-- Fortissimo-sum counterexample witness for Theorem 22(iv): on
`WithTopology (ℕ ⊕ ℝ) fortissimoSumTopology`, the range of `Sum.inl` has empty $C$-border yet is
not $C$-open. -/
theorem fortissimoSum_cBorder_eq_empty_not_isCOpen :
    let S : Set (WithTopology (ℕ ⊕ ℝ) fortissimoSumTopology) :=
      Set.range (fun n : ℕ ↦ WithTopology.toTopology fortissimoSumTopology (Sum.inl n))
    cBorder S = ∅ ∧ ¬ IsCOpen S :=
  ⟨cBorder_range_inl_fortissimoSum_eq_empty, not_isCOpen_range_inl_fortissimoSum_counterexample⟩

/-- Non-vacuity witness for Theorem 22: on $\mathbb{R}$, the open interval $(0, 1)$ is
$C$-open and has empty $C$-border. -/
theorem exists_isCOpen_and_cBorder_eq_empty_real :
    ∃ K : Set ℝ, IsCOpen K ∧ cBorder K = ∅ :=
  ⟨Set.Ioo 0 1, isCOpen_Ioo_real 0 1, cBorder_eq_empty_of_isCOpen (isCOpen_Ioo_real 0 1)⟩

/-- In `ExcludedIrrationalReal`, the topological border of `ratExcluded` is empty. -/
theorem border_rat_excludedIrrational : ratExcluded \ interior ratExcluded = ∅ := by
  rw [interior_rat_excludedIrrational, sdiff_self]

/-- In `ExcludedIrrationalReal`, the $C$-border of `ratExcluded` equals `ratExcluded`. -/
theorem cBorder_rat_excludedIrrational : cBorder ratExcluded = ratExcluded := by
  rw [TopologicalSpace.cBorder_def, cInterior_rat_excludedIrrational, sdiff_empty]

/-- In `ExcludedIrrationalReal`, the $C$-border of `ratExcluded` is nonempty. -/
theorem cBorder_rat_excludedIrrational_ne_empty : cBorder ratExcluded ≠ ∅ := by
  rw [cBorder_rat_excludedIrrational]
  intro heq
  have h0 : WithTopology.toTopology excludedIrrationalTopology 0 ∈ ratExcluded := by
    simp [not_irrational_zero]
  rw [heq] at h0
  exact h0

/-- In `ExcludedIrrationalReal`, $\mathrm{Bd}^C(\mathbb{Q}) \nsubseteq \mathrm{Bd}(\mathbb{Q})$.
-/
theorem not_cBorder_subset_border_rat_excludedIrrational :
    ¬ cBorder ratExcluded ⊆ ratExcluded \ interior ratExcluded := by
  rw [cBorder_rat_excludedIrrational, border_rat_excludedIrrational]
  intro hsub
  have h0 : WithTopology.toTopology excludedIrrationalTopology 0 ∈ ratExcluded := by
    simp [not_irrational_zero]
  exact hsub h0

end CBorder

section CFrontierAndCExterior

/-! ### The $C$-frontier and $C$-exterior operators and Examples 26 and 29 -/

/-- The topological frontier $\mathrm{Fr}(K)$ is contained in $\mathrm{Fr}^C(K)$. -/
theorem frontier_subset_cFrontier {X : Type*} [TopologicalSpace X] {K : Set X} :
    frontier K ⊆ cFrontier K :=
  TopologicalSpace.frontier_subset_cFrontier

/-- Decomposition $\mathrm{cl}^C(K) = \mathrm{int}^C(K) \cup \mathrm{Fr}^C(K)$. -/
theorem cInterior_union_cFrontier {X : Type*} [TopologicalSpace X] {K : Set X} :
    cInterior K ∪ cFrontier K = cClosure K :=
  TopologicalSpace.cInterior_union_cFrontier

/-- Disjointness of $\mathrm{int}^C(K)$ and $\mathrm{Fr}^C(K)$. -/
theorem cInterior_inter_cFrontier_eq_empty {X : Type*} [TopologicalSpace X] {K : Set X} :
    cInterior K ∩ cFrontier K = ∅ :=
  TopologicalSpace.disjoint_cInterior_cFrontier.inter_eq

/-- The $C$-border $\mathrm{Bd}^C(K)$ is contained in $\mathrm{Fr}^C(K)$. -/
theorem cBorder_subset_cFrontier {X : Type*} [TopologicalSpace X] {K : Set X} :
    cBorder K ⊆ cFrontier K :=
  TopologicalSpace.cBorder_subset_cFrontier

/-- Symmetric intersection formula:
$\mathrm{Fr}^C(K) = \mathrm{cl}^C(K) \cap \mathrm{cl}^C(K^c)$. -/
theorem cFrontier_eq_cClosure_inter_cClosure_compl {X : Type*} [TopologicalSpace X] {K : Set X} :
    cFrontier K = cClosure K ∩ cClosure Kᶜ :=
  TopologicalSpace.cFrontier_eq_cClosure_inter_cClosure_compl

/-- Complement invariance of $C$-frontier: $\mathrm{Fr}^C(K^c) = \mathrm{Fr}^C(K)$. -/
theorem cFrontier_compl {X : Type*} [TopologicalSpace X] {K : Set X} :
    cFrontier Kᶜ = cFrontier K :=
  TopologicalSpace.cFrontier_compl

/-- Recovery of $C$-interior: $\mathrm{int}^C(K) = K \setminus \mathrm{Fr}^C(K)$. -/
theorem cInterior_eq_sdiff_cFrontier {X : Type*} [TopologicalSpace X] {K : Set X} :
    cInterior K = K \ cFrontier K :=
  TopologicalSpace.cInterior_eq_sdiff_cFrontier

/-- In `ExcludedIrrationalReal`, the topological frontier of `ratExcluded` is `irrationalExcluded`.
-/
theorem frontier_rat_excludedIrrational : frontier ratExcluded = irrationalExcluded := by
  have hdisj :
      Disjoint ratExcluded
        (WithTopology.toTopology excludedIrrationalTopology '' irrationalReal) := by
    rw [ratExcluded_def, WithTopology.image_toTopology, WithTopology.image_toTopology]
    exact Set.disjoint_left.mpr fun _ hx hirr ↦ hx hirr
  have hne : ratExcluded.Nonempty :=
    ⟨WithTopology.toTopology excludedIrrationalTopology 0, by simp [not_irrational_zero]⟩
  rw [isOpen_rat_excludedIrrational.frontier_eq,
    closure_excludedIrrational_of_nonempty_disjoint hne hdisj,
    Set.union_sdiff_cancel_left hdisj.inter_eq.subset, irrationalExcluded_def]

/-- In `ExcludedIrrationalReal`, the $C$-frontier of `ratExcluded` is `Set.univ`. -/
theorem cFrontier_rat_excludedIrrational : cFrontier ratExcluded = Set.univ := by
  have hne : ratExcluded.Nonempty :=
    ⟨WithTopology.toTopology excludedIrrationalTopology 0, by simp [not_irrational_zero]⟩
  rw [TopologicalSpace.cFrontier_def, cClosure_excludedIrrational_eq_univ hne,
    cInterior_rat_excludedIrrational, sdiff_empty]

/-- In `ExcludedIrrationalReal`, $\mathrm{Fr}^C(\mathbb{Q}) \nsubseteq \mathrm{Fr}(\mathbb{Q})$.
-/
theorem not_cFrontier_subset_frontier_rat_excludedIrrational :
    ¬ cFrontier ratExcluded ⊆ frontier ratExcluded := by
  rw [cFrontier_rat_excludedIrrational, frontier_rat_excludedIrrational]
  intro hsub
  have hirr := hsub (mem_univ (WithTopology.toTopology excludedIrrationalTopology 0))
  rw [mem_irrationalExcluded_iff, WithTopology.ofTopology_toTopology] at hirr
  exact not_irrational_zero hirr

private lemma cInterior_Ioc_1_2_real : cInterior (Set.Ioc (1 : ℝ) 2) = Set.Ioo 1 2 := by
  refine Subset.antisymm ?_ (TopologicalSpace.cInterior_maximal Set.Ioo_subset_Ioc_self
    (isCOpen_Ioo_real 1 2))
  simpa only [interior_Ioc] using
    (TopologicalSpace.cInterior_subset_interior (K := Set.Ioc (1 : ℝ) 2))

private lemma cClosure_Ioc_1_2_real : cClosure (Set.Ioc (1 : ℝ) 2) = Set.Icc 1 2 := by
  refine Subset.antisymm ?_ ?_
  · exact (cClosure_mono Set.Ioc_subset_Icc_self).trans (isCClosed_Icc_real 1 2).cClosure_eq.subset
  · simpa only [closure_Ioc (by norm_num : (1 : ℝ) ≠ 2)] using
      (TopologicalSpace.closure_subset_cClosure (K := Set.Ioc (1 : ℝ) 2))

/-- On Euclidean $\mathbb{R}$, $\mathrm{Bd}^C((1, 2]) = \{2\}$. -/
theorem cBorder_Ioc_1_2_real : cBorder (Set.Ioc (1 : ℝ) 2) = {2} := by
  rw [TopologicalSpace.cBorder_def, cInterior_Ioc_1_2_real]
  ext x
  simp only [mem_sdiff, mem_Ioc, mem_Ioo, mem_singleton_iff, not_and, not_lt]
  constructor
  · rintro ⟨⟨h1, h2⟩, hnot⟩
    exact le_antisymm h2 (hnot h1)
  · rintro rfl
    exact ⟨⟨by norm_num, le_rfl⟩, fun _ ↦ le_rfl⟩

/-- On Euclidean $\mathbb{R}$, $\mathrm{Fr}^C((1, 2]) = \{1, 2\}$. -/
theorem cFrontier_Ioc_1_2_real : cFrontier (Set.Ioc (1 : ℝ) 2) = {1, 2} := by
  rw [TopologicalSpace.cFrontier_def, cClosure_Ioc_1_2_real, cInterior_Ioc_1_2_real]
  ext x
  simp only [mem_sdiff, mem_Icc, mem_Ioo, mem_insert_iff, mem_singleton_iff, not_and, not_lt]
  constructor
  · rintro ⟨⟨h1, h2⟩, hnot⟩
    rcases eq_or_lt_of_le h1 with rfl | hlt
    · exact Or.inl rfl
    · exact Or.inr (le_antisymm h2 (hnot hlt))
  · rintro (rfl | rfl)
    · exact ⟨⟨le_rfl, by norm_num⟩, fun h ↦ absurd h (lt_irrefl 1)⟩
    · exact ⟨⟨by norm_num, le_rfl⟩, fun _ ↦ le_rfl⟩

/-- On Euclidean $\mathbb{R}$, $\mathrm{Fr}^C((1, 2]) \nsubseteq \mathrm{Bd}^C((1, 2])$. -/
theorem not_cFrontier_subset_cBorder_Ioc_real :
    ¬ cFrontier (Set.Ioc (1 : ℝ) 2) ⊆ cBorder (Set.Ioc (1 : ℝ) 2) := by
  rw [cFrontier_Ioc_1_2_real, cBorder_Ioc_1_2_real]
  intro hsub
  have hmem : (1 : ℝ) ∈ ({2} : Set ℝ) := hsub (mem_insert _ _)
  norm_num at hmem

/-- The $C$-exterior $\mathrm{Ext}^C(K)$ is contained in the topological exterior
$\mathrm{int}(K^c)$. -/
theorem cExterior_subset_exterior {X : Type*} [TopologicalSpace X] {K : Set X} :
    cExterior K ⊆ interior Kᶜ :=
  TopologicalSpace.cExterior_subset_exterior

/-- The $C$-exterior $\mathrm{Ext}^C(K)$ is always open. -/
theorem isOpen_cExterior {X : Type*} [TopologicalSpace X] {K : Set X} : IsOpen (cExterior K) :=
  TopologicalSpace.isOpen_cExterior

/-- Complement formula for $C$-exterior: $\mathrm{Ext}^C(K) = (\mathrm{cl}^C(K))^c$. -/
theorem cExterior_eq_compl_cClosure {X : Type*} [TopologicalSpace X] {K : Set X} :
    cExterior K = (cClosure K)ᶜ :=
  TopologicalSpace.cExterior_eq_compl_cClosure

/-- Iterated $C$-exterior:
$\mathrm{Ext}^C(\mathrm{Ext}^C(K)) = \mathrm{int}^C(\mathrm{cl}^C(K))$. -/
theorem cExterior_cExterior {X : Type*} [TopologicalSpace X] {K : Set X} :
    cExterior (cExterior K) = cInterior (cClosure K) :=
  TopologicalSpace.cExterior_cExterior

/-- Antimonotonicity of $\mathrm{Ext}^C$: if $K \subseteq H$, then
$\mathrm{Ext}^C(H) \subseteq \mathrm{Ext}^C(K)$. -/
theorem cExterior_antimono {X : Type*} [TopologicalSpace X] {K H : Set X} (h : K ⊆ H) :
    cExterior H ⊆ cExterior K :=
  TopologicalSpace.cExterior_antimono h

/-- Complement-exterior idempotence:
$\mathrm{Ext}^C((\mathrm{Ext}^C(K))^c) = \mathrm{Ext}^C(K)$. -/
theorem cExterior_compl_cExterior {X : Type*} [TopologicalSpace X] {K : Set X} :
    cExterior (cExterior K)ᶜ = cExterior K :=
  TopologicalSpace.cExterior_compl_cExterior

/-- Every $C$-interior satisfies $\mathrm{int}^C(K) \subseteq \mathrm{Ext}^C(\mathrm{Ext}^C(K))$.
-/
theorem cInterior_subset_cExterior_cExterior {X : Type*} [TopologicalSpace X] {K : Set X} :
    cInterior K ⊆ cExterior (cExterior K) :=
  TopologicalSpace.cInterior_subset_cExterior_cExterior

/-- Exact binary union formula for $C$-exterior:
$\mathrm{Ext}^C(K \cup H) = \mathrm{Ext}^C(K) \cap \mathrm{Ext}^C(H)$. -/
theorem cExterior_union_eq_inter {X : Type*} [TopologicalSpace X] {K H : Set X} :
    cExterior (K ∪ H) = cExterior K ∩ cExterior H :=
  TopologicalSpace.cExterior_union

/-- Binary union inclusion for $C$-exterior:
$\mathrm{Ext}^C(K \cup H) \subseteq \mathrm{Ext}^C(K) \cup \mathrm{Ext}^C(H)$. -/
theorem cExterior_union_subset {X : Type*} [TopologicalSpace X] {K H : Set X} :
    cExterior (K ∪ H) ⊆ cExterior K ∪ cExterior H :=
  TopologicalSpace.cExterior_union.subset.trans (inter_subset_left.trans subset_union_left)

/-- Union-to-intersection inclusion for $C$-exterior:
$\mathrm{Ext}^C(K) \cup \mathrm{Ext}^C(H) \subseteq \mathrm{Ext}^C(K \cap H)$. -/
theorem union_cExterior_subset_cExterior_inter {X : Type*} [TopologicalSpace X] {K H : Set X} :
    cExterior K ∪ cExterior H ⊆ cExterior (K ∩ H) :=
  TopologicalSpace.union_cExterior_subset_cExterior_inter

/-- Intersection inclusion for $C$-exterior:
$\mathrm{Ext}^C(K) \cap \mathrm{Ext}^C(H) \subseteq \mathrm{Ext}^C(K \cap H)$. -/
theorem inter_cExterior_subset_cExterior_inter {X : Type*} [TopologicalSpace X] {K H : Set X} :
    cExterior K ∩ cExterior H ⊆ cExterior (K ∩ H) :=
  TopologicalSpace.inter_cExterior_subset_cExterior_inter

/-- Space decomposition: $X = \mathrm{int}^C(K) \cup \mathrm{Ext}^C(K) \cup \mathrm{Fr}^C(K)$. -/
theorem cInterior_union_cExterior_union_cFrontier {X : Type*} [TopologicalSpace X] {K : Set X} :
    cInterior K ∪ cExterior K ∪ cFrontier K = Set.univ :=
  TopologicalSpace.cInterior_union_cExterior_union_cFrontier

/-- In `ExcludedIrrationalReal`, the topological exterior of `irrationalExcluded` is `ratExcluded`.
-/
theorem interior_compl_irrational_excludedIrrational :
    interior irrationalExcludedᶜ = ratExcluded := by
  rw [← ratExcluded_eq_compl_irrationalExcluded, interior_rat_excludedIrrational]

/-- In `ExcludedIrrationalReal`, the $C$-exterior of `irrationalExcluded` is empty. -/
theorem cExterior_irrational_excludedIrrational : cExterior irrationalExcluded = ∅ := by
  rw [TopologicalSpace.cExterior_def, ← ratExcluded_eq_compl_irrationalExcluded,
    cInterior_rat_excludedIrrational]

/-- In `ExcludedIrrationalReal`,
$\mathrm{Ext}(\mathbb{I}) \nsubseteq \mathrm{Ext}^C(\mathbb{I})$. -/
theorem not_exterior_subset_cExterior_irrational_excludedIrrational :
    ¬ interior irrationalExcludedᶜ ⊆ cExterior irrationalExcluded := by
  rw [interior_compl_irrational_excludedIrrational, cExterior_irrational_excludedIrrational]
  intro hsub
  have h0 : WithTopology.toTopology excludedIrrationalTopology 0 ∈ ratExcluded := by
    simp [not_irrational_zero]
  exact hsub h0

/-- On Euclidean $\mathbb{R}$, $\mathrm{Ext}^C((-\infty, 2) \cup (0, \infty)) = \emptyset$. -/
theorem cExterior_Iio_2_union_Ioi_0_real : cExterior (Set.Iio (2 : ℝ) ∪ Set.Ioi 0) = ∅ := by
  have huniv : Set.Iio (2 : ℝ) ∪ Set.Ioi 0 = Set.univ := by
    ext x
    simp only [mem_union, mem_Iio, mem_Ioi, mem_univ, iff_true]
    rcases lt_or_ge x 2 with hlt | hge
    · exact Or.inl hlt
    · exact Or.inr (by linarith)
  rw [TopologicalSpace.cExterior_def, huniv, compl_univ, TopologicalSpace.cInterior_empty]

/-- On Euclidean $\mathbb{R}$, $\mathrm{Ext}^C((-\infty, 2)) = (2, \infty)$. -/
theorem cExterior_Iio_2_real : cExterior (Set.Iio (2 : ℝ)) = Set.Ioi 2 := by
  rw [TopologicalSpace.cExterior_def, Set.compl_Iio]
  refine Subset.antisymm ?_ (TopologicalSpace.cInterior_maximal Set.Ioi_subset_Ici_self
    (isCOpen_Ioi_real 2))
  simpa only [interior_Ici] using
    (TopologicalSpace.cInterior_subset_interior (K := Set.Ici (2 : ℝ)))

/-- On Euclidean $\mathbb{R}$, $\mathrm{Ext}^C((0, \infty)) = (-\infty, 0)$. -/
theorem cExterior_Ioi_0_real : cExterior (Set.Ioi (0 : ℝ)) = Set.Iio 0 := by
  rw [TopologicalSpace.cExterior_def, Set.compl_Ioi]
  refine Subset.antisymm ?_ (TopologicalSpace.cInterior_maximal Set.Iio_subset_Iic_self
    (isCOpen_Iio_real 0))
  simpa only [interior_Iic] using
    (TopologicalSpace.cInterior_subset_interior (K := Set.Iic (0 : ℝ)))

/-- On Euclidean $\mathbb{R}$,
$\mathrm{Ext}^C((-\infty, 2)) \cup \mathrm{Ext}^C((0, \infty)) \nsubseteq
\mathrm{Ext}^C((-\infty, 2) \cup (0, \infty))$. -/
theorem not_union_cExterior_subset_cExterior_union_real :
    ¬ cExterior (Set.Iio (2 : ℝ)) ∪ cExterior (Set.Ioi (0 : ℝ)) ⊆
      cExterior (Set.Iio (2 : ℝ) ∪ Set.Ioi 0) := by
  rw [cExterior_Iio_2_real, cExterior_Ioi_0_real, cExterior_Iio_2_union_Ioi_0_real]
  intro hsub
  exact hsub (Or.inl (show (3 : ℝ) ∈ Set.Ioi 2 by norm_num))

/-- On Euclidean $\mathbb{R}$, $\mathrm{Ext}^C((-\infty, 2] \cap [2, \infty)) = \{2\}^c$. -/
theorem cExterior_Iic_2_inter_Ici_2_real :
    cExterior (Set.Iic (2 : ℝ) ∩ Set.Ici 2) = ({2} : Set ℝ)ᶜ := by
  rw [Set.Iic_inter_Ici, Set.Icc_self, cExterior_eq_compl_cClosure]
  congr 1
  exact (isCClosed_of_countable_of_isClosed (Set.countable_singleton 2)
    isClosed_singleton).cClosure_eq

/-- On Euclidean $\mathbb{R}$, $\mathrm{Ext}^C((-\infty, 2]) = (2, \infty)$. -/
theorem cExterior_Iic_2_real : cExterior (Set.Iic (2 : ℝ)) = Set.Ioi 2 := by
  rw [TopologicalSpace.cExterior_def, Set.compl_Iic]
  exact (isCOpen_Ioi_real 2).cInterior_eq

/-- On Euclidean $\mathbb{R}$, $\mathrm{Ext}^C([2, \infty)) = (-\infty, 2)$. -/
theorem cExterior_Ici_2_real : cExterior (Set.Ici (2 : ℝ)) = Set.Iio 2 := by
  rw [TopologicalSpace.cExterior_def, Set.compl_Ici]
  exact (isCOpen_Iio_real 2).cInterior_eq

/-- On Euclidean $\mathbb{R}$,
$\mathrm{Ext}^C((-\infty, 2] \cap [2, \infty)) \nsubseteq
\mathrm{Ext}^C((-\infty, 2]) \cap \mathrm{Ext}^C([2, \infty))$. -/
theorem not_cExterior_inter_subset_inter_cExterior_real :
    ¬ cExterior (Set.Iic (2 : ℝ) ∩ Set.Ici 2) ⊆
      cExterior (Set.Iic (2 : ℝ)) ∩ cExterior (Set.Ici (2 : ℝ)) := by
  rw [cExterior_Iic_2_inter_Ici_2_real, cExterior_Iic_2_real, cExterior_Ici_2_real]
  intro hsub
  have hmem : (0 : ℝ) ∈ Set.Ioi 2 ∩ Set.Iio 2 := hsub (by norm_num)
  simp only [mem_inter_iff, mem_Ioi, mem_Iio] at hmem
  linarith [hmem.1, hmem.2]

end CFrontierAndCExterior

end Papers.arxiv_2305_03166
