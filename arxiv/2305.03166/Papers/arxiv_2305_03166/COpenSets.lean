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

public import PaperLib.Topology.GeneralizedOpen.COpen
public import PaperLib.Topology.Separation.Semiregular
public import PaperLib.Topology.Sets.RegularClosed
public import Mathlib.Topology.WithTopology
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# C-Open and C-Closed Sets on Topological Spaces

This module formalizes Section 2 (`main.tex` lines 90–150) of M. H. Alqahtani, "$C$-open Sets on
Topological Spaces" (`arXiv:2305.03166`), together with shared concrete subsets and topological
spaces on $\mathbb{R}$ used across the formalization.

## Main declarations

- **Concrete subsets and topologies on $\mathbb{R}$**:
  - `posNatReal` ($\mathbb{N}^+ \subset \mathbb{R}$) with `posNatReal_def`, `mem_posNatReal_iff`,
    `one_mem_posNatReal`, `countable_posNatReal`, `not_countable_compl_posNatReal`.
  - `irrationalReal` ($\mathbb{I} \subset \mathbb{R}$) with `irrationalReal_def`,
    `mem_irrationalReal_iff`, `irrationalReal_compl_eq_range_rat`, `not_countable_irrationalReal`,
    `countable_compl_irrationalReal`.
  - `excludedIrrationalTopology`, `ExcludedIrrationalReal`, `ratExcluded`, `irrationalExcluded`,
    `oneTwoThreeExcluded`, with `isOpen_excludedIrrational_iff`, `isClosed_excludedIrrational_iff`,
    `closure_excludedIrrational_of_nonempty`, `closure_excludedIrrational_of_nonempty_disjoint`,
    `interior_excludedIrrational_of_subset`, `eq_empty_or_univ_of_isCOpen_excludedIrrational`,
    `eq_empty_or_univ_of_isCClosed_excludedIrrational`.
  - `particularPointRealTopology`, `ParticularPointReal`, with `isOpen_particularPoint_iff`,
    `isClosed_particularPoint_iff`, `closure_particularPoint_of_mem`,
    `isCOpen_particularPoint_iff`.
- **Families, frontier characterizations, and complement duality**:
  - `cOpenFamily`, `cClosedFamily`, `cOpenFamily_def`, `cClosedFamily_def`,
    `mem_cOpenFamily_iff`, `mem_cClosedFamily_iff`.
  - `isCOpen_iff_frontier`, `isCClosed_iff_frontier`.
  - `isCClosed_compl_of_isCOpen`, `isCOpen_compl_of_isCClosed`, `isCClosed_compl_iff_isCOpen`.
- **Hierarchy and separation witnesses**:
  - `isCOpen_of_isFOpen`, `isCClosed_of_isFClosed`, `isOpen_of_isCOpen`, `isClosed_of_isCClosed`,
    `isCOpen_of_isClopen`, `isCClosed_of_isClopen`, `isCClosed_of_countable_of_isClosed`.
  - `isCOpen_compl_range_intCast_real`, `not_isFOpen_compl_range_intCast_real`,
    `isCClosed_range_intCast_real`, `not_isFClosed_range_intCast_real`.
  - `isOpen_posNat_particularPoint_one`, `countable_posNat_particularPoint_one`,
    `not_isCOpen_posNat_particularPoint_one`, `isCOpen_Ioo_real`, `isCOpen_Ioi_real`,
    `isCOpen_Iio_real`, `isCClosed_Icc_real`, `isCClosed_Ici_real`, `isCClosed_Iic_real`.
  - `isOpen_rat_excludedIrrational`, `not_isCOpen_rat_excludedIrrational`,
    `isClosed_irrational_excludedIrrational`, `not_isCClosed_irrational_excludedIrrational`.
  - `isCOpen_Ioo_2_5_union_5_9`, `not_isRegularOpen_Ioo_2_5_union_5_9`,
    `isCClosed_compl_Ioo_2_5_union_5_9`, `not_isRegularClosed_compl_Ioo_2_5_union_5_9`.
  - `isRegularOpen_oneTwoThree_excludedIrrational`, `not_isCOpen_oneTwoThree_excludedIrrational`,
    `isRegularClosed_compl_oneTwoThree_excludedIrrational`,
    `not_isCClosed_compl_oneTwoThree_excludedIrrational`.
- **Finite lattice closure and proof discrepancy witness**:
  - `isCOpen_iUnion_fin`, `isCOpen_biUnion_finset`, `isCOpen_union`,
    `isCClosed_iInter_fin`, `isCClosed_biInter_finset`, `isCClosed_inter`.
  - `not_closure_union_sdiff_eq_union_closure_sdiff_real`.

## Source correspondence (`arXiv:2305.03166`, Section 2)

- `\label{13p8}`, `\label{13p9}` (and $CO(X)$, $CC(X)$): `TopologicalSpace.IsCOpen`,
  `TopologicalSpace.IsCClosed`, `isCOpen_iff_frontier`, `isCClosed_iff_frontier`,
  `cOpenFamily`, `cClosedFamily`.
- `\label{13p4}`: `isCClosed_compl_of_isCOpen`, `isCOpen_compl_of_isCClosed`,
  `isCClosed_compl_iff_isCOpen`.
- Prose observations (lines 110–112): `isCOpen_of_isFOpen`, `isCClosed_of_isFClosed`,
  `isCOpen_compl_range_intCast_real`, `not_isFOpen_compl_range_intCast_real`,
  `isCClosed_range_intCast_real`, `not_isFClosed_range_intCast_real`,
  `isCOpen_of_isClopen`, `isCClosed_of_isClopen`, `isCClosed_of_countable_of_isClosed`,
  `isOpen_posNat_particularPoint_one`, `countable_posNat_particularPoint_one`,
  `not_isCOpen_posNat_particularPoint_one`, `isCOpen_Ioo_real`, `isCOpen_Ioi_real`,
  `isCOpen_Iio_real`, `isCClosed_Icc_real`, `isCClosed_Ici_real`, `isCClosed_Iic_real`,
  `isOpen_of_isCOpen`, `isClosed_of_isCClosed`.
- `\label{14p1}`: `isOpen_rat_excludedIrrational`, `not_isCOpen_rat_excludedIrrational`,
  `isClosed_irrational_excludedIrrational`, `not_isCClosed_irrational_excludedIrrational`.
- Unlabelled example (line 118): `isCOpen_Ioo_2_5_union_5_9`, `not_isRegularOpen_Ioo_2_5_union_5_9`,
  `isCClosed_compl_Ioo_2_5_union_5_9`, `not_isRegularClosed_compl_Ioo_2_5_union_5_9`.
- `\label{13p3}`: `isRegularOpen_oneTwoThree_excludedIrrational`,
  `not_isCOpen_oneTwoThree_excludedIrrational`,
  `isRegularClosed_compl_oneTwoThree_excludedIrrational`,
  `not_isCClosed_compl_oneTwoThree_excludedIrrational`.
- `\label{aaaa}`: `isCOpen_iUnion_fin`, `isCOpen_biUnion_finset`, `isCOpen_union`.
- Unlabelled corollary (line 148): `isCClosed_iInter_fin`, `isCClosed_biInter_finset`,
  `isCClosed_inter`.

## Formalization notes

- **Theorem 7 proof equation**: In the proof of Theorem 7, the paper writes
  $\mathrm{cl}(\bigcup_{i=1}^n K_i) \setminus \bigcup_{i=1}^n K_i =
  \bigcup_{i=1}^n (\mathrm{cl}(K_i) \setminus K_i)$. Only the inclusion $\subseteq$ holds in
  general (which suffices for the proof, since a subset of a finite union of countable sets is
  countable). As witnessed by `not_closure_union_sdiff_eq_union_closure_sdiff_real` with
  $K_1 = (0, 1)$ and $K_2 = (0, 2)$ in $\mathbb{R}$, equality can fail because $1$ lies in
  $\mathrm{cl}(K_1) \setminus K_1$ yet belongs to $K_1 \cup K_2$.
-/

@[expose] public section

namespace Papers.arxiv_2305_03166

open Set
open scoped Topology

section SharedSubsetsAndTopologies

/-! ### Positive integers and irrationals in $\mathbb{R}$ -/

/-- The subset of positive integers $\{1, 2, 3, \dots\}$ embedded in $\mathbb{R}$. -/
def posNatReal : Set ℝ := Set.range (fun n : ℕ+ ↦ (n : ℝ))

/-- Explicit equational unfolding of `posNatReal`. -/
lemma posNatReal_def : posNatReal = Set.range (fun n : ℕ+ ↦ (n : ℝ)) := rfl

/-- Membership characterization of `posNatReal`. -/
@[simp, grind =]
lemma mem_posNatReal_iff {x : ℝ} : x ∈ posNatReal ↔ ∃ n : ℕ+, (n : ℝ) = x := Iff.rfl

/-- The real number `1` belongs to `posNatReal`. -/
lemma one_mem_posNatReal : (1 : ℝ) ∈ posNatReal :=
  ⟨1, by norm_num⟩

/-- The set `posNatReal` is countable. -/
theorem countable_posNatReal : posNatReal.Countable :=
  Set.countable_range _

/-- The complement of `posNatReal` in $\mathbb{R}$ is uncountable. -/
theorem not_countable_compl_posNatReal : ¬ posNatRealᶜ.Countable := by
  intro hcompl
  have huniv : (Set.univ : Set ℝ).Countable := by
    rw [← union_compl_self posNatReal]
    exact countable_posNatReal.union hcompl
  exact not_countable_univ huniv

/-- The subset $\mathbb{I} \subseteq \mathbb{R}$ of irrational real numbers. -/
def irrationalReal : Set ℝ := {x : ℝ | Irrational x}

/-- Explicit equational unfolding of `irrationalReal`. -/
lemma irrationalReal_def : irrationalReal = {x : ℝ | Irrational x} := rfl

/-- Membership characterization of `irrationalReal`. -/
@[simp, grind =]
lemma mem_irrationalReal_iff {x : ℝ} : x ∈ irrationalReal ↔ Irrational x := Iff.rfl

/-- The complement of `irrationalReal` in $\mathbb{R}$ is the range of $\mathbb{Q} \to \mathbb{R}$.
-/
lemma irrationalReal_compl_eq_range_rat : irrationalRealᶜ = Set.range ((↑) : ℚ → ℝ) := by
  ext x
  simp [mem_irrationalReal_iff, Irrational]

/-- The complement of `irrationalReal` in $\mathbb{R}$ is countable. -/
theorem countable_compl_irrationalReal : irrationalRealᶜ.Countable := by
  rw [irrationalReal_compl_eq_range_rat]
  exact Set.countable_range _

/-- The set `irrationalReal` of irrational real numbers is uncountable. -/
theorem not_countable_irrationalReal : ¬ irrationalReal.Countable := by
  intro hirr
  have huniv : (Set.univ : Set ℝ).Countable := by
    rw [← union_compl_self irrationalReal]
    exact hirr.union countable_compl_irrationalReal
  exact not_countable_univ huniv

/-! ### Excluded-irrational topology on $\mathbb{R}$ -/

/-- The excluded-irrational topology $\mathcal{T}_{\mathbb{I}}$ on $\mathbb{R}$, in which $U$ is
open if and only if $U = \mathbb{R}$ or $U$ is disjoint from `irrationalReal`. -/
@[instance_reducible]
def excludedIrrationalTopology : TopologicalSpace ℝ where
  IsOpen U := U = Set.univ ∨ Disjoint U irrationalReal
  isOpen_univ := Or.inl rfl
  isOpen_inter s t hs ht := by
    rcases hs with rfl | hs
    · simpa only [univ_inter] using ht
    · rcases ht with rfl | ht
      · simpa only [inter_univ] using Or.inr hs
      · exact Or.inr (hs.mono_left inter_subset_left)
  isOpen_sUnion S hS := by
    by_cases h : ∀ U ∈ S, Disjoint U irrationalReal
    · exact Or.inr (Set.disjoint_sUnion_left.mpr h)
    · push Not at h
      obtain ⟨U, hUS, hnot⟩ := h
      have hU : U = Set.univ := (hS U hUS).resolve_right hnot
      exact Or.inl (Set.eq_univ_of_univ_subset (hU ▸ Set.subset_sUnion_of_mem hUS))

/-- Definitional unfolding of `IsOpen` for `excludedIrrationalTopology`. -/
lemma isOpen_excludedIrrationalTopology_def (U : Set ℝ) :
    IsOpen[excludedIrrationalTopology] U = (U = Set.univ ∨ Disjoint U irrationalReal) := rfl

/-- The real line equipped with the excluded-irrational topology $\mathcal{T}_{\mathbb{I}}$. -/
abbrev ExcludedIrrationalReal := WithTopology ℝ excludedIrrationalTopology

/-- The subset of rational points in `ExcludedIrrationalReal`. -/
def ratExcluded : Set ExcludedIrrationalReal :=
  WithTopology.toTopology excludedIrrationalTopology '' irrationalRealᶜ

/-- Explicit equational unfolding of `ratExcluded`. -/
lemma ratExcluded_def :
    ratExcluded = WithTopology.toTopology excludedIrrationalTopology '' irrationalRealᶜ := rfl

/-- Membership characterization of `ratExcluded`. -/
@[simp, grind =]
lemma mem_ratExcluded_iff {x : ExcludedIrrationalReal} :
    x ∈ ratExcluded ↔ ¬ Irrational (WithTopology.ofTopology x) := by
  rw [ratExcluded_def, WithTopology.image_toTopology]
  rfl

/-- The subset of irrational points in `ExcludedIrrationalReal`. -/
def irrationalExcluded : Set ExcludedIrrationalReal :=
  WithTopology.toTopology excludedIrrationalTopology '' irrationalReal

/-- Explicit equational unfolding of `irrationalExcluded`. -/
lemma irrationalExcluded_def :
    irrationalExcluded = WithTopology.toTopology excludedIrrationalTopology '' irrationalReal := rfl

/-- Membership characterization of `irrationalExcluded`. -/
@[simp, grind =]
lemma mem_irrationalExcluded_iff {x : ExcludedIrrationalReal} :
    x ∈ irrationalExcluded ↔ Irrational (WithTopology.ofTopology x) := by
  rw [irrationalExcluded_def, WithTopology.image_toTopology]
  rfl

/-- `ratExcluded` is the complement of `irrationalExcluded`. -/
lemma ratExcluded_eq_compl_irrationalExcluded : ratExcluded = irrationalExcludedᶜ := by
  ext x
  simp

/-- `irrationalExcluded` is the complement of `ratExcluded`. -/
lemma irrationalExcluded_eq_compl_ratExcluded : irrationalExcluded = ratExcludedᶜ := by
  ext x
  simp

/-- Characterization of open sets in `ExcludedIrrationalReal`. -/
theorem isOpen_excludedIrrational_iff {U : Set ExcludedIrrationalReal} :
    IsOpen U ↔
      U = Set.univ ∨
        Disjoint U (WithTopology.toTopology excludedIrrationalTopology '' irrationalReal) := by
  rw [WithTopology.isOpen_iff, isOpen_excludedIrrationalTopology_def]
  refine or_congr ?_ ?_
  · constructor
    · intro h
      refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
      obtain ⟨y, rfl⟩ := WithTopology.toTopology_surjective excludedIrrationalTopology x
      have hy : y ∈ WithTopology.toTopology excludedIrrationalTopology ⁻¹' U := h ▸ Set.mem_univ y
      exact hy
    · rintro rfl
      rfl
  · constructor
    · intro h
      refine Set.disjoint_left.mpr ?_
      rintro y hy ⟨x, hx, rfl⟩
      exact Set.disjoint_left.mp h hy hx
    · intro h
      exact Set.disjoint_left.mpr fun x hxU hxirr ↦ Set.disjoint_left.mp h hxU ⟨x, hxirr, rfl⟩

/-- Characterization of closed sets in `ExcludedIrrationalReal`. -/
theorem isClosed_excludedIrrational_iff {F : Set ExcludedIrrationalReal} :
    IsClosed F ↔
      F = ∅ ∨ WithTopology.toTopology excludedIrrationalTopology '' irrationalReal ⊆ F := by
  rw [← isOpen_compl_iff, isOpen_excludedIrrational_iff, Set.disjoint_compl_left_iff_subset]
  refine or_congr ?_ Iff.rfl
  rw [← compl_empty, compl_inj_iff]

/-- Any nonempty subset of `ExcludedIrrationalReal` has closure equal to its union with the
irrational points. -/
theorem closure_excludedIrrational_of_nonempty {S : Set ExcludedIrrationalReal}
    (hS : S.Nonempty) :
    closure S =
      S ∪ WithTopology.toTopology excludedIrrationalTopology '' irrationalReal := by
  refine Subset.antisymm ?_ ?_
  · refine closure_minimal subset_union_left ?_
    exact isClosed_excludedIrrational_iff.mpr (Or.inr subset_union_right)
  · refine union_subset subset_closure ?_
    rcases isClosed_excludedIrrational_iff.mp (isClosed_closure (s := S)) with hcl | hsub
    · exfalso
      obtain ⟨x, hx⟩ := hS
      have hmem : x ∈ (∅ : Set ExcludedIrrationalReal) := hcl ▸ subset_closure hx
      exact hmem
    · exact hsub

/-- Any nonempty subset of `ExcludedIrrationalReal` disjoint from the irrational points has
closure equal to its union with the irrational points. -/
theorem closure_excludedIrrational_of_nonempty_disjoint {S : Set ExcludedIrrationalReal}
    (hS : S.Nonempty)
    (hdisj :
      Disjoint S (WithTopology.toTopology excludedIrrationalTopology '' irrationalReal)) :
    closure S =
      S ∪ WithTopology.toTopology excludedIrrationalTopology '' irrationalReal := by
  have hsdiff :
      closure S \ S = WithTopology.toTopology excludedIrrationalTopology '' irrationalReal := by
    refine Subset.antisymm ?_ ?_
    · rw [closure_excludedIrrational_of_nonempty hS]
      exact (Set.union_sdiff_cancel_left hdisj.inter_eq.subset).subset
    · intro x hx
      refine ⟨?_, Set.disjoint_right.mp hdisj hx⟩
      rw [closure_excludedIrrational_of_nonempty hS]
      exact Or.inr hx
  rw [← hsdiff, Set.union_sdiff_cancel subset_closure]

/-- Characterization of the interior of any proper subset `S ≠ Set.univ` in
`ExcludedIrrationalReal`. -/
theorem interior_excludedIrrational_of_subset {S : Set ExcludedIrrationalReal}
    (hS : S ≠ Set.univ) :
    interior S =
      S \ (WithTopology.toTopology excludedIrrationalTopology '' irrationalReal) := by
  refine Subset.antisymm ?_ ?_
  · rcases isOpen_excludedIrrational_iff.mp (isOpen_interior (s := S)) with huniv | hdisj
    · exfalso
      exact hS (Set.eq_univ_of_univ_subset (huniv ▸ interior_subset))
    · exact Set.subset_sdiff.mpr ⟨interior_subset, hdisj⟩
  · refine interior_maximal sdiff_subset ?_
    exact isOpen_excludedIrrational_iff.mpr (Or.inr disjoint_sdiff_self_left)

/-- In `ExcludedIrrationalReal`, the interior of `S ∪ irrationalExcluded` equals `S` whenever
`S` is disjoint from the irrational points and the union is not `Set.univ`. -/
theorem interior_excludedIrrational_union_irrational {S : Set ExcludedIrrationalReal}
    (hne :
      S ∪ (WithTopology.toTopology excludedIrrationalTopology '' irrationalReal) ≠ Set.univ)
    (hdisj :
      Disjoint S (WithTopology.toTopology excludedIrrationalTopology '' irrationalReal)) :
    interior
        (S ∪ (WithTopology.toTopology excludedIrrationalTopology '' irrationalReal)) = S := by
  rw [interior_excludedIrrational_of_subset hne, Set.union_sdiff_cancel_right hdisj.inter_eq.subset]

/-- Every $C$-open subset of `ExcludedIrrationalReal` is either $\emptyset$ or `Set.univ`. -/
theorem eq_empty_or_univ_of_isCOpen_excludedIrrational {U : Set ExcludedIrrationalReal}
    (hU : TopologicalSpace.IsCOpen U) : U = ∅ ∨ U = Set.univ := by
  by_cases hUn : U = Set.univ
  · exact Or.inr hUn
  · rcases U.eq_empty_or_nonempty with rfl | hne
    · exact Or.inl rfl
    · exfalso
      have hdisj :
          Disjoint U (WithTopology.toTopology excludedIrrationalTopology '' irrationalReal) :=
        (isOpen_excludedIrrational_iff.mp hU.isOpen).resolve_left hUn
      have hcl :
          closure U =
            U ∪ WithTopology.toTopology excludedIrrationalTopology '' irrationalReal :=
        closure_excludedIrrational_of_nonempty_disjoint hne hdisj
      have hdiff :
          closure U \ U =
            WithTopology.toTopology excludedIrrationalTopology '' irrationalReal := by
        rw [hcl, Set.union_sdiff_cancel_left hdisj.inter_eq.subset]
      have hcnt :
          (WithTopology.toTopology excludedIrrationalTopology '' irrationalReal).Countable :=
        hdiff ▸ (TopologicalSpace.isCOpen_iff.mp hU).2
      have hinj := WithTopology.toTopology_injective excludedIrrationalTopology
      exact not_countable_irrationalReal
        ((hcnt.preimage hinj).mono (Set.subset_preimage_image _ _))

/-- Every $C$-closed subset of `ExcludedIrrationalReal` is either $\emptyset$ or `Set.univ`. -/
theorem eq_empty_or_univ_of_isCClosed_excludedIrrational {F : Set ExcludedIrrationalReal}
    (hF : TopologicalSpace.IsCClosed F) : F = ∅ ∨ F = Set.univ := by
  have hFc : TopologicalSpace.IsCOpen Fᶜ :=
    TopologicalSpace.isCOpen_compl_iff_isCClosed.mpr hF
  rcases eq_empty_or_univ_of_isCOpen_excludedIrrational hFc with he | hu
  · exact Or.inr (compl_empty_iff.mp he)
  · exact Or.inl (compl_univ_iff.mp hu)

/-! ### Particular point topology on $\mathbb{R}$ -/

/-- The particular point topology on $\mathbb{R}$ at $p \in \mathbb{R}$, in which $U$ is open if
and only if $U = \emptyset$ or $p \in U$. -/
@[instance_reducible]
def particularPointRealTopology (p : ℝ) : TopologicalSpace ℝ where
  IsOpen U := U = ∅ ∨ p ∈ U
  isOpen_univ := Or.inr (Set.mem_univ p)
  isOpen_inter s t hs ht := by
    rcases hs with rfl | hps
    · exact Or.inl (Set.empty_inter t)
    · rcases ht with rfl | hpt
      · exact Or.inl (Set.inter_empty s)
      · exact Or.inr ⟨hps, hpt⟩
  isOpen_sUnion S hS := by
    by_cases h : ∀ U ∈ S, U = ∅
    · exact Or.inl (Set.sUnion_eq_empty.mpr h)
    · push Not at h
      obtain ⟨U, hUS, hUne⟩ := h
      have hpU : p ∈ U := (hS U hUS).resolve_left hUne.ne_empty
      exact Or.inr (Set.mem_sUnion_of_mem hpU hUS)

/-- Definitional unfolding of `IsOpen` for `particularPointRealTopology`. -/
lemma isOpen_particularPointRealTopology_def (p : ℝ) (U : Set ℝ) :
    IsOpen[particularPointRealTopology p] U = (U = ∅ ∨ p ∈ U) := rfl

/-- The real line equipped with the particular point topology at $p \in \mathbb{R}$. -/
abbrev ParticularPointReal (p : ℝ) := WithTopology ℝ (particularPointRealTopology p)

/-- Characterization of open sets in `ParticularPointReal p`. -/
theorem isOpen_particularPoint_iff {p : ℝ} {U : Set (ParticularPointReal p)} :
    IsOpen U ↔ U = ∅ ∨ WithTopology.toTopology (particularPointRealTopology p) p ∈ U := by
  rw [WithTopology.isOpen_iff, isOpen_particularPointRealTopology_def]
  refine or_congr ?_ Iff.rfl
  constructor
  · intro h
    refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
    obtain ⟨y, rfl⟩ := WithTopology.toTopology_surjective (particularPointRealTopology p) x
    have hy : y ∈ WithTopology.toTopology (particularPointRealTopology p) ⁻¹' U := hx
    rw [h] at hy
    exact hy
  · rintro rfl
    rfl

/-- Characterization of closed sets in `ParticularPointReal p`. -/
theorem isClosed_particularPoint_iff {p : ℝ} {F : Set (ParticularPointReal p)} :
    IsClosed F ↔
      F = Set.univ ∨ WithTopology.toTopology (particularPointRealTopology p) p ∉ F := by
  rw [← isOpen_compl_iff, isOpen_particularPoint_iff, compl_empty_iff, mem_compl_iff]

/-- Any subset of `ParticularPointReal p` containing the particular point is dense. -/
theorem closure_particularPoint_of_mem {p : ℝ} {U : Set (ParticularPointReal p)}
    (hp : WithTopology.toTopology (particularPointRealTopology p) p ∈ U) :
    closure U = Set.univ := by
  have hpcl : WithTopology.toTopology (particularPointRealTopology p) p ∈ closure U :=
    subset_closure hp
  exact (isClosed_particularPoint_iff.mp isClosed_closure).resolve_right (not_not.mpr hpcl)

/-- Characterization of $C$-open sets in `ParticularPointReal p`: a set is $C$-open if and only
if it is empty or contains the particular point and has countable complement. -/
theorem isCOpen_particularPoint_iff {p : ℝ} {U : Set (ParticularPointReal p)} :
    TopologicalSpace.IsCOpen U ↔
      U = ∅ ∨
        (WithTopology.toTopology (particularPointRealTopology p) p ∈ U ∧ Uᶜ.Countable) := by
  rw [TopologicalSpace.isCOpen_iff, isOpen_particularPoint_iff]
  constructor
  · rintro ⟨rfl | hp, hcnt⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨hp, ?_⟩
      rwa [closure_particularPoint_of_mem hp, ← Set.compl_eq_univ_sdiff] at hcnt
  · rintro (rfl | ⟨hp, hcnt⟩)
    · exact ⟨Or.inl rfl, by simp⟩
    · refine ⟨Or.inr hp, ?_⟩
      rwa [closure_particularPoint_of_mem hp, ← Set.compl_eq_univ_sdiff]

end SharedSubsetsAndTopologies

section Section2

open TopologicalSpace

/-! ### Families $CO(X)$ and $CC(X)$ and complement duality -/

/-- The family $CO(X)$ of all $C$-open subsets of a topological space $X$. -/
def cOpenFamily (X : Type*) [TopologicalSpace X] : Set (Set X) := {A : Set X | IsCOpen A}

/-- Explicit equational unfolding of `cOpenFamily`. -/
lemma cOpenFamily_def (X : Type*) [TopologicalSpace X] :
    cOpenFamily X = {A : Set X | IsCOpen A} := rfl

/-- Membership characterization of `cOpenFamily`. -/
@[simp, grind =]
lemma mem_cOpenFamily_iff {X : Type*} [TopologicalSpace X] {A : Set X} :
    A ∈ cOpenFamily X ↔ IsCOpen A := Iff.rfl

/-- The family $CC(X)$ of all $C$-closed subsets of a topological space $X$. -/
def cClosedFamily (X : Type*) [TopologicalSpace X] : Set (Set X) := {A : Set X | IsCClosed A}

/-- Explicit equational unfolding of `cClosedFamily`. -/
lemma cClosedFamily_def (X : Type*) [TopologicalSpace X] :
    cClosedFamily X = {A : Set X | IsCClosed A} := rfl

/-- Membership characterization of `cClosedFamily`. -/
@[simp, grind =]
lemma mem_cClosedFamily_iff {X : Type*} [TopologicalSpace X] {A : Set X} :
    A ∈ cClosedFamily X ↔ IsCClosed A := Iff.rfl

/-- The complement of any $C$-open subset of a topological space is $C$-closed. -/
theorem isCClosed_compl_of_isCOpen {X : Type*} [TopologicalSpace X] {A : Set X}
    (hA : IsCOpen A) : IsCClosed Aᶜ :=
  TopologicalSpace.isCClosed_compl_iff_isCOpen.mpr hA

/-- The complement of any $C$-closed subset of a topological space is $C$-open. -/
theorem isCOpen_compl_of_isCClosed {X : Type*} [TopologicalSpace X] {A : Set X}
    (hA : IsCClosed A) : IsCOpen Aᶜ :=
  TopologicalSpace.isCOpen_compl_iff_isCClosed.mpr hA

/-- A subset $A \subseteq X$ is $C$-open if and only if $A^c$ is $C$-closed. -/
theorem isCClosed_compl_iff_isCOpen {X : Type*} [TopologicalSpace X] {A : Set X} :
    IsCClosed Aᶜ ↔ IsCOpen A :=
  TopologicalSpace.isCClosed_compl_iff_isCOpen

/-- A subset $A \subseteq X$ is $C$-open if and only if $A$ is open and its frontier is
countable. -/
theorem isCOpen_iff_frontier {X : Type*} [TopologicalSpace X] {A : Set X} :
    IsCOpen A ↔ IsOpen A ∧ (frontier A).Countable :=
  TopologicalSpace.isCOpen_iff_frontier

/-- A subset $A \subseteq X$ is $C$-closed if and only if $A$ is closed and its frontier is
countable. -/
theorem isCClosed_iff_frontier {X : Type*} [TopologicalSpace X] {A : Set X} :
    IsCClosed A ↔ IsClosed A ∧ (frontier A).Countable :=
  TopologicalSpace.isCClosed_iff_frontier

/-! ### General implications and concrete separation witnesses -/

/-- Every $F$-open subset of a topological space is $C$-open. -/
theorem isCOpen_of_isFOpen {X : Type*} [TopologicalSpace X] {A : Set X} (hA : IsFOpen A) :
    IsCOpen A :=
  hA.isCOpen

/-- Every $F$-closed subset of a topological space is $C$-closed. -/
theorem isCClosed_of_isFClosed {X : Type*} [TopologicalSpace X] {A : Set X} (hA : IsFClosed A) :
    IsCClosed A :=
  hA.isCClosed

/-- On $\mathbb{R}$ with the usual topology, $\mathbb{R} \setminus \mathbb{Z}$ is $C$-open. -/
theorem isCOpen_compl_range_intCast_real : IsCOpen (Set.range ((↑) : ℤ → ℝ))ᶜ :=
  TopologicalSpace.isCOpen_compl_range_intCast_real

/-- On $\mathbb{R}$ with the usual topology, $\mathbb{R} \setminus \mathbb{Z}$ is not $F$-open. -/
theorem not_isFOpen_compl_range_intCast_real : ¬ IsFOpen (Set.range ((↑) : ℤ → ℝ))ᶜ :=
  TopologicalSpace.not_isFOpen_compl_range_intCast_real

/-- On $\mathbb{R}$ with the usual topology, $\mathbb{Z}$ is $C$-closed. -/
theorem isCClosed_range_intCast_real : IsCClosed (Set.range ((↑) : ℤ → ℝ)) := by
  rw [← compl_compl (Set.range ((↑) : ℤ → ℝ))]
  exact isCClosed_compl_of_isCOpen isCOpen_compl_range_intCast_real

/-- On $\mathbb{R}$ with the usual topology, $\mathbb{Z}$ is not $F$-closed. -/
theorem not_isFClosed_range_intCast_real : ¬ IsFClosed (Set.range ((↑) : ℤ → ℝ)) :=
  fun h ↦ not_isFOpen_compl_range_intCast_real (isFOpen_compl_iff_isFClosed.mpr h)

/-- Every clopen subset of a topological space is $C$-open. -/
theorem isCOpen_of_isClopen {X : Type*} [TopologicalSpace X] {A : Set X} (hA : IsClopen A) :
    IsCOpen A :=
  hA.isCOpen

/-- Every clopen subset of a topological space is $C$-closed. -/
theorem isCClosed_of_isClopen {X : Type*} [TopologicalSpace X] {A : Set X} (hA : IsClopen A) :
    IsCClosed A :=
  hA.isCClosed

/-- Every countable closed subset of a topological space is $C$-closed. -/
theorem isCClosed_of_countable_of_isClosed {X : Type*} [TopologicalSpace X] {A : Set X}
    (hAc : A.Countable) (hA : IsClosed A) : IsCClosed A :=
  hAc.isCClosed hA

/-- In $\mathbb{R}$ with the particular point topology at $1$, the positive integers $\mathbb{N}^+$
form an open set. -/
theorem isOpen_posNat_particularPoint_one :
    IsOpen (WithTopology.toTopology (particularPointRealTopology 1) '' posNatReal) :=
  isOpen_particularPoint_iff.mpr (Or.inr ⟨1, one_mem_posNatReal, rfl⟩)

/-- The image of $\mathbb{N}^+$ in `ParticularPointReal 1` is countable. -/
theorem countable_posNat_particularPoint_one :
    (WithTopology.toTopology (particularPointRealTopology 1) '' posNatReal).Countable :=
  countable_posNatReal.image _

/-- In $\mathbb{R}$ with the particular point topology at $1$, the countable open set
$\mathbb{N}^+$ is not $C$-open. -/
theorem not_isCOpen_posNat_particularPoint_one :
    ¬ IsCOpen (WithTopology.toTopology (particularPointRealTopology 1) '' posNatReal) := by
  intro h
  rcases isCOpen_particularPoint_iff.mp h with he | ⟨_, hcnt⟩
  · have hmem :
        WithTopology.toTopology (particularPointRealTopology 1) 1 ∈
          WithTopology.toTopology (particularPointRealTopology 1) '' posNatReal :=
      ⟨1, one_mem_posNatReal, rfl⟩
    rw [he] at hmem
    exact hmem
  · have himg :
        (WithTopology.toTopology (particularPointRealTopology 1) '' posNatReal)ᶜ =
          WithTopology.toTopology (particularPointRealTopology 1) '' posNatRealᶜ := by
      ext x
      rw [mem_compl_iff, WithTopology.image_toTopology, WithTopology.image_toTopology]
      rfl
    rw [himg] at hcnt
    have hinj := WithTopology.toTopology_injective (particularPointRealTopology 1)
    exact not_countable_compl_posNatReal
      ((hcnt.preimage hinj).mono (Set.subset_preimage_image _ _))

private lemma Icc_sdiff_Ioo_subset_pair (a b : ℝ) : Set.Icc a b \ Set.Ioo a b ⊆ {a, b} := by
  rintro x ⟨⟨hax, hxb⟩, hnot⟩
  simp only [mem_Ioo, not_and, not_lt] at hnot
  rcases eq_or_lt_of_le hax with rfl | hlt
  · exact mem_insert _ _
  · exact mem_insert_of_mem _ (mem_singleton_iff.mpr (le_antisymm hxb (hnot hlt)))

/-- Every open interval $(a, b) \subseteq \mathbb{R}$ is $C$-open. -/
theorem isCOpen_Ioo_real (a b : ℝ) : IsCOpen (Set.Ioo a b) := by
  by_cases hab : a < b
  · rw [isCOpen_iff]
    refine ⟨isOpen_Ioo, ?_⟩
    rw [closure_Ioo hab.ne]
    exact ((Set.finite_singleton b).insert a).subset (Icc_sdiff_Ioo_subset_pair a b) |>.countable
  · rw [Set.Ioo_eq_empty hab]
    exact isCOpen_empty

/-- Every closed interval $[a, b] \subseteq \mathbb{R}$ is $C$-closed. -/
theorem isCClosed_Icc_real (a b : ℝ) : IsCClosed (Set.Icc a b) := by
  rw [isCClosed_iff]
  refine ⟨isClosed_Icc, ?_⟩
  rw [interior_Icc]
  exact ((Set.finite_singleton b).insert a).subset (Icc_sdiff_Ioo_subset_pair a b) |>.countable

/-- Every upper open ray $(a, \infty) \subseteq \mathbb{R}$ is $C$-open. -/
theorem isCOpen_Ioi_real (a : ℝ) : IsCOpen (Set.Ioi a) := by
  rw [isCOpen_iff]
  refine ⟨isOpen_Ioi, ?_⟩
  rw [closure_Ioi]
  exact (Set.finite_singleton a).countable.mono fun _ ⟨hx1, hx2⟩ ↦
    le_antisymm (not_lt.mp hx2) hx1

/-- Every lower open ray $(-\infty, b) \subseteq \mathbb{R}$ is $C$-open. -/
theorem isCOpen_Iio_real (b : ℝ) : IsCOpen (Set.Iio b) := by
  rw [isCOpen_iff]
  refine ⟨isOpen_Iio, ?_⟩
  rw [closure_Iio]
  exact (Set.finite_singleton b).countable.mono fun _ ⟨hx1, hx2⟩ ↦
    le_antisymm hx1 (not_lt.mp hx2)

/-- Every upper closed ray $[a, \infty) \subseteq \mathbb{R}$ is $C$-closed. -/
theorem isCClosed_Ici_real (a : ℝ) : IsCClosed (Set.Ici a) := by
  rw [isCClosed_iff]
  refine ⟨isClosed_Ici, ?_⟩
  rw [interior_Ici]
  exact (Set.finite_singleton a).countable.mono fun _ ⟨hx1, hx2⟩ ↦
    le_antisymm (not_lt.mp hx2) hx1

/-- Every lower closed ray $(-\infty, b] \subseteq \mathbb{R}$ is $C$-closed. -/
theorem isCClosed_Iic_real (b : ℝ) : IsCClosed (Set.Iic b) := by
  rw [isCClosed_iff]
  refine ⟨isClosed_Iic, ?_⟩
  rw [interior_Iic]
  exact (Set.finite_singleton b).countable.mono fun _ ⟨hx1, hx2⟩ ↦
    le_antisymm hx1 (not_lt.mp hx2)

/-- Every $C$-open subset of a topological space is open. -/
theorem isOpen_of_isCOpen {X : Type*} [TopologicalSpace X] {A : Set X} (hA : IsCOpen A) :
    IsOpen A :=
  hA.isOpen

/-- Every $C$-closed subset of a topological space is closed. -/
theorem isClosed_of_isCClosed {X : Type*} [TopologicalSpace X] {A : Set X} (hA : IsCClosed A) :
    IsClosed A :=
  hA.isClosed

/-! ### Independence from open/closed and regular open/closed sets -/

/-- In `ExcludedIrrationalReal`, the rational set `ratExcluded` is open. -/
theorem isOpen_rat_excludedIrrational : IsOpen ratExcluded := by
  rw [isOpen_excludedIrrational_iff]
  refine Or.inr ?_
  rw [ratExcluded_def, WithTopology.image_toTopology, WithTopology.image_toTopology]
  exact Set.disjoint_left.mpr fun x hx hirr ↦ hx hirr

/-- In `ExcludedIrrationalReal`, the rational set `ratExcluded` is not $C$-open. -/
theorem not_isCOpen_rat_excludedIrrational : ¬ IsCOpen ratExcluded := by
  intro h
  rcases eq_empty_or_univ_of_isCOpen_excludedIrrational h with he | hu
  · have h0 : WithTopology.toTopology excludedIrrationalTopology 0 ∈ ratExcluded := by
      simp [not_irrational_zero]
    rw [he] at h0
    exact h0
  · have hsqrt2 :
        WithTopology.toTopology excludedIrrationalTopology (Real.sqrt 2) ∈
          (Set.univ : Set ExcludedIrrationalReal) := trivial
    rw [← hu, mem_ratExcluded_iff, WithTopology.ofTopology_toTopology] at hsqrt2
    exact hsqrt2 irrational_sqrt_two

/-- In `ExcludedIrrationalReal`, the irrational set `irrationalExcluded` is closed. -/
theorem isClosed_irrational_excludedIrrational : IsClosed irrationalExcluded := by
  rw [irrationalExcluded_eq_compl_ratExcluded, isClosed_compl_iff]
  exact isOpen_rat_excludedIrrational

/-- In `ExcludedIrrationalReal`, the irrational set `irrationalExcluded` is not $C$-closed. -/
theorem not_isCClosed_irrational_excludedIrrational : ¬ IsCClosed irrationalExcluded := by
  rw [irrationalExcluded_eq_compl_ratExcluded]
  intro h
  exact not_isCOpen_rat_excludedIrrational (isCClosed_compl_iff_isCOpen.mp h)

/-- On $\mathbb{R}$ with the usual topology, $(2, 5) \cup (5, 9)$ is $C$-open. -/
theorem isCOpen_Ioo_2_5_union_5_9 : IsCOpen (Set.Ioo (2 : ℝ) 5 ∪ Set.Ioo 5 9) :=
  (isCOpen_Ioo_real 2 5).union (isCOpen_Ioo_real 5 9)

private lemma isRegularClosed_compl_iff_isRegularOpen {X : Type*} [TopologicalSpace X]
    {A : Set X} : IsRegularClosed Aᶜ ↔ IsRegularOpen A := by
  rw [isRegularClosed_iff, isRegularOpen_iff, interior_compl, closure_compl, compl_inj_iff]

/-- On $\mathbb{R}$ with the usual topology, $(2, 5) \cup (5, 9)$ is not regular open. -/
theorem not_isRegularOpen_Ioo_2_5_union_5_9 :
    ¬ IsRegularOpen (Set.Ioo (2 : ℝ) 5 ∪ Set.Ioo 5 9) := by
  intro h
  have hcl : closure (Set.Ioo (2 : ℝ) 5 ∪ Set.Ioo 5 9) = Set.Icc 2 9 := by
    rw [closure_union, closure_Ioo (by norm_num), closure_Ioo (by norm_num)]
    exact Set.Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)
  have h5 : (5 : ℝ) ∈ interior (closure (Set.Ioo (2 : ℝ) 5 ∪ Set.Ioo 5 9)) := by
    rw [hcl, interior_Icc]
    exact ⟨by norm_num, by norm_num⟩
  rw [h.interior_closure] at h5
  rcases h5 with ⟨_, hlt⟩ | ⟨hgt, _⟩ <;> linarith

/-- On $\mathbb{R}$ with the usual topology, $((2, 5) \cup (5, 9))^c$ is $C$-closed. -/
theorem isCClosed_compl_Ioo_2_5_union_5_9 : IsCClosed (Set.Ioo (2 : ℝ) 5 ∪ Set.Ioo 5 9)ᶜ :=
  isCClosed_compl_of_isCOpen isCOpen_Ioo_2_5_union_5_9

/-- On $\mathbb{R}$ with the usual topology, $((2, 5) \cup (5, 9))^c$ is not regular closed. -/
theorem not_isRegularClosed_compl_Ioo_2_5_union_5_9 :
    ¬ IsRegularClosed (Set.Ioo (2 : ℝ) 5 ∪ Set.Ioo 5 9)ᶜ := by
  rw [isRegularClosed_compl_iff_isRegularOpen]
  exact not_isRegularOpen_Ioo_2_5_union_5_9

/-- The finite subset $\{1, 2, 3\}$ inside `ExcludedIrrationalReal`. -/
def oneTwoThreeExcluded : Set ExcludedIrrationalReal :=
  WithTopology.toTopology excludedIrrationalTopology '' ({1, 2, 3} : Set ℝ)

/-- Explicit equational unfolding of `oneTwoThreeExcluded`. -/
lemma oneTwoThreeExcluded_def :
    oneTwoThreeExcluded =
      WithTopology.toTopology excludedIrrationalTopology '' ({1, 2, 3} : Set ℝ) := rfl

/-- Membership characterization of `oneTwoThreeExcluded`. -/
@[simp, grind =]
lemma mem_oneTwoThreeExcluded_iff {x : ExcludedIrrationalReal} :
    x ∈ oneTwoThreeExcluded ↔ WithTopology.ofTopology x ∈ ({1, 2, 3} : Set ℝ) := by
  rw [oneTwoThreeExcluded_def, WithTopology.image_toTopology]
  rfl

private lemma disjoint_oneTwoThreeExcluded_irrational :
    Disjoint oneTwoThreeExcluded
      (WithTopology.toTopology excludedIrrationalTopology '' irrationalReal) := by
  rw [Set.disjoint_left]
  intro x hx hirr
  rw [mem_oneTwoThreeExcluded_iff] at hx
  rw [WithTopology.image_toTopology] at hirr
  have hnot : ¬ Irrational (WithTopology.ofTopology x) := by
    rcases hx with h | h | h <;> rw [h]
    · exact not_irrational_one
    · exact not_irrational_ofNat 2
    · exact not_irrational_ofNat 3
  exact hnot hirr

/-- In `ExcludedIrrationalReal`, $\{1, 2, 3\}$ is regular open. -/
theorem isRegularOpen_oneTwoThree_excludedIrrational : IsRegularOpen oneTwoThreeExcluded := by
  have hne : oneTwoThreeExcluded.Nonempty := by
    refine ⟨WithTopology.toTopology excludedIrrationalTopology 1, ?_⟩
    simp
  have hdisj := disjoint_oneTwoThreeExcluded_irrational
  have hcl :
      closure oneTwoThreeExcluded =
        oneTwoThreeExcluded ∪
          WithTopology.toTopology excludedIrrationalTopology '' irrationalReal :=
    closure_excludedIrrational_of_nonempty_disjoint hne hdisj
  have hne_univ :
      oneTwoThreeExcluded ∪
        WithTopology.toTopology excludedIrrationalTopology '' irrationalReal ≠ Set.univ := by
    intro huniv
    have h0 :
        WithTopology.toTopology excludedIrrationalTopology 0 ∈
          oneTwoThreeExcluded ∪
            WithTopology.toTopology excludedIrrationalTopology '' irrationalReal := by
      rw [huniv]
      trivial
    rcases h0 with hmem | ⟨y, hy, hy0⟩
    · rw [mem_oneTwoThreeExcluded_iff, WithTopology.ofTopology_toTopology] at hmem
      rcases hmem with h | h | h <;> norm_num at h
    · have hy_eq : y = 0 := WithTopology.toTopology_injective excludedIrrationalTopology hy0
      exact not_irrational_zero (hy_eq ▸ hy)
  rw [isRegularOpen_iff, hcl, interior_excludedIrrational_union_irrational hne_univ hdisj]

/-- In `ExcludedIrrationalReal`, $\{1, 2, 3\}$ is not $C$-open. -/
theorem not_isCOpen_oneTwoThree_excludedIrrational : ¬ IsCOpen oneTwoThreeExcluded := by
  intro h
  rcases eq_empty_or_univ_of_isCOpen_excludedIrrational h with he | hu
  · have h1 : WithTopology.toTopology excludedIrrationalTopology 1 ∈ oneTwoThreeExcluded := by
      simp
    rw [he] at h1
    exact h1
  · have h0 :
        WithTopology.toTopology excludedIrrationalTopology 0 ∈
          (Set.univ : Set ExcludedIrrationalReal) := trivial
    rw [← hu, mem_oneTwoThreeExcluded_iff, WithTopology.ofTopology_toTopology] at h0
    rcases h0 with h0 | h0 | h0 <;> norm_num at h0

/-- In `ExcludedIrrationalReal`, $\mathbb{R} \setminus \{1, 2, 3\}$ is regular closed. -/
theorem isRegularClosed_compl_oneTwoThree_excludedIrrational :
    IsRegularClosed oneTwoThreeExcludedᶜ :=
  isRegularClosed_compl_iff_isRegularOpen.mpr isRegularOpen_oneTwoThree_excludedIrrational

/-- In `ExcludedIrrationalReal`, $\mathbb{R} \setminus \{1, 2, 3\}$ is not $C$-closed. -/
theorem not_isCClosed_compl_oneTwoThree_excludedIrrational :
    ¬ IsCClosed oneTwoThreeExcludedᶜ := by
  rw [isCClosed_compl_iff_isCOpen]
  exact not_isCOpen_oneTwoThree_excludedIrrational

/-! ### Finite unions of $C$-open sets and finite intersections of $C$-closed sets -/

/-- Any finite union of $C$-open sets indexed by `Fin n` is $C$-open. -/
theorem isCOpen_iUnion_fin {X : Type*} [TopologicalSpace X] {n : ℕ} {K : Fin n → Set X}
    (hK : ∀ i, IsCOpen (K i)) : IsCOpen (⋃ i, K i) := by
  have heq : (⋃ i, K i) = ⋃ i ∈ (Finset.univ : Finset (Fin n)), K i := by
    ext x
    simp
  rw [heq]
  exact TopologicalSpace.isCOpen_biUnion_finset Finset.univ fun i _ ↦ hK i

/-- Any finite union of $C$-open sets indexed by a `Finset` is $C$-open. -/
theorem isCOpen_biUnion_finset {X : Type*} [TopologicalSpace X] {ι : Type*} (s : Finset ι)
    {K : ι → Set X} (hK : ∀ i ∈ s, IsCOpen (K i)) : IsCOpen (⋃ i ∈ s, K i) :=
  TopologicalSpace.isCOpen_biUnion_finset s hK

/-- The binary union of two $C$-open sets is $C$-open. -/
theorem isCOpen_union {X : Type*} [TopologicalSpace X] {K₁ K₂ : Set X} (hK₁ : IsCOpen K₁)
    (hK₂ : IsCOpen K₂) : IsCOpen (K₁ ∪ K₂) :=
  hK₁.union hK₂

/-- Any finite intersection of $C$-closed sets indexed by `Fin n` is $C$-closed. -/
theorem isCClosed_iInter_fin {X : Type*} [TopologicalSpace X] {n : ℕ} {F : Fin n → Set X}
    (hF : ∀ i, IsCClosed (F i)) : IsCClosed (⋂ i, F i) := by
  rw [← compl_compl (⋂ i, F i), isCClosed_compl_iff_isCOpen, compl_iInter]
  exact isCOpen_iUnion_fin fun i ↦ isCOpen_compl_of_isCClosed (hF i)

/-- Any finite intersection of $C$-closed sets indexed by a `Finset` is $C$-closed. -/
theorem isCClosed_biInter_finset {X : Type*} [TopologicalSpace X] {ι : Type*} (s : Finset ι)
    {F : ι → Set X} (hF : ∀ i ∈ s, IsCClosed (F i)) : IsCClosed (⋂ i ∈ s, F i) :=
  TopologicalSpace.isCClosed_biInter_finset s hF

/-- The binary intersection of two $C$-closed sets is $C$-closed. -/
theorem isCClosed_inter {X : Type*} [TopologicalSpace X] {F₁ F₂ : Set X} (hF₁ : IsCClosed F₁)
    (hF₂ : IsCClosed F₂) : IsCClosed (F₁ ∩ F₂) :=
  hF₁.inter hF₂

/-- Witness showing that for the $C$-open intervals $K_1 = (0, 1)$ and $K_2 = (0, 2)$ in
$\mathbb{R}$, $\mathrm{cl}(K_1 \cup K_2) \setminus (K_1 \cup K_2) \subseteq
(\mathrm{cl}(K_1) \setminus K_1) \cup (\mathrm{cl}(K_2) \setminus K_2)$, while the reverse
inclusion (and hence equality) fails at $1 \in (\mathrm{cl}(K_1) \setminus K_1) \cap K_2$. -/
theorem not_closure_union_sdiff_eq_union_closure_sdiff_real :
    let K₁ : Set ℝ := Set.Ioo 0 1
    let K₂ : Set ℝ := Set.Ioo 0 2
    IsCOpen K₁ ∧ IsCOpen K₂ ∧
      closure (K₁ ∪ K₂) \ (K₁ ∪ K₂) ≠ (closure K₁ \ K₁) ∪ (closure K₂ \ K₂) ∧
      closure (K₁ ∪ K₂) \ (K₁ ∪ K₂) ⊆ (closure K₁ \ K₁) ∪ (closure K₂ \ K₂) := by
  intro K₁ K₂
  refine ⟨isCOpen_Ioo_real 0 1, isCOpen_Ioo_real 0 2, ?_, ?_⟩
  · intro heq
    have hmem : (1 : ℝ) ∈ (closure K₁ \ K₁) ∪ (closure K₂ \ K₂) := by
      refine Or.inl ⟨?_, ?_⟩
      · rw [closure_Ioo (by norm_num)]
        exact ⟨by norm_num, le_rfl⟩
      · simp [K₁]
    rw [← heq] at hmem
    exact hmem.2 (Or.inr ⟨by norm_num, by norm_num⟩)
  · intro x ⟨hxcl, hxnot⟩
    rw [closure_union] at hxcl
    rcases hxcl with hx₁ | hx₂
    · exact Or.inl ⟨hx₁, fun h ↦ hxnot (Or.inl h)⟩
    · exact Or.inr ⟨hx₂, fun h ↦ hxnot (Or.inr h)⟩

end Section2

end Papers.arxiv_2305_03166
