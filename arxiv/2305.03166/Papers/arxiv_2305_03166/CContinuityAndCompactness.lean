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
public import PaperLib.Topology.Cardinal.Tightness
public import PaperLib.Topology.GeneralizedOpen.COpen
public import Mathlib.Topology.WithTopology

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# C-Continuity and C-Compactness

This module formalizes Section 4 (`main.tex` lines 383–520) of M. H. Alqahtani, "$C$-open Sets on
Topological Spaces" (`arXiv:2305.03166`), covering $C$-continuity, $C$-openness,
$C$-compactness, $C$-Lindelöfness, $C$-countable compactness, separation examples on $\mathbb{R}$,
and the overlapping interval topology on $[-1, 1]$.

## Main declarations

- **Continuity hierarchy, closed maps, $C$-homeomorphisms, and separation witnesses**:
  - `continuous_of_cContinuous`, `cContinuous_of_fContinuous`,
    `isCClosed_preimage_of_cContinuous`, `cContinuous_iff_isCClosed_preimage`,
    `isCOpenMap_iff_forall_isOpen`, `isCOpenMap_of_isFOpenMap`, `isOpenMap_of_isCOpenMap`,
    `isCClosedMap_iff_forall_isClosed`, `isCClosedMap_of_isFClosedMap`,
    `isClosedMap_of_isCClosedMap`, `cHomeomorph_refl`, `cHomeomorph_symm`,
    `cHomeomorph_trans`, `homeomorph_of_cHomeomorph`.
  - `continuous_id_excludedIrrational`, `not_cContinuous_id_excludedIrrational`,
    `not_fContinuous_id_excludedIrrational`.
  - `CocountableReal`, `isOpen_cocountableReal_iff`,
    `isClosed_cocountableReal_iff`, `closure_cocountableReal_of_not_countable`,
    `closure_cocountableReal_of_nonempty`, `isCOpen_of_isOpen_cocountableReal`,
    `cContinuous_id_cocountableReal`, `not_fContinuous_id_cocountableReal`.
- **Covering properties and preservation under maps**:
  - `compactSpace_of_cCompactSpace`, `lindelofSpace_of_cLindelofSpace`,
    `countablyCompactSpace_of_cCountablyCompactSpace`, `cCompactSpace_of_fCompactSpace`,
    `cLindelofSpace_of_fLindelofSpace`, `cCountablyCompactSpace_of_fCountablyCompactSpace`.
  - `cCompactSpace_of_cContinuous_isCOpenMap_surjective`, `isCCompact_iff_cCompactSpace_subtype`,
    `IsCCompactSubset`, `isCCompactSubset_def`, `isCCompactSubset_iff_cCompactSpace_subtype`,
    `isCCompactSubset_iff_isCCompact`.
  - `cCompactSpace_of_fContinuous_isFOpenMap_surjective`,
    `cLindelofSpace_of_cContinuous_isCOpenMap_surjective`,
    `cCountablyCompactSpace_of_cContinuous_isCOpenMap_surjective`,
    `cLindelofSpace_of_fContinuous_isFOpenMap_surjective`,
    `cCountablyCompactSpace_of_fContinuous_isFOpenMap_surjective`,
    `lindelofSpace_of_cContinuous_surjective`, `countablyCompactSpace_of_cContinuous_surjective`.
  - `constZeroUnitToReal_cContinuous_cCompactSpace_not_compactSpace`,
    `not_compactSpace_of_cContinuous_cCompactSpace`,
    `exists_cContinuous_cCompactSpace_witness`,
    `isCompact_range_of_cContinuous_cCompactSpace`,
    `compactSpace_of_cContinuous_surjective_cCompactSpace`.
- **Overlapping interval topology witness on $[-1, 1]$**:
  - `overlappingIntervalSubbasis`, `overlappingIntervalTopology`, `OverlappingIntervalSpace`,
    `isOpen_overlapping_Ico_neg_one`, `isOpen_overlapping_Ioc_one`,
    `zero_mem_of_isOpen_nonempty_overlapping`, `Icc_neg_one_zero_subset_of_isOpen_neg_one_mem`,
    `Icc_zero_one_subset_of_isOpen_one_mem`, `compactSpace_overlappingInterval`,
    `overlappingHalfLeft`, `overlappingHalfRight`, `closure_overlapping_half_sets`,
    `not_isCOpen_overlappingHalfLeft`, `not_isCOpen_overlappingHalfRight`,
    `not_cCompactSpace_overlappingInterval`, `not_fCompactSpace_overlappingInterval`,
    `isOpen_overlapping_Ioo_of_neg_lt_pos`, `not_isOpen_overlapping_Ioo_quarter_half`.

## Source correspondence (`arXiv:2305.03166`, Section 4)

- Definitions (lines 385, 391, 397): `TopologicalSpace.CContinuous`,
  `TopologicalSpace.IsCOpenMap`, `TopologicalSpace.IsCClosedMap`, `TopologicalSpace.CHomeomorph`,
  `isCOpenMap_iff_forall_isOpen`, `isCOpenMap_of_isFOpenMap`, `isOpenMap_of_isCOpenMap`,
  `isCClosedMap_iff_forall_isClosed`, `isCClosedMap_of_isFClosedMap`, `isClosedMap_of_isCClosedMap`,
  `cHomeomorph_refl`, `cHomeomorph_symm`, `cHomeomorph_trans`, `homeomorph_of_cHomeomorph`.
- Theorems (lines 399, 405): `continuous_of_cContinuous`, `cContinuous_of_fContinuous`,
  `isCClosed_preimage_of_cContinuous`, `cContinuous_iff_isCClosed_preimage`.
- Example (line 425): `continuous_id_excludedIrrational`, `not_cContinuous_id_excludedIrrational`,
  `not_fContinuous_id_excludedIrrational`.
- Example (line 430): `CocountableReal`,
  `isOpen_cocountableReal_iff`, `isClosed_cocountableReal_iff`,
  `closure_cocountableReal_of_nonempty`, `isCOpen_of_isOpen_cocountableReal`,
  `cContinuous_id_cocountableReal`, `not_fContinuous_id_cocountableReal`.
- Definitions (lines 433, 437): `TopologicalSpace.CCompactSpace`,
  `TopologicalSpace.CLindelofSpace`, `TopologicalSpace.CCountablyCompactSpace`.
- Theorem & Corollary (lines 441, 447): `compactSpace_of_cCompactSpace`,
  `lindelofSpace_of_cLindelofSpace`, `countablyCompactSpace_of_cCountablyCompactSpace`.
- Theorem (`\label{14p3}`, line 450) & Corollary (`\label{13ff1}`, line 456):
  `cCompactSpace_of_fCompactSpace`, `cLindelofSpace_of_fLindelofSpace`,
  `cCountablyCompactSpace_of_fCountablyCompactSpace`.
- Theorem (`\label{13p6}`, line 460) & subspace remark (line 469):
  `cCompactSpace_of_cContinuous_isCOpenMap_surjective`, `isCCompact_iff_cCompactSpace_subtype`,
  `IsCCompactSubset`, `isCCompactSubset_def`, `isCCompactSubset_iff_cCompactSpace_subtype`,
  `isCCompactSubset_iff_isCCompact`.
- Theorem 44 (line 470): `constZeroUnitToReal_cContinuous_cCompactSpace_not_compactSpace`,
  `not_compactSpace_of_cContinuous_cCompactSpace`,
  `exists_cContinuous_cCompactSpace_witness`,
  `isCompact_range_of_cContinuous_cCompactSpace`,
  `compactSpace_of_cContinuous_surjective_cCompactSpace`.
- Theorems (lines 477, 485, 494, 501): `cCompactSpace_of_fContinuous_isFOpenMap_surjective`,
  `cLindelofSpace_of_cContinuous_isCOpenMap_surjective`,
  `cCountablyCompactSpace_of_cContinuous_isCOpenMap_surjective`,
  `cLindelofSpace_of_fContinuous_isFOpenMap_surjective`,
  `cCountablyCompactSpace_of_fContinuous_isFOpenMap_surjective`,
  `lindelofSpace_of_cContinuous_surjective`, `countablyCompactSpace_of_cContinuous_surjective`.
- Example 49 (line 518): `overlappingIntervalSubbasis`, `overlappingIntervalTopology`,
  `OverlappingIntervalSpace`, `isOpen_overlapping_Ico_neg_one`, `isOpen_overlapping_Ioc_one`,
  `zero_mem_of_isOpen_nonempty_overlapping`, `Icc_neg_one_zero_subset_of_isOpen_neg_one_mem`,
  `Icc_zero_one_subset_of_isOpen_one_mem`, `compactSpace_overlappingInterval`,
  `closure_overlapping_half_sets`, `not_cCompactSpace_overlappingInterval`,
  `not_fCompactSpace_overlappingInterval`, `isOpen_overlapping_Ioo_of_neg_lt_pos`,
  `not_isOpen_overlapping_Ioo_quarter_half`.

## Formalization notes

- **Theorem 44 (`main.tex` line 470, missing surjectivity)**: The statement claims that if
  $h \colon X \to Y$ is $C$-continuous and $X$ is $C$-compact, then $Y$ is compact, omitting
  the hypothesis that $h$ is surjective (`onto`, included in `\label{13p6}`). As shown by
  `constZeroUnitToReal_cContinuous_cCompactSpace_not_compactSpace` and
  `not_compactSpace_of_cContinuous_cCompactSpace`, `fun _ : Unit ↦ (0 : ℝ)` is
  $C$-continuous from the $C$-compact space `Unit` to $\mathbb{R}$, yet $\mathbb{R}$ is not
  compact (while `exists_cContinuous_cCompactSpace_witness` witnesses non-vacuity of the
  standing hypotheses). The valid statements are `isCompact_range_of_cContinuous_cCompactSpace`
  (compactness of the range) and `compactSpace_of_cContinuous_surjective_cCompactSpace` (assuming
  `Function.Surjective h`).
- **Example 49 (`main.tex` line 518, prose clarification on open sets $(a, b)$)**: After
  generating the overlapping interval topology on $[-1, 1]$ from $[-1, b)$ ($b > 0$) and
  $(a, 1]$ ($a < 0$), the prose writes "Then all sets of the form $(a, b)$ are also open."
  Intervals with $a < 0 < b$ are indeed open (`isOpen_overlapping_Ioo_of_neg_lt_pos`), whereas
  nonempty intervals avoiding $0$ — such as $(1/4, 1/2)$
  (`not_isOpen_overlapping_Ioo_quarter_half`) — are not open because every nonempty open set
  contains $0$ (`zero_mem_of_isOpen_nonempty_overlapping`).
-/

@[expose] public section

namespace Papers.arxiv_2305_03166

open TopologicalSpace Set
open scoped Topology

section ContinuityAndExamples

/-! ### $C$-continuity, $F$-continuity, and separation examples -/

/-- Every $C$-continuous map is continuous. -/
theorem continuous_of_cContinuous {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {h : X → Y} (hh : CContinuous h) : Continuous h :=
  hh.continuous

/-- Every $F$-continuous map is $C$-continuous. -/
theorem cContinuous_of_fContinuous {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {h : X → Y} (hh : FContinuous h) : CContinuous h :=
  hh.cContinuous

/-- A map $h \colon X \to Y$ is $C$-closed if and only if the image of every closed subset of $X$
is $C$-closed in $Y$. -/
theorem isCClosedMap_iff_forall_isClosed {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {h : X → Y} : IsCClosedMap h ↔ ∀ V : Set X, IsClosed V → IsCClosed (h '' V) :=
  isCClosedMap_iff

/-- Every $F$-closed map is a $C$-closed map. -/
theorem isCClosedMap_of_isFClosedMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {h : X → Y} (hh : IsFClosedMap h) : IsCClosedMap h :=
  hh.isCClosedMap

/-- Every $C$-closed map is a closed map. -/
theorem isClosedMap_of_isCClosedMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {h : X → Y} (hh : IsCClosedMap h) : IsClosedMap h :=
  hh.isClosedMap

/-- A map $h \colon X \to Y$ is $C$-open if and only if the image of every open subset of $X$
is $C$-open in $Y$. -/
theorem isCOpenMap_iff_forall_isOpen {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {h : X → Y} : IsCOpenMap h ↔ ∀ U : Set X, IsOpen U → IsCOpen (h '' U) :=
  isCOpenMap_iff

/-- Every $F$-open map is a $C$-open map. -/
theorem isCOpenMap_of_isFOpenMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {h : X → Y} (hh : IsFOpenMap h) : IsCOpenMap h :=
  hh.isCOpenMap

/-- Every $C$-open map is an open map. -/
theorem isOpenMap_of_isCOpenMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {h : X → Y} (hh : IsCOpenMap h) : IsOpenMap h :=
  hh.isOpenMap

/-- Under a $C$-continuous map, preimages of closed sets are $C$-closed. -/
theorem isCClosed_preimage_of_cContinuous {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {h : X → Y} (hh : CContinuous h) {F : Set Y} (hF : IsClosed F) : IsCClosed (h ⁻¹' F) :=
  hh.isCClosed_preimage hF

/-- A map is $C$-continuous if and only if preimages of closed sets are $C$-closed. -/
theorem cContinuous_iff_isCClosed_preimage {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {h : X → Y} : CContinuous h ↔ ∀ F : Set Y, IsClosed F → IsCClosed (h ⁻¹' F) :=
  TopologicalSpace.cContinuous_iff_isCClosed_preimage

/-- Inverse of a $C$-homeomorphism. -/
def cHomeomorph_symm {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (h : CHomeomorph X Y) : CHomeomorph Y X :=
  h.symm

/-- Composition of two $C$-homeomorphisms. -/
def cHomeomorph_trans {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (h₁ : CHomeomorph X Y) (h₂ : CHomeomorph Y Z) : CHomeomorph X Z :=
  h₁.trans h₂

/-- Forgetful map from a $C$-homeomorphism to a homeomorphism. -/
def homeomorph_of_cHomeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (h : CHomeomorph X Y) : X ≃ₜ Y :=
  h.toHomeomorph

/-- Identity $C$-homeomorphism on a space whose identity map is $C$-continuous. -/
def cHomeomorph_refl (X : Type*) [TopologicalSpace X] (hX : CContinuous (id : X → X)) :
    CHomeomorph X X :=
  CHomeomorph.refl X hX

/-- On `ExcludedIrrationalReal`, the identity map is continuous. -/
theorem continuous_id_excludedIrrational :
    Continuous (id : ExcludedIrrationalReal → ExcludedIrrationalReal) :=
  continuous_id

/-- On `ExcludedIrrationalReal`, the identity map is not $C$-continuous. -/
theorem not_cContinuous_id_excludedIrrational :
    ¬ CContinuous (id : ExcludedIrrationalReal → ExcludedIrrationalReal) := by
  intro hh
  exact not_isCOpen_rat_excludedIrrational (hh ratExcluded isOpen_rat_excludedIrrational)

/-- On `ExcludedIrrationalReal`, the identity map is not $F$-continuous. -/
theorem not_fContinuous_id_excludedIrrational :
    ¬ FContinuous (id : ExcludedIrrationalReal → ExcludedIrrationalReal) := by
  intro hh
  exact not_cContinuous_id_excludedIrrational (cContinuous_of_fContinuous hh)

/-! ### Co-countable topology on $\mathbb{R}$ -/

/-- The real line equipped with the co-countable topology $\mathcal{C}$. -/
abbrev CocountableReal := WithTopology ℝ (cocountableTopology ℝ)

private theorem not_countable_univ_cocountableReal :
    ¬ (Set.univ : Set CocountableReal).Countable := by
  intro hcnt
  have hinj := WithTopology.toTopology_injective (cocountableTopology ℝ)
  have huniv : (Set.univ : Set ℝ).Countable := by
    simpa only [Set.preimage_univ] using hcnt.preimage hinj
  exact Set.not_countable_univ huniv

/-- Characterization of open sets in `CocountableReal`. -/
theorem isOpen_cocountableReal_iff {U : Set CocountableReal} :
    IsOpen U ↔ U = ∅ ∨ Uᶜ.Countable := by
  rw [WithTopology.isOpen_iff, isOpen_cocountableTopology_iff]
  have hbij := WithTopology.toTopology_bijective (cocountableTopology ℝ)
  refine or_congr ?_ ?_
  · constructor
    · intro h
      refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
      obtain ⟨y, rfl⟩ := hbij.2 x
      have hy : y ∈ WithTopology.toTopology (cocountableTopology ℝ) ⁻¹' U := hx
      rw [h] at hy
      exact hy
    · rintro rfl
      rfl
  · constructor
    · intro h
      have heq :
          Uᶜ =
            WithTopology.toTopology (cocountableTopology ℝ) ''
              (WithTopology.toTopology (cocountableTopology ℝ) ⁻¹' U)ᶜ := by
        ext x
        obtain ⟨y, rfl⟩ := hbij.2 x
        simp
      rw [heq]
      exact h.image _
    · intro h
      rw [← Set.preimage_compl]
      exact h.preimage hbij.1

/-- Characterization of closed sets in `CocountableReal`. -/
theorem isClosed_cocountableReal_iff {F : Set CocountableReal} :
    IsClosed F ↔ F = Set.univ ∨ F.Countable := by
  rw [← isOpen_compl_iff, isOpen_cocountableReal_iff, compl_empty_iff, compl_compl]

/-- Any uncountable subset of `CocountableReal` is dense. -/
theorem closure_cocountableReal_of_not_countable {S : Set CocountableReal} (hS : ¬ S.Countable) :
    closure S = Set.univ := by
  rcases isClosed_cocountableReal_iff.mp (isClosed_closure (s := S)) with hcl | hcnt
  · exact hcl
  · exact False.elim (hS (hcnt.mono subset_closure))

/-- Any nonempty open subset of `CocountableReal` is dense. -/
theorem closure_cocountableReal_of_nonempty {U : Set CocountableReal} (hU : IsOpen U)
    (hne : U.Nonempty) : closure U = Set.univ := by
  have hUc : Uᶜ.Countable := (isOpen_cocountableReal_iff.mp hU).resolve_left hne.ne_empty
  refine closure_cocountableReal_of_not_countable fun hUcnt ↦ ?_
  apply not_countable_univ_cocountableReal
  rw [← Set.union_compl_self U]
  exact hUcnt.union hUc

/-- Every open subset of `CocountableReal` is $C$-open. -/
theorem isCOpen_of_isOpen_cocountableReal {U : Set CocountableReal} (hU : IsOpen U) :
    IsCOpen U := by
  rcases U.eq_empty_or_nonempty with rfl | hne
  · exact isCOpen_empty
  · rw [isCOpen_iff, closure_cocountableReal_of_nonempty hU hne, ← Set.compl_eq_univ_sdiff]
    exact ⟨hU, (isOpen_cocountableReal_iff.mp hU).resolve_left hne.ne_empty⟩

/-- On `CocountableReal`, the identity map is $C$-continuous. -/
theorem cContinuous_id_cocountableReal :
    CContinuous (id : CocountableReal → CocountableReal) :=
  fun _ hU ↦ isCOpen_of_isOpen_cocountableReal hU

/-- On `CocountableReal`, the identity map is not $F$-continuous, witnessed by the open set
$\mathbb{R} \setminus \mathbb{Z}$. -/
theorem not_fContinuous_id_cocountableReal :
    ¬ FContinuous (id : CocountableReal → CocountableReal) := by
  intro hh
  let U : Set CocountableReal :=
    WithTopology.toTopology (cocountableTopology ℝ) '' (Set.range ((↑) : ℤ → ℝ))ᶜ
  have hUc :
      Uᶜ = WithTopology.toTopology (cocountableTopology ℝ) '' Set.range ((↑) : ℤ → ℝ) := by
    ext x
    obtain ⟨y, rfl⟩ := WithTopology.toTopology_surjective (cocountableTopology ℝ) x
    simp [U]
  have hUopen : IsOpen U := by
    rw [isOpen_cocountableReal_iff]
    refine Or.inr ?_
    rw [hUc]
    exact (Set.countable_range _).image _
  have hUne : U.Nonempty := by
    refine ⟨WithTopology.toTopology (cocountableTopology ℝ) (1 / 2 : ℝ), (1 / 2 : ℝ), ?_, rfl⟩
    rintro ⟨k, hk⟩
    have h2 : (2 * k : ℤ) = 1 := by
      exact_mod_cast (by push_cast; rw [hk]; norm_num : ((2 * k : ℤ) : ℝ) = 1)
    omega
  have hUF : IsFOpen U := by
    simpa only [Set.preimage_id] using hh U hUopen
  have hfin : (Uᶜ).Finite := by
    have hcl : closure U = Set.univ := closure_cocountableReal_of_nonempty hUopen hUne
    simpa only [isFOpen_iff, hcl, ← Set.compl_eq_univ_sdiff] using hUF.2
  have hinj := WithTopology.toTopology_injective (cocountableTopology ℝ)
  have hpre : (Set.range ((↑) : ℤ → ℝ)).Finite := by
    have heq :
        WithTopology.toTopology (cocountableTopology ℝ) ⁻¹' Uᶜ = Set.range ((↑) : ℤ → ℝ) := by
      rw [hUc, Set.preimage_image_eq _ hinj]
    exact heq ▸ hfin.preimage hinj.injOn
  exact (Set.infinite_range_of_injective Int.cast_injective) hpre

end ContinuityAndExamples

section CompactnessAndPreservation

/-! ### $C$-compactness, $C$-Lindelöfness, $C$-countable compactness, and map preservation -/

/-- Every $C$-compact space is compact. -/
theorem compactSpace_of_cCompactSpace (X : Type*) [TopologicalSpace X] [CCompactSpace X] :
    CompactSpace X :=
  CCompactSpace.toCompactSpace

/-- Every $C$-Lindelöf space is Lindelöf. -/
theorem lindelofSpace_of_cLindelofSpace (X : Type*) [TopologicalSpace X] [CLindelofSpace X] :
    LindelofSpace X :=
  CLindelofSpace.toLindelofSpace

/-- Every $C$-countably compact space is countably compact. -/
theorem countablyCompactSpace_of_cCountablyCompactSpace (X : Type*) [TopologicalSpace X]
    [CCountablyCompactSpace X] : CountablyCompactSpace X :=
  CCountablyCompactSpace.toCountablyCompactSpace

/-- Every $F$-compact space is $C$-compact. -/
theorem cCompactSpace_of_fCompactSpace (X : Type*) [TopologicalSpace X] [FCompactSpace X] :
    CCompactSpace X :=
  FCompactSpace.toCCompactSpace

/-- Every $F$-Lindelöf space is $C$-Lindelöf. -/
theorem cLindelofSpace_of_fLindelofSpace (X : Type*) [TopologicalSpace X] [FLindelofSpace X] :
    CLindelofSpace X :=
  FLindelofSpace.toCLindelofSpace

/-- Every $F$-countably compact space is $C$-countably compact. -/
theorem cCountablyCompactSpace_of_fCountablyCompactSpace (X : Type*) [TopologicalSpace X]
    [FCountablyCompactSpace X] : CCountablyCompactSpace X :=
  FCountablyCompactSpace.toCCountablyCompactSpace

/-- Surjective $C$-continuous $C$-open maps preserve $C$-compactness. -/
theorem cCompactSpace_of_cContinuous_isCOpenMap_surjective {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {h : X → Y} (hh : CContinuous h) (hopen : IsCOpenMap h)
    (hsurj : Function.Surjective h) [CCompactSpace X] : CCompactSpace Y :=
  hh.cCompactSpace hopen hsurj

/-- A subset $B \subseteq X$ is $C$-compact if and only if $B$ with the subspace topology is a
$C$-compact space. -/
theorem isCCompact_iff_cCompactSpace_subtype {X : Type*} [TopologicalSpace X] {B : Set X} :
    IsCCompact B ↔ CCompactSpace B :=
  isCCompact_iff

/-- A subset $B \subseteq X$ is **$C$-compact** (in the ambient-open-cover sense) if every cover of
$B$ by open subsets of $X$ admits a finite subcover whose preimages in $B$ are $C$-open. -/
def IsCCompactSubset {X : Type*} [TopologicalSpace X] (B : Set X) : Prop :=
  ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) → B ⊆ ⋃₀ 𝒰 →
    ∃ ℱ ⊆ 𝒰, ℱ.Finite ∧ (∀ U ∈ ℱ, IsCOpen ((Subtype.val : B → X) ⁻¹' U)) ∧ B ⊆ ⋃₀ ℱ

/-- Explicit equational unfolding of `IsCCompactSubset`. -/
lemma isCCompactSubset_def {X : Type*} [TopologicalSpace X] (B : Set X) :
    IsCCompactSubset B =
      (∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) → B ⊆ ⋃₀ 𝒰 →
        ∃ ℱ ⊆ 𝒰, ℱ.Finite ∧ (∀ U ∈ ℱ, IsCOpen ((Subtype.val : B → X) ⁻¹' U)) ∧
          B ⊆ ⋃₀ ℱ) := rfl

/-- Ambient-open-cover $C$-compactness of $B \subseteq X$ is equivalent to `CCompactSpace B`
under the subspace topology. -/
theorem isCCompactSubset_iff_cCompactSpace_subtype {X : Type*} [TopologicalSpace X] {B : Set X} :
    IsCCompactSubset B ↔ CCompactSpace B := by
  constructor
  · intro hB
    refine ⟨fun 𝒱 h𝒱o h𝒱cov ↦ ?_⟩
    let 𝒰 : Set (Set X) := {U : Set X | IsOpen U ∧ (Subtype.val : B → X) ⁻¹' U ∈ 𝒱}
    have h𝒰o : ∀ U ∈ 𝒰, IsOpen U := fun _ hU ↦ hU.1
    have h𝒰cov : B ⊆ ⋃₀ 𝒰 := by
      intro x hx
      obtain ⟨V, hV, hxV⟩ := h𝒱cov (Set.mem_univ (⟨x, hx⟩ : B))
      obtain ⟨U, hUo, hUV⟩ := isOpen_induced_iff.mp (h𝒱o V hV)
      refine Set.mem_sUnion.mpr ⟨U, ⟨hUo, hUV ▸ hV⟩, ?_⟩
      change (⟨x, hx⟩ : B) ∈ (Subtype.val : B → X) ⁻¹' U
      rw [hUV]
      exact hxV
    obtain ⟨ℱ, hℱ_sub, hℱ_fin, hℱ_C, hℱ_cov⟩ := hB 𝒰 h𝒰o h𝒰cov
    refine ⟨(fun U : Set X ↦ (Subtype.val : B → X) ⁻¹' U) '' ℱ, ?_, hℱ_fin.image _, ?_, ?_⟩
    · rintro _ ⟨U, hU, rfl⟩
      exact (hℱ_sub hU).2
    · rintro _ ⟨U, hU, rfl⟩
      exact hℱ_C U hU
    · intro y _
      obtain ⟨U, hU, hyU⟩ := hℱ_cov y.2
      exact Set.mem_sUnion.mpr ⟨(Subtype.val : B → X) ⁻¹' U, ⟨U, hU, rfl⟩, hyU⟩
  · intro hB 𝒰 h𝒰o h𝒰cov
    classical
    let 𝒱 : Set (Set B) := (fun U : Set X ↦ (Subtype.val : B → X) ⁻¹' U) '' 𝒰
    have h𝒱o : ∀ V ∈ 𝒱, IsOpen V := by
      rintro _ ⟨U, hU, rfl⟩
      exact (h𝒰o U hU).preimage continuous_subtype_val
    have h𝒱cov : Set.univ ⊆ ⋃₀ 𝒱 := by
      intro y _
      obtain ⟨U, hU, hyU⟩ := h𝒰cov y.2
      exact Set.mem_sUnion.mpr ⟨(Subtype.val : B → X) ⁻¹' U, ⟨U, hU, rfl⟩, hyU⟩
    obtain ⟨𝒢, h𝒢_sub, h𝒢_fin, h𝒢_C, h𝒢_cov⟩ := hB.out 𝒱 h𝒱o h𝒱cov
    let f : 𝒢 → Set X := fun V ↦ Classical.choose (h𝒢_sub V.2)
    have hf_spec : ∀ V : 𝒢, f V ∈ 𝒰 ∧ (Subtype.val : B → X) ⁻¹' f V = V.1 :=
      fun V ↦ Classical.choose_spec (h𝒢_sub V.2)
    refine ⟨Set.range f, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨V, rfl⟩
      exact (hf_spec V).1
    · have := h𝒢_fin.to_subtype
      exact Set.finite_range f
    · rintro _ ⟨V, rfl⟩
      rw [(hf_spec V).2]
      exact h𝒢_C V.1 V.2
    · intro x hx
      obtain ⟨V, hV, hxV⟩ := h𝒢_cov (Set.mem_univ (⟨x, hx⟩ : B))
      refine Set.mem_sUnion.mpr ⟨f ⟨V, hV⟩, ⟨⟨V, hV⟩, rfl⟩, ?_⟩
      change (⟨x, hx⟩ : B) ∈ (Subtype.val : B → X) ⁻¹' f ⟨V, hV⟩
      rw [(hf_spec ⟨V, hV⟩).2]
      exact hxV

/-- Ambient-open-cover $C$-compactness of $B \subseteq X$ is equivalent to `IsCCompact B`. -/
theorem isCCompactSubset_iff_isCCompact {X : Type*} [TopologicalSpace X] {B : Set X} :
    IsCCompactSubset B ↔ IsCCompact B :=
  isCCompactSubset_iff_cCompactSpace_subtype.trans isCCompact_iff.symm

/-- Counterexample showing that $C$-continuity alone (without surjectivity) does not force the
codomain of a $C$-compact space to be compact: the constant map `fun _ : Unit ↦ (0 : ℝ)` is
$C$-continuous, `Unit` is $C$-compact, and $\mathbb{R}$ is not compact. -/
theorem constZeroUnitToReal_cContinuous_cCompactSpace_not_compactSpace :
    CContinuous (fun _ : Unit ↦ (0 : ℝ)) ∧ CCompactSpace Unit ∧ ¬ CompactSpace ℝ := by
  refine ⟨?_, ?_, ?_⟩
  · intro U hU
    exact isCOpen_of_countable (continuous_const.isOpen_preimage U hU)
  · have : FCompactSpace Unit := fCompactSpace_of_finite
    exact cCompactSpace_of_fCompactSpace Unit
  · exact not_compactSpace_iff.mpr inferInstance

/-- Disproof of Theorem 44 of `arXiv:2305.03166`: a $C$-continuous map from a $C$-compact
space $X$ to a topological space $Y$ need not make $Y$ compact when $h$ is not surjective
(witnessed by `fun _ : Unit ↦ (0 : ℝ)`). -/
theorem not_compactSpace_of_cContinuous_cCompactSpace :
    ¬ (∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (h : X → Y),
      CContinuous h → CCompactSpace X → CompactSpace Y) := by
  intro h
  obtain ⟨hc, hcomp, hnot⟩ := constZeroUnitToReal_cContinuous_cCompactSpace_not_compactSpace
  exact hnot (h Unit ℝ (fun _ : Unit ↦ (0 : ℝ)) hc hcomp)

/-- Non-vacuity witness for the hypotheses of Theorem 44: `id : Bool → Bool` is
$C$-continuous from a $C$-compact space `Bool`, and `Bool` is compact. -/
theorem exists_cContinuous_cCompactSpace_witness :
    ∃ (h : Bool → Bool), CContinuous h ∧ CCompactSpace Bool ∧ CompactSpace Bool :=
  have : FCompactSpace Bool := fCompactSpace_of_finite
  ⟨id, cContinuous_id_of_discreteTopology, cCompactSpace_of_fCompactSpace Bool, inferInstance⟩

/-- The image of a $C$-compact space under a $C$-continuous map is compact. -/
theorem isCompact_range_of_cContinuous_cCompactSpace {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {h : X → Y} (hh : CContinuous h) [CCompactSpace X] :
    IsCompact (Set.range h) :=
  hh.isCompact_range

/-- Surjective $C$-continuous images of $C$-compact spaces are compact. -/
theorem compactSpace_of_cContinuous_surjective_cCompactSpace {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {h : X → Y} (hh : CContinuous h) (hsurj : Function.Surjective h)
    [CCompactSpace X] : CompactSpace Y :=
  hh.compactSpace hsurj

/-- Surjective $F$-continuous $F$-open images of $F$-compact spaces are $C$-compact. -/
theorem cCompactSpace_of_fContinuous_isFOpenMap_surjective {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {h : X → Y} (hh : FContinuous h) (hopen : IsFOpenMap h)
    (hsurj : Function.Surjective h) [FCompactSpace X] : CCompactSpace Y :=
  hh.cCompactSpace hopen hsurj

/-- Surjective $C$-continuous $C$-open maps preserve the $C$-Lindelöf property. -/
theorem cLindelofSpace_of_cContinuous_isCOpenMap_surjective {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {h : X → Y} (hh : CContinuous h) (hopen : IsCOpenMap h)
    (hsurj : Function.Surjective h) [CLindelofSpace X] : CLindelofSpace Y :=
  hh.cLindelofSpace hopen hsurj

/-- Surjective $C$-continuous $C$-open maps preserve $C$-countable compactness. -/
theorem cCountablyCompactSpace_of_cContinuous_isCOpenMap_surjective {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {h : X → Y} (hh : CContinuous h)
    (hopen : IsCOpenMap h) (hsurj : Function.Surjective h) [CCountablyCompactSpace X] :
    CCountablyCompactSpace Y :=
  hh.cCountablyCompactSpace hopen hsurj

/-- Surjective $F$-continuous $F$-open images of $F$-Lindelöf spaces are $C$-Lindelöf. -/
theorem cLindelofSpace_of_fContinuous_isFOpenMap_surjective {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {h : X → Y} (hh : FContinuous h) (hopen : IsFOpenMap h)
    (hsurj : Function.Surjective h) [FLindelofSpace X] : CLindelofSpace Y :=
  hh.cLindelofSpace hopen hsurj

/-- Surjective $F$-continuous $F$-open images of $F$-countably compact spaces are $C$-countably
compact. -/
theorem cCountablyCompactSpace_of_fContinuous_isFOpenMap_surjective {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {h : X → Y} (hh : FContinuous h)
    (hopen : IsFOpenMap h) (hsurj : Function.Surjective h) [FCountablyCompactSpace X] :
    CCountablyCompactSpace Y :=
  hh.cCountablyCompactSpace hopen hsurj

/-- Surjective $C$-continuous images of $C$-Lindelöf spaces are Lindelöf. -/
theorem lindelofSpace_of_cContinuous_surjective {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {h : X → Y} (hh : CContinuous h) (hsurj : Function.Surjective h)
    [CLindelofSpace X] : LindelofSpace Y :=
  hh.lindelofSpace hsurj

/-- Surjective $C$-continuous images of $C$-countably compact spaces are countably compact. -/
theorem countablyCompactSpace_of_cContinuous_surjective {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {h : X → Y} (hh : CContinuous h) (hsurj : Function.Surjective h)
    [CCountablyCompactSpace X] : CountablyCompactSpace Y :=
  hh.countablyCompactSpace hsurj

end CompactnessAndPreservation

section OverlappingInterval

/-! ### Overlapping interval topology on $[-1, 1]$ -/

/-- Subbasis for the overlapping interval topology on $[-1, 1]$, consisting of sets
$[-1, b) \cap [-1, 1]$ for $b > 0$ and $(a, 1] \cap [-1, 1]$ for $a < 0$. -/
def overlappingIntervalSubbasis : Set (Set (Set.Icc (-1 : ℝ) 1)) :=
  {S | (∃ b : ℝ, 0 < b ∧ S = {x : Set.Icc (-1 : ℝ) 1 | (x : ℝ) < b}) ∨
    (∃ a : ℝ, a < 0 ∧ S = {x : Set.Icc (-1 : ℝ) 1 | a < (x : ℝ)})}

/-- Explicit equational unfolding of `overlappingIntervalSubbasis`. -/
lemma overlappingIntervalSubbasis_def :
    overlappingIntervalSubbasis =
      {S : Set (Set.Icc (-1 : ℝ) 1) |
        (∃ b : ℝ, 0 < b ∧ S = {x : Set.Icc (-1 : ℝ) 1 | (x : ℝ) < b}) ∨
          (∃ a : ℝ, a < 0 ∧ S = {x : Set.Icc (-1 : ℝ) 1 | a < (x : ℝ)})} := rfl

/-- Membership characterization of `overlappingIntervalSubbasis`. -/
@[simp, grind =]
lemma mem_overlappingIntervalSubbasis_iff {S : Set (Set.Icc (-1 : ℝ) 1)} :
    S ∈ overlappingIntervalSubbasis ↔
      (∃ b : ℝ, 0 < b ∧ S = {x : Set.Icc (-1 : ℝ) 1 | (x : ℝ) < b}) ∨
        (∃ a : ℝ, a < 0 ∧ S = {x : Set.Icc (-1 : ℝ) 1 | a < (x : ℝ)}) := Iff.rfl

/-- The overlapping interval topology on $[-1, 1]$ generated by
`overlappingIntervalSubbasis`. -/
@[instance_reducible]
def overlappingIntervalTopology : TopologicalSpace (Set.Icc (-1 : ℝ) 1) :=
  TopologicalSpace.generateFrom overlappingIntervalSubbasis

/-- Explicit equational unfolding of `overlappingIntervalTopology`. -/
lemma overlappingIntervalTopology_def :
    overlappingIntervalTopology = TopologicalSpace.generateFrom overlappingIntervalSubbasis := rfl

/-- The interval $[-1, 1]$ equipped with the overlapping interval topology. -/
abbrev OverlappingIntervalSpace := WithTopology (Set.Icc (-1 : ℝ) 1) overlappingIntervalTopology

private lemma isOpen_overlappingInterval_iff {U : Set OverlappingIntervalSpace} :
    IsOpen U ↔
      TopologicalSpace.GenerateOpen overlappingIntervalSubbasis
        (WithTopology.toTopology overlappingIntervalTopology ⁻¹' U) := Iff.rfl

/-- For any $b > 0$, the set $\{x \in [-1, 1] \mid x < b\}$ is open in
`OverlappingIntervalSpace`. -/
theorem isOpen_overlapping_Ico_neg_one (b : ℝ) (hb : 0 < b) :
    IsOpen {x : OverlappingIntervalSpace |
      ((WithTopology.ofTopology x : Set.Icc (-1 : ℝ) 1) : ℝ) < b} := by
  rw [isOpen_overlappingInterval_iff]
  exact TopologicalSpace.GenerateOpen.basic _ (mem_overlappingIntervalSubbasis_iff.mpr
    (Or.inl ⟨b, hb, rfl⟩))

/-- For any $a < 0$, the set $\{x \in [-1, 1] \mid a < x\}$ is open in
`OverlappingIntervalSpace`. -/
theorem isOpen_overlapping_Ioc_one (a : ℝ) (ha : a < 0) :
    IsOpen {x : OverlappingIntervalSpace |
      a < ((WithTopology.ofTopology x : Set.Icc (-1 : ℝ) 1) : ℝ)} := by
  rw [isOpen_overlappingInterval_iff]
  exact TopologicalSpace.GenerateOpen.basic _ (mem_overlappingIntervalSubbasis_iff.mpr
    (Or.inr ⟨a, ha, rfl⟩))

private lemma zero_mem_of_generateOpen_nonempty {V : Set (Set.Icc (-1 : ℝ) 1)}
    (hV : TopologicalSpace.GenerateOpen overlappingIntervalSubbasis V) (hne : V.Nonempty) :
    (⟨0, neg_nonpos.mpr zero_le_one, zero_le_one⟩ : Set.Icc (-1 : ℝ) 1) ∈ V := by
  induction hV with
  | basic s hs =>
    rcases mem_overlappingIntervalSubbasis_iff.mp hs with ⟨b, hb, rfl⟩ | ⟨a, ha, rfl⟩
    · exact hb
    · exact ha
  | univ => exact Set.mem_univ _
  | inter s t _ _ ihs iht =>
    obtain ⟨x, hxs, hxt⟩ := hne
    exact ⟨ihs ⟨x, hxs⟩, iht ⟨x, hxt⟩⟩
  | sUnion S _ ih =>
    obtain ⟨x, s, hsS, hxs⟩ := hne
    exact Set.mem_sUnion_of_mem (ih s hsS ⟨x, hxs⟩) hsS

/-- Every nonempty open set in `OverlappingIntervalSpace` contains $0$. -/
theorem zero_mem_of_isOpen_nonempty_overlapping {U : Set OverlappingIntervalSpace}
    (hU : IsOpen U) (hne : U.Nonempty) :
    WithTopology.toTopology overlappingIntervalTopology
      ⟨0, neg_nonpos.mpr zero_le_one, zero_le_one⟩ ∈ U := by
  rw [isOpen_overlappingInterval_iff] at hU
  obtain ⟨x, hx⟩ := hne
  have hne' : (WithTopology.toTopology overlappingIntervalTopology ⁻¹' U).Nonempty :=
    ⟨WithTopology.ofTopology x, by simpa only [Set.mem_preimage,
      WithTopology.toTopology_ofTopology] using hx⟩
  exact zero_mem_of_generateOpen_nonempty hU hne'

private lemma Icc_neg_one_zero_subset_of_generateOpen {V : Set (Set.Icc (-1 : ℝ) 1)}
    (hV : TopologicalSpace.GenerateOpen overlappingIntervalSubbasis V)
    (hneg : (⟨-1, le_rfl, neg_le_self zero_le_one⟩ : Set.Icc (-1 : ℝ) 1) ∈ V)
    {y : Set.Icc (-1 : ℝ) 1} (hy : (y : ℝ) ≤ 0) : y ∈ V := by
  induction hV with
  | basic s hs =>
    rcases mem_overlappingIntervalSubbasis_iff.mp hs with ⟨b, hb, rfl⟩ | ⟨a, ha, rfl⟩
    · exact lt_of_le_of_lt hy hb
    · have ha1 : a < -1 := hneg
      exact lt_of_lt_of_le ha1 y.2.1
  | univ => exact Set.mem_univ _
  | inter s t _ _ ihs iht => exact ⟨ihs hneg.1, iht hneg.2⟩
  | sUnion S _ ih =>
    obtain ⟨s, hsS, hns⟩ := hneg
    exact Set.mem_sUnion_of_mem (ih s hsS hns) hsS

/-- Every open set in `OverlappingIntervalSpace` containing $-1$ contains all of $[-1, 0]$. -/
theorem Icc_neg_one_zero_subset_of_isOpen_neg_one_mem {U : Set OverlappingIntervalSpace}
    (hU : IsOpen U)
    (hneg :
      WithTopology.toTopology overlappingIntervalTopology
        ⟨-1, le_rfl, neg_le_self zero_le_one⟩ ∈ U) :
    {x : OverlappingIntervalSpace |
      ((WithTopology.ofTopology x : Set.Icc (-1 : ℝ) 1) : ℝ) ∈ Set.Icc (-1 : ℝ) 0} ⊆ U := by
  rw [isOpen_overlappingInterval_iff] at hU
  intro x hx
  have hmem :
      WithTopology.ofTopology x ∈
        WithTopology.toTopology overlappingIntervalTopology ⁻¹' U :=
    Icc_neg_one_zero_subset_of_generateOpen hU hneg hx.2
  simpa only [Set.mem_preimage, WithTopology.toTopology_ofTopology] using hmem

private lemma Icc_zero_one_subset_of_generateOpen {V : Set (Set.Icc (-1 : ℝ) 1)}
    (hV : TopologicalSpace.GenerateOpen overlappingIntervalSubbasis V)
    (hpos : (⟨1, neg_le_self zero_le_one, le_rfl⟩ : Set.Icc (-1 : ℝ) 1) ∈ V)
    {y : Set.Icc (-1 : ℝ) 1} (hy : 0 ≤ (y : ℝ)) : y ∈ V := by
  induction hV with
  | basic s hs =>
    rcases mem_overlappingIntervalSubbasis_iff.mp hs with ⟨b, hb, rfl⟩ | ⟨a, ha, rfl⟩
    · have hb1 : 1 < b := hpos
      exact lt_of_le_of_lt y.2.2 hb1
    · exact lt_of_lt_of_le ha hy
  | univ => exact Set.mem_univ _
  | inter s t _ _ ihs iht => exact ⟨ihs hpos.1, iht hpos.2⟩
  | sUnion S _ ih =>
    obtain ⟨s, hsS, hps⟩ := hpos
    exact Set.mem_sUnion_of_mem (ih s hsS hps) hsS

/-- Every open set in `OverlappingIntervalSpace` containing $1$ contains all of $[0, 1]$. -/
theorem Icc_zero_one_subset_of_isOpen_one_mem {U : Set OverlappingIntervalSpace}
    (hU : IsOpen U)
    (hpos :
      WithTopology.toTopology overlappingIntervalTopology
        ⟨1, neg_le_self zero_le_one, le_rfl⟩ ∈ U) :
    {x : OverlappingIntervalSpace |
      ((WithTopology.ofTopology x : Set.Icc (-1 : ℝ) 1) : ℝ) ∈ Set.Icc (0 : ℝ) 1} ⊆ U := by
  rw [isOpen_overlappingInterval_iff] at hU
  intro x hx
  have hmem :
      WithTopology.ofTopology x ∈
        WithTopology.toTopology overlappingIntervalTopology ⁻¹' U :=
    Icc_zero_one_subset_of_generateOpen hU hpos hx.1
  simpa only [Set.mem_preimage, WithTopology.toTopology_ofTopology] using hmem

/-- `OverlappingIntervalSpace` is compact: any two cover members containing $-1$ and $1$ cover
the entire space. -/
theorem compactSpace_overlappingInterval : CompactSpace OverlappingIntervalSpace := by
  classical
  refine isCompact_univ_iff.mp <| isCompact_of_finite_subcover fun {ι} U hUo hcov ↦ ?_
  obtain ⟨i₁, hi₁⟩ := Set.mem_iUnion.mp (hcov (Set.mem_univ
    (WithTopology.toTopology overlappingIntervalTopology
      ⟨-1, le_rfl, neg_le_self zero_le_one⟩)))
  obtain ⟨i₂, hi₂⟩ := Set.mem_iUnion.mp (hcov (Set.mem_univ
    (WithTopology.toTopology overlappingIntervalTopology
      ⟨1, neg_le_self zero_le_one, le_rfl⟩)))
  refine ⟨{i₁, i₂}, fun x _ ↦ ?_⟩
  rcases le_total ((WithTopology.ofTopology x : Set.Icc (-1 : ℝ) 1) : ℝ) 0 with hx0 | hx0
  · refine Set.mem_iUnion₂.mpr ⟨i₁, by simp, ?_⟩
    exact Icc_neg_one_zero_subset_of_isOpen_neg_one_mem (hUo i₁) hi₁
      ⟨(WithTopology.ofTopology x).2.1, hx0⟩
  · refine Set.mem_iUnion₂.mpr ⟨i₂, by simp, ?_⟩
    exact Icc_zero_one_subset_of_isOpen_one_mem (hUo i₂) hi₂
      ⟨hx0, (WithTopology.ofTopology x).2.2⟩

/-- The open subset $[-1, 1/2)$ of `OverlappingIntervalSpace`. -/
def overlappingHalfLeft : Set OverlappingIntervalSpace :=
  {x | ((WithTopology.ofTopology x : Set.Icc (-1 : ℝ) 1) : ℝ) < 1 / 2}

/-- Explicit equational unfolding of `overlappingHalfLeft`. -/
lemma overlappingHalfLeft_def :
    overlappingHalfLeft =
      {x : OverlappingIntervalSpace |
        ((WithTopology.ofTopology x : Set.Icc (-1 : ℝ) 1) : ℝ) < 1 / 2} := rfl

/-- Membership characterization of `overlappingHalfLeft`. -/
@[simp, grind =]
lemma mem_overlappingHalfLeft_iff {x : OverlappingIntervalSpace} :
    x ∈ overlappingHalfLeft ↔
      ((WithTopology.ofTopology x : Set.Icc (-1 : ℝ) 1) : ℝ) < 1 / 2 := Iff.rfl

/-- The open subset $(-1/2, 1]$ of `OverlappingIntervalSpace`. -/
def overlappingHalfRight : Set OverlappingIntervalSpace :=
  {x | (-1 / 2 : ℝ) < ((WithTopology.ofTopology x : Set.Icc (-1 : ℝ) 1) : ℝ)}

/-- Explicit equational unfolding of `overlappingHalfRight`. -/
lemma overlappingHalfRight_def :
    overlappingHalfRight =
      {x : OverlappingIntervalSpace |
        (-1 / 2 : ℝ) < ((WithTopology.ofTopology x : Set.Icc (-1 : ℝ) 1) : ℝ)} := rfl

/-- Membership characterization of `overlappingHalfRight`. -/
@[simp, grind =]
lemma mem_overlappingHalfRight_iff {x : OverlappingIntervalSpace} :
    x ∈ overlappingHalfRight ↔
      (-1 / 2 : ℝ) < ((WithTopology.ofTopology x : Set.Icc (-1 : ℝ) 1) : ℝ) := Iff.rfl

/-- Both $[-1, 1/2)$ and $(-1/2, 1]$ are dense in `OverlappingIntervalSpace`. -/
theorem closure_overlapping_half_sets :
    closure overlappingHalfLeft = Set.univ ∧ closure overlappingHalfRight = Set.univ := by
  let x₀ : OverlappingIntervalSpace :=
    WithTopology.toTopology overlappingIntervalTopology ⟨0, neg_nonpos.mpr zero_le_one, zero_le_one⟩
  have hx₀_left : x₀ ∈ overlappingHalfLeft := by
    rw [mem_overlappingHalfLeft_iff, WithTopology.ofTopology_toTopology]
    norm_num
  have hx₀_right : x₀ ∈ overlappingHalfRight := by
    rw [mem_overlappingHalfRight_iff, WithTopology.ofTopology_toTopology]
    norm_num
  refine ⟨Set.eq_univ_iff_forall.mpr fun x ↦ mem_closure_iff.mpr fun V hV hxV ↦ ?_,
    Set.eq_univ_iff_forall.mpr fun x ↦ mem_closure_iff.mpr fun V hV hxV ↦ ?_⟩
  · exact ⟨x₀, zero_mem_of_isOpen_nonempty_overlapping hV ⟨x, hxV⟩, hx₀_left⟩
  · exact ⟨x₀, zero_mem_of_isOpen_nonempty_overlapping hV ⟨x, hxV⟩, hx₀_right⟩

/-- In `OverlappingIntervalSpace`, $[-1, 1/2)$ is not $C$-open because its frontier $[1/2, 1]$
is uncountable. -/
theorem not_isCOpen_overlappingHalfLeft : ¬ IsCOpen overlappingHalfLeft := by
  intro h
  have hcnt : overlappingHalfLeftᶜ.Countable := by
    simpa only [isCOpen_iff, closure_overlapping_half_sets.1, ← Set.compl_eq_univ_sdiff] using h.2
  have hinj := WithTopology.toTopology_injective overlappingIntervalTopology
  have himg :
      (Subtype.val ''
        (WithTopology.toTopology overlappingIntervalTopology ⁻¹' overlappingHalfLeftᶜ)).Countable :=
    (hcnt.preimage hinj).image _
  have heq :
      Subtype.val ''
        (WithTopology.toTopology overlappingIntervalTopology ⁻¹' overlappingHalfLeftᶜ) =
        Set.Icc (1 / 2 : ℝ) 1 := by
    ext r
    simp only [Set.mem_image, Set.mem_preimage, Set.mem_compl_iff, mem_overlappingHalfLeft_iff,
      Subtype.exists, Set.mem_Icc, not_lt]
    constructor
    · rintro ⟨y, ⟨_, hy1⟩, hy2, rfl⟩
      exact ⟨hy2, hy1⟩
    · rintro ⟨hr1, hr2⟩
      exact ⟨r, ⟨by linarith, hr2⟩, hr1, rfl⟩
  rw [heq, Cardinal.Real.Icc_countable_iff] at himg
  norm_num at himg

/-- In `OverlappingIntervalSpace`, $(-1/2, 1]$ is not $C$-open because its frontier $[-1, -1/2]$
is uncountable. -/
theorem not_isCOpen_overlappingHalfRight : ¬ IsCOpen overlappingHalfRight := by
  intro h
  have hcnt : overlappingHalfRightᶜ.Countable := by
    simpa only [isCOpen_iff, closure_overlapping_half_sets.2, ← Set.compl_eq_univ_sdiff] using h.2
  have hinj := WithTopology.toTopology_injective overlappingIntervalTopology
  have himg :
      (Subtype.val ''
        (WithTopology.toTopology overlappingIntervalTopology ⁻¹'
          overlappingHalfRightᶜ)).Countable :=
    (hcnt.preimage hinj).image _
  have heq :
      Subtype.val ''
        (WithTopology.toTopology overlappingIntervalTopology ⁻¹' overlappingHalfRightᶜ) =
        Set.Icc (-1 : ℝ) (-1 / 2) := by
    ext r
    simp only [Set.mem_image, Set.mem_preimage, Set.mem_compl_iff, mem_overlappingHalfRight_iff,
      Subtype.exists, Set.mem_Icc, not_lt]
    constructor
    · rintro ⟨y, ⟨hy1, _⟩, hy2, rfl⟩
      exact ⟨hy1, hy2⟩
    · rintro ⟨hr1, hr2⟩
      exact ⟨r, ⟨hr1, by linarith⟩, hr2, rfl⟩
  rw [heq, Cardinal.Real.Icc_countable_iff] at himg
  norm_num at himg

/-- `OverlappingIntervalSpace` is not $C$-compact, as the open cover $\{[-1, 1/2), (-1/2, 1]\}$
contains no $C$-open sets and hence admits no finite $C$-open subcover. -/
theorem not_cCompactSpace_overlappingInterval : ¬ CCompactSpace OverlappingIntervalSpace := by
  intro hC
  let 𝒰 : Set (Set OverlappingIntervalSpace) := {overlappingHalfLeft, overlappingHalfRight}
  have hUo : ∀ U ∈ 𝒰, IsOpen U := by
    rintro U (rfl | rfl)
    · exact isOpen_overlapping_Ico_neg_one (1 / 2) (by norm_num)
    · exact isOpen_overlapping_Ioc_one (-1 / 2) (by norm_num)
  have hcov : Set.univ ⊆ ⋃₀ 𝒰 := by
    intro x _
    by_cases hx : ((WithTopology.ofTopology x : Set.Icc (-1 : ℝ) 1) : ℝ) < 1 / 2
    · exact Set.mem_sUnion.mpr ⟨overlappingHalfLeft, Or.inl rfl, hx⟩
    · refine Set.mem_sUnion.mpr ⟨overlappingHalfRight, Or.inr rfl, ?_⟩
      rw [mem_overlappingHalfRight_iff]
      linarith [not_lt.mp hx]
  obtain ⟨ℱ, hℱ_sub, _, hℱ_C, hℱ_cov⟩ := hC.out 𝒰 hUo hcov
  have hx₀ :
      WithTopology.toTopology overlappingIntervalTopology
        ⟨0, neg_nonpos.mpr zero_le_one, zero_le_one⟩ ∈ ⋃₀ ℱ :=
    hℱ_cov (Set.mem_univ _)
  obtain ⟨U, hUℱ, _⟩ := Set.mem_sUnion.mp hx₀
  rcases hℱ_sub hUℱ with rfl | rfl
  · exact not_isCOpen_overlappingHalfLeft (hℱ_C _ hUℱ)
  · exact not_isCOpen_overlappingHalfRight (hℱ_C _ hUℱ)

/-- `OverlappingIntervalSpace` is not $F$-compact. -/
theorem not_fCompactSpace_overlappingInterval : ¬ FCompactSpace OverlappingIntervalSpace := by
  intro hF
  exact not_cCompactSpace_overlappingInterval
    (cCompactSpace_of_fCompactSpace OverlappingIntervalSpace)

/-- In `OverlappingIntervalSpace`, every open interval $(a, b) \cap [-1, 1]$ with $a < 0 < b$ is
open. -/
theorem isOpen_overlapping_Ioo_of_neg_lt_pos {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    IsOpen {x : OverlappingIntervalSpace |
      a < ((WithTopology.ofTopology x : Set.Icc (-1 : ℝ) 1) : ℝ) ∧
        ((WithTopology.ofTopology x : Set.Icc (-1 : ℝ) 1) : ℝ) < b} :=
  (isOpen_overlapping_Ioc_one a ha).inter (isOpen_overlapping_Ico_neg_one b hb)

/-- In `OverlappingIntervalSpace`, the nonempty interval $(1/4, 1/2)$ is not open because it
does not contain $0$. -/
theorem not_isOpen_overlapping_Ioo_quarter_half :
    ¬ IsOpen {x : OverlappingIntervalSpace |
      (1 / 4 : ℝ) < ((WithTopology.ofTopology x : Set.Icc (-1 : ℝ) 1) : ℝ) ∧
        ((WithTopology.ofTopology x : Set.Icc (-1 : ℝ) 1) : ℝ) < 1 / 2} := by
  intro hopen
  have hne :
      {x : OverlappingIntervalSpace |
        (1 / 4 : ℝ) < ((WithTopology.ofTopology x : Set.Icc (-1 : ℝ) 1) : ℝ) ∧
          ((WithTopology.ofTopology x : Set.Icc (-1 : ℝ) 1) : ℝ) < 1 / 2}.Nonempty := by
    refine ⟨WithTopology.toTopology overlappingIntervalTopology ⟨3 / 8, by norm_num, by norm_num⟩,
      ?_⟩
    simp only [Set.mem_ofPred_eq]
    norm_num
  have h0 := zero_mem_of_isOpen_nonempty_overlapping hopen hne
  simp only [Set.mem_ofPred_eq] at h0
  linarith [h0.1]

end OverlappingInterval

end Papers.arxiv_2305_03166
