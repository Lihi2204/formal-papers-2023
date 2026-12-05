module

/- Source paper attribution (adapted work):
   Adapted from: Abha Tripathi, S. P. Tiwari, and Sutapa Mahato, "F-transforms determined by
   overlap and grouping maps over a complete lattice", arXiv:2301.12894,
   https://arxiv.org/abs/2301.12894. Copyright (c) 2022 Abha Tripathi, S. P. Tiwari, and
   Sutapa Mahato, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/;
   legalcode: https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from the
   source preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2301_12894.EightElemLattice

import Mathlib.Tactic.FinCases

/-!
# Direct $F$-Transforms Determined by Overlap and Grouping Maps

This module formalizes Section 3 of Tripathi, Tiwari, and Mahato, *F-transforms determined by
overlap and grouping maps over a complete lattice* (`arXiv:2301.12894`), covering:

- $L$-fuzzy partitions (`LFuzzyPartition`, Definition 3.1), their canonical surjective index maps
  (`LFuzzyPartition.indexMap`), and concrete finite and unit-interval partition instances.
- The four direct $F$-transform operators over a complete lattice (`directUpperOverlapComp`,
  `directLowerGroupingComp`, `directUpperCoResidComp`, `directLowerResidComp`, Definition 3.2),
  along with their map-level wrappers (`directUpperOverlapMap`, etc.).
- Duality relations (`directUpperOverlap_eq_neg_directLowerGrouping_neg`,
  `directUpperCoResid_eq_neg_directLowerResid_neg`, Propositions 3.1–3.2), implicator-mediated
  cross-duality identities (Propositions 3.3–3.4, plus a counterexample to the literal inner
  `I_η` notation in Proposition 3.4(ii)–(iii)), and induced-negator dualities (Propositions
  3.5–3.6).
- Monotonicity in partitions and fuzzy sets, core bounds, equivariance under `EP` maps, join/meet
  preservation, constant-function formulas, and least/greatest-element characterizations
  (Propositions 3.7–3.17 and Corollaries 3.1–3.2), plus `[0, 1]` specializations (Remark 3.1) and
  the eight-element lattice calculation (Example 3.1).

## Main declarations

- `LFuzzyPartition`, `LFuzzyPartition.indexMap`, `LFuzzyPartition.surjective_indexMap`
- `directUpperOverlapComp`, `directLowerGroupingComp`, `directUpperCoResidComp`,
  `directLowerResidComp`, `directUpperOverlapMap`, `directLowerGroupingMap`,
  `directUpperCoResidMap`, `directLowerResidMap`
- `EightElemLattice`: Figure 1's eight-element complete lattice and Example 3.1 verification
- Propositions 3.1–3.17 and Corollaries 3.1–3.2 (`directUpperOverlap_*`, `directLowerGrouping_*`,
  `directUpperCoResid_*`, `directLowerResid_*`)

## Source correspondence

From `main.tex` (Section 3):

- Definition 3.1: `LFuzzyPartition`, `LFuzzyPartition.indexMap`,
  `LFuzzyPartition.surjective_indexMap`.
- Definition 3.2: `directUpperOverlapComp`, `directLowerGroupingComp`,
  `directUpperCoResidComp`, `directLowerResidComp`, `directUpperOverlapMap`,
  `directLowerGroupingMap`, `directUpperCoResidMap`, `directLowerResidMap`.
- Example 3.1 & Figure 1: `EightElemLattice`,
  `example31_transforms`.
- Remark 3.1: `unitInterval_direct_transforms_godel_standard`,
  `unitInterval_direct_transforms_godel`, `unitInterval_direct_transforms_tnorm_snorm`.
- Propositions 3.1–3.17 and Corollaries 3.1–3.2 (`\label{p32a}`–`\label{3.4}`).

## Formalization Notes

- Example 3.1: prints `F^{\downarrow,\eta_M}_2[f] = r`,
  `F^{\uparrow,\mathcal{I}_{\eta_M}}_1[f] = u`, and `F^{\uparrow,\mathcal{I}_{\eta_M}}_2[f] = r`;
  the exact lattice values are `p`, `q`, and `u`, respectively.
- Proposition 3.4(ii)–(iii): prints `I_η` in the inner argument instead of `I_θ` (and omits the
  standing `EP` and double-residuation assumptions from the preceding paragraph); refuted on
  `Prop` (`not_prop34_ii_literal`, `not_prop34_iii_literal`) and proved with `I_θ` inside.
-/

@[expose] public section

namespace Papers.arxiv_2301_12894

open FuzzySet

section LFuzzyPartitions

/-- An **$L$-fuzzy partition** `P` of `X` indexed by `J` is a family `j ↦ P j` of normal
$L$-fuzzy sets whose crisp cores `{x | P j x = ⊤}` partition `X` (nonempty, pairwise disjoint,
and covering `X`). -/
@[ext]
structure LFuzzyPartition (L X J : Type*) [CompleteLattice L] where
  /-- Indexed family of $L$-fuzzy sets forming the partition. -/
  part : J → LFuzzySet L X
  /-- Each component $L$-fuzzy set is normal (`core` is nonempty). -/
  normal' : ∀ j : J, (part j).IsNormal
  /-- Distinct indices have disjoint cores. -/
  pairwise_disjoint' : Pairwise fun i j : J ↦ Disjoint (part i).core (part j).core
  /-- The cores cover the entire universe `X`. -/
  iUnion_core' : (⋃ j : J, (part j).core) = Set.univ

namespace LFuzzyPartition

variable {L X J : Type*} [CompleteLattice L]

/-- Coercion of `LFuzzyPartition L X J` to `J → LFuzzySet L X`. -/
instance instCoeFun : CoeFun (LFuzzyPartition L X J) (fun _ ↦ J → LFuzzySet L X) where
  coe := part

/-- Each part `P j` of an $L$-fuzzy partition is normal (`core` is nonempty). -/
lemma normal (P : LFuzzyPartition L X J) (j : J) : (P j).IsNormal := P.normal' j

/-- Distinct parts have disjoint cores. -/
lemma pairwise_disjoint (P : LFuzzyPartition L X J) :
    Pairwise fun i j : J ↦ Disjoint (P i).core (P j).core := P.pairwise_disjoint'

/-- The cores of all parts cover `X`. -/
lemma iUnion_core (P : LFuzzyPartition L X J) : (⋃ j : J, (P j).core) = Set.univ := P.iUnion_core'

/-- Every point `x : X` belongs to the core of at least one part `P j`. -/
lemma exists_mem_core (P : LFuzzyPartition L X J) (x : X) : ∃ j : J, x ∈ (P j).core := by
  have hx : x ∈ ⋃ j : J, (P j).core := P.iUnion_core ▸ Set.mem_univ x
  exact Set.mem_iUnion.mp hx

/-- Unique index `j : J` with `x ∈ (P j).core` whenever `x ∈ (P j).core` and `x ∈ (P j').core`. -/
lemma eq_of_mem_core (P : LFuzzyPartition L X J) {x : X} {j j' : J}
    (hj : x ∈ (P j).core) (hj' : x ∈ (P j').core) : j = j' := by
  by_contra hne
  exact Set.disjoint_left.mp (P.pairwise_disjoint hne) hj hj'

/-- The canonical index map `k : X → J` sending each `x` to the unique `j` with
`x ∈ core (P j)`. -/
noncomputable def indexMap (P : LFuzzyPartition L X J) (x : X) : J :=
  (P.exists_mem_core x).choose

/-- Definitional specification of `LFuzzyPartition.indexMap`: `x ∈ core (P (P.indexMap x))`. -/
lemma mem_core_indexMap (P : LFuzzyPartition L X J) (x : X) :
    x ∈ (P (P.indexMap x)).core :=
  (P.exists_mem_core x).choose_spec

/-- Equivalence characterizing `LFuzzyPartition.indexMap`:
`x ∈ core (P j) ↔ P.indexMap x = j`. -/
lemma mem_core_iff_indexMap_eq (P : LFuzzyPartition L X J) {x : X} {j : J} :
    x ∈ (P j).core ↔ P.indexMap x = j :=
  ⟨fun hx ↦ P.eq_of_mem_core (P.mem_core_indexMap x) hx,
   fun heq ↦ heq ▸ P.mem_core_indexMap x⟩

/-- The canonical index map `P.indexMap : X → J` is surjective. -/
theorem surjective_indexMap (P : LFuzzyPartition L X J) : Function.Surjective P.indexMap := by
  intro j
  obtain ⟨x, hx⟩ := P.normal j
  exact ⟨x, (P.mem_core_iff_indexMap_eq).mp hx⟩

/-- Every $L$-fuzzy partition over a nonempty set `X` has a nonempty index set `J`. -/
lemma nonempty_index [Nonempty X] (P : LFuzzyPartition L X J) : Nonempty J := by
  obtain ⟨x⟩ := ‹Nonempty X›
  exact ⟨P.indexMap x⟩

/-- Singleton crisp partition on `X` indexed by `Unit`. -/
def trivialPartition (X : Type*) [Nonempty X] : LFuzzyPartition L X Unit where
  part _ := LFuzzySet.const ⊤
  normal' _ := let ⟨x₀⟩ := ‹Nonempty X›; ⟨x₀, rfl⟩
  pairwise_disjoint' i j hij := False.elim (hij (Subsingleton.elim i j))
  iUnion_core' := Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ⟨(), rfl⟩

/-- Discrete crisp partition `{1_{x} : x ∈ X}` on `X` indexed by `X` (when `⊥ ≠ ⊤` is not
needed for the core definition; `P x y = ⊤` iff `y = x`). -/
noncomputable def discretePartition (X : Type*) [Nontrivial L] : LFuzzyPartition L X X where
  part x := LFuzzySet.characteristic ({x} : Set X)
  normal' x := ⟨x, LFuzzySet.characteristic_apply_of_mem (Set.mem_singleton x)⟩
  pairwise_disjoint' x y hxy := Set.disjoint_left.mpr fun z hzx hzy ↦ by
    simp only [LFuzzySet.mem_core_iff] at hzx hzy
    by_cases h1 : z = x
    · by_cases h2 : z = y
      · exact hxy (h1.symm.trans h2)
      · rw [LFuzzySet.characteristic_apply_of_notMem h2] at hzy
        exact bot_ne_top hzy
    · rw [LFuzzySet.characteristic_apply_of_notMem h1] at hzx
      exact bot_ne_top hzx
  iUnion_core' := Set.eq_univ_of_forall fun x ↦
    Set.mem_iUnion.mpr ⟨x, LFuzzySet.characteristic_apply_of_mem (Set.mem_singleton x)⟩

end LFuzzyPartition

end LFuzzyPartitions

section DirectTransformDefs

variable {L X J : Type*} [CompleteLattice L]

/-- The `j`-th component of the direct `θ`-upper $F$-transform of `f`:
`F^{\uparrow,\theta}_j[f] = \bigvee_{x \in X} \theta(P_j(x), f(x))`. -/
def directUpperOverlapComp (P : LFuzzyPartition L X J) (θ : OverlapMap L)
    (f : LFuzzySet L X) (j : J) : L :=
  ⨆ x : X, θ (P j x) (f x)

/-- Definitional unfolding of `directUpperOverlapComp`. -/
lemma directUpperOverlapComp_def (P : LFuzzyPartition L X J) (θ : OverlapMap L)
    (f : LFuzzySet L X) (j : J) :
    directUpperOverlapComp P θ f j = ⨆ x : X, θ (P j x) (f x) := rfl

/-- The `j`-th component of the direct `η`-lower $F$-transform of `f`:
`F^{\downarrow,\eta}_j[f] = \bigwedge_{x \in X} \eta(N(P_j(x)), f(x))`. -/
def directLowerGroupingComp (P : LFuzzyPartition L X J) (η : GroupingMap L) (N : L → L)
    (f : LFuzzySet L X) (j : J) : L :=
  ⨅ x : X, η (N (P j x)) (f x)

/-- Definitional unfolding of `directLowerGroupingComp`. -/
lemma directLowerGroupingComp_def (P : LFuzzyPartition L X J) (η : GroupingMap L) (N : L → L)
    (f : LFuzzySet L X) (j : J) :
    directLowerGroupingComp P η N f j = ⨅ x : X, η (N (P j x)) (f x) := rfl

/-- The `j`-th component of the direct `I_η`-upper $F$-transform of `f`:
`F^{\uparrow,\mathcal{I}_\eta}_j[f] = \bigvee_{x \in X} \mathcal{I}_\eta(N(P_j(x)), f(x))`. -/
def directUpperCoResidComp (P : LFuzzyPartition L X J) (η : GroupingMap L) (N : L → L)
    (f : LFuzzySet L X) (j : J) : L :=
  ⨆ x : X, η.coResid (N (P j x)) (f x)

/-- Definitional unfolding of `directUpperCoResidComp`. -/
lemma directUpperCoResidComp_def (P : LFuzzyPartition L X J) (η : GroupingMap L) (N : L → L)
    (f : LFuzzySet L X) (j : J) :
    directUpperCoResidComp P η N f j = ⨆ x : X, η.coResid (N (P j x)) (f x) := rfl

/-- The `j`-th component of the direct `I_θ`-lower $F$-transform of `f`:
`F^{\downarrow,\mathcal{I}_\theta}_j[f] = \bigwedge_{x \in X} \mathcal{I}_\theta(P_j(x), f(x))`. -/
def directLowerResidComp (P : LFuzzyPartition L X J) (θ : OverlapMap L)
    (f : LFuzzySet L X) (j : J) : L :=
  ⨅ x : X, θ.resid (P j x) (f x)

/-- Definitional unfolding of `directLowerResidComp`. -/
lemma directLowerResidComp_def (P : LFuzzyPartition L X J) (θ : OverlapMap L)
    (f : LFuzzySet L X) (j : J) :
    directLowerResidComp P θ f j = ⨅ x : X, θ.resid (P j x) (f x) := rfl

/-- The map `F^{\uparrow,\theta}_{\mathcal{P}} : L^X \to L^J` induced by
`directUpperOverlapComp`. -/
def directUpperOverlapMap (P : LFuzzyPartition L X J) (θ : OverlapMap L)
    (f : LFuzzySet L X) : LFuzzySet L J where
  memGrade j := directUpperOverlapComp P θ f j

/-- Pointwise evaluation of `directUpperOverlapMap`. -/
@[simp, grind =]
lemma directUpperOverlapMap_apply (P : LFuzzyPartition L X J) (θ : OverlapMap L)
    (f : LFuzzySet L X) (j : J) :
    directUpperOverlapMap P θ f j = directUpperOverlapComp P θ f j := rfl

/-- The map `F^{\downarrow,\eta}_{\mathcal{P}} : L^X \to L^J` induced by
`directLowerGroupingComp`. -/
def directLowerGroupingMap (P : LFuzzyPartition L X J) (η : GroupingMap L) (N : L → L)
    (f : LFuzzySet L X) : LFuzzySet L J where
  memGrade j := directLowerGroupingComp P η N f j

/-- Pointwise evaluation of `directLowerGroupingMap`. -/
@[simp, grind =]
lemma directLowerGroupingMap_apply (P : LFuzzyPartition L X J) (η : GroupingMap L) (N : L → L)
    (f : LFuzzySet L X) (j : J) :
    directLowerGroupingMap P η N f j = directLowerGroupingComp P η N f j := rfl

/-- The map `F^{\uparrow,\mathcal{I}_\eta}_{\mathcal{P}} : L^X \to L^J` induced by
`directUpperCoResidComp`. -/
def directUpperCoResidMap (P : LFuzzyPartition L X J) (η : GroupingMap L) (N : L → L)
    (f : LFuzzySet L X) : LFuzzySet L J where
  memGrade j := directUpperCoResidComp P η N f j

/-- Pointwise evaluation of `directUpperCoResidMap`. -/
@[simp, grind =]
lemma directUpperCoResidMap_apply (P : LFuzzyPartition L X J) (η : GroupingMap L) (N : L → L)
    (f : LFuzzySet L X) (j : J) :
    directUpperCoResidMap P η N f j = directUpperCoResidComp P η N f j := rfl

/-- The map `F^{\downarrow,\mathcal{I}_\theta}_{\mathcal{P}} : L^X \to L^J` induced by
`directLowerResidComp`. -/
def directLowerResidMap (P : LFuzzyPartition L X J) (θ : OverlapMap L)
    (f : LFuzzySet L X) : LFuzzySet L J where
  memGrade j := directLowerResidComp P θ f j

/-- Pointwise evaluation of `directLowerResidMap`. -/
@[simp, grind =]
lemma directLowerResidMap_apply (P : LFuzzyPartition L X J) (θ : OverlapMap L)
    (f : LFuzzySet L X) (j : J) :
    directLowerResidMap P θ f j = directLowerResidComp P θ f j := rfl

end DirectTransformDefs

section DualityPropositions

variable {L X J : Type*} [CompleteLattice L]

/-- When `θ` and `η` are dual with respect to an involutive lattice negator `N`,
`F^{\uparrow,\theta}_j[f] = N(F^{\downarrow,\eta}_j[N(f)])`. -/
theorem directUpperOverlap_eq_neg_directLowerGrouping_neg (P : LFuzzyPartition L X J)
    {θ : OverlapMap L} {η : GroupingMap L} {N : LatticeNegator L} (hN : N.IsInvolutive)
    (hd : IsDualOverlapGrouping θ η N) (f : LFuzzySet L X) (j : J) :
    directUpperOverlapComp P θ f j =
      N (directLowerGroupingComp P η N (LFuzzySet.compNeg N f) j) := by
  rw [directUpperOverlapComp_def, directLowerGroupingComp_def, hN.map_iInf]
  refine iSup_congr fun x ↦ ?_
  rw [LFuzzySet.compNeg_apply, hd.1 (P j x) (f x), hN _]

/-- When `θ` and `η` are dual with respect to an involutive lattice negator `N`,
`N(F^{\uparrow,\theta}_j[f]) = F^{\downarrow,\eta}_j[N(f)]`. -/
theorem neg_directUpperOverlap_eq_directLowerGrouping_neg (P : LFuzzyPartition L X J)
    {θ : OverlapMap L} {η : GroupingMap L} {N : LatticeNegator L} (hN : N.IsInvolutive)
    (hd : IsDualOverlapGrouping θ η N) (f : LFuzzySet L X) (j : J) :
    N (directUpperOverlapComp P θ f j) =
      directLowerGroupingComp P η N (LFuzzySet.compNeg N f) j := by
  rw [directUpperOverlap_eq_neg_directLowerGrouping_neg P hN hd f j, hN _]

/-- When `θ` and `η` are dual with respect to an involutive lattice negator `N`,
`F^{\downarrow,\eta}_j[f] = N(F^{\uparrow,\theta}_j[N(f)])`. -/
theorem directLowerGrouping_eq_neg_directUpperOverlap_neg (P : LFuzzyPartition L X J)
    {θ : OverlapMap L} {η : GroupingMap L} {N : LatticeNegator L} (hN : N.IsInvolutive)
    (hd : IsDualOverlapGrouping θ η N) (f : LFuzzySet L X) (j : J) :
    directLowerGroupingComp P η N f j =
      N (directUpperOverlapComp P θ (LFuzzySet.compNeg N f) j) := by
  have heq := neg_directUpperOverlap_eq_directLowerGrouping_neg P hN hd (LFuzzySet.compNeg N f) j
  simpa [LFuzzySet.compNeg_compNeg hN] using heq.symm

/-- When `θ` and `η` are dual with respect to an involutive lattice negator `N`,
`N(F^{\downarrow,\eta}_j[f]) = F^{\uparrow,\theta}_j[N(f)]`. -/
theorem neg_directLowerGrouping_eq_directUpperOverlap_neg (P : LFuzzyPartition L X J)
    {θ : OverlapMap L} {η : GroupingMap L} {N : LatticeNegator L} (hN : N.IsInvolutive)
    (hd : IsDualOverlapGrouping θ η N) (f : LFuzzySet L X) (j : J) :
    N (directLowerGroupingComp P η N f j) =
      directUpperOverlapComp P θ (LFuzzySet.compNeg N f) j := by
  rw [directLowerGrouping_eq_neg_directUpperOverlap_neg P hN hd f j, hN _]

/-- For an involutive lattice negator `N`, the residual and co-residual implicators `θ.resid` and
`η.coResid` are dual with respect to `N` if and only if `θ` and `η` are dual with respect to
`N`. -/
theorem isDual_resid_coResid_iff {θ : OverlapMap L} {η : GroupingMap L} {N : LatticeNegator L}
    (hN : N.IsInvolutive) :
    IsDualOverlapGrouping θ.resid η.coResid N ↔ IsDualOverlapGrouping θ η N := by
  refine ⟨fun hd ↦ ?_, fun hd ↦ ⟨hd.coResid_neg hN, hd.resid_neg hN⟩⟩
  have hθ : ∀ u w : L, θ u w = N (η (N u) (N w)) := by
    intro u w
    refine le_antisymm ?_ ?_
    · have h1 : w ≤ θ.resid u (N (η (N u) (N w))) := by
        have h2 := hd.2 (N u) (η (N u) (N w))
        rw [hN u] at h2
        rw [h2]
        simpa [hN w] using N.antitone (η.coResid_apply_le (N u) (N w))
      exact (θ.apply_le_iff_le_resid u (N (η (N u) (N w))) w).mpr h1
    · have h1 : η.coResid (N u) (N (θ u w)) ≤ N w := by
        rw [hd.1 u (θ u w), hN.le_iff]
        exact θ.le_resid_apply u w
      have h2 : N (θ u w) ≤ η (N u) (N w) :=
        (η.le_apply_iff_coResid_le (N u) (N (θ u w)) (N w)).mpr h1
      simpa [hN (θ u w)] using N.antitone h2
  exact isDualOverlapGrouping_of_involutive hN fun u v ↦
    ((congrArg N (hθ u v)).trans (hN _)).symm

/-- When `θ` and `η` are dual with respect to an involutive lattice negator `N`,
`F^{\uparrow,\mathcal{I}_\eta}_j[f] = N(F^{\downarrow,\mathcal{I}_\theta}_j[N(f)])`. -/
theorem directUpperCoResid_eq_neg_directLowerResid_neg (P : LFuzzyPartition L X J)
    {θ : OverlapMap L} {η : GroupingMap L} {N : LatticeNegator L} (hN : N.IsInvolutive)
    (hd : IsDualOverlapGrouping θ η N) (f : LFuzzySet L X) (j : J) :
    directUpperCoResidComp P η N f j =
      N (directLowerResidComp P θ (LFuzzySet.compNeg N f) j) := by
  rw [directUpperCoResidComp_def, directLowerResidComp_def, hN.map_iInf]
  refine iSup_congr fun x ↦ ?_
  have h1 := hd.resid_neg hN (P j x) (f x)
  rw [LFuzzySet.compNeg_apply]
  have h2 := hd.coResid_neg hN (P j x) (N (f x))
  simpa [hN _, h1] using h2

/-- When `θ` and `η` are dual with respect to an involutive lattice negator `N`,
`N(F^{\uparrow,\mathcal{I}_\eta}_j[f]) = F^{\downarrow,\mathcal{I}_\theta}_j[N(f)]`. -/
theorem neg_directUpperCoResid_eq_directLowerResid_neg (P : LFuzzyPartition L X J)
    {θ : OverlapMap L} {η : GroupingMap L} {N : LatticeNegator L} (hN : N.IsInvolutive)
    (hd : IsDualOverlapGrouping θ η N) (f : LFuzzySet L X) (j : J) :
    N (directUpperCoResidComp P η N f j) =
      directLowerResidComp P θ (LFuzzySet.compNeg N f) j := by
  rw [directUpperCoResid_eq_neg_directLowerResid_neg P hN hd f j, hN _]

/-- When `θ` and `η` are dual with respect to an involutive lattice negator `N`,
`F^{\downarrow,\mathcal{I}_\theta}_j[f] = N(F^{\uparrow,\mathcal{I}_\eta}_j[N(f)])`. -/
theorem directLowerResid_eq_neg_directUpperCoResid_neg (P : LFuzzyPartition L X J)
    {θ : OverlapMap L} {η : GroupingMap L} {N : LatticeNegator L} (hN : N.IsInvolutive)
    (hd : IsDualOverlapGrouping θ η N) (f : LFuzzySet L X) (j : J) :
    directLowerResidComp P θ f j =
      N (directUpperCoResidComp P η N (LFuzzySet.compNeg N f) j) := by
  have heq := neg_directUpperCoResid_eq_directLowerResid_neg P hN hd (LFuzzySet.compNeg N f) j
  simpa [LFuzzySet.compNeg_compNeg hN] using heq.symm

/-- When `θ` and `η` are dual with respect to an involutive lattice negator `N`,
`N(F^{\downarrow,\mathcal{I}_\theta}_j[f]) = F^{\uparrow,\mathcal{I}_\eta}_j[N(f)]`. -/
theorem neg_directLowerResid_eq_directUpperCoResid_neg (P : LFuzzyPartition L X J)
    {θ : OverlapMap L} {η : GroupingMap L} {N : LatticeNegator L} (hN : N.IsInvolutive)
    (hd : IsDualOverlapGrouping θ η N) (f : LFuzzySet L X) (j : J) :
    N (directLowerResidComp P θ f j) =
      directUpperCoResidComp P η N (LFuzzySet.compNeg N f) j := by
  rw [directLowerResid_eq_neg_directUpperCoResid_neg P hN hd f j, hN _]

/-- When `θ.resid` and `η.coResid` are dual with respect to an involutive lattice negator `N`,
`F^{\uparrow,\mathcal{I}_\eta}_j[f] = N(F^{\downarrow,\mathcal{I}_\theta}_j[N(f)])`. -/
theorem directUpperCoResid_eq_neg_directLowerResid_neg_of_dual_implicators
    (P : LFuzzyPartition L X J) {θ : OverlapMap L} {η : GroupingMap L} {N : LatticeNegator L}
    (hN : N.IsInvolutive) (hd : IsDualOverlapGrouping θ.resid η.coResid N)
    (f : LFuzzySet L X) (j : J) :
    directUpperCoResidComp P η N f j =
      N (directLowerResidComp P θ (LFuzzySet.compNeg N f) j) :=
  directUpperCoResid_eq_neg_directLowerResid_neg P hN ((isDual_resid_coResid_iff hN).mp hd) f j

/-- When `θ.resid` and `η.coResid` are dual with respect to an involutive lattice negator `N`,
`F^{\downarrow,\mathcal{I}_\theta}_j[f] = N(F^{\uparrow,\mathcal{I}_\eta}_j[N(f)])`. -/
theorem directLowerResid_eq_neg_directUpperCoResid_neg_of_dual_implicators
    (P : LFuzzyPartition L X J) {θ : OverlapMap L} {η : GroupingMap L} {N : LatticeNegator L}
    (hN : N.IsInvolutive) (hd : IsDualOverlapGrouping θ.resid η.coResid N)
    (f : LFuzzySet L X) (j : J) :
    directLowerResidComp P θ f j =
      N (directUpperCoResidComp P η N (LFuzzySet.compNeg N f) j) :=
  directLowerResid_eq_neg_directUpperCoResid_neg P hN ((isDual_resid_coResid_iff hN).mp hd) f j

/-- If `θ` has neutral element `⊤` (`θ.HasNeutralOne`), then `θ` satisfies the double-residuation
identity `(⨅ u : L, θ.resid (θ.resid a u) u) = a`. -/
lemma iInf_resid_resid_self_eq_of_hasNeutralOne {θ : OverlapMap L} (h1 : θ.HasNeutralOne)
    (a : L) : (⨅ u : L, θ.resid (θ.resid a u) u) = a := by
  refine le_antisymm ?_ (le_iInf fun u ↦ ?_)
  · refine (iInf_le _ a).trans ?_
    rw [θ.isOP_resid_iff.mpr h1 a a |>.mp le_rfl, θ.isNP_resid_iff.mpr h1 a]
  · rw [← θ.apply_le_iff_le_resid, θ.comm, θ.apply_le_iff_le_resid]

/-- Under the exchange principle `θ.IsEP` and double residuation
`∀ a, (⨅ u, θ.resid (θ.resid a u) u) = a`, `F^{\downarrow,\mathcal{I}_\theta}_j[f]` equals the
infimum over `u : L` of `I_θ(F^{\uparrow,\theta}_j[I_θ(f, u)], u)`. -/
theorem directLowerResid_eq_iInf_resid_directUpperOverlap (P : LFuzzyPartition L X J)
    {θ : OverlapMap L} (hep : θ.IsEP)
    (hdouble : ∀ a : L, (⨅ u : L, θ.resid (θ.resid a u) u) = a)
    (f : LFuzzySet L X) (j : J) :
    directLowerResidComp P θ f j =
      ⨅ u : L, θ.resid (directUpperOverlapComp P θ (f.map₂ θ.resid (LFuzzySet.const u)) j) u := by
  rw [directLowerResidComp_def]
  calc
    ⨅ x : X, θ.resid (P j x) (f x)
        = ⨅ x : X, θ.resid (P j x) (⨅ u : L, θ.resid (θ.resid (f x) u) u) := by
          simp only [hdouble]
    _ = ⨅ x : X, ⨅ u : L, θ.resid (P j x) (θ.resid (θ.resid (f x) u) u) := by
          simp only [θ.resid_iInf_right]
    _ = ⨅ u : L, ⨅ x : X, θ.resid (θ (P j x) (θ.resid (f x) u)) u := by
          rw [iInf_comm]
          refine iInf_congr fun u ↦ iInf_congr fun x ↦ ?_
          rw [θ.resid_apply_eq_resid_resid_iff.mp hep]
    _ = ⨅ u : L, θ.resid (⨆ x : X, θ (P j x) (θ.resid (f x) u)) u := by
          refine iInf_congr fun u ↦ ?_
          rw [θ.iSup_resid_left]
    _ = ⨅ u : L, θ.resid (directUpperOverlapComp P θ (f.map₂ θ.resid (LFuzzySet.const u)) j) u :=
          rfl

/-- Under the exchange principle `θ.IsEP` and double residuation
`∀ a, (⨅ u, θ.resid (θ.resid a u) u) = a`, `F^{\uparrow,\theta}_j[f]` equals the infimum over
`u : L` of `I_θ(F^{\downarrow,\mathcal{I}_\theta}_j[I_θ(f, u)], u)`. -/
theorem directUpperOverlap_eq_iInf_resid_directLowerResid (P : LFuzzyPartition L X J)
    {θ : OverlapMap L} (hep : θ.IsEP)
    (hdouble : ∀ a : L, (⨅ u : L, θ.resid (θ.resid a u) u) = a)
    (f : LFuzzySet L X) (j : J) :
    directUpperOverlapComp P θ f j =
      ⨅ u : L, θ.resid (directLowerResidComp P θ (f.map₂ θ.resid (LFuzzySet.const u)) j) u := by
  rw [directUpperOverlapComp_def]
  calc
    ⨆ x : X, θ (P j x) (f x)
        = ⨅ u : L, θ.resid (θ.resid (⨆ x : X, θ (P j x) (f x)) u) u := (hdouble _).symm
    _ = ⨅ u : L, θ.resid (⨅ x : X, θ.resid (θ (P j x) (f x)) u) u := by
          refine iInf_congr fun u ↦ ?_
          rw [θ.iSup_resid_left]
    _ = ⨅ u : L, θ.resid (⨅ x : X, θ.resid (P j x) (θ.resid (f x) u)) u := by
          refine iInf_congr fun u ↦ congrArg (θ.resid · u) (iInf_congr fun x ↦ ?_)
          rw [θ.resid_apply_eq_resid_resid_iff.mp hep]
    _ = ⨅ u : L, θ.resid (directLowerResidComp P θ (f.map₂ θ.resid (LFuzzySet.const u)) j) u :=
          rfl

/-- When `θ` and `η` are dual under an involutive lattice negator `N` and `θ` satisfies `θ.IsEP`
and double residuation `∀ a, (⨅ u, θ.resid (θ.resid a u) u) = a`, `F^{\downarrow,\eta}_j[f]`
equals the supremum over `u : L` of `I_η(F^{\uparrow,\mathcal{I}_\eta}_j[I_η(f, u)], u)`. -/
theorem directLowerGrouping_eq_iSup_coResid_directUpperCoResid (P : LFuzzyPartition L X J)
    {θ : OverlapMap L} {η : GroupingMap L} {N : LatticeNegator L} (hN : N.IsInvolutive)
    (hd : IsDualOverlapGrouping θ η N) (hep : θ.IsEP)
    (hdouble : ∀ a : L, (⨅ u : L, θ.resid (θ.resid a u) u) = a)
    (f : LFuzzySet L X) (j : J) :
    directLowerGroupingComp P η N f j =
      ⨆ u : L, η.coResid
        (directUpperCoResidComp P η N (f.map₂ η.coResid (LFuzzySet.const u)) j) u := by
  rw [directLowerGrouping_eq_neg_directUpperOverlap_neg P hN hd f j,
    directUpperOverlap_eq_iInf_resid_directLowerResid P hep hdouble (LFuzzySet.compNeg N f) j,
    hN.map_iInf]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun u ↦ le_iSup_of_le (N u) ?_
    rw [← hd.coResid_neg hN]
    refine le_of_eq (congrArg (η.coResid · (N u)) ?_)
    rw [neg_directLowerResid_eq_directUpperCoResid_neg P hN hd _ j]
    congr 1; ext x
    simp only [LFuzzySet.compNeg_apply, LFuzzySet.map₂_apply, LFuzzySet.const_apply]
    conv_rhs => rw [← hN (f x)]
    rw [hd.coResid_neg hN]
  · refine iSup_le fun u ↦ le_iSup_of_le (N u) ?_
    rw [← hd.coResid_neg hN, hN u]
    refine le_of_eq (congrArg (η.coResid · u) ?_)
    rw [neg_directLowerResid_eq_directUpperCoResid_neg P hN hd _ j]
    congr 1; ext x
    simp only [LFuzzySet.compNeg_apply, LFuzzySet.map₂_apply, LFuzzySet.const_apply]
    conv_lhs => rw [← hN (f x), ← hN u]
    rw [hd.coResid_neg hN]

/-- When `θ` and `η` are dual under an involutive lattice negator `N` and `θ` satisfies `θ.IsEP`
and double residuation `∀ a, (⨅ u, θ.resid (θ.resid a u) u) = a`,
`F^{\uparrow,\mathcal{I}_\eta}_j[f]` equals the supremum over `u : L` of
`I_η(F^{\downarrow,\eta}_j[I_η(f, u)], u)`. -/
theorem directUpperCoResid_eq_iSup_coResid_directLowerGrouping (P : LFuzzyPartition L X J)
    {θ : OverlapMap L} {η : GroupingMap L} {N : LatticeNegator L} (hN : N.IsInvolutive)
    (hd : IsDualOverlapGrouping θ η N) (hep : θ.IsEP)
    (hdouble : ∀ a : L, (⨅ u : L, θ.resid (θ.resid a u) u) = a)
    (f : LFuzzySet L X) (j : J) :
    directUpperCoResidComp P η N f j =
      ⨆ u : L, η.coResid
        (directLowerGroupingComp P η N (f.map₂ η.coResid (LFuzzySet.const u)) j) u := by
  rw [directUpperCoResid_eq_neg_directLowerResid_neg P hN hd f j,
    directLowerResid_eq_iInf_resid_directUpperOverlap P hep hdouble (LFuzzySet.compNeg N f) j,
    hN.map_iInf]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun u ↦ le_iSup_of_le (N u) ?_
    rw [← hd.coResid_neg hN]
    refine le_of_eq (congrArg (η.coResid · (N u)) ?_)
    rw [neg_directUpperOverlap_eq_directLowerGrouping_neg P hN hd _ j]
    congr 1; ext x
    simp only [LFuzzySet.compNeg_apply, LFuzzySet.map₂_apply, LFuzzySet.const_apply]
    conv_rhs => rw [← hN (f x)]
    rw [hd.coResid_neg hN]
  · refine iSup_le fun u ↦ le_iSup_of_le (N u) ?_
    rw [← hd.coResid_neg hN, hN u]
    refine le_of_eq (congrArg (η.coResid · u) ?_)
    rw [neg_directUpperOverlap_eq_directLowerGrouping_neg P hN hd _ j]
    congr 1; ext x
    simp only [LFuzzySet.compNeg_apply, LFuzzySet.map₂_apply, LFuzzySet.const_apply]
    conv_lhs => rw [← hN (f x), ← hN u]
    rw [hd.coResid_neg hN]

/-- When `θ` and `η` are dual under an involutive lattice negator `N` and `θ` satisfies `θ.IsEP`
and double residuation `∀ a, (⨅ u, θ.resid (θ.resid a u) u) = a`, `F^{\uparrow,\theta}_j[f]`
equals the infimum over `u : L` of
`I_θ(N(F^{\uparrow,\mathcal{I}_\eta}_j[I_η(N(f), N(u))]), u)`. -/
theorem directUpperOverlap_eq_iInf_resid_neg_directUpperCoResid (P : LFuzzyPartition L X J)
    {θ : OverlapMap L} {η : GroupingMap L} {N : LatticeNegator L} (hN : N.IsInvolutive)
    (hd : IsDualOverlapGrouping θ η N) (hep : θ.IsEP)
    (hdouble : ∀ a : L, (⨅ u : L, θ.resid (θ.resid a u) u) = a)
    (f : LFuzzySet L X) (j : J) :
    directUpperOverlapComp P θ f j =
      ⨅ u : L, θ.resid (N (directUpperCoResidComp P η N
        ((LFuzzySet.compNeg N f).map₂ η.coResid (LFuzzySet.const (N u))) j)) u := by
  rw [directUpperOverlap_eq_iInf_resid_directLowerResid P hep hdouble f j]
  refine iInf_congr fun u ↦ congrArg (θ.resid · u) ?_
  rw [directLowerResid_eq_neg_directUpperCoResid_neg P hN hd _ j]
  congr 2; ext x; simp [hd.coResid_neg hN]

/-- When `θ` and `η` are dual under an involutive lattice negator `N` and `θ` satisfies `θ.IsEP`
and double residuation `∀ a, (⨅ u, θ.resid (θ.resid a u) u) = a`,
`F^{\uparrow,\mathcal{I}_\eta}_j[f]` equals the supremum over `u : L` of
`I_η(N(F^{\uparrow,\theta}_j[I_θ(N(f), N(u))]), u)`. -/
theorem directUpperCoResid_eq_iSup_coResid_neg_directUpperOverlap (P : LFuzzyPartition L X J)
    {θ : OverlapMap L} {η : GroupingMap L} {N : LatticeNegator L} (hN : N.IsInvolutive)
    (hd : IsDualOverlapGrouping θ η N) (hep : θ.IsEP)
    (hdouble : ∀ a : L, (⨅ u : L, θ.resid (θ.resid a u) u) = a)
    (f : LFuzzySet L X) (j : J) :
    directUpperCoResidComp P η N f j =
      ⨆ u : L, η.coResid (N (directUpperOverlapComp P θ
        ((LFuzzySet.compNeg N f).map₂ θ.resid (LFuzzySet.const (N u))) j)) u := by
  rw [directUpperCoResid_eq_neg_directLowerResid_neg P hN hd f j,
    directLowerResid_eq_iInf_resid_directUpperOverlap P hep hdouble (LFuzzySet.compNeg N f) j,
    hN.map_iInf]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun u ↦ le_iSup_of_le (N u) ?_
    rw [← hd.coResid_neg hN, hN u]
  · refine iSup_le fun u ↦ le_iSup_of_le (N u) ?_
    rw [← hd.coResid_neg hN, hN u]

/-- When `θ` and `η` are dual under an involutive lattice negator `N` and `θ` satisfies `θ.IsEP`
and double residuation `∀ a, (⨅ u, θ.resid (θ.resid a u) u) = a`, `F^{\downarrow,\eta}_j[f]`
equals the supremum over `u : L` of
`I_η(N(F^{\downarrow,\mathcal{I}_\theta}_j[I_θ(N(f), N(u))]), u)`. -/
theorem directLowerGrouping_eq_iSup_coResid_neg_directLowerResid (P : LFuzzyPartition L X J)
    {θ : OverlapMap L} {η : GroupingMap L} {N : LatticeNegator L} (hN : N.IsInvolutive)
    (hd : IsDualOverlapGrouping θ η N) (hep : θ.IsEP)
    (hdouble : ∀ a : L, (⨅ u : L, θ.resid (θ.resid a u) u) = a)
    (f : LFuzzySet L X) (j : J) :
    directLowerGroupingComp P η N f j =
      ⨆ u : L, η.coResid (N (directLowerResidComp P θ
        ((LFuzzySet.compNeg N f).map₂ θ.resid (LFuzzySet.const (N u))) j)) u := by
  rw [directLowerGrouping_eq_neg_directUpperOverlap_neg P hN hd f j,
    directUpperOverlap_eq_iInf_resid_directLowerResid P hep hdouble (LFuzzySet.compNeg N f) j,
    hN.map_iInf]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun u ↦ le_iSup_of_le (N u) ?_
    rw [← hd.coResid_neg hN, hN u]
  · refine iSup_le fun u ↦ le_iSup_of_le (N u) ?_
    rw [← hd.coResid_neg hN, hN u]

/-- When `θ` and `η` are dual under an involutive lattice negator `N` and `θ` satisfies `θ.IsEP`
and double residuation `∀ a, (⨅ u, θ.resid (θ.resid a u) u) = a`,
`F^{\downarrow,\mathcal{I}_\theta}_j[f]` equals the infimum over `u : L` of
`I_θ(N(F^{\downarrow,\eta}_j[I_η(N(f), N(u))]), u)`. -/
theorem directLowerResid_eq_iInf_resid_neg_directLowerGrouping (P : LFuzzyPartition L X J)
    {θ : OverlapMap L} {η : GroupingMap L} {N : LatticeNegator L} (hN : N.IsInvolutive)
    (hd : IsDualOverlapGrouping θ η N) (hep : θ.IsEP)
    (hdouble : ∀ a : L, (⨅ u : L, θ.resid (θ.resid a u) u) = a)
    (f : LFuzzySet L X) (j : J) :
    directLowerResidComp P θ f j =
      ⨅ u : L, θ.resid (N (directLowerGroupingComp P η N
        ((LFuzzySet.compNeg N f).map₂ η.coResid (LFuzzySet.const (N u))) j)) u := by
  rw [directLowerResid_eq_iInf_resid_directUpperOverlap P hep hdouble f j]
  refine iInf_congr fun u ↦ congrArg (θ.resid · u) ?_
  rw [directUpperOverlap_eq_neg_directLowerGrouping_neg P hN hd _ j]
  congr 2; ext x; simp [hd.coResid_neg hN]

private lemma prop34_counterexample_hyps :
    let θ := OverlapMap.propInf
    let η := GroupingMap.propSup
    let N := LatticeNegator.propNot
    N.IsInvolutive ∧
    IsDualOverlapGrouping θ η N ∧
    (θ.IsEP ∧ η.IsEP) ∧
    (∀ a : Prop, (⨅ u : Prop, θ.resid (θ.resid a u) u) = a) := by
  intro θ η N
  have hN : N.IsInvolutive := LatticeNegator.isInvolutive_propNot
  have hd : IsDualOverlapGrouping θ η N :=
    isDualOverlapGrouping_of_involutive hN fun a b ↦ propext not_and_or.symm
  have hepθ : θ.IsEP := fun u v w ↦ propext and_left_comm
  have hepη : η.IsEP := fun u v w ↦ propext or_left_comm
  have h1 : θ.HasNeutralOne := fun u ↦ true_and u
  exact ⟨hN, hd, ⟨hepθ, hepη⟩, iInf_resid_resid_self_eq_of_hasNeutralOne h1⟩

/-- Replacing `θ.resid` by `η.coResid` in the inner argument of
`directUpperCoResid_eq_iSup_coResid_neg_directUpperOverlap` fails in general even when all
standing and local hypotheses of Proposition 3.4 hold: over `Prop` on `X = Unit` with `f ≡ True`,
the left-hand side is `True` whereas the modified right-hand side is `False`. -/
theorem not_prop34_ii_literal :
    let P : LFuzzyPartition Prop Unit Unit := LFuzzyPartition.trivialPartition Unit
    let θ := OverlapMap.propInf
    let η := GroupingMap.propSup
    let N := LatticeNegator.propNot
    let f : LFuzzySet Prop Unit := LFuzzySet.const True
    N.IsInvolutive ∧
    IsDualOverlapGrouping θ η N ∧
    (θ.IsEP ∧ η.IsEP) ∧
    (∀ a : Prop, (⨅ u : Prop, θ.resid (θ.resid a u) u) = a) ∧
    directUpperCoResidComp P η N f () ≠
      ⨆ u : Prop, η.coResid (N (directUpperOverlapComp P θ
        ((LFuzzySet.compNeg N f).map₂ η.coResid (LFuzzySet.const (N u))) ())) u := by
  classical
  intro P θ η N f
  rcases prop34_counterexample_hyps with ⟨hN, hd, hep, hdouble⟩
  refine ⟨hN, hd, hep, hdouble, fun h ↦ ?_⟩
  have hlhs : directUpperCoResidComp P η N f () = True := by
    have hle : (⊤ : Prop) ≤ directUpperCoResidComp P η N f () := by
      refine le_iSup_of_le () ?_
      change True ≤ η.coResid (N ⊤) True
      rw [N.map_top, show (True : Prop) = ⊤ from rfl, η.coResid_bot_top]
    exact propext ⟨fun _ ↦ trivial, fun ht ↦ hle ht⟩
  have hrhs : (⨆ u : Prop, η.coResid (N (directUpperOverlapComp P θ
      ((LFuzzySet.compNeg N f).map₂ η.coResid (LFuzzySet.const (N u))) ())) u) = False := by
    refine propext ⟨fun hsup ↦ ?_, False.elim⟩
    have hle : (⨆ u : Prop, η.coResid (N (directUpperOverlapComp P θ
        ((LFuzzySet.compNeg N f).map₂ η.coResid (LFuzzySet.const (N u))) ())) u) ≤ False := by
      refine iSup_le fun u ↦ ?_
      by_cases hu : u
      · have hu' : u = True := propext ⟨fun _ ↦ trivial, fun _ ↦ hu⟩
        subst hu'
        have h0 : η.coResid (N ⊤) (N ⊤) = ⊥ := by
          rw [N.map_top, η.coResid_bot_right]
        have h1 : directUpperOverlapComp P θ
            ((LFuzzySet.compNeg N f).map₂ η.coResid (LFuzzySet.const (N True))) () = False := by
          refine le_antisymm (iSup_le fun x ↦ ?_) bot_le
          change θ (P () x) (η.coResid (N True) (N True)) ≤ False
          rw [show (True : Prop) = ⊤ from rfl, h0, θ.bot_right]
          exact bot_le
        rw [h1, show (False : Prop) = ⊥ from rfl, N.map_bot, η.coResid_top_left]
      · have hu' : u = False := propext ⟨hu, False.elim⟩
        subst hu'
        rw [show (False : Prop) = ⊥ from rfl, η.coResid_bot_right]
    exact hle hsup
  rw [hlhs, hrhs] at h
  exact true_ne_false h

/-- Replacing `θ.resid` by `η.coResid` in the inner argument of
`directLowerGrouping_eq_iSup_coResid_neg_directLowerResid` fails in general even when all
standing and local hypotheses of Proposition 3.4 hold: over `Prop` on `X = Unit` with `f ≡ True`,
the left-hand side is `True` whereas the modified right-hand side is `False`. -/
theorem not_prop34_iii_literal :
    let P : LFuzzyPartition Prop Unit Unit := LFuzzyPartition.trivialPartition Unit
    let η := GroupingMap.propSup
    let θ := OverlapMap.propInf
    let N := LatticeNegator.propNot
    let f : LFuzzySet Prop Unit := LFuzzySet.const True
    N.IsInvolutive ∧
    IsDualOverlapGrouping θ η N ∧
    (θ.IsEP ∧ η.IsEP) ∧
    (∀ a : Prop, (⨅ u : Prop, θ.resid (θ.resid a u) u) = a) ∧
    directLowerGroupingComp P η N f () ≠
      ⨆ u : Prop, η.coResid (N (directLowerResidComp P θ
        ((LFuzzySet.compNeg N f).map₂ η.coResid (LFuzzySet.const (N u))) ())) u := by
  classical
  intro P η θ N f
  rcases prop34_counterexample_hyps with ⟨hN, hd, hep, hdouble⟩
  refine ⟨hN, hd, hep, hdouble, fun h ↦ ?_⟩
  have hlhs : directLowerGroupingComp P η N f () = True := by
    have hle : (⊤ : Prop) ≤ directLowerGroupingComp P η N f () := by
      refine le_iInf fun _ ↦ ?_
      change True ≤ η (N ⊤) True
      rw [N.map_top, show (True : Prop) = ⊤ from rfl, η.comm, η.top_left]
    exact propext ⟨fun _ ↦ trivial, fun ht ↦ hle ht⟩
  have hrhs : (⨆ u : Prop, η.coResid (N (directLowerResidComp P θ
      ((LFuzzySet.compNeg N f).map₂ η.coResid (LFuzzySet.const (N u))) ())) u) = False := by
    refine propext ⟨fun hsup ↦ ?_, False.elim⟩
    have hle : (⨆ u : Prop, η.coResid (N (directLowerResidComp P θ
        ((LFuzzySet.compNeg N f).map₂ η.coResid (LFuzzySet.const (N u))) ())) u) ≤ False := by
      refine iSup_le fun u ↦ ?_
      by_cases hu : u
      · have hu' : u = True := propext ⟨fun _ ↦ trivial, fun _ ↦ hu⟩
        subst hu'
        have h1 : directLowerResidComp P θ
            ((LFuzzySet.compNeg N f).map₂ η.coResid (LFuzzySet.const (N True))) () = False := by
          refine le_antisymm ((iInf_le _ ()).trans ?_) bot_le
          change θ.resid ⊤ (η.coResid (N True) (N True)) ≤ False
          rw [show (True : Prop) = ⊤ from rfl, N.map_top, η.coResid_bot_right, θ.resid_top_bot]
          exact bot_le
        rw [h1, show (False : Prop) = ⊥ from rfl, N.map_bot, η.coResid_top_left]
      · have hu' : u = False := propext ⟨hu, False.elim⟩
        subst hu'
        rw [show (False : Prop) = ⊥ from rfl, η.coResid_bot_right]
    exact hle hsup
  rw [hlhs, hrhs] at h
  exact true_ne_false h

/-- When the residual-induced negator `θ.inducedNegator` is involutive,
`F^{\uparrow,\theta}_j[f] = N_{I_\theta}(F^{\downarrow,\mathcal{I}_\theta}_j[N_{I_\theta}(f)])`. -/
theorem directUpperOverlap_eq_inducedNeg_directLowerResid (P : LFuzzyPartition L X J)
    {θ : OverlapMap L} (hN : θ.inducedNegator.IsInvolutive) (f : LFuzzySet L X) (j : J) :
    directUpperOverlapComp P θ f j =
      θ.inducedNegator (directLowerResidComp P θ (LFuzzySet.compNeg θ.inducedNegator f) j) := by
  rw [directUpperOverlapComp_def, directLowerResidComp_def, θ.inducedNegator_apply,
    ← θ.inducedNegator_apply, hN.map_iInf]
  refine iSup_congr fun x ↦ ?_
  have h1 : θ.inducedNegator (θ.resid (P j x) (θ.inducedNegator (f x))) =
      θ (P j x) (f x) := by
    rw [θ.inducedNegator_apply (f x), ← θ.resid_apply_bot,
      ← θ.inducedNegator_apply (θ (P j x) (f x)), hN (θ (P j x) (f x))]
  exact h1.symm

/-- When the residual-induced negator `θ.inducedNegator` is involutive,
`N_{I_\theta}(F^{\uparrow,\theta}_j[f]) = F^{\downarrow,\mathcal{I}_\theta}_j[N_{I_\theta}(f)]`. -/
theorem inducedNeg_directUpperOverlap_eq_directLowerResid_inducedNeg (P : LFuzzyPartition L X J)
    {θ : OverlapMap L} (hN : θ.inducedNegator.IsInvolutive) (f : LFuzzySet L X) (j : J) :
    θ.inducedNegator (directUpperOverlapComp P θ f j) =
      directLowerResidComp P θ (LFuzzySet.compNeg θ.inducedNegator f) j := by
  rw [directUpperOverlap_eq_inducedNeg_directLowerResid P hN f j, hN _]

/-- When the residual-induced negator `θ.inducedNegator` is involutive,
`F^{\downarrow,\mathcal{I}_\theta}_j[f] = N_{I_\theta}(F^{\uparrow,\theta}_j[N_{I_\theta}(f)])`. -/
theorem directLowerResid_eq_inducedNeg_directUpperOverlap (P : LFuzzyPartition L X J)
    {θ : OverlapMap L} (hN : θ.inducedNegator.IsInvolutive) (f : LFuzzySet L X) (j : J) :
    directLowerResidComp P θ f j =
      θ.inducedNegator (directUpperOverlapComp P θ (LFuzzySet.compNeg θ.inducedNegator f) j) := by
  have heq := (congrArg θ.inducedNegator
    (directUpperOverlap_eq_inducedNeg_directLowerResid P hN
      (LFuzzySet.compNeg θ.inducedNegator f) j)).symm
  rwa [LFuzzySet.compNeg_compNeg hN, hN _] at heq

/-- When the residual-induced negator `θ.inducedNegator` is involutive,
`N_{I_\theta}(F^{\downarrow,\mathcal{I}_\theta}_j[f]) = F^{\uparrow,\theta}_j[N_{I_\theta}(f)]`. -/
theorem inducedNeg_directLowerResid_eq_directUpperOverlap_inducedNeg (P : LFuzzyPartition L X J)
    {θ : OverlapMap L} (hN : θ.inducedNegator.IsInvolutive) (f : LFuzzySet L X) (j : J) :
    θ.inducedNegator (directLowerResidComp P θ f j) =
      directUpperOverlapComp P θ (LFuzzySet.compNeg θ.inducedNegator f) j := by
  rw [directLowerResid_eq_inducedNeg_directUpperOverlap P hN f j, hN _]

/-- When the co-residual-induced negator `η.inducedNegator` is involutive,
`F^{\downarrow,\eta}_j[f] = N_{I_\eta}(F^{\uparrow,\mathcal{I}_\eta}_j[N_{I_\eta}(f)])`. -/
theorem directLowerGrouping_eq_inducedNeg_directUpperCoResid (P : LFuzzyPartition L X J)
    {η : GroupingMap L} (hN : η.inducedNegator.IsInvolutive) (f : LFuzzySet L X) (j : J) :
    directLowerGroupingComp P η η.inducedNegator f j =
      η.inducedNegator (directUpperCoResidComp P η η.inducedNegator
        (LFuzzySet.compNeg η.inducedNegator f) j) := by
  rw [directLowerGroupingComp_def, directUpperCoResidComp_def, η.inducedNegator_apply,
    ← η.inducedNegator_apply, hN.map_iSup]
  refine iInf_congr fun x ↦ ?_
  have h1 : η.inducedNegator (η.coResid (η.inducedNegator (P j x)) (η.inducedNegator (f x))) =
      η (η.inducedNegator (P j x)) (f x) := by
    rw [η.inducedNegator_apply (f x), ← η.coResid_apply_top,
      ← η.inducedNegator_apply (η (η.inducedNegator (P j x)) (f x)),
      hN (η (η.inducedNegator (P j x)) (f x))]
  exact h1.symm

/-- When the co-residual-induced negator `η.inducedNegator` is involutive,
`N_{I_\eta}(F^{\downarrow,\eta}_j[f]) = F^{\uparrow,\mathcal{I}_\eta}_j[N_{I_\eta}(f)]`. -/
theorem inducedNeg_directLowerGrouping_eq_directUpperCoResid_inducedNeg (P : LFuzzyPartition L X J)
    {η : GroupingMap L} (hN : η.inducedNegator.IsInvolutive) (f : LFuzzySet L X) (j : J) :
    η.inducedNegator (directLowerGroupingComp P η η.inducedNegator f j) =
      directUpperCoResidComp P η η.inducedNegator (LFuzzySet.compNeg η.inducedNegator f) j := by
  rw [directLowerGrouping_eq_inducedNeg_directUpperCoResid P hN f j, hN _]

/-- When the co-residual-induced negator `η.inducedNegator` is involutive,
`F^{\uparrow,\mathcal{I}_\eta}_j[f] = N_{I_\eta}(F^{\downarrow,\eta}_j[N_{I_\eta}(f)])`. -/
theorem directUpperCoResid_eq_inducedNeg_directLowerGrouping (P : LFuzzyPartition L X J)
    {η : GroupingMap L} (hN : η.inducedNegator.IsInvolutive) (f : LFuzzySet L X) (j : J) :
    directUpperCoResidComp P η η.inducedNegator f j =
      η.inducedNegator (directLowerGroupingComp P η η.inducedNegator
        (LFuzzySet.compNeg η.inducedNegator f) j) := by
  have heq := (congrArg η.inducedNegator
    (directLowerGrouping_eq_inducedNeg_directUpperCoResid P hN
      (LFuzzySet.compNeg η.inducedNegator f) j)).symm
  rwa [LFuzzySet.compNeg_compNeg hN, hN _] at heq

/-- When the co-residual-induced negator `η.inducedNegator` is involutive,
`N_{I_\eta}(F^{\uparrow,\mathcal{I}_\eta}_j[f]) = F^{\downarrow,\eta}_j[N_{I_\eta}(f)]`. -/
theorem inducedNeg_directUpperCoResid_eq_directLowerGrouping_inducedNeg (P : LFuzzyPartition L X J)
    {η : GroupingMap L} (hN : η.inducedNegator.IsInvolutive) (f : LFuzzySet L X) (j : J) :
    η.inducedNegator (directUpperCoResidComp P η η.inducedNegator f j) =
      directLowerGroupingComp P η η.inducedNegator (LFuzzySet.compNeg η.inducedNegator f) j := by
  rw [directUpperCoResid_eq_inducedNeg_directLowerGrouping P hN f j, hN _]

end DualityPropositions

section BasicProperties

variable {L X J J' : Type*} [CompleteLattice L]

/-- Monotonicity of `directUpperOverlapComp` in the partition component: if `P j ≤ P' j'`, then
`F^{\uparrow,\theta}_j[f] ≤ F^{\uparrow,\theta}_{j'}[f]`. -/
theorem directUpperOverlap_le_of_le (P : LFuzzyPartition L X J) (P' : LFuzzyPartition L X J')
    (θ : OverlapMap L) {j : J} {j' : J'} (hAB : P j ≤ P' j') (f : LFuzzySet L X) :
    directUpperOverlapComp P θ f j ≤ directUpperOverlapComp P' θ f j' :=
  iSup_mono fun x ↦ θ.mono_left (f x) (hAB x)

/-- Antitonicity of `directLowerGroupingComp` in the partition component for any lattice negator
`N`: if `P j ≤ P' j'`, then `F^{\downarrow,\eta}_{j'}[f] ≤ F^{\downarrow,\eta}_j[f]`. -/
theorem directLowerGrouping_le_of_le (P : LFuzzyPartition L X J) (P' : LFuzzyPartition L X J')
    (η : GroupingMap L) (N : LatticeNegator L) {j : J} {j' : J'} (hAB : P j ≤ P' j')
    (f : LFuzzySet L X) :
    directLowerGroupingComp P' η N f j' ≤ directLowerGroupingComp P η N f j :=
  iInf_mono fun x ↦ η.mono_left (f x) (N.antitone (hAB x))

/-- Monotonicity of `directUpperCoResidComp` in the partition component for any lattice negator `N`:
if `P j ≤ P' j'`, then
`F^{\uparrow,\mathcal{I}_\eta}_j[f] ≤ F^{\uparrow,\mathcal{I}_\eta}_{j'}[f]`. -/
theorem directUpperCoResid_le_of_le (P : LFuzzyPartition L X J) (P' : LFuzzyPartition L X J')
    (η : GroupingMap L) (N : LatticeNegator L) {j : J} {j' : J'} (hAB : P j ≤ P' j')
    (f : LFuzzySet L X) :
    directUpperCoResidComp P η N f j ≤ directUpperCoResidComp P' η N f j' :=
  iSup_mono fun x ↦ η.coResid_anti_left (N.antitone (hAB x)) (f x)

/-- Antitonicity of `directLowerResidComp` in the partition component: if `P j ≤ P' j'`, then
`F^{\downarrow,\mathcal{I}_\theta}_{j'}[f] ≤ F^{\downarrow,\mathcal{I}_\theta}_j[f]`. -/
theorem directLowerResid_le_of_le (P : LFuzzyPartition L X J) (P' : LFuzzyPartition L X J')
    (θ : OverlapMap L) {j : J} {j' : J'} (hAB : P j ≤ P' j') (f : LFuzzySet L X) :
    directLowerResidComp P' θ f j' ≤ directLowerResidComp P θ f j :=
  iInf_mono fun x ↦ θ.resid_anti_left (hAB x) (f x)

/-- Core lower bound for `directUpperOverlapComp`: if `x_j ∈ (P j).core`, then
`θ ⊤ (f x_j) ≤ F^{\uparrow,\theta}_j[f]`. -/
theorem le_directUpperOverlap_of_mem_core (P : LFuzzyPartition L X J) (θ : OverlapMap L)
    (f : LFuzzySet L X) {j : J} {x_j : X} (hx : x_j ∈ (P j).core) :
    θ ⊤ (f x_j) ≤ directUpperOverlapComp P θ f j :=
  le_iSup_of_le x_j (by rw [LFuzzySet.mem_core_iff.mp hx])

/-- Core upper bound for `directLowerGroupingComp`: for any lattice negator `N` and
`x_j ∈ (P j).core`, `F^{\downarrow,\eta}_j[f] ≤ η ⊥ (f x_j)`. -/
theorem directLowerGrouping_le_of_mem_core (P : LFuzzyPartition L X J) (η : GroupingMap L)
    (N : LatticeNegator L) (f : LFuzzySet L X) {j : J} {x_j : X} (hx : x_j ∈ (P j).core) :
    directLowerGroupingComp P η N f j ≤ η ⊥ (f x_j) :=
  iInf_le_of_le x_j (by rw [LFuzzySet.mem_core_iff.mp hx, N.map_top])

/-- Core lower bound for `directUpperCoResidComp`: for any lattice negator `N` and
`x_j ∈ (P j).core`, `η.coResid ⊥ (f x_j) ≤ F^{\uparrow,\mathcal{I}_\eta}_j[f]`. -/
theorem le_directUpperCoResid_of_mem_core (P : LFuzzyPartition L X J) (η : GroupingMap L)
    (N : LatticeNegator L) (f : LFuzzySet L X) {j : J} {x_j : X} (hx : x_j ∈ (P j).core) :
    η.coResid ⊥ (f x_j) ≤ directUpperCoResidComp P η N f j :=
  le_iSup_of_le x_j (by rw [LFuzzySet.mem_core_iff.mp hx, N.map_top])

/-- Core upper bound for `directLowerResidComp`: if `x_j ∈ (P j).core`, then
`F^{\downarrow,\mathcal{I}_\theta}_j[f] ≤ θ.resid ⊤ (f x_j)`. -/
theorem directLowerResid_le_of_mem_core (P : LFuzzyPartition L X J) (θ : OverlapMap L)
    (f : LFuzzySet L X) {j : J} {x_j : X} (hx : x_j ∈ (P j).core) :
    directLowerResidComp P θ f j ≤ θ.resid ⊤ (f x_j) :=
  iInf_le_of_le x_j (by rw [LFuzzySet.mem_core_iff.mp hx])

/-- When `⊤` is neutral for `θ` (`θ.HasNeutralOne`) and `x_j ∈ (P j).core`,
`f x_j ≤ F^{\uparrow,\theta}_j[f]`. -/
theorem le_directUpperOverlap_of_hasNeutralOne (P : LFuzzyPartition L X J) {θ : OverlapMap L}
    (h1 : θ.HasNeutralOne) (f : LFuzzySet L X) {j : J} {x_j : X} (hx : x_j ∈ (P j).core) :
    f x_j ≤ directUpperOverlapComp P θ f j := by
  simpa only [h1 (f x_j)] using le_directUpperOverlap_of_mem_core P θ f hx

/-- When `⊥` is neutral for `η` (`η.HasNeutralZero`) and `x_j ∈ (P j).core`,
`F^{\downarrow,\eta}_j[f] ≤ f x_j` for any lattice negator `N`. -/
theorem directLowerGrouping_le_of_hasNeutralZero (P : LFuzzyPartition L X J) {η : GroupingMap L}
    (h0 : η.HasNeutralZero) (N : LatticeNegator L) (f : LFuzzySet L X) {j : J} {x_j : X}
    (hx : x_j ∈ (P j).core) : directLowerGroupingComp P η N f j ≤ f x_j := by
  simpa only [h0 (f x_j)] using directLowerGrouping_le_of_mem_core P η N f hx

/-- When `⊥` is neutral for `η` (`η.HasNeutralZero`) and `x_j ∈ (P j).core`,
`f x_j ≤ F^{\uparrow,\mathcal{I}_\eta}_j[f]` for any lattice negator `N`. -/
theorem le_directUpperCoResid_of_hasNeutralZero (P : LFuzzyPartition L X J) {η : GroupingMap L}
    (h0 : η.HasNeutralZero) (N : LatticeNegator L) (f : LFuzzySet L X) {j : J} {x_j : X}
    (hx : x_j ∈ (P j).core) : f x_j ≤ directUpperCoResidComp P η N f j := by
  simpa only [η.isNP_coResid_iff.mpr h0 (f x_j)] using
    le_directUpperCoResid_of_mem_core P η N f hx

/-- When `⊤` is neutral for `θ` (`θ.HasNeutralOne`) and `x_j ∈ (P j).core`,
`F^{\downarrow,\mathcal{I}_\theta}_j[f] ≤ f x_j`. -/
theorem directLowerResid_le_of_hasNeutralOne (P : LFuzzyPartition L X J) {θ : OverlapMap L}
    (h1 : θ.HasNeutralOne) (f : LFuzzySet L X) {j : J} {x_j : X} (hx : x_j ∈ (P j).core) :
    directLowerResidComp P θ f j ≤ f x_j := by
  simpa only [θ.isNP_resid_iff.mpr h1 (f x_j)] using directLowerResid_le_of_mem_core P θ f hx

/-- Monotonicity of `directUpperOverlapComp P θ · j` in the $L$-fuzzy set argument. -/
theorem directUpperOverlap_mono (P : LFuzzyPartition L X J) (θ : OverlapMap L) (j : J) :
    Monotone (fun f : LFuzzySet L X ↦ directUpperOverlapComp P θ f j) :=
  fun _ _ hfg ↦ iSup_mono fun x ↦ θ.mono_right (P j x) (hfg x)

/-- Monotonicity of `directLowerGroupingComp P η N · j` in the $L$-fuzzy set argument. -/
theorem directLowerGrouping_mono (P : LFuzzyPartition L X J) (η : GroupingMap L) (N : L → L)
    (j : J) : Monotone (fun f : LFuzzySet L X ↦ directLowerGroupingComp P η N f j) :=
  fun _ _ hfg ↦ iInf_mono fun x ↦ η.mono_right _ (hfg x)

/-- Monotonicity of `directUpperCoResidComp P η N · j` in the $L$-fuzzy set argument. -/
theorem directUpperCoResid_mono (P : LFuzzyPartition L X J) (η : GroupingMap L) (N : L → L)
    (j : J) : Monotone (fun f : LFuzzySet L X ↦ directUpperCoResidComp P η N f j) :=
  fun _ _ hfg ↦ iSup_mono fun x ↦ η.coResid_mono_right _ (hfg x)

/-- Monotonicity of `directLowerResidComp P θ · j` in the $L$-fuzzy set argument. -/
theorem directLowerResid_mono (P : LFuzzyPartition L X J) (θ : OverlapMap L) (j : J) :
    Monotone (fun f : LFuzzySet L X ↦ directLowerResidComp P θ f j) :=
  fun _ _ hfg ↦ iInf_mono fun x ↦ θ.resid_mono_right _ (hfg x)

/-- Under the exchange principle `θ.IsEP`,
`F^{\uparrow,\theta}_j[\theta(\mathbf{u}, f)] = \theta(u, F^{\uparrow,\theta}_j[f])`. -/
theorem directUpperOverlap_map₂_const (P : LFuzzyPartition L X J) {θ : OverlapMap L}
    (hep : θ.IsEP) (u : L) (f : LFuzzySet L X) (j : J) :
    directUpperOverlapComp P θ ((LFuzzySet.const u).map₂ θ f) j =
      θ u (directUpperOverlapComp P θ f j) := by
  simp only [directUpperOverlapComp_def, LFuzzySet.map₂_apply, LFuzzySet.const_apply,
    θ.map_iSup_right]
  exact iSup_congr fun x ↦ hep (P j x) u (f x)

/-- Under the exchange principle `η.IsEP`,
`F^{\downarrow,\eta}_j[\eta(\mathbf{u}, f)] = \eta(u, F^{\downarrow,\eta}_j[f])`. -/
theorem directLowerGrouping_map₂_const (P : LFuzzyPartition L X J) {η : GroupingMap L}
    (hep : η.IsEP) (N : L → L) (u : L) (f : LFuzzySet L X) (j : J) :
    directLowerGroupingComp P η N ((LFuzzySet.const u).map₂ η f) j =
      η u (directLowerGroupingComp P η N f j) := by
  simp only [directLowerGroupingComp_def, LFuzzySet.map₂_apply, LFuzzySet.const_apply,
    η.map_iInf_right]
  exact iInf_congr fun x ↦ hep (N (P j x)) u (f x)

/-- Under the exchange principle `η.IsEP`,
`F^{\uparrow,\mathcal{I}_\eta}_j[\mathcal{I}_\eta(\mathbf{u}, f)] =
\mathcal{I}_\eta(u, F^{\uparrow,\mathcal{I}_\eta}_j[f])`. -/
theorem directUpperCoResid_map₂_const (P : LFuzzyPartition L X J) {η : GroupingMap L}
    (hep : η.IsEP) (N : L → L) (u : L) (f : LFuzzySet L X) (j : J) :
    directUpperCoResidComp P η N ((LFuzzySet.const u).map₂ η.coResid f) j =
      η.coResid u (directUpperCoResidComp P η N f j) := by
  simp only [directUpperCoResidComp_def, LFuzzySet.map₂_apply, LFuzzySet.const_apply,
    η.coResid_iSup_right]
  exact iSup_congr fun x ↦ η.isEP_coResid_iff.mpr hep (N (P j x)) u (f x)

/-- Under the exchange principle `θ.IsEP`,
`F^{\downarrow,\mathcal{I}_\theta}_j[\mathcal{I}_\theta(\mathbf{u}, f)] =
\mathcal{I}_\theta(u, F^{\downarrow,\mathcal{I}_\theta}_j[f])`. -/
theorem directLowerResid_map₂_const (P : LFuzzyPartition L X J) {θ : OverlapMap L}
    (hep : θ.IsEP) (u : L) (f : LFuzzySet L X) (j : J) :
    directLowerResidComp P θ ((LFuzzySet.const u).map₂ θ.resid f) j =
      θ.resid u (directLowerResidComp P θ f j) := by
  simp only [directLowerResidComp_def, LFuzzySet.map₂_apply, LFuzzySet.const_apply,
    θ.resid_iInf_right]
  exact iInf_congr fun x ↦ θ.isEP_resid_iff.mpr hep (P j x) u (f x)

/-- Preservation of arbitrary suprema by `directUpperOverlapComp`:
`F^{\uparrow,\theta}_j[\bigvee_k f_k] = \bigvee_k F^{\uparrow,\theta}_j[f_k]`. -/
theorem directUpperOverlap_iSup (P : LFuzzyPartition L X J) (θ : OverlapMap L)
    {ι : Sort*} (f : ι → LFuzzySet L X) (j : J) :
    directUpperOverlapComp P θ (⨆ k, f k) j = ⨆ k, directUpperOverlapComp P θ (f k) j := by
  simp only [directUpperOverlapComp_def, LFuzzySet.iSup_apply, θ.map_iSup_right]
  exact iSup_comm

/-- Preservation of arbitrary infima by `directLowerGroupingComp`:
`F^{\downarrow,\eta}_j[\bigwedge_k f_k] = \bigwedge_k F^{\downarrow,\eta}_j[f_k]`. -/
theorem directLowerGrouping_iInf (P : LFuzzyPartition L X J) (η : GroupingMap L) (N : L → L)
    {ι : Sort*} (f : ι → LFuzzySet L X) (j : J) :
    directLowerGroupingComp P η N (⨅ k, f k) j = ⨅ k, directLowerGroupingComp P η N (f k) j := by
  simp only [directLowerGroupingComp_def, LFuzzySet.iInf_apply, η.map_iInf_right]
  exact iInf_comm

/-- Preservation of arbitrary suprema by `directUpperCoResidComp`:
`F^{\uparrow,\mathcal{I}_\eta}_j[\bigvee_k f_k] =
\bigvee_k F^{\uparrow,\mathcal{I}_\eta}_j[f_k]`. -/
theorem directUpperCoResid_iSup (P : LFuzzyPartition L X J) (η : GroupingMap L) (N : L → L)
    {ι : Sort*} (f : ι → LFuzzySet L X) (j : J) :
    directUpperCoResidComp P η N (⨆ k, f k) j = ⨆ k, directUpperCoResidComp P η N (f k) j := by
  simp only [directUpperCoResidComp_def, LFuzzySet.iSup_apply, η.coResid_iSup_right]
  exact iSup_comm

/-- Preservation of arbitrary infima by `directLowerResidComp`:
`F^{\downarrow,\mathcal{I}_\theta}_j[\bigwedge_k f_k] =
\bigwedge_k F^{\downarrow,\mathcal{I}_\theta}_j[f_k]`. -/
theorem directLowerResid_iInf (P : LFuzzyPartition L X J) (θ : OverlapMap L)
    {ι : Sort*} (f : ι → LFuzzySet L X) (j : J) :
    directLowerResidComp P θ (⨅ k, f k) j = ⨅ k, directLowerResidComp P θ (f k) j := by
  simp only [directLowerResidComp_def, LFuzzySet.iInf_apply, θ.resid_iInf_right]
  exact iInf_comm

/-- Helper: for any $L$-fuzzy partition `P`, `⨆ x, P j x = ⊤`. -/
lemma iSup_partition_eq_top (P : LFuzzyPartition L X J) (j : J) : (⨆ x : X, P j x) = ⊤ := by
  obtain ⟨x₀, hx₀⟩ := P.normal j
  exact le_antisymm le_top (le_iSup_of_le x₀ (LFuzzySet.mem_core_iff.mp hx₀).ge)

/-- Helper: for any $L$-fuzzy partition `P` and negator `N`, `⨅ x, N (P j x) = ⊥`. -/
lemma iInf_neg_partition_eq_bot (P : LFuzzyPartition L X J) (N : LatticeNegator L) (j : J) :
    (⨅ x : X, N (P j x)) = ⊥ := by
  obtain ⟨x₀, hx₀⟩ := P.normal j
  exact le_antisymm ((iInf_le _ x₀).trans (by rw [LFuzzySet.mem_core_iff.mp hx₀, N.map_top]))
    bot_le

/-- Evaluation of `directUpperOverlapComp` on a constant $L$-fuzzy set `LFuzzySet.const u`:
`F^{\uparrow,\theta}_j[\mathbf{u}] = \theta(1, u)`. -/
theorem directUpperOverlap_const (P : LFuzzyPartition L X J) (θ : OverlapMap L)
    (u : L) (j : J) : directUpperOverlapComp P θ (LFuzzySet.const u) j = θ ⊤ u := by
  rw [directUpperOverlapComp_def]
  simp only [LFuzzySet.const_apply, ← θ.map_iSup_left, iSup_partition_eq_top P j]

/-- Evaluation of `directLowerResidComp` on a constant $L$-fuzzy set `LFuzzySet.const u`:
`F^{\downarrow,\mathcal{I}_\theta}_j[\mathbf{u}] = \mathcal{I}_\theta(1, u)`. -/
theorem directLowerResid_const (P : LFuzzyPartition L X J) (θ : OverlapMap L)
    (u : L) (j : J) : directLowerResidComp P θ (LFuzzySet.const u) j = θ.resid ⊤ u := by
  rw [directLowerResidComp_def]
  simp only [LFuzzySet.const_apply, ← θ.iSup_resid_left, iSup_partition_eq_top P j]

/-- Evaluation of `directLowerGroupingComp` on a constant $L$-fuzzy set `LFuzzySet.const u` for an
arbitrary map `N : L → L`: `F^{\downarrow,\eta}_j[\mathbf{u}] = \eta(\bigwedge_x N(P_j(x)), u)`. -/
theorem directLowerGrouping_const_eq_iInf (P : LFuzzyPartition L X J) (η : GroupingMap L)
    (N : L → L) (u : L) (j : J) :
    directLowerGroupingComp P η N (LFuzzySet.const u) j = η (⨅ x : X, N (P j x)) u := by
  rw [directLowerGroupingComp_def]
  simp only [LFuzzySet.const_apply, ← η.map_iInf_left]

/-- Evaluation of `directUpperCoResidComp` on a constant $L$-fuzzy set `LFuzzySet.const u` for an
arbitrary map `N : L → L`:
`F^{\uparrow,\mathcal{I}_\eta}_j[\mathbf{u}] = \mathcal{I}_\eta(\bigwedge_x N(P_j(x)), u)`. -/
theorem directUpperCoResid_const_eq_iInf (P : LFuzzyPartition L X J) (η : GroupingMap L)
    (N : L → L) (u : L) (j : J) :
    directUpperCoResidComp P η N (LFuzzySet.const u) j = η.coResid (⨅ x : X, N (P j x)) u := by
  rw [directUpperCoResidComp_def]
  simp only [LFuzzySet.const_apply, ← η.iInf_coResid_left]

/-- Evaluation of `directLowerGroupingComp` on a constant $L$-fuzzy set `LFuzzySet.const u` for any
lattice negator `N`: `F^{\downarrow,\eta}_j[\mathbf{u}] = \eta(0, u)`. -/
theorem directLowerGrouping_const (P : LFuzzyPartition L X J) (η : GroupingMap L)
    (N : LatticeNegator L) (u : L) (j : J) :
    directLowerGroupingComp P η N (LFuzzySet.const u) j = η ⊥ u := by
  rw [directLowerGrouping_const_eq_iInf, iInf_neg_partition_eq_bot P N j]

/-- Evaluation of `directUpperCoResidComp` on a constant $L$-fuzzy set `LFuzzySet.const u` for any
lattice negator `N`: `F^{\uparrow,\mathcal{I}_\eta}_j[\mathbf{u}] = \mathcal{I}_\eta(0, u)`. -/
theorem directUpperCoResid_const (P : LFuzzyPartition L X J) (η : GroupingMap L)
    (N : LatticeNegator L) (u : L) (j : J) :
    directUpperCoResidComp P η N (LFuzzySet.const u) j = η.coResid ⊥ u := by
  rw [directUpperCoResid_const_eq_iInf, iInf_neg_partition_eq_bot P N j]

/-- When `⊤` is neutral for `θ` and `⊥` is neutral for `η`, all four direct $F$-transforms preserve
every constant $L$-fuzzy set `LFuzzySet.const u`. -/
theorem direct_transforms_const_of_neutral (P : LFuzzyPartition L X J)
    {θ : OverlapMap L} {η : GroupingMap L} (h1 : θ.HasNeutralOne) (h0 : η.HasNeutralZero)
    (N : LatticeNegator L) (u : L) (j : J) :
    directUpperOverlapComp P θ (LFuzzySet.const u) j = u ∧
    directLowerGroupingComp P η N (LFuzzySet.const u) j = u ∧
    directUpperCoResidComp P η N (LFuzzySet.const u) j = u ∧
    directLowerResidComp P θ (LFuzzySet.const u) j = u := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [directUpperOverlap_const, h1 u]
  · rw [directLowerGrouping_const, h0 u]
  · rw [directUpperCoResid_const, η.isNP_coResid_iff.mpr h0 u]
  · rw [directLowerResid_const, θ.isNP_resid_iff.mpr h1 u]

/-- For any lattice negator `N`, the constant-function identity
`∀ u, F^{\downarrow,\eta}_j[\mathbf{u}] = \eta(0, u)` is equivalent to
`F^{\downarrow,\eta}_j[0_X] = 0`. -/
theorem forall_directLowerGrouping_const_iff (P : LFuzzyPartition L X J) (η : GroupingMap L)
    (N : LatticeNegator L) (j : J) :
    (∀ u : L, directLowerGroupingComp P η N (LFuzzySet.const u) j = η ⊥ u) ↔
      directLowerGroupingComp P η N ⊥ j = ⊥ := by
  refine ⟨fun h ↦ ?_, fun _ u ↦ directLowerGrouping_const P η N u j⟩
  simpa only [show (⊥ : LFuzzySet L X) = LFuzzySet.const ⊥ from rfl, η.bot_bot] using h ⊥

/-- For any lattice negator `N`, the constant-function identity
`∀ u, F^{\uparrow,\mathcal{I}_\eta}_j[\mathbf{u}] = \mathcal{I}_\eta(0, u)` is equivalent to
`F^{\uparrow,\mathcal{I}_\eta}_j[1_X] = 1`. -/
theorem forall_directUpperCoResid_const_iff (P : LFuzzyPartition L X J) (η : GroupingMap L)
    (N : LatticeNegator L) (j : J) :
    (∀ u : L, directUpperCoResidComp P η N (LFuzzySet.const u) j = η.coResid ⊥ u) ↔
      directUpperCoResidComp P η N ⊤ j = ⊤ := by
  refine ⟨fun h ↦ ?_, fun _ u ↦ directUpperCoResid_const P η N u j⟩
  simpa only [show (⊤ : LFuzzySet L X) = LFuzzySet.const ⊤ from rfl, η.coResid_bot_top] using h ⊤

/-- Least-element characterization of `directUpperOverlapComp`: `F^{\uparrow,\theta}_j[f]` is the
least element of `{u : L | ∀ x, θ(P_j(x), f(x)) ≤ u}`. -/
theorem isLeast_directUpperOverlap (P : LFuzzyPartition L X J) (θ : OverlapMap L)
    (f : LFuzzySet L X) (j : J) :
    IsLeast {u : L | ∀ x : X, θ (P j x) (f x) ≤ u} (directUpperOverlapComp P θ f j) :=
  ⟨fun x ↦ le_iSup (fun y ↦ θ (P j y) (f y)) x, fun _ hu ↦ iSup_le hu⟩

/-- Greatest-element characterization of `directLowerGroupingComp`: `F^{\downarrow,\eta}_j[f]` is
the greatest element of `{v : L | ∀ x, v ≤ η(N(P_j(x)), f(x))}`. -/
theorem isGreatest_directLowerGrouping (P : LFuzzyPartition L X J) (η : GroupingMap L)
    (N : L → L) (f : LFuzzySet L X) (j : J) :
    IsGreatest {v : L | ∀ x : X, v ≤ η (N (P j x)) (f x)} (directLowerGroupingComp P η N f j) :=
  ⟨fun x ↦ iInf_le (fun y ↦ η (N (P j y)) (f y)) x, fun _ hv ↦ le_iInf hv⟩

/-- Least-element characterization of `directUpperCoResidComp`:
`F^{\uparrow,\mathcal{I}_\eta}_j[f]` is the least element of
`{u : L | ∀ x, I_η(N(P_j(x)), f(x)) ≤ u}`. -/
theorem isLeast_directUpperCoResid (P : LFuzzyPartition L X J) (η : GroupingMap L)
    (N : L → L) (f : LFuzzySet L X) (j : J) :
    IsLeast {u : L | ∀ x : X, η.coResid (N (P j x)) (f x) ≤ u}
      (directUpperCoResidComp P η N f j) :=
  ⟨fun x ↦ le_iSup (fun y ↦ η.coResid (N (P j y)) (f y)) x, fun _ hu ↦ iSup_le hu⟩

/-- Greatest-element characterization of `directLowerResidComp`:
`F^{\downarrow,\mathcal{I}_\theta}_j[f]` is the greatest element of
`{v : L | ∀ x, v ≤ I_θ(P_j(x), f(x))}`. -/
theorem isGreatest_directLowerResid (P : LFuzzyPartition L X J) (θ : OverlapMap L)
    (f : LFuzzySet L X) (j : J) :
    IsGreatest {v : L | ∀ x : X, v ≤ θ.resid (P j x) (f x)} (directLowerResidComp P θ f j) :=
  ⟨fun x ↦ iInf_le (fun y ↦ θ.resid (P j y) (f y)) x, fun _ hv ↦ le_iInf hv⟩

/-- For a deflation overlap map `θ` (`θ.IsDeflation`) and any upper bound `u` satisfying
`∀ x, θ (P j x) (f x) ≤ u`, `(⨅ x : X, θ.resid (θ (P j x) (f x)) u) = ⊤`. -/
theorem iInf_resid_directUpperOverlap_eq_top (P : LFuzzyPartition L X J) {θ : OverlapMap L}
    (hd : θ.IsDeflation) (f : LFuzzySet L X) (j : J) {u : L}
    (hu : ∀ x : X, θ (P j x) (f x) ≤ u) :
    (⨅ x : X, θ.resid (θ (P j x) (f x)) u) = ⊤ := by
  refine le_antisymm le_top (le_iInf fun x ↦ ?_)
  calc
    ⊤ = θ.resid (θ (P j x) (f x)) (θ (P j x) (f x)) := (θ.isIP_resid_iff.mpr hd _).symm
    _ ≤ θ.resid (θ (P j x) (f x)) u := θ.resid_mono_right _ (hu x)

/-- For a deflation overlap map `θ` (`θ.IsDeflation`), `F^{\uparrow,\theta}_j[f]` is the least
element `u : L` satisfying `∀ x, θ (P j x) (f x) ≤ u` and
`(⨅ x : X, θ.resid (θ (P j x) (f x)) u) = ⊤`. -/
theorem isLeast_directUpperOverlap_mem_and_iInf_resid (P : LFuzzyPartition L X J)
    {θ : OverlapMap L} (hd : θ.IsDeflation) (f : LFuzzySet L X) (j : J) :
    IsLeast
      {u : L | (∀ x : X, θ (P j x) (f x) ≤ u) ∧ (⨅ x : X, θ.resid (θ (P j x) (f x)) u) = ⊤}
      (directUpperOverlapComp P θ f j) :=
  ⟨⟨(isLeast_directUpperOverlap P θ f j).1,
      iInf_resid_directUpperOverlap_eq_top P hd f j (isLeast_directUpperOverlap P θ f j).1⟩,
    fun _ hu ↦ (isLeast_directUpperOverlap P θ f j).2 hu.1⟩

/-- For a deflation grouping map `η` (`η.IsDeflation`) and any lower bound `v` satisfying
`∀ x, v ≤ η (N (P j x)) (f x)`, `(⨅ x : X, η.coResid (η (N (P j x)) (f x)) v) = ⊥`. -/
theorem iInf_coResid_directLowerGrouping_eq_bot (P : LFuzzyPartition L X J) {η : GroupingMap L}
    (hd : η.IsDeflation) (N : L → L) (f : LFuzzySet L X) (j : J) {v : L}
    (hv : ∀ x : X, v ≤ η (N (P j x)) (f x)) :
    (⨅ x : X, η.coResid (η (N (P j x)) (f x)) v) = ⊥ := by
  obtain ⟨x₀, _⟩ := P.normal j
  refine le_antisymm (le_trans (iInf_le _ x₀) ?_) bot_le
  calc
    η.coResid (η (N (P j x₀)) (f x₀)) v
        ≤ η.coResid (η (N (P j x₀)) (f x₀)) (η (N (P j x₀)) (f x₀)) :=
          η.coResid_mono_right _ (hv x₀)
    _ = ⊥ := η.isIP_coResid_iff.mpr hd _

/-- For a deflation grouping map `η` (`η.IsDeflation`), `F^{\downarrow,\eta}_j[f]` is the greatest
element `v : L` satisfying `∀ x, v ≤ η (N (P j x)) (f x)` and
`(⨅ x : X, η.coResid (η (N (P j x)) (f x)) v) = ⊥`. -/
theorem isGreatest_directLowerGrouping_mem_and_iInf_coResid (P : LFuzzyPartition L X J)
    {η : GroupingMap L} (hd : η.IsDeflation) (N : L → L) (f : LFuzzySet L X) (j : J) :
    IsGreatest
      {v : L | (∀ x : X, v ≤ η (N (P j x)) (f x)) ∧
        (⨅ x : X, η.coResid (η (N (P j x)) (f x)) v) = ⊥}
      (directLowerGroupingComp P η N f j) :=
  ⟨⟨(isGreatest_directLowerGrouping P η N f j).1,
      iInf_coResid_directLowerGrouping_eq_bot P hd N f j
        (isGreatest_directLowerGrouping P η N f j).1⟩,
    fun _ hv ↦ (isGreatest_directLowerGrouping P η N f j).2 hv.1⟩

/-- For a deflation grouping map `η` (`η.IsDeflation`) and any upper bound `u` satisfying
`∀ x, η.coResid (N (P j x)) (f x) ≤ u`,
`(⨅ x : X, η.coResid u (η.coResid (N (P j x)) (f x))) = ⊥`. -/
theorem iInf_coResid_directUpperCoResid_eq_bot (P : LFuzzyPartition L X J) {η : GroupingMap L}
    (hd : η.IsDeflation) (N : L → L) (f : LFuzzySet L X) (j : J) {u : L}
    (hu : ∀ x : X, η.coResid (N (P j x)) (f x) ≤ u) :
    (⨅ x : X, η.coResid u (η.coResid (N (P j x)) (f x))) = ⊥ := by
  obtain ⟨x₀, _⟩ := P.normal j
  refine le_antisymm (le_trans (iInf_le _ x₀) ?_) bot_le
  calc
    η.coResid u (η.coResid (N (P j x₀)) (f x₀))
        ≤ η.coResid (η.coResid (N (P j x₀)) (f x₀)) (η.coResid (N (P j x₀)) (f x₀)) :=
          η.coResid_anti_left (hu x₀) _
    _ = ⊥ := η.isIP_coResid_iff.mpr hd _

/-- For a deflation grouping map `η` (`η.IsDeflation`), `F^{\uparrow,\mathcal{I}_\eta}_j[f]` is the
least element `u : L` satisfying `∀ x, η.coResid (N (P j x)) (f x) ≤ u` and
`(⨅ x : X, η.coResid u (η.coResid (N (P j x)) (f x))) = ⊥`. -/
theorem isLeast_directUpperCoResid_mem_and_iInf_coResid (P : LFuzzyPartition L X J)
    {η : GroupingMap L} (hd : η.IsDeflation) (N : L → L) (f : LFuzzySet L X) (j : J) :
    IsLeast
      {u : L | (∀ x : X, η.coResid (N (P j x)) (f x) ≤ u) ∧
        (⨅ x : X, η.coResid u (η.coResid (N (P j x)) (f x))) = ⊥}
      (directUpperCoResidComp P η N f j) :=
  ⟨⟨(isLeast_directUpperCoResid P η N f j).1,
      iInf_coResid_directUpperCoResid_eq_bot P hd N f j
        (isLeast_directUpperCoResid P η N f j).1⟩,
    fun _ hu ↦ (isLeast_directUpperCoResid P η N f j).2 hu.1⟩

/-- For a deflation overlap map `θ` (`θ.IsDeflation`) and any lower bound `v` satisfying
`∀ x, v ≤ θ.resid (P j x) (f x)`, `(⨅ x : X, θ.resid v (θ.resid (P j x) (f x))) = ⊤`. -/
theorem iInf_resid_directLowerResid_eq_top (P : LFuzzyPartition L X J) {θ : OverlapMap L}
    (hd : θ.IsDeflation) (f : LFuzzySet L X) (j : J) {v : L}
    (hv : ∀ x : X, v ≤ θ.resid (P j x) (f x)) :
    (⨅ x : X, θ.resid v (θ.resid (P j x) (f x))) = ⊤ := by
  refine le_antisymm le_top (le_iInf fun x ↦ ?_)
  calc
    ⊤ = θ.resid (θ.resid (P j x) (f x)) (θ.resid (P j x) (f x)) :=
        (θ.isIP_resid_iff.mpr hd _).symm
    _ ≤ θ.resid v (θ.resid (P j x) (f x)) := θ.resid_anti_left (hv x) _

/-- For a deflation overlap map `θ` (`θ.IsDeflation`), `F^{\downarrow,\mathcal{I}_\theta}_j[f]` is
the greatest element `v : L` satisfying `∀ x, v ≤ θ.resid (P j x) (f x)` and
`(⨅ x : X, θ.resid v (θ.resid (P j x) (f x))) = ⊤`. -/
theorem isGreatest_directLowerResid_mem_and_iInf_resid (P : LFuzzyPartition L X J)
    {θ : OverlapMap L} (hd : θ.IsDeflation) (f : LFuzzySet L X) (j : J) :
    IsGreatest
      {v : L | (∀ x : X, v ≤ θ.resid (P j x) (f x)) ∧
        (⨅ x : X, θ.resid v (θ.resid (P j x) (f x))) = ⊤}
      (directLowerResidComp P θ f j) :=
  ⟨⟨(isGreatest_directLowerResid P θ f j).1,
      iInf_resid_directLowerResid_eq_top P hd f j (isGreatest_directLowerResid P θ f j).1⟩,
    fun _ hv ↦ (isGreatest_directLowerResid P θ f j).2 hv.1⟩

end BasicProperties

section ExamplesAndRemarks

namespace EightElemLattice

/-- Concrete `EightElemLattice`-fuzzy partition of `Fin 3` into three parts with membership tuples
`(e1, p, q)`, `(s, e1, u)`, and `(s, p, e1)`. -/
def ex31Partition : LFuzzyPartition EightElemLattice (Fin 3) (Fin 3) where
  part j := match j with
    | 0 => ⟨fun x ↦ match x with | 0 => .e1 | 1 => .p | 2 => .q⟩
    | 1 => ⟨fun x ↦ match x with | 0 => .s | 1 => .e1 | 2 => .u⟩
    | 2 => ⟨fun x ↦ match x with | 0 => .s | 1 => .p | 2 => .e1⟩
  normal' j := by fin_cases j <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩]
  pairwise_disjoint' i j hij := Set.disjoint_left.mpr fun x hi hj ↦ by
    fin_cases i <;> fin_cases j <;> fin_cases x <;> simp_all
  iUnion_core' := Set.eq_univ_of_forall fun x ↦
    Set.mem_iUnion.mpr ⟨x, by fin_cases x <;> rfl⟩

/-- Concrete `EightElemLattice`-fuzzy set on `Fin 3` with membership grades `(p, q, u)`. -/
def ex31F : LFuzzySet EightElemLattice (Fin 3) where
  memGrade x := match x with | 0 => .p | 1 => .q | 2 => .u

/-- Explicit evaluation of all four direct $F$-transforms of `ex31F` over `ex31Partition` on
`EightElemLattice` with `thetaM`, `etaM`, and `ex31Negator`, yielding `(q, u, u)`, `(p, p, r)`,
`(q, u, u)`, and `(p, p, p)`. -/
theorem example31_transforms :
    (directUpperOverlapComp ex31Partition thetaM ex31F 0 = .q ∧
     directUpperOverlapComp ex31Partition thetaM ex31F 1 = .u ∧
     directUpperOverlapComp ex31Partition thetaM ex31F 2 = .u) ∧
    (directLowerGroupingComp ex31Partition etaM ex31Negator ex31F 0 = .p ∧
     directLowerGroupingComp ex31Partition etaM ex31Negator ex31F 1 = .p ∧
     directLowerGroupingComp ex31Partition etaM ex31Negator ex31F 2 = .r) ∧
    (directUpperCoResidComp ex31Partition etaM ex31Negator ex31F 0 = .q ∧
     directUpperCoResidComp ex31Partition etaM ex31Negator ex31F 1 = .u ∧
     directUpperCoResidComp ex31Partition etaM ex31Negator ex31F 2 = .u) ∧
    (directLowerResidComp ex31Partition thetaM ex31F 0 = .p ∧
     directLowerResidComp ex31Partition thetaM ex31F 1 = .p ∧
     directLowerResidComp ex31Partition thetaM ex31F 2 = .p) := by
  simp only [directUpperOverlapComp_def, directLowerGroupingComp_def, directUpperCoResidComp_def,
    directLowerResidComp_def, iSup_fin3, iInf_fin3]
  simp only [thetaM_resid_eq, etaM_coResid_eq]
  simp only [thetaM_apply, etaM_apply, ex31Negator_apply]
  decide

/-- Componentwise non-equalities on `EightElemLattice` showing that
`directLowerGroupingComp ex31Partition etaM ex31Negator ex31F 1 ≠ .r`,
`directUpperCoResidComp ex31Partition etaM ex31Negator ex31F 0 ≠ .u`, and
`directUpperCoResidComp ex31Partition etaM ex31Negator ex31F 1 ≠ .r`. -/
theorem not_example31_literal :
    directLowerGroupingComp ex31Partition etaM ex31Negator ex31F 1 ≠ .r ∧
    directUpperCoResidComp ex31Partition etaM ex31Negator ex31F 0 ≠ .u ∧
    directUpperCoResidComp ex31Partition etaM ex31Negator ex31F 1 ≠ .r := by
  rcases example31_transforms with ⟨_, ⟨_, hl1, _⟩, ⟨hcr0, hcr1, _⟩, _⟩
  rw [hl1, hcr0, hcr1]
  decide

end EightElemLattice

section Remark31

open unitInterval

/-- Specialization of the four direct $F$-transforms to `L = [0, 1]` with Gödel maps `θ_M, η_M`
and the standard negator `N_S(u) = 1 - u`. -/
theorem unitInterval_direct_transforms_godel_standard {X J : Type*}
    (P : LFuzzyPartition I X J) (f : LFuzzySet I X) (j : J)
    [∀ x, Decidable (f x ≤ FuzzyNegation.standard (P j x))]
    [∀ x, Decidable (P j x ≤ f x)] :
    directUpperOverlapComp P OverlapMap.godelUnitInterval f j =
        (⨆ x : X, P j x ⊓ f x) ∧
    directLowerGroupingComp P GroupingMap.godelUnitInterval FuzzyNegation.standard f j =
        (⨅ x : X, FuzzyNegation.standard (P j x) ⊔ f x) ∧
    directUpperCoResidComp P GroupingMap.godelUnitInterval FuzzyNegation.standard f j =
        (⨆ x : X, if f x ≤ FuzzyNegation.standard (P j x) then 0 else f x) ∧
    directLowerResidComp P OverlapMap.godelUnitInterval f j =
        (⨅ x : X, if P j x ≤ f x then 1 else f x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact iSup_congr fun _ ↦ rfl
  · exact iInf_congr fun _ ↦ rfl
  · refine iSup_congr fun x ↦ ?_
    change (GroupingMap.ofCoframeCoprimeTop I fun _ _ h ↦ max_eq_one_iff.mp h).coResid
      (FuzzyNegation.standard (P j x)) (f x) = _
    exact GroupingMap.coResid_ofCoframeCoprimeTop_linear _ (FuzzyNegation.standard (P j x)) (f x)
  · refine iInf_congr fun x ↦ ?_
    change (OverlapMap.ofFramePrimeBot I fun _ _ h ↦ min_eq_zero_iff.mp h).resid
      (P j x) (f x) = _
    exact OverlapMap.resid_ofFramePrimeBot_linear _ (P j x) (f x)

/-- Specialization of the four direct $F$-transforms to `L = [0, 1]` with Gödel maps `θ_M, η_M`
and an arbitrary lattice negator `N`. -/
theorem unitInterval_direct_transforms_godel {X J : Type*}
    (P : LFuzzyPartition I X J) (N : LatticeNegator I) (f : LFuzzySet I X) (j : J)
    [∀ x, Decidable (f x ≤ N (P j x))]
    [∀ x, Decidable (P j x ≤ f x)] :
    directUpperOverlapComp P OverlapMap.godelUnitInterval f j =
        (⨆ x : X, P j x ⊓ f x) ∧
    directLowerGroupingComp P GroupingMap.godelUnitInterval N f j =
        (⨅ x : X, N (P j x) ⊔ f x) ∧
    directUpperCoResidComp P GroupingMap.godelUnitInterval N f j =
        (⨆ x : X, if f x ≤ N (P j x) then 0 else f x) ∧
    directLowerResidComp P OverlapMap.godelUnitInterval f j =
        (⨅ x : X, if P j x ≤ f x then 1 else f x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact iSup_congr fun _ ↦ rfl
  · exact iInf_congr fun _ ↦ rfl
  · refine iSup_congr fun x ↦ ?_
    change (GroupingMap.ofCoframeCoprimeTop I fun _ _ h ↦ max_eq_one_iff.mp h).coResid
      (N (P j x)) (f x) = _
    exact GroupingMap.coResid_ofCoframeCoprimeTop_linear _ (N (P j x)) (f x)
  · refine iInf_congr fun x ↦ ?_
    change (OverlapMap.ofFramePrimeBot I fun _ _ h ↦ min_eq_zero_iff.mp h).resid
      (P j x) (f x) = _
    exact OverlapMap.resid_ofFramePrimeBot_linear _ (P j x) (f x)

/-- Specialization of the four direct $F$-transforms to `L = [0, 1]` with a continuous
zero-divisor-free triangular norm `T` and a continuous `1`-divisor-free triangular conorm `S`. -/
theorem unitInterval_direct_transforms_tnorm_snorm {X J : Type*}
    (P : LFuzzyPartition I X J) (T : TNorm)
    (hTcont : Continuous (fun p : I × I ↦ T p.1 p.2))
    (hTzero : ∀ x y : I, T x y = 0 → x = 0 ∨ y = 0)
    (S : SNorm) (hScont : Continuous (fun p : I × I ↦ S p.1 p.2))
    (hSone : ∀ x y : I, S x y = 1 → x = 1 ∨ y = 1)
    (N : LatticeNegator I) (f : LFuzzySet I X) (j : J) :
    let θ := T.toOverlapMap hTcont hTzero
    let η := S.toGroupingMap hScont hSone
    directUpperOverlapComp P θ f j = (⨆ x : X, T (P j x) (f x)) ∧
    directLowerGroupingComp P η N f j = (⨅ x : X, S (N (P j x)) (f x)) ∧
    directUpperCoResidComp P η N f j = (⨆ x : X, η.coResid (N (P j x)) (f x)) ∧
    directLowerResidComp P θ f j = (⨅ x : X, θ.resid (P j x) (f x)) :=
  ⟨rfl, rfl, rfl, rfl⟩

end Remark31

end ExamplesAndRemarks

end Papers.arxiv_2301_12894
