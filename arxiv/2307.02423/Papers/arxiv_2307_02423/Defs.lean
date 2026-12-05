module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Mizell, James Oxley, "Matroids
   Arising From Nested Sequences of Flats In Projective And Affine Geometries",
   arXiv:2307.02423, https://arxiv.org/abs/2307.02423, DOI: https://doi.org/10.37236/12183.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Matroid.AffineGeometry
public import PaperLib.Combinatorics.Matroid.Flat
public import PaperLib.Combinatorics.Matroid.ProjectiveGeometry
public import PaperLib.Combinatorics.Matroid.Rank

/-!
# Definitions for Nested-Flat Target Matroids (arXiv:2307.02423)

This module defines the foundational concepts for projective and affine target matroids arising
from nested sequences of flats, formalizing the definitions and core structural equivalences of
Matthew Mizell and James Oxley (`arXiv:2307.02423`) under standard Lean axioms on canonical
`Matroid`, `projGeomMatroid`, and `affGeomMatroid` carriers.

## Main declarations

- **Ambient geometries**: `Papers.«arxiv-2307.02423».projGeom`,
  `Papers.«arxiv-2307.02423».affGeom`, together with ground-set, rank, and empty-flat lemmas.
- **Ground-set `2`-colorings and monochromatic subsets**:
  `Papers.«arxiv-2307.02423».TwoColoring`, `Papers.«arxiv-2307.02423».IsMonochromatic`, and
  complementation/restriction transfer lemmas (`TwoColoring.symm`, `TwoColoring.compl_left`,
  `TwoColoring.compl_right`, `TwoColoring.restrict_flat`, `TwoColoring.restrict_sdiff`).
- **Nested sequences of flats and alternating shell unions**:
  `Papers.«arxiv-2307.02423».IsNestedFlatSeq`,
  `Papers.«arxiv-2307.02423».IsCanonicalNestedFlatSeq`,
  `Papers.«arxiv-2307.02423».nestedUnion`, and shell-membership/intersection/difference APIs.
- **Flat targets and canonicalization**:
  `Papers.«arxiv-2307.02423».IsFlatTarget`, `Papers.«arxiv-2307.02423».IsCanonicalFlatTarget`,
  `Papers.«arxiv-2307.02423».isFlatTarget_iff_isCanonicalFlatTarget`,
  `Papers.«arxiv-2307.02423».isFlatTarget_compl_iff`,
  `Papers.«arxiv-2307.02423».TwoColoring.isFlatTarget_iff`, and
  `Papers.«arxiv-2307.02423».IsFlatTarget.inter_flat`.
- **Minimal non-targets, colored flats, and hyperplane compatibility**:
  `Papers.«arxiv-2307.02423».IsMinimalNonTarget`, `Papers.«arxiv-2307.02423».IsGreenFlat`,
  `Papers.«arxiv-2307.02423».IsRedFlat`, `Papers.«arxiv-2307.02423».IsHalfGreenHalfRedFlat`,
  and `Papers.«arxiv-2307.02423».AreCompatibleInHyperplane`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2307.02423`):
- Lines 68–100 (Section 1): ambient projective and affine geometries `PG(r - 1, q)` and
  `AG(r - 1, q)`, `2`-colorings `(G, R)`, monochromatic sets, and projective/affine targets via
  even-indexed shells `F_{i + 1} \ F_i`.
- Lines 105–165 (Section 2): canonical nested sequences of flats (`F_0 = ∅` and `F_1, ..., F_k`
  distinct), equivalence with general nested flat sequences, complement symmetry between `G` and
  `R`, closure under induced restrictions (Lemma 2.2), green/red flats, and minimal non-targets.
- Lines 246–356 (Section 4): closure of affine targets under induced restrictions
  (Proposition 4.2), half-green and half-red flats in binary affine geometries, hyperplane
  restriction of projective targets (Proposition 4.7), compatibility of affine and projective
  targets across a projective hyperplane, and minimal affine non-targets.

-/

public section

namespace Papers.arxiv_2307_02423

open Set Matroid
open scoped LinearAlgebra.Projectivization

/-! ### 1. Ambient Projective and Affine Geometries -/

/-- The rank-`r` projective geometry matroid $\mathrm{PG}(r - 1, K)$ on `ℙ K (Fin r → K)`. -/
noncomputable abbrev projGeom (K : Type*) [DivisionRing K] (r : ℕ) : Matroid (ℙ K (Fin r → K)) :=
  projGeomMatroid K (Fin r → K)
/-- Definitional expansion of `projGeom`. -/
theorem projGeom_def (K : Type*) [DivisionRing K] (r : ℕ) :
    projGeom K r = projGeomMatroid K (Fin r → K) := by rfl
/-- The ground set of `projGeom K r` is `Set.univ`. -/
@[simp] theorem projGeom_ground (K : Type*) [DivisionRing K] (r : ℕ) :
    (projGeom K r).E = Set.univ := by rfl
/-- The matroid rank of `projGeom K r` is `r`. -/
theorem projGeom_rank (K : Type*) [DivisionRing K] (r : ℕ) :
    (projGeom K r).rank = r := by
  rw [projGeom_def, projGeomMatroid_rank_eq_finrank, Module.finrank_fin_fun]
/-- The empty set is a flat of `projGeom K r`. -/
theorem projGeom_isFlat_empty (K : Type*) [DivisionRing K] (r : ℕ) :
    (projGeom K r).IsFlat ∅ := (simple_iff_isFlat_empty_and_singleton.mp inferInstance).1

/-- The rank-`r` affine geometry matroid $\mathrm{AG}(r - 1, K)$ on `Fin (r - 1) → K`. -/
noncomputable abbrev affGeom (K : Type*) [DivisionRing K] (r : ℕ) : Matroid (Fin (r - 1) → K) :=
  affGeomMatroid K (Fin (r - 1) → K)
/-- Definitional expansion of `affGeom`. -/
theorem affGeom_def (K : Type*) [DivisionRing K] (r : ℕ) :
    affGeom K r = affGeomMatroid K (Fin (r - 1) → K) := by rfl
/-- The ground set of `affGeom K r` is `Set.univ`. -/
@[simp] theorem affGeom_ground (K : Type*) [DivisionRing K] (r : ℕ) :
    (affGeom K r).E = Set.univ := by rfl
/-- For `1 ≤ r`, the matroid rank of `affGeom K r` is `r`. -/
theorem affGeom_rank (K : Type*) [DivisionRing K] {r : ℕ} (hr : 1 ≤ r) :
    (affGeom K r).rank = r := by
  rw [affGeom_def, affGeomMatroid_rank_eq_finrank_add_one, Module.finrank_fin_fun,
    Nat.sub_add_cancel hr]
/-- The empty set is a flat of `affGeom K r`. -/
theorem affGeom_isFlat_empty (K : Type*) [DivisionRing K] (r : ℕ) :
    (affGeom K r).IsFlat ∅ := (simple_iff_isFlat_empty_and_singleton.mp inferInstance).1

/-! ### 2. Two-Colorings and Monochromatic Sets -/

section Coloring
variable {α : Type*} {M : Matroid α} {G R X Y F : Set α}

/-- A `2`-coloring `(G, R)` of `M` into disjoint green and red subsets with `G ∪ R = M.E`. -/
def TwoColoring {α : Type*} (M : Matroid α) (G R : Set α) : Prop := G ∪ R = M.E ∧ Disjoint G R
/-- Definitional expansion of `TwoColoring`. -/
theorem twoColoring_def (M : Matroid α) (G R : Set α) :
    TwoColoring M G R = (G ∪ R = M.E ∧ Disjoint G R) := by rfl
/-- Characterization of `TwoColoring M G R`. -/
@[simp] theorem twoColoring_iff : TwoColoring M G R ↔ G ∪ R = M.E ∧ Disjoint G R := by rfl
/-- The green and red color classes cover `M.E`. -/
theorem TwoColoring.union_eq (h : TwoColoring M G R) : G ∪ R = M.E := h.1
/-- The green and red color classes are disjoint. -/
theorem TwoColoring.disjoint (h : TwoColoring M G R) : Disjoint G R := h.2
/-- Swapping green and red preserves `TwoColoring`. -/
theorem TwoColoring.symm (h : TwoColoring M G R) : TwoColoring M R G :=
  ⟨union_comm G R ▸ h.1, h.2.symm⟩
/-- The green set `G` in `TwoColoring M G R` is contained in `M.E`. -/
theorem TwoColoring.subset_left (h : TwoColoring M G R) : G ⊆ M.E :=
  subset_union_left.trans h.1.subset
/-- The red set `R` in `TwoColoring M G R` is contained in `M.E`. -/
theorem TwoColoring.subset_right (h : TwoColoring M G R) : R ⊆ M.E :=
  subset_union_right.trans h.1.subset
/-- Any subset `G ⊆ M.E` induces the `2`-coloring `(G, M.E \ G)`. -/
theorem TwoColoring.of_compl_left (hG : G ⊆ M.E) : TwoColoring M G (M.E \ G) :=
  ⟨union_sdiff_cancel hG, disjoint_sdiff_right⟩
/-- Any subset `R ⊆ M.E` induces the `2`-coloring `(M.E \ R, R)`. -/
theorem TwoColoring.of_compl_right (hR : R ⊆ M.E) : TwoColoring M (M.E \ R) R :=
  (of_compl_left hR).symm
/-- Every element of `M.E` belongs to `G` or `R`. -/
theorem TwoColoring.mem_or_mem (h : TwoColoring M G R) {e : α} (he : e ∈ M.E) :
    e ∈ G ∨ e ∈ R := by rwa [← h.1, mem_union] at he

/-- In `TwoColoring M G R`, `R` equals `M.E \ G`. -/
theorem TwoColoring.compl_left (h : TwoColoring M G R) : R = M.E \ G := by
  ext x; refine ⟨fun hxR ↦ ⟨h.subset_right hxR, disjoint_right.mp h.2 hxR⟩, fun ⟨hxE, hxG⟩ ↦ ?_⟩
  rw [← h.1] at hxE; exact hxE.resolve_left hxG

/-- In `TwoColoring M G R`, `G` equals `M.E \ R`. -/
theorem TwoColoring.compl_right (h : TwoColoring M G R) : G = M.E \ R := h.symm.compl_left

/-- Restricting `TwoColoring M G R` to `F ⊆ M.E` gives a `2`-coloring of `M ↾ F`. -/
theorem TwoColoring.restrict_flat (h : TwoColoring M G R) (hF : F ⊆ M.E) :
    TwoColoring (M ↾ F) (G ∩ F) (R ∩ F) := by
  refine ⟨?_, h.2.mono inter_subset_left inter_subset_left⟩
  rw [← union_inter_distrib_right, h.1, inter_eq_self_of_subset_right hF, restrict_ground_eq]

/-- Restricting `TwoColoring M G R` to `M.E \ H` gives a `2`-coloring of `M ↾ (M.E \ H)`. -/
theorem TwoColoring.restrict_sdiff (h : TwoColoring M G R) (H : Set α) :
    TwoColoring (M ↾ (M.E \ H)) (G \ H) (R \ H) := by
  refine ⟨?_, h.2.mono sdiff_subset sdiff_subset⟩
  rw [← union_sdiff_distrib, h.1, restrict_ground_eq]

/-- A set `X` is monochromatic with respect to `(G, R)` if `X ⊆ G` or `X ⊆ R`. -/
def IsMonochromatic {α : Type*} (G R X : Set α) : Prop := X ⊆ G ∨ X ⊆ R
/-- Definitional expansion of `IsMonochromatic`. -/
theorem isMonochromatic_def (G R X : Set α) : IsMonochromatic G R X = (X ⊆ G ∨ X ⊆ R) := by rfl
/-- Characterization of `IsMonochromatic G R X`. -/
@[simp] theorem isMonochromatic_iff : IsMonochromatic G R X ↔ X ⊆ G ∨ X ⊆ R := by rfl
/-- Symmetry of `IsMonochromatic` in the color classes. -/
theorem IsMonochromatic.symm (h : IsMonochromatic G R X) : IsMonochromatic R G X := Or.symm h
/-- Subsets of monochromatic sets are monochromatic. -/
theorem IsMonochromatic.mono (hYX : Y ⊆ X) (h : IsMonochromatic G R X) :
    IsMonochromatic G R Y := h.imp hYX.trans hYX.trans

end Coloring

/-! ### 3. Nested Sequences of Flats and Alternating Shell Unions -/

section NestedSeq
variable {α : Type*} {M : Matroid α} {F : ℕ → Set α} {k : ℕ}

/-- A sequence `F` of length `k` is a nested sequence of flats of `M` if `F 0 = ∅`,
`F k = M.E`, `F` is monotone on `{0, ..., k}`, and every `F i` (`i ≤ k`) is a flat of `M`. -/
def IsNestedFlatSeq {α : Type*} (M : Matroid α) (F : ℕ → Set α) (k : ℕ) : Prop :=
  F 0 = ∅ ∧ F k = M.E ∧ (∀ i j, i ≤ j → j ≤ k → F i ⊆ F j) ∧ ∀ i ≤ k, M.IsFlat (F i)
/-- Definitional expansion of `IsNestedFlatSeq`. -/
theorem isNestedFlatSeq_def (M : Matroid α) (F : ℕ → Set α) (k : ℕ) :
    IsNestedFlatSeq M F k = (F 0 = ∅ ∧ F k = M.E ∧ (∀ i j, i ≤ j → j ≤ k → F i ⊆ F j) ∧
      ∀ i ≤ k, M.IsFlat (F i)) := by rfl
/-- Characterization of `IsNestedFlatSeq M F k`. -/
@[simp] theorem isNestedFlatSeq_iff :
    IsNestedFlatSeq M F k ↔ F 0 = ∅ ∧ F k = M.E ∧ (∀ i j, i ≤ j → j ≤ k → F i ⊆ F j) ∧
      ∀ i ≤ k, M.IsFlat (F i) := by rfl
/-- Initial condition `F 0 = ∅` of a nested sequence of flats. -/
theorem IsNestedFlatSeq.zero_eq (h : IsNestedFlatSeq M F k) : F 0 = ∅ := h.1
/-- Terminal condition `F k = M.E` of a nested sequence of flats. -/
theorem IsNestedFlatSeq.last_eq (h : IsNestedFlatSeq M F k) : F k = M.E := h.2.1
/-- Monotonicity of `F` across indices `i ≤ j ≤ k`. -/
theorem IsNestedFlatSeq.mono (h : IsNestedFlatSeq M F k) {i j : ℕ} (hij : i ≤ j)
    (hjk : j ≤ k) : F i ⊆ F j := h.2.2.1 i j hij hjk
/-- Stepwise inclusion `F i ⊆ F (i + 1)` for `i < k`. -/
theorem IsNestedFlatSeq.subset_succ (h : IsNestedFlatSeq M F k) {i : ℕ} (hi : i < k) :
    F i ⊆ F (i + 1) := h.mono (Nat.le_succ i) hi
/-- Every `F i` with `i ≤ k` in `IsNestedFlatSeq M F k` is a flat of `M`. -/
theorem IsNestedFlatSeq.isFlat (h : IsNestedFlatSeq M F k) {i : ℕ} (hi : i ≤ k) :
    M.IsFlat (F i) := h.2.2.2 i hi
/-- Every `F i` with `i ≤ k` in `IsNestedFlatSeq M F k` is contained in `M.E`. -/
theorem IsNestedFlatSeq.subset_ground (h : IsNestedFlatSeq M F k) {i : ℕ} (hi : i ≤ k) :
    F i ⊆ M.E := (h.isFlat hi).subset_ground
/-- Existence of a nested sequence of flats implies `M.IsFlat ∅`. -/
theorem IsNestedFlatSeq.isFlat_empty (h : IsNestedFlatSeq M F k) : M.IsFlat ∅ :=
  h.zero_eq ▸ h.isFlat (Nat.zero_le k)

/-- If `M.E` is nonempty, any nested sequence of flats has positive length `1 ≤ k`. -/
theorem IsNestedFlatSeq.pos_of_nonempty (h : IsNestedFlatSeq M F k) (hne : M.E.Nonempty) :
    1 ≤ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [← h.last_eq, h.zero_eq] at hne; exact (not_nonempty_empty hne).elim
  · exact hk

/-- A nested sequence of flats `(F_0, ..., F_k)` is canonical if `F_1, ..., F_k` are
pairwise distinct (while allowing `F_1 = F_0 = ∅`). -/
def IsCanonicalNestedFlatSeq {α : Type*} (M : Matroid α) (F : ℕ → Set α) (k : ℕ) : Prop :=
  IsNestedFlatSeq M F k ∧ ∀ i j, 1 ≤ i → i < j → j ≤ k → F i ≠ F j
/-- Definitional expansion of `IsCanonicalNestedFlatSeq`. -/
theorem isCanonicalNestedFlatSeq_def (M : Matroid α) (F : ℕ → Set α) (k : ℕ) :
    IsCanonicalNestedFlatSeq M F k =
      (IsNestedFlatSeq M F k ∧ ∀ i j, 1 ≤ i → i < j → j ≤ k → F i ≠ F j) := by rfl
/-- Characterization of `IsCanonicalNestedFlatSeq M F k`. -/
@[simp] theorem isCanonicalNestedFlatSeq_iff :
    IsCanonicalNestedFlatSeq M F k ↔
      IsNestedFlatSeq M F k ∧ ∀ i j, 1 ≤ i → i < j → j ≤ k → F i ≠ F j := by rfl
/-- Underlying nested flat sequence of a canonical nested flat sequence. -/
theorem IsCanonicalNestedFlatSeq.isNestedFlatSeq (h : IsCanonicalNestedFlatSeq M F k) :
    IsNestedFlatSeq M F k := h.1
/-- Distinctness of `F i` and `F j` for `1 ≤ i < j ≤ k`. -/
theorem IsCanonicalNestedFlatSeq.ne_of_lt (h : IsCanonicalNestedFlatSeq M F k) {i j : ℕ}
    (hi : 1 ≤ i) (hij : i < j) (hjk : j ≤ k) : F i ≠ F j := h.2 i j hi hij hjk
/-- Strict inclusion `F i ⊂ F j` for `1 ≤ i < j ≤ k` in a canonical nested flat sequence. -/
theorem IsCanonicalNestedFlatSeq.ssubset_of_lt (h : IsCanonicalNestedFlatSeq M F k) {i j : ℕ}
    (hi : 1 ≤ i) (hij : i < j) (hjk : j ≤ k) : F i ⊂ F j :=
  (h.1.mono hij.le hjk).ssubset_of_ne (h.ne_of_lt hi hij hjk)

/-- Strict rank monotonicity `M.rk (F i) < M.rk (F j)` for `1 ≤ i < j ≤ k` when `RankFinite M`. -/
theorem IsCanonicalNestedFlatSeq.rk_lt_of_lt [RankFinite M]
    (h : IsCanonicalNestedFlatSeq M F k) {i j : ℕ} (hi : 1 ≤ i) (hij : i < j)
    (hjk : j ≤ k) : M.rk (F i) < M.rk (F j) := by
  obtain ⟨e, hej, hei⟩ := exists_of_ssubset (h.ssubset_of_lt hi hij hjk)
  have heE : e ∈ M.E := h.1.subset_ground hjk hej
  have hnotcl : e ∉ M.closure (F i) := by rwa [(h.1.isFlat (hij.le.trans hjk)).closure]
  have hne : M.rk (insert e (F i)) ≠ M.rk (F i) :=
    fun heq ↦ hnotcl ((M.mem_closure_iff_rk_insert_eq (M.isRkFinite_set (F i)) heE).mpr heq)
  exact lt_of_lt_of_le (lt_of_le_of_ne (M.rk_mono (subset_insert e (F i))) hne.symm)
    (M.rk_mono (insert_subset hej (h.1.mono hij.le hjk)))

/-- In a canonical nested flat sequence on a nonempty matroid, `F (k - 1)` is a proper flat. -/
theorem IsCanonicalNestedFlatSeq.pred_ssubset_ground (h : IsCanonicalNestedFlatSeq M F k)
    (hne : M.E.Nonempty) : F (k - 1) ⊂ M.E := by
  rcases eq_or_lt_of_le (h.1.pos_of_nonempty hne) with rfl | hk2
  · simpa [h.1.zero_eq] using hne.empty_ssubset
  · exact h.1.last_eq ▸ h.ssubset_of_lt (by omega) (by omega) (by omega)

/-- The alternating union `⋃_{i < k, i even} (F (i + 1) \ F i)` of even-indexed shells. -/
def nestedUnion {α : Type*} (F : ℕ → Set α) (k : ℕ) : Set α :=
  ⋃ (i : ℕ) (_ : i < k ∧ Even i), (F (i + 1) \ F i)
/-- Definitional expansion of `nestedUnion`. -/
theorem nestedUnion_def (F : ℕ → Set α) (k : ℕ) :
    nestedUnion F k = ⋃ (i : ℕ) (_ : i < k ∧ Even i), (F (i + 1) \ F i) := by rfl
/-- Membership characterization for `nestedUnion F k`. -/
@[simp] theorem mem_nestedUnion_iff {x : α} :
    x ∈ nestedUnion F k ↔ ∃ i < k, Even i ∧ x ∈ F (i + 1) \ F i := by
  simp only [nestedUnion_def, mem_iUnion, exists_prop]
  exact ⟨fun ⟨i, ⟨hi, he⟩, hx⟩ ↦ ⟨i, hi, he, hx⟩, fun ⟨i, hi, he, hx⟩ ↦ ⟨i, ⟨hi, he⟩, hx⟩⟩
/-- At length `0`, `nestedUnion F 0` is empty. -/
@[simp] theorem nestedUnion_zero (F : ℕ → Set α) : nestedUnion F 0 = ∅ := by ext x; simp
/-- If every `F i` (`i ≤ k`) is contained in `X`, then `nestedUnion F k ⊆ X`. -/
theorem nestedUnion_subset {X : Set α} (h : ∀ i ≤ k, F i ⊆ X) : nestedUnion F k ⊆ X :=
  fun _ hx ↦ let ⟨i, hi, _, hx'⟩ := mem_nestedUnion_iff.mp hx; h (i + 1) hi hx'.1
/-- Even-indexed shells `F (i + 1) \ F i` (`i < k`) are contained in `nestedUnion F k`. -/
theorem sdiff_subset_nestedUnion_of_even {i : ℕ} (hi : i < k) (he : Even i) :
    F (i + 1) \ F i ⊆ nestedUnion F k :=
  fun _ hx ↦ mem_nestedUnion_iff.mpr ⟨i, hi, he, hx⟩

/-- Step recursion for `nestedUnion F (k + 1)`. -/
theorem nestedUnion_succ (F : ℕ → Set α) (k : ℕ) :
    nestedUnion F (k + 1) =
      if Even k then nestedUnion F k ∪ (F (k + 1) \ F k) else nestedUnion F k := by
  ext x; split_ifs with hk
  · simp only [mem_nestedUnion_iff, mem_union]
    refine ⟨fun ⟨i, hi, he, hx⟩ ↦ ?_, fun h ↦ h.elim
      (fun ⟨i, hi, he, hx⟩ ↦ ⟨i, Nat.lt_succ_of_lt hi, he, hx⟩)
      (fun hx ↦ ⟨k, Nat.lt_succ_self k, hk, hx⟩)⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hik | rfl
    · exact Or.inl ⟨i, hik, he, hx⟩
    · exact Or.inr hx
  · simp only [mem_nestedUnion_iff]
    refine ⟨fun ⟨i, hi, he, hx⟩ ↦ ?_, fun ⟨i, hi, he, hx⟩ ↦ ⟨i, Nat.lt_succ_of_lt hi, he, hx⟩⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hik | rfl
    · exact ⟨i, hik, he, hx⟩
    · exact (hk he).elim

/-- Intersecting every term of `F` with `X` commutes with `nestedUnion`. -/
theorem nestedUnion_inter (F : ℕ → Set α) (k : ℕ) (X : Set α) :
    nestedUnion (fun i ↦ F i ∩ X) k = nestedUnion F k ∩ X := by
  ext x; simp only [mem_nestedUnion_iff, mem_inter_iff, mem_sdiff]
  exact ⟨fun ⟨i, hi, he, ⟨hx1, hxX⟩, hx0⟩ ↦ ⟨⟨i, hi, he, hx1, fun h0 ↦ hx0 ⟨h0, hxX⟩⟩, hxX⟩,
    fun ⟨⟨i, hi, he, hx1, hx0⟩, hxX⟩ ↦ ⟨i, hi, he, ⟨hx1, hxX⟩, fun h ↦ hx0 h.1⟩⟩

/-- Removing `H` from every term of `F` commutes with `nestedUnion`. -/
theorem nestedUnion_sdiff (F : ℕ → Set α) (k : ℕ) (H : Set α) :
    nestedUnion (fun i ↦ F i \ H) k = nestedUnion F k \ H := by
  ext x; simp only [mem_nestedUnion_iff, mem_sdiff]
  exact ⟨fun ⟨i, hi, he, ⟨hx1, hxH⟩, hx0⟩ ↦ ⟨⟨i, hi, he, hx1, fun h0 ↦ hx0 ⟨h0, hxH⟩⟩, hxH⟩,
    fun ⟨⟨i, hi, he, hx1, hx0⟩, hxH⟩ ↦ ⟨i, hi, he, ⟨hx1, hxH⟩, fun h ↦ hx0 h.1⟩⟩

private lemma shell_index_eq_of_mono {i j : ℕ} (hmono : ∀ a b, a ≤ b → b ≤ k → F a ⊆ F b)
    (hi : i < k) (hj : j < k) {x : α} (hxi : x ∈ F (i + 1) \ F i)
    (hxj : x ∈ F (j + 1) \ F j) : i = j := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact (hxj.2 (hmono (i + 1) j hij hj.le hxi.1)).elim
  · rfl
  · exact (hxi.2 (hmono (j + 1) i hji hi.le hxj.1)).elim

private lemma exists_shell_of_mem (h0 : F 0 = ∅) :
    ∀ {m : ℕ} {x : α}, x ∈ F m → ∃ j < m, x ∈ F (j + 1) \ F j
  | 0, _, hx => by simp [h0] at hx
  | m + 1, x, hx => by
    by_cases hxm : x ∈ F m
    · obtain ⟨j, hj, hxj⟩ := exists_shell_of_mem h0 hxm
      exact ⟨j, Nat.lt_succ_of_lt hj, hxj⟩
    · exact ⟨m, Nat.lt_succ_self m, hx, hxm⟩

/-- Odd-indexed shells of a monotone sequence are disjoint from `nestedUnion F k`. -/
theorem disjoint_sdiff_nestedUnion_of_odd {i : ℕ} (hmono : ∀ a b, a ≤ b → b ≤ k → F a ⊆ F b)
    (hi : i < k) (ho : Odd i) : Disjoint (F (i + 1) \ F i) (nestedUnion F k) := by
  rw [disjoint_left]; intro x hxi hxu
  obtain ⟨j, hj, hej, hxj⟩ := mem_nestedUnion_iff.mp hxu
  exact Nat.not_even_iff_odd.mpr ho (shell_index_eq_of_mono hmono hi hj hxi hxj ▸ hej)

end NestedSeq

/-! ### 4. Flat Targets, Canonicalization, Complements, and Induced Restrictions -/

section Targets
variable {α : Type*} {M : Matroid α} {G R X H : Set α}

/-- A subset `G` is a flat target of `M` if `G = nestedUnion F k` for some nested flat sequence. -/
def IsFlatTarget {α : Type*} (M : Matroid α) (G : Set α) : Prop :=
  ∃ (k : ℕ) (F : ℕ → Set α), IsNestedFlatSeq M F k ∧ G = nestedUnion F k
/-- Definitional expansion of `IsFlatTarget`. -/
theorem isFlatTarget_def (M : Matroid α) (G : Set α) :
    IsFlatTarget M G = ∃ (k : ℕ) (F : ℕ → Set α), IsNestedFlatSeq M F k ∧ G = nestedUnion F k := by
  rfl
/-- Characterization of `IsFlatTarget M G`. -/
theorem isFlatTarget_iff :
    IsFlatTarget M G ↔ ∃ (k : ℕ) (F : ℕ → Set α), IsNestedFlatSeq M F k ∧ G = nestedUnion F k := by
  rfl

/-- A subset `G` is a canonical flat target of `M` if defined by a canonical nested sequence. -/
def IsCanonicalFlatTarget {α : Type*} (M : Matroid α) (G : Set α) : Prop :=
  ∃ (k : ℕ) (F : ℕ → Set α), IsCanonicalNestedFlatSeq M F k ∧ G = nestedUnion F k
/-- Definitional expansion of `IsCanonicalFlatTarget`. -/
theorem isCanonicalFlatTarget_def (M : Matroid α) (G : Set α) :
    IsCanonicalFlatTarget M G =
      ∃ (k : ℕ) (F : ℕ → Set α), IsCanonicalNestedFlatSeq M F k ∧ G = nestedUnion F k := by rfl
/-- Characterization of `IsCanonicalFlatTarget M G`. -/
theorem isCanonicalFlatTarget_iff :
    IsCanonicalFlatTarget M G ↔
      ∃ (k : ℕ) (F : ℕ → Set α), IsCanonicalNestedFlatSeq M F k ∧ G = nestedUnion F k := by rfl
/-- Every canonical flat target is a flat target. -/
theorem IsCanonicalFlatTarget.isFlatTarget (h : IsCanonicalFlatTarget M G) : IsFlatTarget M G :=
  let ⟨k, F, hF, hG⟩ := h; ⟨k, F, hF.1, hG⟩

private lemma nestedUnion_splice_eq {F : ℕ → Set α} {k m : ℕ} (hm1 : 1 ≤ m) (hmk : m + 2 ≤ k)
    (hmono : ∀ a b, a ≤ b → b ≤ k → F a ⊆ F b) (heq : F m = F (m + 1)) :
    nestedUnion (fun t ↦ if t < m then F t else F (t + 2)) (k - 2) = nestedUnion F k := by
  classical
  have hmerge : (F m \ F (m - 1)) ∪ (F (m + 2) \ F (m + 1)) = F (m + 2) \ F (m - 1) := by
    have h1 := hmono (m - 1) m (by omega) (by omega)
    have h2 := hmono m (m + 2) (by omega) hmk
    ext x; simp only [mem_union, mem_sdiff, ← heq]
    exact ⟨fun h ↦ h.elim (fun ⟨a, b⟩ ↦ ⟨h2 a, b⟩) (fun ⟨a, b⟩ ↦ ⟨a, fun c ↦ b (h1 c)⟩),
      fun ⟨a, b⟩ ↦ if hxm : x ∈ F m then Or.inl ⟨hxm, b⟩ else Or.inr ⟨a, hxm⟩⟩
  ext x; simp only [mem_nestedUnion_iff]; constructor
  · rintro ⟨j, hj, hej, hxj⟩
    rcases lt_trichotomy j (m - 1) with hlt | rfl | hgt
    · rw [ite_eq_left_iff.mpr fun h ↦ (h (by omega)).elim,
        ite_eq_left_iff.mpr fun h ↦ (h (by omega)).elim] at hxj
      exact ⟨j, by omega, hej, hxj⟩
    · rw [ite_eq_right_iff.mpr fun h ↦ by omega, ite_eq_left_iff.mpr fun h ↦ (h (by omega)).elim,
        show m - 1 + 1 + 2 = m + 2 by omega, ← hmerge] at hxj
      obtain ⟨r, hr⟩ := hej
      exact hxj.elim (fun hxL ↦ ⟨m - 1, by omega, ⟨r, hr⟩, by rwa [show m - 1 + 1 = m by omega]⟩)
        (fun hxR ↦ ⟨m + 1, by omega, ⟨r + 1, by omega⟩, hxR⟩)
    · rw [ite_eq_right_iff.mpr fun h ↦ by omega, ite_eq_right_iff.mpr fun h ↦ by omega] at hxj
      obtain ⟨r, hr⟩ := hej
      exact ⟨j + 2, by omega, ⟨r + 1, by omega⟩, by rwa [show j + 2 + 1 = j + 1 + 2 by omega]⟩
  · rintro ⟨i, hi, ⟨r, hr⟩, hxi⟩
    by_cases him1 : i < m - 1
    · refine ⟨i, by omega, ⟨r, hr⟩, ?_⟩
      rwa [ite_eq_left_iff.mpr fun h ↦ (h (by omega)).elim,
        ite_eq_left_iff.mpr fun h ↦ (h (by omega)).elim]
    · by_cases hieq1 : i = m - 1
      · subst hieq1; refine ⟨m - 1, by omega, ⟨r, hr⟩, ?_⟩
        rw [ite_eq_right_iff.mpr fun h ↦ by omega, ite_eq_left_iff.mpr fun h ↦ (h (by omega)).elim,
          show m - 1 + 1 + 2 = m + 2 by omega, ← hmerge]
        exact Or.inl (by rwa [show m - 1 + 1 = m by omega] at hxi)
      · by_cases hieq2 : i = m
        · subst hieq2; rw [← heq, sdiff_self] at hxi; exact hxi.elim
        · by_cases hieq3 : i = m + 1
          · subst hieq3; refine ⟨m - 1, by omega, ⟨r - 1, by omega⟩, ?_⟩
            rw [ite_eq_right_iff.mpr fun h ↦ by omega,
              ite_eq_left_iff.mpr fun h ↦ (h (by omega)).elim,
              show m - 1 + 1 + 2 = m + 2 by omega, ← hmerge]
            exact Or.inr hxi
          · refine ⟨i - 2, by omega, ⟨r - 1, by omega⟩, ?_⟩
            rw [ite_eq_right_iff.mpr fun h ↦ by omega, ite_eq_right_iff.mpr fun h ↦ by omega,
              show i - 2 + 1 + 2 = i + 1 by omega, show i - 2 + 2 = i by omega]
            exact hxi

/-- Equivalence of flat targets and canonical flat targets by removing duplicate flats. -/
theorem isFlatTarget_iff_isCanonicalFlatTarget :
    IsFlatTarget M G ↔ IsCanonicalFlatTarget M G := by
  refine ⟨?_, IsCanonicalFlatTarget.isFlatTarget⟩
  rintro ⟨k, F, hF, rfl⟩
  induction k using Nat.strong_induction_on generalizing F with
  | ind k ih =>
    by_cases hcan : ∀ i j, 1 ≤ i → i < j → j ≤ k → F i ≠ F j
    · exact ⟨k, F, ⟨hF, hcan⟩, rfl⟩
    · push Not at hcan
      obtain ⟨i, j, hi1, hij, hjk, heqij⟩ := hcan
      have heq : F i = F (i + 1) := subset_antisymm
        (hF.mono (Nat.le_succ i) (by omega)) (heqij ▸ hF.mono hij hjk)
      rcases eq_or_lt_of_le (show i + 1 ≤ k by omega) with hik | hik
      · subst hik
        have hFi : IsNestedFlatSeq M F i :=
          ⟨hF.zero_eq, heq.trans hF.last_eq, fun a b hab hbi ↦ hF.mono hab (by omega),
            fun a hai ↦ hF.isFlat (by omega)⟩
        have hU : nestedUnion F (i + 1) = nestedUnion F i := by
          rw [nestedUnion_succ, ← heq, sdiff_self, union_empty, ite_self]
        exact hU ▸ ih i (Nat.lt_succ_self i) (F := F) hFi
      · let F' : ℕ → Set α := fun t ↦ if t < i then F t else F (t + 2)
        have hF' : IsNestedFlatSeq M F' (k - 2) := by
          refine ⟨(ite_eq_left_iff.mpr fun h ↦ (h (by omega)).elim).trans hF.zero_eq, ?_, ?_, ?_⟩
          · dsimp only [F']
            rw [ite_eq_right_iff.mpr fun h ↦ by omega, show k - 2 + 2 = k by omega, hF.last_eq]
          · intro a b hab hbk; dsimp only [F']
            split_ifs <;> [exact hF.mono hab (by omega); exact hF.mono (by omega) (by omega);
              omega; exact hF.mono (by omega) (by omega)]
          · intro a hak; dsimp only [F']; split_ifs <;> exact hF.isFlat (by omega)
        obtain ⟨k'', F'', hcan'', hU''⟩ := ih (k - 2) (by omega) (F := F') hF'
        exact ⟨k'', F'', hcan'', (nestedUnion_splice_eq hi1 hik hF.2.2.1 heq).symm.trans hU''⟩

/-- Unpacks a flat target into a canonical nested sequence of flats. -/
theorem IsFlatTarget.exists_canonical (h : IsFlatTarget M G) :
    ∃ (k : ℕ) (F : ℕ → Set α), IsCanonicalNestedFlatSeq M F k ∧ G = nestedUnion F k :=
  isFlatTarget_iff_isCanonicalFlatTarget.mp h
/-- Every flat target `G` of `M` is contained in `M.E`. -/
theorem IsFlatTarget.subset_ground (h : IsFlatTarget M G) : G ⊆ M.E :=
  let ⟨_, _, hF, hG⟩ := h; hG ▸ nestedUnion_subset fun _ hi ↦ hF.subset_ground hi
/-- Existence of a flat target implies `M.IsFlat ∅`. -/
theorem IsFlatTarget.isFlat_empty (h : IsFlatTarget M G) : M.IsFlat ∅ :=
  let ⟨_, _, hF, _⟩ := h; hF.isFlat_empty

/-- If `M.IsFlat ∅`, then `∅` is a flat target of `M`. -/
theorem isFlatTarget_empty (h0 : M.IsFlat ∅) : IsFlatTarget M ∅ := by
  refine ⟨2, fun i ↦ if i ≤ 1 then ∅ else M.E, ⟨rfl, rfl, ?_, ?_⟩, ?_⟩
  · intro i j hij _; dsimp only
    split_ifs <;> [exact Subset.rfl; exact empty_subset _; omega; exact Subset.rfl]
  · intro i _; dsimp only; split_ifs <;> [exact h0; exact M.ground_isFlat]
  · symm; ext x
    simp only [mem_nestedUnion_iff, mem_empty_iff_false, iff_false, not_exists, not_and]
    rintro i hi ⟨r, rfl⟩ hmem; obtain rfl : r = 0 := by omega
    simp at hmem

/-- In any loopless matroid `M`, `∅` is a flat target. -/
theorem isFlatTarget_empty_of_loopless (M : Matroid α) [M.Loopless] : IsFlatTarget M ∅ :=
  isFlatTarget_empty (isFlat_iff_closure_eq.mpr (M.closure_empty.trans M.loops_eq_empty))

/-- If `M.IsFlat ∅`, then `M.E` is a flat target of `M`. -/
theorem isFlatTarget_ground (h0 : M.IsFlat ∅) : IsFlatTarget M M.E := by
  refine ⟨1, fun i ↦ if i = 0 then ∅ else M.E, ⟨rfl, rfl, ?_, ?_⟩, ?_⟩
  · intro i j hij _; dsimp only
    split_ifs <;> [exact Subset.rfl; exact empty_subset _; omega; exact Subset.rfl]
  · intro i _; dsimp only; split_ifs <;> [exact h0; exact M.ground_isFlat]
  · ext x; simp only [mem_nestedUnion_iff]
    refine ⟨fun hx ↦ ⟨0, Nat.zero_lt_one, ⟨0, rfl⟩, by simp [hx]⟩, fun ⟨i, hi, _, hx⟩ ↦ ?_⟩
    obtain rfl : i = 0 := by omega
    simpa using hx

/-- In any loopless matroid `M`, `M.E` is a flat target. -/
theorem isFlatTarget_ground_of_loopless (M : Matroid α) [M.Loopless] : IsFlatTarget M M.E :=
  isFlatTarget_ground (isFlat_iff_closure_eq.mpr (M.closure_empty.trans M.loops_eq_empty))

private lemma isFlatTarget_compl_of_isFlatTarget (h : IsFlatTarget M G) :
    IsFlatTarget M (M.E \ G) := by
  classical
  obtain ⟨k, F, hF, rfl⟩ := h
  let F' : ℕ → Set α := fun i ↦ if i = 0 then ∅ else F (i - 1)
  refine ⟨k + 1, F', ⟨rfl, hF.last_eq, ?_, ?_⟩, ?_⟩
  · intro i j hij _; dsimp only [F']
    split_ifs <;> [exact Subset.rfl; exact empty_subset _; omega;
      exact hF.mono (by omega) (by omega)]
  · intro i hi; dsimp only [F']
    split_ifs <;> [exact hF.isFlat_empty; exact hF.isFlat (by omega)]
  · ext x; simp only [mem_sdiff, mem_nestedUnion_iff]; constructor
    · rintro ⟨hxE, hnot⟩; rw [← hF.last_eq] at hxE
      obtain ⟨j, hj, hxj⟩ := exists_shell_of_mem hF.zero_eq hxE
      obtain ⟨r, rfl⟩ := Nat.not_even_iff_odd.mp fun hej ↦ hnot ⟨j, hj, hej, hxj⟩
      exact ⟨2 * r + 2, by omega, ⟨r + 1, by omega⟩, by simpa [F'] using hxj⟩
    · rintro ⟨i, hi, hei, hxi⟩
      rcases eq_or_ne i 0 with rfl | hi0
      · simp [F', hF.zero_eq] at hxi
      · have hxi' : x ∈ F i \ F (i - 1) := by simpa [F', hi0] using hxi
        refine ⟨hF.subset_ground (by omega) hxi'.1, fun ⟨j, hj, hej, hxj⟩ ↦ ?_⟩
        have hxi'' : x ∈ F ((i - 1) + 1) \ F (i - 1) := by
          rwa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hi0)]
        have hij := shell_index_eq_of_mono hF.2.2.1 (by omega) hj hxi'' hxj
        subst hij; obtain ⟨r, hr⟩ := hej; obtain ⟨s, hs⟩ := hei; omega

/-- Complement symmetry: for `G ⊆ M.E`, `G` is a flat target iff `M.E \ G` is a flat target. -/
theorem isFlatTarget_compl_iff (hG : G ⊆ M.E) :
    IsFlatTarget M G ↔ IsFlatTarget M (M.E \ G) :=
  ⟨isFlatTarget_compl_of_isFlatTarget, fun h ↦ by
    simpa [sdiff_sdiff_cancel_left hG] using isFlatTarget_compl_of_isFlatTarget h⟩

/-- For any `2`-coloring `(G, R)` of `M`, `G` is a flat target iff `R` is a flat target. -/
theorem TwoColoring.isFlatTarget_iff (h : TwoColoring M G R) :
    IsFlatTarget M G ↔ IsFlatTarget M R :=
  h.compl_left ▸ isFlatTarget_compl_iff h.subset_left

private lemma restrict_isFlat_of_isFlat_subset {X Y : Set α} (hX : X ⊆ M.E) (hY : M.IsFlat Y)
    (hYX : Y ⊆ X) : (M ↾ X).IsFlat Y := by
  rw [isFlat_iff_closure_eq, restrict_closure_eq M hYX hX, hY.closure,
    inter_eq_self_of_subset_left hYX]

/-- Closure of flat targets under induced restrictions to any flat `X` of `M`. -/
theorem IsFlatTarget.inter_flat (hG : IsFlatTarget M G) (hX : M.IsFlat X) :
    IsFlatTarget (M ↾ X) (G ∩ X) := by
  obtain ⟨k, F, hF, rfl⟩ := hG
  refine ⟨k, fun i ↦ F i ∩ X, ⟨by simp [hF.zero_eq], ?_,
    fun i j hij hjk ↦ inter_subset_inter_left X (hF.mono hij hjk),
    fun i hi ↦ restrict_isFlat_of_isFlat_subset hX.subset_ground ((hF.isFlat hi).inter hX)
      inter_subset_right⟩, (nestedUnion_inter F k X).symm⟩
  dsimp only; rw [hF.last_eq, inter_eq_self_of_subset_right hX.subset_ground, restrict_ground_eq]

/-- Restricting a flat target `G` of `M` by deleting `H` gives a flat target of `M ↾ (M.E \ H)`. -/
theorem IsFlatTarget.sdiff (hG : IsFlatTarget M G) (H : Set α) :
    IsFlatTarget (M ↾ (M.E \ H)) (G \ H) := by
  obtain ⟨k, F, hF, rfl⟩ := hG
  refine ⟨k, fun i ↦ F i \ H, ⟨by simp [hF.zero_eq],
    by dsimp only; rw [hF.last_eq, restrict_ground_eq],
    fun i j hij hjk ↦ sdiff_subset_sdiff_left (hF.mono hij hjk), ?_⟩,
    (nestedUnion_sdiff F k H).symm⟩
  intro i hi; dsimp only
  have hsub : F i \ H ⊆ M.E \ H := sdiff_subset_sdiff_left (hF.subset_ground hi)
  rw [isFlat_iff_closure_eq]
  refine Subset.antisymm ?_ ((M ↾ (M.E \ H)).subset_closure (F i \ H)
    (by rwa [restrict_ground_eq]))
  rw [restrict_closure_eq M hsub sdiff_subset]
  have hcl : M.closure (F i \ H) ⊆ F i :=
    (M.closure_subset_closure sdiff_subset).trans (hF.isFlat hi).closure.subset
  exact fun x ⟨hxcl, _, hxH⟩ ↦ ⟨hcl hxcl, hxH⟩

end Targets

/-! ### 5. Minimal Non-Targets, Colored Flats, and Hyperplane Compatibility -/

section MinimalAndColoredFlats
variable {α : Type*} {M : Matroid α} {G R F H : Set α}

/-- `G ⊆ M.E` is a minimal non-target of `M` if `G` is not a flat target of `M`, yet every
proper flat restriction `G ∩ F` (`F ⊂ M.E`) is a flat target of `M ↾ F`. -/
def IsMinimalNonTarget {α : Type*} (M : Matroid α) (G : Set α) : Prop :=
  G ⊆ M.E ∧ ¬ IsFlatTarget M G ∧ ∀ F, M.IsFlat F → F ⊂ M.E → IsFlatTarget (M ↾ F) (G ∩ F)
/-- Definitional expansion of `IsMinimalNonTarget`. -/
theorem isMinimalNonTarget_def (M : Matroid α) (G : Set α) :
    IsMinimalNonTarget M G = (G ⊆ M.E ∧ ¬ IsFlatTarget M G ∧
      ∀ F, M.IsFlat F → F ⊂ M.E → IsFlatTarget (M ↾ F) (G ∩ F)) := by rfl
/-- Characterization of `IsMinimalNonTarget M G`. -/
@[simp] theorem isMinimalNonTarget_iff :
    IsMinimalNonTarget M G ↔ G ⊆ M.E ∧ ¬ IsFlatTarget M G ∧
      ∀ F, M.IsFlat F → F ⊂ M.E → IsFlatTarget (M ↾ F) (G ∩ F) := by rfl
/-- A minimal non-target `G` is contained in `M.E`. -/
theorem IsMinimalNonTarget.subset_ground (h : IsMinimalNonTarget M G) : G ⊆ M.E := h.1
/-- A minimal non-target `G` is not a flat target of `M`. -/
theorem IsMinimalNonTarget.not_isFlatTarget (h : IsMinimalNonTarget M G) :
    ¬ IsFlatTarget M G := h.2.1
/-- Every proper flat restriction of a minimal non-target is a flat target. -/
theorem IsMinimalNonTarget.inter_flat (h : IsMinimalNonTarget M G) (hF : M.IsFlat F)
    (hFss : F ⊂ M.E) : IsFlatTarget (M ↾ F) (G ∩ F) := h.2.2 F hF hFss
/-- If `G` is a minimal non-target in `TwoColoring M G R`, then `R` is not a flat target. -/
theorem TwoColoring.not_isFlatTarget_right_of_isMinimalNonTarget (hc : TwoColoring M G R)
    (hG : IsMinimalNonTarget M G) : ¬ IsFlatTarget M R :=
  fun hR ↦ hG.not_isFlatTarget (hc.isFlatTarget_iff.mpr hR)

/-- A flat `F` of `M` is green if `G ∩ F` has full rank `M.rk F`. -/
def IsGreenFlat {α : Type*} (M : Matroid α) (G F : Set α) : Prop :=
  M.IsFlat F ∧ M.rk (G ∩ F) = M.rk F
/-- Definitional expansion of `IsGreenFlat`. -/
theorem isGreenFlat_def (M : Matroid α) (G F : Set α) :
    IsGreenFlat M G F = (M.IsFlat F ∧ M.rk (G ∩ F) = M.rk F) := by rfl
/-- Characterization of `IsGreenFlat M G F`. -/
@[simp] theorem isGreenFlat_iff :
    IsGreenFlat M G F ↔ M.IsFlat F ∧ M.rk (G ∩ F) = M.rk F := by rfl
/-- A green flat is a flat of `M`. -/
theorem IsGreenFlat.isFlat (h : IsGreenFlat M G F) : M.IsFlat F := h.1
/-- The green subset `G ∩ F` of a green flat `F` has rank `M.rk F`. -/
theorem IsGreenFlat.rk_inter_eq (h : IsGreenFlat M G F) : M.rk (G ∩ F) = M.rk F := h.2
/-- Any flat `F ⊆ G` is a green flat. -/
theorem IsGreenFlat.of_subset (hF : M.IsFlat F) (hFG : F ⊆ G) : IsGreenFlat M G F :=
  ⟨hF, by rw [inter_eq_self_of_subset_right hFG]⟩

/-- A flat `F` of `M` is red if `R ∩ F` has full rank `M.rk F`. -/
def IsRedFlat {α : Type*} (M : Matroid α) (R F : Set α) : Prop :=
  M.IsFlat F ∧ M.rk (R ∩ F) = M.rk F
/-- Definitional expansion of `IsRedFlat`. -/
theorem isRedFlat_def (M : Matroid α) (R F : Set α) :
    IsRedFlat M R F = (M.IsFlat F ∧ M.rk (R ∩ F) = M.rk F) := by rfl
/-- Characterization of `IsRedFlat M R F`. -/
@[simp] theorem isRedFlat_iff : IsRedFlat M R F ↔ M.IsFlat F ∧ M.rk (R ∩ F) = M.rk F := by rfl
/-- Color-duality equivalence `IsRedFlat M R F ↔ IsGreenFlat M R F`. -/
theorem isRedFlat_iff_isGreenFlat : IsRedFlat M R F ↔ IsGreenFlat M R F := by rfl
/-- A red flat is a flat of `M`. -/
theorem IsRedFlat.isFlat (h : IsRedFlat M R F) : M.IsFlat F := h.1
/-- The red subset `R ∩ F` of a red flat `F` has rank `M.rk F`. -/
theorem IsRedFlat.rk_inter_eq (h : IsRedFlat M R F) : M.rk (R ∩ F) = M.rk F := h.2
/-- Any flat `F ⊆ R` is a red flat. -/
theorem IsRedFlat.of_subset (hF : M.IsFlat F) (hFR : F ⊆ R) : IsRedFlat M R F :=
  ⟨hF, by rw [inter_eq_self_of_subset_right hFR]⟩

/-- A positive-rank flat `F` of `M` is half-green and half-red if both `G ∩ F` and `R ∩ F`
are flats of `M` of rank `M.rk F - 1` (stated additively as `M.rk (· ∩ F) + 1 = M.rk F`). -/
def IsHalfGreenHalfRedFlat {α : Type*} (M : Matroid α) (G R F : Set α) : Prop :=
  M.IsFlat F ∧ 1 ≤ M.rk F ∧ M.rk (G ∩ F) + 1 = M.rk F ∧ M.rk (R ∩ F) + 1 = M.rk F ∧
    M.IsFlat (G ∩ F) ∧ M.IsFlat (R ∩ F)
/-- Definitional expansion of `IsHalfGreenHalfRedFlat`. -/
theorem isHalfGreenHalfRedFlat_def (M : Matroid α) (G R F : Set α) :
    IsHalfGreenHalfRedFlat M G R F = (M.IsFlat F ∧ 1 ≤ M.rk F ∧ M.rk (G ∩ F) + 1 = M.rk F ∧
      M.rk (R ∩ F) + 1 = M.rk F ∧ M.IsFlat (G ∩ F) ∧ M.IsFlat (R ∩ F)) := by rfl
/-- Characterization of `IsHalfGreenHalfRedFlat M G R F`. -/
@[simp] theorem isHalfGreenHalfRedFlat_iff :
    IsHalfGreenHalfRedFlat M G R F ↔ M.IsFlat F ∧ 1 ≤ M.rk F ∧ M.rk (G ∩ F) + 1 = M.rk F ∧
      M.rk (R ∩ F) + 1 = M.rk F ∧ M.IsFlat (G ∩ F) ∧ M.IsFlat (R ∩ F) := by rfl
/-- A half-green and half-red flat is a flat of `M`. -/
theorem IsHalfGreenHalfRedFlat.isFlat (h : IsHalfGreenHalfRedFlat M G R F) : M.IsFlat F := h.1
/-- A half-green and half-red flat has positive rank `1 ≤ M.rk F`. -/
theorem IsHalfGreenHalfRedFlat.one_le_rk (h : IsHalfGreenHalfRedFlat M G R F) : 1 ≤ M.rk F :=
  h.2.1
/-- Green rank identity `M.rk (G ∩ F) + 1 = M.rk F` for a half-green and half-red flat. -/
theorem IsHalfGreenHalfRedFlat.rk_green_add_one (h : IsHalfGreenHalfRedFlat M G R F) :
    M.rk (G ∩ F) + 1 = M.rk F := h.2.2.1
/-- Red rank identity `M.rk (R ∩ F) + 1 = M.rk F` for a half-green and half-red flat. -/
theorem IsHalfGreenHalfRedFlat.rk_red_add_one (h : IsHalfGreenHalfRedFlat M G R F) :
    M.rk (R ∩ F) + 1 = M.rk F := h.2.2.2.1
/-- Green intersection `G ∩ F` of a half-green and half-red flat is a flat of `M`. -/
theorem IsHalfGreenHalfRedFlat.isFlat_green (h : IsHalfGreenHalfRedFlat M G R F) :
    M.IsFlat (G ∩ F) := h.2.2.2.2.1
/-- Red intersection `R ∩ F` of a half-green and half-red flat is a flat of `M`. -/
theorem IsHalfGreenHalfRedFlat.isFlat_red (h : IsHalfGreenHalfRedFlat M G R F) :
    M.IsFlat (R ∩ F) := h.2.2.2.2.2
/-- Symmetry of `IsHalfGreenHalfRedFlat` under swapping `G` and `R`. -/
theorem IsHalfGreenHalfRedFlat.symm (h : IsHalfGreenHalfRedFlat M G R F) :
    IsHalfGreenHalfRedFlat M R G F :=
  ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.1, h.2.2.2.2.2, h.2.2.2.2.1⟩
/-- A half-green and half-red flat is not green. -/
theorem IsHalfGreenHalfRedFlat.not_isGreenFlat (h : IsHalfGreenHalfRedFlat M G R F) :
    ¬ IsGreenFlat M G F := by intro ⟨_, _⟩; have := h.2.2.1; omega
/-- A half-green and half-red flat is not red. -/
theorem IsHalfGreenHalfRedFlat.not_isRedFlat (h : IsHalfGreenHalfRedFlat M G R F) :
    ¬ IsRedFlat M R F := h.symm.not_isGreenFlat

/-- In a rank-finite matroid, `G ∩ F` is a hyperplane of `M ↾ F` when `F` is half-green and
half-red. -/
theorem IsHalfGreenHalfRedFlat.isHyperplane_green [RankFinite M]
    (h : IsHalfGreenHalfRedFlat M G R F) : (M ↾ F).IsHyperplane (G ∩ F) := by
  rw [isHyperplane_iff_rk_add_one_eq_rank]
  refine ⟨restrict_isFlat_of_isFlat_subset h.1.subset_ground h.2.2.2.2.1 inter_subset_right, ?_⟩
  rw [restrict_rk_eq M inter_subset_right, ← rk_ground, restrict_ground_eq,
    restrict_rk_eq M Subset.rfl]
  exact h.2.2.1

/-- In a rank-finite matroid, `R ∩ F` is a hyperplane of `M ↾ F` when `F` is half-green and
half-red. -/
theorem IsHalfGreenHalfRedFlat.isHyperplane_red [RankFinite M]
    (h : IsHalfGreenHalfRedFlat M G R F) : (M ↾ F).IsHyperplane (R ∩ F) :=
  h.symm.isHyperplane_green

/-- Compatibility across a hyperplane `H` of `M`: `H` is a hyperplane of `M`, `G \ H` is a
flat target of `M ↾ (M.E \ H)`, `G ∩ H` is a flat target of `M ↾ H`, and `G` is a flat target
of `M`. -/
def AreCompatibleInHyperplane {α : Type*} (M : Matroid α) (H G : Set α) : Prop :=
  M.IsHyperplane H ∧ IsFlatTarget (M ↾ (M.E \ H)) (G \ H) ∧
    IsFlatTarget (M ↾ H) (G ∩ H) ∧ IsFlatTarget M G
/-- Definitional expansion of `AreCompatibleInHyperplane`. -/
theorem areCompatibleInHyperplane_def (M : Matroid α) (H G : Set α) :
    AreCompatibleInHyperplane M H G = (M.IsHyperplane H ∧ IsFlatTarget (M ↾ (M.E \ H)) (G \ H) ∧
      IsFlatTarget (M ↾ H) (G ∩ H) ∧ IsFlatTarget M G) := by rfl
/-- Characterization of `AreCompatibleInHyperplane M H G`. -/
@[simp] theorem areCompatibleInHyperplane_iff :
    AreCompatibleInHyperplane M H G ↔ M.IsHyperplane H ∧ IsFlatTarget (M ↾ (M.E \ H)) (G \ H) ∧
      IsFlatTarget (M ↾ H) (G ∩ H) ∧ IsFlatTarget M G := by rfl
/-- Ambient hyperplane condition from `AreCompatibleInHyperplane`. -/
theorem AreCompatibleInHyperplane.isHyperplane (h : AreCompatibleInHyperplane M H G) :
    M.IsHyperplane H := h.1
/-- Affine-complement target condition from `AreCompatibleInHyperplane`. -/
theorem AreCompatibleInHyperplane.isFlatTarget_sdiff (h : AreCompatibleInHyperplane M H G) :
    IsFlatTarget (M ↾ (M.E \ H)) (G \ H) := h.2.1
/-- Hyperplane-restriction target condition from `AreCompatibleInHyperplane`. -/
theorem AreCompatibleInHyperplane.isFlatTarget_inter (h : AreCompatibleInHyperplane M H G) :
    IsFlatTarget (M ↾ H) (G ∩ H) := h.2.2.1
/-- Ambient target condition from `AreCompatibleInHyperplane`. -/
theorem AreCompatibleInHyperplane.isFlatTarget (h : AreCompatibleInHyperplane M H G) :
    IsFlatTarget M G := h.2.2.2

/-- Complement symmetry of `AreCompatibleInHyperplane` across a `2`-coloring `(G, R)`. -/
theorem TwoColoring.areCompatibleInHyperplane_iff (hc : TwoColoring M G R) :
    AreCompatibleInHyperplane M H G ↔ AreCompatibleInHyperplane M H R := by
  rw [areCompatibleInHyperplane_def, areCompatibleInHyperplane_def]
  refine and_congr_right fun hH ↦ ?_
  rw [(hc.restrict_sdiff H).isFlatTarget_iff,
    (hc.restrict_flat hH.subset_ground).isFlatTarget_iff, hc.isFlatTarget_iff]

end MinimalAndColoredFlats

end Papers.arxiv_2307_02423
