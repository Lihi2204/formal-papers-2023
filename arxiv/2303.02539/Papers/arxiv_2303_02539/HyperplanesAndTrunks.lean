module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Barnhill, Ruriko Yoshida, Keiji
   Miura, "Maximum Inscribed and Minimum Enclosing Tropical Balls of Tropical Polytopes and
   Applications to Volume Estimation and Uniform Sampling", arXiv:2303.02539,
   https://arxiv.org/abs/2303.02539. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_02539.TropicalTorus
public import TauCeti.Analysis.Convex.Polyhedron.Basic

/-!
# Tropical Hyperplanes, Arrangements, Covector Decompositions, and Dimension

This module formalizes the tropical hyperplane geometry, hyperplane arrangements, difference-bound
polyhedra, covector decompositions, the bounded subcomplex theorem, and
tropical affine dimension (`tropDim`) of `main.tex` (Section 2) under
standard Lean axioms. Trunks, tentacles, and `\label{fig:trunk_ex}` are formalized in
`Papers.arxiv_2303_02539.TrunksAndTentacles` and `Papers.arxiv_2303_02539.TrunkExamples`.

## Main declarations

* `Papers.arxiv_2303_02539.maxTropHyperplane`,
  `Papers.arxiv_2303_02539.minTropHyperplane`
* `Papers.arxiv_2303_02539.openMaxSector`,
  `Papers.arxiv_2303_02539.closedMaxSector`,
  `Papers.arxiv_2303_02539.openMinSector`,
  `Papers.arxiv_2303_02539.closedMinSector`
* `Papers.arxiv_2303_02539.maxHyperplaneArrangement`,
  `Papers.arxiv_2303_02539.minHyperplaneArrangement`
* `Papers.arxiv_2303_02539.diffBoundPolyhedron`,
  `Papers.arxiv_2303_02539.covectorCell`,
  `Papers.arxiv_2303_02539.covectorCells`,
  `Papers.arxiv_2303_02539.covectorDecomp`,
  `Papers.arxiv_2303_02539.boundedSubcomplex`,
  `Papers.arxiv_2303_02539.tconv_eq_boundedSubcomplex`
* `Papers.arxiv_2303_02539.tropDim`,
  `Papers.arxiv_2303_02539.tropDim_le_pred`,
  `Papers.arxiv_2303_02539.le_tropDim_of_convex_subset`

## Source correspondence

* `\label{def:trop_hyp}`: `maxTropHyperplane`, `minTropHyperplane`,
  `mem_maxTropHyperplane_iff`, `mem_minTropHyperplane_iff`.
* `\label{def:sector}`: `openMaxSector`, `closedMaxSector`, `openMinSector`, `closedMinSector`,
  `isOpen_openMaxSector`, `isOpen_openMinSector`, `isClosed_closedMaxSector`,
  `isClosed_closedMinSector`, `convex_closedMaxSector`, `convex_closedMinSector`,
  `isConvexPolyhedron_closedMinSector`, `isTropConvex_closedMinSector`,
  `iUnion_closedMinSector_eq_univ`, `disjoint_openMinSector`,
  `compl_minTropHyperplane_eq_iUnion_openMinSector`.
* `\label{def:arrange}`: `maxHyperplaneArrangement`, `minHyperplaneArrangement`.
* `\label{def:cells}`, `\label{def:subcomplex}`: `diffBoundPolyhedron`, `covectorCell`,
  `covectorCells`, `covectorDecomp`, `boundedSubcomplex`, `isPolytrope_of_mem_covectorDecomp`.
* `\label{thm:min_hyp}`: `tconv_eq_boundedSubcomplex`.
* Section 2, dimension: `tropDim`, `tropDim_le_pred`, `le_tropDim_of_convex_subset`.

## Formalization Notes

None in this module. (The closure omission in `\label{def:trunk}` is documented in
`Papers.arxiv_2303_02539.TrunksAndTentacles`.)
-/

@[expose] public section

namespace Papers.arxiv_2303_02539

/-! ### 1. Tropical Hyperplanes, Sectors, and Hyperplane Arrangements -/

/-- The max-tropical hyperplane `H_ω^{max}` in `TropProjTorus e`: points `x` where representative
lifts `w, u` of `ω, x` attain `max_k (w k + u k)` at least twice. -/
def maxTropHyperplane {e : ℕ} (ω : TropProjTorus e) : Set (TropProjTorus e) :=
  {x | ∃ (w u : Fin e → ℝ), mkProj w = ω ∧ mkProj u = x ∧
    ∃ i j : Fin e, i ≠ j ∧ (∀ k : Fin e, w k + u k ≤ w i + u i) ∧
      (∀ k : Fin e, w k + u k ≤ w j + u j)}

/-- The min-tropical hyperplane `H_ω^{min}` in `TropProjTorus e`: points `x` where representative
lifts `w, u` of `ω, x` attain `min_k (w k + u k)` at least twice. -/
def minTropHyperplane {e : ℕ} (ω : TropProjTorus e) : Set (TropProjTorus e) :=
  {x | ∃ (w u : Fin e → ℝ), mkProj w = ω ∧ mkProj u = x ∧
    ∃ i j : Fin e, i ≠ j ∧ (∀ k : Fin e, w i + u i ≤ w k + u k) ∧
      (∀ k : Fin e, w j + u j ≤ w k + u k)}

theorem maxTropHyperplane_def {e : ℕ} (ω : TropProjTorus e) :
    maxTropHyperplane ω =
      {x | ∃ (w u : Fin e → ℝ), mkProj w = ω ∧ mkProj u = x ∧
        ∃ i j : Fin e, i ≠ j ∧ (∀ k : Fin e, w k + u k ≤ w i + u i) ∧
          (∀ k : Fin e, w k + u k ≤ w j + u j)} := rfl

theorem minTropHyperplane_def {e : ℕ} (ω : TropProjTorus e) :
    minTropHyperplane ω =
      {x | ∃ (w u : Fin e → ℝ), mkProj w = ω ∧ mkProj u = x ∧
        ∃ i j : Fin e, i ≠ j ∧ (∀ k : Fin e, w i + u i ≤ w k + u k) ∧
          (∀ k : Fin e, w j + u j ≤ w k + u k)} := rfl

theorem mem_maxTropHyperplane_of_reps {e : ℕ} {ω x : TropProjTorus e} {w u : Fin e → ℝ}
    (hw : mkProj w = ω) (hu : mkProj u = x) :
    x ∈ maxTropHyperplane ω ↔
      ∃ i j : Fin e, i ≠ j ∧ (∀ k : Fin e, w k + u k ≤ w i + u i) ∧
        (∀ k : Fin e, w k + u k ≤ w j + u j) := by
  constructor
  · rintro ⟨w', u', hw', hu', i, j, hij, hi, hj⟩
    rw [← hw, mkProj_eq_mkProj_iff] at hw'
    rw [← hu, mkProj_eq_mkProj_iff] at hu'
    obtain ⟨cw, hcw⟩ := hw'
    obtain ⟨cu, hcu⟩ := hu'
    refine ⟨i, j, hij, fun k ↦ ?_, fun k ↦ ?_⟩
    · have hk := hi k; rw [hcw k, hcu k, hcw i, hcu i] at hk; linarith
    · have hk := hj k; rw [hcw k, hcu k, hcw j, hcu j] at hk; linarith
  · exact fun h ↦ ⟨w, u, hw, hu, h⟩

theorem mem_minTropHyperplane_of_reps {e : ℕ} {ω x : TropProjTorus e} {w u : Fin e → ℝ}
    (hw : mkProj w = ω) (hu : mkProj u = x) :
    x ∈ minTropHyperplane ω ↔
      ∃ i j : Fin e, i ≠ j ∧ (∀ k : Fin e, w i + u i ≤ w k + u k) ∧
        (∀ k : Fin e, w j + u j ≤ w k + u k) := by
  constructor
  · rintro ⟨w', u', hw', hu', i, j, hij, hi, hj⟩
    rw [← hw, mkProj_eq_mkProj_iff] at hw'
    rw [← hu, mkProj_eq_mkProj_iff] at hu'
    obtain ⟨cw, hcw⟩ := hw'
    obtain ⟨cu, hcu⟩ := hu'
    refine ⟨i, j, hij, fun k ↦ ?_, fun k ↦ ?_⟩
    · have hk := hi k; rw [hcw k, hcu k, hcw i, hcu i] at hk; linarith
    · have hk := hj k; rw [hcw k, hcu k, hcw j, hcu j] at hk; linarith
  · exact fun h ↦ ⟨w, u, hw, hu, h⟩

theorem mem_maxTropHyperplane_iff {e : ℕ} [NeZero e] (ω x : TropProjTorus e) :
    x ∈ maxTropHyperplane ω ↔
      ∃ i j : Fin e, i ≠ j ∧
        (∀ k : Fin e, normVec ω k + normVec x k ≤ normVec ω i + normVec x i) ∧
        (∀ k : Fin e, normVec ω k + normVec x k ≤ normVec ω j + normVec x j) :=
  mem_maxTropHyperplane_of_reps (mkProj_normVec ω) (mkProj_normVec x)

theorem mem_minTropHyperplane_iff {e : ℕ} [NeZero e] (ω x : TropProjTorus e) :
    x ∈ minTropHyperplane ω ↔
      ∃ i j : Fin e, i ≠ j ∧
        (∀ k : Fin e, normVec ω i + normVec x i ≤ normVec ω k + normVec x k) ∧
        (∀ k : Fin e, normVec ω j + normVec x j ≤ normVec ω k + normVec x k) :=
  mem_minTropHyperplane_of_reps (mkProj_normVec ω) (mkProj_normVec x)

/-- Open max-tropical sector `S_ω^{i,max}` where `ω i + x i > ω j + x j` for all `j ≠ i`. -/
def openMaxSector {e : ℕ} (ω : TropProjTorus e) (i : Fin e) : Set (TropProjTorus e) :=
  {x | ∃ (w u : Fin e → ℝ), mkProj w = ω ∧ mkProj u = x ∧
    ∀ j : Fin e, j ≠ i → w j + u j < w i + u i}

/-- Closed max-tropical sector `\overline{S}_ω^{i,max}` where `ω i + x i ≥ ω j + x j`. -/
def closedMaxSector {e : ℕ} (ω : TropProjTorus e) (i : Fin e) : Set (TropProjTorus e) :=
  {x | ∃ (w u : Fin e → ℝ), mkProj w = ω ∧ mkProj u = x ∧
    ∀ j : Fin e, j ≠ i → w j + u j ≤ w i + u i}

/-- Open min-tropical sector `S_ω^{i,min}` where `ω i + x i < ω j + x j` for all `j ≠ i`. -/
def openMinSector {e : ℕ} (ω : TropProjTorus e) (i : Fin e) : Set (TropProjTorus e) :=
  {x | ∃ (w u : Fin e → ℝ), mkProj w = ω ∧ mkProj u = x ∧
    ∀ j : Fin e, j ≠ i → w i + u i < w j + u j}

/-- Closed min-tropical sector `\overline{S}_ω^{i,min}` where `ω i + x i ≤ ω j + x j`. -/
def closedMinSector {e : ℕ} (ω : TropProjTorus e) (i : Fin e) : Set (TropProjTorus e) :=
  {x | ∃ (w u : Fin e → ℝ), mkProj w = ω ∧ mkProj u = x ∧
    ∀ j : Fin e, j ≠ i → w i + u i ≤ w j + u j}

theorem openMaxSector_def {e : ℕ} (ω : TropProjTorus e) (i : Fin e) :
    openMaxSector ω i =
      {x | ∃ (w u : Fin e → ℝ), mkProj w = ω ∧ mkProj u = x ∧
        ∀ j : Fin e, j ≠ i → w j + u j < w i + u i} := rfl

theorem closedMaxSector_def {e : ℕ} (ω : TropProjTorus e) (i : Fin e) :
    closedMaxSector ω i =
      {x | ∃ (w u : Fin e → ℝ), mkProj w = ω ∧ mkProj u = x ∧
        ∀ j : Fin e, j ≠ i → w j + u j ≤ w i + u i} := rfl

theorem openMinSector_def {e : ℕ} (ω : TropProjTorus e) (i : Fin e) :
    openMinSector ω i =
      {x | ∃ (w u : Fin e → ℝ), mkProj w = ω ∧ mkProj u = x ∧
        ∀ j : Fin e, j ≠ i → w i + u i < w j + u j} := rfl

theorem closedMinSector_def {e : ℕ} (ω : TropProjTorus e) (i : Fin e) :
    closedMinSector ω i =
      {x | ∃ (w u : Fin e → ℝ), mkProj w = ω ∧ mkProj u = x ∧
        ∀ j : Fin e, j ≠ i → w i + u i ≤ w j + u j} := rfl

private lemma exists_shift_rep_of_mkProj_eq {e : ℕ} {w w' u u' : Fin e → ℝ}
    (hw : mkProj w' = mkProj w) (hu : mkProj u' = mkProj u) :
    ∃ cw cu : ℝ, (∀ k : Fin e, w' k = w k + cw) ∧ (∀ k : Fin e, u' k = u k + cu) := by
  rw [mkProj_eq_mkProj_iff] at hw hu
  obtain ⟨cw, hcw⟩ := hw
  obtain ⟨cu, hcu⟩ := hu
  exact ⟨cw, cu, hcw, hcu⟩

theorem mem_openMaxSector_of_reps {e : ℕ} {ω x : TropProjTorus e} {i : Fin e} {w u : Fin e → ℝ}
    (hw : mkProj w = ω) (hu : mkProj u = x) :
    x ∈ openMaxSector ω i ↔ ∀ j : Fin e, j ≠ i → w j + u j < w i + u i := by
  refine ⟨fun ⟨w', u', hw', hu', h⟩ j hj ↦ ?_, fun h ↦ ⟨w, u, hw, hu, h⟩⟩
  obtain ⟨cw, cu, hcw, hcu⟩ := exists_shift_rep_of_mkProj_eq (hw' ▸ hw.symm) (hu' ▸ hu.symm)
  have hj' := h j hj
  rw [hcw j, hcu j, hcw i, hcu i] at hj'
  linarith

theorem mem_closedMaxSector_of_reps {e : ℕ} {ω x : TropProjTorus e} {i : Fin e} {w u : Fin e → ℝ}
    (hw : mkProj w = ω) (hu : mkProj u = x) :
    x ∈ closedMaxSector ω i ↔ ∀ j : Fin e, j ≠ i → w j + u j ≤ w i + u i := by
  refine ⟨fun ⟨w', u', hw', hu', h⟩ j hj ↦ ?_, fun h ↦ ⟨w, u, hw, hu, h⟩⟩
  obtain ⟨cw, cu, hcw, hcu⟩ := exists_shift_rep_of_mkProj_eq (hw' ▸ hw.symm) (hu' ▸ hu.symm)
  have hj' := h j hj
  rw [hcw j, hcu j, hcw i, hcu i] at hj'
  linarith

theorem mem_openMinSector_of_reps {e : ℕ} {ω x : TropProjTorus e} {i : Fin e} {w u : Fin e → ℝ}
    (hw : mkProj w = ω) (hu : mkProj u = x) :
    x ∈ openMinSector ω i ↔ ∀ j : Fin e, j ≠ i → w i + u i < w j + u j := by
  refine ⟨fun ⟨w', u', hw', hu', h⟩ j hj ↦ ?_, fun h ↦ ⟨w, u, hw, hu, h⟩⟩
  obtain ⟨cw, cu, hcw, hcu⟩ := exists_shift_rep_of_mkProj_eq (hw' ▸ hw.symm) (hu' ▸ hu.symm)
  have hj' := h j hj
  rw [hcw j, hcu j, hcw i, hcu i] at hj'
  linarith

theorem mem_closedMinSector_of_reps {e : ℕ} {ω x : TropProjTorus e} {i : Fin e} {w u : Fin e → ℝ}
    (hw : mkProj w = ω) (hu : mkProj u = x) :
    x ∈ closedMinSector ω i ↔ ∀ j : Fin e, j ≠ i → w i + u i ≤ w j + u j := by
  refine ⟨fun ⟨w', u', hw', hu', h⟩ j hj ↦ ?_, fun h ↦ ⟨w, u, hw, hu, h⟩⟩
  obtain ⟨cw, cu, hcw, hcu⟩ := exists_shift_rep_of_mkProj_eq (hw' ▸ hw.symm) (hu' ▸ hu.symm)
  have hj' := h j hj
  rw [hcw j, hcu j, hcw i, hcu i] at hj'
  linarith

@[simp, grind =]
theorem mem_openMaxSector_iff {e : ℕ} [NeZero e] {ω x : TropProjTorus e} {i : Fin e} :
    x ∈ openMaxSector ω i ↔
      ∀ j : Fin e, j ≠ i → normVec ω j + normVec x j < normVec ω i + normVec x i :=
  mem_openMaxSector_of_reps (mkProj_normVec ω) (mkProj_normVec x)

@[simp, grind =]
theorem mem_closedMaxSector_iff {e : ℕ} [NeZero e] {ω x : TropProjTorus e} {i : Fin e} :
    x ∈ closedMaxSector ω i ↔
      ∀ j : Fin e, j ≠ i → normVec ω j + normVec x j ≤ normVec ω i + normVec x i :=
  mem_closedMaxSector_of_reps (mkProj_normVec ω) (mkProj_normVec x)

@[simp, grind =]
theorem mem_openMinSector_iff {e : ℕ} [NeZero e] {ω x : TropProjTorus e} {i : Fin e} :
    x ∈ openMinSector ω i ↔
      ∀ j : Fin e, j ≠ i → normVec ω i + normVec x i < normVec ω j + normVec x j :=
  mem_openMinSector_of_reps (mkProj_normVec ω) (mkProj_normVec x)

@[simp, grind =]
theorem mem_closedMinSector_iff {e : ℕ} [NeZero e] {ω x : TropProjTorus e} {i : Fin e} :
    x ∈ closedMinSector ω i ↔
      ∀ j : Fin e, j ≠ i → normVec ω i + normVec x i ≤ normVec ω j + normVec x j :=
  mem_closedMinSector_of_reps (mkProj_normVec ω) (mkProj_normVec x)

theorem mem_openMaxSector_mkProj_iff {e : ℕ} (w u : Fin e → ℝ) (i : Fin e) :
    mkProj u ∈ openMaxSector (mkProj w) i ↔ ∀ j : Fin e, j ≠ i → w j + u j < w i + u i :=
  mem_openMaxSector_of_reps rfl rfl

theorem mem_closedMaxSector_mkProj_iff {e : ℕ} (w u : Fin e → ℝ) (i : Fin e) :
    mkProj u ∈ closedMaxSector (mkProj w) i ↔ ∀ j : Fin e, j ≠ i → w j + u j ≤ w i + u i :=
  mem_closedMaxSector_of_reps rfl rfl

theorem mem_openMinSector_mkProj_iff {e : ℕ} (w u : Fin e → ℝ) (i : Fin e) :
    mkProj u ∈ openMinSector (mkProj w) i ↔ ∀ j : Fin e, j ≠ i → w i + u i < w j + u j :=
  mem_openMinSector_of_reps rfl rfl

theorem mem_closedMinSector_mkProj_iff {e : ℕ} (w u : Fin e → ℝ) (i : Fin e) :
    mkProj u ∈ closedMinSector (mkProj w) i ↔ ∀ j : Fin e, j ≠ i → w i + u i ≤ w j + u j :=
  mem_closedMinSector_of_reps rfl rfl

theorem openMaxSector_subset_closedMaxSector {e : ℕ} (ω : TropProjTorus e) (i : Fin e) :
    openMaxSector ω i ⊆ closedMaxSector ω i := by
  obtain ⟨w, rfl⟩ := mkProj_surjective ω
  intro x hx
  obtain ⟨u, rfl⟩ := mkProj_surjective x
  rw [mem_openMaxSector_mkProj_iff] at hx
  rw [mem_closedMaxSector_mkProj_iff]
  exact fun j hj ↦ (hx j hj).le

theorem openMinSector_subset_closedMinSector {e : ℕ} (ω : TropProjTorus e) (i : Fin e) :
    openMinSector ω i ⊆ closedMinSector ω i := by
  obtain ⟨w, rfl⟩ := mkProj_surjective ω
  intro x hx
  obtain ⟨u, rfl⟩ := mkProj_surjective x
  rw [mem_openMinSector_mkProj_iff] at hx
  rw [mem_closedMinSector_mkProj_iff]
  exact fun j hj ↦ (hx j hj).le

/-- Every open max-tropical sector `openMaxSector ω i` is open in `TropProjTorus e`. -/
theorem isOpen_openMaxSector {e : ℕ} (ω : TropProjTorus e) (i : Fin e) :
    IsOpen (openMaxSector ω i) := by
  obtain ⟨w, rfl⟩ := mkProj_surjective ω
  rw [← isOpenQuotientMap_mkProj.isQuotientMap.isOpen_preimage]
  have hpre : mkProj ⁻¹' openMaxSector (mkProj w) i =
      ⋂ j : {j : Fin e // j ≠ i}, {u : Fin e → ℝ | w j.1 + u j.1 < w i + u i} := by
    ext u
    simp [mem_openMaxSector_mkProj_iff]
  rw [hpre]
  exact isOpen_iInter_of_finite fun j ↦
    isOpen_lt (continuous_const.add (continuous_apply j.1))
      (continuous_const.add (continuous_apply i))

/-- Every open min-tropical sector `openMinSector ω i` is open in `TropProjTorus e`. -/
theorem isOpen_openMinSector {e : ℕ} (ω : TropProjTorus e) (i : Fin e) :
    IsOpen (openMinSector ω i) := by
  obtain ⟨w, rfl⟩ := mkProj_surjective ω
  rw [← isOpenQuotientMap_mkProj.isQuotientMap.isOpen_preimage]
  have hpre : mkProj ⁻¹' openMinSector (mkProj w) i =
      ⋂ j : {j : Fin e // j ≠ i}, {u : Fin e → ℝ | w i + u i < w j.1 + u j.1} := by
    ext u
    simp [mem_openMinSector_mkProj_iff]
  rw [hpre]
  exact isOpen_iInter_of_finite fun j ↦
    isOpen_lt (continuous_const.add (continuous_apply i))
      (continuous_const.add (continuous_apply j.1))

/-- Every closed max-tropical sector `closedMaxSector ω i` is closed in `TropProjTorus e`. -/
theorem isClosed_closedMaxSector {e : ℕ} (ω : TropProjTorus e) (i : Fin e) :
    IsClosed (closedMaxSector ω i) := by
  obtain ⟨w, rfl⟩ := mkProj_surjective ω
  rw [← isOpenQuotientMap_mkProj.isQuotientMap.isClosed_preimage]
  have hpre : mkProj ⁻¹' closedMaxSector (mkProj w) i =
      ⋂ j : {j : Fin e // j ≠ i}, {u : Fin e → ℝ | w j.1 + u j.1 ≤ w i + u i} := by
    ext u
    simp [mem_closedMaxSector_mkProj_iff]
  rw [hpre]
  exact isClosed_iInter fun j ↦
    isClosed_le (continuous_const.add (continuous_apply j.1))
      (continuous_const.add (continuous_apply i))

/-- Every closed min-tropical sector `closedMinSector ω i` is closed in `TropProjTorus e`. -/
theorem isClosed_closedMinSector {e : ℕ} (ω : TropProjTorus e) (i : Fin e) :
    IsClosed (closedMinSector ω i) := by
  obtain ⟨w, rfl⟩ := mkProj_surjective ω
  rw [← isOpenQuotientMap_mkProj.isQuotientMap.isClosed_preimage]
  have hpre : mkProj ⁻¹' closedMinSector (mkProj w) i =
      ⋂ j : {j : Fin e // j ≠ i}, {u : Fin e → ℝ | w i + u i ≤ w j.1 + u j.1} := by
    ext u
    simp [mem_closedMinSector_mkProj_iff]
  rw [hpre]
  exact isClosed_iInter fun j ↦
    isClosed_le (continuous_const.add (continuous_apply i))
      (continuous_const.add (continuous_apply j.1))

private noncomputable def coordDiffContinuousAffineMap {e : ℕ} [NeZero e]
    (i j : Fin e) (c : ℝ) : TropProjTorus e →ᴬ[ℝ] ℝ where
  toFun x := normVec x j - normVec x i - c
  linear :=
    { toFun := fun x ↦ normVec x j - normVec x i
      map_add' := fun x y ↦ by simp; ring
      map_smul' := fun a x ↦ by simp; ring }
  map_vadd' := fun v x ↦ by simp; ring
  cont := (((continuous_apply j).comp continuous_normVec).sub
    ((continuous_apply i).comp continuous_normVec)).sub continuous_const

@[simp]
private theorem coordDiffContinuousAffineMap_apply {e : ℕ} [NeZero e]
    (i j : Fin e) (c : ℝ) (x : TropProjTorus e) :
    coordDiffContinuousAffineMap i j c x = normVec x j - normVec x i - c := rfl

/-- Every closed max-tropical sector is classically `ℝ`-convex. -/
theorem convex_closedMaxSector {e : ℕ} (ω : TropProjTorus e) (i : Fin e) :
    Convex ℝ (closedMaxSector ω i) := by
  obtain ⟨w, rfl⟩ := mkProj_surjective ω
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  obtain ⟨u₁, rfl⟩ := mkProj_surjective x₁
  obtain ⟨u₂, rfl⟩ := mkProj_surjective x₂
  rw [mem_closedMaxSector_mkProj_iff] at hx₁ hx₂
  rw [← map_smul, ← map_smul, ← map_add, mem_closedMaxSector_mkProj_iff]
  intro j hj
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h1 := mul_le_mul_of_nonneg_left (hx₁ j hj) ha
  have h2 := mul_le_mul_of_nonneg_left (hx₂ j hj) hb
  have hw_eq : w j + (a * u₁ j + b * u₂ j) - (w i + (a * u₁ i + b * u₂ i)) =
      a * ((w j + u₁ j) - (w i + u₁ i)) + b * ((w j + u₂ j) - (w i + u₂ i)) := by
    have hwa : w j = (a + b) * w j := by rw [hab, one_mul]
    have hwi : w i = (a + b) * w i := by rw [hab, one_mul]
    calc w j + (a * u₁ j + b * u₂ j) - (w i + (a * u₁ i + b * u₂ i))
        = (a + b) * w j + (a * u₁ j + b * u₂ j) -
            ((a + b) * w i + (a * u₁ i + b * u₂ i)) := by rw [← hwa, ← hwi]
      _ = a * ((w j + u₁ j) - (w i + u₁ i)) + b * ((w j + u₂ j) - (w i + u₂ i)) := by ring
  linarith

/-- Every closed min-tropical sector is classically `ℝ`-convex. -/
theorem convex_closedMinSector {e : ℕ} (ω : TropProjTorus e) (i : Fin e) :
    Convex ℝ (closedMinSector ω i) := by
  obtain ⟨w, rfl⟩ := mkProj_surjective ω
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  obtain ⟨u₁, rfl⟩ := mkProj_surjective x₁
  obtain ⟨u₂, rfl⟩ := mkProj_surjective x₂
  rw [mem_closedMinSector_mkProj_iff] at hx₁ hx₂
  rw [← map_smul, ← map_smul, ← map_add, mem_closedMinSector_mkProj_iff]
  intro j hj
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h1 := mul_le_mul_of_nonneg_left (hx₁ j hj) ha
  have h2 := mul_le_mul_of_nonneg_left (hx₂ j hj) hb
  have hw_eq : w i + (a * u₁ i + b * u₂ i) - (w j + (a * u₁ j + b * u₂ j)) =
      a * ((w i + u₁ i) - (w j + u₁ j)) + b * ((w i + u₂ i) - (w j + u₂ j)) := by
    have hwi : w i = (a + b) * w i := by rw [hab, one_mul]
    have hwj : w j = (a + b) * w j := by rw [hab, one_mul]
    calc w i + (a * u₁ i + b * u₂ i) - (w j + (a * u₁ j + b * u₂ j))
        = (a + b) * w i + (a * u₁ i + b * u₂ i) -
            ((a + b) * w j + (a * u₁ j + b * u₂ j)) := by rw [← hwi, ← hwj]
      _ = a * ((w i + u₁ i) - (w j + u₁ j)) + b * ((w i + u₂ i) - (w j + u₂ j)) := by ring
  linarith

/-- Every closed min-tropical sector is a convex polyhedron in `TauCeti.IsConvexPolyhedron`. -/
theorem isConvexPolyhedron_closedMinSector {e : ℕ} [NeZero e]
    (ω : TropProjTorus e) (i : Fin e) :
    TauCeti.IsConvexPolyhedron (closedMinSector ω i) := by
  let g : Fin e → (TropProjTorus e →ᴬ[ℝ] ℝ) := fun j ↦
    coordDiffContinuousAffineMap j i (normVec ω j - normVec ω i)
  have heq : closedMinSector ω i = {x | ∀ j, g j x ≤ 0} := by
    ext x
    rw [mem_closedMinSector_iff]
    constructor
    · intro hx j
      by_cases hji : j = i
      · subst hji; simp [g]
      · simp only [g, coordDiffContinuousAffineMap_apply]
        linarith [hx j hji]
    · intro hx j _
      have hgj := hx j
      simp only [g, coordDiffContinuousAffineMap_apply] at hgj
      linarith
  rw [heq]
  exact TauCeti.isConvexPolyhedron_setOf_forall g

/-- Every closed min-tropical sector is max-tropically convex. -/
theorem isTropConvex_closedMinSector {e : ℕ} (ω : TropProjTorus e) (i : Fin e) :
    IsTropConvex (closedMinSector ω i) := by
  obtain ⟨w, rfl⟩ := mkProj_surjective ω
  rw [isTropConvex_iff_sup_closed]
  intro u v hu hv
  rw [mem_closedMinSector_mkProj_iff] at hu hv ⊢
  intro j hj
  simp only [Pi.sup_apply]
  have hu' := hu j hj
  have hv' := hv j hj
  rcases le_total (u i) (v i) with h | h
  · rw [max_eq_right h]
    exact hv'.trans (add_le_add_right (le_max_right _ _) _)
  · rw [max_eq_left h]
    exact hu'.trans (add_le_add_right (le_max_left _ _) _)

/-- For `e ≥ 1`, the closed min-tropical sectors cover `TropProjTorus e`. -/
theorem iUnion_closedMinSector_eq_univ {e : ℕ} [NeZero e] (ω : TropProjTorus e) :
    (⋃ i : Fin e, closedMinSector ω i) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun k : Fin e ↦ normVec ω k + normVec x k)
  refine ⟨i, mem_closedMinSector_iff.mpr fun j _ ↦ ?_⟩
  have hle := Finset.inf'_le (fun k : Fin e ↦ normVec ω k + normVec x k) (Finset.mem_univ j)
  linarith

/-- Distinct open min-tropical sectors of the same hyperplane are disjoint. -/
theorem disjoint_openMinSector {e : ℕ} (ω : TropProjTorus e) {i j : Fin e} (hij : i ≠ j) :
    Disjoint (openMinSector ω i) (openMinSector ω j) := by
  obtain ⟨w, rfl⟩ := mkProj_surjective ω
  rw [Set.disjoint_left]
  intro x hxi hxj
  obtain ⟨u, rfl⟩ := mkProj_surjective x
  rw [mem_openMinSector_mkProj_iff] at hxi hxj
  have h1 := hxi j hij.symm
  have h2 := hxj i hij
  linarith

/-- The complement of a min-tropical hyperplane is the disjoint union of its open sectors. -/
theorem compl_minTropHyperplane_eq_iUnion_openMinSector {e : ℕ} [NeZero e]
    (ω : TropProjTorus e) :
    (minTropHyperplane ω)ᶜ = ⋃ i : Fin e, openMinSector ω i := by
  ext x
  simp only [Set.mem_compl_iff, mem_minTropHyperplane_iff, Set.mem_iUnion, mem_openMinSector_iff]
  constructor
  · intro hnot
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun k : Fin e ↦ normVec ω k + normVec x k)
    refine ⟨i, fun j hji ↦ ?_⟩
    have hle : normVec ω i + normVec x i ≤ normVec ω j + normVec x j := by
      have hmin := Finset.inf'_le (fun k : Fin e ↦ normVec ω k + normVec x k) (Finset.mem_univ j)
      linarith
    refine lt_of_le_of_ne hle fun heq ↦ hnot ⟨i, j, hji.symm, fun k ↦ ?_, fun k ↦ ?_⟩
    · have hk := Finset.inf'_le (fun m : Fin e ↦ normVec ω m + normVec x m) (Finset.mem_univ k)
      linarith
    · have hk := Finset.inf'_le (fun m : Fin e ↦ normVec ω m + normVec x m) (Finset.mem_univ k)
      linarith
  · rintro ⟨i, hi⟩ ⟨j, k, hjk, hj, hk⟩
    by_cases hji : j = i
    · subst hji
      have hlt := hi k hjk.symm
      have hle := hk j
      linarith
    · have hlt := hi j hji
      have hle := hj i
      linarith

/-- The max-tropical hyperplane arrangement `\mathcal{A}^{\max}(V)` induced by `V`. -/
noncomputable def maxHyperplaneArrangement {e : ℕ} (V : Finset (TropProjTorus e)) :
    Finset (Set (TropProjTorus e)) :=
  by classical exact V.image fun v ↦ maxTropHyperplane (-v)

/-- The min-tropical hyperplane arrangement `\mathcal{A}^{\min}(V)` induced by `V`. -/
noncomputable def minHyperplaneArrangement {e : ℕ} (V : Finset (TropProjTorus e)) :
    Finset (Set (TropProjTorus e)) :=
  by classical exact V.image fun v ↦ minTropHyperplane (-v)

theorem maxHyperplaneArrangement_def {e : ℕ} (V : Finset (TropProjTorus e)) :
    maxHyperplaneArrangement V = by classical exact V.image fun v ↦ maxTropHyperplane (-v) :=
  rfl

theorem minHyperplaneArrangement_def {e : ℕ} (V : Finset (TropProjTorus e)) :
    minHyperplaneArrangement V = by classical exact V.image fun v ↦ minTropHyperplane (-v) :=
  rfl

/-! ### 2. Difference-Bound Polyhedra, Cells & Bounded Subcomplex -/

/-- A difference-bound polyhedron in `TropProjTorus e`:
`{x | ∀ i j, normVec x j - normVec x i ≤ c i j}`. -/
def diffBoundPolyhedron {e : ℕ} [NeZero e] (c : Matrix (Fin e) (Fin e) ℝ) :
    Set (TropProjTorus e) :=
  {x | ∀ i j : Fin e, normVec x j - normVec x i ≤ c i j}

theorem diffBoundPolyhedron_def {e : ℕ} [NeZero e] (c : Matrix (Fin e) (Fin e) ℝ) :
    diffBoundPolyhedron c = {x | ∀ i j : Fin e, normVec x j - normVec x i ≤ c i j} := rfl

@[simp, grind =]
theorem mem_diffBoundPolyhedron_iff {e : ℕ} [NeZero e] {c : Matrix (Fin e) (Fin e) ℝ}
    {x : TropProjTorus e} :
    x ∈ diffBoundPolyhedron c ↔ ∀ i j : Fin e, normVec x j - normVec x i ≤ c i j := Iff.rfl

theorem mem_diffBoundPolyhedron_mkProj_iff {e : ℕ} [NeZero e]
    {c : Matrix (Fin e) (Fin e) ℝ} {u : Fin e → ℝ} :
    mkProj u ∈ diffBoundPolyhedron c ↔ ∀ i j : Fin e, u j - u i ≤ c i j := by
  simp only [mem_diffBoundPolyhedron_iff, normVec_mkProj_apply]
  constructor
  · intro h i j
    have hij := h i j
    linarith
  · intro h i j
    have hij := h i j
    linarith

/-- Every difference-bound polyhedron is closed in `TropProjTorus e`. -/
theorem isClosed_diffBoundPolyhedron {e : ℕ} [NeZero e] (c : Matrix (Fin e) (Fin e) ℝ) :
    IsClosed (diffBoundPolyhedron c) := by
  have heq : diffBoundPolyhedron c =
      ⋂ p : Fin e × Fin e, {x : TropProjTorus e | normVec x p.2 - normVec x p.1 ≤ c p.1 p.2} := by
    ext x; simp [mem_diffBoundPolyhedron_iff]
  rw [heq]
  exact isClosed_iInter fun p ↦
    isClosed_le (((continuous_apply p.2).comp continuous_normVec).sub
      ((continuous_apply p.1).comp continuous_normVec)) continuous_const

/-- Every difference-bound polyhedron is classically `ℝ`-convex. -/
theorem convex_diffBoundPolyhedron {e : ℕ} [NeZero e] (c : Matrix (Fin e) (Fin e) ℝ) :
    Convex ℝ (diffBoundPolyhedron c) := by
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  rw [mem_diffBoundPolyhedron_iff] at hx₁ hx₂ ⊢
  intro i j
  simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h1 := mul_le_mul_of_nonneg_left (hx₁ i j) ha
  have h2 := mul_le_mul_of_nonneg_left (hx₂ i j) hb
  have hc_eq : c i j = a * c i j + b * c i j := by rw [← add_mul, hab, one_mul]
  linarith

/-- Every difference-bound polyhedron is a `TauCeti.IsConvexPolyhedron`. -/
theorem isConvexPolyhedron_diffBoundPolyhedron {e : ℕ} [NeZero e]
    (c : Matrix (Fin e) (Fin e) ℝ) :
    TauCeti.IsConvexPolyhedron (diffBoundPolyhedron c) := by
  let g : Fin e × Fin e → (TropProjTorus e →ᴬ[ℝ] ℝ) := fun p ↦
    coordDiffContinuousAffineMap p.1 p.2 (c p.1 p.2)
  have heq : diffBoundPolyhedron c = {x | ∀ p, g p x ≤ 0} := by
    ext x
    simp only [mem_diffBoundPolyhedron_iff, Set.mem_ofPred_eq, g,
      coordDiffContinuousAffineMap_apply, Prod.forall, sub_nonpos]
  rw [heq]
  exact TauCeti.isConvexPolyhedron_setOf_forall g

/-- Every difference-bound polyhedron is max-tropically convex. -/
theorem isTropConvex_diffBoundPolyhedron {e : ℕ} [NeZero e] (c : Matrix (Fin e) (Fin e) ℝ) :
    IsTropConvex (diffBoundPolyhedron c) := by
  rw [isTropConvex_iff_sup_closed]
  intro u v hu hv
  rw [mem_diffBoundPolyhedron_mkProj_iff] at hu hv ⊢
  intro i j
  simp only [Pi.sup_apply]
  rcases le_total (u j) (v j) with hj | hj
  · rw [max_eq_right hj]; linarith [hv i j, le_max_right (u i) (v i)]
  · rw [max_eq_left hj]; linarith [hu i j, le_max_left (u i) (v i)]

/-- Every nonempty bounded difference-bound polyhedron is a polytrope. -/
theorem isPolytrope_diffBoundPolyhedron_of_bounded {e : ℕ} [NeZero e]
    {c : Matrix (Fin e) (Fin e) ℝ} (hne : (diffBoundPolyhedron c).Nonempty)
    {R : ℝ} (hbdd : diffBoundPolyhedron c ⊆ tropBall 0 R) :
    IsPolytrope (diffBoundPolyhedron c) := by
  classical
  have hcomp : IsCompact (diffBoundPolyhedron c) :=
    (isCompact_tropBall 0 R).of_isClosed_subset (isClosed_diffBoundPolyhedron c) hbdd
  let f : Fin e → Fin e → TropProjTorus e → ℝ := fun j k x ↦ normVec x j - normVec x k
  let m : Fin e → Fin e → ℝ := fun j k ↦ sInf (f j k '' diffBoundPolyhedron c)
  let w : Fin e → (Fin e → ℝ) := fun k j ↦ m j k
  have hcont : ∀ j k, Continuous (f j k) := fun j k ↦
    ((continuous_apply j).comp continuous_normVec).sub
      ((continuous_apply k).comp continuous_normVec)
  have hmin_exists : ∀ j k, ∃ x ∈ diffBoundPolyhedron c,
      m j k = f j k x ∧ ∀ y ∈ diffBoundPolyhedron c, f j k x ≤ f j k y := by
    intro j k
    obtain ⟨x, hxS, hmin⟩ := hcomp.exists_isMinOn hne (hcont j k).continuousOn
    have himg : m j k = f j k x := by
      apply IsGLB.csInf_eq _ (hne.image (f j k))
      exact ⟨by rintro _ ⟨y, hy, rfl⟩; exact hmin hy, fun b hb ↦ hb ⟨x, hxS, rfl⟩⟩
    exact ⟨x, hxS, himg, hmin⟩
  have hm_le : ∀ j k y, y ∈ diffBoundPolyhedron c → m j k ≤ normVec y j - normVec y k := by
    intro j k y hy
    obtain ⟨x, _, heq, hmin⟩ := hmin_exists j k
    exact heq ▸ hmin y hy
  have hm_diag : ∀ j : Fin e, m j j = 0 := by
    intro j
    obtain ⟨x, _, heq, _⟩ := hmin_exists j j
    have hf0 : f j j x = 0 := sub_self (normVec x j)
    exact heq.trans hf0
  have hw_mem : ∀ k : Fin e, mkProj (w k) ∈ diffBoundPolyhedron c := by
    intro k
    rw [mem_diffBoundPolyhedron_mkProj_iff]
    intro i j
    obtain ⟨x, hxS, hx_eq, _⟩ := hmin_exists i k
    have hle_j : m j k ≤ normVec x j - normVec x k := hm_le j k x hxS
    have hxc := mem_diffBoundPolyhedron_iff.mp hxS i j
    change m j k - m i k ≤ c i j
    have hxi : m i k = normVec x i - normVec x k := hx_eq
    linarith
  refine ⟨⟨Finset.univ.image fun k ↦ mkProj (w k), Finset.univ_nonempty.image _, ?_⟩,
    convex_diffBoundPolyhedron c⟩
  apply Set.Subset.antisymm
  · intro y hy
    have hy_eq : ∀ j : Fin e,
        normVec y j = (Finset.univ : Finset (Fin e)).sup' Finset.univ_nonempty
          (fun k ↦ normVec y k + w k j) := by
      intro j
      apply le_antisymm
      · have hle := Finset.le_sup' (fun k : Fin e ↦ normVec y k + w k j) (Finset.mem_univ j)
        have hdiag : w j j = 0 := hm_diag j
        linarith
      · rw [Finset.sup'_le_iff]
        intro k _
        have hk := hm_le j k y hy
        dsimp [w]
        linarith
    have hy_tconv : mkProj (tropLinComb (Finset.univ : Finset (Fin e)) Finset.univ_nonempty
        (normVec y) w) ∈ tconv (Finset.univ.image fun k ↦ mkProj (w k)) :=
      mkProj_tropLinComb_mem_of_isTropConvex
        (isTropConvex_tconv (Finset.univ.image fun k ↦ mkProj (w k)))
        Finset.univ Finset.univ_nonempty (normVec y) w
        (fun k _ ↦ mem_tconv_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
    have hlin_eq : tropLinComb (Finset.univ : Finset (Fin e)) Finset.univ_nonempty
        (normVec y) w = normVec y := by
      ext j
      rw [tropLinComb_apply]
      exact (hy_eq j).symm
    rwa [hlin_eq, mkProj_normVec] at hy_tconv
  · exact tconv_minimal (isTropConvex_diffBoundPolyhedron c) fun u hu ↦ by
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hu
      exact hw_mem k

/-- A covector cell `⋂ v ∈ V, ⋂ i ∈ S v, closedMinSector (-v) i` of the min-tropical hyperplane
arrangement `\mathcal{A}^{\min}(V)`. -/
def covectorCell {e : ℕ} (V : Finset (TropProjTorus e))
    (S : TropProjTorus e → Finset (Fin e)) : Set (TropProjTorus e) :=
  ⋂ v ∈ V, ⋂ i ∈ S v, closedMinSector (-v) i

theorem covectorCell_def {e : ℕ} (V : Finset (TropProjTorus e))
    (S : TropProjTorus e → Finset (Fin e)) :
    covectorCell V S = ⋂ v ∈ V, ⋂ i ∈ S v, closedMinSector (-v) i := rfl

@[simp, grind =]
theorem mem_covectorCell_iff {e : ℕ} {V : Finset (TropProjTorus e)}
    {S : TropProjTorus e → Finset (Fin e)} {x : TropProjTorus e} :
    x ∈ covectorCell V S ↔ ∀ v ∈ V, ∀ i ∈ S v, x ∈ closedMinSector (-v) i := by
  simp [covectorCell]

theorem isClosed_covectorCell {e : ℕ} (V : Finset (TropProjTorus e))
    (S : TropProjTorus e → Finset (Fin e)) : IsClosed (covectorCell V S) :=
  isClosed_biInter fun v _ ↦ isClosed_biInter fun i _ ↦ isClosed_closedMinSector (-v) i

theorem convex_covectorCell {e : ℕ} (V : Finset (TropProjTorus e))
    (S : TropProjTorus e → Finset (Fin e)) : Convex ℝ (covectorCell V S) :=
  convex_iInter₂ fun v _ ↦ convex_iInter₂ fun i _ ↦ convex_closedMinSector (-v) i

theorem isTropConvex_covectorCell {e : ℕ} (V : Finset (TropProjTorus e))
    (S : TropProjTorus e → Finset (Fin e)) : IsTropConvex (covectorCell V S) :=
  isTropConvex_iInter fun v ↦ isTropConvex_iInter fun _ ↦
    isTropConvex_iInter fun i ↦ isTropConvex_iInter fun _ ↦ isTropConvex_closedMinSector (-v) i

theorem isConvexPolyhedron_covectorCell {e : ℕ} [NeZero e] (V : Finset (TropProjTorus e))
    (S : TropProjTorus e → Finset (Fin e)) : TauCeti.IsConvexPolyhedron (covectorCell V S) := by
  classical
  let g : ({v : TropProjTorus e // v ∈ V} × Fin e) × Fin e → (TropProjTorus e →ᴬ[ℝ] ℝ) :=
    fun p ↦ if p.1.2 ∈ S p.1.1.1 then
      coordDiffContinuousAffineMap p.2 p.1.2
        (normVec (-p.1.1.1) p.2 - normVec (-p.1.1.1) p.1.2)
    else 0
  have heq : covectorCell V S = {x | ∀ p, g p x ≤ 0} := by
    ext x
    rw [mem_covectorCell_iff]
    constructor
    · intro hx ⟨⟨⟨v, hv⟩, i⟩, j⟩
      dsimp [g]
      split_ifs with hi
      · by_cases hji : j = i
        · subst hji; simp
        · have hsec := mem_closedMinSector_iff.mp (hx v hv i hi) j hji
          simp only [coordDiffContinuousAffineMap_apply]
          linarith
      · simp
    · intro hx v hv i hi
      rw [mem_closedMinSector_iff]
      intro j _
      have hp := hx ⟨⟨⟨v, hv⟩, i⟩, j⟩
      dsimp [g] at hp
      rw [ite_eq_left_iff.mpr (fun hnot ↦ (hnot hi).elim)] at hp
      simp only [coordDiffContinuousAffineMap_apply] at hp
      linarith
  rw [heq]
  exact TauCeti.isConvexPolyhedron_setOf_forall g

/-- The finite collection of nonempty covector cells indexed by assignments `S v ⊆ Fin e` with
`(S v).Nonempty` for every `v ∈ V`. -/
noncomputable def covectorCells {e : ℕ} (V : Finset (TropProjTorus e)) :
    Finset (Set (TropProjTorus e)) := by
  classical
  exact ((V.pi (fun _ ↦ (Finset.univ : Finset (Fin e)).powerset.filter Finset.Nonempty)).image
    (fun S ↦ covectorCell V (fun v ↦ if hv : v ∈ V then S v hv else ∅))).filter Set.Nonempty

theorem covectorCells_def {e : ℕ} (V : Finset (TropProjTorus e)) :
    covectorCells V = by
      classical
      exact ((V.pi (fun _ ↦ (Finset.univ : Finset (Fin e)).powerset.filter Finset.Nonempty)).image
        (fun S ↦ covectorCell V (fun v ↦ if hv : v ∈ V then S v hv else ∅))).filter Set.Nonempty :=
  rfl

theorem mem_covectorCells_iff {e : ℕ} {V : Finset (TropProjTorus e)}
    {C : Set (TropProjTorus e)} :
    C ∈ covectorCells V ↔
      C.Nonempty ∧ ∃ S : TropProjTorus e → Finset (Fin e),
        (∀ v ∈ V, (S v).Nonempty) ∧ C = covectorCell V S := by
  classical
  rw [covectorCells_def, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨S, _, rfl⟩, hne⟩
    refine ⟨hne, fun v ↦ if hv : v ∈ V then S v hv else ∅, fun v hv ↦ ?_, rfl⟩
    have hS : S v hv ∈ (Finset.univ : Finset (Fin e)).powerset.filter Finset.Nonempty := by
      have hmem := Finset.mem_pi.mp ‹_› v hv
      exact hmem
    simp only [hv, ↓reduceDIte]
    exact (Finset.mem_filter.mp hS).2
  · rintro ⟨hne, S, hS, rfl⟩
    refine ⟨⟨fun v _ ↦ S v, Finset.mem_pi.mpr fun v hv ↦ ?_, ?_⟩, hne⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hS v hv⟩
    · ext x
      simp only [mem_covectorCell_iff]
      exact forall₂_congr fun v hv ↦ by simp [hv]

/-- A nonempty covector cell `covectorCell V S` with `V.biUnion S = Finset.univ` is a
difference-bound polyhedron. -/
private theorem covectorCell_eq_diffBoundPolyhedron_of_biUnion_eq_univ {e : ℕ} [NeZero e]
    {V : Finset (TropProjTorus e)} {S : TropProjTorus e → Finset (Fin e)}
    (huniv : V.biUnion S = Finset.univ) :
    ∃ c : Matrix (Fin e) (Fin e) ℝ, covectorCell V S = diffBoundPolyhedron c := by
  classical
  have hex : ∀ j : Fin e, (V.filter (fun v ↦ j ∈ S v)).Nonempty := by
    intro j
    have hj : j ∈ V.biUnion S := huniv ▸ Finset.mem_univ j
    obtain ⟨v, hv, hjv⟩ := Finset.mem_biUnion.mp hj
    exact ⟨v, Finset.mem_filter.mpr ⟨hv, hjv⟩⟩
  let c : Matrix (Fin e) (Fin e) ℝ := fun i j ↦
    (V.filter (fun v ↦ j ∈ S v)).inf' (hex j) (fun v ↦ normVec v j - normVec v i)
  refine ⟨c, ?_⟩
  ext x
  rw [mem_covectorCell_iff, mem_diffBoundPolyhedron_iff]
  constructor
  · intro hx i j
    obtain ⟨v, hv, hv_eq⟩ := Finset.exists_mem_eq_inf' (hex j)
      (fun v ↦ normVec v j - normVec v i)
    have hvf := Finset.mem_filter.mp hv
    have hsec : normVec (-v) j + normVec x j ≤ normVec (-v) i + normVec x i := by
      by_cases hij : i = j
      · subst hij; exact le_rfl
      · exact mem_closedMinSector_iff.mp (hx v hvf.1 j hvf.2) i hij
    have hneg_i : normVec (-v) i = -normVec v i := by simp
    have hneg_j : normVec (-v) j = -normVec v j := by simp
    rw [hneg_i, hneg_j] at hsec
    have hcij : c i j = normVec v j - normVec v i := by
      change (V.filter (fun w ↦ j ∈ S w)).inf' (hex j) (fun w ↦ normVec w j - normVec w i) =
        normVec v j - normVec v i
      exact hv_eq
    linarith [hsec, hcij]
  · intro hx v hv j hj
    rw [mem_closedMinSector_iff]
    intro i _
    have hc_le : c i j ≤ normVec v j - normVec v i :=
      Finset.inf'_le (fun w ↦ normVec w j - normVec w i) (Finset.mem_filter.mpr ⟨hv, hj⟩)
    have hxi := hx i j
    have hneg_i : normVec (-v) i = -normVec v i := by simp
    have hneg_j : normVec (-v) j = -normVec v j := by simp
    rw [hneg_i, hneg_j]
    linarith [hc_le, hxi]

private theorem covectorCell_subset_tropBall_of_biUnion_eq_univ {e : ℕ} [NeZero e]
    {V : Finset (TropProjTorus e)} {S : TropProjTorus e → Finset (Fin e)}
    (huniv : V.biUnion S = Finset.univ) :
    ∃ R : ℝ, covectorCell V S ⊆ tropBall 0 R := by
  obtain ⟨c, hc⟩ := covectorCell_eq_diffBoundPolyhedron_of_biUnion_eq_univ huniv
  let R : ℝ := (Finset.univ ×ˢ Finset.univ).sup'
    (Finset.Nonempty.product Finset.univ_nonempty Finset.univ_nonempty)
    (fun p : Fin e × Fin e ↦ max 0 (c p.1 p.2))
  refine ⟨R, fun x hx ↦ ?_⟩
  rw [hc, mem_diffBoundPolyhedron_iff] at hx
  rw [mem_tropBall_iff, tropDist_def, rawTropDist_le_iff]
  intro i j
  have h0_eq : ∀ k : Fin e, normVec (0 : TropProjTorus e) k = 0 := fun k ↦ by simp
  rw [h0_eq i, h0_eq j]
  have hle_R : c i j ≤ R := by
    have hmem : (i, j) ∈ (Finset.univ : Finset (Fin e)) ×ˢ Finset.univ :=
      Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩
    have hsup := Finset.le_sup' (fun p : Fin e × Fin e ↦ max 0 (c p.1 p.2)) hmem
    exact (le_max_right (0 : ℝ) (c i j)).trans hsup
  linarith [hx i j]

private theorem covectorCell_subset_tconv_of_biUnion_eq_univ {e : ℕ} [NeZero e]
    {V : Finset (TropProjTorus e)} (hV : V.Nonempty) {S : TropProjTorus e → Finset (Fin e)}
    (huniv : V.biUnion S = Finset.univ) :
    covectorCell V S ⊆ tconv V := by
  intro x hx
  obtain ⟨u, rfl⟩ := mkProj_surjective x
  rw [mem_tconv_iff_forall_coord_exists_min hV]
  intro i
  have hi : i ∈ V.biUnion S := huniv ▸ Finset.mem_univ i
  obtain ⟨v, hv, hiv⟩ := Finset.mem_biUnion.mp hi
  refine ⟨v, hv, ?_⟩
  have hx_sec := mem_covectorCell_iff.mp hx v hv i hiv
  rw [← mkProj_normVec (-v), mem_closedMinSector_mkProj_iff] at hx_sec
  apply le_antisymm
  · rw [Finset.le_inf'_iff]
    intro j _
    by_cases hji : j = i
    · subst hji; exact le_rfl
    · have hle := hx_sec j hji
      have hneg_i : normVec (-v) i = -normVec v i := by simp
      have hneg_j : normVec (-v) j = -normVec v j := by simp
      linarith
  · exact Finset.inf'_le (fun j : Fin e ↦ u j - normVec v j) (Finset.mem_univ i)

/-- For a nonempty covector cell `covectorCell V S` with `(S v).Nonempty` for all `v ∈ V`:
- `covectorCell V S` is bounded (`∃ R, covectorCell V S ⊆ tropBall 0 R`),
- if `2 ≤ e`, `covectorCell V S` is bounded iff `V.biUnion S = Finset.univ`,
- `covectorCell V S ⊆ tconv V` (when `V.Nonempty`). -/
theorem covectorCell_bounded_iff_biUnion_eq_univ {e : ℕ} [NeZero e]
    (he : 2 ≤ e) {V : Finset (TropProjTorus e)} {S : TropProjTorus e → Finset (Fin e)}
    (hne : (covectorCell V S).Nonempty) :
    (∃ R : ℝ, covectorCell V S ⊆ tropBall 0 R) ↔ V.biUnion S = Finset.univ := by
  constructor
  · rintro ⟨R, hR⟩
    by_contra hnot
    have hex : ∃ j₀ : Fin e, j₀ ∉ V.biUnion S := by
      by_contra hfor
      push Not at hfor
      exact hnot (Finset.eq_univ_iff_forall.mpr hfor)
    obtain ⟨j₀, hj₀⟩ := hex
    obtain ⟨x, hx⟩ := hne
    let t : ℝ := max 0 R + tropDist 0 x + 1
    have ht_nonneg : 0 ≤ t := by
      have := tropDist_nonneg 0 x
      linarith [le_max_left (0 : ℝ) R]
    let u : Fin e → ℝ := fun k ↦ normVec x k + (if k = j₀ then t else 0)
    let y : TropProjTorus e := mkProj u
    have hy_cell : y ∈ covectorCell V S := by
      rw [mem_covectorCell_iff]
      intro v hv i hi
      have hij0 : i ≠ j₀ := by
        rintro rfl
        exact hj₀ (Finset.mem_biUnion.mpr ⟨v, hv, hi⟩)
      rw [← mkProj_normVec (-v), mem_closedMinSector_mkProj_iff]
      intro j hij
      have hx_sec := mem_closedMinSector_iff.mp (mem_covectorCell_iff.mp hx v hv i hi) j hij
      simp only [u, hij0, ↓reduceIte, add_zero]
      split_ifs <;> linarith
    have hy_ball := mem_tropBall_iff.mp (hR hy_cell)
    rw [← mkProj_normVec 0, tropDist_mkProj, rawTropDist_le_iff] at hy_ball
    obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin e, k₀ ≠ j₀ := by
      rcases eq_or_ne (0 : Fin e) j₀ with h0 | h0
      · refine ⟨⟨1, by omega⟩, fun h1 ↦ ?_⟩
        have hval : (1 : ℕ) = (0 : ℕ) := congr_arg Fin.val (h1.trans h0.symm)
        omega
      · exact ⟨0, h0⟩
    have hdiff := hy_ball k₀ j₀
    simp only [u, hk₀, ↓reduceIte, add_zero] at hdiff
    have hx_dist : normVec x k₀ - normVec x j₀ ≤ tropDist 0 x := by
      have h0x : rawTropDist (normVec (0 : TropProjTorus e)) (normVec x) ≤ tropDist 0 x := by
        rw [tropDist_def]
      rw [rawTropDist_le_iff] at h0x
      have h := h0x j₀ k₀
      have h0k : normVec (0 : TropProjTorus e) k₀ = 0 := by simp
      have h0j : normVec (0 : TropProjTorus e) j₀ = 0 := by simp
      linarith
    have h0k : normVec (0 : TropProjTorus e) k₀ = 0 := by simp
    have h0j : normVec (0 : TropProjTorus e) j₀ = 0 := by simp
    rw [h0k, h0j] at hdiff
    have hR_le : R ≤ max 0 R := le_max_right 0 R
    linarith [hdiff, hx_dist, hR_le]
  · exact covectorCell_subset_tropBall_of_biUnion_eq_univ

/-- Every nonempty bounded cell in `covectorCells V` is a polytrope. -/
theorem isPolytrope_of_mem_covectorCells_bounded {e : ℕ} [NeZero e]
    {V : Finset (TropProjTorus e)} {C : Set (TropProjTorus e)}
    (hC : C ∈ covectorCells V) {R : ℝ} (hbdd : C ⊆ tropBall 0 R) :
    IsPolytrope C := by
  obtain ⟨hne, S, _, rfl⟩ := mem_covectorCells_iff.mp hC
  rcases Nat.lt_or_ge e 2 with he1 | he2
  · have he_eq : e = 1 := by have := NeZero.pos e; omega
    subst he_eq
    have hsub : Subsingleton (TropProjTorus 1) := ⟨fun x y ↦ by
      rw [← mkProj_normVec x, ← mkProj_normVec y]
      congr 1; ext i; have hi0 : i = 0 := Subsingleton.elim i 0; subst hi0; simp⟩
    obtain ⟨x₀, hx₀⟩ := hne
    refine ⟨⟨{x₀}, Finset.singleton_nonempty x₀, ?_⟩, convex_covectorCell V S⟩
    ext y
    rw [Subsingleton.elim y x₀]
    exact ⟨fun _ ↦ mem_tconv_of_mem (Finset.mem_singleton_self _), fun _ ↦ hx₀⟩
  · have huniv := (covectorCell_bounded_iff_biUnion_eq_univ he2 hne).mp ⟨R, hbdd⟩
    obtain ⟨c, hc⟩ := covectorCell_eq_diffBoundPolyhedron_of_biUnion_eq_univ huniv
    rw [hc] at hne hbdd ⊢
    exact isPolytrope_diffBoundPolyhedron_of_bounded hne hbdd

/-- The covector decomposition `\mathcal{C}_P` of `tconv V`: all nonempty bounded covector cells
induced by `\mathcal{A}^{\min}(V)`. -/
noncomputable def covectorDecomp {e : ℕ} [NeZero e] (V : Finset (TropProjTorus e)) :
    Finset (Set (TropProjTorus e)) := by
  classical
  exact (covectorCells V).filter fun C ↦ ∃ R : ℝ, C ⊆ tropBall 0 R

theorem covectorDecomp_def {e : ℕ} [NeZero e] (V : Finset (TropProjTorus e)) :
    covectorDecomp V = by
      classical
      exact (covectorCells V).filter fun C ↦ ∃ R : ℝ, C ⊆ tropBall 0 R :=
  rfl

theorem mem_covectorDecomp_iff {e : ℕ} [NeZero e] {V : Finset (TropProjTorus e)}
    {C : Set (TropProjTorus e)} :
    C ∈ covectorDecomp V ↔ C ∈ covectorCells V ∧ ∃ R : ℝ, C ⊆ tropBall 0 R := by
  classical
  rw [covectorDecomp_def, Finset.mem_filter]

theorem mem_covectorDecomp_iff_exists_biUnion_eq_univ {e : ℕ} [NeZero e]
    (he : 2 ≤ e) {V : Finset (TropProjTorus e)} {C : Set (TropProjTorus e)} :
    C ∈ covectorDecomp V ↔
      C.Nonempty ∧ ∃ S : TropProjTorus e → Finset (Fin e),
        (∀ v ∈ V, (S v).Nonempty) ∧ V.biUnion S = Finset.univ ∧ C = covectorCell V S := by
  rw [mem_covectorDecomp_iff, mem_covectorCells_iff]
  constructor
  · rintro ⟨⟨hne, S, hS, rfl⟩, hbdd⟩
    exact ⟨hne, S, hS, (covectorCell_bounded_iff_biUnion_eq_univ he hne).mp hbdd, rfl⟩
  · rintro ⟨hne, S, hS, huniv, rfl⟩
    exact ⟨⟨hne, S, hS, rfl⟩, covectorCell_subset_tropBall_of_biUnion_eq_univ huniv⟩

theorem isPolytrope_of_mem_covectorDecomp {e : ℕ} [NeZero e] {V : Finset (TropProjTorus e)}
    {C : Set (TropProjTorus e)} (hC : C ∈ covectorDecomp V) : IsPolytrope C := by
  obtain ⟨hcell, _, hR⟩ := mem_covectorDecomp_iff.mp hC
  exact isPolytrope_of_mem_covectorCells_bounded hcell hR

theorem isClosed_of_mem_covectorDecomp {e : ℕ} [NeZero e] {V : Finset (TropProjTorus e)}
    {C : Set (TropProjTorus e)} (hC : C ∈ covectorDecomp V) : IsClosed C := by
  obtain ⟨hcell, _⟩ := mem_covectorDecomp_iff.mp hC
  obtain ⟨_, S, _, rfl⟩ := mem_covectorCells_iff.mp hcell
  exact isClosed_covectorCell V S

theorem isCompact_of_mem_covectorDecomp {e : ℕ} [NeZero e] {V : Finset (TropProjTorus e)}
    {C : Set (TropProjTorus e)} (hC : C ∈ covectorDecomp V) : IsCompact C := by
  obtain ⟨hcell, R, hR⟩ := mem_covectorDecomp_iff.mp hC
  obtain ⟨_, S, _, rfl⟩ := mem_covectorCells_iff.mp hcell
  exact (isCompact_tropBall 0 R).of_isClosed_subset (isClosed_covectorCell V S) hR

theorem convex_of_mem_covectorDecomp {e : ℕ} [NeZero e] {V : Finset (TropProjTorus e)}
    {C : Set (TropProjTorus e)} (hC : C ∈ covectorDecomp V) : Convex ℝ C :=
  (isPolytrope_of_mem_covectorDecomp hC).2

theorem isConvexPolyhedron_of_mem_covectorDecomp {e : ℕ} [NeZero e]
    {V : Finset (TropProjTorus e)} {C : Set (TropProjTorus e)} (hC : C ∈ covectorDecomp V) :
    TauCeti.IsConvexPolyhedron C := by
  obtain ⟨hcell, _⟩ := mem_covectorDecomp_iff.mp hC
  obtain ⟨_, S, _, rfl⟩ := mem_covectorCells_iff.mp hcell
  exact isConvexPolyhedron_covectorCell V S

theorem nonempty_of_mem_covectorDecomp {e : ℕ} [NeZero e] {V : Finset (TropProjTorus e)}
    {C : Set (TropProjTorus e)} (hC : C ∈ covectorDecomp V) : C.Nonempty := by
  obtain ⟨hcell, _⟩ := mem_covectorDecomp_iff.mp hC
  exact (mem_covectorCells_iff.mp hcell).1

/-- The bounded subcomplex `\mathcal{K}(V)` induced by `\mathcal{A}^{\min}(V)`: the union of all
bounded covector cells. -/
def boundedSubcomplex {e : ℕ} [NeZero e] (V : Finset (TropProjTorus e)) :
    Set (TropProjTorus e) :=
  ⋃ C ∈ covectorDecomp V, C

theorem boundedSubcomplex_def {e : ℕ} [NeZero e] (V : Finset (TropProjTorus e)) :
    boundedSubcomplex V = ⋃ C ∈ covectorDecomp V, C := rfl

theorem mem_boundedSubcomplex_iff {e : ℕ} [NeZero e] {V : Finset (TropProjTorus e)}
    {x : TropProjTorus e} :
    x ∈ boundedSubcomplex V ↔ ∃ C ∈ covectorDecomp V, x ∈ C := by
  simp [boundedSubcomplex]

/-- For `V.Nonempty`, `tconv V` equals the bounded subcomplex `boundedSubcomplex V`. -/
theorem tconv_eq_boundedSubcomplex {e : ℕ} [NeZero e] {V : Finset (TropProjTorus e)}
    (hV : V.Nonempty) :
    tconv V = boundedSubcomplex V := by
  classical
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨u, rfl⟩ := mkProj_surjective x
    rw [mem_tconv_iff_forall_coord_exists_min hV] at hx
    let S : TropProjTorus e → Finset (Fin e) := fun v ↦
      Finset.univ.filter fun i ↦
        u i - normVec v i = Finset.univ.inf' Finset.univ_nonempty (fun j ↦ u j - normVec v j)
    have hS_ne : ∀ v ∈ V, (S v).Nonempty := by
      intro v _
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun j : Fin e ↦ u j - normVec v j)
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.symm⟩⟩
    have hx_cell : mkProj u ∈ covectorCell V S := by
      rw [mem_covectorCell_iff]
      intro v _ i hi
      have hi_eq := (Finset.mem_filter.mp hi).2
      rw [← mkProj_normVec (-v), mem_closedMinSector_mkProj_iff]
      intro j _
      have hle := Finset.inf'_le (fun k : Fin e ↦ u k - normVec v k) (Finset.mem_univ j)
      have hni : normVec (-v) i = -normVec v i := by simp
      have hnj : normVec (-v) j = -normVec v j := by simp
      linarith
    have huniv : V.biUnion S = Finset.univ := by
      rw [Finset.eq_univ_iff_forall]
      intro i
      obtain ⟨v, hv, hvi⟩ := hx i
      exact Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hvi⟩⟩
    obtain ⟨R, hR⟩ := covectorCell_subset_tropBall_of_biUnion_eq_univ huniv
    refine mem_boundedSubcomplex_iff.mpr ⟨covectorCell V S, ?_, hx_cell⟩
    exact mem_covectorDecomp_iff.mpr
      ⟨mem_covectorCells_iff.mpr ⟨⟨mkProj u, hx_cell⟩, S, hS_ne, rfl⟩, R, hR⟩
  · intro x hx
    rw [mem_boundedSubcomplex_iff] at hx
    obtain ⟨C, hC, hxC⟩ := hx
    rcases Nat.lt_or_ge e 2 with he1 | he2
    · have he_eq : e = 1 := by have := NeZero.pos e; omega
      subst he_eq
      have hsub : Subsingleton (TropProjTorus 1) := ⟨fun a b ↦ by
        rw [← mkProj_normVec a, ← mkProj_normVec b]
        congr 1; ext i; have hi0 : i = 0 := Subsingleton.elim i 0; subst hi0; simp⟩
      obtain ⟨v₀, hv₀⟩ := hV
      rw [Subsingleton.elim x v₀]
      exact mem_tconv_of_mem hv₀
    · obtain ⟨_, S, _, huniv, rfl⟩ := (mem_covectorDecomp_iff_exists_biUnion_eq_univ he2).mp hC
      exact covectorCell_subset_tconv_of_biUnion_eq_univ hV huniv hxC

/-! ### 3. Tropical Dimension `tropDim` -/

theorem finiteDimensional_tropProjTorus {e : ℕ} [NeZero e] :
    FiniteDimensional ℝ (TropProjTorus e) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne e)
  rw [hd]
  exact LinearEquiv.finiteDimensional (chartLinearEquiv d).symm

/-- The tropical dimension `dim(P)` defined via maximal classical convex affine dimension inside
`P`. -/
noncomputable def tropDim {e : ℕ} (P : Set (TropProjTorus e)) : ℕ :=
  sSup { d : ℕ | ∃ C : Set (TropProjTorus e), Convex ℝ C ∧ C ⊆ P ∧
    d = Module.finrank ℝ (vectorSpan ℝ C) }

theorem tropDim_def {e : ℕ} (P : Set (TropProjTorus e)) :
    tropDim P = sSup { d : ℕ | ∃ C : Set (TropProjTorus e), Convex ℝ C ∧ C ⊆ P ∧
      d = Module.finrank ℝ (vectorSpan ℝ C) } := rfl

private theorem tropDim_set_bddAbove {e : ℕ} [NeZero e] (P : Set (TropProjTorus e)) :
    BddAbove { d : ℕ | ∃ C : Set (TropProjTorus e), Convex ℝ C ∧ C ⊆ P ∧
      d = Module.finrank ℝ (vectorSpan ℝ C) } := by
  refine ⟨e - 1, ?_⟩
  rintro d ⟨C, _, _, rfl⟩
  have hdim : FiniteDimensional ℝ (TropProjTorus e) := finiteDimensional_tropProjTorus
  have hle : Module.finrank ℝ (vectorSpan ℝ C) ≤ Module.finrank ℝ (TropProjTorus e) :=
    Submodule.finrank_le (vectorSpan ℝ C)
  rwa [finrank_tropProjTorus e] at hle

/-- The tropical dimension of any subset of `TropProjTorus e` (`e ≥ 1`) is at most `e - 1`. -/
theorem tropDim_le_pred {e : ℕ} [NeZero e] (P : Set (TropProjTorus e)) :
    tropDim P ≤ e - 1 := by
  rw [tropDim_def]
  rcases Set.eq_empty_or_nonempty
      { d : ℕ | ∃ C : Set (TropProjTorus e), Convex ℝ C ∧ C ⊆ P ∧
        d = Module.finrank ℝ (vectorSpan ℝ C) } with hem | hne
  · rw [hem, csSup_empty]; exact Nat.zero_le _
  · exact csSup_le hne fun d ⟨C, _, _, hd⟩ ↦ by
      have hdim : FiniteDimensional ℝ (TropProjTorus e) := finiteDimensional_tropProjTorus
      rw [hd]
      exact (Submodule.finrank_le (vectorSpan ℝ C)).trans (finrank_tropProjTorus e).le

theorem le_tropDim_of_convex_subset {e : ℕ} [NeZero e] {P C : Set (TropProjTorus e)}
    (hC : Convex ℝ C) (hCP : C ⊆ P) :
    Module.finrank ℝ (vectorSpan ℝ C) ≤ tropDim P :=
  le_csSup (tropDim_set_bddAbove P) ⟨C, hC, hCP, rfl⟩

end Papers.arxiv_2303_02539

