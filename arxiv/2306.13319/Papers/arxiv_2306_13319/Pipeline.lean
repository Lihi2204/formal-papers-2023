module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhengyu Li, Curtis Bright, Vijay Ganesh, "A
   SAT Solver and Computer Algebra Attack on the Minimum Kochen-Specker Problem",
   arXiv:2306.13319 (v1), https://arxiv.org/abs/2306.13319, DOI:
   https://doi.org/10.24963/ijcai.2024/210. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Logic.Propositional.DRAT
public import Papers.arxiv_2306_13319.ConwayKochen
public import Papers.arxiv_2306_13319.Embeddability
public import Papers.arxiv_2306_13319.SymmetryBreaking

import Mathlib.Data.Finset.Card

/-!
# SAT+CAS Pipeline, Orderly Prefix & Subgraph Blocking, Cube-and-Conquer, and 24-Vector Bound

Formalizes the remaining mathematical components of `arXiv:2306.13319v1`
(`arxiv-new.tex`):

1. **Original vs. Extended KS Vector Systems** (Section 1.1, lines 123–163; Section 3, line 352;
   Table 1): defines `IsExtendedKSVectorSystem`, separates it from `IsKSVectorSystem` via
   `conwayKochenVectors`, and witnesses its non-emptiness via `ck55Vectors`.
2. **Orderly Generation Prefix Blocking Clauses** (Section 5, lines 444–478; Section 9,
   lines 667–671): arbitrary upper-left prefix inheritance `isCanonicalOrderly_comap_castLE`,
   blocking clause `nonCanonicalPrefixClause`, witness soundness from `ColLexLT`, and canonical
   completeness of `ksSATFormulaRelaxed`.
3. **Minimal Unembeddable Subgraph Blocking Clauses** (Section 6, lines 550–558; Section 9,
   lines 672–674): `subgraphBlockingClause`, soundness against `IsEmbeddableGraph`, and
   specializations to `cycleGraph 4`, `graph10_1`, and `graph10_2`.
4. **Cube-and-Conquer & Iterative Proof Splitting** (Section 2.3, lines 334–340; Section 7,
   lines 561–569): `ksSATFormulaNoNonColor`, `cubeUnitClauses`, `SatisfiesCube`, `IsCubeCover`,
   binary splitting, iterative subcube refinement, and subformula cube-cover transfer.
5. **DRUP-T / Initial-DRAT-T Exhaustive Search and the 24-Vector Lower Bound** (Section 4.4,
   lines 425–430; Section 8.2, lines 647–648; Section 9, lines 658–695; Section 1, line 109):
   `candidateGraphClause`, `IsKSTrustedBlockingClause`, exhaustive elimination theorems for
   sequential and Cube-and-Conquer `ValidDRUPT` and initial-trusted `ValidDRATT` proofs,
   `twentyFour_le_card_of_ksVectorSystem` (over `[RCLike 𝕜]`, `ℝ`, and `ℂ`), and concrete
   non-vacuity checks.

## Main declarations

- `IsExtendedKSVectorSystem`, `not_isExtendedKSVectorSystem_conwayKochenVectors`,
  `ck55Raw`, `ck55VecRaw`, `ck55Vec`, `ck55Vectors`, `mem_ck55Vectors_iff`, `ck55Vec_castLE`,
  `conwayKochenVectors_subset_ck55Vectors`, `ck55Vec_norm_one`, `ck55Vec_linearIndependent`,
  `ck55Vec_injective`, `ck55Vectors_card`, `isVectorSystem_ck55Vectors`,
  `not_is010ColorableVectorSystem_ck55Vectors`, `isExtendedKSVectorSystem_ck55Vectors`,
  `exists_isExtendedKSVectorSystem_card_55`, `exists_isExtendedKSVectorSystem`
- `isCanonicalOrderly_comap_castLE`, `nonCanonicalPrefixClause`,
  `evalClause_nonCanonicalPrefixClause_eq_false_iff`, `existsUnique_canonical_ksSATFormulaRelaxed`
- `subgraphBlockingClause`, `evalClause_subgraphBlockingClause_eq_false_iff`,
  `evalClause_subgraphBlockingClause_of_isEmbeddableGraph`
- `ksSATFormulaNoNonColor`, `cubeUnitClauses`, `SatisfiesCube`, `IsCubeCover`,
  `binarySplitCube`, `isCubeCover_binarySplit`, `isCubeCover_flatMap_split`,
  `isCubeCover_ksSATFormulaRelaxed_of_noNonColor`, `exhaustive_enumeration_of_cubeCover`
- `candidateGraphClause`, `IsKSTrustedBlockingClause`,
  `no_canonical_embeddable_ksCandidate_of_validDRUPT`,
  `no_canonical_embeddable_ksCandidate_of_cnc_validDRUPT`,
  `no_canonical_embeddable_ksCandidate_of_cnc_validDRATT_initial`,
  `twentyFour_le_card_of_ksVectorSystem`, `twentyFour_le_card_of_ksVectorSystem_real`,
  `twentyFour_le_card_of_ksVectorSystem_complex`

## Source correspondence

- `arxiv-new.tex:123-163, 352-353`, Table 1: `IsExtendedKSVectorSystem`,
  `not_isExtendedKSVectorSystem_conwayKochenVectors`, `ck55Vectors`,
  `isExtendedKSVectorSystem_ck55Vectors`, `exists_isExtendedKSVectorSystem_card_55`,
  `exists_isExtendedKSVectorSystem`.
- `arxiv-new.tex:444-478, 667-671`: `isCanonicalOrderly_comap_castLE`,
  `nonCanonicalPrefixClause`, `evalClause_nonCanonicalPrefixClause_of_colLexLT`,
  `existsUnique_canonical_ksSATFormulaRelaxed`.
- `arxiv-new.tex:550-558, 672-674`: `subgraphBlockingClause`,
  `evalClause_subgraphBlockingClause_eq_false_iff`,
  `evalClause_subgraphBlockingClause_of_isEmbeddableGraph`.
- `arxiv-new.tex:334-340, 561-569`: `ksSATFormulaNoNonColor`, `cubeUnitClauses`,
  `SatisfiesCube`, `IsCubeCover`, `isCubeCover_binarySplit`, `isCubeCover_flatMap_split`,
  `isCubeCover_ksSATFormulaRelaxed_of_noNonColor`.
- `arxiv-new.tex:109, 425-430, 647-648, 658-695`: `candidateGraphClause`,
  `IsKSTrustedBlockingClause`, `no_canonical_embeddable_ksCandidate_of_cnc_validDRUPT`,
  `no_canonical_embeddable_ksCandidate_of_cnc_validDRATT_initial`,
  `twentyFour_le_card_of_ksVectorSystem`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_13319

open SimpleGraph BooleanFunction PropositionalLogic InnerProductSpace

/-! ### 1. Original vs. Extended Kochen–Specker Vector Systems (Section 1.1) -/

section ExtendedKSSystem

/-- An **extended 3-dimensional Kochen–Specker vector system** (`arxiv-new.tex:125-136, 352`) is
a KS vector system in which every vector belongs to a mutually orthogonal triple and every pair of
distinct orthogonal vectors extends to a mutually orthogonal triple within `S`. -/
def IsExtendedKSVectorSystem (𝕜 : Type*) [RCLike 𝕜]
    (S : Finset (EuclideanSpace 𝕜 (Fin 3))) : Prop :=
  IsKSVectorSystem 𝕜 S ∧
    (∀ u ∈ S, ∃ v ∈ S, ∃ w ∈ S,
      u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ ⟪u, v⟫_𝕜 = 0 ∧ ⟪u, w⟫_𝕜 = 0 ∧ ⟪v, w⟫_𝕜 = 0) ∧
    (∀ u ∈ S, ∀ v ∈ S, u ≠ v → ⟪u, v⟫_𝕜 = 0 →
      ∃ w ∈ S, u ≠ w ∧ v ≠ w ∧ ⟪u, w⟫_𝕜 = 0 ∧ ⟪v, w⟫_𝕜 = 0)

/-- Definitional expansion of `IsExtendedKSVectorSystem`. -/
theorem isExtendedKSVectorSystem_def (𝕜 : Type*) [RCLike 𝕜]
    (S : Finset (EuclideanSpace 𝕜 (Fin 3))) :
    IsExtendedKSVectorSystem 𝕜 S =
      (IsKSVectorSystem 𝕜 S ∧
        (∀ u ∈ S, ∃ v ∈ S, ∃ w ∈ S,
          u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ ⟪u, v⟫_𝕜 = 0 ∧ ⟪u, w⟫_𝕜 = 0 ∧ ⟪v, w⟫_𝕜 = 0) ∧
        (∀ u ∈ S, ∀ v ∈ S, u ≠ v → ⟪u, v⟫_𝕜 = 0 →
          ∃ w ∈ S, u ≠ w ∧ v ≠ w ∧ ⟪u, w⟫_𝕜 = 0 ∧ ⟪v, w⟫_𝕜 = 0)) := by
  rfl

/-- Logical characterization of `IsExtendedKSVectorSystem`. -/
theorem isExtendedKSVectorSystem_iff (𝕜 : Type*) [RCLike 𝕜]
    {S : Finset (EuclideanSpace 𝕜 (Fin 3))} :
    IsExtendedKSVectorSystem 𝕜 S ↔
      IsKSVectorSystem 𝕜 S ∧
        (∀ u ∈ S, ∃ v ∈ S, ∃ w ∈ S,
          u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ ⟪u, v⟫_𝕜 = 0 ∧ ⟪u, w⟫_𝕜 = 0 ∧ ⟪v, w⟫_𝕜 = 0) ∧
        (∀ u ∈ S, ∀ v ∈ S, u ≠ v → ⟪u, v⟫_𝕜 = 0 →
          ∃ w ∈ S, u ≠ w ∧ v ≠ w ∧ ⟪u, w⟫_𝕜 = 0 ∧ ⟪v, w⟫_𝕜 = 0) := Iff.rfl

/-- Every extended KS vector system is an original KS vector system. -/
theorem IsExtendedKSVectorSystem.isKSVectorSystem {𝕜 : Type*} [RCLike 𝕜]
    {S : Finset (EuclideanSpace 𝕜 (Fin 3))} (hS : IsExtendedKSVectorSystem 𝕜 S) :
    IsKSVectorSystem 𝕜 S :=
  hS.1

private def ck31RawDot (i j : Fin 31) : ℤ :=
  ck31Raw i 0 * ck31Raw j 0 + ck31Raw i 1 * ck31Raw j 1 + ck31Raw i 2 * ck31Raw j 2

private lemma ck31Raw_two_six_dot : ck31RawDot 2 6 = 0 := by
  rw [ck31RawDot, ck31Raw_def]
  decide

private lemma ck31Raw_two_six_no_third :
    ∀ k : Fin 31, k = 2 ∨ k = 6 ∨ ck31RawDot 2 k ≠ 0 ∨ ck31RawDot 6 k ≠ 0 := by
  simp only [ck31RawDot, ck31Raw_def]
  decide

private lemma ck31Vec_inner_eq_zero_iff (𝕜 : Type*) [RCLike 𝕜] (i j : Fin 31) :
    ⟪ck31Vec 𝕜 i, ck31Vec 𝕜 j⟫_𝕜 = 0 ↔ ck31RawDot i j = 0 := by
  have hraw : ⟪ck31VecRaw 𝕜 i, ck31VecRaw 𝕜 j⟫_𝕜 = ((ck31RawDot i j : ℤ) : 𝕜) := by
    rw [ck31VecRaw_def, ck31VecRaw_def, EuclideanSpace.inner_toLp_toLp]
    simp only [dotProduct, Pi.star_apply, star_intCast, ck31RawDot, Fin.sum_univ_three]
    push_cast
    ring
  have hpos : ∀ b : Fin 31, 0 < ck31RawDot b b := by
    simp only [ck31RawDot, ck31Raw_def]
    decide
  have hnz : ∀ a : Fin 31, ((‖ck31VecRaw 𝕜 a‖⁻¹ : ℝ) : 𝕜) ≠ 0 := fun a ha ↦ by
    have h0 : ‖ck31VecRaw 𝕜 a‖⁻¹ = 0 := RCLike.ofReal_eq_zero.mp ha
    have hn : ck31VecRaw 𝕜 a ≠ 0 := fun hzero ↦ by
      have hc : ∀ t : Fin 3, (ck31Raw a t : 𝕜) = 0 := fun t ↦ by
        rw [ck31VecRaw_def] at hzero
        simpa using congrFun (congrArg WithLp.ofLp hzero) t
      have hsq : ((ck31RawDot a a : ℤ) : 𝕜) = 0 := by
        simp [ck31RawDot, hc]
      exact (hpos a).ne' (Int.cast_eq_zero.mp hsq)
    exact inv_ne_zero (norm_ne_zero_iff.mpr hn) h0
  have hck : ∀ a : Fin 31, ck31Vec 𝕜 a =
      ((‖ck31VecRaw 𝕜 a‖⁻¹ : ℝ) : 𝕜) • ck31VecRaw 𝕜 a := fun a ↦ by
    rw [ck31Vec_def]
  rw [hck i, hck j, inner_smul_left, inner_smul_right, hraw]
  simp only [RCLike.conj_ofReal, mul_eq_zero, Int.cast_eq_zero, hnz i, hnz j, false_or]

/-- The `31`-vector Conway–Kochen system is an original KS vector system that is **not** an
extended KS vector system (`arxiv-new.tex`, Table 1: `31` vs `51`), since the orthogonal pair
`(2, -1, 1)` and `(1, 2, 0)` has no third vector orthogonal to both within the `31` vectors. -/
theorem not_isExtendedKSVectorSystem_conwayKochenVectors (𝕜 : Type*) [RCLike 𝕜] :
    ¬ IsExtendedKSVectorSystem 𝕜 (conwayKochenVectors 𝕜) := by
  intro hExt
  have hpair := hExt.2.2 (ck31Vec 𝕜 2) ((mem_conwayKochenVectors_iff 𝕜).mpr ⟨2, rfl⟩)
    (ck31Vec 𝕜 6) ((mem_conwayKochenVectors_iff 𝕜).mpr ⟨6, rfl⟩)
    ((ck31Vec_injective 𝕜).ne (by decide))
    ((ck31Vec_inner_eq_zero_iff 𝕜 2 6).mpr ck31Raw_two_six_dot)
  obtain ⟨w, hw, h2w, h6w, horth2, horth6⟩ := hpair
  obtain ⟨k, rfl⟩ := (mem_conwayKochenVectors_iff 𝕜).mp hw
  rcases ck31Raw_two_six_no_third k with rfl | rfl | hd2 | hd6
  · exact h2w rfl
  · exact h6w rfl
  · exact hd2 ((ck31Vec_inner_eq_zero_iff 𝕜 2 k).mp horth2)
  · exact hd6 ((ck31Vec_inner_eq_zero_iff 𝕜 6 k).mp horth6)

private def ck55Extra : Fin 24 → Fin 3 → ℤ :=
  ![ ![1, -5, -2], ![1, 5, -2], ![1, -5, 2], ![1, 5, 2], ![2, -1, -5], ![2, 5, 1],
     ![1, 2, -5], ![1, 2, 5], ![2, -1, 5], ![2, 5, -1], ![5, -2, -1], ![5, -2, 1],
     ![5, -1, -2], ![1, -2, 1], ![1, -2, -1], ![5, -1, 2], ![5, 1, -2], ![2, 1, -1],
     ![2, 1, 1], ![5, 1, 2], ![2, -5, -1], ![2, -5, 1], ![5, 2, -1], ![5, 2, 1] ]

/-- Integer coordinate representatives for the `55`-vector extended 3D KS system extending
`ck31Raw` with `24` completion vectors. -/
def ck55Raw (i : Fin 55) : Fin 3 → ℤ :=
  if h : i.1 < 31 then ck31Raw ⟨i.1, h⟩ else ck55Extra ⟨i.1 - 31, by omega⟩

/-- Unnormalized embedding of `ck55Raw i` into `EuclideanSpace 𝕜 (Fin 3)`. -/
noncomputable def ck55VecRaw (𝕜 : Type*) [RCLike 𝕜] (i : Fin 55) :
    EuclideanSpace 𝕜 (Fin 3) :=
  WithLp.toLp 2 (fun j ↦ (ck55Raw i j : 𝕜))

/-- Unit-normalized `55` vectors of the extended Conway–Kochen system in
`EuclideanSpace 𝕜 (Fin 3)`. -/
noncomputable def ck55Vec (𝕜 : Type*) [RCLike 𝕜] (i : Fin 55) :
    EuclideanSpace 𝕜 (Fin 3) :=
  ((‖ck55VecRaw 𝕜 i‖⁻¹ : ℝ) : 𝕜) • ck55VecRaw 𝕜 i

/-- Finite set of `55` unit vectors in `EuclideanSpace 𝕜 (Fin 3)` extending `conwayKochenVectors 𝕜`
to an extended KS vector system. -/
noncomputable def ck55Vectors (𝕜 : Type*) [RCLike 𝕜] :
    Finset (EuclideanSpace 𝕜 (Fin 3)) := by
  classical
  exact Finset.univ.image (ck55Vec 𝕜)

/-- Membership characterization for `ck55Vectors`. -/
@[simp]
theorem mem_ck55Vectors_iff (𝕜 : Type*) [RCLike 𝕜] {v : EuclideanSpace 𝕜 (Fin 3)} :
    v ∈ ck55Vectors 𝕜 ↔ ∃ i : Fin 55, ck55Vec 𝕜 i = v := by
  classical
  simp [ck55Vectors]

/-- The first `31` vectors of `ck55Vec 𝕜` coincide with `ck31Vec 𝕜`. -/
theorem ck55Vec_castLE (𝕜 : Type*) [RCLike 𝕜] (i : Fin 31) :
    ck55Vec 𝕜 (i.castLE (by decide)) = ck31Vec 𝕜 i := by
  have hraw : ck55Raw (i.castLE (by decide)) = ck31Raw i := by
    simp [ck55Raw, i.isLt]
  have hvecRaw : ck55VecRaw 𝕜 (i.castLE (by decide)) = ck31VecRaw 𝕜 i := by
    rw [ck55VecRaw, ck31VecRaw_def, hraw]
  rw [ck55Vec, ck31Vec_def]
  simp only [hvecRaw]

/-- `conwayKochenVectors 𝕜` is contained in `ck55Vectors 𝕜`. -/
theorem conwayKochenVectors_subset_ck55Vectors (𝕜 : Type*) [RCLike 𝕜] :
    conwayKochenVectors 𝕜 ⊆ ck55Vectors 𝕜 := by
  intro v hv
  obtain ⟨i, rfl⟩ := (mem_conwayKochenVectors_iff 𝕜).mp hv
  exact (mem_ck55Vectors_iff 𝕜).mpr ⟨i.castLE (by decide), ck55Vec_castLE 𝕜 i⟩

private def ck55NatList : List (ℕ × ℕ × ℕ) :=
  [ (7, 5, 6), (7, 5, 4), (7, 4, 6), (7, 4, 5), (7, 4, 4), (6, 7, 6), (6, 7, 5), (6, 7, 4),
    (6, 6, 7), (6, 6, 6), (6, 6, 5), (6, 6, 4), (6, 6, 3), (6, 5, 7), (6, 5, 6), (6, 5, 5),
    (6, 5, 4), (6, 5, 3), (6, 4, 7), (6, 4, 6), (6, 4, 5), (6, 4, 4), (6, 4, 3), (5, 7, 6),
    (5, 7, 4), (5, 6, 7), (5, 6, 6), (5, 6, 5), (5, 6, 4), (5, 6, 3), (5, 5, 6), (6, 0, 3),
    (6, 10, 3), (6, 0, 7), (6, 10, 7), (7, 4, 0), (7, 10, 6), (6, 7, 0), (6, 7, 10), (7, 4, 10),
    (7, 10, 4), (10, 3, 4), (10, 3, 6), (10, 4, 3), (6, 3, 6), (6, 3, 4), (10, 4, 7), (10, 6, 3),
    (7, 6, 4), (7, 6, 6), (10, 6, 7), (7, 0, 4), (7, 0, 6), (10, 7, 4), (10, 7, 6) ]

private def ck55Triads : List (ℕ × ℕ × ℕ) :=
  [ (0, 12, 31), (0, 17, 27), (0, 22, 32), (1, 8, 33), (1, 13, 27), (1, 18, 34), (2, 6, 35),
    (2, 11, 26), (2, 17, 36), (3, 5, 37), (3, 6, 30), (3, 7, 38), (4, 6, 39), (4, 9, 28),
    (4, 13, 40), (5, 16, 19), (5, 29, 41), (7, 14, 21), (7, 25, 42), (8, 11, 20), (8, 24, 43),
    (9, 12, 20), (9, 16, 44), (10, 18, 21), (10, 19, 22), (10, 20, 30), (11, 14, 45), (12, 23, 46),
    (13, 48, 51), (14, 16, 27), (15, 23, 29), (15, 24, 25), (15, 26, 28), (15, 27, 30),
    (17, 49, 52), (18, 23, 47), (19, 26, 48), (21, 28, 49), (22, 24, 50), (25, 44, 53),
    (29, 45, 54) ]

private lemma ck55NatList_length : ck55NatList.length = 55 := by decide

private lemma ck31Raw_eq_nat :
    ∀ i : Fin 31, (ck31Raw i 0 + 5, ck31Raw i 1 + 5, ck31Raw i 2 + 5) =
      let t := ck55NatList[i.1]'(by rw [ck55NatList_length]; omega)
      ((t.1 : ℤ), (t.2.1 : ℤ), (t.2.2 : ℤ)) := by
  rw [ck31Raw_def]
  decide

private lemma ck55Extra_eq_nat :
    ∀ i : Fin 24, (ck55Extra i 0 + 5, ck55Extra i 1 + 5, ck55Extra i 2 + 5) =
      let t := ck55NatList[31 + i.1]'(by rw [ck55NatList_length]; omega)
      ((t.1 : ℤ), (t.2.1 : ℤ), (t.2.2 : ℤ)) := by
  decide

private lemma ck55Raw_coords_nat (i : Fin 55) :
    let t := ck55NatList[i.1]'(by rw [ck55NatList_length]; exact i.isLt)
    ck55Raw i 0 = (t.1 : ℤ) - 5 ∧
    ck55Raw i 1 = (t.2.1 : ℤ) - 5 ∧
    ck55Raw i 2 = (t.2.2 : ℤ) - 5 := by
  have heq : (ck55Raw i 0 + 5, ck55Raw i 1 + 5, ck55Raw i 2 + 5) =
      let t := ck55NatList[i.1]'(by rw [ck55NatList_length]; exact i.isLt)
      ((t.1 : ℤ), (t.2.1 : ℤ), (t.2.2 : ℤ)) := by
    by_cases h : i.1 < 31
    · simp only [ck55Raw, h, ↓reduceDIte]
      exact ck31Raw_eq_nat ⟨i.1, h⟩
    · simp only [ck55Raw, h, ↓reduceDIte]
      have h1 := ck55Extra_eq_nat ⟨i.1 - 31, by omega⟩
      have hopt : ck55NatList[i.1]? = ck55NatList[31 + (i.1 - 31)]? := by congr 1; omega
      rw [List.getElem?_eq_getElem (by rw [ck55NatList_length]; exact i.isLt),
        List.getElem?_eq_getElem (by rw [ck55NatList_length]; omega), Option.some.injEq] at hopt
      simpa [hopt] using h1
  have h0 := congrArg Prod.fst heq
  have h1 := congrArg (fun p ↦ p.2.1) heq
  have h2 := congrArg (fun p ↦ p.2.2) heq
  dsimp only at h0 h1 h2
  exact ⟨by omega, by omega, by omega⟩

private def ck55Dot (i j : Fin 55) : ℤ :=
  let u := ck55Raw i
  let v := ck55Raw j
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

private lemma ck55Dot_comm (i j : Fin 55) : ck55Dot i j = ck55Dot j i := by
  simp only [ck55Dot]
  ring

private def dotNat0 (u v : ℕ × ℕ × ℕ) : Bool :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2 + 75 ==
    5 * (u.1 + u.2.1 + u.2.2 + v.1 + v.2.1 + v.2.2)

private def normPosNat (u : ℕ × ℕ × ℕ) : Bool :=
  Nat.blt (10 * (u.1 + u.2.1 + u.2.2)) (u.1 * u.1 + u.2.1 * u.2.1 + u.2.2 * u.2.2 + 75)

private def crossNzNat (u v : ℕ × ℕ × ℕ) : Bool :=
  u.2.1 * v.2.2 + 5 * (u.2.2 + v.2.1) != u.2.2 * v.2.1 + 5 * (u.2.1 + v.2.2) ||
  u.2.2 * v.1 + 5 * (u.1 + v.2.2) != u.1 * v.2.2 + 5 * (u.2.2 + v.1) ||
  u.1 * v.2.1 + 5 * (u.2.1 + v.1) != u.2.1 * v.1 + 5 * (u.1 + v.2.1)

private def pairsCrossNzNat : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | u :: us => us.all (crossNzNat u) && pairsCrossNzNat us

private def pairInTriads (a b : ℕ) : Bool :=
  ck55Triads.any fun t ↦
    (a == t.1 && b == t.2.1) || (a == t.1 && b == t.2.2) || (a == t.2.1 && b == t.2.2)

private def pairsClosedFast : ℕ → List (ℕ × ℕ × ℕ) → Bool
  | _, [] => true
  | a, u :: us =>
    ((us.zipIdx (a + 1)).all fun p ↦ !(dotNat0 u p.1) || pairInTriads a p.2) &&
    pairsClosedFast (a + 1) us

private lemma ck55_norm_ok : ck55NatList.all normPosNat = true := by decide

private lemma ck55_cross_ok : pairsCrossNzNat ck55NatList = true := by decide

private lemma ck55_triads_valid :
    (ck55Triads.all fun t ↦
      let a := t.1; let b := t.2.1; let c := t.2.2
      Nat.blt a b && Nat.blt b c && Nat.blt c 55 &&
        match ck55NatList[a]?, ck55NatList[b]?, ck55NatList[c]? with
        | some va, some vb, some vc => dotNat0 va vb && dotNat0 va vc && dotNat0 vb vc
        | _, _, _ => false) = true := by decide

private lemma ck55_has_triad_ok :
    ((List.range 55).all fun i ↦
      ck55Triads.any fun t ↦ i == t.1 || i == t.2.1 || i == t.2.2) = true := by decide

private lemma ck55_closed_ok : pairsClosedFast 0 ck55NatList = true := by decide

private lemma ck55Dot_eq_zero_iff_dotNat0 (i j : Fin 55) :
    ck55Dot i j = 0 ↔
      dotNat0 (ck55NatList[i.1]'(by rw [ck55NatList_length]; exact i.isLt))
        (ck55NatList[j.1]'(by rw [ck55NatList_length]; exact j.isLt)) = true := by
  obtain ⟨hi0, hi1, hi2⟩ := ck55Raw_coords_nat i
  obtain ⟨hj0, hj1, hj2⟩ := ck55Raw_coords_nat j
  simp only [ck55Dot, dotNat0, beq_iff_eq, hi0, hi1, hi2, hj0, hj1, hj2]
  rw [← Int.natCast_inj]
  push_cast
  constructor <;> intro h <;> linarith

private lemma ck55NormSq_pos (i : Fin 55) : 0 < ck55Dot i i := by
  have h := List.all_eq_true.mp ck55_norm_ok
    (ck55NatList[i.1]'(by rw [ck55NatList_length]; exact i.isLt)) (List.getElem_mem _)
  simp only [normPosNat, Nat.blt_eq] at h
  obtain ⟨hi0, hi1, hi2⟩ := ck55Raw_coords_nat i
  simp only [ck55Dot, hi0, hi1, hi2]
  zify at h
  linarith

private lemma crossNzNat_of_pairsCrossNzNat :
    ∀ {l : List (ℕ × ℕ × ℕ)}, pairsCrossNzNat l = true →
      ∀ {a b : ℕ} (hab : a < b) (hb : b < l.length),
        crossNzNat (l[a]'(Nat.lt_trans hab hb)) (l[b]'hb) = true
  | [], _, _, _, _, hb => by simp at hb
  | _ :: _, _, _, 0, hab, _ => by omega
  | _ :: us, h, 0, b + 1, _, hb => by
    simp only [pairsCrossNzNat, Bool.and_eq_true] at h
    exact List.all_eq_true.mp h.1 (us[b]'(Nat.lt_of_succ_lt_succ hb)) (List.getElem_mem _)
  | _ :: _, h, a + 1, b + 1, hab, hb => by
    simp only [pairsCrossNzNat, Bool.and_eq_true] at h
    exact crossNzNat_of_pairsCrossNzNat h.2
      (Nat.lt_of_succ_lt_succ hab) (Nat.lt_of_succ_lt_succ hb)

private lemma ck55VecRaw_ne_zero (𝕜 : Type*) [RCLike 𝕜] (i : Fin 55) :
    ck55VecRaw 𝕜 i ≠ 0 := by
  intro h0
  have hsq : ∑ j : Fin 3, (ck55Raw i j : 𝕜) * (ck55Raw i j : 𝕜) = 0 := by
    have hc : ∀ j : Fin 3, (ck55Raw i j : 𝕜) = 0 := fun j ↦ by
      simpa [ck55VecRaw] using congrFun (congrArg WithLp.ofLp h0) j
    simp [hc]
  have hcast : ((ck55Dot i i : ℤ) : 𝕜) = 0 := by
    simpa [ck55Dot, Fin.sum_univ_three] using hsq
  exact (ck55NormSq_pos i).ne' (Int.cast_eq_zero.mp hcast)

/-- Every `ck55Vec 𝕜 i` has unit norm. -/
theorem ck55Vec_norm_one (𝕜 : Type*) [RCLike 𝕜] (i : Fin 55) :
    ‖ck55Vec 𝕜 i‖ = 1 := by
  have hpos : 0 < ‖ck55VecRaw 𝕜 i‖ := norm_pos_iff.mpr (ck55VecRaw_ne_zero 𝕜 i)
  rw [ck55Vec, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hpos),
    inv_mul_cancel₀ hpos.ne']

private lemma ck55Vec_scale_ne_zero (𝕜 : Type*) [RCLike 𝕜] (i : Fin 55) :
    ((‖ck55VecRaw 𝕜 i‖⁻¹ : ℝ) : 𝕜) ≠ 0 := by
  intro h
  have h0 : ‖ck55VecRaw 𝕜 i‖⁻¹ = 0 := RCLike.ofReal_eq_zero.mp h
  exact inv_ne_zero (norm_ne_zero_iff.mpr (ck55VecRaw_ne_zero 𝕜 i)) h0

private lemma crossProduct_ck55_ne_zero (𝕜 : Type*) [RCLike 𝕜] {i j : Fin 55}
    (hnz : crossNzNat (ck55NatList[i.1]'(by rw [ck55NatList_length]; exact i.isLt))
      (ck55NatList[j.1]'(by rw [ck55NatList_length]; exact j.isLt)) = true) :
    crossProduct (fun t ↦ (ck55Raw i t : 𝕜)) (fun t ↦ (ck55Raw j t : 𝕜)) ≠ 0 := by
  obtain ⟨hi0, hi1, hi2⟩ := ck55Raw_coords_nat i
  obtain ⟨hj0, hj1, hj2⟩ := ck55Raw_coords_nat j
  intro h0
  have hcross : ∀ a b c d : ℕ,
      ((a : 𝕜) - 5) * ((b : 𝕜) - 5) - ((c : 𝕜) - 5) * ((d : 𝕜) - 5) = 0 →
      a * b + 5 * (c + d) = c * d + 5 * (a + b) := fun a b c d heq ↦ by
    have hz : ((a : ℤ) - 5) * ((b : ℤ) - 5) - ((c : ℤ) - 5) * ((d : ℤ) - 5) = 0 :=
      (Int.cast_eq_zero (α := 𝕜)).mp (by push_cast; exact heq)
    rw [← Int.natCast_inj]; push_cast; linarith
  have hc (t : Fin 3) :
      (crossProduct (fun s ↦ (ck55Raw i s : 𝕜)) (fun s ↦ (ck55Raw j s : 𝕜))) t = 0 :=
    congrFun h0 t
  have h0' := hc 0; have h1' := hc 1; have h2' := hc 2
  simp only [cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    hi0, hi1, hi2, hj0, hj1, hj2, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat] at h0' h1' h2'
  have e0 := hcross _ _ _ _ h0'
  have e1 := hcross _ _ _ _ h1'
  have e2 := hcross _ _ _ _ h2'
  simp [crossNzNat, e0, e1, e2] at hnz

/-- Any two distinct vectors among `ck55Vec 𝕜` are linearly independent over `𝕜`. -/
theorem ck55Vec_linearIndependent (𝕜 : Type*) [RCLike 𝕜] {i j : Fin 55} (hij : i ≠ j) :
    LinearIndependent 𝕜 ![ck55Vec 𝕜 i, ck55Vec 𝕜 j] := by
  have hcross : crossProduct (fun t ↦ (ck55Raw i t : 𝕜)) (fun t ↦ (ck55Raw j t : 𝕜)) ≠ 0 := by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact crossProduct_ck55_ne_zero 𝕜 (crossNzNat_of_pairsCrossNzNat ck55_cross_ok hlt
        (by rw [ck55NatList_length]; exact j.isLt))
    · rw [← cross_anticomm, neg_ne_zero]
      exact crossProduct_ck55_ne_zero 𝕜 (crossNzNat_of_pairsCrossNzNat ck55_cross_ok hgt
        (by rw [ck55NatList_length]; exact i.isLt))
  have hli : LinearIndependent 𝕜 ![ck55VecRaw 𝕜 i, ck55VecRaw 𝕜 j] := by
    have hli0 := crossProduct_ne_zero_iff_linearIndependent.mp hcross
    rw [LinearIndependent.pair_iff] at hli0 ⊢
    exact fun a b hab ↦ hli0 a b (by ext t; exact congrFun (congrArg WithLp.ofLp hab) t)
  rw [LinearIndependent.pair_iff] at hli ⊢
  intro s t hst
  rcases hli (s * ((‖ck55VecRaw 𝕜 i‖⁻¹ : ℝ) : 𝕜)) (t * ((‖ck55VecRaw 𝕜 j‖⁻¹ : ℝ) : 𝕜))
      (by simpa only [ck55Vec, smul_smul] using hst) with ⟨hs, ht⟩
  exact ⟨(mul_eq_zero.mp hs).resolve_right (ck55Vec_scale_ne_zero 𝕜 i),
    (mul_eq_zero.mp ht).resolve_right (ck55Vec_scale_ne_zero 𝕜 j)⟩

/-- The `55` vectors `ck55Vec 𝕜 i` are pairwise distinct. -/
theorem ck55Vec_injective (𝕜 : Type*) [RCLike 𝕜] : Function.Injective (ck55Vec 𝕜) := by
  intro i j hij
  by_contra hne
  have h := (LinearIndependent.pair_iff.mp (ck55Vec_linearIndependent 𝕜 hne)) 1 (-1)
  rw [hij, one_smul, neg_one_smul, add_neg_cancel] at h
  exact one_ne_zero (h rfl).1

/-- `ck55Vectors 𝕜` has exact cardinality `55`. -/
theorem ck55Vectors_card (𝕜 : Type*) [RCLike 𝕜] : (ck55Vectors 𝕜).card = 55 := by
  classical
  rw [ck55Vectors, Finset.card_image_of_injective Finset.univ (ck55Vec_injective 𝕜),
    Finset.card_fin]

/-- `ck55Vectors 𝕜` is a valid `3`-dimensional unit vector system over `𝕜`. -/
theorem isVectorSystem_ck55Vectors (𝕜 : Type*) [RCLike 𝕜] :
    IsVectorSystem 𝕜 (ck55Vectors 𝕜) := by
  rw [isVectorSystem_def, SimpleGraph.IsUnitVectorSystem,
    PaperLib.SimpleGraph.isUnitVectorSystem_iff]
  refine ⟨?_, ?_⟩
  · intro v hv
    obtain ⟨i, rfl⟩ := (mem_ck55Vectors_iff 𝕜).mp hv
    exact ck55Vec_norm_one 𝕜 i
  · intro u hu v hv huv
    obtain ⟨i, rfl⟩ := (mem_ck55Vectors_iff 𝕜).mp hu
    obtain ⟨j, rfl⟩ := (mem_ck55Vectors_iff 𝕜).mp hv
    exact ck55Vec_linearIndependent 𝕜 (fun hij ↦ huv (congrArg (ck55Vec 𝕜) hij))

/-- `ck55Vectors 𝕜` is not `010`-colorable over `𝕜`. -/
theorem not_is010ColorableVectorSystem_ck55Vectors (𝕜 : Type*) [RCLike 𝕜] :
    ¬ Is010ColorableVectorSystem 𝕜 (ck55Vectors 𝕜) := by
  intro hcol
  rw [is010ColorableVectorSystem_iff_orthogonalityGraphVec] at hcol
  let φ : orthogonalityGraphVec 𝕜 (ck31Vec 𝕜) →g orthogonalityGraph 𝕜 (ck55Vectors 𝕜) :=
    { toFun := fun i ↦
        ⟨ck31Vec 𝕜 i, conwayKochenVectors_subset_ck55Vectors 𝕜
          ((mem_conwayKochenVectors_iff 𝕜).mpr ⟨i, rfl⟩)⟩
      map_rel' := fun {i j} hij ↦ by
        rw [SimpleGraph.orthogonalityGraphVec,
          PaperLib.SimpleGraph.orthogonalityGraphVec_adj] at hij
        rw [orthogonalityGraph_adj]
        exact ⟨fun h ↦ hij.1 ((ck31Vec_injective 𝕜) congr(Subtype.val $h)), hij.2⟩ }
  exact not_is010Colorable_orthogonalityGraphVec_ck31Vec 𝕜
    (PaperLib.SimpleGraph.Is010Colorable.of_hom φ hcol)

private lemma ck55Vec_inner_eq_zero_iff (𝕜 : Type*) [RCLike 𝕜] (i j : Fin 55) :
    ⟪ck55Vec 𝕜 i, ck55Vec 𝕜 j⟫_𝕜 = 0 ↔ ck55Dot i j = 0 := by
  have hraw : ⟪ck55VecRaw 𝕜 i, ck55VecRaw 𝕜 j⟫_𝕜 = ((ck55Dot i j : ℤ) : 𝕜) := by
    rw [ck55VecRaw, ck55VecRaw, EuclideanSpace.inner_toLp_toLp]
    simp only [dotProduct, Pi.star_apply, star_intCast, ck55Dot, Fin.sum_univ_three]
    push_cast
    ring
  rw [ck55Vec, ck55Vec, inner_smul_left, inner_smul_right, hraw]
  simp only [RCLike.conj_ofReal, mul_eq_zero, Int.cast_eq_zero,
    ck55Vec_scale_ne_zero 𝕜 i, ck55Vec_scale_ne_zero 𝕜 j, false_or]

private lemma triad_valid_of_mem {a b c : ℕ} (hmem : (a, b, c) ∈ ck55Triads) :
    ∃ (ha : a < 55) (hb : b < 55) (hc : c < 55), a < b ∧ b < c ∧
      ck55Dot ⟨a, ha⟩ ⟨b, hb⟩ = 0 ∧ ck55Dot ⟨a, ha⟩ ⟨c, hc⟩ = 0 ∧
      ck55Dot ⟨b, hb⟩ ⟨c, hc⟩ = 0 := by
  have h := List.all_eq_true.mp ck55_triads_valid (a, b, c) hmem
  simp only [Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨⟨hab, hbc⟩, hc55⟩, hdots⟩ := h
  have ha55 : a < 55 := Nat.lt_trans (Nat.lt_trans hab hbc) hc55
  have hb55 : b < 55 := Nat.lt_trans hbc hc55
  have haq := List.getElem?_eq_getElem (l := ck55NatList) (by rw [ck55NatList_length]; exact ha55)
  have hbq := List.getElem?_eq_getElem (l := ck55NatList) (by rw [ck55NatList_length]; exact hb55)
  have hcq := List.getElem?_eq_getElem (l := ck55NatList) (by rw [ck55NatList_length]; exact hc55)
  simp only [haq, hbq, hcq, Bool.and_eq_true] at hdots
  exact ⟨ha55, hb55, hc55, hab, hbc,
    (ck55Dot_eq_zero_iff_dotNat0 ⟨a, ha55⟩ ⟨b, hb55⟩).mpr hdots.1.1,
    (ck55Dot_eq_zero_iff_dotNat0 ⟨a, ha55⟩ ⟨c, hc55⟩).mpr hdots.1.2,
    (ck55Dot_eq_zero_iff_dotNat0 ⟨b, hb55⟩ ⟨c, hc55⟩).mpr hdots.2⟩

private lemma pairInTriads_of_pairsClosedFast :
    ∀ (k : ℕ) {l : List (ℕ × ℕ × ℕ)}, pairsClosedFast k l = true →
      ∀ {a b : ℕ} (hab : a < b) (hb : b < l.length),
        dotNat0 (l[a]'(Nat.lt_trans hab hb)) (l[b]'hb) = true →
        pairInTriads (k + a) (k + b) = true
  | _, [], _, _, _, _, hb, _ => by simp at hb
  | _, _ :: _, _, _, 0, hab, _, _ => by omega
  | k, u :: us, h, 0, b + 1, _, hb, hdot => by
    simp only [pairsClosedFast, Bool.and_eq_true] at h
    have hb' : b < us.length := Nat.lt_of_succ_lt_succ hb
    have hidx : (us[b], k + 1 + b) ∈ us.zipIdx (k + 1) := by
      have hlen : b < (us.zipIdx (k + 1)).length := by simpa using hb'
      rw [← List.getElem_zipIdx (j := k + 1) hlen]
      exact List.getElem_mem hlen
    have hmem := List.all_eq_true.mp h.1 (us[b], k + 1 + b) hidx
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at hmem
    rcases hmem with hne | hpair
    · exact absurd hdot (by simp [hne])
    · simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hpair
  | k, _ :: _, h, a + 1, b + 1, hab, hb, hdot => by
    simp only [pairsClosedFast, Bool.and_eq_true] at h
    have hrec := pairInTriads_of_pairsClosedFast (k + 1) h.2
      (Nat.lt_of_succ_lt_succ hab) (Nat.lt_of_succ_lt_succ hb) hdot
    simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hrec

private lemma fin55_ne {a b : ℕ} (ha : a < 55) (hb : b < 55) (h : a ≠ b) :
    (⟨a, ha⟩ : Fin 55) ≠ ⟨b, hb⟩ :=
  Fin.ne_of_val_ne h

private lemma ck55_has_triad (i : Fin 55) :
    ∃ j k : Fin 55, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      ck55Dot i j = 0 ∧ ck55Dot i k = 0 ∧ ck55Dot j k = 0 := by
  have hmem := List.all_eq_true.mp ck55_has_triad_ok i.1 (List.mem_range.mpr i.isLt)
  obtain ⟨⟨a, b, c⟩, ht, hit⟩ := List.any_eq_true.mp hmem
  obtain ⟨ha, hb, hc, hab, hbc, hdab, hdac, hdbc⟩ := triad_valid_of_mem ht
  simp only [Bool.or_eq_true, beq_iff_eq] at hit
  rcases hit with (hi | hi) | hi
  · rw [(Fin.ext hi : i = ⟨a, ha⟩)]
    exact ⟨⟨b, hb⟩, ⟨c, hc⟩, fin55_ne ha hb (by omega), fin55_ne ha hc (by omega),
      fin55_ne hb hc (by omega), hdab, hdac, hdbc⟩
  · rw [(Fin.ext hi : i = ⟨b, hb⟩)]
    exact ⟨⟨a, ha⟩, ⟨c, hc⟩, fin55_ne hb ha (by omega), fin55_ne hb hc (by omega),
      fin55_ne ha hc (by omega), by rw [ck55Dot_comm]; exact hdab, hdbc, hdac⟩
  · rw [(Fin.ext hi : i = ⟨c, hc⟩)]
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, fin55_ne hc ha (by omega), fin55_ne hc hb (by omega),
      fin55_ne ha hb (by omega), by rw [ck55Dot_comm]; exact hdac,
      by rw [ck55Dot_comm]; exact hdbc, hdab⟩

private lemma ck55_pair_extends_lt {i j : Fin 55} (hlt : i < j) (hdot : ck55Dot i j = 0) :
    ∃ k : Fin 55, k ≠ i ∧ k ≠ j ∧ ck55Dot i k = 0 ∧ ck55Dot j k = 0 := by
  have hpair := pairInTriads_of_pairsClosedFast 0 ck55_closed_ok hlt
    (by rw [ck55NatList_length]; exact j.isLt) ((ck55Dot_eq_zero_iff_dotNat0 i j).mp hdot)
  simp only [Nat.zero_add, pairInTriads, List.any_eq_true] at hpair
  obtain ⟨⟨a, b, c⟩, ht, hcond⟩ := hpair
  obtain ⟨ha, hb, hc, hab, hbc, hdab, hdac, hdbc⟩ := triad_valid_of_mem ht
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcond
  rcases hcond with (⟨hia, hjb⟩ | ⟨hia, hjc⟩) | ⟨hib, hjc⟩
  · rw [(Fin.ext hia : i = ⟨a, ha⟩), (Fin.ext hjb : j = ⟨b, hb⟩)]
    exact ⟨⟨c, hc⟩, fin55_ne hc ha (by omega), fin55_ne hc hb (by omega), hdac, hdbc⟩
  · rw [(Fin.ext hia : i = ⟨a, ha⟩), (Fin.ext hjc : j = ⟨c, hc⟩)]
    exact ⟨⟨b, hb⟩, fin55_ne hb ha (by omega), fin55_ne hb hc (by omega), hdab,
      by rw [ck55Dot_comm]; exact hdbc⟩
  · rw [(Fin.ext hib : i = ⟨b, hb⟩), (Fin.ext hjc : j = ⟨c, hc⟩)]
    exact ⟨⟨a, ha⟩, fin55_ne ha hb (by omega), fin55_ne ha hc (by omega),
      by rw [ck55Dot_comm]; exact hdab, by rw [ck55Dot_comm]; exact hdac⟩

private lemma ck55_pair_extends {i j : Fin 55} (hij : i ≠ j) (hdot : ck55Dot i j = 0) :
    ∃ k : Fin 55, k ≠ i ∧ k ≠ j ∧ ck55Dot i k = 0 ∧ ck55Dot j k = 0 := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact ck55_pair_extends_lt hlt hdot
  · obtain ⟨k, hkj, hki, hjk, hik⟩ := ck55_pair_extends_lt hgt (by rw [ck55Dot_comm]; exact hdot)
    exact ⟨k, hki, hkj, hik, hjk⟩

/-- `ck55Vectors 𝕜` is an extended `3`-dimensional Kochen–Specker vector system over `𝕜`. -/
theorem isExtendedKSVectorSystem_ck55Vectors (𝕜 : Type*) [RCLike 𝕜] :
    IsExtendedKSVectorSystem 𝕜 (ck55Vectors 𝕜) := by
  rw [isExtendedKSVectorSystem_iff, isKSVectorSystem_iff]
  refine ⟨⟨isVectorSystem_ck55Vectors 𝕜, not_is010ColorableVectorSystem_ck55Vectors 𝕜⟩, ?_, ?_⟩
  · intro u hu
    obtain ⟨i, rfl⟩ := (mem_ck55Vectors_iff 𝕜).mp hu
    obtain ⟨j, k, hij, hik, hjk, hdij, hdik, hdjk⟩ := ck55_has_triad i
    exact ⟨ck55Vec 𝕜 j, (mem_ck55Vectors_iff 𝕜).mpr ⟨j, rfl⟩,
      ck55Vec 𝕜 k, (mem_ck55Vectors_iff 𝕜).mpr ⟨k, rfl⟩,
      (ck55Vec_injective 𝕜).ne hij, (ck55Vec_injective 𝕜).ne hik,
      (ck55Vec_injective 𝕜).ne hjk, (ck55Vec_inner_eq_zero_iff 𝕜 i j).mpr hdij,
      (ck55Vec_inner_eq_zero_iff 𝕜 i k).mpr hdik, (ck55Vec_inner_eq_zero_iff 𝕜 j k).mpr hdjk⟩
  · intro u hu v hv huv horth
    obtain ⟨i, rfl⟩ := (mem_ck55Vectors_iff 𝕜).mp hu
    obtain ⟨j, rfl⟩ := (mem_ck55Vectors_iff 𝕜).mp hv
    obtain ⟨k, hki, hkj, hik, hjk⟩ := ck55_pair_extends
      (fun hij ↦ huv (congrArg (ck55Vec 𝕜) hij)) ((ck55Vec_inner_eq_zero_iff 𝕜 i j).mp horth)
    exact ⟨ck55Vec 𝕜 k, (mem_ck55Vectors_iff 𝕜).mpr ⟨k, rfl⟩,
      (ck55Vec_injective 𝕜).ne hki.symm, (ck55Vec_injective 𝕜).ne hkj.symm,
      (ck55Vec_inner_eq_zero_iff 𝕜 i k).mpr hik, (ck55Vec_inner_eq_zero_iff 𝕜 j k).mpr hjk⟩

/-- There exists a `55`-vector extended `3`-dimensional Kochen–Specker vector system over `𝕜`. -/
theorem exists_isExtendedKSVectorSystem_card_55 (𝕜 : Type*) [RCLike 𝕜] :
    ∃ S : Finset (EuclideanSpace 𝕜 (Fin 3)), S.card = 55 ∧ IsExtendedKSVectorSystem 𝕜 S :=
  ⟨ck55Vectors 𝕜, ck55Vectors_card 𝕜, isExtendedKSVectorSystem_ck55Vectors 𝕜⟩

/-- Over any `RCLike` scalar field `𝕜`, there exists a finite extended `3`-dimensional
Kochen–Specker vector system. -/
theorem exists_isExtendedKSVectorSystem (𝕜 : Type*) [RCLike 𝕜] :
    ∃ S : Finset (EuclideanSpace 𝕜 (Fin 3)), IsExtendedKSVectorSystem 𝕜 S :=
  ⟨ck55Vectors 𝕜, isExtendedKSVectorSystem_ck55Vectors 𝕜⟩

end ExtendedKSSystem

/-! ### 2. Orderly Generation Prefix Inheritance & Blocking Clauses (Section 5 & Section 9) -/

section OrderlyPrefixBlocking

/-- Every `k × k` upper-left intermediate matrix (`k ≤ n`) of an orderly canonical graph on
`Fin n` is itself orderly canonical (`arxiv-new.tex:456-468`, Property (2)). -/
theorem isCanonicalOrderly_comap_castLE {k n : ℕ} (hk : k ≤ n) {G : SimpleGraph (Fin n)}
    (hG : G.IsCanonicalOrderly) :
    (G.comap (Fin.castLE hk)).IsCanonicalOrderly := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := Nat.le_zero.mp hk
    have hsub : (G.comap (Fin.castLE hk)) = G := by
      ext u v
      rfl
    rwa [hsub]
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hk with rfl | hlt
    · have hsub : (G.comap (Fin.castLE hk)) = G := by
        ext u v
        rfl
      rwa [hsub]
    · have hk' : k ≤ m := Nat.lt_succ_iff.mp hlt
      have hfactor : G.comap (Fin.castLE hk) = G.prefixSubgraph'.comap (Fin.castLE hk') := by
        ext u v
        rw [SimpleGraph.comap_adj, SimpleGraph.comap_adj, SimpleGraph.prefixSubgraph_adj']
        rfl
      rw [hfactor]
      exact ih hk' hG.prefixSubgraph'

/-- Contrapositive prefix pruning: if an upper-left `k × k` submatrix is noncanonical, then no
`n`-vertex descendant (`k ≤ n`) can be orderly canonical (`arxiv-new.tex:466-468`). -/
theorem not_isCanonicalOrderly_of_not_comap_castLE {k n : ℕ} (hk : k ≤ n)
    {G : SimpleGraph (Fin n)} (h : ¬ (G.comap (Fin.castLE hk)).IsCanonicalOrderly) :
    ¬ G.IsCanonicalOrderly :=
  fun hG ↦ h (isCanonicalOrderly_comap_castLE hk hG)

/-- SAT+CAS blocking clause for a noncanonical `k × k` intermediate adjacency matrix `A`
embedded as the upper-left `k × k` prefix (`hk : k ≤ n`): negates the conjunction of all
upper-triangular edge assignments determining `A`. -/
noncomputable def nonCanonicalPrefixClause {k n : ℕ} (hk : k ≤ n)
    (A : SimpleGraph (Fin k)) : Finset (Literal (totalKSVars n)) := by
  classical
  exact ((upperTriangularPairs k).attach.map
    fun p : { x : Fin k × Fin k // x ∈ upperTriangularPairs k } ↦
      have hp : p.1.1 ≠ p.1.2 := (mem_upperTriangularPairs_iff.mp p.2).ne
      have hp' : Fin.castLE hk p.1.1 ≠ Fin.castLE hk p.1.2 :=
        fun h ↦ hp (Fin.ext (by simpa using congrArg (Fin.val : Fin n → ℕ) h))
      edgeLit hp' (!decide (A.Adj p.1.1 p.1.2))).toFinset

/-- Definitional expansion of `nonCanonicalPrefixClause`. -/
theorem nonCanonicalPrefixClause_def {k n : ℕ} (hk : k ≤ n) (A : SimpleGraph (Fin k)) :
    nonCanonicalPrefixClause hk A = by
      classical
      exact ((upperTriangularPairs k).attach.map
        fun p : { x : Fin k × Fin k // x ∈ upperTriangularPairs k } ↦
          have hp : p.1.1 ≠ p.1.2 := (mem_upperTriangularPairs_iff.mp p.2).ne
          have hp' : Fin.castLE hk p.1.1 ≠ Fin.castLE hk p.1.2 :=
            fun h ↦ hp (Fin.ext (by simpa using congrArg (Fin.val : Fin n → ℕ) h))
          edgeLit hp' (!decide (A.Adj p.1.1 p.1.2))).toFinset := by
  rfl

/-- An assignment `τ` falsifies `nonCanonicalPrefixClause hk A` if and only if the upper-left
`k × k` submatrix of `graphOfAssignment τ` equals `A`. -/
theorem evalClause_nonCanonicalPrefixClause_eq_false_iff {k n : ℕ} (hk : k ≤ n)
    (A : SimpleGraph (Fin k)) (τ : Fin (totalKSVars n) → Bool) :
    evalClause (nonCanonicalPrefixClause hk A) τ = false ↔
      (graphOfAssignment τ).comap (Fin.castLE hk) = A := by
  classical
  rw [nonCanonicalPrefixClause, evalClause_eq_false_iff]
  simp only [List.mem_toFinset, List.mem_map, List.mem_attach, true_and, Subtype.exists]
  constructor
  · intro h
    have hpair : ∀ {a b : Fin k} (_hp : (a, b) ∈ upperTriangularPairs k)
        (hne : Fin.castLE hk a ≠ Fin.castLE hk b),
        τ (edgeVar hne) = decide (A.Adj a b) := by
      intro a b hp hne
      have hlit := h _ ⟨(a, b), hp, rfl⟩
      rw [edgeLit_eval] at hlit
      cases hτ : τ (edgeVar hne) <;> cases hA : decide (A.Adj a b) <;> simp_all
    ext i j
    rcases lt_trichotomy i j with hij | rfl | hij
    · have hp : (i, j) ∈ upperTriangularPairs k := mem_upperTriangularPairs_iff.mpr hij
      have hne' : Fin.castLE hk i ≠ Fin.castLE hk j :=
        fun heq ↦ hij.ne (Fin.ext (by simpa using congrArg (Fin.val : Fin n → ℕ) heq))
      rw [SimpleGraph.comap_adj, graphOfAssignment_adj τ hne', hpair hp hne', decide_eq_true_eq]
    · simp
    · have hp : (j, i) ∈ upperTriangularPairs k := mem_upperTriangularPairs_iff.mpr hij
      have hne' : Fin.castLE hk j ≠ Fin.castLE hk i :=
        fun heq ↦ hij.ne (Fin.ext (by simpa using congrArg (Fin.val : Fin n → ℕ) heq))
      rw [SimpleGraph.comap_adj, SimpleGraph.adj_comm, graphOfAssignment_adj τ hne',
        hpair hp hne', decide_eq_true_eq, A.adj_comm]
  · rintro heq l ⟨⟨i, j⟩, hij, rfl⟩
    have hne' : Fin.castLE hk i ≠ Fin.castLE hk j :=
      fun heq' ↦ (mem_upperTriangularPairs_iff.mp hij).ne
        (Fin.ext (by simpa using congrArg (Fin.val : Fin n → ℕ) heq'))
    have hadj : (graphOfAssignment τ).Adj (Fin.castLE hk i) (Fin.castLE hk j) ↔ A.Adj i j := by
      have := congrArg (fun H : SimpleGraph (Fin k) ↦ H.Adj i j) heq
      exact iff_of_eq (by simpa only [SimpleGraph.comap_adj] using this)
    have hτ : τ (edgeVar hne') = decide (A.Adj i j) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, ← graphOfAssignment_adj τ hne', hadj]
    rw [edgeLit_eval, hτ]
    cases decide (A.Adj i j) <;> decide

/-- Witness soundness for orderly-generation blocking clauses (`arxiv-new.tex:470-476, 667-671`):
if a permutation `σ` witnesses `ColLexLT (A.comap σ) A`, then every assignment whose graph is
orderly canonical satisfies `nonCanonicalPrefixClause hk A`. -/
theorem evalClause_nonCanonicalPrefixClause_of_colLexLT {k n : ℕ} (hk : k ≤ n)
    {A : SimpleGraph (Fin k)} (σ : Equiv.Perm (Fin k)) (hσ : ColLexLT (A.comap σ) A)
    {τ : Fin (totalKSVars n) → Bool} (hcan : (graphOfAssignment τ).IsCanonicalOrderly) :
    evalClause (nonCanonicalPrefixClause hk A) τ = true := by
  by_contra hnot
  have hfalse : evalClause (nonCanonicalPrefixClause hk A) τ = false :=
    Bool.eq_false_iff.mpr hnot
  have heq : (graphOfAssignment τ).comap (Fin.castLE hk) = A :=
    (evalClause_nonCanonicalPrefixClause_eq_false_iff hk A τ).mp hfalse
  have hA_can : A.IsCanonicalOrderly := heq ▸ isCanonicalOrderly_comap_castLE hk hcan
  have hnot_can : ¬ A.IsCanonicalOrderly :=
    not_isCanonicalOrderly_iff_exists_perm.mpr ⟨σ, hσ⟩
  exact hnot_can hA_can

/-- Canonical completeness combining orderly generation (`IsCanonicalOrderly`) with Codish static
symmetry breaking (`arxiv-new.tex:476-478`, citing Codish et al. Def. 8): every KS candidate
graph `G : SimpleGraph (Fin n)` (`3 ≤ n`) has a unique orderly-canonical isomorphic copy `H`, and
`H` extends to a satisfying assignment of `ksSATFormulaRelaxed n bound`. -/
theorem existsUnique_canonical_ksSATFormulaRelaxed {n bound : ℕ} (hn : 3 ≤ n)
    {G : SimpleGraph (Fin n)} (hbase : IsKSCandidateBase G) :
    ∃! H : SimpleGraph (Fin n),
      Nonempty (G ≃g H) ∧ H.IsCanonicalOrderly ∧
        ∃ aux : LexAuxPair n → Bool,
          SatisfiesCNF (ksSATFormulaRelaxed n bound) (assignmentOfGraph H aux) := by
  obtain ⟨H, ⟨e, hH_can⟩, huniq⟩ := existsUnique_iso_isCanonicalOrderly G
  have hH_base : IsKSCandidateBase H := (Iso.isKSCandidateBase_iff e.some).mp hbase
  have hH_sat : ∃ aux : LexAuxPair n → Bool,
      SatisfiesCNF (ksSATFormulaRelaxed n bound) (assignmentOfGraph H aux) :=
    ksSATFormulaRelaxed_complete hn hH_base hH_can.isCodishSymBroken
  exact ⟨H, ⟨e, hH_can, hH_sat⟩, fun H' ⟨e', hH'_can, _⟩ ↦ huniq H' ⟨e', hH'_can⟩⟩

end OrderlyPrefixBlocking

/-! ### 3. Unembeddable Subgraph Blocking Clauses (Section 6 & Section 9) -/

section SubgraphBlocking

/-- SAT+CAS blocking clause forbidding any graph on `Fin n` that contains `H : SimpleGraph (Fin k)`
as a subgraph via the vertex injection `φ : Fin k ↪ Fin n`: the disjunction of negated edge
literals `¬ e_{φ(i), φ(j)}` over all upper-triangular edges `(i, j)` of `H`. -/
noncomputable def subgraphBlockingClause {k n : ℕ} (H : SimpleGraph (Fin k))
    (φ : Fin k ↪ Fin n) : Finset (Literal (totalKSVars n)) := by
  classical
  exact (((upperTriangularPairs k).filter fun q ↦ decide (H.Adj q.1 q.2)).attach.map
    fun p : { x : Fin k × Fin k //
        x ∈ (upperTriangularPairs k).filter fun q ↦ decide (H.Adj q.1 q.2) } ↦
      have hp : p.1 ∈ upperTriangularPairs k := (List.mem_filter.mp p.2).1
      have hne : φ p.1.1 ≠ φ p.1.2 := φ.injective.ne (mem_upperTriangularPairs_iff.mp hp).ne
      edgeLit hne false).toFinset

/-- Definitional expansion of `subgraphBlockingClause`. -/
theorem subgraphBlockingClause_def {k n : ℕ} (H : SimpleGraph (Fin k)) (φ : Fin k ↪ Fin n) :
    subgraphBlockingClause H φ = by
      classical
      exact (((upperTriangularPairs k).filter fun q ↦ decide (H.Adj q.1 q.2)).attach.map
        fun p : { x : Fin k × Fin k //
            x ∈ (upperTriangularPairs k).filter fun q ↦ decide (H.Adj q.1 q.2) } ↦
          have hp : p.1 ∈ upperTriangularPairs k := (List.mem_filter.mp p.2).1
          have hne : φ p.1.1 ≠ φ p.1.2 := φ.injective.ne (mem_upperTriangularPairs_iff.mp hp).ne
          edgeLit hne false).toFinset := by
  rfl

/-- An assignment `τ` falsifies `subgraphBlockingClause H φ` if and only if `φ` carries every edge
of `H` to an edge of `graphOfAssignment τ`. -/
theorem evalClause_subgraphBlockingClause_eq_false_iff {k n : ℕ}
    (H : SimpleGraph (Fin k)) (φ : Fin k ↪ Fin n) (τ : Fin (totalKSVars n) → Bool) :
    evalClause (subgraphBlockingClause H φ) τ = false ↔
      ∀ i j : Fin k, H.Adj i j → (graphOfAssignment τ).Adj (φ i) (φ j) := by
  classical
  rw [subgraphBlockingClause, evalClause_eq_false_iff]
  simp only [List.mem_toFinset, List.mem_map, List.mem_attach, true_and, Subtype.exists,
    List.mem_filter, decide_eq_true_eq]
  constructor
  · intro h i j hij
    rcases lt_trichotomy i j with hlt | rfl | hlt
    · have hp : (i, j) ∈ upperTriangularPairs k := mem_upperTriangularPairs_iff.mpr hlt
      have hne : φ i ≠ φ j := φ.injective.ne hlt.ne
      have hlit := h _ ⟨(i, j), ⟨hp, hij⟩, rfl⟩
      rw [edgeLit_eval, beq_false, Bool.not_eq_false'] at hlit
      exact (graphOfAssignment_adj τ hne).mpr hlit
    · exact absurd hij (H.loopless.irrefl i)
    · have hp : (j, i) ∈ upperTriangularPairs k := mem_upperTriangularPairs_iff.mpr hlt
      have hne : φ j ≠ φ i := φ.injective.ne hlt.ne
      have hlit := h _ ⟨(j, i), ⟨hp, hij.symm⟩, rfl⟩
      rw [edgeLit_eval, beq_false, Bool.not_eq_false'] at hlit
      exact ((graphOfAssignment_adj τ hne).mpr hlit).symm
  · rintro hhom l ⟨⟨i, j⟩, ⟨hp, hij⟩, rfl⟩
    have hne : φ i ≠ φ j := φ.injective.ne (mem_upperTriangularPairs_iff.mp hp).ne
    have hadj : (graphOfAssignment τ).Adj (φ i) (φ j) := hhom i j hij
    rw [edgeLit_eval, beq_false, Bool.not_eq_false']
    exact (graphOfAssignment_adj τ hne).mp hadj

/-- Every assignment falsifying `subgraphBlockingClause H φ` yields an injective graph homomorphism
`H →g graphOfAssignment τ`. -/
noncomputable def subgraphHomOfEvalClauseFalse {k n : ℕ} {H : SimpleGraph (Fin k)}
    {φ : Fin k ↪ Fin n} {τ : Fin (totalKSVars n) → Bool}
    (hfalse : evalClause (subgraphBlockingClause H φ) τ = false) :
    H →g graphOfAssignment τ where
  toFun := φ
  map_rel' := (evalClause_subgraphBlockingClause_eq_false_iff H φ τ).mp hfalse _ _

/-- Any graph whose assignment falsifies `subgraphBlockingClause H φ` for an unembeddable `H` is
itself unembeddable over `𝕜`. -/
theorem not_isEmbeddableGraph_of_evalClause_subgraphBlockingClause_false (𝕜 : Type*) [RCLike 𝕜]
    {k n : ℕ} {H : SimpleGraph (Fin k)} (hH : ¬ IsEmbeddableGraph 𝕜 H)
    (φ : Fin k ↪ Fin n) {τ : Fin (totalKSVars n) → Bool}
    (hfalse : evalClause (subgraphBlockingClause H φ) τ = false) :
    ¬ IsEmbeddableGraph 𝕜 (graphOfAssignment τ) :=
  not_isEmbeddableGraph_of_injective_hom (subgraphHomOfEvalClauseFalse hfalse) φ.injective hH

/-- Soundness of unembeddable subgraph blocking clauses (`arxiv-new.tex:554-558, 672-674`): if
`H` is unembeddable and `graphOfAssignment τ` is embeddable over `𝕜`, then `τ` satisfies
`subgraphBlockingClause H φ`. -/
theorem evalClause_subgraphBlockingClause_of_isEmbeddableGraph (𝕜 : Type*) [RCLike 𝕜]
    {k n : ℕ} {H : SimpleGraph (Fin k)} (hH : ¬ IsEmbeddableGraph 𝕜 H)
    (φ : Fin k ↪ Fin n) {τ : Fin (totalKSVars n) → Bool}
    (hemb : IsEmbeddableGraph 𝕜 (graphOfAssignment τ)) :
    evalClause (subgraphBlockingClause H φ) τ = true := by
  by_contra hnot
  exact not_isEmbeddableGraph_of_evalClause_subgraphBlockingClause_false 𝕜 hH φ
    (Bool.eq_false_iff.mpr hnot) hemb

/-- Soundness of `subgraphBlockingClause` specialized to `cycleGraph 4`. -/
theorem evalClause_subgraphBlockingClause_cycleGraph_four (𝕜 : Type*) [RCLike 𝕜]
    {n : ℕ} (φ : Fin 4 ↪ Fin n) {τ : Fin (totalKSVars n) → Bool}
    (hemb : IsEmbeddableGraph 𝕜 (graphOfAssignment τ)) :
    evalClause (subgraphBlockingClause (cycleGraph 4) φ) τ = true :=
  evalClause_subgraphBlockingClause_of_isEmbeddableGraph 𝕜
    (not_embeddable_cycleGraph_four 𝕜) φ hemb

/-- Soundness of `subgraphBlockingClause` specialized to `graph10_1` (Figure 3a). -/
theorem evalClause_subgraphBlockingClause_graph10_1 (𝕜 : Type*) [RCLike 𝕜]
    {n : ℕ} (φ : Fin 10 ↪ Fin n) {τ : Fin (totalKSVars n) → Bool}
    (hemb : IsEmbeddableGraph 𝕜 (graphOfAssignment τ)) :
    evalClause (subgraphBlockingClause graph10_1 φ) τ = true :=
  evalClause_subgraphBlockingClause_of_isEmbeddableGraph 𝕜
    (not_isEmbeddableGraph_graph10_1 𝕜) φ hemb

/-- Soundness of `subgraphBlockingClause` specialized to `graph10_2` (Figure 3b). -/
theorem evalClause_subgraphBlockingClause_graph10_2 (𝕜 : Type*) [RCLike 𝕜]
    {n : ℕ} (φ : Fin 10 ↪ Fin n) {τ : Fin (totalKSVars n) → Bool}
    (hemb : IsEmbeddableGraph 𝕜 (graphOfAssignment τ)) :
    evalClause (subgraphBlockingClause graph10_2 φ) τ = true :=
  evalClause_subgraphBlockingClause_of_isEmbeddableGraph 𝕜
    (not_isEmbeddableGraph_graph10_2 𝕜) φ hemb

end SubgraphBlocking

/-! ### 4. Cube-and-Conquer & Iterative Splitting (Section 2.3 & Section 7) -/

section CubeAndConquer

/-- The non-colorability-free SAT subformula used by AlphaMapleSAT for cubing in Section 7
(`arxiv-new.tex:568`): retains triangle definitions, squarefreeness, minimum degree `3`, triangle
containment, and Codish static symmetry breaking while omitting non-`010`-colorability clauses.
-/
noncomputable def ksSATFormulaNoNonColor (n : ℕ) : List (Finset (Literal (totalKSVars n))) :=
  triangleDefClauses n ++ squarefreeClauses n ++ minDegThreeClauses n ++
    triangleContainmentClauses n ++ codishStaticClauses n

/-- Definitional expansion of `ksSATFormulaNoNonColor`. -/
theorem ksSATFormulaNoNonColor_def (n : ℕ) :
    ksSATFormulaNoNonColor n =
      triangleDefClauses n ++ squarefreeClauses n ++ minDegThreeClauses n ++
        triangleContainmentClauses n ++ codishStaticClauses n := by
  rfl

/-- Exact clause count of `ksSATFormulaNoNonColor n` for `3 ≤ n`. -/
theorem ksSATFormulaNoNonColor_length {n : ℕ} (hn : 3 ≤ n) :
    (ksSATFormulaNoNonColor n).length =
      4 * n.choose 3 + 3 * n.choose 4 + n * (n - 1).choose 2 + n +
        n.choose 2 * (3 * (n - 2) - 2) := by
  simp only [ksSATFormulaNoNonColor_def, List.length_append, triangleDefClauses_length,
    squarefreeClauses_length, minDegThreeClauses_length hn, triangleContainmentClauses_length,
    codishStaticClauses_length hn]

/-- Every satisfying assignment of `ksSATFormulaRelaxed n bound` also satisfies
`ksSATFormulaNoNonColor n`. -/
theorem satisfiesCNF_ksSATFormulaNoNonColor_of_ksSATFormulaRelaxed {n bound : ℕ}
    {τ : Fin (totalKSVars n) → Bool} (h : SatisfiesCNF (ksSATFormulaRelaxed n bound) τ) :
    SatisfiesCNF (ksSATFormulaNoNonColor n) τ := by
  simp only [ksSATFormulaRelaxed_def, ksSATFormulaNoNonColor_def, satisfiesCNF_append] at h ⊢
  exact ⟨⟨⟨⟨h.1.1.1.1.1, h.1.1.1.1.2⟩, h.1.1.1.2⟩, h.1.1.2⟩, h.2⟩

/-- Every satisfying assignment of `ksSATFormula n` also satisfies `ksSATFormulaNoNonColor n`. -/
theorem satisfiesCNF_ksSATFormulaNoNonColor_of_ksSATFormula {n : ℕ}
    {τ : Fin (totalKSVars n) → Bool} (h : SatisfiesCNF (ksSATFormula n) τ) :
    SatisfiesCNF (ksSATFormulaNoNonColor n) τ :=
  satisfiesCNF_ksSATFormulaNoNonColor_of_ksSATFormulaRelaxed
    (satisfiesCNF_ksSATFormulaRelaxed_of_ksSATFormula (bound := 0) h)

/-- Encode a cube (finite conjunction of literals) as a list of unit CNF clauses. -/
noncomputable def cubeUnitClauses {N : ℕ} (cube : Finset (Literal N)) :
    List (Finset (Literal N)) :=
  cube.toList.map fun l ↦ {l}

/-- Definitional expansion of `cubeUnitClauses`. -/
theorem cubeUnitClauses_def {N : ℕ} (cube : Finset (Literal N)) :
    cubeUnitClauses cube = cube.toList.map fun l ↦ {l} := by
  rfl

/-- An assignment `τ : Fin N → Bool` satisfies a cube `cube : Finset (Literal N)` if every
literal in `cube` evaluates to `true` under `τ`. -/
def SatisfiesCube {N : ℕ} (cube : Finset (Literal N)) (τ : Fin N → Bool) : Prop :=
  ∀ l ∈ cube, l.eval τ = true

/-- Definitional expansion of `SatisfiesCube`. -/
theorem satisfiesCube_def {N : ℕ} (cube : Finset (Literal N)) (τ : Fin N → Bool) :
    SatisfiesCube cube τ = ∀ l ∈ cube, l.eval τ = true := by
  rfl

/-- Logical characterization of `SatisfiesCube`. -/
theorem satisfiesCube_iff {N : ℕ} {cube : Finset (Literal N)} {τ : Fin N → Bool} :
    SatisfiesCube cube τ ↔ ∀ l ∈ cube, l.eval τ = true := Iff.rfl

/-- Every assignment satisfies the empty cube `∅`. -/
@[simp]
theorem satisfiesCube_empty {N : ℕ} (τ : Fin N → Bool) :
    SatisfiesCube (∅ : Finset (Literal N)) τ := fun _ h ↦ absurd h (Finset.notMem_empty _)

/-- Inserting a literal into a cube conjoins its truth value to `SatisfiesCube`. -/
@[simp]
theorem satisfiesCube_insert {N : ℕ} (l : Literal N) (cube : Finset (Literal N))
    (τ : Fin N → Bool) :
    SatisfiesCube (insert l cube) τ ↔ l.eval τ = true ∧ SatisfiesCube cube τ := by
  simp only [satisfiesCube_iff, Finset.mem_insert]
  exact ⟨fun h ↦ ⟨h l (Or.inl rfl), fun m hm ↦ h m (Or.inr hm)⟩,
    fun ⟨hl, hc⟩ m hm ↦ hm.elim (fun h ↦ h ▸ hl) (hc m)⟩

/-- Satisfaction of `cubeUnitClauses cube` is equivalent to `SatisfiesCube cube τ`. -/
theorem satisfiesCNF_cubeUnitClauses_iff {N : ℕ} (cube : Finset (Literal N))
    (τ : Fin N → Bool) :
    SatisfiesCNF (cubeUnitClauses cube) τ ↔ SatisfiesCube cube τ := by
  rw [cubeUnitClauses_def, satisfiesCNF_map, satisfiesCube_iff]
  simp only [Finset.mem_toList, evalClause_eq_true_iff, Finset.mem_singleton, exists_eq_left]

/-- Conjoining a cube `cube` to a CNF formula `F` via `F ++ cubeUnitClauses cube`. -/
theorem satisfiesCNF_append_cubeUnitClauses_iff {N : ℕ} (F : List (Finset (Literal N)))
    (cube : Finset (Literal N)) (τ : Fin N → Bool) :
    SatisfiesCNF (F ++ cubeUnitClauses cube) τ ↔ SatisfiesCNF F τ ∧ SatisfiesCube cube τ := by
  rw [satisfiesCNF_append, satisfiesCNF_cubeUnitClauses_iff]

/-- A list of cubes `cubes` **covers** a CNF formula `F` if every satisfying assignment of `F`
satisfies at least one cube in `cubes` (`arxiv-new.tex:336-338, 568-569`). -/
def IsCubeCover {N : ℕ} (F : List (Finset (Literal N)))
    (cubes : List (Finset (Literal N))) : Prop :=
  ∀ τ : Fin N → Bool, SatisfiesCNF F τ → ∃ cube ∈ cubes, SatisfiesCube cube τ

/-- Definitional expansion of `IsCubeCover`. -/
theorem isCubeCover_def {N : ℕ} (F : List (Finset (Literal N)))
    (cubes : List (Finset (Literal N))) :
    IsCubeCover F cubes =
      ∀ τ : Fin N → Bool, SatisfiesCNF F τ → ∃ cube ∈ cubes, SatisfiesCube cube τ := by
  rfl

/-- Logical characterization of `IsCubeCover`. -/
theorem isCubeCover_iff {N : ℕ} {F : List (Finset (Literal N))}
    {cubes : List (Finset (Literal N))} :
    IsCubeCover F cubes ↔
      ∀ τ : Fin N → Bool, SatisfiesCNF F τ → ∃ cube ∈ cubes, SatisfiesCube cube τ :=
  Iff.rfl

/-- The trivial cover `[∅]` covers every CNF formula `F`. -/
theorem isCubeCover_singleton_empty {N : ℕ} (F : List (Finset (Literal N))) :
    IsCubeCover F [∅] := fun τ _ ↦ ⟨∅, List.mem_singleton_self _, satisfiesCube_empty τ⟩

/-- Monotonicity of `IsCubeCover` in the formula: any cube cover of a weaker CNF formula `F₁`
(every model of `F₂` satisfies `F₁`) also covers `F₂`. -/
theorem isCubeCover_of_imp {N : ℕ} {F₁ F₂ : List (Finset (Literal N))}
    {cubes : List (Finset (Literal N))}
    (himp : ∀ τ : Fin N → Bool, SatisfiesCNF F₂ τ → SatisfiesCNF F₁ τ)
    (hcov : IsCubeCover F₁ cubes) :
    IsCubeCover F₂ cubes := fun τ hτ ↦ hcov τ (himp τ hτ)

/-- Section 7 AlphaMapleSAT cubing soundness (`arxiv-new.tex:568`): any cube cover generated on
`ksSATFormulaNoNonColor n` (omitting non-colorability constraints) validly covers
`ksSATFormulaRelaxed n bound` and `ksSATFormula n`. -/
theorem isCubeCover_ksSATFormulaRelaxed_of_noNonColor {n bound : ℕ}
    {cubes : List (Finset (Literal (totalKSVars n)))}
    (hcov : IsCubeCover (ksSATFormulaNoNonColor n) cubes) :
    IsCubeCover (ksSATFormulaRelaxed n bound) cubes :=
  isCubeCover_of_imp (fun _ h ↦ satisfiesCNF_ksSATFormulaNoNonColor_of_ksSATFormulaRelaxed h) hcov

/-- One-step binary variable split of `cube` on Boolean variable `v`: produces the pair of cubes
`cube ∧ v` and `cube ∧ ¬v`. -/
def binarySplitCube {N : ℕ} (v : Fin N) (cube : Finset (Literal N)) :
    List (Finset (Literal N)) :=
  [insert (Literal.mk v true) cube, insert (Literal.mk v false) cube]

/-- Definitional expansion of `binarySplitCube`. -/
theorem binarySplitCube_def {N : ℕ} (v : Fin N) (cube : Finset (Literal N)) :
    binarySplitCube v cube =
      [insert (Literal.mk v true) cube, insert (Literal.mk v false) cube] := by
  rfl

/-- Every assignment satisfying `cube` satisfies one of the two branches of
`binarySplitCube v cube`. -/
theorem satisfiesCube_binarySplitCube {N : ℕ} (v : Fin N) (cube : Finset (Literal N))
    {τ : Fin N → Bool} (h : SatisfiesCube cube τ) :
    SatisfiesCube (insert (Literal.mk v true) cube) τ ∨
      SatisfiesCube (insert (Literal.mk v false) cube) τ := by
  cases hτ : τ v
  · right
    rw [satisfiesCube_insert, Literal.eval_mk_false]
    exact ⟨by simp [hτ], h⟩
  · left
    rw [satisfiesCube_insert, Literal.eval_mk_true]
    exact ⟨hτ, h⟩

/-- Iterative subcube refinement (`arxiv-new.tex:568-569`): if every cube in
`cubes` is covered by its replacement list `split cube` relative to `F`, then `cubes.flatMap split`
is again a valid cube cover of `F`. -/
theorem isCubeCover_flatMap_split {N : ℕ} {F : List (Finset (Literal N))}
    {cubes : List (Finset (Literal N))}
    (split : Finset (Literal N) → List (Finset (Literal N)))
    (hcov : IsCubeCover F cubes)
    (hsplit : ∀ cube ∈ cubes, IsCubeCover (F ++ cubeUnitClauses cube) (split cube)) :
    IsCubeCover F (cubes.flatMap split) := by
  intro τ hF
  obtain ⟨cube, hmem, hsat⟩ := hcov τ hF
  obtain ⟨sub, hsub_mem, hsub_sat⟩ :=
    hsplit cube hmem τ ((satisfiesCNF_append_cubeUnitClauses_iff F cube τ).mpr ⟨hF, hsat⟩)
  exact ⟨sub, List.mem_flatMap.mpr ⟨cube, hmem, hsub_mem⟩, hsub_sat⟩

/-- Splitting a single cube in a cover `cubes` along variable `v` (`binarySplitCube`) yields a
valid refined cube cover of `F`. -/
theorem isCubeCover_binarySplit {N : ℕ} {F : List (Finset (Literal N))}
    {cubes : List (Finset (Literal N))} [DecidableEq (Finset (Literal N))]
    (v : Fin N) (target : Finset (Literal N))
    (hcov : IsCubeCover F cubes) :
    IsCubeCover F
      (cubes.flatMap fun c ↦ if c = target then binarySplitCube v c else [c]) := by
  refine isCubeCover_flatMap_split _ hcov fun cube _ τ hτ ↦ ?_
  have hcube : SatisfiesCube cube τ :=
    ((satisfiesCNF_append_cubeUnitClauses_iff F cube τ).mp hτ).2
  by_cases heq : cube = target
  · subst heq
    rcases satisfiesCube_binarySplitCube v cube hcube with h1 | h2
    · exact ⟨insert (Literal.mk v true) cube, by simp [binarySplitCube], h1⟩
    · exact ⟨insert (Literal.mk v false) cube, by simp [binarySplitCube], h2⟩
  · exact ⟨cube, by simp [heq], hcube⟩

/-- Cube-and-Conquer exhaustive enumeration: if `IsCubeCover F cubes` and every subproblem
`F ++ cubeUnitClauses cube` (`cube ∈ cubes`) restricts all its models to `S`, then every model of
`F` belongs to `S`. -/
theorem exhaustive_enumeration_of_cubeCover {N : ℕ} {F : List (Finset (Literal N))}
    {cubes : List (Finset (Literal N))} {S : Set (Fin N → Bool)}
    (hcov : IsCubeCover F cubes)
    (hsub : ∀ cube ∈ cubes, ∀ τ : Fin N → Bool,
      SatisfiesCNF (F ++ cubeUnitClauses cube) τ → τ ∈ S) :
    ∀ τ : Fin N → Bool, SatisfiesCNF F τ → τ ∈ S := by
  intro τ hF
  obtain ⟨cube, hmem, hcube⟩ := hcov τ hF
  exact hsub cube hmem τ ((satisfiesCNF_append_cubeUnitClauses_iff F cube τ).mpr ⟨hF, hcube⟩)

/-- Cube-and-Conquer unsatisfiability: if `IsCubeCover F cubes` and each subformula
`F ++ cubeUnitClauses cube` is unsatisfiable, then `F` is unsatisfiable. -/
theorem isCNFUnsatisfiable_of_cubeCover {N : ℕ} {F : List (Finset (Literal N))}
    {cubes : List (Finset (Literal N))}
    (hcov : IsCubeCover F cubes)
    (hsub : ∀ cube ∈ cubes, IsCNFUnsatisfiable (F ++ cubeUnitClauses cube)) :
    IsCNFUnsatisfiable F := by
  intro ⟨τ, hτ⟩
  obtain ⟨cube, hmem, hcube⟩ := hcov τ hτ
  exact hsub cube hmem ⟨τ, (satisfiesCNF_append_cubeUnitClauses_iff F cube τ).mpr ⟨hτ, hcube⟩⟩

end CubeAndConquer

/-! ### 5. DRUP-T / Initial-DRAT-T Exhaustive Search & 24-Vector Lower Bound (Sections 8.2–9) -/

section VerificationPipeline

/-- Blocking clause for a discovered candidate graph `G : SimpleGraph (Fin n)`
(`arxiv-new.tex:682-683`): blocks the exact edge assignment of `G` so search continues to find all
remaining candidates. -/
noncomputable def candidateGraphClause {n : ℕ} (G : SimpleGraph (Fin n)) :
    Finset (Literal (totalKSVars n)) :=
  nonCanonicalPrefixClause (le_refl n) G

/-- Definitional expansion of `candidateGraphClause`. -/
theorem candidateGraphClause_def {n : ℕ} (G : SimpleGraph (Fin n)) :
    candidateGraphClause G = nonCanonicalPrefixClause (le_refl n) G := by
  rfl

/-- An assignment `τ` falsifies `candidateGraphClause G` iff `graphOfAssignment τ = G`. -/
theorem evalClause_candidateGraphClause_eq_false_iff {n : ℕ} (G : SimpleGraph (Fin n))
    (τ : Fin (totalKSVars n) → Bool) :
    evalClause (candidateGraphClause G) τ = false ↔ graphOfAssignment τ = G := by
  rw [candidateGraphClause_def, evalClause_nonCanonicalPrefixClause_eq_false_iff]
  have hcast : (graphOfAssignment τ).comap (Fin.castLE (le_refl n)) = graphOfAssignment τ := by
    ext u v
    rfl
  rw [hcast]

/-- The three Section 9 (`arxiv-new.tex:667-684`) trusted `t`-clause justifications certified by
the external CAS/Z3/post-processing scripts in `MathCheck`:
1. Orderly non-canonical prefix blocking (`nonCanonicalPrefixClause hk A`) witnessed by a
   permutation `σ` satisfying `ColLexLT (A.comap σ) A`;
2. Minimal unembeddable subgraph blocking (`subgraphBlockingClause H φ`) for an unembeddable graph
   `H` (`¬ IsEmbeddableGraph 𝕜 H`) and vertex injection `φ`;
3. Candidate graph blocking (`candidateGraphClause G`) where post-processing shows `G` is either
   `010`-colorable or unembeddable over `𝕜`. -/
def IsKSTrustedBlockingClause (𝕜 : Type*) [RCLike 𝕜] (n : ℕ)
    (C : Finset (Literal (totalKSVars n))) : Prop :=
  (∃ (k : ℕ) (hk : k ≤ n) (A : SimpleGraph (Fin k)) (σ : Equiv.Perm (Fin k)),
    ColLexLT (A.comap σ) A ∧ C = nonCanonicalPrefixClause hk A) ∨
  (∃ (k : ℕ) (H : SimpleGraph (Fin k)) (φ : Fin k ↪ Fin n),
    ¬ IsEmbeddableGraph 𝕜 H ∧ C = subgraphBlockingClause H φ) ∨
  (∃ G : SimpleGraph (Fin n),
    (G.Is010Colorable ∨ ¬ IsEmbeddableGraph 𝕜 G) ∧ C = candidateGraphClause G)

/-- Definitional expansion of `IsKSTrustedBlockingClause`. -/
theorem isKSTrustedBlockingClause_def (𝕜 : Type*) [RCLike 𝕜] (n : ℕ)
    (C : Finset (Literal (totalKSVars n))) :
    IsKSTrustedBlockingClause 𝕜 n C =
      ((∃ (k : ℕ) (hk : k ≤ n) (A : SimpleGraph (Fin k)) (σ : Equiv.Perm (Fin k)),
        ColLexLT (A.comap σ) A ∧ C = nonCanonicalPrefixClause hk A) ∨
      (∃ (k : ℕ) (H : SimpleGraph (Fin k)) (φ : Fin k ↪ Fin n),
        ¬ IsEmbeddableGraph 𝕜 H ∧ C = subgraphBlockingClause H φ) ∨
      (∃ G : SimpleGraph (Fin n),
        (G.Is010Colorable ∨ ¬ IsEmbeddableGraph 𝕜 G) ∧ C = candidateGraphClause G)) := by
  rfl

/-- Soundness of every `IsKSTrustedBlockingClause` against any assignment decoding to an orderly
canonical KS graph (`IsCanonicalOrderly`, `IsEmbeddableGraph 𝕜`, `¬ Is010Colorable`). -/
theorem evalClause_eq_true_of_isKSTrustedBlockingClause {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {C : Finset (Literal (totalKSVars n))} (hC : IsKSTrustedBlockingClause 𝕜 n C)
    {τ : Fin (totalKSVars n) → Bool}
    (hcan : (graphOfAssignment τ).IsCanonicalOrderly)
    (hemb : IsEmbeddableGraph 𝕜 (graphOfAssignment τ))
    (hnc : ¬ (graphOfAssignment τ).Is010Colorable) :
    evalClause C τ = true := by
  rcases hC with
    ⟨k, hk, A, σ, hσ, rfl⟩ |
    ⟨k, H, φ, hH, rfl⟩ |
    ⟨G, hG, rfl⟩
  · exact evalClause_nonCanonicalPrefixClause_of_colLexLT hk σ hσ hcan
  · exact evalClause_subgraphBlockingClause_of_isEmbeddableGraph 𝕜 hH φ hemb
  · by_contra hnot
    have heq : graphOfAssignment τ = G :=
      (evalClause_candidateGraphClause_eq_false_iff G τ).mp (Bool.eq_false_iff.mpr hnot)
    rcases heq ▸ hG with hcol | hunemb
    · exact hnc hcol
    · exact hunemb hemb

/-- Helper: any assignment `τ` satisfying `ksSATFormulaRelaxed n bound` (`3 ≤ n`) that falsifies a
`IsKSTrustedBlockingClause 𝕜 n` cannot decode to an orderly-canonical embeddable non-`010`-colorable
graph. -/
private theorem not_canonical_ksGraph_of_falsifies_trusted {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {C : Finset (Literal (totalKSVars n))} (hC : IsKSTrustedBlockingClause 𝕜 n C)
    {τ : Fin (totalKSVars n) → Bool} (hfalse : evalClause C τ = false) :
    ¬ ((graphOfAssignment τ).IsCanonicalOrderly ∧
      IsEmbeddableGraph 𝕜 (graphOfAssignment τ) ∧
      ¬ (graphOfAssignment τ).Is010Colorable) := by
  rintro ⟨hcan, hemb, hnc⟩
  have htrue := evalClause_eq_true_of_isKSTrustedBlockingClause hC hcan hemb hnc
  rw [htrue] at hfalse
  exact Bool.noConfusion hfalse

private lemma no_canonical_ksCandidate_of_cnc_either {𝕜 : Type*} [RCLike 𝕜]
    {n bound : ℕ} (hn : 3 ≤ n) (cubes : List (Finset (Literal (totalKSVars n))))
    (hcov : IsCubeCover (ksSATFormulaNoNonColor n) cubes)
    (hconq : ∀ cube ∈ cubes,
      (∃ P : List (DRATTStep (totalKSVars n)),
        ValidDRUPT (ksSATFormulaRelaxed n bound ++ cubeUnitClauses cube) P ∧
        ∅ ∈ applyDRATT (ksSATFormulaRelaxed n bound ++ cubeUnitClauses cube) P ∧
        ∀ C ∈ trustedClauses P, IsKSTrustedBlockingClause 𝕜 n C) ∨
      (∃ (T : List (Finset (Literal (totalKSVars n))))
        (P P' : List (DRATTStep (totalKSVars n))),
        P = T.map DRATTStep.trusted ++ P' ∧
        ValidDRAT (applyDRATT (ksSATFormulaRelaxed n bound ++ cubeUnitClauses cube)
          (T.map DRATTStep.trusted)) P' ∧
        ∅ ∈ applyDRATT (ksSATFormulaRelaxed n bound ++ cubeUnitClauses cube) P ∧
        ∀ C ∈ T, IsKSTrustedBlockingClause 𝕜 n C)) :
    ¬ ∃ G : SimpleGraph (Fin n),
      IsKSCandidateBase G ∧ G.IsCanonicalOrderly ∧ IsEmbeddableGraph 𝕜 G := by
  rintro ⟨G, hbase, hcan, hemb⟩
  obtain ⟨aux, hsat⟩ := ksSATFormulaRelaxed_complete hn hbase hcan.isCodishSymBroken
  have hcov' := isCubeCover_ksSATFormulaRelaxed_of_noNonColor (bound := bound) hcov
  have hbad : assignmentOfGraph G aux ∈
      ({τ : Fin (totalKSVars n) → Bool |
        ¬ ((graphOfAssignment τ).IsCanonicalOrderly ∧
          IsEmbeddableGraph 𝕜 (graphOfAssignment τ) ∧
          ¬ (graphOfAssignment τ).Is010Colorable)} : Set _) := by
    refine exhaustive_enumeration_of_cubeCover hcov' (fun cube hmem τ hτ ↦ ?_)
      (assignmentOfGraph G aux) hsat
    rcases hconq cube hmem with
      ⟨P, hP, hempty, htrusted⟩ |
      ⟨T, P, P', hP, hDRAT, hempty, htrusted⟩
    · exact hP.exhaustive_enumeration hempty
        (fun C hC x _ hfalse ↦ not_canonical_ksGraph_of_falsifies_trusted (htrusted C hC) hfalse)
        τ hτ
    · exact ValidDRATT.exhaustive_enumeration_of_initial hP hDRAT hempty
        (fun C hC x _ hfalse ↦ not_canonical_ksGraph_of_falsifies_trusted (htrusted C hC) hfalse)
        τ hτ
  change ¬ ((graphOfAssignment (assignmentOfGraph G aux)).IsCanonicalOrderly ∧
      IsEmbeddableGraph 𝕜 (graphOfAssignment (assignmentOfGraph G aux)) ∧
      ¬ (graphOfAssignment (assignmentOfGraph G aux)).Is010Colorable) at hbad
  rw [graphOfAssignment_assignmentOfGraph] at hbad
  exact hbad ⟨hcan, hemb, (isKSCandidateBase_iff.mp hbase).2.2.2⟩

/-- **Cube-and-Conquer DRUP-T pipeline soundness (Section 7 + Section 9)**: if `cubes` covers
`ksSATFormulaNoNonColor n` (`3 ≤ n`), and for each `cube ∈ cubes` there is a valid DRUP-T
refutation `P` of `ksSATFormulaRelaxed n bound ++ cubeUnitClauses cube` deriving `∅` whose trusted
clauses satisfy `IsKSTrustedBlockingClause 𝕜 n`, then no canonical embeddable KS candidate graph
exists on `Fin n`. -/
theorem no_canonical_embeddable_ksCandidate_of_cnc_validDRUPT (𝕜 : Type*) [RCLike 𝕜]
    {n bound : ℕ} (hn : 3 ≤ n) (cubes : List (Finset (Literal (totalKSVars n))))
    (hcov : IsCubeCover (ksSATFormulaNoNonColor n) cubes)
    (hconq : ∀ cube ∈ cubes, ∃ P : List (DRATTStep (totalKSVars n)),
      ValidDRUPT (ksSATFormulaRelaxed n bound ++ cubeUnitClauses cube) P ∧
      ∅ ∈ applyDRATT (ksSATFormulaRelaxed n bound ++ cubeUnitClauses cube) P ∧
      ∀ C ∈ trustedClauses P, IsKSTrustedBlockingClause 𝕜 n C) :
    ¬ ∃ G : SimpleGraph (Fin n),
      IsKSCandidateBase G ∧ G.IsCanonicalOrderly ∧ IsEmbeddableGraph 𝕜 G :=
  no_canonical_ksCandidate_of_cnc_either hn cubes hcov fun cube hc ↦ Or.inl (hconq cube hc)

/-- **Cube-and-Conquer initial-trusted DRAT-T pipeline soundness**: same as
`no_canonical_embeddable_ksCandidate_of_cnc_validDRUPT`, allowing general RAT additions
(`ValidDRAT`) after an initial block of `IsKSTrustedBlockingClause 𝕜 n` trusted clauses per
cube. -/
theorem no_canonical_embeddable_ksCandidate_of_cnc_validDRATT_initial (𝕜 : Type*) [RCLike 𝕜]
    {n bound : ℕ} (hn : 3 ≤ n) (cubes : List (Finset (Literal (totalKSVars n))))
    (hcov : IsCubeCover (ksSATFormulaNoNonColor n) cubes)
    (hconq : ∀ cube ∈ cubes, ∃ (T : List (Finset (Literal (totalKSVars n))))
      (P P' : List (DRATTStep (totalKSVars n))),
      P = T.map DRATTStep.trusted ++ P' ∧
      ValidDRAT (applyDRATT (ksSATFormulaRelaxed n bound ++ cubeUnitClauses cube)
        (T.map DRATTStep.trusted)) P' ∧
      ∅ ∈ applyDRATT (ksSATFormulaRelaxed n bound ++ cubeUnitClauses cube) P ∧
      ∀ C ∈ T, IsKSTrustedBlockingClause 𝕜 n C) :
    ¬ ∃ G : SimpleGraph (Fin n),
      IsKSCandidateBase G ∧ G.IsCanonicalOrderly ∧ IsEmbeddableGraph 𝕜 G :=
  no_canonical_ksCandidate_of_cnc_either hn cubes hcov fun cube hc ↦ Or.inr (hconq cube hc)

/-- **Sequential DRUP-T pipeline soundness**: if `P` is a valid DRUP-T refutation of
`ksSATFormulaRelaxed n bound` (`3 ≤ n`) deriving `∅` whose trusted clauses all satisfy
`IsKSTrustedBlockingClause 𝕜 n`, then no canonical embeddable KS candidate graph exists on `Fin n`
(and hence no minimal KS graph exists on `Fin n`). -/
theorem no_canonical_embeddable_ksCandidate_of_validDRUPT (𝕜 : Type*) [RCLike 𝕜]
    {n bound : ℕ} (hn : 3 ≤ n) (P : List (DRATTStep (totalKSVars n)))
    (hP : ValidDRUPT (ksSATFormulaRelaxed n bound) P)
    (hempty : ∅ ∈ applyDRATT (ksSATFormulaRelaxed n bound) P)
    (htrusted : ∀ C ∈ trustedClauses P, IsKSTrustedBlockingClause 𝕜 n C) :
    ¬ ∃ G : SimpleGraph (Fin n),
      IsKSCandidateBase G ∧ G.IsCanonicalOrderly ∧ IsEmbeddableGraph 𝕜 G :=
  no_canonical_embeddable_ksCandidate_of_cnc_validDRUPT 𝕜 hn [∅]
    (isCubeCover_singleton_empty _) fun cube hcube ↦ by
      rw [List.mem_singleton] at hcube
      subst hcube
      exact ⟨P, by simpa [cubeUnitClauses] using hP,
        by simpa [cubeUnitClauses] using hempty, htrusted⟩

/-- **Sequential initial-trusted DRAT-T pipeline soundness**: if `P = T.map .trusted ++ P'`
begins with initial trusted clauses `T` satisfying `IsKSTrustedBlockingClause 𝕜 n` followed by a
valid standard DRAT proof `P'` deriving `∅`, then no canonical embeddable KS candidate graph exists
on `Fin n`. -/
theorem no_canonical_embeddable_ksCandidate_of_validDRATT_initial (𝕜 : Type*) [RCLike 𝕜]
    {n bound : ℕ} (hn : 3 ≤ n) (T : List (Finset (Literal (totalKSVars n))))
    (P P' : List (DRATTStep (totalKSVars n)))
    (hP : P = T.map DRATTStep.trusted ++ P')
    (hDRAT : ValidDRAT (applyDRATT (ksSATFormulaRelaxed n bound) (T.map DRATTStep.trusted)) P')
    (hempty : ∅ ∈ applyDRATT (ksSATFormulaRelaxed n bound) P)
    (htrusted : ∀ C ∈ T, IsKSTrustedBlockingClause 𝕜 n C) :
    ¬ ∃ G : SimpleGraph (Fin n),
      IsKSCandidateBase G ∧ G.IsCanonicalOrderly ∧ IsEmbeddableGraph 𝕜 G :=
  no_canonical_embeddable_ksCandidate_of_cnc_validDRATT_initial 𝕜 hn [∅]
    (isCubeCover_singleton_empty _) fun cube hcube ↦ by
      rw [List.mem_singleton] at hcube
      subst hcube
      exact ⟨T, P, P', hP, by simpa [cubeUnitClauses] using hDRAT,
        by simpa [cubeUnitClauses] using hempty, htrusted⟩

/-- **Main Lower Bound Theorem (`|S| ≥ 24`, Section 1, Section 8.2 & Section 9)**: combining the
unconditional `8`-vertex lower bound (`eight_le_card_of_ksVectorSystem`) for `m < 8` with
Cube-and-Conquer DRUP-T / initial-trusted DRAT-T exhaustive refutations across orders `8 ≤ m ≤ 23`
(existentially quantifying `bound : ℕ` in `ksSATFormulaRelaxed m bound`, instantiated in the paper
by `halfNonColorBound m`, together with `IsKSTrustedBlockingClause 𝕜 m` certificates), every
`3`-dimensional KS vector system over `𝕜` contains at least `24` vectors. -/
theorem twentyFour_le_card_of_ksVectorSystem (𝕜 : Type*) [RCLike 𝕜]
    (hcerts : ∀ m, 8 ≤ m → m ≤ 23 →
      ∃ (bound : ℕ) (cubes : List (Finset (Literal (totalKSVars m)))),
        IsCubeCover (ksSATFormulaNoNonColor m) cubes ∧
        ∀ cube ∈ cubes,
          (∃ P : List (DRATTStep (totalKSVars m)),
            ValidDRUPT (ksSATFormulaRelaxed m bound ++ cubeUnitClauses cube) P ∧
            ∅ ∈ applyDRATT (ksSATFormulaRelaxed m bound ++ cubeUnitClauses cube) P ∧
            ∀ C ∈ trustedClauses P, IsKSTrustedBlockingClause 𝕜 m C) ∨
          (∃ (T : List (Finset (Literal (totalKSVars m))))
            (P P' : List (DRATTStep (totalKSVars m))),
            P = T.map DRATTStep.trusted ++ P' ∧
            ValidDRAT (applyDRATT (ksSATFormulaRelaxed m bound ++ cubeUnitClauses cube)
              (T.map DRATTStep.trusted)) P' ∧
            ∅ ∈ applyDRATT (ksSATFormulaRelaxed m bound ++ cubeUnitClauses cube) P ∧
            ∀ C ∈ T, IsKSTrustedBlockingClause 𝕜 m C))
    {S : Finset (EuclideanSpace 𝕜 (Fin 3))} (hS : IsKSVectorSystem 𝕜 S) :
    24 ≤ S.card := by
  refine minimum_ks_lower_bound_of_no_candidates 𝕜 23 (fun m hm8 hm23 G hbase hcan hemb ↦ ?_) hS
  obtain ⟨bound, cubes, hcov, hconq⟩ := hcerts m hm8 hm23
  exact no_canonical_ksCandidate_of_cnc_either (by omega : 3 ≤ m) cubes hcov hconq
    ⟨G, hbase, hcan, hemb⟩

/-- Real specialization of `twentyFour_le_card_of_ksVectorSystem` (`ℝ³`, Section 1 & Section 9). -/
theorem twentyFour_le_card_of_ksVectorSystem_real
    (hcerts : ∀ m, 8 ≤ m → m ≤ 23 →
      ∃ (bound : ℕ) (cubes : List (Finset (Literal (totalKSVars m)))),
        IsCubeCover (ksSATFormulaNoNonColor m) cubes ∧
        ∀ cube ∈ cubes,
          (∃ P : List (DRATTStep (totalKSVars m)),
            ValidDRUPT (ksSATFormulaRelaxed m bound ++ cubeUnitClauses cube) P ∧
            ∅ ∈ applyDRATT (ksSATFormulaRelaxed m bound ++ cubeUnitClauses cube) P ∧
            ∀ C ∈ trustedClauses P, IsKSTrustedBlockingClause ℝ m C) ∨
          (∃ (T : List (Finset (Literal (totalKSVars m))))
            (P P' : List (DRATTStep (totalKSVars m))),
            P = T.map DRATTStep.trusted ++ P' ∧
            ValidDRAT (applyDRATT (ksSATFormulaRelaxed m bound ++ cubeUnitClauses cube)
              (T.map DRATTStep.trusted)) P' ∧
            ∅ ∈ applyDRATT (ksSATFormulaRelaxed m bound ++ cubeUnitClauses cube) P ∧
            ∀ C ∈ T, IsKSTrustedBlockingClause ℝ m C))
    {S : Finset (EuclideanSpace ℝ (Fin 3))} (hS : IsKSVectorSystem ℝ S) :
    24 ≤ S.card :=
  twentyFour_le_card_of_ksVectorSystem ℝ hcerts hS

/-- Complex specialization of `twentyFour_le_card_of_ksVectorSystem` (`ℂ³`, Section 8.2). -/
theorem twentyFour_le_card_of_ksVectorSystem_complex
    (hcerts : ∀ m, 8 ≤ m → m ≤ 23 →
      ∃ (bound : ℕ) (cubes : List (Finset (Literal (totalKSVars m)))),
        IsCubeCover (ksSATFormulaNoNonColor m) cubes ∧
        ∀ cube ∈ cubes,
          (∃ P : List (DRATTStep (totalKSVars m)),
            ValidDRUPT (ksSATFormulaRelaxed m bound ++ cubeUnitClauses cube) P ∧
            ∅ ∈ applyDRATT (ksSATFormulaRelaxed m bound ++ cubeUnitClauses cube) P ∧
            ∀ C ∈ trustedClauses P, IsKSTrustedBlockingClause ℂ m C) ∨
          (∃ (T : List (Finset (Literal (totalKSVars m))))
            (P P' : List (DRATTStep (totalKSVars m))),
            P = T.map DRATTStep.trusted ++ P' ∧
            ValidDRAT (applyDRATT (ksSATFormulaRelaxed m bound ++ cubeUnitClauses cube)
              (T.map DRATTStep.trusted)) P' ∧
            ∅ ∈ applyDRATT (ksSATFormulaRelaxed m bound ++ cubeUnitClauses cube) P ∧
            ∀ C ∈ T, IsKSTrustedBlockingClause ℂ m C))
    {S : Finset (EuclideanSpace ℂ (Fin 3))} (hS : IsKSVectorSystem ℂ S) :
    24 ≤ S.card :=
  twentyFour_le_card_of_ksVectorSystem ℂ hcerts hS

end VerificationPipeline

/-! ### 6. Concrete Non-Vacuity & Joint-Inhabitation Checks -/

section NonVacuity

private def edgeZeroOneFin3 : SimpleGraph (Fin 3) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)
  symm.symm _ _ h := by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  loopless.irrefl _ h := by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> cases h

private lemma colLexLT_edgeZeroOneFin3 :
    ColLexLT (edgeZeroOneFin3.comap (Equiv.swap (0 : Fin 3) 2)) edgeZeroOneFin3 := by
  rw [colLexLT_iff_exists]
  refine ⟨1, 0, by decide, ?_, ?_, ?_⟩
  · intro i' j' hij' hlt
    exfalso
    rcases hlt with hj' | ⟨_, hi'⟩ <;> omega
  · simp [edgeZeroOneFin3]
  · simp [edgeZeroOneFin3]

/-- Concrete non-vacuity of orderly non-canonical prefix blocking: there exist a `3`-vertex graph
and permutation witnessing `ColLexLT (A.comap σ) A` and a certified
`IsKSTrustedBlockingClause 𝕜 4` prefix blocking clause. -/
theorem nonCanonicalPrefixClause_witness_finFour (𝕜 : Type*) [RCLike 𝕜] :
    ∃ (A : SimpleGraph (Fin 3)) (σ : Equiv.Perm (Fin 3)),
      ColLexLT (A.comap σ) A ∧
      IsKSTrustedBlockingClause 𝕜 4
        (nonCanonicalPrefixClause (by decide : 3 ≤ 4) A) :=
  ⟨edgeZeroOneFin3, Equiv.swap 0 2, colLexLT_edgeZeroOneFin3,
    Or.inl ⟨3, by decide, edgeZeroOneFin3, Equiv.swap 0 2, colLexLT_edgeZeroOneFin3, rfl⟩⟩

/-- Concrete non-vacuity of minimal unembeddable subgraph blocking: embedding `cycleGraph 4` into
`Fin 5` via `Fin.castLEEmb` yields a certified `IsKSTrustedBlockingClause 𝕜 5` clause. -/
theorem subgraphBlockingClause_cycleGraph_four_witness (𝕜 : Type*) [RCLike 𝕜] :
    IsKSTrustedBlockingClause 𝕜 5
      (subgraphBlockingClause (cycleGraph 4) (Fin.castLEEmb (by decide : 4 ≤ 5))) :=
  Or.inr (Or.inl ⟨4, cycleGraph 4, Fin.castLEEmb (by decide : 4 ≤ 5),
    not_embeddable_cycleGraph_four 𝕜, rfl⟩)

private lemma empty_mem_minDegThreeClauses_three :
    (∅ : Finset (Literal (totalKSVars 3))) ∈ minDegThreeClauses 3 := by
  rw [minDegThreeClauses_def, List.mem_flatMap]
  refine ⟨0, List.mem_finRange 0, ?_⟩
  rw [List.mem_map]
  refine ⟨∅, Finset.mem_toList.mpr (Finset.mem_powersetCard.mpr
    ⟨Finset.empty_subset _, Finset.card_empty⟩), ?_⟩
  rw [minDegThreeClause_def]
  simp

private lemma empty_mem_ksSATFormulaRelaxed_three (bound : ℕ) :
    (∅ : Finset (Literal (totalKSVars 3))) ∈ ksSATFormulaRelaxed 3 bound := by
  simp only [ksSATFormulaRelaxed_def, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inr empty_mem_minDegThreeClauses_three)))

/-- Concrete end-to-end joint inhabitation of
`no_canonical_embeddable_ksCandidate_of_cnc_validDRUPT` at order `3` with a nontrivial two-cube
split (`binarySplitCube v0 ∅`) and non-empty `DRUP-T` trusted prefixes, certifying the absence of
`3`-vertex KS candidates. -/
theorem pipeline_nonvacuity_cnc_order_three (𝕜 : Type*) [RCLike 𝕜] :
    ∃ (cubes : List (Finset (Literal (totalKSVars 3)))),
      IsCubeCover (ksSATFormulaNoNonColor 3) cubes ∧
      cubes.length = 2 ∧
      (∀ cube ∈ cubes, ∃ P : List (DRATTStep (totalKSVars 3)),
        ValidDRUPT (ksSATFormulaRelaxed 3 (halfNonColorBound 3) ++ cubeUnitClauses cube) P ∧
        ∅ ∈ applyDRATT (ksSATFormulaRelaxed 3 (halfNonColorBound 3) ++ cubeUnitClauses cube) P ∧
        ∀ C ∈ trustedClauses P, IsKSTrustedBlockingClause 𝕜 3 C) ∧
      ¬ ∃ G : SimpleGraph (Fin 3),
        IsKSCandidateBase G ∧ G.IsCanonicalOrderly ∧ IsEmbeddableGraph 𝕜 G := by
  let v0 : Fin (totalKSVars 3) := ⟨0, by rw [totalKSVars_def]; decide⟩
  let cubes : List (Finset (Literal (totalKSVars 3))) := binarySplitCube v0 ∅
  have hcov : IsCubeCover (ksSATFormulaNoNonColor 3) cubes := by
    let base : List (Finset (Literal (totalKSVars 3))) := [∅]
    have hsplit := isCubeCover_binarySplit (F := ksSATFormulaNoNonColor 3)
      v0 ∅ (isCubeCover_singleton_empty _)
    simpa [base, cubes, binarySplitCube] using hsplit
  let tc : Finset (Literal (totalKSVars 3)) :=
    nonCanonicalPrefixClause (le_refl 3) edgeZeroOneFin3
  have htc : IsKSTrustedBlockingClause 𝕜 3 tc :=
    Or.inl ⟨3, le_refl 3, edgeZeroOneFin3, Equiv.swap 0 2, colLexLT_edgeZeroOneFin3, rfl⟩
  let P : List (DRATTStep (totalKSVars 3)) := [.trusted tc]
  have hconq : ∀ cube ∈ cubes, ∃ P : List (DRATTStep (totalKSVars 3)),
      ValidDRUPT (ksSATFormulaRelaxed 3 (halfNonColorBound 3) ++ cubeUnitClauses cube) P ∧
      ∅ ∈ applyDRATT (ksSATFormulaRelaxed 3 (halfNonColorBound 3) ++ cubeUnitClauses cube) P ∧
      ∀ C ∈ trustedClauses P, IsKSTrustedBlockingClause 𝕜 3 C := by
    intro cube _
    refine ⟨P, by simp [P], ?_, fun C hC ↦ ?_⟩
    · simp only [P, applyDRATT_cons, applyDRATTStep_trusted, applyDRATT_nil, List.mem_cons]
      exact Or.inr (List.mem_append_left _ (empty_mem_ksSATFormulaRelaxed_three _))
    · simp only [P, trustedClauses_trusted, trustedClauses_nil, List.mem_singleton] at hC
      exact hC ▸ htc
  exact ⟨cubes, hcov, rfl, hconq,
    no_canonical_embeddable_ksCandidate_of_cnc_validDRUPT 𝕜 (by decide : 3 ≤ 3) cubes hcov hconq⟩

end NonVacuity

end Papers.arxiv_2306_13319
