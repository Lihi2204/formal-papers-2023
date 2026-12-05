module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Beretta, A. Torcinovich, M. Pelillo, "On
   generalized KKT points for the Motzkin-Straus program", arXiv:2305.08519 (v2),
   https://arxiv.org/abs/2305.08519, DOI: https://doi.org/10.1007/s10898-024-01457-2. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Mathlib.Combinatorics.SimpleGraph.Density
public import Papers.arxiv_2305_08519.MotzkinStraus

import TauCeti.Combinatorics.SimpleGraph.Density

/-!
# Barycentric Coordinates, Value-Separating Partitions, and Reduced KKT Systems

Formalizes Section 6 (`\label{sec:kkt_convex}`, lines 616–728) of `arXiv:2305.08519v2`
(*On Generalized KKT Points for the Motzkin-Straus Program* by Beretta, Torcinovich, and Pelillo)
in `0_main.tex` under standard Lean axioms:

1. **Barycentric coordinates and convex hulls of characteristic vectors
   (`Papers.arxiv_2305_08519`)**:
   explicit coordinate functional `baryCoords`, representation of the convex hull of characteristic
   vectors as `stdSimplexVec V ∩ span` (`convexHull_range_charVec_eq_stdSimplexVec_inter_span` and
   `convexHull_range_charVec_eq_stdSimplexVec_inter_span_of_not_subset_biUnion`), existence and
   uniqueness of barycentric coordinates, pointwise division identity
   `apply_eq_baryCoords_div_card`, and full-support relative-interior criterion
   `baryCoords_mem_simplexRelInt_univ_iff`.
2. **Value-separating support partitions and enumerations (`Papers.arxiv_2305_08519`)**:
   `SeparatesValues` on `Finpartition (suppFinset x)` (equivalent to refining `inducedPartition x`),
   indexed counterparts `IsSupportPartition` / `SeparatesDistinctValues`, and `IsEnumeration`
   (`exists_isEnumeration`, `IsEnumeration.card_eq`, `IsEnumeration.isSupportPartition`,
   `IsEnumeration.separatesDistinctValues_iff`), together with linear span, convex-hull, and
   open-simplex membership consequences.
3. **Edge-density matrices and reduced KKT systems (`Papers.arxiv_2305_08519`)**:
   `densityMatrix`, diagonal part-cardinality matrix `partCardDiag` and its explicit diagonal
   inverse `inv_partCardDiag`, reusable singleton edge-density helpers
   (`card_interedges_singleton_left`, `edgeDensity_singleton_left_real`,
   `degree_induce_eq_card_filter_adj`, `sum_edgeDensity_singleton_eq_card_mul_edgeDensity`,
   `filter_adj_eq_neighborFinset_inter`), payoff expansion on the convex hull of characteristic
   vectors (`adjMatrix_mulVec_eq_sum_edgeDensity_baryCoords_of_mem_convexHull`,
   `adjMatrix_mulVec_eq_sum_edgeDensity_baryCoords`), and reduction of Motzkin–Straus KKT and
   generalized KKT points to open-simplex KKT points of
   `densityMatrix G F + c • (partCardDiag F)⁻¹` (`baryCoords_mem_relIntKKTSet_of_mem_gkktSet`,
   `baryCoords_mem_relIntKKTSet_of_mem_kktSet`, `baryCoords_mem_relIntKKTSet_of_isEnumeration`).

## Main declarations

* `Papers.arxiv_2305_08519.baryCoords`,
  `Papers.arxiv_2305_08519.convexHull_range_charVec_eq_stdSimplexVec_inter_span`,
  `Papers.arxiv_2305_08519.existsUnique_mem_stdSimplexVec_sum_smul_charVec`,
  `Papers.arxiv_2305_08519.baryCoords_mem_simplexRelInt_univ_iff`.
* `Papers.arxiv_2305_08519.SeparatesValues`,
  `Papers.arxiv_2305_08519.IsSupportPartition`,
  `Papers.arxiv_2305_08519.SeparatesDistinctValues`,
  `Papers.arxiv_2305_08519.IsEnumeration`,
  `Papers.arxiv_2305_08519.exists_isEnumeration`,
  `Papers.arxiv_2305_08519.separatesValues_iff_le_inducedPartition`.
* `Papers.arxiv_2305_08519.densityMatrix`, `Papers.arxiv_2305_08519.partCardDiag`,
  `Papers.arxiv_2305_08519.inv_partCardDiag`,
  `Papers.arxiv_2305_08519.card_interedges_singleton_left`,
  `Papers.arxiv_2305_08519.edgeDensity_singleton_left_real`,
  `Papers.arxiv_2305_08519.degree_induce_eq_card_filter_adj`,
  `Papers.arxiv_2305_08519.sum_edgeDensity_singleton_eq_card_mul_edgeDensity`,
  `Papers.arxiv_2305_08519.filter_adj_eq_neighborFinset_inter`,
  `Papers.arxiv_2305_08519.adjMatrix_mulVec_eq_sum_edgeDensity_baryCoords_of_mem_convexHull`,
  `Papers.arxiv_2305_08519.adjMatrix_mulVec_eq_sum_edgeDensity_baryCoords`,
  `Papers.arxiv_2305_08519.baryCoords_mem_relIntKKTSet_of_mem_gkktSet`,
  `Papers.arxiv_2305_08519.baryCoords_mem_relIntKKTSet_of_mem_kktSet`,
  `Papers.arxiv_2305_08519.baryCoords_mem_relIntKKTSet_of_isEnumeration`.

## Source correspondence

Corresponds to `0_main.tex` (Section 6,
lines 616–728):
* `\label{def:y}`: `baryCoords`, `baryCoords_singleton`, `baryCoords_mem_stdSimplexVec`,
  `sum_baryCoords_smul_charVec`, `eq_baryCoords_of_sum_smul_charVec`,
  `existsUnique_mem_stdSimplexVec_sum_smul_charVec`, `apply_eq_baryCoords_div_card`,
  `baryCoords_mem_simplexRelInt_univ_iff`.
* `\label{def:k-constant}`: `SeparatesValues`, `separatesValues_iff_le_inducedPartition`,
  `separatesValues_iff_forall_mem_parts_eq`, `IsSupportPartition`, `SeparatesDistinctValues`,
  `mem_span_charVec_of_separatesDistinctValues`,
  `mem_convexHull_charVec_of_separatesDistinctValues`,
  `baryCoords_mem_simplexRelInt_univ_of_separatesDistinctValues`.
* `\label{prop:hull}`: `convexHull_range_charVec_eq_stdSimplexVec_inter_span`,
  `convexHull_range_charVec_eq_stdSimplexVec_inter_span_of_not_subset_biUnion`.
* `\label{def:enumeration}`: `IsEnumeration`, `isEnumeration_def`, `isEnumeration_iff`,
  `exists_isEnumeration`, `IsEnumeration.card_eq`, `IsEnumeration.isSupportPartition`,
  `IsEnumeration.separatesDistinctValues_iff`.
* `\label{def:density-mat}`: `densityMatrix`, `densityMatrix_def`, `densityMatrix_apply`,
  `isSymm_densityMatrix`.
* `\label{lem:multipliers-and-densities}`:
  `adjMatrix_mulVec_eq_sum_edgeDensity_baryCoords_of_mem_convexHull`,
  `adjMatrix_mulVec_eq_sum_edgeDensity_baryCoords`,
  `adjMatrix_mulVec_eq_sum_edgeDensity_baryCoords_finpartition`.
* `\label{thm:reduced-dynamics}`, `\label{prog:reduced-c}`: `partCardDiag`, `inv_partCardDiag`,
  `baryCoords_mem_relIntKKTSet_of_mem_gkktSet`, `baryCoords_mem_relIntKKTSet_of_mem_kktSet`,
  `baryCoords_mem_relIntKKTSet_finpartition_of_mem_gkktSet`,
  `baryCoords_mem_relIntKKTSet_finpartition_of_mem_kktSet`,
  `baryCoords_mem_relIntKKTSet_of_isEnumeration`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_08519

open SimpleGraph Function
open scoped Finset Matrix

/-! ### 1. Barycentric Coordinates and Convex Hulls of Characteristic Vectors -/

section BaryCoordsBasic

variable {V ι : Type*}

/-- The barycentric coordinate vector `y_ℓ = ∑ i ∈ F ℓ, x i` of `x : V → ℝ` with respect to an
indexed family `F : ι → Finset V` of finite subsets of `V`. -/
@[expose] def baryCoords (F : ι → Finset V) (x : V → ℝ) : ι → ℝ :=
  fun ℓ ↦ ∑ i ∈ F ℓ, x i

theorem baryCoords_def (F : ι → Finset V) (x : V → ℝ) :
    baryCoords F x = fun ℓ ↦ ∑ i ∈ F ℓ, x i := rfl

@[simp, grind =]
theorem baryCoords_apply (F : ι → Finset V) (x : V → ℝ) (ℓ : ι) :
    baryCoords F x ℓ = ∑ i ∈ F ℓ, x i := rfl

/-- With respect to the singleton family `i ↦ {i}`, `baryCoords` is the identity map on `V → ℝ`. -/
@[simp]
theorem baryCoords_singleton (x : V → ℝ) :
    baryCoords (fun i : V ↦ ({i} : Finset V)) x = x := by
  ext i; simp

end BaryCoordsBasic

section BaryCoordsConvexHull

private lemma convexHull_subset_submodule_span {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : Set E) :
    convexHull ℝ s ⊆ (Submodule.span ℝ s : Set E) :=
  convexHull_min Submodule.subset_span (Submodule.convex _)

private lemma convexHull_range_eq_setOf_stdSimplexVec_sum {ι E : Type*} [Fintype ι]
    [AddCommGroup E] [Module ℝ E] (g : ι → E) :
    convexHull ℝ (Set.range g) =
      {x : E | ∃ y ∈ stdSimplexVec ι, x = ∑ ℓ : ι, y ℓ • g ℓ} := by
  classical
  refine Set.Subset.antisymm (convexHull_min ?_ ?_) ?_
  · rintro _ ⟨ℓ₀, rfl⟩
    refine ⟨Pi.single ℓ₀ 1, ?_, ?_⟩
    · rw [mem_stdSimplexVec_iff]
      exact ⟨fun ℓ ↦ by rcases eq_or_ne ℓ ℓ₀ with rfl | hne <;> simp [*], by simp⟩
    · simp
  · rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩ a b ha hb hab
    refine ⟨a • y₁ + b • y₂, convex_stdSimplexVec ι hy₁ hy₂ ha hb hab, ?_⟩
    simp_rw [Pi.add_apply, Pi.smul_apply, add_smul, smul_assoc, Finset.sum_add_distrib,
      ← Finset.smul_sum]
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨hnn, hsum⟩ := mem_stdSimplexVec_iff.mp hy
    exact (convex_convexHull ℝ (Set.range g)).sum_mem (fun ℓ _ ↦ hnn ℓ) hsum
      fun ℓ _ ↦ subset_convexHull ℝ (Set.range g) ⟨ℓ, rfl⟩

section NoFintypeV

variable {V ι : Type*} [DecidableEq V]

/-- For a pairwise disjoint family `F` of nonempty finite sets, `baryCoords F` recovers the linear
combination weights of characteristic vectors. -/
theorem baryCoords_sum_smul_charVec [Fintype ι] {F : ι → Finset V} (hne : ∀ ℓ, (F ℓ).Nonempty)
    (hdisj : Pairwise (Disjoint on F)) (a : ι → ℝ) :
    baryCoords F (∑ m : ι, a m • charVec (F m)) = a := by
  classical
  ext ℓ
  have hpos : (0 : ℝ) < ((F ℓ).card : ℝ) := Nat.cast_pos.mpr (hne ℓ).card_pos
  have hsum_char (m : ι) : ∑ i ∈ F ℓ, charVec (F m) i = if m = ℓ then 1 else 0 := by
    by_cases hm : m = ℓ
    · subst hm
      rw [ite_eq_left rfl]
      calc
        ∑ i ∈ F m, charVec (F m) i = ∑ _i ∈ F m, (((F m).card : ℝ))⁻¹ :=
          Finset.sum_congr rfl fun i hi ↦ charVec_of_mem hi
        _ = 1 := by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hpos.ne']
    · rw [ite_eq_right hm]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      exact charVec_of_notMem (Finset.disjoint_left.mp (hdisj (Ne.symm hm)) hi)
  calc
    baryCoords F (∑ m : ι, a m • charVec (F m)) ℓ
        = ∑ i ∈ F ℓ, ∑ m : ι, a m * charVec (F m) i := by
          rw [baryCoords_apply]
          exact Finset.sum_congr rfl fun i _ ↦ by simp [Finset.sum_apply]
    _ = ∑ m : ι, a m * ∑ i ∈ F ℓ, charVec (F m) i := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun m _ ↦ (Finset.mul_sum _ _ _).symm
    _ = a ℓ := by simp_rw [hsum_char]; simp

/-- **Uniqueness of barycentric coordinates**: if `x = ∑ ℓ, y ℓ • charVec (F ℓ)` for a pairwise
disjoint family `F` of nonempty finite subsets, then `y = baryCoords F x`. -/
theorem eq_baryCoords_of_sum_smul_charVec [Fintype ι] {F : ι → Finset V}
    (hne : ∀ ℓ, (F ℓ).Nonempty) (hdisj : Pairwise (Disjoint on F)) {x : V → ℝ} {y : ι → ℝ}
    (hy : ∑ ℓ : ι, y ℓ • charVec (F ℓ) = x) :
    y = baryCoords F x := by
  rw [← hy, baryCoords_sum_smul_charVec hne hdisj]

/-- For `x` in the convex hull of `{charVec (F ℓ) | ℓ : ι}` with `F` pairwise disjoint and
nonempty, `baryCoords F x` lies in `stdSimplexVec ι`. -/
theorem baryCoords_mem_stdSimplexVec [Finite ι] {F : ι → Finset V} (hne : ∀ ℓ, (F ℓ).Nonempty)
    (hdisj : Pairwise (Disjoint on F)) {x : V → ℝ}
    (hx : x ∈ convexHull ℝ (Set.range fun ℓ ↦ charVec (F ℓ))) :
    baryCoords F x ∈ stdSimplexVec ι := by
  obtain ⟨_⟩ := nonempty_fintype ι
  rw [convexHull_range_eq_setOf_stdSimplexVec_sum] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  rwa [baryCoords_sum_smul_charVec hne hdisj]

/-- For `x` in the convex hull of `{charVec (F ℓ) | ℓ : ι}` with `F` pairwise disjoint and
nonempty, `x` is the convex combination `∑ ℓ, baryCoords F x ℓ • charVec (F ℓ)`. -/
theorem sum_baryCoords_smul_charVec [Fintype ι] {F : ι → Finset V} (hne : ∀ ℓ, (F ℓ).Nonempty)
    (hdisj : Pairwise (Disjoint on F)) {x : V → ℝ}
    (hx : x ∈ convexHull ℝ (Set.range fun ℓ ↦ charVec (F ℓ))) :
    ∑ ℓ : ι, baryCoords F x ℓ • charVec (F ℓ) = x := by
  rw [convexHull_range_eq_setOf_stdSimplexVec_sum] at hx
  obtain ⟨y, _, rfl⟩ := hx
  rw [baryCoords_sum_smul_charVec hne hdisj]

/-- **Existence and uniqueness of barycentric coordinates**: every `x` in the convex hull of
pairwise disjoint nonempty characteristic vectors `charVec (F ℓ)` admits a unique weight vector
`y ∈ stdSimplexVec ι` with `x = ∑ ℓ, y ℓ • charVec (F ℓ)`, namely `baryCoords F x`. -/
theorem existsUnique_mem_stdSimplexVec_sum_smul_charVec [Fintype ι] {F : ι → Finset V}
    (hne : ∀ ℓ, (F ℓ).Nonempty) (hdisj : Pairwise (Disjoint on F)) {x : V → ℝ}
    (hx : x ∈ convexHull ℝ (Set.range fun ℓ ↦ charVec (F ℓ))) :
    ∃! y, y ∈ stdSimplexVec ι ∧ x = ∑ ℓ : ι, y ℓ • charVec (F ℓ) := by
  refine ⟨baryCoords F x, ⟨baryCoords_mem_stdSimplexVec hne hdisj hx,
    (sum_baryCoords_smul_charVec hne hdisj hx).symm⟩, ?_⟩
  rintro y ⟨_, hy⟩
  exact eq_baryCoords_of_sum_smul_charVec hne hdisj hy.symm

/-- For `x` in the linear span of `{charVec (F ℓ) | ℓ : ι}` with `F` pairwise disjoint and
`i ∈ F ℓ`, `x i = baryCoords F x ℓ / (F ℓ).card`. -/
theorem apply_eq_baryCoords_div_card_of_mem_span [Finite ι] {F : ι → Finset V}
    (hdisj : Pairwise (Disjoint on F)) {x : V → ℝ}
    (hx : x ∈ Submodule.span ℝ (Set.range fun ℓ ↦ charVec (F ℓ))) {ℓ : ι} {i : V}
    (hi : i ∈ F ℓ) :
    x i = baryCoords F x ℓ / ((F ℓ).card : ℝ) := by
  obtain ⟨_⟩ := nonempty_fintype ι
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hx
  have hval : ∀ j ∈ F ℓ, (∑ m : ι, a m • charVec (F m)) j = a ℓ * (((F ℓ).card : ℝ))⁻¹ := by
    intro j hj
    rw [Finset.sum_apply, Finset.sum_eq_single ℓ]
    · rw [Pi.smul_apply, smul_eq_mul, charVec_of_mem hj]
    · intro m _ hm
      rw [Pi.smul_apply, smul_eq_mul,
        charVec_of_notMem (Finset.disjoint_left.mp (hdisj hm.symm) hj), mul_zero]
    · exact fun hnot ↦ absurd (Finset.mem_univ ℓ) hnot
  have hcard_ne : ((F ℓ).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨i, hi⟩).ne'
  have hbary : baryCoords F (∑ m : ι, a m • charVec (F m)) ℓ = a ℓ := by
    rw [baryCoords_apply, Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul,
      ← mul_assoc, mul_comm ((F ℓ).card : ℝ) (a ℓ), mul_assoc, mul_inv_cancel₀ hcard_ne, mul_one]
  rw [hval i hi, hbary, div_eq_mul_inv]

/-- For `x` in the convex hull of `{charVec (F ℓ) | ℓ : ι}` with `F` pairwise disjoint and
`i ∈ F ℓ`, `x i = baryCoords F x ℓ / (F ℓ).card`. -/
theorem apply_eq_baryCoords_div_card [Finite ι] {F : ι → Finset V}
    (hdisj : Pairwise (Disjoint on F)) {x : V → ℝ}
    (hx : x ∈ convexHull ℝ (Set.range fun ℓ ↦ charVec (F ℓ))) {ℓ : ι} {i : V} (hi : i ∈ F ℓ) :
    x i = baryCoords F x ℓ / ((F ℓ).card : ℝ) :=
  apply_eq_baryCoords_div_card_of_mem_span hdisj (convexHull_subset_submodule_span _ hx) hi

end NoFintypeV

section WithFiniteV

variable {V ι : Type*} [DecidableEq V]

/-- **Convex-hull / linear-span intersection under non-containment**: if no `F ℓ` is contained in
the union of the remaining sets `F m` (`m ≠ ℓ`), then the convex hull of `{charVec (F ℓ) | ℓ : ι}`
equals `stdSimplexVec V ∩ span {charVec (F ℓ) | ℓ : ι}`. -/
theorem convexHull_range_charVec_eq_stdSimplexVec_inter_span_of_not_subset_biUnion [Finite V]
    [Fintype ι] [DecidableEq ι] {F : ι → Finset V}
    (hnotSub : ∀ ℓ, ¬ F ℓ ⊆ (Finset.univ.erase ℓ).biUnion F) :
    convexHull ℝ (Set.range fun ℓ ↦ charVec (F ℓ)) =
      stdSimplexVec V ∩ (Submodule.span ℝ (Set.range fun ℓ ↦ charVec (F ℓ)) : Set (V → ℝ)) := by
  obtain ⟨_⟩ := nonempty_fintype V
  have hne : ∀ ℓ, (F ℓ).Nonempty := fun ℓ ↦ by
    obtain ⟨i, hi, _⟩ := Finset.not_subset.mp (hnotSub ℓ)
    exact ⟨i, hi⟩
  refine Set.Subset.antisymm ?_ ?_
  · refine Set.subset_inter (convexHull_min ?_ (convex_stdSimplexVec V))
      (convexHull_subset_submodule_span _)
    rintro _ ⟨ℓ, rfl⟩
    exact charVec_mem_stdSimplexVec (hne ℓ)
  · rintro x ⟨hx, hspan⟩
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hspan
    have ha_nn : ∀ ℓ, 0 ≤ a ℓ := by
      intro ℓ
      obtain ⟨i₀, hi₀, hi₀_not⟩ := Finset.not_subset.mp (hnotSub ℓ)
      have hpos : (0 : ℝ) < ((F ℓ).card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i₀, hi₀⟩)
      have heval : (∑ m : ι, a m • charVec (F m)) i₀ = a ℓ * (((F ℓ).card : ℝ))⁻¹ := by
        rw [Finset.sum_apply, Finset.sum_eq_single ℓ]
        · rw [Pi.smul_apply, smul_eq_mul, charVec_of_mem hi₀]
        · intro m _ hm
          have hi₀m : i₀ ∉ F m := fun him ↦
            hi₀_not (Finset.mem_biUnion.mpr ⟨m, Finset.mem_erase.mpr ⟨hm, Finset.mem_univ m⟩, him⟩)
          rw [Pi.smul_apply, smul_eq_mul, charVec_of_notMem hi₀m, mul_zero]
        · exact fun hnot ↦ absurd (Finset.mem_univ ℓ) hnot
      have hxi₀ : 0 ≤ (∑ m : ι, a m • charVec (F m)) i₀ := nonneg_of_mem_stdSimplexVec hx i₀
      rw [heval] at hxi₀
      have hmul := mul_nonneg hxi₀ hpos.le
      rwa [mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one] at hmul
    have ha_sum : ∑ ℓ : ι, a ℓ = 1 := by
      calc
        ∑ ℓ : ι, a ℓ = ∑ ℓ : ι, a ℓ * ∑ i : V, charVec (F ℓ) i :=
          Finset.sum_congr rfl fun ℓ _ ↦ by rw [sum_charVec (hne ℓ), mul_one]
        _ = ∑ i : V, (∑ ℓ : ι, a ℓ • charVec (F ℓ)) i := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ ↦ by simp [Finset.sum_apply]
        _ = 1 := sum_eq_one_of_mem_stdSimplexVec hx
    exact (convex_convexHull ℝ _).sum_mem (fun ℓ _ ↦ ha_nn ℓ) ha_sum
      fun ℓ _ ↦ subset_convexHull ℝ _ ⟨ℓ, rfl⟩

/-- **Convex-hull / linear-span intersection for characteristic vectors**: for a pairwise disjoint
family `F : ι → Finset V` of nonempty subsets, the convex hull of `{charVec (F ℓ) | ℓ : ι}` equals
`stdSimplexVec V ∩ span {charVec (F ℓ) | ℓ : ι}`. -/
theorem convexHull_range_charVec_eq_stdSimplexVec_inter_span [Finite V] [Finite ι]
    {F : ι → Finset V} (hne : ∀ ℓ, (F ℓ).Nonempty) (hdisj : Pairwise (Disjoint on F)) :
    convexHull ℝ (Set.range fun ℓ ↦ charVec (F ℓ)) =
      stdSimplexVec V ∩ (Submodule.span ℝ (Set.range fun ℓ ↦ charVec (F ℓ)) : Set (V → ℝ)) := by
  classical
  obtain ⟨_⟩ := nonempty_fintype ι
  refine convexHull_range_charVec_eq_stdSimplexVec_inter_span_of_not_subset_biUnion fun ℓ hsub ↦ ?_
  obtain ⟨i₀, hi₀⟩ := hne ℓ
  obtain ⟨m, hm, hi₀m⟩ := Finset.mem_biUnion.mp (hsub hi₀)
  exact Finset.disjoint_left.mp (hdisj (Finset.mem_erase.mp hm).1.symm) hi₀ hi₀m

/-- Support containment for elements in the convex hull of `{charVec (F ℓ) | ℓ : ι}`. -/
theorem suppFinset_subset_biUnion_of_mem_convexHull [Fintype V] [Fintype ι] {F : ι → Finset V}
    {x : V → ℝ} (hx : x ∈ convexHull ℝ (Set.range fun ℓ ↦ charVec (F ℓ))) :
    suppFinset x ⊆ Finset.univ.biUnion F := by
  rw [convexHull_range_eq_setOf_stdSimplexVec_sum] at hx
  obtain ⟨y, _, rfl⟩ := hx
  intro i hi
  by_contra hnot
  refine mem_suppFinset_iff.mp hi ?_
  rw [Finset.sum_apply]
  refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
  have hiℓ : i ∉ F ℓ := fun h ↦ hnot (Finset.mem_biUnion.mpr ⟨ℓ, Finset.mem_univ ℓ, h⟩)
  rw [Pi.smul_apply, smul_eq_mul, charVec_of_notMem hiℓ, mul_zero]

/-- **Relative-interior support criterion for barycentric coordinates**: for a pairwise disjoint
family `F : ι → Finset V` of nonempty sets and `x` in the convex hull of `{charVec (F ℓ) | ℓ : ι}`,
`baryCoords F x ∈ simplexRelInt Finset.univ` holds if and only if
`suppFinset x = Finset.univ.biUnion F`. -/
theorem baryCoords_mem_simplexRelInt_univ_iff [Fintype V] [Fintype ι] {F : ι → Finset V}
    (hne : ∀ ℓ, (F ℓ).Nonempty) (hdisj : Pairwise (Disjoint on F)) {x : V → ℝ}
    (hx : x ∈ convexHull ℝ (Set.range fun ℓ ↦ charVec (F ℓ))) :
    baryCoords F x ∈ simplexRelInt (Finset.univ : Finset ι) ↔
      suppFinset x = Finset.univ.biUnion F := by
  have hy : baryCoords F x ∈ stdSimplexVec ι := baryCoords_mem_stdSimplexVec hne hdisj hx
  have hxs : x ∈ stdSimplexVec V :=
    (convexHull_range_charVec_eq_stdSimplexVec_inter_span hne hdisj ▸ hx).1
  rw [mem_simplexRelInt_univ_iff, and_iff_right hy]
  constructor
  · intro hpos
    refine Finset.Subset.antisymm (suppFinset_subset_biUnion_of_mem_convexHull hx) fun i hi ↦ ?_
    obtain ⟨ℓ, _, hiℓ⟩ := Finset.mem_biUnion.mp hi
    rw [mem_suppFinset_iff_pos_of_mem_stdSimplexVec hxs,
      apply_eq_baryCoords_div_card hdisj hx hiℓ]
    exact div_pos (hpos ℓ) (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i, hiℓ⟩))
  · intro hsupp ℓ
    obtain ⟨i, hiℓ⟩ := hne ℓ
    have hisupp : i ∈ suppFinset x :=
      hsupp.symm ▸ Finset.mem_biUnion.mpr ⟨ℓ, Finset.mem_univ ℓ, hiℓ⟩
    have hxi : 0 < x i := (mem_suppFinset_iff_pos_of_mem_stdSimplexVec hxs).mp hisupp
    rw [apply_eq_baryCoords_div_card hdisj hx hiℓ] at hxi
    exact (div_pos_iff_of_pos_right (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i, hiℓ⟩))).mp hxi

end WithFiniteV

end BaryCoordsConvexHull

/-! ### 2. Support Partitions Separating Distinct Values -/

section SeparatesValuesFinpartition

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A finite partition `P` of `suppFinset x` separates distinct values of `x` if unequal coordinates
on `suppFinset x` always lie in distinct parts of `P`. -/
def SeparatesValues (x : V → ℝ) (P : Finpartition (suppFinset x)) : Prop :=
  ∀ ⦃i⦄, i ∈ suppFinset x → ∀ ⦃j⦄, j ∈ suppFinset x → x i ≠ x j → P.part i ≠ P.part j

theorem separatesValues_def (x : V → ℝ) (P : Finpartition (suppFinset x)) :
    SeparatesValues x P ↔
      ∀ ⦃i⦄, i ∈ suppFinset x → ∀ ⦃j⦄, j ∈ suppFinset x → x i ≠ x j → P.part i ≠ P.part j :=
  Iff.rfl

/-- A partition `P` of `suppFinset x` separates distinct values of `x` if and only if `P` refines
`inducedPartition x`. -/
@[simp, grind =]
theorem separatesValues_iff_le_inducedPartition {x : V → ℝ} {P : Finpartition (suppFinset x)} :
    SeparatesValues x P ↔ P ≤ inducedPartition x := by
  rw [separatesValues_def, Finpartition.le_iff_forall_part_subset]
  constructor
  · intro h i j hj
    have hi : i ∈ suppFinset x := P.part_nonempty.mp ⟨j, hj⟩
    have hjsupp : j ∈ suppFinset x := P.part_subset i hj
    have hpart : P.part j = P.part i := P.part_eq_of_mem (P.part_mem.mpr hi) hj
    have heq : x i = x j := by_contra fun hne ↦ h hi hjsupp hne hpart.symm
    exact mem_part_inducedPartition_iff.mpr ⟨hi, hjsupp, heq⟩
  · intro hle i hi j _ hne hpart
    have hj : j ∈ P.part i := P.mem_part_of_part_eq_part hi hpart
    exact hne (eq_of_mem_part_inducedPartition (hle i hj))

/-- Characterization of `SeparatesValues x P` by constancy of `x` on every part `B ∈ P.parts`. -/
theorem separatesValues_iff_forall_mem_parts_eq {x : V → ℝ} {P : Finpartition (suppFinset x)} :
    SeparatesValues x P ↔ ∀ B ∈ P.parts, ∀ i ∈ B, ∀ j ∈ B, x i = x j := by
  rw [separatesValues_def]
  constructor
  · intro h B hB i hi j hj
    by_contra hne
    exact h (P.le hB hi) (P.le hB hj) hne
      ((P.part_eq_of_mem hB hi).trans (P.part_eq_of_mem hB hj).symm)
  · intro h i hi j hj hne hpart
    exact hne (h (P.part i) (P.part_mem.mpr hi) i (P.mem_part hi) j (hpart ▸ P.mem_part hj))

end SeparatesValuesFinpartition

section SeparatesDistinctValuesIndexed

/-- Predicate asserting that an indexed family `F : ι → Finset V` assigns distinct support values of
`x` to distinct indices (i.e. no `F ℓ` contains two support vertices with unequal coordinates). -/
def SeparatesDistinctValues {V ι : Type*} [Fintype V] (x : V → ℝ) (F : ι → Finset V) : Prop :=
  ∀ ⦃i⦄, i ∈ suppFinset x → ∀ ⦃j⦄, j ∈ suppFinset x → x i ≠ x j → ∀ ℓ, ¬ (i ∈ F ℓ ∧ j ∈ F ℓ)

theorem separatesDistinctValues_def {V ι : Type*} [Fintype V] (x : V → ℝ) (F : ι → Finset V) :
    SeparatesDistinctValues x F ↔
      ∀ ⦃i⦄, i ∈ suppFinset x → ∀ ⦃j⦄, j ∈ suppFinset x → x i ≠ x j →
        ∀ ℓ, ¬ (i ∈ F ℓ ∧ j ∈ F ℓ) := Iff.rfl

@[simp, grind =]
theorem separatesDistinctValues_iff {V ι : Type*} [Fintype V] {x : V → ℝ} {F : ι → Finset V} :
    SeparatesDistinctValues x F ↔
      ∀ ⦃i⦄, i ∈ suppFinset x → ∀ ⦃j⦄, j ∈ suppFinset x → x i ≠ x j →
        ∀ ℓ, ¬ (i ∈ F ℓ ∧ j ∈ F ℓ) := Iff.rfl

/-- If `x` lies in the linear span of `{charVec (F ℓ) | ℓ : ι}` for pairwise disjoint `F`, then `F`
separates distinct values of `x`. -/
theorem separatesDistinctValues_of_mem_span_charVec {V ι : Type*} [Fintype V] [DecidableEq V]
    [Finite ι] {x : V → ℝ} {F : ι → Finset V} (hdisj : Pairwise (Disjoint on F))
    (hx : x ∈ Submodule.span ℝ (Set.range fun ℓ ↦ charVec (F ℓ))) :
    SeparatesDistinctValues x F := by
  rintro i _ j _ hne ℓ ⟨hi, hj⟩
  apply hne
  rw [apply_eq_baryCoords_div_card_of_mem_span hdisj hx hi,
    apply_eq_baryCoords_div_card_of_mem_span hdisj hx hj]

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]

/-- Predicate asserting that an indexed family `F : ι → Finset V` consists of nonempty, pairwise
disjoint subsets whose union equals `suppFinset x`. -/
def IsSupportPartition (x : V → ℝ) (F : ι → Finset V) : Prop :=
  (∀ ℓ, (F ℓ).Nonempty) ∧ Pairwise (Disjoint on F) ∧ Finset.univ.biUnion F = suppFinset x

theorem isSupportPartition_def (x : V → ℝ) (F : ι → Finset V) :
    IsSupportPartition x F ↔
      (∀ ℓ, (F ℓ).Nonempty) ∧ Pairwise (Disjoint on F) ∧ Finset.univ.biUnion F = suppFinset x :=
  Iff.rfl

@[simp, grind =]
theorem isSupportPartition_iff {x : V → ℝ} {F : ι → Finset V} :
    IsSupportPartition x F ↔
      (∀ ℓ, (F ℓ).Nonempty) ∧ Pairwise (Disjoint on F) ∧ Finset.univ.biUnion F = suppFinset x :=
  Iff.rfl

theorem IsSupportPartition.nonempty {x : V → ℝ} {F : ι → Finset V} (h : IsSupportPartition x F)
    (ℓ : ι) : (F ℓ).Nonempty := h.1 ℓ

theorem IsSupportPartition.pairwise_disjoint {x : V → ℝ} {F : ι → Finset V}
    (h : IsSupportPartition x F) : Pairwise (Disjoint on F) := h.2.1

theorem IsSupportPartition.biUnion_eq {x : V → ℝ} {F : ι → Finset V}
    (h : IsSupportPartition x F) : Finset.univ.biUnion F = suppFinset x := h.2.2

theorem IsSupportPartition.subset_suppFinset {x : V → ℝ} {F : ι → Finset V}
    (h : IsSupportPartition x F) (ℓ : ι) : F ℓ ⊆ suppFinset x :=
  fun _ hi ↦ h.biUnion_eq ▸ Finset.mem_biUnion.mpr ⟨ℓ, Finset.mem_univ ℓ, hi⟩

theorem IsSupportPartition.exists_mem {x : V → ℝ} {F : ι → Finset V}
    (h : IsSupportPartition x F) {i : V} (hi : i ∈ suppFinset x) : ∃ ℓ, i ∈ F ℓ := by
  obtain ⟨ℓ, _, hiℓ⟩ := Finset.mem_biUnion.mp (h.biUnion_eq.symm ▸ hi)
  exact ⟨ℓ, hiℓ⟩

/-- On a support partition `F`, `SeparatesDistinctValues x F` holds if and only if `x` is constant
on each `F ℓ`. -/
theorem IsSupportPartition.separatesDistinctValues_iff {x : V → ℝ} {F : ι → Finset V}
    (hpart : IsSupportPartition x F) :
    SeparatesDistinctValues x F ↔ ∀ ℓ, ∀ i ∈ F ℓ, ∀ j ∈ F ℓ, x i = x j := by
  rw [separatesDistinctValues_def]
  constructor
  · intro h ℓ i hi j hj
    by_contra hne
    exact h (hpart.subset_suppFinset ℓ hi) (hpart.subset_suppFinset ℓ hj) hne ℓ ⟨hi, hj⟩
  · rintro h i _ j _ hne ℓ ⟨hi, hj⟩
    exact hne (h ℓ i hi j hj)

/-- If `x` lies in the convex hull of `{charVec (F ℓ) | ℓ : ι}` for nonempty pairwise disjoint `F`
and `baryCoords F x ∈ simplexRelInt Finset.univ`, then `IsSupportPartition x F` holds. -/
theorem isSupportPartition_of_baryCoords_mem_simplexRelInt_univ {x : V → ℝ} {F : ι → Finset V}
    (hne : ∀ ℓ, (F ℓ).Nonempty) (hdisj : Pairwise (Disjoint on F))
    (hx : x ∈ convexHull ℝ (Set.range fun ℓ ↦ charVec (F ℓ)))
    (hy : baryCoords F x ∈ simplexRelInt (Finset.univ : Finset ι)) :
    IsSupportPartition x F :=
  ⟨hne, hdisj, ((baryCoords_mem_simplexRelInt_univ_iff hne hdisj hx).mp hy).symm⟩

/-- The `Finpartition (suppFinset x)` associated with an indexed support partition `F`. -/
@[expose] def IsSupportPartition.toFinpartition {x : V → ℝ} {F : ι → Finset V}
    (hpart : IsSupportPartition x F) : Finpartition (suppFinset x) where
  parts := Finset.univ.image F
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    rintro A hA B hB hAB
    obtain ⟨ℓ, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hA)
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hB)
    exact hpart.pairwise_disjoint fun h ↦ hAB (congrArg F h)
  sup_parts := by
    rw [Finset.sup_image, Function.id_comp, Finset.sup_eq_biUnion, hpart.biUnion_eq]
  bot_notMem h := by
    obtain ⟨ℓ, _, h0⟩ := Finset.mem_image.mp h
    exact (hpart.nonempty ℓ).ne_empty h0

/-- `hpart.toFinpartition` separates values of `x` if and only if `F` does. -/
theorem IsSupportPartition.separatesValues_toFinpartition_iff {x : V → ℝ} {F : ι → Finset V}
    (hpart : IsSupportPartition x F) :
    SeparatesValues x hpart.toFinpartition ↔ SeparatesDistinctValues x F := by
  rw [separatesValues_iff_forall_mem_parts_eq, hpart.separatesDistinctValues_iff]
  change (∀ B ∈ Finset.univ.image F, ∀ i ∈ B, ∀ j ∈ B, x i = x j) ↔ _
  simp

/-- Viewing a `Finpartition (suppFinset x)` as an indexed family `Subtype.val : ↥P.parts → Finset V`
yields an `IsSupportPartition x`. -/
theorem isSupportPartition_subtype_val (x : V → ℝ) (P : Finpartition (suppFinset x)) :
    IsSupportPartition x (Subtype.val : ↥P.parts → Finset V) := by
  refine ⟨fun B ↦ P.nonempty_of_mem_parts B.2,
    fun A B hAB ↦ P.disjoint A.2 B.2 (Subtype.coe_injective.ne hAB), ?_⟩
  ext i
  conv_rhs => rw [← P.biUnion_parts]
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Subtype.exists, id_eq, exists_prop]

/-- `Subtype.val : ↥P.parts → Finset V` satisfies `SeparatesDistinctValues x` if and only if `P`
satisfies `SeparatesValues x`. -/
theorem separatesDistinctValues_subtype_val_iff {x : V → ℝ} {P : Finpartition (suppFinset x)} :
    SeparatesDistinctValues x (Subtype.val : ↥P.parts → Finset V) ↔ SeparatesValues x P := by
  rw [(isSupportPartition_subtype_val x P).separatesDistinctValues_iff,
    separatesValues_iff_forall_mem_parts_eq]
  exact Subtype.forall

/-- If `F` partitions `suppFinset x` and separates distinct values of `x`, then `x` equals the
barycentric combination `∑ ℓ, baryCoords F x ℓ • charVec (F ℓ)`. -/
theorem sum_baryCoords_smul_charVec_of_separatesDistinctValues {x : V → ℝ} {F : ι → Finset V}
    (hpart : IsSupportPartition x F) (hsep : SeparatesDistinctValues x F) :
    ∑ ℓ : ι, baryCoords F x ℓ • charVec (F ℓ) = x := by
  have hconst := hpart.separatesDistinctValues_iff.mp hsep
  ext i
  rw [Finset.sum_apply]
  by_cases hi : i ∈ suppFinset x
  · obtain ⟨ℓ₀, hiℓ₀⟩ := hpart.exists_mem hi
    have hpos : ((F ℓ₀).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨i, hiℓ₀⟩).ne'
    have hbary : baryCoords F x ℓ₀ = ((F ℓ₀).card : ℝ) * x i := by
      rw [baryCoords_apply, Finset.sum_congr rfl fun j hj ↦ hconst ℓ₀ j hj i hiℓ₀,
        Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_eq_single ℓ₀]
    · rw [Pi.smul_apply, smul_eq_mul, hbary, charVec_of_mem hiℓ₀, mul_right_comm,
        mul_inv_cancel₀ hpos, one_mul]
    · intro ℓ _ hℓ
      rw [Pi.smul_apply, smul_eq_mul,
        charVec_of_notMem (Finset.disjoint_left.mp (hpart.pairwise_disjoint hℓ.symm) hiℓ₀),
        mul_zero]
    · exact fun hnot ↦ absurd (Finset.mem_univ ℓ₀) hnot
  · rw [notMem_suppFinset_iff.mp hi]
    refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
    have hiℓ : i ∉ F ℓ := fun h ↦ hi (hpart.subset_suppFinset ℓ h)
    rw [Pi.smul_apply, smul_eq_mul, charVec_of_notMem hiℓ, mul_zero]

/-- If `F` partitions `suppFinset x` and separates distinct values of `x`, then `x` lies in the
linear span of `{charVec (F ℓ) | ℓ : ι}`. -/
theorem mem_span_charVec_of_separatesDistinctValues {x : V → ℝ} {F : ι → Finset V}
    (hpart : IsSupportPartition x F) (hsep : SeparatesDistinctValues x F) :
    x ∈ Submodule.span ℝ (Set.range fun ℓ ↦ charVec (F ℓ)) :=
  (Submodule.mem_span_range_iff_exists_fun ℝ).mpr
    ⟨baryCoords F x, sum_baryCoords_smul_charVec_of_separatesDistinctValues hpart hsep⟩

/-- If `x ∈ stdSimplexVec V` and `F` is a support partition separating distinct values of `x`, then
`x` lies in `convexHull ℝ (Set.range fun ℓ ↦ charVec (F ℓ))`. -/
theorem mem_convexHull_charVec_of_separatesDistinctValues {x : V → ℝ} (hx : x ∈ stdSimplexVec V)
    {F : ι → Finset V} (hpart : IsSupportPartition x F) (hsep : SeparatesDistinctValues x F) :
    x ∈ convexHull ℝ (Set.range fun ℓ ↦ charVec (F ℓ)) := by
  rw [convexHull_range_charVec_eq_stdSimplexVec_inter_span hpart.nonempty hpart.pairwise_disjoint]
  exact ⟨hx, mem_span_charVec_of_separatesDistinctValues hpart hsep⟩

/-- If `x ∈ stdSimplexVec V` and `F` is a support partition separating distinct values of `x`, then
`baryCoords F x` lies in `simplexRelInt Finset.univ`. -/
theorem baryCoords_mem_simplexRelInt_univ_of_separatesDistinctValues {x : V → ℝ}
    (hx : x ∈ stdSimplexVec V) {F : ι → Finset V} (hpart : IsSupportPartition x F)
    (hsep : SeparatesDistinctValues x F) :
    baryCoords F x ∈ simplexRelInt (Finset.univ : Finset ι) :=
  (baryCoords_mem_simplexRelInt_univ_iff hpart.nonempty hpart.pairwise_disjoint
    (mem_convexHull_charVec_of_separatesDistinctValues hx hpart hsep)).mpr hpart.biUnion_eq.symm

/-- `Finpartition` form of `sum_baryCoords_smul_charVec_of_separatesDistinctValues`. -/
theorem sum_baryCoords_smul_charVec_finpartition {x : V → ℝ} {P : Finpartition (suppFinset x)}
    (hsep : SeparatesValues x P) :
    ∑ B : ↥P.parts, baryCoords (Subtype.val : ↥P.parts → Finset V) x B • charVec B.1 = x :=
  sum_baryCoords_smul_charVec_of_separatesDistinctValues (isSupportPartition_subtype_val x P)
    (separatesDistinctValues_subtype_val_iff.mpr hsep)

/-- `Finpartition` form of `mem_span_charVec_of_separatesDistinctValues`. -/
theorem mem_span_charVec_finpartition {x : V → ℝ} {P : Finpartition (suppFinset x)}
    (hsep : SeparatesValues x P) :
    x ∈ Submodule.span ℝ (Set.range fun B : ↥P.parts ↦ charVec B.1) :=
  mem_span_charVec_of_separatesDistinctValues (isSupportPartition_subtype_val x P)
    (separatesDistinctValues_subtype_val_iff.mpr hsep)

/-- `Finpartition` form of `mem_convexHull_charVec_of_separatesDistinctValues`. -/
theorem mem_convexHull_charVec_finpartition {x : V → ℝ} (hx : x ∈ stdSimplexVec V)
    {P : Finpartition (suppFinset x)} (hsep : SeparatesValues x P) :
    x ∈ convexHull ℝ (Set.range fun B : ↥P.parts ↦ charVec B.1) :=
  mem_convexHull_charVec_of_separatesDistinctValues hx (isSupportPartition_subtype_val x P)
    (separatesDistinctValues_subtype_val_iff.mpr hsep)

/-- `Finpartition` form of `baryCoords_mem_simplexRelInt_univ_of_separatesDistinctValues`. -/
theorem baryCoords_mem_simplexRelInt_univ_finpartition {x : V → ℝ} (hx : x ∈ stdSimplexVec V)
    {P : Finpartition (suppFinset x)} (hsep : SeparatesValues x P) :
    baryCoords (Subtype.val : ↥P.parts → Finset V) x ∈
      simplexRelInt (Finset.univ : Finset ↥P.parts) :=
  baryCoords_mem_simplexRelInt_univ_of_separatesDistinctValues hx
    (isSupportPartition_subtype_val x P) (separatesDistinctValues_subtype_val_iff.mpr hsep)

end SeparatesDistinctValuesIndexed

section Enumeration

/-- An **enumeration** of a finite family `ℱ : Finset (Finset V)` is an injective map
`F : ι → Finset V` whose image is `ℱ`. -/
def IsEnumeration {V ι : Type*} [DecidableEq V] [Fintype ι] (ℱ : Finset (Finset V))
    (F : ι → Finset V) : Prop :=
  Function.Injective F ∧ Finset.univ.image F = ℱ

theorem isEnumeration_def {V ι : Type*} [DecidableEq V] [Fintype ι] (ℱ : Finset (Finset V))
    (F : ι → Finset V) :
    IsEnumeration ℱ F ↔ Function.Injective F ∧ Finset.univ.image F = ℱ := Iff.rfl

@[simp, grind =]
theorem isEnumeration_iff {V ι : Type*} [DecidableEq V] [Fintype ι] {ℱ : Finset (Finset V)}
    {F : ι → Finset V} :
    IsEnumeration ℱ F ↔ Function.Injective F ∧ Finset.univ.image F = ℱ := Iff.rfl

/-- Every finite family `ℱ : Finset (Finset V)` admits an enumeration indexed by `Fin ℱ.card`. -/
theorem exists_isEnumeration {V : Type*} [DecidableEq V] (ℱ : Finset (Finset V)) :
    ∃ F : Fin ℱ.card → Finset V, IsEnumeration ℱ F := by
  let e : Fin ℱ.card ≃ ↥(ℱ : Set (Finset V)) := (Finset.equivFin ℱ).symm
  refine ⟨fun k ↦ (e k).1, Subtype.coe_injective.comp e.injective, ?_⟩
  ext S
  rw [Finset.mem_image]
  refine ⟨fun ⟨k, _, hk⟩ ↦ hk ▸ (e k).2, fun hS ↦ ⟨e.symm ⟨S, hS⟩, Finset.mem_univ _, ?_⟩⟩
  simp

section EnumerationAPI

variable {V ι : Type*} [DecidableEq V] [Fintype ι] {ℱ : Finset (Finset V)} {F : ι → Finset V}

theorem IsEnumeration.injective (h : IsEnumeration ℱ F) : Function.Injective F := h.1

theorem IsEnumeration.image_eq (h : IsEnumeration ℱ F) : Finset.univ.image F = ℱ := h.2

theorem IsEnumeration.mem (h : IsEnumeration ℱ F) (ℓ : ι) : F ℓ ∈ ℱ :=
  h.2 ▸ Finset.mem_image_of_mem F (Finset.mem_univ ℓ)

/-- An enumeration of `ℱ` has index cardinality equal to `ℱ.card`. -/
theorem IsEnumeration.card_eq (h : IsEnumeration ℱ F) : Fintype.card ι = ℱ.card := by
  rw [← h.2, Finset.card_image_of_injective _ h.1, Finset.card_univ]

/-- Any enumeration `F` of the parts of a `Finpartition (suppFinset x)` forms an
`IsSupportPartition x F`. -/
theorem IsEnumeration.isSupportPartition [Fintype V] {x : V → ℝ}
    {P : Finpartition (suppFinset x)} (henum : IsEnumeration P.parts F) :
    IsSupportPartition x F := by
  refine ⟨fun ℓ ↦ P.nonempty_of_mem_parts (henum.mem ℓ),
    fun ℓ m hne ↦ P.disjoint (henum.mem ℓ) (henum.mem m) (henum.injective.ne hne), ?_⟩
  ext i
  rw [Finset.mem_biUnion]
  refine ⟨fun ⟨ℓ, _, hi⟩ ↦ P.le (henum.mem ℓ) hi, fun hi ↦ ?_⟩
  obtain ⟨B, hB, hiB⟩ := Finset.mem_biUnion.mp (P.biUnion_parts.symm ▸ hi)
  obtain ⟨ℓ, _, rfl⟩ := Finset.mem_image.mp (henum.2.symm ▸ hB)
  exact ⟨ℓ, Finset.mem_univ ℓ, hiB⟩

/-- An enumeration `F` of the parts of `P : Finpartition (suppFinset x)` satisfies
`SeparatesDistinctValues x F` if and only if `P` satisfies `SeparatesValues x P`. -/
theorem IsEnumeration.separatesDistinctValues_iff [Fintype V] {x : V → ℝ}
    {P : Finpartition (suppFinset x)} (henum : IsEnumeration P.parts F) :
    SeparatesDistinctValues x F ↔ SeparatesValues x P := by
  rw [henum.isSupportPartition.separatesDistinctValues_iff, separatesValues_iff_forall_mem_parts_eq]
  refine ⟨fun h B hB i hi j hj ↦ ?_, fun h ℓ i hi j hj ↦ h (F ℓ) (henum.mem ℓ) i hi j hj⟩
  obtain ⟨ℓ, _, rfl⟩ := Finset.mem_image.mp (henum.2.symm ▸ hB)
  exact h ℓ i hi j hj

end EnumerationAPI

end Enumeration

/-! ### 3. Edge-Density Matrix, Diagonal Size Matrix, and Reduced KKT Theorem -/

section DensityAndDiagMatrices

section DensityMatrix

variable {V ι : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The edge-density matrix `D_{ℓ, m} = G.edgeDensity (F ℓ) (F m)` associated with an indexed
family `F : ι → Finset V` of vertex subsets. -/
@[expose] noncomputable def densityMatrix (F : ι → Finset V) : Matrix ι ι ℝ :=
  Matrix.of fun ℓ m ↦ (G.edgeDensity (F ℓ) (F m) : ℝ)

theorem densityMatrix_def (F : ι → Finset V) :
    densityMatrix G F = Matrix.of fun ℓ m ↦ (G.edgeDensity (F ℓ) (F m) : ℝ) := rfl

@[simp, grind =]
theorem densityMatrix_apply (F : ι → Finset V) (ℓ m : ι) :
    densityMatrix G F ℓ m = (G.edgeDensity (F ℓ) (F m) : ℝ) := rfl

/-- The edge-density matrix `densityMatrix G F` is symmetric. -/
theorem isSymm_densityMatrix (F : ι → Finset V) : (densityMatrix G F).IsSymm := by
  ext ℓ m
  simp [SimpleGraph.edgeDensity_comm]

end DensityMatrix

section PartCardDiag

variable {V ι : Type*} [DecidableEq ι]

/-- The diagonal matrix `Λ = diag(|F ℓ|)` of part cardinalities of an indexed family
`F : ι → Finset V`. -/
@[expose] def partCardDiag (F : ι → Finset V) : Matrix ι ι ℝ :=
  Matrix.diagonal fun ℓ ↦ ((F ℓ).card : ℝ)

theorem partCardDiag_def (F : ι → Finset V) :
    partCardDiag F = Matrix.diagonal fun ℓ ↦ ((F ℓ).card : ℝ) := rfl

@[simp, grind =]
theorem partCardDiag_apply (F : ι → Finset V) (ℓ m : ι) :
    partCardDiag F ℓ m = if ℓ = m then ((F ℓ).card : ℝ) else 0 :=
  Matrix.diagonal_apply _ ℓ m

/-- The diagonal part-cardinality matrix `partCardDiag F` is symmetric. -/
theorem isSymm_partCardDiag (F : ι → Finset V) : (partCardDiag F).IsSymm :=
  Matrix.isSymm_diagonal _

/-- Explicit diagonal inverse of `partCardDiag F` when every `F ℓ` is nonempty. -/
theorem inv_partCardDiag [Fintype ι] {F : ι → Finset V} (hne : ∀ ℓ, (F ℓ).Nonempty) :
    (partCardDiag F)⁻¹ = Matrix.diagonal fun ℓ ↦ (((F ℓ).card : ℝ))⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [partCardDiag_def, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one using 2
  ext ℓ
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (hne ℓ).card_pos.ne')

/-- Symmetry of the reduced program matrix `densityMatrix G F + c • (partCardDiag F)⁻¹`. -/
theorem isSymm_densityMatrix_add_smul_inv_partCardDiag [Fintype ι] (G : SimpleGraph V)
    [DecidableRel G.Adj] (F : ι → Finset V) (c : ℝ) :
    (densityMatrix G F + c • (partCardDiag F)⁻¹).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_nonsing_inv,
    (isSymm_densityMatrix G F).eq, (isSymm_partCardDiag F).eq]

/-- Coordinate formula for `(densityMatrix G F + c • (partCardDiag F)⁻¹) *ᵥ y` when every `F ℓ` is
nonempty. -/
theorem densityMatrix_add_smul_inv_partCardDiag_mulVec_apply [Fintype ι] (G : SimpleGraph V)
    [DecidableRel G.Adj] {F : ι → Finset V} (hne : ∀ ℓ, (F ℓ).Nonempty) (c : ℝ) (y : ι → ℝ)
    (ℓ : ι) :
    ((densityMatrix G F + c • (partCardDiag F)⁻¹) *ᵥ y) ℓ =
      (∑ m : ι, (G.edgeDensity (F ℓ) (F m) : ℝ) * y m) + c * (((F ℓ).card : ℝ))⁻¹ * y ℓ := by
  rw [inv_partCardDiag hne, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
    Matrix.mulVec_diagonal]
  simp only [smul_eq_mul, Matrix.mulVec, dotProduct, densityMatrix_apply]
  ring

end PartCardDiag

end DensityAndDiagMatrices

section EdgeDensitySingletonHelpers

variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The number of interedges from `{i}` to `S` equals `(S.filter (G.Adj i)).card`. -/
theorem card_interedges_singleton_left (i : V) (S : Finset V) :
    (G.interedges {i} S).card = (S.filter (G.Adj i)).card := by
  refine Finset.card_bij (fun p _ ↦ p.2) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
    (fun j hj ↦ ?_)
  · obtain ⟨hi, hjS, hadj⟩ := G.mem_interedges_iff.mp hp
    rw [Finset.mem_singleton.mp hi] at hadj
    exact Finset.mem_filter.mpr ⟨hjS, hadj⟩
  · have h1 := Finset.mem_singleton.mp (G.mem_interedges_iff.mp hp₁).1
    have h2 := Finset.mem_singleton.mp (G.mem_interedges_iff.mp hp₂).1
    exact Prod.ext (h1.trans h2.symm) h
  · obtain ⟨hjS, hadj⟩ := Finset.mem_filter.mp hj
    exact ⟨(i, j), G.mem_interedges_iff.mpr ⟨Finset.mem_singleton_self i, hjS, hadj⟩, rfl⟩

/-- Real-valued edge density `(G.edgeDensity {i} S : ℝ)` equals
`((S.filter (G.Adj i)).card : ℝ) / (S.card : ℝ)`. -/
theorem edgeDensity_singleton_left_real (i : V) (S : Finset V) :
    (G.edgeDensity {i} S : ℝ) = ((S.filter (G.Adj i)).card : ℝ) / (S.card : ℝ) := by
  rw [G.edgeDensity_def, Rat.cast_div, Rat.cast_natCast, Rat.cast_mul, Rat.cast_natCast,
    Rat.cast_natCast, Finset.card_singleton, Nat.cast_one, one_mul,
    card_interedges_singleton_left G]

/-- The degree of a vertex `u` in `G.induce (S : Set V)` equals `(S.filter (G.Adj u.1)).card`. -/
theorem degree_induce_eq_card_filter_adj {S : Finset V} (u : ↥(S : Set V)) :
    (G.induce (S : Set V)).degree u = (S.filter (G.Adj u.1)).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ ↦ w.1) (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun v hv ↦ ?_)
  · simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj] at hw
    exact Finset.mem_filter.mpr ⟨w.2, hw⟩
  · obtain ⟨hvS, hadj⟩ := Finset.mem_filter.mp hv
    exact ⟨⟨v, hvS⟩, ((G.induce (S : Set V)).mem_neighborFinset u ⟨v, hvS⟩).mpr hadj, rfl⟩

/-- Summing singleton-left edge densities `(G.edgeDensity {i} T : ℝ)` over `i ∈ S` equals
`(S.card : ℝ) * (G.edgeDensity S T : ℝ)`. -/
theorem sum_edgeDensity_singleton_eq_card_mul_edgeDensity (S T : Finset V) :
    ∑ i ∈ S, (G.edgeDensity {i} T : ℝ) = (S.card : ℝ) * (G.edgeDensity S T : ℝ) := by
  classical
  have hbi : S.biUnion (fun i ↦ ({i} : Finset V)) = S := by ext j; simp
  have hpd : (S : Set V).PairwiseDisjoint (fun i ↦ ({i} : Finset V)) :=
    fun a _ b _ hab ↦ Finset.disjoint_singleton.mpr hab
  have hcnt : ((G.interedges S T).card : ℝ) = ∑ i ∈ S, ((G.interedges {i} T).card : ℝ) := by
    have h := G.card_interedges_biUnion_left S T (fun i ↦ ({i} : Finset V)) hpd
    rw [hbi] at h
    exact_mod_cast h
  rcases T.eq_empty_or_nonempty with rfl | hTne
  · simp [G.edgeDensity_def]
  · have hTcard : (T.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hTne.card_pos.ne'
    have hmul : (T.card : ℝ) * ∑ i ∈ S, (G.edgeDensity {i} T : ℝ) =
        (T.card : ℝ) * ((S.card : ℝ) * (G.edgeDensity S T : ℝ)) := by
      calc
        (T.card : ℝ) * ∑ i ∈ S, (G.edgeDensity {i} T : ℝ)
            = ∑ i ∈ S, (T.card : ℝ) * (G.edgeDensity {i} T : ℝ) := Finset.mul_sum _ _ _
        _ = ∑ i ∈ S, ((G.interedges {i} T).card : ℝ) :=
              Finset.sum_congr rfl fun i _ ↦ by
                simpa using G.card_mul_card_mul_edgeDensity_real {i} T
        _ = ((G.interedges S T).card : ℝ) := hcnt.symm
        _ = (S.card : ℝ) * (T.card : ℝ) * (G.edgeDensity S T : ℝ) :=
              (G.card_mul_card_mul_edgeDensity_real S T).symm
        _ = (T.card : ℝ) * ((S.card : ℝ) * (G.edgeDensity S T : ℝ)) := by ring
    exact mul_left_cancel₀ hTcard hmul

end EdgeDensitySingletonHelpers

section SeparatingReduction

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Filtering `S` by `G.Adj i` coincides with `G.neighborFinset i ∩ S`. -/
theorem filter_adj_eq_neighborFinset_inter (i : V) (S : Finset V) :
    S.filter (G.Adj i) = G.neighborFinset i ∩ S := by
  ext j
  simp [and_comm]

private lemma adjMatrix_mulVec_charVec_apply (S : Finset V) (i : V) :
    (G.adjMatrix ℝ *ᵥ charVec S) i = (G.edgeDensity {i} S : ℝ) := by
  rw [G.adjMatrix_mulVec_apply, edgeDensity_singleton_left_real G,
    filter_adj_eq_neighborFinset_inter G, div_eq_mul_inv]
  calc
    ∑ j ∈ G.neighborFinset i, charVec S j
        = ∑ j ∈ G.neighborFinset i ∩ S, charVec S j := by
          refine (Finset.sum_subset Finset.inter_subset_left fun j hj hjint ↦ ?_).symm
          exact charVec_of_notMem fun hjS ↦ hjint (Finset.mem_inter.mpr ⟨hj, hjS⟩)
    _ = ∑ _j ∈ G.neighborFinset i ∩ S, (((S.card : ℝ))⁻¹) :=
          Finset.sum_congr rfl fun j hj ↦ charVec_of_mem (Finset.mem_inter.mp hj).2
    _ = ((G.neighborFinset i ∩ S).card : ℝ) * (((S.card : ℝ))⁻¹) := by
          rw [Finset.sum_const, nsmul_eq_mul]

/-- **Adjacency-payoff expansion on the convex hull of characteristic vectors**: if `F` is a
pairwise disjoint family of nonempty subsets and
`x ∈ convexHull ℝ (Set.range fun m ↦ charVec (F m))`, then
`(A x)_i = ∑ m, d_G({i}, F m) y_m` where `y = baryCoords F x`. -/
theorem adjMatrix_mulVec_eq_sum_edgeDensity_baryCoords_of_mem_convexHull {ι : Type*} [Fintype ι]
    {F : ι → Finset V} (hne : ∀ m, (F m).Nonempty) (hdisj : Pairwise (Disjoint on F))
    {x : V → ℝ} (hx : x ∈ convexHull ℝ (Set.range fun m ↦ charVec (F m))) (i : V) :
    (G.adjMatrix ℝ *ᵥ x) i =
      ∑ m : ι, (G.edgeDensity {i} (F m) : ℝ) * baryCoords F x m := by
  have hxsum := sum_baryCoords_smul_charVec hne hdisj hx
  conv_lhs => rw [← hxsum]
  calc
    (G.adjMatrix ℝ *ᵥ ∑ m : ι, baryCoords F x m • charVec (F m)) i
        = ∑ m : ι, baryCoords F x m * (G.adjMatrix ℝ *ᵥ charVec (F m)) i := by
          rw [Matrix.mulVec_sum, Finset.sum_apply]
          exact Finset.sum_congr rfl fun m _ ↦ by
            rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    _ = ∑ m : ι, (G.edgeDensity {i} (F m) : ℝ) * baryCoords F x m :=
          Finset.sum_congr rfl fun m _ ↦ by rw [adjMatrix_mulVec_charVec_apply G, mul_comm]

/-- **Adjacency-payoff expansion along a value-separating support partition**: for `x ∈ Δ(V)` and a
support partition `F` separating distinct values of `x`, `(A x)_i = ∑ m, d_G({i}, F m) y_m` where
`y = baryCoords F x`. -/
theorem adjMatrix_mulVec_eq_sum_edgeDensity_baryCoords {ι : Type*} [Fintype ι]
    {x : V → ℝ} (hx : x ∈ stdSimplexVec V) {F : ι → Finset V}
    (hpart : IsSupportPartition x F) (hsep : SeparatesDistinctValues x F) (i : V) :
    (G.adjMatrix ℝ *ᵥ x) i =
      ∑ m : ι, (G.edgeDensity {i} (F m) : ℝ) * baryCoords F x m :=
  adjMatrix_mulVec_eq_sum_edgeDensity_baryCoords_of_mem_convexHull G hpart.nonempty
    hpart.pairwise_disjoint (mem_convexHull_charVec_of_separatesDistinctValues hx hpart hsep) i

/-- `Finpartition` specialization of `adjMatrix_mulVec_eq_sum_edgeDensity_baryCoords`. -/
theorem adjMatrix_mulVec_eq_sum_edgeDensity_baryCoords_finpartition
    {x : V → ℝ} (hx : x ∈ stdSimplexVec V) {P : Finpartition (suppFinset x)}
    (hsep : SeparatesValues x P) (i : V) :
    (G.adjMatrix ℝ *ᵥ x) i =
      ∑ B : ↥P.parts, (G.edgeDensity {i} B.1 : ℝ) *
        baryCoords (Subtype.val : ↥P.parts → Finset V) x B :=
  adjMatrix_mulVec_eq_sum_edgeDensity_baryCoords G hx (isSupportPartition_subtype_val x P)
    (separatesDistinctValues_subtype_val_iff.mpr hsep) i

/-- **Reduced open-simplex KKT reduction for generalized KKT points**: if `x ∈ gkktSet G c` and
`F` is a support partition separating distinct values of `x`, then `baryCoords F x` is a KKT point
of the reduced open-simplex program with matrix `densityMatrix G F + c • (partCardDiag F)⁻¹`. -/
theorem baryCoords_mem_relIntKKTSet_of_mem_gkktSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c : ℝ} {x : V → ℝ} (hx : x ∈ gkktSet G c) {F : ι → Finset V}
    (hpart : IsSupportPartition x F) (hsep : SeparatesDistinctValues x F) :
    baryCoords F x ∈
      relIntKKTSet (densityMatrix G F + c • (partCardDiag F)⁻¹) (Finset.univ : Finset ι) := by
  obtain ⟨hxs, lam, hlam⟩ := (mem_gkktSet_iff_exists_const G).mp hx
  rw [mem_relIntKKTSet_univ_iff (isSymm_densityMatrix_add_smul_inv_partCardDiag G F c)]
  refine ⟨baryCoords_mem_simplexRelInt_univ_of_separatesDistinctValues hxs hpart hsep, lam,
    fun ℓ ↦ ?_⟩
  have hcard_ne : ((F ℓ).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hpart.nonempty ℓ).card_pos.ne'
  have hsum_lam : ∑ i ∈ F ℓ, (msMatrix G c *ᵥ x) i = ((F ℓ).card : ℝ) * lam := by
    rw [Finset.sum_congr rfl fun i hi ↦ hlam i (hpart.subset_suppFinset ℓ hi), Finset.sum_const,
      nsmul_eq_mul]
  have hsum_exp : ∑ i ∈ F ℓ, (msMatrix G c *ᵥ x) i =
      ((F ℓ).card : ℝ) *
        ((densityMatrix G F + c • (partCardDiag F)⁻¹) *ᵥ baryCoords F x) ℓ := by
    rw [densityMatrix_add_smul_inv_partCardDiag_mulVec_apply G hpart.nonempty]
    calc
      ∑ i ∈ F ℓ, (msMatrix G c *ᵥ x) i
          = (∑ i ∈ F ℓ, (G.adjMatrix ℝ *ᵥ x) i) + c * baryCoords F x ℓ := by
            rw [baryCoords_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ by
              simp [msMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec]
      _ = (∑ m : ι, (∑ i ∈ F ℓ, (G.edgeDensity {i} (F m) : ℝ)) * baryCoords F x m) +
            c * baryCoords F x ℓ := by
            congr 1
            calc
              ∑ i ∈ F ℓ, (G.adjMatrix ℝ *ᵥ x) i
                  = ∑ i ∈ F ℓ, ∑ m : ι, (G.edgeDensity {i} (F m) : ℝ) * baryCoords F x m :=
                    Finset.sum_congr rfl fun i _ ↦
                      adjMatrix_mulVec_eq_sum_edgeDensity_baryCoords G hxs hpart hsep i
              _ = ∑ m : ι, (∑ i ∈ F ℓ, (G.edgeDensity {i} (F m) : ℝ)) * baryCoords F x m := by
                    rw [Finset.sum_comm]
                    exact Finset.sum_congr rfl fun m _ ↦ (Finset.sum_mul _ _ _).symm
      _ = ((F ℓ).card : ℝ) *
            ((∑ m : ι, (G.edgeDensity (F ℓ) (F m) : ℝ) * baryCoords F x m) +
              c * (((F ℓ).card : ℝ))⁻¹ * baryCoords F x ℓ) := by
            simp_rw [sum_edgeDensity_singleton_eq_card_mul_edgeDensity G, mul_add, Finset.mul_sum]
            congr 1
            · exact Finset.sum_congr rfl fun _ _ ↦ by ring
            · rw [← mul_assoc, mul_left_comm ((F ℓ).card : ℝ) c, mul_inv_cancel₀ hcard_ne,
                mul_one]
  exact mul_left_cancel₀ hcard_ne (hsum_exp.symm.trans hsum_lam)

/-- **Reduced open-simplex KKT reduction for KKT points**: if `x ∈ kktSet G c` and `F` is a support
partition separating distinct values of `x`, then `baryCoords F x` is a KKT point of the reduced
open-simplex program with matrix `densityMatrix G F + c • (partCardDiag F)⁻¹`. -/
theorem baryCoords_mem_relIntKKTSet_of_mem_kktSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c : ℝ} {x : V → ℝ} (hx : x ∈ kktSet G c) {F : ι → Finset V}
    (hpart : IsSupportPartition x F) (hsep : SeparatesDistinctValues x F) :
    baryCoords F x ∈
      relIntKKTSet (densityMatrix G F + c • (partCardDiag F)⁻¹) (Finset.univ : Finset ι) :=
  baryCoords_mem_relIntKKTSet_of_mem_gkktSet G (kktSet_subset_gkktSet G c hx) hpart hsep

/-- `Finpartition` specialization of `baryCoords_mem_relIntKKTSet_of_mem_gkktSet`. -/
theorem baryCoords_mem_relIntKKTSet_finpartition_of_mem_gkktSet {c : ℝ} {x : V → ℝ}
    (hx : x ∈ gkktSet G c) {P : Finpartition (suppFinset x)} (hsep : SeparatesValues x P) :
    baryCoords (Subtype.val : ↥P.parts → Finset V) x ∈
      relIntKKTSet
        (densityMatrix G (Subtype.val : ↥P.parts → Finset V) +
          c • (partCardDiag (Subtype.val : ↥P.parts → Finset V))⁻¹)
        (Finset.univ : Finset ↥P.parts) :=
  baryCoords_mem_relIntKKTSet_of_mem_gkktSet G hx (isSupportPartition_subtype_val x P)
    (separatesDistinctValues_subtype_val_iff.mpr hsep)

/-- `Finpartition` specialization of `baryCoords_mem_relIntKKTSet_of_mem_kktSet`. -/
theorem baryCoords_mem_relIntKKTSet_finpartition_of_mem_kktSet {c : ℝ} {x : V → ℝ}
    (hx : x ∈ kktSet G c) {P : Finpartition (suppFinset x)} (hsep : SeparatesValues x P) :
    baryCoords (Subtype.val : ↥P.parts → Finset V) x ∈
      relIntKKTSet
        (densityMatrix G (Subtype.val : ↥P.parts → Finset V) +
          c • (partCardDiag (Subtype.val : ↥P.parts → Finset V))⁻¹)
        (Finset.univ : Finset ↥P.parts) :=
  baryCoords_mem_relIntKKTSet_of_mem_kktSet G hx (isSupportPartition_subtype_val x P)
    (separatesDistinctValues_subtype_val_iff.mpr hsep)

/-- **Enumeration form of the reduced open-simplex KKT theorem**:
if `P : Finpartition (suppFinset x)` separates distinct values of `x`, `F` is an enumeration of
`P.parts`, and `x ∈ gkktSet G c`, then `baryCoords F x` belongs to
`relIntKKTSet (densityMatrix G F + c • (partCardDiag F)⁻¹) Finset.univ`. -/
theorem baryCoords_mem_relIntKKTSet_of_isEnumeration {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c : ℝ} {x : V → ℝ} {P : Finpartition (suppFinset x)} (hsep : SeparatesValues x P)
    {F : ι → Finset V} (henum : IsEnumeration P.parts F) (hx : x ∈ gkktSet G c) :
    baryCoords F x ∈
      relIntKKTSet (densityMatrix G F + c • (partCardDiag F)⁻¹) (Finset.univ : Finset ι) :=
  baryCoords_mem_relIntKKTSet_of_mem_gkktSet G hx henum.isSupportPartition
    (henum.separatesDistinctValues_iff.mpr hsep)

end SeparatingReduction

end Papers.arxiv_2305_08519
