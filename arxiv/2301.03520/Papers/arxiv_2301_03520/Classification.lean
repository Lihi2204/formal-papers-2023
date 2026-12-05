module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. G. Casazza, F. Akrami, "Classifying weak
   phase retrieval", arXiv:2301.03520, https://arxiv.org/abs/2301.03520. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_03520.WeakPhaseBasics
public import Mathlib.Data.List.TFAE

import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Tactic.TFAE

/-!
# Classification of Weak Phase Retrieval and Coordinate Projections

Formalizes Section 6 of Casazza and Akrami (*Classifying weak phase retrieval*,
`arXiv:2301.03520`):
- Orthogonality obstruction for weak phase equality: orthogonal vectors with a shared nonzero
  coordinate cannot weakly have the same phase.
- Complete coordinate-partition classification (`WeakPhasePartition`) of weak phase retrieval, its
  phase-retrieval specialization (`a = ±1` and `I₁ = I₂ = ∅`), and the explicit 3D partition
  examples on `remarkS18Frame`.
- Coordinate subspaces `coordSubspace` and orthogonal coordinate projections `coordProj`,
  preservation of phase retrieval under orthogonal projection, and the 3-way TFAE characterization
  of phase retrieval on all proper coordinate projections.
- The Section 6 corollary discrepancy: falsity of requiring phase retrieval on all subsets
  `J ⊆ Fin n`, counterexamples to disjoint nonzero supports when `J.card < n` (for both `u = v`
  and `u ≠ ±v`), and the sharp repaired corollaries (`I₃ = ∅` when `u ≠ ±v`, and disjoint
  complementary supports when additionally `⟪u, v⟫ = 0` and `u ≠ 0 ∨ v ≠ 0`).
- Existence of `m`-vector families whose coordinate projections onto every `coordSubspace J` are
  simultaneously full spark, via finite subspace-union avoidance
  (`exists_notMem_biUnion_submodules`), and necessity of nonvanishing coordinates.

## Main declarations

- Orthogonality obstruction and partition classification (`Papers.arxiv_2301_03520`):
  `not_weaklySamePhase_of_inner_eq_zero_of_mul_ne_zero`,
  `not_weaklySameSign_or_weaklyOppositeSign_of_inner_eq_zero_of_mul_ne_zero`,
  `WeakPhasePartition`, `weakPhasePartition_def`, `weakPhasePartition_iff`,
  `WeakPhasePartition.weaklySamePhase`, `doesWeakPhaseRetrieval_iff_forall_weakPhasePartition`,
  `doesPhaseRetrieval_iff_forall_weakPhasePartition_phase`,
  `remarkS18_partition_basis_example`, `remarkS18_partition_ratio_example`.
- Coordinate projections and TFAE (`Papers.arxiv_2301_03520`):
  `coordSubspace`, `coordSubspace_def`, `mem_coordSubspace_iff`, `coordSubspace_univ`,
  `coordSubspace_empty`, `coordSubspace_mono`, `orthogonal_coordSubspace`, `finrank_coordSubspace`,
  `orthogonalProjection_preserves_doesPhaseRetrieval`, `coordProj`, `coordProj_def`,
  `coordProj_apply_coord`, `inner_coordProj_left`, `inner_coordProj_right`,
  `coordProj_preserves_doesPhaseRetrieval_of_subset`, `tfae_coordProj_doesPhaseRetrieval`,
  `remarkS18_proj_fails_doesPhaseRetrieval`.
- Section 6 corollary counterexamples and repairs (`Papers.arxiv_2301_03520`):
  `erratum_sec6_cor_all_subsets_false`, `erratum_sec6_cor_counterexample`,
  `forall_coord_ne_zero_of_coordProj`,
  `forall_coord_ne_zero_of_doesWeakPhaseRetrieval_of_coordProj`,
  `exists_disjointSupport_partition_of_inner_eq_zero`.
- Simultaneous full-spark coordinate projections (`Papers.arxiv_2301_03520`):
  `exists_notMem_biUnion_submodules`, `exists_forall_coordProj_isFullSparkFamily`,
  `not_coordProj_fullSpark_of_coord_eq_zero`.

## Source correspondence

Corresponds to `main.tex` Section 6 (lines 445–643):
- `\label{T70}` (lines 452–455): `not_weaklySamePhase_of_inner_eq_zero_of_mul_ne_zero`,
  `not_weaklySameSign_or_weaklyOppositeSign_of_inner_eq_zero_of_mul_ne_zero`.
- `\label{T33}` (lines 462–529): `WeakPhasePartition`, `WeakPhasePartition.weaklySamePhase`,
  `doesWeakPhaseRetrieval_iff_forall_weakPhasePartition`.
- Phase retrieval remark (lines 531–535):
  `doesPhaseRetrieval_iff_forall_weakPhasePartition_phase`.
- Partition examples on `remarkS18Frame` (lines 537–550):
  `remarkS18_partition_basis_example`, `remarkS18_partition_ratio_example`.
- Coordinate projections (lines 553–556): `coordSubspace`, `coordProj`, `coordProj_apply_coord`,
  `inner_coordProj_left`.
- Coordinate-hyperplane TFAE theorem (lines 558–588): `tfae_coordProj_doesPhaseRetrieval`.
- Projection failure remark (lines 590–601): `remarkS18_proj_fails_doesPhaseRetrieval`.
- Section 6 Corollary (lines 603–615): `erratum_sec6_cor_all_subsets_false`,
  `erratum_sec6_cor_counterexample`, `forall_coord_ne_zero_of_coordProj`,
  `forall_coord_ne_zero_of_doesWeakPhaseRetrieval_of_coordProj`,
  `exists_disjointSupport_partition_of_inner_eq_zero`.
- `\label{P3}` and nonvanishing-coordinate remark (lines 620–642):
  `exists_notMem_biUnion_submodules`, `exists_forall_coordProj_isFullSparkFamily`,
  `not_coordProj_fullSpark_of_coord_eq_zero`.

## Formalization Notes

- Section 6 Corollary (lines 603–615): the stated hypothesis "for every `J ⊂ [n]`,
  `{P_J x_i}_{i=1}^{2n-2}` does phase retrieval" cannot hold for `2 ≤ n` at `J = [n]` since
  `2n - 2 < 2n - 1` (`erratum_sec6_cor_all_subsets_false`). Even when restricted to proper subsets
  `J.card < n`, the conclusion of disjoint nonzero supports fails both for `x = y` and for
  non-proportional pairs `x ≠ ±y`, as shown on the orthonormal frame
  `{(1/√2, 1/√2), (1/√2, -1/√2)}` in `ℝ²` with `u = (1, 0), v = (1, 0)` and
  `u = (2, 3), v = (3, 2)` (`erratum_sec6_cor_counterexample`). The sharp conclusions are:
  when `u ≠ ±v`, no coordinate vanishes simultaneously (`I₃ = ∅`,
  `forall_coord_ne_zero_of_doesWeakPhaseRetrieval_of_coordProj`); when additionally `⟪u, v⟫ = 0`
  and `u ≠ 0 ∨ v ≠ 0`, `u` and `v` have complementary disjoint nonzero supports
  (`exists_disjointSupport_partition_of_inner_eq_zero`).
-/

@[expose] public section
noncomputable section

open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2301_03520

/-! ### Orthogonality Obstruction and Partition Classification -/

section PartitionClassification

/-- If two vectors `x, y : EuclideanSpace ℝ (Fin n)` are orthogonal and share a coordinate where
both are nonzero, then they do not weakly have the same phase. -/
theorem not_weaklySamePhase_of_inner_eq_zero_of_mul_ne_zero {n : ℕ}
    {x y : EuclideanSpace ℝ (Fin n)} (hmul : ∃ i : Fin n, x i * y i ≠ 0)
    (horth : ⟪x, y⟫_ℝ = 0) : ¬ WeaklySamePhase x y := by
  intro hwp
  obtain ⟨i, hi⟩ := hmul
  exact hi (disjointSupport_iff_mul_eq_zero.mp
    (disjointSupport_of_weaklySamePhase_of_inner_eq_zero hwp horth) i)

/-- If two vectors `x, y : EuclideanSpace ℝ (Fin n)` are orthogonal and share a coordinate where
both are nonzero, then they neither weakly have the same signs nor weakly have opposite signs. -/
theorem not_weaklySameSign_or_weaklyOppositeSign_of_inner_eq_zero_of_mul_ne_zero {n : ℕ}
    {x y : EuclideanSpace ℝ (Fin n)} (hmul : ∃ i : Fin n, x i * y i ≠ 0)
    (horth : ⟪x, y⟫_ℝ = 0) : ¬ (WeaklySameSign x y ∨ WeaklyOppositeSign x y) := by
  rw [← weaklySamePhase_iff_weaklySameSign_or_weaklyOppositeSign]
  exact not_weaklySamePhase_of_inner_eq_zero_of_mul_ne_zero hmul horth

/-- A pair `x, y : EuclideanSpace ℝ (Fin n)` admits a *weak-phase partition* if there exist
`a ≠ 0` and a five-part partition `I₁, I₂, I₃, I₄, I₅` of `Finset.univ` such that `x ≠ 0, y = 0`
on `I₁`, `x = 0, y ≠ 0` on `I₂`, `x = 0, y = 0` on `I₃`, `x = a * y` on `I₄`, and
`x = (1 / a) * y` on `I₅`. -/
def WeakPhasePartition {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ (a : ℝ) (I₁ I₂ I₃ I₄ I₅ : Finset (Fin n)),
    a ≠ 0 ∧
    I₁ ∪ I₂ ∪ I₃ ∪ I₄ ∪ I₅ = Finset.univ ∧
    Disjoint I₁ I₂ ∧ Disjoint I₁ I₃ ∧ Disjoint I₁ I₄ ∧ Disjoint I₁ I₅ ∧
    Disjoint I₂ I₃ ∧ Disjoint I₂ I₄ ∧ Disjoint I₂ I₅ ∧
    Disjoint I₃ I₄ ∧ Disjoint I₃ I₅ ∧ Disjoint I₄ I₅ ∧
    (∀ i ∈ I₁, x i ≠ 0 ∧ y i = 0) ∧
    (∀ i ∈ I₂, x i = 0 ∧ y i ≠ 0) ∧
    (∀ i ∈ I₃, x i = 0 ∧ y i = 0) ∧
    (∀ i ∈ I₄, x i = a * y i) ∧
    (∀ i ∈ I₅, x i = (1 / a) * y i)

/-- Definitional equation for `WeakPhasePartition`. -/
theorem weakPhasePartition_def {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    WeakPhasePartition x y =
      (∃ (a : ℝ) (I₁ I₂ I₃ I₄ I₅ : Finset (Fin n)),
        a ≠ 0 ∧
        I₁ ∪ I₂ ∪ I₃ ∪ I₄ ∪ I₅ = Finset.univ ∧
        Disjoint I₁ I₂ ∧ Disjoint I₁ I₃ ∧ Disjoint I₁ I₄ ∧ Disjoint I₁ I₅ ∧
        Disjoint I₂ I₃ ∧ Disjoint I₂ I₄ ∧ Disjoint I₂ I₅ ∧
        Disjoint I₃ I₄ ∧ Disjoint I₃ I₅ ∧ Disjoint I₄ I₅ ∧
        (∀ i ∈ I₁, x i ≠ 0 ∧ y i = 0) ∧
        (∀ i ∈ I₂, x i = 0 ∧ y i ≠ 0) ∧
        (∀ i ∈ I₃, x i = 0 ∧ y i = 0) ∧
        (∀ i ∈ I₄, x i = a * y i) ∧
        (∀ i ∈ I₅, x i = (1 / a) * y i)) := rfl

/-- Characterization of `WeakPhasePartition`. -/
@[simp, grind =]
theorem weakPhasePartition_iff {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)} :
    WeakPhasePartition x y ↔
      ∃ (a : ℝ) (I₁ I₂ I₃ I₄ I₅ : Finset (Fin n)),
        a ≠ 0 ∧
        I₁ ∪ I₂ ∪ I₃ ∪ I₄ ∪ I₅ = Finset.univ ∧
        Disjoint I₁ I₂ ∧ Disjoint I₁ I₃ ∧ Disjoint I₁ I₄ ∧ Disjoint I₁ I₅ ∧
        Disjoint I₂ I₃ ∧ Disjoint I₂ I₄ ∧ Disjoint I₂ I₅ ∧
        Disjoint I₃ I₄ ∧ Disjoint I₃ I₅ ∧ Disjoint I₄ I₅ ∧
        (∀ i ∈ I₁, x i ≠ 0 ∧ y i = 0) ∧
        (∀ i ∈ I₂, x i = 0 ∧ y i ≠ 0) ∧
        (∀ i ∈ I₃, x i = 0 ∧ y i = 0) ∧
        (∀ i ∈ I₄, x i = a * y i) ∧
        (∀ i ∈ I₅, x i = (1 / a) * y i) := Iff.rfl

private lemma realSgn_one_div (a : ℝ) : realSgn (1 / a) = realSgn a := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [realSgn_neg ha, realSgn_neg (one_div_neg.mpr ha)]
  · simp
  · rw [realSgn_pos ha, realSgn_pos (one_div_pos.mpr ha)]

/-- Any pair admitting a `WeakPhasePartition` weakly has the same phase (since `a` and `1 / a`
have the same sign). -/
theorem WeakPhasePartition.weaklySamePhase {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (h : WeakPhasePartition x y) : WeaklySamePhase x y := by
  rcases h with ⟨a, I₁, I₂, I₃, I₄, I₅, ha, huniv, _, _, _, _, _, _, _, _, _, _,
    hI₁, hI₂, hI₃, hI₄, hI₅⟩
  refine ⟨realSgn a, abs_realSgn_of_ne_zero ha, fun i hxi hyi ↦ ?_⟩
  have hi : i ∈ I₁ ∪ I₂ ∪ I₃ ∪ I₄ ∪ I₅ := huniv ▸ Finset.mem_univ i
  simp only [Finset.mem_union] at hi
  rcases hi with (((hi₁ | hi₂) | hi₃) | hi₄) | hi₅
  · exact False.elim (hyi (hI₁ i hi₁).2)
  · exact False.elim (hxi (hI₂ i hi₂).1)
  · exact False.elim (hxi (hI₃ i hi₃).1)
  · rw [hI₄ i hi₄, realSgn_mul]
  · rw [hI₅ i hi₅, realSgn_mul, realSgn_one_div a]

/-- **Classification of Weak Phase Retrieval**: a family `x : ι → EuclideanSpace ℝ (Fin n)` does
weak phase retrieval if and only if every pair `u, v` with `|⟪u, x i⟫| = |⟪v, x i⟫|` for all `i`
admits a `WeakPhasePartition u v`. -/
theorem doesWeakPhaseRetrieval_iff_forall_weakPhasePartition {n : ℕ} {ι : Type*}
    (x : ι → EuclideanSpace ℝ (Fin n)) :
    DoesWeakPhaseRetrieval x ↔
      ∀ u v : EuclideanSpace ℝ (Fin n),
        (∀ i, |⟪u, x i⟫_ℝ| = |⟪v, x i⟫_ℝ|) → WeakPhasePartition u v := by
  classical
  refine ⟨fun hwpr u v huv ↦ ?_, fun hpart u v huv ↦ (hpart u v huv).weaklySamePhase⟩
  by_cases heq : u = v
  · refine ⟨1, ∅, ∅, ∅, Finset.univ, ∅, one_ne_zero, ?_, ?_⟩
    · simp
    · simp [heq]
  by_cases hneg : u = -v
  · refine ⟨-1, ∅, ∅, ∅, Finset.univ, ∅, by norm_num, ?_, ?_⟩
    · simp
    · simp [hneg]
  by_cases hnorm : ‖u + v‖ = ‖u - v‖
  · have horth : ⟪u, v⟫_ℝ = 0 := by
      have hsq : ‖u + v‖ ^ 2 = ‖u - v‖ ^ 2 := congrArg (· ^ 2) hnorm
      rw [norm_add_sq_real, norm_sub_sq_real] at hsq
      linarith
    have hdisj : DisjointSupport u v :=
      disjointSupport_of_weaklySamePhase_of_inner_eq_zero (hwpr u v huv) horth
    let I₁ : Finset (Fin n) := Finset.univ.filter fun i ↦ u i ≠ 0 ∧ v i = 0
    let I₂ : Finset (Fin n) := Finset.univ.filter fun i ↦ u i = 0 ∧ v i ≠ 0
    let I₃ : Finset (Fin n) := Finset.univ.filter fun i ↦ u i = 0 ∧ v i = 0
    refine ⟨1, I₁, I₂, I₃, ∅, ∅, one_ne_zero, ?_, ?_⟩
    · ext i
      simp only [Finset.mem_union, Finset.notMem_empty, or_false, Finset.mem_univ, iff_true,
        I₁, I₂, I₃, Finset.mem_filter, true_and]
      rcases disjointSupport_iff.mp hdisj i with hui | hvi
      · by_cases hvi' : v i = 0
        · right; exact ⟨hui, hvi'⟩
        · left; right; exact ⟨hui, hvi'⟩
      · by_cases hui' : u i = 0
        · right; exact ⟨hui', hvi⟩
        · left; left; exact ⟨hui', hvi⟩
    · refine ⟨?_, ?_, by simp, by simp, ?_, by simp, by simp, by simp, by simp, by simp,
        fun i hi ↦ (Finset.mem_filter.mp hi).2, fun i hi ↦ (Finset.mem_filter.mp hi).2,
        fun i hi ↦ (Finset.mem_filter.mp hi).2, by simp, by simp⟩
      · rw [Finset.disjoint_left]; intro i h1 h2
        exact (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
      · rw [Finset.disjoint_left]; intro i h1 h3
        exact (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h3).2.1
      · rw [Finset.disjoint_left]; intro i h2 h3
        exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h3).2.2
  · have hsub_ne : u - v ≠ 0 := sub_ne_zero.mpr heq
    have hadd_ne : u + v ≠ 0 := fun h ↦ hneg (eq_neg_of_add_eq_zero_left h)
    let c : ℝ := ‖u + v‖⁻¹
    let d : ℝ := ‖u - v‖⁻¹
    have hc_pos : 0 < c := inv_pos.mpr (norm_pos_iff.mpr hadd_ne)
    have hd_pos : 0 < d := inv_pos.mpr (norm_pos_iff.mpr hsub_ne)
    have hcd_ne : c ≠ d := fun h ↦ hnorm (inv_injective h)
    let p : EuclideanSpace ℝ (Fin n) := c • (u + v)
    let q : EuclideanSpace ℝ (Fin n) := d • (u - v)
    have hp_norm : ‖p‖ = 1 := norm_smul_inv_norm hadd_ne
    have hq_norm : ‖q‖ = 1 := norm_smul_inv_norm hsub_ne
    let I : Set ι := {i | ⟪u, x i⟫_ℝ = -⟪v, x i⟫_ℝ}
    have hp_orth : ∀ i ∈ I, ⟪p, x i⟫_ℝ = 0 := fun i hi ↦ by
      have hi' : ⟪u, x i⟫_ℝ = -⟪v, x i⟫_ℝ := hi
      rw [inner_smul_left, starRingEnd_apply, star_trivial, inner_add_left, hi',
        neg_add_cancel, mul_zero]
    have hq_orth : ∀ i ∉ I, ⟪q, x i⟫_ℝ = 0 := fun i hi ↦ by
      have hi_eq : ⟪u, x i⟫_ℝ = ⟪v, x i⟫_ℝ := (abs_eq_abs.mp (huv i)).resolve_right hi
      rw [inner_smul_left, starRingEnd_apply, star_trivial, inner_sub_left, hi_eq,
        sub_self, mul_zero]
    have hdisj := disjointSupport_add_sub_of_doesWeakPhaseRetrieval hwpr I
      hp_norm hq_norm hp_orth hq_orth
    let a : ℝ := (d - c) / (c + d)
    have hcd_pos : 0 < c + d := add_pos hc_pos hd_pos
    have hdc_ne : d - c ≠ 0 := sub_ne_zero.mpr hcd_ne.symm
    have ha_ne : a ≠ 0 := div_ne_zero hdc_ne hcd_pos.ne'
    let I₄ : Finset (Fin n) := Finset.univ.filter fun i ↦ (p + q) i = 0
    let I₅ : Finset (Fin n) := Finset.univ.filter fun i ↦ (p + q) i ≠ 0
    refine ⟨a, ∅, ∅, ∅, I₄, I₅, ha_ne, ?_, ?_⟩
    · ext i
      simp only [Finset.mem_union, Finset.notMem_empty, false_or, Finset.mem_univ, iff_true,
        I₄, I₅, Finset.mem_filter, true_and]
      exact em ((p + q) i = 0)
    · refine ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
        ?_, by simp, by simp, by simp, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · rw [Finset.disjoint_left]; intro i h4 h5
        exact (Finset.mem_filter.mp h5).2 (Finset.mem_filter.mp h4).2
      · have hpq : (p + q) i = 0 := (Finset.mem_filter.mp hi).2
        have hcoord : c * (u i + v i) + d * (u i - v i) = 0 := hpq
        change u i = (d - c) / (c + d) * v i
        field_simp [hcd_pos.ne']
        linarith
      · have hpq_ne : (p + q) i ≠ 0 := (Finset.mem_filter.mp hi).2
        have hsub0 : (p - q) i = 0 := (disjointSupport_iff.mp hdisj i).resolve_left hpq_ne
        have hcoord : c * (u i + v i) - d * (u i - v i) = 0 := hsub0
        change u i = 1 / ((d - c) / (c + d)) * v i
        field_simp [hdc_ne]
        linarith

/-- **Phase Retrieval Specialization**: a family `x : ι → EuclideanSpace ℝ (Fin n)` does phase
retrieval if and only if every pair `u, v` with `|⟪u, x i⟫| = |⟪v, x i⟫|` for all `i` admits a
`WeakPhasePartition` with `I₁ = ∅`, `I₂ = ∅`, and `a = 1 ∨ a = -1`. -/
theorem doesPhaseRetrieval_iff_forall_weakPhasePartition_phase {n : ℕ} {ι : Type*}
    (x : ι → EuclideanSpace ℝ (Fin n)) :
    DoesPhaseRetrieval x ↔
      ∀ u v : EuclideanSpace ℝ (Fin n),
        (∀ i, |⟪u, x i⟫_ℝ| = |⟪v, x i⟫_ℝ|) →
        ∃ (a : ℝ) (I₃ I₄ I₅ : Finset (Fin n)),
          (a = 1 ∨ a = -1) ∧
          I₃ ∪ I₄ ∪ I₅ = Finset.univ ∧
          Disjoint I₃ I₄ ∧ Disjoint I₃ I₅ ∧ Disjoint I₄ I₅ ∧
          (∀ i ∈ I₃, u i = 0 ∧ v i = 0) ∧
          (∀ i ∈ I₄, u i = a * v i) ∧
          (∀ i ∈ I₅, u i = (1 / a) * v i) := by
  refine ⟨fun hpr u v huv ↦ ?_, fun hpart u v huv ↦ ?_⟩
  · rcases hpr u v huv with rfl | rfl
    · exact ⟨1, ∅, Finset.univ, ∅, Or.inl rfl, by simp, by simp, by simp, by simp, by simp,
        fun i _ ↦ by simp, by simp⟩
    · exact ⟨-1, ∅, Finset.univ, ∅, Or.inr rfl, by simp, by simp, by simp, by simp, by simp,
        fun i _ ↦ by simp, by simp⟩
  · rcases hpart u v huv with ⟨a, I₃, I₄, I₅, ha, huniv, _, _, _, hI₃, hI₄, hI₅⟩
    have hcoord (i : Fin n) : u i = a * v i := by
      have hi : i ∈ I₃ ∪ I₄ ∪ I₅ := huniv ▸ Finset.mem_univ i
      simp only [Finset.mem_union] at hi
      rcases hi with (hi₃ | hi₄) | hi₅
      · rw [(hI₃ i hi₃).1, (hI₃ i hi₃).2, mul_zero]
      · exact hI₄ i hi₄
      · rw [hI₅ i hi₅]
        rcases ha with rfl | rfl <;> norm_num
    rcases ha with rfl | rfl
    · left; exact PiLp.ext fun i ↦ by simpa using hcoord i
    · right; exact PiLp.ext fun i ↦ by simpa using hcoord i

private lemma inner_remarkS18Frame_coord (u : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, remarkS18Frame 0⟫_ℝ = u 0 + u 1 + u 2 ∧
    ⟪u, remarkS18Frame 1⟫_ℝ = -u 0 + u 1 + u 2 ∧
    ⟪u, remarkS18Frame 2⟫_ℝ = u 0 - u 1 + u 2 ∧
    ⟪u, remarkS18Frame 3⟫_ℝ = u 0 + u 1 - u 2 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply,
    starRingEnd_apply, star_trivial, remarkS18Frame_apply_zero, remarkS18Frame_apply_one,
    remarkS18Frame_apply_two, remarkS18Frame_apply_three]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> ring

/-- Partition example 1 on `remarkS18Frame`: `u = (1, 0, 0)` and `v = (0, 1, 0)` have equal
inner-product magnitudes with `remarkS18Frame` and realize `WeakPhasePartition` with
`I₁ = {0}`, `I₂ = {1}`, `I₃ = {2}`, `I₄ = ∅`, `I₅ = ∅`, `a = 1`. -/
theorem remarkS18_partition_basis_example :
    let u : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    let v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
    (∀ i : Fin 4, |⟪u, remarkS18Frame i⟫_ℝ| = |⟪v, remarkS18Frame i⟫_ℝ|) ∧
      ({0} : Finset (Fin 3)) ∪ {1} ∪ {2} ∪ ∅ ∪ ∅ = Finset.univ ∧
      (∀ i ∈ ({0} : Finset (Fin 3)), u i ≠ 0 ∧ v i = 0) ∧
      (∀ i ∈ ({1} : Finset (Fin 3)), u i = 0 ∧ v i ≠ 0) ∧
      (∀ i ∈ ({2} : Finset (Fin 3)), u i = 0 ∧ v i = 0) ∧
      WeakPhasePartition u v := by
  intro u v
  obtain ⟨hu0, hu1, hu2, hu3⟩ := inner_remarkS18Frame_coord u
  obtain ⟨hv0, hv1, hv2, hv3⟩ := inner_remarkS18Frame_coord v
  have heq : ∀ i : Fin 4, |⟪u, remarkS18Frame i⟫_ℝ| = |⟪v, remarkS18Frame i⟫_ℝ| := fun i ↦ by
    fin_cases i
    · change |⟪u, remarkS18Frame 0⟫_ℝ| = |⟪v, remarkS18Frame 0⟫_ℝ|
      rw [hu0, hv0]; norm_num [u, v]
    · change |⟪u, remarkS18Frame 1⟫_ℝ| = |⟪v, remarkS18Frame 1⟫_ℝ|
      rw [hu1, hv1]; norm_num [u, v]
    · change |⟪u, remarkS18Frame 2⟫_ℝ| = |⟪v, remarkS18Frame 2⟫_ℝ|
      rw [hu2, hv2]; norm_num [u, v]
    · change |⟪u, remarkS18Frame 3⟫_ℝ| = |⟪v, remarkS18Frame 3⟫_ℝ|
      rw [hu3, hv3]; norm_num [u, v]
  have huniv : ({0} : Finset (Fin 3)) ∪ {1} ∪ {2} ∪ ∅ ∪ ∅ = Finset.univ := by decide
  have h1 : ∀ i ∈ ({0} : Finset (Fin 3)), u i ≠ 0 ∧ v i = 0 := by
    intro i hi; rw [Finset.mem_singleton] at hi; subst hi; norm_num [u, v]
  have h2 : ∀ i ∈ ({1} : Finset (Fin 3)), u i = 0 ∧ v i ≠ 0 := by
    intro i hi; rw [Finset.mem_singleton] at hi; subst hi; norm_num [u, v]
  have h3 : ∀ i ∈ ({2} : Finset (Fin 3)), u i = 0 ∧ v i = 0 := by
    intro i hi; rw [Finset.mem_singleton] at hi; subst hi; norm_num [u, v]
  refine ⟨heq, huniv, h1, h2, h3, ?_⟩
  exact ⟨1, {0}, {1}, {2}, ∅, ∅, one_ne_zero, huniv, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    h1, h2, h3, by simp, by simp⟩

/-- Partition example 2 on `remarkS18Frame`: `u = (2, 3, 0)` and `v = (3, 2, 0)` have equal
inner-product magnitudes with `remarkS18Frame` and realize `WeakPhasePartition` with `I₁ = ∅`,
`I₂ = ∅`, `I₃ = {2}`, `I₄ = {0}`, `I₅ = {1}`, `a = 2 / 3`. -/
theorem remarkS18_partition_ratio_example :
    let u : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, 3, 0]
    let v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![3, 2, 0]
    (∀ i : Fin 4, |⟪u, remarkS18Frame i⟫_ℝ| = |⟪v, remarkS18Frame i⟫_ℝ|) ∧
      ∅ ∪ ∅ ∪ ({2} : Finset (Fin 3)) ∪ {0} ∪ {1} = Finset.univ ∧
      (∀ i ∈ ({2} : Finset (Fin 3)), u i = 0 ∧ v i = 0) ∧
      (∀ i ∈ ({0} : Finset (Fin 3)), u i = (2 / 3 : ℝ) * v i) ∧
      (∀ i ∈ ({1} : Finset (Fin 3)), u i = (1 / (2 / 3 : ℝ)) * v i) ∧
      WeakPhasePartition u v := by
  intro u v
  obtain ⟨hu0, hu1, hu2, hu3⟩ := inner_remarkS18Frame_coord u
  obtain ⟨hv0, hv1, hv2, hv3⟩ := inner_remarkS18Frame_coord v
  have heq : ∀ i : Fin 4, |⟪u, remarkS18Frame i⟫_ℝ| = |⟪v, remarkS18Frame i⟫_ℝ| := fun i ↦ by
    fin_cases i
    · change |⟪u, remarkS18Frame 0⟫_ℝ| = |⟪v, remarkS18Frame 0⟫_ℝ|
      rw [hu0, hv0]; norm_num [u, v]
    · change |⟪u, remarkS18Frame 1⟫_ℝ| = |⟪v, remarkS18Frame 1⟫_ℝ|
      rw [hu1, hv1]; norm_num [u, v]
    · change |⟪u, remarkS18Frame 2⟫_ℝ| = |⟪v, remarkS18Frame 2⟫_ℝ|
      rw [hu2, hv2]; norm_num [u, v]
    · change |⟪u, remarkS18Frame 3⟫_ℝ| = |⟪v, remarkS18Frame 3⟫_ℝ|
      rw [hu3, hv3]; norm_num [u, v]
  have huniv : ∅ ∪ ∅ ∪ ({2} : Finset (Fin 3)) ∪ {0} ∪ {1} = Finset.univ := by decide
  have h3 : ∀ i ∈ ({2} : Finset (Fin 3)), u i = 0 ∧ v i = 0 := by
    intro i hi; rw [Finset.mem_singleton] at hi; subst hi; norm_num [u, v]
  have h4 : ∀ i ∈ ({0} : Finset (Fin 3)), u i = (2 / 3 : ℝ) * v i := by
    intro i hi; rw [Finset.mem_singleton] at hi; subst hi; norm_num [u, v]
  have h5 : ∀ i ∈ ({1} : Finset (Fin 3)), u i = (1 / (2 / 3 : ℝ)) * v i := by
    intro i hi; rw [Finset.mem_singleton] at hi; subst hi; norm_num [u, v]
  refine ⟨heq, huniv, h3, h4, h5, ?_⟩
  exact ⟨2 / 3, ∅, ∅, {2}, {0}, {1}, by norm_num, huniv, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by simp, by simp, h3, h4, h5⟩

end PartitionClassification

/-! ### Coordinate Subspaces, Coordinate Projections, and Hyperplane Phase Retrieval -/

section CoordinateProjections

/-- The coordinate subspace `Submodule.span ℝ {e_j | j ∈ J}` of `EuclideanSpace ℝ (Fin n)`. -/
def coordSubspace {n : ℕ} (J : Finset (Fin n)) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℝ ((fun j ↦ EuclideanSpace.basisFun (Fin n) ℝ j) '' (J : Set (Fin n)))

/-- Definitional equation for `coordSubspace`. -/
theorem coordSubspace_def {n : ℕ} (J : Finset (Fin n)) :
    coordSubspace J =
      Submodule.span ℝ ((fun j ↦ EuclideanSpace.basisFun (Fin n) ℝ j) '' (J : Set (Fin n))) :=
  rfl

/-- A vector `x : EuclideanSpace ℝ (Fin n)` belongs to `coordSubspace J` if and only if all of
its coordinates outside `J` vanish. -/
theorem mem_coordSubspace_iff {n : ℕ} {J : Finset (Fin n)} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ coordSubspace J ↔ ∀ j : Fin n, j ∉ J → x j = 0 := by
  constructor
  · intro hx
    rw [coordSubspace_def] at hx
    refine Submodule.span_induction
      (p := fun y _ ↦ ∀ j : Fin n, j ∉ J → y j = 0) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨k, hk, rfl⟩ j hj
      have hne : k ≠ j := fun heq ↦ hj (heq ▸ hk)
      dsimp only
      rw [EuclideanSpace.basisFun_apply]
      change EuclideanSpace.single k (1 : ℝ) j = 0
      simp [hne]
    · intro _ _; rfl
    · intro a b _ _ ha hb j hj
      change a j + b j = 0
      rw [ha j hj, hb j hj, add_zero]
    · intro r a _ ha j hj
      change r * a j = 0
      rw [ha j hj, mul_zero]
  · intro hx
    have hsum : x = ∑ j ∈ J, x j • EuclideanSpace.basisFun (Fin n) ℝ j := by
      have hrepr : ∑ j : Fin n, x j • EuclideanSpace.basisFun (Fin n) ℝ j = x := by
        simpa [EuclideanSpace.basisFun_repr] using
          (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr x
      nth_rw 1 [← hrepr]
      symm
      refine Finset.sum_subset (Finset.subset_univ J) fun j _ hj ↦ ?_
      rw [hx j hj, zero_smul]
    rw [hsum, coordSubspace_def]
    exact Submodule.sum_mem _ fun j hj ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)

/-- `coordSubspace Finset.univ` is the whole space `⊤`. -/
@[simp]
theorem coordSubspace_univ {n : ℕ} :
    coordSubspace (Finset.univ : Finset (Fin n)) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rw [mem_coordSubspace_iff]
  intro j hj
  exact False.elim (hj (Finset.mem_univ j))

/-- `coordSubspace ∅` is the trivial subspace `⊥`. -/
@[simp]
theorem coordSubspace_empty {n : ℕ} :
    coordSubspace (∅ : Finset (Fin n)) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [mem_coordSubspace_iff] at hx
  rw [Submodule.mem_bot]
  exact PiLp.ext fun j ↦ hx j (Finset.notMem_empty j)

/-- Coordinate subspaces are monotone under subset inclusion. -/
theorem coordSubspace_mono {n : ℕ} {J₁ J₂ : Finset (Fin n)} (hJ : J₁ ⊆ J₂) :
    coordSubspace J₁ ≤ coordSubspace J₂ := fun _ hx ↦
  mem_coordSubspace_iff.mpr fun j hj ↦ mem_coordSubspace_iff.mp hx j fun h1 ↦ hj (hJ h1)

/-- The orthogonal complement of `coordSubspace J` is `coordSubspace Jᶜ`. -/
theorem orthogonal_coordSubspace {n : ℕ} (J : Finset (Fin n)) :
    (coordSubspace J)ᗮ = coordSubspace Jᶜ := by
  ext x
  rw [Submodule.mem_orthogonal, mem_coordSubspace_iff]
  refine ⟨fun h j hj ↦ ?_, fun h w hw ↦ ?_⟩
  · have hjJ : j ∈ J := by simpa using hj
    have h0 := h (EuclideanSpace.basisFun (Fin n) ℝ j)
      (by rw [coordSubspace_def]; exact Submodule.subset_span ⟨j, hjJ, rfl⟩)
    rwa [EuclideanSpace.basisFun_inner] at h0
  · rw [PiLp.inner_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : j ∈ J
    · have hxj : x j = 0 := h j (Finset.notMem_compl.mpr hj)
      simp [hxj]
    · have hwj : w j = 0 := mem_coordSubspace_iff.mp hw j hj
      simp [hwj]

/-- The dimension of `coordSubspace J` equals `J.card`. -/
@[simp]
theorem finrank_coordSubspace {n : ℕ} (J : Finset (Fin n)) :
    Module.finrank ℝ (coordSubspace J) = J.card := by
  have hli : LinearIndependent ℝ (fun j : J ↦ EuclideanSpace.basisFun (Fin n) ℝ j) :=
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.linearIndependent.comp
      Subtype.val Subtype.val_injective
  have hrng : Set.range (fun j : J ↦ EuclideanSpace.basisFun (Fin n) ℝ j) =
      (fun j ↦ EuclideanSpace.basisFun (Fin n) ℝ j) '' (J : Set (Fin n)) := by
    ext v; simp
  rw [coordSubspace_def, ← hrng, finrank_span_eq_card hli, Fintype.card_coe]

/-- Orthogonal projection onto any submodule `W` admitting an orthogonal projection preserves
`DoesPhaseRetrieval`. -/
theorem orthogonalProjection_preserves_doesPhaseRetrieval {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (W : Submodule ℝ E) [W.HasOrthogonalProjection]
    {x : ι → E} (hx : DoesPhaseRetrieval x) :
    DoesPhaseRetrieval (fun i ↦ W.orthogonalProjectionOnto (x i)) := by
  intro u v huv
  have huv' : ∀ i, |⟪(u : E), x i⟫_ℝ| = |⟪(v : E), x i⟫_ℝ| := fun i ↦ by
    have hi := huv i
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left] at hi
    exact hi
  rcases hx (u : E) (v : E) huv' with h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Subtype.ext h)

/-- Orthogonal projection of `EuclideanSpace ℝ (Fin n)` onto `coordSubspace J`. -/
def coordProj {n : ℕ} (J : Finset (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] coordSubspace J :=
  (coordSubspace J).orthogonalProjectionOnto

/-- Definitional equation for `coordProj`. -/
theorem coordProj_def {n : ℕ} (J : Finset (Fin n)) :
    coordProj J = (coordSubspace J).orthogonalProjectionOnto := rfl

/-- The coordinates of `coordProj J x` coincide with `x j` on `J` and `0` outside `J`. -/
@[simp, grind =]
theorem coordProj_apply_coord {n : ℕ} (J : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n))
    (j : Fin n) :
    (coordProj J x : EuclideanSpace ℝ (Fin n)) j = if j ∈ J then x j else 0 := by
  let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun k ↦ if k ∈ J then x k else 0
  have hy_mem : y ∈ coordSubspace J := by
    rw [mem_coordSubspace_iff]
    intro k hk
    change (if k ∈ J then x k else 0) = 0
    simp [hk]
  have hy_orth : ∀ w ∈ coordSubspace J, ⟪x - y, w⟫_ℝ = 0 := fun w hw ↦ by
    rw [PiLp.inner_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : k ∈ J
    · have hyk : y k = x k := by change (if k ∈ J then x k else 0) = x k; simp [hk]
      have hdiff : (x - y) k = 0 := by change x k - y k = 0; rw [hyk, sub_self]
      simp [hdiff]
    · have hwk : w k = 0 := mem_coordSubspace_iff.mp hw k hk
      simp [hwk]
  have hstar : (coordSubspace J).starProjection x = y :=
    Submodule.eq_starProjection_of_mem_of_inner_eq_zero hy_mem hy_orth
  have hcoe : (coordProj J x : EuclideanSpace ℝ (Fin n)) = y := by
    rw [coordProj_def, Submodule.coe_orthogonalProjectionOnto_apply, hstar]
  rw [hcoe]

/-- Inner product with `coordProj J w` on the right equals the ambient inner product. -/
@[simp high]
theorem inner_coordProj_left {n : ℕ} (J : Finset (Fin n)) (u : coordSubspace J)
    (w : EuclideanSpace ℝ (Fin n)) :
    ⟪u, coordProj J w⟫_ℝ = ⟪(u : EuclideanSpace ℝ (Fin n)), w⟫_ℝ := by
  rw [coordProj_def]
  exact (coordSubspace J).inner_orthogonalProjectionOnto_eq_of_mem_left u w

/-- Inner product with `coordProj J w` on the left equals the ambient inner product. -/
@[simp high]
theorem inner_coordProj_right {n : ℕ} (J : Finset (Fin n)) (w : EuclideanSpace ℝ (Fin n))
    (v : coordSubspace J) :
    ⟪coordProj J w, v⟫_ℝ = ⟪w, (v : EuclideanSpace ℝ (Fin n))⟫_ℝ := by
  rw [real_inner_comm, inner_coordProj_left, real_inner_comm]

/-- If `J₁ ⊆ J₂` and `fun i ↦ coordProj J₂ (x i)` does phase retrieval, then so does
`fun i ↦ coordProj J₁ (x i)`. -/
theorem coordProj_preserves_doesPhaseRetrieval_of_subset {n : ℕ} {ι : Type*}
    {x : ι → EuclideanSpace ℝ (Fin n)} {J₁ J₂ : Finset (Fin n)} (hJ : J₁ ⊆ J₂)
    (hpr : DoesPhaseRetrieval (fun i ↦ coordProj J₂ (x i))) :
    DoesPhaseRetrieval (fun i ↦ coordProj J₁ (x i)) := by
  intro u v huv
  let u₂ : coordSubspace J₂ := ⟨(u : EuclideanSpace ℝ (Fin n)), coordSubspace_mono hJ u.2⟩
  let v₂ : coordSubspace J₂ := ⟨(v : EuclideanSpace ℝ (Fin n)), coordSubspace_mono hJ v.2⟩
  have huv₂ : ∀ i, |⟪u₂, coordProj J₂ (x i)⟫_ℝ| = |⟪v₂, coordProj J₂ (x i)⟫_ℝ| := fun i ↦ by
    have hi := huv i
    rw [inner_coordProj_left, inner_coordProj_left] at hi
    rw [inner_coordProj_left, inner_coordProj_left]
    exact hi
  rcases hpr u₂ v₂ huv₂ with h | h
  · left; exact Subtype.ext (congrArg (Subtype.val : coordSubspace J₂ → _) h)
  · right; exact Subtype.ext (congrArg (Subtype.val : coordSubspace J₂ → _) h)

/-- **Coordinate-Hyperplane Phase Retrieval Theorem**: for any family
`x : ι → EuclideanSpace ℝ (Fin n)`, the following are equivalent:
1. No pair of nonzero vectors `u ⊥ x '' I` and `v ⊥ x '' Iᶜ` vanishes at a common coordinate;
2. Every `(n - 1)`-coordinate projection `coordProj J ∘ x` does phase retrieval;
3. Every proper coordinate projection `coordProj J ∘ x` (`J.card < n`) does phase retrieval. -/
theorem tfae_coordProj_doesPhaseRetrieval {n : ℕ} {ι : Type*}
    (x : ι → EuclideanSpace ℝ (Fin n)) :
    List.TFAE
      [ ∀ (I : Set ι) (u v : EuclideanSpace ℝ (Fin n)),
          u ≠ 0 → v ≠ 0 → (∀ i ∈ I, ⟪u, x i⟫_ℝ = 0) → (∀ i ∉ I, ⟪v, x i⟫_ℝ = 0) →
            ¬ ∃ j : Fin n,
              ⟪u, EuclideanSpace.basisFun (Fin n) ℝ j⟫_ℝ = 0 ∧
                ⟪v, EuclideanSpace.basisFun (Fin n) ℝ j⟫_ℝ = 0,
        ∀ J : Finset (Fin n), J.card = n - 1 → DoesPhaseRetrieval (fun i ↦ coordProj J (x i)),
        ∀ J : Finset (Fin n), J.card < n → DoesPhaseRetrieval (fun i ↦ coordProj J (x i)) ] := by
  tfae_have 1 → 3 := by
    intro h1 J hJ
    by_contra hnot
    rw [doesPhaseRetrieval_iff_complement_span_eq_top] at hnot
    push Not at hnot
    obtain ⟨I, hI₁, hI₂⟩ := hnot
    have hbot₁ : (Submodule.span ℝ ((fun i ↦ coordProj J (x i)) '' I))ᗮ ≠ ⊥ := fun hbot ↦ by
      apply hI₁
      have hcl : (Submodule.span ℝ ((fun i ↦ coordProj J (x i)) '' I)).topologicalClosure =
          Submodule.span ℝ ((fun i ↦ coordProj J (x i)) '' I) :=
        (Submodule.isClosed_of_finiteDimensional _).submodule_topologicalClosure_eq
      rw [← hcl, ← Submodule.orthogonal_orthogonal_eq_closure, hbot,
        Submodule.bot_orthogonal_eq_top]
    have hbot₂ : (Submodule.span ℝ ((fun i ↦ coordProj J (x i)) '' Iᶜ))ᗮ ≠ ⊥ := fun hbot ↦ by
      apply hI₂
      have hcl : (Submodule.span ℝ ((fun i ↦ coordProj J (x i)) '' Iᶜ)).topologicalClosure =
          Submodule.span ℝ ((fun i ↦ coordProj J (x i)) '' Iᶜ) :=
        (Submodule.isClosed_of_finiteDimensional _).submodule_topologicalClosure_eq
      rw [← hcl, ← Submodule.orthogonal_orthogonal_eq_closure, hbot,
        Submodule.bot_orthogonal_eq_top]
    obtain ⟨u', hu'_mem, hu'_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot₁
    obtain ⟨v', hv'_mem, hv'_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot₂
    let u : EuclideanSpace ℝ (Fin n) := (u' : EuclideanSpace ℝ (Fin n))
    let v : EuclideanSpace ℝ (Fin n) := (v' : EuclideanSpace ℝ (Fin n))
    have hu_ne : u ≠ 0 := fun h ↦ hu'_ne (Subtype.ext h)
    have hv_ne : v ≠ 0 := fun h ↦ hv'_ne (Subtype.ext h)
    have hu_orth : ∀ i ∈ I, ⟪u, x i⟫_ℝ = 0 := fun i hi ↦ by
      have h0 : ⟪coordProj J (x i), u'⟫_ℝ = 0 := hu'_mem _ (Submodule.subset_span ⟨i, hi, rfl⟩)
      rw [real_inner_comm, inner_coordProj_left] at h0
      exact h0
    have hv_orth : ∀ i ∉ I, ⟪v, x i⟫_ℝ = 0 := fun i hi ↦ by
      have h0 : ⟪coordProj J (x i), v'⟫_ℝ = 0 := hv'_mem _ (Submodule.subset_span ⟨i, hi, rfl⟩)
      rw [real_inner_comm, inner_coordProj_left] at h0
      exact h0
    have hJ_ne_univ : J ≠ Finset.univ := fun heq ↦ by
      have hc := congrArg Finset.card heq
      rw [Finset.card_fin] at hc
      omega
    obtain ⟨j, hj⟩ : ∃ j : Fin n, j ∉ J := by
      by_contra hall
      push Not at hall
      exact hJ_ne_univ (Finset.eq_univ_iff_forall.mpr hall)
    have huj : ⟪u, EuclideanSpace.basisFun (Fin n) ℝ j⟫_ℝ = 0 := by
      rw [EuclideanSpace.inner_basisFun_real]
      exact mem_coordSubspace_iff.mp u'.2 j hj
    have hvj : ⟪v, EuclideanSpace.basisFun (Fin n) ℝ j⟫_ℝ = 0 := by
      rw [EuclideanSpace.inner_basisFun_real]
      exact mem_coordSubspace_iff.mp v'.2 j hj
    exact h1 I u v hu_ne hv_ne hu_orth hv_orth ⟨j, huj, hvj⟩
  tfae_have 3 → 2 := by
    intro h3 J hJ
    by_cases hn : n = 0
    · subst hn
      intro u v _
      left
      exact Subtype.ext (Subsingleton.elim (u : EuclideanSpace ℝ (Fin 0)) v)
    · exact h3 J (by omega)
  tfae_have 2 → 1 := by
    intro h2 I u v hu_ne hv_ne hu_orth hv_orth ⟨j, huj, hvj⟩
    rw [EuclideanSpace.inner_basisFun_real] at huj hvj
    let J : Finset (Fin n) := Finset.univ.erase j
    have hJ_card : J.card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
    have hu_mem : u ∈ coordSubspace J := mem_coordSubspace_iff.mpr fun k hk ↦ by
      have hkj : k = j := by
        by_contra hne
        exact hk (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ k⟩)
      exact hkj ▸ huj
    have hv_mem : v ∈ coordSubspace J := mem_coordSubspace_iff.mpr fun k hk ↦ by
      have hkj : k = j := by
        by_contra hne
        exact hk (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ k⟩)
      exact hkj ▸ hvj
    let u' : coordSubspace J := ⟨u, hu_mem⟩
    let v' : coordSubspace J := ⟨v, hv_mem⟩
    have hu'_ne : u' ≠ 0 := fun h ↦ hu_ne (congrArg Subtype.val h)
    have hv'_ne : v' ≠ 0 := fun h ↦ hv_ne (congrArg Subtype.val h)
    have hspan₁ : Submodule.span ℝ ((fun i ↦ coordProj J (x i)) '' I) ≠ ⊤ := fun htop ↦ by
      have horth : u' ∈ (Submodule.span ℝ ((fun i ↦ coordProj J (x i)) '' I))ᗮ := by
        rw [Submodule.mem_orthogonal]
        rintro w hw
        refine Submodule.span_induction (p := fun y _ ↦ ⟪y, u'⟫_ℝ = 0) ?_ (inner_zero_left _)
          (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
          (fun r a _ ha ↦ by rw [inner_smul_left, starRingEnd_apply, star_trivial, ha, mul_zero])
          hw
        rintro _ ⟨i, hi, rfl⟩
        rw [real_inner_comm, inner_coordProj_left]
        exact hu_orth i hi
      rw [htop, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at horth
      exact hu'_ne horth
    have hspan₂ : Submodule.span ℝ ((fun i ↦ coordProj J (x i)) '' Iᶜ) ≠ ⊤ := fun htop ↦ by
      have horth : v' ∈ (Submodule.span ℝ ((fun i ↦ coordProj J (x i)) '' Iᶜ))ᗮ := by
        rw [Submodule.mem_orthogonal]
        rintro w hw
        refine Submodule.span_induction (p := fun y _ ↦ ⟪y, v'⟫_ℝ = 0) ?_ (inner_zero_left _)
          (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
          (fun r a _ ha ↦ by rw [inner_smul_left, starRingEnd_apply, star_trivial, ha, mul_zero])
          hw
        rintro _ ⟨i, hi, rfl⟩
        rw [real_inner_comm, inner_coordProj_left]
        exact hv_orth i hi
      rw [htop, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at horth
      exact hv'_ne horth
    rcases (doesPhaseRetrieval_iff_complement_span_eq_top.mp (h2 J hJ_card)) I with h1 | h2'
    · exact hspan₁ h1
    · exact hspan₂ h2'
  tfae_finish

/-- Necessity witness for the coordinate-projection theorem: `remarkS18Frame` does weak phase
retrieval in `ℝ³`, yet for `J = {1, 2}` (`J.card = 2 < 3`), its coordinate projection fails phase
retrieval, witnessed orthogonally by `u = (0, 1, -1)` (orthogonal to rows `0, 1`) and
`v = (0, 1, 1)` (orthogonal to rows `2, 3`). -/
theorem remarkS18_proj_fails_doesPhaseRetrieval :
    let J : Finset (Fin 3) := {1, 2}
    let u : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, -1]
    let v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 1]
    DoesWeakPhaseRetrieval remarkS18Frame ∧
      J.card = 2 ∧
      (∃ hu : u ∈ coordSubspace J,
        ∃ hv : v ∈ coordSubspace J,
          u ≠ 0 ∧ v ≠ 0 ∧
          (∀ i ∈ ({0, 1} : Set (Fin 4)),
            ⟪(⟨u, hu⟩ : coordSubspace J), coordProj J (remarkS18Frame i)⟫_ℝ = 0) ∧
          (∀ i ∉ ({0, 1} : Set (Fin 4)),
            ⟪(⟨v, hv⟩ : coordSubspace J), coordProj J (remarkS18Frame i)⟫_ℝ = 0)) ∧
      ¬ DoesPhaseRetrieval (fun i ↦ coordProj J (remarkS18Frame i)) := by
  intro J u v
  have hu_mem : u ∈ coordSubspace J := mem_coordSubspace_iff.mpr fun j hj ↦ by
    fin_cases j
    · rfl
    · exact False.elim (hj (by simp [J]))
    · exact False.elim (hj (by simp [J]))
  have hv_mem : v ∈ coordSubspace J := mem_coordSubspace_iff.mpr fun j hj ↦ by
    fin_cases j
    · rfl
    · exact False.elim (hj (by simp [J]))
    · exact False.elim (hj (by simp [J]))
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 1) h0
    norm_num [u] at h1
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 1) h0
    norm_num [v] at h1
  have hu_orth : ∀ i ∈ ({0, 1} : Set (Fin 4)),
      ⟪(⟨u, hu_mem⟩ : coordSubspace J), coordProj J (remarkS18Frame i)⟫_ℝ = 0 := by
    obtain ⟨h0, h1, _, _⟩ := inner_remarkS18Frame_coord u
    intro i hi
    rw [inner_coordProj_left]
    rcases hi with rfl | rfl
    · change ⟪u, remarkS18Frame 0⟫_ℝ = 0; rw [h0]; norm_num [u]
    · change ⟪u, remarkS18Frame 1⟫_ℝ = 0; rw [h1]; norm_num [u]
  have hv_orth : ∀ i ∉ ({0, 1} : Set (Fin 4)),
      ⟪(⟨v, hv_mem⟩ : coordSubspace J), coordProj J (remarkS18Frame i)⟫_ℝ = 0 := by
    obtain ⟨_, _, h2, h3⟩ := inner_remarkS18Frame_coord v
    intro i hi
    rw [inner_coordProj_left]
    fin_cases i
    · exact False.elim (hi (Or.inl rfl))
    · exact False.elim (hi (Or.inr rfl))
    · change ⟪v, remarkS18Frame 2⟫_ℝ = 0; rw [h2]; norm_num [v]
    · change ⟪v, remarkS18Frame 3⟫_ℝ = 0; rw [h3]; norm_num [v]
  refine ⟨doesWeakPhaseRetrieval_remarkS18Frame, by decide,
    ⟨hu_mem, hv_mem, hu_ne, hv_ne, hu_orth, hv_orth⟩, ?_⟩
  intro hpr
  let u' : coordSubspace J := ⟨u, hu_mem⟩
  let v' : coordSubspace J := ⟨v, hv_mem⟩
  have heq : ∀ i : Fin 4,
      |⟪u' + v', coordProj J (remarkS18Frame i)⟫_ℝ| =
        |⟪u' - v', coordProj J (remarkS18Frame i)⟫_ℝ| := fun i ↦ by
    by_cases hi : i ∈ ({0, 1} : Set (Fin 4))
    · rw [inner_add_left, inner_sub_left, hu_orth i hi, zero_add, zero_sub, abs_neg]
    · rw [inner_add_left, inner_sub_left, hv_orth i hi, add_zero, sub_zero]
  rcases hpr (u' + v') (u' - v') heq with h | h
  · have h2v : (2 : ℝ) • v' = 0 := by
      have hsub := congrArg (· - u') h
      simp only [add_sub_cancel_left, sub_sub_cancel_left] at hsub
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp hsub
    have hv'0 : v' = 0 := (smul_eq_zero.mp h2v).resolve_left two_ne_zero
    exact hv_ne (congrArg Subtype.val hv'0)
  · have h2u : (2 : ℝ) • u' = 0 := by
      have hadd := congrArg (· + (u' - v')) h
      simp only [neg_add_cancel] at hadd
      have hsum : u' + v' + (u' - v') = (2 : ℝ) • u' := by
        rw [two_smul]; abel
      rwa [hsum] at hadd
    have hu'0 : u' = 0 := (smul_eq_zero.mp h2u).resolve_left two_ne_zero
    exact hu_ne (congrArg Subtype.val hu'0)

end CoordinateProjections

/-! ### Section 6 Corollary: Counterexamples and Repaired Statements -/

section Section6Corollary

/-- For any `2 ≤ n` and any `(2n - 2)`-element family
`x : Fin (2 * n - 2) → EuclideanSpace ℝ (Fin n)`, it is impossible for `coordProj J ∘ x` to do
phase retrieval for *every* `J : Finset (Fin n)` (since at `J = Finset.univ`,
`coordSubspace Finset.univ = ⊤` and `2 * n - 2 < 2 * n - 1`). -/
theorem erratum_sec6_cor_all_subsets_false {n : ℕ} (hn : 2 ≤ n)
    (x : Fin (2 * n - 2) → EuclideanSpace ℝ (Fin n)) :
    ¬ ∀ J : Finset (Fin n), DoesPhaseRetrieval (fun i ↦ coordProj J (x i)) := by
  intro hall
  have huniv : DoesPhaseRetrieval (fun i ↦ coordProj (Finset.univ : Finset (Fin n)) (x i)) :=
    hall Finset.univ
  have hpr : DoesPhaseRetrieval x := by
    intro u v huv
    let u' : coordSubspace (Finset.univ : Finset (Fin n)) :=
      ⟨u, coordSubspace_univ ▸ Submodule.mem_top⟩
    let v' : coordSubspace (Finset.univ : Finset (Fin n)) :=
      ⟨v, coordSubspace_univ ▸ Submodule.mem_top⟩
    have huv' : ∀ i,
        |⟪u', coordProj (Finset.univ : Finset (Fin n)) (x i)⟫_ℝ| =
          |⟪v', coordProj (Finset.univ : Finset (Fin n)) (x i)⟫_ℝ| := fun i ↦ by
      have hi := huv i
      rw [inner_coordProj_left, inner_coordProj_left]
      exact hi
    rcases huniv u' v' huv' with h | h
    · left; exact congrArg Subtype.val h
    · right; exact congrArg Subtype.val h
  have hcard := card_ge_two_mul_sub_one_of_doesPhaseRetrieval (by omega : 1 ≤ n) hpr
  omega

private lemma prod_finTwo_eq_of_unit_orth_abs_inner_eq
    {u v : EuclideanSpace ℝ (Fin 2)}
    (h0 : |(Real.sqrt 2)⁻¹ * (u 0 + u 1)| = |(Real.sqrt 2)⁻¹ * (v 0 + v 1)|)
    (h1 : |(Real.sqrt 2)⁻¹ * (u 0 - u 1)| = |(Real.sqrt 2)⁻¹ * (v 0 - v 1)|) :
    u 0 * u 1 = v 0 * v 1 := by
  have hs_ne : (Real.sqrt 2)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr two_pos)
  have hs2 : ((Real.sqrt 2)⁻¹) ^ 2 ≠ 0 := pow_ne_zero 2 hs_ne
  have e0 : ((Real.sqrt 2)⁻¹ * (u 0 + u 1)) ^ 2 = ((Real.sqrt 2)⁻¹ * (v 0 + v 1)) ^ 2 := by
    rw [← sq_abs, h0, sq_abs]
  have e1 : ((Real.sqrt 2)⁻¹ * (u 0 - u 1)) ^ 2 = ((Real.sqrt 2)⁻¹ * (v 0 - v 1)) ^ 2 := by
    rw [← sq_abs, h1, sq_abs]
  have hdiff : ((Real.sqrt 2)⁻¹) ^ 2 * (4 * (u 0 * u 1)) =
      ((Real.sqrt 2)⁻¹) ^ 2 * (4 * (v 0 * v 1)) := by
    calc ((Real.sqrt 2)⁻¹) ^ 2 * (4 * (u 0 * u 1))
        = ((Real.sqrt 2)⁻¹ * (u 0 + u 1)) ^ 2 - ((Real.sqrt 2)⁻¹ * (u 0 - u 1)) ^ 2 := by ring
      _ = ((Real.sqrt 2)⁻¹ * (v 0 + v 1)) ^ 2 - ((Real.sqrt 2)⁻¹ * (v 0 - v 1)) ^ 2 := by
        rw [e0, e1]
      _ = ((Real.sqrt 2)⁻¹) ^ 2 * (4 * (v 0 * v 1)) := by ring
  linarith [mul_left_cancel₀ hs2 hdiff]

private lemma weaklySamePhase_finTwo_of_prod_eq {u v : EuclideanSpace ℝ (Fin 2)}
    (hprod : u 0 * u 1 = v 0 * v 1) : WeaklySamePhase u v := by
  rw [weaklySamePhase_iff_exists_mul_pos]
  by_cases hex : ∃ i₀ : Fin 2, u i₀ ≠ 0 ∧ v i₀ ≠ 0
  · obtain ⟨i₀, hui₀, hvi₀⟩ := hex
    have hprod' (i j : Fin 2) : u i * u j = v i * v j ∨ i = j := by
      fin_cases i <;> fin_cases j
      · exact Or.inr rfl
      · exact Or.inl hprod
      · change u 1 * u 0 = v 1 * v 0 ∨ _; exact Or.inl (by rw [mul_comm, hprod, mul_comm])
      · exact Or.inr rfl
    let θ := realSgn (u i₀ * v i₀)
    have hθ_ne : u i₀ * v i₀ ≠ 0 := mul_ne_zero hui₀ hvi₀
    have hθ : θ = 1 ∨ θ = -1 := by
      rcases lt_trichotomy (u i₀ * v i₀) 0 with hlt | heq | hlt
      · right; simp [θ, hlt]
      · exact False.elim (hθ_ne heq)
      · left; simp [θ, hlt]
    refine ⟨θ, hθ, fun i hui hvi ↦ ?_⟩
    by_cases hi : i = i₀
    · subst hi
      rcases lt_trichotomy (u i * v i) 0 with hlt | heq | hlt
      · have hθm : θ = -1 := by simp [θ, hlt]
        rw [hθm]; linarith
      · exact False.elim (hθ_ne heq)
      · have hθ1 : θ = 1 := by simp [θ, hlt]
        rw [hθ1]; linarith
    · have hpair : u i₀ * u i = v i₀ * v i := (hprod' i₀ i).resolve_right (Ne.symm hi)
      have hmul_pos : 0 < (u i₀ * v i₀) * (u i * v i) := by
        have heq : (u i₀ * v i₀) * (u i * v i) = (u i₀ * u i) ^ 2 := by
          calc (u i₀ * v i₀) * (u i * v i) = (u i₀ * u i) * (v i₀ * v i) := by ring
            _ = (u i₀ * u i) * (u i₀ * u i) := by rw [hpair]
            _ = (u i₀ * u i) ^ 2 := by ring
        rw [heq]
        exact sq_pos_of_ne_zero (mul_ne_zero hui₀ hui)
      rcases hθ with h1 | hm1
      · have hpos0 : 0 < u i₀ * v i₀ := by
          by_contra hle
          have hlt : u i₀ * v i₀ < 0 := lt_of_le_of_ne (not_lt.mp hle) hθ_ne
          have hθm : θ = -1 := by simp [θ, hlt]
          linarith
        rw [h1, one_mul]
        exact pos_of_mul_pos_right hmul_pos hpos0.le
      · have hneg0 : u i₀ * v i₀ < 0 := by
          by_contra hle
          have hpos : 0 < u i₀ * v i₀ := lt_of_le_of_ne (not_lt.mp hle) hθ_ne.symm
          have hθ1 : θ = 1 := by simp [θ, hpos]
          linarith
        rw [hm1, neg_one_mul, neg_pos]
        exact neg_of_mul_pos_right hmul_pos hneg0.le
  · push Not at hex
    exact ⟨1, Or.inl rfl, fun i hui hvi ↦ False.elim (hvi (hex i hui))⟩

/-- Counterexample to the disjoint-support conclusion of the Section 6 Corollary even under the
repaired hypothesis `J.card < n`: in `ℝ²`, the orthonormal frame
`x₀ = (1/√2, 1/√2), x₁ = (1/√2, -1/√2)` does weak phase retrieval and every proper coordinate
projection `coordProj J ∘ x` (`J.card < 2`) does phase retrieval, yet both `u = v = (1, 0)` and
`u = (2, 3), v = (3, 2)` (with `u ≠ ±v`) satisfy `|⟪u, x i⟫| = |⟪v, x i⟫|` without disjoint
nonzero supports. -/
theorem erratum_sec6_cor_counterexample :
    let s : ℝ := (Real.sqrt 2)⁻¹
    let x : Fin (2 * 2 - 2) → EuclideanSpace ℝ (Fin 2)
      | 0 => WithLp.toLp 2 ![s, s]
      | 1 => WithLp.toLp 2 ![s, -s]
    let u₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let v₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let u₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 3]
    let v₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 2]
    FiniteFrame.IsFrame ℝ x ∧
      (∀ i, ‖x i‖ = 1) ∧
      DoesWeakPhaseRetrieval x ∧
      (∀ J : Finset (Fin 2), J.card < 2 → DoesPhaseRetrieval (fun i ↦ coordProj J (x i))) ∧
      (u₁ = v₁ ∧ u₁ ≠ 0 ∧ (∀ i, |⟪u₁, x i⟫_ℝ| = |⟪v₁, x i⟫_ℝ|) ∧
        ¬ ∃ J : Finset (Fin 2),
          (∀ j ∈ J, u₁ j ≠ 0 ∧ v₁ j = 0) ∧ (∀ j ∉ J, u₁ j = 0 ∧ v₁ j ≠ 0)) ∧
      (u₂ ≠ v₂ ∧ u₂ ≠ -v₂ ∧ (∀ i, |⟪u₂, x i⟫_ℝ| = |⟪v₂, x i⟫_ℝ|) ∧
        ¬ ∃ J : Finset (Fin 2),
          (∀ j ∈ J, u₂ j ≠ 0 ∧ v₂ j = 0) ∧ (∀ j ∉ J, u₂ j = 0 ∧ v₂ j ≠ 0)) := by
  intro s x u₁ v₁ u₂ v₂
  have hs_sq : s * s = 2⁻¹ := by
    rw [← sq, inv_pow, Real.sq_sqrt zero_le_two]
  have hs_ne : s ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr two_pos)
  have hinner (w : EuclideanSpace ℝ (Fin 2)) :
      ⟪w, x 0⟫_ℝ = s * (w 0 + w 1) ∧ ⟪w, x 1⟫_ℝ = s * (w 0 - w 1) := by
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
      starRingEnd_apply, star_trivial]
    have hx00 : x 0 0 = s := rfl
    have hx01 : x 0 1 = s := rfl
    have hx10 : x 1 0 = s := rfl
    have hx11 : x 1 1 = -s := rfl
    refine ⟨?_, ?_⟩
    · change x 0 0 * w 0 + x 0 1 * w 1 = _; rw [hx00, hx01]; ring
    · change x 1 0 * w 0 + x 1 1 * w 1 = _; rw [hx10, hx11]; ring
  have hparseval : FiniteFrame.IsParseval ℝ x := by
    rw [FiniteFrame.isParseval_iff]
    intro w
    have hx0 : ⟪x 0, w⟫_ℝ = s * (w 0 + w 1) := by
      rw [real_inner_comm]; exact (hinner w).1
    have hx1 : ⟪x 1, w⟫_ℝ = s * (w 0 - w 1) := by
      rw [real_inner_comm]; exact (hinner w).2
    rw [Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    change ⟪x 0, w⟫_ℝ ^ 2 + ⟪x 1, w⟫_ℝ ^ 2 = w 0 ^ 2 + w 1 ^ 2
    rw [hx0, hx1]
    calc (s * (w 0 + w 1)) ^ 2 + (s * (w 0 - w 1)) ^ 2
        = (s * s) * (2 * (w 0 ^ 2 + w 1 ^ 2)) := by ring
      _ = 2⁻¹ * (2 * (w 0 ^ 2 + w 1 ^ 2)) := by rw [hs_sq]
      _ = w 0 ^ 2 + w 1 ^ 2 := by ring
  have hframe : FiniteFrame.IsFrame ℝ x := hparseval.isFrame
  have hnorm : ∀ i, ‖x i‖ = 1 := fun i ↦ by
    have hsq : ‖x i‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      fin_cases i
      · simp only [Real.norm_eq_abs, sq_abs]
        have hx00 : x 0 0 = s := rfl
        have hx01 : x 0 1 = s := rfl
        change x 0 0 ^ 2 + x 0 1 ^ 2 = 1
        rw [hx00, hx01, sq]
        linarith [hs_sq]
      · simp only [Real.norm_eq_abs, sq_abs]
        have hx10 : x 1 0 = s := rfl
        have hx11 : x 1 1 = -s := rfl
        change x 1 0 ^ 2 + x 1 1 ^ 2 = 1
        rw [hx10, hx11, neg_sq, sq]
        linarith [hs_sq]
    nlinarith [norm_nonneg (x i)]
  have hwpr : DoesWeakPhaseRetrieval x := by
    intro u v huv
    obtain ⟨hu0, hu1⟩ := hinner u
    obtain ⟨hv0, hv1⟩ := hinner v
    have h0 := huv 0; rw [hu0, hv0] at h0
    have h1 := huv 1; rw [hu1, hv1] at h1
    exact weaklySamePhase_finTwo_of_prod_eq
      (prod_finTwo_eq_of_unit_orth_abs_inner_eq h0 h1)
  have hproj : ∀ J : Finset (Fin 2), J.card < 2 →
      DoesPhaseRetrieval (fun i ↦ coordProj J (x i)) := by
    intro J hJ u v huv
    by_cases h0 : (0 : Fin 2) ∈ J <;> by_cases h1 : (1 : Fin 2) ∈ J
    · have hsub : Finset.univ ⊆ J := fun k _ ↦ by fin_cases k <;> assumption
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_fin] at hcard
      omega
    · have heq_abs : |(u : EuclideanSpace ℝ (Fin 2)) 0| =
          |(v : EuclideanSpace ℝ (Fin 2)) 0| := by
        have hi0 := huv 0
        rw [inner_coordProj_left, inner_coordProj_left, (hinner _).1, (hinner _).1] at hi0
        have hu1 : (u : EuclideanSpace ℝ (Fin 2)) 1 = 0 := mem_coordSubspace_iff.mp u.2 1 h1
        have hv1 : (v : EuclideanSpace ℝ (Fin 2)) 1 = 0 := mem_coordSubspace_iff.mp v.2 1 h1
        rw [hu1, hv1, add_zero, add_zero, abs_mul, abs_mul] at hi0
        exact mul_left_cancel₀ (abs_ne_zero.mpr hs_ne) hi0
      have hu1 : (u : EuclideanSpace ℝ (Fin 2)) 1 = 0 := mem_coordSubspace_iff.mp u.2 1 h1
      have hv1 : (v : EuclideanSpace ℝ (Fin 2)) 1 = 0 := mem_coordSubspace_iff.mp v.2 1 h1
      rcases abs_eq_abs.mp heq_abs with hpos | hneg
      · left; exact Subtype.ext (PiLp.ext fun k ↦ by fin_cases k <;> simp [hpos, hu1, hv1])
      · right; exact Subtype.ext (PiLp.ext fun k ↦ by fin_cases k <;> simp [hneg, hu1, hv1])
    · have heq_abs : |(u : EuclideanSpace ℝ (Fin 2)) 1| =
          |(v : EuclideanSpace ℝ (Fin 2)) 1| := by
        have hi0 := huv 0
        rw [inner_coordProj_left, inner_coordProj_left, (hinner _).1, (hinner _).1] at hi0
        have hu0 : (u : EuclideanSpace ℝ (Fin 2)) 0 = 0 := mem_coordSubspace_iff.mp u.2 0 h0
        have hv0 : (v : EuclideanSpace ℝ (Fin 2)) 0 = 0 := mem_coordSubspace_iff.mp v.2 0 h0
        rw [hu0, hv0, zero_add, zero_add, abs_mul, abs_mul] at hi0
        exact mul_left_cancel₀ (abs_ne_zero.mpr hs_ne) hi0
      have hu0 : (u : EuclideanSpace ℝ (Fin 2)) 0 = 0 := mem_coordSubspace_iff.mp u.2 0 h0
      have hv0 : (v : EuclideanSpace ℝ (Fin 2)) 0 = 0 := mem_coordSubspace_iff.mp v.2 0 h0
      rcases abs_eq_abs.mp heq_abs with hpos | hneg
      · left; exact Subtype.ext (PiLp.ext fun k ↦ by fin_cases k <;> simp [hpos, hu0, hv0])
      · right; exact Subtype.ext (PiLp.ext fun k ↦ by fin_cases k <;> simp [hneg, hu0, hv0])
    · left
      refine Subtype.ext (PiLp.ext fun k ↦ ?_)
      have hu0 : (u : EuclideanSpace ℝ (Fin 2)) 0 = 0 := mem_coordSubspace_iff.mp u.2 0 h0
      have hv0 : (v : EuclideanSpace ℝ (Fin 2)) 0 = 0 := mem_coordSubspace_iff.mp v.2 0 h0
      have hu1 : (u : EuclideanSpace ℝ (Fin 2)) 1 = 0 := mem_coordSubspace_iff.mp u.2 1 h1
      have hv1 : (v : EuclideanSpace ℝ (Fin 2)) 1 = 0 := mem_coordSubspace_iff.mp v.2 1 h1
      fin_cases k
      · exact hu0.trans hv0.symm
      · exact hu1.trans hv1.symm
  have hce1 : u₁ = v₁ ∧ u₁ ≠ 0 ∧ (∀ i, |⟪u₁, x i⟫_ℝ| = |⟪v₁, x i⟫_ℝ|) ∧
      ¬ ∃ J : Finset (Fin 2),
        (∀ j ∈ J, u₁ j ≠ 0 ∧ v₁ j = 0) ∧ (∀ j ∉ J, u₁ j = 0 ∧ v₁ j ≠ 0) := by
    refine ⟨rfl, ?_, fun _ ↦ rfl, ?_⟩
    · intro h
      have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
      norm_num [u₁] at h0
    · rintro ⟨J, hJ, hJc⟩
      by_cases h0 : (0 : Fin 2) ∈ J
      · have hv0 : v₁ 0 = 0 := (hJ 0 h0).2
        norm_num [v₁] at hv0
      · have hu0 : u₁ 0 = 0 := (hJc 0 h0).1
        norm_num [u₁] at hu0
  have hce2 : u₂ ≠ v₂ ∧ u₂ ≠ -v₂ ∧ (∀ i, |⟪u₂, x i⟫_ℝ| = |⟪v₂, x i⟫_ℝ|) ∧
      ¬ ∃ J : Finset (Fin 2),
        (∀ j ∈ J, u₂ j ≠ 0 ∧ v₂ j = 0) ∧ (∀ j ∉ J, u₂ j = 0 ∧ v₂ j ≠ 0) := by
    refine ⟨?_, ?_, fun i ↦ ?_, ?_⟩
    · intro h
      have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
      norm_num [u₂, v₂] at h0
    · intro h
      have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
      norm_num [u₂, v₂] at h0
    · obtain ⟨hu0, hu1⟩ := hinner u₂
      obtain ⟨hv0, hv1⟩ := hinner v₂
      fin_cases i
      · change |⟪u₂, x 0⟫_ℝ| = |⟪v₂, x 0⟫_ℝ|
        rw [hu0, hv0]
        have he : u₂ 0 + u₂ 1 = v₂ 0 + v₂ 1 := by norm_num [u₂, v₂]
        rw [he]
      · change |⟪u₂, x 1⟫_ℝ| = |⟪v₂, x 1⟫_ℝ|
        rw [hu1, hv1, abs_mul, abs_mul]
        have he : |u₂ 0 - u₂ 1| = |v₂ 0 - v₂ 1| := by norm_num [u₂, v₂]
        rw [he]
    · rintro ⟨J, hJ, hJc⟩
      by_cases h0 : (0 : Fin 2) ∈ J
      · have hv0 : v₂ 0 = 0 := (hJ 0 h0).2
        norm_num [v₂] at hv0
      · have hu0 : u₂ 0 = 0 := (hJc 0 h0).1
        norm_num [u₂] at hu0
  exact ⟨hframe, hnorm, hwpr, hproj, hce1, hce2⟩

/-- **Nonvanishing Coordinates from Proper Coordinate Projections**: if every proper coordinate
projection `coordProj J ∘ x` (`J.card < n`) does phase retrieval, and `u ≠ ±v` satisfy
`|⟪u, x i⟫| = |⟪v, x i⟫|` for all `i`, then `u` and `v` never vanish simultaneously at any
coordinate `j : Fin n`. -/
theorem forall_coord_ne_zero_of_coordProj {n : ℕ} {ι : Type*}
    {x : ι → EuclideanSpace ℝ (Fin n)}
    (hproj : ∀ J : Finset (Fin n), J.card < n → DoesPhaseRetrieval (fun i ↦ coordProj J (x i)))
    {u v : EuclideanSpace ℝ (Fin n)}
    (huv : ∀ i, |⟪u, x i⟫_ℝ| = |⟪v, x i⟫_ℝ|) (hne : u ≠ v ∧ u ≠ -v) :
    ∀ j : Fin n, u j ≠ 0 ∨ v j ≠ 0 := by
  intro j
  by_contra hzero
  push Not at hzero
  let J : Finset (Fin n) := Finset.univ.erase j
  have hJ_card : J.card < n := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
    exact Nat.sub_lt (Fin.pos j) one_pos
  have hu_mem : u ∈ coordSubspace J := mem_coordSubspace_iff.mpr fun k hk ↦ by
    have hkj : k = j := by
      by_contra hne_k
      exact hk (Finset.mem_erase.mpr ⟨hne_k, Finset.mem_univ k⟩)
    exact hkj ▸ hzero.1
  have hv_mem : v ∈ coordSubspace J := mem_coordSubspace_iff.mpr fun k hk ↦ by
    have hkj : k = j := by
      by_contra hne_k
      exact hk (Finset.mem_erase.mpr ⟨hne_k, Finset.mem_univ k⟩)
    exact hkj ▸ hzero.2
  let u' : coordSubspace J := ⟨u, hu_mem⟩
  let v' : coordSubspace J := ⟨v, hv_mem⟩
  have huv' : ∀ i, |⟪u', coordProj J (x i)⟫_ℝ| = |⟪v', coordProj J (x i)⟫_ℝ| := fun i ↦ by
    have hi := huv i
    rw [inner_coordProj_left, inner_coordProj_left]
    exact hi
  rcases hproj J hJ_card u' v' huv' with h | h
  · exact hne.1 (congrArg Subtype.val h)
  · exact hne.2 (congrArg Subtype.val h)

/-- **Repaired Section 6 Corollary**: if `x` does weak phase retrieval and every proper coordinate
projection `coordProj J ∘ x` (`J.card < n`) does phase retrieval, and `u ≠ ±v` satisfy
`|⟪u, x i⟫| = |⟪v, x i⟫|` for all `i`, then `u j ≠ 0 ∨ v j ≠ 0` for every coordinate `j`, and the
partition theorem yields a `WeakPhasePartition` with empty zero-zero block `I₃ = ∅`. -/
theorem forall_coord_ne_zero_of_doesWeakPhaseRetrieval_of_coordProj {n : ℕ} {ι : Type*}
    {x : ι → EuclideanSpace ℝ (Fin n)} (hwpr : DoesWeakPhaseRetrieval x)
    (hproj : ∀ J : Finset (Fin n), J.card < n → DoesPhaseRetrieval (fun i ↦ coordProj J (x i)))
    {u v : EuclideanSpace ℝ (Fin n)}
    (huv : ∀ i, |⟪u, x i⟫_ℝ| = |⟪v, x i⟫_ℝ|) (hne : u ≠ v ∧ u ≠ -v) :
    (∀ j : Fin n, u j ≠ 0 ∨ v j ≠ 0) ∧
      ∃ (a : ℝ) (I₁ I₂ I₄ I₅ : Finset (Fin n)),
        a ≠ 0 ∧
        I₁ ∪ I₂ ∪ I₄ ∪ I₅ = Finset.univ ∧
        Disjoint I₁ I₂ ∧ Disjoint I₁ I₄ ∧ Disjoint I₁ I₅ ∧
        Disjoint I₂ I₄ ∧ Disjoint I₂ I₅ ∧ Disjoint I₄ I₅ ∧
        (∀ i ∈ I₁, u i ≠ 0 ∧ v i = 0) ∧
        (∀ i ∈ I₂, u i = 0 ∧ v i ≠ 0) ∧
        (∀ i ∈ I₄, u i = a * v i) ∧
        (∀ i ∈ I₅, u i = (1 / a) * v i) := by
  have hne0 : ∀ j : Fin n, u j ≠ 0 ∨ v j ≠ 0 :=
    forall_coord_ne_zero_of_coordProj hproj huv hne
  have hpart := (doesWeakPhaseRetrieval_iff_forall_weakPhasePartition x).mp hwpr u v huv
  rcases hpart with ⟨a, I₁, I₂, I₃, I₄, I₅, ha, huniv, h12, h13, h14, h15, h23, h24, h25,
    h34, h35, h45, hI₁, hI₂, hI₃, hI₄, hI₅⟩
  have hI₃_empty : I₃ = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro j hj
    rcases hne0 j with huj | hvj
    · exact huj (hI₃ j hj).1
    · exact hvj (hI₃ j hj).2
  subst hI₃_empty
  have huniv' : I₁ ∪ I₂ ∪ I₄ ∪ I₅ = Finset.univ := by
    simpa using huniv
  exact ⟨hne0, a, I₁, I₂, I₄, I₅, ha, huniv', h12, h14, h15, h24, h25, h45, hI₁, hI₂, hI₄, hI₅⟩

/-- **Orthogonal Repaired Section 6 Corollary**: if `x` does weak phase retrieval and every proper
coordinate projection `coordProj J ∘ x` (`J.card < n`) does phase retrieval, and `u, v` satisfy
`|⟪u, x i⟫| = |⟪v, x i⟫|` for all `i`, `⟪u, v⟫ = 0`, and `u ≠ 0 ∨ v ≠ 0`, then there exists
`J : Finset (Fin n)` such that `u j ≠ 0, v j = 0` on `J` and `u j = 0, v j ≠ 0` on `Jᶜ`. -/
theorem exists_disjointSupport_partition_of_inner_eq_zero {n : ℕ} {ι : Type*}
    {x : ι → EuclideanSpace ℝ (Fin n)} (hwpr : DoesWeakPhaseRetrieval x)
    (hproj : ∀ J : Finset (Fin n), J.card < n → DoesPhaseRetrieval (fun i ↦ coordProj J (x i)))
    {u v : EuclideanSpace ℝ (Fin n)}
    (huv : ∀ i, |⟪u, x i⟫_ℝ| = |⟪v, x i⟫_ℝ|)
    (horth : ⟪u, v⟫_ℝ = 0) (hne0 : u ≠ 0 ∨ v ≠ 0) :
    ∃ J : Finset (Fin n),
      (∀ j ∈ J, u j ≠ 0 ∧ v j = 0) ∧ (∀ j ∉ J, u j = 0 ∧ v j ≠ 0) := by
  classical
  have hne : u ≠ v ∧ u ≠ -v := by
    refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
    · have hv_sq : ‖v‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq]
        nth_rw 1 [← heq]
        exact horth
      have hv0 : v = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hv_sq)
      rcases hne0 with hu0 | hv0'
      · exact hu0 (heq.trans hv0)
      · exact hv0' hv0
    · have hv_sq : ‖v‖ ^ 2 = 0 := by
        have hneg : -⟪v, v⟫_ℝ = 0 := by
          rw [← inner_neg_left]
          nth_rw 1 [← heq]
          exact horth
        rw [← real_inner_self_eq_norm_sq]
        linarith
      have hv0 : v = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hv_sq)
      rcases hne0 with hu0 | hv0'
      · exact hu0 (heq.trans (by simp [hv0]))
      · exact hv0' hv0
  have hnz : ∀ j : Fin n, u j ≠ 0 ∨ v j ≠ 0 :=
    forall_coord_ne_zero_of_coordProj hproj huv hne
  have hdisj : DisjointSupport u v :=
    disjointSupport_of_weaklySamePhase_of_inner_eq_zero (hwpr u v huv) horth
  let J : Finset (Fin n) := Finset.univ.filter fun j ↦ u j ≠ 0
  refine ⟨J, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · have huj : u j ≠ 0 := (Finset.mem_filter.mp hj).2
    exact ⟨huj, (disjointSupport_iff.mp hdisj j).resolve_left huj⟩
  · have huj : u j = 0 := by
      by_contra huj'
      exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, huj'⟩)
    exact ⟨huj, (hnz j).resolve_left (not_not.mpr huj)⟩

end Section6Corollary

/-! ### Simultaneous Full-Spark Coordinate Projections -/

section SimultaneousFullSpark

/-- **Finite Subspace-Union Avoidance**: given a finite family `s : Finset ι` of proper
`ℝ`-subspaces of a real vector space `E`, there exists a vector `v : E` lying in none of them. -/
theorem exists_notMem_biUnion_submodules {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : Finset ι) (p : ι → Submodule ℝ E) (hp : ∀ i ∈ s, p i ≠ ⊤) :
    ∃ v : E, ∀ i ∈ s, v ∉ p i := by
  let p' : s → Submodule ℝ E := fun i ↦ p i.1
  obtain ⟨v, hv⟩ := Submodule.exists_forall_notMem_of_forall_ne_top p' fun i ↦ hp i.1 i.2
  exact ⟨v, fun i hi ↦ hv ⟨i, hi⟩⟩

private lemma coordProj_comp_coordProj_of_subset {n : ℕ} {J' J : Finset (Fin n)} (hJ : J' ⊆ J)
    (w : EuclideanSpace ℝ (Fin n)) :
    coordProj J' ((coordProj J w : EuclideanSpace ℝ (Fin n))) = coordProj J' w := by
  refine Subtype.ext (PiLp.ext fun k ↦ ?_)
  by_cases hk' : k ∈ J'
  · simp [hk', hJ hk']
  · simp [hk']

/-- **Simultaneous Full-Spark Coordinate Projections**: for every `n, m : ℕ`, there exists a
family `x : Fin m → EuclideanSpace ℝ (Fin n)` such that for every `J : Finset (Fin n)`, every
subfamily `S : Finset (Fin m)` of cardinality `J.card` projects via `coordProj J` to a linearly
independent family in `coordSubspace J`. -/
theorem exists_forall_coordProj_isFullSparkFamily (n m : ℕ) :
    ∃ x : Fin m → EuclideanSpace ℝ (Fin n),
      ∀ (J : Finset (Fin n)) (S : Finset (Fin m)),
        S.card = J.card → LinearIndependent ℝ (fun i : S ↦ coordProj J (x i)) := by
  classical
  induction m with
  | zero =>
    refine ⟨Fin.elim0, fun J S _ ↦ ?_⟩
    have hS_empty : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro i
      exact Fin.elim0 i
    subst hS_empty
    exact linearIndependent_empty_type
  | succ m ih =>
    obtain ⟨x, hx⟩ := ih
    let pairs : Finset (Finset (Fin n) × Finset (Fin m)) :=
      Finset.univ.filter fun p ↦ p.1.Nonempty ∧ p.2.card = p.1.card - 1
    let W : Finset (Fin n) × Finset (Fin m) → Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
      fun p ↦ Submodule.span ℝ (x '' (p.2 : Set (Fin m))) ⊔ coordSubspace p.1ᶜ
    have hW_ne_top : ∀ p ∈ pairs, W p ≠ ⊤ := fun p hp ↦ by
      rcases Finset.mem_filter.mp hp with ⟨_, hp1_ne, hp2_card⟩
      have hpos : 1 ≤ p.1.card := Finset.Nonempty.card_pos hp1_ne
      have hle_n : p.1.card ≤ n := by
        simpa [Finset.card_fin] using p.1.card_le_univ
      have hspan_le : Module.finrank ℝ (Submodule.span ℝ (x '' (p.2 : Set (Fin m)))) ≤
          p.2.card := by
        have hrng : Set.range (fun i : p.2 ↦ x i) = x '' (p.2 : Set (Fin m)) := by ext; simp
        have hfin := finrank_range_le_card (R := ℝ) (fun i : p.2 ↦ x i)
        rw [hrng, Set.finrank, Fintype.card_coe] at hfin
        exact hfin
      have hcompl_card : p.1ᶜ.card = n - p.1.card := by
        have hsum := Finset.card_compl_add_card p.1
        rw [Fintype.card_fin] at hsum
        omega
      have hsum_fin := Submodule.finrank_add_le_finrank_add_finrank
        (Submodule.span ℝ (x '' (p.2 : Set (Fin m)))) (coordSubspace p.1ᶜ)
      rw [finrank_coordSubspace, hcompl_card] at hsum_fin
      have hW_lt : Module.finrank ℝ (W p) < n := by
        change Module.finrank ℝ
          ((Submodule.span ℝ (x '' (p.2 : Set (Fin m))) ⊔ coordSubspace p.1ᶜ :
            Submodule ℝ (EuclideanSpace ℝ (Fin n)))) < n
        omega
      intro htop
      rw [htop, finrank_top, finrank_euclideanSpace_fin] at hW_lt
      omega
    obtain ⟨v, hv⟩ := exists_notMem_biUnion_submodules pairs W hW_ne_top
    let x' : Fin (m + 1) → EuclideanSpace ℝ (Fin n) := Fin.snoc x v
    refine ⟨x', fun J S hS_card ↦ ?_⟩
    by_cases hJ_empty : J = ∅
    · subst hJ_empty
      have hS_empty : S = ∅ := Finset.card_eq_zero.mp (by simpa using hS_card)
      subst hS_empty
      exact linearIndependent_empty_type
    · have hJ_ne : J.Nonempty := Finset.nonempty_iff_ne_empty.mpr hJ_empty
      by_cases hlast : Fin.last m ∈ S
      · let S₁ : Finset (Fin (m + 1)) := S.erase (Fin.last m)
        let S₀ : Finset (Fin m) :=
          S₁.preimage Fin.castSucc (Fin.castSucc_injective m).injOn
        have hS₁_card : S₁.card = J.card - 1 := by
          rw [Finset.card_erase_of_mem hlast, hS_card]
        have hS₀_img : S₀.image Fin.castSucc = S₁ := by
          ext i
          simp only [Finset.mem_image, Finset.mem_preimage, S₀]
          constructor
          · rintro ⟨j, hj, rfl⟩; exact hj
          · intro hi
            have hne : i ≠ Fin.last m := (Finset.mem_erase.mp hi).1
            obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hne
            exact ⟨j, hi, rfl⟩
        have hmemS (j : S₀) : j.1.castSucc ∈ S :=
          Finset.mem_of_mem_erase (hS₀_img ▸ Finset.mem_image_of_mem Fin.castSucc j.2)
        have hS₀_card : S₀.card = J.card - 1 := by
          rw [← Finset.card_image_of_injective S₀ (Fin.castSucc_injective m), hS₀_img, hS₁_card]
        have hS₀_le_J : S₀.card ≤ J.card := by omega
        obtain ⟨J', hJ'_sub, hJ'_card⟩ := Finset.exists_subset_card_eq hS₀_le_J
        have hli_J' : LinearIndependent ℝ (fun j : S₀ ↦ coordProj J' (x j)) :=
          hx J' S₀ hJ'_card.symm
        let T : coordSubspace J →ₗ[ℝ] coordSubspace J' :=
          (coordProj J').toLinearMap.comp (coordSubspace J).subtype
        have hcomp : (fun j : S₀ ↦ coordProj J' (x j)) =
            T ∘ fun j : S₀ ↦ coordProj J (x j) := by
          funext j
          exact (coordProj_comp_coordProj_of_subset hJ'_sub (x j)).symm
        have hli_S₀ : LinearIndependent ℝ (fun j : S₀ ↦ coordProj J (x j)) := by
          rw [hcomp] at hli_J'
          exact hli_J'.of_comp T
        have hv_not_mem : coordProj J v ∉
            Submodule.span ℝ (Set.range fun j : S₀ ↦ coordProj J (x j)) := by
          intro hmem
          have hmem' : coordProj J v ∈
              Submodule.span ℝ ((fun j ↦ coordProj J (x j)) '' (S₀ : Set (Fin m))) := by
            have hrng : (fun j ↦ coordProj J (x j)) '' (S₀ : Set (Fin m)) =
                Set.range fun j : S₀ ↦ coordProj J (x j) := by
              ext w; simp
            rwa [hrng]
          rw [Finsupp.mem_span_image_iff_linearCombination] at hmem'
          obtain ⟨c, hc_supp, hc_eq⟩ := hmem'
          let sum_amb : EuclideanSpace ℝ (Fin n) := c.sum fun j r ↦ r • x j
          have hsum_mem : sum_amb ∈ Submodule.span ℝ (x '' (S₀ : Set (Fin m))) := by
            rw [Finsupp.mem_span_image_iff_linearCombination]
            exact ⟨c, hc_supp, rfl⟩
          have hproj_eq : coordProj J sum_amb = coordProj J v := by
            change coordProj J (c.sum fun j r ↦ r • x j) = coordProj J v
            rw [map_finsuppSum]
            simp_rw [map_smul]
            exact hc_eq
          have hker : v - sum_amb ∈ (coordSubspace J)ᗮ := by
            rw [← (coordSubspace J).ker_orthogonalProjectionOnto]
            change coordProj J (v - sum_amb) = 0
            rw [map_sub, hproj_eq, sub_self]
          rw [orthogonal_coordSubspace] at hker
          have hv_split : v = sum_amb + (v - sum_amb) := by abel
          have hv_in_W : v ∈ W (J, S₀) := by
            rw [hv_split]
            exact Submodule.add_mem_sup hsum_mem hker
          have hpair_mem : (J, S₀) ∈ pairs :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJ_ne, hS₀_card⟩
          exact hv (J, S₀) hpair_mem hv_in_W
        rw [Fintype.linearIndependent_iff]
        intro g hg i
        have hi_cases : i.1 = Fin.last m ∨ i.1 ∈ S₁ := by
          by_cases hi_last : i.1 = Fin.last m
          · exact Or.inl hi_last
          · exact Or.inr (Finset.mem_erase.mpr ⟨hi_last, i.2⟩)
        have hdecomp : ∑ k : S, g k • coordProj J (x' k) =
            g ⟨Fin.last m, hlast⟩ • coordProj J v +
              ∑ j : S₀, g ⟨j.1.castSucc, hmemS j⟩ • coordProj J (x j) := by
          let g' : Fin (m + 1) → coordSubspace J := fun k ↦
            if hk : k ∈ S then g ⟨k, hk⟩ • coordProj J (x' k) else 0
          have hg_eq : ∑ k : S, g k • coordProj J (x' k) = ∑ k ∈ S, g' k := by
            rw [← Finset.sum_coe_sort S g']
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp [g', k.2]
          have hsplit : ∑ k ∈ S, g' k = g' (Fin.last m) + ∑ k ∈ S₁, g' k :=
            (Finset.add_sum_erase S g' hlast).symm
          have hhead : g' (Fin.last m) = g ⟨Fin.last m, hlast⟩ • coordProj J v := by
            simp [g', hlast, x', Fin.snoc_last]
          have htail : ∑ k ∈ S₁, g' k =
              ∑ j : S₀, g ⟨j.1.castSucc, hmemS j⟩ • coordProj J (x j) := by
            have hsum_img : ∑ k ∈ S₀.image Fin.castSucc, g' k =
                ∑ j : S₀, g ⟨j.1.castSucc, hmemS j⟩ • coordProj J (x j) := by
              rw [Finset.sum_image (fun a _ b _ hab ↦ Fin.castSucc_injective m hab),
                ← Finset.sum_coe_sort S₀]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              simp [g', hmemS j, x', Fin.snoc_castSucc]
            rwa [hS₀_img] at hsum_img
          rw [hg_eq, hsplit, hhead, htail]
        rw [hdecomp] at hg
        have hglast : g ⟨Fin.last m, hlast⟩ = 0 := by
          by_contra hgnz
          have hv_span : coordProj J v ∈
              Submodule.span ℝ (Set.range fun j : S₀ ↦ coordProj J (x j)) := by
            have heq_v : coordProj J v = -(g ⟨Fin.last m, hlast⟩)⁻¹ •
                ∑ j : S₀, g ⟨j.1.castSucc, hmemS j⟩ • coordProj J (x j) := by
              have h1 : g ⟨Fin.last m, hlast⟩ • coordProj J v =
                  -(∑ j : S₀, g ⟨j.1.castSucc, hmemS j⟩ • coordProj J (x j)) :=
                eq_neg_of_add_eq_zero_left hg
              calc coordProj J v
                  = (g ⟨Fin.last m, hlast⟩)⁻¹ • (g ⟨Fin.last m, hlast⟩ • coordProj J v) := by
                    rw [smul_smul, inv_mul_cancel₀ hgnz, one_smul]
                _ = (g ⟨Fin.last m, hlast⟩)⁻¹ •
                    -(∑ j : S₀, g ⟨j.1.castSucc, hmemS j⟩ • coordProj J (x j)) := by rw [h1]
                _ = -(g ⟨Fin.last m, hlast⟩)⁻¹ •
                    ∑ j : S₀, g ⟨j.1.castSucc, hmemS j⟩ • coordProj J (x j) := by
                    rw [smul_neg, neg_smul]
            rw [heq_v]
            refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ ↦ ?_)
            exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
          exact hv_not_mem hv_span
        rw [hglast, zero_smul, zero_add] at hg
        have hg_S₀ := Fintype.linearIndependent_iff.mp hli_S₀ _ hg
        rcases hi_cases with hi_eq | hi_S₁
        · have hi_sub : i = ⟨Fin.last m, hlast⟩ := Subtype.ext hi_eq
          rw [hi_sub, hglast]
        · obtain ⟨j, hj_mem, hj_eq⟩ := Finset.mem_image.mp (hS₀_img.symm ▸ hi_S₁)
          have hsub : i = ⟨j.castSucc, hmemS ⟨j, hj_mem⟩⟩ := Subtype.ext hj_eq.symm
          rw [hsub]
          exact hg_S₀ ⟨j, hj_mem⟩
      · let S₀ : Finset (Fin m) :=
          S.preimage Fin.castSucc (Fin.castSucc_injective m).injOn
        have hS₀_img : S₀.image Fin.castSucc = S := by
          ext i
          simp only [Finset.mem_image, Finset.mem_preimage, S₀]
          constructor
          · rintro ⟨j, hj, rfl⟩; exact hj
          · intro hi
            have hne : i ≠ Fin.last m := fun heq ↦ hlast (heq ▸ hi)
            obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hne
            exact ⟨j, hi, rfl⟩
        have hS₀_card : S₀.card = J.card := by
          rw [← Finset.card_image_of_injective S₀ (Fin.castSucc_injective m), hS₀_img, hS_card]
        have hli_S₀ : LinearIndependent ℝ (fun j : S₀ ↦ coordProj J (x j)) :=
          hx J S₀ hS₀_card
        let toS : S₀ → S := fun j ↦
          ⟨j.1.castSucc, hS₀_img ▸ Finset.mem_image_of_mem Fin.castSucc j.2⟩
        have hbij : Function.Bijective toS := by
          refine ⟨fun a b hab ↦ Subtype.ext (Fin.castSucc_injective m (congrArg Subtype.val hab)),
            fun i ↦ ?_⟩
          have hi_mem : i.1 ∈ S₀.image Fin.castSucc := by rw [hS₀_img]; exact i.2
          obtain ⟨j, hj_mem, hj_eq⟩ := Finset.mem_image.mp hi_mem
          exact ⟨⟨j, hj_mem⟩, Subtype.ext hj_eq⟩
        let e : S₀ ≃ S := Equiv.ofBijective toS hbij
        have hfun : (fun j : S₀ ↦ coordProj J (x j)) =
            (fun i : S ↦ coordProj J (x' i)) ∘ e := by
          funext j
          simp [e, toS, x', Fin.snoc_castSucc]
        rw [hfun] at hli_S₀
        exact (linearIndependent_equiv e).mp hli_S₀

/-- Necessity of nonvanishing coordinates for simultaneous full-spark coordinate projections: if
`x i₀ j₀ = 0`, then for `J = {j₀}` the singleton `{i₀}` of cardinality `1 = J.card` fails linear
independence under `coordProj J`. -/
theorem not_coordProj_fullSpark_of_coord_eq_zero {n m : ℕ}
    {x : Fin m → EuclideanSpace ℝ (Fin n)} {i₀ : Fin m} {j₀ : Fin n}
    (hx : x i₀ j₀ = 0) :
    ({i₀} : Finset (Fin m)).card = ({j₀} : Finset (Fin n)).card ∧
      ¬ LinearIndependent ℝ
        (fun i : ({i₀} : Finset (Fin m)) ↦ coordProj ({j₀} : Finset (Fin n)) (x i)) := by
  refine ⟨by simp, fun hli ↦ ?_⟩
  have hzero : coordProj ({j₀} : Finset (Fin n)) (x i₀) = 0 := by
    refine Subtype.ext (PiLp.ext fun j ↦ ?_)
    rw [coordProj_apply_coord]
    change (if j ∈ ({j₀} : Finset (Fin n)) then x i₀ j else 0) = 0
    split_ifs with hj
    · rw [Finset.mem_singleton] at hj; rw [hj, hx]
    · rfl
  exact hli.ne_zero ⟨i₀, Finset.mem_singleton_self i₀⟩ hzero

end SimultaneousFullSpark

end Papers.arxiv_2301_03520
