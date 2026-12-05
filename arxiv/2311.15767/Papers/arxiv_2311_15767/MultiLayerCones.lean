module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Krieg, Peter Kritzer, "Homogeneous
   algorithms and solvable problems on cones", arXiv:2311.15767,
   https://arxiv.org/abs/2311.15767, DOI: https://doi.org/10.1016/j.jco.2024.101840. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_15767.DiagonalOperators

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Section 4.3.3: Multi-Layer Cones (`sec:cone_not_simple`)

Formalization of Section 4.3.3 (`sec:cone_not_simple`, `L1522-1556`) from David Krieg and Peter
Kritzer, *Homogeneous algorithms and solvable problems on cones* (`arXiv:2311.15767`), on
multi-layer cones defined from a countable partition of an unconditional Schauder basis:

1. **Layer partitions, projections, and multi-layer cones (`L1527-1540`)**: `IsLayerPartition`,
   layer projections `layerProj b I_part j := b.proj (I_part j)`, unconditional layer expansion
   `hasSum_layerProj`, `multiLayerCone b I_part t v` (with `j, l ≥ 1`, matching `For j ≥ 1` and
   `ℕ = {1, 2, ...}` in the source), `isCone_multiLayerCone`, and non-vacuity
   `basis_mem_multiLayerCone_of_mem_one`.
2. **Inclusion in a single-layer cone (`L1543-1544`)**: for `T := b.proj (I_part 0 ∪ I_part 1)`
   and basis projection bound `K := (b.nnnormProjBound : ℝ)`, the layer-1 bound
   `norm_layerProj_one_le_proj_union`, geometric tail bound `tsum_norm_layerProj_tail_le`,
   `norm_le_of_mem_multiLayerCone`, `multiLayerCone_subset_inflationCone` with explicit inflation
   factor `1 + K * t * v / (1 - v)`, and the `I_part 0 = ∅` specialization
   `multiLayerCone_subset_inflationCone_of_zero_empty` with factor `1 + t * v / (1 - v)` relative
   to `layerProj b I_part 1`.
3. **Carry-over solvability and complexity bounds (`L1544`)**:
   `multiLayerCone_weaklySolvable_and_cost` and
   `multiLayerCone_weaklySolvable_and_cost_of_zero_empty`, transferring weak solvability and
   Corollary 2's `2 * infoComp` bound from `DiagonalOperators.lean` to `multiLayerCone`.
4. **Non-degenerate joint-hypothesis witnesses**: `multiLayerCone_witness` and
   `multiLayerCone_of_zero_empty_witness`, unconditionally inhabiting `IsLayerPartition`,
   `DiagonalOperatorData` on `ℓ²(ℕ, ℝ)`, `GeneralConeAss`, and all hypotheses of
   `multiLayerCone_weaklySolvable_and_cost` and
   `multiLayerCone_weaklySolvable_and_cost_of_zero_empty`.

## Main declarations

* `Papers.«arxiv-2311.15767».IsLayerPartition`,
  `Papers.«arxiv-2311.15767».layerProj`,
  `Papers.«arxiv-2311.15767».hasSum_layerProj`,
  `Papers.«arxiv-2311.15767».multiLayerCone`,
  `Papers.«arxiv-2311.15767».isCone_multiLayerCone`,
  `Papers.«arxiv-2311.15767».basis_mem_multiLayerCone_of_mem_one`.
* `Papers.«arxiv-2311.15767».norm_layerProj_one_le_proj_union`,
  `Papers.«arxiv-2311.15767».tsum_norm_layerProj_tail_le`,
  `Papers.«arxiv-2311.15767».norm_le_of_mem_multiLayerCone`,
  `Papers.«arxiv-2311.15767».multiLayerCone_subset_inflationCone`,
  `Papers.«arxiv-2311.15767».multiLayerCone_subset_inflationCone_of_zero_empty`.
* `Papers.«arxiv-2311.15767».multiLayerCone_weaklySolvable_and_cost`,
  `Papers.«arxiv-2311.15767».multiLayerCone_weaklySolvable_and_cost_of_zero_empty`,
  `Papers.«arxiv-2311.15767».multiLayerCone_witness`,
  `Papers.«arxiv-2311.15767».multiLayerCone_of_zero_empty_witness`.

## Source correspondence

* `Krieg_Kritzer_Accepted_Manuscript_2024.tex` (`arXiv:2311.15767`):
  - Section 4.3.3 (`L1522-1540`): `IsLayerPartition`, `layerProj`, `hasSum_layerProj`,
    `multiLayerCone`, `isCone_multiLayerCone`.
  - Section 4.3.3 (`L1543-1544`): `multiLayerCone_subset_inflationCone`,
    `multiLayerCone_subset_inflationCone_of_zero_empty`, `multiLayerCone_weaklySolvable_and_cost`,
    `multiLayerCone_weaklySolvable_and_cost_of_zero_empty`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2311_15767

noncomputable section

open scoped ENNReal

/-! ### 1. Layer Partitions, Layer Projections, and Multi-Layer Cones (`L1527-1540`) -/

section LayerConeDefs

/-- Countable partition `(I_part j)_{j ≥ 0}` of an index type `I` into pairwise disjoint finite
sets `I_part : ℕ → Finset I` covering `I` (`L1527-1528`). -/
def IsLayerPartition {I : Type*} (I_part : ℕ → Finset I) : Prop :=
  Pairwise (Function.onFun Disjoint I_part) ∧ (⋃ j : ℕ, (I_part j : Set I)) = Set.univ

theorem isLayerPartition_iff {I : Type*} (I_part : ℕ → Finset I) :
    IsLayerPartition I_part ↔
      Pairwise (Function.onFun Disjoint I_part) ∧ (⋃ j : ℕ, (I_part j : Set I)) = Set.univ :=
  Iff.rfl

theorem IsLayerPartition.disjoint {I : Type*} {I_part : ℕ → Finset I}
    (hpart : IsLayerPartition I_part) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (I_part i) (I_part j) :=
  hpart.1 hij

theorem IsLayerPartition.exists_mem {I : Type*} {I_part : ℕ → Finset I}
    (hpart : IsLayerPartition I_part) (k : I) : ∃ j : ℕ, k ∈ I_part j := by
  have hk : k ∈ (⋃ j : ℕ, (I_part j : Set I)) := hpart.2.symm ▸ Set.mem_univ k
  simpa only [Set.mem_iUnion, Finset.mem_coe] using hk

theorem IsLayerPartition.eq_of_mem {I : Type*} {I_part : ℕ → Finset I}
    (hpart : IsLayerPartition I_part) {i j : ℕ} {k : I}
    (hi : k ∈ I_part i) (hj : k ∈ I_part j) : i = j := by
  by_contra hij
  exact Finset.disjoint_left.mp (hpart.disjoint hij) hi hj

theorem IsLayerPartition.exists_unique_mem {I : Type*} {I_part : ℕ → Finset I}
    (hpart : IsLayerPartition I_part) (k : I) : ∃! j : ℕ, k ∈ I_part j := by
  obtain ⟨j, hj⟩ := hpart.exists_mem k
  exact ⟨j, hj, fun i hi ↦ hpart.eq_of_mem hi hj⟩

theorem isLayerPartition_iff_exists_unique {I : Type*} (I_part : ℕ → Finset I) :
    IsLayerPartition I_part ↔ ∀ k : I, ∃! j : ℕ, k ∈ I_part j := by
  refine ⟨fun h k ↦ h.exists_unique_mem k, fun h ↦ ⟨fun i j hij ↦ ?_, ?_⟩⟩
  · refine Finset.disjoint_left.mpr fun k hki hkj ↦ hij ?_
    obtain ⟨m, _, hm_uniq⟩ := h k
    exact (hm_uniq i hki).trans (hm_uniq j hkj).symm
  · ext k
    simp only [Set.mem_iUnion, Finset.mem_coe, Set.mem_univ, iff_true]
    obtain ⟨j, hj, _⟩ := h k
    exact ⟨j, hj⟩

/-- Layer projection `T_j := b.proj (I_part j) : ℱ →L[𝕂] ℱ` onto the `j`-th block `I_part j`
(`L1529-1533`). -/
def layerProj {I 𝕂 ℱ : Type*} [NontriviallyNormedField 𝕂]
    [NormedAddCommGroup ℱ] [NormedSpace 𝕂 ℱ]
    (b : UnconditionalSchauderBasis I 𝕂 ℱ) (I_part : ℕ → Finset I) (j : ℕ) : ℱ →L[𝕂] ℱ :=
  b.proj (I_part j)

theorem layerProj_def {I 𝕂 ℱ : Type*} [NontriviallyNormedField 𝕂]
    [NormedAddCommGroup ℱ] [NormedSpace 𝕂 ℱ]
    (b : UnconditionalSchauderBasis I 𝕂 ℱ) (I_part : ℕ → Finset I) (j : ℕ) :
    layerProj b I_part j = b.proj (I_part j) := by
  rw [layerProj]

@[simp]
theorem layerProj_apply {I 𝕂 ℱ : Type*} [NontriviallyNormedField 𝕂]
    [NormedAddCommGroup ℱ] [NormedSpace 𝕂 ℱ]
    (b : UnconditionalSchauderBasis I 𝕂 ℱ) (I_part : ℕ → Finset I) (j : ℕ) (f : ℱ) :
    layerProj b I_part j f = ∑ k ∈ I_part j, b.coord k f • b k :=
  b.proj_apply (I_part j) f

theorem layerProj_eq_zero_of_empty {I 𝕂 ℱ : Type*} [NontriviallyNormedField 𝕂]
    [NormedAddCommGroup ℱ] [NormedSpace 𝕂 ℱ]
    (b : UnconditionalSchauderBasis I 𝕂 ℱ) {I_part : ℕ → Finset I} {j : ℕ}
    (hj : I_part j = ∅) :
    layerProj b I_part j = 0 := by
  rw [layerProj_def, hj, GeneralSchauderBasis.proj_empty]

theorem layerProj_basis_mem {I 𝕂 ℱ : Type*} [DecidableEq I] [NontriviallyNormedField 𝕂]
    [NormedAddCommGroup ℱ] [NormedSpace 𝕂 ℱ]
    (b : UnconditionalSchauderBasis I 𝕂 ℱ) (I_part : ℕ → Finset I) (j : ℕ) (k : I) :
    layerProj b I_part j (b k) = if k ∈ I_part j then b k else 0 := by
  rw [layerProj_def]
  by_cases hk : k ∈ I_part j
  · simp [hk, b.proj_apply_basis_mem]
  · simp [hk, b.proj_apply_basis_mem]

theorem proj_zero_union_one {I 𝕂 ℱ : Type*} [DecidableEq I] [NontriviallyNormedField 𝕂]
    [NormedAddCommGroup ℱ] [NormedSpace 𝕂 ℱ]
    (b : UnconditionalSchauderBasis I 𝕂 ℱ) {I_part : ℕ → Finset I}
    (hdisj : Disjoint (I_part 0) (I_part 1)) (f : ℱ) :
    b.proj (I_part 0 ∪ I_part 1) f = layerProj b I_part 0 f + layerProj b I_part 1 f := by
  simp only [GeneralSchauderBasis.proj_apply, layerProj_apply]
  exact Finset.sum_union hdisj

theorem layerProj_one_comp_proj_zero_one {I 𝕂 ℱ : Type*} [DecidableEq I]
    [NontriviallyNormedField 𝕂] [NormedAddCommGroup ℱ] [NormedSpace 𝕂 ℱ]
    (b : UnconditionalSchauderBasis I 𝕂 ℱ) (I_part : ℕ → Finset I) (f : ℱ) :
    layerProj b I_part 1 f = b.proj (I_part 1) (b.proj (I_part 0 ∪ I_part 1) f) := by
  rw [layerProj_def, b.proj_comp]
  congr 2
  ext k
  simp only [Finset.mem_inter, Finset.mem_union]
  tauto

/-- Unconditional layer decomposition `HasSum (fun j ↦ layerProj b I_part j f) f` obtained by
grouping the unconditional basis expansion `b.expansion f` over the partition `I_part`. -/
theorem hasSum_layerProj {I 𝕂 ℱ : Type*} [NontriviallyNormedField 𝕂]
    [NormedAddCommGroup ℱ] [NormedSpace 𝕂 ℱ]
    (b : UnconditionalSchauderBasis I 𝕂 ℱ) {I_part : ℕ → Finset I}
    (hpart : IsLayerPartition I_part) (f : ℱ) :
    HasSum (fun j : ℕ ↦ layerProj b I_part j f) f := by
  classical
  refine (b.expansion f).hasSum_of_sum_eq fun u ↦ ?_
  have hcov_u : ∀ k ∈ u, ∃ j : ℕ, k ∈ I_part j := fun k _ ↦ hpart.exists_mem k
  choose jFn hjFn using hcov_u
  let v : Finset ℕ := u.attach.image fun k ↦ jFn k.1 k.2
  refine ⟨v, fun v' hv' ↦ ?_⟩
  refine ⟨v'.biUnion I_part, fun k hk ↦ ?_, ?_⟩
  · exact Finset.mem_biUnion.mpr
      ⟨jFn k hk, hv' (Finset.mem_image.mpr ⟨⟨k, hk⟩, Finset.mem_attach _ _, rfl⟩), hjFn k hk⟩
  · simp only [layerProj_apply]
    rw [← Finset.sum_biUnion (fun i _ j _ hij ↦ hpart.disjoint hij)]

theorem tsum_layerProj_eq {I 𝕂 ℱ : Type*} [NontriviallyNormedField 𝕂]
    [NormedAddCommGroup ℱ] [NormedSpace 𝕂 ℱ]
    (b : UnconditionalSchauderBasis I 𝕂 ℱ) {I_part : ℕ → Finset I}
    (hpart : IsLayerPartition I_part) (f : ℱ) :
    ∑' j : ℕ, layerProj b I_part j f = f :=
  (hasSum_layerProj b hpart f).tsum_eq

theorem hasSum_layerProj_tail {I 𝕂 ℱ : Type*} [DecidableEq I] [NontriviallyNormedField 𝕂]
    [NormedAddCommGroup ℱ] [NormedSpace 𝕂 ℱ]
    (b : UnconditionalSchauderBasis I 𝕂 ℱ) {I_part : ℕ → Finset I}
    (hpart : IsLayerPartition I_part) (f : ℱ) :
    HasSum (fun m : ℕ ↦ layerProj b I_part (2 + m) f)
      (f - b.proj (I_part 0 ∪ I_part 1) f) := by
  have htail := (hasSum_nat_add_iff' 2).mpr (hasSum_layerProj b hpart f)
  have hsum2 : ∑ j ∈ Finset.range 2, layerProj b I_part j f =
      b.proj (I_part 0 ∪ I_part 1) f := by
    rw [Finset.sum_range_succ, Finset.sum_range_one,
      proj_zero_union_one b (hpart.disjoint (by norm_num))]
  rw [hsum2] at htail
  simpa only [add_comm] using htail

/-- Multi-layer cone `𝒞̃ := { f ∈ ℱ | ∀ j l ≥ 1, ‖T_{j+l} f‖ ≤ t * v^l * ‖T_j f‖ }`
(`sec:cone_not_simple`, `L1537-1539`), where `j, l ≥ 1` follows the paper's convention
`T_j` defined for `j ≥ 1` and `ℕ = {1, 2, ...}`. -/
def multiLayerCone {I 𝕂 ℱ : Type*} [NontriviallyNormedField 𝕂]
    [NormedAddCommGroup ℱ] [NormedSpace 𝕂 ℱ]
    (b : UnconditionalSchauderBasis I 𝕂 ℱ) (I_part : ℕ → Finset I)
    (t v : ℝ) : Set ℱ :=
  { f : ℱ | ∀ j l : ℕ, 1 ≤ j → 1 ≤ l →
    ‖layerProj b I_part (j + l) f‖ ≤ t * v ^ l * ‖layerProj b I_part j f‖ }

theorem multiLayerCone_def {I 𝕂 ℱ : Type*} [NontriviallyNormedField 𝕂]
    [NormedAddCommGroup ℱ] [NormedSpace 𝕂 ℱ]
    (b : UnconditionalSchauderBasis I 𝕂 ℱ) (I_part : ℕ → Finset I) (t v : ℝ) :
    multiLayerCone b I_part t v =
      { f : ℱ | ∀ j l : ℕ, 1 ≤ j → 1 ≤ l →
        ‖layerProj b I_part (j + l) f‖ ≤ t * v ^ l * ‖layerProj b I_part j f‖ } := by
  rw [multiLayerCone]

@[simp]
theorem mem_multiLayerCone_iff {I 𝕂 ℱ : Type*} [NontriviallyNormedField 𝕂]
    [NormedAddCommGroup ℱ] [NormedSpace 𝕂 ℱ]
    {b : UnconditionalSchauderBasis I 𝕂 ℱ} {I_part : ℕ → Finset I} {t v : ℝ} {f : ℱ} :
    f ∈ multiLayerCone b I_part t v ↔
      ∀ j l : ℕ, 1 ≤ j → 1 ≤ l →
        ‖layerProj b I_part (j + l) f‖ ≤ t * v ^ l * ‖layerProj b I_part j f‖ := by
  rw [multiLayerCone_def]; rfl

theorem mem_multiLayerCone_iff_zero_le {I 𝕂 ℱ : Type*} [NontriviallyNormedField 𝕂]
    [NormedAddCommGroup ℱ] [NormedSpace 𝕂 ℱ]
    {b : UnconditionalSchauderBasis I 𝕂 ℱ} {I_part : ℕ → Finset I}
    {t : ℝ} (ht : 1 ≤ t) (v : ℝ) {f : ℱ} :
    f ∈ multiLayerCone b I_part t v ↔
      ∀ j l : ℕ, 1 ≤ j →
        ‖layerProj b I_part (j + l) f‖ ≤ t * v ^ l * ‖layerProj b I_part j f‖ := by
  rw [mem_multiLayerCone_iff]
  refine ⟨fun h j l hj ↦ ?_, fun h j l hj _ ↦ h j l hj⟩
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · rw [add_zero, pow_zero, mul_one]
    exact le_mul_of_one_le_left (norm_nonneg _) ht
  · exact h j l hj hl

theorem mem_multiLayerCone_of_forall {I 𝕂 ℱ : Type*} [NontriviallyNormedField 𝕂]
    [NormedAddCommGroup ℱ] [NormedSpace 𝕂 ℱ]
    {b : UnconditionalSchauderBasis I 𝕂 ℱ} {I_part : ℕ → Finset I} {t v : ℝ} {f : ℱ}
    (h : ∀ j l : ℕ, ‖layerProj b I_part (j + l) f‖ ≤ t * v ^ l * ‖layerProj b I_part j f‖) :
    f ∈ multiLayerCone b I_part t v :=
  mem_multiLayerCone_iff.mpr fun j l _ _ ↦ h j l

theorem zero_mem_multiLayerCone {I 𝕂 ℱ : Type*} [NontriviallyNormedField 𝕂]
    [NormedAddCommGroup ℱ] [NormedSpace 𝕂 ℱ]
    (b : UnconditionalSchauderBasis I 𝕂 ℱ) (I_part : ℕ → Finset I) (t v : ℝ) :
    (0 : ℱ) ∈ multiLayerCone b I_part t v := by
  rw [mem_multiLayerCone_iff]
  intro j l _ _
  simp only [map_zero, norm_zero, mul_zero, le_rfl]

theorem smul_mem_multiLayerCone {I 𝕂 ℱ : Type*} [NontriviallyNormedField 𝕂]
    [NormedAddCommGroup ℱ] [NormedSpace 𝕂 ℱ]
    {b : UnconditionalSchauderBasis I 𝕂 ℱ} {I_part : ℕ → Finset I} {t v : ℝ}
    {f : ℱ} (hf : f ∈ multiLayerCone b I_part t v) (c : 𝕂) :
    c • f ∈ multiLayerCone b I_part t v := by
  rw [mem_multiLayerCone_iff] at hf ⊢
  intro j l hj hl
  simp only [map_smul, norm_smul]
  calc ‖c‖ * ‖layerProj b I_part (j + l) f‖
      ≤ ‖c‖ * (t * v ^ l * ‖layerProj b I_part j f‖) :=
        mul_le_mul_of_nonneg_left (hf j l hj hl) (norm_nonneg c)
    _ = t * v ^ l * (‖c‖ * ‖layerProj b I_part j f‖) := by ring

theorem isCone_multiLayerCone {I 𝕂 ℱ : Type*} [RCLike 𝕂]
    [NormedAddCommGroup ℱ] [NormedSpace 𝕂 ℱ]
    (b : UnconditionalSchauderBasis I 𝕂 ℱ) (I_part : ℕ → Finset I) (t v : ℝ) :
    IsCone 𝕂 (multiLayerCone b I_part t v) :=
  fun _ hf r _ ↦ smul_mem_multiLayerCone hf (r : 𝕂)

/-- Any basis vector `b k₀` with `k₀ ∈ I_part 1` is a nonzero element of `multiLayerCone`
(even when `I_part 0 = ∅`). -/
theorem basis_mem_multiLayerCone_of_mem_one {I 𝕂 ℱ : Type*} [NontriviallyNormedField 𝕂]
    [NormedAddCommGroup ℱ] [NormedSpace 𝕂 ℱ]
    (b : UnconditionalSchauderBasis I 𝕂 ℱ) {I_part : ℕ → Finset I}
    (hpart : IsLayerPartition I_part) {t v : ℝ} (ht : 0 ≤ t) (hv : 0 ≤ v)
    {k₀ : I} (hk₀ : k₀ ∈ I_part 1) :
    b k₀ ∈ multiLayerCone b I_part t v ∧ b k₀ ≠ 0 := by
  classical
  refine ⟨mem_multiLayerCone_iff.mpr fun j l hj hl ↦ ?_, fun h0 ↦ ?_⟩
  · have hnot : k₀ ∉ I_part (j + l) :=
      Finset.disjoint_right.mp (hpart.disjoint (by omega : j + l ≠ 1)) hk₀
    have hzero : layerProj b I_part (j + l) (b k₀) = 0 := by
      rw [layerProj_def, b.proj_apply_basis_mem, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
    rw [hzero, norm_zero]
    exact mul_nonneg (mul_nonneg ht (pow_nonneg hv l)) (norm_nonneg _)
  · have horth := b.ortho k₀ k₀
    rw [h0, map_zero, Pi.single_eq_same] at horth
    exact one_ne_zero horth.symm

end LayerConeDefs

/-! ### 2. Inclusion in a Single-Layer Cone (`L1543-1544`) -/

section ConeInclusion

private lemma norm_layerProj_two_add_le {I 𝕂 ℱ : Type*} [NontriviallyNormedField 𝕂]
    [NormedAddCommGroup ℱ] [NormedSpace 𝕂 ℱ]
    {b : UnconditionalSchauderBasis I 𝕂 ℱ} {I_part : ℕ → Finset I} {t v : ℝ} {f : ℱ}
    (hf : f ∈ multiLayerCone b I_part t v) (m : ℕ) :
    ‖layerProj b I_part (2 + m) f‖ ≤ t * v ^ (m + 1) * ‖layerProj b I_part 1 f‖ := by
  have h1 := mem_multiLayerCone_iff.mp hf 1 (m + 1) le_rfl (by omega)
  simpa only [show (1 : ℕ) + (m + 1) = 2 + m by omega] using h1

private lemma hasSum_geometric_layerProj_bound {I 𝕂 ℱ : Type*} [NontriviallyNormedField 𝕂]
    [NormedAddCommGroup ℱ] [NormedSpace 𝕂 ℱ]
    (b : UnconditionalSchauderBasis I 𝕂 ℱ) (I_part : ℕ → Finset I)
    {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1) (t : ℝ) (f : ℱ) :
    HasSum (fun m : ℕ ↦ t * v ^ (m + 1) * ‖layerProj b I_part 1 f‖)
      ((t * v / (1 - v)) * ‖layerProj b I_part 1 f‖) := by
  have hgeom := (hasSum_geometric_of_lt_one hv0 hv1).mul_left (t * v * ‖layerProj b I_part 1 f‖)
  have hfun : (fun m : ℕ ↦ t * v * ‖layerProj b I_part 1 f‖ * v ^ m) =
      fun m : ℕ ↦ t * v ^ (m + 1) * ‖layerProj b I_part 1 f‖ := by
    ext m; rw [pow_succ']; ring
  have hlim : t * v * ‖layerProj b I_part 1 f‖ * (1 - v)⁻¹ =
      (t * v / (1 - v)) * ‖layerProj b I_part 1 f‖ := by
    rw [div_eq_mul_inv]; ring
  rw [hfun, hlim] at hgeom
  exact hgeom

/-- Layer-1 projection bound relative to `T := b.proj (I_part 0 ∪ I_part 1)` in a Banach space:
`‖layerProj b I_part 1 f‖ ≤ K * ‖T f‖` with `K := (b.nnnormProjBound : ℝ)`. -/
theorem norm_layerProj_one_le_proj_union {I 𝕂 ℱ : Type*} [NontriviallyNormedField 𝕂]
    [NormedAddCommGroup ℱ] [NormedSpace 𝕂 ℱ] [CompleteSpace ℱ] [DecidableEq I]
    (b : UnconditionalSchauderBasis I 𝕂 ℱ) (I_part : ℕ → Finset I) (f : ℱ) :
    ‖layerProj b I_part 1 f‖ ≤
      (b.nnNormProjBound : ℝ) * ‖b.proj (I_part 0 ∪ I_part 1) f‖ := by
  calc ‖layerProj b I_part 1 f‖
      = ‖b.proj (I_part 1) (b.proj (I_part 0 ∪ I_part 1) f)‖ := by
          rw [layerProj_one_comp_proj_zero_one]
    _ ≤ ‖b.proj (I_part 1)‖ * ‖b.proj (I_part 0 ∪ I_part 1) f‖ :=
          (b.proj (I_part 1)).le_opNorm _
    _ ≤ (b.nnNormProjBound : ℝ) * ‖b.proj (I_part 0 ∪ I_part 1) f‖ :=
          mul_le_mul_of_nonneg_right (b.norm_proj_le_nnNormProjBound (I_part 1)) (norm_nonneg _)

/-- Geometric tail norm bound for `f ∈ multiLayerCone b I_part t v` via `layerProj 1 f`. -/
theorem tsum_norm_layerProj_tail_le_layerProj_one {I 𝕂 ℱ : Type*} [NontriviallyNormedField 𝕂]
    [NormedAddCommGroup ℱ] [NormedSpace 𝕂 ℱ]
    (b : UnconditionalSchauderBasis I 𝕂 ℱ) (I_part : ℕ → Finset I)
    {t v : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1) {f : ℱ}
    (hf : f ∈ multiLayerCone b I_part t v) :
    Summable (fun m : ℕ ↦ ‖layerProj b I_part (2 + m) f‖) ∧
      ∑' m : ℕ, ‖layerProj b I_part (2 + m) f‖ ≤
        (t * v / (1 - v)) * ‖layerProj b I_part 1 f‖ := by
  have hgeom := hasSum_geometric_layerProj_bound b I_part hv0 hv1 t f
  have hle : ∀ m : ℕ, ‖layerProj b I_part (2 + m) f‖ ≤
      t * v ^ (m + 1) * ‖layerProj b I_part 1 f‖ :=
    norm_layerProj_two_add_le hf
  have hsum : Summable (fun m : ℕ ↦ ‖layerProj b I_part (2 + m) f‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hgeom.summable
  exact ⟨hsum, hsum.tsum_le_tsum hle hgeom.summable |>.trans_eq hgeom.tsum_eq⟩

/-- Geometric tail norm bound relative to `T := b.proj (I_part 0 ∪ I_part 1)`. -/
theorem tsum_norm_layerProj_tail_le {I 𝕂 ℱ : Type*} [NontriviallyNormedField 𝕂]
    [NormedAddCommGroup ℱ] [NormedSpace 𝕂 ℱ] [CompleteSpace ℱ] [DecidableEq I]
    (b : UnconditionalSchauderBasis I 𝕂 ℱ) (I_part : ℕ → Finset I)
    {t v : ℝ} (ht : 0 ≤ t) (hv0 : 0 ≤ v) (hv1 : v < 1) {f : ℱ}
    (hf : f ∈ multiLayerCone b I_part t v) :
    ∑' m : ℕ, ‖layerProj b I_part (2 + m) f‖ ≤
      ((b.nnNormProjBound : ℝ) * t * v / (1 - v)) * ‖b.proj (I_part 0 ∪ I_part 1) f‖ := by
  have htail := (tsum_norm_layerProj_tail_le_layerProj_one b I_part hv0 hv1 hf).2
  have hcoeff : 0 ≤ t * v / (1 - v) := div_nonneg (mul_nonneg ht hv0) (sub_pos.mpr hv1).le
  calc ∑' m : ℕ, ‖layerProj b I_part (2 + m) f‖
      ≤ (t * v / (1 - v)) * ‖layerProj b I_part 1 f‖ := htail
    _ ≤ (t * v / (1 - v)) *
          ((b.nnNormProjBound : ℝ) * ‖b.proj (I_part 0 ∪ I_part 1) f‖) :=
        mul_le_mul_of_nonneg_left (norm_layerProj_one_le_proj_union b I_part f) hcoeff
    _ = ((b.nnNormProjBound : ℝ) * t * v / (1 - v)) * ‖b.proj (I_part 0 ∪ I_part 1) f‖ := by
        ring

/-- Tail remainder bound `‖f - T f‖ ≤ (t * v / (1 - v)) * ‖layerProj b I_part 1 f‖` for
`T := b.proj (I_part 0 ∪ I_part 1)` and `f ∈ multiLayerCone b I_part t v`. -/
theorem norm_sub_proj_zero_one_le {I 𝕂 ℱ : Type*} [DecidableEq I] [NontriviallyNormedField 𝕂]
    [NormedAddCommGroup ℱ] [NormedSpace 𝕂 ℱ]
    (b : UnconditionalSchauderBasis I 𝕂 ℱ) {I_part : ℕ → Finset I}
    (hpart : IsLayerPartition I_part) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1) (t : ℝ)
    {f : ℱ} (hf : f ∈ multiLayerCone b I_part t v) :
    ‖f - b.proj (I_part 0 ∪ I_part 1) f‖ ≤ (t * v / (1 - v)) * ‖layerProj b I_part 1 f‖ :=
  (hasSum_layerProj_tail b hpart f).norm_le_of_bounded
    (hasSum_geometric_layerProj_bound b I_part hv0 hv1 t f)
    (norm_layerProj_two_add_le hf)

/-- Single-layer cone norm inequality (`L1543-1544`):
`‖f‖ ≤ (1 + K * t * v / (1 - v)) * ‖T f‖` for `f ∈ multiLayerCone b I_part t v`, where
`T := b.proj (I_part 0 ∪ I_part 1)` and `K := (b.nnnormProjBound : ℝ)`. -/
theorem norm_le_of_mem_multiLayerCone {I 𝕂 ℱ : Type*} [DecidableEq I]
    [NontriviallyNormedField 𝕂] [NormedAddCommGroup ℱ] [NormedSpace 𝕂 ℱ] [CompleteSpace ℱ]
    (b : UnconditionalSchauderBasis I 𝕂 ℱ) {I_part : ℕ → Finset I}
    (hpart : IsLayerPartition I_part) {t v : ℝ} (ht : 0 ≤ t) (hv0 : 0 ≤ v) (hv1 : v < 1)
    {f : ℱ} (hf : f ∈ multiLayerCone b I_part t v) :
    ‖f‖ ≤ (1 + (b.nnNormProjBound : ℝ) * t * v / (1 - v)) *
      ‖b.proj (I_part 0 ∪ I_part 1) f‖ := by
  let T := b.proj (I_part 0 ∪ I_part 1)
  have hcoeff : 0 ≤ t * v / (1 - v) := div_nonneg (mul_nonneg ht hv0) (sub_pos.mpr hv1).le
  calc ‖f‖ = ‖T f + (f - T f)‖ := by rw [add_sub_cancel]
    _ ≤ ‖T f‖ + ‖f - T f‖ := norm_add_le _ _
    _ ≤ ‖T f‖ + (t * v / (1 - v)) * ‖layerProj b I_part 1 f‖ :=
        add_le_add le_rfl (norm_sub_proj_zero_one_le b hpart hv0 hv1 t hf)
    _ ≤ ‖T f‖ + (t * v / (1 - v)) * ((b.nnNormProjBound : ℝ) * ‖T f‖) :=
        add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (norm_layerProj_one_le_proj_union b I_part f) hcoeff)
    _ = (1 + (b.nnNormProjBound : ℝ) * t * v / (1 - v)) * ‖T f‖ := by ring

/-- Inclusion of `multiLayerCone b I_part t v` in a single-layer cone (`L1543-1544`):
`multiLayerCone b I_part t v` is contained in
`inflationCone (b.proj (I_part 0 ∪ I_part 1)) (1 + K * t * v / (1 - v))`,
where `K := (b.nnnormProjBound : ℝ)`. -/
theorem multiLayerCone_subset_inflationCone {I 𝕂 ℱ : Type*} [DecidableEq I]
    [NontriviallyNormedField 𝕂] [NormedAddCommGroup ℱ] [NormedSpace 𝕂 ℱ] [CompleteSpace ℱ]
    (b : UnconditionalSchauderBasis I 𝕂 ℱ) {I_part : ℕ → Finset I}
    (hpart : IsLayerPartition I_part) {t v : ℝ} (ht : 0 ≤ t) (hv0 : 0 ≤ v) (hv1 : v < 1) :
    multiLayerCone b I_part t v ⊆
      inflationCone (b.proj (I_part 0 ∪ I_part 1))
        (1 + (b.nnNormProjBound : ℝ) * t * v / (1 - v)) :=
  fun _ hf ↦ mem_inflationCone_iff.mpr (norm_le_of_mem_multiLayerCone b hpart ht hv0 hv1 hf)

/-- When `I_part 0 = ∅`, `T := b.proj (I_part 0 ∪ I_part 1)` reduces to `layerProj b I_part 1`,
and the basis projection constant `K` is unneeded:
`‖f‖ ≤ (1 + t * v / (1 - v)) * ‖layerProj b I_part 1 f‖`. -/
theorem norm_le_of_mem_multiLayerCone_of_zero_empty {I 𝕂 ℱ : Type*}
    [NontriviallyNormedField 𝕂] [NormedAddCommGroup ℱ] [NormedSpace 𝕂 ℱ]
    (b : UnconditionalSchauderBasis I 𝕂 ℱ) {I_part : ℕ → Finset I}
    (hpart : IsLayerPartition I_part) (h0 : I_part 0 = ∅)
    {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1) (t : ℝ)
    {f : ℱ} (hf : f ∈ multiLayerCone b I_part t v) :
    ‖f‖ ≤ (1 + t * v / (1 - v)) * ‖layerProj b I_part 1 f‖ := by
  classical
  have hunion : I_part 0 ∪ I_part 1 = I_part 1 := by rw [h0, Finset.empty_union]
  have hsub := norm_sub_proj_zero_one_le b hpart hv0 hv1 t hf
  rw [hunion, ← layerProj_def] at hsub
  calc ‖f‖ = ‖layerProj b I_part 1 f + (f - layerProj b I_part 1 f)‖ := by rw [add_sub_cancel]
    _ ≤ ‖layerProj b I_part 1 f‖ + ‖f - layerProj b I_part 1 f‖ := norm_add_le _ _
    _ ≤ ‖layerProj b I_part 1 f‖ + (t * v / (1 - v)) * ‖layerProj b I_part 1 f‖ :=
        add_le_add le_rfl hsub
    _ = (1 + t * v / (1 - v)) * ‖layerProj b I_part 1 f‖ := by ring

/-- When `I_part 0 = ∅`, `multiLayerCone b I_part t v` is contained in the single-layer cone
`inflationCone (layerProj b I_part 1) (1 + t * v / (1 - v))`. -/
theorem multiLayerCone_subset_inflationCone_of_zero_empty {I 𝕂 ℱ : Type*}
    [NontriviallyNormedField 𝕂] [NormedAddCommGroup ℱ] [NormedSpace 𝕂 ℱ]
    (b : UnconditionalSchauderBasis I 𝕂 ℱ) {I_part : ℕ → Finset I}
    (hpart : IsLayerPartition I_part) (h0 : I_part 0 = ∅)
    {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1) (t : ℝ) :
    multiLayerCone b I_part t v ⊆
      inflationCone (layerProj b I_part 1) (1 + t * v / (1 - v)) :=
  fun _ hf ↦ mem_inflationCone_iff.mpr
    (norm_le_of_mem_multiLayerCone_of_zero_empty b hpart h0 hv0 hv1 t hf)

end ConeInclusion

/-! ### 3. Carry-Over Solvability and Cost Bounds (`L1544`) -/

section CarryOverSolvability

private def restrictVarAlg {𝕂 ℱ 𝒢 : Type*} {Λ : Set (ℱ → 𝕂)} {F₁ F₂ : Set ℱ}
    (hsub : F₁ ⊆ F₂) (A : VarAlg 𝕂 ℱ 𝒢 Λ F₂) : VarAlg 𝕂 ℱ 𝒢 Λ F₁ where
  info :=
    { nextMeas := A.info.nextMeas
      mem_pool := A.info.mem_pool
      stop := A.info.stop
      terminates := fun f hf ↦ A.info.terminates f (hsub hf) }
  recovery := A.recovery

private lemma restrictVarAlg_cost {𝕂 ℱ 𝒢 : Type*} {Λ : Set (ℱ → 𝕂)} {F₁ F₂ : Set ℱ}
    (hsub : F₁ ⊆ F₂) (A : VarAlg 𝕂 ℱ 𝒢 Λ F₂) (f : ℱ) :
    (restrictVarAlg hsub A).cost f = A.cost f := rfl

private lemma restrictVarAlg_eval {𝕂 ℱ 𝒢 : Type*} {Λ : Set (ℱ → 𝕂)} {F₁ F₂ : Set ℱ}
    (hsub : F₁ ⊆ F₂) (A : VarAlg 𝕂 ℱ 𝒢 Λ F₂) (f : ℱ) :
    (restrictVarAlg hsub A).eval f = A.eval f := rfl

private lemma cor_cost_on_cone_subset {𝕂 : Type*} [RCLike 𝕂] {I ℱ 𝒢 : Type*}
    [NormedAddCommGroup ℱ] [NormedSpace 𝕂 ℱ] [CompleteSpace ℱ]
    [NormedAddCommGroup 𝒢] [NormedSpace 𝕂 𝒢] [CompleteSpace 𝒢]
    (d : DiagonalOperatorData 𝕂 (I := I) (ℱ := ℱ) (𝒢 := 𝒢))
    (I₀ : Finset I) (hI₀ : I₀.Nonempty)
    {Λ : Set (ℱ → 𝕂)} (hΛ : ∀ L ∈ Λ, IsLinearMap 𝕂 L) (hΛ_ne : Λ.Nonempty)
    {t' : ℝ} (ht' : 0 < t')
    (hS : IsUniformlySolvable d.S (Metric.closedBall (0 : ℱ) 1) Λ)
    {C : Set ℱ} (hsub : C ⊆ inflationCone (d.basisProj I₀) t') :
    let T := d.basisProj I₀
    let Q := d.targetProj I₀
    let S₀ := d.restrictEquiv I₀
    let ε₀ : ℝ := (5 * t' * ‖S₀.symm.toContinuousLinearMap‖ * ‖Q‖)⁻¹
    let c : ℝ := (7 * t' * ‖T‖)⁻¹
    0 < ε₀ ∧ 0 < c ∧ IsWeaklySolvable d.S C Λ ∧
      ∀ ε : ℝ, 0 < ε →
        ∃ A : VarAlg 𝕂 ℱ 𝒢 Λ C,
          IsEpsApprox A d.S ε ∧
          (A.cost 0 : ℕ∞) ≤ 2 * infoComp ε₀ d.S (Metric.closedBall (0 : ℱ) 1) Λ ∧
          ∀ f ∈ C, f ≠ 0 →
            (A.cost f : ℕ∞) ≤
              2 * infoComp (min ε₀ (c * ε / ‖f‖)) d.S (Metric.closedBall (0 : ℱ) 1) Λ := by
  obtain ⟨hε₀, hc, _, hbound⟩ := cor_cost_on_cone d I₀ hI₀ hΛ hΛ_ne ht' hS
  have hcost : ∀ ε : ℝ, 0 < ε →
      ∃ A : VarAlg 𝕂 ℱ 𝒢 Λ C,
        IsEpsApprox A d.S ε ∧
        (A.cost 0 : ℕ∞) ≤
          2 * infoComp
            (5 * t' * ‖(d.restrictEquiv I₀).symm.toContinuousLinearMap‖ * ‖d.targetProj I₀‖)⁻¹
            d.S (Metric.closedBall (0 : ℱ) 1) Λ ∧
        ∀ f ∈ C, f ≠ 0 →
          (A.cost f : ℕ∞) ≤
            2 * infoComp
              (min (5 * t' * ‖(d.restrictEquiv I₀).symm.toContinuousLinearMap‖ *
                ‖d.targetProj I₀‖)⁻¹ ((7 * t' * ‖d.basisProj I₀‖)⁻¹ * ε / ‖f‖))
              d.S (Metric.closedBall (0 : ℱ) 1) Λ := by
    intro ε hε
    obtain ⟨A', hA'_eps, hA'0, hA'_cost⟩ := hbound ε hε
    refine ⟨restrictVarAlg hsub A', fun f hf ↦ ?_, ?_, fun f hf hf0 ↦ ?_⟩
    · rw [restrictVarAlg_eval]
      exact hA'_eps f (hsub hf)
    · rw [restrictVarAlg_cost]
      exact hA'0
    · rw [restrictVarAlg_cost]
      exact hA'_cost f (hsub hf) hf0
  refine ⟨hε₀, hc, fun ε hε ↦ ?_, hcost⟩
  obtain ⟨A, hA_eps, _⟩ := hcost ε hε
  exact ⟨A, hA_eps⟩

/-- Solvability and complexity carry-over on multi-layer cones (`L1543-1544`): in the
diagonal-operator setting, for nonempty `I₀ := I_part 0 ∪ I_part 1`, if `(S, B_ℱ, Λ)` is uniformly
solvable, then `(S, 𝒞̃, Λ)` is weakly solvable, `ε₀ > 0`, `c > 0`, and `A_ε` satisfies Corollary 2's
two-factor `2 * infoComp` bound on `𝒞̃ := multiLayerCone d.u I_part t v` (with `(A_ε.cost 0 : ℕ∞)`
bounded via `ε₀` and `f ∈ 𝒞̃ \ {0}` bounded via `min ε₀ (c * ε / ‖f‖)`). -/
theorem multiLayerCone_weaklySolvable_and_cost {𝕂 : Type*} [RCLike 𝕂] {I ℱ 𝒢 : Type*}
    [DecidableEq I]
    [NormedAddCommGroup ℱ] [NormedSpace 𝕂 ℱ] [CompleteSpace ℱ]
    [NormedAddCommGroup 𝒢] [NormedSpace 𝕂 𝒢] [CompleteSpace 𝒢]
    (d : DiagonalOperatorData 𝕂 (I := I) (ℱ := ℱ) (𝒢 := 𝒢))
    {I_part : ℕ → Finset I} (hpart : IsLayerPartition I_part)
    (hI₀ : (I_part 0 ∪ I_part 1).Nonempty)
    {Λ : Set (ℱ → 𝕂)} (hΛ : ∀ L ∈ Λ, IsLinearMap 𝕂 L) (hΛ_ne : Λ.Nonempty)
    {t v : ℝ} (ht : 0 ≤ t) (hv0 : 0 ≤ v) (hv1 : v < 1)
    (hS : IsUniformlySolvable d.S (Metric.closedBall (0 : ℱ) 1) Λ) :
    let I₀ := I_part 0 ∪ I_part 1
    let T := d.basisProj I₀
    let Q := d.targetProj I₀
    let S₀ := d.restrictEquiv I₀
    let K : ℝ := (d.u.nnNormProjBound : ℝ)
    let t' : ℝ := 1 + K * t * v / (1 - v)
    let C_tilde := multiLayerCone d.u I_part t v
    let ε₀ : ℝ := (5 * t' * ‖S₀.symm.toContinuousLinearMap‖ * ‖Q‖)⁻¹
    let c : ℝ := (7 * t' * ‖T‖)⁻¹
    0 < ε₀ ∧ 0 < c ∧ IsWeaklySolvable d.S C_tilde Λ ∧
      ∀ ε : ℝ, 0 < ε →
        ∃ A : VarAlg 𝕂 ℱ 𝒢 Λ C_tilde,
          IsEpsApprox A d.S ε ∧
          (A.cost 0 : ℕ∞) ≤ 2 * infoComp ε₀ d.S (Metric.closedBall (0 : ℱ) 1) Λ ∧
          ∀ f ∈ C_tilde, f ≠ 0 →
            (A.cost f : ℕ∞) ≤
              2 * infoComp (min ε₀ (c * ε / ‖f‖)) d.S (Metric.closedBall (0 : ℱ) 1) Λ := by
  intro I₀ T Q S₀ K t' C_tilde ε₀ c
  have ht'_pos : 0 < t' := by
    have hrem : 0 ≤ K * t * v / (1 - v) :=
      div_nonneg (mul_nonneg (mul_nonneg d.u.nnNormProjBound.coe_nonneg ht) hv0)
        (sub_pos.mpr hv1).le
    linarith
  have hsub : C_tilde ⊆ inflationCone T t' := by
    simpa only [C_tilde, T, I₀, DiagonalOperatorData.basisProj_def, t', K] using
      multiLayerCone_subset_inflationCone d.u hpart ht hv0 hv1
  exact cor_cost_on_cone_subset d I₀ hI₀ hΛ hΛ_ne ht'_pos hS hsub

/-- When `I_part 0 = ∅` and `I_part 1` is nonempty, solvability and complexity carry over on
`multiLayerCone d.u I_part t v` using `I₁ := I_part 1` and `t' := 1 + t * v / (1 - v)`. -/
theorem multiLayerCone_weaklySolvable_and_cost_of_zero_empty {𝕂 : Type*} [RCLike 𝕂]
    {I ℱ 𝒢 : Type*}
    [NormedAddCommGroup ℱ] [NormedSpace 𝕂 ℱ] [CompleteSpace ℱ]
    [NormedAddCommGroup 𝒢] [NormedSpace 𝕂 𝒢] [CompleteSpace 𝒢]
    (d : DiagonalOperatorData 𝕂 (I := I) (ℱ := ℱ) (𝒢 := 𝒢))
    {I_part : ℕ → Finset I} (hpart : IsLayerPartition I_part) (h0 : I_part 0 = ∅)
    (hI₁ : (I_part 1).Nonempty)
    {Λ : Set (ℱ → 𝕂)} (hΛ : ∀ L ∈ Λ, IsLinearMap 𝕂 L) (hΛ_ne : Λ.Nonempty)
    {t v : ℝ} (ht : 0 ≤ t) (hv0 : 0 ≤ v) (hv1 : v < 1)
    (hS : IsUniformlySolvable d.S (Metric.closedBall (0 : ℱ) 1) Λ) :
    let I₁ := I_part 1
    let T := d.basisProj I₁
    let Q := d.targetProj I₁
    let S₀ := d.restrictEquiv I₁
    let t' : ℝ := 1 + t * v / (1 - v)
    let C_tilde := multiLayerCone d.u I_part t v
    let ε₀ : ℝ := (5 * t' * ‖S₀.symm.toContinuousLinearMap‖ * ‖Q‖)⁻¹
    let c : ℝ := (7 * t' * ‖T‖)⁻¹
    0 < ε₀ ∧ 0 < c ∧ IsWeaklySolvable d.S C_tilde Λ ∧
      ∀ ε : ℝ, 0 < ε →
        ∃ A : VarAlg 𝕂 ℱ 𝒢 Λ C_tilde,
          IsEpsApprox A d.S ε ∧
          (A.cost 0 : ℕ∞) ≤ 2 * infoComp ε₀ d.S (Metric.closedBall (0 : ℱ) 1) Λ ∧
          ∀ f ∈ C_tilde, f ≠ 0 →
            (A.cost f : ℕ∞) ≤
              2 * infoComp (min ε₀ (c * ε / ‖f‖)) d.S (Metric.closedBall (0 : ℱ) 1) Λ := by
  intro I₁ T Q S₀ t' C_tilde ε₀ c
  have ht'_pos : 0 < t' := by
    have hrem : 0 ≤ t * v / (1 - v) :=
      div_nonneg (mul_nonneg ht hv0) (sub_pos.mpr hv1).le
    linarith
  have hsub : C_tilde ⊆ inflationCone T t' := by
    simpa only [C_tilde, T, I₁, DiagonalOperatorData.basisProj_def, ← layerProj_def, t'] using
      multiLayerCone_subset_inflationCone_of_zero_empty d.u hpart h0 hv0 hv1 t
  exact cor_cost_on_cone_subset d I₁ hI₁ hΛ hΛ_ne ht'_pos hS hsub

end CarryOverSolvability

/-! ### 4. Non-Degenerate Joint-Hypothesis Witnesses -/

section Witness

private abbrev witnessSeqSpace : Type := lp (fun _ : ℕ ↦ ℝ) 2

private def witnessBasis : HilbertBasis ℕ ℝ witnessSeqSpace :=
  ⟨LinearIsometryEquiv.refl ℝ witnessSeqSpace⟩

private lemma witnessBasis_apply (k : ℕ) :
    witnessBasis k = lp.single 2 k (1 : ℝ) := by
  rw [← witnessBasis.repr_symm_single k]
  rfl

private lemma witnessBasis_coord (k : ℕ) (f : witnessSeqSpace) :
    witnessBasis.toUnconditionalSchauderBasis.coord k f = f k := by
  change inner ℝ (witnessBasis k) f = f k
  rw [← witnessBasis.repr_apply_apply]
  rfl

private def witnessSigma (k : ℕ) : ℝ := ((k : ℝ) + 1)⁻¹

private lemma witnessSigma_pos (k : ℕ) : 0 < witnessSigma k := by
  dsimp only [witnessSigma]
  positivity

private lemma witnessSigma_le_one (k : ℕ) : witnessSigma k ≤ 1 := by
  dsimp only [witnessSigma]
  exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])

private lemma witnessSigma_strictAnti : StrictAnti witnessSigma := by
  intro a b hab
  dsimp only [witnessSigma]
  exact inv_strictAnti₀ (by positivity) (by exact_mod_cast Nat.succ_lt_succ hab)

private lemma lp_norm_le_mul_of_pointwise {C : ℝ} (hC : 0 ≤ C)
    (g f : witnessSeqSpace) (hpt : ∀ k : ℕ, ‖g k‖ ≤ C * ‖f k‖) :
    ‖g‖ ≤ C * ‖f‖ := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hsum_g := (lp.hasSum_norm h2 g).summable
  have hsum_f := (lp.hasSum_norm h2 f).summable
  have hsum_cf : Summable (fun k : ℕ ↦ C ^ (2 : ℝ≥0∞).toReal * ‖f k‖ ^ (2 : ℝ≥0∞).toReal) :=
    hsum_f.mul_left _
  have hterm : ∀ k : ℕ,
      ‖g k‖ ^ (2 : ℝ≥0∞).toReal ≤ C ^ (2 : ℝ≥0∞).toReal * ‖f k‖ ^ (2 : ℝ≥0∞).toReal := by
    intro k
    rw [← Real.mul_rpow hC (norm_nonneg (f k))]
    exact Real.rpow_le_rpow (norm_nonneg _) (hpt k) h2.le
  have hpow_le : ‖g‖ ^ (2 : ℝ≥0∞).toReal ≤ (C * ‖f‖) ^ (2 : ℝ≥0∞).toReal := by
    calc ‖g‖ ^ (2 : ℝ≥0∞).toReal
        = ∑' k : ℕ, ‖g k‖ ^ (2 : ℝ≥0∞).toReal := (lp.hasSum_norm h2 g).tsum_eq.symm
      _ ≤ ∑' k : ℕ, C ^ (2 : ℝ≥0∞).toReal * ‖f k‖ ^ (2 : ℝ≥0∞).toReal :=
          hsum_g.tsum_le_tsum hterm hsum_cf
      _ = C ^ (2 : ℝ≥0∞).toReal * ∑' k : ℕ, ‖f k‖ ^ (2 : ℝ≥0∞).toReal := tsum_mul_left
      _ = C ^ (2 : ℝ≥0∞).toReal * ‖f‖ ^ (2 : ℝ≥0∞).toReal := by
          rw [(lp.hasSum_norm h2 f).tsum_eq]
      _ = (C * ‖f‖) ^ (2 : ℝ≥0∞).toReal := (Real.mul_rpow hC (norm_nonneg f)).symm
  exact (Real.rpow_le_rpow_iff (norm_nonneg g) (mul_nonneg hC (norm_nonneg f)) h2).mp hpow_le

private lemma witnessDiagOp_mem (f : witnessSeqSpace) :
    Memℓp (fun k : ℕ ↦ witnessSigma k * f k) 2 := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [memℓp_gen_iff h2]
  refine (lp.memℓp f).summable h2 |>.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
  refine Real.rpow_le_rpow (norm_nonneg _) ?_ h2.le
  calc ‖witnessSigma k * f k‖
      = witnessSigma k * ‖f k‖ := by
        rw [norm_mul, Real.norm_of_nonneg (witnessSigma_pos k).le]
    _ ≤ 1 * ‖f k‖ := mul_le_mul_of_nonneg_right (witnessSigma_le_one k) (norm_nonneg _)
    _ = ‖f k‖ := one_mul _

private def witnessDiagOp : witnessSeqSpace →L[ℝ] witnessSeqSpace :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun k ↦ witnessSigma k * f k, witnessDiagOp_mem f⟩
      map_add' := fun f g ↦ by
        ext k
        simp only [lp.coeFn_add, Pi.add_apply, mul_add]
      map_smul' := fun c f ↦ by
        ext k
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
    1
    (fun f ↦ lp_norm_le_mul_of_pointwise zero_le_one _ f fun k ↦ by
      change ‖witnessSigma k * f k‖ ≤ 1 * ‖f k‖
      rw [norm_mul, Real.norm_of_nonneg (witnessSigma_pos k).le, one_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (witnessSigma_le_one k))

private lemma witnessDiagOp_diag (k : ℕ) :
    witnessDiagOp (witnessBasis k) = witnessSigma k • witnessBasis k := by
  ext j
  change witnessSigma j * (witnessBasis k) j = (witnessSigma k • witnessBasis k) j
  rw [witnessBasis_apply, lp.coeFn_smul, lp.coeFn_single, Pi.smul_apply, smul_eq_mul,
    Pi.single_apply]
  split_ifs with h
  · subst h; rfl
  · simp

private def witnessPool : Set (witnessSeqSpace → ℝ) :=
  Set.range (fun k : ℕ ↦ (witnessBasis.toUnconditionalSchauderBasis.coord k :
    witnessSeqSpace → ℝ))

private lemma witnessPool_linear : ∀ L ∈ witnessPool, IsLinearMap ℝ L := by
  rintro _ ⟨k, rfl⟩
  exact (witnessBasis.toUnconditionalSchauderBasis.coord k).toLinearMap.isLinear

private lemma witness_isUniformlySolvable :
    IsUniformlySolvable witnessDiagOp (Metric.closedBall (0 : witnessSeqSpace) 1) witnessPool := by
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  have hn' : ((n : ℝ) + 1)⁻¹ ≤ ε := by simpa only [one_div] using hn.le
  let N : InfoMapping n ℝ witnessSeqSpace witnessPool :=
    InfoMapping.nonAdaptive
      (fun j : Fin n ↦
        (witnessBasis.toUnconditionalSchauderBasis.coord j.1 : witnessSeqSpace → ℝ))
      (fun j ↦ ⟨j.1, rfl⟩)
  let A : Alg n ℝ witnessSeqSpace witnessSeqSpace witnessPool :=
    Alg.mk N (fun y ↦ ∑ j : Fin n, (witnessSigma j.1 * y j) • witnessBasis j.1)
  refine ⟨n, A, ?_⟩
  rw [worstCaseErr_def]
  refine iSup₂_le fun f hf ↦ ?_
  rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
  refine ENNReal.ofReal_le_ofReal ?_
  have hA_coord : ∀ k : ℕ, (A.eval f) k = if k < n then witnessSigma k * f k else 0 := by
    intro k
    have hN : ∀ j : Fin n, N.eval f j = f j.1 := fun j ↦ by
      dsimp only [N]
      rw [InfoMapping.eval_apply]
      exact witnessBasis_coord j.1 f
    dsimp only [A]
    rw [Alg.eval_apply]
    simp_rw [hN]
    simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, witnessBasis_apply,
      lp.coeFn_single, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    by_cases hk : k < n
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]
      rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin n)]
      · simp
      · intro j _ hj
        have hjk : k ≠ j.1 := fun h ↦ hj (Fin.ext h.symm)
        simp [hjk]
      · intro h
        exact absurd (Finset.mem_univ (⟨k, hk⟩ : Fin n)) h
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hjk : k ≠ j.1 := fun h ↦ hk (h ▸ j.2)
      simp [hjk]
  have hpt : ∀ k : ℕ, ‖(witnessDiagOp f - A.eval f) k‖ ≤ ((n : ℝ) + 1)⁻¹ * ‖f k‖ := by
    intro k
    rw [lp.coeFn_sub, Pi.sub_apply]
    change ‖witnessSigma k * f k - (A.eval f) k‖ ≤ ((n : ℝ) + 1)⁻¹ * ‖f k‖
    rw [hA_coord k]
    by_cases hk : k < n
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h), sub_self, norm_zero]
      positivity
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk), sub_zero, norm_mul,
        Real.norm_of_nonneg (witnessSigma_pos k).le]
      have hnk : n ≤ k := not_lt.mp hk
      have hle : witnessSigma k ≤ ((n : ℝ) + 1)⁻¹ := by
        dsimp only [witnessSigma]
        exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hnk)
      exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
  have hnorm : ‖witnessDiagOp f - A.eval f‖ ≤ ((n : ℝ) + 1)⁻¹ * ‖f‖ :=
    lp_norm_le_mul_of_pointwise (by positivity) _ f hpt
  have hf1 : ‖f‖ ≤ 1 := mem_closedBall_zero_iff.mp hf
  calc ‖witnessDiagOp f - A.eval f‖
      ≤ ((n : ℝ) + 1)⁻¹ * ‖f‖ := hnorm
    _ ≤ ((n : ℝ) + 1)⁻¹ * 1 := mul_le_mul_of_nonneg_left hf1 (by positivity)
    _ = ((n : ℝ) + 1)⁻¹ := mul_one _
    _ ≤ ε := hn'

private def witnessPart (j : ℕ) : Finset ℕ := Finset.Ico (2 * j) (2 * j + 2)

private lemma witnessPart_isLayerPartition : IsLayerPartition witnessPart := by
  refine ⟨fun i j hij ↦ Finset.disjoint_left.mpr fun k hi hj ↦ ?_, ?_⟩
  · simp only [witnessPart, Finset.mem_Ico] at hi hj
    omega
  · ext k
    simp only [Set.mem_iUnion, Finset.mem_coe, witnessPart, Finset.mem_Ico, Set.mem_univ,
      iff_true]
    exact ⟨k / 2, by omega, by omega⟩

private lemma witnessPart_nonempty (j : ℕ) : (witnessPart j).Nonempty :=
  ⟨2 * j, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩

private def witnessPartZeroEmpty : ℕ → Finset ℕ
  | 0 => ∅
  | j + 1 => Finset.Ico (2 * j) (2 * j + 2)

private lemma witnessPartZeroEmpty_isLayerPartition : IsLayerPartition witnessPartZeroEmpty := by
  refine ⟨fun i j hij ↦ Finset.disjoint_left.mpr fun k hi hj ↦ ?_, ?_⟩
  · cases i with
    | zero => simp [witnessPartZeroEmpty] at hi
    | succ i =>
        cases j with
        | zero => simp [witnessPartZeroEmpty] at hj
        | succ j =>
            simp only [witnessPartZeroEmpty, Finset.mem_Ico] at hi hj
            omega
  · ext k
    simp only [Set.mem_iUnion, Finset.mem_coe, Set.mem_univ, iff_true]
    exact ⟨k / 2 + 1, by simp only [witnessPartZeroEmpty, Finset.mem_Ico]; omega⟩

private lemma witnessPartZeroEmpty_nonempty (j : ℕ) (hj : 1 ≤ j) :
    (witnessPartZeroEmpty j).Nonempty := by
  cases j with
  | zero => omega
  | succ j => exact ⟨2 * j, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩

private lemma witness_cone_elem_mem {I_part : ℕ → Finset ℕ} (hpart : IsLayerPartition I_part)
    {k₁ k₂ : ℕ} (hk₁ : k₁ ∈ I_part 1) (hk₂ : k₂ ∈ I_part 2) :
    let b := witnessBasis.toUnconditionalSchauderBasis
    let f : witnessSeqSpace := b k₁ + (1 / 2 : ℝ) • b k₂
    f ∈ multiLayerCone b I_part 1 (1 / 2) ∧ f ≠ 0 ∧
      layerProj b I_part 1 f ≠ 0 ∧ layerProj b I_part 2 f ≠ 0 := by
  intro b f
  have hproj : ∀ j : ℕ, layerProj b I_part j f =
      (if k₁ ∈ I_part j then b k₁ else 0) +
        (1 / 2 : ℝ) • (if k₂ ∈ I_part j then b k₂ else 0) := by
    intro j
    dsimp only [f]
    rw [map_add, map_smul, layerProj_basis_mem, layerProj_basis_mem]
  have hproj1 : layerProj b I_part 1 f = b k₁ := by
    have hk₂_not1 : k₂ ∉ I_part 1 :=
      Finset.disjoint_left.mp (hpart.disjoint (by norm_num : (2 : ℕ) ≠ 1)) hk₂
    rw [hproj 1, ite_eq_left_iff.mpr (fun h ↦ absurd hk₁ h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hk₂_not1), smul_zero, add_zero]
  have hproj2 : layerProj b I_part 2 f = (1 / 2 : ℝ) • b k₂ := by
    have hk₁_not2 : k₁ ∉ I_part 2 :=
      Finset.disjoint_left.mp (hpart.disjoint (by norm_num : (1 : ℕ) ≠ 2)) hk₁
    rw [hproj 2, ite_eq_right_iff.mpr (fun h ↦ absurd h hk₁_not2),
      ite_eq_left_iff.mpr (fun h ↦ absurd hk₂ h), zero_add]
  have hb_norm : ∀ k : ℕ, ‖b k‖ = 1 := fun k ↦ by
    change ‖witnessBasis k‖ = 1
    exact witnessBasis.orthonormal.norm_eq_one k
  have hproj1_ne : layerProj b I_part 1 f ≠ 0 := by
    intro h0
    have hnorm := congrArg norm h0
    rw [hproj1, hb_norm k₁, norm_zero] at hnorm
    norm_num at hnorm
  have hproj2_ne : layerProj b I_part 2 f ≠ 0 := by
    intro h0
    have hnorm := congrArg norm h0
    rw [hproj2, norm_smul, Real.norm_of_nonneg (by norm_num), hb_norm k₂, mul_one,
      norm_zero] at hnorm
    norm_num at hnorm
  have hf_ne : f ≠ 0 := fun h0 ↦ hproj1_ne (by rw [h0, map_zero])
  refine ⟨mem_multiLayerCone_iff.mpr fun j l hj hl ↦ ?_, hf_ne, hproj1_ne, hproj2_ne⟩
  rcases eq_or_lt_of_le (by omega : 2 ≤ j + l) with h2 | hgt
  · have hj1 : j = 1 := by omega
    have hl1 : l = 1 := by omega
    subst hj1 hl1
    rw [← h2, hproj2, hproj1, norm_smul, Real.norm_of_nonneg (by norm_num), hb_norm k₁,
      hb_norm k₂, mul_one, one_mul, pow_one, mul_one]
  · have hk₁_not : k₁ ∉ I_part (j + l) :=
      Finset.disjoint_left.mp (hpart.disjoint (by omega : 1 ≠ j + l)) hk₁
    have hk₂_not : k₂ ∉ I_part (j + l) :=
      Finset.disjoint_left.mp (hpart.disjoint (by omega : 2 ≠ j + l)) hk₂
    have hz : layerProj b I_part (j + l) f = 0 := by
      rw [hproj (j + l), ite_eq_right_iff.mpr (fun h ↦ absurd h hk₁_not),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hk₂_not), smul_zero, add_zero]
    rw [hz, norm_zero]
    positivity

private lemma witnessSeqSpace_not_finiteDimensional : ¬ FiniteDimensional ℝ witnessSeqSpace := by
  intro hfd
  have hfin : Finite ℕ := @LinearIndependent.finite ℝ witnessSeqSpace _ _ _ _ hfd ℕ
    witnessBasis witnessBasis.orthonormal.linearIndependent
  exact @not_finite ℕ _ hfin

/-- Unconditional non-degenerate joint-hypothesis witness for
`multiLayerCone_weaklySolvable_and_cost` on the infinite-dimensional Hilbert space `ℓ²(ℕ, ℝ)` with
strictly decreasing positive singular values `σ k = (k + 1)⁻¹`, non-empty two-element layers
`I_part j = [2j, 2j + 2)`, coordinate functional pool `Λ`, `t = 1`, `v = 1 / 2`, and a nonzero
multi-layer cone element supported across layers `1` and `2`. -/
theorem multiLayerCone_witness :
    ∃ (I_part : ℕ → Finset ℕ)
      (u : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
      (σ : ℕ → ℝ) (hσ : ∀ k, 0 < σ k)
      (S : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)
      (hdiag : ∀ k : ℕ, S (u k) = σ k • u k)
      (Λ : Set (lp (fun _ : ℕ ↦ ℝ) 2 → ℝ))
      (t v : ℝ),
      let d := diagonalOperatorDataOfHilbert u u σ hσ S hdiag
      let I₀ := I_part 0 ∪ I_part 1
      let T := d.basisProj I₀
      let Q := d.targetProj I₀
      let S₀ := d.restrictEquiv I₀
      let K : ℝ := (d.u.nnNormProjBound : ℝ)
      let t' : ℝ := 1 + K * t * v / (1 - v)
      let C_tilde := multiLayerCone d.u I_part t v
      let ε₀ : ℝ := (5 * t' * ‖S₀.symm.toContinuousLinearMap‖ * ‖Q‖)⁻¹
      let c : ℝ := (7 * t' * ‖T‖)⁻¹
      ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      StrictAnti σ ∧
      IsLayerPartition I_part ∧
      (∀ j : ℕ, (I_part j).Nonempty) ∧
      I₀.Nonempty ∧
      (∀ L ∈ Λ, IsLinearMap ℝ L) ∧
      Λ.Nonempty ∧
      0 ≤ t ∧ 0 ≤ v ∧ v < 1 ∧
      IsUniformlySolvable d.S (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) Λ ∧
      GeneralConeAss ℝ d.S T Λ t' ∧
      (∃ f ∈ C_tilde, f ≠ 0 ∧
        layerProj d.u I_part 1 f ≠ 0 ∧ layerProj d.u I_part 2 f ≠ 0) ∧
      0 < ε₀ ∧ 0 < c ∧ IsWeaklySolvable d.S C_tilde Λ ∧
      ∀ ε : ℝ, 0 < ε →
        ∃ A : VarAlg ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (lp (fun _ : ℕ ↦ ℝ) 2) Λ C_tilde,
          IsEpsApprox A d.S ε ∧
          (A.cost 0 : ℕ∞) ≤
            2 * infoComp ε₀ d.S (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) Λ ∧
          ∀ f ∈ C_tilde, f ≠ 0 →
            (A.cost f : ℕ∞) ≤
              2 * infoComp (min ε₀ (c * ε / ‖f‖)) d.S
                (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) Λ := by
  refine ⟨witnessPart, witnessBasis, witnessSigma, witnessSigma_pos, witnessDiagOp,
    witnessDiagOp_diag, witnessPool, 1, 1 / 2, ?_⟩
  have hpart := witnessPart_isLayerPartition
  have hne : ∀ j : ℕ, (witnessPart j).Nonempty := witnessPart_nonempty
  have hI₀ : (witnessPart 0 ∪ witnessPart 1).Nonempty :=
    (hne 0).mono Finset.subset_union_left
  have hΛ : ∀ L ∈ witnessPool, IsLinearMap ℝ L := witnessPool_linear
  have hΛ_ne : witnessPool.Nonempty := ⟨_, 0, rfl⟩
  have ht : (0 : ℝ) ≤ 1 := zero_le_one
  have hv0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hv1 : (1 / 2 : ℝ) < 1 := by norm_num
  let d := diagonalOperatorDataOfHilbert witnessBasis witnessBasis witnessSigma witnessSigma_pos
    witnessDiagOp witnessDiagOp_diag
  have hd_S : d.S = witnessDiagOp :=
    diagonalOperatorDataOfHilbert_S witnessBasis witnessBasis witnessSigma witnessSigma_pos
      witnessDiagOp witnessDiagOp_diag
  have hd_u : d.u = witnessBasis.toUnconditionalSchauderBasis :=
    diagonalOperatorDataOfHilbert_u witnessBasis witnessBasis witnessSigma witnessSigma_pos
      witnessDiagOp witnessDiagOp_diag
  have hS : IsUniformlySolvable d.S (Metric.closedBall (0 : witnessSeqSpace) 1) witnessPool := by
    rw [hd_S]
    exact witness_isUniformlySolvable
  have ht'_pos : 0 < 1 + (d.u.nnNormProjBound : ℝ) * 1 * (1 / 2) / (1 - 1 / 2) := by
    have hrem : 0 ≤ (d.u.nnNormProjBound : ℝ) * 1 * (1 / 2) / (1 - 1 / 2) :=
      div_nonneg (mul_nonneg (mul_nonneg d.u.nnNormProjBound.coe_nonneg ht) hv0)
        (sub_pos.mpr hv1).le
    linarith
  have hAss : GeneralConeAss ℝ d.S (d.basisProj (witnessPart 0 ∪ witnessPart 1))
      witnessPool (1 + (d.u.nnNormProjBound : ℝ) * 1 * (1 / 2) / (1 - 1 / 2)) :=
    ⟨ht'_pos, d.S.toLinearMap.isLinear,
      (d.basisProj (witnessPart 0 ∪ witnessPart 1)).toLinearMap.isLinear, hΛ⟩
  have hk₁ : 2 ∈ witnessPart 1 := by decide
  have hk₂ : 4 ∈ witnessPart 2 := by decide
  have hcone_elem : ∃ f ∈ multiLayerCone d.u witnessPart 1 (1 / 2), f ≠ 0 ∧
      layerProj d.u witnessPart 1 f ≠ 0 ∧ layerProj d.u witnessPart 2 f ≠ 0 := by
    rw [hd_u]
    exact ⟨_, witness_cone_elem_mem hpart hk₁ hk₂⟩
  obtain ⟨hε₀, hc, hweak, hcost⟩ := multiLayerCone_weaklySolvable_and_cost d hpart hI₀ hΛ hΛ_ne
    ht hv0 hv1 hS
  exact ⟨witnessSeqSpace_not_finiteDimensional, witnessSigma_strictAnti, hpart, hne, hI₀, hΛ,
    hΛ_ne, ht, hv0, hv1, hS, hAss, hcone_elem, hε₀, hc, hweak, hcost⟩

/-- Unconditional non-degenerate joint-hypothesis witness for
`multiLayerCone_weaklySolvable_and_cost_of_zero_empty` on `ℓ²(ℕ, ℝ)` with `I_part 0 = ∅`,
non-empty two-element layers `I_part (j + 1) = [2j, 2j + 2)`, strictly decreasing positive singular
values `σ k = (k + 1)⁻¹`, coordinate functional pool `Λ`, `t = 1`, and `v = 1 / 2`. -/
theorem multiLayerCone_of_zero_empty_witness :
    ∃ (I_part : ℕ → Finset ℕ)
      (u : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
      (σ : ℕ → ℝ) (hσ : ∀ k, 0 < σ k)
      (S : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)
      (hdiag : ∀ k : ℕ, S (u k) = σ k • u k)
      (Λ : Set (lp (fun _ : ℕ ↦ ℝ) 2 → ℝ))
      (t v : ℝ),
      let d := diagonalOperatorDataOfHilbert u u σ hσ S hdiag
      let I₁ := I_part 1
      let T := d.basisProj I₁
      let Q := d.targetProj I₁
      let S₀ := d.restrictEquiv I₁
      let t' : ℝ := 1 + t * v / (1 - v)
      let C_tilde := multiLayerCone d.u I_part t v
      let ε₀ : ℝ := (5 * t' * ‖S₀.symm.toContinuousLinearMap‖ * ‖Q‖)⁻¹
      let c : ℝ := (7 * t' * ‖T‖)⁻¹
      ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      StrictAnti σ ∧
      IsLayerPartition I_part ∧
      I_part 0 = ∅ ∧
      (∀ j : ℕ, 1 ≤ j → (I_part j).Nonempty) ∧
      I₁.Nonempty ∧
      (∀ L ∈ Λ, IsLinearMap ℝ L) ∧
      Λ.Nonempty ∧
      0 ≤ t ∧ 0 ≤ v ∧ v < 1 ∧
      IsUniformlySolvable d.S (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) Λ ∧
      GeneralConeAss ℝ d.S T Λ t' ∧
      (∃ f ∈ C_tilde, f ≠ 0 ∧
        layerProj d.u I_part 1 f ≠ 0 ∧ layerProj d.u I_part 2 f ≠ 0) ∧
      0 < ε₀ ∧ 0 < c ∧ IsWeaklySolvable d.S C_tilde Λ ∧
      ∀ ε : ℝ, 0 < ε →
        ∃ A : VarAlg ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (lp (fun _ : ℕ ↦ ℝ) 2) Λ C_tilde,
          IsEpsApprox A d.S ε ∧
          (A.cost 0 : ℕ∞) ≤
            2 * infoComp ε₀ d.S (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) Λ ∧
          ∀ f ∈ C_tilde, f ≠ 0 →
            (A.cost f : ℕ∞) ≤
              2 * infoComp (min ε₀ (c * ε / ‖f‖)) d.S
                (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) Λ := by
  refine ⟨witnessPartZeroEmpty, witnessBasis, witnessSigma, witnessSigma_pos, witnessDiagOp,
    witnessDiagOp_diag, witnessPool, 1, 1 / 2, ?_⟩
  have hpart := witnessPartZeroEmpty_isLayerPartition
  have h0 : witnessPartZeroEmpty 0 = ∅ := rfl
  have hne : ∀ j : ℕ, 1 ≤ j → (witnessPartZeroEmpty j).Nonempty := witnessPartZeroEmpty_nonempty
  have hI₁ : (witnessPartZeroEmpty 1).Nonempty := hne 1 le_rfl
  have hΛ : ∀ L ∈ witnessPool, IsLinearMap ℝ L := witnessPool_linear
  have hΛ_ne : witnessPool.Nonempty := ⟨_, 0, rfl⟩
  have ht : (0 : ℝ) ≤ 1 := zero_le_one
  have hv0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hv1 : (1 / 2 : ℝ) < 1 := by norm_num
  let d := diagonalOperatorDataOfHilbert witnessBasis witnessBasis witnessSigma witnessSigma_pos
    witnessDiagOp witnessDiagOp_diag
  have hd_S : d.S = witnessDiagOp :=
    diagonalOperatorDataOfHilbert_S witnessBasis witnessBasis witnessSigma witnessSigma_pos
      witnessDiagOp witnessDiagOp_diag
  have hd_u : d.u = witnessBasis.toUnconditionalSchauderBasis :=
    diagonalOperatorDataOfHilbert_u witnessBasis witnessBasis witnessSigma witnessSigma_pos
      witnessDiagOp witnessDiagOp_diag
  have hS : IsUniformlySolvable d.S (Metric.closedBall (0 : witnessSeqSpace) 1) witnessPool := by
    rw [hd_S]
    exact witness_isUniformlySolvable
  have ht'_pos : 0 < 1 + (1 : ℝ) * (1 / 2) / (1 - 1 / 2) := by norm_num
  have hAss : GeneralConeAss ℝ d.S (d.basisProj (witnessPartZeroEmpty 1))
      witnessPool (1 + (1 : ℝ) * (1 / 2) / (1 - 1 / 2)) :=
    ⟨ht'_pos, d.S.toLinearMap.isLinear,
      (d.basisProj (witnessPartZeroEmpty 1)).toLinearMap.isLinear, hΛ⟩
  have hk₁ : 0 ∈ witnessPartZeroEmpty 1 := by decide
  have hk₂ : 2 ∈ witnessPartZeroEmpty 2 := by decide
  have hcone_elem : ∃ f ∈ multiLayerCone d.u witnessPartZeroEmpty 1 (1 / 2), f ≠ 0 ∧
      layerProj d.u witnessPartZeroEmpty 1 f ≠ 0 ∧
      layerProj d.u witnessPartZeroEmpty 2 f ≠ 0 := by
    rw [hd_u]
    exact ⟨_, witness_cone_elem_mem hpart hk₁ hk₂⟩
  obtain ⟨hε₀, hc, hweak, hcost⟩ := multiLayerCone_weaklySolvable_and_cost_of_zero_empty d hpart h0
    hI₁ hΛ hΛ_ne ht hv0 hv1 hS
  exact ⟨witnessSeqSpace_not_finiteDimensional, witnessSigma_strictAnti, hpart, h0, hne, hI₁, hΛ,
    hΛ_ne, ht, hv0, hv1, hS, hAss, hcone_elem, hε₀, hc, hweak, hcost⟩

end Witness

end

end Papers.arxiv_2311_15767
