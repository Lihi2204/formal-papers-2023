module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kananart Kuwaranancharoen, Shreyas
   Sundaram, "On the Geometric Convergence of Byzantine-Resilient Distributed Optimization
   Algorithms", arXiv:2305.10810, https://arxiv.org/abs/2305.10810, DOI:
   https://doi.org/10.1137/23m1573410. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_10810.Framework
public import Papers.arxiv_2305_10810.GraphRobustness

/-!
# Byzantine-Resilient Filtering Operations, Weight Redistribution, and Auxiliary Convergence

Filtering primitives (`dist_filt`, `full_mm_filt`, `cw_mm_filt`), regular-agent convex weight
redistribution into rooted row-stochastic mixing matrices, and geometric convergence of auxiliary
iterates `y` from Kananart Kuwaranancharoen and Shreyas Sundaram, *On the Geometric Convergence of
Byzantine-Resilient Distributed Optimization Algorithms* (`arXiv:2305.10810`):

1. **Filtering primitives**: `(F + 1)`-order-statistic filters `distFilt`, `fullMmFilt`, `cwMmFilt`
   (and literal `F`-indexed `distFiltLiteral`, `fullMmFiltLiteral`, `cwMmFiltLiteral`), removed-set
   cardinality bounds (`≤ F`, `≤ 2 * F`, `≤ 2 * d * F`), and regular-range bounds.
2. **Regular weight redistribution**: following Sundaram–Gharesifard (2019),
   `exists_regular_matrix_of_cwMmFilt` and `exists_regular_matrix_of_sdmmfd` produce row-stochastic
   regular mixing matrices with diagonal `≥ ω` and rooted `(ω / 2)`-threshold graphs.
3. **Auxiliary convergence**: `exists_aux_convergence` proves exponential convergence of regular
   auxiliary iterates `y` with strict decay rate `0 < c₂` and coordinatewise interval invariance.

## Main declarations

* `Papers.arxiv_2305_10810.distFilt`, `Papers.arxiv_2305_10810.fullMmFilt`,
  `Papers.arxiv_2305_10810.cwMmFilt`, `Papers.arxiv_2305_10810.distFiltLiteral`,
  `Papers.arxiv_2305_10810.fullMmFiltLiteral`, `Papers.arxiv_2305_10810.cwMmFiltLiteral`
* `Papers.arxiv_2305_10810.fullMmFilt_subset_cwMmFilt`,
  `Papers.arxiv_2305_10810.card_sdiff_distFilt_le`,
  `Papers.arxiv_2305_10810.card_sdiff_cwMmFilt_le`,
  `Papers.arxiv_2305_10810.card_sdiff_fullMmFilt_le`,
  `Papers.arxiv_2305_10810.norm_sub_le_sup'_sdiff_of_mem_distFilt`,
  `Papers.arxiv_2305_10810.mem_Icc_sdiff_of_mem_cwMmFilt`,
  `Papers.arxiv_2305_10810.mem_Icc_sdiff_of_mem_fullMmFilt`
* `Papers.arxiv_2305_10810.exists_regular_matrix_of_cwMmFilt`,
  `Papers.arxiv_2305_10810.exists_regular_matrix_of_sdmmfd`,
  `Papers.arxiv_2305_10810.exists_aux_convergence`

## Source correspondence

* `contents/sec-algorithmic.tex` (lines 50–82): `distFilt`,
  `fullMmFilt`, `cwMmFilt`, `distFiltLiteral`, `fullMmFiltLiteral`, `cwMmFiltLiteral`.
* `contents/appx-proof_algs.tex` (lines 9–24, 60–66, 106–128):
  `\label{eqn: regular dynamics2}` (`exists_regular_matrix_of_cwMmFilt`,
  `exists_regular_matrix_of_sdmmfd`); `\label{lem: aux convergence}` (`exists_aux_convergence`).

## Formalization Notes

* **Order-statistic index in `dist_filt`, `full_mm_filt`, and `cw_mm_filt`**
  (`sec-algorithmic.tex`, lines 50–81): the prose specifies removing `F` extreme values, whereas
  the displayed thresholds use `M_F` and `m_F` (which retain the `F`-th extreme value when `F ≥ 1`,
  removing zero values when `F = 1`). Indexing at `F + 1` (`distFilt`, `fullMmFilt`, `cwMmFilt`)
  matches the prose and Sundaram–Gharesifard (2019) / Kuwaranancharoen–Xin–Sundaram (2024); literal
  `F`-indexed variants (`distFiltLiteral`, `fullMmFiltLiteral`, `cwMmFiltLiteral`) are also defined.
-/

@[expose] public section

open Filter Finset Topology
open scoped Matrix

namespace Papers.arxiv_2305_10810

/-! ### 1. Filtering operations (`dist_filt`, `full_mm_filt`, `cw_mm_filt`) -/

section FilteringDefs

variable {V : Type*} {d : ℕ}

/-- Distance filter `dist_filt`: retains `j ∈ S` satisfying
`‖x j - yi‖ ≤ max (kthLargest S (fun s ↦ ‖x s - yi‖) (F + 1)) ‖x i - yi‖`, removing at most `F`
states farthest from `yi` while always keeping `i` when `i ∈ S`. -/
noncomputable def distFilt (S : Finset V) (x : V → EuclideanSpace ℝ (Fin d))
    (yi : EuclideanSpace ℝ (Fin d)) (i : V) (F : ℕ) : Finset V :=
  @Finset.filter V (fun j ↦ ‖x j - yi‖ ≤ max (kthLargest S (fun s ↦ ‖x s - yi‖) (F + 1)) ‖x i - yi‖)
    (Classical.decPred _) S
/-- Definitional formula for `Papers.arxiv_2305_10810.distFilt`. -/
theorem distFilt_def (S : Finset V) (x : V → EuclideanSpace ℝ (Fin d))
    (yi : EuclideanSpace ℝ (Fin d)) (i : V) (F : ℕ) :
    distFilt S x yi i F = @Finset.filter V
      (fun j ↦ ‖x j - yi‖ ≤ max (kthLargest S (fun s ↦ ‖x s - yi‖) (F + 1)) ‖x i - yi‖)
      (Classical.decPred _) S := rfl
/-- Membership characterization for `Papers.arxiv_2305_10810.distFilt`. -/
@[simp, grind =]
theorem mem_distFilt {S : Finset V} {x : V → EuclideanSpace ℝ (Fin d)}
    {yi : EuclideanSpace ℝ (Fin d)} {i j : V} {F : ℕ} :
    j ∈ distFilt S x yi i F ↔
      j ∈ S ∧ ‖x j - yi‖ ≤ max (kthLargest S (fun s ↦ ‖x s - yi‖) (F + 1)) ‖x i - yi‖ := by
  simp [distFilt_def]

/-- Full-vector min-max filter `full_mm_filt`: retains `j ∈ S` whose coordinates `x j ℓ` lie in
`[min (kthSmallest S (x · ℓ) (F + 1)) (x i ℓ), max (kthLargest S (x · ℓ) (F + 1)) (x i ℓ)]` for
all `ℓ : Fin d`. -/
noncomputable def fullMmFilt (S : Finset V) (x : V → EuclideanSpace ℝ (Fin d)) (i : V) (F : ℕ) :
    Finset V := @Finset.filter V (fun j ↦ ∀ ℓ : Fin d,
  min (kthSmallest S (fun s ↦ x s ℓ) (F + 1)) (x i ℓ) ≤ x j ℓ ∧
    x j ℓ ≤ max (kthLargest S (fun s ↦ x s ℓ) (F + 1)) (x i ℓ)) (Classical.decPred _) S
/-- Definitional formula for `Papers.arxiv_2305_10810.fullMmFilt`. -/
theorem fullMmFilt_def (S : Finset V) (x : V → EuclideanSpace ℝ (Fin d)) (i : V) (F : ℕ) :
    fullMmFilt S x i F = @Finset.filter V (fun j ↦ ∀ ℓ : Fin d,
      min (kthSmallest S (fun s ↦ x s ℓ) (F + 1)) (x i ℓ) ≤ x j ℓ ∧
        x j ℓ ≤ max (kthLargest S (fun s ↦ x s ℓ) (F + 1)) (x i ℓ)) (Classical.decPred _) S := rfl
/-- Membership characterization for `Papers.arxiv_2305_10810.fullMmFilt`. -/
@[simp, grind =]
theorem mem_fullMmFilt {S : Finset V} {x : V → EuclideanSpace ℝ (Fin d)} {i j : V} {F : ℕ} :
    j ∈ fullMmFilt S x i F ↔ j ∈ S ∧ ∀ ℓ : Fin d,
      min (kthSmallest S (fun s ↦ x s ℓ) (F + 1)) (x i ℓ) ≤ x j ℓ ∧
        x j ℓ ≤ max (kthLargest S (fun s ↦ x s ℓ) (F + 1)) (x i ℓ) := by simp [fullMmFilt_def]

/-- Coordinatewise min-max filter `cw_mm_filt`: along coordinate `ℓ : Fin d`, retains `j ∈ S` whose
coordinate `z j ℓ` lies between `min (kthSmallest S (z · ℓ) (F + 1)) (z i ℓ)` and
`max (kthLargest S (z · ℓ) (F + 1)) (z i ℓ)`. -/
noncomputable def cwMmFilt (S : Finset V) (z : V → EuclideanSpace ℝ (Fin d)) (i : V) (F : ℕ)
    (ℓ : Fin d) : Finset V := @Finset.filter V (fun j ↦
  min (kthSmallest S (fun s ↦ z s ℓ) (F + 1)) (z i ℓ) ≤ z j ℓ ∧
    z j ℓ ≤ max (kthLargest S (fun s ↦ z s ℓ) (F + 1)) (z i ℓ)) (Classical.decPred _) S
/-- Definitional formula for `Papers.arxiv_2305_10810.cwMmFilt`. -/
theorem cwMmFilt_def (S : Finset V) (z : V → EuclideanSpace ℝ (Fin d)) (i : V) (F : ℕ) (ℓ : Fin d) :
    cwMmFilt S z i F ℓ = @Finset.filter V (fun j ↦
      min (kthSmallest S (fun s ↦ z s ℓ) (F + 1)) (z i ℓ) ≤ z j ℓ ∧
        z j ℓ ≤ max (kthLargest S (fun s ↦ z s ℓ) (F + 1)) (z i ℓ)) (Classical.decPred _) S := rfl
/-- Membership characterization for `Papers.arxiv_2305_10810.cwMmFilt`. -/
@[simp, grind =]
theorem mem_cwMmFilt {S : Finset V} {z : V → EuclideanSpace ℝ (Fin d)} {i j : V} {F : ℕ}
    {ℓ : Fin d} : j ∈ cwMmFilt S z i F ℓ ↔ j ∈ S ∧
      (min (kthSmallest S (fun s ↦ z s ℓ) (F + 1)) (z i ℓ) ≤ z j ℓ ∧
        z j ℓ ≤ max (kthLargest S (fun s ↦ z s ℓ) (F + 1)) (z i ℓ)) := by simp [cwMmFilt_def]

/-- Literal `F`-indexed distance filter formula using `kthLargest S (fun s ↦ ‖x s - yi‖) F` in
place of `F + 1`. -/
noncomputable def distFiltLiteral (S : Finset V) (x : V → EuclideanSpace ℝ (Fin d))
    (yi : EuclideanSpace ℝ (Fin d)) (i : V) (F : ℕ) : Finset V :=
  @Finset.filter V (fun j ↦ ‖x j - yi‖ ≤ max (kthLargest S (fun s ↦ ‖x s - yi‖) F) ‖x i - yi‖)
    (Classical.decPred _) S
/-- Definitional formula for `Papers.arxiv_2305_10810.distFiltLiteral`. -/
theorem distFiltLiteral_def (S : Finset V) (x : V → EuclideanSpace ℝ (Fin d))
    (yi : EuclideanSpace ℝ (Fin d)) (i : V) (F : ℕ) :
    distFiltLiteral S x yi i F = @Finset.filter V
      (fun j ↦ ‖x j - yi‖ ≤ max (kthLargest S (fun s ↦ ‖x s - yi‖) F) ‖x i - yi‖)
      (Classical.decPred _) S := rfl
/-- Membership characterization for `Papers.arxiv_2305_10810.distFiltLiteral`. -/
@[simp, grind =]
theorem mem_distFiltLiteral {S : Finset V} {x : V → EuclideanSpace ℝ (Fin d)}
    {yi : EuclideanSpace ℝ (Fin d)} {i j : V} {F : ℕ} :
    j ∈ distFiltLiteral S x yi i F ↔
      j ∈ S ∧ ‖x j - yi‖ ≤ max (kthLargest S (fun s ↦ ‖x s - yi‖) F) ‖x i - yi‖ := by
  simp [distFiltLiteral_def]

/-- Literal `F`-indexed full-vector min-max filter formula using `kthSmallest ... F` and
`kthLargest ... F` in place of `F + 1`. -/
noncomputable def fullMmFiltLiteral (S : Finset V) (x : V → EuclideanSpace ℝ (Fin d)) (i : V)
    (F : ℕ) : Finset V := @Finset.filter V (fun j ↦ ∀ ℓ : Fin d,
  min (kthSmallest S (fun s ↦ x s ℓ) F) (x i ℓ) ≤ x j ℓ ∧
    x j ℓ ≤ max (kthLargest S (fun s ↦ x s ℓ) F) (x i ℓ)) (Classical.decPred _) S
/-- Definitional formula for `Papers.arxiv_2305_10810.fullMmFiltLiteral`. -/
theorem fullMmFiltLiteral_def (S : Finset V) (x : V → EuclideanSpace ℝ (Fin d)) (i : V) (F : ℕ) :
    fullMmFiltLiteral S x i F = @Finset.filter V (fun j ↦ ∀ ℓ : Fin d,
      min (kthSmallest S (fun s ↦ x s ℓ) F) (x i ℓ) ≤ x j ℓ ∧
        x j ℓ ≤ max (kthLargest S (fun s ↦ x s ℓ) F) (x i ℓ)) (Classical.decPred _) S := rfl
/-- Membership characterization for `Papers.arxiv_2305_10810.fullMmFiltLiteral`. -/
@[simp, grind =]
theorem mem_fullMmFiltLiteral {S : Finset V} {x : V → EuclideanSpace ℝ (Fin d)} {i j : V} {F : ℕ} :
    j ∈ fullMmFiltLiteral S x i F ↔ j ∈ S ∧ ∀ ℓ : Fin d,
      min (kthSmallest S (fun s ↦ x s ℓ) F) (x i ℓ) ≤ x j ℓ ∧
        x j ℓ ≤ max (kthLargest S (fun s ↦ x s ℓ) F) (x i ℓ) := by simp [fullMmFiltLiteral_def]

/-- Literal `F`-indexed coordinatewise min-max filter formula using `kthSmallest ... F` and
`kthLargest ... F` in place of `F + 1`. -/
noncomputable def cwMmFiltLiteral (S : Finset V) (z : V → EuclideanSpace ℝ (Fin d)) (i : V) (F : ℕ)
    (ℓ : Fin d) : Finset V := @Finset.filter V (fun j ↦
  min (kthSmallest S (fun s ↦ z s ℓ) F) (z i ℓ) ≤ z j ℓ ∧
    z j ℓ ≤ max (kthLargest S (fun s ↦ z s ℓ) F) (z i ℓ)) (Classical.decPred _) S
/-- Definitional formula for `Papers.arxiv_2305_10810.cwMmFiltLiteral`. -/
theorem cwMmFiltLiteral_def (S : Finset V) (z : V → EuclideanSpace ℝ (Fin d)) (i : V) (F : ℕ)
    (ℓ : Fin d) : cwMmFiltLiteral S z i F ℓ = @Finset.filter V (fun j ↦
  min (kthSmallest S (fun s ↦ z s ℓ) F) (z i ℓ) ≤ z j ℓ ∧
    z j ℓ ≤ max (kthLargest S (fun s ↦ z s ℓ) F) (z i ℓ)) (Classical.decPred _) S := rfl
/-- Membership characterization for `Papers.arxiv_2305_10810.cwMmFiltLiteral`. -/
@[simp, grind =]
theorem mem_cwMmFiltLiteral {S : Finset V} {z : V → EuclideanSpace ℝ (Fin d)} {i j : V} {F : ℕ}
    {ℓ : Fin d} : j ∈ cwMmFiltLiteral S z i F ℓ ↔ j ∈ S ∧
      (min (kthSmallest S (fun s ↦ z s ℓ) F) (z i ℓ) ≤ z j ℓ ∧
        z j ℓ ≤ max (kthLargest S (fun s ↦ z s ℓ) F) (z i ℓ)) := by simp [cwMmFiltLiteral_def]

/-- `distFilt S x yi i F` is always a subset of `S`. -/
theorem distFilt_subset (S : Finset V) (x : V → EuclideanSpace ℝ (Fin d))
    (yi : EuclideanSpace ℝ (Fin d)) (i : V) (F : ℕ) :
    distFilt S x yi i F ⊆ S := fun _ hj ↦ (mem_distFilt.1 hj).1
/-- `fullMmFilt S x i F` is always a subset of `S`. -/
theorem fullMmFilt_subset (S : Finset V) (x : V → EuclideanSpace ℝ (Fin d)) (i : V) (F : ℕ) :
    fullMmFilt S x i F ⊆ S := fun _ hj ↦ (mem_fullMmFilt.1 hj).1
/-- `cwMmFilt S z i F ℓ` is always a subset of `S`. -/
theorem cwMmFilt_subset (S : Finset V) (z : V → EuclideanSpace ℝ (Fin d))
    (i : V) (F : ℕ) (ℓ : Fin d) :
    cwMmFilt S z i F ℓ ⊆ S := fun _ hj ↦ (mem_cwMmFilt.1 hj).1

/-- Whenever `i ∈ S`, `i` is retained by `distFilt S x yi i F`. -/
theorem self_mem_distFilt {S : Finset V} (x : V → EuclideanSpace ℝ (Fin d))
    (yi : EuclideanSpace ℝ (Fin d)) {i : V} (hi : i ∈ S) (F : ℕ) :
    i ∈ distFilt S x yi i F := mem_distFilt.2 ⟨hi, le_max_right _ _⟩
/-- Whenever `i ∈ S`, `i` is retained by `fullMmFilt S x i F`. -/
theorem self_mem_fullMmFilt {S : Finset V} (x : V → EuclideanSpace ℝ (Fin d))
    {i : V} (hi : i ∈ S) (F : ℕ) :
    i ∈ fullMmFilt S x i F := mem_fullMmFilt.2 ⟨hi, fun _ ↦ ⟨min_le_right _ _, le_max_right _ _⟩⟩
/-- Whenever `i ∈ S`, `i` is retained by `cwMmFilt S z i F ℓ`. -/
theorem self_mem_cwMmFilt {S : Finset V} (z : V → EuclideanSpace ℝ (Fin d))
    {i : V} (hi : i ∈ S) (F : ℕ) (ℓ : Fin d) :
    i ∈ cwMmFilt S z i F ℓ := mem_cwMmFilt.2 ⟨hi, min_le_right _ _, le_max_right _ _⟩

/-- Nonemptiness of `distFilt S x yi i F` when `i ∈ S`. -/
theorem distFilt_nonempty {S : Finset V} (x : V → EuclideanSpace ℝ (Fin d))
    (yi : EuclideanSpace ℝ (Fin d)) {i : V} (hi : i ∈ S) (F : ℕ) :
    (distFilt S x yi i F).Nonempty := ⟨i, self_mem_distFilt x yi hi F⟩
/-- Nonemptiness of `fullMmFilt S x i F` when `i ∈ S`. -/
theorem fullMmFilt_nonempty {S : Finset V} (x : V → EuclideanSpace ℝ (Fin d))
    {i : V} (hi : i ∈ S) (F : ℕ) :
    (fullMmFilt S x i F).Nonempty := ⟨i, self_mem_fullMmFilt x hi F⟩
/-- Nonemptiness of `cwMmFilt S z i F ℓ` when `i ∈ S`. -/
theorem cwMmFilt_nonempty {S : Finset V} (z : V → EuclideanSpace ℝ (Fin d))
    {i : V} (hi : i ∈ S) (F : ℕ) (ℓ : Fin d) :
    (cwMmFilt S z i F ℓ).Nonempty := ⟨i, self_mem_cwMmFilt z hi F ℓ⟩

/-- Every element retained by `fullMmFilt S x i F` is retained by `cwMmFilt S x i F ℓ` along each
coordinate `ℓ : Fin d`. -/
theorem fullMmFilt_subset_cwMmFilt (S : Finset V) (x : V → EuclideanSpace ℝ (Fin d))
    (i : V) (F : ℕ) (ℓ : Fin d) :
    fullMmFilt S x i F ⊆ cwMmFilt S x i F ℓ :=
  fun _ hj ↦ mem_cwMmFilt.2 ⟨(mem_fullMmFilt.1 hj).1, (mem_fullMmFilt.1 hj).2 ℓ⟩

private lemma card_filter_lt_kthSmallest_succ_le (S : Finset V) (v : V → ℝ) (F : ℕ) :
    (S.filter fun j ↦ v j < kthSmallest S v (F + 1)).card ≤ F := by
  by_cases hcard : F + 1 ≤ S.card
  · exact card_filter_lt_kthSmallest_le v (by omega : 1 ≤ F + 1) hcard
  · exact (Finset.card_filter_le _ _).trans (by omega)
private lemma card_filter_gt_kthLargest_succ_le (S : Finset V) (v : V → ℝ) (F : ℕ) :
    (S.filter fun j ↦ kthLargest S v (F + 1) < v j).card ≤ F := by
  by_cases hcard : F + 1 ≤ S.card
  · exact card_filter_gt_kthLargest_le v (by omega : 1 ≤ F + 1) hcard
  · exact (Finset.card_filter_le _ _).trans (by omega)

section FilterBounds
variable [DecidableEq V]

/-- `distFilt S x yi i F` removes at most `F` elements from `S`. -/
theorem card_sdiff_distFilt_le (S : Finset V) (x : V → EuclideanSpace ℝ (Fin d))
    (yi : EuclideanSpace ℝ (Fin d)) (i : V) (F : ℕ) : (S \ distFilt S x yi i F).card ≤ F := by
  let v : V → ℝ := fun s ↦ ‖x s - yi‖
  refine (Finset.card_le_card fun j hj ↦ ?_).trans (card_filter_gt_kthLargest_succ_le S v F)
  rw [Finset.mem_sdiff, mem_distFilt, not_and, not_le] at hj
  exact Finset.mem_filter.2 ⟨hj.1, (le_max_left _ _).trans_lt (hj.2 hj.1)⟩

/-- `cwMmFilt S z i F ℓ` removes at most `2 * F` elements from `S`. -/
theorem card_sdiff_cwMmFilt_le (S : Finset V) (z : V → EuclideanSpace ℝ (Fin d))
    (i : V) (F : ℕ) (ℓ : Fin d) : (S \ cwMmFilt S z i F ℓ).card ≤ 2 * F := by
  let v : V → ℝ := fun s ↦ z s ℓ
  have hsub : S \ cwMmFilt S z i F ℓ ⊆ S.filter (fun j ↦ v j < kthSmallest S v (F + 1)) ∪
      S.filter (fun j ↦ kthLargest S v (F + 1) < v j) := fun j hj ↦ by
    rw [Finset.mem_sdiff, mem_cwMmFilt, not_and, not_and_or, not_le, not_le] at hj
    exact (hj.2 hj.1).elim
      (fun hlo ↦ Finset.mem_union_left _
        (Finset.mem_filter.2 ⟨hj.1, hlo.trans_le (min_le_left _ _)⟩))
      (fun hhi ↦ Finset.mem_union_right _
        (Finset.mem_filter.2 ⟨hj.1, (le_max_left _ _).trans_lt hhi⟩))
  exact (Finset.card_le_card hsub).trans <| (Finset.card_union_le _ _).trans <|
    (add_le_add (card_filter_lt_kthSmallest_succ_le S v F)
      (card_filter_gt_kthLargest_succ_le S v F)).trans_eq (two_mul F).symm

/-- `fullMmFilt S x i F` removes at most `2 * d * F` elements from `S`. -/
theorem card_sdiff_fullMmFilt_le (S : Finset V) (x : V → EuclideanSpace ℝ (Fin d))
    (i : V) (F : ℕ) : (S \ fullMmFilt S x i F).card ≤ 2 * d * F := by
  have hsub : S \ fullMmFilt S x i F ⊆
      Finset.univ.biUnion (fun ℓ : Fin d ↦ S \ cwMmFilt S x i F ℓ) := fun j hj ↦ by
    rw [Finset.mem_sdiff, mem_fullMmFilt, not_and] at hj
    have hnot := hj.2 hj.1; push Not at hnot; obtain ⟨ℓ, hℓ⟩ := hnot
    exact Finset.mem_biUnion.2 ⟨ℓ, Finset.mem_univ ℓ, Finset.mem_sdiff.2 ⟨hj.1, fun hcw ↦
      not_lt.2 (mem_cwMmFilt.1 hcw).2.2 (hℓ (mem_cwMmFilt.1 hcw).2.1)⟩⟩
  exact (Finset.card_le_card hsub).trans <| Finset.card_biUnion_le.trans <|
    (Finset.sum_le_sum fun ℓ _ ↦ card_sdiff_cwMmFilt_le S x i F ℓ).trans_eq
      (by simp [Finset.sum_const]; ring)

/-- If `(S ∩ byz).card ≤ F`, `i ∈ S \ byz`, and `j ∈ distFilt S x yi i F`, then `‖x j - yi‖` is
bounded above by the maximum of `‖x r - yi‖` over `r ∈ S \ byz`. -/
theorem norm_sub_le_sup'_sdiff_of_mem_distFilt {S byz : Finset V}
    {x : V → EuclideanSpace ℝ (Fin d)} {yi : EuclideanSpace ℝ (Fin d)} {i j : V} {F : ℕ}
    (hbyz : (S ∩ byz).card ≤ F) (hi : i ∈ S \ byz) (hj : j ∈ distFilt S x yi i F) :
    ‖x j - yi‖ ≤ (S \ byz).sup' ⟨i, hi⟩ (fun r ↦ ‖x r - yi‖) :=
  (mem_distFilt.1 hj).2.trans (max_le (kthLargest_succ_le_sup'_sdiff (fun r ↦ ‖x r - yi‖)
    hbyz ⟨i, hi⟩) (Finset.le_sup' (fun r ↦ ‖x r - yi‖) hi))

/-- If `(S ∩ byz).card ≤ F`, `i ∈ S \ byz`, `j ∈ cwMmFilt S z i F ℓ`, and either `S ∩ byz = ∅` or
`F + 1 ≤ S.card`, then `z j ℓ` lies between the minimum and maximum of `z · ℓ` on `S \ byz`. -/
theorem mem_Icc_sdiff_of_mem_cwMmFilt {S byz : Finset V}
    {z : V → EuclideanSpace ℝ (Fin d)} {i j : V} {F : ℕ} {ℓ : Fin d}
    (hbyz : (S ∩ byz).card ≤ F) (hi : i ∈ S \ byz) (hj : j ∈ cwMmFilt S z i F ℓ)
    (hcard : S ∩ byz = ∅ ∨ F + 1 ≤ S.card) :
    z j ℓ ∈ Set.Icc ((S \ byz).inf' ⟨i, hi⟩ (fun r ↦ z r ℓ))
      ((S \ byz).sup' ⟨i, hi⟩ (fun r ↦ z r ℓ)) := by
  rcases mem_cwMmFilt.1 hj with ⟨hjS, hlo, hhi⟩
  rcases hcard with hemp | hc
  · have hj_sdiff : j ∈ S \ byz := Finset.mem_sdiff.2 ⟨hjS, fun hjb ↦ by
      have hmem : j ∈ S ∩ byz := Finset.mem_inter.2 ⟨hjS, hjb⟩
      rw [hemp] at hmem; exact Finset.notMem_empty j hmem⟩
    exact ⟨Finset.inf'_le (fun r ↦ z r ℓ) hj_sdiff, Finset.le_sup' (fun r ↦ z r ℓ) hj_sdiff⟩
  · exact mem_Icc_sdiff_of_min_kthSmallest_le_max_kthLargest _ hbyz hc ⟨i, hi⟩ hi hlo hhi

/-- Coordinatewise regular-range containment for `fullMmFilt`: if `(S ∩ byz).card ≤ F`,
`i ∈ S \ byz`, `j ∈ fullMmFilt S x i F`, and `S ∩ byz = ∅ ∨ F + 1 ≤ S.card`, then `x j ℓ` lies in
`[(S \ byz).inf' ⟨i, hi⟩ (x · ℓ), (S \ byz).sup' ⟨i, hi⟩ (x · ℓ)]` for every `ℓ : Fin d`. -/
theorem mem_Icc_sdiff_of_mem_fullMmFilt {S byz : Finset V}
    {x : V → EuclideanSpace ℝ (Fin d)} {i j : V} {F : ℕ}
    (hbyz : (S ∩ byz).card ≤ F) (hi : i ∈ S \ byz) (hj : j ∈ fullMmFilt S x i F)
    (hcard : S ∩ byz = ∅ ∨ F + 1 ≤ S.card) (ℓ : Fin d) :
    x j ℓ ∈ Set.Icc ((S \ byz).inf' ⟨i, hi⟩ (fun r ↦ x r ℓ))
      ((S \ byz).sup' ⟨i, hi⟩ (fun r ↦ x r ℓ)) :=
  mem_Icc_sdiff_of_mem_cwMmFilt hbyz hi (fullMmFilt_subset_cwMmFilt S x i F ℓ hj) hcard

end FilterBounds
end FilteringDefs

/-! ### 2. Convex-combination weight redistribution and rooted mixing matrices -/

section WeightRedistribution

private lemma exists_convex_comb_of_mem_Icc {a b x : ℝ} (hx : x ∈ Set.Icc a b) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ θ * a + (1 - θ) * b = x := by
  by_cases hab : a = b
  · exact ⟨1, zero_le_one, le_rfl, by linarith [hx.1, hx.2]⟩
  · have hba : 0 < b - a := sub_pos.2 (lt_of_le_of_ne (hx.1.trans hx.2) hab)
    refine ⟨(b - x) / (b - a), div_nonneg (sub_nonneg.2 hx.2) hba.le,
      (div_le_one hba).2 (by linarith [hx.1]), by field_simp [hba.ne']; ring⟩

private def twoPointDist {U : Type*} [DecidableEq U] (a c : U) (θ : ℝ) (j : U) : ℝ :=
  (if j = a then θ else 0) + (if j = c then 1 - θ else 0)
private lemma twoPointDist_nonneg {U : Type*} [DecidableEq U] {a c : U} {θ : ℝ}
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (j : U) : 0 ≤ twoPointDist a c θ j :=
  add_nonneg (by split_ifs <;> linarith) (by split_ifs <;> linarith)
private lemma sum_twoPointDist {U : Type*} [Fintype U] [DecidableEq U] (a c : U) (θ : ℝ) :
    ∑ j : U, twoPointDist a c θ j = 1 := by simp [twoPointDist, Finset.sum_add_distrib]
private lemma sum_twoPointDist_mul {U : Type*} [Fintype U] [DecidableEq U] (a c : U) (θ : ℝ)
    (g : U → ℝ) : ∑ j : U, twoPointDist a c θ j * g j = θ * g a + (1 - θ) * g c := by
  simp [twoPointDist, add_mul, ite_mul, Finset.sum_add_distrib]
private lemma le_twoPointDist_left {U : Type*} [DecidableEq U] (a c : U) {θ : ℝ} (h1 : θ ≤ 1) :
    θ ≤ twoPointDist a c θ a := by
  simp only [twoPointDist, ↓reduceIte]; exact le_add_of_nonneg_right (by split_ifs <;> linarith)
private lemma le_twoPointDist_right {U : Type*} [DecidableEq U] (a c : U) {θ : ℝ} (h0 : 0 ≤ θ) :
    1 - θ ≤ twoPointDist a c θ c := by
  simp only [twoPointDist, ↓reduceIte]; exact le_add_of_nonneg_left (by split_ifs <;> linarith)
private lemma notMem_byz_of_mem_reg {V : Type*} [Fintype V] [DecidableEq V] {byz reg : Finset V}
    (hreg_eq : reg = Finset.univ \ byz) {u : V} (hu : u ∈ reg) : u ∉ byz := by
  rw [hreg_eq] at hu; exact (Finset.mem_sdiff.1 hu).2

private lemma card_mid_ge_succ_of_byz_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} {byz reg : Finset V} (hreg_eq : reg = Finset.univ \ byz)
    {F M_budget : ℕ} (hFLocal : IsFLocal G F byz) (hRobust : IsRRobust G (M_budget + 2 * F + 1))
    (i : {v : V // v ∈ reg}) {S_mid : Finset V} (hS_sub : S_mid ⊆ inNeighborFinset G i.1 ∪ {i.1})
    (hS_sdiff : ((inNeighborFinset G i.1 ∪ {i.1}) \ S_mid).card ≤ M_budget)
    (hbyz_ne : (S_mid ∩ byz).Nonempty) : (S_mid ∩ byz).card ≤ F ∧ F + 1 ≤ S_mid.card := by
  have hi_not_byz : i.1 ∉ byz := notMem_byz_of_mem_reg hreg_eq i.2
  have hsub_byz : S_mid ∩ byz ⊆ inNeighborFinset G i.1 ∩ byz := fun u hu ↦ by
    rcases Finset.mem_inter.1 hu with ⟨huS, hub⟩
    rcases Finset.mem_union.1 (hS_sub huS) with huN | hui
    · exact Finset.mem_inter.2 ⟨huN, hub⟩
    · exact absurd (Finset.mem_singleton.1 hui ▸ hub) hi_not_byz
  have hbyz_le : (S_mid ∩ byz).card ≤ F :=
    (Finset.card_le_card hsub_byz).trans (isFLocal_iff.1 hFLocal i.1 hi_not_byz)
  obtain ⟨b, hb⟩ := hbyz_ne
  have hF_pos : 1 ≤ F := (Nat.succ_le_of_lt (Finset.card_pos.2 ⟨b, hb⟩)).trans hbyz_le
  have hcardV : 2 ≤ Fintype.card V :=
    Fintype.one_lt_card_iff.2 ⟨b, i.1, fun h ↦ hi_not_byz (h ▸ (Finset.mem_inter.1 hb).2)⟩
  have hNi := le_card_inNeighborFinset_sdiff_singleton_of_isRRobust (by omega) hcardV hRobust i.1
  have hR_eq : inNeighborFinset G i.1 ∪ {i.1} = insert i.1 (inNeighborFinset G i.1 \ {i.1}) := by
    ext u; simp; tauto
  have hR_card : (inNeighborFinset G i.1 ∪ {i.1}).card =
      (inNeighborFinset G i.1 \ {i.1}).card + 1 := by
    rw [hR_eq, Finset.card_insert_of_notMem (by simp)]
  have hsplit := Finset.card_sdiff_add_card_eq_card hS_sub
  exact ⟨hbyz_le, by omega⟩

private lemma sum_sdiff_add_sum_inter {α : Type*} [DecidableEq α] (s t : Finset α) (g : α → ℝ) :
    (∑ u ∈ s \ t, g u) + (∑ u ∈ s ∩ t, g u) = ∑ u ∈ s, g u := by
  rw [← Finset.sum_union (Finset.disjoint_sdiff_inter s t), Finset.sdiff_union_inter]
private lemma partition_shortfall_le {V : Type*} [DecidableEq V] {d : ℕ}
    {S_mid U U' N_i byz : Finset V} (z : V → EuclideanSpace ℝ (Fin d)) (i : V) (F M_budget : ℕ)
    (ℓ : Fin d) (hU'_sub_U : U' ⊆ U) (hU_mid : U ⊆ S_mid) (hU'_sub : U' ⊆ N_i)
    (hNi_sdiff : (N_i \ U').card ≤ M_budget) (hbyz_le : (U' ∩ byz).card ≤ F) :
    ((N_i.card - (M_budget + 2 * F)) - ((U ∩ cwMmFilt S_mid z i F ℓ) ∩ (U' \ byz)).card ≤
        ((U ∩ cwMmFilt S_mid z i F ℓ) ∩ byz).card) ∧
      ((N_i.card - (M_budget + 2 * F)) - ((U ∩ cwMmFilt S_mid z i F ℓ) ∩ (U' \ byz)).card ≤
        ((U' \ byz).filter (fun r ↦
          z r ℓ < min (kthSmallest S_mid (fun s ↦ z s ℓ) (F + 1)) (z i ℓ))).card) ∧
      ((N_i.card - (M_budget + 2 * F)) - ((U ∩ cwMmFilt S_mid z i F ℓ) ∩ (U' \ byz)).card ≤
        ((U' \ byz).filter (fun r ↦
          max (kthLargest S_mid (fun s ↦ z s ℓ) (F + 1)) (z i ℓ) < z r ℓ)).card) := by
  set S_keep := U ∩ cwMmFilt S_mid z i F ℓ; let v : V → ℝ := fun s ↦ z s ℓ
  set lo := min (kthSmallest S_mid v (F + 1)) (v i)
  set hi := max (kthLargest S_mid v (F + 1)) (v i)
  set R_0 := S_keep ∩ (U' \ byz); set B_keep := S_keep ∩ byz
  set R_neg := (U' \ byz).filter (fun r ↦ v r < lo)
  set R_pos := (U' \ byz).filter (fun r ↦ hi < v r)
  let D_low := S_mid.filter (fun s ↦ v s < lo); let D_high := S_mid.filter (fun s ↦ hi < v s)
  have hD_low : D_low.card ≤ F := (Finset.card_le_card fun s hs ↦ Finset.mem_filter.2
    ⟨(Finset.mem_filter.1 hs).1, (Finset.mem_filter.1 hs).2.trans_le (min_le_left _ _)⟩).trans
    (card_filter_lt_kthSmallest_succ_le S_mid v F)
  have hD_high : D_high.card ≤ F := (Finset.card_le_card fun s hs ↦ Finset.mem_filter.2
    ⟨(Finset.mem_filter.1 hs).1, (le_max_left _ _).trans_lt (Finset.mem_filter.1 hs).2⟩).trans
    (card_filter_gt_kthLargest_succ_le S_mid v F)
  have hR_neg_le : R_neg.card ≤ F := (Finset.card_le_card fun r hr ↦ Finset.mem_filter.2
    ⟨hU_mid (hU'_sub_U (Finset.sdiff_subset (Finset.mem_filter.1 hr).1)),
      (Finset.mem_filter.1 hr).2⟩).trans hD_low
  have hR_pos_le : R_pos.card ≤ F := (Finset.card_le_card fun r hr ↦ Finset.mem_filter.2
    ⟨hU_mid (hU'_sub_U (Finset.sdiff_subset (Finset.mem_filter.1 hr).1)),
      (Finset.mem_filter.1 hr).2⟩).trans hD_high
  have hNi_card : N_i.card ≤ U'.card + M_budget := by
    have hsplit := Finset.card_sdiff_add_card_eq_card hU'_sub; omega
  have hU'_reg_sub : U' \ byz ⊆ (R_0 ∪ R_neg) ∪ R_pos := fun r hr ↦ by
    have hrU : r ∈ U := hU'_sub_U (Finset.sdiff_subset hr)
    by_cases h1 : v r < lo
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hr, h1⟩))
    · by_cases h2 : hi < v r
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hr, h2⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.2
          ⟨Finset.mem_inter.2 ⟨hrU, mem_cwMmFilt.2 ⟨hU_mid hrU, not_lt.1 h1, not_lt.1 h2⟩⟩, hr⟩))
  have hU'_reg_card : (U' \ byz).card ≤ R_0.card + R_neg.card + R_pos.card :=
    (Finset.card_le_card hU'_reg_sub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hU'_split := (Finset.card_sdiff_add_card_inter U' byz).symm
  have hU'_sub_keep : U' ⊆ ((R_0 ∪ B_keep) ∪ D_low) ∪ D_high := fun u hu ↦ by
    have huU : u ∈ U := hU'_sub_U hu
    by_cases hk : u ∈ S_keep
    · exact if hb : u ∈ byz then Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_inter.2 ⟨hk, hb⟩)))
        else Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_inter.2 ⟨hk, Finset.mem_sdiff.2 ⟨hu, hb⟩⟩)))
    · have hnot : ¬ (lo ≤ v u ∧ v u ≤ hi) := fun h ↦
        hk (Finset.mem_inter.2 ⟨huU, mem_cwMmFilt.2 ⟨hU_mid huU, h⟩⟩)
      rw [not_and_or, not_le, not_le] at hnot
      exact hnot.elim
        (fun h1 ↦ Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.2 ⟨hU_mid huU, h1⟩)))
        (fun h2 ↦ Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hU_mid huU, h2⟩))
  have hU'_keep_card : U'.card ≤ R_0.card + B_keep.card + D_low.card + D_high.card :=
    (Finset.card_le_card hU'_sub_keep).trans <| (Finset.card_union_le _ _).trans <|
      Nat.add_le_add_right ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _
  exact ⟨by omega, by omega, by omega⟩

private noncomputable def finElemOfCardGe {α : Type*} (s : Finset α) {m : ℕ}
    (hm : m ≤ s.card) (t : Fin m) : α :=
  s.toList[t.1]'(by rw [Finset.length_toList]; exact t.2.trans_le hm)
private lemma finElemOfCardGe_mem {α : Type*} (s : Finset α) {m : ℕ}
    (hm : m ≤ s.card) (t : Fin m) : finElemOfCardGe s hm t ∈ s :=
  Finset.mem_toList.1 (List.getElem_mem _)
private lemma finElemOfCardGe_injective {α : Type*} (s : Finset α) {m : ℕ}
    (hm : m ≤ s.card) : Function.Injective (finElemOfCardGe s hm) := fun _ _ h ↦
  Fin.ext ((Finset.nodup_toList s).getElem_inj_iff.1 h)

private lemma exists_bkeep_redistribution {V : Type*} [DecidableEq V]
    {reg R_neg R_pos B_keep : Finset V} {v : V → ℝ} {lo hi : ℝ} {m : ℕ}
    (hlo_hi : lo ≤ hi) (hm_B : m ≤ B_keep.card) (hm_neg : m ≤ R_neg.card) (hm_pos : m ≤ R_pos.card)
    (hRn_reg : R_neg ⊆ reg) (hRp_reg : R_pos ⊆ reg)
    (hRn_lt : ∀ r ∈ R_neg, v r < lo) (hRp_gt : ∀ r ∈ R_pos, hi < v r)
    (hB_Icc : ∀ b ∈ B_keep, lo ≤ v b ∧ v b ≤ hi)
    (hrem_dist : ∀ b : {u : V // u ∈ B_keep}, ∃ (a c : {u : V // u ∈ reg}) (θ : ℝ),
      0 ≤ θ ∧ θ ≤ 1 ∧ θ * v a.1 + (1 - θ) * v c.1 = v b.1) :
    ∃ (p : {u : V // u ∈ B_keep} → {u : V // u ∈ reg} → ℝ)
      (pick : Fin m → {u : V // u ∈ reg}) (bt_fn : Fin m → {u : V // u ∈ B_keep}),
      (∀ b j, 0 ≤ p b j) ∧ (∀ b, ∑ j, p b j = 1) ∧ (∀ b, ∑ j, p b j * v j.1 = v b.1) ∧
      Function.Injective pick ∧ (∀ t, (pick t).1 ∈ R_neg ∪ R_pos) ∧
      (∀ t, (1 / 2 : ℝ) ≤ p (bt_fn t) (pick t)) := by
  let Reg := {u : V // u ∈ reg}
  set b_fn := finElemOfCardGe B_keep hm_B
  set rn_fn := finElemOfCardGe R_neg hm_neg
  set rp_fn := finElemOfCardGe R_pos hm_pos
  have hb_mem : ∀ t, b_fn t ∈ B_keep := finElemOfCardGe_mem B_keep hm_B
  have hrn_mem : ∀ t, rn_fn t ∈ R_neg := finElemOfCardGe_mem R_neg hm_neg
  have hrp_mem : ∀ t, rp_fn t ∈ R_pos := finElemOfCardGe_mem R_pos hm_pos
  have hb_inj := finElemOfCardGe_injective B_keep hm_B
  have hrn_inj := finElemOfCardGe_injective R_neg hm_neg
  have hrp_inj := finElemOfCardGe_injective R_pos hm_pos
  have hpair_Icc : ∀ t, v (b_fn t) ∈ Set.Icc (v (rn_fn t)) (v (rp_fn t)) := fun t ↦
    ⟨(hRn_lt _ (hrn_mem t)).le.trans (hB_Icc _ (hb_mem t)).1,
      (hB_Icc _ (hb_mem t)).2.trans (hRp_gt _ (hrp_mem t)).le⟩
  let θ_pair : Fin m → ℝ := fun t ↦ (exists_convex_comb_of_mem_Icc (hpair_Icc t)).choose
  have hθ_pair := fun t ↦ (exists_convex_comb_of_mem_Icc (hpair_Icc t)).choose_spec
  classical
  let p : {u : V // u ∈ B_keep} → Reg → ℝ := fun b ↦
    if h : ∃ t : Fin m, b_fn t = b.1 then
      twoPointDist ⟨rn_fn h.choose, hRn_reg (hrn_mem h.choose)⟩
        ⟨rp_fn h.choose, hRp_reg (hrp_mem h.choose)⟩ (θ_pair h.choose)
    else twoPointDist (hrem_dist b).choose (hrem_dist b).choose_spec.choose
      (hrem_dist b).choose_spec.choose_spec.choose
  let pick : Fin m → Reg := fun t ↦
    if (1 / 2 : ℝ) ≤ θ_pair t then ⟨rn_fn t, hRn_reg (hrn_mem t)⟩
    else ⟨rp_fn t, hRp_reg (hrp_mem t)⟩
  refine ⟨p, pick, fun t ↦ ⟨b_fn t, hb_mem t⟩, fun b j ↦ ?_, fun b ↦ ?_, fun b ↦ ?_,
    fun t₁ t₂ h ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · dsimp only [p]; split_ifs with h
    · exact twoPointDist_nonneg (hθ_pair h.choose).1 (hθ_pair h.choose).2.1 j
    · exact twoPointDist_nonneg (hrem_dist b).choose_spec.choose_spec.choose_spec.1
        (hrem_dist b).choose_spec.choose_spec.choose_spec.2.1 j
  · dsimp only [p]; split_ifs <;> exact sum_twoPointDist _ _ _
  · dsimp only [p]; split_ifs with h
    · rw [sum_twoPointDist_mul, (hθ_pair h.choose).2.2, h.choose_spec]
    · exact (sum_twoPointDist_mul _ _ _ _).trans
        (hrem_dist b).choose_spec.choose_spec.choose_spec.2.2
  · have hval := congrArg Subtype.val h; dsimp only [pick] at hval
    split_ifs at hval with h1 h2 h2 <;> dsimp only at hval
    · exact hrn_inj hval
    · exfalso; have hn := hRn_lt _ (hrn_mem t₁); rw [hval] at hn; linarith [hRp_gt _ (hrp_mem t₂)]
    · exfalso; have hp := hRp_gt _ (hrp_mem t₁); rw [hval] at hp; linarith [hRn_lt _ (hrn_mem t₂)]
    · exact hrp_inj hval
  · dsimp only [pick]; split_ifs
    · exact Finset.mem_union_left _ (hrn_mem t)
    · exact Finset.mem_union_right _ (hrp_mem t)
  · dsimp only [p]; split_ifs with hex
    · rw [hb_inj hex.choose_spec]; dsimp only [pick]; split_ifs with hhalf
      · exact hhalf.trans (le_twoPointDist_left _ _ (hθ_pair t).2.1)
      · exact (by linarith : (1 / 2 : ℝ) ≤ 1 - θ_pair t).trans
          (le_twoPointDist_right _ _ (hθ_pair t).1)
    · exact absurd ⟨t, rfl⟩ hex

private lemma exists_regular_row_of_cwMmFilt_sub {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    {G : Digraph V} {byz reg : Finset V} (hreg_eq : reg = Finset.univ \ byz)
    {F M_budget : ℕ} (hFLocal : IsFLocal G F byz) (hRobust : IsRRobust G (M_budget + 2 * F + 1))
    {ω : ℝ} (hω : 0 < ω) (z : V → EuclideanSpace ℝ (Fin d)) (ℓ : Fin d)
    (i : {v : V // v ∈ reg}) {S_mid U : Finset V} (hi_U : i.1 ∈ U) (hU_mid : U ⊆ S_mid)
    (hS_sub : S_mid ⊆ inNeighborFinset G i.1 ∪ {i.1})
    (hU_sdiff : ((inNeighborFinset G i.1 ∪ {i.1}) \ U).card ≤ M_budget) {w : V → ℝ} {vTilde : ℝ}
    (hw_lb : ∀ j ∈ U ∩ cwMmFilt S_mid z i.1 F ℓ, ω ≤ w j)
    (hw_sum : ∑ j ∈ U ∩ cwMmFilt S_mid z i.1 F ℓ, w j = 1)
    (hv_eq : vTilde = ∑ j ∈ U ∩ cwMmFilt S_mid z i.1 F ℓ, w j * z j ℓ) :
    ∃ W_row : {v : V // v ∈ reg} → ℝ,
      (∀ j, 0 ≤ W_row j) ∧ (∑ j, W_row j = 1) ∧ (vTilde = ∑ j, W_row j * z j.1 ℓ) ∧ ω ≤ W_row i ∧
      (inNeighborFinset G i.1 \
        ((Finset.univ.filter fun j : {v : V // v ∈ reg} ↦ ω / 2 ≤ W_row j).map
          (Function.Embedding.subtype _))).card ≤ M_budget + 2 * F := by
  let Reg := {v : V // v ∈ reg}
  let R_all := inNeighborFinset G i.1 ∪ {i.1}; let N_i := inNeighborFinset G i.1 \ {i.1}
  let U' := U \ {i.1}; let S_keep := U ∩ cwMmFilt S_mid z i.1 F ℓ; let v : V → ℝ := fun s ↦ z s ℓ
  let lo := min (kthSmallest S_mid v (F + 1)) (v i.1)
  let hi := max (kthLargest S_mid v (F + 1)) (v i.1)
  have hi_not_byz : i.1 ∉ byz := notMem_byz_of_mem_reg hreg_eq i.2
  have hi_keep : i.1 ∈ S_keep := Finset.mem_inter.2 ⟨hi_U, self_mem_cwMmFilt z (hU_mid hi_U) F ℓ⟩
  have hU'_sub : U' ⊆ N_i := fun u hu ↦
    (Finset.mem_union.1 (hS_sub (hU_mid (Finset.mem_sdiff.1 hu).1))).elim
      (fun huN ↦ Finset.mem_sdiff.2 ⟨huN, (Finset.mem_sdiff.1 hu).2⟩)
      (fun h_eq ↦ absurd h_eq (Finset.mem_sdiff.1 hu).2)
  have hNi_sdiff : (N_i \ U').card ≤ M_budget := (Finset.card_le_card fun u hu ↦ Finset.mem_sdiff.2
    ⟨Finset.mem_union_left _ (Finset.sdiff_subset (Finset.mem_sdiff.1 hu).1),
      fun huU ↦ (Finset.mem_sdiff.1 hu).2 (Finset.mem_sdiff.2
        ⟨huU, (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 hu).1).2⟩)⟩).trans hU_sdiff
  have hU'_byz_le : (U' ∩ byz).card ≤ F := (Finset.card_le_card fun u hu ↦ Finset.mem_inter.2
    ⟨(Finset.mem_sdiff.1 (hU'_sub (Finset.mem_inter.1 hu).1)).1,
      (Finset.mem_inter.1 hu).2⟩).trans (isFLocal_iff.1 hFLocal i.1 hi_not_byz)
  let R_0 := S_keep ∩ (U' \ byz); let B_keep := S_keep ∩ byz
  let R_neg := (U' \ byz).filter (fun r ↦ v r < lo)
  let R_pos := (U' \ byz).filter (fun r ↦ hi < v r)
  let m := (N_i.card - (M_budget + 2 * F)) - R_0.card
  obtain ⟨hm_B, hm_neg, hm_pos⟩ : m ≤ B_keep.card ∧ m ≤ R_neg.card ∧ m ≤ R_pos.card :=
    partition_shortfall_le z i.1 F M_budget ℓ Finset.sdiff_subset hU_mid hU'_sub hNi_sdiff
      hU'_byz_le
  have mem_reg_of_not_byz : ∀ {u : V}, u ∉ byz → u ∈ reg :=
    fun hu ↦ hreg_eq ▸ Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hu⟩
  have hrem_dist : ∀ b : {u : V // u ∈ B_keep},
      ∃ (a c : Reg) (θ : ℝ), 0 ≤ θ ∧ θ ≤ 1 ∧ θ * v a.1 + (1 - θ) * v c.1 = v b.1 := fun b ↦ by
    have hb_mid : b.1 ∈ S_mid ∩ byz := Finset.mem_inter.2
      ⟨hU_mid (Finset.mem_inter.1 (Finset.mem_inter.1 b.2).1).1, (Finset.mem_inter.1 b.2).2⟩
    have hS_sdiff : (R_all \ S_mid).card ≤ M_budget :=
      (Finset.card_le_card fun u hu ↦ Finset.mem_sdiff.2
        ⟨(Finset.mem_sdiff.1 hu).1, fun huU ↦ (Finset.mem_sdiff.1 hu).2 (hU_mid huU)⟩).trans
        hU_sdiff
    obtain ⟨hbyz_mid, hcard_mid⟩ :=
      card_mid_ge_succ_of_byz_nonempty hreg_eq hFLocal hRobust i hS_sub hS_sdiff ⟨b.1, hb_mid⟩
    have hi_mid : i.1 ∈ S_mid \ byz := Finset.mem_sdiff.2 ⟨hU_mid hi_U, hi_not_byz⟩
    have hIcc := mem_Icc_sdiff_of_mem_cwMmFilt hbyz_mid hi_mid
      (Finset.mem_inter.1 (Finset.mem_inter.1 b.2).1).2 (Or.inr hcard_mid)
    obtain ⟨r_min, hr_min, heq_min⟩ := Finset.exists_mem_eq_inf' ⟨i.1, hi_mid⟩ v
    obtain ⟨r_max, hr_max, heq_max⟩ := Finset.exists_mem_eq_sup' ⟨i.1, hi_mid⟩ v
    rw [heq_min, heq_max] at hIcc
    obtain ⟨θ, h0, h1, hcomb⟩ := exists_convex_comb_of_mem_Icc hIcc
    exact ⟨⟨r_min, mem_reg_of_not_byz (Finset.mem_sdiff.1 hr_min).2⟩,
      ⟨r_max, mem_reg_of_not_byz (Finset.mem_sdiff.1 hr_max).2⟩, θ, h0, h1, hcomb⟩
  obtain ⟨p, pick, bt_fn, hp_nn, hp_sum, hp_val, hpick_inj, hpick_mem, hp_ge⟩ :=
    exists_bkeep_redistribution ((min_le_right _ _).trans (le_max_right _ _)) hm_B hm_neg hm_pos
      (fun _ hr ↦ mem_reg_of_not_byz (Finset.mem_sdiff.1 (Finset.mem_filter.1 hr).1).2)
      (fun _ hr ↦ mem_reg_of_not_byz (Finset.mem_sdiff.1 (Finset.mem_filter.1 hr).1).2)
      (fun _ hr ↦ (Finset.mem_filter.1 hr).2) (fun _ hr ↦ (Finset.mem_filter.1 hr).2)
      (fun _ hb ↦ (mem_cwMmFilt.1 (Finset.mem_inter.1 (Finset.mem_inter.1 hb).1).2).2) hrem_dist
  have hp_sum' : ∀ b, ∑ j : Reg, p b j = 1 := fun b ↦ by convert hp_sum b
  have hp_val' : ∀ b, ∑ j : Reg, p b j * v j.1 = v b.1 := fun b ↦ by convert hp_val b
  classical
  let W_row : Reg → ℝ := fun j ↦
    (if j.1 ∈ S_keep then w j.1 else 0) + ∑ b : {u : V // u ∈ B_keep}, w b.1 * p b j
  have hw_nn : ∀ u ∈ S_keep, 0 ≤ w u := fun u hu ↦ hω.le.trans (hw_lb u hu)
  have hW_nn : ∀ j : Reg, 0 ≤ W_row j := fun j ↦
    add_nonneg (by split_ifs with hj; exacts [hw_nn j.1 hj, le_rfl])
      (Finset.sum_nonneg fun b _ ↦ mul_nonneg (hw_nn b.1 (Finset.mem_inter.1 b.2).1) (hp_nn b j))
  have hreg_part_of : ∀ g : V → ℝ, ∑ j : Reg, (if j.1 ∈ S_keep then w j.1 * g j.1 else 0) =
      ∑ r ∈ S_keep \ byz, w r * g r := fun g ↦ by
    rw [← Finset.sum_filter]
    exact Finset.sum_bij (fun j _ ↦ j.1)
      (fun j hj ↦ Finset.mem_sdiff.2
        ⟨(Finset.mem_filter.1 hj).2, notMem_byz_of_mem_reg hreg_eq j.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun r hr ↦ ⟨⟨r, mem_reg_of_not_byz (Finset.mem_sdiff.1 hr).2⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_sdiff.1 hr).1⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  have hW_weighted : ∀ g : V → ℝ, (∀ b : {u : V // u ∈ B_keep}, ∑ j : Reg, p b j * g j.1 = g b.1) →
      ∑ j : Reg, W_row j * g j.1 = ∑ u ∈ S_keep, w u * g u := fun g hg ↦ by
    simp only [W_row, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib]
    rw [hreg_part_of g]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    have hmul : ∀ b : {u : V // u ∈ B_keep},
        ∑ j : Reg, w b.1 * p b j * g j.1 = w b.1 * g b.1 := fun b ↦ by
      simp_rw [mul_assoc, ← Finset.mul_sum, hg b]
    simp_rw [hmul]
    rw [Finset.sum_coe_sort B_keep (fun u ↦ w u * g u),
      sum_sdiff_add_sum_inter S_keep byz (fun u ↦ w u * g u)]
  have hW_sum : ∑ j : Reg, W_row j = 1 := by
    simpa only [mul_one] using (hW_weighted (fun _ ↦ 1) (fun b ↦ by simpa using hp_sum' b)).trans
      (by simpa using hw_sum)
  have hW_val : vTilde = ∑ j : Reg, W_row j * v j.1 := hv_eq.trans (hW_weighted v hp_val').symm
  have hW_diag : ω ≤ W_row i := by
    simp only [W_row, hi_keep, ↓reduceIte]
    exact (hw_lb i.1 hi_keep).trans (le_add_of_nonneg_right
      (Finset.sum_nonneg fun b _ ↦ mul_nonneg (hw_nn b.1 (Finset.mem_inter.1 b.2).1) (hp_nn b i)))
  have hpick_wt : ∀ t : Fin m, ω / 2 ≤ W_row (pick t) := fun t ↦ by
    have hbt_wt := hw_lb _ (Finset.mem_inter.1 (bt_fn t).2).1
    have hsingle := Finset.single_le_sum
      (fun b _ ↦ mul_nonneg (hw_nn b.1 (Finset.mem_inter.1 b.2).1) (hp_nn b (pick t)))
      (Finset.mem_univ (bt_fn t))
    have hfirst : 0 ≤ (if (pick t).1 ∈ S_keep then w (pick t).1 else 0) := by
      split_ifs with hk; exacts [hw_nn _ hk, le_rfl]
    have hhalf_ge := hp_ge t
    exact (by nlinarith : ω / 2 ≤ w (bt_fn t).1 * p (bt_fn t) (pick t)).trans
      (hsingle.trans (le_add_of_nonneg_left hfirst))
  let P_set : Finset V := Finset.univ.image (fun t : Fin m ↦ (pick t).1)
  let Good : Finset V := R_0 ∪ P_set
  have hGood_sub : Good ⊆ N_i := Finset.union_subset
    (fun r hr ↦ hU'_sub (Finset.sdiff_subset (Finset.mem_inter.1 hr).2)) fun u hu ↦ by
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.1 hu
      exact (Finset.mem_union.1 (hpick_mem t)).elim
        (fun hn ↦ hU'_sub (Finset.sdiff_subset (Finset.mem_filter.1 hn).1))
        (fun hp ↦ hU'_sub (Finset.sdiff_subset (Finset.mem_filter.1 hp).1))
  have hGood_disj : Disjoint R_0 P_set := Finset.disjoint_right.2 fun u hu ht ↦ by
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.1 hu
    have hcw := (mem_cwMmFilt.1 (Finset.mem_inter.1 (Finset.mem_inter.1 ht).1).2).2
    exact (Finset.mem_union.1 (hpick_mem t)).elim
      (fun hn ↦ by linarith [(Finset.mem_filter.1 hn).2, hcw.1])
      (fun hp ↦ by linarith [(Finset.mem_filter.1 hp).2, hcw.2])
  have hGood_card : N_i.card - (M_budget + 2 * F) ≤ Good.card := by
    rw [Finset.card_union_of_disjoint hGood_disj,
      Finset.card_image_of_injective _ (fun _ _ h ↦ hpick_inj (Subtype.ext h)), Finset.card_univ,
      Fintype.card_fin]; omega
  let T_map : Finset V :=
    (Finset.univ.filter fun j : Reg ↦ ω / 2 ≤ W_row j).map (Function.Embedding.subtype _)
  have hi_T : i.1 ∈ T_map := Finset.mem_map.2
    ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, (half_le_self hω.le).trans hW_diag⟩, rfl⟩
  have hGood_T : Good ⊆ T_map := fun u hu ↦ (Finset.mem_union.1 hu).elim
    (fun huR ↦ Finset.mem_map.2
      ⟨⟨u, mem_reg_of_not_byz (Finset.mem_sdiff.1 (Finset.mem_inter.1 huR).2).2⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, by
          have hk := (Finset.mem_inter.1 huR).1; simp only [W_row, hk, ↓reduceIte]
          exact (half_le_self hω.le).trans ((hw_lb u hk).trans (le_add_of_nonneg_right
            (Finset.sum_nonneg fun b _ ↦ mul_nonneg (hw_nn b.1 (Finset.mem_inter.1 b.2).1)
              (hp_nn b _))))⟩, rfl⟩)
    (fun huP ↦ by
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.1 huP
      exact Finset.mem_map.2 ⟨pick t, Finset.mem_filter.2 ⟨Finset.mem_univ _, hpick_wt t⟩, rfl⟩)
  have hsdiff_sub : inNeighborFinset G i.1 \ T_map ⊆ N_i \ Good := fun u hu ↦
    Finset.mem_sdiff.2 ⟨Finset.mem_sdiff.2 ⟨(Finset.mem_sdiff.1 hu).1,
      Finset.notMem_singleton.2 fun h ↦ (Finset.mem_sdiff.1 hu).2 (h ▸ hi_T)⟩,
      fun huGood ↦ (Finset.mem_sdiff.1 hu).2 (hGood_T huGood)⟩
  have hNi_Good : (N_i \ Good).card ≤ M_budget + 2 * F := by
    have hsplit := Finset.card_sdiff_add_card_eq_card hGood_sub; omega
  exact ⟨W_row, hW_nn, hW_sum, hW_val, hW_diag, (Finset.card_le_card hsdiff_sub).trans hNi_Good⟩

private lemma exists_regular_matrix_of_row_family {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    {G : Digraph V} {reg : Finset V} (hreg : reg.Nonempty) {F : ℕ} {M_budget : Fin d → ℕ}
    (hRobust : ∀ ℓ : Fin d, IsRRobust G (M_budget ℓ + 2 * F + 1)) {ω : ℝ} (hω : 0 < ω)
    (z zTilde : ℕ → V → EuclideanSpace ℝ (Fin d))
    (hrow : ∀ (ℓ : Fin d) (k : ℕ) (i : {v : V // v ∈ reg}), ∃ W_row : {v : V // v ∈ reg} → ℝ,
      (∀ j, 0 ≤ W_row j) ∧ (∑ j, W_row j = 1) ∧ (zTilde k i.1 ℓ = ∑ j, W_row j * z k j.1 ℓ) ∧
      ω ≤ W_row i ∧ (inNeighborFinset G i.1 \
        ((Finset.univ.filter fun j : {v : V // v ∈ reg} ↦ ω / 2 ≤ W_row j).map
          (Function.Embedding.subtype _))).card ≤ M_budget ℓ + 2 * F) :
    ∃ W : Fin d → ℕ → Matrix {v : V // v ∈ reg} {v : V // v ∈ reg} ℝ,
      (∀ ℓ k, W ℓ k ∈ Matrix.rowStochastic ℝ {v : V // v ∈ reg}) ∧
      (∀ k ℓ (i : {v : V // v ∈ reg}),
        zTilde k i.1 ℓ = (W ℓ k *ᵥ (fun j : {v : V // v ∈ reg} ↦ z k j.1 ℓ)) i) ∧
      (∀ ℓ k (i : {v : V // v ∈ reg}), ω ≤ W ℓ k i i) ∧
      (∀ ℓ k, IsRooted (thresholdGraph (ω / 2) (W ℓ k))) ∧
      (∀ ℓ, IsRepeatedlyJointlyRooted (fun k ↦ thresholdGraph (ω / 2) (W ℓ k))) ∧
      (∀ ℓ, IsRepeatedlyJointlyRooted (fun k ↦ stochasticGraph (W ℓ k))) := by
  let Reg := {v : V // v ∈ reg}
  let W : Fin d → ℕ → Matrix Reg Reg ℝ := fun ℓ k ↦ Matrix.of fun i j ↦ (hrow ℓ k i).choose j
  have hspec := fun ℓ k i ↦ (hrow ℓ k i).choose_spec
  have hroot : ∀ ℓ k, IsRooted (thresholdGraph (ω / 2) (W ℓ k)) := fun ℓ k ↦ by
    refine isRooted_subtype_of_isRRobust (by omega) (hRobust ℓ) hreg _ fun i ↦ ?_
    have hin_eq : inNeighborFinset (thresholdGraph (ω / 2) (W ℓ k)) i =
        Finset.univ.filter (fun j : Reg ↦ ω / 2 ≤ (hrow ℓ k i).choose j) := by
      ext j; rw [mem_inNeighborFinset, thresholdGraph_adj, Finset.mem_filter]; simp [W]
    rw [hin_eq]; exact (hspec ℓ k i).2.2.2.2
  exact ⟨W, fun ℓ k ↦ Matrix.mem_rowStochastic_iff_sum.2
      ⟨fun i j ↦ (hspec ℓ k i).1 j, fun i ↦ (hspec ℓ k i).2.1⟩,
    fun k ℓ i ↦ (hspec ℓ k i).2.2.1, fun ℓ k i ↦ (hspec ℓ k i).2.2.2.1, hroot,
    fun ℓ ↦ isRepeatedlyJointlyRooted_of_forall_isRooted (hroot ℓ),
    fun ℓ ↦ isRepeatedlyJointlyRooted_of_forall_isRooted fun k ↦
      (hroot ℓ k).mono (thresholdGraph_le_stochasticGraph (half_pos hω) (W ℓ k))⟩

/-- **Regular mixing matrix representation for `cwMmFilt` + `IsCwAverage` (equivocating Byzantine
model)**: under an `F`-local Byzantine set `byz` (`reg = Finset.univ \ byz` nonempty),
`(2 * F + 1)`-robustness of `G`, per-recipient received messages `zRecv` agreeing with `z` on
regular senders `j ∈ reg` (while Byzantine senders may send arbitrary distinct values to different
neighbors), and coordinatewise weight lower bound `ω > 0`, every coordinatewise min-max filtered
average over `inNeighborFinset G i ∪ {i}` can be written as a row-stochastic matrix-vector product
over `{v // v ∈ reg}` with diagonal entries `≥ ω` and rooted `(ω / 2)`-threshold digraphs at every
step (hence repeatedly jointly rooted `(ω / 2)`-threshold and communication digraph sequences). -/
theorem exists_regular_matrix_of_cwMmFilt {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    {G : Digraph V} {byz reg : Finset V} (hreg_eq : reg = Finset.univ \ byz)
    (hreg : reg.Nonempty) {F : ℕ} (hFLocal : IsFLocal G F byz)
    (hRobust : IsRRobust G (2 * F + 1)) {ω : ℝ}
    {z zTilde : ℕ → V → EuclideanSpace ℝ (Fin d)}
    {zRecv : ℕ → V → V → EuclideanSpace ℝ (Fin d)} {w : ℕ → V → Fin d → V → ℝ}
    (hzRecv : ∀ k : ℕ, ∀ i ∈ reg, ∀ j ∈ reg, zRecv k i j = z k j)
    (havg : ∀ k : ℕ, ∀ i ∈ reg,
      IsCwAverage (fun ℓ ↦ cwMmFilt (inNeighborFinset G i ∪ {i}) (zRecv k i) i F ℓ)
        (zRecv k i) (zTilde k i) (w k i))
    (hw : SatisfiesAsmCwWeightMatrices ω reg
      (fun k i ℓ ↦ cwMmFilt (inNeighborFinset G i ∪ {i}) (zRecv k i) i F ℓ) w) :
    ∃ W : Fin d → ℕ → Matrix {v : V // v ∈ reg} {v : V // v ∈ reg} ℝ,
      (∀ ℓ k, W ℓ k ∈ Matrix.rowStochastic ℝ {v : V // v ∈ reg}) ∧
      (∀ k ℓ (i : {v : V // v ∈ reg}),
        zTilde k i.1 ℓ = (W ℓ k *ᵥ (fun j : {v : V // v ∈ reg} ↦ z k j.1 ℓ)) i) ∧
      (∀ ℓ k (i : {v : V // v ∈ reg}), ω ≤ W ℓ k i i) ∧
      (∀ ℓ k, IsRooted (thresholdGraph (ω / 2) (W ℓ k))) ∧
      (∀ ℓ, IsRepeatedlyJointlyRooted (fun k ↦ thresholdGraph (ω / 2) (W ℓ k))) ∧
      (∀ ℓ, IsRepeatedlyJointlyRooted (fun k ↦ stochasticGraph (W ℓ k))) := by
  rcases satisfiesAsmCwWeightMatrices_iff.1 hw with ⟨hω, hw_lb⟩
  have hrob0 : IsRRobust G (0 + 2 * F + 1) := by simpa only [zero_add] using hRobust
  refine exists_regular_matrix_of_row_family (M_budget := fun _ ↦ 0) hreg (fun _ ↦ hrob0) hω
    z zTilde fun ℓ k i ↦ ?_
  let R_all := inNeighborFinset G i.1 ∪ {i.1}
  have hcw_eq : R_all ∩ cwMmFilt R_all (zRecv k i.1) i.1 F ℓ =
      cwMmFilt R_all (zRecv k i.1) i.1 F ℓ :=
    Finset.inter_eq_right.2 (cwMmFilt_subset R_all (zRecv k i.1) i.1 F ℓ)
  have havg_i := (isCwAverage_iff.1 (havg k i.1 i.2)) ℓ
  obtain ⟨W_row, hnn, hsum, hval, hdiag, hcard⟩ :=
    exists_regular_row_of_cwMmFilt_sub (M_budget := 0) (vTilde := zTilde k i.1 ℓ) hreg_eq hFLocal
      hrob0 hω (zRecv k i.1) ℓ i (Finset.mem_union_right _ (Finset.mem_singleton_self _))
      Finset.Subset.rfl Finset.Subset.rfl (by simp) (by rw [hcw_eq]; exact hw_lb k i.1 i.2 ℓ)
      (by rw [hcw_eq]; exact havg_i.2.1) (by rw [hcw_eq]; exact havg_i.2.2)
  refine ⟨W_row, hnn, hsum, hval.trans (Finset.sum_congr rfl fun j _ ↦ ?_), hdiag, hcard⟩
  rw [hzRecv k i.1 i.2 j.1 j.2]

private lemma sum_smul_apply {ι : Type*} {d : ℕ} (s : Finset ι) (w : ι → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin d)) (ℓ : Fin d) :
    (∑ j ∈ s, w j • x j) ℓ = ∑ j ∈ s, w j * x j ℓ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
private lemma sdmmfd_robust_eq {d F : ℕ} (hd : 1 ≤ d) :
    (2 * d - 1) * F + 2 * F + 1 = (2 * d + 1) * F + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [show 2 * (1 + m) - 1 = 2 * m + 1 by omega]; ring
private lemma sdmmfd_budget_eq {d F : ℕ} (hd : 1 ≤ d) :
    F + (d - 1) * (2 * F) = (2 * d - 1) * F := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [show 1 + m - 1 = m by omega, show 2 * (1 + m) - 1 = 2 * m + 1 by omega]; ring

/-- **Regular mixing matrix representation for SDMMFD (`distFilt` + `fullMmFilt` + `IsFullAverage`,
equivocating Byzantine model)**: under an `F`-local Byzantine set `byz`
(`reg = Finset.univ \ byz` nonempty), `((2 * d + 1) * F + 1)`-robustness of `G`, per-recipient
received messages `xRecv` agreeing with `x` on regular senders `j ∈ reg` (with arbitrary
Byzantine equivocation across recipients), and weight lower bound `ω > 0`, every SDMMFD filtered
full-vector average can be written coordinatewise as a row-stochastic matrix-vector product over
`{v // v ∈ reg}` with diagonal entries `≥ ω` and rooted `(ω / 2)`-threshold digraphs at every
step (hence repeatedly jointly rooted `(ω / 2)`-threshold and communication digraph sequences). -/
theorem exists_regular_matrix_of_sdmmfd {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    {G : Digraph V} {byz reg : Finset V} (hreg_eq : reg = Finset.univ \ byz)
    (hreg : reg.Nonempty) {F : ℕ} (hFLocal : IsFLocal G F byz)
    (hRobust : IsRRobust G ((2 * d + 1) * F + 1)) {ω : ℝ}
    {x xTilde y : ℕ → V → EuclideanSpace ℝ (Fin d)}
    {xRecv : ℕ → V → V → EuclideanSpace ℝ (Fin d)} {w : ℕ → V → V → ℝ}
    (hxRecv : ∀ k : ℕ, ∀ i ∈ reg, ∀ j ∈ reg, xRecv k i j = x k j)
    (havg : ∀ k : ℕ, ∀ i ∈ reg, IsFullAverage
      (fullMmFilt (distFilt (inNeighborFinset G i ∪ {i}) (xRecv k i) (y k i) i F)
        (xRecv k i) i F) (xRecv k i) (xTilde k i) (w k i))
    (hw : SatisfiesAsmWeightMatrices ω reg
      (fun k i ↦ fullMmFilt (distFilt (inNeighborFinset G i ∪ {i}) (xRecv k i) (y k i) i F)
        (xRecv k i) i F) w) :
    ∃ W : Fin d → ℕ → Matrix {v : V // v ∈ reg} {v : V // v ∈ reg} ℝ,
      (∀ ℓ k, W ℓ k ∈ Matrix.rowStochastic ℝ {v : V // v ∈ reg}) ∧
      (∀ k ℓ (i : {v : V // v ∈ reg}),
        xTilde k i.1 ℓ = (W ℓ k *ᵥ (fun j : {v : V // v ∈ reg} ↦ x k j.1 ℓ)) i) ∧
      (∀ ℓ k (i : {v : V // v ∈ reg}), ω ≤ W ℓ k i i) ∧
      (∀ ℓ k, IsRooted (thresholdGraph (ω / 2) (W ℓ k))) ∧
      (∀ ℓ, IsRepeatedlyJointlyRooted (fun k ↦ thresholdGraph (ω / 2) (W ℓ k))) ∧
      (∀ ℓ, IsRepeatedlyJointlyRooted (fun k ↦ stochasticGraph (W ℓ k))) := by
  rcases satisfiesAsmWeightMatrices_iff.1 hw with ⟨hω, hw_lb⟩
  have hrob_ℓ : ∀ ℓ : Fin d, IsRRobust G ((2 * d - 1) * F + 2 * F + 1) := fun ℓ ↦ by
    have hd : 1 ≤ d := by have := ℓ.isLt; omega
    rwa [sdmmfd_robust_eq hd]
  refine exists_regular_matrix_of_row_family (M_budget := fun _ ↦ (2 * d - 1) * F) hreg
    hrob_ℓ hω x xTilde fun ℓ k i ↦ ?_
  have hd_pos : 1 ≤ d := by have := ℓ.isLt; omega
  let R_all := inNeighborFinset G i.1 ∪ {i.1}
  let S_mid := distFilt R_all (xRecv k i.1) (y k i.1) i.1 F
  let B_other :=
    (Finset.univ.erase ℓ).biUnion (fun ℓ' ↦ S_mid \ cwMmFilt S_mid (xRecv k i.1) i.1 F ℓ')
  let U := S_mid \ B_other
  have hi_mid : i.1 ∈ S_mid := self_mem_distFilt (xRecv k i.1) (y k i.1)
    (Finset.mem_union_right _ (Finset.mem_singleton_self _)) F
  have hi_U : i.1 ∈ U := Finset.mem_sdiff.2 ⟨hi_mid, fun hB ↦ by
    obtain ⟨ℓ', _, hℓ'⟩ := Finset.mem_biUnion.1 hB
    exact (Finset.mem_sdiff.1 hℓ').2 (self_mem_cwMmFilt (xRecv k i.1) hi_mid F ℓ')⟩
  have hkeep_eq : U ∩ cwMmFilt S_mid (xRecv k i.1) i.1 F ℓ = fullMmFilt S_mid (xRecv k i.1) i.1 F :=
    by
    ext j
    simp only [U, B_other, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_biUnion,
      Finset.mem_erase, Finset.mem_univ, and_true, mem_cwMmFilt, mem_fullMmFilt]
    refine ⟨fun ⟨⟨hj_mid, hother⟩, _, hjℓ⟩ ↦ ⟨hj_mid, fun ℓ' ↦ ?_⟩,
      fun ⟨hj_mid, hall⟩ ↦ ⟨⟨hj_mid, fun ⟨ℓ', _, _, hnot⟩ ↦ hnot ⟨hj_mid, hall ℓ'⟩⟩, hj_mid,
        hall ℓ⟩⟩
    by_cases h_eq : ℓ' = ℓ
    · exact h_eq ▸ hjℓ
    · by_contra hnot; exact hother ⟨ℓ', h_eq, hj_mid, fun ⟨_, h⟩ ↦ hnot h⟩
  have hR_U_card : (R_all \ U).card ≤ (2 * d - 1) * F := by
    have hsub_union : R_all \ U ⊆ (R_all \ S_mid) ∪ B_other := fun u hu ↦ by
      rcases Finset.mem_sdiff.1 hu with ⟨huR, huU⟩
      by_cases hum : u ∈ S_mid
      · exact Finset.mem_union_right _ (by
          by_contra hnot; exact huU (Finset.mem_sdiff.2 ⟨hum, hnot⟩))
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨huR, hum⟩)
    have hB_card : B_other.card ≤ (d - 1) * (2 * F) :=
      Finset.card_biUnion_le.trans <|
        (Finset.sum_le_sum fun ℓ' _ ↦ card_sdiff_cwMmFilt_le S_mid (xRecv k i.1) i.1 F ℓ').trans_eq
          (by simp [Finset.card_erase_of_mem (Finset.mem_univ ℓ)])
    exact (Finset.card_le_card hsub_union).trans <| (Finset.card_union_le _ _).trans <|
      (add_le_add (card_sdiff_distFilt_le R_all (xRecv k i.1) (y k i.1) i.1 F) hB_card).trans_eq
        (sdmmfd_budget_eq hd_pos)
  rcases isFullAverage_iff.1 (havg k i.1 i.2) with ⟨_, hw_sum, hx_eq⟩
  obtain ⟨W_row, hnn, hsum, hval, hdiag, hcard⟩ :=
    exists_regular_row_of_cwMmFilt_sub (M_budget := (2 * d - 1) * F) (vTilde := xTilde k i.1 ℓ)
      hreg_eq hFLocal (hrob_ℓ ℓ) hω (xRecv k i.1) ℓ i hi_U Finset.sdiff_subset
      (distFilt_subset R_all (xRecv k i.1) (y k i.1) i.1 F) hR_U_card
      (by rw [hkeep_eq]; exact hw_lb k i.1 i.2) (by rw [hkeep_eq]; exact hw_sum)
      (by rw [hkeep_eq, hx_eq, sum_smul_apply])
  refine ⟨W_row, hnn, hsum, hval.trans (Finset.sum_congr rfl fun j _ ↦ ?_), hdiag, hcard⟩
  rw [hxRecv k i.1 i.2 j.1 j.2]

end WeightRedistribution

/-! ### 3. Exponential convergence of auxiliary iterates -/

section AuxConvergence

/-- **Exponential convergence of auxiliary states under `cwMmFilt` (`IsAuxUpdate`, equivocating
Byzantine model)**: if `byz` is `F`-local in a `(2 * F + 1)`-robust digraph `G`
(`reg = Finset.univ \ byz` nonempty), received auxiliary messages `yRecv` agree with `y` on regular
senders `j ∈ reg` (while Byzantine senders may equivocate arbitrarily across recipients), and the
regular auxiliary iterates evolve by `y (k + 1) i = yTilde k i` where `yTilde k i` is a
coordinatewise min-max filtered average with weights uniformly bounded below by `ω > 0`, then there
exist `c₁ > 0`, `c₂ > 0`, and a common limit `yInf : EuclideanSpace ℝ (Fin d)` such that every
coordinate `yInf ℓ` lies in `[reg.inf' hreg (y k · ℓ), reg.sup' hreg (y k · ℓ)]` at every step `k`
and `‖y k i - yInf‖ < c₁ * Real.exp (-c₂ * k)` (hence `y k i → yInf`) for every `i ∈ reg`. -/
theorem exists_aux_convergence {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    {G : Digraph V} {byz reg : Finset V} (hreg_eq : reg = Finset.univ \ byz)
    (hreg : reg.Nonempty) {F : ℕ} (hFLocal : IsFLocal G F byz)
    (hRobust : IsRRobust G (2 * F + 1)) {ω : ℝ}
    {y yTilde : ℕ → V → EuclideanSpace ℝ (Fin d)}
    {yRecv : ℕ → V → V → EuclideanSpace ℝ (Fin d)} {wY : ℕ → V → Fin d → V → ℝ}
    (hyRecv : ∀ k : ℕ, ∀ i ∈ reg, ∀ j ∈ reg, yRecv k i j = y k j)
    (haux : IsAuxUpdate reg y yTilde)
    (havg : ∀ k : ℕ, ∀ i ∈ reg,
      IsCwAverage (fun ℓ ↦ cwMmFilt (inNeighborFinset G i ∪ {i}) (yRecv k i) i F ℓ)
        (yRecv k i) (yTilde k i) (wY k i))
    (hwY : SatisfiesAsmCwWeightMatrices ω reg
      (fun k i ℓ ↦ cwMmFilt (inNeighborFinset G i ∪ {i}) (yRecv k i) i F ℓ) wY) :
    ∃ (c₁ c₂ : ℝ) (yInf : EuclideanSpace ℝ (Fin d)),
      0 < c₁ ∧ 0 < c₂ ∧
      (∀ k : ℕ, ∀ ℓ : Fin d,
        yInf ℓ ∈ Set.Icc (reg.inf' hreg (fun i ↦ y k i ℓ)) (reg.sup' hreg (fun i ↦ y k i ℓ))) ∧
      (∀ i ∈ reg, ∀ k : ℕ, ‖y k i - yInf‖ < c₁ * Real.exp (-c₂ * (k : ℝ))) ∧
      (∀ i ∈ reg, Filter.Tendsto (fun k ↦ y k i) Filter.atTop (𝓝 yInf)) := by
  let Reg := {v : V // v ∈ reg}
  have : Nonempty Reg := ⟨⟨hreg.choose, hreg.choose_spec⟩⟩
  have hω : 0 < ω := (satisfiesAsmCwWeightMatrices_iff.1 hwY).1
  obtain ⟨W, hW_stoch, hW_tilde, hW_diag, _, hW_rjr, _⟩ :=
    exists_regular_matrix_of_cwMmFilt hreg_eq hreg hFLocal hRobust hyRecv havg hwY
  obtain ⟨ρ', lam, q, hρ'_nn, hlam0, hlam1, hq_nn, hq_sum, _, hq_prod, hbound⟩ :=
    exists_ergodic_limit_fin_of_thresholdRooted (half_pos hω) hW_stoch
      (fun ℓ k i ↦ (half_le_self hω.le).trans (hW_diag ℓ k i)) hW_rjr
  let u : Fin d → ℕ → Reg → ℝ := fun ℓ k j ↦ y k j.1 ℓ
  have hu_step : ∀ ℓ k, u ℓ (k + 1) = W ℓ k *ᵥ u ℓ k := fun ℓ k ↦ by
    ext i
    simpa only [u] using (congrArg (fun v ↦ v ℓ) (isAuxUpdate_iff.1 haux k i.1 i.2)).trans
      (hW_tilde k ℓ i)
  have hu_prod : ∀ ℓ k, u ℓ k = transitionProd (W ℓ) 0 k *ᵥ u ℓ 0 := fun ℓ k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [hu_step ℓ k, ih, Matrix.mulVec_mulVec, transitionProd_succ, zero_add]
  let yInf : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun ℓ ↦ dotProduct (q ℓ 0) (u ℓ 0))
  have hyInf_eq : ∀ k : ℕ, ∀ ℓ : Fin d, yInf ℓ = dotProduct (q ℓ k) (u ℓ k) := fun k ℓ ↦ by
    change dotProduct (q ℓ 0) (u ℓ 0) = dotProduct (q ℓ k) (u ℓ k)
    rw [hu_prod ℓ k, Matrix.dotProduct_mulVec, ← hq_prod ℓ 0 k, zero_add]
  have hIcc : ∀ k : ℕ, ∀ ℓ : Fin d,
      yInf ℓ ∈ Set.Icc (reg.inf' hreg (fun i ↦ y k i ℓ)) (reg.sup' hreg (fun i ↦ y k i ℓ)) :=
    fun k ℓ ↦ by
      rw [hyInf_eq k ℓ]; dsimp only [dotProduct, u]
      refine ⟨?_, ?_⟩
      · calc reg.inf' hreg (fun i ↦ y k i ℓ)
            = ∑ j : Reg, q ℓ k j * reg.inf' hreg (fun i ↦ y k i ℓ) := by
              rw [← Finset.sum_mul, hq_sum ℓ k, one_mul]
          _ ≤ ∑ j : Reg, q ℓ k j * y k j.1 ℓ := Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left (Finset.inf'_le (fun i ↦ y k i ℓ) j.2) (hq_nn ℓ k j)
      · calc ∑ j : Reg, q ℓ k j * y k j.1 ℓ
            ≤ ∑ j : Reg, q ℓ k j * reg.sup' hreg (fun i ↦ y k i ℓ) := Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left (Finset.le_sup' (fun i ↦ y k i ℓ) j.2) (hq_nn ℓ k j)
          _ = reg.sup' hreg (fun i ↦ y k i ℓ) := by rw [← Finset.sum_mul, hq_sum ℓ k, one_mul]
  let M₀ : ℝ := reg.sup' hreg (fun r ↦ linfNorm (y 0 r))
  have hM₀_nn : 0 ≤ M₀ :=
    (linfNorm_nonneg _).trans (Finset.le_sup' (fun r ↦ linfNorm (y 0 r)) hreg.choose_spec)
  have hnorm_le : ∀ i ∈ reg, ∀ k : ℕ, ‖y k i - yInf‖ ≤ (√(d : ℝ) * ρ' * M₀) * lam ^ k :=
    fun i hi k ↦ by
      let i' : Reg := ⟨i, hi⟩
      have hcoord : ∀ ℓ : Fin d, |y k i ℓ - yInf ℓ| ≤ ρ' * lam ^ k * M₀ := fun ℓ ↦ by
        have huk := congrFun (hu_prod ℓ k) i'
        dsimp only [u] at huk
        have hdiff : y k i ℓ - yInf ℓ =
            dotProduct (transitionProd (W ℓ) 0 k i' - q ℓ 0) (u ℓ 0) := by
          rw [huk]; exact (sub_dotProduct (transitionProd (W ℓ) 0 k i') (q ℓ 0) (u ℓ 0)).symm
        rw [hdiff]; dsimp only [dotProduct, Pi.sub_apply, u]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ j : Reg, |(transitionProd (W ℓ) 0 k i' j - q ℓ 0 j) * y 0 j.1 ℓ|
            ≤ ∑ j : Reg, |transitionProd (W ℓ) 0 k i' j - q ℓ 0 j| * M₀ :=
              Finset.sum_le_sum fun j _ ↦ by
                rw [abs_mul]
                exact mul_le_mul_of_nonneg_left ((abs_apply_le_linfNorm (y 0 j.1) ℓ).trans
                  (Finset.le_sup' (fun r ↦ linfNorm (y 0 r)) j.2)) (abs_nonneg _)
          _ ≤ (ρ' * lam ^ k) * M₀ := by
              rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hbound ℓ 0 k i') hM₀_nn
          _ = ρ' * lam ^ k * M₀ := by ring
      exact (norm_le_sqrt_card_mul_linfNorm _).trans <|
        (mul_le_mul_of_nonneg_left ((linfNorm_le_iff (by positivity)).2 hcoord)
          (Real.sqrt_nonneg _)).trans_eq (by ring)
  let c₁ : ℝ := √(d : ℝ) * ρ' * M₀ + 1
  let c₂ : ℝ := -Real.log lam
  have hexp_eq : ∀ k : ℕ, Real.exp (-c₂ * (k : ℝ)) = lam ^ k := fun k ↦ by
    rw [show -c₂ * (k : ℝ) = (k : ℝ) * Real.log lam by dsimp only [c₂]; ring,
      Real.exp_nat_mul, Real.exp_log hlam0]
  have hexp_lt : ∀ i ∈ reg, ∀ k : ℕ, ‖y k i - yInf‖ < c₁ * Real.exp (-c₂ * (k : ℝ)) :=
    fun i hi k ↦ by
      rw [hexp_eq k]; have hpos := pow_pos hlam0 k
      have hle := hnorm_le i hi k; dsimp only [c₁]; linarith
  refine ⟨c₁, c₂, yInf, by positivity, neg_pos.2 (Real.log_neg hlam0 hlam1), hIcc, hexp_lt,
    fun i hi ↦ tendsto_iff_norm_sub_tendsto_zero.2 ?_⟩
  have hzero : Filter.Tendsto (fun k : ℕ ↦ c₁ * lam ^ k) Filter.atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hlam0.le hlam1).const_mul c₁
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun k ↦ (hexp_lt i hi k).le.trans_eq (by rw [hexp_eq k])) hzero

end AuxConvergence
end Papers.arxiv_2305_10810
