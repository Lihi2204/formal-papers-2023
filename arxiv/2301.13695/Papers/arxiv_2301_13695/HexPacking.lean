module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Panna Gehér, "Note on the chromatic number
   of Minkowski planes: the regular polygon case", arXiv:2301.13695,
   https://arxiv.org/abs/2301.13695v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_13695.HexTile

/-!
# Boundary Exclusion, Lattice 6-Coloring, and Section 2 Packing Criterion

Strict half-open boundary exclusion lemmas, the periodic `6`-coloring defined by a hexagon lattice
tiling, and the Section 2 Minkowski-sum packing properness criterion for regular `2 * k`-gons:

* **Strict boundary exclusion**: `hexTile_linear_lt_of_only_A2A3`,
  `hexTile_linear_lt_of_only_A3A4`, `hexTile_linear_lt_of_only_A1A2`, and
  `hexTile_linear_lt_of_lt_all`.
* **Lattice--sublattice 6-coloring and separation criteria**: `hexLatticeColorFn`,
  `hexLatticeColorFn_isRegular`, `norm_sq_lattice_ge_of_det`, `disjoint_sum_of_norm_gt_four`,
  `disjoint_sum_of_lt_le_linear_sep`, `disjoint_sum_of_le_lt_linear_sep`, and
  `disjoint_sum_of_strict_linear_sep`.
* **Section 2 packing properness criterion**: `exists_regularColoring_six_of_hexPacking` and
  `exists_regularColoring_six_of_small_lattice`.

## Main declarations

* `hexTile_linear_lt_of_only_A2A3`, `hexTile_linear_lt_of_only_A3A4`,
  `hexTile_linear_lt_of_only_A1A2`, `hexTile_linear_lt_of_lt_all`.
* `hexLatticeColorFn`, `hexLatticeColorFn_def`, `hexLatticeColorFn_isRegular`,
  `norm_sq_lattice_ge_of_det`.
* `disjoint_sum_of_norm_gt_four`, `disjoint_sum_of_lt_le_linear_sep`,
  `disjoint_sum_of_le_lt_linear_sep`, `disjoint_sum_of_strict_linear_sep`.
* `exists_regularColoring_six_of_hexPacking`, `exists_regularColoring_six_of_small_lattice`.

## Source correspondence

* `szines.tex`: Section 2 (`\label{coloring}`, periodic
  `6`-coloring on the hexagonal tiling $\mathcal{L}$, sublattice $\mathcal{L}'$, and Minkowski-sum
  packing $\mathcal{L}' + C/2 \oplus H$), Section 3 (`\label{proof}`, small-lattice reduction,
  `arXiv:2301.13695v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_13695

open Metric Set Convex SimpleGraph Polygon
open scoped EuclideanGeometry RealInnerProductSpace Pointwise

/-! ### Strict Boundary Exclusion Lemmas -/

section BoundaryExclusion

private lemma hexTile_mem_convex_combo {e₁ e₂ : EuclideanSpace ℝ (Fin 2)} {α β : ℝ}
    (hdet : hexDet e₁ e₂ ≠ 0) (hα₁ : -1 / 2 < α) (hα₂ : α < 0) (hβ₁ : 0 < β)
    (hβ₂ : β < 1 / 2) (hαβ : 1 / 2 < β - α) {h : EuclideanSpace ℝ (Fin 2)}
    (hh : h ∈ hexTile e₁ e₂ α β) :
    ∃ w : Fin 6 → ℝ, (∀ i : Fin 6, 0 ≤ w i) ∧ ∑ i : Fin 6, w i = 1 ∧
      ∑ i : Fin 6, w i • hexVertex e₁ e₂ α β i = h := by
  classical
  have hh_hull := hexTile_subset_convexHull hdet hα₁ hα₂ hβ₁ hβ₂ hαβ hh
  rw [convexHull_range_eq_exists_affineCombination] at hh_hull
  obtain ⟨s, w, hw_nn, hw_sum, hw_eq⟩ := hh_hull
  refine ⟨fun i ↦ if i ∈ s then w i else 0, fun i ↦ ?_, ?_, ?_⟩
  · dsimp only; split_ifs with hi; exacts [hw_nn i hi, le_rfl]
  · rw [← Finset.sum_filter (p := fun i ↦ i ∈ s)]
    simpa [Finset.filter_mem_eq_inter, Finset.univ_inter] using hw_sum
  · rw [← hw_eq, Finset.affineCombination_eq_linear_combination _ _ _ hw_sum,
      ← Finset.sum_subset (Finset.subset_univ s) (fun i _ hi ↦ by simp [hi])]
    exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]

private lemma hexCoordS_basis {e₁ e₂ : EuclideanSpace ℝ (Fin 2)} (hdet : hexDet e₁ e₂ ≠ 0)
    (a b : ℝ) : hexCoordS e₁ e₂ (a • e₁ + b • e₂) = a := by
  simpa using hexCoordS_add_smul hdet 0 a b

private lemma hexCoordT_basis {e₁ e₂ : EuclideanSpace ℝ (Fin 2)} (hdet : hexDet e₁ e₂ ≠ 0)
    (a b : ℝ) : hexCoordT e₁ e₂ (a • e₁ + b • e₂) = b := by
  simpa using hexCoordT_add_smul hdet 0 a b

private lemma hexTile_linear_lt_of_only_pair {e₁ e₂ : EuclideanSpace ℝ (Fin 2)} {α β : ℝ}
    (hdet : hexDet e₁ e₂ ≠ 0) (hα₁ : -1 / 2 < α) (hα₂ : α < 0) (hβ₁ : 0 < β)
    (hβ₂ : β < 1 / 2) (hαβ : 1 / 2 < β - α) {f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ}
    {M : ℝ} (p q : Fin 6) (hpq_ne : p ≠ q) (h_le : ∀ i : Fin 6, f (hexVertex e₁ e₂ α β i) ≤ M)
    (h_eq : ∀ i : Fin 6, f (hexVertex e₁ e₂ α β i) = M → i = p ∨ i = q)
    (h_excl : ∀ w : Fin 6 → ℝ, w p + w q = 1 →
      w p • hexVertex e₁ e₂ α β p + w q • hexVertex e₁ e₂ α β q ∉ hexTile e₁ e₂ α β)
    {h : EuclideanSpace ℝ (Fin 2)} (hh : h ∈ hexTile e₁ e₂ α β) :
    f h < M := by
  obtain ⟨w, hw_nn, hw_sum, rfl⟩ := hexTile_mem_convex_combo hdet hα₁ hα₂ hβ₁ hβ₂ hαβ hh
  have hle : f (∑ i : Fin 6, w i • hexVertex e₁ e₂ α β i) ≤ M := by
    rw [map_sum]
    calc ∑ i : Fin 6, f (w i • hexVertex e₁ e₂ α β i)
        = ∑ i : Fin 6, w i * f (hexVertex e₁ e₂ α β i) := by simp [map_smul, smul_eq_mul]
      _ ≤ ∑ i : Fin 6, w i * M :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (h_le i) (hw_nn i)
      _ = M := by rw [← Finset.sum_mul, hw_sum, one_mul]
  refine hle.lt_of_ne fun heq ↦ ?_
  have hdiff_zero : ∑ i : Fin 6, w i * (M - f (hexVertex e₁ e₂ α β i)) = 0 := by
    have hs1 : ∑ i : Fin 6, w i * (M - f (hexVertex e₁ e₂ α β i)) =
        ∑ i : Fin 6, (w i * M - w i * f (hexVertex e₁ e₂ α β i)) :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hs1, Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum, one_mul]
    have hs2 : ∑ i : Fin 6, w i * f (hexVertex e₁ e₂ α β i) =
        f (∑ i : Fin 6, w i • hexVertex e₁ e₂ α β i) := by
      rw [map_sum]; simp [map_smul, smul_eq_mul]
    rw [hs2, heq, sub_self]
  have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    mul_nonneg (hw_nn i) (sub_nonneg.mpr (h_le i))).mp hdiff_zero
  have hsupp : ∀ i : Fin 6, i ≠ p → i ≠ q → w i = 0 := fun i hip hiq ↦ by
    by_contra hwi
    have hmul := hterm_zero i (Finset.mem_univ i)
    have hsub : M - f (hexVertex e₁ e₂ α β i) = 0 := (mul_eq_zero.mp hmul).resolve_left hwi
    rcases h_eq i (by linarith) with rfl | rfl <;> contradiction
  have hw_pq : w p + w q = 1 := by
    have hsum1 : ∑ i : Fin 6, w i = w p + w q := by
      rw [← Finset.sum_pair hpq_ne]
      exact (Finset.sum_subset (Finset.subset_univ {p, q}) fun i _ hi ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        exact hsupp i hi.1 hi.2).symm
    exact hsum1.symm.trans hw_sum
  have hsum_pq : ∑ i : Fin 6, w i • hexVertex e₁ e₂ α β i =
      w p • hexVertex e₁ e₂ α β p + w q • hexVertex e₁ e₂ α β q := by
    rw [← Finset.sum_pair (f := fun i ↦ w i • hexVertex e₁ e₂ α β i) hpq_ne]
    exact (Finset.sum_subset (Finset.subset_univ {p, q}) fun i _ hi ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      rw [hsupp i hi.1 hi.2, zero_smul]).symm
  exact h_excl w hw_pq (hsum_pq ▸ hh)

/-- Strict boundary exclusion along edge `A₂ -- A₃` (`hexVertex 1` and `hexVertex 2`):
if `f (hexVertex i) ≤ M` for all `i`, with equality only at `i = 1` or `i = 2`, then
`f h < M` for all `h ∈ hexTile e₁ e₂ α β`. -/
theorem hexTile_linear_lt_of_only_A2A3 {e₁ e₂ : EuclideanSpace ℝ (Fin 2)} {α β : ℝ}
    (hdet : hexDet e₁ e₂ ≠ 0) (hα₁ : -1 / 2 < α) (hα₂ : α < 0) (hβ₁ : 0 < β)
    (hβ₂ : β < 1 / 2) (hαβ : 1 / 2 < β - α) {f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ}
    {M : ℝ} (h_le : ∀ i : Fin 6, f (hexVertex e₁ e₂ α β i) ≤ M)
    (h_eq : ∀ i : Fin 6, f (hexVertex e₁ e₂ α β i) = M → i = 1 ∨ i = 2)
    {h : EuclideanSpace ℝ (Fin 2)} (hh : h ∈ hexTile e₁ e₂ α β) :
    f h < M := by
  refine hexTile_linear_lt_of_only_pair hdet hα₁ hα₂ hβ₁ hβ₂ hαβ 1 2 (by decide) h_le h_eq
    (fun w hw12 hmem ↦ ?_) hh
  rw [mem_hexTile_iff, hexCoordS_add, hexCoordS_smul, hexCoordS_smul,
    hexCoordT_add, hexCoordT_smul, hexCoordT_smul, hexVertex_apply, hexVertex_apply,
    hexCoordS_basis hdet, hexCoordS_basis hdet, hexCoordT_basis hdet, hexCoordT_basis hdet] at hmem
  have hL2 : hexL2 α β (w 1 * -α + w 2 * α) (w 1 * (1 - β) + w 2 * β) = -α := by
    simp only [hexL2_def]; linear_combination (-α) * hw12
  linarith [hmem.2.1.2]

/-- Strict boundary exclusion along edge `A₃ -- A₄` (`hexVertex 2` and `hexVertex 3`):
if `f (hexVertex i) ≤ M` for all `i`, with equality only at `i = 2` or `i = 3`, then
`f h < M` for all `h ∈ hexTile e₁ e₂ α β`. -/
theorem hexTile_linear_lt_of_only_A3A4 {e₁ e₂ : EuclideanSpace ℝ (Fin 2)} {α β : ℝ}
    (hdet : hexDet e₁ e₂ ≠ 0) (hα₁ : -1 / 2 < α) (hα₂ : α < 0) (hβ₁ : 0 < β)
    (hβ₂ : β < 1 / 2) (hαβ : 1 / 2 < β - α) {f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ}
    {M : ℝ} (h_le : ∀ i : Fin 6, f (hexVertex e₁ e₂ α β i) ≤ M)
    (h_eq : ∀ i : Fin 6, f (hexVertex e₁ e₂ α β i) = M → i = 2 ∨ i = 3)
    {h : EuclideanSpace ℝ (Fin 2)} (hh : h ∈ hexTile e₁ e₂ α β) :
    f h < M := by
  refine hexTile_linear_lt_of_only_pair hdet hα₁ hα₂ hβ₁ hβ₂ hαβ 2 3 (by decide) h_le h_eq
    (fun w hw23 hmem ↦ ?_) hh
  rw [mem_hexTile_iff, hexCoordS_add, hexCoordS_smul, hexCoordS_smul,
    hexCoordT_add, hexCoordT_smul, hexCoordT_smul, hexVertex_apply, hexVertex_apply,
    hexCoordS_basis hdet, hexCoordS_basis hdet, hexCoordT_basis hdet, hexCoordT_basis hdet] at hmem
  have hL1 : hexL1 α β (w 2 * α + w 3 * (-α - 1)) (w 2 * β + w 3 * -β) = -β := by
    simp only [hexL1_def]; linear_combination (-β) * hw23
  linarith [hmem.1.1]

/-- Strict boundary exclusion along edge `A₁ -- A₂` (`hexVertex 0` and `hexVertex 1`):
if `f (hexVertex i) ≤ M` for all `i`, with equality only at `i = 0` or `i = 1`, then
`f h < M` for all `h ∈ hexTile e₁ e₂ α β`. -/
theorem hexTile_linear_lt_of_only_A1A2 {e₁ e₂ : EuclideanSpace ℝ (Fin 2)} {α β : ℝ}
    (hdet : hexDet e₁ e₂ ≠ 0) (hα₁ : -1 / 2 < α) (hα₂ : α < 0) (hβ₁ : 0 < β)
    (hβ₂ : β < 1 / 2) (hαβ : 1 / 2 < β - α) {f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ}
    {M : ℝ} (h_le : ∀ i : Fin 6, f (hexVertex e₁ e₂ α β i) ≤ M)
    (h_eq : ∀ i : Fin 6, f (hexVertex e₁ e₂ α β i) = M → i = 0 ∨ i = 1)
    {h : EuclideanSpace ℝ (Fin 2)} (hh : h ∈ hexTile e₁ e₂ α β) :
    f h < M := by
  refine hexTile_linear_lt_of_only_pair hdet hα₁ hα₂ hβ₁ hβ₂ hαβ 0 1 (by decide) h_le h_eq
    (fun w hw01 hmem ↦ ?_) hh
  rw [mem_hexTile_iff, hexCoordS_add, hexCoordS_smul, hexCoordS_smul,
    hexCoordT_add, hexCoordT_smul, hexCoordT_smul, hexVertex_apply, hexVertex_apply,
    hexCoordS_basis hdet, hexCoordS_basis hdet, hexCoordT_basis hdet, hexCoordT_basis hdet] at hmem
  have hL3 : hexL3 α β (w 0 * (α + 1) + w 1 * -α) (w 0 * β + w 1 * (1 - β)) = 1 + α - β := by
    simp only [hexL3_def]; linear_combination (1 + α - β) * hw01
  linarith [hmem.2.2.2]

/-- Strict interior bound from strict vertex bounds: if `f (hexVertex i) < M` for all `i : Fin 6`,
then `f h < M` for all `h ∈ hexTile e₁ e₂ α β`. -/
theorem hexTile_linear_lt_of_lt_all {e₁ e₂ : EuclideanSpace ℝ (Fin 2)} {α β : ℝ}
    (hdet : hexDet e₁ e₂ ≠ 0) (hα₁ : -1 / 2 < α) (hα₂ : α < 0) (hβ₁ : 0 < β)
    (hβ₂ : β < 1 / 2) (hαβ : 1 / 2 < β - α) {f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ}
    {M : ℝ} (h_lt : ∀ i : Fin 6, f (hexVertex e₁ e₂ α β i) < M)
    {h : EuclideanSpace ℝ (Fin 2)} (hh : h ∈ hexTile e₁ e₂ α β) :
    f h < M := by
  obtain ⟨w, hw_nn, hw_sum, rfl⟩ := hexTile_mem_convex_combo hdet hα₁ hα₂ hβ₁ hβ₂ hαβ hh
  rw [map_sum]
  calc ∑ i : Fin 6, f (w i • hexVertex e₁ e₂ α β i)
      = ∑ i : Fin 6, w i * f (hexVertex e₁ e₂ α β i) := by simp [map_smul, smul_eq_mul]
    _ < ∑ i : Fin 6, w i * M := by
        have hne : ∃ i₀ : Fin 6, 0 < w i₀ := by
          by_contra hnone; push Not at hnone
          linarith [Finset.sum_eq_zero fun i (_ : i ∈ Finset.univ) ↦
            le_antisymm (hnone i) (hw_nn i)]
        obtain ⟨i₀, hi₀⟩ := hne
        exact Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (h_lt i).le (hw_nn i))
          ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left (h_lt i₀) hi₀⟩
    _ = M := by rw [← Finset.sum_mul, hw_sum, one_mul]

end BoundaryExclusion

/-! ### Lattice-Sublattice 6-Coloring and Section 2 Packing Properness -/

section LatticeColoringAndPacking

private lemma hexTile_choose_spec {e₁ e₂ : EuclideanSpace ℝ (Fin 2)} {α β : ℝ}
    (hdet : hexDet e₁ e₂ ≠ 0) (hα₁ : -1 / 2 < α) (hα₂ : α < 0) (hβ₁ : 0 < β)
    (hβ₂ : β < 1 / 2) (hαβ : 1 / 2 < β - α) (x : EuclideanSpace ℝ (Fin 2)) :
    x - (((hexTile_partition hdet hα₁ hα₂ hβ₁ hβ₂ hαβ x).exists.choose.1 : ℝ) • e₁) -
        (((hexTile_partition hdet hα₁ hα₂ hβ₁ hβ₂ hαβ x).exists.choose.2 : ℝ) • e₂) ∈
      hexTile e₁ e₂ α β :=
  (hexTile_partition hdet hα₁ hα₂ hβ₁ hβ₂ hαβ x).exists.choose_spec

private lemma hexTile_choose_add_smul {e₁ e₂ : EuclideanSpace ℝ (Fin 2)} {α β : ℝ}
    (hdet : hexDet e₁ e₂ ≠ 0) (hα₁ : -1 / 2 < α) (hα₂ : α < 0) (hβ₁ : 0 < β)
    (hβ₂ : β < 1 / 2) (hαβ : 1 / 2 < β - α) (x : EuclideanSpace ℝ (Fin 2)) (p q : ℤ) :
    (hexTile_partition hdet hα₁ hα₂ hβ₁ hβ₂ hαβ (x + (p : ℝ) • e₁ + (q : ℝ) • e₂)).exists.choose =
      ((hexTile_partition hdet hα₁ hα₂ hβ₁ hβ₂ hαβ x).exists.choose.1 + p,
        (hexTile_partition hdet hα₁ hα₂ hβ₁ hβ₂ hαβ x).exists.choose.2 + q) := by
  refine (hexTile_partition hdet hα₁ hα₂ hβ₁ hβ₂ hαβ
    (x + (p : ℝ) • e₁ + (q : ℝ) • e₂)).unique (hexTile_choose_spec hdet hα₁ hα₂ hβ₁ hβ₂ hαβ _) ?_
  have heq :
      (x + (p : ℝ) • e₁ + (q : ℝ) • e₂) -
          (((hexTile_partition hdet hα₁ hα₂ hβ₁ hβ₂ hαβ x).exists.choose.1 + p : ℤ) : ℝ) • e₁ -
          (((hexTile_partition hdet hα₁ hα₂ hβ₁ hβ₂ hαβ x).exists.choose.2 + q : ℤ) : ℝ) • e₂ =
        x - ((hexTile_partition hdet hα₁ hα₂ hβ₁ hβ₂ hαβ x).exists.choose.1 : ℝ) • e₁ -
          ((hexTile_partition hdet hα₁ hα₂ hβ₁ hβ₂ hαβ x).exists.choose.2 : ℝ) • e₂ := by
    push_cast; rw [add_smul, add_smul]; abel
  rw [heq]
  exact hexTile_choose_spec hdet hα₁ hα₂ hβ₁ hβ₂ hαβ x

/-- Periodic `6`-coloring of `EuclideanSpace ℝ (Fin 2)` assigning to `x` the color
`((m % 3) + 3 * (n % 2)).toNat : Fin 6`, where `(m, n) : ℤ × ℤ` is the unique tile index of `x`
in the partition by `ℤ × ℤ`-translates of `hexTile e₁ e₂ α β`. -/
noncomputable def hexLatticeColorFn (e₁ e₂ : EuclideanSpace ℝ (Fin 2)) (α β : ℝ)
    (hdet : hexDet e₁ e₂ ≠ 0) (hα₁ : -1 / 2 < α) (hα₂ : α < 0) (hβ₁ : 0 < β)
    (hβ₂ : β < 1 / 2) (hαβ : 1 / 2 < β - α) (x : EuclideanSpace ℝ (Fin 2)) : Fin 6 :=
  let mn := (hexTile_partition hdet hα₁ hα₂ hβ₁ hβ₂ hαβ x).exists.choose
  ⟨((mn.1 % 3) + 3 * (mn.2 % 2)).toNat, by
    have hm0 : 0 ≤ mn.1 % 3 := Int.emod_nonneg _ (by norm_num)
    have hm3 : mn.1 % 3 < 3 := Int.emod_lt_of_pos _ (by norm_num)
    have hn0 : 0 ≤ mn.2 % 2 := Int.emod_nonneg _ (by norm_num)
    have hn2 : mn.2 % 2 < 2 := Int.emod_lt_of_pos _ (by norm_num)
    omega⟩

/-- Definitional unfolding of `(hexLatticeColorFn ... : ℕ)`. -/
theorem hexLatticeColorFn_def (e₁ e₂ : EuclideanSpace ℝ (Fin 2)) (α β : ℝ)
    (hdet : hexDet e₁ e₂ ≠ 0) (hα₁ : -1 / 2 < α) (hα₂ : α < 0) (hβ₁ : 0 < β)
    (hβ₂ : β < 1 / 2) (hαβ : 1 / 2 < β - α) (x : EuclideanSpace ℝ (Fin 2)) :
    (hexLatticeColorFn e₁ e₂ α β hdet hα₁ hα₂ hβ₁ hβ₂ hαβ x : ℕ) =
      (((hexTile_partition hdet hα₁ hα₂ hβ₁ hβ₂ hαβ x).exists.choose.1 % 3) +
        3 * ((hexTile_partition hdet hα₁ hα₂ hβ₁ hβ₂ hαβ x).exists.choose.2 % 2)).toNat := by
  rfl

private lemma hex_add_emod_eq_ite {a p m : ℤ} (hm : 0 < m) (hp0 : 0 ≤ p) (hpm : p < m) :
    (a + p) % m = if a % m + p < m then a % m + p else a % m + p - m := by
  have ha0 : 0 ≤ a % m := Int.emod_nonneg _ hm.ne'
  have ham : a % m < m := Int.emod_lt_of_pos _ hm
  rw [Int.add_emod, Int.emod_eq_of_lt hp0 hpm]
  split_ifs with h
  · exact Int.emod_eq_of_lt (by omega) h
  · have hsub : (a % m + p - m) % m = a % m + p - m := Int.emod_eq_of_lt (by omega) (by omega)
    rw [show (a % m + p) % m = (a % m + p - m) % m from by
      rw [Int.sub_emod, Int.emod_self, sub_zero, Int.emod_emod], hsub]

/-- `hexLatticeColorFn` is a regular `6`-coloring of `EuclideanSpace ℝ (Fin 2)` with
color-class shifts `p • e₁ + q • e₂` (`p ∈ {0, 1, 2}`, `q ∈ {0, 1}`). -/
theorem hexLatticeColorFn_isRegular (e₁ e₂ : EuclideanSpace ℝ (Fin 2)) (α β : ℝ)
    (hdet : hexDet e₁ e₂ ≠ 0) (hα₁ : -1 / 2 < α) (hα₂ : α < 0) (hβ₁ : 0 < β)
    (hβ₂ : β < 1 / 2) (hαβ : 1 / 2 < β - α) :
    IsRegularColoring (hexLatticeColorFn e₁ e₂ α β hdet hα₁ hα₂ hβ₁ hβ₂ hαβ) := by
  let cFn := hexLatticeColorFn e₁ e₂ α β hdet hα₁ hα₂ hβ₁ hβ₂ hαβ
  rw [isRegularColoring_iff]
  intro i
  let p : ℤ := ((i : ℕ) % 3 : ℕ)
  let q : ℤ := ((i : ℕ) / 3 : ℕ)
  let w : EuclideanSpace ℝ (Fin 2) := (p : ℝ) • e₁ + (q : ℝ) • e₂
  have hshift : ∀ x : EuclideanSpace ℝ (Fin 2), cFn (x + w) = i ↔ cFn x = 0 := by
    intro x
    have hadd : x + w = x + (p : ℝ) • e₁ + (q : ℝ) • e₂ := by dsimp [w]; rw [add_assoc]
    have hidx := hexTile_choose_add_smul hdet hα₁ hα₂ hβ₁ hβ₂ hαβ x p q
    simp only [Fin.ext_iff, cFn, hexLatticeColorFn_def, hadd, hidx, Fin.val_zero]
    set mx : ℤ := (hexTile_partition hdet hα₁ hα₂ hβ₁ hβ₂ hαβ x).exists.choose.1
    set nx : ℤ := (hexTile_partition hdet hα₁ hα₂ hβ₁ hβ₂ hαβ x).exists.choose.2
    have hp0 : 0 ≤ p ∧ p < 3 := by dsimp [p]; omega
    have hq0 : 0 ≤ q ∧ q < 2 := by dsimp [q]; have := i.isLt; omega
    have hmx0 : 0 ≤ mx % 3 ∧ mx % 3 < 3 :=
      ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
    have hnx0 : 0 ≤ nx % 2 ∧ nx % 2 < 2 :=
      ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
    have hmxp := hex_add_emod_eq_ite (a := mx) (by norm_num) hp0.1 hp0.2
    have hnxq := hex_add_emod_eq_ite (a := nx) (by norm_num) hq0.1 hq0.2
    have hi_decomp : (i : ℤ) = p + 3 * q := by dsimp [p, q]; omega
    omega
  refine ⟨w, ?_⟩
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · intro hy
    refine ⟨y - w, ?_, sub_add_cancel y w⟩
    change cFn (y - w) = 0
    rw [← hshift (y - w), sub_add_cancel]
    exact hy
  · rintro ⟨x, hx, rfl⟩
    exact (hshift x).mpr hx

/-- Determinant norm lower bound for planar lattice combinations: for all
`v₁ v₂ : EuclideanSpace ℝ (Fin 2)` and `a b : ℝ`,
`‖v₁‖ ^ 2 * ‖a • v₁ + b • v₂‖ ^ 2 ≥ (hexDet v₁ v₂) ^ 2 * b ^ 2` and
`‖v₂‖ ^ 2 * ‖a • v₁ + b • v₂‖ ^ 2 ≥ (hexDet v₁ v₂) ^ 2 * a ^ 2`. -/
theorem norm_sq_lattice_ge_of_det (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) (a b : ℝ) :
    ‖v₁‖ ^ 2 * ‖a • v₁ + b • v₂‖ ^ 2 ≥ (hexDet v₁ v₂) ^ 2 * b ^ 2 ∧
      ‖v₂‖ ^ 2 * ‖a • v₁ + b • v₂‖ ^ 2 ≥ (hexDet v₁ v₂) ^ 2 * a ^ 2 := by
  set w := a • v₁ + b • v₂
  have hv₁ : ‖v₁‖ ^ 2 = v₁ 0 ^ 2 + v₁ 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hv₂ : ‖v₂‖ ^ 2 = v₂ 0 ^ 2 + v₂ 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hw : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hw0 : w 0 = a * v₁ 0 + b * v₂ 0 := by simp [w]
  have hw1 : w 1 = a * v₁ 1 + b * v₂ 1 := by simp [w]
  have hid1 : (v₁ 0 ^ 2 + v₁ 1 ^ 2) * (w 0 ^ 2 + w 1 ^ 2) =
      (v₁ 0 * w 0 + v₁ 1 * w 1) ^ 2 + (hexDet v₁ v₂ * b) ^ 2 := by
    rw [hw0, hw1, hexDet_def]; ring
  have hid2 : (v₂ 0 ^ 2 + v₂ 1 ^ 2) * (w 0 ^ 2 + w 1 ^ 2) =
      (v₂ 0 * w 0 + v₂ 1 * w 1) ^ 2 + (hexDet v₁ v₂ * a) ^ 2 := by
    rw [hw0, hw1, hexDet_def]; ring
  rw [hv₁, hv₂, hw]
  exact ⟨by nlinarith [sq_nonneg (v₁ 0 * w 0 + v₁ 1 * w 1)],
    by nlinarith [sq_nonneg (v₂ 0 * w 0 + v₂ 1 * w 1)]⟩

/-- If `H` and `K` lie in `closedBall 0 1` and `4 < ‖v‖`, then `H + K` is disjoint from its
translate `(fun x ↦ x + v) '' (H + K)`. -/
theorem disjoint_sum_of_norm_gt_four {E : Type*} [SeminormedAddCommGroup E]
    {H K : Set E} (hH : H ⊆ closedBall (0 : E) 1) (hK : K ⊆ closedBall (0 : E) 1)
    {v : E} (hv : 4 < ‖v‖) :
    Disjoint (H + K) ((fun x ↦ x + v) '' (H + K)) := by
  rw [Set.disjoint_left]
  rintro z ⟨h₁, hh₁, c₁, hc₁, hsum₁⟩ ⟨y, ⟨h₂, hh₂, c₂, hc₂, hsum₂⟩, hyz⟩
  change h₁ + c₁ = z at hsum₁; change h₂ + c₂ = y at hsum₂; change y + v = z at hyz
  have hv_eq : v = h₁ + c₁ - (h₂ + c₂) := by rw [hsum₁, ← hyz, ← hsum₂]; abel
  have hh₁_norm : ‖h₁‖ ≤ 1 := by simpa [mem_closedBall_zero_iff] using hH hh₁
  have hh₂_norm : ‖h₂‖ ≤ 1 := by simpa [mem_closedBall_zero_iff] using hH hh₂
  have hc₁_norm : ‖c₁‖ ≤ 1 := by simpa [mem_closedBall_zero_iff] using hK hc₁
  have hc₂_norm : ‖c₂‖ ≤ 1 := by simpa [mem_closedBall_zero_iff] using hK hc₂
  have hv_le : ‖v‖ ≤ 4 := by
    rw [hv_eq]
    calc ‖h₁ + c₁ - (h₂ + c₂)‖
        ≤ ‖h₁ + c₁‖ + ‖h₂ + c₂‖ := norm_sub_le _ _
      _ ≤ (‖h₁‖ + ‖c₁‖) + (‖h₂‖ + ‖c₂‖) := add_le_add (norm_add_le _ _) (norm_add_le _ _)
      _ ≤ 4 := by linarith
  linarith

private lemma disjoint_sum_of_linear_sep_aux {H K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK_sym : ∀ c ∈ K, -c ∈ K) {u v : EuclideanSpace ℝ (Fin 2)} {M N M' : ℝ}
    (hH : ∀ h ∈ H, ⟪u, h⟫ ≤ M) (hK : ∀ c ∈ K, ⟪u, c⟫ ≤ N) (hHv : ∀ h ∈ H, M' ≤ ⟪u, v + h⟫)
    (hstrict : ∀ h₁ ∈ H, ∀ h₂ ∈ H, ⟪u, h₁⟫ < M ∨ M' < ⟪u, v + h₂⟫) (hsep : M + 2 * N ≤ M') :
    Disjoint (H + K) ((fun x ↦ x + v) '' (H + K)) := by
  rw [Set.disjoint_left]
  rintro z ⟨h₁, hh₁, c₁, hc₁, hsum₁⟩ ⟨y, ⟨h₂, hh₂, c₂, hc₂, hsum₂⟩, hyz⟩
  change h₁ + c₁ = z at hsum₁; change h₂ + c₂ = y at hsum₂; change y + v = z at hyz
  have hc₂_neg : -N ≤ ⟪u, c₂⟫ := by
    have hneg := hK (-c₂) (hK_sym c₂ hc₂); rw [inner_neg_right] at hneg; linarith
  have hz1 : ⟪u, z⟫ = ⟪u, h₁⟫ + ⟪u, c₁⟫ := by rw [← hsum₁, inner_add_right]
  have hz2 : ⟪u, z⟫ = ⟪u, v + h₂⟫ + ⟪u, c₂⟫ := by
    rw [show z = v + h₂ + c₂ by rw [← hyz, ← hsum₂]; abel, inner_add_right]
  rcases hstrict h₁ hh₁ h₂ hh₂ with hlt | hgt <;> linarith [hH h₁ hh₁, hK c₁ hc₁, hHv h₂ hh₂]

/-- Hyperplane separation criterion (strict on `H`, non-strict on `v + H`) for disjointness of
`H + K` and `(fun x ↦ x + v) '' (H + K)` when `K` is centrally symmetric. -/
theorem disjoint_sum_of_lt_le_linear_sep {H K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK_sym : ∀ c ∈ K, -c ∈ K) {u v : EuclideanSpace ℝ (Fin 2)} {M N M' : ℝ}
    (hH : ∀ h ∈ H, ⟪u, h⟫ < M) (hK : ∀ c ∈ K, ⟪u, c⟫ ≤ N)
    (hHv : ∀ h ∈ H, M' ≤ ⟪u, v + h⟫) (hsep : M + 2 * N ≤ M') :
    Disjoint (H + K) ((fun x ↦ x + v) '' (H + K)) :=
  disjoint_sum_of_linear_sep_aux hK_sym (fun h hh ↦ (hH h hh).le) hK hHv
    (fun h₁ hh₁ _ _ ↦ Or.inl (hH h₁ hh₁)) hsep

/-- Hyperplane separation criterion (non-strict on `H`, strict on `v + H`) for disjointness of
`H + K` and `(fun x ↦ x + v) '' (H + K)` when `K` is centrally symmetric. -/
theorem disjoint_sum_of_le_lt_linear_sep {H K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK_sym : ∀ c ∈ K, -c ∈ K) {u v : EuclideanSpace ℝ (Fin 2)} {M N M' : ℝ}
    (hH : ∀ h ∈ H, ⟪u, h⟫ ≤ M) (hK : ∀ c ∈ K, ⟪u, c⟫ ≤ N)
    (hHv : ∀ h ∈ H, M' < ⟪u, v + h⟫) (hsep : M + 2 * N ≤ M') :
    Disjoint (H + K) ((fun x ↦ x + v) '' (H + K)) :=
  disjoint_sum_of_linear_sep_aux hK_sym hH hK (fun h hh ↦ (hHv h hh).le)
    (fun _ _ h₂ hh₂ ↦ Or.inr (hHv h₂ hh₂)) hsep

/-- Strict hyperplane separation criterion for disjointness of `H + K` and
`(fun x ↦ x + v) '' (H + K)` when `K` is centrally symmetric. -/
theorem disjoint_sum_of_strict_linear_sep {H K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK_sym : ∀ c ∈ K, -c ∈ K) {u v : EuclideanSpace ℝ (Fin 2)} {M N M' : ℝ}
    (hH : ∀ h ∈ H, ⟪u, h⟫ < M) (hK : ∀ c ∈ K, ⟪u, c⟫ ≤ N)
    (hHv : ∀ h ∈ H, M' < ⟪u, v + h⟫) (hsep : M + 2 * N ≤ M') :
    Disjoint (H + K) ((fun x ↦ x + v) '' (H + K)) :=
  disjoint_sum_of_lt_le_linear_sep hK_sym hH hK (fun h hh ↦ (hHv h hh).le) hsep

private lemma regUnitNormal_opp {k : ℕ} (hk : 1 ≤ k) (j : Fin (2 * k)) :
    regUnitNormal k ⟨((j : ℕ) + k) % (2 * k), Nat.mod_lt _ (by omega)⟩ =
      -regUnitNormal k j := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  ext i
  by_cases hj : (j : ℕ) < k
  · have hmod : ((j : ℕ) + k) % (2 * k) = (j : ℕ) + k := Nat.mod_eq_of_lt (by omega)
    have heq : (2 * ((((j : ℕ) + k) % (2 * k) : ℕ) : ℝ) + 1) * Real.pi / (2 * k) =
        (2 * (j : ℝ) + 1) * Real.pi / (2 * k) + Real.pi := by
      rw [hmod]; push_cast; field_simp [hk_pos.ne']; ring
    rcases (show i = 0 ∨ i = 1 from by omega) with rfl | rfl <;>
      simp [regUnitNormal_apply, heq]
  · have hlt : (j : ℕ) < 2 * k := j.isLt
    have hmod : ((j : ℕ) + k) % (2 * k) = (j : ℕ) + k - 2 * k := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have heq : (2 * ((((j : ℕ) + k) % (2 * k) : ℕ) : ℝ) + 1) * Real.pi / (2 * k) =
        (2 * (j : ℝ) + 1) * Real.pi / (2 * k) - Real.pi := by
      rw [hmod, Nat.cast_sub (by omega)]; push_cast; field_simp [hk_pos.ne']; ring
    rcases (show i = 0 ∨ i = 1 from by omega) with rfl | rfl <;>
      simp [regUnitNormal_apply, heq]

private lemma hexLatticeColorFn_eq_iff {e₁ e₂ : EuclideanSpace ℝ (Fin 2)} {α β : ℝ}
    (hdet : hexDet e₁ e₂ ≠ 0) (hα₁ : -1 / 2 < α) (hα₂ : α < 0) (hβ₁ : 0 < β)
    (hβ₂ : β < 1 / 2) (hαβ : 1 / 2 < β - α) {x y : EuclideanSpace ℝ (Fin 2)}
    (hcol : hexLatticeColorFn e₁ e₂ α β hdet hα₁ hα₂ hβ₁ hβ₂ hαβ x =
      hexLatticeColorFn e₁ e₂ α β hdet hα₁ hα₂ hβ₁ hβ₂ hαβ y) :
    ∃ a b : ℤ,
      (hexTile_partition hdet hα₁ hα₂ hβ₁ hβ₂ hαβ x).exists.choose.1 -
          (hexTile_partition hdet hα₁ hα₂ hβ₁ hβ₂ hαβ y).exists.choose.1 = 3 * a ∧
        (hexTile_partition hdet hα₁ hα₂ hβ₁ hβ₂ hαβ x).exists.choose.2 -
            (hexTile_partition hdet hα₁ hα₂ hβ₁ hβ₂ hαβ y).exists.choose.2 = 2 * b := by
  have hval := congrArg Fin.val hcol
  simp only [hexLatticeColorFn_def] at hval
  set m₁ := (hexTile_partition hdet hα₁ hα₂ hβ₁ hβ₂ hαβ x).exists.choose.1
  set n₁ := (hexTile_partition hdet hα₁ hα₂ hβ₁ hβ₂ hαβ x).exists.choose.2
  set m₂ := (hexTile_partition hdet hα₁ hα₂ hβ₁ hβ₂ hαβ y).exists.choose.1
  set n₂ := (hexTile_partition hdet hα₁ hα₂ hβ₁ hβ₂ hαβ y).exists.choose.2
  have hm₁0 : 0 ≤ m₁ % 3 := Int.emod_nonneg _ (by norm_num)
  have hm₁3 : m₁ % 3 < 3 := Int.emod_lt_of_pos _ (by norm_num)
  have hm₂0 : 0 ≤ m₂ % 3 := Int.emod_nonneg _ (by norm_num)
  have hm₂3 : m₂ % 3 < 3 := Int.emod_lt_of_pos _ (by norm_num)
  have hn₁0 : 0 ≤ n₁ % 2 := Int.emod_nonneg _ (by norm_num)
  have hn₁2 : n₁ % 2 < 2 := Int.emod_lt_of_pos _ (by norm_num)
  have hn₂0 : 0 ≤ n₂ % 2 := Int.emod_nonneg _ (by norm_num)
  have hn₂2 : n₂ % 2 < 2 := Int.emod_lt_of_pos _ (by norm_num)
  have hm_mod : m₁ % 3 = m₂ % 3 := by omega
  have hn_mod : n₁ % 2 = n₂ % 2 := by omega
  have hm_dvd : (3 : ℤ) ∣ m₁ - m₂ :=
    Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hm_mod, sub_self, Int.zero_emod])
  have hn_dvd : (2 : ℤ) ∣ n₁ - n₂ :=
    Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hn_mod, sub_self, Int.zero_emod])
  obtain ⟨a, ha⟩ := hm_dvd
  obtain ⟨b, hb⟩ := hn_dvd
  exact ⟨a, b, ha, hb⟩

private lemma hexTile_subset_half_hull {k : ℕ} (hk : 2 ≤ k)
    {e₁ e₂ : EuclideanSpace ℝ (Fin 2)} {α β : ℝ}
    (hdet : hexDet e₁ e₂ ≠ 0) (hα₁ : -1 / 2 < α) (hα₂ : α < 0) (hβ₁ : 0 < β)
    (hβ₂ : β < 1 / 2) (hαβ : 1 / 2 < β - α)
    (hVert : ∀ i : Fin 6, hexVertex e₁ e₂ α β i ∈ (1 / 2 : ℝ) • (regular (2 * k) 0 2 0).hull ℝ) :
    hexTile e₁ e₂ α β ⊆ (1 / 2 : ℝ) • (regular (2 * k) 0 2 0).hull ℝ := by
  have hC := isCenteredSymmetricConvexBody_hull_regular hk two_pos 0
  refine (hexTile_subset_convexHull hdet hα₁ hα₂ hβ₁ hβ₂ hαβ).trans
    (convexHull_min ?_ (body_half_smul hC).convex)
  rintro _ ⟨i, rfl⟩
  exact hVert i

/-- **Section 2 packing properness criterion**: given a regular `2 * k`-gon unit ball
`C = (Polygon.regular (2 * k) 0 2 0).hull ℝ` (`2 ≤ k`) and a half-open hexagon tile
`H = hexTile e₁ e₂ α β` satisfying the partition hypotheses, if:
1. every vertex of `H` lies in `(1 / 2 : ℝ) • C`,
2. for every edge normal `j`, `H` stays strictly inside at least one of the two opposite
   half-planes `{h | ⟪regUnitNormal k j, h⟫ < cos (π / (2 * k))}` or its opposite, and
3. `H + (1 / 2 : ℝ) • C` is disjoint from every nonzero sublattice translate
   `(3 * a) • e₁ + (2 * b) • e₂`,
then `MinkowskiNormedSpace C _` admits a regular proper `6`-coloring. -/
theorem exists_regularColoring_six_of_hexPacking {k : ℕ} (hk : 2 ≤ k)
    (e₁ e₂ : EuclideanSpace ℝ (Fin 2)) (α β : ℝ)
    (hdet : hexDet e₁ e₂ ≠ 0) (hα₁ : -1 / 2 < α) (hα₂ : α < 0) (hβ₁ : 0 < β)
    (hβ₂ : β < 1 / 2) (hαβ : 1 / 2 < β - α)
    (hVert : ∀ i : Fin 6, hexVertex e₁ e₂ α β i ∈ (1 / 2 : ℝ) • (regular (2 * k) 0 2 0).hull ℝ)
    (hOpp : ∀ j : Fin (2 * k),
      (∀ h ∈ hexTile e₁ e₂ α β, ⟪regUnitNormal k j, h⟫ < Real.cos (Real.pi / (2 * k))) ∨
        (∀ h ∈ hexTile e₁ e₂ α β,
          ⟪regUnitNormal k ⟨((j : ℕ) + k) % (2 * k), Nat.mod_lt _ (by omega)⟩, h⟫ <
            Real.cos (Real.pi / (2 * k))))
    (hPack : ∀ a b : ℤ, ¬ (a = 0 ∧ b = 0) →
      Disjoint (hexTile e₁ e₂ α β + (1 / 2 : ℝ) • (regular (2 * k) 0 2 0).hull ℝ)
        ((fun x ↦ x + ((3 * a : ℝ) • e₁ + (2 * b : ℝ) • e₂)) ''
          (hexTile e₁ e₂ α β + (1 / 2 : ℝ) • (regular (2 * k) 0 2 0).hull ℝ))) :
    ∃ c : (unitDistGraph
        (MinkowskiNormedSpace ((regular (2 * k) 0 2 0).hull ℝ)
          (isCenteredSymmetricConvexBody_hull_regular hk two_pos 0))).Coloring
        (Fin 6),
      IsRegularColoring
        (c : MinkowskiNormedSpace ((regular (2 * k) 0 2 0).hull ℝ)
            (isCenteredSymmetricConvexBody_hull_regular hk two_pos 0) → Fin 6) := by
  let C := (regular (2 * k) 0 2 0).hull ℝ
  let hC := isCenteredSymmetricConvexBody_hull_regular hk two_pos 0
  let cE := hexLatticeColorFn e₁ e₂ α β hdet hα₁ hα₂ hβ₁ hβ₂ hαβ
  let cFn : MinkowskiNormedSpace C hC → Fin 6 := fun x ↦ cE x.ofMinkowski
  have hH_half := hexTile_subset_half_hull hk hdet hα₁ hα₂ hβ₁ hβ₂ hαβ hVert
  have hH_normal : ∀ j : Fin (2 * k), ∀ h ∈ hexTile e₁ e₂ α β,
      ⟪regUnitNormal k j, h⟫ ≤ Real.cos (Real.pi / (2 * k)) := fun j h hh ↦ by
    have h2 : (2 : ℝ) • h ∈ C := by
      have hm := hH_half hh
      rw [Set.mem_smul_set_iff_inv_smul_mem₀ (by norm_num : (1 / 2 : ℝ) ≠ 0)] at hm
      simpa [one_div, inv_inv] using hm
    have hle := (mem_hull_regular_iff hk two_pos ((2 : ℝ) • h)).mp h2 j
    rw [real_inner_smul_right] at hle; linarith
  have hc_valid : ∀ {x y : MinkowskiNormedSpace C hC},
      (unitDistGraph _).Adj x y → cFn x ≠ cFn y := by
    intro x y hadj hcol
    rw [unitDistGraph_adj, dist_eq_norm, MinkowskiNormedSpace.norm_eq_gauge,
      MinkowskiNormedSpace.ofMinkowski_sub] at hadj
    set z := x.ofMinkowski - y.ofMinkowski
    have hz_gauge : gauge C z = 1 := hadj
    have hz_mem : z ∈ C := hC.mem_iff_gauge_le_one.mpr hz_gauge.le
    have hz_not_int : z ∉ interior C := by rw [hC.mem_interior_iff_gauge_lt_one]; linarith
    obtain ⟨a, b, ha, hb⟩ := hexLatticeColorFn_eq_iff hdet hα₁ hα₂ hβ₁ hβ₂ hαβ hcol
    set m₁ := (hexTile_partition hdet hα₁ hα₂ hβ₁ hβ₂ hαβ x.ofMinkowski).exists.choose.1
    set n₁ := (hexTile_partition hdet hα₁ hα₂ hβ₁ hβ₂ hαβ x.ofMinkowski).exists.choose.2
    set m₂ := (hexTile_partition hdet hα₁ hα₂ hβ₁ hβ₂ hαβ y.ofMinkowski).exists.choose.1
    set n₂ := (hexTile_partition hdet hα₁ hα₂ hβ₁ hβ₂ hαβ y.ofMinkowski).exists.choose.2
    set h₁ := x.ofMinkowski - (m₁ : ℝ) • e₁ - (n₁ : ℝ) • e₂
    set h₂ := y.ofMinkowski - (m₂ : ℝ) • e₁ - (n₂ : ℝ) • e₂
    have hh₁ : h₁ ∈ hexTile e₁ e₂ α β := hexTile_choose_spec hdet hα₁ hα₂ hβ₁ hβ₂ hαβ _
    have hh₂ : h₂ ∈ hexTile e₁ e₂ α β := hexTile_choose_spec hdet hα₁ hα₂ hβ₁ hβ₂ hαβ _
    by_cases hab : a = 0 ∧ b = 0
    · rcases hab with ⟨rfl, rfl⟩
      have hm_eq : m₁ = m₂ := by omega
      have hn_eq : n₁ = n₂ := by omega
      have hz_eq : z = h₁ - h₂ := by dsimp [z, h₁, h₂]; rw [hm_eq, hn_eq]; abel
      rw [mem_interior_hull_regular_iff hk two_pos] at hz_not_int
      push Not at hz_not_int
      obtain ⟨j, hj⟩ := hz_not_int
      let j' : Fin (2 * k) := ⟨((j : ℕ) + k) % (2 * k), Nat.mod_lt _ (by omega)⟩
      have hj'_opp := regUnitNormal_opp (by omega) j
      have h_le1 := hH_normal j h₁ hh₁
      have h_le2 : -⟪regUnitNormal k j, h₂⟫ ≤ Real.cos (Real.pi / (2 * k)) := by
        rw [← inner_neg_left, ← hj'_opp]; exact hH_normal j' h₂ hh₂
      have hj_sum : ⟪regUnitNormal k j, z⟫ =
          ⟪regUnitNormal k j, h₁⟫ + -⟪regUnitNormal k j, h₂⟫ := by
        rw [hz_eq, inner_sub_right]; ring
      rcases hOpp j with hj_lt | hj'_lt
      · have h1 := hj_lt h₁ hh₁; linarith
      · have h_lt2 : -⟪regUnitNormal k j, h₂⟫ < Real.cos (Real.pi / (2 * k)) := by
          rw [← inner_neg_left, ← hj'_opp]; exact hj'_lt h₂ hh₂
        linarith
    · have hdisj := hPack a b hab
      rw [Set.disjoint_left] at hdisj
      set p := h₂ + (1 / 2 : ℝ) • z
      have hp1 : p ∈ hexTile e₁ e₂ α β + (1 / 2 : ℝ) • C :=
        ⟨h₂, hh₂, (1 / 2 : ℝ) • z, ⟨z, hz_mem, rfl⟩, rfl⟩
      have hp2 : p ∈ (fun w ↦ w + ((3 * a : ℝ) • e₁ + (2 * b : ℝ) • e₂)) ''
          (hexTile e₁ e₂ α β + (1 / 2 : ℝ) • C) := by
        refine ⟨h₁ + (1 / 2 : ℝ) • (-z),
          ⟨h₁, hh₁, (1 / 2 : ℝ) • (-z), ⟨-z, hC.neg_mem hz_mem, rfl⟩, rfl⟩, ?_⟩
        have hm_cast : (m₁ : ℝ) - (m₂ : ℝ) = (3 * a : ℝ) := by exact_mod_cast ha
        have hn_cast : (n₁ : ℝ) - (n₂ : ℝ) = (2 * b : ℝ) := by exact_mod_cast hb
        have hz_rel : h₁ - h₂ + ((3 * a : ℝ) • e₁ + (2 * b : ℝ) • e₂) = z := by
          dsimp [z, h₁, h₂]; rw [← hm_cast, ← hn_cast]; module
        dsimp [p]
        rw [smul_neg, ← hz_rel]
        module
      exact hdisj hp1 hp2
  refine ⟨Coloring.mk cFn hc_valid, ?_⟩
  rw [isRegularColoring_iff]
  intro i
  obtain ⟨v, hv⟩ :=
    (isRegularColoring_iff _).mp (hexLatticeColorFn_isRegular e₁ e₂ α β hdet hα₁ hα₂ hβ₁ hβ₂ hαβ) i
  refine ⟨MinkowskiNormedSpace.toMinkowski C hC v, ?_⟩
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · intro hy
    have hy' : y.ofMinkowski ∈ {w | cE w = i} := hy
    rw [hv] at hy'
    obtain ⟨w, hw, hwy⟩ := hy'
    exact ⟨MinkowskiNormedSpace.toMinkowski C hC w, hw, MinkowskiNormedSpace.ext hwy⟩
  · rintro ⟨x, hx, rfl⟩
    have hx' : (x.ofMinkowski + v) ∈ (fun w ↦ w + v) '' {w | cE w = ⟨0, i.pos⟩} :=
      ⟨x.ofMinkowski, hx, rfl⟩
    rw [← hv] at hx'; exact hx'

private lemma hull_regular_two_subset_closedBall (k : ℕ) :
    (regular (2 * k) 0 2 0).hull ℝ ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
  rw [hull_def]
  refine convexHull_min ?_ (convex_closedBall 0 2)
  rintro _ ⟨j, rfl⟩
  rw [mem_closedBall_iff_norm, sub_zero, ← dist_zero_right]
  exact (dist_regular_center (2 * k) 0 zero_le_two 0 j).le

private lemma disjoint_translate_neg_iff {E : Type*} [AddCommGroup E] (S : Set E) (v : E) :
    Disjoint S ((fun x ↦ x + (-v)) '' S) ↔ Disjoint S ((fun x ↦ x + v) '' S) := by
  have hsym : ∀ u : E, Disjoint S ((fun x ↦ x + u) '' S) →
      Disjoint S ((fun x ↦ x + (-u)) '' S) := fun u hdisj ↦ by
    rw [Set.disjoint_left] at hdisj ⊢
    rintro z hz ⟨w, hw, rfl⟩
    exact hdisj hw ⟨w + (-u), hz, neg_add_cancel_right w u⟩
  exact ⟨fun h ↦ by simpa using hsym (-v) h, hsym v⟩

private lemma norm_gt_four_of_det_bound {v w : EuclideanSpace ℝ (Fin 2)} {det a : ℝ}
    (hLat : 16 * ‖v‖ ^ 2 < 4 * det ^ 2) (ha_sq : 4 ≤ a ^ 2)
    (hw : ‖v‖ ^ 2 * ‖w‖ ^ 2 ≥ det ^ 2 * a ^ 2) :
    4 < ‖w‖ := by
  have hmul : 4 * det ^ 2 ≤ det ^ 2 * a ^ 2 := by
    rw [mul_comm 4]; exact mul_le_mul_of_nonneg_left ha_sq (sq_nonneg _)
  have hlt : 16 * ‖v‖ ^ 2 < ‖v‖ ^ 2 * ‖w‖ ^ 2 := by linarith
  have hnorm_sq : 16 < ‖w‖ ^ 2 := by nlinarith
  nlinarith [norm_nonneg w]

/-- Reduced Section 2 packing properness criterion: when the sublattice basis satisfies
`16 * ‖3 • e₁‖ ^ 2 < 4 * (hexDet (3 • e₁) (2 • e₂)) ^ 2` and
`16 * ‖2 • e₂‖ ^ 2 < 4 * (hexDet (3 • e₁) (2 • e₂)) ^ 2`, all nonzero sublattice translates
with `|a| ≥ 2` or `|b| ≥ 2` have Euclidean norm strictly greater than `4`, so by symmetry it
suffices to check disjointness of `hexTile e₁ e₂ α β + (1 / 2 : ℝ) • C` from its four translates
by `2 • e₂`, `3 • e₁`, `3 • e₁ + 2 • e₂`, and `3 • e₁ - 2 • e₂`. -/
theorem exists_regularColoring_six_of_small_lattice {k : ℕ} (hk : 2 ≤ k)
    (e₁ e₂ : EuclideanSpace ℝ (Fin 2)) (α β : ℝ)
    (hdet : hexDet e₁ e₂ ≠ 0) (hα₁ : -1 / 2 < α) (hα₂ : α < 0) (hβ₁ : 0 < β)
    (hβ₂ : β < 1 / 2) (hαβ : 1 / 2 < β - α)
    (hVert : ∀ i : Fin 6, hexVertex e₁ e₂ α β i ∈ (1 / 2 : ℝ) • (regular (2 * k) 0 2 0).hull ℝ)
    (hOpp : ∀ j : Fin (2 * k),
      (∀ h ∈ hexTile e₁ e₂ α β, ⟪regUnitNormal k j, h⟫ < Real.cos (Real.pi / (2 * k))) ∨
        (∀ h ∈ hexTile e₁ e₂ α β,
          ⟪regUnitNormal k ⟨((j : ℕ) + k) % (2 * k), Nat.mod_lt _ (by omega)⟩, h⟫ <
            Real.cos (Real.pi / (2 * k))))
    (hLat₁ : 16 * ‖(3 : ℝ) • e₁‖ ^ 2 < 4 * (hexDet ((3 : ℝ) • e₁) ((2 : ℝ) • e₂)) ^ 2)
    (hLat₂ : 16 * ‖(2 : ℝ) • e₂‖ ^ 2 < 4 * (hexDet ((3 : ℝ) • e₁) ((2 : ℝ) • e₂)) ^ 2)
    (h01 : Disjoint (hexTile e₁ e₂ α β + (1 / 2 : ℝ) • (regular (2 * k) 0 2 0).hull ℝ)
      ((fun x ↦ x + (2 : ℝ) • e₂) ''
        (hexTile e₁ e₂ α β + (1 / 2 : ℝ) • (regular (2 * k) 0 2 0).hull ℝ)))
    (h10 : Disjoint (hexTile e₁ e₂ α β + (1 / 2 : ℝ) • (regular (2 * k) 0 2 0).hull ℝ)
      ((fun x ↦ x + (3 : ℝ) • e₁) ''
        (hexTile e₁ e₂ α β + (1 / 2 : ℝ) • (regular (2 * k) 0 2 0).hull ℝ)))
    (h11 : Disjoint (hexTile e₁ e₂ α β + (1 / 2 : ℝ) • (regular (2 * k) 0 2 0).hull ℝ)
      ((fun x ↦ x + ((3 : ℝ) • e₁ + (2 : ℝ) • e₂)) ''
        (hexTile e₁ e₂ α β + (1 / 2 : ℝ) • (regular (2 * k) 0 2 0).hull ℝ)))
    (h1m1 : Disjoint (hexTile e₁ e₂ α β + (1 / 2 : ℝ) • (regular (2 * k) 0 2 0).hull ℝ)
      ((fun x ↦ x + ((3 : ℝ) • e₁ - (2 : ℝ) • e₂)) ''
        (hexTile e₁ e₂ α β + (1 / 2 : ℝ) • (regular (2 * k) 0 2 0).hull ℝ))) :
    ∃ c : (unitDistGraph
        (MinkowskiNormedSpace ((regular (2 * k) 0 2 0).hull ℝ)
          (isCenteredSymmetricConvexBody_hull_regular hk two_pos 0))).Coloring
        (Fin 6),
      IsRegularColoring
        (c : MinkowskiNormedSpace ((regular (2 * k) 0 2 0).hull ℝ)
            (isCenteredSymmetricConvexBody_hull_regular hk two_pos 0) → Fin 6) := by
  let C := (regular (2 * k) 0 2 0).hull ℝ
  have hK_ball : (1 / 2 : ℝ) • C ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rintro _ ⟨c, hc, rfl⟩
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
    have hc_norm : ‖c‖ ≤ 2 := by
      simpa [mem_closedBall_zero_iff] using hull_regular_two_subset_closedBall k hc
    linarith
  have hH_ball : hexTile e₁ e₂ α β ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    (hexTile_subset_half_hull hk hdet hα₁ hα₂ hβ₁ hβ₂ hαβ hVert).trans hK_ball
  refine exists_regularColoring_six_of_hexPacking hk e₁ e₂ α β hdet hα₁ hα₂ hβ₁ hβ₂ hαβ
    hVert hOpp ?_
  intro a b hab
  let v₁ := (3 : ℝ) • e₁; let v₂ := (2 : ℝ) • e₂
  have hv_eq : (3 * a : ℝ) • e₁ + (2 * b : ℝ) • e₂ = (a : ℝ) • v₁ + (b : ℝ) • v₂ := by
    dsimp [v₁, v₂]; rw [smul_smul, smul_smul, mul_comm (a : ℝ) 3, mul_comm (b : ℝ) 2]
  by_cases ha_le : -1 ≤ a ∧ a ≤ 1
  · by_cases hb_le : -1 ≤ b ∧ b ≤ 1
    · have ha_cases : a = -1 ∨ a = 0 ∨ a = 1 := by omega
      have hb_cases : b = -1 ∨ b = 0 ∨ b = 1 := by omega
      rcases ha_cases with rfl | rfl | rfl <;> rcases hb_cases with rfl | rfl | rfl
      · rw [show (3 * (-1 : ℤ) : ℝ) • e₁ + (2 * (-1 : ℤ) : ℝ) • e₂ =
            -((3 : ℝ) • e₁ + (2 : ℝ) • e₂) by push_cast; module]
        exact (disjoint_translate_neg_iff _ _).mpr h11
      · rw [show (3 * (-1 : ℤ) : ℝ) • e₁ + (2 * (0 : ℤ) : ℝ) • e₂ = -((3 : ℝ) • e₁) by
          push_cast; module]
        exact (disjoint_translate_neg_iff _ _).mpr h10
      · rw [show (3 * (-1 : ℤ) : ℝ) • e₁ + (2 * (1 : ℤ) : ℝ) • e₂ =
            -((3 : ℝ) • e₁ - (2 : ℝ) • e₂) by push_cast; module]
        exact (disjoint_translate_neg_iff _ _).mpr h1m1
      · rw [show (3 * (0 : ℤ) : ℝ) • e₁ + (2 * (-1 : ℤ) : ℝ) • e₂ = -((2 : ℝ) • e₂) by
          push_cast; module]
        exact (disjoint_translate_neg_iff _ _).mpr h01
      · exact (hab ⟨rfl, rfl⟩).elim
      · rw [show (3 * (0 : ℤ) : ℝ) • e₁ + (2 * (1 : ℤ) : ℝ) • e₂ = (2 : ℝ) • e₂ by
          push_cast; module]; exact h01
      · rw [show (3 * (1 : ℤ) : ℝ) • e₁ + (2 * (-1 : ℤ) : ℝ) • e₂ =
            (3 : ℝ) • e₁ - (2 : ℝ) • e₂ by push_cast; module]; exact h1m1
      · rw [show (3 * (1 : ℤ) : ℝ) • e₁ + (2 * (0 : ℤ) : ℝ) • e₂ = (3 : ℝ) • e₁ by
          push_cast; module]; exact h10
      · rw [show (3 * (1 : ℤ) : ℝ) • e₁ + (2 * (1 : ℤ) : ℝ) • e₂ =
            (3 : ℝ) • e₁ + (2 : ℝ) • e₂ by push_cast; module]; exact h11
    · have hb_ge : b ≤ -2 ∨ 2 ≤ b := by omega
      have hb_sq : (4 : ℝ) ≤ (b : ℝ) ^ 2 := by
        have hb' : (b : ℝ) ≤ -2 ∨ 2 ≤ (b : ℝ) := by exact_mod_cast hb_ge
        rcases hb' with h | h <;> nlinarith
      exact disjoint_sum_of_norm_gt_four hH_ball hK_ball <| hv_eq ▸
        norm_gt_four_of_det_bound hLat₁ hb_sq
          (norm_sq_lattice_ge_of_det v₁ v₂ (a : ℝ) (b : ℝ)).1
  · have ha_ge : a ≤ -2 ∨ 2 ≤ a := by omega
    have ha_sq : (4 : ℝ) ≤ (a : ℝ) ^ 2 := by
      have ha' : (a : ℝ) ≤ -2 ∨ 2 ≤ (a : ℝ) := by exact_mod_cast ha_ge
      rcases ha' with h | h <;> nlinarith
    exact disjoint_sum_of_norm_gt_four hH_ball hK_ball <| hv_eq ▸
      norm_gt_four_of_det_bound hLat₂ ha_sq
        (norm_sq_lattice_ge_of_det v₁ v₂ (a : ℝ) (b : ℝ)).2

end LatticeColoringAndPacking

end Papers.arxiv_2301_13695
