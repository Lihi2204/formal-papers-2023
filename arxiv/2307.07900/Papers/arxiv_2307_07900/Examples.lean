module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Doolittle, Alex McDonough,
   "Fragmenting any Parallelepiped into a Signed Tiling", arXiv:2307.07900,
   https://arxiv.org/abs/2307.07900, DOI: https://doi.org/10.1007/s00454-024-00664-8. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_07900.FacetPairing
public import Papers.arxiv_2307_07900.MainTheorem
public import Papers.arxiv_2307_07900.SlicePeriodicity

import Mathlib.Tactic.FinCases
import Papers.arxiv_2307_07900.AverageWeight

/-!
# Concrete 2D and 4D Signed Tiling Examples and Joint Non-Vacuity Witnesses

This module formalizes in Lean under standard Lean axioms the concrete two-dimensional motivating
examples from Section 1 and the running four-dimensional example from Sections 3, 5, and 7 of
Joseph Doolittle and Alex McDonough, *Fragmenting any Parallelepiped into a Signed Tiling*
(`arXiv:2307.07900`):

1. **Motivating two-dimensional examples and traditional-tiling witness**: `introMatrix`,
   `posFragmentsMatrix`, `introSignedMatrix`, fragment matrices/determinants, and joint
   inhabitation of `IsGenericDirection`, positive fragment determinants, and
   `traditional_tiling_posFragmentsMatrix`.
2. **Running four-dimensional example (`r = k = 2`)**: `exampleMatrix`, `exampleDirection`, block
   submatrices/fragments, the six fragment determinants (five positive, one negative), `det = 37`,
   `isGenericDirection_exampleMatrix`, `signedTileCount_exampleMatrix`, and
   `signedTileCountSlice_exampleMatrix`.
3. **Tile multiplicity, concrete point tile memberships, and boundary dichotomy**: global
   `(1, 0) / (2, 1) / (3, 2)` tile multiplicity for every generic `w` and `p ∈ ℝ⁴`
   (`exampleMatrix_tile_multiplicity`, `exampleMatrix_tsum_multiplicity`), `examplePoint`
   interior/boundary memberships, inverse-coordinate linear forms, dichotomy `w 0 ≠ -2 * w 1`,
   and exact positive/negative tile sets and counts (`examplePoint_tile_counts_dichotomy`).
4. **Up/down facet projection example and integer slice periodicity witness**: explicit evaluation
   of `botSubmatrix`, `tauKernelVec`, `facetGroupTauUp`, and `facetGroupTauDown` for `τ = {2}`,
   plus `exampleTopInt`, `exampleBotInt`, `exampleBotInt.minorGcd = 1`, and joint
   instantiation of `exists_slice_periodic_decomposition_int`.

## Main declarations

* `Papers.arxiv_2307_07900.introMatrix`, `posFragmentsMatrix`,
  `det_fragmentMatrix_posFragmentsMatrix_pos`, `isGenericDirection_posFragmentsMatrix`,
  `traditional_tiling_posFragmentsMatrix`, `introSignedMatrix`
* `Papers.arxiv_2307_07900.exampleMatrix`, `exampleDirection`,
  `fragmentMatrix_exampleMatrix_03`, `topSubmatrix_exampleMatrix_03`,
  `botSubmatrix_complFragment_exampleMatrix_03`, `det_exampleMatrix`,
  `isUnit_det_fragmentMatrix_exampleMatrix`, `isGenericDirection_exampleMatrix`,
  `signedTileCount_exampleMatrix`, `signedTileCountSlice_exampleMatrix`
* `Papers.arxiv_2307_07900.examplePoint`, `examplePoint_mem_tile_12`,
  `examplePoint_mem_tile_13`, `examplePoint_mem_tile_23`, `examplePoint_mem_tile_zero_12_iff`,
  `examplePoint_mem_tile_zero_23_iff`, `generic_exampleMatrix_boundary_dichotomy`,
  `ncard_negTile_exampleMatrix_le_two`, `exampleMatrix_tile_multiplicity`,
  `exampleMatrix_tsum_multiplicity`, `negTile_set_examplePoint_of_pos`,
  `negTile_set_examplePoint_of_neg`, `posTile_set_examplePoint_of_pos`,
  `posTile_set_examplePoint_of_neg`, `examplePoint_tile_counts_dichotomy`
* `Papers.arxiv_2307_07900.botSubmatrix_complTau_exampleMatrix_one`,
  `tauKernelVec_exampleMatrix_one`, `facetGroupTauUp_exampleMatrix_one`,
  `facetGroupTauDown_exampleMatrix_one`, `exampleTopInt`, `exampleBotInt`,
  `minorGcd_exampleBotInt`, `exampleMatrix_slice_periodic_decomposition_int`

## Source correspondence

* Section 1 (`main.tex:167-212`, `\label{cor:traditionaltiling}` witness) -> `introMatrix`,
  `posFragmentsMatrix`, `det_fragmentMatrix_posFragmentsMatrix_pos`,
  `isGenericDirection_posFragmentsMatrix`, `traditional_tiling_posFragmentsMatrix`,
  `introSignedMatrix`
* Section 3.1 -> `exampleMatrix`, `exampleDirection`,
  `fragmentMatrix_exampleMatrix_03`, `topSubmatrix_exampleMatrix_03`,
  `botSubmatrix_complFragment_exampleMatrix_03`, `det_fragmentMatrix_exampleMatrix_01`..`_23`,
  `det_exampleMatrix`, `isGenericDirection_exampleMatrix`, `signedTileCount_exampleMatrix`,
  `signedTileCountSlice_exampleMatrix`
* Section 3.2 -> `examplePoint`, `examplePoint_mem_tile_12`,
  `examplePoint_mem_tile_13`, `examplePoint_mem_tile_23`,
  `inv_fragmentMatrix_exampleMatrix_12_apply_one`,
  `inv_fragmentMatrix_exampleMatrix_23_apply_three`, `examplePoint_mem_tile_zero_12_iff`,
  `examplePoint_mem_tile_zero_23_iff`, `generic_exampleMatrix_boundary_dichotomy`,
  `ncard_negTile_exampleMatrix_le_two`, `exampleMatrix_tile_multiplicity`,
  `exampleMatrix_tsum_multiplicity`, `negTile_set_examplePoint_of_pos`,
  `negTile_set_examplePoint_of_neg`, `posTile_set_examplePoint_of_pos`,
  `posTile_set_examplePoint_of_neg`, `examplePoint_tile_counts_dichotomy`
* Section 5.5 & Section 7 ->
  `botSubmatrix_complTau_exampleMatrix_one`, `tauKernelVec_exampleMatrix_one`,
  `facetGroupTauUp_exampleMatrix_one`, `facetGroupTauDown_exampleMatrix_one`, `exampleTopInt`,
  `exampleBotInt`, `minorGcd_exampleBotInt`, `exampleMatrix_slice_periodic_decomposition_int`

## Formalization notes

In Example 5.28 and Figure 3, the fourth column of
$\overline{C}_{[4]}(M)$ is $(-1, -3)^\top$, so `tauKernelVec` for $\tau = \{2\}$ is `![2, 12, 8]`
(all entries strictly positive). Consequently `facetGroupTauUp` contains the three $s = 0$ facets
and `facetGroupTauDown` contains the three $s = 1$ facets (`facetGroupTauUp_exampleMatrix_one`,
`facetGroupTauDown_exampleMatrix_one`), whereas the paper swaps $s = 0$ and $s = 1$ on $j = 4$.
See `Papers/arxiv_2307_07900/README.md` (`## Formalization Notes`).
-/

@[expose] public section

open Function Matrix Set

namespace Papers.arxiv_2307_07900

/-! ### Internal Helpers for Concrete Matrix Computations -/

private theorem nonsing_inv_mulVec_eq_of_mulVec_eq {d : ℕ} {N : Matrix (Fin d) (Fin d) ℝ}
    {v w : Fin d → ℝ} (hN : IsUnit N.det) (hmul : N *ᵥ v = w) : N⁻¹ *ᵥ w = v := by
  rw [← hmul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul N hN, Matrix.one_mulVec]

private theorem isColGeneric_of_mulVec_eq {d : ℕ} {N : Matrix (Fin d) (Fin d) ℝ}
    {v w : Fin d → ℝ} (hN : IsUnit N.det) (hmul : N *ᵥ v = w) (hne : ∀ i, v i ≠ 0) :
    IsColGeneric N w := by
  rw [isColGeneric_iff_inv_mulVec_ne_zero N hN w, nonsing_inv_mulVec_eq_of_mulVec_eq hN hmul]
  exact hne

private theorem isColGeneric_fin2_of_cross_ne {m : ℕ} (N : Matrix (Fin 2) (Fin m) ℝ)
    (w : Fin 2 → ℝ) (hw : w ≠ 0) (hcol : ∀ j : Fin m, N.col j 0 * w 1 ≠ N.col j 1 * w 0) :
    IsColGeneric N w := by
  intro S hS hmem; rcases Nat.eq_zero_or_pos S.card with h0 | hpos
  · rw [Finset.card_eq_zero.mp h0] at hmem; simp [hw] at hmem
  · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp (Nat.le_antisymm (Nat.le_of_lt_succ hS) hpos)
    rw [Finset.coe_singleton, Set.image_singleton, Submodule.mem_span_singleton] at hmem
    rcases hmem with ⟨t, rfl⟩; exact hcol j (by simp [Pi.smul_apply, smul_eq_mul]; ring)

private theorem orderEmbOfFin_pair_apply {n : ℕ} {u v : Fin n} (huv : u < v)
    (h : ({u, v} : Finset (Fin n)).card = 2) :
    ({u, v} : Finset (Fin n)).orderEmbOfFin h 0 = u ∧
      ({u, v} : Finset (Fin n)).orderEmbOfFin h 1 = v := by
  have he := (Finset.orderEmbOfFin_unique h (f := ![u, v]) (fun i ↦ by fin_cases i <;> simp)
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> try exact absurd hij (not_lt_of_ge (by decide))
      exact huv)).symm
  exact ⟨congrFun he 0, congrFun he 1⟩

private theorem orderEmbOfFin_triple_apply {n : ℕ} {u v t : Fin n} (huv : u < v) (hvt : v < t)
    (h : ({u, v, t} : Finset (Fin n)).card = 3) :
    ({u, v, t} : Finset (Fin n)).orderEmbOfFin h 0 = u ∧
      ({u, v, t} : Finset (Fin n)).orderEmbOfFin h 1 = v ∧
      ({u, v, t} : Finset (Fin n)).orderEmbOfFin h 2 = t := by
  have he := (Finset.orderEmbOfFin_unique h (f := ![u, v, t]) (fun i ↦ by fin_cases i <;> simp)
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> try exact absurd hij (not_lt_of_ge (by decide))
      · exact huv
      · exact lt_trans huv hvt
      · exact hvt)).symm
  exact ⟨congrFun he 0, congrFun he 1, congrFun he 2⟩

private theorem orderEmbOfFin_congr_set {n m : ℕ} {s₁ s₂ : Finset (Fin n)} (hs : s₁ = s₂)
    (h₁ : s₁.card = m) (h₂ : s₂.card = m) (j : Fin m) :
    s₁.orderEmbOfFin h₁ j = s₂.orderEmbOfFin h₂ j := by subst hs; rfl

private theorem mem_tile_of_strict_coords {r k : ℕ} {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ}
    {w : Fin (r + k) → ℝ} (hw : IsGenericDirection M w) (z : Fin (r + k) → ℤ)
    {σ : Set.powersetCard (Fin (r + k)) r} (hσ : IsUnit (fragmentMatrix M σ).det)
    {p x : Fin (r + k) → ℝ} (hx : ∀ i, 0 < x i ∧ x i < 1)
    (hp : fragmentMatrix M σ *ᵥ x + M *ᵥ intVec z = p) : p ∈ tile M w z σ := by
  rw [tile_def, halfOpenParallelepiped_eq_of_isUnit_det (hw.fragmentMatrix σ) hσ]
  exact ⟨fragmentMatrix M σ *ᵥ x, ⟨x, fun i ↦ ⟨fun _ ↦ ⟨(hx i).1, (hx i).2.le⟩,
    fun _ ↦ ⟨(hx i).1.le, (hx i).2⟩⟩, rfl⟩, hp⟩

private theorem mem_tile_zero_iff_coord_pos {r k : ℕ} {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ}
    {w : Fin (r + k) → ℝ} (hw : IsGenericDirection M w)
    {σ : Set.powersetCard (Fin (r + k)) r} (hσ : IsUnit (fragmentMatrix M σ).det)
    {p x : Fin (r + k) → ℝ} (j : Fin (r + k)) (hxj : x j = 0)
    (hxi : ∀ i ≠ j, 0 < x i ∧ x i < 1) (hp : fragmentMatrix M σ *ᵥ x = p) :
    p ∈ tile M w 0 σ ↔ 0 < ((fragmentMatrix M σ)⁻¹ *ᵥ w) j := by
  rw [tile_zero, halfOpenParallelepiped_eq_of_isUnit_det (hw.fragmentMatrix σ) hσ, Set.mem_image]
  have hc := (isColGeneric_iff_inv_mulVec_ne_zero _ hσ w).mp (hw.fragmentMatrix σ) j
  refine ⟨?_, fun hpos ↦ ⟨x, fun i ↦ ?_, hp⟩⟩
  · rintro ⟨y, hy, hyp⟩
    have hyx : y = x := (nonsing_inv_mulVec_eq_of_mulVec_eq hσ hyp).symm.trans
      (nonsing_inv_mulVec_eq_of_mulVec_eq hσ hp)
    subst hyx
    exact (lt_or_gt_of_ne hc).resolve_left fun hn ↦ absurd (hxj ▸ ((hy j).1 hn).1) (lt_irrefl 0)
  · by_cases hij : i = j
    · subst hij; exact ⟨fun hn ↦ absurd (lt_trans hpos hn) (lt_irrefl _),
        fun _ ↦ ⟨hxj.symm.le, hxj ▸ one_pos⟩⟩
    · exact ⟨fun _ ↦ ⟨(hxi i hij).1, (hxi i hij).2.le⟩,
        fun _ ↦ ⟨(hxi i hij).1.le, (hxi i hij).2⟩⟩

private theorem fragmentMatrix_apply_split {r k : ℕ} (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ)
    (σ : Set.powersetCard (Fin (r + k)) r) (row col : Fin (r + k)) :
    fragmentMatrix M σ row col =
      if (row : ℕ) < r then (if col ∈ σ.val then M row col else 0)
      else (if col ∈ σ.val then 0 else -M row col) := by
  rw [fragmentMatrix_apply]
  by_cases hrow : (row : ℕ) < r
  · have hr' : row = Fin.castAdd k ⟨row, hrow⟩ := Fin.ext rfl
    split_ifs <;> [rw [hr', colTopPad_castAdd]; rw [hr', colBotPad_castAdd]]
  · have hr' : row = Fin.natAdd r ⟨(row : ℕ) - r, by omega⟩ := Fin.ext (by simp; omega)
    split_ifs <;> [rw [hr', colTopPad_natAdd]; rw [hr', colBotPad_natAdd]]

private theorem powersetCard_fin4_two_cases (P : Set.powersetCard (Fin (2 + 2)) 2 → Prop)
    (h01 : P (powersetCard.ofCard (s := {0, 1}) (by decide)))
    (h02 : P (powersetCard.ofCard (s := {0, 2}) (by decide)))
    (h03 : P (powersetCard.ofCard (s := {0, 3}) (by decide)))
    (h12 : P (powersetCard.ofCard (s := {1, 2}) (by decide)))
    (h13 : P (powersetCard.ofCard (s := {1, 3}) (by decide)))
    (h23 : P (powersetCard.ofCard (s := {2, 3}) (by decide)))
    (σ : Set.powersetCard (Fin (2 + 2)) 2) : P σ := by
  let s01 : Set.powersetCard (Fin (2 + 2)) 2 := powersetCard.ofCard (s := {0, 1}) (by decide)
  let s02 : Set.powersetCard (Fin (2 + 2)) 2 := powersetCard.ofCard (s := {0, 2}) (by decide)
  let s03 : Set.powersetCard (Fin (2 + 2)) 2 := powersetCard.ofCard (s := {0, 3}) (by decide)
  let s12 : Set.powersetCard (Fin (2 + 2)) 2 := powersetCard.ofCard (s := {1, 2}) (by decide)
  let s13 : Set.powersetCard (Fin (2 + 2)) 2 := powersetCard.ofCard (s := {1, 3}) (by decide)
  let s23 : Set.powersetCard (Fin (2 + 2)) 2 := powersetCard.ofCard (s := {2, 3}) (by decide)
  obtain ⟨u, v, huv_ne, hval⟩ := Finset.card_eq_two.mp (Set.powersetCard.mem_iff.mp σ.prop)
  fin_cases u <;> fin_cases v <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at huv_ne hval
  all_goals try exact absurd rfl huv_ne
  · exact (Subtype.ext hval : σ = s01) ▸ h01
  · exact (Subtype.ext hval : σ = s02) ▸ h02
  · exact (Subtype.ext hval : σ = s03) ▸ h03
  · exact (Subtype.ext (hval.trans (by decide)) : σ = s01) ▸ h01
  · exact (Subtype.ext hval : σ = s12) ▸ h12
  · exact (Subtype.ext hval : σ = s13) ▸ h13
  · exact (Subtype.ext (hval.trans (by decide)) : σ = s02) ▸ h02
  · exact (Subtype.ext (hval.trans (by decide)) : σ = s12) ▸ h12
  · exact (Subtype.ext hval : σ = s23) ▸ h23
  · exact (Subtype.ext (hval.trans (by decide)) : σ = s03) ▸ h03
  · exact (Subtype.ext (hval.trans (by decide)) : σ = s13) ▸ h13
  · exact (Subtype.ext (hval.trans (by decide)) : σ = s23) ▸ h23

/-! ### 1. Motivating 2D Examples and Traditional-Tiling Witness -/

/-- Motivating `2 × 2` matrix $K = \begin{bmatrix} 1 & 2 \\ -1 & 3 \end{bmatrix}$ (`r = k = 1`)
whose fragment determinants are both negative (`-3` and `-2`). -/
def introMatrix : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ := Matrix.of ![![1, 2], ![-1, 3]]
theorem introMatrix_def : introMatrix = Matrix.of ![![(1 : ℝ), 2], ![-1, 3]] := rfl
@[simp] theorem introMatrix_apply (i j : Fin (1 + 1)) :
    introMatrix i j = ![![(1 : ℝ), 2], ![-1, 3]] i j := rfl

theorem det_introMatrix : introMatrix.det = 5 := by
  rw [Matrix.det_fin_two]; norm_num [introMatrix]
theorem isUnit_det_introMatrix : IsUnit introMatrix.det := by rw [det_introMatrix]; norm_num
theorem fragmentMatrix_introMatrix_zero :
    fragmentMatrix (r := 1) (k := 1) introMatrix (powersetCard.ofCard (s := {0}) (by decide)) =
      Matrix.of ![![1, 0], ![0, -3]] := by
  ext i j; rw [fragmentMatrix_apply_split]; fin_cases i <;> fin_cases j <;> simp
theorem fragmentMatrix_introMatrix_one :
    fragmentMatrix (r := 1) (k := 1) introMatrix (powersetCard.ofCard (s := {1}) (by decide)) =
      Matrix.of ![![0, 2], ![1, 0]] := by
  ext i j; rw [fragmentMatrix_apply_split]; fin_cases i <;> fin_cases j <;> simp
theorem det_fragmentMatrix_introMatrix_zero :
    (fragmentMatrix (r := 1) (k := 1) introMatrix
      (powersetCard.ofCard (s := {0}) (by decide))).det = -3 := by
  rw [fragmentMatrix_introMatrix_zero, Matrix.det_fin_two]; norm_num
theorem det_fragmentMatrix_introMatrix_one :
    (fragmentMatrix (r := 1) (k := 1) introMatrix
      (powersetCard.ofCard (s := {1}) (by decide))).det = -2 := by
  rw [fragmentMatrix_introMatrix_one, Matrix.det_fin_two]; norm_num
theorem neg_det_introMatrix_eq_sum_det_fragments :
    -introMatrix.det =
      (fragmentMatrix (r := 1) (k := 1) introMatrix
        (powersetCard.ofCard (s := {0}) (by decide))).det +
        (fragmentMatrix (r := 1) (k := 1) introMatrix
          (powersetCard.ofCard (s := {1}) (by decide))).det := by
  rw [det_introMatrix, det_fragmentMatrix_introMatrix_zero, det_fragmentMatrix_introMatrix_one]
  norm_num

/-- Nondegenerate `2 × 2` matrix with strictly positive fragment determinants (`3` and `2`),
serving as a joint intended-domain witness for traditional positive-fragment tilings. -/
def posFragmentsMatrix : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ := Matrix.of ![![1, -2], ![-1, -3]]
theorem posFragmentsMatrix_def :
    posFragmentsMatrix = Matrix.of ![![(1 : ℝ), -2], ![-1, -3]] := rfl
@[simp] theorem posFragmentsMatrix_apply (i j : Fin (1 + 1)) :
    posFragmentsMatrix i j = ![![(1 : ℝ), -2], ![-1, -3]] i j := rfl
theorem det_posFragmentsMatrix : posFragmentsMatrix.det = -5 := by
  rw [Matrix.det_fin_two]; norm_num [posFragmentsMatrix]
theorem isUnit_det_posFragmentsMatrix : IsUnit posFragmentsMatrix.det := by
  rw [det_posFragmentsMatrix]; norm_num
theorem fragmentMatrix_posFragmentsMatrix_zero :
    fragmentMatrix (r := 1) (k := 1) posFragmentsMatrix
        (powersetCard.ofCard (s := {0}) (by decide)) = Matrix.of ![![1, 0], ![0, 3]] := by
  ext i j; rw [fragmentMatrix_apply_split]; fin_cases i <;> fin_cases j <;> simp
theorem fragmentMatrix_posFragmentsMatrix_one :
    fragmentMatrix (r := 1) (k := 1) posFragmentsMatrix
        (powersetCard.ofCard (s := {1}) (by decide)) = Matrix.of ![![0, -2], ![1, 0]] := by
  ext i j; rw [fragmentMatrix_apply_split]; fin_cases i <;> fin_cases j <;> simp
theorem det_fragmentMatrix_posFragmentsMatrix_zero :
    (fragmentMatrix (r := 1) (k := 1) posFragmentsMatrix
      (powersetCard.ofCard (s := {0}) (by decide))).det = 3 := by
  rw [fragmentMatrix_posFragmentsMatrix_zero, Matrix.det_fin_two]; norm_num
theorem det_fragmentMatrix_posFragmentsMatrix_one :
    (fragmentMatrix (r := 1) (k := 1) posFragmentsMatrix
      (powersetCard.ofCard (s := {1}) (by decide))).det = 2 := by
  rw [fragmentMatrix_posFragmentsMatrix_one, Matrix.det_fin_two]; norm_num
theorem det_fragmentMatrix_posFragmentsMatrix_pos :
    ∀ σ : Set.powersetCard (Fin (1 + 1)) 1,
      0 < (fragmentMatrix (r := 1) (k := 1) posFragmentsMatrix σ).det := fun σ ↦ by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (Set.powersetCard.mem_iff.mp σ.prop); fin_cases a
  · rw [(Subtype.ext ha : σ = powersetCard.ofCard (s := {0}) (by decide)),
      det_fragmentMatrix_posFragmentsMatrix_zero]; norm_num
  · rw [(Subtype.ext ha : σ = powersetCard.ofCard (s := {1}) (by decide)),
      det_fragmentMatrix_posFragmentsMatrix_one]; norm_num

theorem isGenericDirection_posFragmentsMatrix :
    IsGenericDirection (r := 1) (k := 1) posFragmentsMatrix ![1, 1] := by
  refine ⟨isColGeneric_of_mulVec_eq (v := ![1 / 5, -2 / 5]) isUnit_det_posFragmentsMatrix
    (by ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct] <;> norm_num)
    (fun i ↦ by fin_cases i <;> norm_num), fun σ ↦ ?_, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (Set.powersetCard.mem_iff.mp σ.prop); fin_cases a
    · rw [(Subtype.ext ha : σ = powersetCard.ofCard (s := {0}) (by decide))]
      exact isColGeneric_of_mulVec_eq (v := ![1, 1 / 3])
        (by rw [det_fragmentMatrix_posFragmentsMatrix_zero]; norm_num)
        (by rw [fragmentMatrix_posFragmentsMatrix_zero]
            ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct])
        (fun i ↦ by fin_cases i <;> norm_num)
    · rw [(Subtype.ext ha : σ = powersetCard.ofCard (s := {1}) (by decide))]
      exact isColGeneric_of_mulVec_eq (v := ![1, -1 / 2])
        (by rw [det_fragmentMatrix_posFragmentsMatrix_one]; norm_num)
        (by rw [fragmentMatrix_posFragmentsMatrix_one]; ext i; fin_cases i
            · simp [Matrix.mulVec, dotProduct]; norm_num
            · simp [Matrix.mulVec, dotProduct])
        (fun i ↦ by fin_cases i <;> norm_num)
  · intro S hS hmem; rw [Finset.card_eq_zero.mp (Nat.lt_one_iff.mp hS)] at hmem
    simp [show wFirst (r := 1) (k := 1) ![(1 : ℝ), 1] ≠ 0 from
      fun h ↦ by simpa using congrFun h 0] at hmem
  · intro S hS hmem; rw [Finset.card_eq_zero.mp (Nat.lt_one_iff.mp hS)] at hmem
    simp [show wLast (r := 1) (k := 1) ![(1 : ℝ), 1] ≠ 0 from
      fun h ↦ by simpa using congrFun h 0] at hmem

/-- Motivating `2 × 2` matrix $L = \begin{bmatrix} 1 & 2 \\ 1 & 5 \end{bmatrix}$ (`r = k = 1`)
exhibiting opposite-sign fragment determinants (`-5` and `2`). -/
def introSignedMatrix : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ := Matrix.of ![![1, 2], ![1, 5]]
theorem introSignedMatrix_def : introSignedMatrix = Matrix.of ![![(1 : ℝ), 2], ![1, 5]] := rfl
@[simp] theorem introSignedMatrix_apply (i j : Fin (1 + 1)) :
    introSignedMatrix i j = ![![(1 : ℝ), 2], ![1, 5]] i j := rfl
theorem det_introSignedMatrix : introSignedMatrix.det = 3 := by
  rw [Matrix.det_fin_two]; norm_num [introSignedMatrix]
theorem fragmentMatrix_introSignedMatrix_zero :
    fragmentMatrix (r := 1) (k := 1) introSignedMatrix
        (powersetCard.ofCard (s := {0}) (by decide)) = Matrix.of ![![1, 0], ![0, -5]] := by
  ext i j; rw [fragmentMatrix_apply_split]; fin_cases i <;> fin_cases j <;> simp
theorem fragmentMatrix_introSignedMatrix_one :
    fragmentMatrix (r := 1) (k := 1) introSignedMatrix
        (powersetCard.ofCard (s := {1}) (by decide)) = Matrix.of ![![0, 2], ![-1, 0]] := by
  ext i j; rw [fragmentMatrix_apply_split]; fin_cases i <;> fin_cases j <;> simp
theorem det_fragmentMatrix_introSignedMatrix_zero :
    (fragmentMatrix (r := 1) (k := 1) introSignedMatrix
      (powersetCard.ofCard (s := {0}) (by decide))).det = -5 := by
  rw [fragmentMatrix_introSignedMatrix_zero, Matrix.det_fin_two]; norm_num
theorem det_fragmentMatrix_introSignedMatrix_one :
    (fragmentMatrix (r := 1) (k := 1) introSignedMatrix
      (powersetCard.ofCard (s := {1}) (by decide))).det = 2 := by
  rw [fragmentMatrix_introSignedMatrix_one, Matrix.det_fin_two]; norm_num

/-! ### 2. Running 4D Example (`r = k = 2`): Submatrices, Determinants, and Genericity -/

/-- Running `4 × 4` example matrix `M` (`r = 2`, `k = 2`) with five positive and one negative
fragment families. -/
def exampleMatrix : Matrix (Fin (2 + 2)) (Fin (2 + 2)) ℝ :=
  Matrix.of ![![3, 2, -4, 1], ![1, 0, 2, 2], ![2, 0, -1, 1], ![0, 1, -2, 3]]
theorem exampleMatrix_def : exampleMatrix =
    Matrix.of ![![(3 : ℝ), 2, -4, 1], ![1, 0, 2, 2], ![2, 0, -1, 1], ![0, 1, -2, 3]] := rfl
@[simp] theorem exampleMatrix_apply (i j : Fin (2 + 2)) : exampleMatrix i j =
    ![![(3 : ℝ), 2, -4, 1], ![1, 0, 2, 2], ![2, 0, -1, 1], ![0, 1, -2, 3]] i j := rfl

/-- Generic all-ones direction $\mathbf{w} = (1, 1, 1, 1)^\top \in \mathbb{R}^{2+2}$. -/
def exampleDirection : Fin (2 + 2) → ℝ := ![1, 1, 1, 1]
theorem exampleDirection_def : exampleDirection = ![(1 : ℝ), 1, 1, 1] := rfl
@[simp] theorem exampleDirection_apply (i : Fin (2 + 2)) :
    exampleDirection i = ![(1 : ℝ), 1, 1, 1] i := rfl
theorem fragmentMatrix_exampleMatrix_03 :
    fragmentMatrix (r := 2) (k := 2) exampleMatrix
        (powersetCard.ofCard (s := {0, 3}) (by decide)) =
      Matrix.of ![![3, 0, 0, 1], ![1, 0, 0, 2], ![0, 0, 1, 0], ![0, -1, 2, 0]] := by
  ext i j; rw [fragmentMatrix_apply_split]; fin_cases i <;> fin_cases j <;> simp

private theorem submatrices_exampleMatrix_eq {u v c d : Fin (2 + 2)} (huv : u < v) (hcd : c < d)
    (σ : Set.powersetCard (Fin (2 + 2)) 2) (hσ : σ.val = {u, v}) (hc : σ.valᶜ = {c, d}) :
    topSubmatrix (r := 2) (k := 2) exampleMatrix σ =
      Matrix.of ![![exampleMatrix 0 u, exampleMatrix 0 v],
                  ![exampleMatrix 1 u, exampleMatrix 1 v]] ∧
    botSubmatrix (r := 2) (k := 2) exampleMatrix (complFragment σ) =
      Matrix.of ![![-exampleMatrix 2 c, -exampleMatrix 2 d],
                  ![-exampleMatrix 3 c, -exampleMatrix 3 d]] := by
  have hcard_uv : ({u, v} : Finset (Fin (2 + 2))).card = 2 := hσ ▸ σ.prop
  have hcard_cd : ({c, d} : Finset (Fin (2 + 2))).card = 2 :=
    hc ▸ (complFragment (r := 2) (k := 2) σ).prop
  obtain ⟨hu0, hv1⟩ := orderEmbOfFin_pair_apply huv hcard_uv
  obtain ⟨hc0, hd1⟩ := orderEmbOfFin_pair_apply hcd hcard_cd
  have htu := (orderEmbOfFin_congr_set hσ σ.prop hcard_uv 0).trans hu0
  have htv := (orderEmbOfFin_congr_set hσ σ.prop hcard_uv 1).trans hv1
  have hbc : (complFragment (r := 2) (k := 2) σ).val.orderEmbOfFin
      (complFragment (r := 2) (k := 2) σ).prop 0 = c :=
    (orderEmbOfFin_congr_set hc _ hcard_cd 0).trans hc0
  have hbd : (complFragment (r := 2) (k := 2) σ).val.orderEmbOfFin
      (complFragment (r := 2) (k := 2) σ).prop 1 = d :=
    (orderEmbOfFin_congr_set hc _ hcard_cd 1).trans hd1
  refine ⟨?_, ?_⟩
  · ext i j; change exampleMatrix (Fin.castAdd 2 i) (σ.val.orderEmbOfFin σ.prop j) = _
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] <;>
      [rw [htu]; rw [htv]; rw [htu]; rw [htv]] <;> rfl
  · ext i j; change -exampleMatrix (Fin.natAdd 2 i) ((complFragment σ).val.orderEmbOfFin _ j) = _
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] <;>
      [rw [hbc]; rw [hbd]; rw [hbc]; rw [hbd]] <;> rfl

theorem topSubmatrix_exampleMatrix_03 :
    topSubmatrix (r := 2) (k := 2) exampleMatrix
        (powersetCard.ofCard (s := {0, 3}) (by decide)) = Matrix.of ![![3, 1], ![1, 2]] := by
  rw [(submatrices_exampleMatrix_eq (u := 0) (v := 3) (c := 1) (d := 2)
    (by decide) (by decide) _ rfl (by decide)).1]; ext i j; fin_cases i <;> fin_cases j <;> simp

theorem botSubmatrix_complFragment_exampleMatrix_03 :
    botSubmatrix (r := 2) (k := 2) exampleMatrix
        (complFragment (powersetCard.ofCard (s := {0, 3}) (by decide))) =
      Matrix.of ![![0, 1], ![-1, 2]] := by
  rw [(submatrices_exampleMatrix_eq (u := 0) (v := 3) (c := 1) (d := 2)
    (by decide) (by decide) _ rfl (by decide)).2]; ext i j; fin_cases i <;> fin_cases j <;> simp

private theorem det_fragmentMatrix_exampleMatrix_eq (u v c d : Fin (2 + 2)) (s : ℤˣ)
    (huv : u < v) (hcd : c < d) (σ : Set.powersetCard (Fin (2 + 2)) 2) (hσ : σ.val = {u, v})
    (hc : σ.valᶜ = {c, d}) (hs : Set.powersetCard.sign σ = s) :
    (fragmentMatrix (r := 2) (k := 2) exampleMatrix σ).det =
      (exampleMatrix 0 u * exampleMatrix 1 v - exampleMatrix 0 v * exampleMatrix 1 u) *
        ((-exampleMatrix 2 c) * (-exampleMatrix 3 d) -
          (-exampleMatrix 2 d) * (-exampleMatrix 3 c)) * ((s : ℤ) : ℝ) := by
  obtain ⟨htop, hbot⟩ := submatrices_exampleMatrix_eq huv hcd σ hσ hc
  rw [det_fragmentMatrix, hs, htop, hbot, Matrix.det_fin_two, Matrix.det_fin_two]; simp

private theorem sign_ofCard_eq {s : Finset (Fin (2 + 2))} {h : s.card = 2} {u : ℤˣ}
    (hu : (-1 : ℤˣ) ^ (∑ x ∈ s, (x : ℕ) + 2 * (2 - 1) / 2) = u) :
    Set.powersetCard.sign (powersetCard.ofCard (s := s) h) = u :=
  (Set.powersetCard.sign_eq_neg_one_pow_sum _).trans hu

theorem det_fragmentMatrix_exampleMatrix_01 :
    (fragmentMatrix (r := 2) (k := 2) exampleMatrix
      (powersetCard.ofCard (s := {0, 1}) (by decide))).det = 2 := by
  rw [det_fragmentMatrix_exampleMatrix_eq 0 1 2 3 1 (by decide) (by decide) _ rfl (by decide)
    (sign_ofCard_eq (by decide))]; norm_num
theorem det_fragmentMatrix_exampleMatrix_02 :
    (fragmentMatrix (r := 2) (k := 2) exampleMatrix
      (powersetCard.ofCard (s := {0, 2}) (by decide))).det = 10 := by
  rw [det_fragmentMatrix_exampleMatrix_eq 0 2 1 3 (-1) (by decide) (by decide) _ rfl (by decide)
    (sign_ofCard_eq (by decide))]; norm_num
theorem det_fragmentMatrix_exampleMatrix_03 :
    (fragmentMatrix (r := 2) (k := 2) exampleMatrix
      (powersetCard.ofCard (s := {0, 3}) (by decide))).det = 5 := by
  rw [det_fragmentMatrix_exampleMatrix_eq 0 3 1 2 1 (by decide) (by decide) _ rfl (by decide)
    (sign_ofCard_eq (by decide))]; norm_num
theorem det_fragmentMatrix_exampleMatrix_12 :
    (fragmentMatrix (r := 2) (k := 2) exampleMatrix
      (powersetCard.ofCard (s := {1, 2}) (by decide))).det = 24 := by
  rw [det_fragmentMatrix_exampleMatrix_eq 1 2 0 3 1 (by decide) (by decide) _ rfl (by decide)
    (sign_ofCard_eq (by decide))]; norm_num
theorem det_fragmentMatrix_exampleMatrix_13 :
    (fragmentMatrix (r := 2) (k := 2) exampleMatrix
      (powersetCard.ofCard (s := {1, 3}) (by decide))).det = 16 := by
  rw [det_fragmentMatrix_exampleMatrix_eq 1 3 0 2 (-1) (by decide) (by decide) _ rfl (by decide)
    (sign_ofCard_eq (by decide))]; norm_num
theorem det_fragmentMatrix_exampleMatrix_23 :
    (fragmentMatrix (r := 2) (k := 2) exampleMatrix
      (powersetCard.ofCard (s := {2, 3}) (by decide))).det = -20 := by
  rw [det_fragmentMatrix_exampleMatrix_eq 2 3 0 1 1 (by decide) (by decide) _ rfl (by decide)
    (sign_ofCard_eq (by decide))]; norm_num

theorem isUnit_det_fragmentMatrix_exampleMatrix :
    ∀ σ : Set.powersetCard (Fin (2 + 2)) 2,
      IsUnit (fragmentMatrix (r := 2) (k := 2) exampleMatrix σ).det :=
  powersetCard_fin4_two_cases _
    (by rw [det_fragmentMatrix_exampleMatrix_01]; norm_num)
    (by rw [det_fragmentMatrix_exampleMatrix_02]; norm_num)
    (by rw [det_fragmentMatrix_exampleMatrix_03]; norm_num)
    (by rw [det_fragmentMatrix_exampleMatrix_12]; norm_num)
    (by rw [det_fragmentMatrix_exampleMatrix_13]; norm_num)
    (by rw [det_fragmentMatrix_exampleMatrix_23]; norm_num)

theorem det_fragmentMatrix_exampleMatrix_neg_iff (σ : Set.powersetCard (Fin (2 + 2)) 2) :
    (fragmentMatrix (r := 2) (k := 2) exampleMatrix σ).det < 0 ↔
      σ = powersetCard.ofCard (s := {2, 3}) (by decide) := by
  revert σ; refine powersetCard_fin4_two_cases _ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [det_fragmentMatrix_exampleMatrix_01, Subtype.ext_iff]; norm_num; decide
  · rw [det_fragmentMatrix_exampleMatrix_02, Subtype.ext_iff]; norm_num; decide
  · rw [det_fragmentMatrix_exampleMatrix_03, Subtype.ext_iff]; norm_num; decide
  · rw [det_fragmentMatrix_exampleMatrix_12, Subtype.ext_iff]; norm_num; decide
  · rw [det_fragmentMatrix_exampleMatrix_13, Subtype.ext_iff]; norm_num; decide
  · rw [det_fragmentMatrix_exampleMatrix_23]; simp

theorem det_exampleMatrix : exampleMatrix.det = 37 := by
  have hlap := neg_one_pow_mul_det_eq_sum_det_fragmentMatrix (r := 2) (k := 2) exampleMatrix
  let s01 : Set.powersetCard (Fin (2 + 2)) 2 := powersetCard.ofCard (s := {0, 1}) (by decide)
  let s02 : Set.powersetCard (Fin (2 + 2)) 2 := powersetCard.ofCard (s := {0, 2}) (by decide)
  let s03 : Set.powersetCard (Fin (2 + 2)) 2 := powersetCard.ofCard (s := {0, 3}) (by decide)
  let s12 : Set.powersetCard (Fin (2 + 2)) 2 := powersetCard.ofCard (s := {1, 2}) (by decide)
  let s13 : Set.powersetCard (Fin (2 + 2)) 2 := powersetCard.ofCard (s := {1, 3}) (by decide)
  let s23 : Set.powersetCard (Fin (2 + 2)) 2 := powersetCard.ofCard (s := {2, 3}) (by decide)
  have heq : (Finset.univ : Finset (Set.powersetCard (Fin (2 + 2)) 2)) =
      {s01, s02, s03, s12, s13, s23} := by
    ext σ; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact powersetCard_fin4_two_cases (fun τ ↦ τ = s01 ∨ τ = s02 ∨ τ = s03 ∨ τ = s12 ∨
      τ = s13 ∨ τ = s23) (by tauto) (by tauto) (by tauto) (by tauto) (by tauto) (by tauto) σ
  change (-1 : ℝ) ^ 2 * exampleMatrix.det =
    ∑ σ ∈ (Finset.univ : Finset (Set.powersetCard (Fin (2 + 2)) 2)),
      (fragmentMatrix (r := 2) (k := 2) exampleMatrix σ).det at hlap
  rw [heq, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton,
    det_fragmentMatrix_exampleMatrix_01, det_fragmentMatrix_exampleMatrix_02,
    det_fragmentMatrix_exampleMatrix_03, det_fragmentMatrix_exampleMatrix_12,
    det_fragmentMatrix_exampleMatrix_13, det_fragmentMatrix_exampleMatrix_23] at hlap
  linarith

theorem isUnit_det_exampleMatrix : IsUnit exampleMatrix.det := by rw [det_exampleMatrix]; norm_num

private theorem fragmentMatrix_mulVec_eq {σ : Set.powersetCard (Fin (2 + 2)) 2}
    {v w : Fin (2 + 2) → ℝ}
    (h : ∀ i : Fin (2 + 2), fragmentMatrix exampleMatrix σ i 0 * v 0 +
      fragmentMatrix exampleMatrix σ i 1 * v 1 + fragmentMatrix exampleMatrix σ i 2 * v 2 +
      fragmentMatrix exampleMatrix σ i 3 * v 3 = w i) :
    fragmentMatrix exampleMatrix σ *ᵥ v = w := by
  ext i; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]; exact h i

private theorem inv_fragmentMatrix_exampleDirection_eq :
    ((fragmentMatrix exampleMatrix (powersetCard.ofCard (s := {0, 1}) (by decide)))⁻¹ *ᵥ
      exampleDirection = ![1, -1, 2, 1]) ∧
    ((fragmentMatrix exampleMatrix (powersetCard.ofCard (s := {0, 2}) (by decide)))⁻¹ *ᵥ
      exampleDirection = ![3 / 5, 2, 1 / 5, -1]) ∧
    ((fragmentMatrix exampleMatrix (powersetCard.ofCard (s := {0, 3}) (by decide)))⁻¹ *ᵥ
      exampleDirection = ![1 / 5, 1, 1, 2 / 5]) ∧
    ((fragmentMatrix exampleMatrix (powersetCard.ofCard (s := {1, 2}) (by decide)))⁻¹ *ᵥ
      exampleDirection = ![-1 / 3, 3 / 2, 1 / 2, -1 / 3]) ∧
    ((fragmentMatrix exampleMatrix (powersetCard.ofCard (s := {1, 3}) (by decide)))⁻¹ *ᵥ
      exampleDirection = ![-1 / 4, 1 / 4, 1 / 2, 1 / 2]) ∧
    ((fragmentMatrix exampleMatrix (powersetCard.ofCard (s := {2, 3}) (by decide)))⁻¹ *ᵥ
      exampleDirection = ![-1 / 2, -1, -1 / 10, 3 / 5]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    refine nonsing_inv_mulVec_eq_of_mulVec_eq (isUnit_det_fragmentMatrix_exampleMatrix _)
      (fragmentMatrix_mulVec_eq fun i ↦ ?_) <;>
    (simp only [fragmentMatrix_apply_split]; fin_cases i <;> simp <;> norm_num)

theorem isGenericDirection_exampleMatrix :
    IsGenericDirection (r := 2) (k := 2) exampleMatrix exampleDirection := by
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := inv_fragmentMatrix_exampleDirection_eq
  refine ⟨isColGeneric_of_mulVec_eq (v := ![11 / 37, -7 / 37, -1 / 37, 14 / 37])
    isUnit_det_exampleMatrix (by
      ext i; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]; fin_cases i <;> norm_num)
    (fun i ↦ by fin_cases i <;> norm_num), ?_, ?_, ?_⟩
  · refine powersetCard_fin4_two_cases _ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      rw [isColGeneric_iff_inv_mulVec_ne_zero _ (isUnit_det_fragmentMatrix_exampleMatrix _) _] <;>
      [rw [h01]; rw [h02]; rw [h03]; rw [h12]; rw [h13]; rw [h23]] <;>
      (intro i; fin_cases i <;> norm_num)
  · refine isColGeneric_fin2_of_cross_ne _ _
      (fun h ↦ by simpa using congrFun h 0) fun j ↦ ?_
    fin_cases j <;> simp [topSubmatrix_apply, orderEmbOfFin_univ_apply]; norm_num
  · refine isColGeneric_fin2_of_cross_ne _ _
      (fun h ↦ by simpa using congrFun h 0) fun j ↦ ?_
    fin_cases j <;> simp [botSubmatrix_apply, orderEmbOfFin_univ_apply]

/-! ### 3. Concrete Point Tile and Boundary Memberships -/

/-- Concrete point $\mathbf{p} = (-2, 1, -1/2, -1/2)^\top \in \mathbb{R}^{2+2}$ whose signed tile
multiplicity equals `1` across positive, negative, and boundary tiles. -/
noncomputable def examplePoint : Fin (2 + 2) → ℝ := ![-2, 1, -1 / 2, -1 / 2]
theorem examplePoint_def : examplePoint = ![(-2 : ℝ), 1, -1 / 2, -1 / 2] := rfl
@[simp] theorem examplePoint_apply (i : Fin (2 + 2)) :
    examplePoint i = ![(-2 : ℝ), 1, -1 / 2, -1 / 2] i := rfl

private theorem fragment_add_translate_eq_examplePoint
    {σ : Set.powersetCard (Fin (2 + 2)) 2} {x : Fin (2 + 2) → ℝ} {z : Fin (2 + 2) → ℤ}
    (h : ∀ i : Fin (2 + 2),
      (fragmentMatrix exampleMatrix σ i 0 * x 0 + fragmentMatrix exampleMatrix σ i 1 * x 1 +
        fragmentMatrix exampleMatrix σ i 2 * x 2 + fragmentMatrix exampleMatrix σ i 3 * x 3) +
      (exampleMatrix i 0 * (z 0 : ℝ) + exampleMatrix i 1 * (z 1 : ℝ) +
        exampleMatrix i 2 * (z 2 : ℝ) + exampleMatrix i 3 * (z 3 : ℝ)) = examplePoint i) :
    fragmentMatrix exampleMatrix σ *ᵥ x + exampleMatrix *ᵥ intVec z = examplePoint := by
  ext i; change (fragmentMatrix exampleMatrix σ *ᵥ x) i + (exampleMatrix *ᵥ intVec z) i = _
  rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Fin.sum_univ_four, Fin.sum_univ_four]
  simpa only [intVec_apply] using h i

theorem examplePoint_mem_tile_12 {w : Fin (2 + 2) → ℝ} (hw : IsGenericDirection exampleMatrix w) :
    examplePoint ∈ tile exampleMatrix w ![0, -3, -1, 1]
      (powersetCard.ofCard (s := {1, 2}) (by decide)) :=
  mem_tile_of_strict_coords hw ![0, -3, -1, 1] (isUnit_det_fragmentMatrix_exampleMatrix _)
    (x := ![5 / 6, 1 / 2, 1 / 2, 5 / 6]) (fun i ↦ by fin_cases i <;> norm_num)
    (fragment_add_translate_eq_examplePoint fun i ↦ by
      simp only [fragmentMatrix_apply_split]; fin_cases i <;> simp <;> norm_num)

theorem examplePoint_mem_tile_13 {w : Fin (2 + 2) → ℝ} (hw : IsGenericDirection exampleMatrix w) :
    examplePoint ∈ tile exampleMatrix w ![0, -2, 0, 0]
      (powersetCard.ofCard (s := {1, 3}) (by decide)) :=
  mem_tile_of_strict_coords hw ![0, -2, 0, 0] (isUnit_det_fragmentMatrix_exampleMatrix _)
    (x := ![5 / 8, 3 / 4, 3 / 4, 1 / 2]) (fun i ↦ by fin_cases i <;> norm_num)
    (fragment_add_translate_eq_examplePoint fun i ↦ by
      simp only [fragmentMatrix_apply_split]; fin_cases i <;> simp <;> norm_num)

theorem examplePoint_mem_tile_23 {w : Fin (2 + 2) → ℝ} (hw : IsGenericDirection exampleMatrix w) :
    examplePoint ∈ tile exampleMatrix w ![0, -2, -1, 0]
      (powersetCard.ofCard (s := {2, 3}) (by decide)) :=
  mem_tile_of_strict_coords hw ![0, -2, -1, 0] (isUnit_det_fragmentMatrix_exampleMatrix _)
    (x := ![3 / 4, 1 / 2, 7 / 10, 4 / 5]) (fun i ↦ by fin_cases i <;> norm_num)
    (fragment_add_translate_eq_examplePoint fun i ↦ by
      simp only [fragmentMatrix_apply_split]; fin_cases i <;> simp <;> norm_num)

theorem inv_fragmentMatrix_exampleMatrix_12_apply_one (w : Fin (2 + 2) → ℝ) :
    ((fragmentMatrix (r := 2) (k := 2) exampleMatrix
      (powersetCard.ofCard (s := {1, 2}) (by decide)))⁻¹ *ᵥ w) 1 = (1 / 2) * w 0 + w 1 := by
  let v := ![-(1 / 2) * w 2 + (1 / 6) * w 3, (1 / 2) * w 0 + w 1, (1 / 2) * w 1, -(1 / 3) * w 3]
  have hmul : fragmentMatrix exampleMatrix (powersetCard.ofCard (s := {1, 2}) (by decide)) *ᵥ v =
      w := fragmentMatrix_mulVec_eq fun i ↦ by
    simp only [fragmentMatrix_apply_split]; fin_cases i <;> simp [v] <;> ring
  rw [nonsing_inv_mulVec_eq_of_mulVec_eq (isUnit_det_fragmentMatrix_exampleMatrix _) hmul]; rfl

theorem inv_fragmentMatrix_exampleMatrix_23_apply_three (w : Fin (2 + 2) → ℝ) :
    ((fragmentMatrix (r := 2) (k := 2) exampleMatrix
      (powersetCard.ofCard (s := {2, 3}) (by decide)))⁻¹ *ᵥ w) 3 =
      (1 / 5) * w 0 + (2 / 5) * w 1 := by
  let v := ![-(1 / 2) * w 2, -w 3, -(1 / 5) * w 0 + (1 / 10) * w 1, (1 / 5) * w 0 + (2 / 5) * w 1]
  have hmul : fragmentMatrix exampleMatrix (powersetCard.ofCard (s := {2, 3}) (by decide)) *ᵥ v =
      w := fragmentMatrix_mulVec_eq fun i ↦ by
    simp only [fragmentMatrix_apply_split]; fin_cases i <;> simp [v] <;> ring
  rw [nonsing_inv_mulVec_eq_of_mulVec_eq (isUnit_det_fragmentMatrix_exampleMatrix _) hmul]; rfl

theorem examplePoint_mem_tile_zero_12_iff {w : Fin (2 + 2) → ℝ}
    (hw : IsGenericDirection exampleMatrix w) :
    examplePoint ∈ tile exampleMatrix w 0 (powersetCard.ofCard (s := {1, 2}) (by decide)) ↔
      0 < (1 / 2) * w 0 + w 1 := by
  have hmul : fragmentMatrix exampleMatrix (powersetCard.ofCard (s := {1, 2}) (by decide)) *ᵥ
      ![1 / 6, 0, 1 / 2, 1 / 6] = examplePoint := fragmentMatrix_mulVec_eq fun i ↦ by
    simp only [fragmentMatrix_apply_split]; fin_cases i <;> simp <;> norm_num
  rw [mem_tile_zero_iff_coord_pos hw (isUnit_det_fragmentMatrix_exampleMatrix _) 1 rfl
    (fun i hi ↦ by fin_cases i <;> simp at hi ⊢ <;> norm_num) hmul,
    inv_fragmentMatrix_exampleMatrix_12_apply_one]

theorem examplePoint_mem_tile_zero_23_iff {w : Fin (2 + 2) → ℝ}
    (hw : IsGenericDirection exampleMatrix w) :
    examplePoint ∈ tile exampleMatrix w 0 (powersetCard.ofCard (s := {2, 3}) (by decide)) ↔
      0 < (1 / 5) * w 0 + (2 / 5) * w 1 := by
  have hmul : fragmentMatrix exampleMatrix (powersetCard.ofCard (s := {2, 3}) (by decide)) *ᵥ
      ![1 / 4, 1 / 2, 1 / 2, 0] = examplePoint := fragmentMatrix_mulVec_eq fun i ↦ by
    simp only [fragmentMatrix_apply_split]; fin_cases i <;> simp <;> norm_num
  rw [mem_tile_zero_iff_coord_pos hw (isUnit_det_fragmentMatrix_exampleMatrix _) 3 rfl
    (fun i hi ↦ by fin_cases i <;> simp at hi ⊢ <;> norm_num) hmul,
    inv_fragmentMatrix_exampleMatrix_23_apply_three]

theorem generic_exampleMatrix_boundary_dichotomy {w : Fin (2 + 2) → ℝ}
    (hw : IsGenericDirection exampleMatrix w) :
    (0 < (1 / 2) * w 0 + w 1 ∧ 0 < (1 / 5) * w 0 + (2 / 5) * w 1) ∨
      ((1 / 2) * w 0 + w 1 < 0 ∧ (1 / 5) * w 0 + (2 / 5) * w 1 < 0) := by
  let σ : Set.powersetCard (Fin (2 + 2)) 2 := powersetCard.ofCard (s := {1, 2}) (by decide)
  have hne := (isColGeneric_iff_inv_mulVec_ne_zero _
    (isUnit_det_fragmentMatrix_exampleMatrix σ) w).mp (hw.fragmentMatrix σ) 1
  rw [inv_fragmentMatrix_exampleMatrix_12_apply_one] at hne
  exact (lt_or_gt_of_ne hne).elim (fun hn ↦ Or.inr ⟨hn, by linarith⟩)
    (fun hp ↦ Or.inl ⟨hp, by linarith⟩)

private theorem diff_z_of_mem_tile_23 {w p : Fin (2 + 2) → ℝ}
    (hw : IsGenericDirection exampleMatrix w) {z₁ z₂ : Fin (2 + 2) → ℤ}
    (hz₁ : p ∈ tile exampleMatrix w z₁ (powersetCard.ofCard (s := {2, 3}) (by decide)))
    (hz₂ : p ∈ tile exampleMatrix w z₂ (powersetCard.ofCard (s := {2, 3}) (by decide))) :
    z₂ - z₁ = 0 ∨ z₂ - z₁ = ![0, 2, 1, 0] ∨ z₂ - z₁ = ![0, -2, -1, 0] := by
  let s23 : Set.powersetCard (Fin (2 + 2)) 2 := powersetCard.ofCard (s := {2, 3}) (by decide)
  let S := fragmentMatrix exampleMatrix s23
  have hS : IsUnit S.det := isUnit_det_fragmentMatrix_exampleMatrix s23
  have hgen : IsColGeneric S w := hw.fragmentMatrix s23
  rw [tile_def, halfOpenParallelepiped_eq_of_isUnit_det hgen hS] at hz₁ hz₂
  rcases hz₁ with ⟨_, ⟨x₁, hx₁, rfl⟩, hp₁⟩
  rcases hz₂ with ⟨_, ⟨x₂, hx₂, rfl⟩, hp₂⟩
  have hdiff_bounds : ∀ i : Fin (2 + 2), -1 < x₁ i - x₂ i ∧ x₁ i - x₂ i < 1 := fun i ↦ by
    have hc := (isColGeneric_iff_inv_mulVec_ne_zero S hS w).mp hgen i
    rcases lt_or_gt_of_ne hc with hneg | hpos
    · have h1 := (hx₁ i).1 hneg
      have h2 := (hx₂ i).1 hneg
      exact ⟨by linarith, by linarith⟩
    · have h1 := (hx₁ i).2 hpos
      have h2 := (hx₂ i).2 hpos
      exact ⟨by linarith, by linarith⟩
  let u := z₂ - z₁
  let v : Fin (2 + 2) → ℝ :=
    ![-(u 0 : ℝ) + (1 / 2) * (u 2 : ℝ) - (1 / 2) * (u 3 : ℝ),
      -(u 1 : ℝ) + 2 * (u 2 : ℝ) - 3 * (u 3 : ℝ),
      -(1 / 2) * (u 0 : ℝ) - (2 / 5) * (u 1 : ℝ) + (u 2 : ℝ),
      (u 0 : ℝ) + (2 / 5) * (u 1 : ℝ) + (u 3 : ℝ)]
  have hSv : S *ᵥ v = exampleMatrix *ᵥ intVec u := by
    refine fragmentMatrix_mulVec_eq fun i ↦ ?_
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    simp only [fragmentMatrix_apply_split, intVec_apply]
    fin_cases i <;> simp [s23, v] <;> ring
  have hSx : S *ᵥ (x₁ - x₂) = exampleMatrix *ᵥ intVec u := by
    rw [Matrix.mulVec_sub, intVec_sub, Matrix.mulVec_sub]
    ext i
    have hi₁ := congrFun hp₁ i
    have hi₂ := congrFun hp₂ i
    simp only [Pi.add_apply, Pi.sub_apply] at hi₁ hi₂ ⊢
    linarith
  have hxv : x₁ - x₂ = v := by
    rw [← nonsing_inv_mulVec_eq_of_mulVec_eq hS hSx, nonsing_inv_mulVec_eq_of_mulVec_eq hS hSv]
  have hb0 : -1 < v 0 ∧ v 0 < 1 := hxv ▸ hdiff_bounds 0
  have hb1 : -1 < v 1 ∧ v 1 < 1 := hxv ▸ hdiff_bounds 1
  have hb2 : -1 < v 2 ∧ v 2 < 1 := hxv ▸ hdiff_bounds 2
  have hb3 : -1 < v 3 ∧ v 3 < 1 := hxv ▸ hdiff_bounds 3
  dsimp only [v] at hb0 hb1 hb2 hb3
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hb0 hb1 hb2 hb3
  have h0 : (-2 : ℤ) < -2 * u 0 + u 2 - u 3 ∧ -2 * u 0 + u 2 - u 3 < 2 := by
    exact_mod_cast (⟨by push_cast; linarith, by push_cast; linarith⟩ :
      ((-2 : ℤ) : ℝ) < ((-2 * u 0 + u 2 - u 3 : ℤ) : ℝ) ∧
        ((-2 * u 0 + u 2 - u 3 : ℤ) : ℝ) < ((2 : ℤ) : ℝ))
  have h1 : (-1 : ℤ) < -u 1 + 2 * u 2 - 3 * u 3 ∧ -u 1 + 2 * u 2 - 3 * u 3 < 1 := by
    exact_mod_cast (⟨by push_cast; linarith, by push_cast; linarith⟩ :
      ((-1 : ℤ) : ℝ) < ((-u 1 + 2 * u 2 - 3 * u 3 : ℤ) : ℝ) ∧
        ((-u 1 + 2 * u 2 - 3 * u 3 : ℤ) : ℝ) < ((1 : ℤ) : ℝ))
  have h2 : (-10 : ℤ) < -5 * u 0 - 4 * u 1 + 10 * u 2 ∧ -5 * u 0 - 4 * u 1 + 10 * u 2 < 10 := by
    exact_mod_cast (⟨by push_cast; linarith, by push_cast; linarith⟩ :
      ((-10 : ℤ) : ℝ) < ((-5 * u 0 - 4 * u 1 + 10 * u 2 : ℤ) : ℝ) ∧
        ((-5 * u 0 - 4 * u 1 + 10 * u 2 : ℤ) : ℝ) < ((10 : ℤ) : ℝ))
  have h3 : (-10 : ℤ) < 10 * u 0 + 4 * u 1 + 10 * u 3 ∧ 10 * u 0 + 4 * u 1 + 10 * u 3 < 10 := by
    exact_mod_cast (⟨by push_cast; linarith, by push_cast; linarith⟩ :
      ((-10 : ℤ) : ℝ) < ((10 * u 0 + 4 * u 1 + 10 * u 3 : ℤ) : ℝ) ∧
        ((10 * u 0 + 4 * u 1 + 10 * u 3 : ℤ) : ℝ) < ((10 : ℤ) : ℝ))
  have hcomb1 : -23 ≤ u 2 - 29 * u 3 ∧ u 2 - 29 * u 3 ≤ 23 := by omega
  have hcomb2 : -13 ≤ 6 * u 2 + 11 * u 3 ∧ 6 * u 2 + 11 * u 3 ≤ 13 := by omega
  have hu3 : u 3 = 0 := by omega
  have hcases : (u 0 = 0 ∧ u 1 = 0 ∧ u 2 = 0 ∧ u 3 = 0) ∨
      (u 0 = 0 ∧ u 1 = 2 ∧ u 2 = 1 ∧ u 3 = 0) ∨
      (u 0 = 0 ∧ u 1 = -2 ∧ u 2 = -1 ∧ u 3 = 0) := by omega
  rcases hcases with ⟨c0, c1, c2, c3⟩ | ⟨c0, c1, c2, c3⟩ | ⟨c0, c1, c2, c3⟩
  · left; ext i; fin_cases i <;> simp [u, c0, c1, c2, c3]
  · right; left; ext i; fin_cases i <;> simp [u, c0, c1, c2, c3]
  · right; right; ext i; fin_cases i <;> simp [u, c0, c1, c2, c3]

/-- For every generic direction `w` and every point `p ∈ ℝ⁴`, at most two negative tiles for
`exampleMatrix` contain `p`. -/
theorem ncard_negTile_exampleMatrix_le_two {w : Fin (2 + 2) → ℝ}
    (hw : IsGenericDirection exampleMatrix w) (p : Fin (2 + 2) → ℝ) :
    {idx : NegTileIndex exampleMatrix | p ∈ negTile exampleMatrix w idx}.ncard ≤ 2 := by
  let S : Set (NegTileIndex exampleMatrix) :=
    {idx : NegTileIndex exampleMatrix | p ∈ negTile exampleMatrix w idx}
  rcases Set.eq_empty_or_nonempty S with hEmpty | ⟨idx₀, hidx₀⟩
  · change S.ncard ≤ 2; rw [hEmpty, Set.ncard_empty]; norm_num
  · let s23 : Set.powersetCard (Fin (2 + 2)) 2 := powersetCard.ofCard (s := {2, 3}) (by decide)
    have hs23_neg : (fragmentMatrix exampleMatrix s23).det < 0 := by
      rw [det_fragmentMatrix_exampleMatrix_23]; norm_num
    let v : Fin (2 + 2) → ℤ := ![0, 2, 1, 0]
    have hv_neg : (![0, -2, -1, 0] : Fin (2 + 2) → ℤ) = -v := by
      ext i; fin_cases i <;> decide
    have hidx₀_mem : p ∈ tile exampleMatrix w idx₀.1 s23 := by
      have hσ₀ := (det_fragmentMatrix_exampleMatrix_neg_iff idx₀.2.val).mp idx₀.2.prop
      simpa [S, negTile_def, hσ₀, s23] using hidx₀
    have hmem_cases : ∀ idx ∈ S,
        idx.1 = idx₀.1 ∨ idx.1 = idx₀.1 + v ∨ idx.1 = idx₀.1 - v := fun idx hidx ↦ by
      have hσ := (det_fragmentMatrix_exampleMatrix_neg_iff idx.2.val).mp idx.2.prop
      have hidx_mem : p ∈ tile exampleMatrix w idx.1 s23 := by
        simpa [S, negTile_def, hσ, s23] using hidx
      rcases diff_z_of_mem_tile_23 hw hidx₀_mem hidx_mem with h0 | h1 | h2
      · left; exact sub_eq_zero.mp h0
      · right; left; change idx.1 - idx₀.1 = v at h1; rw [← h1]; abel
      · right; right; rw [hv_neg] at h2; rw [← neg_neg v, ← h2]; abel
    by_cases hsub : p ∈ tile exampleMatrix w (idx₀.1 - v) s23
    · have hnot : p ∉ tile exampleMatrix w (idx₀.1 + v) s23 := fun hadd ↦ by
        rcases diff_z_of_mem_tile_23 hw hsub hadd with h0 | h1 | h2
        · have := congrFun h0 1; norm_num [v] at this
        · have := congrFun h1 1; norm_num [v] at this
        · have := congrFun h2 1; norm_num [v] at this
      have hsub_set : S ⊆ {idx₀, (idx₀.1 - v, ⟨s23, hs23_neg⟩)} := fun idx hidx ↦ by
        have hσ := (det_fragmentMatrix_exampleMatrix_neg_iff idx.2.val).mp idx.2.prop
        rcases hmem_cases idx hidx with h0 | h1 | h2
        · left; exact Prod.ext h0 (Subtype.ext (hσ.trans
            ((det_fragmentMatrix_exampleMatrix_neg_iff idx₀.2.val).mp idx₀.2.prop).symm))
        · exfalso; apply hnot
          simpa [S, negTile_def, hσ, s23, h1] using hidx
        · right; exact Prod.ext h2 (Subtype.ext hσ)
      exact (Set.ncard_le_ncard hsub_set).trans ((Set.ncard_insert_le _ _).trans (by simp))
    · have hsub_set : S ⊆ {idx₀, (idx₀.1 + v, ⟨s23, hs23_neg⟩)} := fun idx hidx ↦ by
        have hσ := (det_fragmentMatrix_exampleMatrix_neg_iff idx.2.val).mp idx.2.prop
        rcases hmem_cases idx hidx with h0 | h1 | h2
        · left; exact Prod.ext h0 (Subtype.ext (hσ.trans
            ((det_fragmentMatrix_exampleMatrix_neg_iff idx₀.2.val).mp idx₀.2.prop).symm))
        · right; exact Prod.ext h1 (Subtype.ext hσ)
        · exfalso; apply hsub
          simpa [S, negTile_def, hσ, s23, h2] using hidx
      exact (Set.ncard_le_ncard hsub_set).trans ((Set.ncard_insert_le _ _).trans (by simp))

private theorem tsum_supportInd_eq_ncard {α β : Type*} {T : α → Set β} {p : β}
    (hfin : {idx : α | p ∈ T idx}.Finite) :
    (∑' idx : α, supportInd (T idx) p) = ({idx : α | p ∈ T idx}.ncard : ℤ) := by
  classical
  let F : Finset α := hfin.toFinset
  have hF : ∀ idx ∉ F, supportInd (T idx) p = 0 := fun idx hnot ↦
    supportInd_of_notMem fun hp ↦ hnot (hfin.mem_toFinset.mpr hp)
  rw [tsum_eq_sum hF]
  have h1 : ∀ idx ∈ F, supportInd (T idx) p = 1 := fun idx hmem ↦
    supportInd_of_mem (hfin.mem_toFinset.mp hmem)
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one,
    Set.ncard_eq_toFinset_card _ hfin]

/-- Global `(1, 0) / (2, 1) / (3, 2)` tile multiplicity: for every
generic direction `w` and every point `p ∈ ℝ⁴`, `p` lies in `(1, 0)`, `(2, 1)`, or `(3, 2)`
positive and negative tiles for `exampleMatrix`. -/
theorem exampleMatrix_tile_multiplicity {w : Fin (2 + 2) → ℝ}
    (hw : IsGenericDirection exampleMatrix w) (p : Fin (2 + 2) → ℝ) :
    ({idx : PosTileIndex exampleMatrix | p ∈ posTile exampleMatrix w idx}.ncard = 1 ∧
      {idx : NegTileIndex exampleMatrix | p ∈ negTile exampleMatrix w idx}.ncard = 0) ∨
    ({idx : PosTileIndex exampleMatrix | p ∈ posTile exampleMatrix w idx}.ncard = 2 ∧
      {idx : NegTileIndex exampleMatrix | p ∈ negTile exampleMatrix w idx}.ncard = 1) ∨
    ({idx : PosTileIndex exampleMatrix | p ∈ posTile exampleMatrix w idx}.ncard = 3 ∧
      {idx : NegTileIndex exampleMatrix | p ∈ negTile exampleMatrix w idx}.ncard = 2) := by
  have hcount := signedTileCount_eq isUnit_det_exampleMatrix hw p
  rw [det_exampleMatrix, realSign_of_pos (by norm_num)] at hcount
  rw [signedTileCount_def,
    tsum_supportInd_eq_ncard (finite_posTile_containing w isUnit_det_exampleMatrix p),
    tsum_supportInd_eq_ncard (finite_negTile_containing w isUnit_det_exampleMatrix p)] at hcount
  have hle := ncard_negTile_exampleMatrix_le_two hw p
  omega

/-- Global `(1, 0) / (2, 1) / (3, 2)` indicator-sum multiplicity for
`exampleMatrix` and every generic direction `w`. -/
theorem exampleMatrix_tsum_multiplicity {w : Fin (2 + 2) → ℝ}
    (hw : IsGenericDirection exampleMatrix w) (p : Fin (2 + 2) → ℝ) :
    ((∑' idx : PosTileIndex exampleMatrix, supportInd (posTile exampleMatrix w idx) p) = 1 ∧
      (∑' idx : NegTileIndex exampleMatrix, supportInd (negTile exampleMatrix w idx) p) = 0) ∨
    ((∑' idx : PosTileIndex exampleMatrix, supportInd (posTile exampleMatrix w idx) p) = 2 ∧
      (∑' idx : NegTileIndex exampleMatrix, supportInd (negTile exampleMatrix w idx) p) = 1) ∨
    ((∑' idx : PosTileIndex exampleMatrix, supportInd (posTile exampleMatrix w idx) p) = 3 ∧
      (∑' idx : NegTileIndex exampleMatrix, supportInd (negTile exampleMatrix w idx) p) = 2) := by
  rw [tsum_supportInd_eq_ncard (finite_posTile_containing w isUnit_det_exampleMatrix p),
    tsum_supportInd_eq_ncard (finite_negTile_containing w isUnit_det_exampleMatrix p)]
  rcases exampleMatrix_tile_multiplicity hw p with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    simp [h1, h2]

private theorem examplePoint_notMem_tile_neg_other {w : Fin (2 + 2) → ℝ}
    (hw : IsGenericDirection exampleMatrix w) :
    examplePoint ∉ tile exampleMatrix w ![0, -4, -2, 0]
      (powersetCard.ofCard (s := {2, 3}) (by decide)) := by
  let s23 : Set.powersetCard (Fin (2 + 2)) 2 := powersetCard.ofCard (s := {2, 3}) (by decide)
  let S := fragmentMatrix exampleMatrix s23
  have hS : IsUnit S.det := isUnit_det_fragmentMatrix_exampleMatrix s23
  have hgen : IsColGeneric S w := hw.fragmentMatrix s23
  have hmul : S *ᵥ ![5 / 4, 1 / 2, 9 / 10, 8 / 5] + exampleMatrix *ᵥ intVec ![0, -4, -2, 0] =
      examplePoint := fragment_add_translate_eq_examplePoint fun i ↦ by
    simp only [fragmentMatrix_apply_split]; fin_cases i <;> simp [s23] <;> norm_num
  intro hmem
  rw [tile_def, halfOpenParallelepiped_eq_of_isUnit_det hgen hS] at hmem
  rcases hmem with ⟨_, ⟨x, hx, rfl⟩, hpx⟩
  have hx_eq : x = ![5 / 4, 1 / 2, 9 / 10, 8 / 5] := by
    have hdiff : S *ᵥ x = S *ᵥ ![5 / 4, 1 / 2, 9 / 10, 8 / 5] := by
      ext i
      have hi₁ := congrFun hpx i
      have hi₂ := congrFun hmul i
      simp only [Pi.add_apply] at hi₁ hi₂
      linarith
    rw [← nonsing_inv_mulVec_eq_of_mulVec_eq hS hdiff, nonsing_inv_mulVec_eq_of_mulVec_eq hS rfl]
  have hc0 := (isColGeneric_iff_inv_mulVec_ne_zero S hS w).mp hgen 0
  have hx0_le : x 0 ≤ 1 := (lt_or_gt_of_ne hc0).elim (fun hn ↦ ((hx 0).1 hn).2)
    (fun hp ↦ ((hx 0).2 hp).2.le)
  rw [hx_eq] at hx0_le
  norm_num at hx0_le

/-- Exact negative tile set containing `examplePoint` when `-2 * w 1 < w 0`. -/
theorem negTile_set_examplePoint_of_pos {w : Fin (2 + 2) → ℝ}
    (hw : IsGenericDirection exampleMatrix w) (hw0 : -2 * w 1 < w 0) :
    {idx : NegTileIndex exampleMatrix | examplePoint ∈ negTile exampleMatrix w idx} =
      {(![0, -2, -1, 0], ⟨powersetCard.ofCard (s := {2, 3}) (by decide),
          by rw [det_fragmentMatrix_exampleMatrix_23]; norm_num⟩),
        (0, ⟨powersetCard.ofCard (s := {2, 3}) (by decide),
          by rw [det_fragmentMatrix_exampleMatrix_23]; norm_num⟩)} := by
  let s23 : Set.powersetCard (Fin (2 + 2)) 2 := powersetCard.ofCard (s := {2, 3}) (by decide)
  ext idx; constructor
  · intro hmem
    have hσ := (det_fragmentMatrix_exampleMatrix_neg_iff idx.2.val).mp idx.2.prop
    have hmem_s23 : examplePoint ∈ tile exampleMatrix w idx.1 s23 := by
      simpa [negTile_def, hσ, s23] using hmem
    rcases diff_z_of_mem_tile_23 hw (examplePoint_mem_tile_23 hw) hmem_s23 with h0 | h1 | h2
    · left
      have hz : idx.1 = ![0, -2, -1, 0] := sub_eq_zero.mp h0
      exact Prod.ext hz (Subtype.ext hσ)
    · right
      have hz : idx.1 = 0 := by
        ext i; have hi := congrFun h1 i
        fin_cases i <;> simp at hi ⊢ <;> omega
      exact Prod.ext hz (Subtype.ext hσ)
    · exfalso
      have hz : idx.1 = ![0, -4, -2, 0] := by
        ext i; have hi := congrFun h2 i
        fin_cases i <;> simp at hi ⊢ <;> omega
      rw [hz] at hmem_s23
      exact examplePoint_notMem_tile_neg_other hw hmem_s23
  · rintro (rfl | rfl)
    · exact examplePoint_mem_tile_23 hw
    · exact (examplePoint_mem_tile_zero_23_iff hw).mpr (by linarith)

/-- Exact negative tile set containing `examplePoint` when `w 0 < -2 * w 1`. -/
theorem negTile_set_examplePoint_of_neg {w : Fin (2 + 2) → ℝ}
    (hw : IsGenericDirection exampleMatrix w) (hw0 : w 0 < -2 * w 1) :
    {idx : NegTileIndex exampleMatrix | examplePoint ∈ negTile exampleMatrix w idx} =
      {(![0, -2, -1, 0], ⟨powersetCard.ofCard (s := {2, 3}) (by decide),
        by rw [det_fragmentMatrix_exampleMatrix_23]; norm_num⟩)} := by
  let s23 : Set.powersetCard (Fin (2 + 2)) 2 := powersetCard.ofCard (s := {2, 3}) (by decide)
  ext idx; constructor
  · intro hmem
    have hσ := (det_fragmentMatrix_exampleMatrix_neg_iff idx.2.val).mp idx.2.prop
    have hmem_s23 : examplePoint ∈ tile exampleMatrix w idx.1 s23 := by
      simpa [negTile_def, hσ, s23] using hmem
    rcases diff_z_of_mem_tile_23 hw (examplePoint_mem_tile_23 hw) hmem_s23 with h0 | h1 | h2
    · have hz : idx.1 = ![0, -2, -1, 0] := sub_eq_zero.mp h0
      exact Prod.ext hz (Subtype.ext hσ)
    · exfalso
      have hz : idx.1 = 0 := by
        ext i; have hi := congrFun h1 i
        fin_cases i <;> simp at hi ⊢ <;> omega
      rw [hz] at hmem_s23
      have hpos := (examplePoint_mem_tile_zero_23_iff hw).mp hmem_s23
      linarith
    · exfalso
      have hz : idx.1 = ![0, -4, -2, 0] := by
        ext i; have hi := congrFun h2 i
        fin_cases i <;> simp at hi ⊢ <;> omega
      rw [hz] at hmem_s23
      exact examplePoint_notMem_tile_neg_other hw hmem_s23
  · rintro rfl
    exact examplePoint_mem_tile_23 hw

/-- Exact positive tile set containing `examplePoint` when `-2 * w 1 < w 0`. -/
theorem posTile_set_examplePoint_of_pos {w : Fin (2 + 2) → ℝ}
    (hw : IsGenericDirection exampleMatrix w) (hw0 : -2 * w 1 < w 0) :
    {idx : PosTileIndex exampleMatrix | examplePoint ∈ posTile exampleMatrix w idx} =
      {(![0, -3, -1, 1], ⟨powersetCard.ofCard (s := {1, 2}) (by decide),
          by rw [det_fragmentMatrix_exampleMatrix_12]; norm_num⟩),
        (![0, -2, 0, 0], ⟨powersetCard.ofCard (s := {1, 3}) (by decide),
          by rw [det_fragmentMatrix_exampleMatrix_13]; norm_num⟩),
        (0, ⟨powersetCard.ofCard (s := {1, 2}) (by decide),
          by rw [det_fragmentMatrix_exampleMatrix_12]; norm_num⟩)} := by
  let s12 : Set.powersetCard (Fin (2 + 2)) 2 := powersetCard.ofCard (s := {1, 2}) (by decide)
  let s13 : Set.powersetCard (Fin (2 + 2)) 2 := powersetCard.ofCard (s := {1, 3}) (by decide)
  let a : PosTileIndex exampleMatrix :=
    (![0, -3, -1, 1], ⟨s12, by rw [det_fragmentMatrix_exampleMatrix_12]; norm_num⟩)
  let b : PosTileIndex exampleMatrix :=
    (![0, -2, 0, 0], ⟨s13, by rw [det_fragmentMatrix_exampleMatrix_13]; norm_num⟩)
  let c : PosTileIndex exampleMatrix :=
    (0, ⟨s12, by rw [det_fragmentMatrix_exampleMatrix_12]; norm_num⟩)
  let LHS : Set (PosTileIndex exampleMatrix) :=
    {idx : PosTileIndex exampleMatrix | examplePoint ∈ posTile exampleMatrix w idx}
  let RHS : Set (PosTileIndex exampleMatrix) := {a, b, c}
  have hsub : RHS ⊆ LHS := by
    rintro idx (rfl | rfl | rfl)
    · exact examplePoint_mem_tile_12 hw
    · exact examplePoint_mem_tile_13 hw
    · exact (examplePoint_mem_tile_zero_12_iff hw).mpr (by linarith)
  have hneg_ncard :
      {idx : NegTileIndex exampleMatrix | examplePoint ∈ negTile exampleMatrix w idx}.ncard =
        2 := by
    rw [negTile_set_examplePoint_of_pos hw hw0, Set.ncard_pair]
    intro h; have := congrArg (fun x ↦ x.1 1) h; norm_num at this
  have hLHS_ncard : LHS.ncard = 3 := by
    rcases exampleMatrix_tile_multiplicity hw examplePoint with
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> dsimp only [LHS] <;> omega
  have hbc : b ≠ c := by
    intro h; have := congrArg (fun x ↦ x.2.val) h
    simp only [b, c, s12, s13, Subtype.ext_iff] at this
    exact (by decide : ({1, 3} : Finset (Fin (2 + 2))) ≠ {1, 2}) this
  have ha_mem : a ∉ ({b, c} : Set (PosTileIndex exampleMatrix)) := by
    rintro (h | h)
    · have := congrArg (fun x ↦ x.2.val) h
      simp only [a, b, s12, s13, Subtype.ext_iff] at this
      exact (by decide : ({1, 2} : Finset (Fin (2 + 2))) ≠ {1, 3}) this
    · have := congrArg (fun x ↦ x.1 1) h; norm_num [a, c] at this
  have hRHS_ncard : RHS.ncard = 3 := by
    change (insert a ({b, c} : Set (PosTileIndex exampleMatrix))).ncard = 3
    rw [Set.ncard_insert_of_notMem ha_mem, Set.ncard_pair hbc]
  exact (Set.eq_of_subset_of_ncard_le hsub (by rw [hLHS_ncard, hRHS_ncard])
    (finite_posTile_containing w isUnit_det_exampleMatrix examplePoint)).symm

/-- Exact positive tile set containing `examplePoint` when `w 0 < -2 * w 1`. -/
theorem posTile_set_examplePoint_of_neg {w : Fin (2 + 2) → ℝ}
    (hw : IsGenericDirection exampleMatrix w) (hw0 : w 0 < -2 * w 1) :
    {idx : PosTileIndex exampleMatrix | examplePoint ∈ posTile exampleMatrix w idx} =
      {(![0, -3, -1, 1], ⟨powersetCard.ofCard (s := {1, 2}) (by decide),
          by rw [det_fragmentMatrix_exampleMatrix_12]; norm_num⟩),
        (![0, -2, 0, 0], ⟨powersetCard.ofCard (s := {1, 3}) (by decide),
          by rw [det_fragmentMatrix_exampleMatrix_13]; norm_num⟩)} := by
  let s12 : Set.powersetCard (Fin (2 + 2)) 2 := powersetCard.ofCard (s := {1, 2}) (by decide)
  let s13 : Set.powersetCard (Fin (2 + 2)) 2 := powersetCard.ofCard (s := {1, 3}) (by decide)
  let a : PosTileIndex exampleMatrix :=
    (![0, -3, -1, 1], ⟨s12, by rw [det_fragmentMatrix_exampleMatrix_12]; norm_num⟩)
  let b : PosTileIndex exampleMatrix :=
    (![0, -2, 0, 0], ⟨s13, by rw [det_fragmentMatrix_exampleMatrix_13]; norm_num⟩)
  let LHS : Set (PosTileIndex exampleMatrix) :=
    {idx : PosTileIndex exampleMatrix | examplePoint ∈ posTile exampleMatrix w idx}
  let RHS : Set (PosTileIndex exampleMatrix) := {a, b}
  have hsub : RHS ⊆ LHS := by
    rintro idx (rfl | rfl)
    · exact examplePoint_mem_tile_12 hw
    · exact examplePoint_mem_tile_13 hw
  have hneg_ncard :
      {idx : NegTileIndex exampleMatrix | examplePoint ∈ negTile exampleMatrix w idx}.ncard =
        1 := by
    rw [negTile_set_examplePoint_of_neg hw hw0, Set.ncard_singleton]
  have hLHS_ncard : LHS.ncard = 2 := by
    rcases exampleMatrix_tile_multiplicity hw examplePoint with
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> dsimp only [LHS] <;> omega
  have hab : a ≠ b := by
    intro h; have := congrArg (fun x ↦ x.2.val) h
    simp only [a, b, s12, s13, Subtype.ext_iff] at this
    exact (by decide : ({1, 2} : Finset (Fin (2 + 2))) ≠ {1, 3}) this
  have hRHS_ncard : RHS.ncard = 2 := Set.ncard_pair hab
  exact (Set.eq_of_subset_of_ncard_le hsub (by rw [hLHS_ncard, hRHS_ncard])
    (finite_posTile_containing w isUnit_det_exampleMatrix examplePoint)).symm

/-- Exact `(3, 2) / (2, 1)` tile-count dichotomy for `examplePoint`
across all generic directions `w`. -/
theorem examplePoint_tile_counts_dichotomy {w : Fin (2 + 2) → ℝ}
    (hw : IsGenericDirection exampleMatrix w) :
    (-2 * w 1 < w 0 →
      {idx : PosTileIndex exampleMatrix | examplePoint ∈ posTile exampleMatrix w idx}.ncard = 3 ∧
      {idx : NegTileIndex exampleMatrix | examplePoint ∈ negTile exampleMatrix w idx}.ncard = 2) ∧
    (w 0 < -2 * w 1 →
      {idx : PosTileIndex exampleMatrix | examplePoint ∈ posTile exampleMatrix w idx}.ncard = 2 ∧
      {idx : NegTileIndex exampleMatrix | examplePoint ∈ negTile exampleMatrix w idx}.ncard = 1) ∧
    (-2 * w 1 < w 0 ∨ w 0 < -2 * w 1) := by
  refine ⟨fun hw0 ↦ ⟨?_, ?_⟩, fun hw0 ↦ ⟨?_, ?_⟩, ?_⟩
  · rw [posTile_set_examplePoint_of_pos hw hw0]
    have hbc :
        ((![0, -2, 0, 0], ⟨powersetCard.ofCard (s := {1, 3}) (by decide),
            by rw [det_fragmentMatrix_exampleMatrix_13]; norm_num⟩) :
          PosTileIndex exampleMatrix) ≠
        (0, ⟨powersetCard.ofCard (s := {1, 2}) (by decide),
          by rw [det_fragmentMatrix_exampleMatrix_12]; norm_num⟩) := by
      intro h; have := congrArg (fun x ↦ x.2.val) h
      simp only [Subtype.ext_iff] at this
      exact (by decide : ({1, 3} : Finset (Fin (2 + 2))) ≠ {1, 2}) this
    have ha :
        ((![0, -3, -1, 1], ⟨powersetCard.ofCard (s := {1, 2}) (by decide),
            by rw [det_fragmentMatrix_exampleMatrix_12]; norm_num⟩) :
          PosTileIndex exampleMatrix) ∉
        ({(![0, -2, 0, 0], ⟨powersetCard.ofCard (s := {1, 3}) (by decide),
            by rw [det_fragmentMatrix_exampleMatrix_13]; norm_num⟩),
          (0, ⟨powersetCard.ofCard (s := {1, 2}) (by decide),
            by rw [det_fragmentMatrix_exampleMatrix_12]; norm_num⟩)} :
          Set (PosTileIndex exampleMatrix)) := by
      rintro (h | h)
      · have := congrArg (fun x ↦ x.2.val) h
        simp only [Subtype.ext_iff] at this
        exact (by decide : ({1, 2} : Finset (Fin (2 + 2))) ≠ {1, 3}) this
      · have := congrArg (fun x ↦ x.1 1) h; norm_num at this
    rw [Set.ncard_insert_of_notMem ha, Set.ncard_pair hbc]
  · rw [negTile_set_examplePoint_of_pos hw hw0, Set.ncard_pair]
    intro h; have := congrArg (fun x ↦ x.1 1) h; norm_num at this
  · rw [posTile_set_examplePoint_of_neg hw hw0, Set.ncard_pair]
    intro h; have := congrArg (fun x ↦ x.2.val) h
    simp only [Subtype.ext_iff] at this
    exact (by decide : ({1, 2} : Finset (Fin (2 + 2))) ≠ {1, 3}) this
  · rw [negTile_set_examplePoint_of_neg hw hw0, Set.ncard_singleton]
  · rcases generic_exampleMatrix_boundary_dichotomy hw with ⟨hp, _⟩ | ⟨hn, _⟩
    · left; linarith
    · right; linarith

/-! ### 4. Up/Down Facet Projections and Integer Slice Periodicity Witness -/

private theorem complTau_exampleMatrix_one_info :
    let hr : 0 < 2 := by decide
    let τ : Set.powersetCard (Fin (2 + 2)) (2 - 1) := powersetCard.ofCard (s := {1}) (by decide)
    (complTau hr τ).val.orderEmbOfFin (complTau hr τ).prop 0 = 0 ∧
    (complTau hr τ).val.orderEmbOfFin (complTau hr τ).prop 1 = 2 ∧
    (complTau hr τ).val.orderEmbOfFin (complTau hr τ).prop 2 = 3 ∧
    insertTau hr τ ((complTau hr τ).val.orderEmbOfFin (complTau hr τ).prop 0)
      (Finset.orderEmbOfFin_mem _ _ 0) = powersetCard.ofCard (s := {0, 1}) (by decide) ∧
    insertTau hr τ ((complTau hr τ).val.orderEmbOfFin (complTau hr τ).prop 1)
      (Finset.orderEmbOfFin_mem _ _ 1) = powersetCard.ofCard (s := {1, 2}) (by decide) ∧
    insertTau hr τ ((complTau hr τ).val.orderEmbOfFin (complTau hr τ).prop 2)
      (Finset.orderEmbOfFin_mem _ _ 2) = powersetCard.ofCard (s := {1, 3}) (by decide) := by
  let hr : 0 < 2 := by decide
  let τ : Set.powersetCard (Fin (2 + 2)) (2 - 1) := powersetCard.ofCard (s := {1}) (by decide)
  have hc : (complTau hr τ).val = ({0, 2, 3} : Finset (Fin (2 + 2))) := by decide
  have hprop : ({0, 2, 3} : Finset (Fin (2 + 2))).card = 2 + 1 := by decide
  obtain ⟨h0, h1, h2⟩ := orderEmbOfFin_triple_apply (u := (0 : Fin (2 + 2))) (v := 2) (t := 3)
    (by decide) (by decide) hprop
  have he0 := (orderEmbOfFin_congr_set hc (complTau hr τ).prop hprop 0).trans h0
  have he1 := (orderEmbOfFin_congr_set hc (complTau hr τ).prop hprop 1).trans h1
  have he2 := (orderEmbOfFin_congr_set hc (complTau hr τ).prop hprop 2).trans h2
  exact ⟨he0, he1, he2, Subtype.ext (by rw [val_insertTau, he0]; decide),
    Subtype.ext (by rw [val_insertTau, he1]; decide),
    Subtype.ext (by rw [val_insertTau, he2]; decide)⟩

theorem botSubmatrix_complTau_exampleMatrix_one :
    botSubmatrix (r := 2) (k := 2) exampleMatrix
        (complTau (by decide) (powersetCard.ofCard (s := {1}) (by decide))) =
      Matrix.of ![![-2, 1, -1], ![0, 2, -3]] := by
  obtain ⟨he0, he1, he2, _, _, _⟩ := complTau_exampleMatrix_one_info
  let hr : 0 < 2 := by decide
  let τ : Set.powersetCard (Fin (2 + 2)) (2 - 1) := powersetCard.ofCard (s := {1}) (by decide)
  ext i b; change -exampleMatrix (Fin.natAdd 2 i) ((complTau hr τ).val.orderEmbOfFin _ b) = _
  fin_cases i <;> fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    [rw [he0]; rw [he1]; rw [he2]; rw [he0]; rw [he1]; rw [he2]] <;> simp

theorem tauKernelVec_exampleMatrix_one :
    tauKernelVec (r := 2) (k := 2) (by decide) exampleMatrix exampleDirection
        (powersetCard.ofCard (s := {1}) (by decide)) = ![2, 12, 8] := by
  obtain ⟨he0, he1, he2, hi0, hi1, hi2⟩ := complTau_exampleMatrix_one_info
  obtain ⟨hv01, _, _, hv12, hv13, _⟩ := inv_fragmentMatrix_exampleDirection_eq
  let hr : 0 < 2 := by decide
  let τ : Set.powersetCard (Fin (2 + 2)) (2 - 1) := powersetCard.ofCard (s := {1}) (by decide)
  ext b; fin_cases b <;>
    [change tauKernelVec hr _ _ τ 0 = 2; change tauKernelVec hr _ _ τ 1 = 12;
     change tauKernelVec hr _ _ τ 2 = 8] <;>
    rw [tauKernelVec_apply, tauKernelEntry_def]
  · rw [hi0, he0, det_fragmentMatrix_exampleMatrix_01, lambdaVec_apply, hv01]; norm_num
  · rw [hi1, he1, det_fragmentMatrix_exampleMatrix_12, lambdaVec_apply, hv12]; norm_num
  · rw [hi2, he2, det_fragmentMatrix_exampleMatrix_13, lambdaVec_apply, hv13]; norm_num

theorem botSubmatrix_mulVec_tauKernelVec_exampleMatrix_one :
    botSubmatrix (r := 2) (k := 2) exampleMatrix
        (complTau (by decide) (powersetCard.ofCard (s := {1}) (by decide))) *ᵥ
      ![2, 12, 8] = 0 := by
  rw [← tauKernelVec_exampleMatrix_one]
  exact botSubmatrix_mulVec_tauKernelVec_eq_zero (by decide) exampleMatrix exampleDirection _
    fun _ _ ↦ isUnit_det_fragmentMatrix_exampleMatrix _

private theorem univ_image_tau_exampleMatrix_one (c : Fin (2 + 1) → Fin 2) (s : Fin 2)
    (hc : ∀ b, c b = s) :
    let hr : 0 < 2 := by decide
    let τ : Set.powersetCard (Fin (2 + 2)) (2 - 1) := powersetCard.ofCard (s := {1}) (by decide)
    ((Finset.univ : Finset (Fin (2 + 1))).image fun b ↦
      let j := (complTau hr τ).val.orderEmbOfFin (complTau hr τ).prop b
      tildeFacet 0 (insertTau hr τ j (Finset.orderEmbOfFin_mem _ _ b)) j (c b)) =
      {tildeFacet 0 (powersetCard.ofCard (s := {0, 1}) (by decide)) 0 s,
       tildeFacet 0 (powersetCard.ofCard (s := {1, 2}) (by decide)) 2 s,
       tildeFacet 0 (powersetCard.ofCard (s := {1, 3}) (by decide)) 3 s} := by
  obtain ⟨he0, he1, he2, hi0, hi1, hi2⟩ := complTau_exampleMatrix_one_info
  let hr : 0 < 2 := by decide
  let τ : Set.powersetCard (Fin (2 + 2)) (2 - 1) := powersetCard.ofCard (s := {1}) (by decide)
  let g : Fin (2 + 1) → FacetIndex 2 2 := fun b ↦
    let j := (complTau hr τ).val.orderEmbOfFin (complTau hr τ).prop b
    tildeFacet 0 (insertTau hr τ j (Finset.orderEmbOfFin_mem _ _ b)) j (c b)
  have hg0 : g 0 = tildeFacet 0 (powersetCard.ofCard (s := {0, 1}) (by decide)) 0 s := by
    dsimp only [g]; rw [hi0, he0, hc 0]
  have hg1 : g 1 = tildeFacet 0 (powersetCard.ofCard (s := {1, 2}) (by decide)) 2 s := by
    dsimp only [g]; rw [hi1, he1, hc 1]
  have hg2 : g 2 = tildeFacet 0 (powersetCard.ofCard (s := {1, 3}) (by decide)) 3 s := by
    dsimp only [g]; rw [hi2, he2, hc 2]
  change (Finset.univ : Finset (Fin (2 + 1))).image g = _
  rw [show (Finset.univ : Finset (Fin (2 + 1))) = {0, 1, 2} by decide, Finset.image_insert,
    Finset.image_insert, Finset.image_singleton, hg0, hg1, hg2]

theorem facetGroupTauUp_exampleMatrix_one :
    facetGroupTauUp (r := 2) (k := 2) (by decide) exampleMatrix exampleDirection 0
        (powersetCard.ofCard (s := {1}) (by decide)) =
      {tildeFacet 0 (powersetCard.ofCard (s := {0, 1}) (by decide)) 0 0,
       tildeFacet 0 (powersetCard.ofCard (s := {1, 2}) (by decide)) 2 0,
       tildeFacet 0 (powersetCard.ofCard (s := {1, 3}) (by decide)) 3 0} := by
  rw [facetGroupTauUp_eq_image_fin (by decide) isGenericDirection_exampleMatrix 0 _
    (fun _ _ ↦ isUnit_det_fragmentMatrix_exampleMatrix _)]
  exact univ_image_tau_exampleMatrix_one _ 0 fun b ↦ by
    rw [tauKernelVec_exampleMatrix_one]; fin_cases b <;> norm_num

theorem facetGroupTauDown_exampleMatrix_one :
    facetGroupTauDown (r := 2) (k := 2) (by decide) exampleMatrix exampleDirection 0
        (powersetCard.ofCard (s := {1}) (by decide)) =
      {tildeFacet 0 (powersetCard.ofCard (s := {0, 1}) (by decide)) 0 1,
       tildeFacet 0 (powersetCard.ofCard (s := {1, 2}) (by decide)) 2 1,
       tildeFacet 0 (powersetCard.ofCard (s := {1, 3}) (by decide)) 3 1} := by
  rw [facetGroupTauDown_eq_image_fin (by decide) isGenericDirection_exampleMatrix 0 _
    (fun _ _ ↦ isUnit_det_fragmentMatrix_exampleMatrix _)]
  exact univ_image_tau_exampleMatrix_one _ 1 fun b ↦ by
    rw [tauKernelVec_exampleMatrix_one]; fin_cases b <;> norm_num

/-- Integer top block $C_{[4]}(M) \in \mathbb{Z}^{2 \times 4}$ of `exampleMatrix`. -/
def exampleTopInt : Matrix (Fin 2) (Fin (2 + 2)) ℤ := Matrix.of ![![3, 2, -4, 1], ![1, 0, 2, 2]]
theorem exampleTopInt_def :
    exampleTopInt = Matrix.of ![![(3 : ℤ), 2, -4, 1], ![1, 0, 2, 2]] := rfl
@[simp] theorem exampleTopInt_apply (i : Fin 2) (j : Fin (2 + 2)) :
    exampleTopInt i j = ![![(3 : ℤ), 2, -4, 1], ![1, 0, 2, 2]] i j := rfl

/-- Integer negated bottom block $\overline{C}_{[4]}(M) \in \mathbb{Z}^{2 \times 4}$ of
`exampleMatrix`. -/
def exampleBotInt : Matrix (Fin 2) (Fin (2 + 2)) ℤ :=
  Matrix.of ![![-2, 0, 1, -1], ![0, -1, 2, -3]]
theorem exampleBotInt_def :
    exampleBotInt = Matrix.of ![![(-2 : ℤ), 0, 1, -1], ![0, -1, 2, -3]] := rfl
@[simp] theorem exampleBotInt_apply (i : Fin 2) (j : Fin (2 + 2)) :
    exampleBotInt i j = ![![(-2 : ℤ), 0, 1, -1], ![0, -1, 2, -3]] i j := rfl
theorem topSubmatrix_exampleMatrix_univ_eq :
    topSubmatrix (r := 2) (k := 2) exampleMatrix (univCard 4) =
      exampleTopInt.map (Int.cast : ℤ → ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [orderEmbOfFin_univ_apply]
theorem botSubmatrix_exampleMatrix_univ_eq :
    botSubmatrix (r := 2) (k := 2) exampleMatrix (univCard 4) =
      exampleBotInt.map (Int.cast : ℤ → ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [orderEmbOfFin_univ_apply]
theorem minorGcd_exampleBotInt : exampleBotInt.minorGcd = 1 := by
  let s12 : Set.powersetCard (Fin (2 + 2)) 2 := powersetCard.ofCard (s := {1, 2}) (by decide)
  have hprop : ({1, 2} : Finset (Fin (2 + 2))).card = 2 := by decide
  obtain ⟨h0, h1⟩ := orderEmbOfFin_pair_apply (u := (1 : Fin (2 + 2))) (v := 2) (by decide) hprop
  have hdet :
      (exampleBotInt.submatrix id (s12.val.orderEmbOfFin s12.prop).toEmbedding).det = 1 := by
    rw [Matrix.det_fin_two]; simp only [Matrix.submatrix_apply, id_eq, RelEmbedding.coe_toEmbedding,
      (orderEmbOfFin_congr_set rfl s12.prop hprop 0).trans h0,
      (orderEmbOfFin_congr_set rfl s12.prop hprop 1).trans h1]; decide
  exact Int.eq_one_of_dvd_one (Matrix.minorGcd_nonneg exampleBotInt)
    (hdet ▸ Matrix.minorGcd_dvd exampleBotInt (s12.val.orderEmbOfFin s12.prop).toEmbedding)

/-- Joint intended-domain instantiation of `exists_slice_periodic_decomposition_int` on the
four-dimensional running example `exampleMatrix` with generic direction `exampleDirection`. -/
theorem exampleMatrix_slice_periodic_decomposition_int :
    ∃ B : Matrix (Fin 2) (Fin 2) ℤ,
      IsUnit (B.map (Int.cast : ℤ → ℝ)).det ∧
      ∀ σ : Set.powersetCard (Fin (2 + 2)) 2,
        let m := ((exampleBotInt.submatrix id
          ((complFragment σ).val.orderEmbOfFin (complFragment σ).prop)).det).natAbs
        ∃ (x : Fin m → Fin 2 → ℤ)
          (e : {z : Fin (2 + 2) → ℤ // botSubmatrix exampleMatrix (univCard 4) *ᵥ intVec z ∈
            halfOpenParallelepiped (botSubmatrix exampleMatrix (complFragment σ))
              (wLast exampleDirection)} ≃ Fin m × (Fin 2 → ℤ)),
          (∀ z, sliceFirst (tile exampleMatrix exampleDirection z.val σ) =
            (· + (intVec (x (e z).1) + (B.map (Int.cast : ℤ → ℝ)) *ᵥ intVec (e z).2)) ''
              halfOpenParallelepiped (topSubmatrix exampleMatrix σ) (wFirst exampleDirection)) ∧
          (∀ z : Fin (2 + 2) → ℤ, botSubmatrix exampleMatrix (univCard 4) *ᵥ intVec z ∉
              halfOpenParallelepiped (botSubmatrix exampleMatrix (complFragment σ))
                (wLast exampleDirection) →
            sliceFirst (tile exampleMatrix exampleDirection z σ) = ∅) ∧
          (∀ p : Fin 2 → ℝ, (∑' z : Fin (2 + 2) → ℤ,
              supportInd (sliceFirst (tile exampleMatrix exampleDirection z σ)) p) =
            ∑ i : Fin m, ∑' u : Fin 2 → ℤ, supportInd ((· + (intVec (x i) +
              (B.map (Int.cast : ℤ → ℝ)) *ᵥ intVec u)) ''
              halfOpenParallelepiped (topSubmatrix exampleMatrix σ)
                (wFirst exampleDirection)) p) :=
  exists_slice_periodic_decomposition_int (by decide) (by decide)
    isUnit_det_exampleMatrix isGenericDirection_exampleMatrix
    exampleTopInt topSubmatrix_exampleMatrix_univ_eq
    exampleBotInt botSubmatrix_exampleMatrix_univ_eq minorGcd_exampleBotInt

/-- Joint intended-domain instantiation of `traditional_tiling_of_det_fragmentMatrix_nonneg` on
`posFragmentsMatrix`. -/
theorem traditional_tiling_posFragmentsMatrix :
    (⋃ idx : (Fin (1 + 1) → ℤ) × Set.powersetCard (Fin (1 + 1)) 1,
      tile (r := 1) (k := 1) posFragmentsMatrix ![1, 1] idx.1 idx.2) = Set.univ ∧
      Pairwise (Disjoint on fun idx : (Fin (1 + 1) → ℤ) × Set.powersetCard (Fin (1 + 1)) 1 ↦
        tile (r := 1) (k := 1) posFragmentsMatrix ![1, 1] idx.1 idx.2) :=
  traditional_tiling_of_det_fragmentMatrix_nonneg isUnit_det_posFragmentsMatrix
    isGenericDirection_posFragmentsMatrix
    (fun σ ↦ (det_fragmentMatrix_posFragmentsMatrix_pos σ).le)

/-- Joint intended-domain instantiation of `signedTileCount_eq` on the
four-dimensional running example `exampleMatrix` and `exampleDirection`. -/
theorem signedTileCount_exampleMatrix (p : Fin (2 + 2) → ℝ) :
    signedTileCount (r := 2) (k := 2) exampleMatrix exampleDirection p = 1 := by
  rw [signedTileCount_eq isUnit_det_exampleMatrix isGenericDirection_exampleMatrix p,
    det_exampleMatrix, realSign_of_pos (by norm_num)]
  norm_num

/-- Joint intended-domain instantiation of `signedTileCountSlice_eq`
on the four-dimensional running example `exampleMatrix` and `exampleDirection`. -/
theorem signedTileCountSlice_exampleMatrix (p : Fin 2 → ℝ) :
    signedTileCountSlice (r := 2) (k := 2) exampleMatrix exampleDirection p = 1 := by
  rw [signedTileCountSlice_eq isUnit_det_exampleMatrix isGenericDirection_exampleMatrix p,
    det_exampleMatrix, realSign_of_pos (by norm_num)]
  norm_num

end Papers.arxiv_2307_07900
