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

public import Papers.arxiv_2307_07900.PathConstancy
public import Papers.arxiv_2307_07900.SlicePeriodicity

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact
import Papers.arxiv_2307_07900.AverageWeight

/-!
# Main Theorem, Vandermonde Perturbation, Traditional Tilings, and Slices

This module formalizes in Lean under standard Lean axioms the unconditional headline results of
Joseph Doolittle and Alex McDonough, *Fragmenting any Parallelepiped into a Signed Tiling*
(`arXiv:2307.07900`), removing the fragment-invertibility hypothesis from `PathConstancy.lean`
and extending to all dimensions `r, k : ℕ`:

1. **Vandermonde perturbation (`0 < r`, `0 < k`)**: perturbing any invertible matrix `M` along
   `vandermondePerturbMatrix r k` yields a convergent sequence `Mseq n → M` of invertible matrices
   whose determinants preserve the sign of `M.det` and whose fragment matrices `S_σ(Mseq n)` are
   all invertible.
2. **Good-point stability and unconditional main theorem**: avoiding a measure-zero bad set of
   tile frontiers and degenerate zonotope translates inside a ball of local constancy from
   `exists_ball_signedTileCount_eq`, tile membership stabilizes along `Mseq n`, deducing
   `signedTileCount M w p = (-1)^k * realSign M.det` for all `r, k : ℕ`
   (handling `r = 0` and `k = 0` directly via lattice tiling).
3. **Constancy, direction independence, crossing invariance, traditional tilings, and slices**:
   `signedTileCount_constant`, `signedTileCount_indep_of_direction`,
   `signedTileCount_add_smul_eq` (extending `\label{thm:1pointconstant}`),
   `traditional_tiling_of_det_fragmentMatrix_nonneg` and
   `traditional_tiling_of_det_fragmentMatrix_nonpos`, and
   `signedTileCountSlice` / `signedTileCountSlice_eq`.

## Main declarations

* `Papers.arxiv_2307_07900.signedTileCount_eq`, `signedTileCount_constant`,
  `signedTileCount_indep_of_direction`, `signedTileCount_add_smul_eq`
* `Papers.arxiv_2307_07900.tsum_supportInd_tile_eq_one_of_det_fragmentMatrix_nonneg`,
  `traditional_tiling_of_det_fragmentMatrix_nonneg`,
  `tsum_supportInd_tile_eq_one_of_det_fragmentMatrix_nonpos`,
  `traditional_tiling_of_det_fragmentMatrix_nonpos`
* `Papers.arxiv_2307_07900.signedTileCountSlice`, `signedTileCountSlice_def`,
  `signedTileCountSlice_eq_signedTileCount`, `signedTileCountSlice_eq`

## Source correspondence

* Section 3.2 ->
  `signedTileCount_eq`, `tsum_supportInd_tile_eq_one_of_det_fragmentMatrix_nonneg`,
  `traditional_tiling_of_det_fragmentMatrix_nonneg`,
  `tsum_supportInd_tile_eq_one_of_det_fragmentMatrix_nonpos`,
  `traditional_tiling_of_det_fragmentMatrix_nonpos`
* Section 5.5 (`\label{thm:1pointconstant}` unconditional) -> `signedTileCount_add_smul_eq`
* Section 6 ->
  `signedTileCount_constant`, `signedTileCount_indep_of_direction`, `signedTileCount_eq`
* Section 7 ->
  `signedTileCountSlice`, `signedTileCountSlice_eq_signedTileCount`, `signedTileCountSlice_eq`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_07900

open Function Matrix MeasureTheory Set

/-! ### 1. Vandermonde Perturbation -/

private def vandermondePerturbMatrix (r k : ℕ) : Matrix (Fin (r + k)) (Fin (r + k)) ℝ :=
  Matrix.of fun row j ↦
    Fin.addCases (fun a : Fin r ↦ (((j : ℕ) : ℝ) + 1) ^ (a : ℕ))
      (fun b : Fin k ↦ -((((j : ℕ) : ℝ) + 1) ^ (b : ℕ))) row

private theorem topSubmatrix_vandermondePerturbMatrix (r k : ℕ)
    (σ : Set.powersetCard (Fin (r + k)) r) :
    topSubmatrix (vandermondePerturbMatrix r k) σ =
      (Matrix.vandermonde fun a : Fin r ↦
        (((σ.val.orderEmbOfFin σ.prop a : Fin (r + k)) : ℕ) : ℝ) + 1)ᵀ := by
  ext row col
  simp [topSubmatrix_apply, vandermondePerturbMatrix, Matrix.vandermonde_apply]

private theorem botSubmatrix_vandermondePerturbMatrix (r k : ℕ)
    (σ : Set.powersetCard (Fin (r + k)) r) :
    botSubmatrix (vandermondePerturbMatrix r k) (complFragment σ) =
      (Matrix.vandermonde fun b : Fin k ↦
        ((((complFragment σ).val.orderEmbOfFin (complFragment σ).prop b : Fin (r + k)) : ℕ) :
          ℝ) + 1)ᵀ := by
  ext row col
  simp [botSubmatrix_apply, vandermondePerturbMatrix, Matrix.vandermonde_apply]

private theorem isUnit_det_fragmentMatrix_vandermondePerturbMatrix (r k : ℕ)
    (σ : Set.powersetCard (Fin (r + k)) r) :
    IsUnit (fragmentMatrix (vandermondePerturbMatrix r k) σ).det := by
  rw [isUnit_det_fragmentMatrix_iff, topSubmatrix_vandermondePerturbMatrix,
    botSubmatrix_vandermondePerturbMatrix]
  constructor
  · rw [isUnit_iff_ne_zero, Matrix.det_transpose, Matrix.det_vandermonde_ne_zero_iff]
    intro a₁ a₂ ha
    exact (σ.val.orderEmbOfFin σ.prop).injective
      (Fin.val_injective (Nat.cast_injective (add_right_cancel ha)))
  · rw [isUnit_iff_ne_zero, Matrix.det_transpose, Matrix.det_vandermonde_ne_zero_iff]
    intro b₁ b₂ hb
    exact ((complFragment σ).val.orderEmbOfFin (complFragment σ).prop).injective
      (Fin.val_injective (Nat.cast_injective (add_right_cancel hb)))

private theorem fragmentMatrix_add {r k : ℕ}
    (M N : Matrix (Fin (r + k)) (Fin (r + k)) ℝ)
    (σ : Set.powersetCard (Fin (r + k)) r) :
    fragmentMatrix (M + N) σ = fragmentMatrix M σ + fragmentMatrix N σ := by
  ext row col
  by_cases hcol : col ∈ σ.val
  · simp only [fragmentMatrix_apply, hcol, ↓reduceIte, Matrix.add_apply]
    refine Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) row
  · simp only [fragmentMatrix_apply, hcol, ↓reduceIte, Matrix.add_apply]
    refine Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp; ring) row

private theorem fragmentMatrix_smul {r k : ℕ} (c : ℝ)
    (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ)
    (σ : Set.powersetCard (Fin (r + k)) r) :
    fragmentMatrix (c • M) σ = c • fragmentMatrix M σ := by
  ext row col
  by_cases hcol : col ∈ σ.val <;>
  · simp only [fragmentMatrix_apply, hcol, ↓reduceIte, Matrix.smul_apply, smul_eq_mul]
    refine Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) row

private theorem exists_tendsto_isUnit_det_fragmentMatrix {r k : ℕ}
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} (hM : IsUnit M.det) :
    ∃ Mseq : ℕ → Matrix (Fin (r + k)) (Fin (r + k)) ℝ,
      Filter.Tendsto Mseq Filter.atTop (nhds M) ∧
      (∀ n, IsUnit (Mseq n).det ∧ realSign (Mseq n).det = realSign M.det) ∧
      (∀ n σ, IsUnit (fragmentMatrix (Mseq n) σ).det) := by
  let V := vandermondePerturbMatrix r k
  let poly : Set.powersetCard (Fin (r + k)) r → Polynomial ℝ := fun σ ↦
    ((Polynomial.X : Polynomial ℝ) • (fragmentMatrix M σ).map Polynomial.C +
      (fragmentMatrix V σ).map Polynomial.C).det
  have hpoly_eval : ∀ σ (t : ℝ),
      (poly σ).eval t = (t • fragmentMatrix M σ + fragmentMatrix V σ).det := fun σ t ↦ by
    change Polynomial.evalRingHom t (poly σ) = _
    dsimp only [poly]
    rw [RingHom.map_det]
    congr 1; ext i j
    by_cases hcol : j ∈ σ.val <;>
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, RingHom.mapMatrix_apply,
        Matrix.map_apply, Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_C, fragmentMatrix_apply, hcol, ↓reduceIte]
  have hpoly_ne : ∀ σ, poly σ ≠ 0 := fun σ h0 ↦ by
    have hval := hpoly_eval σ 0
    rw [h0, Polynomial.eval_zero, zero_smul, zero_add] at hval
    exact (isUnit_det_fragmentMatrix_vandermondePerturbMatrix r k σ).ne_zero hval.symm
  let R_roots : ℝ :=
    1 + ∑ σ : Set.powersetCard (Fin (r + k)) r, ∑ x ∈ (poly σ).roots.toFinset, |x|
  have hR_roots_pos : 0 < R_roots := by
    have hsum0 : 0 ≤ ∑ σ : Set.powersetCard (Fin (r + k)) r,
        ∑ x ∈ (poly σ).roots.toFinset, |x| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  have hpoly_nz : ∀ σ (t : ℝ), R_roots ≤ t →
      (t • fragmentMatrix M σ + fragmentMatrix V σ).det ≠ 0 := fun σ t ht hev ↦ by
    rw [← hpoly_eval σ t] at hev
    have hmem : t ∈ (poly σ).roots.toFinset :=
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hpoly_ne σ)).mpr hev)
    have hle1 : |t| ≤ ∑ x ∈ (poly σ).roots.toFinset, |x| :=
      Finset.single_le_sum (f := fun x ↦ |x|) (fun _ _ ↦ abs_nonneg _) hmem
    have hle2 : (∑ x ∈ (poly σ).roots.toFinset, |x|) ≤
        ∑ σ' : Set.powersetCard (Fin (r + k)) r, ∑ x ∈ (poly σ').roots.toFinset, |x| :=
      Finset.single_le_sum (f := fun σ' ↦ ∑ x ∈ (poly σ').roots.toFinset, |x|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ σ)
    linarith [le_abs_self t]
  have hex_delta : ∃ δ : ℝ, 0 < δ ∧
      ∀ ε : ℝ, |ε| < δ → IsUnit (M + ε • V).det ∧ realSign (M + ε • V).det = realSign M.det := by
    have hcont : Continuous (fun ε : ℝ ↦ (M + ε • V).det) :=
      (continuous_const.add (continuous_id.smul continuous_const)).matrix_det
    have htend : Filter.Tendsto (fun ε : ℝ ↦ (M + ε • V).det) (nhds 0) (nhds M.det) := by
      simpa using hcont.tendsto 0
    rcases lt_or_gt_of_ne hM.ne_zero with hsgn | hsgn
    · obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (htend (isOpen_Iio.mem_nhds hsgn))
      refine ⟨δ, hδ, fun ε hε ↦ ?_⟩
      have hlt : (M + ε • V).det < 0 := hball (by simpa [Metric.mem_ball, Real.dist_eq] using hε)
      exact ⟨Ne.isUnit hlt.ne, by rw [realSign_of_neg hlt, realSign_of_neg hsgn]⟩
    · obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (htend (isOpen_Ioi.mem_nhds hsgn))
      refine ⟨δ, hδ, fun ε hε ↦ ?_⟩
      have hgt : 0 < (M + ε • V).det := hball (by simpa [Metric.mem_ball, Real.dist_eq] using hε)
      exact ⟨Ne.isUnit hgt.ne', by rw [realSign_of_pos hgt, realSign_of_pos hsgn]⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := hex_delta
  let R : ℝ := max R_roots (1 / δ + 1)
  have hR_pos : 0 < R := lt_of_lt_of_le hR_roots_pos (le_max_left _ _)
  let ε : ℕ → ℝ := fun n ↦ 1 / (R + (n : ℝ))
  let Mseq : ℕ → Matrix (Fin (r + k)) (Fin (r + k)) ℝ := fun n ↦ M + ε n • V
  refine ⟨Mseq, ?_, fun n ↦ ?_, fun n σ ↦ ?_⟩
  · have hε_tend : Filter.Tendsto ε Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_left Filter.atTop R tendsto_natCast_atTop_atTop)
    have hlim : Filter.Tendsto (fun n ↦ M + ε n • V) Filter.atTop (nhds (M + (0 : ℝ) • V)) :=
      (tendsto_const_nhds (x := M)).add (hε_tend.smul (tendsto_const_nhds (x := V)))
    simpa [Mseq] using hlim
  · have ht_pos : 0 < R + (n : ℝ) := by linarith [hR_pos, Nat.cast_nonneg (α := ℝ) n]
    have ht_gt : 1 / δ < R + (n : ℝ) := by
      linarith [le_max_right R_roots (1 / δ + 1), Nat.cast_nonneg (α := ℝ) n]
    refine hδ (ε n) ?_
    rw [abs_of_pos (one_div_pos.mpr ht_pos), one_div_lt ht_pos hδ_pos]
    exact ht_gt
  · have ht_pos : 0 < R + (n : ℝ) := by linarith [hR_pos, Nat.cast_nonneg (α := ℝ) n]
    have ht_ge : R_roots ≤ R + (n : ℝ) := by
      linarith [le_max_left R_roots (1 / δ + 1), Nat.cast_nonneg (α := ℝ) n]
    have heq : fragmentMatrix (Mseq n) σ =
        ε n • ((R + (n : ℝ)) • fragmentMatrix M σ + fragmentMatrix V σ) := by
      rw [fragmentMatrix_add, fragmentMatrix_smul, smul_add, smul_smul,
        one_div_mul_cancel ht_pos.ne', one_smul]
    rw [heq, Matrix.det_smul, Fintype.card_fin, isUnit_iff_ne_zero]
    exact mul_ne_zero (pow_ne_zero _ (one_div_ne_zero ht_pos.ne')) (hpoly_nz σ _ ht_ge)

/-! ### 2. Good-Point Perturbation Stability and Unconditional Main Theorem -/

private theorem mulVec_nonsing_inv_self {d : ℕ} (N : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ)
    (hN : IsUnit N.det) : N *ᵥ (N⁻¹ *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv N hN, Matrix.one_mulVec]

private theorem nonsing_inv_mulVec_self {d : ℕ} (N : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ)
    (hN : IsUnit N.det) : N⁻¹ *ᵥ (N *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul N hN, Matrix.one_mulVec]

private theorem continuous_fragmentMatrix {r k : ℕ} (σ : Set.powersetCard (Fin (r + k)) r) :
    Continuous (fun N : Matrix (Fin (r + k)) (Fin (r + k)) ℝ ↦ fragmentMatrix N σ) := by
  refine continuous_matrix fun row col ↦ ?_
  by_cases hcol : col ∈ σ.val
  · simp only [fragmentMatrix_apply, hcol, ↓reduceIte]
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) row
    · simp only [colTopPad_castAdd]; exact continuous_id.matrix_elem _ _
    · simp only [colTopPad_natAdd]; exact continuous_const
  · simp only [fragmentMatrix_apply, hcol, ↓reduceIte]
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) row
    · simp only [colBotPad_castAdd]; exact continuous_const
    · simp only [colBotPad_natAdd]; exact (continuous_id.matrix_elem _ _).neg

private theorem volume_closure_facetSet_eq_zero {r k : ℕ}
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    (hw : IsGenericDirection M w) (f : FacetIndex r k)
    (hσ : IsUnit (fragmentMatrix M f.σ).det) :
    volume (closure (facetSet M w f)) = 0 := by
  let ℓ : (Fin (r + k) → ℝ) →ₗ[ℝ] ℝ :=
    (LinearMap.proj f.j).comp (fragmentMatrix M f.σ)⁻¹.mulVecLin
  have hℓ : ℓ ≠ 0 := fun h0 ↦ by
    have hv := LinearMap.congr_fun h0 (fragmentMatrix M f.σ *ᵥ Pi.single f.j (1 : ℝ))
    simp only [ℓ, LinearMap.comp_apply, LinearMap.proj_apply, Matrix.mulVecLin_apply,
      LinearMap.zero_apply] at hv
    rw [nonsing_inv_mulVec_self _ _ hσ, Pi.single_eq_same] at hv
    exact one_ne_zero hv
  let p₀ : Fin (r + k) → ℝ :=
    M *ᵥ intVec f.z + (f.s.val : ℝ) • (fragmentMatrix M f.σ).col f.j
  let S : AffineSubspace ℝ (Fin (r + k) → ℝ) := AffineSubspace.mk' p₀ (LinearMap.ker ℓ)
  have hp₀ : ℓ p₀ = ℓ (M *ᵥ intVec f.z) + (f.s.val : ℝ) := by
    have hcol : ℓ ((fragmentMatrix M f.σ).col f.j) = 1 := by
      simp only [ℓ, LinearMap.comp_apply, LinearMap.proj_apply, Matrix.mulVecLin_apply,
        ← Matrix.mulVec_single_one, nonsing_inv_mulVec_self _ _ hσ, Pi.single_eq_same]
    simp [p₀, map_add, map_smul, smul_eq_mul, hcol]
  have hS_ne : S ≠ ⊤ := fun htop ↦ by
    obtain ⟨v, hv⟩ : ∃ v, ℓ v ≠ 0 := by
      by_contra hall; push Not at hall; exact hℓ (LinearMap.ext hall)
    have hmem : p₀ + v ∈ S := by rw [htop]; trivial
    rw [AffineSubspace.mem_mk', LinearMap.mem_ker, vsub_eq_sub, add_sub_cancel_left] at hmem
    exact hv hmem
  have hsub : closure (facetSet M w f) ⊆ (S : Set (Fin (r + k) → ℝ)) := by
    rintro x hx; rw [closure_facetSet hw hσ] at hx; obtain ⟨y, hy, rfl⟩ := hx
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', LinearMap.mem_ker, vsub_eq_sub, map_sub,
      map_add, hp₀]
    have hyj : ℓ (fragmentMatrix M f.σ *ᵥ y) = (f.s.val : ℝ) := by
      simp only [ℓ, LinearMap.comp_apply, LinearMap.proj_apply, Matrix.mulVecLin_apply,
        nonsing_inv_mulVec_self _ _ hσ]
      exact hy.1
    rw [hyj]; ring
  exact measure_mono_null hsub (Measure.addHaar_affineSubspace volume S hS_ne)

private theorem volume_frontier_tile_eq_zero {r k : ℕ}
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    (hw : IsGenericDirection M w) (z : Fin (r + k) → ℤ)
    {σ : Set.powersetCard (Fin (r + k)) r} (hσ : IsUnit (fragmentMatrix M σ).det) :
    volume (frontier (tile M w z σ)) = 0 := by
  rw [frontier_tile hw z hσ]
  exact measure_iUnion_null fun j ↦
    measure_iUnion_null fun s ↦ volume_closure_facetSet_eq_zero hw ⟨z, σ, j, s⟩ hσ

private theorem volume_translate_closedZonotope_eq_zero {r k : ℕ} (hr : 0 < r)
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    (hw : IsGenericDirection M w) (z : Fin (r + k) → ℤ)
    {σ : Set.powersetCard (Fin (r + k)) r} (hσ : ¬ IsUnit (fragmentMatrix M σ).det) :
    volume ((· + M *ᵥ intVec z) '' closedZonotope (fragmentMatrix M σ)) = 0 := by
  let S : AffineSubspace ℝ (Fin (r + k) → ℝ) :=
    AffineSubspace.mk' (M *ᵥ intVec z) (LinearMap.range (fragmentMatrix M σ).mulVecLin)
  have hS_ne : S ≠ ⊤ := fun htop ↦ by
    have hmem : M *ᵥ intVec z + w ∈ S := by rw [htop]; trivial
    rw [AffineSubspace.mem_mk', vsub_eq_sub, add_sub_cancel_left] at hmem
    exact notMem_range_mulVecLin_of_isColGeneric (by omega) (hw.fragmentMatrix σ) hσ hmem
  have hsub : (· + M *ᵥ intVec z) '' closedZonotope (fragmentMatrix M σ) ⊆
      (S : Set (Fin (r + k) → ℝ)) := by
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨y, _, rfl⟩ := (mem_closedZonotope_iff _ _).mp hq
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, add_sub_cancel_right]
    exact ⟨y, rfl⟩
  exact measure_mono_null hsub (Measure.addHaar_affineSubspace volume S hS_ne)

private theorem exists_matrix_entry_bound {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {Aseq : ℕ → Matrix (Fin d) (Fin d) ℝ} (hA : Filter.Tendsto Aseq Filter.atTop (nhds A)) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ i j, |A i j| ≤ B) ∧ (∀ n i j, |Aseq n i j| ≤ B) := by
  have hev : ∀ᶠ n in Filter.atTop, ∀ p : Fin d × Fin d, |Aseq n p.1 p.2 - A p.1 p.2| < 1 :=
    Filter.eventually_all.mpr fun p ↦ by
      simpa [Metric.mem_ball, Real.dist_eq] using
        ((continuous_id.matrix_elem p.1 p.2).tendsto A |>.comp hA)
          (Metric.ball_mem_nhds (A p.1 p.2) one_pos)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  let S₁ : ℝ := ∑ p : Fin d × Fin d, (|A p.1 p.2| + 1)
  let S₂ : ℝ := ∑ q ∈ Finset.range N₀ ×ˢ (Finset.univ : Finset (Fin d × Fin d)),
    |Aseq q.1 q.2.1 q.2.2|
  have hS₁0 : 0 ≤ S₁ := Finset.sum_nonneg fun _ _ ↦ add_nonneg (abs_nonneg _) zero_le_one
  have hS₂0 : 0 ≤ S₂ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hle₁ : ∀ i j, |A i j| + 1 ≤ S₁ := fun i j ↦
    Finset.single_le_sum (f := fun p : Fin d × Fin d ↦ |A p.1 p.2| + 1)
      (fun _ _ ↦ add_nonneg (abs_nonneg _) zero_le_one) (Finset.mem_univ (i, j))
  refine ⟨S₁ + S₂, add_nonneg hS₁0 hS₂0, fun i j ↦ by linarith [hle₁ i j, hS₂0], fun n i j ↦ ?_⟩
  by_cases hn : n < N₀
  · have hle₂ : |Aseq n i j| ≤ S₂ := Finset.single_le_sum
      (f := fun q : ℕ × Fin d × Fin d ↦ |Aseq q.1 q.2.1 q.2.2|) (a := (n, (i, j)))
      (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hn, Finset.mem_univ (i, j)⟩)
    linarith [hS₁0]
  · have htri : |Aseq n i j| ≤ |Aseq n i j - A i j| + |A i j| := by
      simpa [sub_add_cancel] using abs_add_le (Aseq n i j - A i j) (A i j)
    linarith [hN₀ n (not_lt.mp hn) (i, j), hle₁ i j, hS₂0]

private theorem abs_mulVec_le {d : ℕ} {N : Matrix (Fin d) (Fin d) ℝ} {v : Fin d → ℝ}
    {B₁ B₂ : ℝ} (hB₁ : 0 ≤ B₁) (hN : ∀ i j, |N i j| ≤ B₁) (hv : ∀ j, |v j| ≤ B₂) (i : Fin d) :
    |(N *ᵥ v) i| ≤ (d : ℝ) * B₁ * B₂ := calc
  |∑ j : Fin d, N i j * v j| ≤ ∑ j : Fin d, |N i j * v j| := Finset.abs_sum_le_sum_abs _ _
  _ = ∑ j : Fin d, |N i j| * |v j| := Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
  _ ≤ ∑ _ : Fin d, B₁ * B₂ := Finset.sum_le_sum fun j _ ↦
      mul_le_mul (hN i j) (hv j) (abs_nonneg _) hB₁
  _ = (d : ℝ) * B₁ * B₂ := by simp [mul_assoc]

private theorem exists_uniform_lattice_bound {r k : ℕ}
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} (hM : IsUnit M.det)
    {Mseq : ℕ → Matrix (Fin (r + k)) (Fin (r + k)) ℝ}
    (hMseq : Filter.Tendsto Mseq Filter.atTop (nhds M))
    (hMseq_det : ∀ n, IsUnit (Mseq n).det) (x : Fin (r + k) → ℝ) :
    ∃ Z₀ : Finset (Fin (r + k) → ℤ),
      (∀ σ z, x ∈ (· + M *ᵥ intVec z) '' closedZonotope (fragmentMatrix M σ) → z ∈ Z₀) ∧
      (∀ n σ z,
        x ∈ (· + Mseq n *ᵥ intVec z) '' closedZonotope (fragmentMatrix (Mseq n) σ) → z ∈ Z₀) := by
  have hMinv_tend : Filter.Tendsto (fun n ↦ (Mseq n)⁻¹) Filter.atTop (nhds M⁻¹) :=
    (continuousAt_matrix_inv M (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hM.ne_zero))
      |>.tendsto.comp hMseq
  obtain ⟨B_M, hB_M0, hB_M1, hB_M2⟩ := exists_matrix_entry_bound hMseq
  obtain ⟨B_I, hB_I0, hB_I1, hB_I2⟩ := exists_matrix_entry_bound hMinv_tend
  let B_rhs : ℝ := (∑ m : Fin (r + k), |x m|) + (r + k : ℝ) * B_M
  let K : ℤ := ⌈(r + k : ℝ) * B_I * B_rhs⌉
  let Z₀ : Finset (Fin (r + k) → ℤ) :=
    Fintype.piFinset fun _ : Fin (r + k) ↦ Finset.Icc (-K) K
  have hbound : ∀ (N : Matrix (Fin (r + k)) (Fin (r + k)) ℝ), IsUnit N.det →
      (∀ row col, |N row col| ≤ B_M) → (∀ row col, |N⁻¹ row col| ≤ B_I) →
      ∀ σ z, x ∈ (· + N *ᵥ intVec z) '' closedZonotope (fragmentMatrix N σ) → z ∈ Z₀ := by
    intro N hN hNM hNI σ z ⟨q, hq, hux⟩
    obtain ⟨u, hu, rfl⟩ := (mem_closedZonotope_iff _ _).mp hq
    have hz_eq : intVec z = N⁻¹ *ᵥ (x - fragmentMatrix N σ *ᵥ u) := by
      rw [← eq_sub_of_add_eq' hux, nonsing_inv_mulVec_self N _ hN]
    have hfrag_le : ∀ row col, |fragmentMatrix N σ row col| ≤ B_M := fun row col ↦ by
      by_cases hcol : col ∈ σ.val <;> simp only [fragmentMatrix_apply, hcol, ↓reduceIte]
      · exact Fin.addCases (fun a ↦ by simpa using hNM (Fin.castAdd k a) col)
          (fun _ ↦ by simpa using hB_M0) row
      · exact Fin.addCases (fun _ ↦ by simpa using hB_M0)
          (fun b ↦ by simpa [abs_neg] using hNM (Fin.natAdd r b) col) row
    have hrhs_le : ∀ row, |(x - fragmentMatrix N σ *ᵥ u) row| ≤ B_rhs := fun row ↦ by
      have hfu : |(fragmentMatrix N σ *ᵥ u) row| ≤ (r + k : ℝ) * B_M := by
        simpa [Nat.cast_add, mul_one] using abs_mulVec_le hB_M0 hfrag_le
          (fun col ↦ abs_le.mpr ⟨by linarith [(hu col).1], (hu col).2⟩) row
      exact (abs_sub _ _).trans (add_le_add (Finset.single_le_sum (f := fun m ↦ |x m|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ row)) hfu)
    refine Fintype.mem_piFinset.mpr fun i ↦ ?_
    have hzi : |(z i : ℝ)| ≤ (r + k : ℝ) * B_I * B_rhs := by
      have hval : (z i : ℝ) = (N⁻¹ *ᵥ (x - fragmentMatrix N σ *ᵥ u)) i := congrFun hz_eq i
      rw [hval]
      simpa [Nat.cast_add] using abs_mulVec_le hB_I0 hNI hrhs_le i
    have hbd : (-K : ℝ) ≤ (z i : ℝ) ∧ (z i : ℝ) ≤ K := abs_le.mp (le_trans hzi (Int.le_ceil _))
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hbd.1, by exact_mod_cast hbd.2⟩
  exact ⟨Z₀, hbound M hM hB_M1 hB_I1, fun n ↦ hbound (Mseq n) (hMseq_det n) (hB_M2 n) (hB_I2 n)⟩

private theorem eventually_notMem_closedZonotope_of_notMem {r k : ℕ}
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ}
    {Mseq : ℕ → Matrix (Fin (r + k)) (Fin (r + k)) ℝ}
    (hMseq : Filter.Tendsto Mseq Filter.atTop (nhds M))
    (z : Fin (r + k) → ℤ) (σ : Set.powersetCard (Fin (r + k)) r) {x : Fin (r + k) → ℝ}
    (hx : x ∉ (· + M *ᵥ intVec z) '' closedZonotope (fragmentMatrix M σ)) :
    ∀ᶠ n in Filter.atTop,
      x ∉ (· + Mseq n *ᵥ intVec z) '' closedZonotope (fragmentMatrix (Mseq n) σ) := by
  by_contra hfreq
  rw [Filter.not_eventually] at hfreq
  obtain ⟨φ, hφ_mono, hφ⟩ := Filter.extraction_of_frequently_atTop hfreq
  have hchoose : ∀ m, ∃ u : Fin (r + k) → ℝ, u ∈ Set.Icc (0 : Fin (r + k) → ℝ) 1 ∧
      fragmentMatrix (Mseq (φ m)) σ *ᵥ u + Mseq (φ m) *ᵥ intVec z = x := fun m ↦ by
    obtain ⟨q, hq, hux⟩ := not_not.mp (hφ m)
    obtain ⟨u, hu, rfl⟩ := (mem_closedZonotope_iff _ _).mp hq
    exact ⟨u, Set.mem_Icc.mpr ⟨fun i ↦ (hu i).1, fun i ↦ (hu i).2⟩, hux⟩
  choose u hu_Icc hu_eq using hchoose
  have hcomp : IsCompact (Set.Icc (0 : Fin (r + k) → ℝ) 1) := by
    rw [show Set.Icc (0 : Fin (r + k) → ℝ) 1 = Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1 from by
      ext y; simp [Set.mem_Icc, Pi.le_def]]
    exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨u₀, hu₀_Icc, ψ, hψ_mono, hu_tend⟩ := hcomp.isSeqCompact hu_Icc
  have hsub_tend : Filter.Tendsto (fun m ↦ Mseq (φ (ψ m))) Filter.atTop (nhds M) :=
    hMseq.comp (hφ_mono.comp hψ_mono).tendsto_atTop
  have hfrag_tend : Filter.Tendsto (fun m ↦ fragmentMatrix (Mseq (φ (ψ m))) σ)
      Filter.atTop (nhds (fragmentMatrix M σ)) :=
    (continuous_fragmentMatrix σ).tendsto M |>.comp hsub_tend
  have hmul_tend : Filter.Tendsto
      (fun m ↦ fragmentMatrix (Mseq (φ (ψ m))) σ *ᵥ u (ψ m) + Mseq (φ (ψ m)) *ᵥ intVec z)
      Filter.atTop (nhds (fragmentMatrix M σ *ᵥ u₀ + M *ᵥ intVec z)) :=
    ((continuous_fst.matrix_mulVec continuous_snd).tendsto (fragmentMatrix M σ, u₀) |>.comp
      (hfrag_tend.prodMk_nhds hu_tend)).add
      ((continuous_fst.matrix_mulVec continuous_snd).tendsto (M, intVec z) |>.comp
        (hsub_tend.prodMk_nhds tendsto_const_nhds))
  have hx_tend : Filter.Tendsto
      (fun m ↦ fragmentMatrix (Mseq (φ (ψ m))) σ *ᵥ u (ψ m) + Mseq (φ (ψ m)) *ᵥ intVec z)
      Filter.atTop (nhds x) := by simp_rw [hu_eq]; exact tendsto_const_nhds
  exact hx ⟨fragmentMatrix M σ *ᵥ u₀,
    (mem_closedZonotope_iff _ _).mpr
      ⟨u₀, fun i ↦ ⟨(Set.mem_Icc.mp hu₀_Icc).1 i, (Set.mem_Icc.mp hu₀_Icc).2 i⟩, rfl⟩,
    tendsto_nhds_unique hmul_tend hx_tend⟩

private theorem eventually_term_eq_of_good {r k : ℕ}
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    (hw : IsGenericDirection M w)
    {Mseq : ℕ → Matrix (Fin (r + k)) (Fin (r + k)) ℝ}
    (hMseq : Filter.Tendsto Mseq Filter.atTop (nhds M))
    (hfrag_seq : ∀ n σ, IsUnit (fragmentMatrix (Mseq n) σ).det)
    {x : Fin (r + k) → ℝ} (z : Fin (r + k) → ℤ) (σ : Set.powersetCard (Fin (r + k)) r)
    (hx_fr : IsUnit (fragmentMatrix M σ).det → x ∉ frontier (tile M w z σ))
    (hx_sing : ¬ IsUnit (fragmentMatrix M σ).det →
      x ∉ (· + M *ᵥ intVec z) '' closedZonotope (fragmentMatrix M σ)) :
    ∀ᶠ n in Filter.atTop, ∀ w' : Fin (r + k) → ℝ, IsGenericDirection (Mseq n) w' →
      realSign (fragmentMatrix (Mseq n) σ).det * supportInd (tile (Mseq n) w' z σ) x =
        realSign (fragmentMatrix M σ).det * supportInd (tile M w z σ) x := by
  by_cases hmem : x ∈ (· + M *ᵥ intVec z) '' closedZonotope (fragmentMatrix M σ)
  · have hσ : IsUnit (fragmentMatrix M σ).det := by by_contra hnot; exact hx_sing hnot hmem
    have hx_not_fr : x ∉ frontier (tile M w z σ) := hx_fr hσ
    obtain ⟨q, hq, hux⟩ := hmem
    obtain ⟨u, hu_Icc, rfl⟩ := (mem_closedZonotope_iff _ _).mp hq
    have hu_eq : u = (fragmentMatrix M σ)⁻¹ *ᵥ
        (fragmentMatrix M σ *ᵥ u + M *ᵥ intVec z - M *ᵥ intVec z) := by
      rw [add_sub_cancel_right, nonsing_inv_mulVec_self _ u hσ]
    have hu_open : ∀ j : Fin (r + k), 0 < u j ∧ u j < 1 := fun j ↦ by
      have hj0 : u j ≠ 0 := fun h0 ↦ hx_not_fr <| by
        rw [frontier_tile hw z hσ]; refine Set.mem_iUnion₂.mpr ⟨j, 0, ?_⟩
        rw [closure_facetSet (f := ⟨z, σ, j, 0⟩) hw hσ]
        exact ⟨u, ⟨by simp [h0], fun i _ ↦ hu_Icc i⟩, hux⟩
      have hj1 : u j ≠ 1 := fun h1 ↦ hx_not_fr <| by
        rw [frontier_tile hw z hσ]; refine Set.mem_iUnion₂.mpr ⟨j, 1, ?_⟩
        rw [closure_facetSet (f := ⟨z, σ, j, 1⟩) hw hσ]
        exact ⟨u, ⟨by simp [h1], fun i _ ↦ hu_Icc i⟩, hux⟩
      exact ⟨lt_of_le_of_ne (hu_Icc j).1 hj0.symm, lt_of_le_of_ne (hu_Icc j).2 hj1⟩
    have hx_in_tile : fragmentMatrix M σ *ᵥ u + M *ᵥ intVec z ∈ tile M w z σ := by
      rw [tile_def, halfOpenParallelepiped_eq_of_isUnit_det (hw.fragmentMatrix σ) hσ,
        Set.image_image]
      exact ⟨u, fun i ↦ ⟨fun _ ↦ ⟨(hu_open i).1, le_of_lt (hu_open i).2⟩,
        fun _ ↦ ⟨le_of_lt (hu_open i).1, (hu_open i).2⟩⟩, rfl⟩
    have hfrag_tend : Filter.Tendsto (fun n ↦ fragmentMatrix (Mseq n) σ)
        Filter.atTop (nhds (fragmentMatrix M σ)) :=
      (continuous_fragmentMatrix σ).tendsto M |>.comp hMseq
    have hfrag_inv_tend : Filter.Tendsto (fun n ↦ (fragmentMatrix (Mseq n) σ)⁻¹)
        Filter.atTop (nhds (fragmentMatrix M σ)⁻¹) :=
      (continuousAt_matrix_inv (fragmentMatrix M σ) (by
        rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hσ.ne_zero)).tendsto.comp hfrag_tend
    let x₀ := fragmentMatrix M σ *ᵥ u + M *ᵥ intVec z
    let u_seq : ℕ → Fin (r + k) → ℝ := fun n ↦
      (fragmentMatrix (Mseq n) σ)⁻¹ *ᵥ (x₀ - Mseq n *ᵥ intVec z)
    have hu_seq_tend : Filter.Tendsto u_seq Filter.atTop (nhds u) := by
      have hdiff_tend := (tendsto_const_nhds (x := x₀)).sub
        ((continuous_fst.matrix_mulVec continuous_snd).tendsto (M, intVec z) |>.comp
          (hMseq.prodMk_nhds tendsto_const_nhds))
      have hmul_tend := (continuous_fst.matrix_mulVec continuous_snd).tendsto
        ((fragmentMatrix M σ)⁻¹, x₀ - M *ᵥ intVec z) |>.comp
        (hfrag_inv_tend.prodMk_nhds hdiff_tend)
      rwa [← hu_eq] at hmul_tend
    have hu_seq_open : ∀ᶠ n in Filter.atTop, ∀ j : Fin (r + k), 0 < u_seq n j ∧ u_seq n j < 1 :=
      Filter.eventually_all.mpr fun j ↦
        ((continuous_apply j).tendsto u |>.comp hu_seq_tend) (isOpen_Ioo.mem_nhds (hu_open j))
    have hdet_tend : Filter.Tendsto (fun n ↦ (fragmentMatrix (Mseq n) σ).det)
        Filter.atTop (nhds (fragmentMatrix M σ).det) :=
      (continuous_id.matrix_det).tendsto (fragmentMatrix M σ) |>.comp hfrag_tend
    have hdet_sign : ∀ᶠ n in Filter.atTop,
        realSign (fragmentMatrix (Mseq n) σ).det = realSign (fragmentMatrix M σ).det := by
      rcases lt_or_gt_of_ne hσ.ne_zero with hneg | hpos
      · exact (hdet_tend.eventually (isOpen_Iio.mem_nhds hneg)).mono fun n hn ↦ by
          rw [realSign_of_neg hn, realSign_of_neg hneg]
      · exact (hdet_tend.eventually (isOpen_Ioi.mem_nhds hpos)).mono fun n hn ↦ by
          rw [realSign_of_pos hn, realSign_of_pos hpos]
    filter_upwards [hu_seq_open, hdet_sign] with n hn_open hn_sign w' hw'
    have hx_in_n : x₀ ∈ tile (Mseq n) w' z σ := by
      rw [tile_def,
        halfOpenParallelepiped_eq_of_isUnit_det (hw'.fragmentMatrix σ) (hfrag_seq n σ),
        Set.image_image]
      refine ⟨u_seq n, fun i ↦ ⟨fun _ ↦ ⟨(hn_open i).1, le_of_lt (hn_open i).2⟩,
        fun _ ↦ ⟨le_of_lt (hn_open i).1, (hn_open i).2⟩⟩, ?_⟩
      dsimp only [u_seq]; rw [mulVec_nonsing_inv_self _ _ (hfrag_seq n σ), sub_add_cancel]
    rw [hn_sign, ← hux, supportInd_of_mem hx_in_n, supportInd_of_mem hx_in_tile]
  · have hx_not_tile : x ∉ tile M w z σ := fun hmem_tile ↦
      hmem (Set.image_mono (halfOpenParallelepiped_subset_closedZonotope _ w) hmem_tile)
    refine (eventually_notMem_closedZonotope_of_notMem hMseq z σ hmem).mono fun n hn w' _ ↦ ?_
    have hn_tile : x ∉ tile (Mseq n) w' z σ := fun hmem_tile ↦
      hn (Set.image_mono (halfOpenParallelepiped_subset_closedZonotope _ w') hmem_tile)
    rw [supportInd_of_notMem hn_tile, supportInd_of_notMem hx_not_tile, mul_zero, mul_zero]

private theorem signedTileCount_eq_sum_finset {r k : ℕ}
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} (w : Fin (r + k) → ℝ)
    {x : Fin (r + k) → ℝ} (Z₀ : Finset (Fin (r + k) → ℤ))
    (hZ₀ : ∀ σ z, x ∈ (· + M *ᵥ intVec z) '' closedZonotope (fragmentMatrix M σ) → z ∈ Z₀) :
    signedTileCount M w x =
      ∑ idx ∈ Z₀ ×ˢ (Finset.univ : Finset (Set.powersetCard (Fin (r + k)) r)),
        realSign (fragmentMatrix M idx.2).det * supportInd (tile M w idx.1 idx.2) x := by
  classical
  let Spos : Finset (PosTileIndex M) := Z₀ ×ˢ Finset.univ
  let Sneg : Finset (NegTileIndex M) := Z₀ ×ˢ Finset.univ
  have hpos_out : ∀ idx ∉ Spos, x ∉ posTile M w idx := fun idx hnot hx ↦ hnot
    (Finset.mem_product.mpr ⟨hZ₀ idx.2.val idx.1
      (Set.image_mono (halfOpenParallelepiped_subset_closedZonotope _ w) hx), Finset.mem_univ _⟩)
  have hneg_out : ∀ idx ∉ Sneg, x ∉ negTile M w idx := fun idx hnot hx ↦ hnot
    (Finset.mem_product.mpr ⟨hZ₀ idx.2.val idx.1
      (Set.image_mono (halfOpenParallelepiped_subset_closedZonotope _ w) hx), Finset.mem_univ _⟩)
  rw [signedTileCount_eq_finset_sum w x Spos Sneg hpos_out hneg_out]
  dsimp only [Spos, Sneg, posTile_def, negTile_def]
  rw [Finset.sum_product, Finset.sum_product, ← Finset.sum_sub_distrib, Finset.sum_product]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [← Finset.sum_subtype (Finset.univ.filter fun σ : Set.powersetCard (Fin (r + k)) r ↦
        0 < (fragmentMatrix M σ).det) (fun _ ↦ by simp) (fun σ ↦ supportInd (tile M w z σ) x),
      ← Finset.sum_subtype (Finset.univ.filter fun σ : Set.powersetCard (Fin (r + k)) r ↦
        (fragmentMatrix M σ).det < 0) (fun _ ↦ by simp) (fun σ ↦ supportInd (tile M w z σ) x),
      Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rcases lt_trichotomy (fragmentMatrix M σ).det 0 with hlt | heq | hgt
  · simp [hlt, hlt.not_gt, realSign_of_neg hlt]
  · simp [heq, realSign_zero]
  · simp [hgt, hgt.not_gt, realSign_of_pos hgt]

private theorem realSign_neg_one_pow (k : ℕ) : realSign ((-1 : ℝ) ^ k) = (-1 : ℤ) ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, realSign_of_pos one_pos]
  | succ k ih =>
      rw [pow_succ, pow_succ, realSign_mul, ih, realSign_of_neg (by norm_num : (-1 : ℝ) < 0)]

private theorem signedTileCount_eq_of_unique_fragment {r k : ℕ}
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} (w : Fin (r + k) → ℝ)
    (hM : IsUnit M.det) (σ₀ : Set.powersetCard (Fin (r + k)) r) (huniq : ∀ σ, σ = σ₀)
    (hdet : (fragmentMatrix M σ₀).det = (-1 : ℝ) ^ k * M.det)
    (htsum : ∀ p : Fin (r + k) → ℝ,
      (∑' z : Fin (r + k) → ℤ, supportInd (tile M w z σ₀) p) = 1)
    (p : Fin (r + k) → ℝ) :
    signedTileCount M w p = (-1 : ℤ) ^ k * realSign M.det := by
  have hS_unit : IsUnit (fragmentMatrix M σ₀).det := by
    rw [hdet]; exact (IsUnit.pow k (isUnit_one.neg)).mul hM
  have hsign : realSign (fragmentMatrix M σ₀).det = (-1 : ℤ) ^ k * realSign M.det := by
    rw [hdet, realSign_mul, realSign_neg_one_pow]
  rw [signedTileCount_def]
  rcases lt_or_gt_of_ne hS_unit.ne_zero with hneg | hpos
  · have hpos_empty : IsEmpty (PosTileIndex M) := ⟨fun idx ↦ by
      have h := idx.2.prop; rw [huniq idx.2.val] at h; exact lt_asymm hneg h⟩
    let hneg_equiv : NegTileIndex M ≃ (Fin (r + k) → ℤ) :=
      ⟨fun idx ↦ idx.1, fun z ↦ (z, ⟨σ₀, hneg⟩),
        fun ⟨z, σ, h⟩ ↦ by obtain rfl := huniq σ; rfl, fun _ ↦ rfl⟩
    have hcongr : ∀ idx : NegTileIndex M,
        supportInd (negTile M w idx) p = supportInd (tile M w (hneg_equiv idx) σ₀) p :=
      fun ⟨z, σ, h⟩ ↦ by obtain rfl := huniq σ; rw [negTile_def]; rfl
    simp_rw [hcongr]
    rw [tsum_empty, hneg_equiv.tsum_eq (fun z ↦ supportInd (tile M w z σ₀) p), htsum p, zero_sub,
      ← hsign, realSign_of_neg hneg]
  · have hneg_empty : IsEmpty (NegTileIndex M) := ⟨fun idx ↦ by
      have h := idx.2.prop; rw [huniq idx.2.val] at h; exact lt_asymm hpos h⟩
    let hpos_equiv : PosTileIndex M ≃ (Fin (r + k) → ℤ) :=
      ⟨fun idx ↦ idx.1, fun z ↦ (z, ⟨σ₀, hpos⟩),
        fun ⟨z, σ, h⟩ ↦ by obtain rfl := huniq σ; rfl, fun _ ↦ rfl⟩
    have hcongr : ∀ idx : PosTileIndex M,
        supportInd (posTile M w idx) p = supportInd (tile M w (hpos_equiv idx) σ₀) p :=
      fun ⟨z, σ, h⟩ ↦ by obtain rfl := huniq σ; rw [posTile_def]; rfl
    simp_rw [hcongr]
    rw [hpos_equiv.tsum_eq (fun z ↦ supportInd (tile M w z σ₀) p), htsum p, tsum_empty, sub_zero,
      ← hsign, realSign_of_pos hpos]

private theorem signedTileCount_eq_of_r_zero {k : ℕ}
    {M : Matrix (Fin (0 + k)) (Fin (0 + k)) ℝ} {w : Fin (0 + k) → ℝ}
    (hM : IsUnit M.det) (hw : IsGenericDirection M w) (p : Fin (0 + k) → ℝ) :
    signedTileCount M w p = (-1 : ℤ) ^ k * realSign M.det := by
  let σ₀ : Set.powersetCard (Fin (0 + k)) 0 := ⟨∅, Finset.card_empty⟩
  have huniq : ∀ σ : Set.powersetCard (Fin (0 + k)) 0, σ = σ₀ :=
    fun σ ↦ Subtype.ext (Finset.card_eq_zero.mp σ.prop)
  have hfrag_eq : fragmentMatrix M σ₀ = -M := by
    ext row col
    have hnot : col ∉ σ₀.val := Finset.notMem_empty col
    simp only [fragmentMatrix_apply, hnot, ↓reduceIte, Matrix.neg_apply]
    have hrow : Fin.natAdd 0 (Fin.cast (Nat.zero_add k) row) = row := Fin.ext (by simp)
    rw [← hrow, colBotPad_natAdd]
  have hdet : (fragmentMatrix M σ₀).det = (-1 : ℝ) ^ k * M.det := by
    rw [hfrag_eq, Matrix.det_neg, Fintype.card_fin]; congr 1; simp
  have hS_unit : IsUnit (fragmentMatrix M σ₀).det := by
    rw [hdet]; exact (IsUnit.pow k (isUnit_one.neg)).mul hM
  refine signedTileCount_eq_of_unique_fragment w hM σ₀ huniq hdet (fun q ↦ ?_) p
  have htile : ∀ z : Fin (0 + k) → ℤ, tile M w z σ₀ =
      (· + fragmentMatrix M σ₀ *ᵥ intVec (-z)) ''
        halfOpenParallelepiped (fragmentMatrix M σ₀) w :=
    fun z ↦ by rw [tile_def, hfrag_eq, intVec_neg, Matrix.neg_mulVec, Matrix.mulVec_neg, neg_neg]
  simp_rw [htile]
  have heqv := (Equiv.neg (Fin (0 + k) → ℤ)).tsum_eq (fun z ↦
    supportInd ((· + fragmentMatrix M σ₀ *ᵥ intVec z) ''
      halfOpenParallelepiped (fragmentMatrix M σ₀) w) q)
  change (∑' z : Fin (0 + k) → ℤ,
    supportInd ((· + fragmentMatrix M σ₀ *ᵥ intVec ((Equiv.neg (Fin (0 + k) → ℤ)) z)) ''
      halfOpenParallelepiped (fragmentMatrix M σ₀) w) q) = 1
  rw [heqv, tsum_supportInd_halfOpenParallelepiped_add_eq_one hS_unit (hw.fragmentMatrix σ₀) q]

private theorem signedTileCount_eq_of_k_zero {r : ℕ}
    {M : Matrix (Fin (r + 0)) (Fin (r + 0)) ℝ} {w : Fin (r + 0) → ℝ}
    (hM : IsUnit M.det) (hw : IsGenericDirection M w) (p : Fin (r + 0) → ℝ) :
    signedTileCount M w p = (-1 : ℤ) ^ 0 * realSign M.det := by
  let σ₀ : Set.powersetCard (Fin (r + 0)) r := univCard (r + 0)
  have huniq : ∀ σ : Set.powersetCard (Fin (r + 0)) r, σ = σ₀ :=
    fun σ ↦ Subtype.ext (Finset.eq_univ_of_card σ.val (by simp))
  have hfrag_eq : fragmentMatrix M σ₀ = M := by
    ext row col
    simp only [fragmentMatrix_apply, show col ∈ σ₀.val from Finset.mem_univ col, ↓reduceIte]
    have hrow : Fin.castAdd 0 (Fin.cast (Nat.add_zero r) row) = row := Fin.ext (by simp)
    rw [← hrow, colTopPad_castAdd]
  refine signedTileCount_eq_of_unique_fragment w hM σ₀ huniq (by rw [hfrag_eq, pow_zero, one_mul])
    (fun q ↦ ?_) p
  simp_rw [tile_def, hfrag_eq]
  exact tsum_supportInd_halfOpenParallelepiped_add_eq_one hM hw.matrix q

/-- **Main Theorem**: for every `r, k : ℕ`, every invertible matrix
$M \in \mathrm{GL}_{r+k}(\mathbb{R})$, every generic direction `w`, and every point
$\mathbf{p} \in \mathbb{R}^{r+k}$, the signed tile count equals
$(-1)^k \mathrm{sgn}(\det(M))$, without requiring fragment invertibility. -/
theorem signedTileCount_eq {r k : ℕ}
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    (hM : IsUnit M.det) (hw : IsGenericDirection M w) (p : Fin (r + k) → ℝ) :
    signedTileCount M w p = (-1 : ℤ) ^ k * realSign M.det := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact signedTileCount_eq_of_r_zero hM hw p
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact signedTileCount_eq_of_k_zero hM hw p
  classical
  let badTile : (Fin (r + k) → ℤ) × Set.powersetCard (Fin (r + k)) r → Set (Fin (r + k) → ℝ) :=
    fun idx ↦ if IsUnit (fragmentMatrix M idx.2).det then frontier (tile M w idx.1 idx.2)
      else (· + M *ᵥ intVec idx.1) '' closedZonotope (fragmentMatrix M idx.2)
  have hvol_bad :
      volume (⋃ idx : (Fin (r + k) → ℤ) × Set.powersetCard (Fin (r + k)) r, badTile idx) = 0 :=
    measure_iUnion_null fun idx ↦ by
      dsimp only [badTile]
      by_cases hσ : IsUnit (fragmentMatrix M idx.2).det
      · simp only [hσ, ↓reduceIte]; exact volume_frontier_tile_eq_zero hw idx.1 hσ
      · simp only [hσ, ↓reduceIte]; exact volume_translate_closedZonotope_eq_zero hr hw idx.1 hσ
  obtain ⟨q, δ, hδ, hball⟩ := exists_ball_signedTileCount_eq hM hw p
  have hx_ex :
      (Metric.ball q δ \
        ⋃ idx : (Fin (r + k) → ℤ) × Set.powersetCard (Fin (r + k)) r, badTile idx).Nonempty := by
    by_contra hempty
    have hle : volume (Metric.ball q δ) ≤
        volume (⋃ idx : (Fin (r + k) → ℤ) × Set.powersetCard (Fin (r + k)) r, badTile idx) :=
      measure_mono (Set.sdiff_eq_empty.mp (Set.not_nonempty_iff_eq_empty.mp hempty))
    rw [hvol_bad] at hle
    exact not_lt_of_ge hle (Metric.measure_ball_pos volume q hδ)
  obtain ⟨x, hx_ball, hx_not_bad⟩ := hx_ex
  have hx_fr : ∀ z σ, IsUnit (fragmentMatrix M σ).det → x ∉ frontier (tile M w z σ) :=
    fun z σ hσ hmem ↦ hx_not_bad (Set.mem_iUnion.mpr ⟨(z, σ), by
      dsimp only [badTile]; simp only [hσ, ↓reduceIte]; exact hmem⟩)
  have hx_sing : ∀ z σ, ¬ IsUnit (fragmentMatrix M σ).det →
      x ∉ (· + M *ᵥ intVec z) '' closedZonotope (fragmentMatrix M σ) :=
    fun z σ hσ hmem ↦ hx_not_bad (Set.mem_iUnion.mpr ⟨(z, σ), by
      dsimp only [badTile]; simp only [hσ, ↓reduceIte]; exact hmem⟩)
  obtain ⟨Mseq, hMseq_tend, hMseq_det, hfrag_seq⟩ := exists_tendsto_isUnit_det_fragmentMatrix hM
  obtain ⟨Z₀, hZ₀_M, hZ₀_seq⟩ :=
    exists_uniform_lattice_bound hM hMseq_tend (fun n ↦ (hMseq_det n).1) x
  have hev : ∀ᶠ n in Filter.atTop,
      ∀ idx ∈ Z₀ ×ˢ (Finset.univ : Finset (Set.powersetCard (Fin (r + k)) r)),
        ∀ w' : Fin (r + k) → ℝ, IsGenericDirection (Mseq n) w' →
          realSign (fragmentMatrix (Mseq n) idx.2).det *
              supportInd (tile (Mseq n) w' idx.1 idx.2) x =
            realSign (fragmentMatrix M idx.2).det * supportInd (tile M w idx.1 idx.2) x :=
    (Filter.eventually_all_finset (I := Z₀ ×ˢ
      (Finset.univ : Finset (Set.powersetCard (Fin (r + k)) r)))).mpr fun idx _ ↦
        eventually_term_eq_of_good hw hMseq_tend hfrag_seq idx.1 idx.2
          (hx_fr idx.1 idx.2) (hx_sing idx.1 idx.2)
  obtain ⟨n, hn⟩ := hev.exists
  obtain ⟨w', hw'⟩ := exists_isGenericDirection (Mseq n)
  have hsum_eq : signedTileCount (Mseq n) w' x = signedTileCount M w x := by
    rw [signedTileCount_eq_sum_finset w' Z₀ (hZ₀_seq n),
      signedTileCount_eq_sum_finset w Z₀ hZ₀_M]
    exact Finset.sum_congr rfl fun idx hidx ↦ hn idx hidx w' hw'
  rw [← hball x hx_ball, ← hsum_eq,
    signedTileCount_eq_of_forall_isUnit_det hr hk (hMseq_det n).1 hw' (hfrag_seq n) x,
    (hMseq_det n).2]

/-! ### 3. Constancy, Direction Independence, Traditional Tilings, and Slices -/

/-- Constancy of the signed tile count: for every invertible matrix `M`
and generic direction `w`, $f(\mathbf{p}) = f(\mathbf{q})$ for all
$\mathbf{p}, \mathbf{q} \in \mathbb{R}^{r+k}$. -/
theorem signedTileCount_constant {r k : ℕ}
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    (hM : IsUnit M.det) (hw : IsGenericDirection M w) (p q : Fin (r + k) → ℝ) :
    signedTileCount M w p = signedTileCount M w q := by
  rw [signedTileCount_eq hM hw p, signedTileCount_eq hM hw q]

/-- Independence of generic direction: for every invertible matrix `M` and any two generic
directions `w₁`, `w₂`, the signed tile count is identical at every point
$\mathbf{p} \in \mathbb{R}^{r+k}$. -/
theorem signedTileCount_indep_of_direction {r k : ℕ}
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w₁ w₂ : Fin (r + k) → ℝ}
    (hM : IsUnit M.det) (hw₁ : IsGenericDirection M w₁) (hw₂ : IsGenericDirection M w₂)
    (p : Fin (r + k) → ℝ) :
    signedTileCount M w₁ p = signedTileCount M w₂ p := by
  rw [signedTileCount_eq hM hw₁ p, signedTileCount_eq hM hw₂ p]

/-- Shift invariance along the orientation vector `w` (unconditional extension of
`\label{thm:1pointconstant}`): for every invertible `M`, generic `w`, point `p`, and scalar `ε`,
$f(\mathbf{p} + \varepsilon \mathbf{w}) = f(\mathbf{p})$. -/
theorem signedTileCount_add_smul_eq {r k : ℕ}
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    (hM : IsUnit M.det) (hw : IsGenericDirection M w) (p : Fin (r + k) → ℝ) (ε : ℝ) :
    signedTileCount M w (p + ε • w) = signedTileCount M w p :=
  signedTileCount_constant hM hw (p + ε • w) p

private theorem tile_eq_empty_of_det_eq_zero {r k : ℕ}
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    (hw : IsGenericDirection M w) (z : Fin (r + k) → ℤ)
    {σ : Set.powersetCard (Fin (r + k)) r} (hdet0 : (fragmentMatrix M σ).det = 0) :
    tile M w z σ = ∅ := by
  have hrk : 0 < r + k := Nat.pos_of_ne_zero fun h0 ↦ by
    have : IsEmpty (Fin (r + k)) := by rw [h0]; infer_instance
    simp at hdet0
  rw [tile_def, halfOpenParallelepiped_eq_empty_of_not_isUnit_det hrk (hw.fragmentMatrix σ)
    (by rw [hdet0]; exact not_isUnit_zero), Set.image_empty]

private theorem tsum_supportInd_tile_eq_one_of_subtype {r k : ℕ}
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    (hw : IsGenericDirection M w) (p : Fin (r + k) → ℝ)
    (P : Set.powersetCard (Fin (r + k)) r → Prop)
    (hzero : ∀ σ, ¬ P σ → (fragmentMatrix M σ).det = 0)
    (hsum : (∑' idx : (Fin (r + k) → ℤ) × {σ : Set.powersetCard (Fin (r + k)) r // P σ},
      supportInd (tile M w idx.1 idx.2.val) p) = 1) :
    (∑' idx : (Fin (r + k) → ℤ) × Set.powersetCard (Fin (r + k)) r,
      supportInd (tile M w idx.1 idx.2) p) = 1 := by
  let e : (Fin (r + k) → ℤ) × {σ : Set.powersetCard (Fin (r + k)) r // P σ} ≃
      {idx : (Fin (r + k) → ℤ) × Set.powersetCard (Fin (r + k)) r // P idx.2} :=
    ⟨fun idx ↦ ⟨(idx.1, idx.2.val), idx.2.prop⟩,
      fun idx ↦ (idx.val.1, ⟨idx.val.2, idx.prop⟩), fun ⟨_, ⟨_, _⟩⟩ ↦ rfl, fun ⟨⟨_, _⟩, _⟩ ↦ rfl⟩
  rw [← show (∑' idx : {idx : (Fin (r + k) → ℤ) × Set.powersetCard (Fin (r + k)) r // P idx.2},
      supportInd (tile M w idx.val.1 idx.val.2) p) = 1 from by rw [← hsum, ← e.tsum_eq]; rfl]
  refine (tsum_subtype_eq_of_support_subset (s := {idx : (Fin (r + k) → ℤ) ×
      Set.powersetCard (Fin (r + k)) r | P idx.2}) ?_).symm
  intro idx hidx; by_contra hnot; apply hidx; dsimp only
  rw [tile_eq_empty_of_det_eq_zero hw idx.1 (hzero idx.2 hnot),
    supportInd_of_notMem (Set.notMem_empty p)]

private theorem tsum_supportInd_tile_eq_one_of_sign {r k : ℕ}
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    (hM : IsUnit M.det) (hw : IsGenericDirection M w) (s : ℝ)
    (hs : s = 1 ∨ s = -1)
    (hdet_sign : ∀ σ : Set.powersetCard (Fin (r + k)) r, 0 ≤ s * (fragmentMatrix M σ).det)
    (p : Fin (r + k) → ℝ) :
    (∑' idx : (Fin (r + k) → ℤ) × Set.powersetCard (Fin (r + k)) r,
      supportInd (tile M w idx.1 idx.2) p) = 1 := by
  have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hs_mul_pos : 0 < s * ((-1 : ℝ) ^ k * M.det) := lt_of_le_of_ne (by
    rw [neg_one_pow_mul_det_eq_sum_det_fragmentMatrix, Finset.mul_sum]
    exact Finset.sum_nonneg fun σ _ ↦ hdet_sign σ)
    (mul_ne_zero hs_ne (mul_ne_zero (pow_ne_zero k (by norm_num)) hM.ne_zero)).symm
  have hcount : signedTileCount M w p = realSign s := by
    rw [signedTileCount_eq hM hw p, ← realSign_neg_one_pow, ← realSign_mul]
    rcases hs with rfl | rfl
    · rw [one_mul] at hs_mul_pos; rw [realSign_of_pos hs_mul_pos, realSign_of_pos one_pos]
    · have hlt : (-1 : ℝ) ^ k * M.det < 0 := by linarith
      rw [realSign_of_neg hlt, realSign_of_neg (by norm_num : (-1 : ℝ) < 0)]
  rcases hs with rfl | rfl
  · simp only [one_mul] at hdet_sign
    have hneg_empty : IsEmpty (NegTileIndex M) :=
      ⟨fun idx ↦ not_lt_of_ge (hdet_sign idx.2.val) idx.2.prop⟩
    rw [signedTileCount_def, realSign_of_pos one_pos, tsum_empty (f := fun idx : NegTileIndex M ↦
      supportInd (negTile M w idx) p), sub_zero] at hcount
    exact tsum_supportInd_tile_eq_one_of_subtype hw p (fun σ ↦ 0 < (fragmentMatrix M σ).det)
      (fun σ hnot ↦ le_antisymm (not_lt.mp hnot) (hdet_sign σ))
      (by simpa [posTile_def] using hcount)
  · have hnonpos : ∀ σ : Set.powersetCard (Fin (r + k)) r, (fragmentMatrix M σ).det ≤ 0 :=
      fun σ ↦ by linarith [hdet_sign σ]
    have hpos_empty : IsEmpty (PosTileIndex M) :=
      ⟨fun idx ↦ not_lt_of_ge (hnonpos idx.2.val) idx.2.prop⟩
    rw [signedTileCount_def, realSign_of_neg (by norm_num : (-1 : ℝ) < 0), tsum_empty, zero_sub,
      neg_eq_iff_eq_neg, neg_neg] at hcount
    exact tsum_supportInd_tile_eq_one_of_subtype hw p (fun σ ↦ (fragmentMatrix M σ).det < 0)
      (fun σ hnot ↦ le_antisymm (hnonpos σ) (not_lt.mp hnot))
      (by simpa [negTile_def] using hcount)

/-- Pointwise indicator sum equals `1` when every fragment determinant is nonnegative. -/
theorem tsum_supportInd_tile_eq_one_of_det_fragmentMatrix_nonneg {r k : ℕ}
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    (hM : IsUnit M.det) (hw : IsGenericDirection M w)
    (hnonneg : ∀ σ : Set.powersetCard (Fin (r + k)) r, 0 ≤ (fragmentMatrix M σ).det)
    (p : Fin (r + k) → ℝ) :
    (∑' idx : (Fin (r + k) → ℤ) × Set.powersetCard (Fin (r + k)) r,
      supportInd (tile M w idx.1 idx.2) p) = 1 :=
  tsum_supportInd_tile_eq_one_of_sign hM hw 1 (Or.inl rfl)
    (fun σ ↦ by simpa using hnonneg σ) p

/-- **Traditional tiling corollary (`\label{cor:traditionaltiling}`, nonnegative case)**: when `M`
is invertible, `w` is generic, and every fragment determinant $\det(S_\sigma(M))$ is nonnegative,
the family of tiles $\mathcal{T}(\mathbf{z}, \sigma)$ partitions $\mathbb{R}^{r+k}$ into pairwise
disjoint sets. -/
theorem traditional_tiling_of_det_fragmentMatrix_nonneg {r k : ℕ}
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    (hM : IsUnit M.det) (hw : IsGenericDirection M w)
    (hnonneg : ∀ σ : Set.powersetCard (Fin (r + k)) r, 0 ≤ (fragmentMatrix M σ).det) :
    (⋃ idx : (Fin (r + k) → ℤ) × Set.powersetCard (Fin (r + k)) r,
      tile M w idx.1 idx.2) = Set.univ ∧
      Pairwise (Disjoint on fun idx : (Fin (r + k) → ℤ) × Set.powersetCard (Fin (r + k)) r ↦
        tile M w idx.1 idx.2) :=
  (tiling_iff_tsum_supportInd_eq_one _).mpr
    (tsum_supportInd_tile_eq_one_of_det_fragmentMatrix_nonneg hM hw hnonneg)

/-- Pointwise indicator sum equals `1` when every fragment determinant is nonpositive. -/
theorem tsum_supportInd_tile_eq_one_of_det_fragmentMatrix_nonpos {r k : ℕ}
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    (hM : IsUnit M.det) (hw : IsGenericDirection M w)
    (hnonpos : ∀ σ : Set.powersetCard (Fin (r + k)) r, (fragmentMatrix M σ).det ≤ 0)
    (p : Fin (r + k) → ℝ) :
    (∑' idx : (Fin (r + k) → ℤ) × Set.powersetCard (Fin (r + k)) r,
      supportInd (tile M w idx.1 idx.2) p) = 1 :=
  tsum_supportInd_tile_eq_one_of_sign hM hw (-1) (Or.inr rfl)
    (fun σ ↦ by simpa using hnonpos σ) p

/-- **Traditional tiling corollary (`\label{cor:traditionaltiling}`, nonpositive case)**: when `M`
is invertible, `w` is generic, and every fragment determinant $\det(S_\sigma(M))$ is nonpositive,
the family of tiles $\mathcal{T}(\mathbf{z}, \sigma)$ partitions $\mathbb{R}^{r+k}$ into pairwise
disjoint sets. -/
theorem traditional_tiling_of_det_fragmentMatrix_nonpos {r k : ℕ}
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    (hM : IsUnit M.det) (hw : IsGenericDirection M w)
    (hnonpos : ∀ σ : Set.powersetCard (Fin (r + k)) r, (fragmentMatrix M σ).det ≤ 0) :
    (⋃ idx : (Fin (r + k) → ℤ) × Set.powersetCard (Fin (r + k)) r,
      tile M w idx.1 idx.2) = Set.univ ∧
      Pairwise (Disjoint on fun idx : (Fin (r + k) → ℤ) × Set.powersetCard (Fin (r + k)) r ↦
        tile M w idx.1 idx.2) :=
  (tiling_iff_tsum_supportInd_eq_one _).mpr
    (tsum_supportInd_tile_eq_one_of_det_fragmentMatrix_nonpos hM hw hnonpos)

/-- Signed tile count on the `r`-dimensional coordinate slice $\mathbb{R}^r \hookrightarrow
\mathbb{R}^{r+k}$. -/
noncomputable def signedTileCountSlice {r k : ℕ}
    (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ) (w : Fin (r + k) → ℝ) (p : Fin r → ℝ) : ℤ :=
  (∑' idx : PosTileIndex M, supportInd (sliceFirst (posTile M w idx)) p) -
    (∑' idx : NegTileIndex M, supportInd (sliceFirst (negTile M w idx)) p)

/-- Definitional unfolding of `signedTileCountSlice`. -/
theorem signedTileCountSlice_def {r k : ℕ}
    (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ) (w : Fin (r + k) → ℝ) (p : Fin r → ℝ) :
    signedTileCountSlice M w p =
      (∑' idx : PosTileIndex M, supportInd (sliceFirst (posTile M w idx)) p) -
        (∑' idx : NegTileIndex M, supportInd (sliceFirst (negTile M w idx)) p) := by
  rfl

/-- Evaluating `signedTileCountSlice` at $\mathbf{p} \in \mathbb{R}^r$ recovers the ambient
signed tile count at the zero-padded lift `sliceEmbed p`. -/
theorem signedTileCountSlice_eq_signedTileCount {r k : ℕ}
    (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ) (w : Fin (r + k) → ℝ) (p : Fin r → ℝ) :
    signedTileCountSlice M w p = signedTileCount M w (sliceEmbed p) := by
  rw [signedTileCountSlice_def]
  exact tsum_supportInd_sliceFirst_eq_signedTileCount M w p

/-- **Lower-dimensional slice main theorem**: for every invertible
matrix `M`, generic direction `w`, and point $\mathbf{p} \in \mathbb{R}^r$, the slice signed
tile count is identically $(-1)^k \mathrm{sgn}(\det(M))$. -/
theorem signedTileCountSlice_eq {r k : ℕ}
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    (hM : IsUnit M.det) (hw : IsGenericDirection M w) (p : Fin r → ℝ) :
    signedTileCountSlice M w p = (-1 : ℤ) ^ k * realSign M.det := by
  rw [signedTileCountSlice_eq_signedTileCount, signedTileCount_eq hM hw (sliceEmbed p)]

end Papers.arxiv_2307_07900
