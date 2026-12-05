module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zhen Li, Yang Tang, Yongqing Fan, and
Tingwen Huang, "Formation Control with Unknown Directions and General Coupling Coefficients",
arXiv:2306.02132 (v1), https://arxiv.org/abs/2306.02132v1. Original paper copyright (c) 2023
Zhen Li, Yang Tang, Yongqing Fan, and Tingwen Huang, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2306_02132.Dynamics
public import Papers.arxiv_2306_02132.LiftedPolytope

/-!
# Operator-Polytope Contraction and Polar Enclosures for Planar Formation Control

This module formalizes the linear-operator inclusions on the lifted zero-sum crosspolytope section
$\overline{\mathcal{P}}_{2N} = \mathrm{conv}(\overline{\mathcal{V}})$, the ambient crosspolytope
$\mathcal{P}_{2N}$, and its dot-product polar $\mathcal{P}_{2N}^\circ$ from Section III.A and
Appendices C, D, E, and G of Zhen Li, Yang Tang, Yongqing Fan, and Tingwen Huang, *Formation
Control with Unknown Directions and General Coupling Coefficients* (`arXiv:2306.02132v1`):

1. **General-stochastic Kronecker contraction on $\overline{\mathcal{P}}_{2N}$**:
   invariance and exact pullback of the lifted zero-sum subspace $\overline{\mathcal{H}}$ under
   $S^\top \otimes I_2$ for $S \in \mathrm{generalStochastic}$, vertex and convex-hull $\ell_1$
   ergodic-coefficient bounds, contraction into
   $(1 - \alpha + 2\beta)\,\mathrm{conv}(\overline{\mathcal{V}})$,
   and strict proper inclusion $\mathcal{S}_k^\top \mathcal{P}_{\overline{\mathcal{V}}} \subset
   \mathcal{P}_{\overline{\mathcal{V}}}$ under neighbor sharing.
2. **Inclined-section identity on $\overline{\mathcal{H}}$**:
   the $\ell_1$ operator bound $\| (S^\top \otimes I_2) x \|_1 \le 1 + 2\beta$ on $\mathcal{P}_{2N}$
   for $S \in \mathbb{S}_\beta$ and the exact intersection identity
   $\mathcal{S}_k^\top \mathcal{P}_{\overline{\mathcal{V}}} =
   \mathcal{S}_k^\top \mathcal{P}_{2N} \cap \overline{\mathcal{H}}$.
3. **Planar misalignment polar enclosures and centered projections**:
   the chain $\mathcal{R}_k \mathcal{P}_{\overline{\mathcal{V}}} \subseteq
   \mathcal{R}_k \mathcal{P}_{2N} \subseteq \mathcal{P}_{2N}^\circ$ and the centered inclusion
   $\Lambda \mathcal{R}_k \mathcal{P}_{\overline{\mathcal{V}}} \subseteq
   \mathcal{P}_{2N}^\circ \cap \overline{\mathcal{H}}$.
4. **Step-size return inclusions into $\mathcal{P}_{\overline{\mathcal{V}}}$ and aligned step**:
   exact $\ell_1$ operator norm of the centering projector $\Lambda$, $\ell_1$ amplification bound
   $\sqrt{2}$ for $\mathcal{R}(\theta)$, the inclusions
   $h_k \Lambda \mathcal{R}_k \mathcal{P}_{\overline{\mathcal{V}}} \subseteq
   \mathcal{P}_{\overline{\mathcal{V}}}$ and
   $h_k \Lambda \mathcal{S}_k^\top \mathcal{R}_k \mathcal{P}_{\overline{\mathcal{V}}} \subseteq
   \mathcal{P}_{\overline{\mathcal{V}}}$ for $h_k \in (0, 1 / (2N)]$, and the one-step aligned
   Laplacian contraction bound with rate $1 - (1 - (1 - \alpha + 2\beta)) h$.

## Main declarations

- `Papers.arxiv_2306_02132.one_sub_outLaplacian_mem_generalStochastic`,
  `Papers.arxiv_2306_02132.ergodicCoeff_nonneg`,
  `Papers.arxiv_2306_02132.kroneckerTranspose_mapsTo_liftedZeroSumHyperplane`,
  `Papers.arxiv_2306_02132.vecNormL1_kroneckerTranspose_liftedDiffHalfVec_le`,
  `Papers.arxiv_2306_02132.vecNormL1_kroneckerTranspose_mulVec_le_ergodicCoeff`,
  `Papers.arxiv_2306_02132.vecNormL1_kroneckerTranspose_mulVec_le_ergodicCoeff_mul`,
  `Papers.arxiv_2306_02132.kroneckerTranspose_image_subset_smul_liftedPolytope`,
  `Papers.arxiv_2306_02132.kroneckerTranspose_image_liftedPolytope_ssubset`,
  `Papers.arxiv_2306_02132.kroneckerTranspose_image_liftedPolytope_ssubset_at`
- `Papers.arxiv_2306_02132.vecNormL1_kroneckerTranspose_mulVec_le_one_add_two_mul_mul`,
  `Papers.arxiv_2306_02132.vecNormL1_kroneckerTranspose_mulVec_le_one_add_two_mul`,
  `Papers.arxiv_2306_02132.kroneckerTranspose_image_liftedPolytope_eq_inter`,
  `Papers.arxiv_2306_02132.kroneckerTranspose_image_outLaplacian_eq_inter`
- `Papers.arxiv_2306_02132.agentRotBlock_image_liftedPolytope_subset`,
  `Papers.arxiv_2306_02132.agentRotBlock_image_crosspolytope_subset_polar`,
  `Papers.arxiv_2306_02132.agentRotBlock_image_subset_polar`,
  `Papers.arxiv_2306_02132.formationProj_mulVec_mem_liftedZeroSumHyperplane`,
  `Papers.arxiv_2306_02132.formationProj_mul_agentRotBlock_image_subset`
- `Papers.arxiv_2306_02132.maxColL1Norm_formationProj_eq`,
  `Papers.arxiv_2306_02132.maxColL1Norm_formationProj_le`,
  `Papers.arxiv_2306_02132.maxColL1Norm_agentRotBlock_le`,
  `Papers.arxiv_2306_02132.vecNormL1_agentRotBlock_mulVec_le`,
  `Papers.arxiv_2306_02132.smul_formationProj_agentRotBlock_image_subset`,
  `Papers.arxiv_2306_02132.smul_formationProj_kroneckerTranspose_agentRotBlock_image_subset`,
  `Papers.arxiv_2306_02132.smul_formationProj_images_subset_liftedPolytope`,
  `Papers.arxiv_2306_02132.aligned_step_mapsTo_smul_liftedPolytope`,
  `Papers.arxiv_2306_02132.aligned_step_mem_smul_liftedPolytope`,
  `Papers.arxiv_2306_02132.signedFourAgentMatrix_contraction_witness`

## Source correspondence

Source file: `P2a.tex` (`arXiv:2306.02132v1`).

- `\label{S31}`, `\label{appendix3}` (equations `\label{eql31}`–`\label{eql33}`):
  `Papers.arxiv_2306_02132.kroneckerTranspose_mapsTo_liftedZeroSumHyperplane`,
  `Papers.arxiv_2306_02132.vecNormL1_kroneckerTranspose_liftedDiffHalfVec_le`,
  `Papers.arxiv_2306_02132.vecNormL1_kroneckerTranspose_mulVec_le_ergodicCoeff`,
  `Papers.arxiv_2306_02132.vecNormL1_kroneckerTranspose_mulVec_le_ergodicCoeff_mul`,
  `Papers.arxiv_2306_02132.kroneckerTranspose_image_subset_smul_liftedPolytope`,
  `Papers.arxiv_2306_02132.kroneckerTranspose_image_liftedPolytope_ssubset`,
  `Papers.arxiv_2306_02132.kroneckerTranspose_image_liftedPolytope_ssubset_at`.
- `\label{lemma4}`, `\label{appendix4}` (equations `\label{eql41}`–`\label{eql42}`):
  `Papers.arxiv_2306_02132.vecNormL1_kroneckerTranspose_mulVec_le_one_add_two_mul_mul`,
  `Papers.arxiv_2306_02132.vecNormL1_kroneckerTranspose_mulVec_le_one_add_two_mul`,
  `Papers.arxiv_2306_02132.kroneckerTranspose_image_liftedPolytope_eq_inter`,
  `Papers.arxiv_2306_02132.kroneckerTranspose_image_outLaplacian_eq_inter`.
- `\label{proposition2}`, `\label{appendix5}` (equation `\label{eqp21}`):
  `Papers.arxiv_2306_02132.agentRotBlock_image_liftedPolytope_subset`,
  `Papers.arxiv_2306_02132.agentRotBlock_image_crosspolytope_subset_polar`,
  `Papers.arxiv_2306_02132.agentRotBlock_image_subset_polar`.
- `\label{proposition4}`, `\label{appendix7}` (equation `\label{eqp41}`):
  `Papers.arxiv_2306_02132.formationProj_mulVec_mem_liftedZeroSumHyperplane`,
  `Papers.arxiv_2306_02132.formationProj_mul_agentRotBlock_image_subset`.
- `\label{lemma5}`:
  `Papers.arxiv_2306_02132.maxColL1Norm_formationProj_eq`,
  `Papers.arxiv_2306_02132.maxColL1Norm_formationProj_le`,
  `Papers.arxiv_2306_02132.maxColL1Norm_agentRotBlock_le`,
  `Papers.arxiv_2306_02132.vecNormL1_agentRotBlock_mulVec_le`,
  `Papers.arxiv_2306_02132.smul_formationProj_agentRotBlock_image_subset`,
  `Papers.arxiv_2306_02132.smul_formationProj_kroneckerTranspose_agentRotBlock_image_subset`,
  `Papers.arxiv_2306_02132.smul_formationProj_images_subset_liftedPolytope`,
  `Papers.arxiv_2306_02132.aligned_step_mapsTo_smul_liftedPolytope`,
  `Papers.arxiv_2306_02132.aligned_step_mem_smul_liftedPolytope`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_02132

open Finset Function Set Convex Matrix PaperLib.Matrix
open scoped Kronecker Pointwise

/-! ### 1. General-Stochastic Kronecker Contraction on $\overline{\mathcal{P}}_{2N}$ -/

section KroneckerContraction

private lemma kronecker_one_mulVec_apply {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ)
    (x : ι × Fin 2 → ℝ) (i : ι) (j : Fin 2) :
    ((M ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ x) (i, j) = (M *ᵥ fun k ↦ x (k, j)) i := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kronecker_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hbj; simp [Matrix.one_apply_ne hbj.symm]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

private lemma convex_vecNormL1_mulVec_le {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) {c : ℝ} (hc : 0 ≤ c) :
    Convex ℝ {x : β → ℝ | vecNormL1 (M *ᵥ x) ≤ c} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  rw [mulVec_add, mulVec_smul, mulVec_smul]
  calc vecNormL1 (a • (M *ᵥ x) + b • (M *ᵥ y))
      ≤ vecNormL1 (a • (M *ᵥ x)) + vecNormL1 (b • (M *ᵥ y)) := vecNormL1_add_le _ _
    _ = a * vecNormL1 (M *ᵥ x) + b * vecNormL1 (M *ᵥ y) := by
        rw [vecNormL1_smul, vecNormL1_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * c + b * c :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = c := by nlinarith

/-- For every square matrix `A`, `1 - A.outLaplacian` belongs to `generalStochastic ℝ ι`, since
constant vectors lie in the right kernel of `A.outLaplacian`. -/
theorem one_sub_outLaplacian_mem_generalStochastic {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) :
    1 - A.outLaplacian ∈ generalStochastic ℝ ι := by
  rw [mem_generalStochastic, sub_mulVec, one_mulVec]
  have h1 : (1 : ι → ℝ) = fun _ ↦ (1 : ℝ) := rfl
  rw [h1, A.outLaplacian_mulVec_const, sub_zero]

/-- The row-difference ergodic coefficient `ergodicCoeff S` is nonnegative for every matrix `S`
on a nonempty finite index type. -/
theorem ergodicCoeff_nonneg {ι : Type*} [Fintype ι] [Nonempty ι] (S : Matrix ι ι ℝ) :
    0 ≤ ergodicCoeff S := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  rw [ergodicCoeff_def]
  exact (le_of_eq (by simp)).trans
    (Finset.le_sup' (fun pq : ι × ι ↦ (∑ i : ι, |S pq.1 i - S pq.2 i|) / 2)
      (Finset.mem_univ (i₀, i₀)))

/-- For any general row-stochastic matrix `S`, `Sᵀ ⊗ₖ 1` preserves and reflects membership in the
lifted zero-sum subspace `liftedZeroSumHyperplane ι`. -/
theorem kroneckerTranspose_mapsTo_liftedZeroSumHyperplane {ι : Type*} [Fintype ι]
    [DecidableEq ι] {S : Matrix ι ι ℝ} (hS : S ∈ generalStochastic ℝ ι) {x : ι × Fin 2 → ℝ} :
    x ∈ liftedZeroSumHyperplane ι ↔
      ((Sᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ x) ∈ liftedZeroSumHyperplane ι := by
  rw [liftedZeroSumHyperplane_def, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  refine forall_congr' fun j ↦ ?_
  have hdot :
      liftedOnesVec ι j ⬝ᵥ ((Sᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ x) =
        liftedOnesVec ι j ⬝ᵥ x := by
    rw [liftedOnesVec_dotProduct, liftedOnesVec_dotProduct]
    calc ∑ i : ι, ((Sᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ x) (i, j)
        = (1 : ι → ℝ) ⬝ᵥ (Sᵀ *ᵥ fun k ↦ x (k, j)) := by
          simp [kronecker_one_mulVec_apply, dotProduct]
      _ = (S *ᵥ (1 : ι → ℝ)) ⬝ᵥ fun k ↦ x (k, j) := by
          rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose]
      _ = (1 : ι → ℝ) ⬝ᵥ fun k ↦ x (k, j) := by rw [mem_generalStochastic.mp hS]
      _ = ∑ k : ι, x (k, j) := by simp [dotProduct]
  rw [hdot]

/-- Action of `Sᵀ ⊗ₖ 1` on any lifted half-difference vector has $\ell_1$ norm bounded above by
`ergodicCoeff S`. -/
theorem vecNormL1_kroneckerTranspose_liftedDiffHalfVec_le {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] (S : Matrix ι ι ℝ) (p q : ι) (j : Fin 2) :
    vecNormL1
        (((Sᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ liftedDiffHalfVec p q j)) ≤
      ergodicCoeff S := by
  rw [vecNormL1_prod_right, Finset.sum_eq_single j]
  · rw [vecNormL1_real_eq]
    have hslice : ∀ i : ι,
        ((Sᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ liftedDiffHalfVec p q j) (i, j) =
          (S p i - S q i) / 2 := fun i ↦ by
      rw [kronecker_one_mulVec_apply]
      have hfun : (fun k : ι ↦ liftedDiffHalfVec p q j (k, j)) = diffHalfVec p q := by
        ext k; simp
      rw [hfun, diffHalfVec_def, mulVec_smul, mulVec_sub, mulVec_single_one, mulVec_single_one]
      simp [div_eq_inv_mul]
    have hsum :
        (∑ i : ι,
            |((Sᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ liftedDiffHalfVec p q j) (i, j)|) =
          (∑ i : ι, |S p i - S q i|) / 2 := by
      simp_rw [hslice, abs_div, Nat.abs_ofNat, ← Finset.sum_div]
    rw [hsum, ergodicCoeff_def]
    exact Finset.le_sup' (fun pq : ι × ι ↦ (∑ i : ι, |S pq.1 i - S pq.2 i|) / 2)
      (Finset.mem_univ (p, q))
  · intro a _ haj
    have hzero :
        (fun i : ι ↦
          ((Sᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ liftedDiffHalfVec p q j) (i, a)) = 0 := by
      ext i; rw [kronecker_one_mulVec_apply]
      have hfun : (fun k : ι ↦ liftedDiffHalfVec p q j (k, a)) = 0 := by ext k; simp [haj]
      rw [hfun, mulVec_zero]
    rw [hzero, vecNormL1_zero]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

/-- Convex-hull contraction bound: for any matrix `S` on a nonempty finite index type and any
`x ∈ convexHull ℝ (liftedDiffHalfVertices ι)`, the $\ell_1$ norm of `(Sᵀ ⊗ₖ 1) *ᵥ x` is at
most `ergodicCoeff S`. -/
theorem vecNormL1_kroneckerTranspose_mulVec_le_ergodicCoeff {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] (S : Matrix ι ι ℝ) {x : ι × Fin 2 → ℝ}
    (hx : x ∈ convexHull ℝ (liftedDiffHalfVertices ι)) :
    vecNormL1 (((Sᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ x)) ≤ ergodicCoeff S := by
  refine convexHull_min ?_
    (convex_vecNormL1_mulVec_le (Sᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) (ergodicCoeff_nonneg S)) hx
  rintro _ ⟨p, q, -, j, rfl⟩
  exact vecNormL1_kroneckerTranspose_liftedDiffHalfVec_le S p q j

/-- Homogeneous $\ell_1$ contraction bound on `liftedZeroSumHyperplane ι`: for every
`x ∈ liftedZeroSumHyperplane ι`, the $\ell_1$ norm of `(Sᵀ ⊗ₖ 1) *ᵥ x` is bounded above by
`ergodicCoeff S * vecNormL1 x`. -/
theorem vecNormL1_kroneckerTranspose_mulVec_le_ergodicCoeff_mul {ι : Type*} [Fintype ι]
    [Nonempty ι] (S : Matrix ι ι ℝ) {x : ι × Fin 2 → ℝ}
    (hx : x ∈ liftedZeroSumHyperplane ι) :
    vecNormL1 (((Sᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ x)) ≤
      ergodicCoeff S * vecNormL1 x := by
  classical
  rcases subsingleton_or_nontrivial ι with hSub | hNontriv
  · have hx0 : x = 0 := by
      ext ⟨i, j⟩
      have hsum := (mem_liftedZeroSumHyperplane_iff.mp hx) j
      have hsingle : ∑ k : ι, x (k, j) = x (i, j) :=
        Finset.sum_eq_single i (fun k _ hki ↦ (hki (Subsingleton.elim k i)).elim)
          (fun hi ↦ (hi (Finset.mem_univ i)).elim)
      simp only [Pi.zero_apply]; linarith
    simp [hx0]
  · by_cases hnorm : vecNormL1 x = 0
    · rw [vecNormL1_eq_zero_iff.mp hnorm]; simp
    · have hpos : 0 < vecNormL1 x :=
        lt_of_le_of_ne (vecNormL1_nonneg x) (Ne.symm hnorm)
      set r := vecNormL1 x
      have hmem : r⁻¹ • x ∈ convexHull ℝ (liftedDiffHalfVertices ι) := by
        rw [← liftedZeroSumCrosspolytope_eq_convexHull, liftedZeroSumCrosspolytope_def,
          Set.mem_inter_iff, mem_crosspolytope_iff]
        refine ⟨?_, smul_mem_liftedZeroSumHyperplane r⁻¹ hx⟩
        rw [vecNormL1_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hnorm]
      have hle := vecNormL1_kroneckerTranspose_mulVec_le_ergodicCoeff S hmem
      rw [mulVec_smul, vecNormL1_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
        inv_mul_le_iff₀ hpos, mul_comm] at hle
      exact hle

/-- Quantitative contraction of `convexHull ℝ (liftedDiffHalfVertices ι)` under
`(1 - A.outLaplacian)ᵀ ⊗ₖ 1` for a neighbor-shared general coupling matrix `A` with parameters
`(α, β)`: the image lies inside
`(1 - α + 2 * β) • convexHull ℝ (liftedDiffHalfVertices ι)`. -/
theorem kroneckerTranspose_image_subset_smul_liftedPolytope {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nontrivial ι] {α β : ℝ} {A : Matrix ι ι ℝ}
    (hA : IsGeneralCouplingMatrix α β A) (hns : IsNeighborShared A) :
    ((1 - A.outLaplacian)ᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVec ''
        convexHull ℝ (liftedDiffHalfVertices ι) ⊆
      (1 - α + 2 * β) • convexHull ℝ (liftedDiffHalfVertices ι) := by
  rintro _ ⟨x, hx, rfl⟩
  have hc : 0 ≤ 1 - α + 2 * β := by linarith [hA.alpha_le_half, hA.beta_nonneg]
  rw [mem_smul_liftedZeroSumCrosspolytope_iff hc]
  have hx_hyp : x ∈ liftedZeroSumHyperplane ι := by
    rw [← liftedZeroSumCrosspolytope_eq_convexHull, liftedZeroSumCrosspolytope_def] at hx
    exact hx.2
  refine ⟨(vecNormL1_kroneckerTranspose_mulVec_le_ergodicCoeff (1 - A.outLaplacian) hx).trans
    (ergodicCoeff_one_sub_outLaplacian_le hA hns),
    (kroneckerTranspose_mapsTo_liftedZeroSumHyperplane
      (one_sub_outLaplacian_mem_generalStochastic A)).mp hx_hyp⟩

/-- Strict proper contraction of `convexHull ℝ (liftedDiffHalfVertices ι)` under
`(1 - A.outLaplacian)ᵀ ⊗ₖ 1` for a neighbor-shared general coupling matrix `A` on an agent set with
at least two elements. -/
theorem kroneckerTranspose_image_liftedPolytope_ssubset {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nontrivial ι] {α β : ℝ} {A : Matrix ι ι ℝ}
    (hA : IsGeneralCouplingMatrix α β A) (hns : IsNeighborShared A) :
    ((1 - A.outLaplacian)ᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVec ''
        convexHull ℝ (liftedDiffHalfVertices ι) ⊂
      convexHull ℝ (liftedDiffHalfVertices ι) := by
  have hc : 0 ≤ 1 - α + 2 * β := by linarith [hA.alpha_le_half, hA.beta_nonneg]
  have hlt : 1 - α + 2 * β < 1 := hA.one_sub_alpha_add_two_mul_beta_lt_one
  refine ⟨fun y hy ↦ ?_, fun hsup ↦ ?_⟩
  · obtain ⟨hnorm, hhyp⟩ := (mem_smul_liftedZeroSumCrosspolytope_iff hc).mp
      (kroneckerTranspose_image_subset_smul_liftedPolytope hA hns hy)
    rw [← liftedZeroSumCrosspolytope_eq_convexHull, liftedZeroSumCrosspolytope_def]
    exact ⟨mem_crosspolytope_iff.mpr (hnorm.trans hlt.le), hhyp⟩
  · obtain ⟨p, q, hpq⟩ := exists_pair_ne ι
    let v : ι × Fin 2 → ℝ := liftedDiffHalfVec p q 0
    have hv_mem : v ∈ convexHull ℝ (liftedDiffHalfVertices ι) :=
      subset_convexHull ℝ _ (liftedDiffHalfVec_mem_liftedDiffHalfVertices hpq 0)
    have hv_le : vecNormL1 v ≤ 1 - α + 2 * β :=
      ((mem_smul_liftedZeroSumCrosspolytope_iff hc).mp
        (kroneckerTranspose_image_subset_smul_liftedPolytope hA hns (hsup hv_mem))).1
    have hv_one : vecNormL1 v = 1 := vecNormL1_liftedDiffHalfVec_of_ne hpq 0
    linarith

/-- Time-indexed strict proper contraction of `convexHull ℝ (liftedDiffHalfVertices ι)`
under `(1 - (A k).outLaplacian)ᵀ ⊗ₖ 1` when `A k` is a neighbor-shared general coupling matrix. -/
theorem kroneckerTranspose_image_liftedPolytope_ssubset_at {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nontrivial ι] {α β : ℝ} (A : ℕ → Matrix ι ι ℝ) (k : ℕ)
    (hA : IsGeneralCouplingMatrix α β (A k)) (hns : IsNeighborShared (A k)) :
    ((1 - (A k).outLaplacian)ᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVec ''
        convexHull ℝ (liftedDiffHalfVertices ι) ⊂
      convexHull ℝ (liftedDiffHalfVertices ι) :=
  kroneckerTranspose_image_liftedPolytope_ssubset hA hns

end KroneckerContraction

/-! ### 2. Bounded-Negative-Part $\ell_1$ Estimate and Inclined-Section Identity -/

section InclinedSection

/-- Homogeneous $\ell_1$ amplification bound for `S ∈ generalStochasticBeta ι β`: for every stacked
vector `x`, `vecNormL1 (((Sᵀ ⊗ₖ 1) *ᵥ x)) ≤ (1 + 2 * β) * vecNormL1 x`. -/
theorem vecNormL1_kroneckerTranspose_mulVec_le_one_add_two_mul_mul {ι : Type*} [Fintype ι]
    {β : ℝ} {S : Matrix ι ι ℝ} (hS : S ∈ generalStochasticBeta ι β) (x : ι × Fin 2 → ℝ) :
    vecNormL1 (((Sᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ x)) ≤
      (1 + 2 * β) * vecNormL1 x := by
  rw [vecNormL1_real_eq, vecNormL1_real_eq]
  calc ∑ ia : ι × Fin 2, |((Sᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ x) ia|
      ≤ ∑ ia : ι × Fin 2, ∑ jb : ι × Fin 2,
          |(Sᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) ia jb * x jb| :=
        Finset.sum_le_sum fun ia _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ = ∑ jb : ι × Fin 2,
          (∑ ia : ι × Fin 2, |(Sᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) ia jb|) * |x jb| := by
        simp_rw [abs_mul]; rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul]
    _ ≤ ∑ jb : ι × Fin 2, (1 + 2 * β) * |x jb| := by
        refine Finset.sum_le_sum fun ⟨j, b⟩ _ ↦ mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        rw [Fintype.sum_prod_type]
        have hcol : ∀ i : ι,
            ∑ a : Fin 2, |(Sᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) (i, a) (j, b)| = |S j i| :=
          fun i ↦ by
          rw [Finset.sum_eq_single b]
          · simp
          · intro a _ hab; rw [kronecker_apply, Matrix.one_apply_ne hab, mul_zero, abs_zero]
          · intro hb; exact (hb (Finset.mem_univ b)).elim
        simp_rw [hcol]
        exact sum_abs_row_le_of_mem_generalStochasticBeta hS j
    _ = (1 + 2 * β) * ∑ jb : ι × Fin 2, |x jb| := (Finset.mul_sum _ _ _).symm

/-- Crosspolytope $\ell_1$ bound for `S ∈ generalStochasticBeta ι β` on a nonempty finite index
type: every `x ∈ crosspolytope (ι × Fin 2)` satisfies
`vecNormL1 (((Sᵀ ⊗ₖ 1) *ᵥ x)) ≤ 1 + 2 * β`. -/
theorem vecNormL1_kroneckerTranspose_mulVec_le_one_add_two_mul {ι : Type*} [Fintype ι]
    [Nonempty ι] {β : ℝ} {S : Matrix ι ι ℝ} (hS : S ∈ generalStochasticBeta ι β)
    {x : ι × Fin 2 → ℝ} (hx : x ∈ crosspolytope (ι × Fin 2)) :
    vecNormL1 (((Sᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ x)) ≤ 1 + 2 * β := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hnn : 0 ≤ 1 + 2 * β :=
    (Finset.sum_nonneg fun j _ ↦ abs_nonneg (S i₀ j)).trans
      (sum_abs_row_le_of_mem_generalStochasticBeta hS i₀)
  exact (vecNormL1_kroneckerTranspose_mulVec_le_one_add_two_mul_mul hS x).trans
    ((mul_le_mul_of_nonneg_left (mem_crosspolytope_iff.mp hx) hnn).trans_eq (mul_one _))

/-- Exact inclined-section identity for any `S ∈ generalStochastic ℝ ι` on a finite agent set with
at least two elements: the image of `convexHull ℝ (liftedDiffHalfVertices ι)` under
`Sᵀ ⊗ₖ 1` equals the intersection of the image of `crosspolytope (ι × Fin 2)` with
`liftedZeroSumHyperplane ι`. -/
theorem kroneckerTranspose_image_liftedPolytope_eq_inter {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nontrivial ι] {S : Matrix ι ι ℝ} (hS : S ∈ generalStochastic ℝ ι) :
    ((Sᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVec ''
        convexHull ℝ (liftedDiffHalfVertices ι)) =
      ((Sᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVec '' crosspolytope (ι × Fin 2)) ∩
        liftedZeroSumHyperplane ι := by
  rw [← liftedZeroSumCrosspolytope_eq_convexHull, liftedZeroSumCrosspolytope_def]
  ext y
  simp only [Set.mem_image, Set.mem_inter_iff]
  exact ⟨fun ⟨x, ⟨hxP, hxH⟩, hy⟩ ↦
      ⟨⟨x, hxP, hy⟩, hy ▸ (kroneckerTranspose_mapsTo_liftedZeroSumHyperplane hS).mp hxH⟩,
    fun ⟨⟨x, hxP, hy⟩, hyH⟩ ↦
      ⟨x, ⟨hxP, (kroneckerTranspose_mapsTo_liftedZeroSumHyperplane hS).mpr (hy ▸ hyH)⟩, hy⟩⟩

/-- Time-indexed inclined-section identity for `1 - (A k).outLaplacian`: on any finite agent set
with at least two elements, the image of `convexHull ℝ (liftedDiffHalfVertices ι)` under
`(1 - (A k).outLaplacian)ᵀ ⊗ₖ 1` equals the intersection of the image of
`crosspolytope (ι × Fin 2)` with `liftedZeroSumHyperplane ι`. -/
theorem kroneckerTranspose_image_outLaplacian_eq_inter {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nontrivial ι] (A : ℕ → Matrix ι ι ℝ) (k : ℕ) :
    (((1 - (A k).outLaplacian)ᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVec ''
        convexHull ℝ (liftedDiffHalfVertices ι)) =
      (((1 - (A k).outLaplacian)ᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVec ''
          crosspolytope (ι × Fin 2)) ∩
        liftedZeroSumHyperplane ι :=
  kroneckerTranspose_image_liftedPolytope_eq_inter
    (one_sub_outLaplacian_mem_generalStochastic (A k))

end InclinedSection

/-! ### 3. Planar Misalignment Polar Enclosures and Centered Projections -/

section PolarEnclosures

private lemma dotProduct_le_half_sum_sq {α : Type*} [Fintype α] (u v : α → ℝ) :
    u ⬝ᵥ v ≤ ((∑ m, (u m) ^ 2) + ∑ m, (v m) ^ 2) / 2 := by
  have hterm : ∀ m : α, u m * v m ≤ ((u m) ^ 2 + (v m) ^ 2) / 2 := fun m ↦ by
    nlinarith [sq_nonneg (u m - v m)]
  calc u ⬝ᵥ v = ∑ m, u m * v m := rfl
    _ ≤ ∑ m, ((u m) ^ 2 + (v m) ^ 2) / 2 := Finset.sum_le_sum fun m _ ↦ hterm m
    _ = ((∑ m, (u m) ^ 2) + ∑ m, (v m) ^ 2) / 2 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib]

private lemma liftedPolytope_subset_crosspolytope {ι : Type*} [Fintype ι] [DecidableEq ι] :
    convexHull ℝ (liftedDiffHalfVertices ι) ⊆ crosspolytope (ι × Fin 2) :=
  convexHull_min
    (liftedDiffHalfVertices_subset_liftedZeroSumCrosspolytope.trans
      (by rw [liftedZeroSumCrosspolytope_def]; exact Set.inter_subset_left))
    (convex_crosspolytope (ι × Fin 2))

private lemma sum_sq_le_one_of_mem_crosspolytope {α : Type*} [Fintype α] {x : α → ℝ}
    (hx : x ∈ crosspolytope α) :
    ∑ m, (x m) ^ 2 ≤ 1 := by
  calc ∑ m, (x m) ^ 2 ≤ (vecNormL1 x) ^ 2 := sum_sq_le_sq_vecNormL1 x
    _ ≤ 1 ^ 2 := sq_le_sq' (by linarith [vecNormL1_nonneg x]) (mem_crosspolytope_iff.mp hx)
    _ = 1 := one_pow 2

/-- Monotone image inclusion under `agentRotBlock (θ k)`: the image of
`convexHull ℝ (liftedDiffHalfVertices ι)` is contained in the image of
`crosspolytope (ι × Fin 2)`. -/
theorem agentRotBlock_image_liftedPolytope_subset {ι : Type*} [Fintype ι] [DecidableEq ι]
    (θ : ℕ → ι → ℝ) (k : ℕ) :
    (agentRotBlock (θ k)).mulVec '' convexHull ℝ (liftedDiffHalfVertices ι) ⊆
      (agentRotBlock (θ k)).mulVec '' crosspolytope (ι × Fin 2) :=
  Set.image_mono liftedPolytope_subset_crosspolytope

/-- Polar enclosure of the rotated crosspolytope: for any misalignment sequence `θ` and step `k`,
`(agentRotBlock (θ k)).mulVec '' crosspolytope (ι × Fin 2)` is contained in
`dotProductPolar (crosspolytope (ι × Fin 2))`. -/
theorem agentRotBlock_image_crosspolytope_subset_polar {ι : Type*} [Fintype ι] [DecidableEq ι]
    (θ : ℕ → ι → ℝ) (k : ℕ) :
    (agentRotBlock (θ k)).mulVec '' crosspolytope (ι × Fin 2) ⊆
      dotProductPolar (crosspolytope (ι × Fin 2)) := by
  rintro _ ⟨x, hx, rfl⟩
  refine mem_dotProductPolar_iff.mpr fun y hy ↦ ?_
  have hx_sq : ∑ ia, ((agentRotBlock (θ k) *ᵥ x) ia) ^ 2 ≤ 1 :=
    (sum_sq_agentRotBlock_mulVec (θ k) x).trans_le (sum_sq_le_one_of_mem_crosspolytope hx)
  have hy_sq : ∑ ia, (y ia) ^ 2 ≤ 1 := sum_sq_le_one_of_mem_crosspolytope hy
  linarith [dotProduct_le_half_sum_sq (agentRotBlock (θ k) *ᵥ x) y]

/-- Two-step polar enclosure chain under `agentRotBlock (θ k)`:
`(agentRotBlock (θ k)) '' conv(V̄) ⊆ (agentRotBlock (θ k)) '' P_{2N} ⊆ P_{2N}^∘`. -/
theorem agentRotBlock_image_subset_polar {ι : Type*} [Fintype ι] [DecidableEq ι]
    (θ : ℕ → ι → ℝ) (k : ℕ) :
    (agentRotBlock (θ k)).mulVec '' convexHull ℝ (liftedDiffHalfVertices ι) ⊆
        (agentRotBlock (θ k)).mulVec '' crosspolytope (ι × Fin 2) ∧
      (agentRotBlock (θ k)).mulVec '' crosspolytope (ι × Fin 2) ⊆
        dotProductPolar (crosspolytope (ι × Fin 2)) :=
  ⟨agentRotBlock_image_liftedPolytope_subset θ k,
    agentRotBlock_image_crosspolytope_subset_polar θ k⟩

/-- Applying the planar centering projector `formationProj ι` maps every stacked vector into
`liftedZeroSumHyperplane ι`. -/
theorem formationProj_mulVec_mem_liftedZeroSumHyperplane {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι × Fin 2 → ℝ) :
    formationProj ι *ᵥ v ∈ liftedZeroSumHyperplane ι := by
  rw [mem_liftedZeroSumHyperplane_iff, formationProj_def]
  intro j
  simp_rw [kronecker_one_mulVec_apply]
  simpa [dotProduct] using const_dotProduct_consensusProjMatrix (ι := ι) 1 (fun k ↦ v (k, j))

/-- Centered rotation polar enclosure: for every misalignment sequence `θ` and step `k`,
`formationProj ι * agentRotBlock (θ k)` maps `convexHull ℝ (liftedDiffHalfVertices ι)` into
`dotProductPolar (crosspolytope (ι × Fin 2)) ∩ liftedZeroSumHyperplane ι`. -/
theorem formationProj_mul_agentRotBlock_image_subset {ι : Type*} [Fintype ι] [DecidableEq ι]
    (θ : ℕ → ι → ℝ) (k : ℕ) :
    (formationProj ι * agentRotBlock (θ k)).mulVec ''
        convexHull ℝ (liftedDiffHalfVertices ι) ⊆
      dotProductPolar (crosspolytope (ι × Fin 2)) ∩ liftedZeroSumHyperplane ι := by
  rintro _ ⟨x, hx, rfl⟩
  have hx_cross : x ∈ crosspolytope (ι × Fin 2) := liftedPolytope_subset_crosspolytope hx
  rw [← mulVec_mulVec]
  refine ⟨mem_dotProductPolar_iff.mpr fun y hy ↦ ?_,
    formationProj_mulVec_mem_liftedZeroSumHyperplane _⟩
  have hproj_sq : ∑ ia, ((formationProj ι *ᵥ (agentRotBlock (θ k) *ᵥ x)) ia) ^ 2 ≤ 1 :=
    (sum_sq_formationProj_mulVec_le _).trans
      ((sum_sq_agentRotBlock_mulVec (θ k) x).trans_le (sum_sq_le_one_of_mem_crosspolytope hx_cross))
  have hy_sq : ∑ ia, (y ia) ^ 2 ≤ 1 := sum_sq_le_one_of_mem_crosspolytope hy
  linarith [dotProduct_le_half_sum_sq (formationProj ι *ᵥ (agentRotBlock (θ k) *ᵥ x)) y]

end PolarEnclosures

/-! ### 4. Step-Size Return Inclusions and Aligned Laplacian Contraction -/

section StepSizeInclusions

/-- On any nonempty finite agent set `ι`, the induced $\ell_1$ operator norm of `formationProj ι`
equals `2 * (1 - (Fintype.card ι : ℝ)⁻¹)`. -/
theorem maxColL1Norm_formationProj_eq {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    maxColL1Norm (formationProj ι) = 2 * (1 - (Fintype.card ι : ℝ)⁻¹) := by
  set N : ℝ := (Fintype.card ι : ℝ)
  have hcard_pos : 0 < Fintype.card ι := Fintype.card_pos
  have hN_pos : 0 < N := Nat.cast_pos.mpr hcard_pos
  have hN_ge_one : 1 ≤ N := Nat.one_le_cast.mpr hcard_pos
  have hinv_le : N⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN_ge_one
  rw [maxColL1Norm_eq_sup']
  have hcol : ∀ jb : ι × Fin 2,
      (∑ ia : ι × Fin 2, |formationProj ι ia jb|) = 2 * (1 - N⁻¹) := fun ⟨j, b⟩ ↦ by
    rw [formationProj_def, Fintype.sum_prod_type]
    have hinner : ∀ i : ι,
        (∑ a : Fin 2,
            |(consensusProjMatrix ι ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) (i, a) (j, b)|) =
          |consensusProjMatrix ι i j| := fun i ↦ by
      rw [Finset.sum_eq_single b]
      · simp
      · intro a _ hab; rw [kronecker_apply, Matrix.one_apply_ne hab, mul_zero, abs_zero]
      · intro hb; exact (hb (Finset.mem_univ b)).elim
    simp_rw [hinner]
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ |consensusProjMatrix ι i j|)
      (Finset.mem_univ j)]
    have hdiag : |consensusProjMatrix ι j j| = 1 - N⁻¹ := by
      rw [consensusProjMatrix_apply]; simp only [↓reduceIte]
      exact abs_of_nonneg (sub_nonneg.mpr hinv_le)
    have hoff : (∑ i ∈ Finset.univ.erase j, |consensusProjMatrix ι i j|) = (N - 1) * N⁻¹ := by
      have hterm : ∀ i ∈ Finset.univ.erase j, |consensusProjMatrix ι i j| = N⁻¹ := fun i hi ↦ by
        rw [consensusProjMatrix_apply]
        simp only [(Finset.mem_erase.mp hi).1, ↓reduceIte, zero_sub, abs_neg]
        exact abs_of_nonneg (inv_nonneg.mpr hN_pos.le)
      rw [Finset.sum_congr rfl hterm, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ j),
        Finset.card_univ, nsmul_eq_mul, Nat.cast_sub hcard_pos, Nat.cast_one]
    rw [hdiag, hoff]
    calc 1 - N⁻¹ + (N - 1) * N⁻¹ = 1 - N⁻¹ + (N * N⁻¹ - N⁻¹) := by ring
      _ = 2 * (1 - N⁻¹) := by rw [mul_inv_cancel₀ hN_pos.ne']; ring
  simp_rw [hcol]
  exact Finset.sup'_const Finset.univ_nonempty _

/-- Upper bound `maxColL1Norm (formationProj ι) ≤ 2 * (1 - (Fintype.card ι : ℝ)⁻¹)` on a nonempty
finite agent set. -/
theorem maxColL1Norm_formationProj_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    maxColL1Norm (formationProj ι) ≤ 2 * (1 - (Fintype.card ι : ℝ)⁻¹) :=
  (maxColL1Norm_formationProj_eq (ι := ι)).le

/-- The induced $\ell_1$ operator norm of `agentRotBlock θ` is at most $\sqrt{2}$. -/
theorem maxColL1Norm_agentRotBlock_le {ι : Type*} [Fintype ι] [DecidableEq ι] (θ : ι → ℝ) :
    maxColL1Norm (agentRotBlock θ) ≤ Real.sqrt 2 := by
  refine (maxColL1Norm_le_iff _).mpr ⟨Real.sqrt_nonneg 2, ?_⟩
  rintro ⟨j, b⟩
  rw [colL1Norm_def, Fintype.sum_prod_type, Finset.sum_eq_single j]
  · have hcol : (∑ a : Fin 2, ‖agentRotBlock θ (j, a) (j, b)‖) =
        |Real.cos (θ j)| + |Real.sin (θ j)| := by
      fin_cases b <;> simp [Fin.sum_univ_two, Real.norm_eq_abs, add_comm]
    rw [hcol]
    refine Real.le_sqrt_of_sq_le ?_
    have hcs := Real.cos_sq_add_sin_sq (θ j)
    have hdiff : 0 ≤ (|Real.cos (θ j)| - |Real.sin (θ j)|) ^ 2 := sq_nonneg _
    have hsq_cos : |Real.cos (θ j)| ^ 2 = Real.cos (θ j) ^ 2 := sq_abs _
    have hsq_sin : |Real.sin (θ j)| ^ 2 = Real.sin (θ j) ^ 2 := sq_abs _
    nlinarith
  · intro i _ hij; exact Finset.sum_eq_zero fun a _ ↦ by simp [hij]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

/-- Vector $\ell_1$ amplification bound under `agentRotBlock θ`:
`vecNormL1 (agentRotBlock θ *ᵥ x) ≤ Real.sqrt 2 * vecNormL1 x`. -/
theorem vecNormL1_agentRotBlock_mulVec_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (θ : ι → ℝ) (x : ι × Fin 2 → ℝ) :
    vecNormL1 (agentRotBlock θ *ᵥ x) ≤ Real.sqrt 2 * vecNormL1 x :=
  (vecNormL1_mulVec_le_maxColL1Norm (agentRotBlock θ) x).trans
    (mul_le_mul_of_nonneg_right (maxColL1Norm_agentRotBlock_le θ) (vecNormL1_nonneg x))

/-- Step-size return inclusion for `h k • (formationProj ι * agentRotBlock (θ k))`: on an agent set
with at least two elements and `h k ∈ (0, 1 / (2 * card ι)]`, the image of
`convexHull ℝ (liftedDiffHalfVertices ι)` lies inside
`convexHull ℝ (liftedDiffHalfVertices ι)`. -/
theorem smul_formationProj_agentRotBlock_image_subset {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nontrivial ι] (θ : ℕ → ι → ℝ) (h : ℕ → ℝ) (k : ℕ)
    (hh : h k ∈ Set.Ioc 0 (1 / (2 * (Fintype.card ι : ℝ)))) :
    (h k • (formationProj ι * agentRotBlock (θ k))).mulVec ''
        convexHull ℝ (liftedDiffHalfVertices ι) ⊆
      convexHull ℝ (liftedDiffHalfVertices ι) := by
  rintro _ ⟨x, hx, rfl⟩
  rw [smul_mulVec]
  obtain ⟨hpolar, hhyp⟩ := formationProj_mul_agentRotBlock_image_subset θ k ⟨x, hx, rfl⟩
  rw [← liftedZeroSumCrosspolytope_eq_convexHull, liftedZeroSumCrosspolytope_def]
  exact ⟨smul_dotProductPolar_crosspolytope_subset hh ⟨_, hpolar, rfl⟩,
    smul_mem_liftedZeroSumHyperplane (h k) hhyp⟩

/-- Step-size return inclusion for
`h k • (formationProj ι * (((1 - (A k).outLaplacian)ᵀ ⊗ₖ 1) * agentRotBlock (θ k)))`: when `A k`
is a general coupling matrix on an agent set with at least two elements and
`h k ∈ (0, 1 / (2 * card ι)]`, the image of `convexHull ℝ (liftedDiffHalfVertices ι)` lies
inside `convexHull ℝ (liftedDiffHalfVertices ι)`. -/
theorem smul_formationProj_kroneckerTranspose_agentRotBlock_image_subset {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nontrivial ι] {α β : ℝ}
    (A : ℕ → Matrix ι ι ℝ) (θ : ℕ → ι → ℝ) (h : ℕ → ℝ) (k : ℕ)
    (hA : IsGeneralCouplingMatrix α β (A k))
    (hh : h k ∈ Set.Ioc 0 (1 / (2 * (Fintype.card ι : ℝ)))) :
    (h k • (formationProj ι *
        (((1 - (A k).outLaplacian)ᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
          agentRotBlock (θ k)))).mulVec ''
        convexHull ℝ (liftedDiffHalfVertices ι) ⊆
      convexHull ℝ (liftedDiffHalfVertices ι) := by
  rintro _ ⟨x, hx, rfl⟩
  have hx_norm : vecNormL1 x ≤ 1 :=
    mem_crosspolytope_iff.mp (liftedPolytope_subset_crosspolytope hx)
  rw [smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
    ← liftedZeroSumCrosspolytope_eq_convexHull, liftedZeroSumCrosspolytope_def]
  refine ⟨mem_crosspolytope_iff.mpr ?_,
    smul_mem_liftedZeroSumHyperplane (h k)
      (formationProj_mulVec_mem_liftedZeroSumHyperplane _)⟩
  set w₁ : ι × Fin 2 → ℝ := agentRotBlock (θ k) *ᵥ x
  set w₂ : ι × Fin 2 → ℝ :=
    ((1 - (A k).outLaplacian)ᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ w₁
  set w₃ : ι × Fin 2 → ℝ := formationProj ι *ᵥ w₂
  have hw₁ : vecNormL1 w₁ ≤ 8 / 3 := by
    have hsqrt : Real.sqrt 2 ≤ 8 / 3 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    calc vecNormL1 w₁ ≤ Real.sqrt 2 * vecNormL1 x := vecNormL1_agentRotBlock_mulVec_le (θ k) x
      _ ≤ Real.sqrt 2 * 1 := mul_le_mul_of_nonneg_left hx_norm (Real.sqrt_nonneg 2)
      _ ≤ 8 / 3 := by linarith
  have hw₂ : vecNormL1 w₂ ≤ 4 := by
    have hSβ := one_sub_outLaplacian_mem_generalStochasticBeta hA
    have hβ_le : 1 + 2 * β ≤ 3 / 2 := by linarith [hA.beta_lt_half_alpha, hA.alpha_le_half]
    have hβ_nn : 0 ≤ 1 + 2 * β := by linarith [hA.beta_nonneg]
    calc vecNormL1 w₂ ≤ (1 + 2 * β) * vecNormL1 w₁ :=
          vecNormL1_kroneckerTranspose_mulVec_le_one_add_two_mul_mul hSβ w₁
      _ ≤ (3 / 2) * (8 / 3) := mul_le_mul hβ_le hw₁ (vecNormL1_nonneg w₁) (by norm_num)
      _ = 4 := by norm_num
  set N : ℝ := (Fintype.card ι : ℝ)
  have hN_ge_two : 2 ≤ N := Nat.ofNat_le_cast.mpr (Fintype.one_lt_card (α := ι))
  have hN_pos : 0 < N := by linarith
  have hh_proj : h k * maxColL1Norm (formationProj ι) ≤ 1 / 4 := by
    have hprod_le :
        h k * maxColL1Norm (formationProj ι) ≤ (1 / (2 * N)) * (2 * (1 - N⁻¹)) :=
      mul_le_mul hh.2 maxColL1Norm_formationProj_le (maxColL1Norm_nonneg _) (by positivity)
    have hrat_eq : (1 / (2 * N)) * (2 * (1 - N⁻¹)) = (N - 1) / N ^ 2 := by
      have hN_ne : N ≠ 0 := hN_pos.ne'
      field_simp
    have hrat_le : (N - 1) / N ^ 2 ≤ 1 / 4 := by
      rw [div_le_iff₀ (sq_pos_of_pos hN_pos)]
      nlinarith [sq_nonneg (N - 2)]
    exact hprod_le.trans (hrat_eq.trans_le hrat_le)
  have hw₃ : vecNormL1 w₃ ≤ maxColL1Norm (formationProj ι) * vecNormL1 w₂ :=
    vecNormL1_mulVec_le_maxColL1Norm (formationProj ι) w₂
  rw [vecNormL1_smul, Real.norm_of_nonneg hh.1.le]
  calc h k * vecNormL1 w₃
      ≤ h k * (maxColL1Norm (formationProj ι) * vecNormL1 w₂) :=
        mul_le_mul_of_nonneg_left hw₃ hh.1.le
    _ = (h k * maxColL1Norm (formationProj ι)) * vecNormL1 w₂ := (mul_assoc _ _ _).symm
    _ ≤ (1 / 4) * 4 := mul_le_mul hh_proj hw₂ (vecNormL1_nonneg w₂) (by norm_num)
    _ = 1 := by norm_num

/-- Combined step-size return inclusions into `convexHull ℝ (liftedDiffHalfVertices ι)` for
both `h k • (formationProj ι * agentRotBlock (θ k))` and
`h k • (formationProj ι * (((1 - (A k).outLaplacian)ᵀ ⊗ₖ 1) * agentRotBlock (θ k)))`. -/
theorem smul_formationProj_images_subset_liftedPolytope {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nontrivial ι] {α β : ℝ}
    (A : ℕ → Matrix ι ι ℝ) (θ : ℕ → ι → ℝ) (h : ℕ → ℝ) (k : ℕ)
    (hA : IsGeneralCouplingMatrix α β (A k))
    (hh : h k ∈ Set.Ioc 0 (1 / (2 * (Fintype.card ι : ℝ)))) :
    (h k • (formationProj ι * agentRotBlock (θ k))).mulVec ''
        convexHull ℝ (liftedDiffHalfVertices ι) ⊆
      convexHull ℝ (liftedDiffHalfVertices ι) ∧
    (h k • (formationProj ι *
        (((1 - (A k).outLaplacian)ᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
          agentRotBlock (θ k)))).mulVec ''
        convexHull ℝ (liftedDiffHalfVertices ι) ⊆
      convexHull ℝ (liftedDiffHalfVertices ι) :=
  ⟨smul_formationProj_agentRotBlock_image_subset θ h k hh,
    smul_formationProj_kroneckerTranspose_agentRotBlock_image_subset A θ h k hA hh⟩

/-- Aligned one-step Laplacian contraction on `convexHull ℝ (liftedDiffHalfVertices ι)`: for
a neighbor-shared general coupling matrix `A` with parameters `(α, β)` and step size `h ∈ (0, 1]`,
`1 - h • (A.outLaplacianᵀ ⊗ₖ 1)` contracts the $\ell_1$ norm of every `x ∈ conv(V̄)` to at most
`1 - (1 - (1 - α + 2 * β)) * h` and preserves `liftedZeroSumHyperplane ι`. -/
theorem aligned_step_mapsTo_smul_liftedPolytope {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nontrivial ι] {α β h : ℝ} {A : Matrix ι ι ℝ}
    (hA : IsGeneralCouplingMatrix α β A) (hns : IsNeighborShared A)
    (hh : h ∈ Set.Ioc 0 1) {x : ι × Fin 2 → ℝ}
    (hx : x ∈ convexHull ℝ (liftedDiffHalfVertices ι)) :
    vecNormL1
        ((1 - h • (A.outLaplacianᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ))) *ᵥ x) ≤
      1 - (1 - (1 - α + 2 * β)) * h ∧
    (1 - h • (A.outLaplacianᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ))) *ᵥ x ∈
      liftedZeroSumHyperplane ι := by
  have hx_mem : x ∈ liftedZeroSumCrosspolytope ι := by
    rwa [liftedZeroSumCrosspolytope_eq_convexHull]
  rw [liftedZeroSumCrosspolytope_def] at hx_mem
  have hx_norm : vecNormL1 x ≤ 1 := mem_crosspolytope_iff.mp hx_mem.1
  have hx_hyp : x ∈ liftedZeroSumHyperplane ι := hx_mem.2
  set y : ι × Fin 2 → ℝ := ((1 - A.outLaplacian)ᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ x
  have hdecomp :
      (1 - h • (A.outLaplacianᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ))) *ᵥ x =
        (1 - h) • x + h • y := by
    have hkron :
        ((1 - A.outLaplacian)ᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
          1 - (A.outLaplacianᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
      rw [transpose_sub, transpose_one]
      ext ⟨i, a⟩ ⟨j, b⟩
      by_cases hab : a = b
      · subst hab; by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      · simp [Matrix.one_apply, hab]
    dsimp only [y]
    rw [hkron, sub_mulVec, one_mulVec, sub_mulVec, one_mulVec, smul_mulVec, smul_sub, sub_smul,
      one_smul]
    abel
  rw [hdecomp]
  have h1h_nn : 0 ≤ 1 - h := sub_nonneg.mpr hh.2
  refine ⟨?_, ?_⟩
  · have hS_le : vecNormL1 y ≤ 1 - α + 2 * β :=
      (vecNormL1_kroneckerTranspose_mulVec_le_ergodicCoeff (1 - A.outLaplacian) hx).trans
        (ergodicCoeff_one_sub_outLaplacian_le hA hns)
    calc vecNormL1 ((1 - h) • x + h • y)
        ≤ vecNormL1 ((1 - h) • x) + vecNormL1 (h • y) := vecNormL1_add_le _ _
      _ = (1 - h) * vecNormL1 x + h * vecNormL1 y := by
          rw [vecNormL1_smul, vecNormL1_smul, Real.norm_of_nonneg h1h_nn,
            Real.norm_of_nonneg hh.1.le]
      _ ≤ (1 - h) * 1 + h * (1 - α + 2 * β) :=
          add_le_add (mul_le_mul_of_nonneg_left hx_norm h1h_nn)
            (mul_le_mul_of_nonneg_left hS_le hh.1.le)
      _ = 1 - (1 - (1 - α + 2 * β)) * h := by ring
  · exact add_mem_liftedZeroSumHyperplane
      (smul_mem_liftedZeroSumHyperplane (1 - h) hx_hyp)
      (smul_mem_liftedZeroSumHyperplane h
        ((kroneckerTranspose_mapsTo_liftedZeroSumHyperplane
          (one_sub_outLaplacian_mem_generalStochastic A)).mp hx_hyp))

/-- Polytope-dilation form of `aligned_step_mapsTo_smul_liftedPolytope`: for `h ∈ (0, 1]`,
`1 - h • (A.outLaplacianᵀ ⊗ₖ 1)` maps `convexHull ℝ (liftedDiffHalfVertices ι)` into
`(1 - (1 - (1 - α + 2 * β)) * h) • convexHull ℝ (liftedDiffHalfVertices ι)`. -/
theorem aligned_step_mem_smul_liftedPolytope {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nontrivial ι] {α β h : ℝ} {A : Matrix ι ι ℝ}
    (hA : IsGeneralCouplingMatrix α β A) (hns : IsNeighborShared A)
    (hh : h ∈ Set.Ioc 0 1) {x : ι × Fin 2 → ℝ}
    (hx : x ∈ convexHull ℝ (liftedDiffHalfVertices ι)) :
    (1 - h • (A.outLaplacianᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ))) *ᵥ x ∈
      (1 - (1 - (1 - α + 2 * β)) * h) • convexHull ℝ (liftedDiffHalfVertices ι) := by
  have hc : 0 ≤ 1 - (1 - (1 - α + 2 * β)) * h := by
    have hη_nn : 0 ≤ 1 - α + 2 * β := by linarith [hA.alpha_le_half, hA.beta_nonneg]
    have h1h_nn : 0 ≤ 1 - h := sub_nonneg.mpr hh.2
    nlinarith [hh.1]
  exact (mem_smul_liftedZeroSumCrosspolytope_iff hc).mpr
    (aligned_step_mapsTo_smul_liftedPolytope hA hns hh hx)

end StepSizeInclusions

/-! ### 5. Intended-Domain Non-Vacuity Witness on Four Planar Agents -/

section Witness

/-- Concrete `4`-agent non-vacuity witness on `signedFourAgentMatrix` (`α = 1 / 5`, `β = 2 / 25`,
maximal step size `h_k = 1 / 8` for `N = 4`, and arbitrary misalignment sequence `θ`): verifies
simultaneous strict proper contraction of `conv(V̄)` under `(1 - outLaplacian)ᵀ ⊗ₖ 1` and both
step-size return inclusions into `conv(V̄)`. -/
theorem signedFourAgentMatrix_contraction_witness (θ : ℕ → Fin 4 → ℝ) (k : ℕ) :
    (((1 - signedFourAgentMatrix.outLaplacian)ᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVec ''
        convexHull ℝ (liftedDiffHalfVertices (Fin 4))) ⊂
      convexHull ℝ (liftedDiffHalfVertices (Fin 4)) ∧
    ((1 / 8 : ℝ) • (formationProj (Fin 4) * agentRotBlock (θ k))).mulVec ''
        convexHull ℝ (liftedDiffHalfVertices (Fin 4)) ⊆
      convexHull ℝ (liftedDiffHalfVertices (Fin 4)) ∧
    ((1 / 8 : ℝ) • (formationProj (Fin 4) *
        (((1 - signedFourAgentMatrix.outLaplacian)ᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
          agentRotBlock (θ k)))).mulVec ''
        convexHull ℝ (liftedDiffHalfVertices (Fin 4)) ⊆
      convexHull ℝ (liftedDiffHalfVertices (Fin 4)) := by
  obtain ⟨-, -, hgc, hns, -, -⟩ := signedFourAgentMatrix_properties
  have hh : (1 / 8 : ℝ) ∈ Set.Ioc 0 (1 / (2 * (Fintype.card (Fin 4) : ℝ))) := by
    norm_num [Fintype.card_fin]
  obtain ⟨h1, h2⟩ := smul_formationProj_images_subset_liftedPolytope
    (fun _ ↦ signedFourAgentMatrix) θ (fun _ ↦ (1 / 8 : ℝ)) k hgc hh
  exact ⟨kroneckerTranspose_image_liftedPolytope_ssubset hgc hns, h1, h2⟩

end Witness

end Papers.arxiv_2306_02132
