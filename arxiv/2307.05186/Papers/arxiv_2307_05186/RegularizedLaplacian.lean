module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Cipolla, Jacek Gondzio, Filippo
   Zanetti, "A regularized Interior Point Method for sparse Optimal Transport on Graphs",
   arXiv:2307.05186, https://arxiv.org/abs/2307.05186v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.BlockIncidence
public import PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh
public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import PaperLib.NumericalAnalysis.LinearAlgebra.LowRankPreconditioning
public import Papers.arxiv_2307_05186.Basic

/-!
# Regularized Normal Matrix as a Shifted Weighted Graph Laplacian

Formalization of Section 4 of `arXiv:2307.05186v1`,
establishing the weighted-Laplacian structure, strict diagonal dominance, and spectral bounds for
the regularized interior-point normal-equations matrix `S_{ρ,δ} = A (Θ⁻¹ + ρ I)⁻¹ Aᵀ + δ I`:

1. **Graph orientation and weighted Laplacian matrices**: oriented edge representation
   `SimpleGraph.IsGraphOrientation` of a `SimpleGraph V` (with `Fin n`-indexed existence
   `exists_fin_isGraphOrientation`), weighted adjacency `weightedAdjMatrix`, weighted degree
   `weightedDegMatrix`, weighted Laplacian `weightedLapMatrix`, shifted weighted Laplacian
   `shiftedWeightedLap`, and exact unweighted specialization to `SimpleGraph.adjMatrix`,
   `SimpleGraph.degMatrix`, and `SimpleGraph.lapMatrix`.
2. **Weighted Laplacian representation (Lemma 1)**: exact factorization
   `graphIncMatrix src dst * Matrix.diagonal w * (graphIncMatrix src dst)ᵀ = weightedLapMatrix`,
   regularized diagonal specialization `regNormal_laplacian_eq`, direct IPM iterate bridge
   `regNormalMatrix_eq_shiftedWeightedLap`, square-root reweighted incidence matrix factorization
   `reweightedIncMatrix_mul_transpose_eq`, quadratic-form expansion
   `dotProduct_weightedLapMatrix_mulVec`, and positive semidefiniteness
   `posSemidef_weightedLapMatrix`.
3. **Strict diagonal dominance (Lemma 2)**: `isStrictlyRowDiagDominant_shiftedWeightedLap`,
   positive definiteness `posDef_shiftedWeightedLap` via
   `Matrix.IsHermitian.posDef_of_isStrictlyRowDiagDominant`, and
   `isStrictlyRowDiagDominant_regNormalMatrix` directly on `regNormalMatrix`.
4. **Unweighted Laplacian maximum-eigenvalue bound (Lemma 3)**: positivity criteria for
   `SimpleGraph.maxDegree` (`maxDegree_pos_of_connected`, `maxDegree_pos_of_card_le`),
   `maxEigenvalue_graphIncMatrix_mul_transpose_le`, `eigenvalue_graphIncMatrix_mul_transpose_le`,
   `l2_opNorm_graphIncMatrix_mul_transpose_le`, and `quadForm_graphIncMatrix_mul_transpose_le`.
5. **Spectral bounds for shifted weighted Laplacians and `S_{ρ,δ}` (Lemma 4)**: general Rayleigh,
   extremal-eigenvalue, and Euclidean operator-norm bounds (`quadForm_shiftedWeightedLap_bounds`,
   `minEigenvalue_shiftedWeightedLap_ge`, `maxEigenvalue_shiftedWeightedLap_le`,
   `l2_opNorm_shiftedWeightedLap_inv_le`, `l2_opNorm_weightedLapMatrix_le`), non-strict and strict
   Lemma 4 bounds (`eigenvalue_regNormal_bounds`, `eigenvalue_regNormal_bounds_strict`,
   `eigenvalue_regNormal_bounds_strict_of_connected`,
   `eigenvalue_regNormal_bounds_strict_of_card_le`, and their general `θ > 0` counterparts), plus
   the edgeless hypothesis-sharpness witness `exists_edgeless_connected_eigenvalue_regNormal_eq`.
6. **Concrete `K₃` non-vacuity witness**: `exists_k3_regularized_laplacian_witness`.

## Main declarations

- Graph orientation & weighted Laplacian:
  `Papers.arxiv_2307_05186.exists_fin_isGraphOrientation`,
  `Papers.arxiv_2307_05186.weightedAdjMatrix`,
  `Papers.arxiv_2307_05186.weightedDegMatrix`,
  `Papers.arxiv_2307_05186.weightedLapMatrix`,
  `Papers.arxiv_2307_05186.shiftedWeightedLap`,
  `Papers.arxiv_2307_05186.weightedAdjMatrix_ones_eq_adjMatrix`,
  `Papers.arxiv_2307_05186.weightedDegMatrix_ones_eq_degMatrix`,
  `Papers.arxiv_2307_05186.weightedLapMatrix_ones_eq_lapMatrix`,
  `Papers.arxiv_2307_05186.graphIncMatrix_mul_transpose_eq_lapMatrix`.
- Lemma 1 (weighted Laplacian representation):
  `Papers.arxiv_2307_05186.graphIncMatrix_mul_diagonal_mul_transpose`,
  `Papers.arxiv_2307_05186.regNormal_laplacian_eq`,
  `Papers.arxiv_2307_05186.regNormalMatrix_eq_shiftedWeightedLap`,
  `Papers.arxiv_2307_05186.reweightedIncMatrix`,
  `Papers.arxiv_2307_05186.reweightedIncMatrix_mul_transpose_eq`,
  `Papers.arxiv_2307_05186.dotProduct_weightedLapMatrix_mulVec`,
  `Papers.arxiv_2307_05186.posSemidef_weightedLapMatrix`.
- Lemma 2 (strict diagonal dominance):
  `Papers.arxiv_2307_05186.isStrictlyRowDiagDominant_shiftedWeightedLap`,
  `Papers.arxiv_2307_05186.posDef_shiftedWeightedLap`,
  `Papers.arxiv_2307_05186.isStrictlyRowDiagDominant_regNormalMatrix`.
- Lemma 3 (maximum Laplacian eigenvalue):
  `Papers.arxiv_2307_05186.maxDegree_pos_of_connected`,
  `Papers.arxiv_2307_05186.maxDegree_pos_of_card_le`,
  `Papers.arxiv_2307_05186.maxEigenvalue_graphIncMatrix_mul_transpose_le`,
  `Papers.arxiv_2307_05186.eigenvalue_graphIncMatrix_mul_transpose_le`,
  `Papers.arxiv_2307_05186.l2_opNorm_graphIncMatrix_mul_transpose_le`,
  `Papers.arxiv_2307_05186.quadForm_graphIncMatrix_mul_transpose_le`.
- Lemma 4 (spectral bounds & sharpness):
  `Papers.arxiv_2307_05186.quadForm_shiftedWeightedLap_bounds`,
  `Papers.arxiv_2307_05186.minEigenvalue_shiftedWeightedLap_ge`,
  `Papers.arxiv_2307_05186.maxEigenvalue_shiftedWeightedLap_le`,
  `Papers.arxiv_2307_05186.l2_opNorm_shiftedWeightedLap_inv_le`,
  `Papers.arxiv_2307_05186.l2_opNorm_weightedLapMatrix_le`,
  `Papers.arxiv_2307_05186.eigenvalue_regNormal_bounds`,
  `Papers.arxiv_2307_05186.eigenvalue_regNormal_bounds_strict`,
  `Papers.arxiv_2307_05186.eigenvalue_regNormal_bounds_strict_of_connected`,
  `Papers.arxiv_2307_05186.eigenvalue_regNormal_bounds_strict_of_card_le`,
  `Papers.arxiv_2307_05186.eigenvalue_regNormal_theta_bounds`,
  `Papers.arxiv_2307_05186.eigenvalue_regNormal_theta_bounds_strict`,
  `Papers.arxiv_2307_05186.eigenvalue_regNormal_theta_bounds_strict_of_connected`,
  `Papers.arxiv_2307_05186.eigenvalue_regNormal_theta_bounds_strict_of_card_le`,
  `Papers.arxiv_2307_05186.exists_edgeless_connected_eigenvalue_regNormal_eq`.
- Concrete witness:
  `Papers.arxiv_2307_05186.exists_k3_regularized_laplacian_witness`.

## Source correspondence

Corresponds to `arXiv:2307.05186v1`, Section 4:
- Preliminaries (unweighted graph matrices & reweighted incidence):
  `exists_fin_isGraphOrientation`, `weightedAdjMatrix`, `weightedDegMatrix`,
  `weightedLapMatrix`, `shiftedWeightedLap`, `weightedAdjMatrix_ones_eq_adjMatrix`,
  `weightedDegMatrix_ones_eq_degMatrix`, `weightedLapMatrix_ones_eq_lapMatrix`,
  `graphIncMatrix_mul_transpose_eq_lapMatrix`, `reweightedIncMatrix`,
  `reweightedIncMatrix_mul_transpose_eq`.
- Lemma 1 (, `\eqref{eq:Laplacian_IPM}`):
  `graphIncMatrix_mul_diagonal_mul_transpose`, `regNormal_laplacian_eq`,
  `regNormalMatrix_eq_shiftedWeightedLap`, `dotProduct_weightedLapMatrix_mulVec`,
  `posSemidef_weightedLapMatrix`.
- Lemma 2:
  `isStrictlyRowDiagDominant_shiftedWeightedLap`, `posDef_shiftedWeightedLap`,
  `isStrictlyRowDiagDominant_regNormalMatrix`.
- Lemma 3:
  `maxDegree_pos_of_connected`, `maxDegree_pos_of_card_le`,
  `maxEigenvalue_graphIncMatrix_mul_transpose_le`, `eigenvalue_graphIncMatrix_mul_transpose_le`,
  `l2_opNorm_graphIncMatrix_mul_transpose_le`, `quadForm_graphIncMatrix_mul_transpose_le`.
- Lemma 4 (, with standing `m ≤ n` from `eq:LP_problem` and nontrivial
  connectedness from Section 1):
  `quadForm_shiftedWeightedLap_bounds`, `minEigenvalue_shiftedWeightedLap_ge`,
  `maxEigenvalue_shiftedWeightedLap_le`, `l2_opNorm_shiftedWeightedLap_inv_le`,
  `l2_opNorm_weightedLapMatrix_le`, `eigenvalue_regNormal_bounds`,
  `eigenvalue_regNormal_bounds_strict`, `eigenvalue_regNormal_bounds_strict_of_connected`,
  `eigenvalue_regNormal_bounds_strict_of_card_le`, `eigenvalue_regNormal_theta_bounds`,
  `eigenvalue_regNormal_theta_bounds_strict`,
  `eigenvalue_regNormal_theta_bounds_strict_of_connected`,
  `eigenvalue_regNormal_theta_bounds_strict_of_card_le`,
  `exists_edgeless_connected_eigenvalue_regNormal_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2307_05186

open Optimization.InteriorPoint SimpleGraph

/-! ### 1. Graph Orientation and Weighted Laplacian Matrices -/

section GraphOrientation

/-- Every finite simple graph admits an orientation indexed by `Fin n`. -/
theorem exists_fin_isGraphOrientation {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∃ (n : ℕ) (src dst : Fin n → V), IsGraphOrientation G src dst := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let e₀ : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let S : Finset (V × V) := Finset.univ.filter fun p ↦ G.Adj p.1 p.2 ∧ e₀ p.1 < e₀ p.2
  let φ : Fin S.card ≃ S := S.equivFin.symm
  let src : Fin S.card → V := fun i ↦ (φ i).1.1
  let dst : Fin S.card → V := fun i ↦ (φ i).1.2
  have hmem : ∀ i : Fin S.card, G.Adj (src i) (dst i) ∧ e₀ (src i) < e₀ (dst i) := fun i ↦
    (Finset.mem_filter.mp (φ i).2).2
  refine ⟨S.card, src, dst, fun i ↦ (hmem i).1, fun e₁ e₂ he ↦ ?_, fun u v huv ↦ ?_⟩
  · rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact φ.injective (Subtype.ext (Prod.ext h1 h2))
    · have hlt1 : e₀ (src e₁) < e₀ (dst e₁) := (hmem e₁).2
      have hlt2 : e₀ (src e₂) < e₀ (dst e₂) := (hmem e₂).2
      rw [h1, h2] at hlt1
      exact False.elim (lt_asymm hlt1 hlt2)
  · have hne : e₀ u ≠ e₀ v := fun h ↦ G.ne_of_adj huv (e₀.injective h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpair : (u, v) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, hlt⟩
      exact ⟨φ.symm ⟨(u, v), hpair⟩, .inl (by simp [src, dst])⟩
    · have hpair : (v, u) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv.symm, hgt⟩
      exact ⟨φ.symm ⟨(v, u), hpair⟩, .inr (by simp [src, dst])⟩

end GraphOrientation

section WeightedLaplacian

variable {V E : Type*}

/-- Weighted symmetric adjacency matrix `𝒜_w` induced by edge endpoints `src, dst : E → V` and edge
weights `w : E → ℝ`: diagonal entries are `0`, and off-diagonal entry `(u, v)` sums `w e` over all
edges `e` joining `u` and `v`. -/
def weightedAdjMatrix [Fintype E] [DecidableEq V] (src dst : E → V) (w : E → ℝ) :
    Matrix V V ℝ :=
  Matrix.of fun u v ↦
    if u = v then 0 else
      ∑ e : E, if (src e = u ∧ dst e = v) ∨ (src e = v ∧ dst e = u) then w e else 0

/-- Definitional unfolding of `weightedAdjMatrix`. -/
theorem weightedAdjMatrix_def [Fintype E] [DecidableEq V] (src dst : E → V) (w : E → ℝ) :
    weightedAdjMatrix src dst w =
      Matrix.of fun u v ↦
        if u = v then 0 else
          ∑ e : E, if (src e = u ∧ dst e = v) ∨ (src e = v ∧ dst e = u) then w e else 0 := rfl

/-- Entry evaluation of `weightedAdjMatrix`. -/
@[simp, grind =] theorem weightedAdjMatrix_apply [Fintype E] [DecidableEq V]
    (src dst : E → V) (w : E → ℝ) (u v : V) :
    weightedAdjMatrix src dst w u v =
      if u = v then 0 else
        ∑ e : E, if (src e = u ∧ dst e = v) ∨ (src e = v ∧ dst e = u) then w e else 0 := rfl

/-- Every diagonal entry of `weightedAdjMatrix` is `0`. -/
theorem weightedAdjMatrix_diag [Fintype E] [DecidableEq V]
    (src dst : E → V) (w : E → ℝ) (u : V) :
    weightedAdjMatrix src dst w u u = 0 := by
  simp [weightedAdjMatrix_apply]

/-- `weightedAdjMatrix src dst w` is symmetric. -/
theorem isSymm_weightedAdjMatrix [Fintype E] [DecidableEq V] (src dst : E → V) (w : E → ℝ) :
    (weightedAdjMatrix src dst w).IsSymm := by
  ext u v
  simp only [Matrix.transpose_apply, weightedAdjMatrix_apply]
  by_cases huv : u = v
  · subst huv; simp
  · have hvu : v ≠ u := Ne.symm huv
    simp only [huv, hvu, ↓reduceIte]
    exact Finset.sum_congr rfl fun e _ ↦ by simp [or_comm]

/-- Every entry of `weightedAdjMatrix src dst w` is nonnegative when `0 ≤ w e` for all `e`. -/
theorem weightedAdjMatrix_nonneg [Fintype E] [DecidableEq V] (src dst : E → V) {w : E → ℝ}
    (hw : ∀ e, 0 ≤ w e) (u v : V) :
    0 ≤ weightedAdjMatrix src dst w u v := by
  rw [weightedAdjMatrix_apply]
  split_ifs
  · exact le_rfl
  · refine Finset.sum_nonneg fun e _ ↦ ?_
    split_ifs
    · exact hw e
    · exact le_rfl

/-- Weighted degree matrix `𝒟_w = diagonal (fun u ↦ ∑ v, weightedAdjMatrix src dst w u v)`. -/
def weightedDegMatrix [Fintype V] [Fintype E] [DecidableEq V] (src dst : E → V) (w : E → ℝ) :
    Matrix V V ℝ :=
  Matrix.diagonal fun u ↦ ∑ v : V, weightedAdjMatrix src dst w u v

/-- Definitional unfolding of `weightedDegMatrix`. -/
theorem weightedDegMatrix_def [Fintype V] [Fintype E] [DecidableEq V] (src dst : E → V)
    (w : E → ℝ) :
    weightedDegMatrix src dst w =
      Matrix.diagonal fun u ↦ ∑ v : V, weightedAdjMatrix src dst w u v := rfl

/-- Diagonal entry of `weightedDegMatrix`. -/
@[simp, grind =] theorem weightedDegMatrix_apply_same [Fintype V] [Fintype E] [DecidableEq V]
    (src dst : E → V) (w : E → ℝ) (u : V) :
    weightedDegMatrix src dst w u u = ∑ v : V, weightedAdjMatrix src dst w u v := by
  simp [weightedDegMatrix_def]

/-- Off-diagonal entry of `weightedDegMatrix`. -/
@[simp, grind =] theorem weightedDegMatrix_apply_ne [Fintype V] [Fintype E] [DecidableEq V]
    (src dst : E → V) (w : E → ℝ) {u v : V} (huv : u ≠ v) :
    weightedDegMatrix src dst w u v = 0 := by
  simp [weightedDegMatrix_def, huv]

/-- `weightedDegMatrix src dst w` is symmetric. -/
theorem isSymm_weightedDegMatrix [Fintype V] [Fintype E] [DecidableEq V] (src dst : E → V)
    (w : E → ℝ) : (weightedDegMatrix src dst w).IsSymm := by
  rw [weightedDegMatrix_def]
  exact Matrix.isSymm_diagonal _

/-- Every diagonal entry of `weightedDegMatrix src dst w` is nonnegative when `0 ≤ w e` for all
`e`. -/
theorem weightedDegMatrix_diag_nonneg [Fintype V] [Fintype E] [DecidableEq V] (src dst : E → V)
    {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) (u : V) :
    0 ≤ weightedDegMatrix src dst w u u := by
  rw [weightedDegMatrix_apply_same]
  exact Finset.sum_nonneg fun v _ ↦ weightedAdjMatrix_nonneg src dst hw u v

/-- Weighted combinatorial graph Laplacian `ℒ_w = 𝒟_w - 𝒜_w`. -/
def weightedLapMatrix [Fintype V] [Fintype E] [DecidableEq V] (src dst : E → V) (w : E → ℝ) :
    Matrix V V ℝ :=
  weightedDegMatrix src dst w - weightedAdjMatrix src dst w

/-- Definitional unfolding of `weightedLapMatrix`. -/
theorem weightedLapMatrix_def [Fintype V] [Fintype E] [DecidableEq V] (src dst : E → V)
    (w : E → ℝ) :
    weightedLapMatrix src dst w = weightedDegMatrix src dst w - weightedAdjMatrix src dst w := rfl

/-- Entry evaluation of `weightedLapMatrix`. -/
@[simp, grind =] theorem weightedLapMatrix_apply [Fintype V] [Fintype E] [DecidableEq V]
    (src dst : E → V) (w : E → ℝ) (u v : V) :
    weightedLapMatrix src dst w u v =
      weightedDegMatrix src dst w u v - weightedAdjMatrix src dst w u v := rfl

/-- `weightedLapMatrix src dst w` is symmetric. -/
theorem isSymm_weightedLapMatrix [Fintype V] [Fintype E] [DecidableEq V] (src dst : E → V)
    (w : E → ℝ) : (weightedLapMatrix src dst w).IsSymm := by
  rw [weightedLapMatrix_def]
  exact (isSymm_weightedDegMatrix src dst w).sub (isSymm_weightedAdjMatrix src dst w)

/-- The weighted Laplacian annihilates the all-ones vector: `weightedLapMatrix src dst w *ᵥ 1 = 0`.
-/
theorem weightedLapMatrix_mulVec_one [Fintype V] [Fintype E] [DecidableEq V] (src dst : E → V)
    (w : E → ℝ) : weightedLapMatrix src dst w *ᵥ (1 : V → ℝ) = 0 := by
  ext u
  simp only [Matrix.mulVec, dotProduct, weightedLapMatrix_apply, Pi.one_apply, mul_one,
    Pi.zero_apply, Finset.sum_sub_distrib]
  have hdeg : ∑ v : V, weightedDegMatrix src dst w u v = weightedDegMatrix src dst w u u := by
    rw [Finset.sum_eq_single u]
    · intro v _ hvu; exact weightedDegMatrix_apply_ne src dst w hvu.symm
    · intro hu; exact False.elim (hu (Finset.mem_univ u))
  rw [hdeg, weightedDegMatrix_apply_same, sub_self]

/-- Shifted weighted graph Laplacian `ℒ_w + δ I`. -/
def shiftedWeightedLap [Fintype V] [Fintype E] [DecidableEq V] (src dst : E → V) (w : E → ℝ)
    (δ : ℝ) : Matrix V V ℝ :=
  weightedLapMatrix src dst w + δ • 1

/-- Definitional unfolding of `shiftedWeightedLap`. -/
theorem shiftedWeightedLap_def [Fintype V] [Fintype E] [DecidableEq V] (src dst : E → V)
    (w : E → ℝ) (δ : ℝ) :
    shiftedWeightedLap src dst w δ = weightedLapMatrix src dst w + δ • 1 := rfl

/-- Entry evaluation of `shiftedWeightedLap`. -/
@[simp, grind =] theorem shiftedWeightedLap_apply [Fintype V] [Fintype E] [DecidableEq V]
    (src dst : E → V) (w : E → ℝ) (δ : ℝ) (u v : V) :
    shiftedWeightedLap src dst w δ u v =
      weightedLapMatrix src dst w u v + if u = v then δ else 0 := by
  simp [shiftedWeightedLap_def, Matrix.one_apply]

/-- `shiftedWeightedLap src dst w δ` is symmetric. -/
theorem isSymm_shiftedWeightedLap [Fintype V] [Fintype E] [DecidableEq V] (src dst : E → V)
    (w : E → ℝ) (δ : ℝ) : (shiftedWeightedLap src dst w δ).IsSymm := by
  rw [shiftedWeightedLap_def]
  have hshift : (δ • (1 : Matrix V V ℝ)).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_one]
  exact (isSymm_weightedLapMatrix src dst w).add hshift

end WeightedLaplacian

/-! ### 2. Weighted Laplacian Representation (Lemma 1) -/

section Lemma1

variable {V E : Type*}

/-- The transpose `(graphIncMatrix src dst)ᵀ` acts as the discrete coboundary operator sending a
vertex vector `u : V → ℝ` to `e ↦ u (dst e) - u (src e)`. -/
theorem graphIncMatrix_transpose_mulVec_apply [Fintype V] [DecidableEq V] (src dst : E → V)
    (u : V → ℝ) (e : E) :
    ((graphIncMatrix src dst)ᵀ *ᵥ u) e = u (dst e) - u (src e) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, graphIncMatrix_apply]
  by_cases h : dst e = src e
  · rw [h, sub_self]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    split_ifs <;> ring
  · have hterm : ∀ v : V,
        (if v = dst e then (if v = src e then (0 : ℝ) else 1)
          else if v = src e then -1 else 0) * u v =
          (if v = dst e then u v else 0) + (if v = src e then -u v else 0) := by
      intro v
      by_cases h1 : v = dst e
      · simp [h1, h]
      · by_cases h2 : v = src e
        · simp [h2, Ne.symm h]
        · simp [h1, h2]
    simp_rw [hterm]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring

private lemma weightedDegMatrix_diag_eq_sum_edges [Fintype V] [Fintype E] [DecidableEq V]
    (src dst : E → V) (w : E → ℝ) (u : V) :
    weightedDegMatrix src dst w u u =
      ∑ e : E, if src e ≠ dst e ∧ (src e = u ∨ dst e = u) then w e else 0 := by
  rw [weightedDegMatrix_apply_same]
  have hrow : ∀ v : V,
      weightedAdjMatrix src dst w u v =
        ∑ e : E, if u ≠ v ∧ ((src e = u ∧ dst e = v) ∨ (src e = v ∧ dst e = u)) then w e
          else 0 := by
    intro v
    rw [weightedAdjMatrix_apply]
    by_cases huv : u = v
    · simp [huv]
    · simp [huv]
  simp_rw [hrow]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases hne : src e = dst e
  · simp only [hne, ne_eq, not_true_eq_false, false_and, ↓reduceIte]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    split_ifs with hc
    · exfalso
      rcases hc with ⟨huv, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> exact huv rfl
    · rfl
  · by_cases hs : src e = u
    · have hcond : src e ≠ dst e ∧ (src e = u ∨ dst e = u) := ⟨hne, .inl hs⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hcond)), Finset.sum_eq_single (dst e)]
      · have hc : u ≠ dst e ∧ ((src e = u ∧ dst e = dst e) ∨ (src e = dst e ∧ dst e = u)) :=
          ⟨hs ▸ hne, .inl ⟨hs, rfl⟩⟩
        exact ite_eq_left_iff.mpr fun h ↦ False.elim (h hc)
      · intro v _ hv
        refine ite_eq_right_iff.mpr fun hc ↦ False.elim ?_
        rcases hc with ⟨_, ⟨_, hdv⟩ | ⟨_, hdu⟩⟩
        · exact hv hdv.symm
        · exact hne (hs.trans hdu.symm)
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · by_cases hd : dst e = u
      · have hcond : src e ≠ dst e ∧ (src e = u ∨ dst e = u) := ⟨hne, .inr hd⟩
        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hcond)), Finset.sum_eq_single (src e)]
        · have hc : u ≠ src e ∧
              ((src e = u ∧ dst e = src e) ∨ (src e = src e ∧ dst e = u)) :=
            ⟨fun h ↦ hs h.symm, .inr ⟨rfl, hd⟩⟩
          exact ite_eq_left_iff.mpr fun h ↦ False.elim (h hc)
        · intro v _ hv
          refine ite_eq_right_iff.mpr fun hc ↦ False.elim ?_
          rcases hc with ⟨_, ⟨hsu, _⟩ | ⟨hsv, _⟩⟩
          · exact hs hsu
          · exact hv hsv.symm
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      · have hcond : ¬ (src e ≠ dst e ∧ (src e = u ∨ dst e = u)) := fun h ↦
          h.2.elim hs hd
        rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hcond h)]
        refine Finset.sum_eq_zero fun v _ ↦ ?_
        refine ite_eq_right_iff.mpr fun hc ↦ False.elim ?_
        rcases hc with ⟨_, ⟨hsu, _⟩ | ⟨_, hdu⟩⟩
        · exact hs hsu
        · exact hd hdu

/-- Weighted Laplacian factorization: for directed edge endpoints `src, dst : E → V` and edge
weights `w : E → ℝ`, the weighted Gram product of `A = graphIncMatrix src dst` satisfies
`A * Matrix.diagonal w * Aᵀ = weightedLapMatrix src dst w`. -/
theorem graphIncMatrix_mul_diagonal_mul_transpose [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] (src dst : E → V) (w : E → ℝ) :
    graphIncMatrix src dst * Matrix.diagonal w * (graphIncMatrix src dst)ᵀ =
      weightedLapMatrix src dst w := by
  ext u v
  rw [Matrix.mul_apply, weightedLapMatrix_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
  rcases eq_or_ne u v with rfl | huv
  · rw [weightedAdjMatrix_diag, sub_zero, weightedDegMatrix_diag_eq_sum_edges]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp only [graphIncMatrix_apply]
    by_cases hne : src e = dst e
    · rw [hne]
      by_cases hu : u = dst e <;> simp [hu]
    · by_cases hd : u = dst e
      · have hs : u ≠ src e := fun h ↦ hne (h.symm.trans hd)
        have hcond : src e ≠ dst e ∧ (src e = u ∨ dst e = u) := ⟨hne, .inr hd.symm⟩
        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hcond))]
        simp [hd, Ne.symm hne]
      · by_cases hs : u = src e
        · have hcond : src e ≠ dst e ∧ (src e = u ∨ dst e = u) := ⟨hne, .inl hs.symm⟩
          rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hcond))]
          simp [hs, hne]
        · have hcond : ¬ (src e ≠ dst e ∧ (src e = u ∨ dst e = u)) := fun h ↦
            h.2.elim (fun h1 ↦ hs h1.symm) (fun h2 ↦ hd h2.symm)
          rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hcond h)]
          simp [hd, hs]
  · rw [weightedDegMatrix_apply_ne src dst w huv, zero_sub, weightedAdjMatrix_apply,
      ite_eq_right_iff.mpr (fun h ↦ False.elim (huv h)), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp only [graphIncMatrix_apply]
    by_cases h1 : src e = u ∧ dst e = v
    · rcases h1 with ⟨rfl, rfl⟩
      simp [huv, Ne.symm huv]
    · by_cases h2 : src e = v ∧ dst e = u
      · rcases h2 with ⟨rfl, rfl⟩
        simp [huv, Ne.symm huv]
      · simp only [h1, h2, or_self, ↓reduceIte, neg_zero]
        by_cases hud : u = dst e
        · by_cases hus : u = src e
          · have hsd : dst e = src e := hud.symm.trans hus
            rw [hud, ← hsd]
            by_cases hvd : v = dst e <;> simp [hvd]
          · by_cases hvd : v = dst e
            · exact False.elim (huv (hud.trans hvd.symm))
            · by_cases hvs : v = src e
              · exact False.elim (h2 ⟨hvs.symm, hud.symm⟩)
              · simp [hud, hvd, hvs]
        · by_cases hus : u = src e
          · by_cases hvd : v = dst e
            · exact False.elim (h1 ⟨hus.symm, hvd.symm⟩)
            · by_cases hvs : v = src e
              · exact False.elim (huv (hus.trans hvs.symm))
              · simp [hus, hvd, hvs]
          · simp [hud, hus]

/-- Under an orientation `IsGraphOrientation G src dst`, the unit-weighted adjacency matrix equals
`G.adjMatrix ℝ`. -/
theorem weightedAdjMatrix_ones_eq_adjMatrix [Fintype E] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {src dst : E → V}
    (hG : IsGraphOrientation G src dst) :
    weightedAdjMatrix src dst (fun _ ↦ 1) = G.adjMatrix ℝ := by
  ext u v
  rw [weightedAdjMatrix_apply, SimpleGraph.adjMatrix_apply]
  by_cases huv : u = v
  · subst huv; simp
  · simp only [huv, ↓reduceIte]
    by_cases hadj : G.Adj u v
    · simp only [hadj, ↓reduceIte]
      obtain ⟨e₀, he₀, huniq⟩ := hG.existsUnique_edge hadj
      rw [Finset.sum_eq_single e₀]
      · simp [Sym2.eq_iff.mp he₀]
      · intro e _ hne
        split_ifs with he
        · exact False.elim (hne (huniq e (Sym2.eq_iff.mpr he)))
        · rfl
      · intro hmem; exact False.elim (hmem (Finset.mem_univ e₀))
    · simp only [hadj, ↓reduceIte]
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      split_ifs with he
      · exfalso
        rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hadj (hG.adj e)
        · exact hadj (hG.adj e).symm
      · rfl

/-- Under an orientation `IsGraphOrientation G src dst`, the unit-weighted degree matrix equals
`G.degMatrix ℝ`. -/
theorem weightedDegMatrix_ones_eq_degMatrix [Fintype V] [Fintype E] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {src dst : E → V}
    (hG : IsGraphOrientation G src dst) :
    weightedDegMatrix src dst (fun _ ↦ 1) = G.degMatrix ℝ := by
  rw [weightedDegMatrix_def, weightedAdjMatrix_ones_eq_adjMatrix hG, SimpleGraph.degMatrix]
  congr 1
  ext u
  rw [SimpleGraph.degree_eq_sum_if_adj (G := G) (R := ℝ) u]
  exact Finset.sum_congr rfl fun v _ ↦ by rw [SimpleGraph.adjMatrix_apply]

/-- Under an orientation `IsGraphOrientation G src dst`, the unit-weighted Laplacian equals
`G.lapMatrix ℝ`. -/
theorem weightedLapMatrix_ones_eq_lapMatrix [Fintype V] [Fintype E] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {src dst : E → V}
    (hG : IsGraphOrientation G src dst) :
    weightedLapMatrix src dst (fun _ ↦ 1) = G.lapMatrix ℝ := by
  rw [weightedLapMatrix_def, weightedDegMatrix_ones_eq_degMatrix hG,
    weightedAdjMatrix_ones_eq_adjMatrix hG, SimpleGraph.lapMatrix]

/-- Under an orientation `IsGraphOrientation G src dst`, the Gram matrix
`graphIncMatrix src dst * (graphIncMatrix src dst)ᵀ` equals `G.lapMatrix ℝ`. -/
theorem graphIncMatrix_mul_transpose_eq_lapMatrix [Fintype V] [Fintype E] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {src dst : E → V}
    (hG : IsGraphOrientation G src dst) :
    graphIncMatrix src dst * (graphIncMatrix src dst)ᵀ = G.lapMatrix ℝ := by
  classical
  have h1 : graphIncMatrix src dst * (graphIncMatrix src dst)ᵀ =
      graphIncMatrix src dst * Matrix.diagonal (fun _ : E ↦ (1 : ℝ)) *
        (graphIncMatrix src dst)ᵀ := by
    rw [Matrix.diagonal_one, Matrix.mul_one]
  rw [h1, graphIncMatrix_mul_diagonal_mul_transpose, weightedLapMatrix_ones_eq_lapMatrix hG]

private lemma inv_diagonal_inv_add_smul_one [Fintype E] [DecidableEq E]
    {θ : E → ℝ} (hθ : ∀ e, 0 < θ e) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (Matrix.diagonal (fun e ↦ (θ e)⁻¹) + ρ • (1 : Matrix E E ℝ))⁻¹ =
      Matrix.diagonal (fun e ↦ θ e / (1 + ρ * θ e)) := by
  have hsum : Matrix.diagonal (fun e ↦ (θ e)⁻¹) + ρ • (1 : Matrix E E ℝ) =
      Matrix.diagonal (fun e ↦ (θ e)⁻¹ + ρ) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  refine Matrix.inv_eq_right_inv ?_
  rw [hsum, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with e
  have hθe : 0 < θ e := hθ e
  have hden : 0 < 1 + ρ * θ e := by positivity
  field_simp

/-- Regularized weighted Laplacian representation: for any positive diagonal scaling `θ : E → ℝ`
(`0 < θ e`) and `0 ≤ ρ`, with `A = graphIncMatrix src dst`,
`A * (Matrix.diagonal (fun e ↦ (θ e)⁻¹) + ρ • 1)⁻¹ * Aᵀ` equals
`weightedLapMatrix src dst (fun e ↦ θ e / (1 + ρ * θ e))`. -/
theorem regNormal_laplacian_eq [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (src dst : E → V) {θ : E → ℝ} (hθ : ∀ e, 0 < θ e) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    graphIncMatrix src dst * (Matrix.diagonal (fun e ↦ (θ e)⁻¹) + ρ • 1)⁻¹ *
      (graphIncMatrix src dst)ᵀ =
      weightedLapMatrix src dst (fun e ↦ θ e / (1 + ρ * θ e)) := by
  rw [inv_diagonal_inv_add_smul_one hθ hρ, graphIncMatrix_mul_diagonal_mul_transpose]

/-- Direct IPM iterate bridge: for `0 < ρ` and `x, s > 0`, the regularized normal matrix
`regNormalMatrix (graphIncMatrix src dst) ρ δ x s` equals the shifted weighted Laplacian
`shiftedWeightedLap src dst (fun e ↦ x e / (s e + ρ * x e)) δ`. -/
theorem regNormalMatrix_eq_shiftedWeightedLap [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] (src dst : E → V) {ρ : ℝ} (δ : ℝ) {x s : E → ℝ}
    (hρ : 0 < ρ) (hxs : ∀ e, 0 < x e ∧ 0 < s e) :
    regNormalMatrix (graphIncMatrix src dst) ρ δ x s =
      shiftedWeightedLap src dst (fun e ↦ x e / (s e + ρ * x e)) δ := by
  rw [regNormalMatrix_eq_mul_regDiag _ δ hρ hxs, regDiag_def,
    graphIncMatrix_mul_diagonal_mul_transpose, shiftedWeightedLap_def]

/-- Reweighted oriented incidence matrix `A_w = A * diagonal (fun e ↦ √(w e))` scaling each edge
column by the square root of its weight. -/
noncomputable def reweightedIncMatrix [Fintype E] [DecidableEq V] [DecidableEq E]
    (src dst : E → V) (w : E → ℝ) : Matrix V E ℝ :=
  graphIncMatrix src dst * Matrix.diagonal (fun e ↦ Real.sqrt (w e))

/-- Definitional unfolding of `reweightedIncMatrix`. -/
theorem reweightedIncMatrix_def [Fintype E] [DecidableEq V] [DecidableEq E]
    (src dst : E → V) (w : E → ℝ) :
    reweightedIncMatrix src dst w =
      graphIncMatrix src dst * Matrix.diagonal (fun e ↦ Real.sqrt (w e)) := rfl

/-- Entry evaluation of `reweightedIncMatrix`. -/
@[simp, grind =] theorem reweightedIncMatrix_apply [Fintype E] [DecidableEq V] [DecidableEq E]
    (src dst : E → V) (w : E → ℝ) (v : V) (e : E) :
    reweightedIncMatrix src dst w v e = graphIncMatrix src dst v e * Real.sqrt (w e) := by
  rw [reweightedIncMatrix_def, Matrix.mul_diagonal]

/-- Square-root reweighted incidence factorization: when `0 ≤ w e` for all `e`,
`reweightedIncMatrix src dst w * (reweightedIncMatrix src dst w)ᵀ = weightedLapMatrix src dst w`.
-/
theorem reweightedIncMatrix_mul_transpose_eq [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] (src dst : E → V) {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) :
    reweightedIncMatrix src dst w * (reweightedIncMatrix src dst w)ᵀ =
      weightedLapMatrix src dst w := by
  rw [reweightedIncMatrix_def, Matrix.transpose_mul, Matrix.diagonal_transpose,
    ← Matrix.mul_assoc, Matrix.mul_assoc (graphIncMatrix src dst), Matrix.diagonal_mul_diagonal]
  have hsq : (fun e ↦ Real.sqrt (w e) * Real.sqrt (w e)) = w := by
    ext e; exact Real.mul_self_sqrt (hw e)
  rw [hsq, graphIncMatrix_mul_diagonal_mul_transpose]

/-- Reweighted incidence factorization for `A_Θ = A (Θ⁻¹ + ρ I)^{-1/2}`: when `0 < θ e` and
`0 ≤ ρ`, `A_Θ A_Θᵀ = A (Θ⁻¹ + ρ I)⁻¹ Aᵀ`. -/
theorem reweightedIncMatrix_reg_mul_transpose_eq [Fintype E] [DecidableEq V]
    [DecidableEq E] (src dst : E → V) {θ : E → ℝ} (hθ : ∀ e, 0 < θ e) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    reweightedIncMatrix src dst (fun e ↦ θ e / (1 + ρ * θ e)) *
      (reweightedIncMatrix src dst (fun e ↦ θ e / (1 + ρ * θ e)))ᵀ =
      graphIncMatrix src dst * (Matrix.diagonal (fun e ↦ (θ e)⁻¹) + ρ • 1)⁻¹ *
        (graphIncMatrix src dst)ᵀ := by
  have hw : ∀ e, 0 ≤ θ e / (1 + ρ * θ e) := fun e ↦ by
    have hθe := hθ e; positivity
  rw [reweightedIncMatrix_def, Matrix.transpose_mul, Matrix.diagonal_transpose,
    ← Matrix.mul_assoc, Matrix.mul_assoc (graphIncMatrix src dst), Matrix.diagonal_mul_diagonal]
  have hsq : (fun e ↦ Real.sqrt (θ e / (1 + ρ * θ e)) * Real.sqrt (θ e / (1 + ρ * θ e))) =
      fun e ↦ θ e / (1 + ρ * θ e) := by
    ext e; exact Real.mul_self_sqrt (hw e)
  rw [hsq, inv_diagonal_inv_add_smul_one hθ hρ]

/-- Quadratic-form expansion of the weighted Laplacian:
`u ⬝ᵥ (weightedLapMatrix src dst w *ᵥ u) = ∑ e, w e * (u (dst e) - u (src e)) ^ 2`. -/
theorem dotProduct_weightedLapMatrix_mulVec [Fintype V] [Fintype E] [DecidableEq V]
    (src dst : E → V) (w : E → ℝ) (u : V → ℝ) :
    u ⬝ᵥ (weightedLapMatrix src dst w *ᵥ u) =
      ∑ e : E, w e * (u (dst e) - u (src e)) ^ 2 := by
  classical
  rw [← graphIncMatrix_mul_diagonal_mul_transpose, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  simp only [dotProduct, Matrix.mulVec_diagonal, graphIncMatrix_transpose_mulVec_apply]
  exact Finset.sum_congr rfl fun e _ ↦ by ring

/-- `weightedLapMatrix src dst w` is positive semidefinite whenever `0 ≤ w e` for all `e`. -/
theorem posSemidef_weightedLapMatrix [Fintype V] [Fintype E] [DecidableEq V] (src dst : E → V)
    {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) :
    (weightedLapMatrix src dst w).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_weightedLapMatrix src dst w)) fun u ↦ ?_
  rw [star_trivial, dotProduct_weightedLapMatrix_mulVec]
  exact Finset.sum_nonneg fun e _ ↦ mul_nonneg (hw e) (sq_nonneg _)

end Lemma1

/-! ### 3. Strict Diagonal Dominance (Lemma 2) -/

section Lemma2

variable {V E : Type*}

/-- Strict row diagonal dominance for shifted weighted Laplacians: if `0 ≤ w e` for all edges `e`
and `0 < δ`, then `shiftedWeightedLap src dst w δ` is strictly row diagonally dominant. -/
theorem isStrictlyRowDiagDominant_shiftedWeightedLap [Fintype V] [Fintype E] [DecidableEq V]
    (src dst : E → V) {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) {δ : ℝ} (hδ : 0 < δ) :
    (shiftedWeightedLap src dst w δ).IsStrictlyRowDiagDominant := by
  rw [Matrix.isStrictlyRowDiagDominant_iff]
  intro u
  rw [Matrix.offDiagRowSum_def]
  have hoff :
      ∑ v ∈ Finset.univ.erase u, ‖shiftedWeightedLap src dst w δ u v‖ =
        weightedDegMatrix src dst w u u := by
    have hterm : ∀ v ∈ Finset.univ.erase u,
        ‖shiftedWeightedLap src dst w δ u v‖ = weightedAdjMatrix src dst w u v := by
      intro v hv
      have huv : u ≠ v := (Finset.mem_erase.mp hv).1.symm
      rw [shiftedWeightedLap_apply, ite_eq_right_iff.mpr (fun h ↦ False.elim (huv h)), add_zero,
        weightedLapMatrix_apply, weightedDegMatrix_apply_ne src dst w huv, zero_sub, norm_neg,
        Real.norm_eq_abs, abs_of_nonneg (weightedAdjMatrix_nonneg src dst hw u v)]
    rw [Finset.sum_congr rfl hterm, weightedDegMatrix_apply_same,
      ← Finset.add_sum_erase Finset.univ (fun v ↦ weightedAdjMatrix src dst w u v)
        (Finset.mem_univ u), weightedAdjMatrix_diag, zero_add]
  have hdiag_pos : 0 < shiftedWeightedLap src dst w δ u u := by
    rw [shiftedWeightedLap_apply, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)),
      weightedLapMatrix_apply, weightedAdjMatrix_diag, sub_zero]
    linarith [weightedDegMatrix_diag_nonneg src dst hw u]
  rw [hoff, Real.norm_eq_abs, abs_of_pos hdiag_pos, shiftedWeightedLap_apply,
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)), weightedLapMatrix_apply,
    weightedAdjMatrix_diag, sub_zero]
  linarith

/-- Positive definiteness of `shiftedWeightedLap src dst w δ` for `0 ≤ w e` and `0 < δ`, deduced
via Hermitian strict diagonal dominance. -/
theorem posDef_shiftedWeightedLap [Fintype V] [Fintype E] [DecidableEq V] (src dst : E → V)
    {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) {δ : ℝ} (hδ : 0 < δ) :
    (shiftedWeightedLap src dst w δ).PosDef := by
  have hH : (shiftedWeightedLap src dst w δ).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (isSymm_shiftedWeightedLap src dst w δ)
  refine hH.posDef_of_isStrictlyRowDiagDominant (fun u ↦ ?_)
    (isStrictlyRowDiagDominant_shiftedWeightedLap src dst hw hδ)
  rw [RCLike.re_to_real, shiftedWeightedLap_apply,
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)), weightedLapMatrix_apply,
    weightedAdjMatrix_diag, sub_zero]
  linarith [weightedDegMatrix_diag_nonneg src dst hw u]

/-- Strict row diagonal dominance for the regularized normal matrix: for any incidence matrix
`graphIncMatrix src dst`, `0 < ρ`, `0 < δ`, and `x, s > 0`,
`regNormalMatrix (graphIncMatrix src dst) ρ δ x s` is strictly row diagonally dominant. -/
theorem isStrictlyRowDiagDominant_regNormalMatrix [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] (src dst : E → V) {ρ δ : ℝ} {x s : E → ℝ}
    (hρ : 0 < ρ) (hδ : 0 < δ) (hxs : ∀ e, 0 < x e ∧ 0 < s e) :
    (regNormalMatrix (graphIncMatrix src dst) ρ δ x s).IsStrictlyRowDiagDominant := by
  rw [regNormalMatrix_eq_shiftedWeightedLap src dst δ hρ hxs]
  refine isStrictlyRowDiagDominant_shiftedWeightedLap src dst (fun e ↦ ?_) hδ
  exact (div_pos (hxs e).1 (add_pos (hxs e).2 (mul_pos hρ (hxs e).1))).le

end Lemma2

/-! ### 4. Maximum Laplacian Eigenvalue (Lemma 3) -/

section Lemma3

variable {V E : Type*}

/-- `G.maxDegree` is strictly positive if and only if `G` has at least one edge. -/
theorem maxDegree_pos_iff [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    0 < G.maxDegree ↔ ∃ u v : V, G.Adj u v := by
  constructor
  · intro hpos
    by_contra hno
    push Not at hno
    have hbot : G = ⊥ := by
      ext u v
      exact ⟨fun huv ↦ hno u v huv, False.elim⟩
    have h0 : G.maxDegree = 0 := G.maxDegree_eq_zero_iff.mpr hbot
    omega
  · rintro ⟨u, v, huv⟩
    have h1 : 0 < G.degree u :=
      Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr huv⟩
    exact lt_of_lt_of_le h1 (G.degree_le_maxDegree u)

/-- Every connected finite simple graph on a nontrivial vertex type has strictly positive maximum
degree. -/
theorem maxDegree_pos_of_connected [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) : 0 < G.maxDegree := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  obtain ⟨p⟩ := hconn u v
  cases p with
  | nil => exact False.elim (huv rfl)
  | @cons _ w _ hadj _ => exact (maxDegree_pos_iff G).mpr ⟨u, w, hadj⟩

/-- Every oriented finite simple graph on a nonempty vertex type `V` with
`Fintype.card V ≤ Fintype.card E` has strictly positive maximum degree. -/
theorem maxDegree_pos_of_card_le [Fintype V] [Nonempty V] [Fintype E] {G : SimpleGraph V}
    [DecidableRel G.Adj] {src dst : E → V} (hG : IsGraphOrientation G src dst)
    (hmn : Fintype.card V ≤ Fintype.card E) : 0 < G.maxDegree := by
  have hcard : 0 < Fintype.card E := lt_of_lt_of_le Fintype.card_pos hmn
  obtain ⟨e⟩ := Fintype.card_pos_iff.mp hcard
  exact (maxDegree_pos_iff G).mpr ⟨src e, dst e, hG.adj e⟩

/-- `graphIncMatrix src dst * (graphIncMatrix src dst)ᵀ` is symmetric. -/
theorem isSymm_graphIncMatrix_mul_transpose [Fintype E] [DecidableEq V] (src dst : E → V) :
    (graphIncMatrix src dst * (graphIncMatrix src dst)ᵀ).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- `graphIncMatrix src dst * (graphIncMatrix src dst)ᵀ` is positive semidefinite. -/
theorem posSemidef_graphIncMatrix_mul_transpose [Finite V] [Fintype E] [DecidableEq V]
    (src dst : E → V) :
    (graphIncMatrix src dst * (graphIncMatrix src dst)ᵀ).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose (graphIncMatrix src dst)

/-- Quadratic-form upper bound for `A * Aᵀ` under an orientation of `G`:
`u ⬝ᵥ ((A * Aᵀ) *ᵥ u) ≤ 2 * G.maxDegree * (u ⬝ᵥ u)`. -/
theorem quadForm_graphIncMatrix_mul_transpose_le [Fintype V] [Fintype E] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {src dst : E → V}
    (hG : IsGraphOrientation G src dst) (u : V → ℝ) :
    u ⬝ᵥ ((graphIncMatrix src dst * (graphIncMatrix src dst)ᵀ) *ᵥ u) ≤
      2 * (G.maxDegree : ℝ) * (u ⬝ᵥ u) := by
  rw [graphIncMatrix_mul_transpose_eq_lapMatrix hG]
  have hray := G.dotProduct_lapMatrix_mulVec_le_maxLapEigenvalue u
  have hmax := G.maxLapEigenvalue_le_two_mul_of_forall_degree_le G.degree_le_maxDegree
  have huu : 0 ≤ u ⬝ᵥ u := by
    simpa only [dotProduct] using Finset.sum_nonneg fun v _ ↦ mul_self_nonneg (u v)
  exact hray.trans (mul_le_mul_of_nonneg_right hmax huu)

/-- Maximum-eigenvalue upper bound for `A * Aᵀ` under an orientation of `G`:
`λ_max(A * Aᵀ) ≤ 2 * G.maxDegree`. -/
theorem maxEigenvalue_graphIncMatrix_mul_transpose_le [Fintype V] [Fintype E] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {src dst : E → V}
    (hG : IsGraphOrientation G src dst) :
    (isSymm_graphIncMatrix_mul_transpose src dst).maxEigenvalue ≤ 2 * (G.maxDegree : ℝ) := by
  by_cases hne : Nonempty V
  · exact (isSymm_graphIncMatrix_mul_transpose src dst).maxEigenvalue_le_of_forall_le_dotProduct
      (quadForm_graphIncMatrix_mul_transpose_le hG)
  · have _ : IsEmpty V := not_nonempty_iff.mp hne
    rw [Matrix.IsSymm.maxEigenvalue_def, Set.range_eq_empty, Real.sSup_empty]
    positivity

/-- Eigenvalue upper bound for `A * Aᵀ` under an orientation of `G`: every eigenvalue `μ` of
`A * Aᵀ` satisfies `μ ≤ 2 * G.maxDegree`. -/
theorem eigenvalue_graphIncMatrix_mul_transpose_le [Fintype V] [Fintype E] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {src dst : E → V}
    (hG : IsGraphOrientation G src dst) {μ : ℝ} {u : V → ℝ} (hu : u ≠ 0)
    (heig : (graphIncMatrix src dst * (graphIncMatrix src dst)ᵀ) *ᵥ u = μ • u) :
    μ ≤ 2 * (G.maxDegree : ℝ) := by
  have hmem := (isSymm_graphIncMatrix_mul_transpose src dst).eigenvalue_mem_Icc_of_mulVec_eq_smul
    hu heig
  exact hmem.2.trans (maxEigenvalue_graphIncMatrix_mul_transpose_le hG)

/-- Euclidean operator-norm upper bound for `A * Aᵀ` under an orientation of `G`:
`‖(A * Aᵀ).toEuclideanLin.toContinuousLinearMap‖ ≤ 2 * G.maxDegree`. -/
theorem l2_opNorm_graphIncMatrix_mul_transpose_le [Fintype V] [Fintype E] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {src dst : E → V}
    (hG : IsGraphOrientation G src dst) :
    ‖(graphIncMatrix src dst * (graphIncMatrix src dst)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ≤
      2 * (G.maxDegree : ℝ) := by
  have hpsd := posSemidef_graphIncMatrix_mul_transpose src dst
  rw [← hpsd.maxEigenvalue_eq_l2_opNorm]
  exact maxEigenvalue_graphIncMatrix_mul_transpose_le hG

end Lemma3

/-! ### 5. Spectral Bounds for Shifted Weighted Laplacians and `S_{ρ,δ}` (Lemma 4) -/

section Lemma4

variable {V E : Type*}

private lemma dotProduct_weightedLapMatrix_mulVec_le [Fintype V] [Fintype E] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {src dst : E → V}
    (hG : IsGraphOrientation G src dst) {w : E → ℝ} {W : ℝ}
    (hwW : ∀ e, w e ≤ W) (hW : 0 ≤ W) (u : V → ℝ) :
    u ⬝ᵥ (weightedLapMatrix src dst w *ᵥ u) ≤ 2 * W * (G.maxDegree : ℝ) * (u ⬝ᵥ u) := by
  have hsum_le :
      u ⬝ᵥ (weightedLapMatrix src dst w *ᵥ u) ≤
        W * (u ⬝ᵥ (weightedLapMatrix src dst (fun _ ↦ 1) *ᵥ u)) := by
    rw [dotProduct_weightedLapMatrix_mulVec, dotProduct_weightedLapMatrix_mulVec, Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    rw [one_mul]
    exact mul_le_mul_of_nonneg_right (hwW e) (sq_nonneg _)
  have hones :
      u ⬝ᵥ (weightedLapMatrix src dst (fun _ ↦ 1) *ᵥ u) ≤
        2 * (G.maxDegree : ℝ) * (u ⬝ᵥ u) := by
    rw [weightedLapMatrix_ones_eq_lapMatrix hG, ← graphIncMatrix_mul_transpose_eq_lapMatrix hG]
    exact quadForm_graphIncMatrix_mul_transpose_le hG u
  calc u ⬝ᵥ (weightedLapMatrix src dst w *ᵥ u)
      ≤ W * (u ⬝ᵥ (weightedLapMatrix src dst (fun _ ↦ 1) *ᵥ u)) := hsum_le
    _ ≤ W * (2 * (G.maxDegree : ℝ) * (u ⬝ᵥ u)) := mul_le_mul_of_nonneg_left hones hW
    _ = 2 * W * (G.maxDegree : ℝ) * (u ⬝ᵥ u) := by ring

private lemma dotProduct_shiftedWeightedLap_eq [Fintype V] [Fintype E] [DecidableEq V]
    (src dst : E → V) (w : E → ℝ) (δ : ℝ) (u : V → ℝ) :
    u ⬝ᵥ (shiftedWeightedLap src dst w δ *ᵥ u) =
      u ⬝ᵥ (weightedLapMatrix src dst w *ᵥ u) + δ * (u ⬝ᵥ u) := by
  rw [shiftedWeightedLap_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul]

/-- Two-sided quadratic-form bounds for `shiftedWeightedLap src dst w δ`:
`δ (u ⬝ᵥ u) ≤ u ⬝ᵥ (M *ᵥ u) ≤ (δ + 2 W G.maxDegree) (u ⬝ᵥ u)`. -/
theorem quadForm_shiftedWeightedLap_bounds [Fintype V] [Fintype E] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {src dst : E → V}
    (hG : IsGraphOrientation G src dst) {w : E → ℝ} {W δ : ℝ}
    (hw0 : ∀ e, 0 ≤ w e) (hwW : ∀ e, w e ≤ W) (hW : 0 ≤ W) (u : V → ℝ) :
    δ * (u ⬝ᵥ u) ≤ u ⬝ᵥ (shiftedWeightedLap src dst w δ *ᵥ u) ∧
      u ⬝ᵥ (shiftedWeightedLap src dst w δ *ᵥ u) ≤
        (δ + 2 * W * (G.maxDegree : ℝ)) * (u ⬝ᵥ u) := by
  rw [dotProduct_shiftedWeightedLap_eq]
  have hpsd : 0 ≤ u ⬝ᵥ (weightedLapMatrix src dst w *ᵥ u) := by
    simpa only [star_trivial] using
      (posSemidef_weightedLapMatrix src dst hw0).dotProduct_mulVec_nonneg u
  have hhi := dotProduct_weightedLapMatrix_mulVec_le hG hwW hW u
  refine ⟨by linarith, by linarith⟩

/-- Minimum-eigenvalue lower bound for `shiftedWeightedLap src dst w δ` on a nonempty vertex type:
`δ ≤ λ_min(ℒ_w + δ I)`. -/
theorem minEigenvalue_shiftedWeightedLap_ge [Fintype V] [Nonempty V] [Fintype E] [DecidableEq V]
    (src dst : E → V) {w : E → ℝ} (hw0 : ∀ e, 0 ≤ w e) (δ : ℝ) :
    δ ≤ (isSymm_shiftedWeightedLap src dst w δ).minEigenvalue := by
  refine (isSymm_shiftedWeightedLap src dst w δ).le_minEigenvalue_of_forall_dotProduct_le fun u ↦ ?_
  rw [dotProduct_shiftedWeightedLap_eq]
  have hpsd : 0 ≤ u ⬝ᵥ (weightedLapMatrix src dst w *ᵥ u) := by
    simpa only [star_trivial] using
      (posSemidef_weightedLapMatrix src dst hw0).dotProduct_mulVec_nonneg u
  linarith

/-- Maximum-eigenvalue upper bound for `shiftedWeightedLap src dst w δ`:
`λ_max(ℒ_w + δ I) ≤ δ + 2 W G.maxDegree`. -/
theorem maxEigenvalue_shiftedWeightedLap_le [Fintype V] [Fintype E] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {src dst : E → V}
    (hG : IsGraphOrientation G src dst) {w : E → ℝ} {W δ : ℝ}
    (hwW : ∀ e, w e ≤ W) (hW : 0 ≤ W) (hδ : 0 ≤ δ) :
    (isSymm_shiftedWeightedLap src dst w δ).maxEigenvalue ≤ δ + 2 * W * (G.maxDegree : ℝ) := by
  by_cases hne : Nonempty V
  · refine (isSymm_shiftedWeightedLap src dst w δ).maxEigenvalue_le_of_forall_le_dotProduct
      fun u ↦ ?_
    rw [dotProduct_shiftedWeightedLap_eq]
    have hhi := dotProduct_weightedLapMatrix_mulVec_le hG hwW hW u
    linarith
  · have _ : IsEmpty V := not_nonempty_iff.mp hne
    rw [Matrix.IsSymm.maxEigenvalue_def, Set.range_eq_empty, Real.sSup_empty]
    positivity

/-- Inverse Euclidean operator-norm bound for `shiftedWeightedLap src dst w δ`:
`‖(ℒ_w + δ I)⁻¹‖₂ ≤ 1 / δ`. -/
theorem l2_opNorm_shiftedWeightedLap_inv_le [Fintype V] [Fintype E] [DecidableEq V]
    (src dst : E → V) {w : E → ℝ} (hw0 : ∀ e, 0 ≤ w e) {δ : ℝ} (hδ : 0 < δ) :
    ‖(shiftedWeightedLap src dst w δ)⁻¹.toEuclideanLin.toContinuousLinearMap‖ ≤ 1 / δ := by
  by_cases hne : Nonempty V
  · have hpd := posDef_shiftedWeightedLap src dst hw0 hδ
    rw [← hpd.inv.posSemidef.maxEigenvalue_eq_l2_opNorm, hpd.maxEigenvalue_inv, one_div]
    exact inv_anti₀ hδ (minEigenvalue_shiftedWeightedLap_ge src dst hw0 δ)
  · have _ : IsEmpty V := not_nonempty_iff.mp hne
    have h0 : (shiftedWeightedLap src dst w δ)⁻¹ = 0 := Subsingleton.elim _ _
    rw [h0, map_zero, map_zero, norm_zero]
    positivity

/-- Euclidean operator-norm bound for `weightedLapMatrix src dst w`:
`‖ℒ_w‖₂ ≤ 2 W G.maxDegree`. -/
theorem l2_opNorm_weightedLapMatrix_le [Fintype V] [Fintype E] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {src dst : E → V}
    (hG : IsGraphOrientation G src dst) {w : E → ℝ} {W : ℝ}
    (hw0 : ∀ e, 0 ≤ w e) (hwW : ∀ e, w e ≤ W) (hW : 0 ≤ W) :
    ‖(weightedLapMatrix src dst w).toEuclideanLin.toContinuousLinearMap‖ ≤
      2 * W * (G.maxDegree : ℝ) := by
  have hpsd := posSemidef_weightedLapMatrix src dst hw0
  rw [← hpsd.maxEigenvalue_eq_l2_opNorm]
  by_cases hne : Nonempty V
  · exact hpsd.isHermitian.isSymm.maxEigenvalue_le_of_forall_le_dotProduct
      (dotProduct_weightedLapMatrix_mulVec_le hG hwW hW)
  · have _ : IsEmpty V := not_nonempty_iff.mp hne
    rw [Matrix.IsSymm.maxEigenvalue_def, Set.range_eq_empty, Real.sSup_empty]
    positivity

private lemma eigenvalue_shiftedWeightedLap_bounds_aux [Fintype V] [Fintype E] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {src dst : E → V}
    (hG : IsGraphOrientation G src dst) {w : E → ℝ} {W δ μ : ℝ}
    (hw0 : ∀ e, 0 ≤ w e) (hwW : ∀ e, w e ≤ W) (hW : 0 ≤ W)
    {u : V → ℝ} (hu : u ≠ 0) (heig : shiftedWeightedLap src dst w δ *ᵥ u = μ • u) :
    δ ≤ μ ∧ μ ≤ δ + 2 * W * (G.maxDegree : ℝ) := by
  have huu : 0 < u ⬝ᵥ u := by
    simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := u)).mpr hu
  have ⟨hlo, hhi⟩ := quadForm_shiftedWeightedLap_bounds (w := w) (δ := δ) hG hw0 hwW hW u
  rw [heig, dotProduct_smul, smul_eq_mul] at hlo hhi
  exact ⟨le_of_mul_le_mul_right hlo huu, le_of_mul_le_mul_right hhi huu⟩

private lemma eigenvalue_shiftedWeightedLap_lt_aux [Fintype V] [Fintype E] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {src dst : E → V}
    (hG : IsGraphOrientation G src dst) {w : E → ℝ} {W δ μ : ℝ}
    (hwW : ∀ e, w e < W) (hW : 0 < W) (hdeg : 0 < G.maxDegree)
    {u : V → ℝ} (hu : u ≠ 0) (heig : shiftedWeightedLap src dst w δ *ᵥ u = μ • u) :
    μ < δ + 2 * W * (G.maxDegree : ℝ) := by
  have huu : 0 < u ⬝ᵥ u := by
    simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := u)).mpr hu
  have hquad : μ * (u ⬝ᵥ u) =
      (∑ e : E, w e * (u (dst e) - u (src e)) ^ 2) + δ * (u ⬝ᵥ u) := by
    have h1 := dotProduct_shiftedWeightedLap_eq src dst w δ u
    rw [heig, dotProduct_smul, smul_eq_mul, dotProduct_weightedLapMatrix_mulVec] at h1
    exact h1
  by_cases hzero : ∀ e : E, u (dst e) - u (src e) = 0
  · have hsum0 : ∑ e : E, w e * (u (dst e) - u (src e)) ^ 2 = 0 :=
      Finset.sum_eq_zero fun e _ ↦ by rw [hzero e]; ring
    rw [hsum0, zero_add] at hquad
    have hμ : μ = δ := mul_right_cancel₀ huu.ne' hquad
    have hdeg_pos : (0 : ℝ) < (G.maxDegree : ℝ) := Nat.cast_pos.mpr hdeg
    rw [hμ]
    linarith [mul_pos (mul_pos two_pos hW) hdeg_pos]
  · push Not at hzero
    obtain ⟨e₀, he₀⟩ := hzero
    have hsum_lt :
        ∑ e : E, w e * (u (dst e) - u (src e)) ^ 2 <
          W * (u ⬝ᵥ (weightedLapMatrix src dst (fun _ ↦ 1) *ᵥ u)) := by
      rw [dotProduct_weightedLapMatrix_mulVec, Finset.mul_sum]
      refine Finset.sum_lt_sum (fun e _ ↦ ?_) ⟨e₀, Finset.mem_univ e₀, ?_⟩
      · rw [one_mul]; exact mul_le_mul_of_nonneg_right (hwW e).le (sq_nonneg _)
      · rw [one_mul]; exact mul_lt_mul_of_pos_right (hwW e₀) (sq_pos_of_ne_zero he₀)
    have hones :
        u ⬝ᵥ (weightedLapMatrix src dst (fun _ ↦ 1) *ᵥ u) ≤
          2 * (G.maxDegree : ℝ) * (u ⬝ᵥ u) := by
      rw [weightedLapMatrix_ones_eq_lapMatrix hG, ← graphIncMatrix_mul_transpose_eq_lapMatrix hG]
      exact quadForm_graphIncMatrix_mul_transpose_le hG u
    have hstrict :
        μ * (u ⬝ᵥ u) < (δ + 2 * W * (G.maxDegree : ℝ)) * (u ⬝ᵥ u) := by
      have hmul := mul_le_mul_of_nonneg_left hones hW.le
      linarith
    exact lt_of_mul_lt_mul_right hstrict huu.le

/-- Unconditional non-strict spectral bounds for the regularized normal matrix: for `0 < ρ` and
`x, s > 0`, every eigenvalue `μ` of `regNormalMatrix (graphIncMatrix src dst) ρ δ x s` satisfies
`δ ≤ μ ≤ δ + (2 / ρ) * G.maxDegree`. -/
theorem eigenvalue_regNormal_bounds [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : SimpleGraph V} [DecidableRel G.Adj] {src dst : E → V}
    (hG : IsGraphOrientation G src dst) {ρ δ μ : ℝ} {x s : E → ℝ}
    (hρ : 0 < ρ) (hxs : ∀ e, 0 < x e ∧ 0 < s e) {u : V → ℝ} (hu : u ≠ 0)
    (heig : regNormalMatrix (graphIncMatrix src dst) ρ δ x s *ᵥ u = μ • u) :
    δ ≤ μ ∧ μ ≤ δ + (2 / ρ) * (G.maxDegree : ℝ) := by
  rw [regNormalMatrix_eq_shiftedWeightedLap src dst δ hρ hxs] at heig
  have hw0 : ∀ e, 0 ≤ x e / (s e + ρ * x e) := fun e ↦
    (div_pos (hxs e).1 (add_pos (hxs e).2 (mul_pos hρ (hxs e).1))).le
  have hwW : ∀ e, x e / (s e + ρ * x e) ≤ 1 / ρ := fun e ↦ by
    simpa only [regDiag_apply_same] using (regDiag_diag_lt_inv_rho hρ hxs e).le
  have h := eigenvalue_shiftedWeightedLap_bounds_aux hG hw0 hwW (by positivity) hu heig
  simpa only [show 2 * (1 / ρ) * (G.maxDegree : ℝ) = (2 / ρ) * (G.maxDegree : ℝ) by ring] using h

/-- Strict upper spectral bound for the regularized normal matrix: when `0 < G.maxDegree`, `0 < ρ`,
and `x, s > 0`, every eigenvalue `μ` of `regNormalMatrix (graphIncMatrix src dst) ρ δ x s`
satisfies `δ ≤ μ < δ + (2 / ρ) * G.maxDegree`. -/
theorem eigenvalue_regNormal_bounds_strict [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : SimpleGraph V} [DecidableRel G.Adj] {src dst : E → V}
    (hG : IsGraphOrientation G src dst) (hdeg : 0 < G.maxDegree)
    {ρ δ μ : ℝ} {x s : E → ℝ} (hρ : 0 < ρ) (hxs : ∀ e, 0 < x e ∧ 0 < s e)
    {u : V → ℝ} (hu : u ≠ 0)
    (heig : regNormalMatrix (graphIncMatrix src dst) ρ δ x s *ᵥ u = μ • u) :
    δ ≤ μ ∧ μ < δ + (2 / ρ) * (G.maxDegree : ℝ) := by
  have hlo := (eigenvalue_regNormal_bounds hG hρ hxs hu heig).1
  rw [regNormalMatrix_eq_shiftedWeightedLap src dst δ hρ hxs] at heig
  have hwW : ∀ e, x e / (s e + ρ * x e) < 1 / ρ := fun e ↦ by
    simpa only [regDiag_apply_same] using regDiag_diag_lt_inv_rho hρ hxs e
  have hlt := eigenvalue_shiftedWeightedLap_lt_aux hG hwW (by positivity) hdeg hu heig
  refine ⟨hlo, ?_⟩
  simpa only [show 2 * (1 / ρ) * (G.maxDegree : ℝ) = (2 / ρ) * (G.maxDegree : ℝ) by ring] using hlt

/-- Strict spectral bounds for the regularized normal matrix on a connected nontrivial graph: for
any connected simple graph `G` on a nontrivial finite vertex type `V`, `0 < ρ`, and `x, s > 0`,
every eigenvalue `μ` of `regNormalMatrix (graphIncMatrix src dst) ρ δ x s` satisfies
`δ ≤ μ < δ + (2 / ρ) * G.maxDegree`. -/
theorem eigenvalue_regNormal_bounds_strict_of_connected [Fintype V] [Nontrivial V] [Fintype E]
    [DecidableEq V] [DecidableEq E] {G : SimpleGraph V} [DecidableRel G.Adj] {src dst : E → V}
    (hG : IsGraphOrientation G src dst) (hconn : G.Connected)
    {ρ δ μ : ℝ} {x s : E → ℝ} (hρ : 0 < ρ) (hxs : ∀ e, 0 < x e ∧ 0 < s e)
    {u : V → ℝ} (hu : u ≠ 0)
    (heig : regNormalMatrix (graphIncMatrix src dst) ρ δ x s *ᵥ u = μ • u) :
    δ ≤ μ ∧ μ < δ + (2 / ρ) * (G.maxDegree : ℝ) :=
  eigenvalue_regNormal_bounds_strict hG (maxDegree_pos_of_connected hconn) hρ hxs hu heig

/-- Strict spectral bounds for the regularized normal matrix under `|V| ≤ |E|`: for any
oriented finite simple graph `G` with `Fintype.card V ≤ Fintype.card E`, `0 < ρ`, and `x, s > 0`,
every eigenvalue `μ` of `regNormalMatrix (graphIncMatrix src dst) ρ δ x s` satisfies
`δ ≤ μ < δ + (2 / ρ) * G.maxDegree`. -/
theorem eigenvalue_regNormal_bounds_strict_of_card_le [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] {G : SimpleGraph V} [DecidableRel G.Adj] {src dst : E → V}
    (hG : IsGraphOrientation G src dst) (hmn : Fintype.card V ≤ Fintype.card E)
    {ρ δ μ : ℝ} {x s : E → ℝ} (hρ : 0 < ρ) (hxs : ∀ e, 0 < x e ∧ 0 < s e)
    {u : V → ℝ} (hu : u ≠ 0)
    (heig : regNormalMatrix (graphIncMatrix src dst) ρ δ x s *ᵥ u = μ • u) :
    δ ≤ μ ∧ μ < δ + (2 / ρ) * (G.maxDegree : ℝ) := by
  obtain ⟨v, _⟩ := Function.ne_iff.mp hu
  have : Nonempty V := ⟨v⟩
  exact eigenvalue_regNormal_bounds_strict hG (maxDegree_pos_of_card_le hG hmn) hρ hxs hu heig

/-- Unconditional non-strict spectral bounds for `A (Θ⁻¹ + ρ I)⁻¹ Aᵀ + δ I`: for any positive
diagonal scaling `θ : E → ℝ` and `0 < ρ`, every eigenvalue `μ` satisfies
`δ ≤ μ ≤ δ + (2 / ρ) * G.maxDegree`. -/
theorem eigenvalue_regNormal_theta_bounds [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : SimpleGraph V} [DecidableRel G.Adj] {src dst : E → V}
    (hG : IsGraphOrientation G src dst) {θ : E → ℝ} (hθ : ∀ e, 0 < θ e)
    {ρ δ μ : ℝ} (hρ : 0 < ρ) {u : V → ℝ} (hu : u ≠ 0)
    (heig : (graphIncMatrix src dst * (Matrix.diagonal (fun e ↦ (θ e)⁻¹) + ρ • 1)⁻¹ *
      (graphIncMatrix src dst)ᵀ + δ • 1) *ᵥ u = μ • u) :
    δ ≤ μ ∧ μ ≤ δ + (2 / ρ) * (G.maxDegree : ℝ) := by
  rw [regNormal_laplacian_eq src dst hθ hρ.le, ← shiftedWeightedLap_def] at heig
  have hw0 : ∀ e, 0 ≤ θ e / (1 + ρ * θ e) := fun e ↦ by
    have hθe := hθ e; positivity
  have hwW : ∀ e, θ e / (1 + ρ * θ e) ≤ 1 / ρ := fun e ↦ by
    have hθe := hθ e
    have hden : 0 < 1 + ρ * θ e := by positivity
    rw [div_le_div_iff₀ hden hρ]
    linarith
  have h := eigenvalue_shiftedWeightedLap_bounds_aux hG hw0 hwW (by positivity) hu heig
  simpa only [show 2 * (1 / ρ) * (G.maxDegree : ℝ) = (2 / ρ) * (G.maxDegree : ℝ) by ring] using h

/-- Strict upper spectral bound for `A (Θ⁻¹ + ρ I)⁻¹ Aᵀ + δ I`: when `0 < G.maxDegree`, for any
positive diagonal scaling `θ : E → ℝ` and `0 < ρ`, every eigenvalue `μ` satisfies
`δ ≤ μ < δ + (2 / ρ) * G.maxDegree`. -/
theorem eigenvalue_regNormal_theta_bounds_strict [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] {G : SimpleGraph V} [DecidableRel G.Adj] {src dst : E → V}
    (hG : IsGraphOrientation G src dst) (hdeg : 0 < G.maxDegree)
    {θ : E → ℝ} (hθ : ∀ e, 0 < θ e) {ρ δ μ : ℝ} (hρ : 0 < ρ) {u : V → ℝ} (hu : u ≠ 0)
    (heig : (graphIncMatrix src dst * (Matrix.diagonal (fun e ↦ (θ e)⁻¹) + ρ • 1)⁻¹ *
      (graphIncMatrix src dst)ᵀ + δ • 1) *ᵥ u = μ • u) :
    δ ≤ μ ∧ μ < δ + (2 / ρ) * (G.maxDegree : ℝ) := by
  have hlo := (eigenvalue_regNormal_theta_bounds hG hθ hρ hu heig).1
  rw [regNormal_laplacian_eq src dst hθ hρ.le, ← shiftedWeightedLap_def] at heig
  have hwW : ∀ e, θ e / (1 + ρ * θ e) < 1 / ρ := fun e ↦ by
    have hθe := hθ e
    have hden : 0 < 1 + ρ * θ e := by positivity
    rw [div_lt_div_iff₀ hden hρ]
    linarith
  have hlt := eigenvalue_shiftedWeightedLap_lt_aux hG hwW (by positivity) hdeg hu heig
  refine ⟨hlo, ?_⟩
  simpa only [show 2 * (1 / ρ) * (G.maxDegree : ℝ) = (2 / ρ) * (G.maxDegree : ℝ) by ring] using hlt

/-- Strict spectral bounds for `A (Θ⁻¹ + ρ I)⁻¹ Aᵀ + δ I` on a connected nontrivial graph: for any
connected simple graph `G` on a nontrivial finite vertex type `V`, positive `θ : E → ℝ`, and
`0 < ρ`, every eigenvalue `μ` satisfies `δ ≤ μ < δ + (2 / ρ) * G.maxDegree`. -/
theorem eigenvalue_regNormal_theta_bounds_strict_of_connected [Fintype V] [Nontrivial V] [Fintype E]
    [DecidableEq V] [DecidableEq E] {G : SimpleGraph V} [DecidableRel G.Adj] {src dst : E → V}
    (hG : IsGraphOrientation G src dst) (hconn : G.Connected)
    {θ : E → ℝ} (hθ : ∀ e, 0 < θ e) {ρ δ μ : ℝ} (hρ : 0 < ρ) {u : V → ℝ} (hu : u ≠ 0)
    (heig : (graphIncMatrix src dst * (Matrix.diagonal (fun e ↦ (θ e)⁻¹) + ρ • 1)⁻¹ *
      (graphIncMatrix src dst)ᵀ + δ • 1) *ᵥ u = μ • u) :
    δ ≤ μ ∧ μ < δ + (2 / ρ) * (G.maxDegree : ℝ) :=
  eigenvalue_regNormal_theta_bounds_strict hG (maxDegree_pos_of_connected hconn) hθ hρ hu heig

/-- Strict spectral bounds for `A (Θ⁻¹ + ρ I)⁻¹ Aᵀ + δ I` under `|V| ≤ |E|`: for any oriented
finite simple graph `G` with `Fintype.card V ≤ Fintype.card E`, positive `θ : E → ℝ`, and
`0 < ρ`, every eigenvalue `μ` satisfies `δ ≤ μ < δ + (2 / ρ) * G.maxDegree`. -/
theorem eigenvalue_regNormal_theta_bounds_strict_of_card_le [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] {G : SimpleGraph V} [DecidableRel G.Adj] {src dst : E → V}
    (hG : IsGraphOrientation G src dst) (hmn : Fintype.card V ≤ Fintype.card E)
    {θ : E → ℝ} (hθ : ∀ e, 0 < θ e) {ρ δ μ : ℝ} (hρ : 0 < ρ) {u : V → ℝ} (hu : u ≠ 0)
    (heig : (graphIncMatrix src dst * (Matrix.diagonal (fun e ↦ (θ e)⁻¹) + ρ • 1)⁻¹ *
      (graphIncMatrix src dst)ᵀ + δ • 1) *ᵥ u = μ • u) :
    δ ≤ μ ∧ μ < δ + (2 / ρ) * (G.maxDegree : ℝ) := by
  obtain ⟨v, _⟩ := Function.ne_iff.mp hu
  have : Nonempty V := ⟨v⟩
  exact eigenvalue_regNormal_theta_bounds_strict hG (maxDegree_pos_of_card_le hG hmn) hθ hρ hu heig

/-- Inverse Euclidean operator-norm bound for `regNormalMatrix`: for `0 < ρ`, `0 < δ`, and
`x, s > 0`, `‖(regNormalMatrix (graphIncMatrix src dst) ρ δ x s)⁻¹‖₂ ≤ 1 / δ`. -/
theorem l2_opNorm_regNormalMatrix_inv_le [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (src dst : E → V) {ρ δ : ℝ} {x s : E → ℝ}
    (hρ : 0 < ρ) (hδ : 0 < δ) (hxs : ∀ e, 0 < x e ∧ 0 < s e) :
    ‖(regNormalMatrix (graphIncMatrix src dst) ρ δ x s)⁻¹.toEuclideanLin.toContinuousLinearMap‖ ≤
      1 / δ := by
  rw [regNormalMatrix_eq_shiftedWeightedLap src dst δ hρ hxs]
  refine l2_opNorm_shiftedWeightedLap_inv_le src dst (fun e ↦ ?_) hδ
  exact (div_pos (hxs e).1 (add_pos (hxs e).2 (mul_pos hρ (hxs e).1))).le

/-- Hypothesis-sharpness witness for the strict upper spectral bound: on the 1-vertex connected
edgeless graph `K₁` (`Fin 1` vertex and `Empty` edge set, violating both `|V| ≤ |E|` and
nontriviality), `G.maxDegree = 0`, and for every `ρ > 0` and `δ > 0` the regularized normal
matrix equals `δ • 1`, whose eigenvalue `δ` attains `δ = δ + (2 / ρ) * G.maxDegree`. -/
theorem exists_edgeless_connected_eigenvalue_regNormal_eq {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) :
    let G : SimpleGraph (Fin 1) := ⊥
    let src : Empty → Fin 1 := Empty.elim
    let dst : Empty → Fin 1 := Empty.elim
    let x : Empty → ℝ := Empty.elim
    let s : Empty → ℝ := Empty.elim
    let u : Fin 1 → ℝ := 1
    IsGraphOrientation G src dst ∧
      G.Connected ∧
      G.maxDegree = 0 ∧
      0 < ρ ∧ 0 < δ ∧
      (∀ e : Empty, 0 < x e ∧ 0 < s e) ∧
      u ≠ 0 ∧
      regNormalMatrix (graphIncMatrix src dst) ρ δ x s *ᵥ u = δ • u ∧
      δ = δ + (2 / ρ) * (G.maxDegree : ℝ) := by
  dsimp only
  let G : SimpleGraph (Fin 1) := ⊥
  let src : Empty → Fin 1 := Empty.elim
  let dst : Empty → Fin 1 := Empty.elim
  let x : Empty → ℝ := Empty.elim
  let s : Empty → ℝ := Empty.elim
  let u : Fin 1 → ℝ := 1
  have hG : IsGraphOrientation G src dst :=
    ⟨fun e ↦ e.elim, fun e₁ ↦ e₁.elim, fun _ _ huv ↦ False.elim huv⟩
  have hconn : G.Connected :=
    ⟨fun v w ↦ by rw [Subsingleton.elim v w]⟩
  have hdeg : G.maxDegree = 0 := G.maxDegree_eq_zero_iff.mpr rfl
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    have h1 := congrFun h0 0
    simp [u] at h1
  have heig : regNormalMatrix (graphIncMatrix src dst) ρ δ x s *ᵥ u = δ • u := by
    rw [regNormalMatrix_eq_shiftedWeightedLap src dst δ hρ (fun e ↦ e.elim)]
    ext v
    have hL0 : weightedLapMatrix src dst (fun e ↦ x e / (s e + ρ * x e)) = 0 := by
      ext a b
      simp [weightedLapMatrix_apply, weightedDegMatrix_def, weightedAdjMatrix_apply]
    rw [shiftedWeightedLap_def, hL0, zero_add, Matrix.smul_mulVec, Matrix.one_mulVec]
  refine ⟨hG, hconn, hdeg, hρ, hδ, fun e ↦ e.elim, hu_ne, heig, ?_⟩
  rw [hdeg]
  simp

end Lemma4

/-! ### 6. Concrete `K₃` Non-Vacuity Witness -/

section Witness

/-- Concrete non-vacuity witness on the complete triangle graph `K₃` (`Fin 3` vertices, `Fin 3`
directed edges `0 → 1`, `1 → 2`, `0 → 2`) with `ρ = 1`, `δ = 1`, `x = 1`, `s = 1`, jointly
exhibiting `SimpleGraph.IsGraphOrientation`, `SimpleGraph.Connected`, `G.maxDegree = 2`, the
unweighted Laplacian factorization `A Aᵀ = L(K₃)`, the shifted weighted Laplacian representation
`S_{1,1} = L_{1/2} + I`, strict row diagonal dominance, positive definiteness, an explicit
eigenvector `![1, -1, 0]` with eigenvalue `5 / 2` strictly inside `[1, 5)`, and the inverse
operator-norm bound `‖S_{1,1}⁻¹‖₂ ≤ 1`. -/
theorem exists_k3_regularized_laplacian_witness :
    let G : SimpleGraph (Fin 3) := ⊤
    let src : Fin 3 → Fin 3 := ![0, 1, 0]
    let dst : Fin 3 → Fin 3 := ![1, 2, 2]
    let x : Fin 3 → ℝ := fun _ ↦ 1
    let s : Fin 3 → ℝ := fun _ ↦ 1
    let S : Matrix (Fin 3) (Fin 3) ℝ := regNormalMatrix (graphIncMatrix src dst) 1 1 x s
    ∃ u : Fin 3 → ℝ,
      IsGraphOrientation G src dst ∧
      G.Connected ∧
      G.maxDegree = 2 ∧
      graphIncMatrix src dst * (graphIncMatrix src dst)ᵀ = G.lapMatrix ℝ ∧
      S = shiftedWeightedLap src dst (fun _ ↦ 1 / 2) 1 ∧
      S.IsStrictlyRowDiagDominant ∧
      S.PosDef ∧
      u ≠ 0 ∧
      S *ᵥ u = (5 / 2 : ℝ) • u ∧
      (1 : ℝ) ≤ 5 / 2 ∧
      (5 / 2 : ℝ) < 1 + (2 / 1) * (G.maxDegree : ℝ) ∧
      ‖S⁻¹.toEuclideanLin.toContinuousLinearMap‖ ≤ 1 / 1 := by
  dsimp only
  let G : SimpleGraph (Fin 3) := ⊤
  let src : Fin 3 → Fin 3 := ![0, 1, 0]
  let dst : Fin 3 → Fin 3 := ![1, 2, 2]
  let x : Fin 3 → ℝ := fun _ ↦ 1
  let s : Fin 3 → ℝ := fun _ ↦ 1
  let S : Matrix (Fin 3) (Fin 3) ℝ := regNormalMatrix (graphIncMatrix src dst) 1 1 x s
  let u : Fin 3 → ℝ := ![1, -1, 0]
  have hG : IsGraphOrientation G src dst := by
    refine ⟨fun e ↦ by fin_cases e <;> decide,
      fun e₁ e₂ he ↦ by fin_cases e₁ <;> fin_cases e₂ <;> simp [src, dst] at he ⊢,
      fun a b hab ↦ ?_⟩
    fin_cases a <;> fin_cases b
    · exact False.elim (hab rfl)
    · exact ⟨0, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨0, by decide⟩
    · exact False.elim (hab rfl)
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨1, by decide⟩
    · exact False.elim (hab rfl)
  have hconn : G.Connected := by
    refine ⟨fun a b ↦ ?_⟩
    by_cases hab : a = b
    · subst hab; exact SimpleGraph.Reachable.refl a
    · exact SimpleGraph.Adj.reachable hab
  have hdeg : G.maxDegree = 2 := by decide
  have hlap : graphIncMatrix src dst * (graphIncMatrix src dst)ᵀ = G.lapMatrix ℝ :=
    graphIncMatrix_mul_transpose_eq_lapMatrix hG
  have hxs : ∀ e : Fin 3, 0 < x e ∧ 0 < s e := fun _ ↦ ⟨zero_lt_one, zero_lt_one⟩
  have hS : S = shiftedWeightedLap src dst (fun _ ↦ 1 / 2) 1 := by
    have h1 := regNormalMatrix_eq_shiftedWeightedLap src dst (1 : ℝ) zero_lt_one hxs
    have hw : (fun e : Fin 3 ↦ x e / (s e + 1 * x e)) = fun _ ↦ (1 / 2 : ℝ) := by
      ext e; simp [x, s]; norm_num
    rw [hw] at h1
    exact h1
  have hsdd : S.IsStrictlyRowDiagDominant :=
    isStrictlyRowDiagDominant_regNormalMatrix src dst zero_lt_one zero_lt_one hxs
  have hpd : S.PosDef := by
    rw [hS]
    exact posDef_shiftedWeightedLap src dst (fun _ ↦ by norm_num) zero_lt_one
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    have h0' := congrFun h0 0
    simp [u] at h0'
  have heig : S *ᵥ u = (5 / 2 : ℝ) • u := by
    have hL : weightedLapMatrix src dst (fun _ ↦ (1 / 2 : ℝ)) =
        (1 / 2 : ℝ) • G.lapMatrix ℝ := by
      rw [← hlap, ← graphIncMatrix_mul_diagonal_mul_transpose]
      have hd : Matrix.diagonal (fun _ : Fin 3 ↦ (1 / 2 : ℝ)) = (1 / 2 : ℝ) • 1 := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    rw [hS, shiftedWeightedLap_def, hL]
    ext v
    fin_cases v <;>
      simp [G, u, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
      norm_num
  have hbounds :=
    eigenvalue_regNormal_bounds_strict_of_connected hG hconn zero_lt_one hxs hu_ne heig
  have hinv : ‖S⁻¹.toEuclideanLin.toContinuousLinearMap‖ ≤ 1 / 1 :=
    l2_opNorm_regNormalMatrix_inv_le src dst zero_lt_one zero_lt_one hxs
  exact ⟨u, hG, hconn, hdeg, hlap, hS, hsdd, hpd, hu_ne, heig, hbounds.1, hbounds.2, hinv⟩

end Witness

end Papers.arxiv_2307_05186
