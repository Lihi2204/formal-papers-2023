module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toby van Gastelen, Wouter Edeling, Benjamin
   Sanderse, "Energy-Conserving Neural Network for Turbulence Closure Modeling",
   arXiv:2301.13770, https://arxiv.org/abs/2301.13770. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_13770.DiscreteFiltering
public import PaperLib.Analysis.Matrix.RayleighBound

import Mathlib.Algebra.Order.Chebyshev

/-!
# Coarse vs. Fine Dissipation Comparison and Non-Periodic Ghost-Cell Boundary Conditions

Formalizes Appendix B and Appendix D of van Gastelen, Edeling, and Sanderse (`arXiv:2301.13770`)
under
standard Lean axioms.

In Appendix B, we construct the uniform periodic averaging filter `W` on `ZMod (I * J)`, the
dissipation difference `Δ_D`, and the grid-spacing-independent symmetric comparison matrix `D_Δ`.
Beyond the Rayleigh eigenvalue upper bound and the periodic zero eigenvalue `λ_1^Δ = 0`
established in the paper, we provide a complete analytic Cauchy–Schwarz proof that `D_Δ` is
negative semidefinite for all positive integers `I` and `J`, resolving the non-positivity of
`Δ_D` and every eigenvalue of `D_Δ` analytically without numerical sampling.

In Appendix D, we formalize the reflection permutation matrix `P`, the exact inflow/outflow
ghost-cell splitting of fine-grid reflections into resolved averages and zero-mean subgrid-scale
fluctuations, and the rank-1 projected ghost-cell boundary conditions for the compressed
subgrid-scale variable `s`.

## Main declarations

- Periodic uniform subdivision filter: `uniformZModOwner`, `coarseVolumes_uniformZModOwner`,
  `uniformPeriodicFilter`, `uniformPeriodicFilter_mulVec_apply`,
  `uniformPeriodicFilter_eq_filterMatrix_const`, `uniformPeriodicFilter_mulVec_const`.
- Coarse vs. fine dissipation comparison: `dissipationDiff`, `dissipationDiffMatrix`,
  `dissipationDiff_eq_quadraticForm`, `isSymm_dissipationDiffMatrix`,
  `isHermitian_dissipationDiffMatrix`, `dissipationDiffMatrix_mulVec_const`,
  `dissipationDiff_le_max_eigenvalue`, `dissipationDiffMatrix_quadraticForm_nonpos`,
  `dissipationDiff_nonpos`, `eigenvalues₀_dissipationDiffMatrix_nonpos`,
  `eigenvalues₀_dissipationDiffMatrix_zero`, `dissipationDiff_strict_neg_witness`.
- Ghost-cell boundary conditions: `reversalMatrix`, `reversalMatrix_mulVec_apply`,
  `reversalMatrix_isSymm`, `reversalMatrix_mul_self`, `leftGhostFine`, `leftGhostFine_decomp`,
  `mean_leftGhostFine`, `rightGhostFine`, `rightGhostFine_decomp`, `mean_rightGhostFine`,
  `projectedSGS`, `dotProduct_t_projectedSGS`, `leftSGSGhost_of_projected`,
  `rightSGSGhost_of_projected`, `sgsGhost_sqrtJ_erratum_counterexample`.

## Source correspondence

- `appendices/dissipation.tex`:
  - : `dissipationDiff`, `dissipationDiffMatrix`,
    `dissipationDiff_eq_quadraticForm`, `isHermitian_dissipationDiffMatrix`,
    `dissipationDiffMatrix_mulVec_const`, `dissipationDiff_le_max_eigenvalue`,
    `dissipationDiffMatrix_quadraticForm_nonpos`, `dissipationDiff_nonpos`,
    `eigenvalues₀_dissipationDiffMatrix_nonpos`, `eigenvalues₀_dissipationDiffMatrix_zero`.
- `appendices/boundary_conditions.tex`:
  - , , ,
    : `reversalMatrix`, `leftGhostFine`, `leftGhostFine_midpoint`,
    `leftGhostFine_decomp`, `mean_leftGhostFine`, `sum_neg_reversalMatrix_mulVec_eq_zero`.
  - , , :
    `rightGhostFine`, `rightGhostFine_decomp`, `mean_rightGhostFine`,
    `sum_reversalMatrix_mulVec_eq_zero`.
  - : `projectedSGS`, `dotProduct_t_projectedSGS`,
    `leftSGSGhost_of_projected`, `rightSGSGhost_of_projected`,
    `sgsGhost_sqrtJ_erratum_counterexample`.

## Formalization Notes

- In `appendices/boundary_conditions.tex`, the back-projection from
  the compressed subgrid-scale variable `s_i = tᵀ μ_i` (with normalization `J tᵀ t = 1`) is
  printed as `μ_i ≈ √J t s_i` instead of `μ_i ≈ J t s_i`, whereas the immediately following
  identities `s_i = J tᵀ t s_i`, `s_{-i+1} = -J tᵀ P t s_i`, and
  `s_{I+i} = J tᵀ P t s_{I-i+1}` require the factor `J`. We formalize the consistent
  reconstruction `projectedSGS` with factor `J` and exhibit the zero-mean counterexample
  `sgsGhost_sqrtJ_erratum_counterexample`.
-/

public section

open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2301_13770

/-! ### Uniform Periodic Subdivision and Filter on `ZMod (I * J)` -/

section UniformPeriodicFilter

/-- Coarse-cell ownership map on a periodic fine grid `ZMod (I * J)` partitioned into `I`
contiguous blocks of `J` fine subcells. -/
def uniformZModOwner (I J : ℕ) (k : ZMod (I * J)) : ZMod I :=
  ((k.val / J : ℕ) : ZMod I)

lemma uniformZModOwner_def (I J : ℕ) :
    uniformZModOwner I J = fun k ↦ ((k.val / J : ℕ) : ZMod I) := by rfl

@[simp, grind =]
theorem uniformZModOwner_apply (I J : ℕ) (k : ZMod (I * J)) :
    uniformZModOwner I J k = ((k.val / J : ℕ) : ZMod I) := by rfl

private def zmodProdEquiv (I J : ℕ) [NeZero I] [NeZero J] :
    ZMod I × Fin J ≃ ZMod (I * J) where
  toFun p := ((p.1.val * J + p.2.1 : ℕ) : ZMod (I * J))
  invFun k := (((k.val / J : ℕ) : ZMod I), ⟨k.val % J, Nat.mod_lt _ (NeZero.pos J)⟩)
  left_inv p := by
    have hlt : p.1.val * J + p.2.1 < I * J := by
      have hi : p.1.val + 1 ≤ I := ZMod.val_lt p.1
      have hmul : (p.1.val + 1) * J ≤ I * J := Nat.mul_le_mul_right J hi
      have hj : p.2.1 < J := p.2.isLt
      have hlin : p.1.val * J + p.2.1 < (p.1.val + 1) * J := by
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_lt_add_left hj _
      exact lt_of_lt_of_le hlin hmul
    have hval : (((p.1.val * J + p.2.1 : ℕ) : ZMod (I * J))).val = p.1.val * J + p.2.1 :=
      ZMod.val_natCast_of_lt hlt
    have hJ : 0 < J := NeZero.pos J
    have hdiv : (p.1.val * J + p.2.1) / J = p.1.val := by
      rw [Nat.mul_comm p.1.val J, Nat.mul_add_div hJ, Nat.div_eq_of_lt p.2.isLt, add_zero]
    have hmod : (p.1.val * J + p.2.1) % J = p.2.1 := by
      rw [Nat.mul_comm p.1.val J, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
    apply Prod.ext
    · dsimp only
      rw [hval, hdiv, ZMod.natCast_zmod_val]
    · apply Fin.ext
      dsimp only
      rw [hval, hmod]
  right_inv k := by
    have hJ : 0 < J := NeZero.pos J
    have hlt : k.val / J < I := by
      rw [Nat.div_lt_iff_lt_mul hJ]
      exact ZMod.val_lt k
    have hval : (((k.val / J : ℕ) : ZMod I)).val = k.val / J :=
      ZMod.val_natCast_of_lt hlt
    dsimp only
    rw [hval, Nat.div_add_mod', ZMod.natCast_zmod_val]

private lemma zmodProdEquiv_symm_fst (I J : ℕ) [NeZero I] [NeZero J] (k : ZMod (I * J)) :
    ((zmodProdEquiv I J).symm k).1 = uniformZModOwner I J k := rfl

private lemma zmodProdEquiv_add_one (I J : ℕ) [NeZero I] [NeZero J] (i : ZMod I) (j : Fin J) :
    zmodProdEquiv I J (i + 1, j) = zmodProdEquiv I J (i, j) + (J : ZMod (I * J)) := by
  change (((i + 1).val * J + j.1 : ℕ) : ZMod (I * J)) =
    ((i.val * J + j.1 : ℕ) : ZMod (I * J)) + (J : ZMod (I * J))
  have hi : i.val < I := ZMod.val_lt i
  have h1 : (i + 1).val = (i.val + 1) % I := by
    have hcast : i + 1 = ((i.val + 1 : ℕ) : ZMod I) := by
      push_cast
      rw [ZMod.natCast_zmod_val]
    rw [hcast, ZMod.val_natCast]
  by_cases hlt : i.val + 1 < I
  · rw [h1, Nat.mod_eq_of_lt hlt]
    push_cast
    ring
  · have heq : i.val + 1 = I := by omega
    rw [h1, heq, Nat.mod_self, Nat.zero_mul, Nat.zero_add]
    have hrhs : ((i.val * J + j.1 : ℕ) : ZMod (I * J)) + (J : ZMod (I * J)) =
        (((i.val + 1) * J + j.1 : ℕ) : ZMod (I * J)) := by
      push_cast
      ring
    rw [hrhs, heq, Nat.cast_add, ZMod.natCast_self, zero_add]

/-- The periodic block-ownership map `uniformZModOwner I J` is surjective for positive `I, J`. -/
theorem uniformZModOwner_surjective (I J : ℕ) [NeZero I] [NeZero J] :
    Function.Surjective (uniformZModOwner I J) := fun i ↦ by
  refine ⟨zmodProdEquiv I J (i, ⟨0, NeZero.pos J⟩), ?_⟩
  rw [← zmodProdEquiv_symm_fst, Equiv.symm_apply_apply]

/-- On a uniform periodic grid of `I` coarse cells with `J` fine subcells each and uniform fine
cell volume `h`, every coarse cell has volume `J * h`. -/
theorem coarseVolumes_uniformZModOwner (I J : ℕ) [NeZero I] [NeZero J] (h : ℝ) :
    coarseVolumes (uniformZModOwner I J) (fun _ ↦ h) = fun _ ↦ (J : ℝ) * h := by
  ext i
  rw [coarseVolumes_def]
  have hsum : (∑ k : ZMod (I * J), if uniformZModOwner I J k = i then h else 0) =
      ∑ p : ZMod I × Fin J, if p.1 = i then h else 0 := by
    refine Fintype.sum_equiv (zmodProdEquiv I J).symm _ _ fun k ↦ ?_
    rw [zmodProdEquiv_symm_fst]
  rw [hsum, Fintype.sum_prod_type]
  have hinner : ∀ a : ZMod I, (∑ _ : Fin J, if a = i then h else 0) =
      if a = i then (J : ℝ) * h else 0 := fun a ↦ by
    by_cases ha : a = i
    · simp [ha, Finset.sum_const, nsmul_eq_mul]
    · simp [ha]
  simp_rw [hinner, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Uniform periodic spatial averaging filter `W ∈ ℝ^{I × (I * J)}` on `ZMod (I * J)`. -/
noncomputable def uniformPeriodicFilter (I J : ℕ) [NeZero I] [NeZero J] :
    Matrix (ZMod I) (ZMod (I * J)) ℝ :=
  filterMatrix (uniformZModOwner I J) (fun _ ↦ 1)

lemma uniformPeriodicFilter_def (I J : ℕ) [NeZero I] [NeZero J] :
    uniformPeriodicFilter I J = filterMatrix (uniformZModOwner I J) (fun _ ↦ 1) := by rfl

@[simp, grind =]
theorem uniformPeriodicFilter_apply (I J : ℕ) [NeZero I] [NeZero J]
    (i : ZMod I) (k : ZMod (I * J)) :
    uniformPeriodicFilter I J i k =
      if uniformZModOwner I J k = i then 1 / (J : ℝ) else 0 := by
  rw [uniformPeriodicFilter_def, filterMatrix_apply, coarseVolumes_uniformZModOwner, mul_one]

/-- The uniform periodic filter computes the arithmetic mean over the `J` fine subcells inside
each coarse cell `i`. -/
theorem uniformPeriodicFilter_mulVec_apply (I J : ℕ) [NeZero I] [NeZero J]
    (u : ZMod (I * J) → ℝ) (i : ZMod I) :
    (uniformPeriodicFilter I J *ᵥ u) i =
      (∑ j : Fin J, u (((i.val * J + j.1 : ℕ) : ZMod (I * J)))) / (J : ℝ) := by
  rw [uniformPeriodicFilter_def, filterMatrix_mulVec_apply, coarseVolumes_uniformZModOwner,
    mul_one]
  congr 1
  have hsum : (∑ k : ZMod (I * J), if uniformZModOwner I J k = i then (1 : ℝ) * u k else 0) =
      ∑ p : ZMod I × Fin J, if p.1 = i then u (zmodProdEquiv I J p) else 0 := by
    refine Fintype.sum_equiv (zmodProdEquiv I J).symm _ _ fun k ↦ ?_
    rw [zmodProdEquiv_symm_fst, Equiv.apply_symm_apply, one_mul]
  rw [hsum, Fintype.sum_prod_type]
  have hinner : ∀ a : ZMod I,
      (∑ j : Fin J, if a = i then u (zmodProdEquiv I J (a, j)) else 0) =
        if a = i then ∑ j : Fin J, u (zmodProdEquiv I J (i, j)) else 0 := fun a ↦ by
    by_cases ha : a = i
    · subst ha
      simp
    · simp [ha]
  simp_rw [hinner, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rfl

/-- For any nonzero uniform fine cell width `h`, the volume-weighted filter matrix coincides
with `uniformPeriodicFilter I J`. -/
theorem uniformPeriodicFilter_eq_filterMatrix_const (I J : ℕ) [NeZero I] [NeZero J]
    {h : ℝ} (hh : h ≠ 0) :
    uniformPeriodicFilter I J = filterMatrix (uniformZModOwner I J) (fun _ ↦ h) := by
  ext i k
  rw [uniformPeriodicFilter_apply, filterMatrix_apply, coarseVolumes_uniformZModOwner]
  have hJ : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne J)
  by_cases hki : uniformZModOwner I J k = i
  · simp only [hki, ite_true]
    field_simp
  · simp only [hki, ite_false]

/-- Constant vectors are fixed points of the uniform periodic averaging filter. -/
@[simp]
theorem uniformPeriodicFilter_mulVec_const (I J : ℕ) [NeZero I] [NeZero J] (c : ℝ) :
    uniformPeriodicFilter I J *ᵥ (fun _ ↦ c) = fun _ ↦ c := by
  ext i
  have hJ : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne J)
  rw [uniformPeriodicFilter_mulVec_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_div_cancel_left₀ _ hJ]

end UniformPeriodicFilter

/-! ### Coarse vs. Fine Dissipation Difference and Analytic Non-Positivity -/

section DissipationDiff

/-- Difference `Δ_D` between fine-grid and coarse-grid diffusive dissipation rates on a uniform
periodic 1D domain with coarse spacing `H` and refinement ratio `J`. -/
noncomputable def dissipationDiff (I J : ℕ) [NeZero I] [NeZero J] (H : ℝ)
    (u : ZMod (I * J) → ℝ) : ℝ :=
  weightedInner (fun _ ↦ H / (J : ℝ)) u (diffusionMatrix (I * J) (H / (J : ℝ)) *ᵥ u) -
    weightedInner (fun _ ↦ H) (uniformPeriodicFilter I J *ᵥ u)
      (diffusionMatrix I H *ᵥ (uniformPeriodicFilter I J *ᵥ u))

lemma dissipationDiff_def (I J : ℕ) [NeZero I] [NeZero J] (H : ℝ) (u : ZMod (I * J) → ℝ) :
    dissipationDiff I J H u =
      weightedInner (fun _ ↦ H / (J : ℝ)) u (diffusionMatrix (I * J) (H / (J : ℝ)) *ᵥ u) -
        weightedInner (fun _ ↦ H) (uniformPeriodicFilter I J *ᵥ u)
          (diffusionMatrix I H *ᵥ (uniformPeriodicFilter I J *ᵥ u)) := by rfl

/-- Grid-spacing-independent dissipation comparison matrix
`D_Δ = -L_{IJ} + J⁻¹ Wᵀ L_I W = h² D - J⁻¹ Wᵀ (H² D̄) W` on `ZMod (I * J)`. -/
noncomputable def dissipationDiffMatrix (I J : ℕ) [NeZero I] [NeZero J] :
    Matrix (ZMod (I * J)) (ZMod (I * J)) ℝ :=
  -(Matrix.periodicLaplacian (I * J)) +
    (1 / (J : ℝ)) •
      ((uniformPeriodicFilter I J)ᵀ * Matrix.periodicLaplacian I * uniformPeriodicFilter I J)

lemma dissipationDiffMatrix_def (I J : ℕ) [NeZero I] [NeZero J] :
    dissipationDiffMatrix I J =
      -(Matrix.periodicLaplacian (I * J)) +
        (1 / (J : ℝ)) •
          ((uniformPeriodicFilter I J)ᵀ * Matrix.periodicLaplacian I *
            uniformPeriodicFilter I J) := by rfl

private lemma weightedInner_const {ι : Type*} [Fintype ι] (c : ℝ) (a b : ι → ℝ) :
    weightedInner (fun _ ↦ c) a b = c * (a ⬝ᵥ b) := by
  rw [weightedInner_apply, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma dotProduct_filter_laplacian (I J : ℕ) [NeZero I] [NeZero J]
    (u : ZMod (I * J) → ℝ) :
    (uniformPeriodicFilter I J *ᵥ u) ⬝ᵥ
        (Matrix.periodicLaplacian I *ᵥ (uniformPeriodicFilter I J *ᵥ u)) =
      u ⬝ᵥ (((uniformPeriodicFilter I J)ᵀ * Matrix.periodicLaplacian I *
        uniformPeriodicFilter I J) *ᵥ u) := by
  calc
    (uniformPeriodicFilter I J *ᵥ u) ⬝ᵥ
        (Matrix.periodicLaplacian I *ᵥ (uniformPeriodicFilter I J *ᵥ u))
        = (u ᵥ* (uniformPeriodicFilter I J)ᵀ) ⬝ᵥ
            (Matrix.periodicLaplacian I *ᵥ (uniformPeriodicFilter I J *ᵥ u)) := by
          rw [Matrix.vecMul_transpose]
    _ = u ⬝ᵥ ((uniformPeriodicFilter I J)ᵀ *ᵥ
          (Matrix.periodicLaplacian I *ᵥ (uniformPeriodicFilter I J *ᵥ u))) := by
          rw [← Matrix.dotProduct_mulVec]
    _ = u ⬝ᵥ (((uniformPeriodicFilter I J)ᵀ * Matrix.periodicLaplacian I *
          uniformPeriodicFilter I J) *ᵥ u) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- Quadratic-form factorization of the dissipation difference: for any `H ≠ 0`,
`Δ_D = (J / H) * uᵀ D_Δ u`. -/
theorem dissipationDiff_eq_quadraticForm (I J : ℕ) [NeZero I] [NeZero J] {H : ℝ} (hH : H ≠ 0)
    (u : ZMod (I * J) → ℝ) :
    dissipationDiff I J H u = ((J : ℝ) / H) * (u ⬝ᵥ (dissipationDiffMatrix I J *ᵥ u)) := by
  have hJ : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne J)
  rw [dissipationDiff_def, weightedInner_const, weightedInner_const,
    diffusionMatrix_eq_smul_periodicLaplacian, diffusionMatrix_eq_smul_periodicLaplacian,
    Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_smul, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, dotProduct_filter_laplacian, dissipationDiffMatrix_def, Matrix.add_mulVec,
    Matrix.neg_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_neg, dotProduct_smul,
    smul_eq_mul]
  field_simp
  ring

/-- The dissipation comparison matrix `D_Δ` is symmetric. -/
theorem isSymm_dissipationDiffMatrix (I J : ℕ) [NeZero I] [NeZero J] :
    (dissipationDiffMatrix I J).IsSymm := by
  rw [Matrix.IsSymm, dissipationDiffMatrix_def, Matrix.transpose_add, Matrix.transpose_neg,
    Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    (Matrix.isSymm_periodicLaplacian (I * J)).eq, (Matrix.isSymm_periodicLaplacian I).eq,
    Matrix.mul_assoc]

/-- The dissipation comparison matrix `D_Δ` is real Hermitian (symmetric). -/
theorem isHermitian_dissipationDiffMatrix (I J : ℕ) [NeZero I] [NeZero J] :
    (dissipationDiffMatrix I J).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_dissipationDiffMatrix I J

/-- Constant vectors lie in the kernel of `D_Δ` under periodic boundary conditions. -/
@[simp]
theorem dissipationDiffMatrix_mulVec_const (I J : ℕ) [NeZero I] [NeZero J] (c : ℝ) :
    dissipationDiffMatrix I J *ᵥ (fun _ ↦ c) = 0 := by
  rw [dissipationDiffMatrix_def, Matrix.add_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec,
    Matrix.periodicLaplacian_mulVec_const, neg_zero, zero_add, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, uniformPeriodicFilter_mulVec_const,
    Matrix.periodicLaplacian_mulVec_const, Matrix.mulVec_zero, smul_zero]

private lemma inner_toEuclideanLin_eq_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) (u : EuclideanSpace ℝ ι) :
    ⟪u, B.toEuclideanLin u⟫_ℝ = u.ofLp ⬝ᵥ (B *ᵥ u.ofLp) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  rfl

/-- Rayleigh quotient bound on the coarse vs. fine dissipation difference: for `H > 0`,
`Δ_D(u) ≤ (J / H) * λ_max(D_Δ) * ‖u‖²`. -/
theorem dissipationDiff_le_max_eigenvalue (I J : ℕ) [NeZero I] [NeZero J] {H : ℝ}
    (hH : 0 < H) (u : EuclideanSpace ℝ (ZMod (I * J))) :
    dissipationDiff I J H u.ofLp ≤
      ((J : ℝ) / H) *
        (isHermitian_dissipationDiffMatrix I J).eigenvalues₀ ⟨0, Fintype.card_pos⟩ *
          ‖u‖ ^ 2 := by
  rw [dissipationDiff_eq_quadraticForm I J hH.ne', ← inner_toEuclideanLin_eq_dotProduct,
    mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((isHermitian_dissipationDiffMatrix I J).inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq
      u) (div_nonneg (Nat.cast_nonneg J) hH.le)

private lemma sub_eq_sum_fin_unit_steps (N J : ℕ) (u : ZMod N → ℝ) (x : ZMod N) :
    u (x + (J : ZMod N)) - u x =
      ∑ r : Fin J, (u (x + (r.1 : ZMod N) + 1) - u (x + (r.1 : ZMod N))) := by
  have htel := Finset.sum_range_sub (fun r : ℕ ↦ u (x + (r : ZMod N))) J
  rw [Fin.sum_univ_eq_sum_range
    (fun r : ℕ ↦ u (x + (r : ZMod N) + 1) - u (x + (r : ZMod N))) J]
  have hcongr : ∑ r ∈ Finset.range J, (u (x + (r : ZMod N) + 1) - u (x + (r : ZMod N))) =
      ∑ r ∈ Finset.range J, (u (x + ((r + 1 : ℕ) : ZMod N)) - u (x + (r : ZMod N))) :=
    Finset.sum_congr rfl fun _ _ ↦ by push_cast; rw [add_assoc]
  rw [hcongr, htel, Nat.cast_zero, add_zero]

/-- Explicit Dirichlet-energy expansion of the quadratic form `uᵀ D_Δ u`. -/
theorem dissipationDiffMatrix_quadraticForm_eq (I J : ℕ) [NeZero I] [NeZero J]
    (u : ZMod (I * J) → ℝ) :
    u ⬝ᵥ (dissipationDiffMatrix I J *ᵥ u) =
      -(∑ k : ZMod (I * J), (u (k + 1) - u k) ^ 2) +
        (1 / (J : ℝ)) *
          ∑ i : ZMod I,
            ((uniformPeriodicFilter I J *ᵥ u) (i + 1) -
              (uniformPeriodicFilter I J *ᵥ u) i) ^ 2 := by
  rw [dissipationDiffMatrix_def, Matrix.add_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec,
    dotProduct_add, dotProduct_neg, dotProduct_smul, smul_eq_mul,
    Matrix.dotProduct_periodicLaplacian_mulVec, ← dotProduct_filter_laplacian,
    Matrix.dotProduct_periodicLaplacian_mulVec]

/-- Analytic negative semidefiniteness of `D_Δ`: for all positive `I, J` and every profile `u`,
`uᵀ D_Δ u ≤ 0`. -/
theorem dissipationDiffMatrix_quadraticForm_nonpos (I J : ℕ) [NeZero I] [NeZero J]
    (u : ZMod (I * J) → ℝ) :
    u ⬝ᵥ (dissipationDiffMatrix I J *ᵥ u) ≤ 0 := by
  rw [dissipationDiffMatrix_quadraticForm_eq]
  have hJ_pos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr (NeZero.pos J)
  have hJ_ne : (J : ℝ) ≠ 0 := hJ_pos.ne'
  let step : ZMod (I * J) → ℝ := fun k ↦ u (k + 1) - u k
  have hcell : ∀ i : ZMod I,
      ((uniformPeriodicFilter I J *ᵥ u) (i + 1) - (uniformPeriodicFilter I J *ᵥ u) i) ^ 2 ≤
        ∑ j : Fin J, ∑ r : Fin J,
          step (zmodProdEquiv I J (i, j) + (r.1 : ZMod (I * J))) ^ 2 := fun i ↦ by
    have hdiff : (uniformPeriodicFilter I J *ᵥ u) (i + 1) - (uniformPeriodicFilter I J *ᵥ u) i =
        (∑ p : Fin J × Fin J,
          step (zmodProdEquiv I J (i, p.1) + (p.2.1 : ZMod (I * J)))) / (J : ℝ) := by
      rw [uniformPeriodicFilter_mulVec_apply, uniformPeriodicFilter_mulVec_apply, ← sub_div,
        ← Finset.sum_sub_distrib, Fintype.sum_prod_type]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change u (zmodProdEquiv I J (i + 1, j)) - u (zmodProdEquiv I J (i, j)) = _
      rw [zmodProdEquiv_add_one, sub_eq_sum_fin_unit_steps]
    rw [hdiff, div_pow]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin J × Fin J))
      (fun _ ↦ (1 : ℝ))
      (fun p : Fin J × Fin J ↦ step (zmodProdEquiv I J (i, p.1) + (p.2.1 : ZMod (I * J))))
    have hones : (∑ _p : Fin J × Fin J, (1 : ℝ) ^ 2) = (J : ℝ) ^ 2 := by
      simp [sq]
    simp only [one_mul] at hcs
    rw [hones] at hcs
    have hprod : ∑ p : Fin J × Fin J,
        step (zmodProdEquiv I J (i, p.1) + (p.2.1 : ZMod (I * J))) ^ 2 =
        ∑ j : Fin J, ∑ r : Fin J,
          step (zmodProdEquiv I J (i, j) + (r.1 : ZMod (I * J))) ^ 2 :=
      Fintype.sum_prod_type
        (fun p : Fin J × Fin J ↦
          step (zmodProdEquiv I J (i, p.1) + (p.2.1 : ZMod (I * J))) ^ 2)
    rw [hprod] at hcs
    exact (div_le_iff₀ (sq_pos_of_pos hJ_pos)).2 (by linarith)
  have hsum_le :
      ∑ i : ZMod I,
        ((uniformPeriodicFilter I J *ᵥ u) (i + 1) - (uniformPeriodicFilter I J *ᵥ u) i) ^ 2 ≤
      ∑ i : ZMod I, ∑ j : Fin J, ∑ r : Fin J,
        step (zmodProdEquiv I J (i, j) + (r.1 : ZMod (I * J))) ^ 2 :=
    Finset.sum_le_sum fun i _ ↦ hcell i
  have hsum_eq :
      ∑ i : ZMod I, ∑ j : Fin J, ∑ r : Fin J,
        step (zmodProdEquiv I J (i, j) + (r.1 : ZMod (I * J))) ^ 2 =
      (J : ℝ) * ∑ k : ZMod (I * J), step k ^ 2 := by
    calc
      ∑ i : ZMod I, ∑ j : Fin J, ∑ r : Fin J,
          step (zmodProdEquiv I J (i, j) + (r.1 : ZMod (I * J))) ^ 2
          = ∑ p : ZMod I × Fin J, ∑ r : Fin J,
              step (zmodProdEquiv I J p + (r.1 : ZMod (I * J))) ^ 2 :=
            (Fintype.sum_prod_type
              (fun p : ZMod I × Fin J ↦
                ∑ r : Fin J, step (zmodProdEquiv I J p + (r.1 : ZMod (I * J))) ^ 2)).symm
      _ = ∑ r : Fin J, ∑ p : ZMod I × Fin J,
            step (zmodProdEquiv I J p + (r.1 : ZMod (I * J))) ^ 2 :=
            Finset.sum_comm
      _ = ∑ r : Fin J, ∑ k : ZMod (I * J), step (k + (r.1 : ZMod (I * J))) ^ 2 := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            exact Fintype.sum_equiv (zmodProdEquiv I J)
              (fun p ↦ step (zmodProdEquiv I J p + (r.1 : ZMod (I * J))) ^ 2)
              (fun k ↦ step (k + (r.1 : ZMod (I * J))) ^ 2)
              (fun _ ↦ rfl)
      _ = ∑ _r : Fin J, ∑ k : ZMod (I * J), step k ^ 2 := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            exact Fintype.sum_equiv (Equiv.addRight (r.1 : ZMod (I * J)))
              (fun k ↦ step (k + (r.1 : ZMod (I * J))) ^ 2)
              (fun k ↦ step k ^ 2)
              (fun _ ↦ rfl)
      _ = (J : ℝ) * ∑ k : ZMod (I * J), step k ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hscaled :
      (1 / (J : ℝ)) *
        ∑ i : ZMod I,
          ((uniformPeriodicFilter I J *ᵥ u) (i + 1) - (uniformPeriodicFilter I J *ᵥ u) i) ^ 2 ≤
      ∑ k : ZMod (I * J), step k ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left (hsum_le.trans_eq hsum_eq)
      (by positivity : 0 ≤ 1 / (J : ℝ))
    have hsimp : (1 / (J : ℝ)) * ((J : ℝ) * ∑ k : ZMod (I * J), step k ^ 2) =
        ∑ k : ZMod (I * J), step k ^ 2 := by
      field_simp
    rwa [hsimp] at hmul
  linarith

/-- Fine-grid periodic diffusion always extracts at least as much energy as coarse-grid periodic
diffusion: `Δ_D(u) ≤ 0` for all positive `I, J`, `H > 0`, and every velocity profile `u`. -/
theorem dissipationDiff_nonpos (I J : ℕ) [NeZero I] [NeZero J] {H : ℝ} (hH : 0 < H)
    (u : ZMod (I * J) → ℝ) :
    dissipationDiff I J H u ≤ 0 := by
  rw [dissipationDiff_eq_quadraticForm I J hH.ne']
  exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg (Nat.cast_nonneg J) hH.le)
    (dissipationDiffMatrix_quadraticForm_nonpos I J u)

/-- Every eigenvalue of `D_Δ` is non-positive for all positive integers `I` and `J`. -/
theorem eigenvalues₀_dissipationDiffMatrix_nonpos (I J : ℕ) [NeZero I] [NeZero J]
    (k : Fin (Fintype.card (ZMod (I * J)))) :
    (isHermitian_dissipationDiffMatrix I J).eigenvalues₀ k ≤ 0 := by
  set hH := isHermitian_dissipationDiffMatrix I J
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
  set b := hT.eigenvectorBasis finrank_euclideanSpace
  have heig : (dissipationDiffMatrix I J).toEuclideanLin (b k) = hH.eigenvalues₀ k • b k :=
    hT.apply_eigenvectorBasis finrank_euclideanSpace k
  have hval : hH.eigenvalues₀ k = ⟪b k, (dissipationDiffMatrix I J).toEuclideanLin (b k)⟫_ℝ := by
    rw [heig, real_inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 k, one_pow,
      mul_one]
  rw [hval, inner_toEuclideanLin_eq_dotProduct]
  exact dissipationDiffMatrix_quadraticForm_nonpos I J (b k).ofLp

/-- Under periodic boundary conditions, the largest eigenvalue of `D_Δ` is identically `0`. -/
theorem eigenvalues₀_dissipationDiffMatrix_zero (I J : ℕ) [NeZero I] [NeZero J] :
    (isHermitian_dissipationDiffMatrix I J).eigenvalues₀ ⟨0, Fintype.card_pos⟩ = 0 := by
  refine le_antisymm (eigenvalues₀_dissipationDiffMatrix_nonpos I J ⟨0, Fintype.card_pos⟩) ?_
  set hH := isHermitian_dissipationDiffMatrix I J
  let c₁ : EuclideanSpace ℝ (ZMod (I * J)) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  have hzero : (dissipationDiffMatrix I J).toEuclideanLin c₁ = 0 := by
    ext k
    change (dissipationDiffMatrix I J *ᵥ (fun _ ↦ (1 : ℝ))) k = 0
    rw [dissipationDiffMatrix_mulVec_const, Pi.zero_apply]
  have hup := hH.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq c₁
  rw [hzero, inner_zero_right] at hup
  have hnorm_pos : 0 < ‖c₁‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum : (∑ _k : ZMod (I * J), ‖(1 : ℝ)‖ ^ 2) = ((I * J : ℕ) : ℝ) := by
      simp [Finset.sum_const, ZMod.card, nsmul_eq_mul]
    change 0 < ∑ _k : ZMod (I * J), ‖(1 : ℝ)‖ ^ 2
    rw [hsum]
    exact Nat.cast_pos.mpr (NeZero.pos (I * J))
  exact nonneg_of_mul_nonneg_left hup hnorm_pos

/-- Non-vacuity witness showing strict inequality `Δ_D(u) < 0` on a subgrid-oscillating mode:
on `I = 2, J = 2, H = 1`, the alternating mode `u = (1, -1, 1, -1)` has zero coarse average
and satisfies `Δ_D(u) = -32 < 0`. -/
theorem dissipationDiff_strict_neg_witness :
    let u : ZMod (2 * 2) → ℝ := fun k ↦ if k.val % 2 = 0 then 1 else -1
    uniformPeriodicFilter 2 2 *ᵥ u = 0 ∧ dissipationDiff 2 2 1 u = -32 := by
  intro u
  have hv0 : (0 : ZMod (2 * 2)).val = 0 := by decide
  have hv1 : (1 : ZMod (2 * 2)).val = 1 := by decide
  have hv2 : (2 : ZMod (2 * 2)).val = 2 := by decide
  have hv3 : (3 : ZMod (2 * 2)).val = 3 := by decide
  have hu0 : u 0 = 1 := by simp [u, hv0]
  have hu1 : u 1 = -1 := by simp [u, hv1]
  have hu2 : u 2 = 1 := by simp [u, hv2]
  have hu3 : u 3 = -1 := by simp [u, hv3]
  have hW : uniformPeriodicFilter 2 2 *ᵥ u = 0 := by
    ext i
    rw [uniformPeriodicFilter_mulVec_apply, Pi.zero_apply]
    fin_cases i
    · change (∑ j : Fin 2, u (((0 * 2 + j.1 : ℕ) : ZMod (2 * 2)))) / (2 : ℝ) = 0
      rw [Fin.sum_univ_two]
      simp [hu0, hu1]
    · change (∑ j : Fin 2, u (((1 * 2 + j.1 : ℕ) : ZMod (2 * 2)))) / (2 : ℝ) = 0
      rw [Fin.sum_univ_two]
      simp [hu2, hu3]
  refine ⟨hW, ?_⟩
  rw [dissipationDiff_eq_quadraticForm 2 2 one_ne_zero, dissipationDiffMatrix_quadraticForm_eq,
    hW]
  simp only [Pi.zero_apply, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, mul_zero, add_zero]
  have hsum : ∑ k : ZMod (2 * 2), (u (k + 1) - u k) ^ 2 = 16 := by
    have h4 : (Finset.univ : Finset (ZMod (2 * 2))) = {0, 1, 2, 3} := by decide
    rw [h4]
    have hd0 : (0 : ZMod (2 * 2)) ∉ ({1, 2, 3} : Finset (ZMod (2 * 2))) := by decide
    have hd1 : (1 : ZMod (2 * 2)) ∉ ({2, 3} : Finset (ZMod (2 * 2))) := by decide
    have hd2 : (2 : ZMod (2 * 2)) ∉ ({3} : Finset (ZMod (2 * 2))) := by decide
    rw [Finset.sum_insert hd0, Finset.sum_insert hd1, Finset.sum_insert hd2,
      Finset.sum_singleton]
    have ha0 : (0 : ZMod (2 * 2)) + 1 = 1 := by decide
    have ha1 : (1 : ZMod (2 * 2)) + 1 = 2 := by decide
    have ha2 : (2 : ZMod (2 * 2)) + 1 = 3 := by decide
    have ha3 : (3 : ZMod (2 * 2)) + 1 = 0 := by decide
    rw [ha0, ha1, ha2, ha3, hu0, hu1, hu2, hu3]
    norm_num
  rw [hsum]
  norm_num

end DissipationDiff

/-! ### Non-Periodic Ghost-Cell Boundary Conditions and Projected SGS Reflections -/

section NonPeriodicBCs

/-- Reflection (reversal) permutation matrix `P ∈ ℝ^{J × J}` reversing the `J` fine subcells
within a coarse cell. -/
def reversalMatrix (J : ℕ) : Matrix (Fin J) (Fin J) ℝ :=
  Matrix.of fun j k ↦ if k = j.rev then 1 else 0

lemma reversalMatrix_def (J : ℕ) :
    reversalMatrix J = Matrix.of fun j k ↦ if k = j.rev then 1 else 0 := by rfl

@[simp, grind =]
theorem reversalMatrix_apply (J : ℕ) (j k : Fin J) :
    reversalMatrix J j k = if k = j.rev then 1 else 0 := by rfl

/-- Action of the reversal permutation matrix: `(P v)_j = v_{J - 1 - j}`. -/
@[simp, grind =]
theorem reversalMatrix_mulVec_apply (J : ℕ) (v : Fin J → ℝ) (j : Fin J) :
    (reversalMatrix J *ᵥ v) j = v j.rev := by
  simp only [Matrix.mulVec, dotProduct, reversalMatrix_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The reversal permutation matrix is symmetric: `Pᵀ = P`. -/
theorem reversalMatrix_isSymm (J : ℕ) : (reversalMatrix J).IsSymm := by
  refine Matrix.IsSymm.ext fun j k ↦ ?_
  have hiff : (j = k.rev) ↔ (k = j.rev) :=
    ⟨fun h ↦ by rw [h, Fin.rev_rev], fun h ↦ by rw [h, Fin.rev_rev]⟩
  simp only [reversalMatrix_apply, hiff]

/-- The reversal permutation matrix is an involution: `P * P = 1`. -/
@[simp]
theorem reversalMatrix_mul_self (J : ℕ) : reversalMatrix J * reversalMatrix J = 1 := by
  ext j k
  have h : (reversalMatrix J * reversalMatrix J) j k =
      (reversalMatrix J *ᵥ (reversalMatrix J *ᵥ Pi.single k (1 : ℝ))) j := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_single_one, Matrix.col_apply]
  rw [h, reversalMatrix_mulVec_apply, reversalMatrix_mulVec_apply, Fin.rev_rev,
    Pi.single_apply, Matrix.one_apply]

/-- Reversing subcell order preserves the sum over a coarse cell. -/
theorem sum_reversalMatrix_mulVec (J : ℕ) (v : Fin J → ℝ) :
    ∑ j : Fin J, (reversalMatrix J *ᵥ v) j = ∑ j : Fin J, v j := by
  simp_rw [reversalMatrix_mulVec_apply]
  let revEquiv : Fin J ≃ Fin J := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
  exact Equiv.sum_comp revEquiv v

/-- Reflecting a zero-mean SGS profile preserves the zero-mean property
(`∑ j, (P μ)_j = 0`). -/
theorem sum_reversalMatrix_mulVec_eq_zero {J : ℕ} {μ_i : Fin J → ℝ}
    (hμ : ∑ j : Fin J, μ_i j = 0) :
    ∑ j : Fin J, (reversalMatrix J *ᵥ μ_i) j = 0 := by
  rw [sum_reversalMatrix_mulVec, hμ]

/-- Negated reflection of a zero-mean SGS profile preserves zero mean (`∑ j, -(P μ)_j = 0`). -/
theorem sum_neg_reversalMatrix_mulVec_eq_zero {J : ℕ} {μ_i : Fin J → ℝ}
    (hμ : ∑ j : Fin J, μ_i j = 0) :
    ∑ j : Fin J, -(reversalMatrix J *ᵥ μ_i) j = 0 := by
  rw [Finset.sum_neg_distrib, sum_reversalMatrix_mulVec_eq_zero hμ, neg_zero]

/-- Left inflow Dirichlet ghost-cell fine profile obtained by antisymmetric reflection about the
boundary value `α`: `u_{-i+1, j} = 2 α - (ū_i + μ_{i, rev j})`. -/
def leftGhostFine {J : ℕ} (α uBar_i : ℝ) (μ_i : Fin J → ℝ) (j : Fin J) : ℝ :=
  2 * α - (uBar_i + μ_i j.rev)

lemma leftGhostFine_def {J : ℕ} (α uBar_i : ℝ) (μ_i : Fin J → ℝ) :
    leftGhostFine α uBar_i μ_i = fun j ↦ 2 * α - (uBar_i + μ_i j.rev) := by rfl

@[simp, grind =]
theorem leftGhostFine_apply {J : ℕ} (α uBar_i : ℝ) (μ_i : Fin J → ℝ) (j : Fin J) :
    leftGhostFine α uBar_i μ_i j = 2 * α - (uBar_i + μ_i j.rev) := by rfl

/-- The mirrored pair of fine cells across the left inflow boundary averages to `α`. -/
theorem leftGhostFine_midpoint {J : ℕ} (α uBar_i : ℝ) (μ_i : Fin J → ℝ) (j : Fin J) :
    (leftGhostFine α uBar_i μ_i j.rev + (uBar_i + μ_i j)) / 2 = α := by
  rw [leftGhostFine_apply, Fin.rev_rev]
  ring

/-- Exact resolved/SGS splitting of the left inflow ghost profile into coarse ghost average
`2 α - ū_i` and reflected SGS fluctuation `-P μ_i`. -/
theorem leftGhostFine_decomp {J : ℕ} (α uBar_i : ℝ) (μ_i : Fin J → ℝ) :
    leftGhostFine α uBar_i μ_i = fun j ↦ (2 * α - uBar_i) + (-(reversalMatrix J *ᵥ μ_i) j) := by
  ext j
  rw [leftGhostFine_apply, reversalMatrix_mulVec_apply]
  ring

/-- Coarse average of the left inflow ghost cell equals `2 α - ū_i` whenever `μ_i` has zero
mean. -/
theorem mean_leftGhostFine {J : ℕ} [NeZero J] (α uBar_i : ℝ) {μ_i : Fin J → ℝ}
    (hμ : ∑ j : Fin J, μ_i j = 0) :
    (∑ j : Fin J, leftGhostFine α uBar_i μ_i j) / (J : ℝ) = 2 * α - uBar_i := by
  have hJ : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne J)
  rw [leftGhostFine_decomp, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, sum_neg_reversalMatrix_mulVec_eq_zero hμ, add_zero,
    mul_div_cancel_left₀ _ hJ]

/-- Right symmetric outflow ghost-cell fine profile obtained by even reflection across the right
boundary: `u_{I+i, j} = ū_{I-i+1} + μ_{I-i+1, rev j}`. -/
def rightGhostFine {J : ℕ} (uBar_i : ℝ) (μ_i : Fin J → ℝ) (j : Fin J) : ℝ :=
  uBar_i + μ_i j.rev

lemma rightGhostFine_def {J : ℕ} (uBar_i : ℝ) (μ_i : Fin J → ℝ) :
    rightGhostFine uBar_i μ_i = fun j ↦ uBar_i + μ_i j.rev := by rfl

@[simp, grind =]
theorem rightGhostFine_apply {J : ℕ} (uBar_i : ℝ) (μ_i : Fin J → ℝ) (j : Fin J) :
    rightGhostFine uBar_i μ_i j = uBar_i + μ_i j.rev := by rfl

/-- Exact resolved/SGS splitting of the right outflow ghost profile into coarse ghost average
`ū_{I-i+1}` and reflected SGS fluctuation `P μ_{I-i+1}`. -/
theorem rightGhostFine_decomp {J : ℕ} (uBar_i : ℝ) (μ_i : Fin J → ℝ) :
    rightGhostFine uBar_i μ_i = fun j ↦ uBar_i + (reversalMatrix J *ᵥ μ_i) j := by
  ext j
  rw [rightGhostFine_apply, reversalMatrix_mulVec_apply]

/-- Coarse average of the right outflow ghost cell equals `ū_{I-i+1}` whenever `μ_i` has zero
mean. -/
theorem mean_rightGhostFine {J : ℕ} [NeZero J] (uBar_i : ℝ) {μ_i : Fin J → ℝ}
    (hμ : ∑ j : Fin J, μ_i j = 0) :
    (∑ j : Fin J, rightGhostFine uBar_i μ_i j) / (J : ℝ) = uBar_i := by
  have hJ : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne J)
  rw [rightGhostFine_decomp, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, sum_reversalMatrix_mulVec_eq_zero hμ, add_zero,
    mul_div_cancel_left₀ _ hJ]

/-- Rank-1 back-projected physical SGS profile `μ_i = J s_i t` associated with a compression
vector `t : Fin J → ℝ` normalized by `J * (t ⬝ᵥ t) = 1`. -/
def projectedSGS (J : ℕ) (t : Fin J → ℝ) (s : ℝ) : Fin J → ℝ :=
  (J : ℝ) • (s • t)

lemma projectedSGS_def (J : ℕ) (t : Fin J → ℝ) (s : ℝ) :
    projectedSGS J t s = (J : ℝ) • (s • t) := by rfl

@[simp, grind =]
theorem projectedSGS_apply (J : ℕ) (t : Fin J → ℝ) (s : ℝ) (j : Fin J) :
    projectedSGS J t s j = (J : ℝ) * (s * t j) := by rfl

/-- Round-trip projection consistency: when `J * (t ⬝ᵥ t) = 1`, compressing `projectedSGS J t s`
with `t` recovers `s`. -/
theorem dotProduct_t_projectedSGS {J : ℕ} {t : Fin J → ℝ} (ht : (J : ℝ) * (t ⬝ᵥ t) = 1) (s : ℝ) :
    t ⬝ᵥ projectedSGS J t s = s := by
  rw [projectedSGS_def, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  calc
    (J : ℝ) * (s * (t ⬝ᵥ t)) = ((J : ℝ) * (t ⬝ᵥ t)) * s := by ring
    _ = s := by rw [ht, one_mul]

/-- Left inflow ghost-cell rule for the compressed SGS variable: projecting `-P (J s t)` via `t`
yields `-J (tᵀ P t) s`. -/
theorem leftSGSGhost_of_projected (J : ℕ) (t : Fin J → ℝ) (s : ℝ) :
    t ⬝ᵥ (-(reversalMatrix J *ᵥ projectedSGS J t s)) =
      -(J : ℝ) * (t ⬝ᵥ (reversalMatrix J *ᵥ t)) * s := by
  rw [projectedSGS_def, Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_neg, dotProduct_smul,
    dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- Right outflow ghost-cell rule for the compressed SGS variable: projecting `P (J s t)` via `t`
yields `J (tᵀ P t) s`. -/
theorem rightSGSGhost_of_projected (J : ℕ) (t : Fin J → ℝ) (s : ℝ) :
    t ⬝ᵥ (reversalMatrix J *ᵥ projectedSGS J t s) =
      (J : ℝ) * (t ⬝ᵥ (reversalMatrix J *ᵥ t)) * s := by
  rw [projectedSGS_def, Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul]
  ring

/-- For an even compression vector (`P t = t`) normalized by `J tᵀ t = 1`, the left and right
SGS ghost rules simplify to `-s` and `s`, respectively. -/
theorem sgsGhost_of_symm_compression {J : ℕ} {t : Fin J → ℝ} (ht : (J : ℝ) * (t ⬝ᵥ t) = 1)
    (hsym : reversalMatrix J *ᵥ t = t) (s : ℝ) :
    t ⬝ᵥ (-(reversalMatrix J *ᵥ projectedSGS J t s)) = -s ∧
      t ⬝ᵥ (reversalMatrix J *ᵥ projectedSGS J t s) = s := by
  rw [leftSGSGhost_of_projected, rightSGSGhost_of_projected, hsym]
  constructor
  · calc
      -(J : ℝ) * (t ⬝ᵥ t) * s = -((J : ℝ) * (t ⬝ᵥ t)) * s := by ring
      _ = -s := by rw [ht]; ring
  · rw [ht, one_mul]

/-- For an odd compression vector (`P t = -t`) normalized by `J tᵀ t = 1`, the left and right
SGS ghost rules simplify to `s` and `-s`, respectively. -/
theorem sgsGhost_of_antisymm_compression {J : ℕ} {t : Fin J → ℝ} (ht : (J : ℝ) * (t ⬝ᵥ t) = 1)
    (hanti : reversalMatrix J *ᵥ t = -t) (s : ℝ) :
    t ⬝ᵥ (-(reversalMatrix J *ᵥ projectedSGS J t s)) = s ∧
      t ⬝ᵥ (reversalMatrix J *ᵥ projectedSGS J t s) = -s := by
  rw [leftSGSGhost_of_projected, rightSGSGhost_of_projected, hanti, dotProduct_neg]
  constructor
  · calc
      -(J : ℝ) * -(t ⬝ᵥ t) * s = ((J : ℝ) * (t ⬝ᵥ t)) * s := by ring
      _ = s := by rw [ht, one_mul]
  · calc
      (J : ℝ) * -(t ⬝ᵥ t) * s = -((J : ℝ) * (t ⬝ᵥ t)) * s := by ring
      _ = -s := by rw [ht]; ring

/-- Counterexample to the printed `√J` back-projection factor in the SGS ghost-cell derivation:
on a genuine zero-mean `J = 2` SGS subspace with normalized compression vector
`t = (1 / 2, -1 / 2)` (`2 tᵀ t = 1`) and zero-mean SGS fluctuation `μ = (1, -1)` (`s = tᵀ μ = 1`),
the literal reconstruction `μ_lit = √2 s t` fails both round-trip compression (`tᵀ μ_lit ≠ s`)
and the left ghost-cell formula (`-tᵀ P μ_lit ≠ -2 (tᵀ P t) s`), whereas the consistent
reconstruction `μ_rep = projectedSGS 2 t s = 2 s t` equals `μ` and satisfies both identities. -/
theorem sgsGhost_sqrtJ_erratum_counterexample :
    let t : Fin 2 → ℝ := ![1 / 2, -(1 / 2)]
    let μ : Fin 2 → ℝ := ![1, -1]
    let s : ℝ := t ⬝ᵥ μ
    let μ_lit : Fin 2 → ℝ := Real.sqrt 2 • (s • t)
    let μ_rep : Fin 2 → ℝ := projectedSGS 2 t s
    (∑ j : Fin 2, t j = 0) ∧
    (∑ j : Fin 2, μ j = 0) ∧
    (2 : ℝ) * (t ⬝ᵥ t) = 1 ∧
    s = 1 ∧
    t ⬝ᵥ μ_lit ≠ s ∧
    t ⬝ᵥ (-(reversalMatrix 2 *ᵥ μ_lit)) ≠ -(2 : ℝ) * (t ⬝ᵥ (reversalMatrix 2 *ᵥ t)) * s ∧
    μ_rep = μ ∧
    t ⬝ᵥ μ_rep = s ∧
    t ⬝ᵥ (-(reversalMatrix 2 *ᵥ μ_rep)) = -(2 : ℝ) * (t ⬝ᵥ (reversalMatrix 2 *ᵥ t)) * s := by
  intro t μ s μ_lit μ_rep
  have ht_sum : ∑ j : Fin 2, t j = 0 := by
    rw [Fin.sum_univ_two]
    simp [t]
  have hμ_sum : ∑ j : Fin 2, μ j = 0 := by
    rw [Fin.sum_univ_two]
    simp [μ]
  have htt : t ⬝ᵥ t = 1 / 2 := by
    rw [dotProduct, Fin.sum_univ_two]
    simp [t]
    norm_num
  have hnorm : (2 : ℝ) * (t ⬝ᵥ t) = 1 := by
    rw [htt]
    norm_num
  have hs : s = 1 := by
    simp only [s, dotProduct, Fin.sum_univ_two, t, μ]
    norm_num
  have hPt : reversalMatrix 2 *ᵥ t = -t := by
    ext j
    fin_cases j <;> simp [t]
  have htPt : t ⬝ᵥ (reversalMatrix 2 *ᵥ t) = -(1 / 2) := by
    rw [hPt, dotProduct_neg, htt]
  have hsqrt_ne : Real.sqrt 2 * (1 / 2 : ℝ) ≠ 1 := by
    intro h
    have hsq := congrArg (fun x : ℝ ↦ x ^ 2) h
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hlit_proj : t ⬝ᵥ μ_lit ≠ s := by
    rw [hs]
    simp only [μ_lit, hs, one_smul, dotProduct_smul, smul_eq_mul, htt]
    exact hsqrt_ne
  have hlit_ghost :
      t ⬝ᵥ (-(reversalMatrix 2 *ᵥ μ_lit)) ≠ -(2 : ℝ) * (t ⬝ᵥ (reversalMatrix 2 *ᵥ t)) * s := by
    simp only [μ_lit, hs, one_smul, Matrix.mulVec_smul, dotProduct_neg, dotProduct_smul,
      smul_eq_mul, htPt]
    intro h
    exact hsqrt_ne (by linarith)
  have hrep_eq : μ_rep = μ := by
    ext j
    fin_cases j <;> simp [μ_rep, projectedSGS_apply, hs, t, μ]
  have hrep_proj : t ⬝ᵥ μ_rep = s := dotProduct_t_projectedSGS hnorm s
  have hrep_ghost :
      t ⬝ᵥ (-(reversalMatrix 2 *ᵥ μ_rep)) = -(2 : ℝ) * (t ⬝ᵥ (reversalMatrix 2 *ᵥ t)) * s :=
    leftSGSGhost_of_projected 2 t s
  exact ⟨ht_sum, hμ_sum, hnorm, hs, hlit_proj, hlit_ghost, hrep_eq, hrep_proj, hrep_ghost⟩

end NonPeriodicBCs

end Papers.arxiv_2301_13770
