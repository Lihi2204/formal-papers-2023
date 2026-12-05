module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérémy Briant, Paul Mycek, Mayeul
   Destouches, Olivier Goux, Serge Gratton, Selime Gürol, Ehouarn Simon, Anthony T. Weaver, "A
   filtered multilevel Monte Carlo method for estimating the expectation of cell-centered
   discretized random fields", arXiv:2311.06069, https://arxiv.org/abs/2311.06069, DOI:
   https://doi.org/10.1615/Int.J.UncertaintyQuantification.2025057754. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_06069.SpectralMLMCAndGalerkin

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Second-Order Shapiro Filter, Filtered Spectral Blocks, and Concrete Witnesses

Formalization of Section 3.5, Appendix F, the non-isometry remark in Section 2.5, and the
concrete `Fin 4`/`Fin 8` spectral and covariance-trace witnesses of Briant et al.
(`arXiv:2311.06069`):
- Periodic second-order Shapiro filter `shapiroKernel`, `shapiroFilter`, symmetry, Hartley
  diagonalization (`shapiroFilter_mulVec_cellHartleyVector_general`,
  `shapiroFilter_mul_cellHartleyMatrix_general`), and the two-level filtered transfer operators
  `filteredGridProlongation1D` and `filteredGridRestriction1D`.
- Linear-interpolation characterization of `filteredGridProlongation1D` (`1/4`, `3/4` stencil) and
  failure of unweighted Gram preservation `filteredGridProlongation1D_not_gram_preserving` for all
  `n₀ ≥ 2`.
- Two-level filtered block matrix `twoLevelFilteredBlockMatrix`, Frobenius reduction
  `twoLevel_filtered_variance_circulant_frob`, filtered Galerkin eigenvalues
  `filteredGalerkinEigenvalues`, and cubic/sixth/twelfth-power damping comparisons.
- Non-vacuity witnesses `spectral_analysis_fin_four_eight_witness` and
  `weightedVecVariance_trace_fin_four_witness`.

## Source correspondence

- `body-final.tex`:
  - Sec. 2.5:
    `filteredGridProlongation1D_not_gram_preserving`.
  - Sec. 3.5 (Shapiro filtering): `shapiroKernel`, `shapiroFilter`, `isSymm_shapiroFilter`,
    `shapiroFilter_mulVec`, `filteredGridProlongation1D`, `filteredGridRestriction1D`,
    `transpose_filteredGridProlongation1D`, `filteredGridProlongation1D_mulVec_eq_linearInterp`,
    `filteredProlong_mulVec_cellHartleyVector`,
    `filteredRestrict_mulVec_cellHartleyVector_lower`,
    `filteredRestrict_mulVec_cellHartleyVector_upper`, `hartleyFilteredBlockCoupling`,
    `filteredProlong_mul_cellHartleyMatrix`, `filteredRestrict_mul_cellHartleyMatrix`,
    `transpose_cellHartleyMatrix_mul_filteredProlong`,
    `transpose_cellHartleyMatrix_mul_filteredRestrict`, `twoLevelFilteredBlockMatrix`,
    `filteredProlong_mul_hartley_diag_mul_filteredRestrict`,
    `twoLevelFilteredBlockMatrix_eq_fromBlocks`, `twoLevel_filtered_variance_circulant_frob`,
    `filteredGalerkinEigenvalues`, `filteredGalerkinCoarseOp_diag_hartley`,
    `twoLevelFilteredBlockMatrix_galerkin_blocks`, `abs_hartleyDampingCoeff_cube_mul_le`,
    `hartleyDampingCoeff_pow_six_mul_le_sq`, `hartleyDampingCoeff_pow_twelve_le_four`.
- `appendices.tex`:
  - App. F:
    `shapiroFilter_mulVec_cellHartleyVector_general`, `shapiroFilter_mul_cellHartleyMatrix_general`,
    `shapiroFilter_mulVec_cellHartleyVector`, `shapiroFilter_mul_cellHartleyMatrix`.
- Witnesses: `spectral_analysis_fin_four_eight_witness`,
  `weightedVecVariance_trace_fin_four_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_06069

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder InnerProductSpace RealInnerProductSpace

/-! ### Second-Order Shapiro Filter and Two-Level F-MLMC Block Matrix -/

section ShapiroFilterAndFMLMC

/-- Periodic circulant kernel `(1 / 4) (2 δ_{k,0} + δ_{k,1} + δ_{k,-1})` of the Shapiro filter. -/
noncomputable def shapiroKernel (n : ℕ) (k : Fin n) : ℝ :=
  have : NeZero n := ⟨Nat.ne_zero_of_lt k.isLt⟩
  (1 / 4 : ℝ) * ((if k = 0 then 2 else 0) + (if k = 1 then 1 else 0) + (if k = -1 then 1 else 0))

theorem shapiroKernel_def (n : ℕ) (k : Fin n) :
    shapiroKernel n k =
      have : NeZero n := ⟨Nat.ne_zero_of_lt k.isLt⟩
      (1 / 4 : ℝ) *
        ((if k = 0 then 2 else 0) + (if k = 1 then 1 else 0) + (if k = -1 then 1 else 0)) := rfl

/-- Second-order periodic Shapiro filter `S_n = Circ(shapiroKernel n)`. -/
noncomputable def shapiroFilter (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.circulant (shapiroKernel n)

theorem shapiroFilter_def (n : ℕ) : shapiroFilter n = Matrix.circulant (shapiroKernel n) := rfl

@[simp, grind =] theorem shapiroFilter_apply (n : ℕ) [NeZero n] (i j : Fin n) :
    shapiroFilter n i j = (1 / 4 : ℝ) *
      ((if i = j then 2 else 0) + (if i = j + 1 then 1 else 0) + (if j = i + 1 then 1 else 0)) := by
  rw [shapiroFilter_def, Matrix.circulant_apply]; dsimp only [shapiroKernel]
  simp only [sub_eq_iff_eq_add', show (i - j = 0) ↔ i = j from sub_eq_zero,
    show (i - j = (-1 : Fin n)) ↔ j = i + 1 from
      ⟨fun h ↦ by calc j = (-1 : Fin n) + j + 1 := by abel
        _ = (i - j) + j + 1 := by rw [h]
        _ = i + 1 := by rw [sub_add_cancel], fun h ↦ by subst h; abel⟩]

/-- Symmetry of the second-order Shapiro filter matrix. -/
theorem isSymm_shapiroFilter (n : ℕ) : (shapiroFilter n).IsSymm := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext i; exact i.elim0
  · have : NeZero n := ⟨hn.ne'⟩
    rw [shapiroFilter_def, Matrix.isSymm_circulant_iff_forall_neg]; intro k
    dsimp only [shapiroKernel]
    simp only [neg_eq_zero, show (-k = (1 : Fin n)) ↔ k = -1 from neg_eq_iff_eq_neg,
      show (-k = (-1 : Fin n)) ↔ k = 1 by rw [neg_eq_iff_eq_neg, neg_neg]]; ring

/-- Three-point cyclic averaging stencil `(1 / 4) * (v_{j-1} + 2 v_j + v_{j+1})` of `S_n`. -/
theorem shapiroFilter_mulVec (n : ℕ) [NeZero n] (v : Fin n → ℝ) (j : Fin n) :
    (shapiroFilter n *ᵥ v) j = (1 / 4 : ℝ) * (v (j - 1) + 2 * v j + v (j + 1)) := by
  rw [Matrix.mulVec, dotProduct]
  have h1 : ∀ m : Fin n, (j = m + 1) ↔ (j - 1 = m) :=
    fun m ↦ ⟨fun h ↦ by rw [h, add_sub_cancel_right], fun h ↦ by rw [← h, sub_add_cancel]⟩
  have h2 : ∀ m : Fin n, (m = j + 1) ↔ (j + 1 = m) := fun _ ↦ eq_comm
  have hite : (∑ m : Fin n, shapiroFilter n j m * v m) = (1 / 4 : ℝ) *
      ((∑ m : Fin n, if j = m then 2 * v m else 0) +
        (∑ m : Fin n, if j - 1 = m then v m else 0) +
        (∑ m : Fin n, if j + 1 = m then v m else 0)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by
      simp only [shapiroFilter_apply, h1, h2]; split_ifs <;> ring
  rw [hite]; simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ring

private lemma cellHartleyVector_sub_add_one {n : ℕ} [NeZero n] (k j : Fin n) :
    cellHartleyVector n k (j - 1) =
        Real.cos ((2 * (j : ℝ) - 1) * (k : ℝ) * Real.pi / (n : ℝ)) +
          Real.sin ((2 * (j : ℝ) - 1) * (k : ℝ) * Real.pi / (n : ℝ)) ∧
      cellHartleyVector n k (j + 1) =
        Real.cos ((2 * (j : ℝ) + 3) * (k : ℝ) * Real.pi / (n : ℝ)) +
          Real.sin ((2 * (j : ℝ) + 3) * (k : ℝ) * Real.pi / (n : ℝ)) := by
  have hn : 0 < n := NeZero.pos n; have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [cellHartleyVector_apply]; rcases eq_or_ne n 1 with rfl | hn1
  · obtain rfl : k = 0 := Subsingleton.elim _ _; simp
  · have h1 : (1 : Fin n).1 = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    have hs : (((j - 1 : Fin n) : ℕ) : ℝ) = (j : ℝ) - 1 + if j.1 = 0 then (n : ℝ) else 0 := by
      by_cases hj : j.1 = 0
      · obtain rfl : j = 0 := Fin.ext hj
        simp only [↓reduceIte, Fin.val_zero, CharP.cast_eq_zero, zero_sub]
        rw [show ((-1 : Fin n) : ℕ) = n - 1 by rw [Fin.val_neg', h1, Nat.mod_eq_of_lt (by omega)],
          Nat.cast_sub hn, Nat.cast_one]; ring
      · simp only [hj, ↓reduceIte, add_zero]
        rw [show (j - 1 : Fin n).1 = j.1 - 1 by rw [Fin.val_sub, h1,
          show n - 1 + j.1 = j.1 - 1 + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)],
          Nat.cast_sub (Nat.pos_of_ne_zero hj), Nat.cast_one]
    have ha : (((j + 1 : Fin n) : ℕ) : ℝ) = (j : ℝ) + 1 - if j.1 + 1 = n then (n : ℝ) else 0 := by
      by_cases hj : j.1 + 1 = n
      · simp only [hj, ↓reduceIte]; rw [show (j + 1 : Fin n).1 = 0 by
          rw [Fin.val_add, h1, hj, Nat.mod_self], Nat.cast_zero]
        linarith [show (j : ℝ) + 1 = (n : ℝ) from by exact_mod_cast hj]
      · simp only [hj, ↓reduceIte, sub_zero]
        rw [Fin.val_add, h1, Nat.mod_eq_of_lt (by omega), Nat.cast_add, Nat.cast_one]
    refine ⟨?_, ?_⟩
    · rw [show (2 * (((j - 1 : Fin n) : ℕ) : ℝ) + 1) * (k : ℝ) * Real.pi / (n : ℝ) =
          (2 * (j : ℝ) - 1) * (k : ℝ) * Real.pi / (n : ℝ) + (if j.1 = 0 then k.1 else 0) *
            (2 * Real.pi) by rw [hs]; split_ifs <;> field_simp [hnR] <;> ring,
        Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
    · rw [← show (2 * (((j + 1 : Fin n) : ℕ) : ℝ) + 1) * (k : ℝ) * Real.pi / (n : ℝ) +
          (if j.1 + 1 = n then k.1 else 0) * (2 * Real.pi) =
          (2 * (j : ℝ) + 3) * (k : ℝ) * Real.pi / (n : ℝ) by
          rw [ha]; split_ifs <;> field_simp [hnR] <;> ring,
        Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]

/-- Appendix F: cell-centered Hartley vectors are eigenvectors of `shapiroFilter n` with
eigenvalues `cos^2(k π / n)`. -/
theorem shapiroFilter_mulVec_cellHartleyVector_general {n : ℕ} [NeZero n] (k : Fin n) :
    shapiroFilter n *ᵥ cellHartleyVector n k =
      (Real.cos ((k : ℝ) * Real.pi / (n : ℝ)) ^ 2) • cellHartleyVector n k := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  ext j; obtain ⟨hs, ha⟩ := cellHartleyVector_sub_add_one k j
  rw [shapiroFilter_mulVec, Pi.smul_apply, smul_eq_mul, hs, ha, cellHartleyVector_apply]
  set θ : ℝ := (2 * (j : ℝ) + 1) * (k : ℝ) * Real.pi / (n : ℝ)
  set α : ℝ := (k : ℝ) * Real.pi / (n : ℝ)
  rw [show (2 * (j : ℝ) - 1) * (k : ℝ) * Real.pi / (n : ℝ) = θ - 2 * α by
      simp only [θ, α]; field_simp [hnR]; ring,
    show (2 * (j : ℝ) + 3) * (k : ℝ) * Real.pi / (n : ℝ) = θ + 2 * α by
      simp only [θ, α]; field_simp [hnR]; ring,
    Real.cos_sub, Real.cos_add, Real.sin_sub, Real.sin_add, Real.cos_two_mul]; ring

/-- Matrix diagonalization `S_n H_n = H_n Diag(cos^2(k π / n))` for arbitrary `n`. -/
theorem shapiroFilter_mul_cellHartleyMatrix_general (n : ℕ) :
    shapiroFilter n * Matrix.cellHartleyMatrix n =
      Matrix.cellHartleyMatrix n *
        Matrix.diagonal (fun k : Fin n ↦ Real.cos ((k : ℝ) * Real.pi / (n : ℝ)) ^ 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext i; exact i.elim0
  · have : NeZero n := ⟨hn.ne'⟩
    ext j k; change (shapiroFilter n *ᵥ cellHartleyVector n k) j = _
    rw [shapiroFilter_mulVec_cellHartleyVector_general k, Pi.smul_apply, smul_eq_mul,
      Matrix.mul_diagonal, cellHartleyVector_def]; ring

theorem shapiroFilter_mulVec_cellHartleyVector {n₀ : ℕ} (hn₀ : 0 < n₀) (k : Fin (2 * n₀)) :
    shapiroFilter (2 * n₀) *ᵥ cellHartleyVector (2 * n₀) k =
      (hartleyDampingCoeff n₀ k.1 ^ 2) • cellHartleyVector (2 * n₀) k := by
  have : NeZero (2 * n₀) := ⟨by omega⟩
  simpa only [hartleyDampingCoeff_def, Nat.cast_mul, Nat.cast_ofNat] using
    shapiroFilter_mulVec_cellHartleyVector_general k

theorem shapiroFilter_mul_cellHartleyMatrix (n₀ : ℕ) :
    shapiroFilter (2 * n₀) * Matrix.cellHartleyMatrix (2 * n₀) =
      Matrix.cellHartleyMatrix (2 * n₀) *
        Matrix.diagonal (fun k : Fin (2 * n₀) ↦ hartleyDampingCoeff n₀ k.1 ^ 2) := by
  rcases Nat.eq_zero_or_pos n₀ with rfl | hn₀
  · ext i; exact i.elim0
  · ext j k; change (shapiroFilter (2 * n₀) *ᵥ cellHartleyVector (2 * n₀) k) j = _
    rw [shapiroFilter_mulVec_cellHartleyVector hn₀ k, Pi.smul_apply, smul_eq_mul,
      Matrix.mul_diagonal, cellHartleyVector_def]; ring

theorem transpose_cellHartleyMatrix_mul_shapiroFilter (n₀ : ℕ) :
    (Matrix.cellHartleyMatrix (2 * n₀))ᵀ * shapiroFilter (2 * n₀) =
      Matrix.diagonal (fun k : Fin (2 * n₀) ↦ hartleyDampingCoeff n₀ k.1 ^ 2) *
        (Matrix.cellHartleyMatrix (2 * n₀))ᵀ := by
  have h := congrArg Matrix.transpose (shapiroFilter_mul_cellHartleyMatrix n₀)
  simpa only [Matrix.transpose_mul, (isSymm_shapiroFilter (2 * n₀)).eq,
    Matrix.diagonal_transpose] using h

/-- Filtered 1D prolongation operator `P̄ = S₁ * P`. -/
noncomputable def filteredGridProlongation1D (n₀ : ℕ) : Matrix (Fin (2 * n₀)) (Fin n₀) ℝ :=
  shapiroFilter (2 * n₀) * gridProlongation1D n₀

theorem filteredGridProlongation1D_def (n₀ : ℕ) :
    filteredGridProlongation1D n₀ = shapiroFilter (2 * n₀) * gridProlongation1D n₀ := rfl

/-- Filtered 1D restriction operator `R̄ = R * S₁`. -/
noncomputable def filteredGridRestriction1D (n₀ : ℕ) : Matrix (Fin n₀) (Fin (2 * n₀)) ℝ :=
  gridRestriction1D n₀ * shapiroFilter (2 * n₀)

theorem filteredGridRestriction1D_def (n₀ : ℕ) :
    filteredGridRestriction1D n₀ = gridRestriction1D n₀ * shapiroFilter (2 * n₀) := rfl

theorem transpose_filteredGridProlongation1D (n₀ : ℕ) :
    (filteredGridProlongation1D n₀)ᵀ = filteredGridRestriction1D n₀ := by
  rw [filteredGridProlongation1D_def, Matrix.transpose_mul, transpose_gridProlongation1D,
    (isSymm_shapiroFilter (2 * n₀)).eq, filteredGridRestriction1D_def]

/-- Filtered 1D prolongation $\bar{\mathbf{P}} = \mathbf{S}_1 \mathbf{P}$ coincides with
periodic linear interpolation with weights $(\frac{1}{4}, \frac{3}{4})$ and
$(\frac{3}{4}, \frac{1}{4})$. -/
theorem filteredGridProlongation1D_mulVec_eq_linearInterp {n₀ : ℕ} [NeZero n₀]
    (x : Fin n₀ → ℝ) (j : Fin n₀) :
    (filteredGridProlongation1D n₀ *ᵥ x) ⟨2 * j.1, by omega⟩ =
        (1 / 4 : ℝ) * x (j - 1) + (3 / 4 : ℝ) * x j ∧
      (filteredGridProlongation1D n₀ *ᵥ x) ⟨2 * j.1 + 1, by omega⟩ =
        (3 / 4 : ℝ) * x j + (1 / 4 : ℝ) * x (j + 1) := by
  have hn₀ : 0 < n₀ := NeZero.pos n₀
  have : NeZero (2 * n₀) := ⟨by omega⟩
  let i₀ : Fin (2 * n₀) := ⟨2 * j.1, by omega⟩
  let i₁ : Fin (2 * n₀) := ⟨2 * j.1 + 1, by omega⟩
  have h1f : (1 : Fin (2 * n₀)).1 = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have hi₀_succ : ⟨(i₀ + 1).1 / 2, by have := (i₀ + 1).isLt; omega⟩ = j := by
    ext; change (i₀ + 1).1 / 2 = j.1
    rw [Fin.val_add, h1f, Nat.mod_eq_of_lt (by dsimp [i₀]; omega)]; dsimp [i₀]; omega
  have hi₁_pred : ⟨(i₁ - 1).1 / 2, by have := (i₁ - 1).isLt; omega⟩ = j := by
    ext; change (i₁ - 1).1 / 2 = j.1
    rw [Fin.val_sub, h1f, show 2 * n₀ - 1 + i₁.1 = 2 * j.1 + 2 * n₀ by dsimp [i₁]; omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
  have hi₀_pred : ⟨(i₀ - 1).1 / 2, by have := (i₀ - 1).isLt; omega⟩ = j - 1 := by
    ext; change (i₀ - 1).1 / 2 = (j - 1).1
    rcases eq_or_ne n₀ 1 with rfl | hn1
    · omega
    · have h1c : (1 : Fin n₀).1 = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
      by_cases hj : j.1 = 0
      · rw [Fin.val_sub, h1f, Fin.val_sub, h1c]
        have hL : (2 * n₀ - 1 + i₀.1) % (2 * n₀) = 2 * n₀ - 1 := by
          dsimp [i₀]; rw [hj, Nat.mul_zero, add_zero, Nat.mod_eq_of_lt (by omega)]
        have hR : (n₀ - 1 + j.1) % n₀ = n₀ - 1 := by
          rw [hj, add_zero, Nat.mod_eq_of_lt (by omega)]
        rw [hL, hR]; omega
      · rw [Fin.val_sub, h1f, Fin.val_sub, h1c]
        have hL : (2 * n₀ - 1 + i₀.1) % (2 * n₀) = 2 * j.1 - 1 := by
          rw [show 2 * n₀ - 1 + i₀.1 = 2 * j.1 - 1 + 2 * n₀ by dsimp [i₀]; omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hR : (n₀ - 1 + j.1) % n₀ = j.1 - 1 := by
          rw [show n₀ - 1 + j.1 = j.1 - 1 + n₀ by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        rw [hL, hR]; omega
  have hi₁_succ : ⟨(i₁ + 1).1 / 2, by have := (i₁ + 1).isLt; omega⟩ = j + 1 := by
    ext; change (i₁ + 1).1 / 2 = (j + 1).1
    rcases eq_or_ne n₀ 1 with rfl | hn1
    · omega
    · have h1c : (1 : Fin n₀).1 = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
      by_cases hj : j.1 + 1 = n₀
      · rw [Fin.val_add, h1f, Fin.val_add, h1c, show i₁.1 + 1 = 2 * n₀ by dsimp [i₁]; omega,
          Nat.mod_self, hj, Nat.mod_self]
      · rw [Fin.val_add, h1f, Fin.val_add, h1c,
          Nat.mod_eq_of_lt (by dsimp [i₁]; omega), Nat.mod_eq_of_lt (by omega)]
        dsimp [i₁]; omega
  refine ⟨?_, ?_⟩
  · change (filteredGridProlongation1D n₀ *ᵥ x) i₀ = _
    rw [filteredGridProlongation1D_def, ← Matrix.mulVec_mulVec, shapiroFilter_mulVec]
    simp only [gridProlongation1D_mulVec, hi₀_pred, show ⟨i₀.1 / 2, by omega⟩ = j from
      Fin.ext (by dsimp [i₀]; omega), hi₀_succ]; ring
  · change (filteredGridProlongation1D n₀ *ᵥ x) i₁ = _
    rw [filteredGridProlongation1D_def, ← Matrix.mulVec_mulVec, shapiroFilter_mulVec]
    simp only [gridProlongation1D_mulVec, hi₁_pred, show ⟨i₁.1 / 2, by omega⟩ = j from
      Fin.ext (by dsimp [i₁]; omega), hi₁_succ]; ring

theorem filteredProlong_mulVec_cellHartleyVector {n₀ : ℕ} (hn₀ : 0 < n₀) (k : Fin n₀) :
    filteredGridProlongation1D n₀ *ᵥ cellHartleyVector n₀ k =
      hartleyDampingCoeff n₀ k.1 ^ 3 • cellHartleyVector (2 * n₀) ⟨k.1, by omega⟩ -
        hartleyDampingCoeff n₀ (n₀ + k.1) ^ 3 •
          cellHartleyVector (2 * n₀) ⟨n₀ + k.1, by omega⟩ := by
  rw [filteredGridProlongation1D_def, ← Matrix.mulVec_mulVec,
    gridProlongation1D_mulVec_cellHartleyVector hn₀ k, Matrix.mulVec_sub, Matrix.mulVec_smul,
    Matrix.mulVec_smul, shapiroFilter_mulVec_cellHartleyVector hn₀,
    shapiroFilter_mulVec_cellHartleyVector hn₀, smul_smul, smul_smul]
  congr 1 <;> congr 1 <;> ring

theorem filteredRestrict_mulVec_cellHartleyVector_lower {n₀ : ℕ} (hn₀ : 0 < n₀) (k : Fin n₀) :
    filteredGridRestriction1D n₀ *ᵥ cellHartleyVector (2 * n₀) ⟨k.1, by omega⟩ =
      (2 * hartleyDampingCoeff n₀ k.1 ^ 3) • cellHartleyVector n₀ k := by
  rw [filteredGridRestriction1D_def, ← Matrix.mulVec_mulVec,
    shapiroFilter_mulVec_cellHartleyVector hn₀, Matrix.mulVec_smul,
    gridRestriction1D_mulVec_cellHartleyVector_lower hn₀ k, smul_smul]; congr 1; ring

theorem filteredRestrict_mulVec_cellHartleyVector_upper {n₀ : ℕ} (hn₀ : 0 < n₀) (k : Fin n₀) :
    filteredGridRestriction1D n₀ *ᵥ cellHartleyVector (2 * n₀) ⟨n₀ + k.1, by omega⟩ =
      (-2 * hartleyDampingCoeff n₀ (n₀ + k.1) ^ 3) • cellHartleyVector n₀ k := by
  rw [filteredGridRestriction1D_def, ← Matrix.mulVec_mulVec,
    shapiroFilter_mulVec_cellHartleyVector hn₀, Matrix.mulVec_smul,
    gridRestriction1D_mulVec_cellHartleyVector_upper hn₀ k, smul_smul]; congr 1; ring

/-- Filtered Hartley coupling matrix `C₃ = [Diag(c_k^3), Diag(-c_{n₀+k}^3)] ∈ ℝ^{n₀ × 2n₀}`. -/
noncomputable def hartleyFilteredBlockCoupling (n₀ : ℕ) : Matrix (Fin n₀) (Fin (2 * n₀)) ℝ :=
  rowDiagPair n₀ (fun k ↦ hartleyDampingCoeff n₀ k.1 ^ 3)
    (fun k ↦ -hartleyDampingCoeff n₀ (n₀ + k.1) ^ 3)

theorem hartleyFilteredBlockCoupling_def (n₀ : ℕ) :
    hartleyFilteredBlockCoupling n₀ = rowDiagPair n₀ (fun k ↦ hartleyDampingCoeff n₀ k.1 ^ 3)
      (fun k ↦ -hartleyDampingCoeff n₀ (n₀ + k.1) ^ 3) := rfl

private lemma hartleyBlockCoupling_mul_diagSq (n₀ : ℕ) :
    hartleyBlockCoupling n₀ *
        Matrix.diagonal (fun k : Fin (2 * n₀) ↦ hartleyDampingCoeff n₀ k.1 ^ 2) =
      hartleyFilteredBlockCoupling n₀ := by
  ext i j; rw [Matrix.mul_diagonal, hartleyBlockCoupling_def, hartleyFilteredBlockCoupling_def,
    rowDiagPair_apply, rowDiagPair_apply]
  split_ifs with h1 h2 <;> [rw [h1]; rw [h2]; simp] <;> ring

theorem filteredProlong_mul_cellHartleyMatrix (n₀ : ℕ) :
    filteredGridProlongation1D n₀ * Matrix.cellHartleyMatrix n₀ =
      Matrix.cellHartleyMatrix (2 * n₀) * (hartleyFilteredBlockCoupling n₀)ᵀ := by
  rw [filteredGridProlongation1D_def, Matrix.mul_assoc, prolong_mul_cellHartleyMatrix,
    ← Matrix.mul_assoc, shapiroFilter_mul_cellHartleyMatrix, Matrix.mul_assoc,
    ← Matrix.diagonal_transpose, ← Matrix.transpose_mul, hartleyBlockCoupling_mul_diagSq]

/-- Filtered prolongation does not preserve `uniformGramMatrix` for any `n₀ ≥ 2`. -/
theorem filteredGridProlongation1D_not_gram_preserving {n₀ : ℕ} (hn₀ : 2 ≤ n₀) :
    (filteredGridProlongation1D n₀)ᵀ * uniformGramMatrix (2 * n₀) *
        filteredGridProlongation1D n₀ ≠ uniformGramMatrix n₀ := by
  have : NeZero n₀ := ⟨by omega⟩
  have : NeZero (2 * n₀) := ⟨by omega⟩
  intro hgram
  have hdiag :
      (Matrix.cellHartleyMatrix n₀)ᵀ * ((filteredGridProlongation1D n₀)ᵀ *
          uniformGramMatrix (2 * n₀) * filteredGridProlongation1D n₀) *
        Matrix.cellHartleyMatrix n₀ = (1 : Matrix (Fin n₀) (Fin n₀) ℝ) := by
    rw [hgram, cellHartleyMatrix_transpose_mul_uniformGramMatrix_mul]
  have hspec :
      (Matrix.cellHartleyMatrix n₀)ᵀ * ((filteredGridProlongation1D n₀)ᵀ *
          uniformGramMatrix (2 * n₀) * filteredGridProlongation1D n₀) *
        Matrix.cellHartleyMatrix n₀ =
      Matrix.diagonal (fun k : Fin n₀ ↦
        hartleyDampingCoeff n₀ k.1 ^ 6 + hartleyDampingCoeff n₀ (n₀ + k.1) ^ 6) := by
    calc _ = (filteredGridProlongation1D n₀ * Matrix.cellHartleyMatrix n₀)ᵀ *
              uniformGramMatrix (2 * n₀) *
              (filteredGridProlongation1D n₀ * Matrix.cellHartleyMatrix n₀) := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = hartleyFilteredBlockCoupling n₀ *
            ((Matrix.cellHartleyMatrix (2 * n₀))ᵀ * uniformGramMatrix (2 * n₀) *
              Matrix.cellHartleyMatrix (2 * n₀)) * (hartleyFilteredBlockCoupling n₀)ᵀ := by
            rw [filteredProlong_mul_cellHartleyMatrix, Matrix.transpose_mul,
              Matrix.transpose_transpose]
            simp only [Matrix.mul_assoc]
      _ = hartleyFilteredBlockCoupling n₀ * (1 : Matrix (Fin (2 * n₀)) (Fin (2 * n₀)) ℝ) *
            (hartleyFilteredBlockCoupling n₀)ᵀ := by
            rw [cellHartleyMatrix_transpose_mul_uniformGramMatrix_mul]
      _ = _ := by
            rw [hartleyFilteredBlockCoupling_def, ← Matrix.diagonal_one,
              rowDiagPair_mul_diagonal_mul_transpose]
            congr 1; ext k; simp only [mul_one, neg_sq]; ring
  have h1 := congrFun (congrFun (hspec.symm.trans hdiag) ⟨1, by omega⟩) ⟨1, by omega⟩
  simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq] at h1
  set a : ℝ := hartleyDampingCoeff n₀ 1 ^ 2
  set b : ℝ := hartleyDampingCoeff n₀ (n₀ + 1) ^ 2
  have hn₀R : (0 : ℝ) < (n₀ : ℝ) := by exact_mod_cast (by omega : 0 < n₀)
  have hn2 : (2 : ℝ) ≤ (n₀ : ℝ) := by exact_mod_cast hn₀
  have hθ0 : 0 < Real.pi / (2 * (n₀ : ℝ)) := div_pos Real.pi_pos (by positivity)
  have hθpi2 : Real.pi / (2 * (n₀ : ℝ)) < Real.pi / 2 :=
    div_lt_div_of_pos_left Real.pi_pos (by positivity) (by linarith)
  have hc_pos : 0 < Real.cos (Real.pi / (2 * (n₀ : ℝ))) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, hθpi2⟩
  have hs_pos : 0 < Real.sin (Real.pi / (2 * (n₀ : ℝ))) :=
    Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have ha_pos : 0 < a := sq_pos_of_pos (by simpa [hartleyDampingCoeff_def] using hc_pos)
  have hb_pos : 0 < b := sq_pos_of_ne_zero (by
    rw [hartleyDampingCoeff_add_self (by omega), Nat.cast_one, one_mul]
    exact neg_ne_zero.mpr hs_pos.ne')
  have hab : a + b = 1 := hartleyDampingCoeff_sq_add_add_sq (by omega) 1
  have hcube : a ^ 3 + b ^ 3 < 1 := by
    have hmul : 0 < 3 * (a * b) * (a + b) := by positivity
    linarith [show (a + b) ^ 3 = a ^ 3 + b ^ 3 + 3 * (a * b) * (a + b) by ring,
      show (a + b) ^ 3 = 1 by rw [hab, one_pow]]
  linarith [show a ^ 3 + b ^ 3 = hartleyDampingCoeff n₀ 1 ^ 6 +
    hartleyDampingCoeff n₀ (n₀ + 1) ^ 6 by ring]

theorem filteredRestrict_mul_cellHartleyMatrix (n₀ : ℕ) :
    filteredGridRestriction1D n₀ * Matrix.cellHartleyMatrix (2 * n₀) =
      (2 : ℝ) • (Matrix.cellHartleyMatrix n₀ * hartleyFilteredBlockCoupling n₀) := by
  rw [filteredGridRestriction1D_def, Matrix.mul_assoc, shapiroFilter_mul_cellHartleyMatrix,
    ← Matrix.mul_assoc, restrict_mul_cellHartleyMatrix, Matrix.smul_mul, Matrix.mul_assoc,
    hartleyBlockCoupling_mul_diagSq]

theorem transpose_cellHartleyMatrix_mul_filteredProlong (n₀ : ℕ) :
    (Matrix.cellHartleyMatrix (2 * n₀))ᵀ * filteredGridProlongation1D n₀ =
      (2 : ℝ) • ((hartleyFilteredBlockCoupling n₀)ᵀ * (Matrix.cellHartleyMatrix n₀)ᵀ) := by
  have h := congrArg Matrix.transpose (filteredRestrict_mul_cellHartleyMatrix n₀)
  simpa only [Matrix.transpose_mul, Matrix.transpose_smul, ← transpose_filteredGridProlongation1D,
    Matrix.transpose_transpose] using h

theorem transpose_cellHartleyMatrix_mul_filteredRestrict (n₀ : ℕ) :
    (Matrix.cellHartleyMatrix n₀)ᵀ * filteredGridRestriction1D n₀ =
      hartleyFilteredBlockCoupling n₀ * (Matrix.cellHartleyMatrix (2 * n₀))ᵀ := by
  have h := congrArg Matrix.transpose (filteredProlong_mul_cellHartleyMatrix n₀)
  simpa only [Matrix.transpose_mul, transpose_filteredGridProlongation1D,
    Matrix.transpose_transpose] using h

/-- Two-level filtered spectral block matrix `M̄ = C₃ᵀ * Λ₀ * C₃`. -/
noncomputable def twoLevelFilteredBlockMatrix (n₀ : ℕ) (lam₀ : Fin n₀ → ℝ) :
    Matrix (Fin (2 * n₀)) (Fin (2 * n₀)) ℝ :=
  (hartleyFilteredBlockCoupling n₀)ᵀ * Matrix.diagonal lam₀ * hartleyFilteredBlockCoupling n₀

theorem twoLevelFilteredBlockMatrix_def (n₀ : ℕ) (lam₀ : Fin n₀ → ℝ) :
    twoLevelFilteredBlockMatrix n₀ lam₀ = (hartleyFilteredBlockCoupling n₀)ᵀ *
      Matrix.diagonal lam₀ * hartleyFilteredBlockCoupling n₀ := rfl

theorem filteredProlong_mul_hartley_diag_mul_filteredRestrict (n₀ : ℕ) (lam₀ : Fin n₀ → ℝ) :
    filteredGridProlongation1D n₀ * (Matrix.cellHartleyMatrix n₀ * Matrix.diagonal lam₀ *
        (Matrix.cellHartleyMatrix n₀)ᵀ) * filteredGridRestriction1D n₀ =
      Matrix.cellHartleyMatrix (2 * n₀) * twoLevelFilteredBlockMatrix n₀ lam₀ *
        (Matrix.cellHartleyMatrix (2 * n₀))ᵀ := by
  calc filteredGridProlongation1D n₀ * (Matrix.cellHartleyMatrix n₀ * Matrix.diagonal lam₀ *
          (Matrix.cellHartleyMatrix n₀)ᵀ) * filteredGridRestriction1D n₀
      = (filteredGridProlongation1D n₀ * Matrix.cellHartleyMatrix n₀) * Matrix.diagonal lam₀ *
          ((Matrix.cellHartleyMatrix n₀)ᵀ * filteredGridRestriction1D n₀) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [filteredProlong_mul_cellHartleyMatrix, transpose_cellHartleyMatrix_mul_filteredRestrict,
          twoLevelFilteredBlockMatrix_def]; simp only [Matrix.mul_assoc]

theorem twoLevelFilteredBlockMatrix_eq_fromBlocks (n₀ : ℕ) (lam₀ : Fin n₀ → ℝ) :
    Matrix.reindex (finTwoMulEquivSum n₀) (finTwoMulEquivSum n₀)
        (twoLevelFilteredBlockMatrix n₀ lam₀) =
      Matrix.fromBlocks (Matrix.diagonal fun k ↦ hartleyDampingCoeff n₀ k.1 ^ 6 * lam₀ k)
        (Matrix.diagonal fun k ↦
          -hartleyDampingCoeff n₀ k.1 ^ 3 * hartleyDampingCoeff n₀ (n₀ + k.1) ^ 3 * lam₀ k)
        (Matrix.diagonal fun k ↦
          -hartleyDampingCoeff n₀ k.1 ^ 3 * hartleyDampingCoeff n₀ (n₀ + k.1) ^ 3 * lam₀ k)
        (Matrix.diagonal fun k ↦ hartleyDampingCoeff n₀ (n₀ + k.1) ^ 6 * lam₀ k) := by
  rw [twoLevelFilteredBlockMatrix_def, hartleyFilteredBlockCoupling_def,
    rowDiagPair_transpose_mul_diagonal_mul_eq_fromBlocks]
  congr 1 <;> congr 1 <;> ext k <;> ring

/-- Two-level weighted-Frobenius variance reduction for F-MLMC with symmetric circulant models. -/
theorem twoLevel_filtered_variance_circulant_frob {n₀ k : ℕ} (hn₀ : 0 < n₀)
    {a₀ : Fin n₀ → ℝ} (ha₀ : (Matrix.circulant a₀).IsSymm)
    {a₁ : Fin (2 * n₀) → ℝ} (ha₁ : (Matrix.circulant a₁).IsSymm)
    (G_half : Matrix (Fin (2 * n₀)) (Fin k) ℝ) (c₀ c₁ : ℝ) :
    let F₀ := filteredGridProlongation1D n₀ * Matrix.circulant a₀ * filteredGridRestriction1D n₀
    let F₁ := Matrix.circulant a₁; let H₁ := Matrix.cellHartleyMatrix (2 * n₀)
    let Mbar := twoLevelFilteredBlockMatrix n₀ (symmCirculantHartleyEig a₀)
    let Λ₁ := Matrix.diagonal (symmCirculantHartleyEig a₁)
    c₀ * weightedFrobeniusNormSq (uniformGramMatrix (2 * n₀)) (F₀ * G_half) +
        c₁ * weightedFrobeniusNormSq (uniformGramMatrix (2 * n₀)) ((F₁ - F₀) * G_half) =
      c₀ * weightedFrobeniusNormSq 1 (Mbar * H₁ᵀ * G_half) +
        c₁ * weightedFrobeniusNormSq 1 ((Λ₁ - Mbar) * H₁ᵀ * G_half) :=
  twoLevel_circulant_frob hn₀ ha₀ ha₁ (filteredGridProlongation1D n₀)
    (filteredGridRestriction1D n₀) (twoLevelFilteredBlockMatrix n₀ (symmCirculantHartleyEig a₀))
    (filteredProlong_mul_hartley_diag_mul_filteredRestrict n₀ (symmCirculantHartleyEig a₀))
    G_half c₀ c₁

/-- Filtered Galerkin coarse-grid eigenvalues `λ⁰_k = c_k^6 λ¹_k + c_{n₀+k}^6 λ¹_{n₀+k}`. -/
noncomputable def filteredGalerkinEigenvalues (n₀ : ℕ) (lam₁ : Fin (2 * n₀) → ℝ) : Fin n₀ → ℝ :=
  fun k ↦ hartleyDampingCoeff n₀ k.1 ^ 6 * lam₁ (lowerHalfIdx n₀ k) +
    hartleyDampingCoeff n₀ (n₀ + k.1) ^ 6 * lam₁ (upperHalfIdx n₀ k)

theorem filteredGalerkinEigenvalues_def (n₀ : ℕ) (lam₁ : Fin (2 * n₀) → ℝ) (k : Fin n₀) :
    filteredGalerkinEigenvalues n₀ lam₁ k =
      hartleyDampingCoeff n₀ k.1 ^ 6 * lam₁ ⟨k.1, by omega⟩ +
        hartleyDampingCoeff n₀ (n₀ + k.1) ^ 6 * lam₁ ⟨n₀ + k.1, by omega⟩ := rfl

theorem filteredGalerkinCoarseOp_diag_hartley (n₀ : ℕ) (lam₁ : Fin (2 * n₀) → ℝ) :
    galerkinCoarseOp (Matrix.cellHartleyMatrix (2 * n₀) * Matrix.diagonal lam₁ *
        (Matrix.cellHartleyMatrix (2 * n₀))ᵀ)
        (filteredGridProlongation1D n₀) (filteredGridRestriction1D n₀) =
      Matrix.cellHartleyMatrix n₀ * Matrix.diagonal (filteredGalerkinEigenvalues n₀ lam₁) *
        (Matrix.cellHartleyMatrix n₀)ᵀ := by
  rw [galerkin_diag_hartley_step n₀ (filteredGridProlongation1D n₀) (filteredGridRestriction1D n₀)
    (fun k ↦ hartleyDampingCoeff n₀ k.1 ^ 3) (fun k ↦ -hartleyDampingCoeff n₀ (n₀ + k.1) ^ 3)
    lam₁ (filteredRestrict_mul_cellHartleyMatrix n₀)
    (transpose_cellHartleyMatrix_mul_filteredProlong n₀)]
  congr 3; ext k; rw [filteredGalerkinEigenvalues_def, lowerHalfIdx_apply, upperHalfIdx_apply]; ring

/-- Filtered Galerkin blocks of `M̄` expressed in terms of fine eigenvalues `lam₁`. -/
theorem twoLevelFilteredBlockMatrix_galerkin_blocks (n₀ : ℕ) (lam₁ : Fin (2 * n₀) → ℝ) :
    let lam₀ := filteredGalerkinEigenvalues n₀ lam₁
    let Mbar := twoLevelFilteredBlockMatrix n₀ lam₀
    Mbar.submatrix (lowerHalfIdx n₀) (lowerHalfIdx n₀) = Matrix.diagonal (fun k ↦
        hartleyDampingCoeff n₀ k.1 ^ 12 * lam₁ ⟨k.1, by omega⟩ +
          hartleyDampingCoeff n₀ k.1 ^ 6 * hartleyDampingCoeff n₀ (n₀ + k.1) ^ 6 *
            lam₁ ⟨n₀ + k.1, by omega⟩) ∧
      Mbar.submatrix (upperHalfIdx n₀) (upperHalfIdx n₀) = Matrix.diagonal (fun k ↦
        hartleyDampingCoeff n₀ (n₀ + k.1) ^ 12 * lam₁ ⟨n₀ + k.1, by omega⟩ +
          hartleyDampingCoeff n₀ k.1 ^ 6 * hartleyDampingCoeff n₀ (n₀ + k.1) ^ 6 *
            lam₁ ⟨k.1, by omega⟩) ∧
      Mbar.submatrix (lowerHalfIdx n₀) (upperHalfIdx n₀) = Matrix.diagonal (fun k ↦
        -(hartleyDampingCoeff n₀ k.1 ^ 9 * hartleyDampingCoeff n₀ (n₀ + k.1) ^ 3) *
            lam₁ ⟨k.1, by omega⟩ -
          hartleyDampingCoeff n₀ k.1 ^ 3 * hartleyDampingCoeff n₀ (n₀ + k.1) ^ 9 *
            lam₁ ⟨n₀ + k.1, by omega⟩) := by
  have h := rowDiagPair_galerkin_blocks n₀ (fun k ↦ hartleyDampingCoeff n₀ k.1 ^ 3)
    (fun k ↦ -hartleyDampingCoeff n₀ (n₀ + k.1) ^ 3) lam₁
  dsimp only at h ⊢; rw [twoLevelFilteredBlockMatrix_def, hartleyFilteredBlockCoupling_def]
  have hlam : filteredGalerkinEigenvalues n₀ lam₁ = fun k ↦
      (hartleyDampingCoeff n₀ k.1 ^ 3) ^ 2 * lam₁ ⟨k.1, by omega⟩ +
        (-hartleyDampingCoeff n₀ (n₀ + k.1) ^ 3) ^ 2 * lam₁ ⟨n₀ + k.1, by omega⟩ := by
    ext k; rw [filteredGalerkinEigenvalues_def]; ring
  rw [hlam]; refine ⟨?_, ?_, ?_⟩
  · rw [h.1]; congr 1; ext k; ring
  · rw [h.2.1]; congr 1; ext k; ring
  · rw [h.2.2]; congr 1; ext k; ring

theorem abs_hartleyDampingCoeff_cube_mul_le (n₀ k : ℕ) :
    |hartleyDampingCoeff n₀ k ^ 3 * hartleyDampingCoeff n₀ (n₀ + k) ^ 3| ≤
      |hartleyDampingCoeff n₀ k * hartleyDampingCoeff n₀ (n₀ + k)| := by
  set a := |hartleyDampingCoeff n₀ k|; set b := |hartleyDampingCoeff n₀ (n₀ + k)|
  have ha := abs_nonneg (hartleyDampingCoeff n₀ k)
  have hb := abs_nonneg (hartleyDampingCoeff n₀ (n₀ + k))
  have ha1 := abs_hartleyDampingCoeff_le_one n₀ k
  have hb1 := abs_hartleyDampingCoeff_le_one n₀ (n₀ + k)
  have hprod : (a * b) ^ 2 ≤ 1 := by
    have : a * b ≤ 1 := by nlinarith
    nlinarith [mul_nonneg ha hb]
  rw [abs_mul, abs_pow, abs_pow, abs_mul, show a ^ 3 * b ^ 3 = (a * b) * (a * b) ^ 2 by ring]
  exact mul_le_of_le_one_right (mul_nonneg ha hb) hprod

theorem hartleyDampingCoeff_pow_six_mul_le_sq (n₀ k : ℕ) :
    hartleyDampingCoeff n₀ k ^ 6 * hartleyDampingCoeff n₀ (n₀ + k) ^ 6 ≤
      hartleyDampingCoeff n₀ k ^ 2 * hartleyDampingCoeff n₀ (n₀ + k) ^ 2 := by
  have hsq := sq_le_sq.mpr (by simpa only [abs_abs] using abs_hartleyDampingCoeff_cube_mul_le n₀ k)
  linarith [show (hartleyDampingCoeff n₀ k ^ 3 * hartleyDampingCoeff n₀ (n₀ + k) ^ 3) ^ 2 =
      hartleyDampingCoeff n₀ k ^ 6 * hartleyDampingCoeff n₀ (n₀ + k) ^ 6 by ring,
    show (hartleyDampingCoeff n₀ k * hartleyDampingCoeff n₀ (n₀ + k)) ^ 2 =
      hartleyDampingCoeff n₀ k ^ 2 * hartleyDampingCoeff n₀ (n₀ + k) ^ 2 by ring]

theorem hartleyDampingCoeff_pow_twelve_le_four (n₀ k : ℕ) :
    hartleyDampingCoeff n₀ k ^ 12 ≤ hartleyDampingCoeff n₀ k ^ 4 := by
  have hsq : hartleyDampingCoeff n₀ k ^ 2 ≤ 1 := by
    have := abs_hartleyDampingCoeff_le_one n₀ k
    nlinarith [abs_nonneg (hartleyDampingCoeff n₀ k), sq_abs (hartleyDampingCoeff n₀ k)]
  have h4 : 0 ≤ hartleyDampingCoeff n₀ k ^ 4 := by positivity
  have h4_1 : hartleyDampingCoeff n₀ k ^ 4 ≤ 1 := by
    nlinarith [sq_nonneg (hartleyDampingCoeff n₀ k)]
  have h8 : hartleyDampingCoeff n₀ k ^ 8 ≤ 1 := by nlinarith
  nlinarith

end ShapiroFilterAndFMLMC

/-! ### Concrete Non-Vacuity Witnesses (`n₀ = 4, n₁ = 8` and `Fin 4`) -/

section Witnesses

private lemma fin4_galerkin_circulant_witness :
    galerkinCoarseOp (Matrix.circulant (![3, -1, 0, 0, 0, 0, 0, -1] : Fin 8 → ℝ))
      (gridProlongation1D 4) (gridRestriction1D 4) =
      Matrix.circulant (![1, -1 / 4, 0, -1 / 4] : Fin 4 → ℝ) := by
  ext i j; rw [galerkinCoarseOp_def, Matrix.smul_apply, smul_eq_mul, Matrix.mul_assoc,
    Matrix.mul_apply]
  change (1 / 4 : ℝ) * (gridRestriction1D 4 *ᵥ fun r ↦ ∑ c : Fin (2 * 4),
    Matrix.circulant (![3, -1, 0, 0, 0, 0, 0, -1] : Fin 8 → ℝ) r c *
      gridProlongation1D 4 c j) i = _
  rw [gridRestriction1D_mulVec, sum_fin_two_mul_eq, sum_fin_two_mul_eq]
  simp only [gridProlongation1D_apply_even, gridProlongation1D_apply_odd, mul_ite, mul_one,
    mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Matrix.circulant_apply]
  fin_cases i <;> fin_cases j <;> simp only [Fin.sub_def] <;> norm_num

private lemma fin4_eig_witness :
    symmCirculantHartleyEig ![1, -1 / 4, 0, -1 / 4] = ![1 / 8, 1 / 4, 3 / 8, 1 / 4] := by
  have hsqrt4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  ext k; rw [symmCirculantHartleyEig_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  simp only [Matrix.nodeCosMatrix_apply, Nat.cast_ofNat, Fin.isValue, Fin.val_zero, Fin.val_one,
    Fin.val_two, show ((3 : Fin 4) : ℝ) = 3 by norm_num]
  fin_cases k
  · norm_num [hsqrt4]
  · norm_num [hsqrt4]; rw [show 2 * Real.pi / 4 = Real.pi / 2 by ring,
      show 6 * Real.pi / 4 = 2 * Real.pi - Real.pi / 2 by ring, Real.cos_two_pi_sub,
      Real.cos_pi_div_two]; norm_num
  · norm_num [hsqrt4]; rw [show 12 * Real.pi / 4 = Real.pi + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.cos_pi]; norm_num
  · norm_num [hsqrt4]; rw [show 6 * Real.pi / 4 = 2 * Real.pi - Real.pi / 2 by ring,
      show 18 * Real.pi / 4 = Real.pi / 2 + 2 * Real.pi + 2 * Real.pi by ring, Real.cos_two_pi_sub,
      Real.cos_pi_div_two, Real.cos_add_two_pi, Real.cos_add_two_pi, Real.cos_pi_div_two]; norm_num

/-- Active instantiation on `n₀ = 4, n₁ = 8` for `F₁ = Circ(![3, -1, 0, 0, 0, 0, 0, -1])`. -/
theorem spectral_analysis_fin_four_eight_witness :
    let a₁ : Fin 8 → ℝ := ![3, -1, 0, 0, 0, 0, 0, -1]
    let a₀ : Fin 4 → ℝ := ![1, -1 / 4, 0, -1 / 4]
    let F₁ := Matrix.circulant a₁; let P := gridProlongation1D 4
    let R := gridRestriction1D 4; let F₀ := galerkinCoarseOp F₁ P R
    F₁ ≠ 0 ∧ F₁.IsSymm ∧ F₀ = Matrix.circulant a₀ ∧
      F₁ = Matrix.cellHartleyMatrix 8 * Matrix.diagonal (symmCirculantHartleyEig a₁) *
        (Matrix.cellHartleyMatrix 8)ᵀ ∧
      symmCirculantHartleyEig a₀ = ![1 / 8, 1 / 4, 3 / 8, 1 / 4] ∧
      F₀ = Matrix.cellHartleyMatrix 4 * Matrix.diagonal (symmCirculantHartleyEig a₀) *
        (Matrix.cellHartleyMatrix 4)ᵀ ∧
      (∀ A₀ : Matrix (Fin 4) (Fin 4) ℝ,
        weightedFrobeniusNormSq (uniformGramMatrix 8) (F₁ - P * F₀ * R) ≤
          weightedFrobeniusNormSq (uniformGramMatrix 8) (F₁ - P * A₀ * R)) ∧
      weightedFrobeniusNormSq (uniformGramMatrix 8) (F₁ - P * F₀ * R) <
        weightedFrobeniusNormSq (uniformGramMatrix 8)
          (F₁ - P * (1 : Matrix (Fin 4) (Fin 4) ℝ) * R) ∧
      (P * F₀ * R = Matrix.cellHartleyMatrix 8 *
        twoLevelBlockMatrix 4 (symmCirculantHartleyEig a₀) * (Matrix.cellHartleyMatrix 8)ᵀ) ∧
      (twoLevelBlockMatrix 4 (symmCirculantHartleyEig a₀)).submatrix
        (lowerHalfIdx 4) (upperHalfIdx 4) 2 2 = (3 / 16 : ℝ) ∧
      shapiroFilter 8 *ᵥ cellHartleyVector 8 2 = (1 / 2 : ℝ) • cellHartleyVector 8 2 ∧
      (twoLevelFilteredBlockMatrix 4 (symmCirculantHartleyEig a₀)).submatrix
        (lowerHalfIdx 4) (upperHalfIdx 4) 2 2 = (3 / 64 : ℝ) ∧
      |hartleyDampingCoeff 4 2 ^ 3 * hartleyDampingCoeff 4 6 ^ 3| <
        |hartleyDampingCoeff 4 2 * hartleyDampingCoeff 4 6| ∧
      hartleyDampingCoeff 4 2 ^ 12 < hartleyDampingCoeff 4 2 ^ 4 := by
  dsimp only; set a₁ : Fin 8 → ℝ := ![3, -1, 0, 0, 0, 0, 0, -1]
  set a₀ : Fin 4 → ℝ := ![1, -1 / 4, 0, -1 / 4]; set F₁ := Matrix.circulant a₁
  set P := gridProlongation1D 4; set R := gridRestriction1D 4; set F₀ := galerkinCoarseOp F₁ P R
  have hF₁_symm : F₁.IsSymm := (Matrix.isSymm_circulant_iff_forall_neg a₁).mpr fun i ↦ by
    fin_cases i <;> rfl
  have ha₀_symm : (Matrix.circulant a₀).IsSymm :=
    (Matrix.isSymm_circulant_iff_forall_neg a₀).mpr fun i ↦ by fin_cases i <;> rfl
  have hF₀_eq : F₀ = Matrix.circulant a₀ := fin4_galerkin_circulant_witness
  have hlam₀ := fin4_eig_witness
  have hdiag₀ := circulant_eq_cellHartleyMatrix_mul_diagonal_eig ha₀_symm
  have hmin_all : ∀ A₀, weightedFrobeniusNormSq (uniformGramMatrix 8) (F₁ - P * F₀ * R) ≤
      weightedFrobeniusNormSq (uniformGramMatrix 8) (F₁ - P * A₀ * R) := fun A₀ ↦ by
    simpa only [show (2 * 4 : ℕ) = 8 by decide] using
      (galerkinCoarseOp_isMin_and_unique (by decide : 0 < 4) F₁ A₀).1
  have hc42 : hartleyDampingCoeff 4 2 = Real.sqrt 2 / 2 := by
    rw [hartleyDampingCoeff_def, show ((2 : ℕ) : ℝ) * Real.pi / (2 * ((4 : ℕ) : ℝ)) = Real.pi / 4
      by norm_num; ring, Real.cos_pi_div_four]
  have hc46 : hartleyDampingCoeff 4 6 = -(Real.sqrt 2 / 2) := by
    rw [hartleyDampingCoeff_def, show ((6 : ℕ) : ℝ) * Real.pi / (2 * ((4 : ℕ) : ℝ)) =
      Real.pi - Real.pi / 4 by norm_num; ring, Real.cos_pi_sub, Real.cos_pi_div_four]
  have hc2sq : hartleyDampingCoeff 4 2 ^ 2 = (1 / 2 : ℝ) := by
    rw [hc42, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hc26 : hartleyDampingCoeff 4 2 * hartleyDampingCoeff 4 6 = -(1 / 2 : ℝ) := by
    rw [hc42, hc46]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hsub22 : ∀ d₁ d₂ : Fin 4 → ℝ,
      ((rowDiagPair 4 d₁ d₂)ᵀ * Matrix.diagonal (symmCirculantHartleyEig a₀) *
          rowDiagPair 4 d₁ d₂).submatrix (lowerHalfIdx 4) (upperHalfIdx 4) 2 2 =
        d₁ 2 * d₂ 2 * (3 / 8 : ℝ) := by
    intro d₁ d₂
    have hl : ∀ i j, rowDiagPair 4 d₁ d₂ j (lowerHalfIdx 4 i) = if i = j then d₁ j else 0 :=
      fun i j ↦ by simp only [lowerHalfIdx_apply, rowDiagPair_apply_lower]
    have hu : ∀ i j, rowDiagPair 4 d₁ d₂ j (upperHalfIdx 4 i) = if i = j then d₂ j else 0 :=
      fun i j ↦ by simp only [upperHalfIdx_apply, rowDiagPair_apply_upper]
    rw [rowDiagPair_submatrix_diagonal 4 d₁ d₂ (symmCirculantHartleyEig a₀)
      (lowerHalfIdx 4) (upperHalfIdx 4) d₁ d₂ hl hu, Matrix.diagonal_apply_eq,
      show symmCirculantHartleyEig a₀ 2 = (3 / 8 : ℝ) by rw [hlam₀]; rfl]
  refine ⟨fun h ↦ by have := congrFun (congrFun h 0) 0; simp [F₁, a₁] at this, hF₁_symm, hF₀_eq,
    circulant_eq_cellHartleyMatrix_mul_diagonal_eig hF₁_symm, hlam₀, hF₀_eq.trans hdiag₀, hmin_all,
    ?_, by rw [hF₀_eq, hdiag₀]; exact prolong_mul_hartley_diag_mul_restrict 4 _, ?_, ?_, ?_, ?_, ?_⟩
  · refine lt_of_le_of_ne (hmin_all 1) fun heq ↦ ?_
    have h01 := congrFun (congrFun ((galerkinCoarseOp_isMin_and_unique (by decide : 0 < 4) F₁
      (1 : Matrix (Fin 4) (Fin 4) ℝ)).2.mp (by
        simpa only [show (2 * 4 : ℕ) = 8 by decide] using heq.symm)) 0) 1
    change (1 : Matrix (Fin 4) (Fin 4) ℝ) 0 1 = F₀ 0 1 at h01
    rw [hF₀_eq, Matrix.one_apply_ne (by decide : (0 : Fin 4) ≠ 1), Matrix.circulant_apply] at h01
    simp only [show (0 - 1 : Fin 4) = 3 by decide, a₀] at h01; norm_num at h01
  · rw [twoLevelBlockMatrix_def, hartleyBlockCoupling_def, hsub22]
    simp only [Fin.val_two, show (4 + 2 : ℕ) = 6 by decide]
    rw [show hartleyDampingCoeff 4 2 * -hartleyDampingCoeff 4 6 * (3 / 8 : ℝ) =
      -(hartleyDampingCoeff 4 2 * hartleyDampingCoeff 4 6) * (3 / 8 : ℝ) by ring, hc26]; norm_num
  · simpa only [Fin.val_two, hc2sq] using
      shapiroFilter_mulVec_cellHartleyVector (by decide : 0 < 4) 2
  · rw [twoLevelFilteredBlockMatrix_def, hartleyFilteredBlockCoupling_def, hsub22]
    simp only [Fin.val_two, show (4 + 2 : ℕ) = 6 by decide]
    rw [show hartleyDampingCoeff 4 2 ^ 3 * -hartleyDampingCoeff 4 6 ^ 3 * (3 / 8 : ℝ) =
        -(hartleyDampingCoeff 4 2 * hartleyDampingCoeff 4 6) ^ 3 * (3 / 8 : ℝ) by ring, hc26]
    norm_num
  · rw [show hartleyDampingCoeff 4 2 ^ 3 * hartleyDampingCoeff 4 6 ^ 3 =
      (hartleyDampingCoeff 4 2 * hartleyDampingCoeff 4 6) ^ 3 by ring, hc26]; norm_num
  · rw [show hartleyDampingCoeff 4 2 ^ 12 = (hartleyDampingCoeff 4 2 ^ 2) ^ 6 by ring,
      show hartleyDampingCoeff 4 2 ^ 4 = (hartleyDampingCoeff 4 2 ^ 2) ^ 2 by ring, hc2sq]; norm_num

/-- Concrete Section 3.1 random-vector covariance-trace witness on `Fin 4`. -/
theorem weightedVecVariance_trace_fin_four_witness :
    let μ : MeasureTheory.Measure Bool :=
      (1 / 2 : ENNReal) • (MeasureTheory.Measure.dirac true + MeasureTheory.Measure.dirac false)
    let v : Fin 4 → ℝ := ![1, 2, 0, -1]
    let X : Bool → Fin 4 → ℝ := fun b ↦ (if b then (1 : ℝ) else -1) • v
    let F : Matrix (Fin 4) (Fin 4) ℝ := Matrix.circulant ![1, 0, 1 / 2, 0]
    let W := uniformGramMatrix 4
    MeasureTheory.IsProbabilityMeasure μ ∧ (∀ ω, centeredRV X μ ω = X ω) ∧
      covarianceMatrix X μ = Matrix.of (fun i j ↦ v i * v j) ∧
      weightedVecVariance W (fun ω ↦ F *ᵥ X ω) μ = 7 / 8 ∧
      weightedVecVariance W (fun ω ↦ F *ᵥ X ω) μ =
        weightedFrobeniusNormSq W (F * CFC.sqrt (covarianceMatrix X μ)) := by
  dsimp only; set μ : MeasureTheory.Measure Bool :=
    (1 / 2 : ENNReal) • (MeasureTheory.Measure.dirac true + MeasureTheory.Measure.dirac false)
  set v : Fin 4 → ℝ := ![1, 2, 0, -1]
  set X : Bool → Fin 4 → ℝ := fun b ↦ (if b then (1 : ℝ) else -1) • v
  set F : Matrix (Fin 4) (Fin 4) ℝ := Matrix.circulant ![1, 0, 1 / 2, 0]
  set W := uniformGramMatrix 4
  have hprob : MeasureTheory.IsProbabilityMeasure μ := ⟨by
    simp only [μ, FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply,
      MeasureTheory.Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ,
      Set.indicator_of_mem, smul_eq_mul, Pi.one_apply, one_div]
    rw [← two_mul, mul_one, mul_comm, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]⟩
  have hX_mem : MeasureTheory.MemLp X 2 μ := MeasureTheory.MemLp.of_discrete
  have hmean_X : ∫ ω', X ω' ∂μ = 0 := by
    rw [MeasureTheory.integral_smul_measure, MeasureTheory.integral_add_measure
        MeasureTheory.Integrable.of_finite MeasureTheory.Integrable.of_finite,
      MeasureTheory.integral_dirac, MeasureTheory.integral_dirac]
    simp only [X, ↓reduceIte, Bool.false_eq_true, one_smul, neg_one_smul, add_neg_cancel, smul_zero]
  have hcent : ∀ ω, centeredRV X μ ω = X ω := fun ω ↦ by
    rw [centeredRV_def, hmean_X, sub_zero]
  have hcov : covarianceMatrix X μ = Matrix.of (fun i j ↦ v i * v j) := by
    ext i j; simp only [covarianceMatrix_apply, hcent]
    rw [MeasureTheory.integral_smul_measure, MeasureTheory.integral_add_measure
        MeasureTheory.Integrable.of_finite MeasureTheory.Integrable.of_finite,
      MeasureTheory.integral_dirac, MeasureTheory.integral_dirac]
    simp only [X, ↓reduceIte, Bool.false_eq_true, Pi.smul_apply, smul_eq_mul, one_mul, neg_one_mul,
      neg_mul_neg, ← two_mul, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat,
      Matrix.of_apply]; ring
  have hmean_FX : ∫ ω', F *ᵥ X ω' ∂μ = 0 := by
    rw [MeasureTheory.integral_smul_measure, MeasureTheory.integral_add_measure
        MeasureTheory.Integrable.of_finite MeasureTheory.Integrable.of_finite,
      MeasureTheory.integral_dirac, MeasureTheory.integral_dirac]
    simp only [X, ↓reduceIte, Bool.false_eq_true, one_smul, neg_one_smul, Matrix.mulVec_neg,
      add_neg_cancel, smul_zero]
  have hvar_eq : weightedVecVariance W (fun ω ↦ F *ᵥ X ω) μ =
      weightedFrobeniusNormSq W (F * CFC.sqrt (covarianceMatrix X μ)) := by
    rw [weightedVecVariance_def, show (fun ω ↦ weightedVecNormSq W (centeredRV (fun ω' ↦ F *ᵥ X ω')
        μ ω)) = fun ω ↦ weightedVecNormSq W (F *ᵥ centeredRV X μ ω) by
      funext ω; rw [centeredRV_def, hmean_FX, sub_zero, hcent]]
    exact integral_weightedVecNormSq_mulVec_eq_weightedFrobeniusNormSq_sqrt W F
      (hX_mem.sub (MeasureTheory.memLp_const _))
  refine ⟨hprob, hcent, hcov, ?_, hvar_eq⟩
  have htrace := hvar_eq; rw [weightedFrobeniusNormSq_def, Matrix.transpose_mul] at htrace
  rw [show ((CFC.sqrt (covarianceMatrix X μ))ᵀ * Fᵀ * W *
        (F * CFC.sqrt (covarianceMatrix X μ))).trace = (Fᵀ * W * F * covarianceMatrix X μ).trace by
      calc _ = ((CFC.sqrt (covarianceMatrix X μ))ᵀ * (Fᵀ * W * F) *
              CFC.sqrt (covarianceMatrix X μ)).trace := by simp only [Matrix.mul_assoc]
        _ = (CFC.sqrt (covarianceMatrix X μ) * (CFC.sqrt (covarianceMatrix X μ))ᵀ *
              (Fᵀ * W * F)).trace := by rw [Matrix.trace_mul_cycle]
        _ = _ := by
          rw [(posSemidef_covarianceMatrix hX_mem).sqrt_mul_transpose_sqrt, Matrix.trace_mul_comm],
    hcov] at htrace
  rw [htrace]; simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, W,
    uniformGramMatrix_apply, F, Matrix.circulant_apply, Matrix.of_apply, v, Fin.sum_univ_four]
  norm_num

end Witnesses

end Papers.arxiv_2311_06069
