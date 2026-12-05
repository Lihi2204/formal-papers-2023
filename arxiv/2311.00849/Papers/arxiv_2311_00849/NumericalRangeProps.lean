module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheng Guo, Shanhui Fan, "Winding number
   criterion for the origin to belong to the numerical range of a matrix on a loop of matrices",
   arXiv:2311.00849, https://arxiv.org/abs/2311.00849. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.NumericalRange
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Numerical Range Properties, Sectorial Matrices, and Phase-Difference Lemmas

This module formalizes the matrix numerical-range definitions, sectorial matrix predicate,
Toeplitz–Hausdorff eigenvalue convex hull inclusion, and intermediate-value / antipodal-phase
segment lemmas from Cheng Guo and Shanhui Fan,
*Winding number criterion for the origin to belong to the numerical range of a matrix on a loop
of matrices* (`arXiv:2311.00849`, Section 1 Eqs. 1 and 4; Section 2 Proposition 1 and Eq. 11;
Section 3 Eqs. 22–26).

All declarations are verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.arxiv_2311_00849.numericalRange_eq_quadForm`: identification of `M.numericalRange`
  with `{xᴴ M x : ‖x‖ = 1}` (Section 1, Eq. 1).
- `Papers.arxiv_2311_00849.IsSectorialMatrix`: predicate `(0 : ℂ) ∉ M.numericalRange`
  characterizing rotational sectorial matrices `𝕎ₙ` (Section 1, Eq. 4).
- `Papers.arxiv_2311_00849.eigenvalueSet`,
  `Papers.arxiv_2311_00849.eigenvalueConvexHull`: complex eigenvalue set and its real convex
  hull `conv λ(M)` (Section 2, Proposition 1 and Eq. 11).
- `Papers.arxiv_2311_00849.toeplitz_hausdorff_properties`,
  `Papers.arxiv_2311_00849.eigenvalueConvexHull_subset_numericalRange`,
  `Papers.arxiv_2311_00849.tuple_convexHull_subset_numericalRange`: compactness, convexity, and
  eigenvalue convex hull inclusion `conv λ(M) ⊆ W(M)`.
- `Papers.arxiv_2311_00849.exists_phase_diff_odd_pi`,
  `Papers.arxiv_2311_00849.zero_mem_segment_of_polar_phase_half`: intermediate-value odd-`π`
  phase difference existence and origin containment in the segment between antipodal-phase
  nonzero eigenvalues (Section 3, Eqs. 22–26).
- `Papers.arxiv_2311_00849.isSectorialMatrix_one_fin_two`,
  `Papers.arxiv_2311_00849.not_isSectorialMatrix_diag_one_neg_one`: concrete `Fin 2`
  non-vacuity and separation witnesses.
-/

@[expose] public section

noncomputable section

open Polynomial Set
open scoped Matrix

namespace Papers.arxiv_2311_00849

/-! ### Section 1: Numerical Range Quadratic Form and Sectorial Matrices -/

section Sectorial

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- For a square complex matrix `M`, `M.numericalRange` equals the set of unit-vector Hermitian
quadratic forms `{star x.ofLp ⬝ᵥ M *ᵥ x.ofLp | ‖x‖ = 1}` (Section 1, Eq. 1). -/
theorem numericalRange_eq_quadForm (M : Matrix n n ℂ) :
    M.numericalRange =
      {z : ℂ | ∃ x : EuclideanSpace ℂ n, ‖x‖ = 1 ∧ star x.ofLp ⬝ᵥ M *ᵥ x.ofLp = z} := by
  ext z
  exact Matrix.mem_numericalRange_iff_exists_dotProduct

/-- A square complex matrix `M` is (rotationally) sectorial (`M ∈ 𝕎ₙ`) if `0 ∉ M.numericalRange`
(Section 1, Eq. 4). -/
def IsSectorialMatrix (M : Matrix n n ℂ) : Prop :=
  (0 : ℂ) ∉ M.numericalRange

/-- Definitional expansion of `IsSectorialMatrix`. -/
theorem isSectorialMatrix_def (M : Matrix n n ℂ) :
    IsSectorialMatrix M = ((0 : ℂ) ∉ M.numericalRange) := rfl

/-- Characterization of `IsSectorialMatrix` via non-membership of `0` in `M.numericalRange`. -/
@[simp, grind =]
theorem isSectorialMatrix_iff {M : Matrix n n ℂ} :
    IsSectorialMatrix M ↔ (0 : ℂ) ∉ M.numericalRange := Iff.rfl

/-- A square complex matrix `M` is sectorial if and only if its quadratic form does not vanish on
any unit vector in `EuclideanSpace ℂ n`. -/
theorem isSectorialMatrix_iff_forall_quadForm_ne_zero {M : Matrix n n ℂ} :
    IsSectorialMatrix M ↔
      ∀ x : EuclideanSpace ℂ n, ‖x‖ = 1 → star x.ofLp ⬝ᵥ M *ᵥ x.ofLp ≠ 0 := by
  simp only [isSectorialMatrix_iff, Matrix.mem_numericalRange_iff_exists_dotProduct, not_exists,
    not_and]

end Sectorial

/-! ### Section 2: Eigenvalues, Toeplitz–Hausdorff Properties, and Convex Hull Inclusion -/

section EigenvaluesAndNumericalRange

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The set of complex eigenvalues of a square matrix `M`, defined as the roots in `ℂ` of its
characteristic polynomial `M.charpoly`. -/
def eigenvalueSet (M : Matrix n n ℂ) : Set ℂ :=
  {μ : ℂ | M.charpoly.eval μ = 0}

/-- Definitional expansion of `eigenvalueSet`. -/
theorem eigenvalueSet_def (M : Matrix n n ℂ) :
    eigenvalueSet M = {μ : ℂ | M.charpoly.eval μ = 0} := rfl

/-- Membership characterization for `eigenvalueSet`. -/
@[simp, grind =]
theorem mem_eigenvalueSet_iff {M : Matrix n n ℂ} {μ : ℂ} :
    μ ∈ eigenvalueSet M ↔ M.charpoly.eval μ = 0 := Iff.rfl

/-- The real convex hull `conv λ(M)` of all eigenvalues of a complex square matrix `M`
(Section 2, Eq. 11). -/
def eigenvalueConvexHull (M : Matrix n n ℂ) : Set ℂ :=
  convexHull ℝ (eigenvalueSet M)

/-- Definitional expansion of `eigenvalueConvexHull`. -/
theorem eigenvalueConvexHull_def (M : Matrix n n ℂ) :
    eigenvalueConvexHull M = convexHull ℝ (eigenvalueSet M) := rfl

/-- A complex scalar `μ` belongs to `eigenvalueSet M` if and only if there exists a nonzero
eigenvector `v : n → ℂ` such that `M *ᵥ v = μ • v`. -/
theorem mem_eigenvalueSet_iff_exists_eigenvector {M : Matrix n n ℂ} {μ : ℂ} :
    μ ∈ eigenvalueSet M ↔ ∃ v : n → ℂ, v ≠ 0 ∧ M *ᵥ v = μ • v := by
  rw [mem_eigenvalueSet_iff, ← Polynomial.IsRoot.def, ← Matrix.mem_spectrum_iff_isRoot_charpoly,
    spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Classical.not_not,
    ← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  have hdiag : Matrix.diagonal (algebraMap ℂ (n → ℂ) μ) *ᵥ v = μ • v := by
    ext i
    simp [Matrix.mulVec_diagonal]
  simp [Matrix.sub_mulVec, Matrix.algebraMap_eq_diagonal, hdiag, sub_eq_zero, eq_comm]

/-- Every eigenvalue of a complex square matrix `M` lies in its numerical range `M.numericalRange`
(Section 2, Proposition 1). -/
theorem eigenvalueSet_subset_numericalRange (M : Matrix n n ℂ) :
    eigenvalueSet M ⊆ M.numericalRange := by
  intro μ hμ
  obtain ⟨v, hv, hMv⟩ := mem_eigenvalueSet_iff_exists_eigenvector.mp hμ
  exact Matrix.mem_numericalRange_of_mulVec_eq_smul hMv hv

/-- Toeplitz–Hausdorff properties of the numerical range (Section 2, Proposition 1):
`M.numericalRange` is compact, convex over `ℝ`, and contains `eigenvalueSet M`. -/
theorem toeplitz_hausdorff_properties (M : Matrix n n ℂ) :
    IsCompact M.numericalRange ∧ Convex ℝ M.numericalRange ∧
      eigenvalueSet M ⊆ M.numericalRange :=
  ⟨Matrix.isCompact_numericalRange M, Matrix.convex_numericalRange M,
    eigenvalueSet_subset_numericalRange M⟩

/-- The real convex hull of all eigenvalues of `M` is a subset of `M.numericalRange`
(Section 2, Eq. 11). -/
theorem eigenvalueConvexHull_subset_numericalRange (M : Matrix n n ℂ) :
    eigenvalueConvexHull M ⊆ M.numericalRange :=
  convexHull_min (eigenvalueSet_subset_numericalRange M) (Matrix.convex_numericalRange M)

/-- If `lam : n → ℂ` lists the eigenvalues of `M` with algebraic multiplicities via
`M.charpoly = ∏ j : n, (X - C (lam j))`, then `convexHull ℝ (Set.range lam) ⊆ M.numericalRange`. -/
theorem tuple_convexHull_subset_numericalRange (M : Matrix n n ℂ) (lam : n → ℂ)
    (hchar : M.charpoly = ∏ j : n, (X - C (lam j))) :
    convexHull ℝ (Set.range lam) ⊆ M.numericalRange := by
  refine (convexHull_mono ?_).trans (eigenvalueConvexHull_subset_numericalRange M)
  rintro _ ⟨j, rfl⟩
  rw [mem_eigenvalueSet_iff, hchar, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)

/-- If `0 ∈ eigenvalueConvexHull M`, then `0 ∈ M.numericalRange` and `M` is not sectorial. -/
theorem not_isSectorialMatrix_of_zero_mem_eigenvalueConvexHull {M : Matrix n n ℂ}
    (h0 : (0 : ℂ) ∈ eigenvalueConvexHull M) : ¬ IsSectorialMatrix M := by
  rw [isSectorialMatrix_iff, Classical.not_not]
  exact eigenvalueConvexHull_subset_numericalRange M h0

/-- If `lam : n → ℂ` factors `M.charpoly` and `0 ∈ convexHull ℝ (Set.range lam)`, then `M` is not
sectorial (`0 ∈ M.numericalRange`). -/
theorem not_isSectorialMatrix_of_zero_mem_tuple_convexHull {M : Matrix n n ℂ} (lam : n → ℂ)
    (hchar : M.charpoly = ∏ j : n, (X - C (lam j)))
    (h0 : (0 : ℂ) ∈ convexHull ℝ (Set.range lam)) : ¬ IsSectorialMatrix M := by
  rw [isSectorialMatrix_iff, Classical.not_not]
  exact tuple_convexHull_subset_numericalRange M lam hchar h0

end EigenvaluesAndNumericalRange

/-! ### Section 3: Phase-Difference IVT and Antipodal-Phase Segment Lemmas -/

section PhaseDifference

/-- Intermediate-value odd-`π` phase-difference lemma (Section 3, Eqs. 22–26):
if `s₁, s₂ : ℝ → ℝ` are continuous on `[0, 1]` and their difference changes by a nonzero integer
`(s₁ 1 - s₂ 1) - (s₁ 0 - s₂ 0) = ν` (`ν ∈ ℤ \ {0}`), then there exist `φ ∈ [0, 1]` and `l : ℤ`
such that `s₁ φ - s₂ φ = l + 1 / 2` (equivalently `2π (s₁ φ - s₂ φ) = (2l + 1)π`). -/
theorem exists_phase_diff_odd_pi {s₁ s₂ : ℝ → ℝ}
    (hs₁ : ContinuousOn s₁ (Set.Icc (0 : ℝ) 1))
    (hs₂ : ContinuousOn s₂ (Set.Icc (0 : ℝ) 1))
    (hdiff : ∃ ν : ℤ, ν ≠ 0 ∧ (s₁ 1 - s₂ 1) - (s₁ 0 - s₂ 0) = (ν : ℝ)) :
    ∃ φ ∈ Set.Icc (0 : ℝ) 1, ∃ l : ℤ, s₁ φ - s₂ φ = (l : ℝ) + 1 / 2 := by
  obtain ⟨ν, hν_ne, hν⟩ := hdiff
  let ψ : ℝ → ℝ := fun t ↦ s₁ t - s₂ t
  have hψ : ContinuousOn ψ (Set.Icc (0 : ℝ) 1) := hs₁.sub hs₂
  have hψ_diff : ψ 1 - ψ 0 = (ν : ℝ) := hν
  let χ : ℤ := ⌊ψ 0 + 1 / 2⌋
  have hχ_le : (χ : ℝ) ≤ ψ 0 + 1 / 2 := Int.floor_le (ψ 0 + 1 / 2)
  have hχ_lt : ψ 0 + 1 / 2 < (χ : ℝ) + 1 := Int.lt_floor_add_one (ψ 0 + 1 / 2)
  rcases lt_or_gt_of_ne hν_ne.symm with hν_pos | hν_neg
  · have hν_ge : (1 : ℝ) ≤ (ν : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hν_pos
    have hmem : (χ : ℝ) + 1 / 2 ∈ Set.Icc (ψ 0) (ψ 1) := ⟨by linarith, by linarith⟩
    obtain ⟨φ, hφ, hφ_eq⟩ := intermediate_value_Icc zero_le_one hψ hmem
    exact ⟨φ, hφ, χ, hφ_eq⟩
  · have hν_le : (ν : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_iff.mpr hν_neg
    have hmem : ((χ - 1 : ℤ) : ℝ) + 1 / 2 ∈ Set.Icc (ψ 1) (ψ 0) := by
      push_cast
      exact ⟨by linarith, by linarith⟩
    obtain ⟨φ, hφ, hφ_eq⟩ := intermediate_value_Icc' zero_le_one hψ hmem
    exact ⟨φ, hφ, χ - 1, hφ_eq⟩

/-- Equivalent `2π`-scaled form of `exists_phase_diff_odd_pi`, matching Section 3 Eq. 22
(`arg[λ_j(φ)] - arg[λ_k(φ)] = (2l + 1)π`). -/
theorem exists_phase_diff_odd_pi_mul_two_pi {s₁ s₂ : ℝ → ℝ}
    (hs₁ : ContinuousOn s₁ (Set.Icc (0 : ℝ) 1))
    (hs₂ : ContinuousOn s₂ (Set.Icc (0 : ℝ) 1))
    (hdiff : ∃ ν : ℤ, ν ≠ 0 ∧ (s₁ 1 - s₂ 1) - (s₁ 0 - s₂ 0) = (ν : ℝ)) :
    ∃ φ ∈ Set.Icc (0 : ℝ) 1, ∃ l : ℤ,
      2 * Real.pi * (s₁ φ - s₂ φ) = (2 * (l : ℝ) + 1) * Real.pi := by
  obtain ⟨φ, hφ, l, hhalf⟩ := exists_phase_diff_odd_pi hs₁ hs₂ hdiff
  refine ⟨φ, hφ, l, ?_⟩
  rw [hhalf]
  ring

/-- Polar half-period phase difference implies origin containment in the connecting segment
(Section 3, Eqs. 21–22): if `z₁ = r₁ exp(2πi θ₁)` and `z₂ = r₂ exp(2πi θ₂)` with `r₁, r₂ > 0`
and `θ₁ - θ₂ = l + 1 / 2` (`l : ℤ`), then `0 ∈ segment ℝ z₁ z₂`. -/
theorem zero_mem_segment_of_polar_phase_half {z₁ z₂ : ℂ} {r₁ r₂ θ₁ θ₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hz₁ : z₁ = (r₁ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θ₁ : ℂ)))
    (hz₂ : z₂ = (r₂ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θ₂ : ℂ)))
    (hθ : ∃ l : ℤ, θ₁ - θ₂ = (l : ℝ) + 1 / 2) :
    (0 : ℂ) ∈ segment ℝ z₁ z₂ := by
  obtain ⟨l, hl⟩ := hθ
  have hθ₁ : θ₁ = θ₂ + ((l : ℝ) + 1 / 2) := by linarith
  have hexp_half :
      Complex.exp (2 * Real.pi * Complex.I * (((l : ℝ) + 1 / 2 : ℝ) : ℂ)) = -1 := by
    have harg :
        2 * Real.pi * Complex.I * (((l : ℝ) + 1 / 2 : ℝ) : ℂ) =
          (l : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I, one_mul]
  let e₂ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (θ₂ : ℂ))
  have hz₁_opp : z₁ = -((r₁ : ℂ) * e₂) := by
    have harg₁ :
        2 * Real.pi * Complex.I * (θ₁ : ℂ) =
          2 * Real.pi * Complex.I * (θ₂ : ℂ) +
            2 * Real.pi * Complex.I * (((l : ℝ) + 1 / 2 : ℝ) : ℂ) := by
      rw [hθ₁]
      push_cast
      ring
    rw [hz₁, harg₁, Complex.exp_add, hexp_half]
    dsimp only [e₂]
    ring
  have hr12 : 0 < r₁ + r₂ := add_pos hr₁ hr₂
  refine ⟨r₂ / (r₁ + r₂), r₁ / (r₁ + r₂), div_nonneg hr₂.le hr12.le, div_nonneg hr₁.le hr12.le,
    ?_, ?_⟩
  · field_simp [hr12.ne']
    ring
  · rw [hz₁_opp, hz₂]
    dsimp only [e₂]
    simp only [Complex.real_smul]
    push_cast
    ring

end PhaseDifference

/-! ### Non-Vacuity and Separation Witnesses on `Fin 2` -/

section FinTwoWitnesses

/-- Non-vacuity witness on `Fin 2`: the `2 × 2` identity matrix is sectorial (`0 ∉ W(I₂)`). -/
theorem isSectorialMatrix_one_fin_two :
    IsSectorialMatrix (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [isSectorialMatrix_iff, Matrix.mem_numericalRange_iff]
  rintro ⟨x, hx, h0⟩
  have hx_ne : x ≠ 0 := fun h ↦ by simp [h] at hx
  have hpos := Matrix.isStrictlyAccretive_iff.mp
    (Matrix.isStrictlyAccretive_one_fin_two (𝕜 := ℂ)) x hx_ne
  rw [h0, RCLike.zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- For `D = diag(1, -1)` on `Fin 2`, `0 ∈ eigenvalueConvexHull D`. -/
theorem zero_mem_eigenvalueConvexHull_diag_one_neg_one :
    (0 : ℂ) ∈ eigenvalueConvexHull (Matrix.diagonal ![(1 : ℂ), -1]) := by
  let D : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), -1]
  have heig (i : Fin 2) : ![(1 : ℂ), -1] i ∈ eigenvalueSet D := by
    rw [mem_eigenvalueSet_iff_exists_eigenvector]
    refine ⟨Pi.single i 1, ?_, ?_⟩
    · intro h0
      have hi := congrFun h0 i
      simp at hi
    · ext j
      simp only [D, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      split_ifs with h <;> simp [h]
  have h1 : (1 : ℂ) ∈ eigenvalueSet D := by simpa using heig 0
  have hm1 : (-1 : ℂ) ∈ eigenvalueSet D := by simpa using heig 1
  have hconv : Convex ℝ (eigenvalueConvexHull D) := convex_convexHull ℝ (eigenvalueSet D)
  have hcomb := hconv (subset_convexHull ℝ (eigenvalueSet D) h1)
    (subset_convexHull ℝ (eigenvalueSet D) hm1)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simpa [Complex.real_smul] using hcomb

/-- Separation witness on `Fin 2`: `D = diag(1, -1)` has `0 ∈ conv λ(D) ⊆ W(D)` and is therefore
not sectorial (`¬ IsSectorialMatrix D`). -/
theorem not_isSectorialMatrix_diag_one_neg_one :
    ¬ IsSectorialMatrix (Matrix.diagonal ![(1 : ℂ), -1]) :=
  not_isSectorialMatrix_of_zero_mem_eigenvalueConvexHull
    zero_mem_eigenvalueConvexHull_diag_one_neg_one

end FinTwoWitnesses

end Papers.arxiv_2311_00849
