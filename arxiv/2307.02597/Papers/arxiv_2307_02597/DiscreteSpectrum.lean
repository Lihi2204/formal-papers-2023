module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed A. Serry, Sean D. Peterson, Jun
   Liu, "Euler-Bernoulli beams with contact forces: existence, uniqueness, and numerical
   solutions", arXiv:2307.02597, https://arxiv.org/abs/2307.02597v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian
public import Mathlib.Analysis.CStarAlgebra.Matrix

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Discrete Beam Matrix, DST-I Spectral Diagonalization, and Operator-Norm Bounds

This module develops the uniform spatial discretization grid on `[a, b]`, Euclidean nodal vectors
and coordinatewise absolute-value operations on `EuclideanSpace ℝ (Fin N)`, the fourth-order
finite-difference Euler–Bernoulli beam matrix `A = T_N²`, its exact pentadiagonal entries, its
Discrete Sine Transform Type I (DST-I) spectral diagonalization and strict entrywise inverse
positivity, and the Euclidean operator-norm bounds for the shifted absolute-value-equation (AVE)
resolvent `(A + (h⁴ K / 2) I)⁻¹` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_02597.meshStep`, `Papers.arxiv_2307_02597.gridNode`,
  `Papers.arxiv_2307_02597.interiorNode`, `Papers.arxiv_2307_02597.nodalVec`,
  `Papers.arxiv_2307_02597.vecAbs`, `Papers.arxiv_2307_02597.norm_vecAbs_sub_vecAbs_le`,
  `Papers.arxiv_2307_02597.norm_euclideanSpace_le_sqrt_mul`: uniform mesh step
  `h = (b - a) / (N + 1)`, grid and interior nodes, nodal sampling into `EuclideanSpace ℝ (Fin N)`,
  nonexpansiveness of coordinatewise absolute value, and the `ℓ∞`-to-`ℓ²` bound `‖X‖₂ ≤ √N ‖X‖_∞`.
* `Papers.arxiv_2307_02597.beamMatrix`, `Papers.arxiv_2307_02597.beamMatrix_apply_of_two_le`,
  `Papers.arxiv_2307_02597.beamMatrixEig`,
  `Papers.arxiv_2307_02597.beamMatrix_eq_dstOneMatrix_mul_diagonal`,
  `Papers.arxiv_2307_02597.beamMatrix_inv_eq_dstOneMatrix_mul_diagonal`,
  `Papers.arxiv_2307_02597.posDef_beamMatrix`,
  `Papers.arxiv_2307_02597.beamMatrix_inv_apply_pos`: fourth-order finite-difference matrix
  `A = T_N * T_N`, exact pentadiagonal `(5, -4, 1)` / `(-4, 6, -4, 1)` stencil for `N ≥ 2`, exact
  eigenvalues `16 sin⁴((k + 1) π / (2(N + 1)))`, DST-I diagonalization, positive definiteness, and
  strict entrywise positivity of `A⁻¹`.
* `Papers.arxiv_2307_02597.aveShiftedMatrix`, `Papers.arxiv_2307_02597.aveShiftedEig`,
  `Papers.arxiv_2307_02597.le_sin_pi_mul_div_two`,
  `Papers.arxiv_2307_02597.sixteen_div_pow_four_le_beamMatrixEig`,
  `Papers.arxiv_2307_02597.aveContractionFactor`,
  `Papers.arxiv_2307_02597.norm_smul_aveShiftedMatrix_inv_toEuclideanLin_le`,
  `Papers.arxiv_2307_02597.norm_aveShiftedMatrix_inv_toEuclideanLin_le`: shifted AVE matrix
  `A + (h⁴ K / 2) I`, Jordan's inequality on `[0, 1]`, mesh-independent contraction factor
  `C = (b - a)⁴ K / ((b - a)⁴ K + 32) < 1`, and Euclidean operator-norm bounds for the scaled and
  unscaled shifted resolvents.

## Source correspondence

* `Main.tex`:
  * Section 1: `vecAbs`, `norm_vecAbs_eq`,
    `strictMono_beamMatrixEig`.
  * Section 5: `meshStep`, `gridNode`, `interiorNode`,
    `nodalVec`, `beamMatrix`, `beamMatrix_apply_of_two_le`, `isSymm_beamMatrix`,
    `posDef_beamMatrix`, `isUnit_beamMatrix`, `posDef_beamMatrix_inv`,
    `beamMatrix_inv_apply_pos`, `mulVec_beamMatrix_inv_mono`.
  * Section 6: `aveShiftedMatrix`, `aveShiftedEig`,
    `posDef_aveShiftedMatrix`, `aveShiftedMatrix_inv_eq_dstOneMatrix_mul_diagonal`,
    `le_sin_pi_mul_div_two`, `sixteen_div_pow_four_le_beamMatrixEig`, `aveContractionFactor`,
    `norm_vecAbs_sub_vecAbs_le`, `norm_smul_aveShiftedMatrix_inv_toEuclideanLin_le`,
    `norm_smul_aveShiftedMatrix_inv_toEuclideanCLM_lt_one`.
  * Section 6.1:
    `norm_euclideanSpace_le_sqrt_mul`, `norm_aveShiftedMatrix_inv_toEuclideanLin_le`,
    `norm_aveShiftedMatrix_inv_toEuclideanLin_apply_le`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2307_02597

/-! ### 1. Spatial Grid and Euclidean Vector Utilities -/

/-- Uniform spatial mesh step `h = (b - a) / (N + 1)` partitioning `[a, b]` into `N + 1`
subintervals of equal length with `N` interior grid nodes. -/
noncomputable def meshStep (a b : ℝ) (N : ℕ) : ℝ := (b - a) / ((N : ℝ) + 1)

/-- Definitional unfolding of `meshStep`. -/
theorem meshStep_def (a b : ℝ) (N : ℕ) : meshStep a b N = (b - a) / ((N : ℝ) + 1) := rfl

/-- Strict positivity of `meshStep a b N` when `a < b`. -/
theorem meshStep_pos {a b : ℝ} (hab : a < b) (N : ℕ) : 0 < meshStep a b N :=
  div_pos (sub_pos.mpr hab) (by positivity)

/-- Nonnegativity of `meshStep a b N` when `a ≤ b`. -/
theorem meshStep_nonneg {a b : ℝ} (hab : a ≤ b) (N : ℕ) : 0 ≤ meshStep a b N :=
  div_nonneg (sub_nonneg.mpr hab) (by positivity)

/-- `meshStep a b N` is nonzero whenever `a ≠ b`. -/
theorem meshStep_ne_zero {a b : ℝ} (hab : a ≠ b) (N : ℕ) : meshStep a b N ≠ 0 :=
  div_ne_zero (sub_ne_zero.mpr hab.symm) (by positivity)

/-- Exact partition-length identity `(N + 1) * h = b - a`. -/
@[simp, grind =]
theorem mul_meshStep_eq_sub (a b : ℝ) (N : ℕ) : ((N : ℝ) + 1) * meshStep a b N = b - a := by
  rw [meshStep_def]; have : (N : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- The `k`-th uniform grid node `x_k = a + k * h` associated with `[a, b]` and `N` interior
points. -/
noncomputable def gridNode (a b : ℝ) (N k : ℕ) : ℝ := a + (k : ℝ) * meshStep a b N

/-- Definitional unfolding of `gridNode`. -/
theorem gridNode_def (a b : ℝ) (N k : ℕ) : gridNode a b N k = a + (k : ℝ) * meshStep a b N := rfl

/-- The `0`-th grid node coincides with the left endpoint `a`. -/
@[simp, grind =]
theorem gridNode_zero (a b : ℝ) (N : ℕ) : gridNode a b N 0 = a := by simp [gridNode_def]

/-- The `(N + 1)`-st grid node coincides with the right endpoint `b`. -/
@[simp, grind =]
theorem gridNode_succ_last (a b : ℝ) (N : ℕ) : gridNode a b N (N + 1) = b := by
  rw [gridNode_def, Nat.cast_add, Nat.cast_one, mul_meshStep_eq_sub]; ring

/-- Stepping `k` by `1` advances `gridNode` by one `meshStep`. -/
theorem gridNode_succ (a b : ℝ) (N k : ℕ) :
    gridNode a b N (k + 1) = gridNode a b N k + meshStep a b N := by
  rw [gridNode_def, gridNode_def, Nat.cast_add, Nat.cast_one]; ring

/-- Stepping `k` by `m` advances `gridNode` by `m * meshStep a b N`. -/
theorem gridNode_add (a b : ℝ) (N k m : ℕ) :
    gridNode a b N (k + m) = gridNode a b N k + (m : ℝ) * meshStep a b N := by
  rw [gridNode_def, gridNode_def, Nat.cast_add]; ring

/-- `gridNode a b N` is monotone in the node index when `a ≤ b`. -/
theorem monotone_gridNode {a b : ℝ} (hab : a ≤ b) (N : ℕ) : Monotone (gridNode a b N) :=
  fun _ _ hkm ↦ add_le_add_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hkm) (meshStep_nonneg hab N)) a

/-- `gridNode a b N` is strictly monotone in the node index when `a < b`. -/
theorem strictMono_gridNode {a b : ℝ} (hab : a < b) (N : ℕ) : StrictMono (gridNode a b N) :=
  fun _ _ hkm ↦ add_lt_add_right
    (mul_lt_mul_of_pos_right (by exact_mod_cast hkm) (meshStep_pos hab N)) a

/-- Every grid node `x_k` with `0 ≤ k ≤ N + 1` belongs to `[a, b]` when `a ≤ b`. -/
theorem gridNode_mem_Icc {a b : ℝ} (hab : a ≤ b) {N k : ℕ} (hk : k ≤ N + 1) :
    gridNode a b N k ∈ Set.Icc a b :=
  ⟨by simpa only [gridNode_zero] using monotone_gridNode hab N (Nat.zero_le k),
   by simpa only [gridNode_succ_last] using monotone_gridNode hab N hk⟩

/-- The `i`-th interior grid node `x_{i+1} = a + (i + 1) * h` for `i : Fin N`. -/
noncomputable def interiorNode (a b : ℝ) (N : ℕ) (i : Fin N) : ℝ := gridNode a b N (i.1 + 1)

/-- Definitional unfolding of `interiorNode`. -/
theorem interiorNode_def (a b : ℝ) (N : ℕ) (i : Fin N) :
    interiorNode a b N i = gridNode a b N (i.1 + 1) := rfl

/-- Every interior grid node lies strictly inside `(a, b)` when `a < b`. -/
theorem interiorNode_mem_Ioo {a b : ℝ} (hab : a < b) {N : ℕ} (i : Fin N) :
    interiorNode a b N i ∈ Set.Ioo a b := by
  rw [interiorNode_def]
  exact ⟨by simpa only [gridNode_zero] using strictMono_gridNode hab N (Nat.succ_pos i.1),
    by simpa only [gridNode_succ_last] using strictMono_gridNode hab N (Nat.succ_lt_succ i.isLt)⟩

/-- Every interior grid node lies in `[a, b]` when `a ≤ b`. -/
theorem interiorNode_mem_Icc {a b : ℝ} (hab : a ≤ b) {N : ℕ} (i : Fin N) :
    interiorNode a b N i ∈ Set.Icc a b :=
  gridNode_mem_Icc hab (Nat.succ_le_of_lt (Nat.lt_succ_of_lt i.isLt))

/-- Euclidean vector of function values `u(x_{i+1})` sampled at the `N` interior grid nodes. -/
noncomputable def nodalVec (a b : ℝ) (N : ℕ) (u : ℝ → ℝ) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun i : Fin N ↦ u (interiorNode a b N i))

/-- Definitional unfolding of `nodalVec`. -/
theorem nodalVec_def (a b : ℝ) (N : ℕ) (u : ℝ → ℝ) :
    nodalVec a b N u = WithLp.toLp 2 (fun i : Fin N ↦ u (interiorNode a b N i)) := rfl

/-- Coordinate evaluation of `nodalVec`. -/
@[simp, grind =]
theorem nodalVec_apply (a b : ℝ) (N : ℕ) (u : ℝ → ℝ) (i : Fin N) :
    (nodalVec a b N u).ofLp i = u (interiorNode a b N i) := rfl

/-- Coordinatewise absolute value `|X| = (|X_1|, …, |X_N|)` on `EuclideanSpace ℝ (Fin N)`. -/
def vecAbs {N : ℕ} (X : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun i : Fin N ↦ |X.ofLp i|)

/-- Definitional unfolding of `vecAbs`. -/
theorem vecAbs_def {N : ℕ} (X : EuclideanSpace ℝ (Fin N)) :
    vecAbs X = WithLp.toLp 2 (fun i : Fin N ↦ |X.ofLp i|) := rfl

/-- Coordinate evaluation of `vecAbs`. -/
@[simp, grind =]
theorem vecAbs_apply {N : ℕ} (X : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    (vecAbs X).ofLp i = |X.ofLp i| := rfl

/-- Coordinatewise absolute value preserves the Euclidean norm: `‖|X|‖₂ = ‖X‖₂`. -/
@[simp]
theorem norm_vecAbs_eq {N : ℕ} (X : EuclideanSpace ℝ (Fin N)) : ‖vecAbs X‖ = ‖X‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

/-- Coordinatewise absolute value is `1`-Lipschitz (nonexpansive) in the Euclidean norm:
`‖|X| - |Y|‖₂ ≤ ‖X - Y‖₂`. -/
theorem norm_vecAbs_sub_vecAbs_le {N : ℕ} (X Y : EuclideanSpace ℝ (Fin N)) :
    ‖vecAbs X - vecAbs Y‖ ≤ ‖X - Y‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [WithLp.ofLp_sub, Pi.sub_apply, vecAbs_apply, Real.norm_eq_abs, sq_abs]
  simpa only [sq_abs] using
    pow_le_pow_left₀ (abs_nonneg _) (abs_abs_sub_abs_le_abs_sub (X.ofLp i) (Y.ofLp i)) 2

/-- Shifted nonexpansiveness `‖|X - G| - |Y - G|‖₂ ≤ ‖X - Y‖₂` on `EuclideanSpace ℝ (Fin N)`. -/
theorem norm_vecAbs_sub_sub_vecAbs_sub_le {N : ℕ} (X Y G : EuclideanSpace ℝ (Fin N)) :
    ‖vecAbs (X - G) - vecAbs (Y - G)‖ ≤ ‖X - Y‖ := by
  simpa only [sub_sub_sub_cancel_right] using norm_vecAbs_sub_vecAbs_le (X - G) (Y - G)

/-- Uniform-to-Euclidean norm bound on `EuclideanSpace ℝ (Fin N)`: if `|X_i| ≤ B` for every
coordinate `i` with `0 ≤ B`, then `‖X‖₂ ≤ √N * B`. -/
theorem norm_euclideanSpace_le_sqrt_mul {N : ℕ} (X : EuclideanSpace ℝ (Fin N)) {B : ℝ}
    (hB : 0 ≤ B) (hX : ∀ i : Fin N, |X.ofLp i| ≤ B) :
    ‖X‖ ≤ Real.sqrt (N : ℝ) * B := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) hB)
  rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
  calc ∑ i : Fin N, ‖X.ofLp i‖ ^ 2
      ≤ ∑ _i : Fin N, B ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hX i) 2
    _ = (N : ℝ) * B ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ### 2. Fourth-Order Finite-Difference Beam Matrix and Pentadiagonal Stencil -/

/-- The `N × N` fourth-order finite-difference Euler–Bernoulli beam matrix `A = T_N * T_N` under
pinned boundary conditions `w(a), w(b), w''(a), w''(b)`. -/
def beamMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.poissonTridiag N * Matrix.poissonTridiag N

/-- Definitional unfolding of `beamMatrix`. -/
theorem beamMatrix_def (N : ℕ) :
    beamMatrix N = Matrix.poissonTridiag N * Matrix.poissonTridiag N := rfl

private lemma sum_poissonTridiag_mul_fn {N : ℕ} (i : Fin N) (g : Fin N → ℝ) :
    (∑ k : Fin N, Matrix.poissonTridiag N i k * g k) =
      2 * g i - (if hi0 : i.1 = 0 then 0 else g ⟨i.1 - 1, by omega⟩) -
        (if hiN : i.1 + 1 = N then 0 else g ⟨i.1 + 1, by omega⟩) := by
  have h0 : (∑ k : Fin N, (if i.1 = k.1 then (2 : ℝ) else 0) * g k) = 2 * g i := by
    have hpt : ∀ k : Fin N, (if i.1 = k.1 then (2 : ℝ) else 0) * g k =
        if k = i then 2 * g i else 0 := fun k ↦ by
      by_cases hk : k = i
      · subst hk; simp
      · simp [hk, show i.1 ≠ k.1 from fun h ↦ hk (Fin.ext h.symm)]
    simp_rw [hpt]; simp
  have h1 : (∑ k : Fin N, (if k.1 + 1 = i.1 then (-1 : ℝ) else 0) * g k) =
      -(if hi0 : i.1 = 0 then 0 else g ⟨i.1 - 1, by omega⟩) := by
    split_ifs with hi0
    · simp [show ∀ k : Fin N, k.1 + 1 ≠ i.1 from fun k ↦ by omega]
    · let k0 : Fin N := ⟨i.1 - 1, by omega⟩
      have hpt : ∀ k : Fin N, (if k.1 + 1 = i.1 then (-1 : ℝ) else 0) * g k =
          if k = k0 then -g k0 else 0 := fun k ↦ by
        by_cases hk : k = k0
        · subst hk; simp [show k0.1 + 1 = i.1 by dsimp [k0]; omega]
        · simp [hk, show k.1 + 1 ≠ i.1 by intro h; apply hk; ext; dsimp [k0]; omega]
      simp_rw [hpt]; simp [k0]
  have h2 : (∑ k : Fin N, (if i.1 + 1 = k.1 then (-1 : ℝ) else 0) * g k) =
      -(if hiN : i.1 + 1 = N then 0 else g ⟨i.1 + 1, by omega⟩) := by
    split_ifs with hiN
    · simp [show ∀ k : Fin N, i.1 + 1 ≠ k.1 from fun k ↦ by have := k.isLt; omega]
    · let k1 : Fin N := ⟨i.1 + 1, by have := i.isLt; omega⟩
      have hpt : ∀ k : Fin N, (if i.1 + 1 = k.1 then (-1 : ℝ) else 0) * g k =
          if k = k1 then -g k1 else 0 := fun k ↦ by
        by_cases hk : k = k1
        · subst hk; simp [k1]
        · simp [hk, show i.1 + 1 ≠ k.1 by intro h; apply hk; ext; dsimp [k1]; omega]
      simp_rw [hpt]; simp [k1]
  have hsplit : ∀ k : Fin N, Matrix.poissonTridiag N i k * g k =
      (if i.1 = k.1 then (2 : ℝ) else 0) * g k + (if k.1 + 1 = i.1 then (-1 : ℝ) else 0) * g k +
        (if i.1 + 1 = k.1 then (-1 : ℝ) else 0) * g k := fun k ↦ by
    rw [Matrix.poissonTridiag_apply]
    by_cases eq0 : i.1 = k.1
    · simp [eq0]
    · by_cases eq1 : i.1 + 1 = k.1
      · simp [eq0, eq1, show ¬(k.1 + 1 = i.1) by omega]
      · by_cases eq2 : k.1 + 1 = i.1 <;> simp [eq0, eq1, eq2]
  simp_rw [hsplit, Finset.sum_add_distrib, h0, h1, h2]; ring

/-- Single-node case `N = 1`: `beamMatrix 1 0 0 = 4`. -/
@[simp, grind =]
theorem beamMatrix_one_apply : beamMatrix 1 0 0 = 4 := by
  rw [beamMatrix_def, Matrix.mul_apply, Fintype.sum_unique]; simp [Matrix.poissonTridiag_apply]
  norm_num

/-- **Exact pentadiagonal entry formula for `beamMatrix N`** for `2 ≤ N`:
boundary diagonal entries `(0, 0)` and `(N - 1, N - 1)` equal `5`, interior diagonal entries equal
`6`, first off-diagonal entries equal `-4`, second off-diagonal entries equal `1`, and all entries
with `|i - j| ≥ 3` vanish. -/
theorem beamMatrix_apply_of_two_le {N : ℕ} (hN : 2 ≤ N) (i j : Fin N) :
    beamMatrix N i j =
      if i = j ∧ (i.1 = 0 ∨ i.1 + 1 = N) then 5
      else if i = j ∧ i.1 ≠ 0 ∧ i.1 + 1 ≠ N then 6
      else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -4
      else if i.1 + 2 = j.1 ∨ j.1 + 2 = i.1 then 1
      else 0 := by
  rw [beamMatrix_def, Matrix.mul_apply,
    sum_poissonTridiag_mul_fn i (fun k ↦ Matrix.poissonTridiag N k j)]
  simp only [Fin.ext_iff, Matrix.poissonTridiag_apply]
  have hi_lt : i.1 < N := i.isLt
  have hj_lt : j.1 < N := j.isLt
  split_ifs <;> norm_num <;> omega

/-- Top-left boundary diagonal entry of `beamMatrix N` for `2 ≤ N`: `A_{0, 0} = 5`. -/
theorem beamMatrix_apply_diag_zero {N : ℕ} (hN : 2 ≤ N) {i : Fin N} (hi : i.1 = 0) :
    beamMatrix N i i = 5 := by rw [beamMatrix_apply_of_two_le hN]; simp [hi]

/-- Bottom-right boundary diagonal entry of `beamMatrix N` for `2 ≤ N`: `A_{N-1, N-1} = 5`. -/
theorem beamMatrix_apply_diag_last {N : ℕ} (hN : 2 ≤ N) {i : Fin N} (hi : i.1 + 1 = N) :
    beamMatrix N i i = 5 := by rw [beamMatrix_apply_of_two_le hN]; simp [hi]

/-- Interior diagonal entry of `beamMatrix N`: `A_{i, i} = 6` when `0 < i` and `i + 1 < N`. -/
theorem beamMatrix_apply_diag_interior {N : ℕ} {i : Fin N} (hi0 : i.1 ≠ 0) (hiN : i.1 + 1 ≠ N) :
    beamMatrix N i i = 6 := by
  rw [beamMatrix_apply_of_two_le (by have := i.isLt; omega)]; simp [hi0, hiN]

/-- First sub- and super-diagonal entries of `beamMatrix N`: `A_{i, j} = -4` when `|i - j| = 1`. -/
theorem beamMatrix_apply_offDiag_one {N : ℕ} {i j : Fin N} (hij : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) :
    beamMatrix N i j = -4 := by
  have hne : i ≠ j := fun h ↦ by have := congrArg Fin.val h; omega
  rw [beamMatrix_apply_of_two_le (by have := i.isLt; have := j.isLt; omega)]; simp [hne, hij]

/-- Second sub- and super-diagonal entries of `beamMatrix N`: `A_{i, j} = 1` when `|i - j| = 2`. -/
theorem beamMatrix_apply_offDiag_two {N : ℕ} {i j : Fin N} (hij : i.1 + 2 = j.1 ∨ j.1 + 2 = i.1) :
    beamMatrix N i j = 1 := by
  have hne : i ≠ j := fun h ↦ by have := congrArg Fin.val h; omega
  have hne1 : ¬(i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) := by omega
  rw [beamMatrix_apply_of_two_le (by have := i.isLt; have := j.isLt; omega)]; simp [hne, hne1, hij]

/-- Entries of `beamMatrix N` outside the pentadiagonal band (`|i - j| ≥ 3`) vanish. -/
theorem beamMatrix_apply_eq_zero_of_dist_gt_two {N : ℕ} {i j : Fin N}
    (hij : i.1 + 2 < j.1 ∨ j.1 + 2 < i.1) :
    beamMatrix N i j = 0 := by
  have hne : i ≠ j := fun h ↦ by have := congrArg Fin.val h; omega
  have hne1 : ¬(i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) := by omega
  have hne2 : ¬(i.1 + 2 = j.1 ∨ j.1 + 2 = i.1) := by omega
  rw [beamMatrix_apply_of_two_le (by have := i.isLt; have := j.isLt; omega)]
  simp [hne, hne1, hne2]

/-! ### 3. DST-I Spectral Diagonalization, Eigenvalues, and Inverse Positivity -/

private lemma mulVec_dstOneMatrix_injective (N : ℕ) :
    Function.Injective (Matrix.dstOneMatrix N).mulVec := fun _ _ hxy ↦ by
  simpa only [Matrix.mulVec_mulVec, Matrix.dstOneMatrix_mul_self, Matrix.one_mulVec] using
    congrArg (Matrix.dstOneMatrix N).mulVec hxy

private lemma isSymm_dstOneMatrix_mul_diagonal (N : ℕ) (d : Fin N → ℝ) :
    (Matrix.dstOneMatrix N * Matrix.diagonal d * Matrix.dstOneMatrix N).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose,
    (Matrix.isSymm_dstOneMatrix N).eq, Matrix.mul_assoc]

private lemma posDef_dstOneMatrix_mul_diagonal (N : ℕ) {d : Fin N → ℝ}
    (hd : ∀ k : Fin N, 0 < d k) :
    (Matrix.dstOneMatrix N * Matrix.diagonal d * Matrix.dstOneMatrix N).PosDef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, (Matrix.isSymm_dstOneMatrix N).eq] using
    (Matrix.PosDef.diagonal hd).conjTranspose_mul_mul_same (mulVec_dstOneMatrix_injective N)

private lemma dstOneMatrix_mul_diagonal_mul_inv (N : ℕ) {d : Fin N → ℝ}
    (hd : ∀ k : Fin N, d k ≠ 0) :
    (Matrix.dstOneMatrix N * Matrix.diagonal d * Matrix.dstOneMatrix N) *
      (Matrix.dstOneMatrix N * Matrix.diagonal (fun k ↦ (d k)⁻¹) * Matrix.dstOneMatrix N) = 1 := by
  calc (Matrix.dstOneMatrix N * Matrix.diagonal d * Matrix.dstOneMatrix N) *
          (Matrix.dstOneMatrix N * Matrix.diagonal (fun k ↦ (d k)⁻¹) * Matrix.dstOneMatrix N)
      = Matrix.dstOneMatrix N * (Matrix.diagonal d *
          (Matrix.dstOneMatrix N * Matrix.dstOneMatrix N) * Matrix.diagonal (fun k ↦ (d k)⁻¹)) *
          Matrix.dstOneMatrix N := by simp only [Matrix.mul_assoc]
    _ = Matrix.dstOneMatrix N * 1 * Matrix.dstOneMatrix N := by
          rw [Matrix.dstOneMatrix_mul_self, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          rw [show (fun k : Fin N ↦ d k * (d k)⁻¹) = fun _ ↦ 1 from
            funext fun k ↦ mul_inv_cancel₀ (hd k), Matrix.diagonal_one]
    _ = 1 := by rw [Matrix.mul_one, Matrix.dstOneMatrix_mul_self]

/-- `beamMatrix N` is symmetric for every `N : ℕ`. -/
theorem isSymm_beamMatrix (N : ℕ) : (beamMatrix N).IsSymm := by
  rw [beamMatrix_def, Matrix.IsSymm, Matrix.transpose_mul, (Matrix.isSymm_poissonTridiag N).eq]

/-- The `k`-th eigenvalue of `beamMatrix N`: `λ_k(A) = 16 sin⁴(((k + 1) π) / (2(N + 1)))`. -/
noncomputable def beamMatrixEig (N : ℕ) (k : Fin N) : ℝ :=
  16 * Real.sin (((k.1 + 1 : ℝ) * Real.pi) / (2 * ((N : ℝ) + 1))) ^ 4

/-- Definitional unfolding of `beamMatrixEig`. -/
theorem beamMatrixEig_def (N : ℕ) (k : Fin N) :
    beamMatrixEig N k = 16 * Real.sin (((k.1 + 1 : ℝ) * Real.pi) / (2 * ((N : ℝ) + 1))) ^ 4 := rfl

/-- Each beam-matrix eigenvalue equals the square of `Matrix.poissonTridiagEig N k`. -/
theorem beamMatrixEig_eq_sq_poissonTridiagEig (N : ℕ) (k : Fin N) :
    beamMatrixEig N k = Matrix.poissonTridiagEig N k ^ 2 := by
  rw [beamMatrixEig_def, Matrix.poissonTridiagEig_def]; ring

/-- Every eigenvalue `beamMatrixEig N k` is strictly positive. -/
theorem beamMatrixEig_pos (N : ℕ) (k : Fin N) : 0 < beamMatrixEig N k := by
  rw [beamMatrixEig_eq_sq_poissonTridiagEig]; exact sq_pos_of_pos (Matrix.poissonTridiagEig_pos N k)

/-- The eigenvalues `beamMatrixEig N` are strictly increasing with the mode index `k : Fin N`. -/
theorem strictMono_beamMatrixEig (N : ℕ) : StrictMono (beamMatrixEig N) := by
  intro k l hkl
  rw [beamMatrixEig_def, beamMatrixEig_def]
  let θ : Fin N → ℝ := fun j ↦ ((j.1 + 1 : ℝ) * Real.pi) / (2 * ((N : ℝ) + 1))
  have hθ_pos : ∀ j : Fin N, 0 < θ j := fun j ↦ by dsimp [θ]; positivity
  have hθ_le : ∀ j : Fin N, θ j ≤ Real.pi / 2 := fun j ↦ by
    dsimp [θ]; rw [div_le_div_iff₀ (by positivity) two_pos]
    have hj : (j.1 : ℝ) + 1 ≤ (N : ℝ) + 1 := by exact_mod_cast le_of_lt (Nat.succ_lt_succ j.isLt)
    nlinarith [Real.pi_pos]
  have hθ_lt : θ k < θ l := div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_right (by exact_mod_cast Nat.add_lt_add_right hkl 1) Real.pi_pos)
    (by positivity)
  have hsin_pos : 0 < Real.sin (θ k) :=
    Real.sin_pos_of_pos_of_lt_pi (hθ_pos k) (by linarith [hθ_le k, Real.pi_pos])
  have hsin_lt : Real.sin (θ k) < Real.sin (θ l) := Real.strictMonoOn_sin
    ⟨by linarith [hθ_pos k, Real.pi_pos], hθ_le k⟩
    ⟨by linarith [hθ_pos l, Real.pi_pos], hθ_le l⟩ hθ_lt
  exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hsin_lt hsin_pos.le (by decide)) (by norm_num)

/-- **Exact sine eigenpair of `beamMatrix N`**:
`A *ᵥ v^{(k)} = beamMatrixEig N k • v^{(k)}`. -/
theorem mulVec_beamMatrix_discreteSineMode (N : ℕ) (k : Fin N) :
    beamMatrix N *ᵥ Matrix.discreteSineMode N k =
      beamMatrixEig N k • Matrix.discreteSineMode N k := by
  rw [beamMatrix_def, ← Matrix.mulVec_mulVec, Matrix.mulVec_poissonTridiag_discreteSineMode,
    Matrix.mulVec_smul, Matrix.mulVec_poissonTridiag_discreteSineMode, smul_smul, ← sq,
    ← Matrix.poissonTridiagEig_def, ← beamMatrixEig_eq_sq_poissonTridiagEig]

/-- **Exact DST-I spectral diagonalization of `beamMatrix N`**:
`A = Q_N * diagonal (beamMatrixEig N) * Q_N`. -/
theorem beamMatrix_eq_dstOneMatrix_mul_diagonal (N : ℕ) :
    beamMatrix N =
      Matrix.dstOneMatrix N * Matrix.diagonal (beamMatrixEig N) * Matrix.dstOneMatrix N := by
  calc beamMatrix N
      = Matrix.dstOneMatrix N * (Matrix.diagonal (Matrix.poissonTridiagEig N) *
          (Matrix.dstOneMatrix N * Matrix.dstOneMatrix N) *
          Matrix.diagonal (Matrix.poissonTridiagEig N)) * Matrix.dstOneMatrix N := by
          rw [beamMatrix_def, Matrix.poissonTridiag_eq_dstOneMatrix_mul_diagonal]
          simp only [Matrix.mul_assoc]
    _ = Matrix.dstOneMatrix N * Matrix.diagonal (beamMatrixEig N) * Matrix.dstOneMatrix N := by
          rw [Matrix.dstOneMatrix_mul_self, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          rw [show (fun k ↦ Matrix.poissonTridiagEig N k * Matrix.poissonTridiagEig N k) =
            beamMatrixEig N from funext fun k ↦ by rw [beamMatrixEig_eq_sq_poissonTridiagEig, sq]]

/-- `beamMatrix N` is symmetric positive definite for every `N : ℕ`. -/
theorem posDef_beamMatrix (N : ℕ) : (beamMatrix N).PosDef := by
  rw [beamMatrix_eq_dstOneMatrix_mul_diagonal]
  exact posDef_dstOneMatrix_mul_diagonal N (beamMatrixEig_pos N)

/-- `beamMatrix N` is invertible (`IsUnit`) for every `N : ℕ`. -/
theorem isUnit_beamMatrix (N : ℕ) : IsUnit (beamMatrix N) := by
  let B := Matrix.dstOneMatrix N * Matrix.diagonal (fun k ↦ (beamMatrixEig N k)⁻¹) *
    Matrix.dstOneMatrix N
  have h1 : beamMatrix N * B = 1 := by
    rw [beamMatrix_eq_dstOneMatrix_mul_diagonal]
    exact dstOneMatrix_mul_diagonal_mul_inv N fun k ↦ (beamMatrixEig_pos N k).ne'
  exact ⟨⟨beamMatrix N, B, h1, mul_eq_one_comm.mp h1⟩, rfl⟩

/-- **Exact DST-I spectral formula for `(beamMatrix N)⁻¹`**. -/
theorem beamMatrix_inv_eq_dstOneMatrix_mul_diagonal (N : ℕ) :
    (beamMatrix N)⁻¹ = Matrix.dstOneMatrix N * Matrix.diagonal (fun k ↦ (beamMatrixEig N k)⁻¹) *
      Matrix.dstOneMatrix N := by
  refine Matrix.inv_eq_right_inv ?_
  rw [beamMatrix_eq_dstOneMatrix_mul_diagonal]
  exact dstOneMatrix_mul_diagonal_mul_inv N fun k ↦ (beamMatrixEig_pos N k).ne'

/-- Right-inverse cancellation `A * A⁻¹ = 1` for `beamMatrix N`. -/
@[simp]
theorem beamMatrix_mul_inv (N : ℕ) : beamMatrix N * (beamMatrix N)⁻¹ = 1 := by
  rw [beamMatrix_inv_eq_dstOneMatrix_mul_diagonal, beamMatrix_eq_dstOneMatrix_mul_diagonal]
  exact dstOneMatrix_mul_diagonal_mul_inv N fun k ↦ (beamMatrixEig_pos N k).ne'

/-- Left-inverse cancellation `A⁻¹ * A = 1` for `beamMatrix N`. -/
@[simp]
theorem beamMatrix_inv_mul (N : ℕ) : (beamMatrix N)⁻¹ * beamMatrix N = 1 :=
  mul_eq_one_comm.mp (beamMatrix_mul_inv N)

/-- `(beamMatrix N)⁻¹` is symmetric for every `N : ℕ`. -/
theorem isSymm_beamMatrix_inv (N : ℕ) : (beamMatrix N)⁻¹.IsSymm := by
  rw [beamMatrix_inv_eq_dstOneMatrix_mul_diagonal]; exact isSymm_dstOneMatrix_mul_diagonal N _

/-- `(beamMatrix N)⁻¹` is symmetric positive definite for every `N : ℕ`. -/
theorem posDef_beamMatrix_inv (N : ℕ) : (beamMatrix N)⁻¹.PosDef := by
  rw [beamMatrix_inv_eq_dstOneMatrix_mul_diagonal]
  exact posDef_dstOneMatrix_mul_diagonal N fun k ↦ inv_pos.mpr (beamMatrixEig_pos N k)

private noncomputable def poissonGreenMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    (min ((i.1 : ℝ) + 1) ((j.1 : ℝ) + 1) *
      ((N : ℝ) + 1 - max ((i.1 : ℝ) + 1) ((j.1 : ℝ) + 1))) / ((N : ℝ) + 1)

private lemma poissonTridiag_mul_poissonGreenMatrix (N : ℕ) :
    Matrix.poissonTridiag N * poissonGreenMatrix N = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply,
    sum_poissonTridiag_mul_fn i (fun k ↦ poissonGreenMatrix N k j)]
  let s : ℝ := (j.1 : ℝ) + 1
  let g : ℕ → ℝ := fun r ↦ (min (r : ℝ) s * ((N : ℝ) + 1 - max (r : ℝ) s)) / ((N : ℝ) + 1)
  have hs_pos : 0 ≤ s := by dsimp [s]; positivity
  have hs_le : s ≤ (N : ℝ) + 1 := by dsimp [s]; exact_mod_cast le_of_lt (Nat.succ_lt_succ j.isLt)
  have hg0 : g 0 = 0 := by dsimp [g]; rw [Nat.cast_zero, min_eq_left hs_pos]; ring
  have hgN : g (N + 1) = 0 := by
    dsimp [g]; rw [Nat.cast_add, Nat.cast_one, max_eq_left hs_le]; ring
  have hleft : (if hi0 : i.1 = 0 then (0 : ℝ) else poissonGreenMatrix N ⟨i.1 - 1, by omega⟩ j) =
      g i.1 := by
    split_ifs with hi0
    · rw [hi0, hg0]
    · dsimp [poissonGreenMatrix, g, s]
      rw [show ((i.1 - 1 : ℕ) : ℝ) + 1 = (i.1 : ℝ) by exact_mod_cast (by omega : i.1 - 1 + 1 = i.1)]
  have hright :
      (if hiN : i.1 + 1 = N then (0 : ℝ) else poissonGreenMatrix N ⟨i.1 + 1, by omega⟩ j) =
        g (i.1 + 2) := by
    split_ifs with hiN
    · rw [show i.1 + 2 = N + 1 by omega, hgN]
    · dsimp [poissonGreenMatrix, g, s]; push_cast; ring_nf
  have hmid : poissonGreenMatrix N i j = g (i.1 + 1) := by
    dsimp [poissonGreenMatrix, g, s]; push_cast; rfl
  rw [hmid, hleft, hright]; dsimp [g]
  have hN_ne : (N : ℝ) + 1 ≠ 0 := by positivity
  rcases lt_trichotomy i.1 j.1 with hij | hij | hij
  · have hne : i ≠ j := fun h ↦ by have := congrArg Fin.val h; omega
    have h2 : ((i.1 + 2 : ℕ) : ℝ) ≤ s := by
      dsimp [s]; exact_mod_cast (by omega : i.1 + 2 ≤ j.1 + 1)
    have h1 : ((i.1 + 1 : ℕ) : ℝ) ≤ s := by
      dsimp [s]; exact_mod_cast (by omega : i.1 + 1 ≤ j.1 + 1)
    have h0 : (i.1 : ℝ) ≤ s := by dsimp [s]; exact_mod_cast (by omega : i.1 ≤ j.1 + 1)
    rw [ite_eq_right_iff.mpr (fun h ↦ (hne h).elim), min_eq_left h0, max_eq_right h0,
      min_eq_left h1, max_eq_right h1, min_eq_left h2, max_eq_right h2]
    push_cast; field_simp; ring
  · have heq : i = j := Fin.ext hij
    subst heq
    have h0 : (i.1 : ℝ) ≤ s := by dsimp [s]; linarith
    have h1 : ((i.1 + 1 : ℕ) : ℝ) = s := by dsimp [s]; push_cast; rfl
    have h2 : s ≤ ((i.1 + 2 : ℕ) : ℝ) := by dsimp [s]; push_cast; linarith
    rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), min_eq_left h0, max_eq_right h0, h1,
      min_self, max_self, min_eq_right h2, max_eq_left h2]
    dsimp [s]; push_cast; field_simp; ring
  · have hne : i ≠ j := fun h ↦ by have := congrArg Fin.val h; omega
    have h0 : s ≤ (i.1 : ℝ) := by dsimp [s]; exact_mod_cast (by omega : j.1 + 1 ≤ i.1)
    have h1 : s ≤ ((i.1 + 1 : ℕ) : ℝ) := by
      dsimp [s]; exact_mod_cast (by omega : j.1 + 1 ≤ i.1 + 1)
    have h2 : s ≤ ((i.1 + 2 : ℕ) : ℝ) := by
      dsimp [s]; exact_mod_cast (by omega : j.1 + 1 ≤ i.1 + 2)
    rw [ite_eq_right_iff.mpr (fun h ↦ (hne h).elim), min_eq_right h0, max_eq_left h0,
      min_eq_right h1, max_eq_left h1, min_eq_right h2, max_eq_left h2]
    push_cast; field_simp; ring

private lemma beamMatrix_inv_eq_poissonGreenMatrix_mul_self (N : ℕ) :
    (beamMatrix N)⁻¹ = poissonGreenMatrix N * poissonGreenMatrix N :=
  Matrix.inv_eq_right_inv <| by
    calc beamMatrix N * (poissonGreenMatrix N * poissonGreenMatrix N)
        = Matrix.poissonTridiag N * (Matrix.poissonTridiag N * poissonGreenMatrix N) *
            poissonGreenMatrix N := by rw [beamMatrix_def]; simp only [Matrix.mul_assoc]
      _ = 1 := by
            rw [poissonTridiag_mul_poissonGreenMatrix, Matrix.mul_one,
              poissonTridiag_mul_poissonGreenMatrix]

/-- Every entry of `(beamMatrix N)⁻¹` is strictly positive (`0 < (A⁻¹)_{i, j}`). -/
theorem beamMatrix_inv_apply_pos {N : ℕ} (i j : Fin N) : 0 < (beamMatrix N)⁻¹ i j := by
  rw [beamMatrix_inv_eq_poissonGreenMatrix_mul_self, Matrix.mul_apply]
  have hg_pos : ∀ p q : Fin N, 0 < poissonGreenMatrix N p q := fun p q ↦ by
    dsimp [poissonGreenMatrix]
    have hmin : 0 < min ((p.1 : ℝ) + 1) ((q.1 : ℝ) + 1) := lt_min (by positivity) (by positivity)
    have hmax : max ((p.1 : ℝ) + 1) ((q.1 : ℝ) + 1) < (N : ℝ) + 1 :=
      max_lt (by exact_mod_cast Nat.succ_lt_succ p.isLt) (by exact_mod_cast Nat.succ_lt_succ q.isLt)
    exact div_pos (mul_pos hmin (sub_pos.mpr hmax)) (by positivity)
  exact lt_of_lt_of_le (mul_pos (hg_pos i i) (hg_pos i j))
    (Finset.single_le_sum (fun k _ ↦ mul_nonneg (hg_pos i k).le (hg_pos k j).le)
      (Finset.mem_univ i))

/-- Monotonicity of `(beamMatrix N)⁻¹.mulVec` with respect to the coordinatewise order on
`Fin N → ℝ`. -/
theorem mulVec_beamMatrix_inv_mono {N : ℕ} {v w : Fin N → ℝ} (hvw : v ≤ w) :
    (beamMatrix N)⁻¹ *ᵥ v ≤ (beamMatrix N)⁻¹ *ᵥ w := fun i ↦ by
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_left (hvw j) (beamMatrix_inv_apply_pos i j).le

/-! ### 4. Shifted AVE Matrix, Jordan's Inequality, and Euclidean Operator-Norm Bounds -/

/-- Shifted beam matrix `A + (h⁴ K / 2) I` governing the piecewise-linear contact absolute value
equation. -/
noncomputable def aveShiftedMatrix (a b K : ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  beamMatrix N + (meshStep a b N ^ 4 * K / 2) • (1 : Matrix (Fin N) (Fin N) ℝ)

/-- Definitional unfolding of `aveShiftedMatrix`. -/
theorem aveShiftedMatrix_def (a b K : ℝ) (N : ℕ) :
    aveShiftedMatrix a b K N =
      beamMatrix N + (meshStep a b N ^ 4 * K / 2) • (1 : Matrix (Fin N) (Fin N) ℝ) := rfl

/-- The `k`-th eigenvalue of `aveShiftedMatrix a b K N`:
`λ_k(A + (h⁴ K / 2) I) = h⁴ K / 2 + 16 sin⁴(((k + 1) π) / (2(N + 1)))`. -/
noncomputable def aveShiftedEig (a b K : ℝ) (N : ℕ) (k : Fin N) : ℝ :=
  meshStep a b N ^ 4 * K / 2 + beamMatrixEig N k

/-- Definitional unfolding of `aveShiftedEig`. -/
theorem aveShiftedEig_def (a b K : ℝ) (N : ℕ) (k : Fin N) :
    aveShiftedEig a b K N k = meshStep a b N ^ 4 * K / 2 + beamMatrixEig N k := rfl

/-- **Exact DST-I spectral diagonalization of `aveShiftedMatrix`**:
`A + (h⁴ K / 2) I = Q_N * diagonal (aveShiftedEig a b K N) * Q_N`. -/
theorem aveShiftedMatrix_eq_dstOneMatrix_mul_diagonal (a b K : ℝ) (N : ℕ) :
    aveShiftedMatrix a b K N =
      Matrix.dstOneMatrix N * Matrix.diagonal (aveShiftedEig a b K N) * Matrix.dstOneMatrix N := by
  let c : ℝ := meshStep a b N ^ 4 * K / 2
  have hc : c • (1 : Matrix (Fin N) (Fin N) ℝ) =
      Matrix.dstOneMatrix N * Matrix.diagonal (fun _ ↦ c) * Matrix.dstOneMatrix N := by
    have hdiag : Matrix.diagonal (fun _ : Fin N ↦ c) = c • (1 : Matrix (Fin N) (Fin N) ℝ) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.dstOneMatrix_mul_self]
  change beamMatrix N + c • (1 : Matrix (Fin N) (Fin N) ℝ) = _
  rw [beamMatrix_eq_dstOneMatrix_mul_diagonal, hc, ← Matrix.add_mul, ← Matrix.mul_add]
  congr 2; ext i j
  by_cases hij : i = j
  · subst hij; simp [aveShiftedEig_def, c, add_comm]
  · simp [hij]

/-- `aveShiftedMatrix a b K N` is symmetric for all `a, b, K : ℝ` and `N : ℕ`. -/
theorem isSymm_aveShiftedMatrix (a b K : ℝ) (N : ℕ) : (aveShiftedMatrix a b K N).IsSymm := by
  rw [aveShiftedMatrix_eq_dstOneMatrix_mul_diagonal]; exact isSymm_dstOneMatrix_mul_diagonal N _

private lemma pow_four_nonneg (r : ℝ) : 0 ≤ r ^ 4 := by
  rw [show r ^ 4 = (r ^ 2) ^ 2 by ring]; exact sq_nonneg _

/-- Every eigenvalue `aveShiftedEig a b K N k` is strictly positive whenever `0 ≤ K`. -/
theorem aveShiftedEig_pos (a b : ℝ) {K : ℝ} (hK : 0 ≤ K) (N : ℕ) (k : Fin N) :
    0 < aveShiftedEig a b K N k := by
  rw [aveShiftedEig_def]
  have hshift : 0 ≤ meshStep a b N ^ 4 * K / 2 :=
    div_nonneg (mul_nonneg (pow_four_nonneg _) hK) zero_le_two
  linarith [beamMatrixEig_pos N k]

/-- `aveShiftedMatrix a b K N` is symmetric positive definite whenever `0 ≤ K`. -/
theorem posDef_aveShiftedMatrix (a b : ℝ) {K : ℝ} (hK : 0 ≤ K) (N : ℕ) :
    (aveShiftedMatrix a b K N).PosDef := by
  rw [aveShiftedMatrix_eq_dstOneMatrix_mul_diagonal]
  exact posDef_dstOneMatrix_mul_diagonal N (aveShiftedEig_pos a b hK N)

/-- `aveShiftedMatrix a b K N` is invertible (`IsUnit`) whenever `0 ≤ K`. -/
theorem isUnit_aveShiftedMatrix (a b : ℝ) {K : ℝ} (hK : 0 ≤ K) (N : ℕ) :
    IsUnit (aveShiftedMatrix a b K N) := by
  let B := Matrix.dstOneMatrix N * Matrix.diagonal (fun k ↦ (aveShiftedEig a b K N k)⁻¹) *
    Matrix.dstOneMatrix N
  have h1 : aveShiftedMatrix a b K N * B = 1 := by
    rw [aveShiftedMatrix_eq_dstOneMatrix_mul_diagonal]
    exact dstOneMatrix_mul_diagonal_mul_inv N fun k ↦ (aveShiftedEig_pos a b hK N k).ne'
  exact ⟨⟨aveShiftedMatrix a b K N, B, h1, mul_eq_one_comm.mp h1⟩, rfl⟩

/-- **Exact DST-I spectral formula for `(aveShiftedMatrix a b K N)⁻¹`** when `0 ≤ K`. -/
theorem aveShiftedMatrix_inv_eq_dstOneMatrix_mul_diagonal (a b : ℝ) {K : ℝ} (hK : 0 ≤ K) (N : ℕ) :
    (aveShiftedMatrix a b K N)⁻¹ =
      Matrix.dstOneMatrix N * Matrix.diagonal (fun k ↦ (aveShiftedEig a b K N k)⁻¹) *
        Matrix.dstOneMatrix N := by
  refine Matrix.inv_eq_right_inv ?_
  rw [aveShiftedMatrix_eq_dstOneMatrix_mul_diagonal]
  exact dstOneMatrix_mul_diagonal_mul_inv N fun k ↦ (aveShiftedEig_pos a b hK N k).ne'

/-- Right-inverse cancellation for `aveShiftedMatrix a b K N` when `0 ≤ K`. -/
theorem aveShiftedMatrix_mul_inv (a b : ℝ) {K : ℝ} (hK : 0 ≤ K) (N : ℕ) :
    aveShiftedMatrix a b K N * (aveShiftedMatrix a b K N)⁻¹ = 1 := by
  rw [aveShiftedMatrix_inv_eq_dstOneMatrix_mul_diagonal a b hK N,
    aveShiftedMatrix_eq_dstOneMatrix_mul_diagonal]
  exact dstOneMatrix_mul_diagonal_mul_inv N fun k ↦ (aveShiftedEig_pos a b hK N k).ne'

/-- Left-inverse cancellation for `aveShiftedMatrix a b K N` when `0 ≤ K`. -/
theorem aveShiftedMatrix_inv_mul (a b : ℝ) {K : ℝ} (hK : 0 ≤ K) (N : ℕ) :
    (aveShiftedMatrix a b K N)⁻¹ * aveShiftedMatrix a b K N = 1 :=
  mul_eq_one_comm.mp (aveShiftedMatrix_mul_inv a b hK N)

/-- `(aveShiftedMatrix a b K N)⁻¹` is symmetric positive definite when `0 ≤ K`. -/
theorem posDef_aveShiftedMatrix_inv (a b : ℝ) {K : ℝ} (hK : 0 ≤ K) (N : ℕ) :
    (aveShiftedMatrix a b K N)⁻¹.PosDef := by
  rw [aveShiftedMatrix_inv_eq_dstOneMatrix_mul_diagonal a b hK N]
  exact posDef_dstOneMatrix_mul_diagonal N fun k ↦ inv_pos.mpr (aveShiftedEig_pos a b hK N k)

/-- **Jordan's inequality on `[0, 1]`**: `x ≤ sin(π x / 2)` for every `x ∈ [0, 1]`. -/
theorem le_sin_pi_mul_div_two {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    x ≤ Real.sin (Real.pi * x / 2) := by
  rw [show Real.pi * x / 2 = Real.pi / 2 * x by ring]; exact Real.le_sin_mul hx.1 hx.2

/-- Lower bound `16 / (N + 1)⁴ ≤ λ_k(A)` on every eigenvalue of `beamMatrix N`. -/
theorem sixteen_div_pow_four_le_beamMatrixEig (N : ℕ) (k : Fin N) :
    16 / ((N : ℝ) + 1) ^ 4 ≤ beamMatrixEig N k := by
  rw [beamMatrixEig_def]
  let x : ℝ := ((k.1 : ℝ) + 1) / ((N : ℝ) + 1)
  have hx_mem : x ∈ Set.Icc 0 1 := ⟨by dsimp [x]; positivity,
    (div_le_one (by positivity)).mpr (by exact_mod_cast le_of_lt (Nat.succ_lt_succ k.isLt))⟩
  have h1_le_x : 1 / ((N : ℝ) + 1) ≤ x :=
    div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) k.1]) (by positivity)
  have harg : ((k.1 + 1 : ℝ) * Real.pi) / (2 * ((N : ℝ) + 1)) = Real.pi * x / 2 := by
    dsimp [x]; have : (N : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  have hsin :
      1 / ((N : ℝ) + 1) ≤ Real.sin (((k.1 + 1 : ℝ) * Real.pi) / (2 * ((N : ℝ) + 1))) := by
    rw [harg]; exact h1_le_x.trans (le_sin_pi_mul_div_two hx_mem)
  have hlhs : 16 / ((N : ℝ) + 1) ^ 4 = 16 * (1 / ((N : ℝ) + 1)) ^ 4 := by rw [one_div_pow]; ring
  rw [hlhs]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsin 4) (by norm_num)

/-- Mesh-independent contraction factor `C = (b - a)⁴ K / ((b - a)⁴ K + 32)` for the
piecewise-linear contact AVE fixed-point iteration. -/
noncomputable def aveContractionFactor (a b K : ℝ) : ℝ :=
  (b - a) ^ 4 * K / ((b - a) ^ 4 * K + 32)

/-- Definitional unfolding of `aveContractionFactor`. -/
theorem aveContractionFactor_def (a b K : ℝ) :
    aveContractionFactor a b K = (b - a) ^ 4 * K / ((b - a) ^ 4 * K + 32) := rfl

/-- Nonnegativity of `aveContractionFactor a b K` for `0 ≤ K`. -/
theorem aveContractionFactor_nonneg (a b : ℝ) {K : ℝ} (hK : 0 ≤ K) :
    0 ≤ aveContractionFactor a b K := by
  rw [aveContractionFactor_def]
  have hnum : 0 ≤ (b - a) ^ 4 * K := mul_nonneg (pow_four_nonneg _) hK
  positivity

/-- Strict contraction inequality `aveContractionFactor a b K < 1` for `0 ≤ K`. -/
theorem aveContractionFactor_lt_one (a b : ℝ) {K : ℝ} (hK : 0 ≤ K) :
    aveContractionFactor a b K < 1 := by
  rw [aveContractionFactor_def]
  have hnum : 0 ≤ (b - a) ^ 4 * K := mul_nonneg (pow_four_nonneg _) hK
  rw [div_lt_one (by linarith)]; linarith

/-- Exact algebraic complement `1 - C = 32 / ((b - a)⁴ K + 32)` whenever `(b - a)⁴ K + 32 ≠ 0`
(in particular for all `0 ≤ K`). -/
theorem one_sub_aveContractionFactor_eq_of_ne_zero {a b K : ℝ}
    (hden : (b - a) ^ 4 * K + 32 ≠ 0) :
    1 - aveContractionFactor a b K = 32 / ((b - a) ^ 4 * K + 32) := by
  rw [aveContractionFactor_def]; field_simp; ring

/-- Exact algebraic complement `1 - C = 32 / ((b - a)⁴ K + 32)` for `0 ≤ K`. -/
theorem one_sub_aveContractionFactor_eq (a b : ℝ) {K : ℝ} (hK : 0 ≤ K) :
    1 - aveContractionFactor a b K = 32 / ((b - a) ^ 4 * K + 32) := by
  have hnum : 0 ≤ (b - a) ^ 4 * K := mul_nonneg (pow_four_nonneg _) hK
  exact one_sub_aveContractionFactor_eq_of_ne_zero (by linarith)

/-- Strict positivity `0 < 1 - aveContractionFactor a b K` for `0 ≤ K`. -/
theorem one_sub_aveContractionFactor_pos (a b : ℝ) {K : ℝ} (hK : 0 ≤ K) :
    0 < 1 - aveContractionFactor a b K :=
  sub_pos.mpr (aveContractionFactor_lt_one a b hK)

/-- The orthonormal DST-I matrix `Matrix.dstOneMatrix N` preserves the Euclidean norm on
`EuclideanSpace ℝ (Fin N)`. -/
theorem norm_toEuclideanLin_dstOneMatrix (N : ℕ) (X : EuclideanSpace ℝ (Fin N)) :
    ‖Matrix.toEuclideanLin (Matrix.dstOneMatrix N) X‖ = ‖X‖ := by
  have hdot : ∀ v : Fin N → ℝ, ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin N))‖ ^ 2 =
      dotProduct v v := fun v ↦ by
    rw [EuclideanSpace.norm_sq_eq, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  change ‖(WithLp.toLp 2 (Matrix.dstOneMatrix N *ᵥ X.ofLp) : EuclideanSpace ℝ (Fin N))‖ ^ 2 =
    ‖(WithLp.toLp 2 X.ofLp : EuclideanSpace ℝ (Fin N))‖ ^ 2
  rw [hdot, (Matrix.isSymm_dstOneMatrix N).dotProduct_mulVec_comm, Matrix.mulVec_mulVec,
    Matrix.dstOneMatrix_mul_self, Matrix.one_mulVec, hdot]

/-- Euclidean vector-norm bound for any DST-I diagonalized matrix `M = Q_N * diagonal d * Q_N`:
if `|d k| ≤ μ` with `0 ≤ μ`, then `‖M X‖₂ ≤ μ ‖X‖₂` for every `X : EuclideanSpace ℝ (Fin N)`. -/
theorem norm_toEuclideanLin_le_of_dstOneMatrix_diag {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    {d : Fin N → ℝ} {μ : ℝ}
    (hM : M = Matrix.dstOneMatrix N * Matrix.diagonal d * Matrix.dstOneMatrix N)
    (hμ : 0 ≤ μ) (hd : ∀ k : Fin N, |d k| ≤ μ) (X : EuclideanSpace ℝ (Fin N)) :
    ‖Matrix.toEuclideanLin M X‖ ≤ μ * ‖X‖ := by
  have hdiag : ∀ Y : EuclideanSpace ℝ (Fin N),
      ‖Matrix.toEuclideanLin (Matrix.diagonal d) Y‖ ≤ μ * ‖Y‖ := fun Y ↦ by
    refine le_of_sq_le_sq ?_ (mul_nonneg hμ (norm_nonneg _))
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have happ : (Matrix.toEuclideanLin (Matrix.diagonal d) Y).ofLp k = d k * Y.ofLp k := by
      change (Matrix.diagonal d *ᵥ Y.ofLp) k = d k * Y.ofLp k; rw [Matrix.mulVec_diagonal]
    rw [happ, Real.norm_eq_abs, abs_mul, mul_pow, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hd k) 2) (sq_nonneg _)
  have hcomp : Matrix.toEuclideanLin M X = Matrix.toEuclideanLin (Matrix.dstOneMatrix N)
      (Matrix.toEuclideanLin (Matrix.diagonal d)
        (Matrix.toEuclideanLin (Matrix.dstOneMatrix N) X)) := by
    rw [hM]; ext i
    change ((Matrix.dstOneMatrix N * Matrix.diagonal d * Matrix.dstOneMatrix N) *ᵥ X.ofLp) i =
      (Matrix.dstOneMatrix N *ᵥ (Matrix.diagonal d *ᵥ (Matrix.dstOneMatrix N *ᵥ X.ofLp))) i
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hcomp, norm_toEuclideanLin_dstOneMatrix]
  exact (hdiag _).trans (by rw [norm_toEuclideanLin_dstOneMatrix])

/-- Euclidean operator-norm bound `‖Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) M‖ ≤ μ` for any
DST-I diagonalized matrix `M = Q_N * diagonal d * Q_N` whose diagonal entries satisfy `|d k| ≤ μ`
with `0 ≤ μ`. -/
theorem norm_toEuclideanCLM_le_of_dstOneMatrix_diag {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    {d : Fin N → ℝ} {μ : ℝ}
    (hM : M = Matrix.dstOneMatrix N * Matrix.diagonal d * Matrix.dstOneMatrix N)
    (hμ : 0 ≤ μ) (hd : ∀ k : Fin N, |d k| ≤ μ) :
    ‖Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) M‖ ≤ μ :=
  ContinuousLinearMap.opNorm_le_bound (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) M) hμ
    (norm_toEuclideanLin_le_of_dstOneMatrix_diag hM hμ hd)

/-- Euclidean operator-norm bound on `(Matrix.toEuclideanLin M).toContinuousLinearMap` for any
DST-I diagonalized matrix `M = Q_N * diagonal d * Q_N`. -/
theorem norm_toEuclideanLin_opNorm_le_of_dstOneMatrix_diag {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    {d : Fin N → ℝ} {μ : ℝ}
    (hM : M = Matrix.dstOneMatrix N * Matrix.diagonal d * Matrix.dstOneMatrix N)
    (hμ : 0 ≤ μ) (hd : ∀ k : Fin N, |d k| ≤ μ) :
    ‖(Matrix.toEuclideanLin M).toContinuousLinearMap‖ ≤ μ :=
  ContinuousLinearMap.opNorm_le_bound _ hμ (norm_toEuclideanLin_le_of_dstOneMatrix_diag hM hμ hd)

private lemma smul_aveShiftedEig_inv_le (a b : ℝ) {K : ℝ} (hK : 0 ≤ K) (N : ℕ) (k : Fin N) :
    |(meshStep a b N ^ 4 * K / 2) * (aveShiftedEig a b K N k)⁻¹| ≤ aveContractionFactor a b K := by
  let α : ℝ := meshStep a b N ^ 4 * K / 2
  let β : ℝ := beamMatrixEig N k
  have hα : 0 ≤ α := div_nonneg (mul_nonneg (pow_four_nonneg _) hK) zero_le_two
  have heig_pos : 0 < aveShiftedEig a b K N k := aveShiftedEig_pos a b hK N k
  have hba4 : 0 ≤ (b - a) ^ 4 := pow_four_nonneg _
  rw [abs_of_nonneg (mul_nonneg hα (inv_nonneg.mpr heig_pos.le)), ← div_eq_mul_inv,
    aveContractionFactor_def, div_le_div_iff₀ heig_pos (by nlinarith)]
  have h32α : 32 * α = (b - a) ^ 4 * K * (16 / ((N : ℝ) + 1) ^ 4) := by
    dsimp [α]; rw [meshStep_def]; have : (N : ℝ) + 1 ≠ 0 := by positivity
    field_simp; ring
  have hmul : (b - a) ^ 4 * K * (16 / ((N : ℝ) + 1) ^ 4) ≤ (b - a) ^ 4 * K * β :=
    mul_le_mul_of_nonneg_left (sixteen_div_pow_four_le_beamMatrixEig N k) (mul_nonneg hba4 hK)
  have heig_eq : aveShiftedEig a b K N k = α + β := rfl
  rw [heig_eq]; linarith

/-- Applied Euclidean vector-norm bound for the scaled shifted AVE resolvent:
`‖((h⁴ K / 2) (A + (h⁴ K / 2) I)⁻¹) X‖₂ ≤ C ‖X‖₂` for all `0 ≤ K` and `N : ℕ`. -/
theorem norm_smul_aveShiftedMatrix_inv_toEuclideanLin_apply_le (a b : ℝ) {K : ℝ} (hK : 0 ≤ K)
    (N : ℕ) (X : EuclideanSpace ℝ (Fin N)) :
    ‖Matrix.toEuclideanLin ((meshStep a b N ^ 4 * K / 2) • (aveShiftedMatrix a b K N)⁻¹) X‖ ≤
      aveContractionFactor a b K * ‖X‖ := by
  have hdiag : (meshStep a b N ^ 4 * K / 2) • (aveShiftedMatrix a b K N)⁻¹ =
      Matrix.dstOneMatrix N *
        Matrix.diagonal (fun k ↦ (meshStep a b N ^ 4 * K / 2) * (aveShiftedEig a b K N k)⁻¹) *
        Matrix.dstOneMatrix N := by
    rw [aveShiftedMatrix_inv_eq_dstOneMatrix_mul_diagonal a b hK N, ← smul_mul_assoc,
      ← mul_smul_comm, ← Matrix.diagonal_smul]; rfl
  exact norm_toEuclideanLin_le_of_dstOneMatrix_diag hdiag (aveContractionFactor_nonneg a b hK)
    (smul_aveShiftedEig_inv_le a b hK N) X

/-- Euclidean `ContinuousLinearMap` operator-norm bound
`‖(h⁴ K / 2) (A + (h⁴ K / 2) I)⁻¹‖₂ ≤ aveContractionFactor a b K` for `0 ≤ K`. -/
theorem norm_smul_aveShiftedMatrix_inv_toEuclideanCLM_le (a b : ℝ) {K : ℝ} (hK : 0 ≤ K) (N : ℕ) :
    ‖Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ)
      ((meshStep a b N ^ 4 * K / 2) • (aveShiftedMatrix a b K N)⁻¹)‖ ≤
      aveContractionFactor a b K :=
  ContinuousLinearMap.opNorm_le_bound _ (aveContractionFactor_nonneg a b hK)
    (norm_smul_aveShiftedMatrix_inv_toEuclideanLin_apply_le a b hK N)

/-- Strict Euclidean operator-norm contraction bound
`‖(h⁴ K / 2) (A + (h⁴ K / 2) I)⁻¹‖₂ < 1` for `0 ≤ K`. -/
theorem norm_smul_aveShiftedMatrix_inv_toEuclideanCLM_lt_one (a b : ℝ) {K : ℝ} (hK : 0 ≤ K)
    (N : ℕ) :
    ‖Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ)
      ((meshStep a b N ^ 4 * K / 2) • (aveShiftedMatrix a b K N)⁻¹)‖ < 1 :=
  (norm_smul_aveShiftedMatrix_inv_toEuclideanCLM_le a b hK N).trans_lt
    (aveContractionFactor_lt_one a b hK)

/-- Euclidean operator-norm bound on `(Matrix.toEuclideanLin _).toContinuousLinearMap` for the
scaled shifted AVE resolvent:
`‖(h⁴ K / 2) (A + (h⁴ K / 2) I)⁻¹‖₂ ≤ aveContractionFactor a b K`. -/
theorem norm_smul_aveShiftedMatrix_inv_toEuclideanLin_le (a b : ℝ) {K : ℝ} (hK : 0 ≤ K) (N : ℕ) :
    ‖(Matrix.toEuclideanLin
      ((meshStep a b N ^ 4 * K / 2) • (aveShiftedMatrix a b K N)⁻¹)).toContinuousLinearMap‖ ≤
      aveContractionFactor a b K :=
  ContinuousLinearMap.opNorm_le_bound _ (aveContractionFactor_nonneg a b hK)
    (norm_smul_aveShiftedMatrix_inv_toEuclideanLin_apply_le a b hK N)

private lemma aveShiftedEig_inv_le {a b K : ℝ} (hab : a < b) (hK : 0 ≤ K) (N : ℕ) (k : Fin N) :
    |(aveShiftedEig a b K N k)⁻¹| ≤
      2 * (b - a) ^ 4 / (((b - a) ^ 4 * K + 32) * meshStep a b N ^ 4) := by
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hh_pos : 0 < meshStep a b N := meshStep_pos hab N
  have heig_pos : 0 < aveShiftedEig a b K N k := aveShiftedEig_pos a b hK N k
  rw [abs_of_nonneg (inv_nonneg.mpr heig_pos.le)]
  have h16 : 16 * meshStep a b N ^ 4 / (b - a) ^ 4 = 16 / ((N : ℝ) + 1) ^ 4 := by
    rw [meshStep_def]; have : b - a ≠ 0 := hba_pos.ne'; have : (N : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  have hlow : (((b - a) ^ 4 * K + 32) * meshStep a b N ^ 4) / (2 * (b - a) ^ 4) ≤
      aveShiftedEig a b K N k := by
    have hsplit : (((b - a) ^ 4 * K + 32) * meshStep a b N ^ 4) / (2 * (b - a) ^ 4) =
        meshStep a b N ^ 4 * K / 2 + 16 * meshStep a b N ^ 4 / (b - a) ^ 4 := by
      have : b - a ≠ 0 := hba_pos.ne'; field_simp; ring
    rw [hsplit, h16, aveShiftedEig_def]
    exact add_le_add_right (sixteen_div_pow_four_le_beamMatrixEig N k) _
  simpa only [inv_div] using inv_anti₀ (by positivity) hlow

/-- Applied Euclidean vector-norm bound for the unscaled shifted AVE resolvent when `a < b` and
`0 ≤ K` (including `K = 0`):
`‖(A + (h⁴ K / 2) I)⁻¹ X‖₂ ≤ (2 (b - a)⁴ / (((b - a)⁴ K + 32) h⁴)) ‖X‖₂`. -/
theorem norm_aveShiftedMatrix_inv_toEuclideanLin_apply_le {a b K : ℝ} (hab : a < b) (hK : 0 ≤ K)
    (N : ℕ) (X : EuclideanSpace ℝ (Fin N)) :
    ‖Matrix.toEuclideanLin (aveShiftedMatrix a b K N)⁻¹ X‖ ≤
      2 * (b - a) ^ 4 / (((b - a) ^ 4 * K + 32) * meshStep a b N ^ 4) * ‖X‖ := by
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hh_pos : 0 < meshStep a b N := meshStep_pos hab N
  exact norm_toEuclideanLin_le_of_dstOneMatrix_diag
    (aveShiftedMatrix_inv_eq_dstOneMatrix_mul_diagonal a b hK N) (by positivity)
    (aveShiftedEig_inv_le hab hK N) X

/-- Euclidean `ContinuousLinearMap` operator-norm bound for `(aveShiftedMatrix a b K N)⁻¹` when
`a < b` and `0 ≤ K` (including `K = 0`):
`‖(A + (h⁴ K / 2) I)⁻¹‖₂ ≤ 2 (b - a)⁴ / (((b - a)⁴ K + 32) h⁴)`. -/
theorem norm_aveShiftedMatrix_inv_toEuclideanCLM_le {a b K : ℝ} (hab : a < b) (hK : 0 ≤ K)
    (N : ℕ) :
    ‖Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) (aveShiftedMatrix a b K N)⁻¹‖ ≤
      2 * (b - a) ^ 4 / (((b - a) ^ 4 * K + 32) * meshStep a b N ^ 4) := by
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hh_pos : 0 < meshStep a b N := meshStep_pos hab N
  exact ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    (norm_aveShiftedMatrix_inv_toEuclideanLin_apply_le hab hK N)

/-- Euclidean operator-norm bound on `(Matrix.toEuclideanLin _).toContinuousLinearMap` for
`(aveShiftedMatrix a b K N)⁻¹` when `a < b` and `0 ≤ K` (including `K = 0`):
`‖(A + (h⁴ K / 2) I)⁻¹‖₂ ≤ 2 (b - a)⁴ / (((b - a)⁴ K + 32) h⁴)`. -/
theorem norm_aveShiftedMatrix_inv_toEuclideanLin_le {a b K : ℝ} (hab : a < b) (hK : 0 ≤ K)
    (N : ℕ) :
    ‖(Matrix.toEuclideanLin (aveShiftedMatrix a b K N)⁻¹).toContinuousLinearMap‖ ≤
      2 * (b - a) ^ 4 / (((b - a) ^ 4 * K + 32) * meshStep a b N ^ 4) := by
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hh_pos : 0 < meshStep a b N := meshStep_pos hab N
  exact ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    (norm_aveShiftedMatrix_inv_toEuclideanLin_apply_le hab hK N)

end Papers.arxiv_2307_02597
