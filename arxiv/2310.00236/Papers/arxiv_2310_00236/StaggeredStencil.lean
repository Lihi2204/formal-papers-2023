module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longfei Gao, Kevin Harms, "Half precision
   wave simulation", arXiv:2310.00236, https://arxiv.org/abs/2310.00236. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.StaggeredFourthOrder
public import PaperLib.NumericalAnalysis.FloatingPoint.IEEEFormat
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fourth-Order Staggered Stencil, 2D Periodic Operators, and Half-Precision Distortion

This module formalizes the spatial finite-difference discretization of the 2D acoustic wave system
and the half-precision operator quantization analysis from Longfei Gao and Kevin Harms,
*Half precision wave simulation* (`arXiv:2310.00236`), under standard Lean axioms:

1. **Fourth-order staggered stencil (`paperStencilWeights`, `paperStaggeredStencil`)**:
   the canonical weights `[1/24, -9/8, 9/8, -1/24]` at half-cell offsets `x - 3h/2`, `x - h/2`,
   `x + h/2`, `x + 3h/2`; equivalence with `Matrix.staggered4Stencil`
   (`paperStaggeredStencil_eq_matrix`), constant annihilation (`paperStaggeredStencil_const`),
   affine and cubic polynomial exactness (`paperStaggeredStencil_affine`,
   `paperStaggeredStencil_cubic`), fourth-order Taylor truncation bound
   `(3 / 512) * M₅ * h^4` on `C⁵` functions (`abs_paperStaggeredStencil_sub_deriv_le`), and the
   degree-5 leading error witness `-(9 / 16) * h^4` (`paperStaggeredStencil_pow_five_witness`).
2. **2D periodic staggered operators on `ZMod Nx × ZMod Ny`**:
   explicit periodic stencil wraparound formulas in terms of `paperStencilWeights`
   (`periodic2D_staggered4DiffPlusX_mulVec`, `periodic2D_staggered4DiffPlusY_mulVec`,
   `periodic2D_staggered4DiffMinusX_mulVec`, `periodic2D_staggered4DiffMinusY_mulVec`), explicit
   boundary wraparound formulas at `0` and `N - 1` (`periodic2D_staggered4DiffPlusX_boundary_wrap`,
   `periodic2D_staggered4DiffMinusX_boundary_wrap`, `periodic2D_staggered4DiffPlusY_boundary_wrap`,
   `periodic2D_staggered4DiffMinusY_boundary_wrap`), skew-adjointness `D⁻ = -(D⁺)ᵀ`
   (`periodic2D_skew_adjoint`), discrete summation-by-parts and semi-discrete acoustic energy
   balance (`periodic2D_staggered4DiffX_summation_by_parts`,
   `periodic2D_staggered4DiffY_summation_by_parts`, `acoustic_semidiscrete_energy_balance`), full
   pairwise commutativity (`periodic2D_pairwise_comm`), sharp $\ell^2$ norm bounds
   `∑ p, (D *ᵥ u) p ^ 2 ≤ (7 / 3 * |h⁻¹|) ^ 2 * ∑ p, u p ^ 2` (`periodic2D_l2_norm_bounds`),
   saturation witness (`periodic2D_l2_sharp_witness`), and the 600 × 600 baseline grid bound
   (`baselineGrid_l2_norm_bound`).
3. **Half-precision (`fp16`) operator quantization analysis**:
   non-representability of `1 / 24` in any binary floating-point grid
   (`not_isBinaryFloat_one_div_twentyFour`), exact representability of `9 / 8` in `binary16`
   (`isFiniteBinaryFloat_binary16_nine_div_eight`), the general 4-point stencil
   `quantizedStaggeredStencil`, the `binary16`-quantized weights `fp16StencilWeights` evaluating to
   `[1365 / 32768, -(9 / 8), 9 / 8, -(1365 / 32768)]`, membership of every quantized weight in
   `IsFiniteBinaryFloat binary16Format`, preservation of constant annihilation
   (`fp16Stencil_const_eq_zero`), and permanent loss of linear polynomial exactness
   (`fp16Stencil_affine`, `fp16Stencil_linear_error`): for every `h ≠ 0` and `x : ℝ`,
   `quantizedStaggeredStencil fp16StencilWeights id h x = 32769 / 32768`, yielding a constant
   `O(1)` error `1 / 32768 ≠ 0` that does not vanish as `h → 0`.

## Main declarations

- `Papers.arxiv_2310_00236.paperStencilWeights`,
  `Papers.arxiv_2310_00236.paperStaggeredStencil`,
  `Papers.arxiv_2310_00236.paperStaggeredStencil_eq_matrix`,
  `Papers.arxiv_2310_00236.paperStaggeredStencil_affine`,
  `Papers.arxiv_2310_00236.paperStaggeredStencil_cubic`,
  `Papers.arxiv_2310_00236.abs_paperStaggeredStencil_sub_deriv_le`,
  `Papers.arxiv_2310_00236.paperStaggeredStencil_pow_five_witness`.
- `Papers.arxiv_2310_00236.periodic2D_staggered4DiffPlusX_mulVec`,
  `Papers.arxiv_2310_00236.periodic2D_staggered4DiffPlusY_mulVec`,
  `Papers.arxiv_2310_00236.periodic2D_staggered4DiffMinusX_mulVec`,
  `Papers.arxiv_2310_00236.periodic2D_staggered4DiffMinusY_mulVec`,
  `Papers.arxiv_2310_00236.periodic2D_staggered4DiffPlusX_boundary_wrap`,
  `Papers.arxiv_2310_00236.periodic2D_staggered4DiffMinusX_boundary_wrap`,
  `Papers.arxiv_2310_00236.periodic2D_staggered4DiffPlusY_boundary_wrap`,
  `Papers.arxiv_2310_00236.periodic2D_staggered4DiffMinusY_boundary_wrap`,
  `Papers.arxiv_2310_00236.periodic2D_skew_adjoint`,
  `Papers.arxiv_2310_00236.periodic2D_staggered4DiffX_summation_by_parts`,
  `Papers.arxiv_2310_00236.periodic2D_staggered4DiffY_summation_by_parts`,
  `Papers.arxiv_2310_00236.acoustic_semidiscrete_energy_balance`,
  `Papers.arxiv_2310_00236.periodic2D_pairwise_comm`,
  `Papers.arxiv_2310_00236.periodic2D_l2_norm_bounds`,
  `Papers.arxiv_2310_00236.periodic2D_l2_sharp_witness`,
  `Papers.arxiv_2310_00236.baselineGrid_l2_norm_bound`.
- `Papers.arxiv_2310_00236.not_isBinaryFloat_one_div_twentyFour`,
  `Papers.arxiv_2310_00236.isFiniteBinaryFloat_binary16_nine_div_eight`,
  `Papers.arxiv_2310_00236.quantizedStaggeredStencil`,
  `Papers.arxiv_2310_00236.fp16StencilWeights`,
  `Papers.arxiv_2310_00236.isFiniteBinaryFloat_binary16_fp16StencilWeights`,
  `Papers.arxiv_2310_00236.fp16Stencil_const_eq_zero`,
  `Papers.arxiv_2310_00236.fp16Stencil_affine`,
  `Papers.arxiv_2310_00236.fp16Stencil_linear_error`.

## Source correspondence

- `main.tex`, Section 3 (Problem description, lines 404–414,
  434–446) and Section 5 (Discussions, Operator paragraph, lines 1004–1011).

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2310_00236

open PaperLib

/-! ### 1. Fourth-Order Staggered Stencil `[1/24, -9/8, 9/8, -1/24]` -/

section StaggeredStencil

/-- Fourth-order staggered finite-difference stencil weights
`[1/24, -9/8, 9/8, -1/24]`. -/
noncomputable def paperStencilWeights : Fin 4 → ℝ :=
  ![1 / 24, -(9 / 8), 9 / 8, -(1 / 24)]

/-- Definitional expansion of `paperStencilWeights`. -/
theorem paperStencilWeights_def :
    paperStencilWeights = ![1 / 24, -(9 / 8), 9 / 8, -(1 / 24)] := rfl

/-- Zeroth weight of the fourth-order staggered stencil: `1 / 24`. -/
@[simp, grind =]
theorem paperStencilWeights_zero : paperStencilWeights 0 = 1 / 24 := by
  simp [paperStencilWeights_def]

/-- First weight of the fourth-order staggered stencil: `-(9 / 8)`. -/
@[simp, grind =]
theorem paperStencilWeights_one : paperStencilWeights 1 = -(9 / 8) := by
  simp [paperStencilWeights_def]

/-- Second weight of the fourth-order staggered stencil: `9 / 8`. -/
@[simp, grind =]
theorem paperStencilWeights_two : paperStencilWeights 2 = 9 / 8 := by
  simp [paperStencilWeights_def]

/-- Third weight of the fourth-order staggered stencil: `-(1 / 24)`. -/
@[simp, grind =]
theorem paperStencilWeights_three : paperStencilWeights 3 = -(1 / 24) := by
  simp [paperStencilWeights_def]

/-- The staggered fourth-order stencil weights sum to zero. -/
theorem paperStencilWeights_sum : ∑ k : Fin 4, paperStencilWeights k = 0 := by
  rw [Fin.sum_univ_four, paperStencilWeights_zero, paperStencilWeights_one,
    paperStencilWeights_two, paperStencilWeights_three]
  ring

/-- The $\ell^1$ sum of `paperStencilWeights` equals `7 / 3`. -/
theorem paperStencilWeights_abs_sum : ∑ k : Fin 4, |paperStencilWeights k| = 7 / 3 := by
  rw [Fin.sum_univ_four, paperStencilWeights_zero, paperStencilWeights_one,
    paperStencilWeights_two, paperStencilWeights_three]
  norm_num

/-- Fourth-order staggered finite-difference stencil formed from `paperStencilWeights`
with grid spacing `h` evaluated at `x`. -/
noncomputable def paperStaggeredStencil (f : ℝ → ℝ) (h x : ℝ) : ℝ :=
  h⁻¹ * (paperStencilWeights 0 * f (x - 3 * h / 2) +
    paperStencilWeights 1 * f (x - h / 2) +
    paperStencilWeights 2 * f (x + h / 2) +
    paperStencilWeights 3 * f (x + 3 * h / 2))

/-- Definitional expansion of `paperStaggeredStencil`. -/
theorem paperStaggeredStencil_def (f : ℝ → ℝ) (h x : ℝ) :
    paperStaggeredStencil f h x =
      h⁻¹ * (paperStencilWeights 0 * f (x - 3 * h / 2) +
        paperStencilWeights 1 * f (x - h / 2) +
        paperStencilWeights 2 * f (x + h / 2) +
        paperStencilWeights 3 * f (x + 3 * h / 2)) := rfl

/-- Exact identification of `paperStaggeredStencil` with `Matrix.staggered4Stencil`. -/
theorem paperStaggeredStencil_eq_matrix (f : ℝ → ℝ) (h x : ℝ) :
    paperStaggeredStencil f h x = Matrix.staggered4Stencil f h x := by
  rw [paperStaggeredStencil_def, Matrix.staggered4Stencil_def, paperStencilWeights_zero,
    paperStencilWeights_one, paperStencilWeights_two, paperStencilWeights_three]
  ring

/-- `paperStaggeredStencil` annihilates constant functions. -/
@[simp]
theorem paperStaggeredStencil_const (c h x : ℝ) :
    paperStaggeredStencil (fun _ ↦ c) h x = 0 := by
  rw [paperStaggeredStencil_eq_matrix, Matrix.staggered4Stencil_const]

/-- `paperStaggeredStencil` is exact on affine functions `t ↦ a * t + b` for `h ≠ 0`. -/
theorem paperStaggeredStencil_affine {a b h x : ℝ} (hh : h ≠ 0) :
    paperStaggeredStencil (fun t ↦ a * t + b) h x = a := by
  rw [paperStaggeredStencil_eq_matrix]
  exact Matrix.staggered4Stencil_affine hh

/-- `paperStaggeredStencil` is exact on cubic polynomials
`t ↦ a * t ^ 3 + b * t ^ 2 + c * t + d` for `h ≠ 0`. -/
theorem paperStaggeredStencil_cubic {a b c d h x : ℝ} (hh : h ≠ 0) :
    paperStaggeredStencil (fun t ↦ a * t ^ 3 + b * t ^ 2 + c * t + d) h x =
      3 * a * x ^ 2 + 2 * b * x + c := by
  rw [paperStaggeredStencil_eq_matrix]
  exact Matrix.staggered4Stencil_cubic hh

/-- Fourth-order Taylor consistency bound for `paperStaggeredStencil`:
for `0 < h` and `f` of class `C⁵` on `[x - 3h/2, x + 3h/2]` with `|f⁽⁵⁾| ≤ M₅`,
`|paperStaggeredStencil f h x - deriv f x| ≤ (3 / 512) * M₅ * h ^ 4`. -/
theorem abs_paperStaggeredStencil_sub_deriv_le {f : ℝ → ℝ} {h x M₅ : ℝ}
    (hh : 0 < h) (hf : ContDiffOn ℝ 5 f (Set.Icc (x - 3 * h / 2) (x + 3 * h / 2)))
    (hM : ∀ t ∈ Set.Icc (x - 3 * h / 2) (x + 3 * h / 2), |iteratedDeriv 5 f t| ≤ M₅) :
    |paperStaggeredStencil f h x - deriv f x| ≤ (3 / 512 : ℝ) * M₅ * h ^ 4 := by
  rw [paperStaggeredStencil_eq_matrix]
  exact Matrix.abs_staggered4Stencil_sub_deriv_le hh hf hM

/-- Sharp degree-5 leading error witness for `paperStaggeredStencil` on `t ↦ t ^ 5` at `x = 0`:
for `h ≠ 0`, the truncation error equals `-(9 / 16) * h ^ 4 ≠ 0`. -/
theorem paperStaggeredStencil_pow_five_witness {h : ℝ} (hh : h ≠ 0) :
    paperStaggeredStencil (fun t ↦ t ^ 5) h 0 - deriv (fun t ↦ t ^ 5) 0 =
      -(9 / 16 : ℝ) * h ^ 4 ∧
      paperStaggeredStencil (fun t ↦ t ^ 5) h 0 - deriv (fun t ↦ t ^ 5) 0 ≠ 0 := by
  rw [paperStaggeredStencil_eq_matrix]
  have hd0 : deriv (fun t : ℝ ↦ t ^ 5) 0 = 0 := by
    have hdrv := hasDerivAt_pow 5 (0 : ℝ)
    simp [hdrv.deriv]
  have hst : Matrix.staggered4Stencil (fun t ↦ t ^ 5) h 0 = -(9 / 16 : ℝ) * h ^ 4 := by
    rw [Matrix.staggered4Stencil_def]
    have hnum :
        (1 / 24 : ℝ) * (0 - 3 * h / 2) ^ 5 - (9 / 8 : ℝ) * (0 - h / 2) ^ 5 +
          (9 / 8 : ℝ) * (0 + h / 2) ^ 5 - (1 / 24 : ℝ) * (0 + 3 * h / 2) ^ 5 =
          (-(9 / 16 : ℝ) * h ^ 4) * h := by ring
    rw [hnum, mul_left_comm, inv_mul_cancel₀ hh, mul_one]
  rw [hd0, sub_zero, hst]
  exact ⟨rfl, mul_ne_zero (by norm_num) (pow_ne_zero 4 hh)⟩

end StaggeredStencil

/-! ### 2. 2D Periodic Staggered Operators on `ZMod Nx × ZMod Ny` -/

section Periodic2D

private lemma zmod_zero_sub_one (N : ℕ) [NeZero N] :
    (0 : ZMod N) - 1 = ((N - 1 : ℕ) : ZMod N) := by
  have hN : 1 ≤ N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hsum : (1 : ZMod N) + ((N - 1 : ℕ) : ZMod N) = 0 := by
    rw [← Nat.cast_one, ← Nat.cast_add, Nat.add_sub_of_le hN, ZMod.natCast_self]
  exact (eq_sub_of_add_eq' hsum).symm

private lemma zmod_zero_sub_two (N : ℕ) (hN : 2 ≤ N) :
    (0 : ZMod N) - 2 = ((N - 2 : ℕ) : ZMod N) := by
  have hsum : (2 : ZMod N) + ((N - 2 : ℕ) : ZMod N) = 0 := by
    rw [← Nat.cast_ofNat, ← Nat.cast_add, Nat.add_sub_of_le hN, ZMod.natCast_self]
  exact (eq_sub_of_add_eq' hsum).symm

private lemma zmod_pred_sub_one (N : ℕ) [NeZero N] (hN : 2 ≤ N) :
    ((N - 1 : ℕ) : ZMod N) - 1 = ((N - 2 : ℕ) : ZMod N) := by
  rw [← zmod_zero_sub_one N, sub_sub, show (1 : ZMod N) + 1 = 2 by ring, zmod_zero_sub_two N hN]

private lemma zmod_pred_sub_two (N : ℕ) [NeZero N] (hN : 3 ≤ N) :
    ((N - 1 : ℕ) : ZMod N) - 2 = ((N - 3 : ℕ) : ZMod N) := by
  have hsum : (3 : ZMod N) + ((N - 3 : ℕ) : ZMod N) = 0 := by
    rw [← Nat.cast_ofNat, ← Nat.cast_add, Nat.add_sub_of_le hN, ZMod.natCast_self]
  rw [← zmod_zero_sub_one N, sub_sub, show (1 : ZMod N) + 2 = 3 by ring]
  exact (eq_sub_of_add_eq' hsum).symm

private lemma zmod_pred_add_one (N : ℕ) [NeZero N] :
    ((N - 1 : ℕ) : ZMod N) + 1 = 0 := by
  rw [← zmod_zero_sub_one N, sub_add_cancel]

private lemma zmod_pred_add_two (N : ℕ) [NeZero N] :
    ((N - 1 : ℕ) : ZMod N) + 2 = 1 := by
  rw [← zmod_zero_sub_one N]
  ring

/-- Explicit periodic action of `Matrix.staggered4DiffPlusX` in terms of `paperStencilWeights`. -/
theorem periodic2D_staggered4DiffPlusX_mulVec (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (hx : ℝ)
    (u : ZMod Nx × ZMod Ny → ℝ) (i : ZMod Nx) (j : ZMod Ny) :
    (Matrix.staggered4DiffPlusX Nx Ny hx *ᵥ u) (i, j) =
      hx⁻¹ * (paperStencilWeights 0 * u (i - 1, j) +
        paperStencilWeights 1 * u (i, j) +
        paperStencilWeights 2 * u (i + 1, j) +
        paperStencilWeights 3 * u (i + 2, j)) := by
  rw [Matrix.staggered4DiffPlusX_mulVec, paperStencilWeights_zero, paperStencilWeights_one,
    paperStencilWeights_two, paperStencilWeights_three]
  ring

/-- Explicit periodic action of `Matrix.staggered4DiffPlusY` in terms of `paperStencilWeights`. -/
theorem periodic2D_staggered4DiffPlusY_mulVec (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (hy : ℝ)
    (u : ZMod Nx × ZMod Ny → ℝ) (i : ZMod Nx) (j : ZMod Ny) :
    (Matrix.staggered4DiffPlusY Nx Ny hy *ᵥ u) (i, j) =
      hy⁻¹ * (paperStencilWeights 0 * u (i, j - 1) +
        paperStencilWeights 1 * u (i, j) +
        paperStencilWeights 2 * u (i, j + 1) +
        paperStencilWeights 3 * u (i, j + 2)) := by
  rw [Matrix.staggered4DiffPlusY_mulVec, paperStencilWeights_zero, paperStencilWeights_one,
    paperStencilWeights_two, paperStencilWeights_three]
  ring

/-- Explicit periodic action of `Matrix.staggered4DiffMinusX` in terms of `paperStencilWeights`. -/
theorem periodic2D_staggered4DiffMinusX_mulVec (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (hx : ℝ)
    (u : ZMod Nx × ZMod Ny → ℝ) (i : ZMod Nx) (j : ZMod Ny) :
    (Matrix.staggered4DiffMinusX Nx Ny hx *ᵥ u) (i, j) =
      hx⁻¹ * (paperStencilWeights 0 * u (i - 2, j) +
        paperStencilWeights 1 * u (i - 1, j) +
        paperStencilWeights 2 * u (i, j) +
        paperStencilWeights 3 * u (i + 1, j)) := by
  rw [Matrix.staggered4DiffMinusX_mulVec, paperStencilWeights_zero, paperStencilWeights_one,
    paperStencilWeights_two, paperStencilWeights_three]
  ring

/-- Explicit periodic action of `Matrix.staggered4DiffMinusY` in terms of `paperStencilWeights`. -/
theorem periodic2D_staggered4DiffMinusY_mulVec (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (hy : ℝ)
    (u : ZMod Nx × ZMod Ny → ℝ) (i : ZMod Nx) (j : ZMod Ny) :
    (Matrix.staggered4DiffMinusY Nx Ny hy *ᵥ u) (i, j) =
      hy⁻¹ * (paperStencilWeights 0 * u (i, j - 2) +
        paperStencilWeights 1 * u (i, j - 1) +
        paperStencilWeights 2 * u (i, j) +
        paperStencilWeights 3 * u (i, j + 1)) := by
  rw [Matrix.staggered4DiffMinusY_mulVec, paperStencilWeights_zero, paperStencilWeights_one,
    paperStencilWeights_two, paperStencilWeights_three]
  ring

/-- Explicit periodic boundary wraparound for `Matrix.staggered4DiffPlusX` at the left edge `0`
and right edge `Nx - 1` (`2 ≤ Nx`). -/
theorem periodic2D_staggered4DiffPlusX_boundary_wrap (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    (hNx : 2 ≤ Nx) (hx : ℝ) (u : ZMod Nx × ZMod Ny → ℝ) (j : ZMod Ny) :
    (Matrix.staggered4DiffPlusX Nx Ny hx *ᵥ u) (0, j) =
      hx⁻¹ * (paperStencilWeights 0 * u (((Nx - 1 : ℕ) : ZMod Nx), j) +
        paperStencilWeights 1 * u (0, j) +
        paperStencilWeights 2 * u (1, j) +
        paperStencilWeights 3 * u (2, j)) ∧
    (Matrix.staggered4DiffPlusX Nx Ny hx *ᵥ u) (((Nx - 1 : ℕ) : ZMod Nx), j) =
      hx⁻¹ * (paperStencilWeights 0 * u (((Nx - 2 : ℕ) : ZMod Nx), j) +
        paperStencilWeights 1 * u (((Nx - 1 : ℕ) : ZMod Nx), j) +
        paperStencilWeights 2 * u (0, j) +
        paperStencilWeights 3 * u (1, j)) := by
  constructor
  · rw [periodic2D_staggered4DiffPlusX_mulVec, zmod_zero_sub_one, zero_add, zero_add]
  · rw [periodic2D_staggered4DiffPlusX_mulVec, zmod_pred_sub_one Nx hNx,
      zmod_pred_add_one, zmod_pred_add_two]

/-- Explicit periodic boundary wraparound for `Matrix.staggered4DiffMinusX` at the left edge `0`
and right edge `Nx - 1` (`3 ≤ Nx`). -/
theorem periodic2D_staggered4DiffMinusX_boundary_wrap (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    (hNx : 3 ≤ Nx) (hx : ℝ) (u : ZMod Nx × ZMod Ny → ℝ) (j : ZMod Ny) :
    (Matrix.staggered4DiffMinusX Nx Ny hx *ᵥ u) (0, j) =
      hx⁻¹ * (paperStencilWeights 0 * u (((Nx - 2 : ℕ) : ZMod Nx), j) +
        paperStencilWeights 1 * u (((Nx - 1 : ℕ) : ZMod Nx), j) +
        paperStencilWeights 2 * u (0, j) +
        paperStencilWeights 3 * u (1, j)) ∧
    (Matrix.staggered4DiffMinusX Nx Ny hx *ᵥ u) (((Nx - 1 : ℕ) : ZMod Nx), j) =
      hx⁻¹ * (paperStencilWeights 0 * u (((Nx - 3 : ℕ) : ZMod Nx), j) +
        paperStencilWeights 1 * u (((Nx - 2 : ℕ) : ZMod Nx), j) +
        paperStencilWeights 2 * u (((Nx - 1 : ℕ) : ZMod Nx), j) +
        paperStencilWeights 3 * u (0, j)) := by
  constructor
  · rw [periodic2D_staggered4DiffMinusX_mulVec, zmod_zero_sub_two Nx (by omega),
      zmod_zero_sub_one, zero_add]
  · rw [periodic2D_staggered4DiffMinusX_mulVec, zmod_pred_sub_two Nx hNx,
      zmod_pred_sub_one Nx (by omega), zmod_pred_add_one]

/-- Explicit periodic boundary wraparound for `Matrix.staggered4DiffPlusY` at the bottom edge `0`
and top edge `Ny - 1` (`2 ≤ Ny`). -/
theorem periodic2D_staggered4DiffPlusY_boundary_wrap (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    (hNy : 2 ≤ Ny) (hy : ℝ) (u : ZMod Nx × ZMod Ny → ℝ) (i : ZMod Nx) :
    (Matrix.staggered4DiffPlusY Nx Ny hy *ᵥ u) (i, 0) =
      hy⁻¹ * (paperStencilWeights 0 * u (i, ((Ny - 1 : ℕ) : ZMod Ny)) +
        paperStencilWeights 1 * u (i, 0) +
        paperStencilWeights 2 * u (i, 1) +
        paperStencilWeights 3 * u (i, 2)) ∧
    (Matrix.staggered4DiffPlusY Nx Ny hy *ᵥ u) (i, ((Ny - 1 : ℕ) : ZMod Ny)) =
      hy⁻¹ * (paperStencilWeights 0 * u (i, ((Ny - 2 : ℕ) : ZMod Ny)) +
        paperStencilWeights 1 * u (i, ((Ny - 1 : ℕ) : ZMod Ny)) +
        paperStencilWeights 2 * u (i, 0) +
        paperStencilWeights 3 * u (i, 1)) := by
  constructor
  · rw [periodic2D_staggered4DiffPlusY_mulVec, zmod_zero_sub_one, zero_add, zero_add]
  · rw [periodic2D_staggered4DiffPlusY_mulVec, zmod_pred_sub_one Ny hNy,
      zmod_pred_add_one, zmod_pred_add_two]

/-- Explicit periodic boundary wraparound for `Matrix.staggered4DiffMinusY` at the bottom edge `0`
and top edge `Ny - 1` (`3 ≤ Ny`). -/
theorem periodic2D_staggered4DiffMinusY_boundary_wrap (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    (hNy : 3 ≤ Ny) (hy : ℝ) (u : ZMod Nx × ZMod Ny → ℝ) (i : ZMod Nx) :
    (Matrix.staggered4DiffMinusY Nx Ny hy *ᵥ u) (i, 0) =
      hy⁻¹ * (paperStencilWeights 0 * u (i, ((Ny - 2 : ℕ) : ZMod Ny)) +
        paperStencilWeights 1 * u (i, ((Ny - 1 : ℕ) : ZMod Ny)) +
        paperStencilWeights 2 * u (i, 0) +
        paperStencilWeights 3 * u (i, 1)) ∧
    (Matrix.staggered4DiffMinusY Nx Ny hy *ᵥ u) (i, ((Ny - 1 : ℕ) : ZMod Ny)) =
      hy⁻¹ * (paperStencilWeights 0 * u (i, ((Ny - 3 : ℕ) : ZMod Ny)) +
        paperStencilWeights 1 * u (i, ((Ny - 2 : ℕ) : ZMod Ny)) +
        paperStencilWeights 2 * u (i, ((Ny - 1 : ℕ) : ZMod Ny)) +
        paperStencilWeights 3 * u (i, 0)) := by
  constructor
  · rw [periodic2D_staggered4DiffMinusY_mulVec, zmod_zero_sub_two Ny (by omega),
      zmod_zero_sub_one, zero_add]
  · rw [periodic2D_staggered4DiffMinusY_mulVec, zmod_pred_sub_two Ny hNy,
      zmod_pred_sub_one Ny (by omega), zmod_pred_add_one]

/-- Skew-adjointness `D⁻ = -(D⁺)ᵀ` for both `x` and `y` 2D periodic fourth-order staggered
operators. -/
theorem periodic2D_skew_adjoint (Nx Ny : ℕ) (hx hy : ℝ) :
    Matrix.staggered4DiffMinusX Nx Ny hx = -(Matrix.staggered4DiffPlusX Nx Ny hx)ᵀ ∧
      Matrix.staggered4DiffMinusY Nx Ny hy = -(Matrix.staggered4DiffPlusY Nx Ny hy)ᵀ :=
  ⟨Matrix.staggered4DiffMinusX_eq_neg_transpose Nx Ny hx,
    Matrix.staggered4DiffMinusY_eq_neg_transpose Nx Ny hy⟩

/-- Discrete summation-by-parts identity for the 2D periodic `x`-derivative operators:
`∑ p, u p * (D⁺_x *ᵥ v) p = - ∑ p, (D⁻_x *ᵥ u) p * v p`. -/
theorem periodic2D_staggered4DiffX_summation_by_parts (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    (hx : ℝ) (u v : ZMod Nx × ZMod Ny → ℝ) :
    ∑ p : ZMod Nx × ZMod Ny, u p * (Matrix.staggered4DiffPlusX Nx Ny hx *ᵥ v) p =
      - ∑ p : ZMod Nx × ZMod Ny, (Matrix.staggered4DiffMinusX Nx Ny hx *ᵥ u) p * v p := by
  change dotProduct u (Matrix.staggered4DiffPlusX Nx Ny hx *ᵥ v) =
    - dotProduct (Matrix.staggered4DiffMinusX Nx Ny hx *ᵥ u) v
  rw [Matrix.staggered4DiffMinusX_eq_neg_transpose, Matrix.neg_mulVec, neg_dotProduct, neg_neg,
    Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]

/-- Discrete summation-by-parts identity for the 2D periodic `y`-derivative operators:
`∑ p, u p * (D⁺_y *ᵥ v) p = - ∑ p, (D⁻_y *ᵥ u) p * v p`. -/
theorem periodic2D_staggered4DiffY_summation_by_parts (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    (hy : ℝ) (u v : ZMod Nx × ZMod Ny → ℝ) :
    ∑ p : ZMod Nx × ZMod Ny, u p * (Matrix.staggered4DiffPlusY Nx Ny hy *ᵥ v) p =
      - ∑ p : ZMod Nx × ZMod Ny, (Matrix.staggered4DiffMinusY Nx Ny hy *ᵥ u) p * v p := by
  change dotProduct u (Matrix.staggered4DiffPlusY Nx Ny hy *ᵥ v) =
    - dotProduct (Matrix.staggered4DiffMinusY Nx Ny hy *ᵥ u) v
  rw [Matrix.staggered4DiffMinusY_eq_neg_transpose, Matrix.neg_mulVec, neg_dotProduct, neg_neg,
    Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]

/-- Semi-discrete acoustic energy balance on the periodic staggered grid:
the discrete inner product of `(vx, vy, p)` with the spatial operator
`(D⁺_x p, D⁺_y p, D⁻_x vx + D⁻_y vy)` vanishes identically. -/
theorem acoustic_semidiscrete_energy_balance (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    (hx hy : ℝ) (vx vy p : ZMod Nx × ZMod Ny → ℝ) :
    ∑ q : ZMod Nx × ZMod Ny,
      (vx q * (Matrix.staggered4DiffPlusX Nx Ny hx *ᵥ p) q +
        vy q * (Matrix.staggered4DiffPlusY Nx Ny hy *ᵥ p) q +
        p q * (Matrix.staggered4DiffMinusX Nx Ny hx *ᵥ vx +
          Matrix.staggered4DiffMinusY Nx Ny hy *ᵥ vy) q) = 0 := by
  have hx_sbp := periodic2D_staggered4DiffX_summation_by_parts Nx Ny hx vx p
  have hy_sbp := periodic2D_staggered4DiffY_summation_by_parts Nx Ny hy vy p
  have hexpand : ∀ q : ZMod Nx × ZMod Ny,
      p q * (Matrix.staggered4DiffMinusX Nx Ny hx *ᵥ vx +
        Matrix.staggered4DiffMinusY Nx Ny hy *ᵥ vy) q =
        (Matrix.staggered4DiffMinusX Nx Ny hx *ᵥ vx) q * p q +
          (Matrix.staggered4DiffMinusY Nx Ny hy *ᵥ vy) q * p q := by
    intro q
    simp only [Pi.add_apply]
    ring
  simp_rw [hexpand, Finset.sum_add_distrib, hx_sbp, hy_sbp]
  ring

/-- Full pairwise commutativity among all four 2D periodic staggered operators
`D⁺_x`, `D⁺_y`, `D⁻_x`, `D⁻_y`. -/
theorem periodic2D_pairwise_comm (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (hx₁ hx₂ hy₁ hy₂ : ℝ) :
    (Matrix.staggered4DiffPlusX Nx Ny hx₁ * Matrix.staggered4DiffPlusY Nx Ny hy₁ =
        Matrix.staggered4DiffPlusY Nx Ny hy₁ * Matrix.staggered4DiffPlusX Nx Ny hx₁) ∧
      (Matrix.staggered4DiffMinusX Nx Ny hx₁ * Matrix.staggered4DiffMinusY Nx Ny hy₁ =
        Matrix.staggered4DiffMinusY Nx Ny hy₁ * Matrix.staggered4DiffMinusX Nx Ny hx₁) ∧
      (Matrix.staggered4DiffPlusX Nx Ny hx₁ * Matrix.staggered4DiffMinusY Nx Ny hy₁ =
        Matrix.staggered4DiffMinusY Nx Ny hy₁ * Matrix.staggered4DiffPlusX Nx Ny hx₁) ∧
      (Matrix.staggered4DiffMinusX Nx Ny hx₁ * Matrix.staggered4DiffPlusY Nx Ny hy₁ =
        Matrix.staggered4DiffPlusY Nx Ny hy₁ * Matrix.staggered4DiffMinusX Nx Ny hx₁) ∧
      (Matrix.staggered4DiffPlusX Nx Ny hx₁ * Matrix.staggered4DiffMinusX Nx Ny hx₂ =
        Matrix.staggered4DiffMinusX Nx Ny hx₂ * Matrix.staggered4DiffPlusX Nx Ny hx₁) ∧
      (Matrix.staggered4DiffPlusY Nx Ny hy₁ * Matrix.staggered4DiffMinusY Nx Ny hy₂ =
        Matrix.staggered4DiffMinusY Nx Ny hy₂ * Matrix.staggered4DiffPlusY Nx Ny hy₁) :=
  ⟨Matrix.staggered4DiffPlusX_mul_staggered4DiffPlusY_comm Nx Ny hx₁ hy₁,
    Matrix.staggered4DiffMinusX_mul_staggered4DiffMinusY_comm Nx Ny hx₁ hy₁,
    Matrix.staggered4DiffPlusX_mul_staggered4DiffMinusY_comm Nx Ny hx₁ hy₁,
    Matrix.staggered4DiffMinusX_mul_staggered4DiffPlusY_comm Nx Ny hx₁ hy₁,
    Matrix.staggered4DiffPlusX_mul_staggered4DiffMinusX_comm Nx Ny hx₁ hx₂,
    Matrix.staggered4DiffPlusY_mul_staggered4DiffMinusY_comm Nx Ny hy₁ hy₂⟩

/-- Sharp $\ell^2$ operator-norm bounds `∑ p, (D *ᵥ u) p ^ 2 ≤ (7 / 3 * |h⁻¹|) ^ 2 * ∑ p, u p ^ 2`
for all four 2D periodic fourth-order staggered operators. -/
theorem periodic2D_l2_norm_bounds (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (hx hy : ℝ)
    (u : ZMod Nx × ZMod Ny → ℝ) :
    (∑ p : ZMod Nx × ZMod Ny, (Matrix.staggered4DiffPlusX Nx Ny hx *ᵥ u) p ^ 2 ≤
        (7 / 3 * |hx⁻¹|) ^ 2 * ∑ p : ZMod Nx × ZMod Ny, u p ^ 2) ∧
      (∑ p : ZMod Nx × ZMod Ny, (Matrix.staggered4DiffPlusY Nx Ny hy *ᵥ u) p ^ 2 ≤
        (7 / 3 * |hy⁻¹|) ^ 2 * ∑ p : ZMod Nx × ZMod Ny, u p ^ 2) ∧
      (∑ p : ZMod Nx × ZMod Ny, (Matrix.staggered4DiffMinusX Nx Ny hx *ᵥ u) p ^ 2 ≤
        (7 / 3 * |hx⁻¹|) ^ 2 * ∑ p : ZMod Nx × ZMod Ny, u p ^ 2) ∧
      (∑ p : ZMod Nx × ZMod Ny, (Matrix.staggered4DiffMinusY Nx Ny hy *ᵥ u) p ^ 2 ≤
        (7 / 3 * |hy⁻¹|) ^ 2 * ∑ p : ZMod Nx × ZMod Ny, u p ^ 2) :=
  ⟨Matrix.sum_sq_staggered4DiffPlusX_mulVec_le Nx Ny hx u,
    Matrix.sum_sq_staggered4DiffPlusY_mulVec_le Nx Ny hy u,
    Matrix.sum_sq_staggered4DiffMinusX_mulVec_le Nx Ny hx u,
    Matrix.sum_sq_staggered4DiffMinusY_mulVec_le Nx Ny hy u⟩

/-- Sharpness witness in 2D on `ZMod 4 × ZMod 4`: the `x`-alternating mode
`u (i, j) = (-1) ^ i.val` saturates the $\ell^2$ bound `(7 / 3 * |1⁻¹|) ^ 2 * ∑ p, u p ^ 2`
with `∑ p, u p ^ 2 = 16 ≠ 0`. -/
theorem periodic2D_l2_sharp_witness :
    let u : ZMod 4 × ZMod 4 → ℝ := fun p ↦ (-1 : ℝ) ^ p.1.val
    ∑ p : ZMod 4 × ZMod 4, (Matrix.staggered4DiffPlusX 4 4 1 *ᵥ u) p ^ 2 =
      (7 / 3 * |(1 : ℝ)⁻¹|) ^ 2 * ∑ p : ZMod 4 × ZMod 4, u p ^ 2 ∧
      ∑ p : ZMod 4 × ZMod 4, u p ^ 2 = 16 := by
  intro u
  set u1 : ZMod 4 → ℝ := fun i ↦ (-1 : ℝ) ^ i.val
  have hw1 :
      ∑ i : ZMod 4, (Matrix.staggered4DiffPlus 4 1 *ᵥ u1) i ^ 2 =
        (7 / 3 * |(1 : ℝ)⁻¹|) ^ 2 * ∑ i : ZMod 4, u1 i ^ 2 := by
    have hv1 : (1 : ZMod 4).val = 1 := rfl
    have hv2 : (2 : ZMod 4).val = 2 := rfl
    have hv3 : (3 : ZMod 4).val = 3 := rfl
    have hu0 : u1 0 = 1 := by simp [u1]
    have hu1 : u1 1 = -1 := by simp [u1, hv1]
    have hu2 : u1 2 = 1 := by simp [u1, hv2]
    have hu3 : u1 3 = -1 := by simp only [u1, hv3]; norm_num
    have hz0a : (0 : ZMod 4) - 1 = 3 := by decide
    have hz0b : (0 : ZMod 4) + 1 = 1 := by decide
    have hz0c : (0 : ZMod 4) + 2 = 2 := by decide
    have hz1a : (1 : ZMod 4) - 1 = 0 := by decide
    have hz1b : (1 : ZMod 4) + 1 = 2 := by decide
    have hz1c : (1 : ZMod 4) + 2 = 3 := by decide
    have hz2a : (2 : ZMod 4) - 1 = 1 := by decide
    have hz2b : (2 : ZMod 4) + 1 = 3 := by decide
    have hz2c : (2 : ZMod 4) + 2 = 0 := by decide
    have hz3a : (3 : ZMod 4) - 1 = 2 := by decide
    have hz3b : (3 : ZMod 4) + 1 = 0 := by decide
    have hz3c : (3 : ZMod 4) + 2 = 1 := by decide
    have hw0 : (Matrix.staggered4DiffPlus 4 1 *ᵥ u1) 0 = -(7 / 3 : ℝ) := by
      rw [Matrix.staggered4DiffPlus_mulVec, hz0a, hz0b, hz0c, hu0, hu1, hu2, hu3]; norm_num
    have hw1' : (Matrix.staggered4DiffPlus 4 1 *ᵥ u1) 1 = (7 / 3 : ℝ) := by
      rw [Matrix.staggered4DiffPlus_mulVec, hz1a, hz1b, hz1c, hu0, hu1, hu2, hu3]; norm_num
    have hw2 : (Matrix.staggered4DiffPlus 4 1 *ᵥ u1) 2 = -(7 / 3 : ℝ) := by
      rw [Matrix.staggered4DiffPlus_mulVec, hz2a, hz2b, hz2c, hu0, hu1, hu2, hu3]; norm_num
    have hw3 : (Matrix.staggered4DiffPlus 4 1 *ᵥ u1) 3 = (7 / 3 : ℝ) := by
      rw [Matrix.staggered4DiffPlus_mulVec, hz3a, hz3b, hz3c, hu0, hu1, hu2, hu3]; norm_num
    have hsum_lhs :
        ∑ i : ZMod 4, (Matrix.staggered4DiffPlus 4 1 *ᵥ u1) i ^ 2 =
          (Matrix.staggered4DiffPlus 4 1 *ᵥ u1) 0 ^ 2 +
            (Matrix.staggered4DiffPlus 4 1 *ᵥ u1) 1 ^ 2 +
            (Matrix.staggered4DiffPlus 4 1 *ᵥ u1) 2 ^ 2 +
            (Matrix.staggered4DiffPlus 4 1 *ᵥ u1) 3 ^ 2 := by
      change ∑ i : Fin 4, (Matrix.staggered4DiffPlus 4 1 *ᵥ u1) i ^ 2 = _
      rw [Fin.sum_univ_four]; rfl
    have hsum_rhs : ∑ i : ZMod 4, u1 i ^ 2 = u1 0 ^ 2 + u1 1 ^ 2 + u1 2 ^ 2 + u1 3 ^ 2 := by
      change ∑ i : Fin 4, u1 i ^ 2 = _
      rw [Fin.sum_univ_four]; rfl
    rw [hsum_lhs, hsum_rhs, hw0, hw1', hw2, hw3, hu0, hu1, hu2, hu3]
    norm_num
  have hmul : ∀ p : ZMod 4 × ZMod 4,
      (Matrix.staggered4DiffPlusX 4 4 1 *ᵥ u) p = (Matrix.staggered4DiffPlus 4 1 *ᵥ u1) p.1 := by
    rintro ⟨i, j⟩
    rw [Matrix.staggered4DiffPlusX_mulVec, Matrix.staggered4DiffPlus_mulVec]
  have hsum_op :
      ∑ p : ZMod 4 × ZMod 4, (Matrix.staggered4DiffPlusX 4 4 1 *ᵥ u) p ^ 2 =
        4 * ∑ i : ZMod 4, (Matrix.staggered4DiffPlus 4 1 *ᵥ u1) i ^ 2 := by
    simp_rw [hmul, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul]
    rw [← Finset.mul_sum]
    norm_num
  have hsum_u : ∑ p : ZMod 4 × ZMod 4, u p ^ 2 = 4 * ∑ i : ZMod 4, u1 i ^ 2 := by
    dsimp [u, u1]
    simp_rw [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    rw [← Finset.mul_sum]
    norm_num
  have hu1_sq : ∑ i : ZMod 4, u1 i ^ 2 = 4 := by
    have hpt : ∀ i : ZMod 4, u1 i ^ 2 = 1 := fun i ↦ by
      dsimp [u1]
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    simp [hpt]
  refine ⟨?_, ?_⟩
  · rw [hsum_op, hsum_u, hw1]
    ring
  · rw [hsum_u, hu1_sq]
    norm_num

/-- Specialization of the $\ell^2$ operator-norm bound to the baseline `600 × 600` acoustic
simulation grid with spacing `h = 1 / 125`: the amplification factor is `(875 / 3) ^ 2`. -/
theorem baselineGrid_l2_norm_bound (u : ZMod 600 × ZMod 600 → ℝ) :
    ∑ p : ZMod 600 × ZMod 600,
      (Matrix.staggered4DiffPlusX 600 600 (1 / 125) *ᵥ u) p ^ 2 ≤
      (875 / 3 : ℝ) ^ 2 * ∑ p : ZMod 600 × ZMod 600, u p ^ 2 := by
  have h := (periodic2D_l2_norm_bounds 600 600 (1 / 125) (1 / 125) u).1
  rwa [show (7 / 3 * |(1 / 125 : ℝ)⁻¹|) ^ 2 = (875 / 3 : ℝ) ^ 2 by norm_num] at h

end Periodic2D

/-! ### 3. Half-Precision (`fp16`) Stencil Quantization Distortion -/

section HalfPrecisionDistortion

/-- `1 / 24` is not representable in any radix-2 binary floating-point grid `IsBinaryFloat p`,
because its denominator is divisible by `3`. -/
theorem not_isBinaryFloat_one_div_twentyFour (p : ℕ) :
    ¬ FloatingPoint.IsBinaryFloat p (1 / 24 : ℝ) := by
  intro h
  rw [FloatingPoint.isBinaryFloat_iff] at h
  rcases h with h0 | ⟨e, m, _, _, heq⟩
  · norm_num at h0
  · set k : ℤ := e + 1 - (p : ℤ)
    rcases le_or_gt 0 k with hk | hk
    · lift k to ℕ using hk with n hn
      rw [zpow_natCast] at heq
      have hmul : (24 : ℝ) * ((m : ℝ) * (2 : ℝ) ^ n) = 1 := by
        rw [← heq]
        norm_num
      have hint : (24 : ℤ) * (m * (2 : ℤ) ^ n) = 1 := by exact_mod_cast hmul
      omega
    · have hk' : 0 ≤ -k := by omega
      lift -k to ℕ using hk' with n hn
      have hk_eq : k = -(n : ℤ) := by omega
      rw [hk_eq, zpow_neg, zpow_natCast] at heq
      have hpow_ne : (2 : ℝ) ^ n ≠ 0 := by positivity
      have hmul : (2 : ℝ) ^ n = (24 : ℝ) * (m : ℝ) := by
        calc (2 : ℝ) ^ n = (1 / 24 : ℝ) * (24 : ℝ) * (2 : ℝ) ^ n := by ring
          _ = ((m : ℝ) * ((2 : ℝ) ^ n)⁻¹) * (24 : ℝ) * (2 : ℝ) ^ n := by rw [heq]
          _ = (24 : ℝ) * (m : ℝ) * ((2 : ℝ) ^ n * ((2 : ℝ) ^ n)⁻¹) := by ring
          _ = (24 : ℝ) * (m : ℝ) := by rw [mul_inv_cancel₀ hpow_ne, mul_one]
      have hint : (2 : ℤ) ^ n = 24 * m := by exact_mod_cast hmul
      have hnat : 2 ^ n = 24 * m.natAbs := by
        simpa [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs hint
      have hdiv3 : 3 ∣ 2 ^ n := ⟨8 * m.natAbs, by omega⟩
      have hdiv2 : 3 ∣ 2 := (by decide : Nat.Prime 3).dvd_of_dvd_pow hdiv3
      revert hdiv2
      decide

/-- `9 / 8` is an exact finite IEEE-754 `binary16` floating-point number. -/
theorem isFiniteBinaryFloat_binary16_nine_div_eight :
    FloatingPoint.IsFiniteBinaryFloat FloatingPoint.binary16Format (9 / 8 : ℝ) := by
  rw [FloatingPoint.isFiniteBinaryFloat_iff]
  refine Or.inr (Or.inl ⟨0, 1152, ?_, ?_, ?_, ?_, ?_⟩)
  · simp [FloatingPoint.binary16Format_def, FloatingPoint.BinaryFormat.minNormalExponent_def]
  · simp [FloatingPoint.binary16Format_def, FloatingPoint.BinaryFormat.maxNormalExponent_def]
  · simp [FloatingPoint.binary16Format_def]
  · simp [FloatingPoint.binary16Format_def]
  · rw [FloatingPoint.binary16Format_def]
    norm_num

/-- General four-point staggered finite-difference stencil with weights `w : Fin 4 → ℝ`. -/
noncomputable def quantizedStaggeredStencil (w : Fin 4 → ℝ) (f : ℝ → ℝ) (h x : ℝ) : ℝ :=
  h⁻¹ * (w 0 * f (x - 3 * h / 2) + w 1 * f (x - h / 2) +
    w 2 * f (x + h / 2) + w 3 * f (x + 3 * h / 2))

/-- Definitional expansion of `quantizedStaggeredStencil`. -/
theorem quantizedStaggeredStencil_def (w : Fin 4 → ℝ) (f : ℝ → ℝ) (h x : ℝ) :
    quantizedStaggeredStencil w f h x =
      h⁻¹ * (w 0 * f (x - 3 * h / 2) + w 1 * f (x - h / 2) +
        w 2 * f (x + h / 2) + w 3 * f (x + 3 * h / 2)) := rfl

/-- Identification of `paperStaggeredStencil` as
`quantizedStaggeredStencil paperStencilWeights`. -/
theorem paperStaggeredStencil_eq_quantized (f : ℝ → ℝ) (h x : ℝ) :
    paperStaggeredStencil f h x = quantizedStaggeredStencil paperStencilWeights f h x := rfl

/-- Additivity of `quantizedStaggeredStencil` in the function argument. -/
theorem quantizedStaggeredStencil_add (w : Fin 4 → ℝ) (f g : ℝ → ℝ) (h x : ℝ) :
    quantizedStaggeredStencil w (fun t ↦ f t + g t) h x =
      quantizedStaggeredStencil w f h x + quantizedStaggeredStencil w g h x := by
  simp only [quantizedStaggeredStencil_def]
  ring

/-- Scalar homogeneity of `quantizedStaggeredStencil` in the function argument. -/
theorem quantizedStaggeredStencil_smul (w : Fin 4 → ℝ) (c : ℝ) (f : ℝ → ℝ) (h x : ℝ) :
    quantizedStaggeredStencil w (fun t ↦ c * f t) h x =
      c * quantizedStaggeredStencil w f h x := by
  simp only [quantizedStaggeredStencil_def]
  ring

/-- Constant annihilation for any four-point staggered stencil whose weights sum to zero. -/
theorem quantizedStaggeredStencil_const {w : Fin 4 → ℝ} (hw : ∑ k : Fin 4, w k = 0) (c h x : ℝ) :
    quantizedStaggeredStencil w (fun _ ↦ c) h x = 0 := by
  rw [Fin.sum_univ_four] at hw
  rw [quantizedStaggeredStencil_def]
  have hsum : w 0 * c + w 1 * c + w 2 * c + w 3 * c = 0 := by
    calc w 0 * c + w 1 * c + w 2 * c + w 3 * c = (w 0 + w 1 + w 2 + w 3) * c := by ring
      _ = 0 := by rw [hw, zero_mul]
  rw [hsum, mul_zero]

/-- IEEE-754 `binary16` (`fp16`) round-to-nearest-even quantized stencil weights obtained by
rounding each coefficient of `paperStencilWeights`. -/
noncomputable def fp16StencilWeights : Fin 4 → ℝ :=
  fun k ↦ FloatingPoint.rnBinade FloatingPoint.binary16Format.precision (paperStencilWeights k)

/-- Definitional evaluation of `fp16StencilWeights`. -/
theorem fp16StencilWeights_def (k : Fin 4) :
    fp16StencilWeights k =
      FloatingPoint.rnBinade FloatingPoint.binary16Format.precision (paperStencilWeights k) := rfl

private lemma rnBinade_binary16_one_div_twentyFour :
    FloatingPoint.rnBinade FloatingPoint.binary16Format.precision (1 / 24 : ℝ) = 1365 / 32768 := by
  have hp : FloatingPoint.binary16Format.precision = 11 := FloatingPoint.binary16Format_params.1
  rw [hp, FloatingPoint.rnBinade_of_ne_zero 11 (by norm_num),
    FloatingPoint.binadeUlp_of_ne_zero 11 (by norm_num)]
  have hexp : FloatingPoint.binadeExponent (1 / 24 : ℝ) = -5 := by
    rw [FloatingPoint.binadeExponent_eq_iff (by norm_num)]
    norm_num
  rw [hexp]
  have hexp_simp : (-5 + 1 - ((11 : ℕ) : ℤ) : ℤ) = -15 := by norm_num
  rw [hexp_simp]
  have hround :
      FloatingPoint.roundEven ((1 / 24 : ℝ) / (2 : ℝ) ^ (-15 : ℤ)) = 1365 := by
    apply FloatingPoint.roundEven_eq_of_abs_sub_lt_half
    norm_num
  rw [hround]
  norm_num

/-- Exact `fp16` value of the zeroth stencil weight: `1365 / 32768`. -/
@[simp, grind =]
theorem fp16StencilWeights_zero : fp16StencilWeights 0 = 1365 / 32768 := by
  rw [fp16StencilWeights_def, paperStencilWeights_zero]
  exact rnBinade_binary16_one_div_twentyFour

/-- Exact `fp16` value of the first stencil weight: `-(9 / 8)` (exact in `binary16`). -/
@[simp, grind =]
theorem fp16StencilWeights_one : fp16StencilWeights 1 = -(9 / 8) := by
  have h98 : FloatingPoint.IsBinaryFloat FloatingPoint.binary16Format.precision (9 / 8 : ℝ) :=
    FloatingPoint.isBinaryFloat_of_isFiniteBinaryFloat isFiniteBinaryFloat_binary16_nine_div_eight
  rw [fp16StencilWeights_def, paperStencilWeights_one, FloatingPoint.rnBinade_neg,
    FloatingPoint.rnBinade_eq_self_of_isBinaryFloat
      FloatingPoint.binary16Format.one_le_precision h98]

/-- Exact `fp16` value of the second stencil weight: `9 / 8` (exact in `binary16`). -/
@[simp, grind =]
theorem fp16StencilWeights_two : fp16StencilWeights 2 = 9 / 8 := by
  have h98 : FloatingPoint.IsBinaryFloat FloatingPoint.binary16Format.precision (9 / 8 : ℝ) :=
    FloatingPoint.isBinaryFloat_of_isFiniteBinaryFloat isFiniteBinaryFloat_binary16_nine_div_eight
  rw [fp16StencilWeights_def, paperStencilWeights_two,
    FloatingPoint.rnBinade_eq_self_of_isBinaryFloat
      FloatingPoint.binary16Format.one_le_precision h98]

/-- Exact `fp16` value of the third stencil weight: `-(1365 / 32768)`. -/
@[simp, grind =]
theorem fp16StencilWeights_three : fp16StencilWeights 3 = -(1365 / 32768) := by
  rw [fp16StencilWeights_def, paperStencilWeights_three, FloatingPoint.rnBinade_neg,
    ← paperStencilWeights_zero, ← fp16StencilWeights_def, fp16StencilWeights_zero]

/-- Rounding error in the outer `fp16` stencil weight: `1365 / 32768 - 1 / 24 = -(1 / 98304)`. -/
theorem fp16StencilWeights_zero_sub :
    fp16StencilWeights 0 - paperStencilWeights 0 = -(1 / 98304 : ℝ) := by
  rw [fp16StencilWeights_zero, paperStencilWeights_zero]
  norm_num

/-- Every entry of `fp16StencilWeights` is a finite IEEE-754 `binary16` float. -/
theorem isFiniteBinaryFloat_binary16_fp16StencilWeights (k : Fin 4) :
    FloatingPoint.IsFiniteBinaryFloat FloatingPoint.binary16Format (fp16StencilWeights k) := by
  have h0 :
      FloatingPoint.IsFiniteBinaryFloat FloatingPoint.binary16Format (fp16StencilWeights 0) := by
    rw [fp16StencilWeights_def, paperStencilWeights_zero]
    apply FloatingPoint.isFiniteBinaryFloat_rnBinade
    · rw [FloatingPoint.smallestNormal_def, FloatingPoint.binary16Format_def,
        FloatingPoint.BinaryFormat.minNormalExponent_def]
      norm_num
    · rw [FloatingPoint.binary16_largestFinite_eq]
      norm_num
  fin_cases k <;> dsimp
  · exact h0
  · rw [fp16StencilWeights_one]
    exact isFiniteBinaryFloat_binary16_nine_div_eight.neg
  · rw [fp16StencilWeights_two]
    exact isFiniteBinaryFloat_binary16_nine_div_eight
  · rw [fp16StencilWeights_three]
    rw [fp16StencilWeights_zero] at h0
    exact h0.neg

/-- The `fp16`-quantized stencil preserves constant annihilation due to symmetric weight
rounding (`1365 / 32768 - 9 / 8 + 9 / 8 - 1365 / 32768 = 0`). -/
@[simp]
theorem fp16Stencil_const_eq_zero (c h x : ℝ) :
    quantizedStaggeredStencil fp16StencilWeights (fun _ ↦ c) h x = 0 := by
  apply quantizedStaggeredStencil_const
  rw [Fin.sum_univ_four, fp16StencilWeights_zero, fp16StencilWeights_one,
    fp16StencilWeights_two, fp16StencilWeights_three]
  ring

/-- Action of the `fp16`-quantized stencil on affine functions `t ↦ a * t + b`:
for any nonzero spacing `h`, the exact slope `a` is systematically distorted to
`(32769 / 32768) * a`. -/
theorem fp16Stencil_affine {a b h x : ℝ} (hh : h ≠ 0) :
    quantizedStaggeredStencil fp16StencilWeights (fun t ↦ a * t + b) h x =
      (32769 / 32768 : ℝ) * a := by
  rw [quantizedStaggeredStencil_def, fp16StencilWeights_zero, fp16StencilWeights_one,
    fp16StencilWeights_two, fp16StencilWeights_three]
  have hcomb :
      (1365 / 32768 : ℝ) * (a * (x - 3 * h / 2) + b) +
        -(9 / 8 : ℝ) * (a * (x - h / 2) + b) +
        (9 / 8 : ℝ) * (a * (x + h / 2) + b) +
        -(1365 / 32768 : ℝ) * (a * (x + 3 * h / 2) + b) =
        ((32769 / 32768 : ℝ) * a) * h := by
    ring
  rw [hcomb, mul_left_comm, inv_mul_cancel₀ hh, mul_one]

/-- Loss of linear polynomial exactness under `fp16` operator quantization:
for ANY `h ≠ 0` and ANY `x : ℝ`, applying the `fp16`-quantized staggered stencil to `id` yields
`32769 / 32768` rather than `deriv id x = 1`, creating an `O(1)` error `1 / 32768 ≠ 0` that does
not vanish as `h → 0`. -/
theorem fp16Stencil_linear_error {h x : ℝ} (hh : h ≠ 0) :
    quantizedStaggeredStencil fp16StencilWeights id h x = 32769 / 32768 ∧
      |quantizedStaggeredStencil fp16StencilWeights id h x - deriv id x| = 1 / 32768 ∧
      |quantizedStaggeredStencil fp16StencilWeights id h x - deriv id x| ≠ 0 := by
  have hval : quantizedStaggeredStencil fp16StencilWeights id h x = 32769 / 32768 := by
    have haff := fp16Stencil_affine (a := 1) (b := 0) (x := x) hh
    simp only [one_mul, add_zero, mul_one] at haff
    exact haff
  have hd : deriv id x = 1 := congrFun deriv_id'' x
  refine ⟨hval, ?_, ?_⟩
  · rw [hval, hd]
    norm_num
  · rw [hval, hd]
    norm_num

/-- Non-vanishing relative differentiation error on any nonconstant affine function
`t ↦ a * t + b` (`a ≠ 0`) for every nonzero grid spacing `h`: the absolute error equals
`|a| / 32768`. -/
theorem fp16Stencil_affine_error {a b h x : ℝ} (hh : h ≠ 0) :
    |quantizedStaggeredStencil fp16StencilWeights (fun t ↦ a * t + b) h x -
      deriv (fun t ↦ a * t + b) x| = |a| / 32768 := by
  have hd : deriv (fun t : ℝ ↦ a * t + b) x = a := by
    have hdrv : HasDerivAt (fun t : ℝ ↦ a * t + b) (a * 1) x :=
      ((hasDerivAt_id x).const_mul a).add_const b
    rw [hdrv.deriv, mul_one]
  rw [fp16Stencil_affine hh, hd, show (32769 / 32768 : ℝ) * a - a = (1 / 32768 : ℝ) * a by ring,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 32768)]
  ring

end HalfPrecisionDistortion

end Papers.arxiv_2310_00236
