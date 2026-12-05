module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. A. Hamadi, K. Jbilou, A. Ratnani, "A
   model reduction method for large-scale linear multidimensional dynamical systems",
   arXiv:2305.09361, https://arxiv.org/abs/2305.09361. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2305_09361/README.md.
-/

public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import Papers.arxiv_2305_09361.DiscreteLyapunovSolvability
public import Papers.arxiv_2305_09361.ExtendedBlockKrylovDecomp

import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Extended Tensor Block Krylov Method for Discrete-Time Lyapunov Equations

This module formalizes the extended block Krylov projection method, Galerkin equivalence, exact
block residual Frobenius norm identity, and Einstein-product tensor SVD truncation analysis for
large-scale discrete-time Lyapunov tensor equations (Section 5.2, lines 962–1043) of Hamadi,
Jbilou, and Ratnani, *A model reduction method for large-scale linear multidimensional dynamical
systems* (`arXiv:2305.09361v1`), inside `namespace Papers.arxiv_2305_09361` under standard Lean
axioms:

1. **Extended Block Krylov Discrete Lyapunov Projection**:
   - Projected approximation `extBlockLyapApprox`, residual `extBlockLyapRes`, and reduced
     right-hand side `extBlockLyapRHS`.
   - Exact right-hand side simplification `extBlockLyapRHS_eq` (`ℬ_m = ℰ_{2m}^1 * ℛ_0^{(1,1)}`),
     basis reconstruction `etbaaBasis_mul_extBlockLyapRHS` (`𝒱̃_{2m} * ℬ_m = ℬ`), and Galerkin
     orthogonality equivalences `extBlockLyap_galerkin_iff` and `extBlockLyap_galerkin_iff_etbaaE1`
     valid for all input dimensions `K₁, K₂`.
2. **Exact Block Residual Expansion and Frobenius Norm Identity** (Theorem 2 `\label{extbresinorm}`,
   lines 1000–1022):
   - Block-tensor assembler `extBlockTensor` and residual core `extBlockResidualCore` (repairing
     the `(2, 2)` block sign in line 1017).
   - Exact residual representation `extBlockLyap_res_eq`, general asymmetric residual norm identity
     `extBlockLyap_res_norm_eq_general`, symmetric Theorem 2 identity `extBlockLyap_res_norm_eq`,
     and spectral non-resonance corollary `extBlockLyap_res_norm_eq_of_eig`.
3. **Einstein-Product Tensor SVD and Exact Truncation Error** (Algorithm 5 `\label{TLBETAA}`,
   lines 1025–1043):
   - Brazell 4th-order tensor SVD `exists_tensor4_svd` (`𝒴 = 𝒫 * Σ * 𝒬ᵀ` with orthonormal `𝒫, 𝒬`
     and diagonal nonincreasing singular-value tensor `Σ`).
   - Truncated column/diagonal constructors `tensor4TruncCols` and `tensor4Diag1`, factored
     approximants `extBlockLyapLeftFactor` and `extBlockLyapRightFactor`, product identity
     `extBlockLyapLeftFactor_mul_transpose`, constructive `dtol`-cutoff existence
     `exists_extBlockLyap_svd_factors`, and exact Frobenius tail error equality
     `extBlockLyap_svd_trunc_norm_eq` valid for all `K₁, K₂`.
4. **Sign-Erratum Refutation and Coupled Multi-Input Schur-Stable Witness**:
   - `extBlockLyap_res_printed_sign_counterexample` refuting the `+` sign on the `(2, 2)` block in
     the proof display of line 1017 on a genuine Schur-stable multi-input system.
   - `extBlockLyap_witness` jointly verifying invertibility, non-diagonality, Schur stability,
     ETBAA non-breakdown, Galerkin orthogonality, positive Theorem 2 residual norm, and Algorithm 5
     SVD truncation on `J₁ = 2, J₂ = 4, K₁ = 2, K₂ = 1, m = 1`.

## Source correspondence

Corresponds to `ML_MOR_arxiv_ver.tex`, Section 5.2 (lines 962–1043):
* Equations (`approblockext`, `approcondblext`, `lowdimsyltenbloext`, `rhsext`):
  `extBlockLyapApprox`, `extBlockLyapRes`, `extBlockLyapRHS`, `extBlockLyapRHS_eq`,
  `etbaaBasis_mul_extBlockLyapRHS`, `extBlockLyap_galerkin_iff`,
  `extBlockLyap_galerkin_iff_etbaaE1`.
* Theorem 2 (`\label{extbresinorm}`, lines 1000–1022): `extBlockTensor`, `extBlockResidualCore`,
  `extBlockLyap_res_eq`, `extBlockLyap_res_norm_eq_general`, `extBlockLyap_res_norm_eq`,
  `extBlockLyap_res_norm_eq_of_eig`, `extBlockLyap_res_printed_sign_counterexample`.
* Algorithm 5 (`\label{TLBETAA}`, lines 1025–1043): `exists_tensor4_svd`, `tensor4TruncCols`,
  `tensor4Diag1`, `extBlockLyapLeftFactor`, `extBlockLyapRightFactor`,
  `extBlockLyapLeftFactor_mul_transpose`, `tensor4_svd_trunc_norm_eq`,
  `exists_extBlockLyap_svd_factors`, `extBlockLyap_svd_trunc_norm_eq`, `extBlockLyap_witness`.

## Formalization Notes

* Lines 975, 1017, and 1036 write `𝒴_m` interchangeably with `𝒴_{2m}` for the reduced solution
  tensor in `ℝ^{K₁ × 2m K₂ × K₁ × 2m K₂}`.
* Theorem 2 (`arXiv:2305.09361`, lines 1000–1022) implicitly assumes symmetry `𝒴_{2m}ᵀ = 𝒴_{2m}` to
  combine the `(1, 2)` and `(2, 1)` off-diagonal block norms into `2 * ‖𝒯_m * 𝒴_{2m} * ℰ_{2m} *
  𝒯_{m+1,m}ᵀ‖²` (automatic under pairwise eigenvalue non-resonance of `𝒯_m`, proved in
  `extBlockLyap_res_norm_eq_of_eig`), and the proof display on line 1017 omits the minus sign on
  the `(2, 2)` block `-(𝒯_{m+1,m} * ℰ_{2m}ᵀ * 𝒴_{2m} * ℰ_{2m} * 𝒯_{m+1,m}ᵀ)` (repaired in
  `extBlockLyap_res_eq` and refuted with `+` in `extBlockLyap_res_printed_sign_counterexample`; the
  squared norm in Theorem 2 is unaffected since `‖-M₁₁‖² = ‖M₁₁‖²`).
* Algorithm 5 (`arXiv:2305.09361`, lines 1036–1038) writes `σ_1, …, σ_{2m}` for the `2 m K₁ K₂`
  singular values of `𝒴_{2m}`, slices `𝒫_r = 𝒫(:, :, :, 1 : 2rK₂)` in multiples of `2K₂` while
  selecting an individual singular-value cutoff `σ_{r+1} < dtol ≤ σ_r`, and defines
  `𝒵_2 = ((Σ_r)^{1/2} * 𝒬_rᵀ) * 𝒱̃_{2m}ᵀ` already transposed while writing `𝒳_m ≈ 𝒵_1 * 𝒵_2ᵀ` in
  Step 2 (`extBlockLyapRightFactor` pairs cleanly with `𝒵_1 * 𝒵_2ᵀ` for any rank cutoff).
-/

public section

namespace Papers.arxiv_2305_09361

open scoped Matrix Matrix.Norms.Frobenius

/-! ### 1. Extended Block Krylov Discrete Lyapunov Projection and Galerkin Equivalence -/

/-- Extended block Krylov discrete Lyapunov approximation `𝒳_m = 𝒱̃_{2m} * 𝒴_{2m} * 𝒱̃_{2m}ᵀ`. -/
noncomputable def extBlockLyapApprox {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (m : ℕ)
    (Y : Tensor4 K₁ (2 * m * K₂) K₁ (2 * m * K₂) ℝ) : Tensor4 J₁ J₂ J₁ J₂ ℝ :=
  etbaaBasis A B m * Y * (etbaaBasis A B m)ᵀ

theorem extBlockLyapApprox_def {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (m : ℕ)
    (Y : Tensor4 K₁ (2 * m * K₂) K₁ (2 * m * K₂) ℝ) :
    extBlockLyapApprox A B m Y = etbaaBasis A B m * Y * (etbaaBasis A B m)ᵀ := by rfl

/-- Residual tensor `ℛ_m = 𝒳_m - 𝒜 * 𝒳_m * 𝒜ᵀ - ℬ * ℬᵀ` of the extended block Krylov discrete
Lyapunov approximation. -/
noncomputable def extBlockLyapRes {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (m : ℕ)
    (Y : Tensor4 K₁ (2 * m * K₂) K₁ (2 * m * K₂) ℝ) : Tensor4 J₁ J₂ J₁ J₂ ℝ :=
  extBlockLyapApprox A B m Y - A * extBlockLyapApprox A B m Y * Aᵀ - B * Bᵀ

theorem extBlockLyapRes_def {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (m : ℕ)
    (Y : Tensor4 K₁ (2 * m * K₂) K₁ (2 * m * K₂) ℝ) :
    extBlockLyapRes A B m Y =
      extBlockLyapApprox A B m Y - A * extBlockLyapApprox A B m Y * Aᵀ - B * Bᵀ := by rfl

/-- Projected low-dimensional right-hand side tensor `ℬ_m = 𝒱̃_{2m}ᵀ * ℬ` in
`ℝ^{K₁ × 2m K₂ × K₁ × K₂}`. -/
noncomputable def extBlockLyapRHS {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (m : ℕ) :
    Tensor4 K₁ (2 * m * K₂) K₁ K₂ ℝ :=
  (etbaaBasis A B m)ᵀ * B

theorem extBlockLyapRHS_def {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (m : ℕ) :
    extBlockLyapRHS A B m = (etbaaBasis A B m)ᵀ * B := by rfl

/-- For `0 < m` under initial and intermediate thin tensor QR non-breakdown, the projected
right-hand side simplifies to `ℬ_m = ℰ_{2m}^1 * ℛ_0^{(1,1)}`. -/
theorem extBlockLyapRHS_eq {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) {m : ℕ}
    (hm : 0 < m) (hR0 : IsUnit (etbaaR0 A B))
    (hh : ∀ r, r + 1 < m → IsUnit (etbaaHSubBlock A B r)) :
    extBlockLyapRHS A B m = etbaaE1 K₁ K₂ m * blockTensorEntry (etbaaR0 A B) 0 0 := by
  rw [extBlockLyapRHS_def]
  conv_lhs => rhs; rw [etbaa_B_eq_slice_zero_mul A B hR0]
  rw [← Matrix.mul_assoc, etbaaBasis_transpose_mul_slice_zero A B hm hR0 hh]

/-- Exact reconstruction of the input tensor `ℬ` from the extended block basis `𝒱̃_{2m}` and the
projected right-hand side `ℬ_m`: `𝒱̃_{2m} * ℬ_m = ℬ` for `0 < m`. -/
theorem etbaaBasis_mul_extBlockLyapRHS {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) {m : ℕ}
    (hm : 0 < m) (hR0 : IsUnit (etbaaR0 A B))
    (hh : ∀ r, r + 1 < m → IsUnit (etbaaHSubBlock A B r)) :
    etbaaBasis A B m * extBlockLyapRHS A B m = B := by
  rw [extBlockLyapRHS_eq A B hm hR0 hh, ← Matrix.mul_assoc, etbaaBasis_mul_etbaaE1 A B hm,
    ← etbaa_B_eq_slice_zero_mul A B hR0]

/-- **Block Galerkin orthogonality equivalence** (valid for all input dimensions `K₁, K₂`):
`𝒱̃_{2m}ᵀ * (ℛ_m * 𝒱̃_{2m}) = 0` holds if and only if `𝒴_{2m}` solves the low-dimensional discrete
Lyapunov tensor equation `𝒴_{2m} - 𝒯_m * 𝒴_{2m} * 𝒯_mᵀ = ℬ_m * ℬ_mᵀ`. -/
theorem extBlockLyap_galerkin_iff {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) {m : ℕ}
    (hR0 : 0 < m → IsUnit (etbaaR0 A B))
    (hh : ∀ r, r + 1 < m → IsUnit (etbaaHSubBlock A B r))
    (Y : Tensor4 K₁ (2 * m * K₂) K₁ (2 * m * K₂) ℝ) :
    (etbaaBasis A B m)ᵀ * (extBlockLyapRes A B m Y * etbaaBasis A B m) = 0 ↔
      Y - etbaaT A B m * Y * (etbaaT A B m)ᵀ =
        extBlockLyapRHS A B m * (extBlockLyapRHS A B m)ᵀ := by
  let V := etbaaBasis A B m
  have hVtV : Vᵀ * V = 1 := etbaaBasis_transpose_mul_self A B hR0 hh
  have hterm1 : Vᵀ * (extBlockLyapApprox A B m Y * V) = Y := by
    rw [extBlockLyapApprox_def]
    calc
      Vᵀ * (V * Y * Vᵀ * V) = (Vᵀ * V) * Y * (Vᵀ * V) := by simp only [Matrix.mul_assoc]
      _ = Y := by rw [hVtV, Matrix.one_mul, Matrix.mul_one]
  have hterm2 : Vᵀ * ((A * extBlockLyapApprox A B m Y * Aᵀ) * V) =
      etbaaT A B m * Y * (etbaaT A B m)ᵀ := by
    rw [extBlockLyapApprox_def, etbaaT_def]
    simp only [V, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hterm3 : Vᵀ * ((B * Bᵀ) * V) =
      extBlockLyapRHS A B m * (extBlockLyapRHS A B m)ᵀ := by
    rw [extBlockLyapRHS_def]
    simp only [V, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hgal : Vᵀ * (extBlockLyapRes A B m Y * V) =
      Y - etbaaT A B m * Y * (etbaaT A B m)ᵀ -
        extBlockLyapRHS A B m * (extBlockLyapRHS A B m)ᵀ := by
    rw [extBlockLyapRes_def, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      hterm1, hterm2, hterm3]
  rw [hgal, sub_eq_zero]

/-- **Block Galerkin orthogonality equivalence with `ℰ_{2m}^1 * ℛ_0^{(1,1)}` right-hand side**
(`0 < m`): `𝒱̃_{2m}ᵀ * (ℛ_m * 𝒱̃_{2m}) = 0` holds iff
`𝒴_{2m} - 𝒯_m * 𝒴_{2m} * 𝒯_mᵀ = (ℰ_{2m}^1 * ℛ_0^{(1,1)}) * (ℰ_{2m}^1 * ℛ_0^{(1,1)})ᵀ`. -/
theorem extBlockLyap_galerkin_iff_etbaaE1 {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) {m : ℕ}
    (hm : 0 < m) (hR0 : IsUnit (etbaaR0 A B))
    (hh : ∀ r, r + 1 < m → IsUnit (etbaaHSubBlock A B r))
    (Y : Tensor4 K₁ (2 * m * K₂) K₁ (2 * m * K₂) ℝ) :
    (etbaaBasis A B m)ᵀ * (extBlockLyapRes A B m Y * etbaaBasis A B m) = 0 ↔
      Y - etbaaT A B m * Y * (etbaaT A B m)ᵀ =
        (etbaaE1 K₁ K₂ m * blockTensorEntry (etbaaR0 A B) 0 0) *
          (etbaaE1 K₁ K₂ m * blockTensorEntry (etbaaR0 A B) 0 0)ᵀ := by
  rw [extBlockLyap_galerkin_iff A B (fun _ ↦ hR0) hh Y, extBlockLyapRHS_eq A B hm hR0 hh]

/-! ### 2. Exact Block Residual Expansion and Frobenius Norm Identity -/

/-- Block-tensor constructor assembling four block subtensors of block dimensions `(2m, 2)` into a
square `2(m + 1) × 2(m + 1)` block tensor in `ℝ^{K₁ × 2(m+1)K₂ × K₁ × 2(m+1)K₂}`. -/
def extBlockTensor {K₁ K₂ m : ℕ}
    (B₀₀ : Tensor4 K₁ (2 * m * K₂) K₁ (2 * m * K₂) ℝ)
    (B₀₁ : Tensor4 K₁ (2 * m * K₂) K₁ (2 * K₂) ℝ)
    (B₁₀ : Tensor4 K₁ (2 * K₂) K₁ (2 * m * K₂) ℝ)
    (B₁₁ : Tensor4 K₁ (2 * K₂) K₁ (2 * K₂) ℝ) :
    Tensor4 K₁ (2 * (m + 1) * K₂) K₁ (2 * (m + 1) * K₂) ℝ :=
  blockTensorMatrix fun i j ↦
    if hi : i.1 < 2 * m then
      if hj : j.1 < 2 * m then blockTensorEntry B₀₀ ⟨i.1, hi⟩ ⟨j.1, hj⟩
      else blockTensorEntry B₀₁ ⟨i.1, hi⟩ ⟨j.1 - 2 * m, by omega⟩
    else
      if hj : j.1 < 2 * m then blockTensorEntry B₁₀ ⟨i.1 - 2 * m, by omega⟩ ⟨j.1, hj⟩
      else blockTensorEntry B₁₁ ⟨i.1 - 2 * m, by omega⟩ ⟨j.1 - 2 * m, by omega⟩

theorem extBlockTensor_def {K₁ K₂ m : ℕ}
    (B₀₀ : Tensor4 K₁ (2 * m * K₂) K₁ (2 * m * K₂) ℝ)
    (B₀₁ : Tensor4 K₁ (2 * m * K₂) K₁ (2 * K₂) ℝ)
    (B₁₀ : Tensor4 K₁ (2 * K₂) K₁ (2 * m * K₂) ℝ)
    (B₁₁ : Tensor4 K₁ (2 * K₂) K₁ (2 * K₂) ℝ) :
    extBlockTensor B₀₀ B₀₁ B₁₀ B₁₁ =
      blockTensorMatrix fun i j ↦
        if hi : i.1 < 2 * m then
          if hj : j.1 < 2 * m then blockTensorEntry B₀₀ ⟨i.1, hi⟩ ⟨j.1, hj⟩
          else blockTensorEntry B₀₁ ⟨i.1, hi⟩ ⟨j.1 - 2 * m, by omega⟩
        else
          if hj : j.1 < 2 * m then blockTensorEntry B₁₀ ⟨i.1 - 2 * m, by omega⟩ ⟨j.1, hj⟩
          else blockTensorEntry B₁₁ ⟨i.1 - 2 * m, by omega⟩ ⟨j.1 - 2 * m, by omega⟩ := by rfl

@[simp]
theorem blockTensorEntry_extBlockTensor {K₁ K₂ m : ℕ}
    (B₀₀ : Tensor4 K₁ (2 * m * K₂) K₁ (2 * m * K₂) ℝ)
    (B₀₁ : Tensor4 K₁ (2 * m * K₂) K₁ (2 * K₂) ℝ)
    (B₁₀ : Tensor4 K₁ (2 * K₂) K₁ (2 * m * K₂) ℝ)
    (B₁₁ : Tensor4 K₁ (2 * K₂) K₁ (2 * K₂) ℝ)
    (i j : Fin (2 * (m + 1))) :
    blockTensorEntry (extBlockTensor B₀₀ B₀₁ B₁₀ B₁₁) i j =
      if hi : i.1 < 2 * m then
        if hj : j.1 < 2 * m then blockTensorEntry B₀₀ ⟨i.1, hi⟩ ⟨j.1, hj⟩
        else blockTensorEntry B₀₁ ⟨i.1, hi⟩ ⟨j.1 - 2 * m, by omega⟩
      else
        if hj : j.1 < 2 * m then blockTensorEntry B₁₀ ⟨i.1 - 2 * m, by omega⟩ ⟨j.1, hj⟩
        else blockTensorEntry B₁₁ ⟨i.1 - 2 * m, by omega⟩ ⟨j.1 - 2 * m, by omega⟩ := by
  rw [extBlockTensor_def, blockTensorEntry_blockTensorMatrix]

/-- Core `2(m + 1) × 2(m + 1)` block residual tensor with zero `(0, 0)` block and blocks
`-𝒯_m * 𝒴_{2m} * ℰ_{2m} * 𝒯_{m+1,m}ᵀ`, `-𝒯_{m+1,m} * ℰ_{2m}ᵀ * 𝒴_{2m} * 𝒯_mᵀ`, and
`-𝒯_{m+1,m} * ℰ_{2m}ᵀ * 𝒴_{2m} * ℰ_{2m} * 𝒯_{m+1,m}ᵀ`. -/
noncomputable def extBlockResidualCore {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (m : ℕ)
    (Y : Tensor4 K₁ (2 * m * K₂) K₁ (2 * m * K₂) ℝ) :
    Tensor4 K₁ (2 * (m + 1) * K₂) K₁ (2 * (m + 1) * K₂) ℝ :=
  extBlockTensor 0
    (-(etbaaT A B m * Y * etbaaE K₁ K₂ m * (etbaaTSubBlock A B m)ᵀ))
    (-(etbaaTSubBlock A B m * (etbaaE K₁ K₂ m)ᵀ * Y * (etbaaT A B m)ᵀ))
    (-(etbaaTSubBlock A B m * (etbaaE K₁ K₂ m)ᵀ * Y * etbaaE K₁ K₂ m * (etbaaTSubBlock A B m)ᵀ))

theorem extBlockResidualCore_def {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (m : ℕ)
    (Y : Tensor4 K₁ (2 * m * K₂) K₁ (2 * m * K₂) ℝ) :
    extBlockResidualCore A B m Y =
      extBlockTensor 0
        (-(etbaaT A B m * Y * etbaaE K₁ K₂ m * (etbaaTSubBlock A B m)ᵀ))
        (-(etbaaTSubBlock A B m * (etbaaE K₁ K₂ m)ᵀ * Y * (etbaaT A B m)ᵀ))
        (-(etbaaTSubBlock A B m * (etbaaE K₁ K₂ m)ᵀ * Y * etbaaE K₁ K₂ m *
          (etbaaTSubBlock A B m)ᵀ)) := by rfl

private lemma blockTensorMatrix_mul_etbaaBasis_succ_transpose {n J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (m : ℕ)
    (H : Fin n → Fin (2 * (m + 1)) → Tensor4 K₁ K₂ K₁ K₂ ℝ) :
    blockTensorMatrix H * (etbaaBasis A B (m + 1))ᵀ =
      blockTensorMatrix (fun c (k : Fin (2 * m)) ↦ H c ⟨k.1, by omega⟩) * (etbaaBasis A B m)ᵀ +
        blockTensorMatrix (fun c (b : Fin 2) ↦ H c ⟨2 * m + b.1, by omega⟩) *
          (etbaaPair A B m)ᵀ := by
  rw [← Matrix.transpose_inj]
  simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
    blockTensorMatrix_transpose]
  exact etbaaBasis_succ_mul_blockTensorMatrix A B m (fun j c ↦ (H c j)ᵀ)

private lemma etbaaBasis_succ_mul_extBlockTensor_mul_transpose {J₁ J₂ K₁ K₂ m : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ)
    (B₀₀ : Tensor4 K₁ (2 * m * K₂) K₁ (2 * m * K₂) ℝ)
    (B₀₁ : Tensor4 K₁ (2 * m * K₂) K₁ (2 * K₂) ℝ)
    (B₁₀ : Tensor4 K₁ (2 * K₂) K₁ (2 * m * K₂) ℝ)
    (B₁₁ : Tensor4 K₁ (2 * K₂) K₁ (2 * K₂) ℝ) :
    etbaaBasis A B (m + 1) * extBlockTensor B₀₀ B₀₁ B₁₀ B₁₁ * (etbaaBasis A B (m + 1))ᵀ =
      etbaaBasis A B m * B₀₀ * (etbaaBasis A B m)ᵀ +
      etbaaBasis A B m * B₀₁ * (etbaaPair A B m)ᵀ +
      etbaaPair A B m * B₁₀ * (etbaaBasis A B m)ᵀ +
      etbaaPair A B m * B₁₁ * (etbaaPair A B m)ᵀ := by
  rw [extBlockTensor_def, etbaaBasis_succ_mul_blockTensorMatrix, Matrix.add_mul,
    Matrix.mul_assoc (etbaaBasis A B m), Matrix.mul_assoc (etbaaPair A B m),
    blockTensorMatrix_mul_etbaaBasis_succ_transpose,
    blockTensorMatrix_mul_etbaaBasis_succ_transpose]
  have h00 : blockTensorMatrix (fun (i : Fin (2 * m)) (k : Fin (2 * m)) ↦
      if hi : i.1 < 2 * m then
        if hk : k.1 < 2 * m then blockTensorEntry B₀₀ ⟨i.1, hi⟩ ⟨k.1, hk⟩
        else blockTensorEntry B₀₁ ⟨i.1, hi⟩ ⟨k.1 - 2 * m, by omega⟩
      else
        if hk : k.1 < 2 * m then blockTensorEntry B₁₀ ⟨i.1 - 2 * m, by omega⟩ ⟨k.1, hk⟩
        else blockTensorEntry B₁₁ ⟨i.1 - 2 * m, by omega⟩ ⟨k.1 - 2 * m, by omega⟩) = B₀₀ := by
    rw [← blockTensorMatrix_blockTensorEntry B₀₀]
    congr 1; funext i k; simp [i.isLt, k.isLt]
  have h01 : blockTensorMatrix (fun (i : Fin (2 * m)) (b : Fin 2) ↦
      if hi : i.1 < 2 * m then
        if hb : 2 * m + b.1 < 2 * m then blockTensorEntry B₀₀ ⟨i.1, hi⟩ ⟨2 * m + b.1, hb⟩
        else blockTensorEntry B₀₁ ⟨i.1, hi⟩ ⟨2 * m + b.1 - 2 * m, by omega⟩
      else
        if hb : 2 * m + b.1 < 2 * m then
          blockTensorEntry B₁₀ ⟨i.1 - 2 * m, by omega⟩ ⟨2 * m + b.1, hb⟩
        else blockTensorEntry B₁₁ ⟨i.1 - 2 * m, by omega⟩
          ⟨2 * m + b.1 - 2 * m, by omega⟩) = B₀₁ := by
    rw [← blockTensorMatrix_blockTensorEntry B₀₁]
    congr 1; funext i b
    have hnot : ¬ (2 * m + b.1 < 2 * m) := by omega
    simp [i.isLt, hnot]
  have h10 : blockTensorMatrix (fun (a : Fin 2) (k : Fin (2 * m)) ↦
      if ha : 2 * m + a.1 < 2 * m then
        if hk : k.1 < 2 * m then blockTensorEntry B₀₀ ⟨2 * m + a.1, ha⟩ ⟨k.1, hk⟩
        else blockTensorEntry B₀₁ ⟨2 * m + a.1, ha⟩ ⟨k.1 - 2 * m, by omega⟩
      else
        if hk : k.1 < 2 * m then blockTensorEntry B₁₀ ⟨2 * m + a.1 - 2 * m, by omega⟩ ⟨k.1, hk⟩
        else blockTensorEntry B₁₁ ⟨2 * m + a.1 - 2 * m, by omega⟩
          ⟨k.1 - 2 * m, by omega⟩) = B₁₀ := by
    rw [← blockTensorMatrix_blockTensorEntry B₁₀]
    congr 1; funext a k
    have hnot : ¬ (2 * m + a.1 < 2 * m) := by omega
    simp [hnot, k.isLt]
  have h11 : blockTensorMatrix (fun (a : Fin 2) (b : Fin 2) ↦
      if ha : 2 * m + a.1 < 2 * m then
        if hb : 2 * m + b.1 < 2 * m then blockTensorEntry B₀₀ ⟨2 * m + a.1, ha⟩ ⟨2 * m + b.1, hb⟩
        else blockTensorEntry B₀₁ ⟨2 * m + a.1, ha⟩ ⟨2 * m + b.1 - 2 * m, by omega⟩
      else
        if hb : 2 * m + b.1 < 2 * m then
          blockTensorEntry B₁₀ ⟨2 * m + a.1 - 2 * m, by omega⟩ ⟨2 * m + b.1, hb⟩
        else blockTensorEntry B₁₁ ⟨2 * m + a.1 - 2 * m, by omega⟩
          ⟨2 * m + b.1 - 2 * m, by omega⟩) = B₁₁ := by
    rw [← blockTensorMatrix_blockTensorEntry B₁₁]
    congr 1; funext a b
    have hnota : ¬ (2 * m + a.1 < 2 * m) := by omega
    have hnotb : ¬ (2 * m + b.1 < 2 * m) := by omega
    simp [hnota, hnotb]
  rw [h00, h01, h10, h11, Matrix.mul_add, Matrix.mul_add]
  simp only [Matrix.mul_assoc]
  abel

/-- **Exact block residual representation**: when `0 < m`, `𝒜` is invertible, ETBAA runs `m`
steps without breakdown, and `𝒴_{2m}` solves `𝒴_{2m} - 𝒯_m * 𝒴_{2m} * 𝒯_mᵀ = ℬ_m * ℬ_mᵀ`, the
residual satisfies `ℛ_m = 𝒱̃_{2(m+1)} * extBlockResidualCore A B m Y * 𝒱̃_{2(m+1)}ᵀ`. -/
theorem extBlockLyap_res_eq {J₁ J₂ K₁ K₂ : ℕ}
    {A : Tensor4 J₁ J₂ J₁ J₂ ℝ} (hA : IsUnit A) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) {m : ℕ}
    (hm : 0 < m) (hR0 : IsUnit (etbaaR0 A B))
    (hh : ∀ r < m, IsUnit (etbaaHSubBlock A B r))
    {Y : Tensor4 K₁ (2 * m * K₂) K₁ (2 * m * K₂) ℝ}
    (hY : Y - etbaaT A B m * Y * (etbaaT A B m)ᵀ =
      extBlockLyapRHS A B m * (extBlockLyapRHS A B m)ᵀ) :
    extBlockLyapRes A B m Y =
      etbaaBasis A B (m + 1) * extBlockResidualCore A B m Y * (etbaaBasis A B (m + 1))ᵀ := by
  let V := etbaaBasis A B m
  let W := etbaaPair A B m
  have hAV : A * V = V * etbaaT A B m + W * (etbaaTSubBlock A B m * (etbaaE K₁ K₂ m)ᵀ) :=
    (etbaa_decomp hA B hR0 hh).2
  have hAVt : (A * V)ᵀ =
      (etbaaT A B m)ᵀ * Vᵀ + etbaaE K₁ K₂ m * (etbaaTSubBlock A B m)ᵀ * Wᵀ := by
    rw [hAV, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hAXAt : A * extBlockLyapApprox A B m Y * Aᵀ =
      V * (etbaaT A B m * Y * (etbaaT A B m)ᵀ) * Vᵀ +
      V * (etbaaT A B m * Y * etbaaE K₁ K₂ m * (etbaaTSubBlock A B m)ᵀ) * Wᵀ +
      W * (etbaaTSubBlock A B m * (etbaaE K₁ K₂ m)ᵀ * Y * (etbaaT A B m)ᵀ) * Vᵀ +
      W * (etbaaTSubBlock A B m * (etbaaE K₁ K₂ m)ᵀ * Y * etbaaE K₁ K₂ m *
        (etbaaTSubBlock A B m)ᵀ) * Wᵀ := by
    have hassoc : A * extBlockLyapApprox A B m Y * Aᵀ = (A * V) * Y * (A * V)ᵀ := by
      rw [extBlockLyapApprox_def]
      simp only [V, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [hassoc, hAVt, hAV]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    abel
  have hBBt : B * Bᵀ = V * (extBlockLyapRHS A B m * (extBlockLyapRHS A B m)ᵀ) * Vᵀ := by
    conv_lhs =>
      rw [← etbaaBasis_mul_extBlockLyapRHS A B hm hR0 (fun r hr ↦ hh r (by omega))]
    simp only [V, Matrix.transpose_mul, Matrix.mul_assoc]
  have hcancel : V * Y * Vᵀ - V * (etbaaT A B m * Y * (etbaaT A B m)ᵀ) * Vᵀ -
      V * (extBlockLyapRHS A B m * (extBlockLyapRHS A B m)ᵀ) * Vᵀ = 0 := by
    calc
      V * Y * Vᵀ - V * (etbaaT A B m * Y * (etbaaT A B m)ᵀ) * Vᵀ -
          V * (extBlockLyapRHS A B m * (extBlockLyapRHS A B m)ᵀ) * Vᵀ
          = V * (Y - etbaaT A B m * Y * (etbaaT A B m)ᵀ -
              extBlockLyapRHS A B m * (extBlockLyapRHS A B m)ᵀ) * Vᵀ := by
            simp only [Matrix.mul_sub, Matrix.sub_mul]
      _ = 0 := by rw [hY, sub_self, Matrix.mul_zero, Matrix.zero_mul]
  rw [extBlockLyapRes_def, hAXAt, extBlockLyapApprox_def, hBBt, extBlockResidualCore_def,
    etbaaBasis_succ_mul_extBlockTensor_mul_transpose]
  simp only [V, W, Matrix.mul_zero, Matrix.zero_mul, zero_add, Matrix.mul_neg, Matrix.neg_mul]
  calc
    V * Y * Vᵀ - _ - _
        = (V * Y * Vᵀ - V * (etbaaT A B m * Y * (etbaaT A B m)ᵀ) * Vᵀ -
            V * (extBlockLyapRHS A B m * (extBlockLyapRHS A B m)ᵀ) * Vᵀ) +
          -(V * (etbaaT A B m * Y * etbaaE K₁ K₂ m * (etbaaTSubBlock A B m)ᵀ) * Wᵀ) +
          -(W * (etbaaTSubBlock A B m * (etbaaE K₁ K₂ m)ᵀ * Y * (etbaaT A B m)ᵀ) * Vᵀ) +
          -(W * (etbaaTSubBlock A B m * (etbaaE K₁ K₂ m)ᵀ * Y * etbaaE K₁ K₂ m *
            (etbaaTSubBlock A B m)ᵀ) * Wᵀ) := by abel
    _ = _ := by rw [hcancel, zero_add]

private lemma frobenius_norm_sq_eq_sum_sq {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) :
    ‖M‖ ^ 2 = ∑ i : α, ∑ j : β, M i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  simp_rw [sq]

private lemma norm_mul_orth_mul_transpose {J₁ J₂ M₁ M₂ : ℕ}
    {V : Tensor4 J₁ J₂ M₁ M₂ ℝ} (hV : Vᵀ * V = 1) (M : Tensor4 M₁ M₂ M₁ M₂ ℝ) :
    ‖V * M * Vᵀ‖ = ‖M‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    ← tensor4Inner_self_eq_norm_sq, ← tensor4Inner_self_eq_norm_sq,
    tensor4Inner_def, tensor4Inner_def]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hmid : V * (Mᵀ * (Vᵀ * (V * (M * Vᵀ)))) = V * (Mᵀ * M) * Vᵀ := by
    simp only [← Matrix.mul_assoc Vᵀ V, hV, Matrix.one_mul, Matrix.mul_assoc]
  rw [hmid, Matrix.trace_mul_cycle, hV, Matrix.one_mul]

private lemma norm_sq_blockTensorMatrix {n₁ n₂ K₁ K₂ : ℕ}
    (G : Fin n₁ → Fin n₂ → Tensor4 K₁ K₂ K₁ K₂ ℝ) :
    ‖blockTensorMatrix G‖ ^ 2 = ∑ i : Fin n₁, ∑ j : Fin n₂, ‖G i j‖ ^ 2 := by
  simp only [frobenius_norm_sq_eq_sum_sq, Fintype.sum_prod_type]
  have hinner : ∀ (k₁ : Fin K₁) (p : Fin (n₁ * K₂)),
      (∑ i₁ : Fin K₁, ∑ q : Fin (n₂ * K₂), blockTensorMatrix G (k₁, p) (i₁, q) ^ 2) =
        ∑ j : Fin n₂, ∑ i₁ : Fin K₁, ∑ i₂ : Fin K₂,
          blockTensorMatrix G (k₁, p) (i₁, finProdFinEquiv (j, i₂)) ^ 2 := by
    intro k₁ p
    simp_rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    exact Finset.sum_comm
  simp_rw [hinner, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, blockTensorMatrix_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc
    (∑ k₁ : Fin K₁, ∑ k₂ : Fin K₂, ∑ j : Fin n₂, ∑ i₁ : Fin K₁, ∑ i₂ : Fin K₂,
        G i j (k₁, k₂) (i₁, i₂) ^ 2)
        = ∑ k₁ : Fin K₁, ∑ j : Fin n₂, ∑ k₂ : Fin K₂, ∑ i₁ : Fin K₁, ∑ i₂ : Fin K₂,
            G i j (k₁, k₂) (i₁, i₂) ^ 2 :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ j : Fin n₂, ∑ k₁ : Fin K₁, ∑ k₂ : Fin K₂, ∑ i₁ : Fin K₁, ∑ i₂ : Fin K₂,
            G i j (k₁, k₂) (i₁, i₂) ^ 2 := Finset.sum_comm

private lemma sum_fin_two_mul_succ {α : Type*} [AddCommMonoid α] (m : ℕ)
    (f : Fin (2 * (m + 1)) → α) :
    (∑ i : Fin (2 * (m + 1)), f i) =
      (∑ i : Fin (2 * m), f ⟨i.1, by omega⟩) +
      (∑ a : Fin 2, f ⟨2 * m + a.1, by omega⟩) := by
  have heq : (∑ i : Fin (2 * (m + 1)), f i) =
      ∑ i : Fin (2 * m + 2), f ⟨i.1, by omega⟩ := by
    rw [← Equiv.sum_comp (finCongr (show 2 * (m + 1) = 2 * m + 2 by omega))]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  rw [heq, Fin.sum_univ_add]
  rfl

private lemma norm_sq_extBlockTensor {K₁ K₂ m : ℕ}
    (B₀₀ : Tensor4 K₁ (2 * m * K₂) K₁ (2 * m * K₂) ℝ)
    (B₀₁ : Tensor4 K₁ (2 * m * K₂) K₁ (2 * K₂) ℝ)
    (B₁₀ : Tensor4 K₁ (2 * K₂) K₁ (2 * m * K₂) ℝ)
    (B₁₁ : Tensor4 K₁ (2 * K₂) K₁ (2 * K₂) ℝ) :
    ‖extBlockTensor B₀₀ B₀₁ B₁₀ B₁₁‖ ^ 2 =
      ‖B₀₀‖ ^ 2 + ‖B₀₁‖ ^ 2 + ‖B₁₀‖ ^ 2 + ‖B₁₁‖ ^ 2 := by
  rw [extBlockTensor_def, norm_sq_blockTensorMatrix, sum_fin_two_mul_succ]
  simp_rw [sum_fin_two_mul_succ]
  have h00 : (∑ i : Fin (2 * m), ∑ j : Fin (2 * m),
      ‖if hi : i.1 < 2 * m then
          if hj : j.1 < 2 * m then blockTensorEntry B₀₀ ⟨i.1, hi⟩ ⟨j.1, hj⟩
          else blockTensorEntry B₀₁ ⟨i.1, hi⟩ ⟨j.1 - 2 * m, by omega⟩
        else
          if hj : j.1 < 2 * m then blockTensorEntry B₁₀ ⟨i.1 - 2 * m, by omega⟩ ⟨j.1, hj⟩
          else blockTensorEntry B₁₁ ⟨i.1 - 2 * m, by omega⟩ ⟨j.1 - 2 * m, by omega⟩‖ ^ 2) =
      ‖B₀₀‖ ^ 2 := by
    conv_rhs => rw [← blockTensorMatrix_blockTensorEntry B₀₀, norm_sq_blockTensorMatrix]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by simp [i.isLt, j.isLt]
  have h01 : (∑ i : Fin (2 * m), ∑ b : Fin 2,
      ‖if hi : i.1 < 2 * m then
          if hb : 2 * m + b.1 < 2 * m then blockTensorEntry B₀₀ ⟨i.1, hi⟩ ⟨2 * m + b.1, hb⟩
          else blockTensorEntry B₀₁ ⟨i.1, hi⟩ ⟨2 * m + b.1 - 2 * m, by omega⟩
        else
          if hb : 2 * m + b.1 < 2 * m then
            blockTensorEntry B₁₀ ⟨i.1 - 2 * m, by omega⟩ ⟨2 * m + b.1, hb⟩
          else blockTensorEntry B₁₁ ⟨i.1 - 2 * m, by omega⟩
            ⟨2 * m + b.1 - 2 * m, by omega⟩‖ ^ 2) = ‖B₀₁‖ ^ 2 := by
    conv_rhs => rw [← blockTensorMatrix_blockTensorEntry B₀₁, norm_sq_blockTensorMatrix]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun b _ ↦ by
      simp [i.isLt, show ¬ (2 * m + b.1 < 2 * m) by omega]
  have h10 : (∑ a : Fin 2, ∑ j : Fin (2 * m),
      ‖if ha : 2 * m + a.1 < 2 * m then
          if hj : j.1 < 2 * m then blockTensorEntry B₀₀ ⟨2 * m + a.1, ha⟩ ⟨j.1, hj⟩
          else blockTensorEntry B₀₁ ⟨2 * m + a.1, ha⟩ ⟨j.1 - 2 * m, by omega⟩
        else
          if hj : j.1 < 2 * m then blockTensorEntry B₁₀ ⟨2 * m + a.1 - 2 * m, by omega⟩ ⟨j.1, hj⟩
          else blockTensorEntry B₁₁ ⟨2 * m + a.1 - 2 * m, by omega⟩
            ⟨j.1 - 2 * m, by omega⟩‖ ^ 2) = ‖B₁₀‖ ^ 2 := by
    conv_rhs => rw [← blockTensorMatrix_blockTensorEntry B₁₀, norm_sq_blockTensorMatrix]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      simp [show ¬ (2 * m + a.1 < 2 * m) by omega, j.isLt]
  have h11 : (∑ a : Fin 2, ∑ b : Fin 2,
      ‖if ha : 2 * m + a.1 < 2 * m then
          if hb : 2 * m + b.1 < 2 * m then
            blockTensorEntry B₀₀ ⟨2 * m + a.1, ha⟩ ⟨2 * m + b.1, hb⟩
          else blockTensorEntry B₀₁ ⟨2 * m + a.1, ha⟩ ⟨2 * m + b.1 - 2 * m, by omega⟩
        else
          if hb : 2 * m + b.1 < 2 * m then
            blockTensorEntry B₁₀ ⟨2 * m + a.1 - 2 * m, by omega⟩ ⟨2 * m + b.1, hb⟩
          else blockTensorEntry B₁₁ ⟨2 * m + a.1 - 2 * m, by omega⟩
            ⟨2 * m + b.1 - 2 * m, by omega⟩‖ ^ 2) = ‖B₁₁‖ ^ 2 := by
    conv_rhs => rw [← blockTensorMatrix_blockTensorEntry B₁₁, norm_sq_blockTensorMatrix]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
      simp [show ¬ (2 * m + a.1 < 2 * m) by omega, show ¬ (2 * m + b.1 < 2 * m) by omega]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h00, h01, h10, h11]
  ring

/-- **Exact residual Frobenius norm identity (general asymmetric `𝒴_{2m}`)**:
when `𝒴_{2m}` solves `𝒴_{2m} - 𝒯_m * 𝒴_{2m} * 𝒯_mᵀ = ℬ_m * ℬ_mᵀ`, the residual norm equals
`√(‖𝒯_m 𝒴_{2m} ℰ_{2m} 𝒯_{m+1,m}ᵀ‖² + ‖𝒯_{m+1,m} ℰ_{2m}ᵀ 𝒴_{2m} 𝒯_mᵀ‖² +`
`‖𝒯_{m+1,m} ℰ_{2m}ᵀ 𝒴_{2m} ℰ_{2m} 𝒯_{m+1,m}ᵀ‖²)`. -/
theorem extBlockLyap_res_norm_eq_general {J₁ J₂ K₁ K₂ : ℕ}
    {A : Tensor4 J₁ J₂ J₁ J₂ ℝ} (hA : IsUnit A) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) {m : ℕ}
    (hm : 0 < m) (hR0 : IsUnit (etbaaR0 A B))
    (hh : ∀ r < m, IsUnit (etbaaHSubBlock A B r))
    {Y : Tensor4 K₁ (2 * m * K₂) K₁ (2 * m * K₂) ℝ}
    (hY : Y - etbaaT A B m * Y * (etbaaT A B m)ᵀ =
      extBlockLyapRHS A B m * (extBlockLyapRHS A B m)ᵀ) :
    ‖extBlockLyapRes A B m Y‖ =
      Real.sqrt
        (‖etbaaT A B m * Y * etbaaE K₁ K₂ m * (etbaaTSubBlock A B m)ᵀ‖ ^ 2 +
          ‖etbaaTSubBlock A B m * (etbaaE K₁ K₂ m)ᵀ * Y * (etbaaT A B m)ᵀ‖ ^ 2 +
          ‖etbaaTSubBlock A B m * (etbaaE K₁ K₂ m)ᵀ * Y * etbaaE K₁ K₂ m *
            (etbaaTSubBlock A B m)ᵀ‖ ^ 2) := by
  have horth := etbaaBasis_succ_transpose_mul_self A B hR0 hh
  rw [extBlockLyap_res_eq hA B hm hR0 hh hY, norm_mul_orth_mul_transpose horth,
    ← Real.sqrt_sq (norm_nonneg _), extBlockResidualCore_def, norm_sq_extBlockTensor]
  simp [norm_neg]

/-- **Exact residual Frobenius norm identity for symmetric `𝒴_{2m}`**:
when `𝒴_{2m}ᵀ = 𝒴_{2m}` and `𝒴_{2m} - 𝒯_m * 𝒴_{2m} * 𝒯_mᵀ = ℬ_m * ℬ_mᵀ`,
`‖ℛ_m‖ = √(2 * ‖𝒯_m 𝒴_{2m} ℰ_{2m} 𝒯_{m+1,m}ᵀ‖² +`
`‖𝒯_{m+1,m} ℰ_{2m}ᵀ 𝒴_{2m} ℰ_{2m} 𝒯_{m+1,m}ᵀ‖²)`. -/
theorem extBlockLyap_res_norm_eq {J₁ J₂ K₁ K₂ : ℕ}
    {A : Tensor4 J₁ J₂ J₁ J₂ ℝ} (hA : IsUnit A) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) {m : ℕ}
    (hm : 0 < m) (hR0 : IsUnit (etbaaR0 A B))
    (hh : ∀ r < m, IsUnit (etbaaHSubBlock A B r))
    {Y : Tensor4 K₁ (2 * m * K₂) K₁ (2 * m * K₂) ℝ}
    (hY_symm : Yᵀ = Y)
    (hY : Y - etbaaT A B m * Y * (etbaaT A B m)ᵀ =
      extBlockLyapRHS A B m * (extBlockLyapRHS A B m)ᵀ) :
    ‖extBlockLyapRes A B m Y‖ =
      Real.sqrt
        (2 * ‖etbaaT A B m * Y * etbaaE K₁ K₂ m * (etbaaTSubBlock A B m)ᵀ‖ ^ 2 +
          ‖etbaaTSubBlock A B m * (etbaaE K₁ K₂ m)ᵀ * Y * etbaaE K₁ K₂ m *
            (etbaaTSubBlock A B m)ᵀ‖ ^ 2) := by
  rw [extBlockLyap_res_norm_eq_general hA B hm hR0 hh hY]
  have htr : (etbaaT A B m * Y * etbaaE K₁ K₂ m * (etbaaTSubBlock A B m)ᵀ)ᵀ =
      etbaaTSubBlock A B m * (etbaaE K₁ K₂ m)ᵀ * Y * (etbaaT A B m)ᵀ := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hY_symm, Matrix.mul_assoc]
  have hnorm : ‖etbaaTSubBlock A B m * (etbaaE K₁ K₂ m)ᵀ * Y * (etbaaT A B m)ᵀ‖ =
      ‖etbaaT A B m * Y * etbaaE K₁ K₂ m * (etbaaTSubBlock A B m)ᵀ‖ := by
    rw [← htr, Matrix.frobenius_norm_transpose]
  rw [hnorm]
  ring_nf

/-- **Spectral corollary for the residual Frobenius norm**: under pairwise eigenvalue
non-resonance `μ * ν ≠ 1` of `𝒯_m`, any solution `𝒴_{2m}` to the reduced Lyapunov equation is
automatically symmetric (`𝒴_{2m}ᵀ = 𝒴_{2m}`), so the symmetric residual norm formula holds
unconditionally. -/
theorem extBlockLyap_res_norm_eq_of_eig {J₁ J₂ K₁ K₂ : ℕ}
    {A : Tensor4 J₁ J₂ J₁ J₂ ℝ} (hA : IsUnit A) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) {m : ℕ}
    (hm : 0 < m) (hR0 : IsUnit (etbaaR0 A B))
    (hh : ∀ r < m, IsUnit (etbaaHSubBlock A B r))
    (hspec : ∀ μ ν : ℂ,
      IsTensorEigenvalue (tensor4ToTensor K₁ (2 * m * K₂) K₁ (2 * m * K₂) ℝ (etbaaT A B m)) μ →
      IsTensorEigenvalue (tensor4ToTensor K₁ (2 * m * K₂) K₁ (2 * m * K₂) ℝ (etbaaT A B m)) ν →
      μ * ν ≠ 1)
    {Y : Tensor4 K₁ (2 * m * K₂) K₁ (2 * m * K₂) ℝ}
    (hY : Y - etbaaT A B m * Y * (etbaaT A B m)ᵀ =
      extBlockLyapRHS A B m * (extBlockLyapRHS A B m)ᵀ) :
    ‖extBlockLyapRes A B m Y‖ =
      Real.sqrt
        (2 * ‖etbaaT A B m * Y * etbaaE K₁ K₂ m * (etbaaTSubBlock A B m)ᵀ‖ ^ 2 +
          ‖etbaaTSubBlock A B m * (etbaaE K₁ K₂ m)ᵀ * Y * etbaaE K₁ K₂ m *
            (etbaaTSubBlock A B m)ᵀ‖ ^ 2) := by
  have hQ_symm : (extBlockLyapRHS A B m * (extBlockLyapRHS A B m)ᵀ)ᵀ =
      extBlockLyapRHS A B m * (extBlockLyapRHS A B m)ᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  exact extBlockLyap_res_norm_eq hA B hm hR0 hh
    (discreteLyapunov_transpose_eq_self (etbaaT A B m) hspec hQ_symm hY) hY

/-! ### 3. Einstein-Product Tensor SVD and Exact Frobenius Truncation Error -/

/-- **Brazell 4th-order tensor SVD via Einstein product**: every square 4th-order tensor
`Y : Tensor4 M₁ M₂ M₁ M₂ ℝ` admits a decomposition `Y = P * Σ * Qᵀ` with orthogonal tensors
`P, Q` (`Pᵀ * P = 1`, `Qᵀ * Q = 1`) and diagonal singular-value tensor
`Σ = Ψ⁻¹(diag(σ))` whose singular values `σ` are nonnegative and nonincreasing. -/
theorem exists_tensor4_svd {M₁ M₂ : ℕ} (Y : Tensor4 M₁ M₂ M₁ M₂ ℝ) :
    ∃ (P Q : Tensor4 M₁ M₂ M₁ M₂ ℝ) (σ : Fin (M₁ * M₂) → ℝ),
      Pᵀ * P = 1 ∧
      Qᵀ * Q = 1 ∧
      (∀ i, 0 ≤ σ i) ∧
      Antitone σ ∧
      IsDiagonalTensor4 ((psiUnfold4 M₁ M₂ M₁ M₂ ℝ).symm (Matrix.diagonal σ)) ∧
      Y = P * (psiUnfold4 M₁ M₂ M₁ M₂ ℝ).symm (Matrix.diagonal σ) * Qᵀ := by
  let ψ := psiUnfold4 M₁ M₂ M₁ M₂ ℝ
  obtain ⟨U, V₀, hM⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary (ψ Y)
  let σ : Fin (M₁ * M₂) → ℝ := fun i ↦ (Matrix.toEuclideanLin (ψ Y)).singularValues i
  have hσ_nonneg : ∀ i, 0 ≤ σ i := fun i ↦ LinearMap.singularValues_nonneg _ i
  have hσ_anti : Antitone σ := fun _ _ hij ↦ LinearMap.singularValues_antitone _ hij
  let P : Tensor4 M₁ M₂ M₁ M₂ ℝ := ψ.symm (U : Matrix (Fin (M₁ * M₂)) (Fin (M₁ * M₂)) ℝ)
  let Q₀ : Matrix.unitaryGroup (Fin (M₁ * M₂)) ℝ := star V₀
  let Q : Tensor4 M₁ M₂ M₁ M₂ ℝ := ψ.symm (Q₀ : Matrix (Fin (M₁ * M₂)) (Fin (M₁ * M₂)) ℝ)
  have hUtU : (U : Matrix (Fin (M₁ * M₂)) (Fin (M₁ * M₂)) ℝ)ᵀ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff'.mp U.2
  have hQtQ_mat : (Q₀ : Matrix (Fin (M₁ * M₂)) (Fin (M₁ * M₂)) ℝ)ᵀ * Q₀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff'.mp Q₀.2
  have hQ₀_tr : (Q₀ : Matrix (Fin (M₁ * M₂)) (Fin (M₁ * M₂)) ℝ)ᵀ = V₀ := by
    rw [Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
  refine ⟨P, Q, σ, ?_, ?_, hσ_nonneg, hσ_anti, ?_, ?_⟩
  · apply ψ.injective
    rw [psiUnfold4_mul, psiUnfold4_transpose, ψ.apply_symm_apply, psiUnfold4_one]
    exact hUtU
  · apply ψ.injective
    rw [psiUnfold4_mul, psiUnfold4_transpose, ψ.apply_symm_apply, psiUnfold4_one]
    exact hQtQ_mat
  · rw [isDiagonalTensor4_iff_psiUnfold4_isDiag, ψ.apply_symm_apply]
    exact Matrix.isDiag_diagonal σ
  · apply ψ.injective
    rw [psiUnfold4_mul, psiUnfold4_mul, psiUnfold4_transpose, ψ.apply_symm_apply,
      ψ.apply_symm_apply, ψ.apply_symm_apply, hQ₀_tr]
    exact hM

/-- Extract the first `r` unfolded columns (`r ≤ M₁ * M₂`) of `U : Tensor4 M₁ M₂ M₁ M₂ ℝ` as a
4th-order tensor `Tensor4 M₁ M₂ 1 r ℝ`. -/
def tensor4TruncCols {M₁ M₂ r : ℕ} (hr : r ≤ M₁ * M₂)
    (U : Tensor4 M₁ M₂ M₁ M₂ ℝ) : Tensor4 M₁ M₂ 1 r ℝ :=
  Matrix.of fun i q ↦
    psiUnfold4 M₁ M₂ M₁ M₂ ℝ U (colMajorProdEquiv M₁ M₂ i)
      ⟨q.2.1, lt_of_lt_of_le q.2.isLt hr⟩

theorem tensor4TruncCols_def {M₁ M₂ r : ℕ} (hr : r ≤ M₁ * M₂)
    (U : Tensor4 M₁ M₂ M₁ M₂ ℝ) :
    tensor4TruncCols hr U =
      Matrix.of fun i q ↦
        psiUnfold4 M₁ M₂ M₁ M₂ ℝ U (colMajorProdEquiv M₁ M₂ i)
          ⟨q.2.1, lt_of_lt_of_le q.2.isLt hr⟩ := by rfl

@[simp]
theorem tensor4TruncCols_apply {M₁ M₂ r : ℕ} (hr : r ≤ M₁ * M₂)
    (U : Tensor4 M₁ M₂ M₁ M₂ ℝ) (i : Fin M₁ × Fin M₂) (q : Fin 1 × Fin r) :
    tensor4TruncCols hr U i q =
      psiUnfold4 M₁ M₂ M₁ M₂ ℝ U (colMajorProdEquiv M₁ M₂ i)
        ⟨q.2.1, lt_of_lt_of_le q.2.isLt hr⟩ := by rfl

/-- Diagonal `1 × r × 1 × r` 4th-order tensor with diagonal entries `d : Fin r → ℝ`. -/
def tensor4Diag1 {r : ℕ} (d : Fin r → ℝ) : Tensor4 1 r 1 r ℝ :=
  Matrix.diagonal fun q ↦ d q.2

theorem tensor4Diag1_def {r : ℕ} (d : Fin r → ℝ) :
    tensor4Diag1 d = Matrix.diagonal fun q ↦ d q.2 := by rfl

@[simp]
theorem tensor4Diag1_apply {r : ℕ} (d : Fin r → ℝ) (p q : Fin 1 × Fin r) :
    tensor4Diag1 d p q = if p = q then d p.2 else 0 := by
  rw [tensor4Diag1_def, Matrix.diagonal_apply]

/-- Left low-rank factor `𝒵_1 = 𝒱̃_{2m} * (𝒫_r * Σ_r^{1/2})` in `ℝ^{J₁ × J₂ × R₁ × R₂}`. -/
noncomputable def extBlockLyapLeftFactor {J₁ J₂ K₁ K₂ R₁ R₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (m : ℕ)
    (P_r : Tensor4 K₁ (2 * m * K₂) R₁ R₂ ℝ) (S_half : Tensor4 R₁ R₂ R₁ R₂ ℝ) :
    Tensor4 J₁ J₂ R₁ R₂ ℝ :=
  etbaaBasis A B m * (P_r * S_half)

theorem extBlockLyapLeftFactor_def {J₁ J₂ K₁ K₂ R₁ R₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (m : ℕ)
    (P_r : Tensor4 K₁ (2 * m * K₂) R₁ R₂ ℝ) (S_half : Tensor4 R₁ R₂ R₁ R₂ ℝ) :
    extBlockLyapLeftFactor A B m P_r S_half = etbaaBasis A B m * (P_r * S_half) := by rfl

/-- Right low-rank factor `𝒵_2 = 𝒱̃_{2m} * (𝒬_r * (Σ_r^{1/2})ᵀ)` in `ℝ^{J₁ × J₂ × R₁ × R₂}`,
defined so that `𝒵_1 * 𝒵_2ᵀ = 𝒱̃_{2m} * (𝒫_r * Σ_r * 𝒬_rᵀ) * 𝒱̃_{2m}ᵀ`. -/
noncomputable def extBlockLyapRightFactor {J₁ J₂ K₁ K₂ R₁ R₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (m : ℕ)
    (Q_r : Tensor4 K₁ (2 * m * K₂) R₁ R₂ ℝ) (S_half : Tensor4 R₁ R₂ R₁ R₂ ℝ) :
    Tensor4 J₁ J₂ R₁ R₂ ℝ :=
  etbaaBasis A B m * (Q_r * S_halfᵀ)

theorem extBlockLyapRightFactor_def {J₁ J₂ K₁ K₂ R₁ R₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (m : ℕ)
    (Q_r : Tensor4 K₁ (2 * m * K₂) R₁ R₂ ℝ) (S_half : Tensor4 R₁ R₂ R₁ R₂ ℝ) :
    extBlockLyapRightFactor A B m Q_r S_half = etbaaBasis A B m * (Q_r * S_halfᵀ) := by rfl

/-- Product of truncated tensor SVD factors equals the projected rank-truncated approximation:
`𝒵_1 * 𝒵_2ᵀ = extBlockLyapApprox A B m (𝒫_r * (S_half * S_half) * 𝒬_rᵀ)`. -/
theorem extBlockLyapLeftFactor_mul_transpose {J₁ J₂ K₁ K₂ R₁ R₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (m : ℕ)
    (P_r Q_r : Tensor4 K₁ (2 * m * K₂) R₁ R₂ ℝ) (S_half : Tensor4 R₁ R₂ R₁ R₂ ℝ) :
    extBlockLyapLeftFactor A B m P_r S_half *
        (extBlockLyapRightFactor A B m Q_r S_half)ᵀ =
      extBlockLyapApprox A B m (P_r * (S_half * S_half) * Q_rᵀ) := by
  rw [extBlockLyapLeftFactor_def, extBlockLyapRightFactor_def, extBlockLyapApprox_def]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

private lemma psiUnfold4_svd_sub_trunc_eq {M₁ M₂ r : ℕ} (hr : r ≤ M₁ * M₂)
    (P Q : Tensor4 M₁ M₂ M₁ M₂ ℝ) (σ : Fin (M₁ * M₂) → ℝ) :
    let ψ := psiUnfold4 M₁ M₂ M₁ M₂ ℝ
    let Sigma_r := tensor4Diag1 fun j : Fin r ↦ σ ⟨j.1, lt_of_lt_of_le j.isLt hr⟩
    ψ (P * ψ.symm (Matrix.diagonal σ) * Qᵀ -
        tensor4TruncCols hr P * Sigma_r * (tensor4TruncCols hr Q)ᵀ) =
      ψ P * Matrix.diagonal (fun j : Fin (M₁ * M₂) ↦ if r ≤ (j : ℕ) then σ j else 0) *
        (ψ Q)ᵀ := by
  intro ψ Sigma_r
  have hfull : ψ (P * ψ.symm (Matrix.diagonal σ) * Qᵀ) = ψ P * Matrix.diagonal σ * (ψ Q)ᵀ := by
    rw [psiUnfold4_mul, psiUnfold4_mul, psiUnfold4_transpose, ψ.apply_symm_apply]
  rw [map_sub, hfull]
  ext p q
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have htrunc_entry :
      ψ (tensor4TruncCols hr P * Sigma_r * (tensor4TruncCols hr Q)ᵀ) p q =
        ∑ j : Fin r,
          ψ P p ⟨j.1, lt_of_lt_of_le j.isLt hr⟩ *
            σ ⟨j.1, lt_of_lt_of_le j.isLt hr⟩ *
            ψ Q q ⟨j.1, lt_of_lt_of_le j.isLt hr⟩ := by
    dsimp only [ψ]
    rw [psiUnfold4_apply]
    simp only [Sigma_r, tensor4Diag1_def, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.transpose_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Fintype.sum_prod_type, Fin.sum_univ_one, tensor4TruncCols_apply,
      (colMajorProdEquiv M₁ M₂).apply_symm_apply]
  have hfilter :
      (∑ j : Fin (M₁ * M₂),
          if (j : ℕ) < r then ψ P p j * σ j * ψ Q q j else 0) =
        ∑ j : Fin r,
          ψ P p ⟨j.1, lt_of_lt_of_le j.isLt hr⟩ *
            σ ⟨j.1, lt_of_lt_of_le j.isLt hr⟩ *
            ψ Q q ⟨j.1, lt_of_lt_of_le j.isLt hr⟩ := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij
      (fun (j : Fin (M₁ * M₂)) hj ↦ (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin r))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun (j : Fin r) _ ↦ ⟨⟨j.1, lt_of_lt_of_le j.isLt hr⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [htrunc_entry, ← hfilter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : (j : ℕ) < r
  · simp [hj, show ¬ r ≤ (j : ℕ) by omega]
  · simp [hj, show r ≤ (j : ℕ) by omega]

private lemma frobenius_norm_sq_mul_orth {n : ℕ}
    {U V : Matrix (Fin n) (Fin n) ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (D : Matrix (Fin n) (Fin n) ℝ) :
    ‖U * D * Vᵀ‖ ^ 2 = ‖D‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.mul_assoc]
  have hmid : V * (Dᵀ * (Uᵀ * (U * (D * Vᵀ)))) = V * (Dᵀ * D) * Vᵀ := by
    simp only [← Matrix.mul_assoc Uᵀ U, hU, Matrix.one_mul, Matrix.mul_assoc]
  rw [hmid, Matrix.trace_mul_cycle, hV, Matrix.one_mul]

/-- **Exact Frobenius norm of rank-`r` tensor SVD truncation**:
for any tensor SVD `Y = P * Ψ⁻¹(diag(σ)) * Qᵀ` with `Pᵀ * P = 1` and `Qᵀ * Q = 1`,
`‖Y - 𝒫_r * Σ_r * 𝒬_rᵀ‖ = √(∑_{r ≤ j} σ_j²)`. -/
theorem tensor4_svd_trunc_norm_eq {M₁ M₂ r : ℕ}
    {P Q : Tensor4 M₁ M₂ M₁ M₂ ℝ} (hP : Pᵀ * P = 1) (hQ : Qᵀ * Q = 1)
    (σ : Fin (M₁ * M₂) → ℝ) (hr : r ≤ M₁ * M₂)
    {Y : Tensor4 M₁ M₂ M₁ M₂ ℝ}
    (hY : Y = P * (psiUnfold4 M₁ M₂ M₁ M₂ ℝ).symm (Matrix.diagonal σ) * Qᵀ) :
    let P_r := tensor4TruncCols hr P
    let Q_r := tensor4TruncCols hr Q
    let Sigma_r := tensor4Diag1 fun j : Fin r ↦ σ ⟨j.1, lt_of_lt_of_le j.isLt hr⟩
    ‖Y - P_r * Sigma_r * Q_rᵀ‖ =
      Real.sqrt (∑ j : Fin (M₁ * M₂), if r ≤ (j : ℕ) then σ j ^ 2 else 0) := by
  intro P_r Q_r Sigma_r
  let ψ := psiUnfold4 M₁ M₂ M₁ M₂ ℝ
  have hUtU : (ψ P)ᵀ * ψ P = 1 := by
    rw [← psiUnfold4_transpose, ← psiUnfold4_mul, hP, psiUnfold4_one]
  have hVtV : (ψ Q)ᵀ * ψ Q = 1 := by
    rw [← psiUnfold4_transpose, ← psiUnfold4_mul, hQ, psiUnfold4_one]
  have hsq : ‖Y - P_r * Sigma_r * Q_rᵀ‖ ^ 2 =
      ∑ j : Fin (M₁ * M₂), if r ≤ (j : ℕ) then σ j ^ 2 else 0 := by
    rw [← psiUnfold4_norm (Y - P_r * Sigma_r * Q_rᵀ), hY]
    change ‖ψ (P * ψ.symm (Matrix.diagonal σ) * Qᵀ - P_r * Sigma_r * Q_rᵀ)‖ ^ 2 = _
    rw [psiUnfold4_svd_sub_trunc_eq hr P Q σ, frobenius_norm_sq_mul_orth hUtU hVtV,
      frobenius_norm_sq_eq_sum_sq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single j]
    · by_cases hj : r ≤ (j : ℕ) <;> simp [hj]
    · intro k _ hkj; simp [hkj.symm]
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ _))
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- **Constructive tensor SVD factorization of `𝒴_{2m}` and `dtol`-cutoff rank `r`**:
every `Y : Tensor4 K₁ (2 * m * K₂) K₁ (2 * m * K₂) ℝ` admits a Brazell tensor SVD
`Y = P * Ψ⁻¹(diag(σ)) * Qᵀ` with `0 ≤ σ₀ ≥ σ₁ ≥ …` and a cutoff rank
`r ≤ K₁ * (2 * m * K₂)` characterized by `(i : ℕ) < r ↔ dtol ≤ σ i`, satisfying
`𝒵_1 * 𝒵_2ᵀ = extBlockLyapApprox A B m (𝒫_r * Σ_r * 𝒬_rᵀ)`. -/
theorem exists_extBlockLyap_svd_factors {J₁ J₂ K₁ K₂ m : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ)
    (Y : Tensor4 K₁ (2 * m * K₂) K₁ (2 * m * K₂) ℝ) (dtol : ℝ) :
    ∃ (P Q : Tensor4 K₁ (2 * m * K₂) K₁ (2 * m * K₂) ℝ)
      (σ : Fin (K₁ * (2 * m * K₂)) → ℝ)
      (r : ℕ) (hr : r ≤ K₁ * (2 * m * K₂)),
      Pᵀ * P = 1 ∧
      Qᵀ * Q = 1 ∧
      (∀ i, 0 ≤ σ i) ∧
      Antitone σ ∧
      IsDiagonalTensor4
        ((psiUnfold4 K₁ (2 * m * K₂) K₁ (2 * m * K₂) ℝ).symm (Matrix.diagonal σ)) ∧
      Y = P * (psiUnfold4 K₁ (2 * m * K₂) K₁ (2 * m * K₂) ℝ).symm (Matrix.diagonal σ) * Qᵀ ∧
      (∀ i : Fin (K₁ * (2 * m * K₂)), (i : ℕ) < r ↔ dtol ≤ σ i) ∧
      let P_r := tensor4TruncCols hr P
      let Q_r := tensor4TruncCols hr Q
      let Sigma_r := tensor4Diag1 fun j : Fin r ↦ σ ⟨j.1, lt_of_lt_of_le j.isLt hr⟩
      let S_half := tensor4Diag1 fun j : Fin r ↦ Real.sqrt (σ ⟨j.1, lt_of_lt_of_le j.isLt hr⟩)
      extBlockLyapLeftFactor A B m P_r S_half *
          (extBlockLyapRightFactor A B m Q_r S_half)ᵀ =
        extBlockLyapApprox A B m (P_r * Sigma_r * Q_rᵀ) := by
  classical
  obtain ⟨P, Q, σ, hP, hQ, hσ_nonneg, hσ_anti, hdiag, hY⟩ := exists_tensor4_svd Y
  let N := K₁ * (2 * m * K₂)
  let s : Finset (Fin N) := Finset.univ.filter fun i ↦ dtol ≤ σ i
  let r : ℕ := s.card
  have hr : r ≤ N := by
    simpa [r] using (s.card_le_univ.trans_eq (Fintype.card_fin N))
  have hcut : ∀ i : Fin N, (i : ℕ) < r ↔ dtol ≤ σ i := by
    intro i
    constructor
    · intro hi_lt
      by_contra hlt
      have hsub : s ⊆ Finset.univ.filter fun j : Fin N ↦ (j : ℕ) < i.1 := by
        intro j hj
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        by_contra hij
        have hj_ge : i ≤ j := Fin.le_def.mpr (not_lt.mp hij)
        exact hlt ((Finset.mem_filter.mp hj).2.trans (hσ_anti hj_ge))
      have hcard : r ≤ i.1 := (Finset.card_le_card hsub).trans_eq <| by
        rw [show (Finset.univ.filter fun j : Fin N ↦ (j : ℕ) < i.1) = Finset.Iio i from by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
          exact Fin.lt_def.symm]
        exact Fin.card_Iio i
      omega
    · intro hdt
      have hsub : Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) ≤ i.1) ⊆ s := by
        intro j hj
        have hji : j ≤ i := Fin.le_def.mpr (Finset.mem_filter.mp hj).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdt.trans (hσ_anti hji)⟩
      have hcard : i.1 + 1 ≤ r := by
        have hIic : (Finset.univ.filter fun j : Fin N ↦ (j : ℕ) ≤ i.1) = Finset.Iic i := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic]
          exact Fin.le_def.symm
        have hc := Finset.card_le_card hsub
        rwa [hIic, Fin.card_Iic] at hc
      omega
  refine ⟨P, Q, σ, r, hr, hP, hQ, hσ_nonneg, hσ_anti, hdiag, hY, hcut, ?_⟩
  dsimp only
  rw [extBlockLyapLeftFactor_mul_transpose]
  have hS : (tensor4Diag1 fun j : Fin r ↦ Real.sqrt (σ ⟨j.1, lt_of_lt_of_le j.isLt hr⟩)) *
      (tensor4Diag1 fun j : Fin r ↦ Real.sqrt (σ ⟨j.1, lt_of_lt_of_le j.isLt hr⟩)) =
      tensor4Diag1 fun j : Fin r ↦ σ ⟨j.1, lt_of_lt_of_le j.isLt hr⟩ := by
    rw [tensor4Diag1_def, tensor4Diag1_def, Matrix.diagonal_mul_diagonal]
    ext p q
    rw [Matrix.diagonal_apply, Matrix.diagonal_apply]
    split_ifs with hpq
    · exact Real.mul_self_sqrt (hσ_nonneg _)
    · rfl
  rw [hS]

/-- **Exact Frobenius truncation error equality (valid for all `K₁, K₂`)**:
when `(etbaaBasis A B m)ᵀ * etbaaBasis A B m = 1`, the Frobenius distance between `𝒳_m` and its
rank-`r` factored SVD approximation `𝒵_1 * 𝒵_2ᵀ` equals `√(∑_{r ≤ j} σ_j²)` identically. -/
theorem extBlockLyap_svd_trunc_norm_eq {J₁ J₂ K₁ K₂ m r : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ)
    (hV : (etbaaBasis A B m)ᵀ * etbaaBasis A B m = 1)
    {P Q : Tensor4 K₁ (2 * m * K₂) K₁ (2 * m * K₂) ℝ} (hP : Pᵀ * P = 1) (hQ : Qᵀ * Q = 1)
    {σ : Fin (K₁ * (2 * m * K₂)) → ℝ} (hσ : ∀ i, 0 ≤ σ i)
    (hr : r ≤ K₁ * (2 * m * K₂))
    {Y : Tensor4 K₁ (2 * m * K₂) K₁ (2 * m * K₂) ℝ}
    (hY : Y = P * (psiUnfold4 K₁ (2 * m * K₂) K₁ (2 * m * K₂) ℝ).symm (Matrix.diagonal σ) * Qᵀ) :
    let P_r := tensor4TruncCols hr P
    let Q_r := tensor4TruncCols hr Q
    let S_half := tensor4Diag1 fun j : Fin r ↦ Real.sqrt (σ ⟨j.1, lt_of_lt_of_le j.isLt hr⟩)
    let Z₁ := extBlockLyapLeftFactor A B m P_r S_half
    let Z₂ := extBlockLyapRightFactor A B m Q_r S_half
    ‖extBlockLyapApprox A B m Y - Z₁ * Z₂ᵀ‖ =
      Real.sqrt (∑ j : Fin (K₁ * (2 * m * K₂)), if r ≤ (j : ℕ) then σ j ^ 2 else 0) := by
  intro P_r Q_r S_half Z₁ Z₂
  let Sigma_r := tensor4Diag1 fun j : Fin r ↦ σ ⟨j.1, lt_of_lt_of_le j.isLt hr⟩
  have hS : S_half * S_half = Sigma_r := by
    dsimp only [S_half, Sigma_r]
    rw [tensor4Diag1_def, tensor4Diag1_def, Matrix.diagonal_mul_diagonal]
    ext p q
    rw [Matrix.diagonal_apply, Matrix.diagonal_apply]
    split_ifs with hpq
    · exact Real.mul_self_sqrt (hσ _)
    · rfl
  have hZ : Z₁ * Z₂ᵀ = extBlockLyapApprox A B m (P_r * Sigma_r * Q_rᵀ) := by
    dsimp only [Z₁, Z₂]
    rw [extBlockLyapLeftFactor_mul_transpose, hS]
  have hdiff : extBlockLyapApprox A B m Y - Z₁ * Z₂ᵀ =
      etbaaBasis A B m * (Y - P_r * Sigma_r * Q_rᵀ) * (etbaaBasis A B m)ᵀ := by
    rw [hZ, extBlockLyapApprox_def, extBlockLyapApprox_def, ← Matrix.sub_mul, ← Matrix.mul_sub]
  rw [hdiff, norm_mul_orth_mul_transpose hV]
  exact tensor4_svd_trunc_norm_eq hP hQ σ hr hY

/-! ### 4. Sign-Erratum Refutation and Coupled Multi-Input Schur-Stable Witness -/

private noncomputable def witnessWeight : Fin 4 → ℝ := ![1, 1 / 2, 1, 1]

private noncomputable def witnessWeightInv : Fin 4 → ℝ := ![1, 2, 1, 1]

private noncomputable def witnessA : Tensor4 2 4 2 4 ℝ :=
  Matrix.of fun (j₁, j₂) (i₁, i₂) ↦ if j₁ = i₁ ∧ j₂ = i₂ + 1 then witnessWeight i₂ else 0

private noncomputable def witnessAinv : Tensor4 2 4 2 4 ℝ :=
  Matrix.of fun (j₁, j₂) (i₁, i₂) ↦ if j₁ = i₁ ∧ i₂ = j₂ + 1 then witnessWeightInv j₂ else 0

private def witnessBlock (p : Fin 4) : Tensor4 2 4 2 1 ℝ :=
  Matrix.of fun (j₁, j₂) (k₁, _) ↦ if j₁ = k₁ ∧ j₂ = p then 1 else 0

private def witnessB : Tensor4 2 4 2 1 ℝ := witnessBlock 0

private def witnessY : Tensor4 2 (2 * 1 * 1) 2 (2 * 1 * 1) ℝ :=
  blockTensorMatrix fun r s : Fin 2 ↦ if r = 0 ∧ s = 0 then 1 else 0

private lemma witnessA_props :
    IsUnit witnessA ∧
    ¬ IsDiagonalTensor4 witnessA ∧
    witnessA.IsSchurStable ∧
    IsUnit (etbaaR0 witnessA witnessB) ∧
    (∀ r < 1, IsUnit (etbaaHSubBlock witnessA witnessB r)) ∧
    witnessYᵀ = witnessY ∧
    witnessY - etbaaT witnessA witnessB 1 * witnessY * (etbaaT witnessA witnessB 1)ᵀ =
      extBlockLyapRHS witnessA witnessB 1 * (extBlockLyapRHS witnessA witnessB 1)ᵀ ∧
    etbaaT witnessA witnessB 1 * witnessY * etbaaE 2 1 1 *
        (etbaaTSubBlock witnessA witnessB 1)ᵀ = 0 ∧
    etbaaTSubBlock witnessA witnessB 1 * (etbaaE 2 1 1)ᵀ * witnessY * etbaaE 2 1 1 *
        (etbaaTSubBlock witnessA witnessB 1)ᵀ = witnessY ∧
    ‖witnessY‖ = Real.sqrt 2 := by
  have hmul_left : ∀ {K₁ K₂ : ℕ} (X : Matrix (Fin 2 × Fin 4) (Fin K₁ × Fin K₂) ℝ)
      (j₁ : Fin 2) (j₂ : Fin 4) (c : Fin K₁ × Fin K₂),
      (witnessA * X) (j₁, j₂) c = witnessWeight (j₂ - 1) * X (j₁, j₂ - 1) c := by
    intro K₁ K₂ X j₁ j₂ c
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single j₁]
    · rw [Finset.sum_eq_single (j₂ - 1)]
      · simp [witnessA]
      · intro x _ hx
        have hne : j₂ ≠ x + 1 := fun h ↦ hx (by subst h; exact (add_sub_cancel_right x 1).symm)
        simp [witnessA, hne]
      · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ _))
    · intro x _ hx; exact Finset.sum_eq_zero fun y _ ↦ by simp [witnessA, hx.symm]
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ _))
  have hAAinv : witnessA * witnessAinv = 1 := by
    ext ⟨j₁, j₂⟩ ⟨i₁, i₂⟩
    rw [hmul_left]
    simp only [witnessAinv, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq, sub_add_cancel]
    by_cases h1 : j₁ = i₁
    · subst h1
      by_cases hij : j₂ = i₂
      · subst hij; fin_cases j₂ <;> norm_num [witnessWeight, witnessWeightInv]
      · simp [hij, Ne.symm hij]
    · simp [h1]
  have hAinvA : witnessAinv * witnessA = 1 := by
    ext ⟨j₁, j₂⟩ ⟨i₁, i₂⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single j₁]
    · rw [Finset.sum_eq_single (j₂ + 1)]
      · simp only [witnessAinv, witnessA, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq,
          true_and, ↓reduceIte]
        by_cases h2 : j₂ = i₂
        · subst h2; fin_cases j₂ <;> norm_num [witnessWeight, witnessWeightInv]
        · simp [h2, show j₂ + 1 ≠ i₂ + 1 from fun h ↦ h2 (add_right_cancel h)]
      · intro x _ hx; simp [witnessAinv, show x ≠ j₂ + 1 from hx]
      · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ _))
    · intro x _ hx; exact Finset.sum_eq_zero fun y _ ↦ by simp [witnessAinv, hx.symm]
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ _))
  have hA_unit : IsUnit witnessA := ⟨⟨witnessA, witnessAinv, hAAinv, hAinvA⟩, rfl⟩
  have hAinv_eq : witnessA⁻¹ = witnessAinv := Matrix.inv_eq_right_inv hAAinv
  have hnot_diag : ¬ IsDiagonalTensor4 witnessA := by
    rw [isDiagonalTensor4_iff]
    intro hd
    have h01 := hd (j := (0, 1)) (k := (0, 0)) (by decide)
    simp [witnessA, witnessWeight] at h01
  have hpow4 : witnessA ^ 4 = (1 / 2 : ℝ) • (1 : Tensor4 2 4 2 4 ℝ) := by
    have h4 : witnessA ^ 4 = witnessA * (witnessA * (witnessA * (witnessA * 1))) := by
      simp [pow_succ']
    rw [h4]
    ext ⟨j₁, j₂⟩ ⟨i₁, i₂⟩
    rw [hmul_left, hmul_left, hmul_left, hmul_left]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Prod.mk.injEq]
    have hj₂ : j₂ - 1 - 1 - 1 - 1 = j₂ := by fin_cases j₂ <;> decide
    rw [hj₂]
    by_cases h1 : j₁ = i₁
    · subst h1
      by_cases h2 : j₂ = i₂
      · subst h2
        simp only [and_self, ↓reduceIte, mul_one]
        fin_cases j₂
        · change witnessWeight 3 * (witnessWeight 2 * (witnessWeight 1 * witnessWeight 0)) = 1 / 2
          norm_num [witnessWeight]
        · change witnessWeight 0 * (witnessWeight 3 * (witnessWeight 2 * witnessWeight 1)) = 1 / 2
          norm_num [witnessWeight]
        · change witnessWeight 1 * (witnessWeight 0 * (witnessWeight 3 * witnessWeight 2)) = 1 / 2
          norm_num [witnessWeight]
        · change witnessWeight 2 * (witnessWeight 1 * (witnessWeight 0 * witnessWeight 3)) = 1 / 2
          norm_num [witnessWeight]
      · simp [h2]
    · simp [h1]
  have hSchur : witnessA.IsSchurStable := by
    rw [Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one]
    intro μ hμ
    rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hμ
    obtain ⟨v, hv0, hAv⟩ := hμ
    let Aℂ := witnessA.map Complex.ofRealHom
    have hAv' : Aℂ *ᵥ v = μ • v := hAv
    have hAℂ4 : (Aℂ ^ 4) *ᵥ v = (μ ^ 4) • v := by
      have h4 : Aℂ ^ 4 = Aℂ * (Aℂ * (Aℂ * Aℂ)) := by simp [pow_succ']
      rw [h4, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hAv',
        Matrix.mulVec_smul, hAv', smul_smul, Matrix.mulVec_smul, hAv', smul_smul,
        Matrix.mulVec_smul, hAv', smul_smul]
      congr 1
      ring
    have hAℂ_half : Aℂ ^ 4 = (1 / 2 : ℂ) • (1 : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ) := by
      have hm := congrArg Complex.ofRealHom.mapMatrix hpow4
      change (witnessA ^ 4).map Complex.ofRealHom =
        ((1 / 2 : ℝ) • (1 : Tensor4 2 4 2 4 ℝ)).map Complex.ofRealHom at hm
      have hpow_map : (witnessA ^ 4).map Complex.ofRealHom = Aℂ ^ 4 := by
        simpa [Aℂ] using map_pow Complex.ofRealHom.mapMatrix witnessA 4
      rw [hpow_map] at hm
      ext p q
      have hpq := congr_fun (congr_fun hm p) q
      by_cases h : p = q
      · subst h
        simpa only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
          map_mul, map_div₀, map_one, map_ofNat] using hpq
      · simpa only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_ne h, smul_eq_mul,
          mul_zero, map_zero] using hpq
    rw [hAℂ_half, Matrix.smul_mulVec, Matrix.one_mulVec] at hAℂ4
    obtain ⟨p, hp⟩ := Function.ne_iff.mp hv0
    have hp_eq := congrFun hAℂ4 p
    simp only [Pi.smul_apply, smul_eq_mul] at hp_eq
    have hμ4 : μ ^ 4 = 1 / 2 := mul_right_cancel₀ hp hp_eq.symm
    have hnorm4 : ‖μ‖ ^ 4 = 1 / 2 := by rw [← norm_pow, hμ4]; norm_num
    by_contra! hge
    linarith [one_le_pow₀ (n := 4) hge]
  have heBlock_orth : ∀ a b : Fin 4,
      (witnessBlock a)ᵀ * witnessBlock b = if a = b then 1 else 0 := by
    intro a b; ext ⟨k₁, k₂⟩ ⟨i₁, i₂⟩
    obtain rfl : k₂ = i₂ := Subsingleton.elim _ _
    simp only [Matrix.mul_apply, Matrix.transpose_apply, witnessBlock, Matrix.of_apply]
    rw [Finset.sum_eq_single (k₁, a)]
    · by_cases hab : a = b
      · subst hab; by_cases hki : k₁ = i₁ <;> simp [hki, Matrix.one_apply, Prod.ext_iff]
      · simp [hab]
    · rintro ⟨j₁, j₂⟩ _ hj; simp [show ¬ (j₁ = k₁ ∧ j₂ = a) from fun ⟨rfl, rfl⟩ ↦ hj rfl]
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ _))
  have hpair_orth : ∀ a b : Fin 4, a ≠ b →
      (rowBlock2 (witnessBlock a) (witnessBlock b))ᵀ *
        rowBlock2 (witnessBlock a) (witnessBlock b) = 1 := by
    intro a b hab
    rw [← blockTensorMatrix_blockTensorEntry
      ((rowBlock2 (witnessBlock a) (witnessBlock b))ᵀ *
        rowBlock2 (witnessBlock a) (witnessBlock b)),
      ← blockTensorMatrix_one 2 2 1]
    congr 1; funext r s; rw [blockTensorEntry_transpose_mul]
    fin_cases r <;> fin_cases s <;>
      simp [rowBlockSlice_rowBlock2_zero, rowBlockSlice_rowBlock2_one, heBlock_orth, hab,
        Ne.symm hab]
  have hpair_disj : ∀ a b c d : Fin 4, a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      (rowBlock2 (witnessBlock a) (witnessBlock b))ᵀ *
        rowBlock2 (witnessBlock c) (witnessBlock d) = 0 := by
    intro a b c d hac had hbc hbd
    rw [← blockTensorMatrix_blockTensorEntry
      ((rowBlock2 (witnessBlock a) (witnessBlock b))ᵀ *
        rowBlock2 (witnessBlock c) (witnessBlock d))]
    have hz : ∀ r s : Fin 2, blockTensorEntry
        ((rowBlock2 (witnessBlock a) (witnessBlock b))ᵀ *
          rowBlock2 (witnessBlock c) (witnessBlock d)) r s = 0 := by
      intro r s; rw [blockTensorEntry_transpose_mul]
      fin_cases r <;> fin_cases s <;>
        simp [rowBlockSlice_rowBlock2_zero, rowBlockSlice_rowBlock2_one, heBlock_orth,
          hac, had, hbc, hbd]
    ext ⟨_, jp⟩ ⟨_, kp⟩
    rw [← finProdFinEquiv.apply_symm_apply jp, ← finProdFinEquiv.apply_symm_apply kp]
    rcases finProdFinEquiv.symm jp with ⟨r, j₂⟩
    rcases finProdFinEquiv.symm kp with ⟨s, k₂⟩
    rw [blockTensorMatrix_apply, hz r s]; rfl
  have hm1 : (-1 : Fin 4) = 3 := by decide
  have hA_b0 : witnessA * witnessBlock 0 = witnessBlock 1 := by
    ext ⟨j₁, j₂⟩ ⟨k₁, k₂⟩; obtain rfl : k₂ = 0 := Fin.eq_zero k₂
    rw [hmul_left]; fin_cases j₂ <;> simp [witnessBlock, witnessWeight, hm1]
  have hA_b3 : witnessA * witnessBlock 3 = witnessBlock 0 := by
    ext ⟨j₁, j₂⟩ ⟨k₁, k₂⟩; obtain rfl : k₂ = 0 := Fin.eq_zero k₂
    rw [hmul_left]; fin_cases j₂ <;> simp [witnessBlock, witnessWeight, hm1]
  have hAinv_b0 : witnessA⁻¹ * witnessBlock 0 = witnessBlock 3 := by
    rw [hAinv_eq]; ext ⟨j₁, j₂⟩ ⟨k₁, k₂⟩; obtain rfl : k₂ = 0 := Fin.eq_zero k₂
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single k₁]
    · rw [Finset.sum_eq_single 0]
      · fin_cases j₂ <;> simp [witnessAinv, witnessBlock, witnessWeightInv]
      · intro x _ hx; simp [witnessBlock, hx]
      · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ _))
    · intro x _ hx; exact Finset.sum_eq_zero fun y _ ↦ by simp [witnessBlock, hx]
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ _))
  have hAinv_b3 : witnessA⁻¹ * witnessBlock 3 = witnessBlock 2 := by
    rw [hAinv_eq]; ext ⟨j₁, j₂⟩ ⟨k₁, k₂⟩; obtain rfl : k₂ = 0 := Fin.eq_zero k₂
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single k₁]
    · rw [Finset.sum_eq_single 3]
      · fin_cases j₂ <;> simp [witnessAinv, witnessBlock, witnessWeightInv]
      · intro x _ hx; simp [witnessBlock, hx]
      · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ _))
    · intro x _ hx; exact Finset.sum_eq_zero fun y _ ↦ by simp [witnessBlock, hx]
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ _))
  have hB_init : rowBlock2 witnessB (witnessA⁻¹ * witnessB) =
      rowBlock2 (witnessBlock 0) (witnessBlock 3) := by
    change rowBlock2 (witnessBlock 0) (witnessA⁻¹ * witnessBlock 0) = _
    rw [hAinv_b0]
  have hqr0 := tensorQR_of_orth (hpair_orth 0 3 (by decide))
  have hpair0 : etbaaPair witnessA witnessB 0 = rowBlock2 (witnessBlock 0) (witnessBlock 3) := by
    rw [etbaaPair_zero_eq, hB_init, hqr0.1]
  have hR0_eq : etbaaR0 witnessA witnessB = 1 := by rw [etbaaR0_def, hB_init, hqr0.2.1]
  have hR0 : IsUnit (etbaaR0 witnessA witnessB) := hR0_eq ▸ isUnit_one
  have hwork0 : etbaaWork witnessA witnessB 0 = rowBlock2 (witnessBlock 1) (witnessBlock 2) := by
    rw [etbaaWork_def, hpair0, rowBlockSlice_rowBlock2_zero, rowBlockSlice_rowBlock2_one,
      hA_b0, hAinv_b3]
  have hmgs0 :
      etbaaMGSFinalRes (fun s : Fin 1 ↦ etbaaPair witnessA witnessB s)
        (etbaaWork witnessA witnessB 0) = rowBlock2 (witnessBlock 1) (witnessBlock 2) := by
    rw [hwork0, etbaaMGSFinalRes_def, show (Fin.last 1 : Fin 2) = Fin.succ 0 from rfl,
      etbaaMGSRes_succ, etbaaMGSCoeff_def]
    simp only [Fin.castSucc_zero, etbaaMGSRes_zero]
    change rowBlock2 (witnessBlock 1) (witnessBlock 2) -
      etbaaPair witnessA witnessB 0 *
        ((etbaaPair witnessA witnessB 0)ᵀ * rowBlock2 (witnessBlock 1) (witnessBlock 2)) = _
    rw [hpair0, hpair_disj 0 3 1 2 (by decide) (by decide) (by decide) (by decide),
      Matrix.mul_zero, sub_zero]
  have hqr1 := tensorQR_of_orth (hpair_orth 1 2 (by decide))
  have hpair1 : etbaaPair witnessA witnessB 1 = rowBlock2 (witnessBlock 1) (witnessBlock 2) := by
    rw [etbaaPair_succ_eq, hmgs0, hqr1.1]
  have hsub0 : IsUnit (etbaaHSubBlock witnessA witnessB 0) := by
    rw [etbaaHSubBlock_def, hmgs0]; exact hqr1.2.2
  have hh : ∀ r < 1, IsUnit (etbaaHSubBlock witnessA witnessB r) := fun r hr ↦ by
    obtain rfl : r = 0 := by omega
    exact hsub0
  have hT₁ : etbaaT witnessA witnessB 1 =
      blockTensorMatrix fun r s : Fin 2 ↦ if r = 0 ∧ s = 1 then 1 else 0 := by
    rw [← blockTensorMatrix_blockTensorEntry (etbaaT witnessA witnessB 1)]
    congr 1; funext r s
    rw [etbaaT_def, blockTensorEntry_transpose_mul, rowBlockSlice_mul_left,
      rowBlockSlice_etbaaBasis, rowBlockSlice_etbaaBasis]
    fin_cases r <;> fin_cases s <;>
      simp [hpair0, rowBlockSlice_rowBlock2_zero, rowBlockSlice_rowBlock2_one, hA_b0, hA_b3,
        heBlock_orth]
  have hTSub₁ : etbaaTSubBlock witnessA witnessB 1 = witnessY := by
    rw [← blockTensorMatrix_blockTensorEntry (etbaaTSubBlock witnessA witnessB 1)]
    congr 1; funext r s
    rw [etbaaTSubBlock_def, blockTensorEntry_transpose_mul, rowBlockSlice_mul_left]
    fin_cases r <;> fin_cases s <;>
      simp [hpair0, hpair1, rowBlockSlice_rowBlock2_zero, rowBlockSlice_rowBlock2_one, hA_b0,
        hA_b3, heBlock_orth]
  have hE₁ : etbaaE 2 1 1 = 1 := by
    rw [etbaaE_def, ← blockTensorMatrix_one 2 2 1]
    congr 1; funext r s; fin_cases r <;> fin_cases s <;> simp
  have hRHS_prod :
      extBlockLyapRHS witnessA witnessB 1 * (extBlockLyapRHS witnessA witnessB 1)ᵀ = witnessY := by
    have hR00 : blockTensorEntry (etbaaR0 witnessA witnessB) 0 0 = 1 := by
      rw [hR0_eq, ← blockTensorMatrix_one 2 2 1, blockTensorEntry_blockTensorMatrix]; simp
    rw [extBlockLyapRHS_eq witnessA witnessB one_pos hR0 (fun r hr ↦ by omega), hR00,
      Matrix.mul_one]
    rw [← blockTensorMatrix_blockTensorEntry (etbaaE1 2 1 1 * (etbaaE1 2 1 1)ᵀ), witnessY]
    congr 1; funext r s; ext ⟨j₁, j₂⟩ ⟨i₁, i₂⟩
    obtain rfl : j₂ = 0 := Fin.eq_zero j₂
    obtain rfl : i₂ = 0 := Fin.eq_zero i₂
    rw [blockTensorEntry_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_one, Matrix.transpose_apply, etbaaE1_apply]
    fin_cases r <;> fin_cases s <;>
      simp [Matrix.one_apply, Prod.ext_iff, Finset.sum_ite_eq, eq_comm]
  have hY_symm : witnessYᵀ = witnessY := by
    rw [witnessY, blockTensorMatrix_transpose]
    congr 1; funext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.transpose_one]
  have hTY : etbaaT witnessA witnessB 1 * witnessY = 0 := by
    rw [hT₁, witnessY, blockTensorMatrix_mul]
    have hz : (fun r t : Fin 2 ↦
        ∑ s : Fin 2, (if r = 0 ∧ s = 1 then (1 : Tensor4 2 1 2 1 ℝ) else 0) *
          (if s = 0 ∧ t = 0 then 1 else 0)) = fun _ _ ↦ 0 := by
      funext r t; fin_cases r <;> fin_cases t <;> simp
    rw [hz]
    ext ⟨_, jp⟩ ⟨_, kp⟩
    rw [← finProdFinEquiv.apply_symm_apply jp, ← finProdFinEquiv.apply_symm_apply kp]
    rcases finProdFinEquiv.symm jp with ⟨r, j₂⟩
    rcases finProdFinEquiv.symm kp with ⟨s, k₂⟩
    rw [blockTensorMatrix_apply]; rfl
  have hY_lyap : witnessY -
      etbaaT witnessA witnessB 1 * witnessY * (etbaaT witnessA witnessB 1)ᵀ =
      extBlockLyapRHS witnessA witnessB 1 * (extBlockLyapRHS witnessA witnessB 1)ᵀ := by
    rw [hTY, Matrix.zero_mul, sub_zero, hRHS_prod]
  have hM₀₁ : etbaaT witnessA witnessB 1 * witnessY * etbaaE 2 1 1 *
      (etbaaTSubBlock witnessA witnessB 1)ᵀ = 0 := by
    rw [hTY, Matrix.zero_mul, Matrix.zero_mul]
  have hYY : witnessY * witnessY = witnessY := by
    rw [witnessY, blockTensorMatrix_mul]
    congr 1; funext r t; fin_cases r <;> fin_cases t <;> simp
  have hM₁₁ : etbaaTSubBlock witnessA witnessB 1 * (etbaaE 2 1 1)ᵀ * witnessY * etbaaE 2 1 1 *
      (etbaaTSubBlock witnessA witnessB 1)ᵀ = witnessY := by
    rw [hTSub₁, hE₁, Matrix.transpose_one, Matrix.mul_one, Matrix.mul_one, hY_symm, hYY, hYY]
  have hY_norm : ‖witnessY‖ = Real.sqrt 2 := by
    have hsq : ‖witnessY‖ ^ 2 = 2 := by
      rw [witnessY, norm_sq_blockTensorMatrix_two]
      simp only [and_self, ↓reduceIte, norm_tensor4_one]
      norm_num
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  exact ⟨hA_unit, hnot_diag, hSchur, hR0, hh, hY_symm, hY_lyap, hM₀₁, hM₁₁, hY_norm⟩

/-- **Refutation of the printed `+` sign on the `(2, 2)` block of the residual core**:
on a concrete invertible Schur-stable multi-input system (`J₁ = 2, J₂ = 4, K₁ = 2, K₂ = 1, m = 1`)
satisfying all ETBAA non-breakdown hypotheses and the reduced Lyapunov equation with `Yᵀ = Y`,
replacing `-M₁₁` by `+M₁₁` in the `(2, 2)` block fails to equal `extBlockLyapRes A B 1 Y`. -/
theorem extBlockLyap_res_printed_sign_counterexample :
    ∃ (A : Tensor4 2 4 2 4 ℝ) (B : Tensor4 2 4 2 1 ℝ)
      (Y : Tensor4 2 (2 * 1 * 1) 2 (2 * 1 * 1) ℝ),
      IsUnit A ∧
      A.IsSchurStable ∧
      IsUnit (etbaaR0 A B) ∧
      (∀ r < 1, IsUnit (etbaaHSubBlock A B r)) ∧
      Yᵀ = Y ∧
      Y - etbaaT A B 1 * Y * (etbaaT A B 1)ᵀ =
        extBlockLyapRHS A B 1 * (extBlockLyapRHS A B 1)ᵀ ∧
      let M₀₁ := etbaaT A B 1 * Y * etbaaE 2 1 1 * (etbaaTSubBlock A B 1)ᵀ
      let M₁₀ := etbaaTSubBlock A B 1 * (etbaaE 2 1 1)ᵀ * Y * (etbaaT A B 1)ᵀ
      let M₁₁ := etbaaTSubBlock A B 1 * (etbaaE 2 1 1)ᵀ * Y * etbaaE 2 1 1 *
        (etbaaTSubBlock A B 1)ᵀ
      extBlockLyapRes A B 1 Y ≠
        etbaaBasis A B 2 * extBlockTensor 0 (-M₀₁) (-M₁₀) M₁₁ * (etbaaBasis A B 2)ᵀ := by
  obtain ⟨hA, _, hSchur, hR0, hh, hY_symm, hY_lyap, _, hM₁₁, _⟩ := witnessA_props
  refine ⟨witnessA, witnessB, witnessY, hA, hSchur, hR0, hh, hY_symm, hY_lyap, ?_⟩
  intro M₀₁ M₁₀ M₁₁ hbad
  have htrue := extBlockLyap_res_eq hA witnessB one_pos hR0 hh hY_lyap
  rw [extBlockResidualCore_def] at htrue
  have heq := htrue.symm.trans hbad
  have horth := etbaaBasis_succ_transpose_mul_self witnessA witnessB hR0 hh
  have hcore : extBlockTensor 0 (-M₀₁) (-M₁₀) (-M₁₁) =
      extBlockTensor 0 (-M₀₁) (-M₁₀) M₁₁ := by
    calc
      extBlockTensor 0 (-M₀₁) (-M₁₀) (-M₁₁)
          = ((etbaaBasis witnessA witnessB 2)ᵀ * etbaaBasis witnessA witnessB 2) *
              extBlockTensor 0 (-M₀₁) (-M₁₀) (-M₁₁) *
              ((etbaaBasis witnessA witnessB 2)ᵀ * etbaaBasis witnessA witnessB 2) := by
            rw [horth, Matrix.one_mul, Matrix.mul_one]
      _ = (etbaaBasis witnessA witnessB 2)ᵀ *
            (etbaaBasis witnessA witnessB 2 * extBlockTensor 0 (-M₀₁) (-M₁₀) (-M₁₁) *
              (etbaaBasis witnessA witnessB 2)ᵀ) *
            etbaaBasis witnessA witnessB 2 := by simp only [Matrix.mul_assoc]
      _ = (etbaaBasis witnessA witnessB 2)ᵀ *
            (etbaaBasis witnessA witnessB 2 * extBlockTensor 0 (-M₀₁) (-M₁₀) M₁₁ *
              (etbaaBasis witnessA witnessB 2)ᵀ) *
            etbaaBasis witnessA witnessB 2 := by rw [heq]
      _ = ((etbaaBasis witnessA witnessB 2)ᵀ * etbaaBasis witnessA witnessB 2) *
            extBlockTensor 0 (-M₀₁) (-M₁₀) M₁₁ *
            ((etbaaBasis witnessA witnessB 2)ᵀ * etbaaBasis witnessA witnessB 2) := by
          simp only [Matrix.mul_assoc]
      _ = extBlockTensor 0 (-M₀₁) (-M₁₀) M₁₁ := by rw [horth, Matrix.one_mul, Matrix.mul_one]
  have hblk := congrArg (fun X ↦ blockTensorEntry X ⟨2, by omega⟩ ⟨2, by omega⟩) hcore
  simp only [blockTensorEntry_extBlockTensor, show ¬ (2 < 2 * 1) by omega, ↓reduceDIte] at hblk
  have hM_eq : M₁₁ = witnessY := hM₁₁
  have hentry := congr_fun (congr_fun hblk (0, 0)) (0, 0)
  rw [show blockTensorEntry (-M₁₁) ⟨0, by omega⟩ ⟨0, by omega⟩ (0, 0) (0, 0) =
      -blockTensorEntry M₁₁ ⟨0, by omega⟩ ⟨0, by omega⟩ (0, 0) (0, 0) from rfl,
    hM_eq, witnessY, blockTensorEntry_blockTensorMatrix] at hentry
  simp at hentry
  norm_num at hentry

/-- **Joint coupled multi-input Schur-stable witness** (`J₁ = 2, J₂ = 4, K₁ = 2, K₂ = 1, m = 1`):
`𝒜` is invertible, non-diagonal, and Schur stable, ETBAA runs without breakdown, `𝒴` is symmetric
and solves the reduced Lyapunov equation, Galerkin orthogonality holds, the residual norm matches
the exact formula with `‖ℛ_1‖ = √2 > 0`, and truncated tensor SVD factors satisfy the exact
Frobenius tail equality. -/
theorem extBlockLyap_witness :
    ∃ (A : Tensor4 2 4 2 4 ℝ) (B : Tensor4 2 4 2 1 ℝ)
      (Y : Tensor4 2 (2 * 1 * 1) 2 (2 * 1 * 1) ℝ),
      IsUnit A ∧
      ¬ IsDiagonalTensor4 A ∧
      A.IsSchurStable ∧
      IsUnit (etbaaR0 A B) ∧
      (∀ r < 1, IsUnit (etbaaHSubBlock A B r)) ∧
      Yᵀ = Y ∧
      Y - etbaaT A B 1 * Y * (etbaaT A B 1)ᵀ =
        extBlockLyapRHS A B 1 * (extBlockLyapRHS A B 1)ᵀ ∧
      (etbaaBasis A B 1)ᵀ * (extBlockLyapRes A B 1 Y * etbaaBasis A B 1) = 0 ∧
      ‖extBlockLyapRes A B 1 Y‖ =
        Real.sqrt
          (2 * ‖etbaaT A B 1 * Y * etbaaE 2 1 1 * (etbaaTSubBlock A B 1)ᵀ‖ ^ 2 +
            ‖etbaaTSubBlock A B 1 * (etbaaE 2 1 1)ᵀ * Y * etbaaE 2 1 1 *
              (etbaaTSubBlock A B 1)ᵀ‖ ^ 2) ∧
      0 < ‖extBlockLyapRes A B 1 Y‖ ∧
      (∃ (P Q : Tensor4 2 (2 * 1 * 1) 2 (2 * 1 * 1) ℝ)
          (σ : Fin (2 * (2 * 1 * 1)) → ℝ)
          (r : ℕ) (hr : r ≤ 2 * (2 * 1 * 1)),
          Pᵀ * P = 1 ∧
          Qᵀ * Q = 1 ∧
          (∀ i, 0 ≤ σ i) ∧
          Y = P * (psiUnfold4 2 (2 * 1 * 1) 2 (2 * 1 * 1) ℝ).symm (Matrix.diagonal σ) * Qᵀ ∧
          (∀ i : Fin (2 * (2 * 1 * 1)), (i : ℕ) < r ↔ (1 / 2 : ℝ) ≤ σ i) ∧
          let P_r := tensor4TruncCols hr P
          let Q_r := tensor4TruncCols hr Q
          let S_half := tensor4Diag1 fun j : Fin r ↦
            Real.sqrt (σ ⟨j.1, lt_of_lt_of_le j.isLt hr⟩)
          ‖extBlockLyapApprox A B 1 Y -
              extBlockLyapLeftFactor A B 1 P_r S_half *
                (extBlockLyapRightFactor A B 1 Q_r S_half)ᵀ‖ =
            Real.sqrt (∑ j : Fin (2 * (2 * 1 * 1)), if r ≤ (j : ℕ) then σ j ^ 2 else 0)) := by
  obtain ⟨hA, hnot_diag, hSchur, hR0, hh, hY_symm, hY_lyap, hM₀₁, hM₁₁, hY_norm⟩ := witnessA_props
  have hgal := (extBlockLyap_galerkin_iff (m := 1) witnessA witnessB (fun _ ↦ hR0)
    (fun q hq ↦ by omega) witnessY).mpr hY_lyap
  have hres_norm := extBlockLyap_res_norm_eq hA witnessB one_pos hR0 hh hY_symm hY_lyap
  have hres_pos : 0 < ‖extBlockLyapRes witnessA witnessB 1 witnessY‖ := by
    rw [hres_norm, hM₀₁, hM₁₁, hY_norm]
    norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  obtain ⟨P, Q, σ, r, hr, hP, hQ, hσ, _, _, hY_svd, hcut, _⟩ :=
    exists_extBlockLyap_svd_factors (m := 1) witnessA witnessB witnessY (1 / 2 : ℝ)
  have hV := etbaaBasis_transpose_mul_self (m := 1) witnessA witnessB (fun _ ↦ hR0)
    (fun q hq ↦ by omega)
  have htrunc := extBlockLyap_svd_trunc_norm_eq witnessA witnessB hV hP hQ hσ hr hY_svd
  exact ⟨witnessA, witnessB, witnessY, hA, hnot_diag, hSchur, hR0, hh, hY_symm, hY_lyap, hgal,
    hres_norm, hres_pos, ⟨P, Q, σ, r, hr, hP, hQ, hσ, hY_svd, hcut, htrunc⟩⟩

end Papers.arxiv_2305_09361
