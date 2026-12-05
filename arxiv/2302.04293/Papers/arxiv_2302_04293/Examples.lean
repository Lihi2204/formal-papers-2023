module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenneth Beard, Aaron Welters, "Matrix
   monotonicity and concavity of the principal pivot transform", arXiv:2302.04293,
   https://arxiv.org/abs/2302.04293. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.PrincipalPivot.Basic
public import PaperLib.Analysis.Matrix.PrincipalPivot.Monotonicity
public import PaperLib.Analysis.Matrix.PrincipalPivot.Variational

import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Examples and Non-Vacuity Witnesses for the Generalized Principal Pivot Transform

This module formalizes the two concrete examples in Beard and Welters,
*Matrix monotonicity and concavity of the principal pivot transform*
(`main.tex`), together with joint intended-domain non-vacuity
witnesses exercising all principal theorems of the paper on non-degenerate matrices:

1. **Rank-drop obstruction example** (`main.tex`, L139–176):
   `Papers.arxiv_2302_04293.example_rankDrop_fin_one_one` over any `[RCLike 𝕜]` for
   `A = fromBlocks 0 0 0 (-1)` and `B = fromBlocks 0 0 0 1` on `Fin 1 ⊕ Fin 1`, computing
   `A.toBlocks₂₂.pinv`, `B.toBlocks₂₂.pinv`, `A.signedPrincipalPivot`, `B.signedPrincipalPivot`,
   the rank drop at `t = 1 / 2`, and the failure of both
   `A.signedPrincipalPivot ≤ B.signedPrincipalPivot` and `B.toBlocks₂₂.pinv ≤ A.toBlocks₂₂.pinv`.
2. **Degenerate kernel-mismatch example** (`main.tex`, L933–988):
   `Papers.arxiv_2302_04293.example_degenerate_kernel_mismatch_fin_two` over any `[RCLike 𝕜]`
   for the exact `4 × 4` block matrices `A` and `B` on `Fin 2 ⊕ Fin 2`, explicitly computing
   `A.toBlocks₂₂.pinv`, `B.toBlocks₂₂.pinv`, `A.signedPrincipalPivot`, `B.signedPrincipalPivot`,
   proving Loewner monotonicity of the pseudoinverse, `signedPrincipalPivot`, and
   `schurComplement₂₂`, exhibiting exact spans for `ker B₂₂` and `ker B₁₂`, confirming
   `¬ ker B₂₂ ≤ ker B₁₂` (beyond Clément–Wimmer's kernel inclusion), and verifying
   `¬ A.PosSemidef ∧ A.toBlocks₂₂.det = 0 ∧ B.toBlocks₂₂.det = 0`.
3. **Joint intended-domain non-vacuity witnesses**:
   - `Papers.arxiv_2302_04293.witness_indefinite_singular_monotone_fin_two`: concrete strictly
     indefinite (`¬ A.PosSemidef`, `¬ B.PosSemidef`) Hermitian `Fin 2 ⊕ Fin 2` matrices with
     singular `(2,2)` blocks (`det = 0`), active off-diagonal coupling (`A.toBlocks₁₂ ≠ 0`),
     kernel mismatch (`¬ ker B₂₂ ≤ ker B₁₂`), and monotonicity of `pinv`, `signedPrincipalPivot`,
     and `schurComplement₂₂`.
   - `Papers.arxiv_2302_04293.witness_singular_psd_variational_and_concavity`: joint
     intended-domain witness on singular PSD matrices with nonzero shared kernel and active
     off-diagonal coupling, establishing nontrivial strict concavity at `t = 1 / 2` and
     variational minimizer attainment with a nonzero kernel shift.
   - `Papers.arxiv_2302_04293.witness_nonHermitian_passive_imPart`: joint intended-domain witness
     for passivity preservation (`0 ≤ A.imagPart`) on a non-Hermitian complex block matrix with
     active off-diagonal coupling.

## Main declarations

- `Papers.arxiv_2302_04293.example_rankDrop_fin_one_one`
- `Papers.arxiv_2302_04293.example_degenerate_kernel_mismatch_fin_two`
- `Papers.arxiv_2302_04293.witness_indefinite_singular_monotone_fin_two`
- `Papers.arxiv_2302_04293.witness_singular_psd_variational_and_concavity`
- `Papers.arxiv_2302_04293.witness_nonHermitian_passive_imPart`

## Source correspondence

Corresponds to `main.tex`:
- Unlabelled Example after `\label{thm:IntroMainThmPaperMonoGPPT}` (L139–176):
  `Papers.arxiv_2302_04293.example_rankDrop_fin_one_one`.
- Unlabelled Example after `\label{prop:KerRanConditionForJPPTMonoResult}` (L933–988):
  `Papers.arxiv_2302_04293.example_degenerate_kernel_mismatch_fin_two`.
- Intended-domain non-vacuity witnesses for `\label{thm:IntroMainThmPaperMonoGPPT}`, and
  `\label{lem:ImPartSchurComplementFormula}` (and its corollary):
  `Papers.arxiv_2302_04293.witness_indefinite_singular_monotone_fin_two`,
  `Papers.arxiv_2302_04293.witness_singular_psd_variational_and_concavity`,
  `Papers.arxiv_2302_04293.witness_nonHermitian_passive_imPart`.

## Formalization notes

In `main.tex` (L148–151), the symbolic block label of `B` in the
first example prints `A_{ij}` in place of `B_{ij}` before the numeric entries
`fromBlocks 0 0 0 1`; the numeric entries and subsequent calculations are unambiguous.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_04293

open Matrix
open scoped MatrixOrder ComplexOrder

/-! ### 1. Rank-Drop Obstruction Example (`main.tex`, L139–176) -/

/-- **Rank-drop obstruction example on `Fin 1 ⊕ Fin 1`**:
for `A = fromBlocks 0 0 0 (-1)` and `B = fromBlocks 0 0 0 1` on `Fin 1 ⊕ Fin 1` over any
`[RCLike 𝕜]`, both matrices are Hermitian with `A ≤ B`, their `(2,2)` pseudoinverses are `-1` and
`1`, their signed principal pivot transforms are `fromBlocks 0 0 0 1` and `fromBlocks 0 0 0 (-1)`,
both Loewner inequalities `A.signedPrincipalPivot ≤ B.signedPrincipalPivot` and
`B.toBlocks₂₂.pinv ≤ A.toBlocks₂₂.pinv` fail, and the convex combination `(1 - t) • A₂₂ + t • B₂₂`
drops rank from `1` at `t = 0` to `0` at `t = 1 / 2`. -/
theorem example_rankDrop_fin_one_one {𝕜 : Type*} [RCLike 𝕜] :
    let A : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) 𝕜 := fromBlocks 0 0 0 (-1)
    let B : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) 𝕜 := fromBlocks 0 0 0 1
    A.IsHermitian ∧ B.IsHermitian ∧ A ≤ B ∧
      A.toBlocks₂₂.pinv = -1 ∧ B.toBlocks₂₂.pinv = 1 ∧
      A.signedPrincipalPivot = fromBlocks 0 0 0 1 ∧
      B.signedPrincipalPivot = fromBlocks 0 0 0 (-1) ∧
      ¬ A.signedPrincipalPivot ≤ B.signedPrincipalPivot ∧
      ¬ B.toBlocks₂₂.pinv ≤ A.toBlocks₂₂.pinv ∧
      A.toBlocks₂₂.rank = 1 ∧
      ((1 - (2 : ℝ)⁻¹) • A.toBlocks₂₂ + (2 : ℝ)⁻¹ • B.toBlocks₂₂).rank = 0 := by
  intro A B
  have hA : A.IsHermitian :=
    isHermitian_fromBlocks_iff.mpr
      ⟨isHermitian_zero, conjTranspose_zero, conjTranspose_zero, isHermitian_one.neg⟩
  have hB : B.IsHermitian :=
    isHermitian_fromBlocks_iff.mpr
      ⟨isHermitian_zero, conjTranspose_zero, conjTranspose_zero, isHermitian_one⟩
  have hAB : A ≤ B := by
    rw [Matrix.le_iff]
    have hdiff : B - A = fromBlocks (0 : Matrix (Fin 1) (Fin 1) 𝕜) 0 0 (1 + 1) := by
      ext (i | i) (j | j) <;>
        simp only [A, B, Matrix.sub_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
          fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.neg_apply,
          Matrix.add_apply, sub_zero, sub_neg_eq_add]
    rw [hdiff]
    exact posSemidef_fromBlocks_zero_iff.mpr ⟨PosSemidef.zero, PosSemidef.one.add PosSemidef.one⟩
  have hpinvA : A.toBlocks₂₂.pinv = -1 := by
    rw [show A.toBlocks₂₂ = (-1 : Matrix (Fin 1) (Fin 1) 𝕜) from rfl, pinv_neg, pinv_one]
  have hpinvB : B.toBlocks₂₂.pinv = 1 := by
    rw [show B.toBlocks₂₂ = (1 : Matrix (Fin 1) (Fin 1) 𝕜) from rfl, pinv_one]
  have hpptA : A.signedPrincipalPivot = fromBlocks 0 0 0 1 := by
    rw [signedPrincipalPivot_def, schurComplement₂₂_fromBlocks, hpinvA]
    change fromBlocks (0 - 0 * (-1 : Matrix (Fin 1) (Fin 1) 𝕜).pinv * 0) (0 * (-1)) ((-1) * 0)
      (-(-1)) = _
    simp only [Matrix.zero_mul, Matrix.mul_zero, sub_zero, neg_neg]
  have hpptB : B.signedPrincipalPivot = fromBlocks 0 0 0 (-1) := by
    rw [signedPrincipalPivot_def, schurComplement₂₂_fromBlocks, hpinvB]
    change fromBlocks (0 - 0 * (1 : Matrix (Fin 1) (Fin 1) 𝕜).pinv * 0) (0 * 1) (1 * 0) (-1) = _
    simp only [Matrix.zero_mul, Matrix.mul_zero, sub_zero]
  have hnot_pinv : ¬ B.toBlocks₂₂.pinv ≤ A.toBlocks₂₂.pinv := by
    intro h
    have hdiag := (Matrix.le_iff.mp h).diag_nonneg (i := 0)
    rw [hpinvA, hpinvB] at hdiag
    have hreal : ((-2 : ℝ) : 𝕜) = ((-1 - 1 : Matrix (Fin 1) (Fin 1) 𝕜) 0 0) := by
      simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.one_apply_eq]
      norm_cast
    rw [← hreal, RCLike.ofReal_nonneg] at hdiag
    norm_num at hdiag
  have hnot_ppt : ¬ A.signedPrincipalPivot ≤ B.signedPrincipalPivot := fun h ↦
    hnot_pinv ((hA.signedPrincipalPivot_le_iff_pinv_le hB hAB).mp h)
  have hrankA : A.toBlocks₂₂.rank = 1 := by
    rw [show A.toBlocks₂₂ = (-1 : Matrix (Fin 1) (Fin 1) 𝕜) from rfl, rank_neg, rank_one,
      Fintype.card_fin]
  have hrank_mid : ((1 - (2 : ℝ)⁻¹) • A.toBlocks₂₂ + (2 : ℝ)⁻¹ • B.toBlocks₂₂).rank = 0 := by
    have hzero : (1 - (2 : ℝ)⁻¹) • A.toBlocks₂₂ + (2 : ℝ)⁻¹ • B.toBlocks₂₂ = 0 := by
      rw [show A.toBlocks₂₂ = (-1 : Matrix (Fin 1) (Fin 1) 𝕜) from rfl,
        show B.toBlocks₂₂ = (1 : Matrix (Fin 1) (Fin 1) 𝕜) from rfl,
        smul_neg, ← neg_smul, ← add_smul]
      norm_num
    rw [hzero, rank_zero]
  exact ⟨hA, hB, hAB, hpinvA, hpinvB, hpptA, hpptB, hnot_ppt, hnot_pinv, hrankA, hrank_mid⟩

/-! ### 2. Degenerate Kernel-Mismatch Example (`main.tex`, L933–988) -/

section FinTwoHelpers

private def allOnesTwo (𝕜 : Type*) [One 𝕜] : Matrix (Fin 2) (Fin 2) 𝕜 :=
  Matrix.of fun _ _ ↦ 1

private theorem allOnesTwo_mul_self {𝕜 : Type*} [Semiring 𝕜] :
    allOnesTwo 𝕜 * allOnesTwo 𝕜 = (2 : 𝕜) • allOnesTwo 𝕜 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  simp only [allOnesTwo, Matrix.of_apply, mul_one, Matrix.smul_apply, smul_eq_mul,
    one_add_one_eq_two]

private theorem allOnesTwo_isHermitian {𝕜 : Type*} [RCLike 𝕜] :
    (allOnesTwo 𝕜).IsHermitian :=
  IsHermitian.ext fun _ _ ↦ by simp only [allOnesTwo, Matrix.of_apply, star_one]

private theorem allOnesTwo_posSemidef {𝕜 : Type*} [RCLike 𝕜] :
    (allOnesTwo 𝕜).PosSemidef := by
  let r : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  have hJ : allOnesTwo 𝕜 = rᴴ * r := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    change (1 : 𝕜) = star (if (0 : Fin 2) = 0 then (1 : 𝕜) else 0) *
        (if (0 : Fin 2) = 0 then (1 : 𝕜) else 0) +
      star (if (1 : Fin 2) = 0 then (1 : 𝕜) else 0) *
        (if (1 : Fin 2) = 0 then (1 : 𝕜) else 0)
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [↓reduceIte, h10, star_one, mul_one, star_zero, mul_zero, add_zero]
  exact hJ ▸ posSemidef_conjTranspose_mul_self r

private theorem half_allOnesTwo_posSemidef {𝕜 : Type*} [RCLike 𝕜] :
    ((2 : 𝕜)⁻¹ • allOnesTwo 𝕜).PosSemidef := by
  have hsmul : (2 : 𝕜)⁻¹ • allOnesTwo 𝕜 = (2 : ℝ)⁻¹ • allOnesTwo 𝕜 := by
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), RCLike.ofReal_inv, RCLike.ofReal_ofNat]
  rw [hsmul]
  exact allOnesTwo_posSemidef.smul (by positivity)

private theorem half_diag_posSemidef {𝕜 : Type*} [RCLike 𝕜] :
    (diagonal ![(2 : 𝕜)⁻¹, 0]).PosSemidef := by
  refine posSemidef_diagonal_iff.mpr fun i ↦ ?_
  fin_cases i
  · change (0 : 𝕜) ≤ (2 : 𝕜)⁻¹
    rw [show (2 : 𝕜)⁻¹ = (((2 : ℝ)⁻¹ : ℝ) : 𝕜) by
      rw [RCLike.ofReal_inv, RCLike.ofReal_ofNat], RCLike.ofReal_nonneg]
    norm_num
  · change (0 : 𝕜) ≤ 0
    exact le_rfl

private theorem allOnesTwo_det {𝕜 : Type*} [CommRing 𝕜] :
    (allOnesTwo 𝕜).det = 0 := by
  rw [Matrix.det_fin_two]
  simp only [allOnesTwo, Matrix.of_apply, mul_one, sub_self]

private theorem allOnesTwo_pinv {𝕜 : Type*} [RCLike 𝕜] :
    (allOnesTwo 𝕜).pinv = (4 : 𝕜)⁻¹ • allOnesTwo 𝕜 := by
  have hLR : allOnesTwo 𝕜 * ((4 : 𝕜)⁻¹ • allOnesTwo 𝕜) = (2 : 𝕜)⁻¹ • allOnesTwo 𝕜 := by
    rw [Matrix.mul_smul, allOnesTwo_mul_self, smul_smul]
    congr 1
    norm_num
  have hRL : ((4 : 𝕜)⁻¹ • allOnesTwo 𝕜) * allOnesTwo 𝕜 = (2 : 𝕜)⁻¹ • allOnesTwo 𝕜 := by
    rw [Matrix.smul_mul, allOnesTwo_mul_self, smul_smul]
    congr 1
    norm_num
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [hLR, Matrix.smul_mul, allOnesTwo_mul_self, smul_smul]
    have h1 : (2 : 𝕜)⁻¹ * 2 = 1 := by norm_num
    rw [h1, one_smul]
  · rw [hRL, Matrix.smul_mul, Matrix.mul_smul, allOnesTwo_mul_self, smul_smul, smul_smul]
    congr 1
    norm_num
  · rw [hLR]
    exact half_allOnesTwo_posSemidef.isHermitian
  · rw [hRL]
    exact half_allOnesTwo_posSemidef.isHermitian

private theorem half_allOnesTwo_pinv {𝕜 : Type*} [RCLike 𝕜] :
    ((2 : 𝕜)⁻¹ • allOnesTwo 𝕜).pinv = (2 : 𝕜)⁻¹ • allOnesTwo 𝕜 := by
  rw [pinv_smul, allOnesTwo_pinv, smul_smul, inv_inv]
  congr 1
  norm_num

private theorem ker_allOnesTwo_eq_span {𝕜 : Type*} [RCLike 𝕜] :
    LinearMap.ker (allOnesTwo 𝕜).mulVecLin = Submodule.span 𝕜 {![(-1 : 𝕜), 1]} := by
  ext v
  rw [LinearMap.mem_ker, mulVecLin_apply, Submodule.mem_span_singleton]
  refine ⟨fun hv ↦ ?_, ?_⟩
  · have h0 : v 0 + v 1 = 0 := by
      have h := congrFun hv 0
      simp only [mulVec, dotProduct, Fin.sum_univ_two, allOnesTwo, Matrix.of_apply, one_mul,
        Pi.zero_apply] at h
      exact h
    refine ⟨v 1, ?_⟩
    ext i
    fin_cases i
    · have hv0 : v 0 = -v 1 := eq_neg_of_add_eq_zero_left h0
      simp only [Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Matrix.cons_val_zero, mul_neg, mul_one,
        hv0]
    · simp only [Pi.smul_apply, smul_eq_mul, Fin.mk_one, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, mul_one]
  · rintro ⟨c, rfl⟩
    ext i
    simp only [mulVec, dotProduct, Fin.sum_univ_two, allOnesTwo, Matrix.of_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul,
      mul_neg, mul_one, neg_add_cancel, Pi.zero_apply]

private def couplingBlockTwo (𝕜 : Type*) [Field 𝕜] : Matrix (Fin 2) (Fin 2) 𝕜 :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else -(2 : 𝕜)⁻¹) else 0

private theorem ker_couplingBlockTwo_eq_span {𝕜 : Type*} [RCLike 𝕜] :
    LinearMap.ker (couplingBlockTwo 𝕜).mulVecLin = Submodule.span 𝕜 {![(1 : 𝕜), 2]} := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  ext v
  rw [LinearMap.mem_ker, mulVecLin_apply, Submodule.mem_span_singleton]
  refine ⟨fun hv ↦ ?_, ?_⟩
  · have h0 : v 0 + -(2 : 𝕜)⁻¹ * v 1 = 0 := by
      have h := congrFun hv 0
      rw [mulVec, dotProduct, Fin.sum_univ_two] at h
      change (if (0 : Fin 2) = 0 then (if (0 : Fin 2) = 0 then (1 : 𝕜) else -(2 : 𝕜)⁻¹) else 0) *
          v 0 +
        (if (0 : Fin 2) = 0 then (if (1 : Fin 2) = 0 then (1 : 𝕜) else -(2 : 𝕜)⁻¹) else 0) *
          v 1 = 0 at h
      simpa only [↓reduceIte, h10, one_mul] using h
    refine ⟨v 0, ?_⟩
    ext i
    fin_cases i
    · simp only [Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Matrix.cons_val_zero, mul_one]
    · have h1 : v 1 = 2 * v 0 := by
        have hmul : (2 : 𝕜) * (v 0 + -(2 : 𝕜)⁻¹ * v 1) = 0 := by rw [h0, mul_zero]
        have h2 : (2 : 𝕜) * v 0 - v 1 = 0 := by
          calc (2 : 𝕜) * v 0 - v 1 = (2 : 𝕜) * (v 0 + -(2 : 𝕜)⁻¹ * v 1) := by ring
            _ = 0 := hmul
        exact (sub_eq_zero.mp h2).symm
      simp only [Pi.smul_apply, smul_eq_mul, Fin.mk_one, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, h1, mul_comm]
  · rintro ⟨c, rfl⟩
    ext i
    rw [mulVec, dotProduct, Fin.sum_univ_two]
    fin_cases i
    · change (if (0 : Fin 2) = 0 then (if (0 : Fin 2) = 0 then (1 : 𝕜) else -(2 : 𝕜)⁻¹) else 0) *
          (c * 1) +
        (if (0 : Fin 2) = 0 then (if (1 : Fin 2) = 0 then (1 : 𝕜) else -(2 : 𝕜)⁻¹) else 0) *
          (c * 2) = 0
      simp only [↓reduceIte, h10]
      ring
    · change (if (1 : Fin 2) = 0 then (if (0 : Fin 2) = 0 then (1 : 𝕜) else -(2 : 𝕜)⁻¹) else 0) *
          (c * 1) +
        (if (1 : Fin 2) = 0 then (if (1 : Fin 2) = 0 then (1 : 𝕜) else -(2 : 𝕜)⁻¹) else 0) *
          (c * 2) = 0
      simp only [h10, ↓reduceIte, zero_mul, add_zero]

private theorem not_ker_allOnesTwo_le_couplingBlockTwo {𝕜 : Type*} [RCLike 𝕜] :
    ¬ LinearMap.ker (allOnesTwo 𝕜).mulVecLin ≤ LinearMap.ker (couplingBlockTwo 𝕜).mulVecLin := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  intro hle
  have hmem : (![(-1 : 𝕜), 1]) ∈ LinearMap.ker (allOnesTwo 𝕜).mulVecLin := by
    rw [ker_allOnesTwo_eq_span]
    exact Submodule.subset_span (Set.mem_singleton _)
  have h0 := congrFun (LinearMap.mem_ker.mp (hle hmem)) 0
  rw [mulVecLin_apply, mulVec, dotProduct, Fin.sum_univ_two] at h0
  change (if (0 : Fin 2) = 0 then (if (0 : Fin 2) = 0 then (1 : 𝕜) else -(2 : 𝕜)⁻¹) else 0) *
      (-1 : 𝕜) +
    (if (0 : Fin 2) = 0 then (if (1 : Fin 2) = 0 then (1 : 𝕜) else -(2 : 𝕜)⁻¹) else 0) *
      (1 : 𝕜) = 0 at h0
  simp only [↓reduceIte, h10] at h0
  have hval : (-3 / 2 : 𝕜) = 0 := by
    calc (-3 / 2 : 𝕜) = (1 : 𝕜) * (-1) + -(2 : 𝕜)⁻¹ * 1 := by ring
      _ = 0 := h0
  norm_num at hval

private theorem couplingBlockTwo_mul_allOnesTwo {𝕜 : Type*} [RCLike 𝕜] :
    couplingBlockTwo 𝕜 * allOnesTwo 𝕜 =
      Matrix.of fun i _ ↦ if i = 0 then (2 : 𝕜)⁻¹ else 0 := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i
  · change (if (0 : Fin 2) = 0 then (if (0 : Fin 2) = 0 then (1 : 𝕜) else -(2 : 𝕜)⁻¹) else 0) * 1 +
      (if (0 : Fin 2) = 0 then (if (1 : Fin 2) = 0 then (1 : 𝕜) else -(2 : 𝕜)⁻¹) else 0) * 1 =
      if (0 : Fin 2) = 0 then (2 : 𝕜)⁻¹ else 0
    simp only [↓reduceIte, h10]
    ring
  · change (if (1 : Fin 2) = 0 then (if (0 : Fin 2) = 0 then (1 : 𝕜) else -(2 : 𝕜)⁻¹) else 0) * 1 +
      (if (1 : Fin 2) = 0 then (if (1 : Fin 2) = 0 then (1 : 𝕜) else -(2 : 𝕜)⁻¹) else 0) * 1 =
      if (1 : Fin 2) = 0 then (2 : 𝕜)⁻¹ else 0
    simp only [h10, ↓reduceIte, zero_mul, add_zero]

private theorem couplingBlockTwo_mul_pinv_le {𝕜 : Type*} [RCLike 𝕜] :
    ((4 : 𝕜)⁻¹ • allOnesTwo 𝕜) ≤ ((2 : 𝕜)⁻¹ • allOnesTwo 𝕜) := by
  rw [Matrix.le_iff]
  have hsub : (2 : 𝕜)⁻¹ • allOnesTwo 𝕜 - (4 : 𝕜)⁻¹ • allOnesTwo 𝕜 =
      (4 : ℝ)⁻¹ • allOnesTwo 𝕜 := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, RCLike.real_smul_eq_coe_mul,
      RCLike.ofReal_inv, RCLike.ofReal_ofNat]
    ring
  rw [hsub]
  exact allOnesTwo_posSemidef.smul (by positivity)

private theorem rowBlockTwo_mul_couplingBlockTwo_conjTranspose {𝕜 : Type*} [RCLike 𝕜] (c : 𝕜) :
    (Matrix.of fun (i _ : Fin 2) ↦ if i = 0 then c else 0) * (couplingBlockTwo 𝕜)ᴴ =
      diagonal ![c * (2 : 𝕜)⁻¹, 0] := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j
  · change (if (0 : Fin 2) = 0 then c else 0) *
        star (if (0 : Fin 2) = 0 then (if (0 : Fin 2) = 0 then (1 : 𝕜) else -(2 : 𝕜)⁻¹) else 0) +
      (if (0 : Fin 2) = 0 then c else 0) *
        star (if (0 : Fin 2) = 0 then (if (1 : Fin 2) = 0 then (1 : 𝕜) else -(2 : 𝕜)⁻¹) else 0) =
      diagonal ![c * (2 : 𝕜)⁻¹, 0] 0 0
    simp only [↓reduceIte, h10, star_one, star_neg, star_inv₀, star_ofNat, diagonal_apply_eq,
      Matrix.cons_val_zero]
    ring
  · change (if (0 : Fin 2) = 0 then c else 0) *
        star (if (1 : Fin 2) = 0 then (if (0 : Fin 2) = 0 then (1 : 𝕜) else -(2 : 𝕜)⁻¹) else 0) +
      (if (0 : Fin 2) = 0 then c else 0) *
        star (if (1 : Fin 2) = 0 then (if (1 : Fin 2) = 0 then (1 : 𝕜) else -(2 : 𝕜)⁻¹) else 0) =
      diagonal ![c * (2 : 𝕜)⁻¹, 0] 0 1
    rw [diagonal_apply_ne _ h01]
    simp only [↓reduceIte, h10, star_zero, mul_zero, add_zero]
  · change (if (1 : Fin 2) = 0 then c else 0) *
        star (if (0 : Fin 2) = 0 then (if (0 : Fin 2) = 0 then (1 : 𝕜) else -(2 : 𝕜)⁻¹) else 0) +
      (if (1 : Fin 2) = 0 then c else 0) *
        star (if (0 : Fin 2) = 0 then (if (1 : Fin 2) = 0 then (1 : 𝕜) else -(2 : 𝕜)⁻¹) else 0) =
      diagonal ![c * (2 : 𝕜)⁻¹, 0] 1 0
    rw [diagonal_apply_ne _ h10]
    simp only [h10, ↓reduceIte, zero_mul, add_zero]
  · change (if (1 : Fin 2) = 0 then c else 0) *
        star (if (1 : Fin 2) = 0 then (if (0 : Fin 2) = 0 then (1 : 𝕜) else -(2 : 𝕜)⁻¹) else 0) +
      (if (1 : Fin 2) = 0 then c else 0) *
        star (if (1 : Fin 2) = 0 then (if (1 : Fin 2) = 0 then (1 : 𝕜) else -(2 : 𝕜)⁻¹) else 0) =
      diagonal ![c * (2 : 𝕜)⁻¹, 0] 1 1
    simp only [h10, ↓reduceIte, zero_mul, add_zero, diagonal_apply_eq, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]

end FinTwoHelpers

/-- **Degenerate kernel-mismatch example on `Fin 2 ⊕ Fin 2`**:
for the concrete `Fin 2 ⊕ Fin 2` Hermitian block matrices `A` and `B` over any `[RCLike 𝕜]`,
we prove `A.IsHermitian`, `B.IsHermitian`, `A ≤ B`, the explicit pseudoinverses
`A.toBlocks₂₂.pinv` and `B.toBlocks₂₂.pinv`, the exact signed principal pivot transforms
`A.signedPrincipalPivot` and `B.signedPrincipalPivot`, the Loewner inequalities
`B.toBlocks₂₂.pinv ≤ A.toBlocks₂₂.pinv`, `A.signedPrincipalPivot ≤ B.signedPrincipalPivot`, and
`A.schurComplement₂₂ ≤ B.schurComplement₂₂`, the exact kernel spans
`ker B₂₂ = span {![-1, 1]}` and `ker B₁₂ = span {![1, 2]}`, the kernel-inclusion failure
`¬ ker B₂₂ ≤ ker B₁₂`, non-positivity `¬ A.PosSemidef`, and singularity of both `(2,2)` blocks
(`A.toBlocks₂₂.det = 0` and `B.toBlocks₂₂.det = 0`). -/
theorem example_degenerate_kernel_mismatch_fin_two {𝕜 : Type*} [RCLike 𝕜] :
    let A₁₁ : Matrix (Fin 2) (Fin 2) 𝕜 := 0
    let B₁₁ : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal ![(2 : 𝕜)⁻¹, 0]
    let C₁₂ : Matrix (Fin 2) (Fin 2) 𝕜 :=
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else -(2 : 𝕜)⁻¹) else 0
    let J₂ : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of fun _ _ ↦ 1
    let A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) 𝕜 :=
      fromBlocks A₁₁ C₁₂ C₁₂ᴴ ((2 : 𝕜)⁻¹ • J₂)
    let B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) 𝕜 :=
      fromBlocks B₁₁ C₁₂ C₁₂ᴴ J₂
    let P₁₂ : Matrix (Fin 2) (Fin 2) 𝕜 :=
      Matrix.of fun i _ ↦ if i = 0 then (4 : 𝕜)⁻¹ else 0
    let Q₁₂ : Matrix (Fin 2) (Fin 2) 𝕜 :=
      Matrix.of fun i _ ↦ if i = 0 then (8 : 𝕜)⁻¹ else 0
    A.IsHermitian ∧ B.IsHermitian ∧ A ≤ B ∧
      A.toBlocks₂₂.pinv = (2 : 𝕜)⁻¹ • J₂ ∧
      B.toBlocks₂₂.pinv = (4 : 𝕜)⁻¹ • J₂ ∧
      A.signedPrincipalPivot =
        fromBlocks (diagonal ![-(8 : 𝕜)⁻¹, 0]) P₁₂ P₁₂ᴴ (-(2 : 𝕜)⁻¹ • J₂) ∧
      B.signedPrincipalPivot =
        fromBlocks (diagonal ![(7 : 𝕜) / 16, 0]) Q₁₂ Q₁₂ᴴ (-(4 : 𝕜)⁻¹ • J₂) ∧
      B.toBlocks₂₂.pinv ≤ A.toBlocks₂₂.pinv ∧
      A.signedPrincipalPivot ≤ B.signedPrincipalPivot ∧
      A.schurComplement₂₂ ≤ B.schurComplement₂₂ ∧
      LinearMap.ker B.toBlocks₂₂.mulVecLin = Submodule.span 𝕜 {![(-1 : 𝕜), 1]} ∧
      LinearMap.ker B.toBlocks₁₂.mulVecLin = Submodule.span 𝕜 {![(1 : 𝕜), 2]} ∧
      ¬ LinearMap.ker B.toBlocks₂₂.mulVecLin ≤ LinearMap.ker B.toBlocks₁₂.mulVecLin ∧
      ¬ A.PosSemidef ∧ A.toBlocks₂₂.det = 0 ∧ B.toBlocks₂₂.det = 0 := by
  intro A₁₁ B₁₁ C₁₂ J₂ A B P₁₂ Q₁₂
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hC₁₂ : C₁₂ = couplingBlockTwo 𝕜 := rfl
  have hJ₂ : J₂ = allOnesTwo 𝕜 := rfl
  have hJ₂_psd : J₂.PosSemidef := allOnesTwo_posSemidef
  have hA₂₂_psd : ((2 : 𝕜)⁻¹ • J₂).PosSemidef := half_allOnesTwo_posSemidef
  have hB₁₁_psd : B₁₁.PosSemidef := half_diag_posSemidef
  have hA : A.IsHermitian :=
    isHermitian_fromBlocks_iff.mpr
      ⟨isHermitian_zero, rfl, conjTranspose_conjTranspose C₁₂, hA₂₂_psd.isHermitian⟩
  have hB : B.IsHermitian :=
    isHermitian_fromBlocks_iff.mpr
      ⟨hB₁₁_psd.isHermitian, rfl, conjTranspose_conjTranspose C₁₂, hJ₂_psd.isHermitian⟩
  have hAB : A ≤ B := by
    rw [Matrix.le_iff]
    have hdiff₂₂ : J₂ - (2 : 𝕜)⁻¹ • J₂ = (2 : 𝕜)⁻¹ • J₂ := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have hdiff : B - A = fromBlocks B₁₁ 0 0 ((2 : 𝕜)⁻¹ • J₂) := by
      ext (i | i) (j | j)
      · simp only [B, A, A₁₁, Matrix.sub_apply, fromBlocks_apply₁₁, Matrix.zero_apply, sub_zero]
      · simp only [B, A, Matrix.sub_apply, fromBlocks_apply₁₂, sub_self, Matrix.zero_apply]
      · simp only [B, A, Matrix.sub_apply, fromBlocks_apply₂₁, sub_self, Matrix.zero_apply]
      · simpa only [B, A, Matrix.sub_apply, fromBlocks_apply₂₂] using
          congrFun (congrFun hdiff₂₂ i) j
    rw [hdiff]
    exact posSemidef_fromBlocks_zero_iff.mpr ⟨hB₁₁_psd, hA₂₂_psd⟩
  have hpinvA : A.toBlocks₂₂.pinv = (2 : 𝕜)⁻¹ • J₂ := half_allOnesTwo_pinv
  have hpinvB : B.toBlocks₂₂.pinv = (4 : 𝕜)⁻¹ • J₂ := allOnesTwo_pinv
  have hP₁₂_eq : C₁₂ * ((2 : 𝕜)⁻¹ • J₂) = P₁₂ := by
    rw [Matrix.mul_smul, hC₁₂, hJ₂, couplingBlockTwo_mul_allOnesTwo]
    ext i j
    fin_cases i
    · change (2 : 𝕜)⁻¹ * (if (0 : Fin 2) = 0 then (2 : 𝕜)⁻¹ else 0) =
        if (0 : Fin 2) = 0 then (4 : 𝕜)⁻¹ else 0
      simp only [↓reduceIte]
      norm_num
    · change (2 : 𝕜)⁻¹ * (if (1 : Fin 2) = 0 then (2 : 𝕜)⁻¹ else 0) =
        if (1 : Fin 2) = 0 then (4 : 𝕜)⁻¹ else 0
      simp only [h10, ↓reduceIte, mul_zero]
  have hQ₁₂_eq : C₁₂ * ((4 : 𝕜)⁻¹ • J₂) = Q₁₂ := by
    rw [Matrix.mul_smul, hC₁₂, hJ₂, couplingBlockTwo_mul_allOnesTwo]
    ext i j
    fin_cases i
    · change (4 : 𝕜)⁻¹ * (if (0 : Fin 2) = 0 then (2 : 𝕜)⁻¹ else 0) =
        if (0 : Fin 2) = 0 then (8 : 𝕜)⁻¹ else 0
      simp only [↓reduceIte]
      norm_num
    · change (4 : 𝕜)⁻¹ * (if (1 : Fin 2) = 0 then (2 : 𝕜)⁻¹ else 0) =
        if (1 : Fin 2) = 0 then (8 : 𝕜)⁻¹ else 0
      simp only [h10, ↓reduceIte, mul_zero]
  have hP₂₁_eq : ((2 : 𝕜)⁻¹ • J₂) * C₁₂ᴴ = P₁₂ᴴ := by
    have h := congrArg Matrix.conjTranspose hP₁₂_eq
    rw [conjTranspose_mul, conjTranspose_smul, star_inv₀, star_ofNat, hJ₂,
      allOnesTwo_isHermitian.eq] at h
    exact h
  have hQ₂₁_eq : ((4 : 𝕜)⁻¹ • J₂) * C₁₂ᴴ = Q₁₂ᴴ := by
    have h := congrArg Matrix.conjTranspose hQ₁₂_eq
    rw [conjTranspose_mul, conjTranspose_smul, star_inv₀, star_ofNat, hJ₂,
      allOnesTwo_isHermitian.eq] at h
    exact h
  have hSA : A.schurComplement₂₂ = diagonal ![-(8 : 𝕜)⁻¹, 0] := by
    rw [show A.schurComplement₂₂ = A₁₁ - C₁₂ * ((2 : 𝕜)⁻¹ • J₂).pinv * C₁₂ᴴ from rfl,
      show ((2 : 𝕜)⁻¹ • J₂).pinv = (2 : 𝕜)⁻¹ • J₂ from hpinvA, hP₁₂_eq, hC₁₂,
      show P₁₂ * (couplingBlockTwo 𝕜)ᴴ = diagonal ![(4 : 𝕜)⁻¹ * (2 : 𝕜)⁻¹, 0] from
        rowBlockTwo_mul_couplingBlockTwo_conjTranspose (4 : 𝕜)⁻¹,
      show A₁₁ = 0 from rfl, zero_sub, diagonal_neg]
    congr 1
    ext i
    fin_cases i
    · change -((4 : 𝕜)⁻¹ * (2 : 𝕜)⁻¹) = -(8 : 𝕜)⁻¹; norm_num
    · change -(0 : 𝕜) = 0; exact neg_zero
  have hSB : B.schurComplement₂₂ = diagonal ![(7 : 𝕜) / 16, 0] := by
    rw [show B.schurComplement₂₂ = B₁₁ - C₁₂ * J₂.pinv * C₁₂ᴴ from rfl,
      show J₂.pinv = (4 : 𝕜)⁻¹ • J₂ from hpinvB, hQ₁₂_eq, hC₁₂,
      show Q₁₂ * (couplingBlockTwo 𝕜)ᴴ = diagonal ![(8 : 𝕜)⁻¹ * (2 : 𝕜)⁻¹, 0] from
        rowBlockTwo_mul_couplingBlockTwo_conjTranspose (8 : 𝕜)⁻¹,
      show B₁₁ = diagonal ![(2 : 𝕜)⁻¹, 0] from rfl, diagonal_sub]
    congr 1
    ext i
    fin_cases i
    · change (2 : 𝕜)⁻¹ - (8 : 𝕜)⁻¹ * (2 : 𝕜)⁻¹ = (7 : 𝕜) / 16; norm_num
    · change (0 : 𝕜) - 0 = 0; exact sub_self 0
  have hpptA : A.signedPrincipalPivot =
      fromBlocks (diagonal ![-(8 : 𝕜)⁻¹, 0]) P₁₂ P₁₂ᴴ (-(2 : 𝕜)⁻¹ • J₂) := by
    rw [signedPrincipalPivot_def, hSA, hpinvA]
    change fromBlocks (diagonal ![-(8 : 𝕜)⁻¹, 0]) (C₁₂ * ((2 : 𝕜)⁻¹ • J₂))
      (((2 : 𝕜)⁻¹ • J₂) * C₁₂ᴴ) (-((2 : 𝕜)⁻¹ • J₂)) = _
    rw [hP₁₂_eq, hP₂₁_eq, neg_smul]
  have hpptB : B.signedPrincipalPivot =
      fromBlocks (diagonal ![(7 : 𝕜) / 16, 0]) Q₁₂ Q₁₂ᴴ (-(4 : 𝕜)⁻¹ • J₂) := by
    rw [signedPrincipalPivot_def, hSB, hpinvB]
    change fromBlocks (diagonal ![(7 : 𝕜) / 16, 0]) (C₁₂ * ((4 : 𝕜)⁻¹ • J₂))
      (((4 : 𝕜)⁻¹ • J₂) * C₁₂ᴴ) (-((4 : 𝕜)⁻¹ • J₂)) = _
    rw [hQ₁₂_eq, hQ₂₁_eq, neg_smul]
  have hpinv_le : B.toBlocks₂₂.pinv ≤ A.toBlocks₂₂.pinv := by
    rw [hpinvA, hpinvB]
    exact couplingBlockTwo_mul_pinv_le
  have hppt_le : A.signedPrincipalPivot ≤ B.signedPrincipalPivot :=
    (hA.signedPrincipalPivot_le_iff_pinv_le hB hAB).mpr hpinv_le
  have hschur_le : A.schurComplement₂₂ ≤ B.schurComplement₂₂ :=
    schurComplement₂₂_le_of_signedPrincipalPivot_le hppt_le
  have hkerB₂₂ : LinearMap.ker B.toBlocks₂₂.mulVecLin = Submodule.span 𝕜 {![(-1 : 𝕜), 1]} :=
    ker_allOnesTwo_eq_span
  have hkerB₁₂ : LinearMap.ker B.toBlocks₁₂.mulVecLin = Submodule.span 𝕜 {![(1 : 𝕜), 2]} :=
    ker_couplingBlockTwo_eq_span
  have hnot_ker :
      ¬ LinearMap.ker B.toBlocks₂₂.mulVecLin ≤ LinearMap.ker B.toBlocks₁₂.mulVecLin :=
    not_ker_allOnesTwo_le_couplingBlockTwo
  have hnot_psdA : ¬ A.PosSemidef := fun hpsd ↦ by
    have hSpsd : A.schurComplement₂₂.PosSemidef :=
      ((hA.posSemidef_iff_toBlocks₂₂_and_ker_le_and_schurComplement₂₂).mp hpsd).2.2
    have hdiag := hSpsd.diag_nonneg (i := 0)
    rw [hSA] at hdiag
    change (0 : 𝕜) ≤ -(8 : 𝕜)⁻¹ at hdiag
    rw [show -(8 : 𝕜)⁻¹ = ((-(8 : ℝ)⁻¹ : ℝ) : 𝕜) by
      rw [RCLike.ofReal_neg, RCLike.ofReal_inv, RCLike.ofReal_ofNat], RCLike.ofReal_nonneg] at hdiag
    norm_num at hdiag
  have hdetA : A.toBlocks₂₂.det = 0 := by
    change ((2 : 𝕜)⁻¹ • allOnesTwo 𝕜).det = 0
    rw [Matrix.det_smul, allOnesTwo_det, mul_zero]
  have hdetB : B.toBlocks₂₂.det = 0 := allOnesTwo_det
  exact ⟨hA, hB, hAB, hpinvA, hpinvB, hpptA, hpptB, hpinv_le, hppt_le, hschur_le,
    hkerB₂₂, hkerB₁₂, hnot_ker, hnot_psdA, hdetA, hdetB⟩

/-! ### 3. Joint Intended-Domain Non-Vacuity Witnesses -/

/-- **Strictly indefinite, singular-pivot monotonicity witness on `Fin 2 ⊕ Fin 2`**:
there exist Hermitian `Fin 2 ⊕ Fin 2` matrices `A` and `B` over any `[RCLike 𝕜]` that are BOTH
non-PSD (`¬ A.PosSemidef`, `¬ B.PosSemidef`), have singular `(2,2)` blocks (`det = 0`), active
off-diagonal coupling (`A.toBlocks₁₂ ≠ 0`), kernel mismatch
(`¬ ker B₂₂ ≤ ker B₁₂`), and satisfy `A ≤ B`, `B.toBlocks₂₂.pinv ≤ A.toBlocks₂₂.pinv`,
`A.signedPrincipalPivot ≤ B.signedPrincipalPivot`, and
`A.schurComplement₂₂ ≤ B.schurComplement₂₂`. -/
theorem witness_indefinite_singular_monotone_fin_two {𝕜 : Type*} [RCLike 𝕜] :
    ∃ A B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) 𝕜,
      A.IsHermitian ∧ B.IsHermitian ∧
      ¬ A.PosSemidef ∧ ¬ B.PosSemidef ∧
      A.toBlocks₂₂.det = 0 ∧ B.toBlocks₂₂.det = 0 ∧
      A.toBlocks₁₂ ≠ 0 ∧
      A ≤ B ∧
      B.toBlocks₂₂.pinv ≤ A.toBlocks₂₂.pinv ∧
      A.signedPrincipalPivot ≤ B.signedPrincipalPivot ∧
      A.schurComplement₂₂ ≤ B.schurComplement₂₂ ∧
      ¬ LinearMap.ker B.toBlocks₂₂.mulVecLin ≤ LinearMap.ker B.toBlocks₁₂.mulVecLin := by
  let A₁₁ : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal ![0, (-1 : 𝕜)]
  let B₁₁ : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal ![(2 : 𝕜)⁻¹, (-1 : 𝕜)]
  let C₁₂ : Matrix (Fin 2) (Fin 2) 𝕜 := couplingBlockTwo 𝕜
  let J₂ : Matrix (Fin 2) (Fin 2) 𝕜 := allOnesTwo 𝕜
  let A₂₂ : Matrix (Fin 2) (Fin 2) 𝕜 := (2 : 𝕜)⁻¹ • J₂
  let A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) 𝕜 := fromBlocks A₁₁ C₁₂ C₁₂ᴴ A₂₂
  let B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) 𝕜 := fromBlocks B₁₁ C₁₂ C₁₂ᴴ J₂
  have hJ₂_psd : J₂.PosSemidef := allOnesTwo_posSemidef
  have hA₂₂_psd : A₂₂.PosSemidef := half_allOnesTwo_posSemidef
  have hA₁₁_herm : A₁₁.IsHermitian := by
    refine isHermitian_diagonal_of_self_adjoint _ (funext fun i ↦ ?_)
    fin_cases i
    · change star (0 : 𝕜) = 0; exact star_zero _
    · change star (-1 : 𝕜) = -1; rw [star_neg, star_one]
  have hB₁₁_herm : B₁₁.IsHermitian := by
    refine isHermitian_diagonal_of_self_adjoint _ (funext fun i ↦ ?_)
    fin_cases i
    · change star (2 : 𝕜)⁻¹ = (2 : 𝕜)⁻¹; rw [star_inv₀, star_ofNat]
    · change star (-1 : 𝕜) = -1; rw [star_neg, star_one]
  have hA : A.IsHermitian :=
    isHermitian_fromBlocks_iff.mpr
      ⟨hA₁₁_herm, rfl, conjTranspose_conjTranspose C₁₂, hA₂₂_psd.isHermitian⟩
  have hB : B.IsHermitian :=
    isHermitian_fromBlocks_iff.mpr
      ⟨hB₁₁_herm, rfl, conjTranspose_conjTranspose C₁₂, hJ₂_psd.isHermitian⟩
  have hnot_psdA : ¬ A.PosSemidef := fun hpsd ↦ by
    have hdiag := hpsd.diag_nonneg (i := Sum.inl 1)
    change (0 : 𝕜) ≤ (-1 : 𝕜) at hdiag
    rw [show (-1 : 𝕜) = ((-1 : ℝ) : 𝕜) by rw [RCLike.ofReal_neg, RCLike.ofReal_one],
      RCLike.ofReal_nonneg] at hdiag
    norm_num at hdiag
  have hnot_psdB : ¬ B.PosSemidef := fun hpsd ↦ by
    have hdiag := hpsd.diag_nonneg (i := Sum.inl 1)
    change (0 : 𝕜) ≤ (-1 : 𝕜) at hdiag
    rw [show (-1 : 𝕜) = ((-1 : ℝ) : 𝕜) by rw [RCLike.ofReal_neg, RCLike.ofReal_one],
      RCLike.ofReal_nonneg] at hdiag
    norm_num at hdiag
  have hdetA : A.toBlocks₂₂.det = 0 := by
    change ((2 : 𝕜)⁻¹ • allOnesTwo 𝕜).det = 0
    rw [Matrix.det_smul, allOnesTwo_det, mul_zero]
  have hdetB : B.toBlocks₂₂.det = 0 := allOnesTwo_det
  have hA₁₂_ne : A.toBlocks₁₂ ≠ 0 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    change (1 : 𝕜) = 0 at h00
    exact one_ne_zero h00
  have hAB : A ≤ B := by
    rw [Matrix.le_iff]
    let D₁₁ : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal ![(2 : 𝕜)⁻¹, 0]
    have hD₁₁_psd : D₁₁.PosSemidef := half_diag_posSemidef
    have hdiff₁₁ : B₁₁ - A₁₁ = D₁₁ := by
      rw [show B₁₁ - A₁₁ = diagonal (fun i ↦ ![(2 : 𝕜)⁻¹, -1] i - ![0, -1] i) from
        diagonal_sub _ _]
      congr 1
      ext i
      fin_cases i
      · change (2 : 𝕜)⁻¹ - 0 = (2 : 𝕜)⁻¹; exact sub_zero _
      · change (-1 : 𝕜) - (-1) = 0; exact sub_self _
    have hdiff : B - A = fromBlocks D₁₁ 0 0 A₂₂ := by
      ext (i | i) (j | j)
      · simpa only [B, A, Matrix.sub_apply, fromBlocks_apply₁₁] using
          congrFun (congrFun hdiff₁₁ i) j
      · simp only [B, A, Matrix.sub_apply, fromBlocks_apply₁₂, sub_self, Matrix.zero_apply]
      · simp only [B, A, Matrix.sub_apply, fromBlocks_apply₂₁, sub_self, Matrix.zero_apply]
      · simp only [B, A, A₂₂, Matrix.sub_apply, fromBlocks_apply₂₂, Matrix.smul_apply, smul_eq_mul]
        ring
    rw [hdiff]
    exact posSemidef_fromBlocks_zero_iff.mpr ⟨hD₁₁_psd, hA₂₂_psd⟩
  have hpinv_le : B.toBlocks₂₂.pinv ≤ A.toBlocks₂₂.pinv := by
    have hA_pinv : A.toBlocks₂₂.pinv = (2 : 𝕜)⁻¹ • J₂ := half_allOnesTwo_pinv
    have hB_pinv : B.toBlocks₂₂.pinv = (4 : 𝕜)⁻¹ • J₂ := allOnesTwo_pinv
    rw [hA_pinv, hB_pinv]
    exact couplingBlockTwo_mul_pinv_le
  have hppt_le : A.signedPrincipalPivot ≤ B.signedPrincipalPivot :=
    (hA.signedPrincipalPivot_le_iff_pinv_le hB hAB).mpr hpinv_le
  have hschur_le : A.schurComplement₂₂ ≤ B.schurComplement₂₂ :=
    schurComplement₂₂_le_of_signedPrincipalPivot_le hppt_le
  have hnot_ker :
      ¬ LinearMap.ker B.toBlocks₂₂.mulVecLin ≤ LinearMap.ker B.toBlocks₁₂.mulVecLin :=
    not_ker_allOnesTwo_le_couplingBlockTwo
  exact ⟨A, B, hA, hB, hnot_psdA, hnot_psdB, hdetA, hdetB, hA₁₂_ne, hAB, hpinv_le, hppt_le,
    hschur_le, hnot_ker⟩

/-- **Joint intended-domain non-vacuity witness for the variational principle and concavity
theorems**: over any `[RCLike 𝕜]`, there exist singular positive semidefinite `Fin 1 ⊕ Fin 2`
matrices `A ≤ B` with shared nontrivial kernel (`ker A₂₂ = ker B₂₂ ≠ ⊥`), singular `(2,2)` blocks
(`det = 0`), active off-diagonal coupling (`A₁₂ ≠ 0`, `B₁₂ ≠ 0`), strict Loewner concavity at
`t = 1 / 2` for `signedPrincipalPivot`, `schurComplement₂₂`, and `pinv`, and a variational
minimizer `x₂` shifted by a nonzero kernel vector even when `y₂ ∉ ran A₂₂`. -/
theorem witness_singular_psd_variational_and_concavity {𝕜 : Type*} [RCLike 𝕜] :
    ∃ (A B : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) 𝕜)
      (x₁ : Fin 1 → 𝕜) (y₂ x₂ : Fin 2 → 𝕜),
      A.PosSemidef ∧ B.PosSemidef ∧ A ≤ B ∧
      A.toBlocks₂₂.det = 0 ∧ B.toBlocks₂₂.det = 0 ∧
      LinearMap.ker A.toBlocks₂₂.mulVecLin = LinearMap.ker B.toBlocks₂₂.mulVecLin ∧
      LinearMap.ker A.toBlocks₂₂.mulVecLin ≠ ⊥ ∧
      A.toBlocks₁₂ ≠ 0 ∧ B.toBlocks₁₂ ≠ 0 ∧
      ((1 - (1 / 2 : ℝ)) • A.signedPrincipalPivot + (1 / 2 : ℝ) • B.signedPrincipalPivot ≤
          ((1 - (1 / 2 : ℝ)) • A + (1 / 2 : ℝ) • B).signedPrincipalPivot ∧
        (1 - (1 / 2 : ℝ)) • A.signedPrincipalPivot + (1 / 2 : ℝ) • B.signedPrincipalPivot ≠
          ((1 - (1 / 2 : ℝ)) • A + (1 / 2 : ℝ) • B).signedPrincipalPivot) ∧
      ((1 - (1 / 2 : ℝ)) • A.schurComplement₂₂ + (1 / 2 : ℝ) • B.schurComplement₂₂ ≤
          ((1 - (1 / 2 : ℝ)) • A + (1 / 2 : ℝ) • B).schurComplement₂₂ ∧
        (1 - (1 / 2 : ℝ)) • A.schurComplement₂₂ + (1 / 2 : ℝ) • B.schurComplement₂₂ ≠
          ((1 - (1 / 2 : ℝ)) • A + (1 / 2 : ℝ) • B).schurComplement₂₂) ∧
      (((1 - (1 / 2 : ℝ)) • A.toBlocks₂₂ + (1 / 2 : ℝ) • B.toBlocks₂₂).pinv ≤
          (1 - (1 / 2 : ℝ)) • A.toBlocks₂₂.pinv + (1 / 2 : ℝ) • B.toBlocks₂₂.pinv ∧
        ((1 - (1 / 2 : ℝ)) • A.toBlocks₂₂ + (1 / 2 : ℝ) • B.toBlocks₂₂).pinv ≠
          (1 - (1 / 2 : ℝ)) • A.toBlocks₂₂.pinv + (1 / 2 : ℝ) • B.toBlocks₂₂.pinv) ∧
      y₂ ∉ LinearMap.range A.toBlocks₂₂.mulVecLin ∧
      x₂ ≠ -(A.toBlocks₂₂.pinv *ᵥ (A.toBlocks₂₁ *ᵥ x₁)) + A.toBlocks₂₂.pinv *ᵥ y₂ ∧
      IsLeast
        {r : ℝ | ∃ z₂ : Fin 2 → 𝕜,
          r = (1 / 2 : ℝ) * RCLike.re (star (Sum.elim x₁ z₂) ⬝ᵥ A *ᵥ Sum.elim x₁ z₂) -
            RCLike.re (star y₂ ⬝ᵥ (A.toBlocks₂₂ * A.toBlocks₂₂.pinv) *ᵥ z₂)}
        ((1 / 2 : ℝ) *
          RCLike.re (star (Sum.elim x₁ y₂) ⬝ᵥ A.signedPrincipalPivot *ᵥ Sum.elim x₁ y₂)) ∧
      (1 / 2 : ℝ) * RCLike.re (star (Sum.elim x₁ x₂) ⬝ᵥ A *ᵥ Sum.elim x₁ x₂) -
          RCLike.re (star y₂ ⬝ᵥ (A.toBlocks₂₂ * A.toBlocks₂₂.pinv) *ᵥ x₂) =
        (1 / 2 : ℝ) *
          RCLike.re (star (Sum.elim x₁ y₂) ⬝ᵥ A.signedPrincipalPivot *ᵥ Sum.elim x₁ y₂) := by
  obtain ⟨A, B, x₁, y₂, x₂, hA, hB, hAB, hdetA, hdetB, hker_eq, hker_ne, hA12_ne, hB12_ne,
    hppt_conc, hschur_ne, hpinv_ne, hy₂_notMem, hx₂_ne, hx₂_min⟩ :=
    Matrix.exists_fin_one_two_singular_psd_variational_witness (𝕜 := 𝕜)
  have ht : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hkerA : LinearMap.ker A.toBlocks₂₂.mulVecLin ≤ LinearMap.ker A.toBlocks₁₂.mulVecLin :=
    ((hA.isHermitian.posSemidef_iff_toBlocks₂₂_and_ker_le_and_schurComplement₂₂).mp hA).2.1
  exact ⟨A, B, x₁, y₂, x₂, hA, hB, hAB, hdetA, hdetB, hker_eq, hker_ne, hA12_ne, hB12_ne,
    hppt_conc, ⟨hA.schurComplement₂₂_concave_of_ker_eq hB hker_eq ht, hschur_ne⟩,
    ⟨hA.toBlocks₂₂.pinv_convex_of_ker_eq hB.toBlocks₂₂ hker_eq ht, hpinv_ne⟩,
    hy₂_notMem, hx₂_ne,
    isLeast_re_dotProduct_signedPrincipalPivot hA.isHermitian hA.toBlocks₂₂ hkerA x₁ y₂,
    hx₂_min⟩

/-- **Joint intended-domain non-vacuity witness for passivity preservation**:
there exists a non-Hermitian complex `Fin 1 ⊕ Fin 1` block matrix `A` with non-Hermitian `(2,2)`
block, active off-diagonal coupling (`A₁₂ ≠ 0`, `A₂₁ ≠ 0`, `A.schurComplement₂₂ ≠ A.toBlocks₁₁`),
and positive semidefinite imaginary part `0 ≤ A.imagPart`, satisfying `A.toBlocks₂₂.IsEP`,
`0 ≤ A.schurComplement₂₂.imagPart`, and `0 ≤ A.signedPrincipalPivot.imagPart`. -/
theorem witness_nonHermitian_passive_imPart :
    ∃ A : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ,
      ¬ A.IsHermitian ∧ ¬ A.toBlocks₂₂.IsHermitian ∧
        A.toBlocks₁₂ ≠ 0 ∧ A.toBlocks₂₁ ≠ 0 ∧ A.schurComplement₂₂ ≠ A.toBlocks₁₁ ∧
        0 ≤ A.imagPart ∧ A.toBlocks₂₂.IsEP ∧
        0 ≤ A.schurComplement₂₂.imagPart ∧ 0 ≤ A.signedPrincipalPivot.imagPart :=
  Matrix.exists_passive_nonHermitian_principalPivot_witness

end Papers.arxiv_2302_04293
