module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hafida Massit, Mohamed Rossafi, Choonkil
   Park, "Controlled finite continuous frames", arXiv:2310.05992 (v1),
   https://arxiv.org/abs/2310.05992. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2310_05992.GramianAndParseval

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Constructions.UnitInterval

/-!
# Concrete Examples and Counterexamples for Controlled Finite Continuous Frames

Formalization of Example 2.7 together with concrete counterexamples on finite-dimensional real
Hilbert spaces (`EuclideanSpace ℝ (Fin 2)` and `EuclideanSpace ℝ (Fin 1)`) demonstrating the
statement discrepancies recorded in `README.md#formalization-notes` for Proposition 2.6,
Example 2.7, Corollary 2.12, Theorem 2.16, and Proposition 2.18 of Massit, Rossafi, and Park
(*Controlled finite continuous frames*, `arXiv:2310.05992v1`).

## Main declarations

- `Papers.«arxiv-2310.05992».stdOp2`: bounded linear operator on `EuclideanSpace ℝ (Fin 2)`
  represented by a `2 × 2` real matrix in the standard orthonormal basis.
- `Papers.«arxiv-2310.05992».polyFrame2`: the continuous family `ς ↦ (1, ς)` in
  `EuclideanSpace ℝ (Fin 2)`.
- `Papers.«arxiv-2310.05992».example_noncommuting_controlledFrame_Icc` (Ex. 2.7 & Erratum 2):
  frame operator entries, non-positivity of the skew-perturbed operator on `[0, 1]`, and a
  positive diagonal control operator `V` with `V * S_F ≠ S_F * V`.
- `Papers.«arxiv-2310.05992».counterexample_prop2_6_commute` (Erratum 1): a `V`-controlled
  frame on `EuclideanSpace ℝ (Fin 2)` with `V ∈ GL⁺(ℝ²)` where `V * S_F ≠ S_F * V`.
- `Papers.«arxiv-2310.05992».counterexample_cor2_12_frameOp` (Erratum 3): a tight controlled frame
  with `V * S_F = S_F * V` and `β = 2` where `S_{V (S_F^{(β-1)/2} F)} = V * S_F^2 ≠ V * S_F`.
- `Papers.«arxiv-2310.05992».counterexample_thm2_16_formula` (Erratum 4): a frame `F` and Parseval
  `V`-controlled frame `G` on `EuclideanSpace ℝ (Fin 1)` for which `V * S_F^{-1/2} ∘ F` is not
  Parseval `V`-controlled and the unadjusted norm identity fails.
- `Papers.«arxiv-2310.05992».counterexample_prop2_18_trace` (Erratum 5): a non-Parseval
  `V`-controlled frame on `EuclideanSpace ℝ (Fin 1)` where `∫ ⟪F ς, V (F ς)⟫ ∂μ = 2 ≠ 1`.

## Source correspondence

From `main.tex` (`arXiv:2310.05992v1`):

- Proposition 2.6 (lines 230–261): `counterexample_prop2_6_commute`.
- Example 2.7 (lines 265–289): `polyFrame2`, `example_noncommuting_controlledFrame_Icc`.
- Corollary 2.12 (lines 369–370): `counterexample_cor2_12_frameOp`.
- Theorem 2.16 (`\label{t}`, lines 436–460) & Corollary 2.17 (lines 462–480):
  `counterexample_thm2_16_formula`.
- Proposition 2.18 (lines 483–502): `counterexample_prop2_18_trace`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ENNReal NNReal

namespace Papers.arxiv_2310_05992

section TwoDimHelpers

/-- Bounded linear operator on `EuclideanSpace ℝ (Fin 2)` given by a `2 × 2` real matrix in the
standard orthonormal basis `EuclideanSpace.basisFun (Fin 2) ℝ`. -/
noncomputable def stdOp2 (M : Matrix (Fin 2) (Fin 2) ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (Matrix.toLin ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis)
    ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis) M).toContinuousLinearMap

/-- Coordinate evaluation of `stdOp2 M` on `x : EuclideanSpace ℝ (Fin 2)`. -/
@[simp]
theorem stdOp2_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (i : Fin 2) :
    stdOp2 M x i = ∑ j : Fin 2, M i j * x j := by
  change (Matrix.toLin ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis)
    ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis) M x) i = _
  rw [Matrix.toLin_apply]
  fin_cases i <;> simp [EuclideanSpace.basisFun_toBasis, Matrix.mulVec, dotProduct]

/-- Action of `stdOp2 M` on the standard orthonormal basis vectors. -/
theorem stdOp2_basis (M : Matrix (Fin 2) (Fin 2) ℝ) (j : Fin 2) :
    stdOp2 M (EuclideanSpace.basisFun (Fin 2) ℝ j) =
      ∑ i : Fin 2, M i j • EuclideanSpace.basisFun (Fin 2) ℝ i := by
  ext i
  fin_cases i <;> simp [EuclideanSpace.basisFun_apply]

/-- Inner product matrix entry `⟪stdOp2 M e_j, e_i⟫_ℝ = M i j`. -/
theorem inner_stdOp2_basis (M : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) :
    ⟪stdOp2 M (EuclideanSpace.basisFun (Fin 2) ℝ j),
      EuclideanSpace.basisFun (Fin 2) ℝ i⟫_ℝ = M i j := by
  rw [EuclideanSpace.inner_basisFun_real, stdOp2_apply]
  rw [Finset.sum_eq_single j]
  · simp [EuclideanSpace.basisFun_apply]
  · intro k _ hkj
    simp [EuclideanSpace.basisFun_apply, hkj]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- The polynomial family `F(ς) = (1, ς)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def polyFrame2 (ς : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, ς]

/-- First coordinate of `polyFrame2 ς`. -/
@[simp]
theorem polyFrame2_apply_zero (ς : ℝ) : polyFrame2 ς 0 = 1 := rfl

/-- Second coordinate of `polyFrame2 ς`. -/
@[simp]
theorem polyFrame2_apply_one (ς : ℝ) : polyFrame2 ς 1 = ς := rfl

private lemma inner_polyFrame2_basis_zero (ς : ℝ) :
    ⟪polyFrame2 ς, EuclideanSpace.basisFun (Fin 2) ℝ 0⟫_ℝ = 1 := by
  rw [EuclideanSpace.inner_basisFun_real, polyFrame2_apply_zero]

private lemma inner_polyFrame2_basis_one (ς : ℝ) :
    ⟪polyFrame2 ς, EuclideanSpace.basisFun (Fin 2) ℝ 1⟫_ℝ = ς := by
  rw [EuclideanSpace.inner_basisFun_real, polyFrame2_apply_one]

private lemma integrable_polyFrame2_basis_zero :
    Integrable (fun ς : ℝ ↦ ‖⟪polyFrame2 ς, EuclideanSpace.basisFun (Fin 2) ℝ 0⟫_ℝ‖ ^ 2)
      (volume.restrict (Icc (0 : ℝ) 1)) := by
  simp_rw [inner_polyFrame2_basis_zero, norm_one, one_pow]
  exact integrableOn_const (hs := measure_Icc_lt_top.ne)

private lemma integrable_polyFrame2_basis_one :
    Integrable (fun ς : ℝ ↦ ‖⟪polyFrame2 ς, EuclideanSpace.basisFun (Fin 2) ℝ 1⟫_ℝ‖ ^ 2)
      (volume.restrict (Icc (0 : ℝ) 1)) := by
  simp_rw [inner_polyFrame2_basis_one, Real.norm_eq_abs, sq_abs]
  exact (continuous_pow 2).integrableOn_Icc

private lemma weaklyMeasurable_polyFrame2 :
    IsWeaklyMeasurableFamily ℝ (volume.restrict (Icc (0 : ℝ) 1)) polyFrame2 := by
  intro f
  have heq : (fun ς : ℝ ↦ ⟪polyFrame2 ς, f⟫_ℝ) = fun ς ↦ f 0 + ς * f 1 := by
    ext ς
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [polyFrame2_apply_zero, polyFrame2_apply_one, mul_comm]
  rw [heq]
  exact (continuous_const.add (continuous_id.mul continuous_const)).aestronglyMeasurable

private lemma isContinuousBessel_polyFrame2 :
    IsContinuousBessel ℝ (volume.restrict (Icc (0 : ℝ) 1)) polyFrame2 := by
  refine ⟨4, by norm_num, fun f ↦ ?_⟩
  have hpt : ∀ ς : ℝ, ‖⟪polyFrame2 ς, f⟫_ℝ‖ ^ 2 ≤
      2 * (‖⟪polyFrame2 ς, EuclideanSpace.basisFun (Fin 2) ℝ 0⟫_ℝ‖ ^ 2 * ‖f 0‖ ^ 2 +
        ‖⟪polyFrame2 ς, EuclideanSpace.basisFun (Fin 2) ℝ 1⟫_ℝ‖ ^ 2 * ‖f 1‖ ^ 2) := fun ς ↦ by
    have hin : ⟪polyFrame2 ς, f⟫_ℝ = f 0 + ς * f 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp [polyFrame2_apply_zero, polyFrame2_apply_one, mul_comm]
    rw [hin, inner_polyFrame2_basis_zero, inner_polyFrame2_basis_one]
    simp only [Real.norm_eq_abs, sq_abs, norm_one, one_pow, one_mul]
    nlinarith [sq_nonneg (f 0 - ς * f 1)]
  have hint_dom : Integrable (fun ς : ℝ ↦
      2 * (‖⟪polyFrame2 ς, EuclideanSpace.basisFun (Fin 2) ℝ 0⟫_ℝ‖ ^ 2 * ‖f 0‖ ^ 2 +
        ‖⟪polyFrame2 ς, EuclideanSpace.basisFun (Fin 2) ℝ 1⟫_ℝ‖ ^ 2 * ‖f 1‖ ^ 2))
      (volume.restrict (Icc (0 : ℝ) 1)) :=
    ((integrable_polyFrame2_basis_zero.mul_const _).add
      (integrable_polyFrame2_basis_one.mul_const _)).const_mul 2
  have hint_f : Integrable (fun ς : ℝ ↦ ‖⟪polyFrame2 ς, f⟫_ℝ‖ ^ 2)
      (volume.restrict (Icc (0 : ℝ) 1)) :=
    hint_dom.mono' ((weaklyMeasurable_polyFrame2 f).norm.pow 2)
      (Eventually.of_forall fun ς ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hpt ς)
  refine ⟨hint_f, ?_⟩
  have h0_int : (∫ ς : ℝ, ‖⟪polyFrame2 ς, EuclideanSpace.basisFun (Fin 2) ℝ 0⟫_ℝ‖ ^ 2
      ∂volume.restrict (Icc (0 : ℝ) 1)) = 1 := by
    simp_rw [inner_polyFrame2_basis_zero, norm_one, one_pow]
    rw [integral_const]
    simp [Measure.real, Real.volume_Icc]
  have h1_int : (∫ ς : ℝ, ‖⟪polyFrame2 ς, EuclideanSpace.basisFun (Fin 2) ℝ 1⟫_ℝ‖ ^ 2
      ∂volume.restrict (Icc (0 : ℝ) 1)) = 1 / 3 := by
    simp_rw [inner_polyFrame2_basis_one, Real.norm_eq_abs, sq_abs]
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      integral_pow]
    norm_num
  calc (∫ ς : ℝ, ‖⟪polyFrame2 ς, f⟫_ℝ‖ ^ 2 ∂volume.restrict (Icc (0 : ℝ) 1))
      ≤ ∫ ς : ℝ, 2 * (‖⟪polyFrame2 ς, EuclideanSpace.basisFun (Fin 2) ℝ 0⟫_ℝ‖ ^ 2 * ‖f 0‖ ^ 2 +
          ‖⟪polyFrame2 ς, EuclideanSpace.basisFun (Fin 2) ℝ 1⟫_ℝ‖ ^ 2 * ‖f 1‖ ^ 2)
          ∂volume.restrict (Icc (0 : ℝ) 1) :=
        integral_mono hint_f hint_dom hpt
    _ = 2 * ((∫ ς : ℝ, ‖⟪polyFrame2 ς, EuclideanSpace.basisFun (Fin 2) ℝ 0⟫_ℝ‖ ^ 2
          ∂volume.restrict (Icc (0 : ℝ) 1)) * ‖f 0‖ ^ 2 +
          (∫ ς : ℝ, ‖⟪polyFrame2 ς, EuclideanSpace.basisFun (Fin 2) ℝ 1⟫_ℝ‖ ^ 2
          ∂volume.restrict (Icc (0 : ℝ) 1)) * ‖f 1‖ ^ 2) := by
        rw [integral_const_mul,
          integral_add (integrable_polyFrame2_basis_zero.mul_const _)
            (integrable_polyFrame2_basis_one.mul_const _),
          integral_mul_const, integral_mul_const]
    _ = 2 * (1 * ‖f 0‖ ^ 2 + (1 / 3) * ‖f 1‖ ^ 2) := by rw [h0_int, h1_int]
    _ ≤ 4 * (‖f 0‖ ^ 2 + ‖f 1‖ ^ 2) := by
        have h0 : 0 ≤ ‖f 0‖ ^ 2 := sq_nonneg _
        have h1 : 0 ≤ ‖f 1‖ ^ 2 := sq_nonneg _
        linarith
    _ = 4 * ‖f‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

end TwoDimHelpers

/-! ### Example 2.7 and Counterexamples to Paper Discrepancies -/

section ConcreteExamplesAndErrata

/-- **Example 2.7 (`arXiv:2310.05992v1`, with Erratum 2 verification)**:
For `F(ς) = (1, ς)` on `EuclideanSpace ℝ (Fin 2)` over `([0, 1], Lebesgue)`:
1. The frame operator `S_F` has symmetric matrix `[[1, 1/2], [1/2, 1/3]]` (correcting the `-1/2`
   sign typo in the `(2, 1)` entry on line 277 of `main.tex`).
2. For the paper's operator `V_paper = [[1, 1], [-1, 1]]`, `F` is **not** a `V_paper`-controlled
   frame because `∫ ⟪e_1, F ς⟫ ⟪V_paper (F ς), e_1⟫ dς = -1/6 < 0`.
3. For the positive diagonal operator `V_diag = diag(2, 1) ∈ GL⁺(ℝ²)`, `F` is a
   `V_diag`-controlled continuous frame satisfying `V_diag * S_F ≠ S_F * V_diag`. -/
theorem example_noncommuting_controlledFrame_Icc :
    let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
    let e := EuclideanSpace.basisFun (Fin 2) ℝ
    let V_paper : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      stdOp2 (Matrix.of fun i j : Fin 2 ↦ if i = 0 then 1 else if j = 0 then -1 else 1)
    let V_diag : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      stdOp2 (Matrix.of fun i j : Fin 2 ↦ if i = j then if i = 0 then 2 else 1 else 0)
    IsWeaklyMeasurableFamily ℝ μ polyFrame2 ∧
      IsContinuousFrame ℝ μ polyFrame2 ∧
      ⟪contFrameOp ℝ μ polyFrame2 (e 0), e 0⟫_ℝ = 1 ∧
      ⟪contFrameOp ℝ μ polyFrame2 (e 1), e 0⟫_ℝ = 1 / 2 ∧
      ⟪contFrameOp ℝ μ polyFrame2 (e 0), e 1⟫_ℝ = 1 / 2 ∧
      ⟪contFrameOp ℝ μ polyFrame2 (e 1), e 1⟫_ℝ = 1 / 3 ∧
      ¬ IsControlledFrame ℝ μ V_paper polyFrame2 ∧
      IsStrictlyPositive V_diag ∧
      IsControlledFrame ℝ μ V_diag polyFrame2 ∧
      V_diag * contFrameOp ℝ μ polyFrame2 ≠ contFrameOp ℝ μ polyFrame2 * V_diag := by
  intro μ e V_paper V_diag
  have hm := weaklyMeasurable_polyFrame2
  have hb := isContinuousBessel_polyFrame2
  have hS00 : ⟪contFrameOp ℝ μ polyFrame2 (e 0), e 0⟫_ℝ = 1 := by
    rw [inner_contFrameOp_left hm hb (e 0) (e 0)]
    have heq : (fun ς : ℝ ↦ ⟪e 0, polyFrame2 ς⟫_ℝ * ⟪polyFrame2 ς, e 0⟫_ℝ) = fun _ ↦ (1 : ℝ) := by
      ext ς; rw [real_inner_comm, inner_polyFrame2_basis_zero, mul_one]
    rw [heq, integral_const]
    simp [Measure.real, Real.volume_Icc]
  have hS10 : ⟪contFrameOp ℝ μ polyFrame2 (e 1), e 0⟫_ℝ = 1 / 2 := by
    rw [inner_contFrameOp_left hm hb (e 1) (e 0)]
    have heq : (fun ς : ℝ ↦ ⟪e 1, polyFrame2 ς⟫_ℝ * ⟪polyFrame2 ς, e 0⟫_ℝ) = fun ς ↦ ς := by
      ext ς
      rw [real_inner_comm, inner_polyFrame2_basis_one, inner_polyFrame2_basis_zero, mul_one]
    rw [heq, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one, integral_id]
    norm_num
  have hS01 : ⟪contFrameOp ℝ μ polyFrame2 (e 0), e 1⟫_ℝ = 1 / 2 := by
    rw [real_inner_comm, ← ContinuousLinearMap.adjoint_inner_left, adjoint_contFrameOp, hS10]
  have hS11 : ⟪contFrameOp ℝ μ polyFrame2 (e 1), e 1⟫_ℝ = 1 / 3 := by
    rw [inner_contFrameOp_left hm hb (e 1) (e 1)]
    have heq : (fun ς : ℝ ↦ ⟪e 1, polyFrame2 ς⟫_ℝ * ⟪polyFrame2 ς, e 1⟫_ℝ) =
        fun ς ↦ ς ^ 2 := by
      ext ς
      rw [real_inner_comm, inner_polyFrame2_basis_one, sq]
    rw [heq, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
    norm_num
  have hS_quad : ∀ f : EuclideanSpace ℝ (Fin 2),
      ⟪contFrameOp ℝ μ polyFrame2 f, f⟫_ℝ =
        f 0 ^ 2 + f 0 * f 1 + (1 / 3 : ℝ) * f 1 ^ 2 := by
    intro f
    have hf : f = f 0 • e 0 + f 1 • e 1 := by
      ext i; fin_cases i <;> simp [e, EuclideanSpace.basisFun_apply]
    conv_lhs => rw [hf]
    rw [map_add, map_smul, map_smul, inner_add_left, inner_smul_left, inner_smul_left,
      inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
      inner_smul_right, hS00, hS10, hS01, hS11]
    simp only [conj_trivial]
    ring
  have hF_frame : IsContinuousFrame ℝ μ polyFrame2 := by
    refine ⟨1 / 16, 2, by norm_num, by norm_num, fun f ↦ ?_⟩
    have hint := (hb.choose_spec.2 f).1
    have hre : (∫ ς : ℝ, ‖⟪polyFrame2 ς, f⟫_ℝ‖ ^ 2 ∂μ) =
        f 0 ^ 2 + f 0 * f 1 + (1 / 3 : ℝ) * f 1 ^ 2 := by
      rw [← re_inner_contFrameOp_self hm hb f, RCLike.re_to_real, hS_quad]
    have hnorm : ‖f‖ ^ 2 = f 0 ^ 2 + f 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs]
    refine ⟨hint, ?_, ?_⟩
    · rw [hre, hnorm]
      nlinarith [sq_nonneg (15 * f 0 + 8 * f 1), sq_nonneg (f 1)]
    · rw [hre, hnorm]
      nlinarith [sq_nonneg (f 0 - f 1)]
  have hnot_Vpaper : ¬ IsControlledFrame ℝ μ V_paper polyFrame2 := by
    rintro ⟨A₀, B₀, hab⟩
    have hlow := hab.lower_le (e 1)
    rw [RCLike.re_to_real] at hlow
    have hneg : (∫ ς : ℝ, ⟪e 1, polyFrame2 ς⟫_ℝ * ⟪V_paper (polyFrame2 ς), e 1⟫_ℝ ∂μ) = -1 / 6 := by
      have heq : (fun ς : ℝ ↦ ⟪e 1, polyFrame2 ς⟫_ℝ * ⟪V_paper (polyFrame2 ς), e 1⟫_ℝ) =
          fun ς ↦ ς ^ 2 - ς := by
        ext ς
        rw [real_inner_comm, inner_polyFrame2_basis_one, EuclideanSpace.inner_basisFun_real]
        simp [V_paper, Fin.sum_univ_two, polyFrame2_apply_zero, polyFrame2_apply_one]
        ring
      rw [heq, MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_sub (f := fun ς : ℝ ↦ ς ^ 2) (g := fun ς : ℝ ↦ ς)
          ((continuous_pow 2).intervalIntegrable 0 1) (continuous_id.intervalIntegrable 0 1),
        integral_pow, integral_id]
      norm_num
    have he1_norm : ‖e 1‖ ^ 2 = 1 := by
      rw [e.orthonormal.norm_eq_one 1, one_pow]
    rw [hneg, he1_norm, mul_one] at hlow
    linarith [hab.lower_pos]
  have hVdiag_sa : IsSelfAdjoint V_diag := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    simp only [V_diag, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
    norm_num
    ring
  have hVdiag_unit : IsUnit V_diag := by
    let Vinv := stdOp2 (Matrix.of fun i j : Fin 2 ↦ if i = j then if i = 0 then 1 / 2 else 1 else 0)
    refine ⟨⟨V_diag, Vinv, ?_, ?_⟩, rfl⟩
    · ext x i
      fin_cases i <;> simp [V_diag, Vinv, mul_apply_eq_comp, Fin.sum_univ_two]
    · ext x i
      fin_cases i <;> simp [V_diag, Vinv, mul_apply_eq_comp, Fin.sum_univ_two]
  have hVdiag_sp : IsStrictlyPositive V_diag := by
    refine ContinuousLinearMap.isStrictlyPositive_of_lowerFormBoundOn hVdiag_sa zero_lt_one ?_
    rw [ContinuousLinearMap.lowerFormBoundOn_iff]
    intro x _
    rw [RCLike.re_to_real, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [V_diag, PiLp.inner_apply, Fin.sum_univ_two, stdOp2_apply, Matrix.of_apply,
      RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
    norm_num
    nlinarith [sq_nonneg (x 0)]
  have hVdiag_ctrl : IsControlledFrame ℝ μ V_diag polyFrame2 := by
    refine ⟨1 / 30, 4, hVdiag_unit, by norm_num, by norm_num, fun f ↦ ?_⟩
    have hint := integrable_inner_mul_inner_controlled V_diag hm hb f
    have hre : (∫ ς : ℝ, ⟪f, polyFrame2 ς⟫_ℝ * ⟪V_diag (polyFrame2 ς), f⟫_ℝ ∂μ) =
        2 * f 0 ^ 2 + (3 / 2 : ℝ) * f 0 * f 1 + (1 / 3 : ℝ) * f 1 ^ 2 := by
      have h1 : (∫ ς : ℝ, ⟪f, polyFrame2 ς⟫_ℝ * ⟪V_diag (polyFrame2 ς), f⟫_ℝ ∂μ) =
          ⟪contFrameOp ℝ μ polyFrame2 f, V_diag.adjoint f⟫_ℝ := by
        rw [← inner_controlledFrameOp_left V_diag hm hb, controlledFrameOp_apply,
          ContinuousLinearMap.adjoint_inner_right]
      have hadj : V_diag.adjoint = V_diag := hVdiag_sa.adjoint_eq
      rw [h1, hadj]
      have hf : f = f 0 • e 0 + f 1 • e 1 := by
        ext i; fin_cases i <;> simp [e, EuclideanSpace.basisFun_apply]
      have hVf : V_diag f = (2 * f 0) • e 0 + f 1 • e 1 := by
        ext i
        fin_cases i <;> simp [V_diag, e, EuclideanSpace.basisFun_apply]
      nth_rw 1 [hf]
      rw [hVf]
      rw [map_add, map_smul, map_smul, inner_add_left, inner_smul_left, inner_smul_left,
        inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
        inner_smul_right, hS00, hS10, hS01, hS11]
      simp only [conj_trivial]
      ring
    have hnorm : ‖f‖ ^ 2 = f 0 ^ 2 + f 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs]
    refine ⟨hint, RCLike.im_to_real, ?_, ?_⟩
    · rw [RCLike.re_to_real, hre, hnorm]
      nlinarith [sq_nonneg (5 * f 0 + 2 * f 1), sq_nonneg (f 0)]
    · rw [RCLike.re_to_real, hre, hnorm]
      nlinarith [sq_nonneg (f 0 - f 1)]
  have hnoncomm : V_diag * contFrameOp ℝ μ polyFrame2 ≠ contFrameOp ℝ μ polyFrame2 * V_diag := by
    intro hcomm
    have h1 := congr_arg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦
      ⟪T (e 1), e 0⟫_ℝ) hcomm
    rw [mul_apply_eq_comp, mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_right,
      hVdiag_sa.adjoint_eq] at h1
    have hVe0 : V_diag (e 0) = (2 : ℝ) • e 0 := by
      ext i; fin_cases i <;> simp [V_diag, e, EuclideanSpace.basisFun_apply, PiLp.single_apply]
    have hVe1 : V_diag (e 1) = e 1 := by
      ext i; fin_cases i <;> simp [V_diag, e, EuclideanSpace.basisFun_apply, PiLp.single_apply]
    rw [hVe0, hVe1, inner_smul_right, hS10] at h1
    norm_num at h1
  exact ⟨hm, hF_frame, hS00, hS10, hS01, hS11, hnot_Vpaper, hVdiag_sp, hVdiag_ctrl, hnoncomm⟩

/-- **Erratum 1 (Counterexample to Proposition 2.6, `arXiv:2310.05992v1` lines 230–261)**:
On `H = EuclideanSpace ℝ (Fin 2)` over `Fin 2` with counting measure, the frame `F 0 = e_0`,
`F 1 = 2 • e_1` and the strictly positive operator `V = [[2, 1], [1, 2]] ∈ GL⁺(ℝ²)` form a
`V`-controlled continuous frame for which `V * S_F ≠ S_F * V`. -/
theorem counterexample_prop2_6_commute :
    let μ : Measure (Fin 2) := Measure.count
    let e := EuclideanSpace.basisFun (Fin 2) ℝ
    let F : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun ς ↦ if ς = 0 then e 0 else (2 : ℝ) • e 1
    let V : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      stdOp2 (Matrix.of fun i j : Fin 2 ↦ if i = j then 2 else 1)
    IsWeaklyMeasurableFamily ℝ μ F ∧
      IsContinuousBessel ℝ μ F ∧
      IsStrictlyPositive V ∧
      IsControlledFrame ℝ μ V F ∧
      V * contFrameOp ℝ μ F ≠ contFrameOp ℝ μ F * V := by
  intro μ e F V
  have hm : IsWeaklyMeasurableFamily ℝ μ F := fun _ ↦
    (measurable_of_countable _).aestronglyMeasurable
  have hb : IsContinuousBessel ℝ μ F := by
    refine ⟨4, by norm_num, fun f ↦ ⟨Integrable.of_finite (μ := Measure.count), ?_⟩⟩
    rw [integral_countable (Integrable.of_finite (μ := Measure.count)),
      tsum_fintype, Fin.sum_univ_two]
    simp only [Measure.real_def, Measure.count_singleton, ENNReal.toReal_one, one_smul, e, F,
      ↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_ne_self, inner_smul_left, RCLike.conj_to_real,
      EuclideanSpace.basisFun_inner, Real.norm_eq_abs, sq_abs]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (f 0), sq_nonneg (f 1)]
  have hV_sa : IsSelfAdjoint V := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    simp only [V, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
    norm_num
    ring
  have hV_unit : IsUnit V := by
    let Vinv := stdOp2 (Matrix.of fun i j : Fin 2 ↦ if i = j then 2 / 3 else -1 / 3)
    refine ⟨⟨V, Vinv, ?_, ?_⟩, rfl⟩
    · ext x i
      fin_cases i <;> simp [V, Vinv, mul_apply_eq_comp, Fin.sum_univ_two] <;> ring
    · ext x i
      fin_cases i <;> simp [V, Vinv, mul_apply_eq_comp, Fin.sum_univ_two] <;> ring
  have hV_sp : IsStrictlyPositive V := by
    refine ContinuousLinearMap.isStrictlyPositive_of_lowerFormBoundOn hV_sa zero_lt_one ?_
    rw [ContinuousLinearMap.lowerFormBoundOn_iff]
    intro x _
    rw [RCLike.re_to_real, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [V, PiLp.inner_apply, Fin.sum_univ_two, stdOp2_apply, Matrix.of_apply,
      RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
    norm_num
    nlinarith [sq_nonneg (x 0 + x 1)]
  have hVe0 : V (e 0) = (2 : ℝ) • e 0 + e 1 := by
    ext i; fin_cases i <;> simp [V, e, EuclideanSpace.basisFun_apply, PiLp.single_apply]
  have hVe1 : V (e 1) = e 0 + (2 : ℝ) • e 1 := by
    ext i; fin_cases i <;> simp [V, e, EuclideanSpace.basisFun_apply, PiLp.single_apply]
  have hctrl : IsControlledFrame ℝ μ V F := by
    refine ⟨1 / 2, 12, hV_unit, by norm_num, by norm_num, fun f ↦ ?_⟩
    have hval : (∫ ς : Fin 2, ⟪f, F ς⟫_ℝ * ⟪V (F ς), f⟫_ℝ ∂μ) =
        2 * f 0 ^ 2 + 5 * f 0 * f 1 + 8 * f 1 ^ 2 := by
      rw [integral_countable (Integrable.of_finite (μ := Measure.count)),
        tsum_fintype, Fin.sum_univ_two]
      simp only [Measure.real_def, Measure.count_singleton, ENNReal.toReal_one, one_smul, F,
        ↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_ne_self, map_smul, inner_smul_left,
        inner_smul_right, RCLike.conj_to_real]
      rw [real_inner_comm, real_inner_comm, hVe0, hVe1, inner_add_left, inner_add_left,
        inner_smul_left, inner_smul_left, RCLike.conj_to_real]
      simp only [e, EuclideanSpace.inner_basisFun_real, EuclideanSpace.basisFun_inner]
      ring
    have hnorm : ‖f‖ ^ 2 = f 0 ^ 2 + f 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs]
    refine ⟨Integrable.of_finite (μ := Measure.count), RCLike.im_to_real, ?_, ?_⟩
    · rw [RCLike.re_to_real, hval, hnorm]
      nlinarith [sq_nonneg (3 * f 0 + 5 * f 1), sq_nonneg (f 1)]
    · rw [RCLike.re_to_real, hval, hnorm]
      nlinarith [sq_nonneg (2 * f 0 - f 1), sq_nonneg (f 1)]
  have hnoncomm : V * contFrameOp ℝ μ F ≠ contFrameOp ℝ μ F * V := by
    intro hcomm
    have h1 := congr_arg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦
      ⟪T (e 1), e 0⟫_ℝ) hcomm
    rw [mul_apply_eq_comp, mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_right,
      hV_sa.adjoint_eq] at h1
    have hS01 : ⟪contFrameOp ℝ μ F (e 1), e 0⟫_ℝ = 0 := by
      rw [inner_contFrameOp_left hm hb,
        integral_countable (Integrable.of_finite (μ := Measure.count)),
        tsum_fintype, Fin.sum_univ_two]
      simp [Measure.real_def, F, inner_smul_left,
        e.orthonormal.inner_eq_zero (by decide : (1 : Fin 2) ≠ 0)]
    have hS11 : ⟪contFrameOp ℝ μ F (e 1), e 1⟫_ℝ = 4 := by
      rw [inner_contFrameOp_left hm hb,
        integral_countable (Integrable.of_finite (μ := Measure.count)),
        tsum_fintype, Fin.sum_univ_two]
      simp [Measure.real_def, F, inner_smul_left, inner_smul_right,
        e.orthonormal.inner_eq_zero (by decide : (1 : Fin 2) ≠ 0)]
      norm_num
    have hS00 : ⟪contFrameOp ℝ μ F (e 0), e 0⟫_ℝ = 1 := by
      rw [inner_contFrameOp_left hm hb,
        integral_countable (Integrable.of_finite (μ := Measure.count)),
        tsum_fintype, Fin.sum_univ_two]
      simp [Measure.real_def, F, inner_smul_left]
    have hS10 : ⟪contFrameOp ℝ μ F (e 0), e 1⟫_ℝ = 0 := by
      rw [inner_contFrameOp_left hm hb,
        integral_countable (Integrable.of_finite (μ := Measure.count)),
        tsum_fintype, Fin.sum_univ_two]
      simp [Measure.real_def, F, inner_smul_right,
        e.orthonormal.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1)]
    rw [hVe0, hVe1, inner_add_right, inner_smul_right, map_add, map_smul, inner_add_left,
      inner_smul_left, RCLike.conj_to_real, hS01, hS11, hS00] at h1
    norm_num at h1
  exact ⟨hm, hb, hV_sp, hctrl, hnoncomm⟩

/-- **Erratum 3 (Counterexample to Corollary 2.12, `arXiv:2310.05992v1` lines 369–370)**:
On `H = EuclideanSpace ℝ (Fin 1)` over `Fin 1` with counting measure, for `F 0 = 2 • e_0`,
`V = 1`, and `β = 2`, `F` is a `V`-controlled frame commuting with `S_F = 4 • 1`, yet the
controlled frame operator of `S_F^{(β-1)/2} ∘ F = 4 • e_0` is `16 • 1 = V ∘ S_F^2 ≠ 4 • 1 =
V ∘ S_F`. -/
theorem counterexample_cor2_12_frameOp :
    let μ : Measure (Fin 1) := Measure.count
    let e := EuclideanSpace.basisFun (Fin 1) ℝ
    let F : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ (2 : ℝ) • e 0
    let V : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) := 1
    IsWeaklyMeasurableFamily ℝ μ F ∧
      IsContinuousBessel ℝ μ F ∧
      IsControlledFrame ℝ μ V F ∧
      Commute V (contFrameOp ℝ μ F) ∧
      controlledFrameOp ℝ μ V
          (fun ς ↦ posOpRpow (contFrameOp ℝ μ F) ((2 - 1) / 2) (F ς)) ≠
        V.comp (contFrameOp ℝ μ F) := by
  intro μ e F V
  have hm : IsWeaklyMeasurableFamily ℝ μ F := fun _ ↦
    (measurable_of_countable _).aestronglyMeasurable
  have hb : IsContinuousBessel ℝ μ F := by
    refine ⟨4, by norm_num, fun f ↦ ⟨Integrable.of_finite (μ := Measure.count), ?_⟩⟩
    rw [integral_countable (Integrable.of_finite (μ := Measure.count)),
      tsum_fintype, Fin.sum_univ_one]
    simp [Measure.real_def, e, F, EuclideanSpace.norm_sq_eq, PiLp.inner_apply, PiLp.single_apply]
    nlinarith [sq_abs (f 0)]
  have hS : contFrameOp ℝ μ F = (4 : ℝ) • (1 : EuclideanSpace ℝ (Fin 1) →L[ℝ]
      EuclideanSpace ℝ (Fin 1)) := by
    refine ContinuousLinearMap.ext fun f ↦ ext_inner_right ℝ fun g ↦ ?_
    rw [inner_contFrameOp_left hm hb,
      integral_countable (Integrable.of_finite (μ := Measure.count)),
      tsum_fintype, Fin.sum_univ_one]
    simp only [Measure.real_def, Measure.count_singleton, ENNReal.toReal_one, one_smul, e, F,
      inner_smul_right, inner_smul_left, RCLike.conj_to_real, EuclideanSpace.inner_basisFun_real,
      EuclideanSpace.basisFun_inner, smul_apply, one_apply_eq_self]
    rw [PiLp.inner_apply, Fin.sum_univ_one]
    simp
    ring
  have hctrl : IsControlledFrame ℝ μ V F := by
    refine ⟨4, 4, isUnit_one, by norm_num, le_rfl, fun f ↦ ?_⟩
    have hint := integrable_inner_mul_inner_controlled V hm hb f
    have hre : (∫ ς : Fin 1, ⟪f, F ς⟫_ℝ * ⟪V (F ς), f⟫_ℝ ∂μ) = 4 * ‖f‖ ^ 2 := by
      rw [← inner_controlledFrameOp_left V hm hb, controlledFrameOp_apply, hS]
      simp [V, inner_smul_left]
    rw [hre, RCLike.im_to_real, RCLike.re_to_real]
    exact ⟨hint, rfl, le_rfl, le_rfl⟩
  have hcomm : Commute V (contFrameOp ℝ μ F) := Commute.one_left _
  have hneq : controlledFrameOp ℝ μ V
      (fun ς ↦ posOpRpow (contFrameOp ℝ μ F) ((2 - 1) / 2) (F ς)) ≠
      V.comp (contFrameOp ℝ μ F) := by
    have hS_sp : IsStrictlyPositive (contFrameOp ℝ μ F) :=
      (isContinuousFrame_iff_isStrictlyPositive_contFrameOp hm).mp
        (isContinuousFrame_of_isControlledFrame hm hb hctrl)
    have hcomp := (isControlledFrame_frameOp_rpow_comp hm hb hctrl hcomm 2).2
    rw [hcomp]
    intro heq
    have h0 := congr_arg (fun T : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) ↦
      ⟪T (e 0), e 0⟫_ℝ) heq
    have hS2 : posOpRpow (contFrameOp ℝ μ F) 2 =
        (contFrameOp ℝ μ F) * (contFrameOp ℝ μ F) := by
      have h1 : (2 : ℝ) = 1 + 1 := by norm_num
      rw [h1, ← posOpRpow_mul_posOpRpow hS_sp, posOpRpow_one hS_sp]
    rw [hS2, hS] at h0
    simp [V, e, smul_apply, inner_smul_left] at h0
  exact ⟨hm, hb, hctrl, hcomm, hneq⟩

/-- **Erratum 4 (Counterexample to Theorem 2.16, `arXiv:2310.05992v1` lines 436–460)**:
On `H = EuclideanSpace ℝ (Fin 1)` over `Fin 1` with counting measure, for `F 0 = 2 • e_0`,
`V = 2 • 1`, and `G 0 = (1 / √2) • e_0`:
1. `V ∈ GL⁺(H)`, `F` is a continuous frame (`S_F = 4 • 1`), and `G` is a Parseval `V`-controlled
   frame.
2. The paper's candidate `V ∘ S_F^{-1/2} ∘ F` equals `2 • e_0`, which is **not** a Parseval
   `V`-controlled frame (`S_{V (2 • e_0)} = 8 • 1 ≠ 1`).
3. The unadjusted identity of Theorem 2.16 fails (`18 - 8√2 ≠ 16 - 8√2`). -/
theorem counterexample_thm2_16_formula :
    let μ : Measure (Fin 1) := Measure.count
    let e := EuclideanSpace.basisFun (Fin 1) ℝ
    let F : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ (2 : ℝ) • e 0
    let V : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) := (2 : ℝ) • 1
    let G : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ (1 / Real.sqrt 2) • e 0
    IsStrictlyPositive V ∧
      IsWeaklyMeasurableFamily ℝ μ F ∧
      IsContinuousFrame ℝ μ F ∧
      IsWeaklyMeasurableFamily ℝ μ G ∧
      IsContinuousBessel ℝ μ G ∧
      IsParsevalControlledFrame ℝ μ V G ∧
      ¬ IsParsevalControlledFrame ℝ μ V
          (fun ς ↦ (V.comp (invSqrt (contFrameOp ℝ μ F))) (F ς)) ∧
      (∫ ς : Fin 1, ‖V (G ς - F ς)‖ ^ 2 ∂μ) ≠
        (∫ ς : Fin 1, ‖V (invSqrt (contFrameOp ℝ μ F) (F ς)) - V (F ς)‖ ^ 2 ∂μ) +
          ∫ ς : Fin 1, ‖V (posOpRpow (contFrameOp ℝ μ F) (1 / 4) (G ς) -
            posOpRpow (contFrameOp ℝ μ F) (-1 / 4) (F ς))‖ ^ 2 ∂μ := by
  intro μ e F V G
  have hV_unit : IsUnit V := by
    refine ⟨⟨V, (1 / 2 : ℝ) • 1, ?_, ?_⟩, rfl⟩
    · ext x; simp [V, smul_smul]
    · ext x; simp [V, smul_smul]
  have hV_sp : IsStrictlyPositive V := by
    refine ContinuousLinearMap.isStrictlyPositive_of_lowerFormBoundOn
      (by
        rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
        intro x y
        simp [V, inner_smul_left, inner_smul_right]) zero_lt_two ?_
    rw [ContinuousLinearMap.lowerFormBoundOn_iff]
    intro x _
    simp [V, inner_smul_left]
  have hmF : IsWeaklyMeasurableFamily ℝ μ F := fun _ ↦
    (measurable_of_countable _).aestronglyMeasurable
  have hmG : IsWeaklyMeasurableFamily ℝ μ G := fun _ ↦
    (measurable_of_countable _).aestronglyMeasurable
  have hbF : IsContinuousBessel ℝ μ F := by
    refine ⟨4, by norm_num, fun f ↦ ⟨Integrable.of_finite (μ := Measure.count), ?_⟩⟩
    rw [integral_countable (Integrable.of_finite (μ := Measure.count)),
      tsum_fintype, Fin.sum_univ_one]
    simp [Measure.real_def, e, F, EuclideanSpace.norm_sq_eq, PiLp.inner_apply, PiLp.single_apply]
    nlinarith [sq_abs (f 0)]
  have hbG : IsContinuousBessel ℝ μ G := by
    refine ⟨1, zero_le_one, fun f ↦ ⟨Integrable.of_finite (μ := Measure.count), ?_⟩⟩
    rw [integral_countable (Integrable.of_finite (μ := Measure.count)),
      tsum_fintype, Fin.sum_univ_one]
    simp only [Measure.real_def, Measure.count_singleton, ENNReal.toReal_one, one_smul, e, G,
      inner_smul_left, RCLike.conj_to_real, EuclideanSpace.basisFun_inner, Real.norm_eq_abs,
      sq_abs, mul_pow, one_div, inv_pow, Real.sq_sqrt zero_le_two]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (f 0)]
  have hS : contFrameOp ℝ μ F = (4 : ℝ) • (1 : EuclideanSpace ℝ (Fin 1) →L[ℝ]
      EuclideanSpace ℝ (Fin 1)) := by
    refine ContinuousLinearMap.ext fun f ↦ ext_inner_right ℝ fun g ↦ ?_
    rw [inner_contFrameOp_left hmF hbF,
      integral_countable (Integrable.of_finite (μ := Measure.count)),
      tsum_fintype, Fin.sum_univ_one]
    simp only [Measure.real_def, Measure.count_singleton, ENNReal.toReal_one, one_smul, e, F,
      inner_smul_right, inner_smul_left, RCLike.conj_to_real, EuclideanSpace.inner_basisFun_real,
      EuclideanSpace.basisFun_inner, smul_apply, one_apply_eq_self]
    rw [PiLp.inner_apply, Fin.sum_univ_one]
    simp
    ring
  have hF_frame : IsContinuousFrame ℝ μ F := by
    rw [isContinuousFrame_iff_isUnit_contFrameOp hmF, hS]
    refine ⟨⟨(4 : ℝ) • 1, (1 / 4 : ℝ) • 1, ?_, ?_⟩, rfl⟩
    · ext x; simp [smul_smul]
    · ext x; simp [smul_smul]
  have hG_pars : IsParsevalControlledFrame ℝ μ V G := by
    refine ⟨hV_unit, zero_lt_one, le_rfl, fun f ↦
      ⟨Integrable.of_finite (μ := Measure.count), RCLike.im_to_real, ?_, ?_⟩⟩
    · rw [RCLike.re_to_real, integral_countable (Integrable.of_finite (μ := Measure.count)),
        tsum_fintype, Fin.sum_univ_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      simp only [Measure.real_def, Measure.count_singleton, ENNReal.toReal_one, one_smul, e, G,
        V, smul_apply, one_apply_eq_self, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        EuclideanSpace.inner_basisFun_real, EuclideanSpace.basisFun_inner, Real.norm_eq_abs, sq_abs]
      have hsq : (1 / Real.sqrt 2) ^ 2 = 2⁻¹ := by
        rw [one_div, inv_pow, Real.sq_sqrt zero_le_two]
      nlinarith [sq_nonneg (f 0)]
    · rw [RCLike.re_to_real, integral_countable (Integrable.of_finite (μ := Measure.count)),
        tsum_fintype, Fin.sum_univ_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      simp only [Measure.real_def, Measure.count_singleton, ENNReal.toReal_one, one_smul, e, G,
        V, smul_apply, one_apply_eq_self, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        EuclideanSpace.inner_basisFun_real, EuclideanSpace.basisFun_inner, Real.norm_eq_abs, sq_abs]
      have hsq : (1 / Real.sqrt 2) ^ 2 = 2⁻¹ := by
        rw [one_div, inv_pow, Real.sq_sqrt zero_le_two]
      nlinarith [sq_nonneg (f 0)]
  have hS_sp : IsStrictlyPositive (contFrameOp ℝ μ F) :=
    (isContinuousFrame_iff_isStrictlyPositive_contFrameOp hmF).mp hF_frame
  have hinvS : invSqrt (contFrameOp ℝ μ F) = (1 / 2 : ℝ) • (1 : EuclideanSpace ℝ (Fin 1) →L[ℝ]
      EuclideanSpace ℝ (Fin 1)) := by
    have h1 : ((1 / 2 : ℝ) • (1 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))) *
        CFC.sqrt (contFrameOp ℝ μ F) = 1 := by
      have hsqrt : CFC.sqrt (contFrameOp ℝ μ F) = (2 : ℝ) • (1 : EuclideanSpace ℝ (Fin 1) →L[ℝ]
          EuclideanSpace ℝ (Fin 1)) := by
        have h4 : contFrameOp ℝ μ F = algebraMap ℝ≥0 (EuclideanSpace ℝ (Fin 1) →L[ℝ]
            EuclideanSpace ℝ (Fin 1)) 4 := by
          rw [hS]; ext x; simp [Algebra.algebraMap_eq_smul_one, NNReal.smul_def]
        rw [h4, CFC.sqrt_algebraMap]
        have hs4 : NNReal.sqrt 4 = 2 := by
          rw [show (4 : ℝ≥0) = 2 ^ 2 by norm_num, NNReal.sqrt_sq]
        rw [hs4]
        ext x; simp [Algebra.algebraMap_eq_smul_one, NNReal.smul_def]
      rw [hsqrt]
      ext x; simp [smul_smul]
    have h2 : invSqrt (contFrameOp ℝ μ F) =
        (((1 / 2 : ℝ) • 1) * CFC.sqrt (contFrameOp ℝ μ F)) * invSqrt (contFrameOp ℝ μ F) := by
      rw [h1, one_mul]
    rw [h2, mul_assoc, mul_def (CFC.sqrt _), cfcSqrt_comp_invSqrt hS_sp, mul_one]
  have hnot_cand : ¬ IsParsevalControlledFrame ℝ μ V
      (fun ς ↦ (V.comp (invSqrt (contFrameOp ℝ μ F))) (F ς)) := by
    intro hcand
    have heq := hcand.integral_eq (e 0)
    rw [integral_countable (Integrable.of_finite (μ := Measure.count)),
      tsum_fintype, Fin.sum_univ_one] at heq
    simp only [Measure.real_def, Measure.count_singleton, ENNReal.toReal_one, one_smul,
      ContinuousLinearMap.comp_apply, hinvS, F, V, smul_apply, one_apply_eq_self, smul_smul,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
      e.orthonormal.norm_eq_one 0, one_pow, RCLike.ofReal_real_eq_id, id_eq] at heq
    norm_num at heq
  have hpow14 : posOpRpow (contFrameOp ℝ μ F) (1 / 4) =
      (Real.sqrt 2 : ℝ) • (1 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) := by
    rw [posOpRpow_def, hS, ← Algebra.algebraMap_eq_smul_one, cfc_algebraMap,
      Algebra.algebraMap_eq_smul_one]
    congr 1
    have h4 : (4 : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← Real.rpow_natCast 2 2, ← Real.rpow_mul zero_le_two,
        Real.sqrt_eq_rpow]
      norm_num
    exact h4
  have hpowm14 : posOpRpow (contFrameOp ℝ μ F) (-1 / 4) =
      (1 / Real.sqrt 2 : ℝ) • (1 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) := by
    rw [posOpRpow_def, hS, ← Algebra.algebraMap_eq_smul_one, cfc_algebraMap,
      Algebra.algebraMap_eq_smul_one]
    congr 1
    have h4 : (4 : ℝ) ^ (-1 / 4 : ℝ) = 1 / Real.sqrt 2 := by
      rw [show (-1 / 4 : ℝ) = -(1 / 4 : ℝ) by norm_num, Real.rpow_neg (by norm_num),
        show (4 : ℝ) = 2 ^ 2 by norm_num, ← Real.rpow_natCast 2 2, ← Real.rpow_mul zero_le_two,
        Real.sqrt_eq_rpow, one_div]
      norm_num
    exact h4
  have hneq : (∫ ς : Fin 1, ‖V (G ς - F ς)‖ ^ 2 ∂μ) ≠
      (∫ ς : Fin 1, ‖V (invSqrt (contFrameOp ℝ μ F) (F ς)) - V (F ς)‖ ^ 2 ∂μ) +
        ∫ ς : Fin 1, ‖V (posOpRpow (contFrameOp ℝ μ F) (1 / 4) (G ς) -
          posOpRpow (contFrameOp ℝ μ F) (-1 / 4) (F ς))‖ ^ 2 ∂μ := by
    rw [integral_countable (Integrable.of_finite (μ := Measure.count)),
      integral_countable (Integrable.of_finite (μ := Measure.count)),
      integral_countable (Integrable.of_finite (μ := Measure.count)),
      tsum_fintype, tsum_fintype, tsum_fintype,
      Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [Measure.real_def, Measure.count_singleton, ENNReal.toReal_one, one_smul, hinvS,
      hpow14, hpowm14, F, G, V, smul_apply, one_apply_eq_self, ← sub_smul, smul_smul, norm_smul,
      Real.norm_eq_abs, e.orthonormal.norm_eq_one 0, mul_one, sq_abs]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hinv_sq : (1 / Real.sqrt 2) ^ 2 = 2⁻¹ := by
      rw [one_div, inv_pow, Real.sq_sqrt zero_le_two]
    have hmul : Real.sqrt 2 * (1 / Real.sqrt 2) = 1 :=
      mul_one_div_cancel (Real.sqrt_ne_zero'.mpr zero_lt_two)
    intro heq
    nlinarith [Real.sqrt_pos.mpr zero_lt_two]
  exact ⟨hV_sp, hmF, hF_frame, hmG, hbG, hG_pars, hnot_cand, hneq⟩

/-- **Erratum 5 (Counterexample to Proposition 2.18, `arXiv:2310.05992v1` lines 483–502)**:
On `H = EuclideanSpace ℝ (Fin 1)` over `Fin 1` with counting measure, `F 0 = e_0` and `V = 2 • 1`
form a non-Parseval `V`-controlled frame with `∫ ⟪F ς, V (F ς)⟫ ∂μ = 2 ≠ 1 = finrank ℝ H`. -/
theorem counterexample_prop2_18_trace :
    let μ : Measure (Fin 1) := Measure.count
    let e := EuclideanSpace.basisFun (Fin 1) ℝ
    let F : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ e 0
    let V : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) := (2 : ℝ) • 1
    IsWeaklyMeasurableFamily ℝ μ F ∧
      IsContinuousBessel ℝ μ F ∧
      IsControlledFrame ℝ μ V F ∧
      (∫ ς : Fin 1, ⟪F ς, V (F ς)⟫_ℝ ∂μ) ≠
        (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ) := by
  intro μ e F V
  have hm : IsWeaklyMeasurableFamily ℝ μ F := fun _ ↦
    (measurable_of_countable _).aestronglyMeasurable
  have hb : IsContinuousBessel ℝ μ F := by
    refine ⟨1, zero_le_one, fun f ↦ ⟨Integrable.of_finite (μ := Measure.count), ?_⟩⟩
    rw [integral_countable (Integrable.of_finite (μ := Measure.count)),
      tsum_fintype, Fin.sum_univ_one]
    simp [Measure.real_def, e, F, EuclideanSpace.norm_sq_eq, PiLp.inner_apply, PiLp.single_apply]
  have hV_unit : IsUnit V := by
    refine ⟨⟨V, (1 / 2 : ℝ) • 1, ?_, ?_⟩, rfl⟩
    · ext x; simp [V, smul_smul]
    · ext x; simp [V, smul_smul]
  have hctrl : IsControlledFrame ℝ μ V F := by
    refine ⟨2, 2, hV_unit, by norm_num, le_rfl, fun f ↦
      ⟨Integrable.of_finite (μ := Measure.count), RCLike.im_to_real, ?_, ?_⟩⟩
    · rw [RCLike.re_to_real, integral_countable (Integrable.of_finite (μ := Measure.count)),
        tsum_fintype, Fin.sum_univ_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      simp [Measure.real_def, e, F, V, smul_apply, one_apply_eq_self, inner_smul_left,
        PiLp.inner_apply, PiLp.single_apply]
      nlinarith
    · rw [RCLike.re_to_real, integral_countable (Integrable.of_finite (μ := Measure.count)),
        tsum_fintype, Fin.sum_univ_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      simp [Measure.real_def, e, F, V, smul_apply, one_apply_eq_self, inner_smul_left,
        PiLp.inner_apply, PiLp.single_apply]
      nlinarith
  have hneq : (∫ ς : Fin 1, ⟪F ς, V (F ς)⟫_ℝ ∂μ) ≠
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ) := by
    rw [integral_countable (Integrable.of_finite (μ := Measure.count)),
      tsum_fintype, Fin.sum_univ_one]
    simp [Measure.real_def, F, V, smul_apply, one_apply_eq_self, inner_smul_right,
      e.orthonormal.norm_eq_one 0]
  exact ⟨hm, hb, hctrl, hneq⟩

end ConcreteExamplesAndErrata

end Papers.arxiv_2310_05992
