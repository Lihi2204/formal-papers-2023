module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Divya Jindal, Jyoti, and Lalit Kumar Vashisht, "Sums of Frames from the Weyl--Heisenberg Group
and Applications to Frame Algorithm", arXiv:2306.09493 (v1), https://arxiv.org/abs/2306.09493
(also published in Advances in Pure and Applied Mathematics, 2026, DOI:
10.21494/ISTE.OP.2026.1441). Original paper copyright (c) 2023 the authors, licensed under CC BY
4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2306_09493/README.md. -/

public import PaperLib.Analysis.InnerProductSpace.FrameAlgorithm
public import Papers.arxiv_2306_09493.WeylHeisenberg

import Papers.arxiv_2306_09493.HilbertFrameSums

/-!
# Applications of Frame Sum Bounds to the Frame Algorithm

Section 4 (`\label{subsec2}`) of Divya Jindal, Jyoti, and Lalit Kumar Vashisht,
*Sums of Frames from the Weyl--Heisenberg Group and Applications to Frame Algorithm*,
`arXiv:2306.09493v1`.

## Main declarations

- **Two-frame weighted sum example (`\label{exfal}`)**: `WeylHeisenberg.exfalF`,
  `WeylHeisenberg.exfalG`, `WeylHeisenberg.exfalSum`, `WeylHeisenberg.exfalGRepaired`,
  `WeylHeisenberg.exfalSumRepaired`, `WeylHeisenberg.hasBounds_exfalF`,
  `WeylHeisenberg.frameWidth_exfalF`, `WeylHeisenberg.frameAlg_exfalF`,
  `WeylHeisenberg.not_isTight_exfalG_nine`, `WeylHeisenberg.hasBounds_exfalG`,
  `WeylHeisenberg.exfalG_bounds_sharp`, `WeylHeisenberg.hasBounds_exfal_sum`,
  `WeylHeisenberg.frameWidth_exfal_sum`, `WeylHeisenberg.frameWidth_exfal_sum_lt`,
  `WeylHeisenberg.pow_frameWidth_exfal_sum_lt`, `WeylHeisenberg.frameAlg_exfal_sum`,
  `WeylHeisenberg.isTight_exfalGRepaired`, `WeylHeisenberg.hasBounds_exfal_sum_repaired`,
  `WeylHeisenberg.frameWidth_exfal_sum_repaired`,
  `WeylHeisenberg.frameWidth_exfal_sum_repaired_lt`,
  `WeylHeisenberg.pow_frameWidth_exfal_sum_repaired_lt`,
  `WeylHeisenberg.frameAlg_exfal_sum_repaired`.
- **Dual-frame sum example (`\label{dualexaalgo}`)**: `WeylHeisenberg.dualexF`,
  `WeylHeisenberg.dualexG`, `WeylHeisenberg.dualexSum`, `WeylHeisenberg.hasBounds_dualexF`,
  `WeylHeisenberg.hasBounds_dualexG`, `WeylHeisenberg.isDualFrame_dualexF_dualexG`,
  `WeylHeisenberg.hasBounds_dualex_sum`, `WeylHeisenberg.frameWidth_dualexF`,
  `WeylHeisenberg.frameWidth_dualexG`, `WeylHeisenberg.frameWidth_dualex_sum`,
  `WeylHeisenberg.frameWidth_dualex_sum_lt`, `WeylHeisenberg.pow_frameWidth_dualex_sum_lt`,
  `WeylHeisenberg.frameAlg_dualex_sum`.
- **Operator-weighted sum example (`\label{operexaalgo}`)**: `WeylHeisenberg.operexF`,
  `WeylHeisenberg.operexG`, `WeylHeisenberg.operexTheta1`, `WeylHeisenberg.operexTheta2`,
  `WeylHeisenberg.operexSum`, `WeylHeisenberg.isTight_operexG`,
  `WeylHeisenberg.norm_operexTheta1`, `WeylHeisenberg.norm_operexTheta2`,
  `WeylHeisenberg.adjoint_operexTheta1_lower`, `WeylHeisenberg.adjoint_operexTheta2_lower`,
  `WeylHeisenberg.hasBounds_operex_sum`, `WeylHeisenberg.frameWidth_operex_sum`,
  `WeylHeisenberg.frameWidth_operex_sum_lt`, `WeylHeisenberg.pow_frameWidth_operex_sum_lt`,
  `WeylHeisenberg.frameAlg_operex_sum`.
- **Scalar-perturbed sum example (`\label{bddexaalgo}`)**: `WeylHeisenberg.bddexAlpha`,
  `WeylHeisenberg.bddexBeta`, `WeylHeisenberg.bddexSum`,
  `WeylHeisenberg.bddAbove_norm_bddexAlpha`, `WeylHeisenberg.sInf_norm_bddexAlpha`,
  `WeylHeisenberg.sSup_norm_bddexAlpha`, `WeylHeisenberg.bddAbove_norm_bddexBeta`,
  `WeylHeisenberg.sInf_norm_bddexBeta`, `WeylHeisenberg.sSup_norm_bddexBeta`,
  `WeylHeisenberg.hasBounds_bddex_sum`, `WeylHeisenberg.frameWidth_bddex_sum`,
  `WeylHeisenberg.frameWidth_bddex_sum_lt`, `WeylHeisenberg.pow_frameWidth_bddex_sum_lt`,
  `WeylHeisenberg.frameAlg_bddex_sum`.

## Source correspondence

From `LKVashisht.tex` (`\label{subsec2}`):
- Frame width `\eqref{wid1}`: `InnerProductSpace.frameWidth`.
- Theorem `\label{thm44}` (Frame Algorithm, Christensen p. 14):
  `FiniteFrame.HasBounds.norm_sub_frameAlgIter_le`, `FiniteFrame.HasBounds.tendsto_frameAlgIter`,
  `InnerProductSpace.IsHilbertFrame.norm_sub_frameAlgIter_le`, and
  `InnerProductSpace.IsHilbertFrame.tendsto_frameAlgIter`
  (`PaperLib.Analysis.InnerProductSpace.FrameAlgorithm`), applied in
  `WeylHeisenberg.frameAlg_exfalF`, `WeylHeisenberg.frameAlg_exfal_sum`,
  `WeylHeisenberg.frameAlg_exfal_sum_repaired`, `WeylHeisenberg.frameAlg_dualex_sum`,
  `WeylHeisenberg.frameAlg_operex_sum`, and `WeylHeisenberg.frameAlg_bddex_sum`.
- Example `\label{exfal}`: `WeylHeisenberg.exfalF`, `WeylHeisenberg.exfalG`,
  `WeylHeisenberg.hasBounds_exfalF`, `WeylHeisenberg.not_isTight_exfalG_nine`,
  `WeylHeisenberg.hasBounds_exfalG`, `WeylHeisenberg.hasBounds_exfal_sum`,
  `WeylHeisenberg.exfalGRepaired`, `WeylHeisenberg.isTight_exfalGRepaired`,
  `WeylHeisenberg.hasBounds_exfal_sum_repaired`.
- Example `\label{dualexaalgo}`: `WeylHeisenberg.dualexF`, `WeylHeisenberg.dualexG`,
  `WeylHeisenberg.hasBounds_dualexF`, `WeylHeisenberg.hasBounds_dualexG`,
  `WeylHeisenberg.isDualFrame_dualexF_dualexG`, `WeylHeisenberg.hasBounds_dualex_sum`,
  `WeylHeisenberg.frameWidth_dualex_sum_lt`.
- Example `\label{operexaalgo}`: `WeylHeisenberg.operexF`, `WeylHeisenberg.operexG`,
  `WeylHeisenberg.operexTheta1`, `WeylHeisenberg.operexTheta2`,
  `WeylHeisenberg.hasBounds_operex_sum`, `WeylHeisenberg.frameWidth_operex_sum_lt`.
- Example `\label{bddexaalgo}`: `WeylHeisenberg.bddexAlpha`, `WeylHeisenberg.bddexBeta`,
  `WeylHeisenberg.hasBounds_bddex_sum`, `WeylHeisenberg.frameWidth_bddex_sum_lt`.

## Implementation notes

In Example `\label{exfal}`, the second family `exfalG = {(0, 3), (√3, 0), (√3, 0)}` in
`EuclideanSpace ℂ (Fin 2)` satisfies `∑ i, ‖⟪exfalG i, x⟫_ℂ‖ ^ 2 = 6 * ‖x 0‖ ^ 2 + 9 * ‖x 1‖ ^ 2`,
so it is not `9`-tight (`not_isTight_exfalG_nine`, refuted at `![1, 0]` where `6 ≠ 9`) and
instead has sharp frame bounds `(6, 9)` (`hasBounds_exfalG`). Applying the two-frame sum theorem
with `(6, 9)` yields frame bounds `(57604, 180032)` and frame width `122428 / 237636 < 3 / 5`
(`hasBounds_exfal_sum`, `frameWidth_exfal_sum_lt`), still strictly accelerating the Frame
Algorithm over `exfalF` alone. Replacing the second vector `(√3, 0)` with `(√6, 0)` yields
`exfalGRepaired = {(0, 3), (√6, 0), (√3, 0)}`, which is `9`-tight (`isTight_exfalGRepaired`) and
recovers the paper's stated bounds `(87604, 180032)` and width `92428 / 267636 < 3 / 5`
(`hasBounds_exfal_sum_repaired`, `frameWidth_exfal_sum_repaired_lt`).
-/

public section
noncomputable section

open Filter Set Topology ContinuousLinearMap
open scoped InnerProductSpace

namespace Papers.arxiv_2306_09493

namespace WeylHeisenberg

/-! ### Private Euclidean coordinate and Frame Algorithm helpers -/

private lemma norm_sq_finTwo_complex (x : EuclideanSpace ℂ (Fin 2)) :
    ‖x‖ ^ 2 = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

private lemma norm_sq_finThree_complex (x : EuclideanSpace ℂ (Fin 3)) :
    ‖x‖ ^ 2 = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + ‖x 2‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, add_assoc]

private lemma inner_toLp2_ofReal (a b : ℝ) (x : EuclideanSpace ℂ (Fin 2)) :
    ⟪WithLp.toLp 2 ![(a : ℂ), (b : ℂ)], x⟫_ℂ = (a : ℂ) * x 0 + (b : ℂ) * x 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

private lemma norm_ofReal_mul_sq (r : ℝ) (z : ℂ) :
    ‖(r : ℂ) * z‖ ^ 2 = r ^ 2 * ‖z‖ ^ 2 := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

private lemma norm_inner_toLp2_fst_sq (a : ℝ) (x : EuclideanSpace ℂ (Fin 2)) :
    ‖⟪WithLp.toLp 2 ![(a : ℂ), 0], x⟫_ℂ‖ ^ 2 = a ^ 2 * ‖x 0‖ ^ 2 := by
  have h := inner_toLp2_ofReal a 0 x
  rw [Complex.ofReal_zero, zero_mul, add_zero] at h
  rw [h, norm_ofReal_mul_sq]

private lemma norm_inner_toLp2_snd_sq (b : ℝ) (x : EuclideanSpace ℂ (Fin 2)) :
    ‖⟪WithLp.toLp 2 ![0, (b : ℂ)], x⟫_ℂ‖ ^ 2 = b ^ 2 * ‖x 1‖ ^ 2 := by
  have h := inner_toLp2_ofReal 0 b x
  rw [Complex.ofReal_zero, zero_mul, zero_add] at h
  rw [h, norm_ofReal_mul_sq]

private lemma norm_inner_toLp2_diag_sq (a : ℝ) (x : EuclideanSpace ℂ (Fin 2)) :
    ‖⟪WithLp.toLp 2 ![(a : ℂ), (a : ℂ)], x⟫_ℂ‖ ^ 2 = a ^ 2 * ‖x 0 + x 1‖ ^ 2 := by
  have h := inner_toLp2_ofReal a a x
  rw [← mul_add] at h
  rw [h, norm_ofReal_mul_sq]

private lemma norm_add_sq_le_two_mul (z w : ℂ) :
    ‖z + w‖ ^ 2 ≤ 2 * (‖z‖ ^ 2 + ‖w‖ ^ 2) := by
  have hpar := parallelogram_law_with_norm ℂ z w
  linarith [sq_nonneg ‖z - w‖]

private lemma inner_toLp3_zero (a : ℝ) (x : EuclideanSpace ℂ (Fin 3)) :
    ⟪WithLp.toLp 2 ![(a : ℂ), 0, 0], x⟫_ℂ = (a : ℂ) * x 0 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

private lemma inner_toLp3_one (b : ℝ) (x : EuclideanSpace ℂ (Fin 3)) :
    ⟪WithLp.toLp 2 ![0, (b : ℂ), 0], x⟫_ℂ = (b : ℂ) * x 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

private lemma inner_toLp3_two (c : ℝ) (x : EuclideanSpace ℂ (Fin 3)) :
    ⟪WithLp.toLp 2 ![0, 0, (c : ℂ)], x⟫_ℂ = (c : ℂ) * x 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

private lemma pow_lt_pow_of_nonneg_of_lt {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {k : ℕ}
    (hk : 1 ≤ k) : a ^ k < b ^ k :=
  pow_lt_pow_left₀ hab ha (by omega)

private lemma finiteFrame_alg_pair {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [Fintype ι] {A B : ℝ} {Φ : ι → E}
    (h : FiniteFrame.HasBounds 𝕜 A B Φ) (φ : E) :
    (∀ k : ℕ, ‖φ - InnerProductSpace.frameAlgIter (FiniteFrame.frameOp 𝕜 Φ) A B φ k‖ ≤
      (InnerProductSpace.frameWidth A B) ^ k * ‖φ‖) ∧
    Filter.Tendsto (InnerProductSpace.frameAlgIter (FiniteFrame.frameOp 𝕜 Φ) A B φ)
      Filter.atTop (nhds φ) :=
  ⟨fun k ↦ h.norm_sub_frameAlgIter_le φ k, h.tendsto_frameAlgIter φ⟩

/-! ### Example `\label{exfal}` (`EuclideanSpace ℂ (Fin 2)`) -/

section Exfal

/-- First frame `ℱ = {(√6, √6), (0, 2), (2, 0)}` in `EuclideanSpace ℂ (Fin 2)`. -/
def exfalF : Fin 3 → EuclideanSpace ℂ (Fin 2)
  | 0 => WithLp.toLp 2 ![((Real.sqrt 6 : ℝ) : ℂ), ((Real.sqrt 6 : ℝ) : ℂ)]
  | 1 => WithLp.toLp 2 ![0, 2]
  | 2 => WithLp.toLp 2 ![2, 0]

@[simp, grind =]
theorem exfalF_zero :
    exfalF 0 = WithLp.toLp 2 ![((Real.sqrt 6 : ℝ) : ℂ), ((Real.sqrt 6 : ℝ) : ℂ)] := by rfl

@[simp, grind =]
theorem exfalF_one : exfalF 1 = WithLp.toLp 2 ![0, 2] := by rfl

@[simp, grind =]
theorem exfalF_two : exfalF 2 = WithLp.toLp 2 ![2, 0] := by rfl

/-- Second frame `ℱ₂ = {(0, 3), (√3, 0), (√3, 0)}` in `EuclideanSpace ℂ (Fin 2)`. -/
def exfalG : Fin 3 → EuclideanSpace ℂ (Fin 2)
  | 0 => WithLp.toLp 2 ![0, 3]
  | 1 => WithLp.toLp 2 ![((Real.sqrt 3 : ℝ) : ℂ), 0]
  | 2 => WithLp.toLp 2 ![((Real.sqrt 3 : ℝ) : ℂ), 0]

@[simp, grind =]
theorem exfalG_zero : exfalG 0 = WithLp.toLp 2 ![0, 3] := by rfl

@[simp, grind =]
theorem exfalG_one : exfalG 1 = WithLp.toLp 2 ![((Real.sqrt 3 : ℝ) : ℂ), 0] := by rfl

@[simp, grind =]
theorem exfalG_two : exfalG 2 = WithLp.toLp 2 ![((Real.sqrt 3 : ℝ) : ℂ), 0] := by rfl

/-- Weighted sum `ℱ_Σ = {1 • exfalF k + 100 • exfalG k}_{k=0}^2` in `EuclideanSpace ℂ (Fin 2)`.
-/
def exfalSum (i : Fin 3) : EuclideanSpace ℂ (Fin 2) :=
  (1 : ℂ) • exfalF i + (100 : ℂ) • exfalG i

/-- Definitional equation for `WeylHeisenberg.exfalSum`. -/
theorem exfalSum_def :
    exfalSum = fun i ↦ (1 : ℂ) • exfalF i + (100 : ℂ) • exfalG i := by rfl

@[simp, grind =]
theorem exfalSum_apply (i : Fin 3) :
    exfalSum i = (1 : ℂ) • exfalF i + (100 : ℂ) • exfalG i := by rfl

/-- Repaired second frame `{(0, 3), (√6, 0), (√3, 0)}` in `EuclideanSpace ℂ (Fin 2)`, which is
genuinely `9`-tight. -/
def exfalGRepaired : Fin 3 → EuclideanSpace ℂ (Fin 2)
  | 0 => WithLp.toLp 2 ![0, 3]
  | 1 => WithLp.toLp 2 ![((Real.sqrt 6 : ℝ) : ℂ), 0]
  | 2 => WithLp.toLp 2 ![((Real.sqrt 3 : ℝ) : ℂ), 0]

@[simp, grind =]
theorem exfalGRepaired_zero : exfalGRepaired 0 = WithLp.toLp 2 ![0, 3] := by rfl

@[simp, grind =]
theorem exfalGRepaired_one :
    exfalGRepaired 1 = WithLp.toLp 2 ![((Real.sqrt 6 : ℝ) : ℂ), 0] := by rfl

@[simp, grind =]
theorem exfalGRepaired_two :
    exfalGRepaired 2 = WithLp.toLp 2 ![((Real.sqrt 3 : ℝ) : ℂ), 0] := by rfl

/-- Weighted sum `{(1 : ℂ) • exfalF i + (100 : ℂ) • exfalGRepaired i}` using the repaired
`9`-tight second frame. -/
def exfalSumRepaired (i : Fin 3) : EuclideanSpace ℂ (Fin 2) :=
  (1 : ℂ) • exfalF i + (100 : ℂ) • exfalGRepaired i

/-- Definitional equation for `WeylHeisenberg.exfalSumRepaired`. -/
theorem exfalSumRepaired_def :
    exfalSumRepaired = fun i ↦ (1 : ℂ) • exfalF i + (100 : ℂ) • exfalGRepaired i := by rfl

@[simp, grind =]
theorem exfalSumRepaired_apply (i : Fin 3) :
    exfalSumRepaired i = (1 : ℂ) • exfalF i + (100 : ℂ) • exfalGRepaired i := by rfl

private lemma sum_inner_sq_exfalF (x : EuclideanSpace ℂ (Fin 2)) :
    ∑ i : Fin 3, ‖⟪exfalF i, x⟫_ℂ‖ ^ 2 =
      6 * ‖x 0 + x 1‖ ^ 2 + 4 * ‖x 1‖ ^ 2 + 4 * ‖x 0‖ ^ 2 := by
  rw [Fin.sum_univ_three, exfalF_zero, exfalF_one, exfalF_two]
  have h0 := norm_inner_toLp2_diag_sq (Real.sqrt 6) x
  have h1 := norm_inner_toLp2_snd_sq 2 x
  have h2 := norm_inner_toLp2_fst_sq 2 x
  rw [Real.sq_sqrt (by norm_num)] at h0
  simp only [Complex.ofReal_ofNat] at h1 h2
  rw [h0, h1, h2]
  norm_num

/-- `exfalF` has frame bounds `(4, 16)` in `EuclideanSpace ℂ (Fin 2)`. -/
theorem hasBounds_exfalF : FiniteFrame.HasBounds ℂ 4 16 exfalF := by
  rw [FiniteFrame.hasBounds_iff]
  refine ⟨by norm_num, by norm_num, fun x ↦ ?_⟩
  rw [sum_inner_sq_exfalF, norm_sq_finTwo_complex]
  have hadd := norm_add_sq_le_two_mul (x 0) (x 1)
  have hsq : 0 ≤ ‖x 0 + x 1‖ ^ 2 := sq_nonneg _
  constructor <;> nlinarith

/-- The frame width of `exfalF` with bounds `(4, 16)` equals `3 / 5`. -/
theorem frameWidth_exfalF : InnerProductSpace.frameWidth 4 16 = 3 / 5 := by
  rw [InnerProductSpace.frameWidth_def]
  norm_num

/-- Frame Algorithm error bound and convergence for `exfalF`. -/
theorem frameAlg_exfalF (φ : EuclideanSpace ℂ (Fin 2)) :
    (∀ k : ℕ,
      ‖φ - InnerProductSpace.frameAlgIter (FiniteFrame.frameOp ℂ exfalF) 4 16 φ k‖ ≤
        (3 / 5 : ℝ) ^ k * ‖φ‖) ∧
    Filter.Tendsto
      (InnerProductSpace.frameAlgIter (FiniteFrame.frameOp ℂ exfalF) 4 16 φ)
      Filter.atTop (nhds φ) := by
  simpa only [frameWidth_exfalF] using finiteFrame_alg_pair hasBounds_exfalF φ

private lemma sum_inner_sq_exfalG (x : EuclideanSpace ℂ (Fin 2)) :
    ∑ i : Fin 3, ‖⟪exfalG i, x⟫_ℂ‖ ^ 2 = 6 * ‖x 0‖ ^ 2 + 9 * ‖x 1‖ ^ 2 := by
  rw [Fin.sum_univ_three, exfalG_zero, exfalG_one, exfalG_two]
  have h0 := norm_inner_toLp2_snd_sq 3 x
  have h1 := norm_inner_toLp2_fst_sq (Real.sqrt 3) x
  rw [Real.sq_sqrt (by norm_num)] at h1
  simp only [Complex.ofReal_ofNat] at h0
  rw [h0, h1]
  ring

/-- Counterexample to the source claim that `exfalG` is `9`-tight: testing at `![1, 0]` gives
frame sum `6 ≠ 9`. -/
theorem not_isTight_exfalG_nine : ¬ FiniteFrame.IsTight ℂ 9 exfalG := by
  intro h
  have hx := h.sum_norm_inner_sq (WithLp.toLp 2 ![1, 0])
  rw [sum_inner_sq_exfalG, norm_sq_finTwo_complex] at hx
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, norm_one, norm_zero] at hx
  norm_num at hx

/-- `exfalG` has sharp frame bounds `(6, 9)` in `EuclideanSpace ℂ (Fin 2)`. -/
theorem hasBounds_exfalG : FiniteFrame.HasBounds ℂ 6 9 exfalG := by
  rw [FiniteFrame.hasBounds_iff]
  refine ⟨by norm_num, by norm_num, fun x ↦ ?_⟩
  rw [sum_inner_sq_exfalG, norm_sq_finTwo_complex]
  constructor <;> nlinarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖]

/-- Sharpness of `(6, 9)` for `exfalG`: `∑ i, ‖⟪exfalG i, e₀⟫‖^2 = 6` and
`∑ i, ‖⟪exfalG i, e₁⟫‖^2 = 9`. -/
theorem exfalG_bounds_sharp :
    (∑ i : Fin 3, ‖⟪exfalG i, WithLp.toLp 2 ![1, 0]⟫_ℂ‖ ^ 2 = 6) ∧
      (∑ i : Fin 3, ‖⟪exfalG i, WithLp.toLp 2 ![0, 1]⟫_ℂ‖ ^ 2 = 9) := by
  constructor <;>
    · rw [sum_inner_sq_exfalG]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, norm_one, norm_zero]
      norm_num

private lemma sum_smul_two_exfal_apply {G : Fin 3 → EuclideanSpace ℂ (Fin 2)}
    (hF : FiniteFrame.HasBounds ℂ 4 16 exfalF) {A₂ B₂ : ℝ}
    (hG : FiniteFrame.HasBounds ℂ A₂ B₂ G)
    (hcond : 2 * Real.sqrt 16 * ((100 : ℝ) * Real.sqrt B₂) < 4 + 10000 * A₂) :
    FiniteFrame.HasBounds ℂ (4 + 10000 * A₂ - 2 * 100 * Real.sqrt (16 * B₂))
      (2 * (16 + 10000 * B₂)) (fun i ↦ (1 : ℂ) • exfalF i + (100 : ℂ) • G i) := by
  let v : Fin 2 → Fin 3 → EuclideanSpace ℂ (Fin 2) := ![exfalF, G]
  let c : Fin 2 → ℂ := ![1, 100]
  let A : Fin 2 → ℝ := ![4, A₂]
  let B : Fin 2 → ℝ := ![16, B₂]
  have hv : ∀ j : Fin 2, InnerProductSpace.IsHilbertFrame ℂ (v j) (A j) (B j) := fun j ↦ by
    fin_cases j
    · exact FiniteFrame.hasBounds_iff_isHilbertFrame.mp hF
    · exact FiniteFrame.hasBounds_iff_isHilbertFrame.mp hG
  have her : (Finset.univ.erase (0 : Fin 2) : Finset (Fin 2)) = {1} := by decide
  have hc0 : c 0 ≠ 0 := by simp [c]
  have hnorm1 : ‖(1 : ℂ)‖ = 1 := norm_one
  have hnorm100 : ‖(100 : ℂ)‖ = 100 := by norm_num
  have hcond' : 2 * Real.sqrt (B 0) * (∑ j ∈ Finset.univ.erase 0, ‖c j‖ * Real.sqrt (B j)) <
      ‖c 0‖ * A 0 + ∑ j ∈ Finset.univ.erase 0, (‖c j‖ ^ 2 / ‖c 0‖) * A j := by
    rw [her, Finset.sum_singleton, Finset.sum_singleton]
    simp only [c, A, B, Matrix.cons_val_zero, Matrix.cons_val_one, hnorm1, hnorm100]
    norm_num at hcond ⊢
    exact hcond
  have hsum := isHilbertFrame_sum_smul_of_le_two (le_refl 2) hv 0 hc0 hcond'
  have hfam : (fun x : Fin 3 ↦ ∑ i : Fin 2, c i • v i x) =
      fun i : Fin 3 ↦ (1 : ℂ) • exfalF i + (100 : ℂ) • G i := by
    funext x
    simp [Fin.sum_univ_two, v, c]
  have hlo : (∑ i : Fin 2, ‖c i‖ ^ 2 * A i -
      2 * ∑ i ∈ Finset.univ.erase 0, ‖c 0‖ * ‖c i‖ * Real.sqrt (B 0 * B i)) =
      4 + 10000 * A₂ - 2 * 100 * Real.sqrt (16 * B₂) := by
    rw [her, Finset.sum_singleton, Fin.sum_univ_two]
    simp only [c, A, B, Matrix.cons_val_zero, Matrix.cons_val_one, hnorm1, hnorm100]
    ring
  have hhi : (2 : ℕ) * ∑ i : Fin 2, ‖c i‖ ^ 2 * B i = 2 * (16 + 10000 * B₂) := by
    rw [Fin.sum_univ_two]
    simp only [c, B, Matrix.cons_val_zero, Matrix.cons_val_one, hnorm1, hnorm100, Nat.cast_ofNat]
    ring
  rw [hfam, hlo, hhi] at hsum
  exact FiniteFrame.hasBounds_iff_isHilbertFrame.mpr hsum

/-- With the actual frame bounds `(6, 9)` of `exfalG`, the weighted sum `exfalSum` has frame
bounds `(57604, 180032)` in `EuclideanSpace ℂ (Fin 2)`. -/
theorem hasBounds_exfal_sum : FiniteFrame.HasBounds ℂ 57604 180032 exfalSum := by
  have hrt16 : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hrt9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hrt144 : Real.sqrt (16 * 9) = 12 := by
    rw [show (16 * 9 : ℝ) = 12 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hcond : 2 * Real.sqrt 16 * ((100 : ℝ) * Real.sqrt 9) < 4 + 10000 * 6 := by
    rw [hrt16, hrt9]
    norm_num
  have hraw := sum_smul_two_exfal_apply hasBounds_exfalF hasBounds_exfalG hcond
  have hlo : 4 + 10000 * (6 : ℝ) - 2 * 100 * Real.sqrt (16 * 9) = 57604 := by
    rw [hrt144]; norm_num
  have hhi : 2 * (16 + 10000 * (9 : ℝ)) = 180032 := by norm_num
  rwa [hlo, hhi, ← exfalSum_def] at hraw

/-- The frame width of `exfalSum` with bounds `(57604, 180032)` equals `122428 / 237636`. -/
theorem frameWidth_exfal_sum :
    InnerProductSpace.frameWidth 57604 180032 = 122428 / 237636 := by
  rw [InnerProductSpace.frameWidth_def]
  norm_num

/-- Strict frame width improvement `frameWidth 57604 180032 < frameWidth 4 16` (`< 3 / 5`). -/
theorem frameWidth_exfal_sum_lt :
    InnerProductSpace.frameWidth 57604 180032 < InnerProductSpace.frameWidth 4 16 ∧
      (122428 / 237636 : ℝ) < 3 / 5 := by
  rw [frameWidth_exfal_sum, frameWidth_exfalF]
  constructor <;> norm_num

/-- Exponential rate improvement `(122428 / 237636) ^ k < (3 / 5) ^ k` for all `k ≥ 1`. -/
theorem pow_frameWidth_exfal_sum_lt {k : ℕ} (hk : 1 ≤ k) :
    (122428 / 237636 : ℝ) ^ k < (3 / 5 : ℝ) ^ k :=
  pow_lt_pow_of_nonneg_of_lt (by norm_num) (by norm_num) hk

/-- Frame Algorithm error bound and convergence for `exfalSum`. -/
theorem frameAlg_exfal_sum (φ : EuclideanSpace ℂ (Fin 2)) :
    (∀ k : ℕ,
      ‖φ - InnerProductSpace.frameAlgIter (FiniteFrame.frameOp ℂ exfalSum) 57604 180032 φ k‖ ≤
        (122428 / 237636 : ℝ) ^ k * ‖φ‖) ∧
    Filter.Tendsto
      (InnerProductSpace.frameAlgIter (FiniteFrame.frameOp ℂ exfalSum) 57604 180032 φ)
      Filter.atTop (nhds φ) := by
  simpa only [frameWidth_exfal_sum] using finiteFrame_alg_pair hasBounds_exfal_sum φ

/-- The repaired family `exfalGRepaired = {(0, 3), (√6, 0), (√3, 0)}` is a `9`-tight frame in
`EuclideanSpace ℂ (Fin 2)`. -/
theorem isTight_exfalGRepaired : FiniteFrame.IsTight ℂ 9 exfalGRepaired := by
  rw [FiniteFrame.isTight_iff]
  refine ⟨by norm_num, fun x ↦ ?_⟩
  rw [Fin.sum_univ_three, exfalGRepaired_zero, exfalGRepaired_one, exfalGRepaired_two,
    norm_sq_finTwo_complex]
  have h0 := norm_inner_toLp2_snd_sq 3 x
  have h1 := norm_inner_toLp2_fst_sq (Real.sqrt 6) x
  have h2 := norm_inner_toLp2_fst_sq (Real.sqrt 3) x
  rw [Real.sq_sqrt (by norm_num)] at h1
  rw [Real.sq_sqrt (by norm_num)] at h2
  simp only [Complex.ofReal_ofNat] at h0
  rw [h0, h1, h2]
  ring

/-- With the repaired `9`-tight frame `exfalGRepaired`, `exfalSumRepaired` has frame bounds
`(87604, 180032)` in `EuclideanSpace ℂ (Fin 2)`. -/
theorem hasBounds_exfal_sum_repaired :
    FiniteFrame.HasBounds ℂ 87604 180032 exfalSumRepaired := by
  have hrt16 : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hrt9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hrt144 : Real.sqrt (16 * 9) = 12 := by
    rw [show (16 * 9 : ℝ) = 12 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hcond : 2 * Real.sqrt 16 * ((100 : ℝ) * Real.sqrt 9) < 4 + 10000 * 9 := by
    rw [hrt16, hrt9]
    norm_num
  have hraw := sum_smul_two_exfal_apply hasBounds_exfalF isTight_exfalGRepaired.hasBounds hcond
  have hlo : 4 + 10000 * (9 : ℝ) - 2 * 100 * Real.sqrt (16 * 9) = 87604 := by
    rw [hrt144]; norm_num
  have hhi : 2 * (16 + 10000 * (9 : ℝ)) = 180032 := by norm_num
  rwa [hlo, hhi, ← exfalSumRepaired_def] at hraw

/-- The frame width of `exfalSumRepaired` with bounds `(87604, 180032)` equals `92428 / 267636`.
-/
theorem frameWidth_exfal_sum_repaired :
    InnerProductSpace.frameWidth 87604 180032 = 92428 / 267636 := by
  rw [InnerProductSpace.frameWidth_def]
  norm_num

/-- Strict frame width improvement `frameWidth 87604 180032 < frameWidth 4 16` (`< 3 / 5`). -/
theorem frameWidth_exfal_sum_repaired_lt :
    InnerProductSpace.frameWidth 87604 180032 < InnerProductSpace.frameWidth 4 16 ∧
      (92428 / 267636 : ℝ) < 3 / 5 := by
  rw [frameWidth_exfal_sum_repaired, frameWidth_exfalF]
  constructor <;> norm_num

/-- Exponential rate improvement `(92428 / 267636) ^ k < (3 / 5) ^ k` for all `k ≥ 1`. -/
theorem pow_frameWidth_exfal_sum_repaired_lt {k : ℕ} (hk : 1 ≤ k) :
    (92428 / 267636 : ℝ) ^ k < (3 / 5 : ℝ) ^ k :=
  pow_lt_pow_of_nonneg_of_lt (by norm_num) (by norm_num) hk

/-- Frame Algorithm error bound and convergence for `exfalSumRepaired`. -/
theorem frameAlg_exfal_sum_repaired (φ : EuclideanSpace ℂ (Fin 2)) :
    (∀ k : ℕ,
      ‖φ - InnerProductSpace.frameAlgIter
        (FiniteFrame.frameOp ℂ exfalSumRepaired) 87604 180032 φ k‖ ≤
        (92428 / 267636 : ℝ) ^ k * ‖φ‖) ∧
    Filter.Tendsto
      (InnerProductSpace.frameAlgIter (FiniteFrame.frameOp ℂ exfalSumRepaired) 87604 180032 φ)
      Filter.atTop (nhds φ) := by
  simpa only [frameWidth_exfal_sum_repaired] using
    finiteFrame_alg_pair hasBounds_exfal_sum_repaired φ

end Exfal

/-! ### Example `\label{dualexaalgo}` (`EuclideanSpace ℂ (Fin 3)`) -/

section Dualexaalgo

/-- Five-element frame `ℱ` in `EuclideanSpace ℂ (Fin 3)`. -/
def dualexF : Fin 5 → EuclideanSpace ℂ (Fin 3)
  | 0 => WithLp.toLp 2 ![((1 / Real.sqrt 3 : ℝ) : ℂ), 0, 0]
  | 1 => WithLp.toLp 2 ![0, ((1 / Real.sqrt 3 : ℝ) : ℂ), 0]
  | 2 => WithLp.toLp 2 ![0, 0, ((1 / Real.sqrt 3 : ℝ) : ℂ)]
  | 3 => WithLp.toLp 2 ![((Real.sqrt 2 : ℝ) : ℂ), 0, 0]
  | 4 => WithLp.toLp 2 ![0, 0, ((Real.sqrt 2 : ℝ) : ℂ)]

@[simp, grind =]
theorem dualexF_zero : dualexF 0 = WithLp.toLp 2 ![((1 / Real.sqrt 3 : ℝ) : ℂ), 0, 0] := by rfl
@[simp, grind =]
theorem dualexF_one : dualexF 1 = WithLp.toLp 2 ![0, ((1 / Real.sqrt 3 : ℝ) : ℂ), 0] := by rfl
@[simp, grind =]
theorem dualexF_two : dualexF 2 = WithLp.toLp 2 ![0, 0, ((1 / Real.sqrt 3 : ℝ) : ℂ)] := by rfl
@[simp, grind =]
theorem dualexF_three : dualexF 3 = WithLp.toLp 2 ![((Real.sqrt 2 : ℝ) : ℂ), 0, 0] := by rfl
@[simp, grind =]
theorem dualexF_four : dualexF 4 = WithLp.toLp 2 ![0, 0, ((Real.sqrt 2 : ℝ) : ℂ)] := by rfl

/-- Dual frame `𝒢` of `dualexF` in `EuclideanSpace ℂ (Fin 3)`. -/
def dualexG : Fin 5 → EuclideanSpace ℂ (Fin 3)
  | 0 => WithLp.toLp 2 ![((Real.sqrt 3 / 2 : ℝ) : ℂ), 0, 0]
  | 1 => WithLp.toLp 2 ![0, ((Real.sqrt 3 : ℝ) : ℂ), 0]
  | 2 => WithLp.toLp 2 ![0, 0, ((Real.sqrt 3 / 2 : ℝ) : ℂ)]
  | 3 => WithLp.toLp 2 ![((1 / (2 * Real.sqrt 2) : ℝ) : ℂ), 0, 0]
  | 4 => WithLp.toLp 2 ![0, 0, ((1 / (2 * Real.sqrt 2) : ℝ) : ℂ)]

@[simp, grind =]
theorem dualexG_zero :
    dualexG 0 = WithLp.toLp 2 ![((Real.sqrt 3 / 2 : ℝ) : ℂ), 0, 0] := by rfl
@[simp, grind =]
theorem dualexG_one : dualexG 1 = WithLp.toLp 2 ![0, ((Real.sqrt 3 : ℝ) : ℂ), 0] := by rfl
@[simp, grind =]
theorem dualexG_two :
    dualexG 2 = WithLp.toLp 2 ![0, 0, ((Real.sqrt 3 / 2 : ℝ) : ℂ)] := by rfl
@[simp, grind =]
theorem dualexG_three :
    dualexG 3 = WithLp.toLp 2 ![((1 / (2 * Real.sqrt 2) : ℝ) : ℂ), 0, 0] := by rfl
@[simp, grind =]
theorem dualexG_four :
    dualexG 4 = WithLp.toLp 2 ![0, 0, ((1 / (2 * Real.sqrt 2) : ℝ) : ℂ)] := by rfl

/-- Sum `ℱ + 𝒢` of `dualexF` and its dual frame `dualexG`. -/
def dualexSum (i : Fin 5) : EuclideanSpace ℂ (Fin 3) :=
  dualexF i + dualexG i

/-- Definitional equation for `WeylHeisenberg.dualexSum`. -/
theorem dualexSum_def : dualexSum = fun i ↦ dualexF i + dualexG i := by rfl

@[simp, grind =]
theorem dualexSum_apply (i : Fin 5) : dualexSum i = dualexF i + dualexG i := by rfl

/-- `dualexF` has frame bounds `(1 / 3, 7 / 3)` in `EuclideanSpace ℂ (Fin 3)`. -/
theorem hasBounds_dualexF : FiniteFrame.HasBounds ℂ (1 / 3) (7 / 3) dualexF := by
  rw [FiniteFrame.hasBounds_iff]
  refine ⟨by norm_num, by norm_num, fun x ↦ ?_⟩
  rw [Fin.sum_univ_five, dualexF_zero, dualexF_one, dualexF_two, dualexF_three, dualexF_four,
    inner_toLp3_zero, inner_toLp3_one, inner_toLp3_two, inner_toLp3_zero, inner_toLp3_two,
    norm_ofReal_mul_sq, norm_ofReal_mul_sq, norm_ofReal_mul_sq, norm_ofReal_mul_sq,
    norm_ofReal_mul_sq, norm_sq_finThree_complex]
  have hs3 : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [hs3, hs2]
  constructor <;> nlinarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖, sq_nonneg ‖x 2‖]

/-- `dualexG` has frame bounds `(7 / 8, 3)` in `EuclideanSpace ℂ (Fin 3)`. -/
theorem hasBounds_dualexG : FiniteFrame.HasBounds ℂ (7 / 8) 3 dualexG := by
  rw [FiniteFrame.hasBounds_iff]
  refine ⟨by norm_num, by norm_num, fun x ↦ ?_⟩
  rw [Fin.sum_univ_five, dualexG_zero, dualexG_one, dualexG_two, dualexG_three, dualexG_four,
    inner_toLp3_zero, inner_toLp3_one, inner_toLp3_two, inner_toLp3_zero, inner_toLp3_two,
    norm_ofReal_mul_sq, norm_ofReal_mul_sq, norm_ofReal_mul_sq, norm_ofReal_mul_sq,
    norm_ofReal_mul_sq, norm_sq_finThree_complex]
  have hs32 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs22 : (1 / (2 * Real.sqrt 2)) ^ 2 = 1 / 8 := by
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [hs32, hs3, hs22]
  constructor <;> nlinarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖, sq_nonneg ‖x 2‖]

/-- `(dualexF, dualexG)` forms a dual frame pair in `EuclideanSpace ℂ (Fin 3)`. -/
theorem isDualFrame_dualexF_dualexG : IsDualFrame ℂ dualexF dualexG := by
  refine isDualFrame_of_hasBounds_and_hasSum_or
    (FiniteFrame.hasBounds_iff_isHilbertFrame.mp hasBounds_dualexF)
    (FiniteFrame.hasBounds_iff_isHilbertFrame.mp hasBounds_dualexG) (Or.inl fun x ↦ ?_)
  have hsum : ∑ i : Fin 5, ⟪dualexF i, x⟫_ℂ • dualexG i = x := by
    rw [Fin.sum_univ_five, dualexF_zero, dualexF_one, dualexF_two, dualexF_three, dualexF_four,
      inner_toLp3_zero, inner_toLp3_one, inner_toLp3_two, inner_toLp3_zero, inner_toLp3_two]
    have h3 : Real.sqrt 3 ≠ 0 := by positivity
    have h2 : Real.sqrt 2 ≠ 0 := by positivity
    ext j
    fin_cases j <;>
      · simp only [dualexG_zero, dualexG_one, dualexG_two, dualexG_three, dualexG_four,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        push_cast
        field_simp [h3, h2]
        ring
  simpa only [hsum] using
    hasSum_fintype (fun i : Fin 5 ↦ ⟪dualexF i, x⟫_ℂ • dualexG i)

/-- The sum `dualexSum` of `dualexF` and its dual frame `dualexG` has frame bounds
`(77 / 24, 22 / 3)` in `EuclideanSpace ℂ (Fin 3)`. -/
theorem hasBounds_dualex_sum : FiniteFrame.HasBounds ℂ (77 / 24) (22 / 3) dualexSum := by
  have hsum := isHilbertFrame_add_of_isDualFrame
    (FiniteFrame.hasBounds_iff_isHilbertFrame.mp hasBounds_dualexF)
    (FiniteFrame.hasBounds_iff_isHilbertFrame.mp hasBounds_dualexG)
    isDualFrame_dualexF_dualexG
  have hlo : (1 / 3 : ℝ) + 7 / 8 + 2 = 77 / 24 := by norm_num
  have hhi : (7 / 3 : ℝ) + 3 + 2 = 22 / 3 := by norm_num
  rw [hlo, hhi, ← dualexSum_def] at hsum
  exact FiniteFrame.hasBounds_iff_isHilbertFrame.mpr hsum

/-- Frame width of `dualexF` equals `3 / 4`. -/
theorem frameWidth_dualexF : InnerProductSpace.frameWidth (1 / 3) (7 / 3) = 3 / 4 := by
  rw [InnerProductSpace.frameWidth_def]
  norm_num

/-- Frame width of `dualexG` equals `17 / 31`. -/
theorem frameWidth_dualexG : InnerProductSpace.frameWidth (7 / 8) 3 = 17 / 31 := by
  rw [InnerProductSpace.frameWidth_def]
  norm_num

/-- Frame width of `dualexSum` equals `9 / 23`. -/
theorem frameWidth_dualex_sum : InnerProductSpace.frameWidth (77 / 24) (22 / 3) = 9 / 23 := by
  rw [InnerProductSpace.frameWidth_def]
  norm_num

/-- Frame width comparison `frameWidth (dualexSum) < frameWidth (dualexG) < frameWidth (dualexF)`
(`9 / 23 < 17 / 31 < 3 / 4`). -/
theorem frameWidth_dualex_sum_lt :
    (9 / 23 : ℝ) < 17 / 31 ∧ (17 / 31 : ℝ) < 3 / 4 ∧
      InnerProductSpace.frameWidth (77 / 24) (22 / 3) < InnerProductSpace.frameWidth (7 / 8) 3 ∧
      InnerProductSpace.frameWidth (7 / 8) 3 < InnerProductSpace.frameWidth (1 / 3) (7 / 3) := by
  rw [frameWidth_dualex_sum, frameWidth_dualexG, frameWidth_dualexF]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Exponential rate improvement `(9 / 23) ^ k < (17 / 31) ^ k < (3 / 4) ^ k` for all `k ≥ 1`. -/
theorem pow_frameWidth_dualex_sum_lt {k : ℕ} (hk : 1 ≤ k) :
    (9 / 23 : ℝ) ^ k < (17 / 31 : ℝ) ^ k ∧ (17 / 31 : ℝ) ^ k < (3 / 4 : ℝ) ^ k :=
  ⟨pow_lt_pow_of_nonneg_of_lt (by norm_num) (by norm_num) hk,
    pow_lt_pow_of_nonneg_of_lt (by norm_num) (by norm_num) hk⟩

/-- Frame Algorithm error bound and convergence for `dualexSum`. -/
theorem frameAlg_dualex_sum (φ : EuclideanSpace ℂ (Fin 3)) :
    (∀ k : ℕ,
      ‖φ - InnerProductSpace.frameAlgIter
        (FiniteFrame.frameOp ℂ dualexSum) (77 / 24) (22 / 3) φ k‖ ≤
        (9 / 23 : ℝ) ^ k * ‖φ‖) ∧
    Filter.Tendsto
      (InnerProductSpace.frameAlgIter (FiniteFrame.frameOp ℂ dualexSum) (77 / 24) (22 / 3) φ)
      Filter.atTop (nhds φ) := by
  simpa only [frameWidth_dualex_sum] using finiteFrame_alg_pair hasBounds_dualex_sum φ

end Dualexaalgo

/-! ### Example `\label{operexaalgo}` (`EuclideanSpace ℂ (Fin 2)`) -/

section Operexaalgo

/-- First three-vector frame `operexF = exfalF = {(√6, √6), (0, 2), (2, 0)}` on
`EuclideanSpace ℂ (Fin 2)`. -/
def operexF : Fin 3 → EuclideanSpace ℂ (Fin 2) := exfalF

/-- Definitional equation for `WeylHeisenberg.operexF`. -/
theorem operexF_def : operexF = exfalF := by rfl

@[simp, grind =]
theorem operexF_apply (i : Fin 3) : operexF i = exfalF i := by rfl

/-- Second frame `𝒢 = {(2, 0), (0, √2), (0, √2)}` in `EuclideanSpace ℂ (Fin 2)`. -/
def operexG : Fin 3 → EuclideanSpace ℂ (Fin 2)
  | 0 => WithLp.toLp 2 ![2, 0]
  | 1 => WithLp.toLp 2 ![0, ((Real.sqrt 2 : ℝ) : ℂ)]
  | 2 => WithLp.toLp 2 ![0, ((Real.sqrt 2 : ℝ) : ℂ)]

@[simp, grind =]
theorem operexG_zero : operexG 0 = WithLp.toLp 2 ![2, 0] := by rfl

@[simp, grind =]
theorem operexG_one : operexG 1 = WithLp.toLp 2 ![0, ((Real.sqrt 2 : ℝ) : ℂ)] := by rfl

@[simp, grind =]
theorem operexG_two : operexG 2 = WithLp.toLp 2 ![0, ((Real.sqrt 2 : ℝ) : ℂ)] := by rfl

/-- Bounded linear operator `Θ₁ = (1 / 160) • 1` on `EuclideanSpace ℂ (Fin 2)`. -/
def operexTheta1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (1 / 160 : ℂ) • 1

/-- Definitional equation for `WeylHeisenberg.operexTheta1`. -/
theorem operexTheta1_def :
    operexTheta1 = ((1 / 160 : ℂ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] _)) := by rfl

@[simp, grind =]
theorem operexTheta1_apply (x : EuclideanSpace ℂ (Fin 2)) :
    operexTheta1 x = (1 / 160 : ℂ) • x := by rfl

/-- Bounded linear operator `Θ₂ = 1` on `EuclideanSpace ℂ (Fin 2)`. -/
def operexTheta2 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := 1

/-- Definitional equation for `WeylHeisenberg.operexTheta2`. -/
theorem operexTheta2_def :
    operexTheta2 = (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by rfl

@[simp, grind =]
theorem operexTheta2_apply (x : EuclideanSpace ℂ (Fin 2)) : operexTheta2 x = x := by rfl

/-- Operator-weighted sum `Θ₁(operexF) + Θ₂(operexG)` in `EuclideanSpace ℂ (Fin 2)`. -/
def operexSum (i : Fin 3) : EuclideanSpace ℂ (Fin 2) :=
  operexTheta1 (operexF i) + operexTheta2 (operexG i)

/-- Definitional equation for `WeylHeisenberg.operexSum`. -/
theorem operexSum_def :
    operexSum = fun i ↦ operexTheta1 (operexF i) + operexTheta2 (operexG i) := by rfl

@[simp, grind =]
theorem operexSum_apply (i : Fin 3) :
    operexSum i = operexTheta1 (operexF i) + operexTheta2 (operexG i) := by rfl

/-- `operexG` is a `4`-tight frame in `EuclideanSpace ℂ (Fin 2)`. -/
theorem isTight_operexG : FiniteFrame.IsTight ℂ 4 operexG := by
  rw [FiniteFrame.isTight_iff]
  refine ⟨by norm_num, fun x ↦ ?_⟩
  rw [Fin.sum_univ_three, operexG_zero, operexG_one, operexG_two, norm_sq_finTwo_complex]
  have h0 := norm_inner_toLp2_fst_sq 2 x
  have h1 := norm_inner_toLp2_snd_sq (Real.sqrt 2) x
  rw [Real.sq_sqrt (by norm_num)] at h1
  simp only [Complex.ofReal_ofNat] at h0
  rw [h0, h1]
  ring

/-- Operator norm `‖operexTheta1‖ = 1 / 160`. -/
theorem norm_operexTheta1 : ‖operexTheta1‖ = 1 / 160 := by
  have hone : ‖(1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖ = 1 :=
    ContinuousLinearMap.norm_id
  rw [operexTheta1_def, norm_smul, hone, mul_one]
  norm_num

/-- Operator norm `‖operexTheta2‖ = 1`. -/
theorem norm_operexTheta2 : ‖operexTheta2‖ = 1 := by
  rw [operexTheta2_def]
  exact ContinuousLinearMap.norm_id

/-- Lower bound `‖operexTheta1.adjoint x‖ ≥ (1 / 160) * ‖x‖` for every `x`. -/
theorem adjoint_operexTheta1_lower (x : EuclideanSpace ℂ (Fin 2)) :
    (1 / 160 : ℝ) * ‖x‖ ≤ ‖operexTheta1.adjoint x‖ := by
  rw [operexTheta1_def, map_smulₛₗ, ContinuousLinearMap.adjoint_one, smul_apply,
    one_apply_eq_self, norm_smul]
  have hnorm : ‖starRingEnd ℂ (1 / 160 : ℂ)‖ = (1 / 160 : ℝ) := by norm_num
  rw [hnorm]

/-- Lower bound `‖operexTheta2.adjoint x‖ ≥ 1 * ‖x‖` for every `x`. -/
theorem adjoint_operexTheta2_lower (x : EuclideanSpace ℂ (Fin 2)) :
    (1 : ℝ) * ‖x‖ ≤ ‖operexTheta2.adjoint x‖ := by
  rw [operexTheta2_def, ContinuousLinearMap.adjoint_one, one_apply_eq_self, one_mul]

/-- The operator-weighted sum `operexSum` has frame bounds `(24961 / 6400, 6561 / 1600)` in
`EuclideanSpace ℂ (Fin 2)`. -/
theorem hasBounds_operex_sum :
    FiniteFrame.HasBounds ℂ (24961 / 6400) (6561 / 1600) operexSum := by
  have hrt16 : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hrt64 : Real.sqrt (16 * 4) = 8 := by
    rw [show (16 * 4 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hcond : 2 * Real.sqrt (16 * 4) * ‖operexTheta1‖ * ‖operexTheta2‖ <
      4 * (1 / 160 : ℝ) ^ 2 + 4 * 1 ^ 2 := by
    rw [hrt64, norm_operexTheta1, norm_operexTheta2]
    norm_num
  have hraw := isHilbertFrame_map_add_map
    (FiniteFrame.hasBounds_iff_isHilbertFrame.mp (operexF_def ▸ hasBounds_exfalF))
    (FiniteFrame.hasBounds_iff_isHilbertFrame.mp isTight_operexG.hasBounds)
    operexTheta1 operexTheta2 (by norm_num) (by norm_num)
    adjoint_operexTheta1_lower adjoint_operexTheta2_lower hcond
  have hlo : 4 * (1 / 160 : ℝ) ^ 2 + 4 * 1 ^ 2 -
      2 * Real.sqrt (16 * 4) * ‖operexTheta1‖ * ‖operexTheta2‖ = 24961 / 6400 := by
    rw [hrt64, norm_operexTheta1, norm_operexTheta2]; norm_num
  have hhi : (Real.sqrt 16 * ‖operexTheta1‖ + Real.sqrt 4 * ‖operexTheta2‖) ^ 2 =
      6561 / 1600 := by
    rw [hrt16, hrt4, norm_operexTheta1, norm_operexTheta2]; norm_num
  rw [hlo, hhi, ← operexSum_def] at hraw
  exact FiniteFrame.hasBounds_iff_isHilbertFrame.mpr hraw

/-- Frame width of `operexSum` with bounds `(24961 / 6400, 6561 / 1600)` equals `1283 / 51205`.
-/
theorem frameWidth_operex_sum :
    InnerProductSpace.frameWidth (24961 / 6400) (6561 / 1600) = 1283 / 51205 := by
  rw [InnerProductSpace.frameWidth_def]
  norm_num

/-- Strict frame width improvement `frameWidth (24961 / 6400) (6561 / 1600) < frameWidth 4 16`
(`1283 / 51205 < 3 / 5`). -/
theorem frameWidth_operex_sum_lt :
    InnerProductSpace.frameWidth (24961 / 6400) (6561 / 1600) <
        InnerProductSpace.frameWidth 4 16 ∧
      (1283 / 51205 : ℝ) < 3 / 5 := by
  rw [frameWidth_operex_sum, frameWidth_exfalF]
  constructor <;> norm_num

/-- Exponential rate improvement `(1283 / 51205) ^ k < (3 / 5) ^ k` for all `k ≥ 1`. -/
theorem pow_frameWidth_operex_sum_lt {k : ℕ} (hk : 1 ≤ k) :
    (1283 / 51205 : ℝ) ^ k < (3 / 5 : ℝ) ^ k :=
  pow_lt_pow_of_nonneg_of_lt (by norm_num) (by norm_num) hk

/-- Frame Algorithm error bound and convergence for `operexSum`. -/
theorem frameAlg_operex_sum (φ : EuclideanSpace ℂ (Fin 2)) :
    (∀ k : ℕ,
      ‖φ - InnerProductSpace.frameAlgIter
        (FiniteFrame.frameOp ℂ operexSum) (24961 / 6400) (6561 / 1600) φ k‖ ≤
        (1283 / 51205 : ℝ) ^ k * ‖φ‖) ∧
    Filter.Tendsto
      (InnerProductSpace.frameAlgIter
        (FiniteFrame.frameOp ℂ operexSum) (24961 / 6400) (6561 / 1600) φ)
      Filter.atTop (nhds φ) := by
  simpa only [frameWidth_operex_sum] using finiteFrame_alg_pair hasBounds_operex_sum φ

end Operexaalgo

/-! ### Example `\label{bddexaalgo}` (`EuclideanSpace ℂ (Fin 2)`) -/

section Bddexaalgo

/-- Alternating scalar weight sequence `α_i = (-1)^(i+1) / 4` (`i : Fin 3`). -/
def bddexAlpha (i : Fin 3) : ℂ :=
  ((-1 : ℂ) ^ ((i : ℕ) + 1)) / 4

/-- Definitional equation for `WeylHeisenberg.bddexAlpha`. -/
theorem bddexAlpha_def : bddexAlpha = fun i : Fin 3 ↦ ((-1 : ℂ) ^ ((i : ℕ) + 1)) / 4 := by rfl

@[simp, grind =]
theorem bddexAlpha_apply (i : Fin 3) :
    bddexAlpha i = ((-1 : ℂ) ^ ((i : ℕ) + 1)) / 4 := by rfl

/-- Alternating scalar weight sequence `β_i = (-1)^(i+1) * 4` (`i : Fin 3`). -/
def bddexBeta (i : Fin 3) : ℂ :=
  ((-1 : ℂ) ^ ((i : ℕ) + 1)) * 4

/-- Definitional equation for `WeylHeisenberg.bddexBeta`. -/
theorem bddexBeta_def : bddexBeta = fun i : Fin 3 ↦ ((-1 : ℂ) ^ ((i : ℕ) + 1)) * 4 := by rfl

@[simp, grind =]
theorem bddexBeta_apply (i : Fin 3) :
    bddexBeta i = ((-1 : ℂ) ^ ((i : ℕ) + 1)) * 4 := by rfl

/-- Scalar-perturbed sum `{α_i • exfalF i + β_i • operexG i}` in `EuclideanSpace ℂ (Fin 2)`. -/
def bddexSum (i : Fin 3) : EuclideanSpace ℂ (Fin 2) :=
  bddexAlpha i • exfalF i + bddexBeta i • operexG i

/-- Definitional equation for `WeylHeisenberg.bddexSum`. -/
theorem bddexSum_def :
    bddexSum = fun i ↦ bddexAlpha i • exfalF i + bddexBeta i • operexG i := by rfl

@[simp, grind =]
theorem bddexSum_apply (i : Fin 3) :
    bddexSum i = bddexAlpha i • exfalF i + bddexBeta i • operexG i := by rfl

private lemma norm_bddexAlpha (i : Fin 3) : ‖bddexAlpha i‖ = 1 / 4 := by
  rw [bddexAlpha_apply, norm_div, norm_pow, norm_neg, norm_one, one_pow]
  norm_num

private lemma norm_bddexBeta (i : Fin 3) : ‖bddexBeta i‖ = 4 := by
  rw [bddexBeta_apply, norm_mul, norm_pow, norm_neg, norm_one, one_pow]
  norm_num

private lemma range_const_extrema {ι : Type*} [Nonempty ι] {f : ι → ℝ} {c : ℝ}
    (hf : ∀ i, f i = c) :
    BddAbove (Set.range f) ∧ sInf (Set.range f) = c ∧ sSup (Set.range f) = c := by
  have hrg : Set.range f = {c} := by
    ext r
    simp only [Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩; exact hf i
    · rintro rfl; exact ⟨Classical.arbitrary ι, hf _⟩
  rw [hrg]
  exact ⟨bddAbove_singleton, csInf_singleton c, csSup_singleton c⟩

/-- `BddAbove` for the range of norms of `bddexAlpha`. -/
theorem bddAbove_norm_bddexAlpha : BddAbove (Set.range fun i ↦ ‖bddexAlpha i‖) :=
  (range_const_extrema norm_bddexAlpha).1

/-- Infimum of `‖bddexAlpha i‖` equals `1 / 4`. -/
theorem sInf_norm_bddexAlpha : sInf (Set.range fun i ↦ ‖bddexAlpha i‖) = 1 / 4 :=
  (range_const_extrema norm_bddexAlpha).2.1

/-- Supremum of `‖bddexAlpha i‖` equals `1 / 4`. -/
theorem sSup_norm_bddexAlpha : sSup (Set.range fun i ↦ ‖bddexAlpha i‖) = 1 / 4 :=
  (range_const_extrema norm_bddexAlpha).2.2

/-- `BddAbove` for the range of norms of `bddexBeta`. -/
theorem bddAbove_norm_bddexBeta : BddAbove (Set.range fun i ↦ ‖bddexBeta i‖) :=
  (range_const_extrema norm_bddexBeta).1

/-- Infimum of `‖bddexBeta i‖` equals `4`. -/
theorem sInf_norm_bddexBeta : sInf (Set.range fun i ↦ ‖bddexBeta i‖) = 4 :=
  (range_const_extrema norm_bddexBeta).2.1

/-- Supremum of `‖bddexBeta i‖` equals `4`. -/
theorem sSup_norm_bddexBeta : sSup (Set.range fun i ↦ ‖bddexBeta i‖) = 4 :=
  (range_const_extrema norm_bddexBeta).2.2

/-- The scalar-perturbed sum `bddexSum` has frame bounds `(193 / 4, 81)` in
`EuclideanSpace ℂ (Fin 2)`. -/
theorem hasBounds_bddex_sum : FiniteFrame.HasBounds ℂ (193 / 4) 81 bddexSum := by
  have hrt16 : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hrt64 : Real.sqrt (16 * 4) = 8 := by
    rw [show (16 * 4 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hcond : 2 * sSup (Set.range fun i ↦ ‖bddexAlpha i‖) *
        sSup (Set.range fun i ↦ ‖bddexBeta i‖) * Real.sqrt (16 * 4) <
      sInf (Set.range fun i ↦ ‖bddexAlpha i‖) ^ 2 * 4 +
        sInf (Set.range fun i ↦ ‖bddexBeta i‖) ^ 2 * 4 := by
    rw [sInf_norm_bddexAlpha, sSup_norm_bddexAlpha, sInf_norm_bddexBeta, sSup_norm_bddexBeta, hrt64]
    norm_num
  have hraw := isHilbertFrame_smul_add_smul
    (FiniteFrame.hasBounds_iff_isHilbertFrame.mp hasBounds_exfalF)
    (FiniteFrame.hasBounds_iff_isHilbertFrame.mp isTight_operexG.hasBounds)
    bddexAlpha bddexBeta bddAbove_norm_bddexAlpha bddAbove_norm_bddexBeta hcond
  have hlo : sInf (Set.range fun i ↦ ‖bddexAlpha i‖) ^ 2 * 4 +
      sInf (Set.range fun i ↦ ‖bddexBeta i‖) ^ 2 * 4 -
      2 * sSup (Set.range fun i ↦ ‖bddexAlpha i‖) *
        sSup (Set.range fun i ↦ ‖bddexBeta i‖) * Real.sqrt (16 * 4) = 193 / 4 := by
    rw [sInf_norm_bddexAlpha, sSup_norm_bddexAlpha, sInf_norm_bddexBeta, sSup_norm_bddexBeta,
      hrt64]
    norm_num
  have hhi : (sSup (Set.range fun i ↦ ‖bddexAlpha i‖) * Real.sqrt 16 +
      sSup (Set.range fun i ↦ ‖bddexBeta i‖) * Real.sqrt 4) ^ 2 = 81 := by
    rw [sSup_norm_bddexAlpha, sSup_norm_bddexBeta, hrt16, hrt4]
    norm_num
  rw [hlo, hhi, ← bddexSum_def] at hraw
  exact FiniteFrame.hasBounds_iff_isHilbertFrame.mpr hraw

/-- Frame width of `bddexSum` with bounds `(193 / 4, 81)` equals `131 / 517`. -/
theorem frameWidth_bddex_sum : InnerProductSpace.frameWidth (193 / 4) 81 = 131 / 517 := by
  rw [InnerProductSpace.frameWidth_def]
  norm_num

/-- Strict frame width improvement `frameWidth (193 / 4) 81 < frameWidth 4 16`
(`131 / 517 < 3 / 5`). -/
theorem frameWidth_bddex_sum_lt :
    InnerProductSpace.frameWidth (193 / 4) 81 < InnerProductSpace.frameWidth 4 16 ∧
      (131 / 517 : ℝ) < 3 / 5 := by
  rw [frameWidth_bddex_sum, frameWidth_exfalF]
  constructor <;> norm_num

/-- Exponential rate improvement `(131 / 517) ^ k < (3 / 5) ^ k` for all `k ≥ 1`. -/
theorem pow_frameWidth_bddex_sum_lt {k : ℕ} (hk : 1 ≤ k) :
    (131 / 517 : ℝ) ^ k < (3 / 5 : ℝ) ^ k :=
  pow_lt_pow_of_nonneg_of_lt (by norm_num) (by norm_num) hk

/-- Frame Algorithm error bound and convergence for `bddexSum`. -/
theorem frameAlg_bddex_sum (φ : EuclideanSpace ℂ (Fin 2)) :
    (∀ k : ℕ,
      ‖φ - InnerProductSpace.frameAlgIter
        (FiniteFrame.frameOp ℂ bddexSum) (193 / 4) 81 φ k‖ ≤
        (131 / 517 : ℝ) ^ k * ‖φ‖) ∧
    Filter.Tendsto
      (InnerProductSpace.frameAlgIter (FiniteFrame.frameOp ℂ bddexSum) (193 / 4) 81 φ)
      Filter.atTop (nhds φ) := by
  simpa only [frameWidth_bddex_sum] using finiteFrame_alg_pair hasBounds_bddex_sum φ

end Bddexaalgo

end WeylHeisenberg

end Papers.arxiv_2306_09493
