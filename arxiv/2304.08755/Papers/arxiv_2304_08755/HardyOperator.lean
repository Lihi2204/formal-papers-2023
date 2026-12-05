module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Li, Zhanpeng Gu, Dunyan Yan, Zhongci
   Hang, "Sharp bounds for a class of integral operators in weighted-type spaces on Heisenberg
   group", arXiv:2304.08755, https://arxiv.org/abs/2304.08755. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08755.MultilinearKernel

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Sharp Weighted Bounds for the $m$-Linear Hardy Operator on $\mathbb{H}^n$

Formalization of Section 3 Definition 3 and Theorem 3 of
`main.tex` (lines 228–301), proved completely under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Product Korányi norm, Hardy operator, and kernel** (Definition 3): `prodKoranyiNorm`,
   `heisenbergMultilinearHardyOp`, `hardyKernel`,
   `hardyKernel_isHomogeneousSphericalKernel`, `hardySharpConst`, and
   `multilinearSharpConst_hardyKernel_eq`.
2. **Sharp $H^\infty_{\alpha_1}(\mathbb{H}^n) \times \cdots \times
   H^\infty_{\alpha_m}(\mathbb{H}^n) \to H^\infty_\alpha(\mathbb{H}^n)$ operator norm**
   (Theorem 3): `heisenbergMultilinearHardyOp_norm_le`,
   `heisenbergMultilinearHardyOp_extremal_norm`, and `heisenbergMultilinearHardyOp_sharp_bound`.

The radial ball integral evaluation (`Cases 1–3`, `\label{case1}`–`\label{case3}`) and boundedness
characterization (`Corollary 1`) continue in
`Papers/arxiv_2304_08755/RadialBallIntegral.lean` and
`Papers/arxiv_2304_08755/HardyBoundedness.lean`.
-/

namespace Papers.arxiv_2304_08755

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

public section

/-! ### 1. Product Korányi Norm, Hardy Operator, and Kernel (Definition 3) -/

/-- The product Korányi norm `|(y_1, ..., y_m)|_h = (∑_{i=1}^m |y_i|_h^2)^{1/2}`
on `(HeisenbergGroupN n)^m` (`arXiv:2304.08755v1`, Section 3 Definition 3, line 252). -/
@[expose] noncomputable def prodKoranyiNorm {n m : ℕ}
    (y : Fin m → HeisenbergGroupN n) : ℝ :=
  Real.sqrt (∑ i : Fin m, HeisenbergGroupN.koranyiNorm (y i) ^ 2)

/-- Definitional unfolding of `prodKoranyiNorm`. -/
theorem prodKoranyiNorm_def {n m : ℕ} (y : Fin m → HeisenbergGroupN n) :
    prodKoranyiNorm y =
      Real.sqrt (∑ i : Fin m, HeisenbergGroupN.koranyiNorm (y i) ^ 2) :=
  rfl

/-- Nonnegativity of `prodKoranyiNorm`. -/
theorem prodKoranyiNorm_nonneg {n m : ℕ} (y : Fin m → HeisenbergGroupN n) :
    0 ≤ prodKoranyiNorm y :=
  Real.sqrt_nonneg _

/-- Square identity `prodKoranyiNorm y ^ 2 = ∑ i, |y_i|_h^2`. -/
theorem prodKoranyiNorm_sq_eq {n m : ℕ} (y : Fin m → HeisenbergGroupN n) :
    prodKoranyiNorm y ^ 2 = ∑ i : Fin m, HeisenbergGroupN.koranyiNorm (y i) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Strict inequality characterization `prodKoranyiNorm y < R ↔ ∑ i, |y_i|_h^2 < R ^ 2` for
`0 ≤ R`. -/
theorem prodKoranyiNorm_lt_iff {n m : ℕ} (y : Fin m → HeisenbergGroupN n) {R : ℝ}
    (hR : 0 ≤ R) :
    prodKoranyiNorm y < R ↔ ∑ i : Fin m, HeisenbergGroupN.koranyiNorm (y i) ^ 2 < R ^ 2 := by
  rcases eq_or_lt_of_le hR with rfl | hR_pos
  · simp only [zero_pow (by decide : 2 ≠ 0), not_lt.mpr (prodKoranyiNorm_nonneg y),
      not_lt.mpr (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  · rw [prodKoranyiNorm_def, Real.sqrt_lt' hR_pos]

/-- Carnot dilation homogeneity `prodKoranyiNorm (fun i ↦ δ_r(y_i)) = |r| * prodKoranyiNorm y`. -/
theorem prodKoranyiNorm_dilation {n m : ℕ} (r : ℝ) (y : Fin m → HeisenbergGroupN n) :
    prodKoranyiNorm (fun i ↦ HeisenbergGroupN.dilation r (y i)) =
      |r| * prodKoranyiNorm y := by
  have hsum : (∑ i : Fin m, HeisenbergGroupN.koranyiNorm (HeisenbergGroupN.dilation r (y i)) ^ 2) =
      r ^ 2 * ∑ i : Fin m, HeisenbergGroupN.koranyiNorm (y i) ^ 2 := by
    simp only [HeisenbergGroupN.koranyiNorm_dilation, mul_pow, sq_abs, ← Finset.mul_sum]
  rw [prodKoranyiNorm_def, prodKoranyiNorm_def, hsum,
    Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs]

section ContinuityAndMeasure

private theorem continuous_koranyiNorm {n : ℕ} :
    Continuous (HeisenbergGroupN.koranyiNorm : HeisenbergGroupN n → ℝ) := by
  have heq : (HeisenbergGroupN.koranyiNorm : HeisenbergGroupN n → ℝ) = fun η ↦ dist η 1 := by
    ext η
    rw [HeisenbergGroupN.dist_one_right]
  rw [heq]
  exact continuous_id.dist continuous_const

/-- Continuity of `prodKoranyiNorm` on `Fin m → HeisenbergGroupN n`. -/
theorem continuous_prodKoranyiNorm {n m : ℕ} :
    Continuous (prodKoranyiNorm : (Fin m → HeisenbergGroupN n) → ℝ) := by
  have heq : (prodKoranyiNorm : (Fin m → HeisenbergGroupN n) → ℝ) =
      fun y ↦ Real.sqrt (∑ i : Fin m, HeisenbergGroupN.koranyiNorm (y i) ^ 2) :=
    funext fun y ↦ prodKoranyiNorm_def y
  rw [heq]
  refine Continuous.sqrt ?_
  classical
  induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact ((continuous_koranyiNorm.comp (continuous_apply a)).pow 2).add ih

/-- Measurability of open product Korányi balls `{y | prodKoranyiNorm y < R}`. -/
theorem measurableSet_prodKoranyiNorm_lt {n m : ℕ} (R : ℝ) :
    MeasurableSet {y : Fin m → HeisenbergGroupN n | prodKoranyiNorm y < R} :=
  (isOpen_lt continuous_prodKoranyiNorm continuous_const).measurableSet

private instance instSigmaFiniteVolumeHeisenberg (n : ℕ) :
    SigmaFinite (volume : Measure (HeisenbergGroupN n)) where
  out' := ⟨⟨fun k : ℕ ↦ Metric.closedBall (1 : HeisenbergGroupN n) (k : ℝ),
    fun _ ↦ Set.mem_univ _,
    fun k ↦ by
      rw [HeisenbergGroupN.volume_closedBall_eq (1 : HeisenbergGroupN n) (Nat.cast_nonneg k)]
      exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top
        (HeisenbergGroupN.unitKoranyiBallVol_lt_top n).ne ENNReal.ofReal_ne_top),
    Metric.iUnion_closedBall_nat (1 : HeisenbergGroupN n)⟩⟩

end ContinuityAndMeasure

/-- The $m$-linear $n$-dimensional Hardy operator on `HeisenbergGroupN n`
(`arXiv:2304.08755v1`, Section 3 Definition 3, equation `\label{main_21}`, line 251):
`𝔇_m^h(f_1, ..., f_m)(x) = (Ω_Q^m |x|_h^{mQ})^{-1} ∫_{|(y_1, ..., y_m)|_h < |x|_h} ∏_i f_i(y_i)`
for `x ≠ 1` and `0` at `x = 1`. -/
@[expose] noncomputable def heisenbergMultilinearHardyOp {n : ℕ} (m : ℕ)
    (f : Fin m → HeisenbergGroupN n → ℝ) (x : HeisenbergGroupN n) : ℝ := by
  classical
  exact if x = 1 then 0
    else (1 / (unitBallVolFormula n ^ m * HeisenbergGroupN.koranyiNorm x ^ (m * homDim n))) *
      ∫ y in {y : Fin m → HeisenbergGroupN n | prodKoranyiNorm y < HeisenbergGroupN.koranyiNorm x},
        ∏ i : Fin m, f i (y i)

/-- Definitional unfolding of `heisenbergMultilinearHardyOp`. -/
theorem heisenbergMultilinearHardyOp_def {n : ℕ} (m : ℕ)
    (f : Fin m → HeisenbergGroupN n → ℝ) :
    heisenbergMultilinearHardyOp m f =
      fun x : HeisenbergGroupN n ↦ by
        classical
        exact if x = 1 then 0
          else (1 / (unitBallVolFormula n ^ m *
            HeisenbergGroupN.koranyiNorm x ^ (m * homDim n))) *
            ∫ y in {y : Fin m → HeisenbergGroupN n |
              prodKoranyiNorm y < HeisenbergGroupN.koranyiNorm x},
              ∏ i : Fin m, f i (y i) :=
  rfl

/-- Value of `heisenbergMultilinearHardyOp` at the group identity `1`. -/
@[simp]
theorem heisenbergMultilinearHardyOp_one {n : ℕ} (m : ℕ)
    (f : Fin m → HeisenbergGroupN n → ℝ) :
    heisenbergMultilinearHardyOp m f 1 = 0 := by
  classical
  exact ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)

/-- Evaluation of `heisenbergMultilinearHardyOp` away from `1`. -/
@[simp]
theorem heisenbergMultilinearHardyOp_of_ne_one {n : ℕ} (m : ℕ)
    (f : Fin m → HeisenbergGroupN n → ℝ) {x : HeisenbergGroupN n} (hx : x ≠ 1) :
    heisenbergMultilinearHardyOp m f x =
      (1 / (unitBallVolFormula n ^ m * HeisenbergGroupN.koranyiNorm x ^ (m * homDim n))) *
        ∫ y in {y : Fin m → HeisenbergGroupN n |
          prodKoranyiNorm y < HeisenbergGroupN.koranyiNorm x},
          ∏ i : Fin m, f i (y i) := by
  classical
  exact ite_eq_right_iff.mpr (fun h ↦ absurd h hx)

/-- Integral kernel of the $m$-linear Hardy operator on `HeisenbergGroupN n`:
`K_H(x, y) = (Ω_Q^m |x|_h^{mQ})^{-1} · 1_{|(y_1, ..., y_m)|_h < |x|_h}` for `x ≠ 1` and `0` at
`x = 1`. -/
@[expose] noncomputable def hardyKernel {n : ℕ} (m : ℕ)
    (x : HeisenbergGroupN n) (y : Fin m → HeisenbergGroupN n) : ℝ := by
  classical
  exact if x = 1 then 0
    else if prodKoranyiNorm y < HeisenbergGroupN.koranyiNorm x then
      1 / (unitBallVolFormula n ^ m * HeisenbergGroupN.koranyiNorm x ^ (m * homDim n))
    else 0

/-- Definitional unfolding of `hardyKernel`. -/
theorem hardyKernel_def {n : ℕ} (m : ℕ)
    (x : HeisenbergGroupN n) (y : Fin m → HeisenbergGroupN n) :
    hardyKernel m x y = by
      classical
      exact if x = 1 then 0
        else if prodKoranyiNorm y < HeisenbergGroupN.koranyiNorm x then
          1 / (unitBallVolFormula n ^ m * HeisenbergGroupN.koranyiNorm x ^ (m * homDim n))
        else 0 :=
  rfl

/-- Value of `hardyKernel` at `x = 1`. -/
@[simp]
theorem hardyKernel_one {n : ℕ} (m : ℕ) (y : Fin m → HeisenbergGroupN n) :
    hardyKernel m 1 y = 0 := by
  classical
  exact ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)

/-- Evaluation of `hardyKernel` away from `x = 1`. -/
theorem hardyKernel_of_ne_one {n : ℕ} (m : ℕ) {x : HeisenbergGroupN n} (hx : x ≠ 1)
    (y : Fin m → HeisenbergGroupN n) :
    hardyKernel m x y = by
      classical
      exact if prodKoranyiNorm y < HeisenbergGroupN.koranyiNorm x then
        1 / (unitBallVolFormula n ^ m * HeisenbergGroupN.koranyiNorm x ^ (m * homDim n))
      else 0 := by
  classical
  exact ite_eq_right_iff.mpr (fun h ↦ absurd h hx)

/-- Away from `x = 1`, `heisenbergMultilinearHardyOp m f x` coincides with
`multilinearIntegralOp m (hardyKernel m) f x`. -/
theorem heisenbergMultilinearHardyOp_eq_multilinearIntegralOp {n : ℕ} (m : ℕ)
    (f : Fin m → HeisenbergGroupN n → ℝ) {x : HeisenbergGroupN n} (hx : x ≠ 1) :
    heisenbergMultilinearHardyOp m f x =
      multilinearIntegralOp m (hardyKernel m) f x := by
  classical
  let S : Set (Fin m → HeisenbergGroupN n) :=
    {y | prodKoranyiNorm y < HeisenbergGroupN.koranyiNorm x}
  let c : ℝ :=
    1 / (unitBallVolFormula n ^ m * HeisenbergGroupN.koranyiNorm x ^ (m * homDim n))
  have hS : MeasurableSet S := measurableSet_prodKoranyiNorm_lt _
  have hker : ∀ y : Fin m → HeisenbergGroupN n,
      hardyKernel m x y * ∏ i : Fin m, f i (y i) =
        S.indicator (fun y ↦ c * ∏ i : Fin m, f i (y i)) y := by
    intro y
    by_cases hy : y ∈ S
    · have hy' : prodKoranyiNorm y < HeisenbergGroupN.koranyiNorm x := hy
      rw [indicator_of_mem hy, hardyKernel_of_ne_one m hx,
        ite_eq_left_iff.mpr (fun h ↦ absurd hy' h)]
    · have hy' : ¬prodKoranyiNorm y < HeisenbergGroupN.koranyiNorm x := hy
      rw [indicator_of_notMem hy, hardyKernel_of_ne_one m hx,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hy'), zero_mul]
  rw [heisenbergMultilinearHardyOp_of_ne_one m f hx, multilinearIntegralOp_apply]
  simp_rw [hker]
  rw [integral_indicator hS, integral_const_mul]

/-- Global identity `heisenbergMultilinearHardyOp m f = multilinearIntegralOp m (hardyKernel m) f`
valid at every `x : HeisenbergGroupN n` (including `x = 1`). -/
theorem heisenbergMultilinearHardyOp_eq_multilinearIntegralOp_all {n : ℕ} (m : ℕ)
    (f : Fin m → HeisenbergGroupN n → ℝ) :
    heisenbergMultilinearHardyOp m f = multilinearIntegralOp m (hardyKernel m) f := by
  funext x
  by_cases hx : x = 1
  · subst hx
    simp [multilinearIntegralOp_apply]
  · exact heisenbergMultilinearHardyOp_eq_multilinearIntegralOp m f hx

/-- For `1 ≤ n` and any Korányi unit element `e₁` (`|e₁|_h = 1`), `hardyKernel m` is a
nonnegative Carnot-homogeneous spherically symmetric kernel of degree `-m * homDim n`. -/
theorem hardyKernel_isHomogeneousSphericalKernel {n : ℕ} (hn : 1 ≤ n) (m : ℕ)
    {e₁ : HeisenbergGroupN n} (he₁ : HeisenbergGroupN.koranyiNorm e₁ = 1) :
    IsHomogeneousSphericalKernel m (hardyKernel m) e₁ where
  nonneg x y := by
    classical
    dsimp only [hardyKernel]
    split_ifs
    · exact le_rfl
    · have hvol : 0 < unitBallVolFormula n := unitBallVolFormula_pos hn
      have hnorm : 0 ≤ HeisenbergGroupN.koranyiNorm x := HeisenbergGroupN.koranyiNorm_nonneg x
      positivity
    · exact le_rfl
  homog_dilation {r} hr x y := by
    classical
    have hdil_eq_one : HeisenbergGroupN.dilation r x = 1 ↔ x = 1 := by
      rw [← HeisenbergGroupN.koranyiNorm_eq_zero_iff, ← HeisenbergGroupN.koranyiNorm_eq_zero_iff,
        HeisenbergGroupN.koranyiNorm_dilation, abs_of_pos hr, mul_eq_zero]
      exact ⟨fun h ↦ h.resolve_left hr.ne', fun h ↦ Or.inr h⟩
    have hlt_iff :
        prodKoranyiNorm (fun i ↦ HeisenbergGroupN.dilation r (y i)) <
          HeisenbergGroupN.koranyiNorm (HeisenbergGroupN.dilation r x) ↔
        prodKoranyiNorm y < HeisenbergGroupN.koranyiNorm x := by
      rw [prodKoranyiNorm_dilation, HeisenbergGroupN.koranyiNorm_dilation, abs_of_pos hr,
        mul_lt_mul_iff_right₀ hr]
    by_cases hx : x = 1
    · rw [hardyKernel_def, hardyKernel_def,
        ite_eq_left_iff.mpr (fun h ↦ absurd (hdil_eq_one.mpr hx) h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hx h), mul_zero]
    · have hdil_ne : HeisenbergGroupN.dilation r x ≠ 1 := mt hdil_eq_one.mp hx
      rw [hardyKernel_of_ne_one m hdil_ne, hardyKernel_of_ne_one m hx]
      by_cases hy : prodKoranyiNorm y < HeisenbergGroupN.koranyiNorm x
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hlt_iff.mpr hy) h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hy h)]
        have hvol_ne : unitBallVolFormula n ^ m ≠ 0 :=
          pow_ne_zero m (unitBallVolFormula_pos hn).ne'
        have hx_pos : 0 < HeisenbergGroupN.koranyiNorm x :=
          lt_of_le_of_ne (HeisenbergGroupN.koranyiNorm_nonneg x)
            (Ne.symm (mt HeisenbergGroupN.koranyiNorm_eq_zero_iff.mp hx))
        have hrpow_mul :
            HeisenbergGroupN.koranyiNorm (HeisenbergGroupN.dilation r x) ^
              ((m : ℝ) * homDim n) =
              r ^ ((m : ℝ) * homDim n) *
                HeisenbergGroupN.koranyiNorm x ^ ((m : ℝ) * homDim n) := by
          rw [HeisenbergGroupN.koranyiNorm_dilation, abs_of_pos hr,
            Real.mul_rpow hr.le hx_pos.le]
        have hexp : -(m : ℝ) * homDim n = -((m : ℝ) * homDim n) := by ring
        rw [hrpow_mul, hexp, Real.rpow_neg hr.le]
        field_simp [hvol_ne, (Real.rpow_pos_of_pos hr _).ne',
          (Real.rpow_pos_of_pos hx_pos _).ne']
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hlt_iff.mp h) hy),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hy), mul_zero]
  spherical {x} hx y := by
    have hrx : 0 < HeisenbergGroupN.koranyiNorm x :=
      lt_of_le_of_ne (HeisenbergGroupN.koranyiNorm_nonneg x)
        (Ne.symm (mt HeisenbergGroupN.koranyiNorm_eq_zero_iff.mp hx))
    have hnorm_eq :
        HeisenbergGroupN.koranyiNorm
          (HeisenbergGroupN.dilation (HeisenbergGroupN.koranyiNorm x) e₁) =
        HeisenbergGroupN.koranyiNorm x := by
      rw [HeisenbergGroupN.koranyiNorm_dilation, abs_of_pos hrx, he₁, mul_one]
    have hdil_ne :
        HeisenbergGroupN.dilation (HeisenbergGroupN.koranyiNorm x) e₁ ≠ 1 := by
      intro h1
      have h0 : HeisenbergGroupN.koranyiNorm
          (HeisenbergGroupN.dilation (HeisenbergGroupN.koranyiNorm x) e₁) = 0 :=
        h1 ▸ HeisenbergGroupN.koranyiNorm_one
      rw [hnorm_eq] at h0
      exact hrx.ne' h0
    rw [hardyKernel_of_ne_one m hx, hardyKernel_of_ne_one m hdil_ne, hnorm_eq]

/-- The sharp constant `𝒜_m^h` of the $m$-linear Hardy operator on `HeisenbergGroupN n`
(`arXiv:2304.08755v1`, Section 3 Theorem 3, equation `\label{main_23}`, line 260):
`𝒜_m^h = Ω_Q^{-m} ∫_{|(y_1, ..., y_m)|_h < 1} ∏_{i=1}^m |y_i|_h^{-α_i}`. -/
@[expose] noncomputable def hardySharpConst (n m : ℕ) (α : Fin m → ℝ) : ℝ :=
  (1 / unitBallVolFormula n ^ m) *
    ∫ y in {y : Fin m → HeisenbergGroupN n | prodKoranyiNorm y < 1},
      ∏ i : Fin m, HeisenbergGroupN.koranyiNorm (y i) ^ (-α i)

/-- Definitional unfolding of `hardySharpConst`. -/
theorem hardySharpConst_def (n m : ℕ) (α : Fin m → ℝ) :
    hardySharpConst n m α =
      (1 / unitBallVolFormula n ^ m) *
        ∫ y in {y : Fin m → HeisenbergGroupN n | prodKoranyiNorm y < 1},
          ∏ i : Fin m, HeisenbergGroupN.koranyiNorm (y i) ^ (-α i) :=
  rfl

/-- Nonnegativity of `hardySharpConst n m α` when `1 ≤ n`. -/
theorem hardySharpConst_nonneg {n : ℕ} (hn : 1 ≤ n) (m : ℕ) (α : Fin m → ℝ) :
    0 ≤ hardySharpConst n m α := by
  rw [hardySharpConst_def]
  refine mul_nonneg (by have := unitBallVolFormula_pos hn; positivity) ?_
  refine setIntegral_nonneg (measurableSet_prodKoranyiNorm_lt 1) fun y _ ↦ ?_
  exact Finset.prod_nonneg fun i _ ↦
    Real.rpow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg (y i)) (-α i)

/-- Agreement between `multilinearSharpConst m (hardyKernel m) e₁ α` and `hardySharpConst n m α`
for any Korányi unit element `e₁` (`|e₁|_h = 1`). -/
theorem multilinearSharpConst_hardyKernel_eq {n m : ℕ}
    {e₁ : HeisenbergGroupN n} (he₁ : HeisenbergGroupN.koranyiNorm e₁ = 1)
    (α : Fin m → ℝ) :
    multilinearSharpConst m (hardyKernel m) e₁ α = hardySharpConst n m α := by
  classical
  have he₁_ne : e₁ ≠ 1 := by
    intro h1
    rw [h1, HeisenbergGroupN.koranyiNorm_one] at he₁
    norm_num at he₁
  let S : Set (Fin m → HeisenbergGroupN n) := {y | prodKoranyiNorm y < 1}
  have hS : MeasurableSet S := measurableSet_prodKoranyiNorm_lt 1
  have hker : ∀ y : Fin m → HeisenbergGroupN n,
      hardyKernel m e₁ y * ∏ i : Fin m, HeisenbergGroupN.koranyiNorm (y i) ^ (-α i) =
        S.indicator (fun y ↦
          (1 / unitBallVolFormula n ^ m) *
            ∏ i : Fin m, HeisenbergGroupN.koranyiNorm (y i) ^ (-α i)) y := by
    intro y
    by_cases hy : y ∈ S
    · have hy' : prodKoranyiNorm y < 1 := hy
      rw [indicator_of_mem hy, hardyKernel_of_ne_one m he₁_ne, he₁,
        ite_eq_left_iff.mpr (fun h ↦ absurd hy' h), Real.one_rpow, mul_one]
    · have hy' : ¬prodKoranyiNorm y < 1 := hy
      rw [indicator_of_notMem hy, hardyKernel_of_ne_one m he₁_ne, he₁,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hy'), zero_mul]
  rw [multilinearSharpConst_def, hardySharpConst_def]
  simp_rw [hker]
  rw [integral_indicator hS, integral_const_mul]

/-! ### 2. Sharp Weighted-Space Operator Bound (Section 3, Theorem 3) -/

section MeasurabilityAndSharpBound

private theorem integrable_hardyKernel_mul_iff {n m : ℕ} (hn : 1 ≤ n)
    {e₁ : HeisenbergGroupN n} (he₁ : HeisenbergGroupN.koranyiNorm e₁ = 1)
    (α : Fin m → ℝ) :
    Integrable (fun y : Fin m → HeisenbergGroupN n ↦
        hardyKernel m e₁ y * ∏ i : Fin m, HeisenbergGroupN.koranyiNorm (y i) ^ (-α i))
      volume ↔
      IntegrableOn (fun y : Fin m → HeisenbergGroupN n ↦
        ∏ i : Fin m, HeisenbergGroupN.koranyiNorm (y i) ^ (-α i))
        {y : Fin m → HeisenbergGroupN n | prodKoranyiNorm y < 1} volume := by
  classical
  have he₁_ne : e₁ ≠ 1 := by
    intro h1
    rw [h1, HeisenbergGroupN.koranyiNorm_one] at he₁
    norm_num at he₁
  let S : Set (Fin m → HeisenbergGroupN n) := {y | prodKoranyiNorm y < 1}
  have hS : MeasurableSet S := measurableSet_prodKoranyiNorm_lt 1
  have hker : (fun y : Fin m → HeisenbergGroupN n ↦
      hardyKernel m e₁ y * ∏ i : Fin m, HeisenbergGroupN.koranyiNorm (y i) ^ (-α i)) =
      S.indicator (fun y ↦
        (1 / unitBallVolFormula n ^ m) *
          ∏ i : Fin m, HeisenbergGroupN.koranyiNorm (y i) ^ (-α i)) := by
    ext y
    by_cases hy : y ∈ S
    · have hy' : prodKoranyiNorm y < 1 := hy
      rw [indicator_of_mem hy, hardyKernel_of_ne_one m he₁_ne, he₁,
        ite_eq_left_iff.mpr (fun h ↦ absurd hy' h), Real.one_rpow, mul_one]
    · have hy' : ¬prodKoranyiNorm y < 1 := hy
      rw [indicator_of_notMem hy, hardyKernel_of_ne_one m he₁_ne, he₁,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hy'), zero_mul]
  have hc_ne : (1 / unitBallVolFormula n ^ m : ℝ) ≠ 0 := by
    have hvol := unitBallVolFormula_pos hn
    positivity
  rw [hker, integrable_indicator_iff hS]
  exact integrable_const_mul_iff hc_ne.isUnit _

private theorem measurable_hardyKernel_e1 {n m : ℕ} (hn : 1 ≤ n) :
    Measurable (hardyKernel m (koranyiUnitE1 hn)) := by
  classical
  have he₁_ne : koranyiUnitE1 hn ≠ 1 := by
    intro h1
    have h0 : HeisenbergGroupN.koranyiNorm (koranyiUnitE1 hn) = 0 :=
      h1 ▸ HeisenbergGroupN.koranyiNorm_one
    rw [koranyiNorm_koranyiUnitE1] at h0
    norm_num at h0
  have hfun : hardyKernel m (koranyiUnitE1 hn) = fun y ↦
      if prodKoranyiNorm y < 1 then
        1 / (unitBallVolFormula n ^ m * 1 ^ (m * homDim n))
      else 0 := by
    ext y
    rw [hardyKernel_of_ne_one m he₁_ne, koranyiNorm_koranyiUnitE1]
  rw [hfun]
  exact Measurable.ite (measurableSet_prodKoranyiNorm_lt 1) measurable_const measurable_const

end MeasurabilityAndSharpBound

/-- Upper bound (`\label{main_211}`, line 289) for the $m$-linear Hardy operator in
weighted-type spaces: when `1 ≤ n` and `𝒜_m^h < ∞`, for every tuple
`(f_1, ..., f_m) ∈ ∏_{i=1}^m H^\infty_{\alpha_i}(\mathbb{H}^n)` we have
`𝔇_m^h(f_1, ..., f_m) ∈ H^\infty_\alpha(\mathbb{H}^n)` (`\alpha = \sum_{i=1}^m \alpha_i`) and
`‖𝔇_m^h(f_1, ..., f_m)‖_{H^\infty_\alpha} ≤ 𝒜_m^h * ∏_{i=1}^m ‖f_i‖_{H^\infty_{\alpha_i}}`. -/
theorem heisenbergMultilinearHardyOp_norm_le {n m : ℕ} (hn : 1 ≤ n) {α : Fin m → ℝ}
    (hint : IntegrableOn (fun y : Fin m → HeisenbergGroupN n ↦
      ∏ i : Fin m, HeisenbergGroupN.koranyiNorm (y i) ^ (-α i))
      {y : Fin m → HeisenbergGroupN n | prodKoranyiNorm y < 1} volume)
    {f : Fin m → HeisenbergGroupN n → ℝ}
    (hf : ∀ i : Fin m, MemHeisenbergWeightedInfty n (α i) (f i)) :
    MemHeisenbergWeightedInfty n (∑ i : Fin m, α i) (heisenbergMultilinearHardyOp m f) ∧
      heisenbergWeightedNorm n (∑ i : Fin m, α i) (heisenbergMultilinearHardyOp m f) ≤
        hardySharpConst n m α *
          ∏ i : Fin m, heisenbergWeightedNorm n (α i) (f i) := by
  have heq := heisenbergMultilinearHardyOp_eq_multilinearIntegralOp_all m f
  rw [heq]
  have hK := hardyKernel_isHomogeneousSphericalKernel hn m (koranyiNorm_koranyiUnitE1 hn)
  have hint_ker := (integrable_hardyKernel_mul_iff hn (koranyiNorm_koranyiUnitE1 hn) α).mpr hint
  have hbound := multilinearIntegralOp_norm_le (fun y ↦ hK.nonneg _ y)
    (measurable_hardyKernel_e1 hn) hint_ker hf (hK.hasDilationReduction f)
  rwa [multilinearSharpConst_hardyKernel_eq (koranyiNorm_koranyiUnitE1 hn) α] at hbound

/-- Exact norm (`\label{main_222}`, line 294) of `𝔇_m^h(f_{\alpha_1}, ..., f_{\alpha_m})` in
`H^\infty_\alpha(\mathbb{H}^n)`:
`𝔇_m^h(f_{\alpha_1}, ..., f_{\alpha_m}) ∈ H^\infty_\alpha(\mathbb{H}^n)` and
`‖𝔇_m^h(f_{\alpha_1}, ..., f_{\alpha_m})‖_{H^\infty_\alpha} = 𝒜_m^h`. -/
theorem heisenbergMultilinearHardyOp_extremal_norm {n m : ℕ} (hn : 1 ≤ n)
    (α : Fin m → ℝ) :
    MemHeisenbergWeightedInfty n (∑ i : Fin m, α i)
        (heisenbergMultilinearHardyOp m (fun i ↦ extremalPowerFun n (α i))) ∧
      heisenbergWeightedNorm n (∑ i : Fin m, α i)
        (heisenbergMultilinearHardyOp m (fun i ↦ extremalPowerFun n (α i))) =
        hardySharpConst n m α := by
  rw [heisenbergMultilinearHardyOp_eq_multilinearIntegralOp_all]
  have hK := hardyKernel_isHomogeneousSphericalKernel hn m (koranyiNorm_koranyiUnitE1 hn)
  have hext := multilinearIntegralOp_extremal_norm (fun y ↦ hK.nonneg _ y)
    (hK.hasDilationReduction (fun i ↦ extremalPowerFun n (α i)))
  rwa [multilinearSharpConst_hardyKernel_eq (koranyiNorm_koranyiUnitE1 hn) α] at hext

/-- **Theorem 3 (`arXiv:2304.08755v1`, Section 3,
lines 257–266)**:
For `1 ≤ n`, `1 ≤ m`, `0 < α_i` (`i = 1, ..., m`), and `𝒜_m^h < ∞`, the total weight
`α = ∑_{i=1}^m α_i` is strictly positive, the $m$-linear Hardy operator `𝔇_m^h` is bounded
from `∏_{i=1}^m H^\infty_{\alpha_i}(\mathbb{H}^n)` to `H^\infty_\alpha(\mathbb{H}^n)`, and its
sharp operator norm equals `𝒜_m^h`. -/
theorem heisenbergMultilinearHardyOp_sharp_bound {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {α : Fin m → ℝ} (hα_pos : ∀ i : Fin m, 0 < α i)
    (hint : IntegrableOn (fun y : Fin m → HeisenbergGroupN n ↦
      ∏ i : Fin m, HeisenbergGroupN.koranyiNorm (y i) ^ (-α i))
      {y : Fin m → HeisenbergGroupN n | prodKoranyiNorm y < 1} volume) :
    0 < (∑ i : Fin m, α i) ∧
      (∀ f : Fin m → HeisenbergGroupN n → ℝ,
        (∀ i : Fin m, MemHeisenbergWeightedInfty n (α i) (f i)) →
          MemHeisenbergWeightedInfty n (∑ i : Fin m, α i)
            (heisenbergMultilinearHardyOp m f) ∧
          heisenbergWeightedNorm n (∑ i : Fin m, α i)
            (heisenbergMultilinearHardyOp m f) ≤
            hardySharpConst n m α *
              ∏ i : Fin m, heisenbergWeightedNorm n (α i) (f i)) ∧
      sSup { r : ℝ | ∃ f : Fin m → HeisenbergGroupN n → ℝ,
        (∀ i : Fin m, MemHeisenbergWeightedInfty n (α i) (f i) ∧
          heisenbergWeightedNorm n (α i) (f i) = 1) ∧
        r = heisenbergWeightedNorm n (∑ i : Fin m, α i)
          (heisenbergMultilinearHardyOp m f) } =
        hardySharpConst n m α := by
  have hα_sum_pos : 0 < ∑ i : Fin m, α i := by
    have hne : (Finset.univ : Finset (Fin m)).Nonempty := by
      have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
      exact Finset.univ_nonempty
    exact Finset.sum_pos (fun i _ ↦ hα_pos i) hne
  refine ⟨hα_sum_pos, fun f hf ↦ heisenbergMultilinearHardyOp_norm_le hn hint hf, ?_⟩
  have heq : ∀ f : Fin m → HeisenbergGroupN n → ℝ,
      heisenbergMultilinearHardyOp m f = multilinearIntegralOp m (hardyKernel m) f :=
    fun f ↦ heisenbergMultilinearHardyOp_eq_multilinearIntegralOp_all m f
  simp_rw [heq]
  have hK := hardyKernel_isHomogeneousSphericalKernel hn m (koranyiNorm_koranyiUnitE1 hn)
  have hint_ker := (integrable_hardyKernel_mul_iff hn (koranyiNorm_koranyiUnitE1 hn) α).mpr hint
  rw [multilinearIntegralOp_sharp_bound_of_isHomogeneousSphericalKernel hK
    (measurable_hardyKernel_e1 hn) hint_ker,
    multilinearSharpConst_hardyKernel_eq (koranyiNorm_koranyiUnitE1 hn) α]

end

end Papers.arxiv_2304_08755
