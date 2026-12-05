module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Sun, Li Shen, Qihuang Zhong, Liang
   Ding, Shixiang Chen, Jingwei Sun, Jing Li, Guangzhong Sun, Dacheng Tao, "AdaSAM: Boosting
   Sharpness-Aware Minimization with Adaptive Learning Rate and Momentum for Training Deep
   Neural Networks", arXiv:2303.00565 (v1), https://arxiv.org/abs/2303.00565v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.SparseSphere.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic.Positivity

/-!
# Coordinatewise Hadamard Calculus and Technical Inequalities for AdaSAM

Coordinatewise Hadamard operations, coordinatewise square root, Euclidean inner-product and
`ℓ₁`/`ℓ₂`/`ℓ_∞` norm calculus on `EuclideanSpace ℝ (Fin d)`, together with Technical Lemmas 1
and 2 from `arXiv:2303.00565v1`:

1. Coordinatewise Hadamard product `hadamard` and coordinatewise square root `elemSqrt`,
   reusing `EuclideanSpace.l1Norm` and `EuclideanSpace.pi_norm_le_norm` from
   `PaperLib.Optimization.SparseSphere.Basic`.
2. **Lemma 1 (`lemma:innerineq`)**: Young's inner-product inequality `inner_le_young` (and
   `inner_le_young_of_gt_one` for `lam > 1`), weighted triangle squared-norm inequality
   `norm_add_sq_le_one_add_inv`, and three-term Cauchy–Schwarz bound `norm_add_add_sq_le`.
3. **Lemma 2 (`lemma:baseineq2`)**: `‖x ⊙ y‖² ≤ ‖x‖² * ‖y‖_∞² ≤ ‖x‖² * ‖y‖²`.

## Main declarations

- `Papers.arxiv_2303_00565.hadamard`, `Papers.arxiv_2303_00565.elemSqrt`,
  `Papers.arxiv_2303_00565.l1Norm_sub_of_le`, `Papers.arxiv_2303_00565.inner_eq_sum_mul`,
  `Papers.arxiv_2303_00565.norm_sq_eq_sum_sq`
- `Papers.arxiv_2303_00565.inner_le_young`,
  `Papers.arxiv_2303_00565.inner_le_young_of_gt_one`,
  `Papers.arxiv_2303_00565.norm_add_sq_le_one_add_inv`,
  `Papers.arxiv_2303_00565.norm_add_add_sq_le`
- `Papers.arxiv_2303_00565.norm_hadamard_sq_le_norm_sq_mul_piNorm_sq`,
  `Papers.arxiv_2303_00565.norm_hadamard_sq_le_norm_sq_mul_norm_sq`,
  `Papers.arxiv_2303_00565.norm_hadamard_sq_le_mul_sq`

## Source correspondence

- `2-relatedwork.tex`, lines 18–20 (`Notations`): `hadamard`, `elemSqrt`,
  `EuclideanSpace.l1Norm`.
- `6-appendix.tex`, : `inner_le_young`, `inner_le_young_of_gt_one`.
- `6-appendix.tex`,  (with `Mymathnotation.tex:4`, where `\norm{}{x}`
  defaults to exponent `2`): `norm_hadamard_sq_le_norm_sq_mul_piNorm_sq`,
  `norm_hadamard_sq_le_norm_sq_mul_norm_sq`.

## Formalization Notes

- None.
-/

@[expose] public section

namespace Papers.arxiv_2303_00565

open Finset
open scoped RealInnerProductSpace

section CoordinateCalculus

variable {d : ℕ}

/-- Coordinatewise Hadamard product `x ⊙ y` on `EuclideanSpace ℝ (Fin d)`. -/
def hadamard (x y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j ↦ x j * y j

/-- Definitional unfolding of `hadamard`. -/
theorem hadamard_def (x y : EuclideanSpace ℝ (Fin d)) :
    hadamard x y = WithLp.toLp 2 fun j ↦ x j * y j := rfl

/-- Coordinatewise evaluation of `hadamard`. -/
@[simp, grind =]
theorem hadamard_apply (x y : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    hadamard x y j = x j * y j := rfl

/-- Commutativity of `hadamard`. -/
theorem hadamard_comm (x y : EuclideanSpace ℝ (Fin d)) :
    hadamard x y = hadamard y x := by
  ext j; simp [mul_comm]

/-- Associativity of `hadamard`. -/
theorem hadamard_assoc (x y z : EuclideanSpace ℝ (Fin d)) :
    hadamard (hadamard x y) z = hadamard x (hadamard y z) := by
  ext j; simp [mul_assoc]

@[simp, grind =]
theorem hadamard_zero_left (y : EuclideanSpace ℝ (Fin d)) : hadamard 0 y = 0 := by
  ext j; simp

@[simp, grind =]
theorem hadamard_zero_right (x : EuclideanSpace ℝ (Fin d)) : hadamard x 0 = 0 := by
  ext j; simp

/-- Left additivity of `hadamard`. -/
theorem hadamard_add_left (x₁ x₂ y : EuclideanSpace ℝ (Fin d)) :
    hadamard (x₁ + x₂) y = hadamard x₁ y + hadamard x₂ y := by
  ext j; simp [add_mul]

/-- Right additivity of `hadamard`. -/
theorem hadamard_add_right (x y₁ y₂ : EuclideanSpace ℝ (Fin d)) :
    hadamard x (y₁ + y₂) = hadamard x y₁ + hadamard x y₂ := by
  ext j; simp [mul_add]

/-- Left subtraction distributivity of `hadamard`. -/
theorem hadamard_sub_left (x₁ x₂ y : EuclideanSpace ℝ (Fin d)) :
    hadamard (x₁ - x₂) y = hadamard x₁ y - hadamard x₂ y := by
  ext j; simp [sub_mul]

/-- Right subtraction distributivity of `hadamard`. -/
theorem hadamard_sub_right (x y₁ y₂ : EuclideanSpace ℝ (Fin d)) :
    hadamard x (y₁ - y₂) = hadamard x y₁ - hadamard x y₂ := by
  ext j; simp [mul_sub]

/-- Left scalar compatibility of `hadamard`. -/
theorem hadamard_smul_left (c : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    hadamard (c • x) y = c • hadamard x y := by
  ext j; simp [mul_assoc]

/-- Right scalar compatibility of `hadamard`. -/
theorem hadamard_smul_right (c : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    hadamard x (c • y) = c • hadamard x y := by
  ext j; simp [mul_left_comm]

/-- Left negation of `hadamard`. -/
theorem hadamard_neg_left (x y : EuclideanSpace ℝ (Fin d)) :
    hadamard (-x) y = -hadamard x y := by
  ext j; simp

/-- Right negation of `hadamard`. -/
theorem hadamard_neg_right (x y : EuclideanSpace ℝ (Fin d)) :
    hadamard x (-y) = -hadamard x y := by
  ext j; simp

/-- Coordinatewise evaluation of a finite sum in `EuclideanSpace ℝ (Fin d)`. -/
theorem euclideanSpace_sum_apply {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (∑ a ∈ s, f a) j = ∑ a ∈ s, f a j := by
  change (PiLp.projₗ 2 (𝕜 := ℝ) (β := fun _ : Fin d ↦ ℝ) j) (∑ a ∈ s, f a) = _
  rw [map_sum]
  rfl

/-- Continuity of `hadamard` as a binary map on `EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_hadamard :
    Continuous fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      hadamard p.1 p.2 := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp (continuous_pi fun j ↦ ?_)
  exact ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).comp continuous_fst).mul
    ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).comp continuous_snd)

/-- Coordinatewise square root on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def elemSqrt (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j ↦ Real.sqrt (x j)

/-- Definitional unfolding of `elemSqrt`. -/
theorem elemSqrt_def (x : EuclideanSpace ℝ (Fin d)) :
    elemSqrt x = WithLp.toLp 2 fun j ↦ Real.sqrt (x j) := rfl

/-- Coordinatewise evaluation of `elemSqrt`. -/
@[simp, grind =]
theorem elemSqrt_apply (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    elemSqrt x j = Real.sqrt (x j) := rfl

/-- Coordinatewise square-root factorization `√η ⊙ √η = η` when `η` is coordinatewise
nonnegative. -/
theorem hadamard_elemSqrt_self {η : EuclideanSpace ℝ (Fin d)} (hη : ∀ j, 0 ≤ η j) :
    hadamard (elemSqrt η) (elemSqrt η) = η := by
  ext j
  simp [Real.mul_self_sqrt (hη j)]

/-- Continuity of `elemSqrt`. -/
theorem continuous_elemSqrt : Continuous (elemSqrt (d := d)) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp (continuous_pi fun j ↦ ?_)
  exact (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).sqrt

/-- Exact coordinatewise difference formula for `EuclideanSpace.l1Norm (x - y)` when `y ≤ x`
coordinatewise. -/
theorem l1Norm_sub_of_le {x y : EuclideanSpace ℝ (Fin d)} (h : ∀ j, y j ≤ x j) :
    EuclideanSpace.l1Norm (x - y) = ∑ j : Fin d, (x j - y j) := by
  rw [EuclideanSpace.l1Norm_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact abs_of_nonneg (sub_nonneg.mpr (h j))

/-- Euclidean inner product on `EuclideanSpace ℝ (Fin d)` as a coordinate sum. -/
theorem inner_eq_sum_mul (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪x, y⟫ = ∑ j : Fin d, x j * y j := by
  simp [PiLp.inner_apply, mul_comm]

/-- Squared Euclidean norm on `EuclideanSpace ℝ (Fin d)` as a coordinate sum of squares. -/
theorem norm_sq_eq_sum_sq (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ^ 2 = ∑ j : Fin d, (x j) ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]

/-- Associativity of `hadamard` inside the Euclidean inner product. -/
theorem inner_hadamard_assoc (x y z : EuclideanSpace ℝ (Fin d)) :
    ⟪x, hadamard y z⟫ = ⟪hadamard x y, z⟫ := by
  simp only [inner_eq_sum_mul, hadamard_apply, mul_assoc]

/-- Symmetric square-root splitting `⟪x, y ⊙ η⟫ = ⟪x ⊙ √η, y ⊙ √η⟫` for `η ≥ 0`. -/
theorem inner_hadamard_eq_inner_hadamard_elemSqrt (x y : EuclideanSpace ℝ (Fin d))
    {η : EuclideanSpace ℝ (Fin d)} (hη : ∀ j, 0 ≤ η j) :
    ⟪x, hadamard y η⟫ = ⟪hadamard x (elemSqrt η), hadamard y (elemSqrt η)⟫ := by
  simp only [inner_eq_sum_mul, hadamard_apply, elemSqrt_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  calc x j * (y j * η j)
      = x j * (y j * (Real.sqrt (η j) * Real.sqrt (η j))) := by
          rw [Real.mul_self_sqrt (hη j)]
    _ = (x j * Real.sqrt (η j)) * (y j * Real.sqrt (η j)) := by ring

/-- Quadratic form identity `⟪x, x ⊙ η⟫ = ‖x ⊙ √η‖²` for coordinatewise nonnegative `η`. -/
theorem inner_hadamard_self_eq_norm_sq (x : EuclideanSpace ℝ (Fin d))
    {η : EuclideanSpace ℝ (Fin d)} (hη : ∀ j, 0 ≤ η j) :
    ⟪x, hadamard x η⟫ = ‖hadamard x (elemSqrt η)‖ ^ 2 := by
  rw [inner_hadamard_eq_inner_hadamard_elemSqrt x x hη, real_inner_self_eq_norm_sq]

/-- Coordinatewise lower bound `c * ‖x‖² ≤ ‖x ⊙ √η‖²` when `0 ≤ c ≤ η j` for all `j`. -/
theorem mul_norm_sq_le_norm_hadamard_elemSqrt_sq {c : ℝ} (hc : 0 ≤ c)
    (x : EuclideanSpace ℝ (Fin d)) {η : EuclideanSpace ℝ (Fin d)} (hη : ∀ j, c ≤ η j) :
    c * ‖x‖ ^ 2 ≤ ‖hadamard x (elemSqrt η)‖ ^ 2 := by
  rw [norm_sq_eq_sum_sq, norm_sq_eq_sum_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hnn : 0 ≤ η j := hc.trans (hη j)
  rw [hadamard_apply, elemSqrt_apply, mul_pow, Real.sq_sqrt hnn, mul_comm c]
  exact mul_le_mul_of_nonneg_left (hη j) (sq_nonneg _)

/-- Coordinatewise upper bound `‖x ⊙ √η‖² ≤ C * ‖x‖²` when `0 ≤ η j ≤ C` for all `j`. -/
theorem norm_hadamard_elemSqrt_sq_le {C : ℝ} (x : EuclideanSpace ℝ (Fin d))
    {η : EuclideanSpace ℝ (Fin d)} (hη₀ : ∀ j, 0 ≤ η j) (hηC : ∀ j, η j ≤ C) :
    ‖hadamard x (elemSqrt η)‖ ^ 2 ≤ C * ‖x‖ ^ 2 := by
  rw [norm_sq_eq_sum_sq, norm_sq_eq_sum_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [hadamard_apply, elemSqrt_apply, mul_pow, Real.sq_sqrt (hη₀ j), mul_comm]
  exact mul_le_mul_of_nonneg_right (hηC j) (sq_nonneg _)

/-- Coordinatewise `ℓ₂`-norm bound from `ℓ_∞` bound: `‖x‖ ≤ √d * G` if `|x j| ≤ G` for all `j`. -/
theorem norm_le_sqrt_card_mul_of_abs_le {G : ℝ} (hG : 0 ≤ G)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ∀ j, |x j| ≤ G) :
    ‖x‖ ≤ Real.sqrt (d : ℝ) * G := by
  have hpi : ‖x.ofLp‖ ≤ G := (pi_norm_le_iff_of_nonneg hG).mpr fun j ↦ by
    simpa only [Real.norm_eq_abs] using hx j
  have hnorm := EuclideanSpace.norm_le_sqrt_card_mul_pi_norm x
  simp only [Fintype.card_fin] at hnorm
  exact hnorm.trans (mul_le_mul_of_nonneg_left hpi (Real.sqrt_nonneg _))

/-! ### Technical Lemmas 1 and 2 -/

/-- Young's inner-product inequality for all `lam ≠ 0`:
`⟪a, b⟫ ≤ (lam² / 2) * ‖a‖² + (1 / (2 * lam²)) * ‖b‖²`. -/
theorem inner_le_young (a b : EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : lam ≠ 0) :
    ⟪a, b⟫ ≤ (lam ^ 2 / 2) * ‖a‖ ^ 2 + (1 / (2 * lam ^ 2)) * ‖b‖ ^ 2 := by
  have hsq : 0 ≤ ‖lam • a - lam⁻¹ • b‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    real_inner_smul_left, real_inner_smul_right] at hsq
  have hid : lam * (lam⁻¹ * ⟪a, b⟫) = ⟪a, b⟫ := by field_simp [hlam]
  have hsq_abs : |lam| ^ 2 = lam ^ 2 := sq_abs lam
  have hsq_inv : |lam⁻¹| ^ 2 = (lam ^ 2)⁻¹ := by rw [sq_abs, inv_pow]
  rw [hid, mul_pow, mul_pow, hsq_abs, hsq_inv] at hsq
  have hinv : 1 / (2 * lam ^ 2) = (1 / 2) * (lam ^ 2)⁻¹ := by field_simp [hlam]
  rw [hinv]
  linarith

/-- Young's inner-product inequality specialized to `1 < lam`. -/
theorem inner_le_young_of_gt_one (a b : EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 1 < lam) :
    ⟪a, b⟫ ≤ (lam ^ 2 / 2) * ‖a‖ ^ 2 + (1 / (2 * lam ^ 2)) * ‖b‖ ^ 2 :=
  inner_le_young a b (by linarith)

/-- Weighted triangle squared-norm bound `‖u + v‖² ≤ (1 + β⁻¹) * ‖u‖² + (1 + β) * ‖v‖²`
for `0 < β`. -/
theorem norm_add_sq_le_one_add_inv (u v : EuclideanSpace ℝ (Fin d)) {β : ℝ} (hβ : 0 < β) :
    ‖u + v‖ ^ 2 ≤ (1 + β⁻¹) * ‖u‖ ^ 2 + (1 + β) * ‖v‖ ^ 2 := by
  have hsq : 0 ≤ ‖(Real.sqrt β)⁻¹ • u - (Real.sqrt β) • v‖ ^ 2 := sq_nonneg _
  have hrt : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
  rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    real_inner_smul_left, real_inner_smul_right, mul_pow, mul_pow, sq_abs, sq_abs,
    inv_pow, Real.sq_sqrt hβ.le] at hsq
  have hid : (Real.sqrt β)⁻¹ * (Real.sqrt β * ⟪u, v⟫) = ⟪u, v⟫ := by field_simp [hrt]
  rw [hid] at hsq
  rw [norm_add_sq_real]
  linarith

/-- Three-term Cauchy–Schwarz squared-norm bound `‖u + v + w‖² ≤ 3 * (‖u‖² + ‖v‖² + ‖w‖²)`. -/
theorem norm_add_add_sq_le (u v w : EuclideanSpace ℝ (Fin d)) :
    ‖u + v + w‖ ^ 2 ≤ 3 * (‖u‖ ^ 2 + ‖v‖ ^ 2 + ‖w‖ ^ 2) := by
  have h1 : 0 ≤ ‖u - v‖ ^ 2 := sq_nonneg _
  have h2 : 0 ≤ ‖v - w‖ ^ 2 := sq_nonneg _
  have h3 : 0 ≤ ‖u - w‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real] at h1 h2 h3
  rw [norm_add_sq_real, norm_add_sq_real, inner_add_left]
  linarith

/-- Hadamard squared-norm bound by `ℓ₂` and `ℓ_∞` norms: `‖x ⊙ y‖² ≤ ‖x‖² * ‖y.ofLp‖²`. -/
theorem norm_hadamard_sq_le_norm_sq_mul_piNorm_sq (x y : EuclideanSpace ℝ (Fin d)) :
    ‖hadamard x y‖ ^ 2 ≤ ‖x‖ ^ 2 * ‖y.ofLp‖ ^ 2 := by
  rw [norm_sq_eq_sum_sq, norm_sq_eq_sum_sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [hadamard_apply, mul_pow]
  have hy : (y j) ^ 2 ≤ ‖y.ofLp‖ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm y.ofLp j) 2
  exact mul_le_mul_of_nonneg_left hy (sq_nonneg _)

/-- Comparing `ℓ_∞` and `ℓ₂` norms squared: `‖y.ofLp‖² ≤ ‖y‖²`. -/
theorem piNorm_sq_le_norm_sq (y : EuclideanSpace ℝ (Fin d)) :
    ‖y.ofLp‖ ^ 2 ≤ ‖y‖ ^ 2 :=
  pow_le_pow_left₀ (norm_nonneg _) (EuclideanSpace.pi_norm_le_norm y) 2

/-- Two-step Hadamard squared-norm inequality:
`‖x ⊙ y‖² ≤ ‖x‖² * ‖y.ofLp‖² ≤ ‖x‖² * ‖y‖²`. -/
theorem norm_hadamard_sq_le_norm_sq_mul_norm_sq (x y : EuclideanSpace ℝ (Fin d)) :
    ‖hadamard x y‖ ^ 2 ≤ ‖x‖ ^ 2 * ‖y.ofLp‖ ^ 2 ∧
      ‖x‖ ^ 2 * ‖y.ofLp‖ ^ 2 ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 :=
  ⟨norm_hadamard_sq_le_norm_sq_mul_piNorm_sq x y,
    mul_le_mul_of_nonneg_left (piNorm_sq_le_norm_sq y) (sq_nonneg _)⟩

/-- Coordinatewise Hadamard squared-norm bound: if `0 ≤ C` and `∀ j, |y j| ≤ C`, then
`‖x ⊙ y‖² ≤ C² * ‖x‖²`. -/
theorem norm_hadamard_sq_le_mul_sq {C : ℝ} (hC : 0 ≤ C) (x y : EuclideanSpace ℝ (Fin d))
    (hy : ∀ j, |y j| ≤ C) :
    ‖hadamard x y‖ ^ 2 ≤ C ^ 2 * ‖x‖ ^ 2 := by
  have hpi : ‖y.ofLp‖ ≤ C := (pi_norm_le_iff_of_nonneg hC).mpr fun j ↦ by
    simpa only [Real.norm_eq_abs] using hy j
  have hsq : ‖y.ofLp‖ ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hpi 2
  calc ‖hadamard x y‖ ^ 2
      ≤ ‖x‖ ^ 2 * ‖y.ofLp‖ ^ 2 := norm_hadamard_sq_le_norm_sq_mul_piNorm_sq x y
    _ ≤ ‖x‖ ^ 2 * C ^ 2 := mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
    _ = C ^ 2 * ‖x‖ ^ 2 := mul_comm _ _

end CoordinateCalculus

end Papers.arxiv_2303_00565

end
