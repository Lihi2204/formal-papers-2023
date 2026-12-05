/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Grimmer, Danlin Li, "Some
   primal-dual theory for subgradient methods for strongly convex optimization",
   arXiv:2305.17323, https://arxiv.org/abs/2305.17323, DOI:
   https://doi.org/10.1007/s10107-025-02201-8. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_17323.Applications
public import PaperLib.Analysis.Matrix.Interlacing

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Matrix.PosDef

/-!
# Section 4 Nonsmooth Non-Lipschitz Numerical Model

Formalizes the nonsmooth, non-Lipschitz strongly convex test problem `(eq:numerical-example)`
from Section 4 (`super-numerics.tex:4–9`) of Grimmer–Li (*Some Primal-Dual Theory for
Subgradient Methods for Strongly Convex Optimization*, `arXiv:2305.17323`):
* `l1Residual`, `l2SqResidual`, `numericalExampleObj`, `numericalExampleSubgrad`,
  `mem_subdifferential_numericalExampleObj`:
  `f₀(x) = ‖A x - b‖₁ + (1 / 2) ‖C x - d‖₂²` and its subgradient `Aᵀ w(x) + Cᵀ (C x - d)`.
* `convexOn_l1Residual`, `lipschitzWith_l1Residual`, `l1ResidualDualNorm`,
  `l1ResidualDualNorm_le_l1ResidualLipConst`, `lipschitzWith_l1Residual_dualNorm`:
  convexity, Footnote 6 `ℓ∞ → ℓ₂` dual-norm Lipschitz constant `‖Aᵀ‖_{∞ → 2}`, and the
  row-norm bound `‖Aᵀ‖_{∞ → 2} ≤ ∑_{i=1}^m ‖A_i‖₂`.
* `posSemidef_transpose_mul_self`, `hasLipschitzGrad_l2SqResidual`, `strongConvexOn_l2SqResidual`,
  `numericalExample_sigma_zero_constants`:
  `λ_max(Cᵀ C)`-smoothness, `λ_min(Cᵀ C)`-strong convexity, and `σ = 0` conditioning constants.
* `numericalExample_assumptionC`, `numericalExample_assumptionC_zero_residual`,
  `numericalExample_assumptionC_sharp`, and `exists_numericalExample_witness`:
  Assumption C verification (`L₁ = 6 λ_max(Cᵀ C)` and sharp `(8 (∑ ‖A_i‖₂)², 4 λ_max(Cᵀ C))`)
  plus an explicit nontrivial witness with `O(1/T)` primal–dual convergence for both `(√6, 6)`
  and `(√8, 4)`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace Matrix

namespace Papers.arxiv_2305_17323

open Optimization
open PaperLib.Optimization.FirstOrder

private lemma isProper_zero_ereal_euclid (n : ℕ) :
    TauCeti.IsProper (0 : EuclideanSpace ℝ (Fin n) → EReal) :=
  TauCeti.isProper_coe (0 : EuclideanSpace ℝ (Fin n) → ℝ)

private lemma convex_epigraph_zero_ereal_euclid (n : ℕ) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ |
      (0 : EuclideanSpace ℝ (Fin n) → EReal) p.1 ≤ p.2} := by
  intro p hp q hq a b ha hb hab
  simp only [Set.mem_ofPred_eq, Pi.zero_apply, EReal.coe_nonneg] at hp hq ⊢
  exact add_nonneg (mul_nonneg ha hp) (mul_nonneg hb hq)

/-! ### 1. Nonsmooth `ℓ₁` + smooth quadratic objective `(eq:numerical-example)` -/

section NumericalModel

/-- Nonsmooth `ℓ₁` residual `‖A x - b‖₁ = ∑ i, |(A *ᵥ x) i - b i|` on `EuclideanSpace ℝ (Fin n)`
from `(eq:numerical-example)` (`super-numerics.tex:6`). -/
def l1Residual {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin m, |(A *ᵥ x.ofLp) i - b i|

/-- Definitional unfolding of `l1Residual`. -/
theorem l1Residual_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    l1Residual A b x = ∑ i : Fin m, |(A *ᵥ x.ofLp) i - b i| := rfl

/-- Smooth quadratic residual `(1 / 2) * ‖C x - d‖₂²` on `EuclideanSpace ℝ (Fin n)`
from `(eq:numerical-example)` (`super-numerics.tex:6`). -/
def l2SqResidual {p n : ℕ} (C : Matrix (Fin p) (Fin n) ℝ) (d : Fin p → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ∑ j : Fin p, ((C *ᵥ x.ofLp) j - d j) ^ 2

/-- Definitional unfolding of `l2SqResidual`. -/
theorem l2SqResidual_def {p n : ℕ} (C : Matrix (Fin p) (Fin n) ℝ) (d : Fin p → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    l2SqResidual C d x = (1 / 2 : ℝ) * ∑ j : Fin p, ((C *ᵥ x.ofLp) j - d j) ^ 2 := rfl

/-- Full Section 4 objective `f₀(x) = ‖A x - b‖₁ + (1 / 2) ‖C x - d‖₂²` from
`(eq:numerical-example)` (`super-numerics.tex:6`). -/
def numericalExampleObj {m p n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (b : Fin m → ℝ) (d : Fin p → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  l1Residual A b x + l2SqResidual C d x

/-- Definitional unfolding of `numericalExampleObj`. -/
theorem numericalExampleObj_def {m p n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (b : Fin m → ℝ) (d : Fin p → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    numericalExampleObj A C b d x = l1Residual A b x + l2SqResidual C d x := rfl

/-- Exact Euclidean gradient `Cᵀ (C x - d)` of `l2SqResidual C d`. -/
def l2SqResidualGrad {p n : ℕ} (C : Matrix (Fin p) (Fin n) ℝ) (d : Fin p → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (Cᵀ *ᵥ (C *ᵥ x.ofLp - d))

/-- Canonical subgradient `Aᵀ w(x) + Cᵀ (C x - d)` of `numericalExampleObj A C b d`, where
`w(x)_i = 1` if `(A x - b)_i ≥ 0` and `-1` otherwise (`super-numerics.tex:8`, Footnote 6). -/
def numericalExampleSubgrad {m p n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (b : Fin m → ℝ) (d : Fin p → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (Aᵀ *ᵥ (fun i ↦ if 0 ≤ (A *ᵥ x.ofLp) i - b i then (1 : ℝ) else -1)) +
    l2SqResidualGrad C d x

/-- Definitional unfolding of `numericalExampleSubgrad`. -/
theorem numericalExampleSubgrad_def {m p n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (b : Fin m → ℝ) (d : Fin p → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    numericalExampleSubgrad A C b d x =
      WithLp.toLp 2 (Aᵀ *ᵥ (fun i ↦ if 0 ≤ (A *ᵥ x.ofLp) i - b i then (1 : ℝ) else -1)) +
        l2SqResidualGrad C d x := rfl

/-- Row-norm upper bound `∑_{i=1}^m ‖A_i‖₂` on the Lipschitz constant of `‖A x - b‖₁`
(`super-numerics.tex:8`). -/
def l1ResidualLipConst {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ≥0 :=
  ∑ i : Fin m, ‖WithLp.toLp 2 (A i)‖₊

/-- Induced `ℓ∞ → ℓ₂` operator norm `‖Aᵀ‖_{∞ → 2} = max_{‖w‖_∞ ≤ 1} ‖Aᵀ w‖₂` of `Aᵀ`,
the sharp Lipschitz constant of `l1Residual A b` (`super-numerics.tex:8`, Footnote 6). -/
def l1ResidualDualNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ≥0 :=
  ‖LinearMap.toContinuousLinearMap
    ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap.comp Aᵀ.mulVecLin)‖₊

/-- Convexity of `l1Residual A b` on `EuclideanSpace ℝ (Fin n)`. -/
theorem convexOn_l1Residual {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    ConvexOn ℝ Set.univ (l1Residual A b) := by
  refine ⟨convex_univ, fun x _ y _ a b' ha hb' hab ↦ ?_⟩
  simp only [l1Residual_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hlin : (A *ᵥ (a • x + b' • y).ofLp) i - b i =
      a * ((A *ᵥ x.ofLp) i - b i) + b' * ((A *ᵥ y.ofLp) i - b i) := by
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc a * (A *ᵥ x.ofLp) i + b' * (A *ᵥ y.ofLp) i - b i
        = a * (A *ᵥ x.ofLp) i + b' * (A *ᵥ y.ofLp) i - (a + b') * b i := by rw [hab, one_mul]
      _ = a * ((A *ᵥ x.ofLp) i - b i) + b' * ((A *ᵥ y.ofLp) i - b i) := by ring
  rw [hlin]
  calc |a * ((A *ᵥ x.ofLp) i - b i) + b' * ((A *ᵥ y.ofLp) i - b i)|
      ≤ |a * ((A *ᵥ x.ofLp) i - b i)| + |b' * ((A *ᵥ y.ofLp) i - b i)| := abs_add_le _ _
    _ = a * |(A *ᵥ x.ofLp) i - b i| + b' * |(A *ᵥ y.ofLp) i - b i| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb']

/-- **`l1Residual A b` is `(∑ i, ‖A_i‖₂)`-Lipschitz (`super-numerics.tex:8`)**. -/
theorem lipschitzWith_l1Residual {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    LipschitzWith (l1ResidualLipConst A) (l1Residual A b) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [Real.dist_eq, l1Residual_def, l1ResidualLipConst, NNReal.coe_sum, coe_nnNorm,
    Finset.sum_mul]
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  have hsub : ((A *ᵥ x.ofLp) i - b i) - ((A *ᵥ y.ofLp) i - b i) =
      ⟪WithLp.toLp 2 (A i), x - y⟫_ℝ := by
    simp only [Matrix.mulVec, dotProduct, PiLp.inner_apply, WithLp.ofLp_sub, Pi.sub_apply,
      RCLike.inner_apply, conj_trivial]
    rw [sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  calc |(|(A *ᵥ x.ofLp) i - b i| - |(A *ᵥ y.ofLp) i - b i|)|
      ≤ |((A *ᵥ x.ofLp) i - b i) - ((A *ᵥ y.ofLp) i - b i)| :=
          abs_abs_sub_abs_le_abs_sub ((A *ᵥ x.ofLp) i - b i) ((A *ᵥ y.ofLp) i - b i)
    _ = |⟪WithLp.toLp 2 (A i), x - y⟫_ℝ| := by rw [hsub]
    _ ≤ ‖WithLp.toLp 2 (A i)‖ * ‖x - y‖ := abs_real_inner_le_norm _ _

/-- **Footnote 6 dual-norm upper bound (`super-numerics.tex:8`)**:
`‖Aᵀ‖_{∞ → 2} ≤ ∑_{i=1}^m ‖A_i‖₂`. -/
theorem l1ResidualDualNorm_le_l1ResidualLipConst {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    l1ResidualDualNorm A ≤ l1ResidualLipConst A := by
  rw [← NNReal.coe_le_coe, l1ResidualDualNorm, coe_nnNorm]
  refine ContinuousLinearMap.opNorm_le_bound _ (NNReal.coe_nonneg _) fun w ↦ ?_
  have hsum : WithLp.toLp 2 (Aᵀ *ᵥ w) = ∑ i : Fin m, w i • WithLp.toLp 2 (A i) := by
    ext j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  change ‖WithLp.toLp 2 (Aᵀ *ᵥ w)‖ ≤ (l1ResidualLipConst A : ℝ) * ‖w‖
  rw [hsum, l1ResidualLipConst, NNReal.coe_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, mul_comm |w i|]
  exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using norm_le_pi_norm w i)
    (norm_nonneg _)

/-- **Sharp Footnote 6 Lipschitz bound (`super-numerics.tex:8`)**:
`l1Residual A b` is `‖Aᵀ‖_{∞ → 2}`-Lipschitz on `EuclideanSpace ℝ (Fin n)`. -/
theorem lipschitzWith_l1Residual_dualNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) :
    LipschitzWith (l1ResidualDualNorm A) (l1Residual A b) := by
  rw [lipschitzWith_iff_dist_le_mul]
  let T : (Fin m → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearMap.toContinuousLinearMap
      ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap.comp Aᵀ.mulVecLin)
  have honesided : ∀ x y : EuclideanSpace ℝ (Fin n),
      l1Residual A b x - l1Residual A b y ≤ (l1ResidualDualNorm A : ℝ) * ‖x - y‖ := by
    intro x y
    let w : Fin m → ℝ := fun i ↦ if (A *ᵥ y.ofLp) i - b i ≤ (A *ᵥ x.ofLp) i - b i then 1 else -1
    have hw_norm : ‖w‖ ≤ 1 := by
      refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ ?_
      dsimp only [w]
      split_ifs <;> norm_num
    have hsub : l1Residual A b x - l1Residual A b y ≤
        ∑ i : Fin m, w i * (((A *ᵥ x.ofLp) i - b i) - ((A *ᵥ y.ofLp) i - b i)) := by
      rw [l1Residual_def, l1Residual_def, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      refine (abs_sub_abs_le_abs_sub ((A *ᵥ x.ofLp) i - b i) ((A *ᵥ y.ofLp) i - b i)).trans_eq ?_
      dsimp only [w]
      split_ifs with hxy
      · rw [abs_of_nonneg (sub_nonneg.2 hxy), one_mul]
      · push Not at hxy
        rw [abs_of_neg (sub_neg.2 hxy)]
        ring
    have hdot : (∑ i : Fin m, w i * (((A *ᵥ x.ofLp) i - b i) - ((A *ᵥ y.ofLp) i - b i))) =
        ⟪T w, x - y⟫_ℝ := by
      calc (∑ i : Fin m, w i * (((A *ᵥ x.ofLp) i - b i) - ((A *ᵥ y.ofLp) i - b i)))
          = w ⬝ᵥ (A *ᵥ (x - y).ofLp) := by
            simp only [dotProduct, WithLp.ofLp_sub, Matrix.mulVec_sub, Pi.sub_apply]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
        _ = (Aᵀ *ᵥ w) ⬝ᵥ (x - y).ofLp := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        _ = ⟪T w, x - y⟫_ℝ := by
            have hT : (T w).ofLp = Aᵀ *ᵥ w := rfl
            simp only [PiLp.inner_apply, hT, RCLike.inner_apply, conj_trivial, dotProduct,
              mul_comm]
    refine hsub.trans (hdot.symm ▸ ?_)
    calc ⟪T w, x - y⟫_ℝ ≤ ‖T w‖ * ‖x - y‖ := real_inner_le_norm _ _
      _ ≤ (‖T‖ * ‖w‖) * ‖x - y‖ :=
          mul_le_mul_of_nonneg_right (T.le_opNorm w) (norm_nonneg _)
      _ ≤ (‖T‖ * 1) * ‖x - y‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw_norm (norm_nonneg T))
            (norm_nonneg _)
      _ = (l1ResidualDualNorm A : ℝ) * ‖x - y‖ := by
          rw [mul_one, l1ResidualDualNorm, coe_nnNorm]
  intro x y
  rw [Real.dist_eq, abs_le, dist_eq_norm]
  refine ⟨?_, honesided x y⟩
  have h := honesided y x
  rw [norm_sub_rev] at h
  linarith

/-- **`numericalExampleSubgrad A C b d x` lies in `∂(numericalExampleObj A C b d)(x)`
(`super-numerics.tex:8`, Footnote 6)**. -/
theorem mem_subdifferential_numericalExampleObj {m p n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (b : Fin m → ℝ) (d : Fin p → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    numericalExampleSubgrad A C b d x ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ (numericalExampleObj A C b d z : EReal)) x := by
  rw [TauCeti.mem_subdifferential_coe_iff]
  intro z
  let w : Fin m → ℝ := fun i ↦ if 0 ≤ (A *ᵥ x.ofLp) i - b i then 1 else -1
  have hinner_l1 :
      ⟪WithLp.toLp 2 (Aᵀ *ᵥ w), z - x⟫_ℝ =
        ∑ i : Fin m, w i * (((A *ᵥ z.ofLp) i - b i) - ((A *ᵥ x.ofLp) i - b i)) := by
    calc ⟪WithLp.toLp 2 (Aᵀ *ᵥ w), z - x⟫_ℝ
        = (Aᵀ *ᵥ w) ⬝ᵥ (z - x).ofLp := by
          simp [PiLp.inner_apply, dotProduct, mul_comm]
      _ = w ⬝ᵥ (A *ᵥ (z - x).ofLp) := by
          rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
      _ = ∑ i : Fin m, w i * (((A *ᵥ z.ofLp) i - b i) - ((A *ᵥ x.ofLp) i - b i)) := by
          simp only [dotProduct, WithLp.ofLp_sub, Matrix.mulVec_sub, Pi.sub_apply]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
  have hl1_le : ⟪WithLp.toLp 2 (Aᵀ *ᵥ w), z - x⟫_ℝ ≤ l1Residual A b z - l1Residual A b x := by
    rw [hinner_l1, l1Residual_def, l1Residual_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    dsimp only [w]
    split_ifs with hi
    · rw [abs_of_nonneg hi, one_mul]
      linarith [le_abs_self ((A *ᵥ z.ofLp) i - b i)]
    · push Not at hi
      rw [abs_of_neg hi]
      linarith [neg_le_abs ((A *ᵥ z.ofLp) i - b i)]
  have hinner_l2 :
      ⟪l2SqResidualGrad C d x, z - x⟫_ℝ =
        ∑ j : Fin p, ((C *ᵥ x.ofLp) j - d j) *
          (((C *ᵥ z.ofLp) j - d j) - ((C *ᵥ x.ofLp) j - d j)) := by
    calc ⟪l2SqResidualGrad C d x, z - x⟫_ℝ
        = (Cᵀ *ᵥ (C *ᵥ x.ofLp - d)) ⬝ᵥ (z - x).ofLp := by
          simp [l2SqResidualGrad, PiLp.inner_apply, dotProduct, mul_comm]
      _ = (C *ᵥ x.ofLp - d) ⬝ᵥ (C *ᵥ (z - x).ofLp) := by
          rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
      _ = ∑ j : Fin p, ((C *ᵥ x.ofLp) j - d j) *
            (((C *ᵥ z.ofLp) j - d j) - ((C *ᵥ x.ofLp) j - d j)) := by
          simp only [dotProduct, Pi.sub_apply, WithLp.ofLp_sub, Matrix.mulVec_sub]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
  have hl2_le : ⟪l2SqResidualGrad C d x, z - x⟫_ℝ ≤ l2SqResidual C d z - l2SqResidual C d x := by
    rw [hinner_l2, l2SqResidual_def, l2SqResidual_def, ← mul_sub, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    nlinarith [sq_nonneg (((C *ᵥ z.ofLp) j - d j) - ((C *ᵥ x.ofLp) j - d j))]
  rw [innerₗ_apply_apply, real_inner_comm, numericalExampleSubgrad_def, inner_add_left,
    numericalExampleObj_def, numericalExampleObj_def]
  linarith

private lemma hasFDerivAt_l2SqResidual {p n : ℕ} (C : Matrix (Fin p) (Fin n) ℝ) (d : Fin p → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (l2SqResidual C d) (innerSL ℝ (l2SqResidualGrad C d x)) x := by
  have hrow : ∀ (j : Fin p) (z : EuclideanSpace ℝ (Fin n)),
      (C *ᵥ z.ofLp) j - d j = ⟪WithLp.toLp 2 (C j), z⟫_ℝ - d j := fun j z ↦ by
    simp only [Matrix.mulVec, dotProduct, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have heq : l2SqResidual C d =
      fun z ↦ (1 / 2 : ℝ) * ∑ j : Fin p, (⟪WithLp.toLp 2 (C j), z⟫_ℝ - d j) ^ 2 := by
    ext z; simp only [l2SqResidual_def, hrow]
  rw [heq]
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin p)),
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ (⟪WithLp.toLp 2 (C j), z⟫_ℝ - d j) ^ 2)
        ((2 • (⟪WithLp.toLp 2 (C j), x⟫_ℝ - d j) ^ (2 - 1)) •
          innerSL ℝ (WithLp.toLp 2 (C j))) x := fun j _ ↦ by
    have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪WithLp.toLp 2 (C j), z⟫_ℝ - d j)
        (innerSL ℝ (WithLp.toLp 2 (C j))) x := by
      simpa only [innerSL_apply_apply] using
        (innerSL ℝ (WithLp.toLp 2 (C j))).hasFDerivAt.sub_const (d j)
    exact h1.pow 2
  have htot : HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin n) ↦
        (1 / 2 : ℝ) * ∑ j : Fin p, (⟪WithLp.toLp 2 (C j), z⟫_ℝ - d j) ^ 2)
      ((1 / 2 : ℝ) • ∑ j ∈ Finset.univ,
        (2 • (⟪WithLp.toLp 2 (C j), x⟫_ℝ - d j) ^ (2 - 1)) •
          innerSL ℝ (WithLp.toLp 2 (C j))) x := by
    convert (HasFDerivAt.sum hterm).const_mul (1 / 2 : ℝ) using 1
    ext z; simp
  refine htot.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [smul_apply, sum_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    innerSL_apply_apply, ← hrow]
  have hgrad : l2SqResidualGrad C d x =
      ∑ j : Fin p, ((C *ᵥ x.ofLp) j - d j) • WithLp.toLp 2 (C j) := by
    ext i
    simp only [l2SqResidualGrad, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [hgrad, sum_inner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_smul_left]
  ring

private lemma l2SqResidualGrad_sub {p n : ℕ} (C : Matrix (Fin p) (Fin n) ℝ) (d : Fin p → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    l2SqResidualGrad C d x - l2SqResidualGrad C d y =
      WithLp.toLp 2 ((Cᵀ * C) *ᵥ (x - y).ofLp) := by
  ext i
  simp [l2SqResidualGrad, Matrix.mulVec_mulVec, Matrix.mulVec_sub]

/-- Positive semidefiniteness of `Cᵀ * C` for any real matrix `C`. -/
theorem posSemidef_transpose_mul_self {p n : ℕ} (C : Matrix (Fin p) (Fin n) ℝ) :
    (Cᵀ * C).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext i j
    simp [Matrix.conjTranspose_apply, Matrix.mul_apply, mul_comm]
  · simp only [star_trivial]
    calc x ⬝ᵥ (Cᵀ * C) *ᵥ x = (x ᵥ* Cᵀ) ⬝ᵥ (C *ᵥ x) := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      _ = (C *ᵥ x) ⬝ᵥ (C *ᵥ x) := by rw [Matrix.vecMul_transpose]
      _ = ∑ i : Fin p, (C *ᵥ x) i ^ 2 := by
          simp only [dotProduct, sq]
      _ ≥ 0 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _

/-- **`l2SqResidual C d` has `λ_max(Cᵀ * C)`-Lipschitz gradient (`super-numerics.tex:8`)**. -/
theorem hasLipschitzGrad_l2SqResidual {p n : ℕ} [NeZero n] (C : Matrix (Fin p) (Fin n) ℝ)
    (d : Fin p → ℝ) :
    TauCeti.HasLipschitzGrad
      ((posSemidef_transpose_mul_self C).isHermitian.eigenvaluesInc
        ⟨Fintype.card (Fin n) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)
      (l2SqResidual C d) (l2SqResidualGrad C d) := by
  have hpsd : (Cᵀ * C).PosSemidef := posSemidef_transpose_mul_self C
  have hM : (Cᵀ * C).IsHermitian := hpsd.isHermitian
  let idxLast : Fin (Fintype.card (Fin n)) :=
    ⟨Fintype.card (Fin n) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let L : ℝ := hM.eigenvaluesInc idxLast
  have hL_nn : 0 ≤ L := hpsd.eigenvaluesInc_nonneg idxLast
  refine ⟨hL_nn, hasFDerivAt_l2SqResidual C d, fun x y ↦ ?_⟩
  rw [l2SqResidualGrad_sub]
  set z : EuclideanSpace ℝ (Fin n) := x - y
  set M : Matrix (Fin n) (Fin n) ℝ := Cᵀ * C
  have hquad_le : ∀ w : EuclideanSpace ℝ (Fin n),
      w.ofLp ⬝ᵥ M *ᵥ w.ofLp ≤ L * ‖w‖ ^ 2 := fun w ↦ by
    by_cases hw : w = 0
    · simp [hw]
    · have hw_of : w.ofLp ≠ 0 := fun h ↦ hw (WithLp.ofLp_injective 2 h)
      have hray := (Matrix.rayleighQuotient_le_iff hw_of).1
        (hM.rayleighQuotient_le_eigenvaluesInc_last hw_of)
      have hden : w.ofLp ⬝ᵥ w.ofLp = ‖w‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, dotProduct]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Real.norm_eq_abs, sq_abs, sq]
      simpa [L, idxLast, hden] using hray
  let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (M *ᵥ z.ofLp)
  have hsymm : ∀ a b : Fin n → ℝ, a ⬝ᵥ M *ᵥ b = b ⬝ᵥ M *ᵥ a := fun a b ↦ by
    calc a ⬝ᵥ M *ᵥ b = (a ᵥ* M) ⬝ᵥ b := Matrix.dotProduct_mulVec a M b
      _ = (Mᵀ *ᵥ a) ⬝ᵥ b := by rw [Matrix.mulVec_transpose]
      _ = (M *ᵥ a) ⬝ᵥ b := by rw [show Mᵀ = M by simpa using hM.eq]
      _ = b ⬝ᵥ M *ᵥ a := dotProduct_comm _ _
  have hcs_M : (z.ofLp ⬝ᵥ M *ᵥ u.ofLp) ^ 2 ≤ (z.ofLp ⬝ᵥ M *ᵥ z.ofLp) * (u.ofLp ⬝ᵥ M *ᵥ u.ofLp) := by
    have hquad_t : ∀ t : ℝ, 0 ≤ t ^ 2 * (z.ofLp ⬝ᵥ M *ᵥ z.ofLp) +
        2 * t * (z.ofLp ⬝ᵥ M *ᵥ u.ofLp) + (u.ofLp ⬝ᵥ M *ᵥ u.ofLp) := fun t ↦ by
      have hnonneg := hpsd.dotProduct_mulVec_nonneg (t • z.ofLp + u.ofLp)
      simp only [star_trivial, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
        add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul] at hnonneg
      rw [hsymm u.ofLp z.ofLp] at hnonneg
      linarith
    by_cases hzz : z.ofLp ⬝ᵥ M *ᵥ z.ofLp = 0
    · have hzu : z.ofLp ⬝ᵥ M *ᵥ u.ofLp = 0 := by
        by_contra hne
        have h1 := hquad_t (-(u.ofLp ⬝ᵥ M *ᵥ u.ofLp + 1) / (2 * (z.ofLp ⬝ᵥ M *ᵥ u.ofLp)))
        rw [hzz, mul_zero, zero_add] at h1
        have h2 : 2 * (-(u.ofLp ⬝ᵥ M *ᵥ u.ofLp + 1) / (2 * (z.ofLp ⬝ᵥ M *ᵥ u.ofLp))) *
            (z.ofLp ⬝ᵥ M *ᵥ u.ofLp) = -(u.ofLp ⬝ᵥ M *ᵥ u.ofLp + 1) := by
          field_simp [hne]
        linarith
      simp [hzz, hzu]
    · have hzz_pos : 0 < z.ofLp ⬝ᵥ M *ᵥ z.ofLp :=
        lt_of_le_of_ne (by simpa using hpsd.dotProduct_mulVec_nonneg z.ofLp) (Ne.symm hzz)
      have h1 := hquad_t (-(z.ofLp ⬝ᵥ M *ᵥ u.ofLp) / (z.ofLp ⬝ᵥ M *ᵥ z.ofLp))
      have hmul := mul_le_mul_of_nonneg_left h1 hzz_pos.le
      have halg : (z.ofLp ⬝ᵥ M *ᵥ z.ofLp) *
          ((-(z.ofLp ⬝ᵥ M *ᵥ u.ofLp) / (z.ofLp ⬝ᵥ M *ᵥ z.ofLp)) ^ 2 * (z.ofLp ⬝ᵥ M *ᵥ z.ofLp) +
            2 * (-(z.ofLp ⬝ᵥ M *ᵥ u.ofLp) / (z.ofLp ⬝ᵥ M *ᵥ z.ofLp)) * (z.ofLp ⬝ᵥ M *ᵥ u.ofLp) +
            (u.ofLp ⬝ᵥ M *ᵥ u.ofLp)) =
          (z.ofLp ⬝ᵥ M *ᵥ z.ofLp) * (u.ofLp ⬝ᵥ M *ᵥ u.ofLp) - (z.ofLp ⬝ᵥ M *ᵥ u.ofLp) ^ 2 := by
        field_simp [hzz_pos.ne']; ring
      linarith
  have hzu_norm : z.ofLp ⬝ᵥ M *ᵥ u.ofLp = ‖u‖ ^ 2 := by
    rw [hsymm, EuclideanSpace.norm_sq_eq, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [u, Real.norm_eq_abs, ← sq, sq_abs]
  rw [hzu_norm] at hcs_M
  have h1 : (‖u‖ ^ 2) ^ 2 ≤ (L * ‖z‖ ^ 2) * (L * ‖u‖ ^ 2) :=
    hcs_M.trans (mul_le_mul (hquad_le z) (hquad_le u)
      (by simpa using hpsd.dotProduct_mulVec_nonneg u.ofLp) (mul_nonneg hL_nn (sq_nonneg _)))
  by_cases hu0 : ‖u‖ = 0
  · have h0 : ‖u‖ ≤ L * ‖z‖ := by simpa [hu0] using mul_nonneg hL_nn (norm_nonneg z)
    exact h0
  · have hu2_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_ne_zero hu0
    have h2 : ‖u‖ ^ 2 ≤ (L * ‖z‖) ^ 2 := by nlinarith
    exact (sq_le_sq₀ (norm_nonneg u) (mul_nonneg hL_nn (norm_nonneg z))).1 h2

/-- **`l2SqResidual C d` is `λ_min(Cᵀ * C)`-strongly convex (`super-numerics.tex:8`)**. -/
theorem strongConvexOn_l2SqResidual {p n : ℕ} [NeZero n] (C : Matrix (Fin p) (Fin n) ℝ)
    (d : Fin p → ℝ) :
    StrongConvexOn Set.univ
      ((posSemidef_transpose_mul_self C).isHermitian.eigenvaluesInc ⟨0, Fintype.card_pos⟩)
      (l2SqResidual C d) := by
  have hpsd : (Cᵀ * C).PosSemidef := posSemidef_transpose_mul_self C
  have hM : (Cᵀ * C).IsHermitian := hpsd.isHermitian
  let μ : ℝ := hM.eigenvaluesInc ⟨0, Fintype.card_pos⟩
  rw [strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ
    (fun x _ ↦ hasGradientAt_iff_hasFDerivAt_innerSL.2 (hasFDerivAt_l2SqResidual C d x))]
  intro x _ y _
  rw [l2SqResidualGrad_sub]
  set z : EuclideanSpace ℝ (Fin n) := y - x
  have hinner : ⟪WithLp.toLp 2 ((Cᵀ * C) *ᵥ z.ofLp), z⟫_ℝ = z.ofLp ⬝ᵥ (Cᵀ * C) *ᵥ z.ofLp := by
    simp [PiLp.inner_apply, dotProduct]
  rw [hinner]
  by_cases hz : z = 0
  · simp [hz]
  · have hz_of : z.ofLp ≠ 0 := fun h ↦ hz (WithLp.ofLp_injective 2 h)
    have hray := (Matrix.le_rayleighQuotient_iff hz_of).1
      (hM.eigenvaluesInc_zero_le_rayleighQuotient hz_of)
    have hden : z.ofLp ⬝ᵥ z.ofLp = ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs, sq]
    simpa [μ, hden] using hray

/-- **Section 4 Assumption C verification (`super-numerics.tex:8`)**:
whenever `0 < λ_min(Cᵀ * C)`, `numericalExampleObj A C b d` is `λ_min(Cᵀ * C)`-strongly convex and
satisfies `HasSubgradQuadGrowth` with `L₁ = 6 * λ_max(Cᵀ * C)`. -/
theorem numericalExample_assumptionC {m p n : ℕ} [NeZero n]
    (A : Matrix (Fin m) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (b : Fin m → ℝ) (d : Fin p → ℝ)
    {g₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg₀_sub : ∀ x, g₀ x ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ (numericalExampleObj A C b d z : EReal)) x)
    (hμ_pos : 0 < (posSemidef_transpose_mul_self C).isHermitian.eigenvaluesInc
      ⟨0, Fintype.card_pos⟩)
    (y : EuclideanSpace ℝ (Fin n)) :
    let hM := (posSemidef_transpose_mul_self C).isHermitian
    let μ := hM.eigenvaluesInc ⟨0, Fintype.card_pos⟩
    let L := hM.eigenvaluesInc ⟨Fintype.card (Fin n) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    StrongConvexOn Set.univ μ (numericalExampleObj A C b d) ∧
      ∃ M_gap : ℝ, 0 ≤ M_gap ∧ ∀ x : EuclideanSpace ℝ (Fin n),
        HasSubgradQuadGrowthAt (Measure.dirac ())
          (fun _ : Fin 1 ↦ numericalExampleObj A C b d) (fun _ z _ ↦ g₀ z)
          (0 : EuclideanSpace ℝ (Fin n) → EReal) (fun _ ↦ 0) y 0
          (Real.sqrt (6 * (l1ResidualLipConst A : ℝ) ^ 2 + 6 * L * M_gap)) (6 * L) x := by
  dsimp only
  have hM := (posSemidef_transpose_mul_self C).isHermitian
  let μ := hM.eigenvaluesInc ⟨0, Fintype.card_pos⟩
  let L := hM.eigenvaluesInc ⟨Fintype.card (Fin n) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hsc : StrongConvexOn Set.univ μ (numericalExampleObj A C b d) := by
    refine ⟨convex_univ, fun x _ y _ a b' ha hb' hab ↦ ?_⟩
    have h1 := (convexOn_l1Residual A b).2 (mem_univ x) (mem_univ y) ha hb' hab
    have h2 := (strongConvexOn_l2SqResidual C d).2 (mem_univ x) (mem_univ y) ha hb' hab
    simp only [numericalExampleObj_def, smul_eq_mul] at h1 h2 ⊢
    linarith
  refine ⟨hsc, ?_⟩
  have hres := exists_assumptionC_of_lipschitz_add_hasLipschitzGrad_convex (σ := 0) (μ := μ)
    (f := fun _ : Fin 1 ↦ numericalExampleObj A C b d)
    (f₁ := fun _ : Fin 1 ↦ l1Residual A b) (f₂ := fun _ : Fin 1 ↦ l2SqResidual C d)
    (grad₂ := fun _ : Fin 1 ↦ l2SqResidualGrad C d) (g := fun _ z _ ↦ g₀ z)
    (r := 0) (s := fun _ ↦ 0) (y := y) (n_y := 0) hμ_pos (fun _ ↦ hsc)
    (fun _ ↦ lipschitzWith_l1Residual A b) (fun _ ↦ convexOn_l1Residual A b)
    (fun _ ↦ hasLipschitzGrad_l2SqResidual C d) (fun _ _ ↦ rfl)
    (fun x ↦ ⟨integrable_dirac eNorm_lt_top, integrable_dirac eNorm_lt_top,
      by simpa using hg₀_sub x,
      (by simp : ∫ ξ, ‖g₀ x - ∫ ξ', g₀ x ∂Measure.dirac ()‖ ^ 2 ∂Measure.dirac () ≤ 0 ^ 2)⟩)
  simpa only [zero_pow two_ne_zero, add_zero] using hres

/-- **Zero-residual specialization at `b = A *ᵥ xOpt`, `d = C *ᵥ xOpt` (`super-numerics.tex:9`)**:
when `b = A *ᵥ xOpt.ofLp` and `d = C *ᵥ xOpt.ofLp`, `xOpt` globally minimizes
`numericalExampleObj A C b d` with value `0`, and `HasSubgradQuadGrowthAt` holds with
`L₀ = √(6 * (∑ i, ‖A_i‖₂)²)` (`L₀² ≤ 8 (∑ i, ‖A_i‖₂)²`). -/
theorem numericalExample_assumptionC_zero_residual {m p n : ℕ} [NeZero n]
    (A : Matrix (Fin m) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (xOpt : EuclideanSpace ℝ (Fin n))
    {g₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg₀_sub : ∀ x, g₀ x ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ (numericalExampleObj A C (A *ᵥ xOpt.ofLp) (C *ᵥ xOpt.ofLp) z : EReal)) x)
    (x : EuclideanSpace ℝ (Fin n)) :
    let hM := (posSemidef_transpose_mul_self C).isHermitian
    let L := hM.eigenvaluesInc ⟨Fintype.card (Fin n) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    IsMinOn (numericalExampleObj A C (A *ᵥ xOpt.ofLp) (C *ᵥ xOpt.ofLp)) Set.univ xOpt ∧
      HasSubgradQuadGrowthAt (Measure.dirac ())
        (fun _ : Fin 1 ↦ numericalExampleObj A C (A *ᵥ xOpt.ofLp) (C *ᵥ xOpt.ofLp))
        (fun _ z _ ↦ g₀ z) (0 : EuclideanSpace ℝ (Fin n) → EReal) (fun _ ↦ 0) xOpt 0
        (Real.sqrt (6 * (l1ResidualLipConst A : ℝ) ^ 2)) (6 * L) x := by
  dsimp only
  let b := A *ᵥ xOpt.ofLp
  let d := C *ᵥ xOpt.ofLp
  have hmin : IsMinOn (numericalExampleObj A C b d) Set.univ xOpt := by
    intro z _
    have h0 : numericalExampleObj A C b d xOpt = 0 := by
      simp [numericalExampleObj_def, l1Residual_def, l2SqResidual_def, b, d]
    rw [h0]
    exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  refine ⟨hmin, ?_⟩
  have h0_sub : (0 : EuclideanSpace ℝ (Fin n)) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ (numericalExampleObj A C b d z : EReal)) xOpt := by
    rw [TauCeti.mem_subdifferential_coe_iff]; intro z
    have hz : numericalExampleObj A C b d xOpt ≤ numericalExampleObj A C b d z :=
      hmin (Set.mem_univ z)
    simp only [innerₗ_apply_apply, inner_zero_right, add_zero]
    exact hz
  let m0 : EuclideanSpace ℝ (Fin n) → ℝ := smoothSplitMinorant
    (l1Residual A b) (l2SqResidual C d) (l2SqResidualGrad C d) xOpt
    ((0 : EuclideanSpace ℝ (Fin n)) + 0) ((0 : EuclideanSpace ℝ (Fin n) → EReal) xOpt).toReal
  have hm0_eq : ∀ z, m0 z = l2SqResidual C d z := fun z ↦ by
    simp [m0, smoothSplitMinorant_def, l1Residual_def, l2SqResidualGrad, b, d]
  have hm0_min : IsMinOn m0 Set.univ xOpt := by
    intro z _
    change m0 xOpt ≤ m0 z
    rw [hm0_eq, hm0_eq]
    have h0 : l2SqResidual C d xOpt = 0 := by simp [l2SqResidual_def, d]
    rw [h0]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hBdd0 : BddBelow (Set.range m0) :=
    ⟨m0 xOpt, by rintro _ ⟨z, rfl⟩; exact hm0_min (Set.mem_univ z)⟩
  have hGap0 : relaxedObj (numericalExampleObj A C b d) (0 : EuclideanSpace ℝ (Fin n) → EReal)
      xOpt 0 xOpt - sInf (Set.range m0) ≤ 0 := by
    have hinf : sInf (Set.range m0) = m0 xOpt :=
      le_antisymm (csInf_le hBdd0 ⟨xOpt, rfl⟩)
        (le_csInf (Set.range_nonempty m0) (by rintro _ ⟨z, rfl⟩; exact hm0_min (Set.mem_univ z)))
    rw [hinf, relaxedObj_self]
    simp only [m0, smoothSplitMinorant_self, numericalExampleObj_def, Pi.zero_apply,
      EReal.toReal_zero, add_zero]
    linarith
  have hres := assumptionC_of_lipschitz_add_hasLipschitzGrad_convex (σ := 0) (M_gap := 0)
    (f := fun _ : Fin 1 ↦ numericalExampleObj A C b d)
    (f₁ := fun _ : Fin 1 ↦ l1Residual A b) (f₂ := fun _ : Fin 1 ↦ l2SqResidual C d)
    (grad₂ := fun _ : Fin 1 ↦ l2SqResidualGrad C d) (g := fun _ z _ ↦ g₀ z)
    (r := 0) (s := fun _ ↦ 0) (y := xOpt) (n_y := 0)
    (fun _ ↦ lipschitzWith_l1Residual A b) (fun _ ↦ convexOn_l1Residual A b)
    (fun _ ↦ hasLipschitzGrad_l2SqResidual C d) (fun _ _ ↦ rfl)
    (fun _ ↦ h0_sub) hBdd0 hGap0 (fun j ↦ Fin.elim0 j) (fun j ↦ Fin.elim0 j)
    (integrable_dirac eNorm_lt_top) (integrable_dirac eNorm_lt_top)
    (by simpa using hg₀_sub x)
    (by simp : ∫ ξ, ‖g₀ x - ∫ ξ', g₀ x ∂Measure.dirac ()‖ ^ 2 ∂Measure.dirac () ≤ 0 ^ 2)
  simpa only [zero_pow two_ne_zero, add_zero, mul_zero] using hres

/-- **Exact Section 4 constants `(8 (∑ ‖A_i‖₂)², 4 λ_max(Cᵀ C))` (`super-numerics.tex:8`)**:
at any global minimizer `xOpt` of `numericalExampleObj A C b d`, `HasSubgradQuadGrowthAt` holds
with `L₀ = √(8 * (∑ i, ‖A_i‖₂)²)` (`L₀² = 8 (∑ i, ‖A_i‖₂)²`) and `L₁ = 4 * λ_max(Cᵀ * C)`. -/
theorem numericalExample_assumptionC_sharp {m p n : ℕ} [NeZero n]
    (A : Matrix (Fin m) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (b : Fin m → ℝ) (d : Fin p → ℝ) {xOpt : EuclideanSpace ℝ (Fin n)}
    (hmin : IsMinOn (numericalExampleObj A C b d) Set.univ xOpt)
    {g₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg₀_sub : ∀ x, g₀ x ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ (numericalExampleObj A C b d z : EReal)) x)
    (x : EuclideanSpace ℝ (Fin n)) :
    let hM := (posSemidef_transpose_mul_self C).isHermitian
    let L := hM.eigenvaluesInc ⟨Fintype.card (Fin n) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    HasSubgradQuadGrowthAt (Measure.dirac ())
      (fun _ : Fin 1 ↦ numericalExampleObj A C b d) (fun _ z _ ↦ g₀ z)
      (0 : EuclideanSpace ℝ (Fin n) → EReal) (fun _ ↦ 0) xOpt 0
      (Real.sqrt (8 * (l1ResidualLipConst A : ℝ) ^ 2)) (4 * L) x := by
  dsimp only
  have hpsd := posSemidef_transpose_mul_self C
  let idxLast : Fin (Fintype.card (Fin n)) :=
    ⟨Fintype.card (Fin n) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let L : ℝ := hpsd.isHermitian.eigenvaluesInc idxLast
  have hL_nn : 0 ≤ L := hpsd.eigenvaluesInc_nonneg idxLast
  let f₁ := l1Residual A b
  let f₂ := l2SqResidual C d
  let grad₂ := l2SqResidualGrad C d
  let M : ℝ := l1ResidualLipConst A
  have hf₂_sm : TauCeti.HasLipschitzGrad L f₂ grad₂ := hasLipschitzGrad_l2SqResidual C d
  have h0_sub : (0 : EuclideanSpace ℝ (Fin n)) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ ((f₁ z + f₂ z : ℝ) : EReal)) xOpt := by
    rw [TauCeti.mem_subdifferential_coe_iff]; intro z
    have hz := hmin (Set.mem_univ z)
    dsimp only [numericalExampleObj_def] at hz
    simp only [innerₗ_apply_apply, inner_zero_right, add_zero, f₁, f₂]
    exact hz
  have hgx_norm : ‖g₀ x - grad₂ x‖ ≤ M := norm_sub_grad_le_of_lipschitzWith
    (lipschitzWith_l1Residual A b) (hf₂_sm.hasFDerivAt x) (by
      simpa only [f₁, f₂, numericalExampleObj_def] using hg₀_sub x)
  have hgopt_norm : ‖grad₂ xOpt‖ ≤ M := by
    simpa only [zero_sub, norm_neg] using norm_sub_grad_le_of_lipschitzWith
      (lipschitzWith_l1Residual A b) (hf₂_sm.hasFDerivAt xOpt) h0_sub
  let m0 := smoothSplitMinorant f₁ f₂ grad₂ xOpt 0 0
  have hm0_sm : TauCeti.HasLipschitzGrad L m0 (fun z ↦ grad₂ z + (0 - grad₂ xOpt)) :=
    hasLipschitzGrad_smoothSplitMinorant f₁ hf₂_sm xOpt 0 0
  have hm0_conv : ConvexOn ℝ Set.univ m0 := by
    have hf₂_conv : ConvexOn ℝ Set.univ f₂ :=
      strongConvexOn_zero.1 ((strongConvexOn_l2SqResidual C d).mono (hpsd.eigenvaluesInc_nonneg _))
    have haff : ConvexOn ℝ Set.univ
        (fun z : EuclideanSpace ℝ (Fin n) ↦ f₁ xOpt + ⟪0 - grad₂ xOpt, z - xOpt⟫_ℝ + 0) :=
      ⟨convex_univ, fun z _ w _ a b' ha hb' hab ↦ by
        simp only [inner_sub_right, inner_add_right, real_inner_smul_right, smul_eq_mul, add_zero]
        have h1 : (a + b') * f₁ xOpt = f₁ xOpt := by rw [hab, one_mul]
        have h2 : (a + b') * ⟪0 - grad₂ xOpt, xOpt⟫_ℝ = ⟪0 - grad₂ xOpt, xOpt⟫_ℝ := by
          rw [hab, one_mul]
        linarith⟩
    convert hf₂_conv.add haff using 1; ext z; simp [m0, smoothSplitMinorant_def]; ring
  have hm0_min : IsMinOn m0 Set.univ xOpt := by
    refine (isMinOn_iff_gradient_eq_zero_of_convexOn hm0_conv
      (fun z ↦ hasGradientAt_iff_hasFDerivAt_innerSL.2 (hm0_sm.hasFDerivAt z)) xOpt).2 ?_
    abel
  have hgrad_diff_sq : ‖grad₂ x - grad₂ xOpt‖ ^ 2 ≤ 2 * L * (m0 x - m0 xOpt) := by
    simpa only [zero_sub, ← sub_eq_add_neg] using
      hm0_sm.norm_grad_sq_le_two_mul_sub_of_isMin hm0_min x
  have hm0_le : m0 x - m0 xOpt ≤ (f₁ x + f₂ x) - (f₁ xOpt + f₂ xOpt) := by
    have hle := smoothSplitMinorant_le_of_convexOn (g_y := 0) (n_y := 0) 0 (convexOn_l1Residual A b)
      (hf₂_sm.hasFDerivAt xOpt) (by simpa only [sub_zero] using h0_sub) x
    simp only [m0, smoothSplitMinorant_self, add_zero, inner_zero_left] at hle ⊢
    linarith
  have hsplit : g₀ x = (grad₂ x - grad₂ xOpt) + ((g₀ x - grad₂ x) + grad₂ xOpt) := by abel
  have hrem_norm : ‖(g₀ x - grad₂ x) + grad₂ xOpt‖ ≤ 2 * M :=
    (norm_add_le _ _).trans (by linarith)
  have hrem_sq : ‖(g₀ x - grad₂ x) + grad₂ xOpt‖ ^ 2 ≤ 4 * M ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) hrem_norm 2).trans_eq (by ring)
  have htwo : ‖g₀ x‖ ^ 2 ≤ 2 * ‖grad₂ x - grad₂ xOpt‖ ^ 2 +
      2 * ‖(g₀ x - grad₂ x) + grad₂ xOpt‖ ^ 2 := by
    set u := grad₂ x - grad₂ xOpt
    set v := (g₀ x - grad₂ x) + grad₂ xOpt
    have huv : g₀ x = u + v := hsplit
    have hsum : ‖u + v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2
    rw [huv]
    nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
  refine ⟨by positivity, fun _ ↦ ⟨integrable_dirac eNorm_lt_top, ?_⟩,
    fun hs_ne ↦ absurd rfl hs_ne⟩
  simp only [add_zero, integral_dirac, switchGap_zero, relaxedObj_def,
    Pi.zero_apply, EReal.toReal_zero, inner_zero_left, numericalExampleObj_def]
  rw [Real.sq_sqrt (by positivity)]
  have h4L : 2 * ‖grad₂ x - grad₂ xOpt‖ ^ 2 ≤ 4 * L * ((f₁ x + f₂ x) - (f₁ xOpt + f₂ xOpt)) :=
    (mul_le_mul_of_nonneg_left (hgrad_diff_sq.trans
      (mul_le_mul_of_nonneg_left hm0_le (by positivity))) zero_le_two).trans_eq (by ring)
  linarith

/-- At `σ = 0`, `C = I + 0 • C̃ = I` has `μ = λ_min(Cᵀ C) = 1` and `L₁ = 4 λ_max(Cᵀ C) = 4`
(`super-numerics.tex:9`). -/
theorem numericalExample_sigma_zero_constants {n : ℕ} [NeZero n]
    (C_tilde : Matrix (Fin n) (Fin n) ℝ) :
    let C : Matrix (Fin n) (Fin n) ℝ := 1 + (0 : ℝ) • C_tilde
    let hM := (posSemidef_transpose_mul_self C).isHermitian
    let μ := hM.eigenvaluesInc ⟨0, Fintype.card_pos⟩
    let L := hM.eigenvaluesInc ⟨Fintype.card (Fin n) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    μ = 1 ∧ 4 * L = 4 := by
  dsimp only
  set C : Matrix (Fin n) (Fin n) ℝ := 1 + (0 : ℝ) • C_tilde
  have hM := (posSemidef_transpose_mul_self C).isHermitian
  have hCTC : Cᵀ * C = Matrix.diagonal (fun _ : Fin n ↦ (1 : ℝ)) := by
    rw [Matrix.diagonal_one]
    simp [C]
  have heig : ∀ idx : Fin (Fintype.card (Fin n)), hM.eigenvaluesInc idx = 1 := fun idx ↦ by
    have hD : (Matrix.diagonal (fun _ : Fin n ↦ (1 : ℝ))).IsHermitian := by
      rw [Matrix.diagonal_one]
      exact Matrix.isHermitian_one
    rw [hM.eigenvaluesInc_congr hCTC hD]
    simpa using hD.eigenvaluesInc_diagonal (d := fun _ : Fin n ↦ (1 : ℝ)) (fun _ _ _ ↦ le_rfl) idx
  exact ⟨heig _, by rw [heig]; norm_num⟩

/-- **Section 4 nontrivial witness (`super-numerics.tex:9`, `σ = 0`, `C = 1`, `A = 1`)**:
on `EuclideanSpace ℝ (Fin 1)` with `A = 1`, `C = 1`, `b = 0`, `d = 0`, `xOpt = 0`, `x₀ = 1`,
`λ_min(Cᵀ * C) = 1 > 0`, `λ_max(Cᵀ * C) = 1`, `HasSubgradQuadGrowth` holds with both the
zero-residual constants `(√6, 6)` and the sharp constants `(√8, 4)`, and the linear schedule
`α_k = 2 / (k + 2)` yields explicit `O(1/T)` primal–dual convergence for both `(√6, 6)` and
`(√8, 4)`. -/
theorem exists_numericalExample_witness :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let C : Matrix (Fin 1) (Fin 1) ℝ := 1
    let f : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ numericalExampleObj A C 0 0
    let g₀ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      numericalExampleSubgrad A C 0 0
    let g : Fin 1 → EuclideanSpace ℝ (Fin 1) → Unit → EuclideanSpace ℝ (Fin 1) := fun _ z _ ↦ g₀ z
    let s : EuclideanSpace ℝ (Fin 1) → Fin 1 := fun _ ↦ 0
    let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let α : ℕ → ℝ := fun k ↦ 2 / ((k : ℝ) + 2)
    let lam : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
    let ω₀ : ℕ → Unit := fun _ ↦ ()
    IsUniformlyStronglyConvex f 1 ∧
      IsConstrainedOpt f 0 0 ∧
      IsOptSubgradient f 0 0 0 ∧
      HasSubgradQuadGrowth (Measure.dirac ()) f g 0 s 0 0 (Real.sqrt 6) 6 α x₀ ∧
      HasSubgradQuadGrowth (Measure.dirac ()) f g 0 s 0 0 (Real.sqrt 8) 4 α x₀ ∧
      (∀ T : ℕ, 0 < T →
        primalGap (f 0) 0 s lam (primalIter 0 g s α x₀ ω₀) 0 0 T +
            dualGap f g 0 s lam 1 (primalIter 0 g s α x₀ ω₀)
              (primalRegSubgrad 0 g s α x₀ ω₀) ω₀ 0 T +
            (1 / 2 : ℝ) * ‖primalIter 0 g s α x₀ ω₀ T - 0‖ ^ 2 ≤
          24 / ((T : ℝ) + 1) +
            2 * blowupConst (Measure.infinitePi (fun _ : ℕ ↦ Measure.dirac ()))
              f g 0 s α lam x₀ 0 0 0 0 6 / ((T : ℝ) * ((T : ℝ) + 1))) ∧
      (∀ T : ℕ, 0 < T →
        primalGap (f 0) 0 s lam (primalIter 0 g s α x₀ ω₀) 0 0 T +
            dualGap f g 0 s lam 1 (primalIter 0 g s α x₀ ω₀)
              (primalRegSubgrad 0 g s α x₀ ω₀) ω₀ 0 T +
            (1 / 2 : ℝ) * ‖primalIter 0 g s α x₀ ω₀ T - 0‖ ^ 2 ≤
          32 / ((T : ℝ) + 1) +
            2 * blowupConst (Measure.infinitePi (fun _ : ℕ ↦ Measure.dirac ()))
              f g 0 s α lam x₀ 0 0 0 0 4 / ((T : ℝ) * ((T : ℝ) + 1))) := by
  dsimp only
  let A : Matrix (Fin 1) (Fin 1) ℝ := 1
  let C : Matrix (Fin 1) (Fin 1) ℝ := 1
  let f : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ numericalExampleObj A C 0 0
  let g₀ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    numericalExampleSubgrad A C 0 0
  let g : Fin 1 → EuclideanSpace ℝ (Fin 1) → Unit → EuclideanSpace ℝ (Fin 1) := fun _ z _ ↦ g₀ z
  let s : EuclideanSpace ℝ (Fin 1) → Fin 1 := fun _ ↦ 0
  let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let α : ℕ → ℝ := fun k ↦ 2 / ((k : ℝ) + 2)
  let lam : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
  let ω₀ : ℕ → Unit := fun _ ↦ ()
  have hsig := numericalExample_sigma_zero_constants (0 : Matrix (Fin 1) (Fin 1) ℝ)
  simp only [zero_smul, add_zero] at hsig
  have hμ_eig : (posSemidef_transpose_mul_self C).isHermitian.eigenvaluesInc
      ⟨0, Fintype.card_pos⟩ = 1 := hsig.1
  have hL_eig : (posSemidef_transpose_mul_self C).isHermitian.eigenvaluesInc
      ⟨Fintype.card (Fin 1) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ = 1 := by
    linarith [hsig.2]
  have hg₀_sub : ∀ z : EuclideanSpace ℝ (Fin 1), g₀ z ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 1)))
        (fun w ↦ (f 0 w : EReal)) z := fun z ↦ mem_subdifferential_numericalExampleObj A C 0 0 z
  have hA_lip : l1ResidualLipConst A = 1 := by
    rw [← NNReal.coe_inj]
    simp [l1ResidualLipConst, A, Finset.univ_unique, EuclideanSpace.norm_eq, Matrix.one_apply]
  have hmain := numericalExample_assumptionC A C 0 0 hg₀_sub
    (by rw [hμ_eig]; exact zero_lt_one) 0
  have hsc : IsUniformlyStronglyConvex f 1 := fun i ↦ by
    obtain rfl := Fin.eq_zero i
    convert hmain.1 using 1
    exact hμ_eig.symm
  have hopt : IsConstrainedOpt f 0 0 := ⟨fun j ↦ Fin.elim0 j, by simp, by simp, fun z _ ↦ by
    have h0 : f 0 0 = 0 := by simp [f, numericalExampleObj_def, l1Residual_def, l2SqResidual_def]
    simp only [Pi.zero_apply, add_zero, h0, EReal.coe_zero, EReal.coe_nonneg]
    exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))⟩
  have hnOpt : IsOptSubgradient f 0 0 0 :=
    ⟨(TauCeti.mem_subdifferential_iff (innerₗ _)).2 ⟨by simp, by simp, fun _ ↦ by simp⟩,
      fun z _ ↦ by
        have h0 : f 0 0 = 0 := by
          simp [f, numericalExampleObj_def, l1Residual_def, l2SqResidual_def]
        simp only [relaxedObj_def, h0, Pi.zero_apply, EReal.toReal_zero, add_zero, sub_zero,
          inner_zero_left]
        exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
          (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))⟩
  have hmin0 : IsMinOn (numericalExampleObj A C 0 0) Set.univ 0 := by
    have hzr := (numericalExample_assumptionC_zero_residual A C 0
      (by simpa [A, C, Matrix.mulVec_zero] using hg₀_sub) 0).1
    simpa [Matrix.mulVec_zero] using hzr
  have hC6 : HasSubgradQuadGrowth (Measure.dirac ()) f g 0 s 0 0 (Real.sqrt 6) 6 α x₀ :=
    fun k ξ ↦ by
      have h0 := (numericalExample_assumptionC_zero_residual A C 0
        (by simpa [A, C, Matrix.mulVec_zero] using hg₀_sub) (primalIter 0 g s α x₀ ξ k)).2
      rw [hL_eig] at h0
      refine ⟨by positivity, fun _ ↦ ⟨integrable_dirac eNorm_lt_top, ?_⟩,
        fun hne ↦ absurd (Fin.eq_zero _) hne⟩
      have h0' := h0.2.1 rfl
      simpa [f, g, s, A, C, hA_lip, Matrix.mulVec_zero] using h0'
  have hC8 : HasSubgradQuadGrowth (Measure.dirac ()) f g 0 s 0 0 (Real.sqrt 8) 4 α x₀ :=
    fun k ξ ↦ by
      have h0 := numericalExample_assumptionC_sharp A C 0 0 hmin0 hg₀_sub
        (primalIter 0 g s α x₀ ξ k)
      dsimp only at h0
      rw [hL_eig] at h0
      refine ⟨by positivity, fun _ ↦ ⟨integrable_dirac eNorm_lt_top, ?_⟩,
        fun hne ↦ absurd (Fin.eq_zero _) hne⟩
      have h0' := h0.2.1 rfl
      simpa [f, g, s, A, C, hA_lip] using h0'
  have hbdd_fn : ∀ L₁ : ℝ, BddAbove {k : ℕ | 1 < L₁ * α k} := fun L₁ ↦
    bddAbove_cutoff_of_tendsto_zero (by
      have h1 : Tendsto (fun k : ℕ ↦ (k : ℝ) + 2) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      simpa [α, div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp h1)) L₁
  refine ⟨hsc, hopt, hnOpt, hC6, hC8, fun T hT ↦ ?_, fun T hT ↦ ?_⟩
  · have hrate := primalDual_rate_linear_unconstrained_det (f := f) (g := g)
      (r := (0 : EuclideanSpace ℝ (Fin 1) → EReal)) (s := s) (μ := 1)
      (x₀ := x₀) (xOpt := 0) (nOpt := 0) (xSL := 0) (nSL := 0) (L₀ := Real.sqrt 6) (L₁ := 6)
      ω₀ (isProper_zero_ereal_euclid 1) (convex_epigraph_zero_ereal_euclid 1)
      lowerSemicontinuous_const zero_lt_one hsc (isSwitchingMap_zero f s)
      (fun _ _ _ _ ↦ rfl) (fun i x ↦ by rw [Fin.eq_zero i]; exact hg₀_sub x)
      hopt hnOpt (by simpa [α] using hC6) (by simpa [α] using hbdd_fn 6) hT
    have hα_eq : (fun k : ℕ ↦ (2 : ℝ) / (1 * ((k : ℝ) + 2))) = α := funext fun k ↦ by simp [α]
    dsimp only at hrate
    rw [hα_eq] at hrate
    refine hrate.trans_eq ?_
    have hsq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    dsimp only [f, g, s, α, lam]
    rw [hsq]
    ring
  · have hrate := primalDual_rate_linear_unconstrained_det (f := f) (g := g)
      (r := (0 : EuclideanSpace ℝ (Fin 1) → EReal)) (s := s) (μ := 1)
      (x₀ := x₀) (xOpt := 0) (nOpt := 0) (xSL := 0) (nSL := 0) (L₀ := Real.sqrt 8) (L₁ := 4)
      ω₀ (isProper_zero_ereal_euclid 1) (convex_epigraph_zero_ereal_euclid 1)
      lowerSemicontinuous_const zero_lt_one hsc (isSwitchingMap_zero f s)
      (fun _ _ _ _ ↦ rfl) (fun i x ↦ by rw [Fin.eq_zero i]; exact hg₀_sub x)
      hopt hnOpt (by simpa [α] using hC8) (by simpa [α] using hbdd_fn 4) hT
    have hα_eq : (fun k : ℕ ↦ (2 : ℝ) / (1 * ((k : ℝ) + 2))) = α := funext fun k ↦ by simp [α]
    dsimp only at hrate
    rw [hα_eq] at hrate
    refine hrate.trans_eq ?_
    have hsq : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
    dsimp only [f, g, s, α, lam]
    rw [hsq]
    ring

end NumericalModel

end Papers.arxiv_2305_17323
end
end
