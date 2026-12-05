module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuaiyu Zhou, Yiheng Wei, Jinde Cao, Yang
   Liu, "Multi/Single-stage structured zero-gradient-sum approach for prescribed-time
   optimization", arXiv:2310.18915, https://arxiv.org/abs/2310.18915. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
public import PaperLib.Optimization.FirstOrder.ConvexGradient
public import PaperLib.Optimization.SecondOrder.SecondOrderStationarity
public import PaperLib.Optimization.FirstOrder.StrongSmooth
public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2310_18915.WeightedGraph

import PaperLib.Analysis.Convex.LegendreHessian
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.Hessian

/-!
# Convex Analysis and Problem Formulation for `arxiv-2310.18915`

This module formalizes Subsections II-C and II-D (`\label{lem3}`, `\eqref{problem1}`,
`\eqref{problem2}`) of Zhou, Wei, Cao, and Liu,
"Multi/Single-stage structured zero-gradient-sum approach for prescribed-time optimization"
(`arXiv:2310.18915v1`), under standard Lean axioms.

## Main declarations

- **Subsection II-C (Convex analysis & Hessian invertibility)**:
  - `isHermitian_hessianMatrix`, `dotProduct_hessianMatrix_mulVec`,
    `hessianMatrix_sub_smul_posSemidef_iff`, `smul_sub_hessianMatrix_posSemidef_iff`
    (on canonical `Optimization.hessianMatrix` from
    `PaperLib.Optimization.NonlinearProgramming.SecondOrder`).
  - Lemma 5: `strongConvexOn_tfae_of_contDiff`, `bregman_le_of_hessian_le`,
    `inner_grad_sub_le_of_hessian_le`, `hasLipschitzGrad_of_hessian_bounds`.
  - Global Hessian invertibility and `C^1` inverse gradient: `hessianInv`, `invGradient`,
    `gradient_bijective`, `hasFDerivAt_invGradient`, `contDiff_invGradient`.
- **Subsection II-D (Problem formulation & standing assumptions)**:
  - `globalObjective`, `distributedObjective`, `isMinOn_globalObjective_iff_distributedObjective`.
  - `LocalObjectiveAssumptions`, `localObjectiveAssumptions_of_hessian_bounds`,
    `existsUnique_globalMinimizer`, `globalMinimizer`, `globalMinimizer_spec`.
  - `bregmanSum`, quadratic sandwich bounds, and `hasDerivWithinAt_bregmanSum`.

## Source correspondence

- Subsection II-C: `Optimization.hessianMatrix`, `strongConvexOn_tfae_of_contDiff`,
  `bregman_le_of_hessian_le`, `inner_grad_sub_le_of_hessian_le`, `hessianInv`, `invGradient`.
- Subsection II-D (`\eqref{problem1}`, `\eqref{problem2}`):
  `globalObjective`, `distributedObjective`, `isMinOn_globalObjective_iff_distributedObjective`,
  `LocalObjectiveAssumptions`, `globalMinimizer`, `bregmanSum`.
-/

@[expose] public section

open Filter Set Topology PaperLib.Optimization.FirstOrder
open scoped Matrix InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2310_18915

section ConvexAnalysis

variable {n : ℕ}

/-- Hermitian property of `Optimization.hessianMatrix f x` for `C²` functions. -/
theorem isHermitian_hessianMatrix {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f x) : (Optimization.hessianMatrix f x).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (Optimization.hessianMatrix_isSymm hf)

/-- Quadratic form identity connecting `Optimization.hessianMatrix f x` and
`TauCeti.hessianOperator f x`. -/
theorem dotProduct_hessianMatrix_mulVec (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x v : EuclideanSpace ℝ (Fin n)) :
    (⇑v) ⬝ᵥ (Optimization.hessianMatrix f x *ᵥ ⇑v) = ⟪TauCeti.hessianOperator f x v, v⟫_ℝ :=
  (Optimization.fderiv_fderiv_eq_dotProduct_mulVec f x v v).symm.trans
    (TauCeti.inner_hessianOperator_left f x v v).symm

/-- Loewner lower bound equivalence `∇²f(x) ≥ γ I_n` between `Optimization.hessianMatrix` and
`TauCeti.hessianOperator`. -/
theorem hessianMatrix_sub_smul_posSemidef_iff {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f x) (γ : ℝ) :
    (Optimization.hessianMatrix f x - γ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef ↔
      ∀ v : EuclideanSpace ℝ (Fin n), γ * ‖v‖ ^ 2 ≤ ⟪TauCeti.hessianOperator f x v, v⟫_ℝ := by
  have hH :
      (Optimization.hessianMatrix f x - γ • (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    ext i j
    simp only [Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      eq_comm]
    rw [(Optimization.hessianMatrix_isSymm hf).apply i j]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨_, hquad⟩ v
    have hq := hquad ⇑v
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] at hq
    rw [dotProduct_hessianMatrix_mulVec] at hq
    have hvv : (⇑v : Fin n → ℝ) ⬝ᵥ ⇑v = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [dotProduct, sq, Real.norm_eq_abs]
    change γ * (⇑v : Fin n → ℝ) ⬝ᵥ ⇑v ≤ ⟪TauCeti.hessianOperator f x v, v⟫_ℝ at hq
    rw [hvv] at hq
    exact hq
  · intro h
    refine ⟨hH, fun u ↦ ?_⟩
    let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 u
    have hw := h w
    have hww : u ⬝ᵥ u = ‖w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [w, dotProduct, sq, Real.norm_eq_abs]
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg]
    have hdot :
        u ⬝ᵥ (Optimization.hessianMatrix f x *ᵥ u) = ⟪TauCeti.hessianOperator f x w, w⟫_ℝ :=
      dotProduct_hessianMatrix_mulVec f x w
    change γ * (u ⬝ᵥ u) ≤ u ⬝ᵥ (Optimization.hessianMatrix f x *ᵥ u)
    rw [hww, hdot]
    exact hw

/-- Loewner upper bound equivalence `∇²f(x) ≤ Γ I_n` between `Optimization.hessianMatrix` and
`TauCeti.hessianOperator`. -/
theorem smul_sub_hessianMatrix_posSemidef_iff {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f x) (Γ : ℝ) :
    (Γ • (1 : Matrix (Fin n) (Fin n) ℝ) - Optimization.hessianMatrix f x).PosSemidef ↔
      ∀ v : EuclideanSpace ℝ (Fin n), ⟪TauCeti.hessianOperator f x v, v⟫_ℝ ≤ Γ * ‖v‖ ^ 2 := by
  have hH :
      (Γ • (1 : Matrix (Fin n) (Fin n) ℝ) - Optimization.hessianMatrix f x).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    ext i j
    simp only [Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      eq_comm]
    rw [(Optimization.hessianMatrix_isSymm hf).apply i j]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨_, hquad⟩ v
    have hq := hquad ⇑v
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] at hq
    rw [dotProduct_hessianMatrix_mulVec] at hq
    have hvv : (⇑v : Fin n → ℝ) ⬝ᵥ ⇑v = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [dotProduct, sq, Real.norm_eq_abs]
    change ⟪TauCeti.hessianOperator f x v, v⟫_ℝ ≤ Γ * ((⇑v : Fin n → ℝ) ⬝ᵥ ⇑v) at hq
    rw [hvv] at hq
    exact hq
  · intro h
    refine ⟨hH, fun u ↦ ?_⟩
    let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 u
    have hw := h w
    have hww : u ⬝ᵥ u = ‖w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [w, dotProduct, sq, Real.norm_eq_abs]
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg]
    have hdot :
        u ⬝ᵥ (Optimization.hessianMatrix f x *ᵥ u) = ⟪TauCeti.hessianOperator f x w, w⟫_ℝ :=
      dotProduct_hessianMatrix_mulVec f x w
    change u ⬝ᵥ (Optimization.hessianMatrix f x *ᵥ u) ≤ Γ * (u ⬝ᵥ u)
    rw [hww, hdot]
    exact hw

/-- Four-way equivalence for a `C²` function `f` and `γ : ℝ`: `γ`-strong convexity, Bregman
quadratic lower bound, `γ`-strong gradient monotonicity, and Hessian lower bound
`γ ‖v‖² ≤ ⟪∇²f(x) v, v⟫`. -/
theorem strongConvexOn_tfae_of_contDiff {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (γ : ℝ) :
    List.TFAE [
      StrongConvexOn univ γ f,
      ∀ x₁ x₂, (γ / 2) * ‖x₁ - x₂‖ ^ 2 ≤ f x₁ - f x₂ - ⟪gradient f x₂, x₁ - x₂⟫_ℝ,
      ∀ x₁ x₂, γ * ‖x₁ - x₂‖ ^ 2 ≤ ⟪gradient f x₁ - gradient f x₂, x₁ - x₂⟫_ℝ,
      ∀ x₁ v, γ * ‖v‖ ^ 2 ≤ ⟪TauCeti.hessianOperator f x₁ v, v⟫_ℝ] := by
  have hg : ∀ x, HasGradientAt f (gradient f x) x := fun x ↦
    ((hf.differentiable (by norm_num)) x).hasGradientAt
  tfae_have 1 ↔ 2 := by
    rw [strongConvexOn_iff_tangent_le_of_hasGradientAt convex_univ fun x _ ↦ hg x]
    simp only [mem_univ, forall_true_left]
    constructor <;> intro h x₁ x₂ <;> linarith [h x₂ x₁]
  tfae_have 1 ↔ 3 := by
    rw [strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ fun x _ ↦ hg x]
    simp only [mem_univ, forall_true_left]
    exact ⟨fun h x₁ x₂ ↦ h x₂ x₁, fun h x₁ x₂ ↦ h x₂ x₁⟩
  tfae_have 3 → 4 := by
    intro h x₁ v
    let φ : ℝ → ℝ := fun t ↦ ⟪gradient f (x₁ + t • v), v⟫_ℝ
    have hpath : HasDerivAt (fun t : ℝ ↦ x₁ + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x₁
    have hgc : HasDerivAt (fun t : ℝ ↦ gradient f (x₁ + t • v))
        (TauCeti.hessianOperator f x₁ v) 0 := by
      have hf0 : ContDiffAt ℝ 2 f (x₁ + (0 : ℝ) • v) := by
        simpa only [zero_smul, add_zero] using hf.contDiffAt (x := x₁)
      simpa only [zero_smul, add_zero] using hf0.hasDerivAt_gradient_comp hpath
    have hφ : HasDerivAt φ ⟪TauCeti.hessianOperator f x₁ v, v⟫_ℝ 0 :=
      (hgc.inner ℝ (hasDerivAt_const 0 v)).congr_deriv (by simp)
    have hslope : ∀ᶠ t : ℝ in 𝓝[>] 0, γ * ‖v‖ ^ 2 ≤ slope φ 0 t := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hm := h (x₁ + t • v) x₁
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le, mul_pow,
        real_inner_smul_right, inner_sub_left] at hm
      have hd : γ * t * ‖v‖ ^ 2 ≤ φ t - φ 0 := by
        dsimp [φ]
        rw [zero_smul, add_zero]
        nlinarith
      rw [slope_def_field, sub_zero, le_div_iff₀ ht]
      linarith
    have hlim := (hasDerivAt_iff_tendsto_slope.mp hφ).mono_left
      (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt (mem_Ioi.mp ht))
    exact ge_of_tendsto hlim hslope
  tfae_have 4 → 3 := by
    intro h x₁ x₂
    let g : ℝ → ℝ := fun t ↦ ⟪gradient f (x₂ + t • (x₁ - x₂)), x₁ - x₂⟫_ℝ
    let ψ : ℝ → ℝ := fun t ↦ g t - γ * t * ‖x₁ - x₂‖ ^ 2
    have hψ : ∀ t : ℝ, HasDerivAt ψ
        (⟪TauCeti.hessianOperator f (x₂ + t • (x₁ - x₂)) (x₁ - x₂), x₁ - x₂⟫_ℝ -
          γ * ‖x₁ - x₂‖ ^ 2) t := fun t ↦ by
      have hpath : HasDerivAt (fun s : ℝ ↦ x₂ + s • (x₁ - x₂)) (x₁ - x₂) t := by
        simpa using ((hasDerivAt_id t).smul_const (x₁ - x₂)).const_add x₂
      have hgc := (hf.contDiffAt (x := x₂ + t • (x₁ - x₂))).hasDerivAt_gradient_comp hpath
      have hg_d : HasDerivAt g
          ⟪TauCeti.hessianOperator f (x₂ + t • (x₁ - x₂)) (x₁ - x₂), x₁ - x₂⟫_ℝ t :=
        (hgc.inner ℝ (hasDerivAt_const t (x₁ - x₂))).congr_deriv (by simp)
      have hlin : HasDerivAt (fun s : ℝ ↦ γ * s * ‖x₁ - x₂‖ ^ 2) (γ * ‖x₁ - x₂‖ ^ 2) t :=
        (((hasDerivAt_id t).const_mul γ).mul_const (‖x₁ - x₂‖ ^ 2)).congr_deriv (by ring)
      exact hg_d.sub hlin
    have hmono : MonotoneOn ψ (Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (fun t _ ↦ (hψ t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (hψ t).differentiableAt.differentiableWithinAt)
        fun t _ ↦ ?_
      rw [(hψ t).deriv]
      linarith [h (x₂ + t • (x₁ - x₂)) (x₁ - x₂)]
    have h01 := hmono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
    simp only [ψ, g, zero_smul, add_zero, mul_zero, one_smul, add_sub_cancel, mul_one] at h01
    rw [inner_sub_left]
    linarith
  tfae_finish

/-- Matrix Loewner characterization of the Hessian lower-bound condition. -/
theorem hessian_lower_bound_iff_posSemidef {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (γ : ℝ) :
    (∀ x₁ v, γ * ‖v‖ ^ 2 ≤ ⟪TauCeti.hessianOperator f x₁ v, v⟫_ℝ) ↔
      ∀ x₁, (Optimization.hessianMatrix f x₁ - γ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
  forall_congr' fun x₁ ↦ (hessianMatrix_sub_smul_posSemidef_iff (hf.contDiffAt (x := x₁)) γ).symm

/-- Hessian upper bound implies Bregman quadratic upper bound: if `f` is `C²` and
`⟪∇²f(x) v, v⟫ ≤ Γ ‖v‖²`, then `f(x₁) - f(x₂) - ⟪∇f(x₂), x₁ - x₂⟫ ≤ (Γ / 2) ‖x₁ - x₂‖²`. -/
theorem bregman_le_of_hessian_le {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f) {Γ : ℝ}
    (hΓ : ∀ x v, ⟪TauCeti.hessianOperator f x v, v⟫_ℝ ≤ Γ * ‖v‖ ^ 2)
    (x₁ x₂ : EuclideanSpace ℝ (Fin n)) :
    f x₁ - f x₂ - ⟪gradient f x₂, x₁ - x₂⟫_ℝ ≤ (Γ / 2) * ‖x₁ - x₂‖ ^ 2 := by
  have hneg : ∀ x v, (-Γ) * ‖v‖ ^ 2 ≤ ⟪TauCeti.hessianOperator (-f) x v, v⟫_ℝ := fun x v ↦ by
    rw [PaperLib.Optimization.hessianOperator_neg, neg_apply, inner_neg_left]
    linarith [hΓ x v]
  have htfae := (strongConvexOn_tfae_of_contDiff hf.neg (-Γ)).out 4 2
  have h := htfae.mp hneg x₁ x₂
  change (-Γ / 2) * ‖x₁ - x₂‖ ^ 2 ≤ (-f) x₁ - (-f) x₂ - ⟪gradient (-f) x₂, x₁ - x₂⟫_ℝ at h
  rw [Pi.neg_apply, Pi.neg_apply, TauCeti.gradient_neg, inner_neg_left] at h
  linarith

/-- Hessian upper bound implies gradient monotonicity upper bound:
`⟪∇f(x₁) - ∇f(x₂), x₁ - x₂⟫ ≤ Γ ‖x₁ - x₂‖²`. -/
theorem inner_grad_sub_le_of_hessian_le {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    {Γ : ℝ} (hΓ : ∀ x v, ⟪TauCeti.hessianOperator f x v, v⟫_ℝ ≤ Γ * ‖v‖ ^ 2)
    (x₁ x₂ : EuclideanSpace ℝ (Fin n)) :
    ⟪gradient f x₁ - gradient f x₂, x₁ - x₂⟫_ℝ ≤ Γ * ‖x₁ - x₂‖ ^ 2 := by
  have hneg : ∀ x v, (-Γ) * ‖v‖ ^ 2 ≤ ⟪TauCeti.hessianOperator (-f) x v, v⟫_ℝ := fun x v ↦ by
    rw [PaperLib.Optimization.hessianOperator_neg, neg_apply, inner_neg_left]
    linarith [hΓ x v]
  have htfae := (strongConvexOn_tfae_of_contDiff hf.neg (-Γ)).out 4 3
  have h := htfae.mp hneg x₁ x₂
  have hgn : gradient (-f) x₁ - gradient (-f) x₂ = -(gradient f x₁ - gradient f x₂) := by
    simp [TauCeti.gradient_neg]; abel
  change (-Γ) * ‖x₁ - x₂‖ ^ 2 ≤ ⟪gradient (-f) x₁ - gradient (-f) x₂, x₁ - x₂⟫_ℝ at h
  rw [hgn, inner_neg_left] at h
  linarith

/-- Operator norm bound for a self-adjoint Hessian operator via quadratic-form sandwich. -/
theorem norm_hessianOperator_le_of_bounds {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f x) {Γ : ℝ} (hΓ : 0 ≤ Γ)
    (hbound : ∀ v, |⟪TauCeti.hessianOperator f x v, v⟫_ℝ| ≤ Γ * ‖v‖ ^ 2) :
    ‖TauCeti.hessianOperator f x‖ ≤ Γ := by
  let T := TauCeti.hessianOperator f x
  have hsym : (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).IsSymmetric :=
    hf.isSelfAdjoint_hessianOperator.isSymmetric
  refine ContinuousLinearMap.opNorm_le_bound T hΓ fun u ↦ ?_
  by_cases hu : T u = 0
  · rw [hu, norm_zero]; positivity
  · have hTu_pos : 0 < ‖T u‖ := norm_pos_iff.mpr hu
    have hu_pos : 0 < ‖u‖ := by
      by_contra h0
      have hu0 : u = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp h0) (norm_nonneg _))
      rw [hu0, map_zero] at hu; exact hu rfl
    let w : EuclideanSpace ℝ (Fin n) := (‖u‖ / ‖T u‖) • T u
    have hw_norm : ‖w‖ = ‖u‖ := by
      simp [w, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ ‖u‖ / ‖T u‖),
        div_mul_cancel₀ _ hTu_pos.ne']
    have hpol : 4 * ⟪T u, w⟫_ℝ = ⟪T (u + w), u + w⟫_ℝ - ⟪T (u - w), u - w⟫_ℝ := by
      have hwu : ⟪T w, u⟫_ℝ = ⟪T u, w⟫_ℝ := by
        calc ⟪T w, u⟫_ℝ = ⟪w, T u⟫_ℝ := hsym w u
          _ = ⟪T u, w⟫_ℝ := real_inner_comm _ _
      simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
        inner_sub_right, hwu]
      ring
    have hinner : ⟪T u, w⟫_ℝ = ‖T u‖ * ‖u‖ := by
      simp only [w, inner_smul_right, real_inner_self_eq_norm_sq, sq]
      field_simp [hTu_pos.ne']
    have hpara : ‖u + w‖ ^ 2 + ‖u - w‖ ^ 2 = 2 * (‖u‖ ^ 2 + ‖w‖ ^ 2) :=
      parallelogram_law_with_norm ℝ u w
    have h4 : 4 * (‖T u‖ * ‖u‖) ≤ Γ * (‖u + w‖ ^ 2 + ‖u - w‖ ^ 2) := by
      have h1 := (abs_le.mp (hbound (u + w))).2
      have h2 := (abs_le.mp (hbound (u - w))).1
      nlinarith
    rw [hpara, hw_norm] at h4
    have hle : 4 * ‖u‖ * ‖T u‖ ≤ 4 * ‖u‖ * (Γ * ‖u‖) := by linarith
    exact le_of_mul_le_mul_left hle (by positivity)

/-- Two-sided Hessian bounds `0 ≤ ⟪∇²f(x) v, v⟫ ≤ Γ ‖v‖²` on a `C²` function imply global
`Γ`-Lipschitzness of `gradient f` (`TauCeti.HasLipschitzGrad Γ f (gradient f)`). -/
theorem hasLipschitzGrad_of_hessian_bounds {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    {Γ : ℝ} (hΓ : 0 ≤ Γ)
    (hlo : ∀ x v, 0 ≤ ⟪TauCeti.hessianOperator f x v, v⟫_ℝ)
    (hhi : ∀ x v, ⟪TauCeti.hessianOperator f x v, v⟫_ℝ ≤ Γ * ‖v‖ ^ 2) :
    TauCeti.HasLipschitzGrad Γ f (gradient f) := by
  rw [PaperLib.Optimization.hasLipschitzGrad_gradient_iff]
  refine ⟨hΓ, hf.differentiable (by norm_num), fun x y ↦ ?_⟩
  have hnorm_deriv : ∀ z ∈ (univ : Set (EuclideanSpace ℝ (Fin n))),
      ‖fderiv ℝ (gradient f) z‖ ≤ Γ := fun z _ ↦ by
    rw [TauCeti.fderiv_gradient]
    exact norm_hessianOperator_le_of_bounds (hf.contDiffAt (x := z)) hΓ fun v ↦
      abs_le.mpr ⟨by linarith [hlo z v, mul_nonneg hΓ (sq_nonneg ‖v‖)], hhi z v⟩
  have hdiff : DifferentiableOn ℝ (gradient f) univ :=
    (hf.gradient_right (m := 1) le_rfl).differentiable (by norm_num) |>.differentiableOn
  exact convex_univ.norm_image_sub_le_of_norm_fderivWithin_le hdiff
    (fun z hz ↦ by simpa [fderivWithin_univ] using hnorm_deriv z hz) (mem_univ y) (mem_univ x)

/-- Inverse of the Hessian operator `TauCeti.hessianOperator f x` as a continuous linear map. -/
noncomputable def hessianInv (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (TauCeti.hessianOperator f x).inverse

/-- Definitional unfolding of `hessianInv`. -/
lemma hessianInv_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    hessianInv f x = (TauCeti.hessianOperator f x).inverse := rfl

/-- Under `γ ‖v‖² ≤ ⟪∇²f(x) v, v⟫` (`0 < γ`), `TauCeti.hessianOperator f x` is invertible. -/
theorem isInvertible_hessianOperator_of_pos {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {γ : ℝ} (hγ : 0 < γ)
    (hhess : ∀ v, γ * ‖v‖ ^ 2 ≤ ⟪TauCeti.hessianOperator f x v, v⟫_ℝ) :
    (TauCeti.hessianOperator f x).IsInvertible :=
  ⟨TauCeti.continuousLinearEquivOfCoercive hγ hhess,
    TauCeti.coe_continuousLinearEquivOfCoercive hγ hhess⟩

/-- Left inverse identity `hessianInv f x ∘L hessianOperator f x = id`. -/
theorem hessianInv_comp_hessianOperator {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {γ : ℝ} (hγ : 0 < γ)
    (hhess : ∀ v, γ * ‖v‖ ^ 2 ≤ ⟪TauCeti.hessianOperator f x v, v⟫_ℝ) :
    hessianInv f x ∘L TauCeti.hessianOperator f x =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
  obtain ⟨e, he⟩ := isInvertible_hessianOperator_of_pos hγ hhess
  rw [hessianInv_def, ← he, ContinuousLinearMap.inverse_equiv]
  ext v; simp

/-- Right inverse identity `hessianOperator f x ∘L hessianInv f x = id`. -/
theorem hessianOperator_comp_hessianInv {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {γ : ℝ} (hγ : 0 < γ)
    (hhess : ∀ v, γ * ‖v‖ ^ 2 ≤ ⟪TauCeti.hessianOperator f x v, v⟫_ℝ) :
    TauCeti.hessianOperator f x ∘L hessianInv f x =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
  obtain ⟨e, he⟩ := isInvertible_hessianOperator_of_pos hγ hhess
  rw [hessianInv_def, ← he, ContinuousLinearMap.inverse_equiv]
  ext v; simp

theorem hessianInv_hessianOperator_apply {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {γ : ℝ} (hγ : 0 < γ)
    (hhess : ∀ v, γ * ‖v‖ ^ 2 ≤ ⟪TauCeti.hessianOperator f x v, v⟫_ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    hessianInv f x (TauCeti.hessianOperator f x v) = v :=
  DFunLike.congr_fun (hessianInv_comp_hessianOperator hγ hhess) v

theorem hessianOperator_hessianInv_apply {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {γ : ℝ} (hγ : 0 < γ)
    (hhess : ∀ v, γ * ‖v‖ ^ 2 ≤ ⟪TauCeti.hessianOperator f x v, v⟫_ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    TauCeti.hessianOperator f x (hessianInv f x v) = v :=
  DFunLike.congr_fun (hessianOperator_comp_hessianInv hγ hhess) v

/-- Uniform operator-norm bound `‖hessianInv f x‖ ≤ γ⁻¹` under `γ ‖v‖² ≤ ⟪∇²f(x) v, v⟫`. -/
theorem norm_hessianInv_le {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {γ : ℝ} (hγ : 0 < γ)
    (hhess : ∀ v, γ * ‖v‖ ^ 2 ≤ ⟪TauCeti.hessianOperator f x v, v⟫_ℝ) :
    ‖hessianInv f x‖ ≤ γ⁻¹ := by
  rw [hessianInv_def, ← TauCeti.coe_continuousLinearEquivOfCoercive hγ hhess,
    ContinuousLinearMap.inverse_equiv]
  exact TauCeti.norm_symm_continuousLinearEquivOfCoercive_le hγ hhess

/-- Continuity of `x ↦ hessianInv f x` when `f` is `C²` and uniformly strongly convex. -/
theorem continuous_hessianInv {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    {γ : ℝ} (hγ : 0 < γ)
    (hhess : ∀ x v, γ * ‖v‖ ^ 2 ≤ ⟪TauCeti.hessianOperator f x v, v⟫_ℝ) :
    Continuous (hessianInv f) := by
  have hcont_H : Continuous (TauCeti.hessianOperator f) :=
    (hf.contDiff_hessianOperator (m := 0) (by norm_num)).continuous
  rw [continuous_iff_continuousAt]
  intro x
  have hinv := isInvertible_hessianOperator_of_pos hγ (hhess x)
  exact (hinv.contDiffAt_map_inverse (𝕜 := ℝ) (n := 0)).continuousAt.comp (hcont_H.continuousAt)

/-- Global inverse of `gradient f` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def invGradient (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  Function.invFun (gradient f) y

/-- Definitional unfolding of `invGradient`. -/
lemma invGradient_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    invGradient f y = Function.invFun (gradient f) y := rfl

/-- Global bijectivity of `gradient f` for a `C²` uniformly strongly convex function. -/
theorem gradient_bijective {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    {γ : ℝ} (hγ : 0 < γ)
    (hhess : ∀ x v, γ * ‖v‖ ^ 2 ≤ ⟪TauCeti.hessianOperator f x v, v⟫_ℝ) :
    Function.Bijective (gradient f) := by
  have hsc : StrongConvexOn univ γ f :=
    ((strongConvexOn_tfae_of_contDiff hf γ).out 4 1).mp hhess
  have hmono : ∀ x₁ x₂, γ * ‖x₁ - x₂‖ ^ 2 ≤ ⟪gradient f x₁ - gradient f x₂, x₁ - x₂⟫_ℝ :=
    ((strongConvexOn_tfae_of_contDiff hf γ).out 4 3).mp hhess
  constructor
  · intro x₁ x₂ hx
    have hle := hmono x₁ x₂
    rw [hx, sub_self, inner_zero_left] at hle
    have hnv : ‖x₁ - x₂‖ ^ 2 ≤ 0 := by nlinarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnv (sq_nonneg _))))
  · intro y
    let fy : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ f x - ⟪y, x⟫_ℝ
    have hfy_sc : StrongConvexOn univ γ fy := by
      refine ⟨convex_univ, fun a _ b _ s t hs ht hst ↦ ?_⟩
      have h1 := hsc.2 (mem_univ a) (mem_univ b) hs ht hst
      simp only [fy, smul_eq_mul] at h1 ⊢
      have hlin : ⟪y, s • a + t • b⟫_ℝ = s * ⟪y, a⟫_ℝ + t * ⟪y, b⟫_ℝ := by
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      linarith
    obtain ⟨x, hx_min, _⟩ := existsUnique_isMinOn_of_strongConvexOn hγ hfy_sc
    have hfy_grad : ∀ z, HasGradientAt fy (gradient f z - y) z := fun z ↦ by
      have hf' := (((hf.differentiable (by norm_num)) z).hasGradientAt).hasFDerivAt
      have hlin : HasFDerivAt (fun w ↦ ⟪y, w⟫_ℝ) (innerSL ℝ y) z :=
        (innerSL ℝ y).hasFDerivAt
      rw [hasGradientAt_iff_hasFDerivAt_innerSL]
      exact (hf'.sub hlin).congr_fderiv (by ext v; simp)
    have h0 := (isMinOn_iff_gradient_eq_zero_of_convexOn
      (hfy_sc.convexOn (fun r ↦ mul_nonneg (div_nonneg hγ.le zero_le_two) (sq_nonneg r)))
      hfy_grad x).mp hx_min
    exact ⟨x, sub_eq_zero.mp h0⟩

theorem gradient_invGradient {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    {γ : ℝ} (hγ : 0 < γ)
    (hhess : ∀ x v, γ * ‖v‖ ^ 2 ≤ ⟪TauCeti.hessianOperator f x v, v⟫_ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    gradient f (invGradient f y) = y :=
  Function.invFun_eq ((gradient_bijective hf hγ hhess).2 y)

theorem invGradient_gradient {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    {γ : ℝ} (hγ : 0 < γ)
    (hhess : ∀ x v, γ * ‖v‖ ^ 2 ≤ ⟪TauCeti.hessianOperator f x v, v⟫_ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    invGradient f (gradient f x) = x :=
  Function.leftInverse_invFun (gradient_bijective hf hγ hhess).1 x

/-- Global `γ⁻¹`-Lipschitz bound for `invGradient f`. -/
theorem norm_invGradient_sub_le {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    {γ : ℝ} (hγ : 0 < γ)
    (hhess : ∀ x v, γ * ‖v‖ ^ 2 ≤ ⟪TauCeti.hessianOperator f x v, v⟫_ℝ)
    (y₁ y₂ : EuclideanSpace ℝ (Fin n)) :
    ‖invGradient f y₁ - invGradient f y₂‖ ≤ γ⁻¹ * ‖y₁ - y₂‖ := by
  have hmono : ∀ x₁ x₂, γ * ‖x₁ - x₂‖ ^ 2 ≤ ⟪gradient f x₁ - gradient f x₂, x₁ - x₂⟫_ℝ :=
    ((strongConvexOn_tfae_of_contDiff hf γ).out 4 3).mp hhess
  have hmono' := hmono (invGradient f y₁) (invGradient f y₂)
  rw [gradient_invGradient hf hγ hhess y₁, gradient_invGradient hf hγ hhess y₂] at hmono'
  by_cases h0 : invGradient f y₁ - invGradient f y₂ = 0
  · rw [h0, norm_zero]; positivity
  · have hpos : 0 < ‖invGradient f y₁ - invGradient f y₂‖ := norm_pos_iff.mpr h0
    have hcs := hmono'.trans (real_inner_le_norm (y₁ - y₂) (invGradient f y₁ - invGradient f y₂))
    have hmul : γ * ‖invGradient f y₁ - invGradient f y₂‖ ≤ ‖y₁ - y₂‖ :=
      le_of_mul_le_mul_right (by nlinarith) hpos
    calc ‖invGradient f y₁ - invGradient f y₂‖
          = γ⁻¹ * (γ * ‖invGradient f y₁ - invGradient f y₂‖) := by field_simp [hγ.ne']
      _ ≤ γ⁻¹ * ‖y₁ - y₂‖ := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hγ.le)

/-- `invGradient f` is Fréchet differentiable everywhere with derivative
`hessianInv f (invGradient f y)`. -/
theorem hasFDerivAt_invGradient {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    {γ : ℝ} (hγ : 0 < γ)
    (hhess : ∀ x v, γ * ‖v‖ ^ 2 ≤ ⟪TauCeti.hessianOperator f x v, v⟫_ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (invGradient f) (hessianInv f (invGradient f y)) y := by
  set x := invGradient f y
  obtain ⟨e, he⟩ := isInvertible_hessianOperator_of_pos hγ (hhess x)
  have hgrad : HasFDerivAt (gradient f) (e : EuclideanSpace ℝ (Fin n) →L[ℝ] _) x := by
    rw [he]
    exact (hf.contDiffAt (x := x)).hasFDerivAt_gradient
  have hcont : ContinuousAt (invGradient f) y := by
    have hlip : LipschitzWith (Real.toNNReal γ⁻¹) (invGradient f) :=
      LipschitzWith.of_dist_le_mul fun a b ↦ by
        simpa [dist_eq_norm, Real.coe_toNNReal γ⁻¹ (inv_nonneg.mpr hγ.le)] using
          norm_invGradient_sub_le hf hγ hhess a b
    exact hlip.continuous.continuousAt
  have hleft : ∀ᶠ z in 𝓝 y, gradient f (invGradient f z) = z :=
    Eventually.of_forall (gradient_invGradient hf hγ hhess)
  have hinv_deriv : HasFDerivAt (invGradient f) (e.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] _) y :=
    HasFDerivAt.of_local_left_inverse hcont hgrad hleft
  refine hinv_deriv.congr_fderiv ?_
  rw [hessianInv_def, ← he, ContinuousLinearMap.inverse_equiv]

/-- `invGradient f` is `C¹` globally when `f` is `C²` and uniformly strongly convex. -/
theorem contDiff_invGradient {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    {γ : ℝ} (hγ : 0 < γ)
    (hhess : ∀ x v, γ * ‖v‖ ^ 2 ≤ ⟪TauCeti.hessianOperator f x v, v⟫_ℝ) :
    ContDiff ℝ 1 (invGradient f) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun y ↦ (hasFDerivAt_invGradient hf hγ hhess y).differentiableAt, ?_⟩
  have hfderiv : fderiv ℝ (invGradient f) = fun y ↦ hessianInv f (invGradient f y) :=
    funext fun y ↦ (hasFDerivAt_invGradient hf hγ hhess y).fderiv
  rw [hfderiv]
  have hcont_inv : Continuous (invGradient f) :=
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal γ⁻¹) fun a b ↦ by
      simpa [dist_eq_norm, Real.coe_toNNReal γ⁻¹ (inv_nonneg.mpr hγ.le)] using
        norm_invGradient_sub_le hf hγ hhess a b).continuous
  exact (continuous_hessianInv hf hγ hhess).comp hcont_inv

end ConvexAnalysis

section ProblemFormulation

variable {V : Type*} {n : ℕ}

/-- Global objective function `\tilde{f}(x) = \sum_{i \in \mathcal{V}} f_i(x)`. -/
def globalObjective [Fintype V] (f : V → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : V, f i x

/-- Definitional unfolding of `globalObjective`. -/
lemma globalObjective_def [Fintype V] (f : V → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    globalObjective f x = ∑ i : V, f i x := rfl

/-- Evaluation lemma for `globalObjective`. -/
@[simp, grind =]
lemma globalObjective_apply [Fintype V] (f : V → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    globalObjective f x = ∑ i : V, f i x := rfl

/-- Distributed objective function `f(\boldsymbol{x}) = \sum_{i \in \mathcal{V}} f_i(x_i)`. -/
def distributedObjective [Fintype V] (f : V → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : V → EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : V, f i (x i)

/-- Definitional unfolding of `distributedObjective`. -/
lemma distributedObjective_def [Fintype V] (f : V → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : V → EuclideanSpace ℝ (Fin n)) :
    distributedObjective f x = ∑ i : V, f i (x i) := rfl

/-- Evaluation lemma for `distributedObjective`. -/
@[simp, grind =]
lemma distributedObjective_apply [Fintype V] (f : V → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : V → EuclideanSpace ℝ (Fin n)) :
    distributedObjective f x = ∑ i : V, f i (x i) := rfl

/-- Equivalence of minimizing `globalObjective f` over `ℝⁿ` and minimizing
`distributedObjective f` over the consensus subspace `weightedVecLap A x = 0` on any connected
undirected graph. -/
theorem isMinOn_globalObjective_iff_distributedObjective [Fintype V] {A : Matrix V V ℝ}
    (hG : IsConnectedUndirectedGraph A) (f : V → EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (globalObjective f) univ xStar ↔
      IsMinOn (distributedObjective f) {x | ∀ i : V, weightedVecLap A x i = 0}
        (fun _ ↦ xStar) := by
  constructor
  · intro hmin x hx
    rw [Set.mem_ofPred_eq, forall_weightedVecLap_eq_zero_iff hG] at hx
    obtain ⟨c, hc⟩ := hx
    have hsum : distributedObjective f x = globalObjective f c := by
      simp [distributedObjective, globalObjective, hc]
    have hstar : distributedObjective f (fun _ ↦ xStar) = globalObjective f xStar := by
      simp [distributedObjective, globalObjective]
    change distributedObjective f (fun _ ↦ xStar) ≤ distributedObjective f x
    rw [hsum, hstar]
    exact hmin (mem_univ c)
  · intro hmin y _
    have hy : (fun _ : V ↦ y) ∈ {x | ∀ i : V, weightedVecLap A x i = 0} := by
      rw [Set.mem_ofPred_eq, forall_weightedVecLap_eq_zero_iff hG]
      exact ⟨y, fun _ ↦ rfl⟩
    simpa [globalObjective, distributedObjective] using hmin hy

/-- Regularity, strong-convexity, smoothness, and uniform two-sided Hessian spectral bounds
for all local objective functions `f_i`. -/
def LocalObjectiveAssumptions (f : V → EuclideanSpace ℝ (Fin n) → ℝ) (γ ψ Γ : V → ℝ) : Prop :=
  ∀ i : V,
    0 < γ i ∧ 0 < ψ i ∧ 0 < Γ i ∧
    ContDiff ℝ 2 (f i) ∧
    StrongConvexOn univ (γ i) (f i) ∧
    TauCeti.HasLipschitzGrad (ψ i) (f i) (gradient (f i)) ∧
    ∀ x v, γ i * ‖v‖ ^ 2 ≤ ⟪TauCeti.hessianOperator (f i) x v, v⟫_ℝ ∧
      ⟪TauCeti.hessianOperator (f i) x v, v⟫_ℝ ≤ Γ i * ‖v‖ ^ 2

/-- Definitional unfolding of `LocalObjectiveAssumptions`. -/
lemma localObjectiveAssumptions_def (f : V → EuclideanSpace ℝ (Fin n) → ℝ) (γ ψ Γ : V → ℝ) :
    LocalObjectiveAssumptions f γ ψ Γ =
      (∀ i : V,
        0 < γ i ∧ 0 < ψ i ∧ 0 < Γ i ∧
        ContDiff ℝ 2 (f i) ∧
        StrongConvexOn univ (γ i) (f i) ∧
        TauCeti.HasLipschitzGrad (ψ i) (f i) (gradient (f i)) ∧
        ∀ x v, γ i * ‖v‖ ^ 2 ≤ ⟪TauCeti.hessianOperator (f i) x v, v⟫_ℝ ∧
          ⟪TauCeti.hessianOperator (f i) x v, v⟫_ℝ ≤ Γ i * ‖v‖ ^ 2) := rfl

lemma LocalObjectiveAssumptions.gamma_pos {f : V → EuclideanSpace ℝ (Fin n) → ℝ} {γ ψ Γ : V → ℝ}
    (h : LocalObjectiveAssumptions f γ ψ Γ) (i : V) : 0 < γ i := (h i).1

lemma LocalObjectiveAssumptions.psi_pos {f : V → EuclideanSpace ℝ (Fin n) → ℝ} {γ ψ Γ : V → ℝ}
    (h : LocalObjectiveAssumptions f γ ψ Γ) (i : V) : 0 < ψ i := (h i).2.1

lemma LocalObjectiveAssumptions.Gamma_pos {f : V → EuclideanSpace ℝ (Fin n) → ℝ} {γ ψ Γ : V → ℝ}
    (h : LocalObjectiveAssumptions f γ ψ Γ) (i : V) : 0 < Γ i := (h i).2.2.1

lemma LocalObjectiveAssumptions.contDiff {f : V → EuclideanSpace ℝ (Fin n) → ℝ} {γ ψ Γ : V → ℝ}
    (h : LocalObjectiveAssumptions f γ ψ Γ) (i : V) : ContDiff ℝ 2 (f i) := (h i).2.2.2.1

lemma LocalObjectiveAssumptions.strongConvexOn {f : V → EuclideanSpace ℝ (Fin n) → ℝ}
    {γ ψ Γ : V → ℝ} (h : LocalObjectiveAssumptions f γ ψ Γ) (i : V) :
    StrongConvexOn univ (γ i) (f i) := (h i).2.2.2.2.1

lemma LocalObjectiveAssumptions.hasLipschitzGrad {f : V → EuclideanSpace ℝ (Fin n) → ℝ}
    {γ ψ Γ : V → ℝ} (h : LocalObjectiveAssumptions f γ ψ Γ) (i : V) :
    TauCeti.HasLipschitzGrad (ψ i) (f i) (gradient (f i)) := (h i).2.2.2.2.2.1

lemma LocalObjectiveAssumptions.hessian_ge {f : V → EuclideanSpace ℝ (Fin n) → ℝ}
    {γ ψ Γ : V → ℝ} (h : LocalObjectiveAssumptions f γ ψ Γ) (i : V)
    (x v : EuclideanSpace ℝ (Fin n)) :
    γ i * ‖v‖ ^ 2 ≤ ⟪TauCeti.hessianOperator (f i) x v, v⟫_ℝ := ((h i).2.2.2.2.2.2 x v).1

lemma LocalObjectiveAssumptions.hessian_le {f : V → EuclideanSpace ℝ (Fin n) → ℝ}
    {γ ψ Γ : V → ℝ} (h : LocalObjectiveAssumptions f γ ψ Γ) (i : V)
    (x v : EuclideanSpace ℝ (Fin n)) :
    ⟪TauCeti.hessianOperator (f i) x v, v⟫_ℝ ≤ Γ i * ‖v‖ ^ 2 := ((h i).2.2.2.2.2.2 x v).2

/-- Convenient constructor for `LocalObjectiveAssumptions` from `C²` regularity and uniform
Hessian spectral bounds `γ i ≤ ∇²f_i ≤ Γ i`. -/
theorem localObjectiveAssumptions_of_hessian_bounds {f : V → EuclideanSpace ℝ (Fin n) → ℝ}
    {γ Γ : V → ℝ} (hγ : ∀ i, 0 < γ i) (hγΓ : ∀ i, γ i ≤ Γ i)
    (hC2 : ∀ i, ContDiff ℝ 2 (f i))
    (hhess : ∀ i x v,
      γ i * ‖v‖ ^ 2 ≤ ⟪TauCeti.hessianOperator (f i) x v, v⟫_ℝ ∧
        ⟪TauCeti.hessianOperator (f i) x v, v⟫_ℝ ≤ Γ i * ‖v‖ ^ 2) :
    LocalObjectiveAssumptions f γ Γ Γ := fun i ↦ by
  have hΓ : 0 < Γ i := lt_of_lt_of_le (hγ i) (hγΓ i)
  have hsc : StrongConvexOn univ (γ i) (f i) :=
    ((strongConvexOn_tfae_of_contDiff (hC2 i) (γ i)).out 4 1).mp
      fun x v ↦ (hhess i x v).1
  have hsmooth : TauCeti.HasLipschitzGrad (Γ i) (f i) (gradient (f i)) :=
    hasLipschitzGrad_of_hessian_bounds (hC2 i) hΓ.le
      (fun x v ↦ (mul_nonneg (hγ i).le (sq_nonneg _)).trans (hhess i x v).1)
      fun x v ↦ (hhess i x v).2
  exact ⟨hγ i, hΓ, hΓ, hC2 i, hsc, hsmooth, hhess i⟩

/-- Gradient of `globalObjective f` equals `∑ i, gradient (f i) x`. -/
theorem gradient_globalObjective [Fintype V] {f : V → EuclideanSpace ℝ (Fin n) → ℝ}
    {γ ψ Γ : V → ℝ} (h : LocalObjectiveAssumptions f γ ψ Γ) (x : EuclideanSpace ℝ (Fin n)) :
    gradient (globalObjective f) x = ∑ i : V, gradient (f i) x :=
  PaperLib.Optimization.gradient_sum Finset.univ f fun i _ ↦
    (h.contDiff i).differentiable (by norm_num) x

/-- Strong convexity of `globalObjective f` with modulus `∑ i, γ i`. -/
theorem strongConvexOn_globalObjective [Fintype V] {f : V → EuclideanSpace ℝ (Fin n) → ℝ}
    {γ ψ Γ : V → ℝ} (h : LocalObjectiveAssumptions f γ ψ Γ) :
    StrongConvexOn univ (∑ i : V, γ i) (globalObjective f) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hcoord : ∀ i : V, f i (a • x + b • y) ≤
      a * f i x + b * f i y - a * b * (γ i / 2 * ‖x - y‖ ^ 2) := fun i ↦ by
    simpa [smul_eq_mul] using (h.strongConvexOn i).2 (mem_univ x) (mem_univ y) ha hb hab
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset V)) fun i _ ↦ hcoord i
  simp only [globalObjective_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_div] at hsum ⊢
  simpa [smul_eq_mul] using hsum

/-- Existence and uniqueness of the global minimizer of `globalObjective f` on a nonempty
network under `LocalObjectiveAssumptions`. -/
theorem existsUnique_globalMinimizer [Fintype V] [Nonempty V]
    {f : V → EuclideanSpace ℝ (Fin n) → ℝ} {γ ψ Γ : V → ℝ}
    (h : LocalObjectiveAssumptions f γ ψ Γ) :
    ∃! xStar : EuclideanSpace ℝ (Fin n), IsMinOn (globalObjective f) univ xStar :=
  existsUnique_isMinOn_of_strongConvexOn
    (Finset.sum_pos (fun i _ ↦ h.gamma_pos i) Finset.univ_nonempty)
    (strongConvexOn_globalObjective h)

/-- The canonical global minimizer `x^*` of `globalObjective f`. -/
noncomputable def globalMinimizer [Fintype V] (f : V → EuclideanSpace ℝ (Fin n) → ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  let _ := Classical.dec (∃ xStar, IsMinOn (globalObjective f) univ xStar)
  if h : ∃ xStar, IsMinOn (globalObjective f) univ xStar then h.choose else 0

/-- Definitional unfolding of `globalMinimizer`. -/
lemma globalMinimizer_def [Fintype V] (f : V → EuclideanSpace ℝ (Fin n) → ℝ) :
    globalMinimizer f =
      let _ := Classical.dec (∃ xStar, IsMinOn (globalObjective f) univ xStar)
      if h : ∃ xStar, IsMinOn (globalObjective f) univ xStar then h.choose else 0 := rfl

/-- Specification of `globalMinimizer f`: it globally minimizes `globalObjective f` and has zero
sum of local gradients `∑ i, ∇ f_i(x^*) = 0`. -/
theorem globalMinimizer_spec [Fintype V] [Nonempty V] {f : V → EuclideanSpace ℝ (Fin n) → ℝ}
    {γ ψ Γ : V → ℝ} (h : LocalObjectiveAssumptions f γ ψ Γ) :
    IsMinOn (globalObjective f) univ (globalMinimizer f) ∧
      ∑ i : V, gradient (f i) (globalMinimizer f) = 0 := by
  classical
  obtain ⟨xStar, hxStar, _⟩ := existsUnique_globalMinimizer h
  have hex : ∃ y, IsMinOn (globalObjective f) univ y := ⟨xStar, hxStar⟩
  have hmin : IsMinOn (globalObjective f) univ (globalMinimizer f) := by
    rw [globalMinimizer_def]
    change IsMinOn (globalObjective f) univ
      (dite (∃ xStar, IsMinOn (globalObjective f) univ xStar) (fun h ↦ h.choose) fun _ ↦ 0)
    rw [dite_eq_left hex]
    exact hex.choose_spec
  have hgrad : gradient (globalObjective f) (globalMinimizer f) = 0 := by
    refine (isMinOn_iff_gradient_eq_zero_of_convexOn
      ((strongConvexOn_globalObjective h).convexOn fun r ↦
        mul_nonneg (div_nonneg (Finset.sum_nonneg fun i _ ↦ (h.gamma_pos i).le) zero_le_two)
          (sq_nonneg r))
      (fun y ↦ ?_) (globalMinimizer f)).mp hmin
    exact (DifferentiableAt.fun_sum fun i _ ↦
      (h.contDiff i).differentiable (by norm_num) y).hasGradientAt
  rw [← gradient_globalObjective h]
  exact ⟨hmin, hgrad⟩

/-- Characterization of the global minimizer via zero gradient sum:
`∑ i, ∇ f_i(x) = 0 ↔ x = globalMinimizer f`. -/
theorem sum_gradient_eq_zero_iff_eq_globalMinimizer [Fintype V] [Nonempty V]
    {f : V → EuclideanSpace ℝ (Fin n) → ℝ} {γ ψ Γ : V → ℝ}
    (h : LocalObjectiveAssumptions f γ ψ Γ) (x : EuclideanSpace ℝ (Fin n)) :
    ∑ i : V, gradient (f i) x = 0 ↔ x = globalMinimizer f := by
  have hsc := strongConvexOn_globalObjective h
  have hdiff : ∀ z, HasGradientAt (globalObjective f) (gradient (globalObjective f) z) z :=
    fun z ↦ (DifferentiableAt.fun_sum fun i _ ↦
      (h.contDiff i).differentiable (by norm_num) z).hasGradientAt
  have hspec := globalMinimizer_spec h
  constructor
  · intro hsum
    have hmin_x : IsMinOn (globalObjective f) univ x :=
      (isMinOn_iff_gradient_eq_zero_of_convexOn
        (hsc.convexOn fun r ↦
          mul_nonneg (div_nonneg (Finset.sum_nonneg fun i _ ↦ (h.gamma_pos i).le) zero_le_two)
            (sq_nonneg r))
        hdiff x).mpr (by rw [gradient_globalObjective h]; exact hsum)
    obtain ⟨y, _, hy_uniq⟩ := existsUnique_globalMinimizer h
    exact (hy_uniq x hmin_x).trans (hy_uniq (globalMinimizer f) hspec.1).symm
  · rintro rfl; exact hspec.2

/-- Total Bregman Lyapunov sum
`∑_{i \in \mathcal{V}} (f_i(x^*) - f_i(x_i) - ⟪∇ f_i(x_i), x^* - x_i⟫)`. -/
noncomputable def bregmanSum [Fintype V] (f : V → EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) (x : V → EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : V, (f i xStar - f i (x i) - ⟪gradient (f i) (x i), xStar - x i⟫_ℝ)

/-- Definitional unfolding of `bregmanSum`. -/
lemma bregmanSum_def [Fintype V] (f : V → EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) (x : V → EuclideanSpace ℝ (Fin n)) :
    bregmanSum f xStar x =
      ∑ i : V, (f i xStar - f i (x i) - ⟪gradient (f i) (x i), xStar - x i⟫_ℝ) := rfl

/-- Evaluation lemma for `bregmanSum`. -/
@[simp, grind =]
lemma bregmanSum_apply [Fintype V] (f : V → EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) (x : V → EuclideanSpace ℝ (Fin n)) :
    bregmanSum f xStar x =
      ∑ i : V, (f i xStar - f i (x i) - ⟪gradient (f i) (x i), xStar - x i⟫_ℝ) := rfl

/-- `bregmanSum` vanishes at consensus `x_i ≡ x^*`. -/
@[grind =]
lemma bregmanSum_const [Fintype V] (f : V → EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) :
    bregmanSum f xStar (fun _ ↦ xStar) = 0 := by
  simp

/-- Relation between `bregmanSum` and `bregmanDivergence` for differentiable objectives. -/
theorem bregmanSum_eq_sum_bregmanDivergence [Fintype V]
    {f : V → EuclideanSpace ℝ (Fin n) → ℝ} (hf : ∀ i, Differentiable ℝ (f i))
    (xStar : EuclideanSpace ℝ (Fin n)) (x : V → EuclideanSpace ℝ (Fin n)) :
    bregmanSum f xStar x = ∑ i : V, bregmanDivergence (f i) xStar (x i) := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hd : HasFDerivAt (f i) (innerSL ℝ (gradient (f i) (x i))) (x i) :=
    hasGradientAt_iff_hasFDerivAt_innerSL.mp (hf i (x i)).hasGradientAt
  rw [hd.bregmanDivergence_eq, innerSL_apply_apply]

/-- Quadratic lower bound on `bregmanSum` under `LocalObjectiveAssumptions`. -/
theorem bregmanSum_ge [Fintype V] {f : V → EuclideanSpace ℝ (Fin n) → ℝ} {γ ψ Γ : V → ℝ}
    (h : LocalObjectiveAssumptions f γ ψ Γ) {γ_min : ℝ} (hmin : ∀ i, γ_min ≤ γ i)
    (xStar : EuclideanSpace ℝ (Fin n)) (x : V → EuclideanSpace ℝ (Fin n)) :
    (γ_min / 2) * ∑ i : V, ‖x i - xStar‖ ^ 2 ≤ bregmanSum f xStar x := by
  rw [bregmanSum_apply, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hlow_all : ∀ x₁ x₂,
      (γ i / 2) * ‖x₁ - x₂‖ ^ 2 ≤ f i x₁ - f i x₂ - ⟪gradient (f i) x₂, x₁ - x₂⟫_ℝ :=
    ((strongConvexOn_tfae_of_contDiff (h.contDiff i) (γ i)).out 1 2).mp
      (h.strongConvexOn i)
  have hlow := hlow_all xStar (x i)
  rw [norm_sub_rev xStar (x i)] at hlow
  have hle : γ_min / 2 * ‖x i - xStar‖ ^ 2 ≤ γ i / 2 * ‖x i - xStar‖ ^ 2 := by
    gcongr; exact hmin i
  exact hle.trans hlow

/-- Nonnegativity of `bregmanSum` under `LocalObjectiveAssumptions`. -/
theorem bregmanSum_nonneg [Fintype V] {f : V → EuclideanSpace ℝ (Fin n) → ℝ} {γ ψ Γ : V → ℝ}
    (h : LocalObjectiveAssumptions f γ ψ Γ) (xStar : EuclideanSpace ℝ (Fin n))
    (x : V → EuclideanSpace ℝ (Fin n)) : 0 ≤ bregmanSum f xStar x := by
  have h0 := bregmanSum_ge h (γ_min := 0) (fun i ↦ (h.gamma_pos i).le) xStar x
  simpa using h0

/-- Quadratic upper bound on `bregmanSum` in terms of `Γ_max`. -/
theorem bregmanSum_le_Gamma [Fintype V] {f : V → EuclideanSpace ℝ (Fin n) → ℝ} {γ ψ Γ : V → ℝ}
    (h : LocalObjectiveAssumptions f γ ψ Γ) {Γ_max : ℝ} (hmax : ∀ i, Γ i ≤ Γ_max)
    (xStar : EuclideanSpace ℝ (Fin n)) (x : V → EuclideanSpace ℝ (Fin n)) :
    bregmanSum f xStar x ≤ (Γ_max / 2) * ∑ i : V, ‖x i - xStar‖ ^ 2 := by
  rw [bregmanSum_apply, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hup := bregman_le_of_hessian_le (h.contDiff i) (fun z v ↦ h.hessian_le i z v) xStar (x i)
  rw [norm_sub_rev xStar (x i)] at hup
  have hle : Γ i / 2 * ‖x i - xStar‖ ^ 2 ≤ Γ_max / 2 * ‖x i - xStar‖ ^ 2 := by
    gcongr; exact hmax i
  exact hup.trans hle

/-- Quadratic upper bound on `bregmanSum` in terms of `ψ_max` (from `HasLipschitzGrad (ψ i)`). -/
theorem bregmanSum_le_psi [Fintype V] {f : V → EuclideanSpace ℝ (Fin n) → ℝ} {γ ψ Γ : V → ℝ}
    (h : LocalObjectiveAssumptions f γ ψ Γ) {ψ_max : ℝ} (hmax : ∀ i, ψ i ≤ ψ_max)
    (xStar : EuclideanSpace ℝ (Fin n)) (x : V → EuclideanSpace ℝ (Fin n)) :
    bregmanSum f xStar x ≤ (ψ_max / 2) * ∑ i : V, ‖x i - xStar‖ ^ 2 := by
  rw [bregmanSum_apply, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hup := (h.hasLipschitzGrad i).apply_le_add_inner_add_div_norm_sq (x i) xStar
  rw [norm_sub_rev xStar (x i)] at hup
  have hle : ψ i / 2 * ‖x i - xStar‖ ^ 2 ≤ ψ_max / 2 * ‖x i - xStar‖ ^ 2 := by
    gcongr; exact hmax i
  linarith

/-- Mean-comparison inequality: whenever `∑ i, ∇ f_i(x_i) = 0`,
`bregmanSum f (globalMinimizer f) x ≤ bregmanSum f x̄ x`. -/
theorem bregmanSum_le_mean_of_sum_gradient_eq_zero [Fintype V] [Nonempty V]
    {f : V → EuclideanSpace ℝ (Fin n) → ℝ} {γ ψ Γ : V → ℝ}
    (h : LocalObjectiveAssumptions f γ ψ Γ) {x : V → EuclideanSpace ℝ (Fin n)}
    (hsum : ∑ i : V, gradient (f i) (x i) = 0) :
    let xbar := (Fintype.card V : ℝ)⁻¹ • ∑ i : V, x i
    bregmanSum f (globalMinimizer f) x ≤ bregmanSum f xbar x := by
  intro xbar
  have hmin : globalObjective f (globalMinimizer f) ≤ globalObjective f xbar :=
    (globalMinimizer_spec h).1 (mem_univ xbar)
  have hdiff : bregmanSum f xbar x - bregmanSum f (globalMinimizer f) x =
      globalObjective f xbar - globalObjective f (globalMinimizer f) -
        ⟪∑ i : V, gradient (f i) (x i), xbar - globalMinimizer f⟫_ℝ := by
    simp only [bregmanSum_apply, globalObjective_apply, sum_inner, inner_sub_right]
    simp_rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsum, inner_zero_left, sub_zero] at hdiff
  linarith

/-- Right-hand / within-set time derivative of `bregmanSum` along a differentiable curve `x`. -/
theorem hasDerivWithinAt_bregmanSum [Fintype V] {f : V → EuclideanSpace ℝ (Fin n) → ℝ}
    {γ ψ Γ : V → ℝ} (h : LocalObjectiveAssumptions f γ ψ Γ) (xStar : EuclideanSpace ℝ (Fin n))
    {x : ℝ → V → EuclideanSpace ℝ (Fin n)} {x' : V → EuclideanSpace ℝ (Fin n)}
    {s : Set ℝ} {t : ℝ}
    (hx : ∀ i : V, HasDerivWithinAt (fun r ↦ x r i) (x' i) s t) :
    HasDerivWithinAt (fun r ↦ bregmanSum f xStar (x r))
      (∑ i : V, -⟪TauCeti.hessianOperator (f i) (x t i) (x' i), xStar - x t i⟫_ℝ) s t := by
  simp_rw [bregmanSum_apply]
  refine HasDerivWithinAt.fun_sum fun i _ ↦ ?_
  have hf_val : HasDerivWithinAt (fun r ↦ f i (x r i))
      ⟪gradient (f i) (x t i), x' i⟫_ℝ s t := by
    have hf' := (((h.contDiff i).differentiable (by norm_num)) (x t i)).hasGradientAt
    have hfd := hasGradientAt_iff_hasFDerivAt_innerSL.mp hf'
    simpa [Function.comp_def, innerSL_apply_apply] using hfd.comp_hasDerivWithinAt t (hx i)
  have hgrad_val : HasDerivWithinAt (fun r ↦ gradient (f i) (x r i))
      (TauCeti.hessianOperator (f i) (x t i) (x' i)) s t :=
    ((h.contDiff i).contDiffAt (x := x t i)).hasFDerivAt_gradient.comp_hasDerivWithinAt_of_eq
      t (hx i) rfl
  have hdiff_val : HasDerivWithinAt (fun r ↦ xStar - x r i) (-x' i) s t :=
    ((hasDerivWithinAt_const t s xStar).sub (hx i)).congr_deriv (by simp)
  have hinner_val : HasDerivWithinAt (fun r ↦ ⟪gradient (f i) (x r i), xStar - x r i⟫_ℝ)
      (⟪gradient (f i) (x t i), -x' i⟫_ℝ +
        ⟪TauCeti.hessianOperator (f i) (x t i) (x' i), xStar - x t i⟫_ℝ) s t :=
    hgrad_val.inner ℝ hdiff_val
  refine (((hasDerivWithinAt_const t s (f i xStar)).sub hf_val).sub hinner_val).congr_deriv ?_
  rw [inner_neg_right]
  ring

/-- Two-sided time derivative of `bregmanSum` along a differentiable curve `x`. -/
theorem hasDerivAt_bregmanSum [Fintype V] {f : V → EuclideanSpace ℝ (Fin n) → ℝ} {γ ψ Γ : V → ℝ}
    (h : LocalObjectiveAssumptions f γ ψ Γ) (xStar : EuclideanSpace ℝ (Fin n))
    {x : ℝ → V → EuclideanSpace ℝ (Fin n)} {x' : V → EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hx : ∀ i : V, HasDerivAt (fun r ↦ x r i) (x' i) t) :
    HasDerivAt (fun r ↦ bregmanSum f xStar (x r))
      (∑ i : V, -⟪TauCeti.hessianOperator (f i) (x t i) (x' i), xStar - x t i⟫_ℝ) t := by
  rw [← hasDerivWithinAt_univ]
  exact hasDerivWithinAt_bregmanSum h xStar fun i ↦ (hx i).hasDerivWithinAt

end ProblemFormulation

end Papers.arxiv_2310_18915
