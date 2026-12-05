module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zexian Liu and Qiao Li,
"On the properties of the linear conjugate gradient method", arXiv:2308.00598 (2023-08-01),
https://arxiv.org/abs/2308.00598. Original paper copyright (c) 2023 Zexian Liu and Qiao Li,
licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors or licensor is implied.
See README.md. -/

public import PaperLib.Optimization.FirstOrder.ExactLineSearch
public import PaperLib.Optimization.FirstOrder.SubspaceGradientDescent

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Linear Conjugate Gradient Definitions and Quadratic Objective Bridge

Core definitions and first-order APIs for the linear conjugate gradient method on a real Hilbert
space `E` with a symmetric positive definite (SPD) bounded linear operator `A : E →L[ℝ] E`,
together with finite-dimensional bridges to real positive definite matrices on `EuclideanSpace ℝ ι`.

## Main declarations

- **Quadratic objective & gradient**: `Papers.arxiv_2308_00598.quadObj`,
  `Papers.arxiv_2308_00598.quadGrad`, `Papers.arxiv_2308_00598.quadObj_eq_quadraticEnergy`,
  `quadGrad_eq_neg_linearResidual`, `quadGrad_add_smul`,
  `Papers.arxiv_2308_00598.quadObj_add_smul`, `Papers.arxiv_2308_00598.hasGradientAt_quadObj`,
  `Papers.arxiv_2308_00598.isMinOn_quadObj_iff_quadGrad_eq_zero`,
  `Papers.arxiv_2308_00598.eq_of_quadGrad_eq_zero`,
  `Papers.arxiv_2308_00598.quadGrad_eq_zero_iff_eq_of_quadGrad_eq_zero`.
- **Exact line-search step size**: `Papers.arxiv_2308_00598.exactStep`,
  `Papers.arxiv_2308_00598.exactStep_pos_of_inner_neg`,
  `Papers.arxiv_2308_00598.quadGrad_add_exactStep_inner_eq_zero`,
  `Papers.arxiv_2308_00598.isExactLineSearchStep_quadObj_iff`,
  `Papers.arxiv_2308_00598.isExactLineSearchStep_quadObj_iff_inner_grad_eq_zero`,
  `Papers.arxiv_2308_00598.isPositiveExactLineSearchStep_quadObj_iff`,
  `Papers.arxiv_2308_00598.existsUnique_isPositiveExactLineSearchStep_quadObj`.
- **Conjugate-direction parameters**: `Papers.arxiv_2308_00598.betaConj`,
  `Papers.arxiv_2308_00598.betaFR`, `Papers.arxiv_2308_00598.betaHS`,
  `Papers.arxiv_2308_00598.betaPRP`, `Papers.arxiv_2308_00598.betaDY`,
  `Papers.arxiv_2308_00598.inner_neg_add_smul_betaConj_eq_zero`.
- **Linear CG state & recurrence**: `Papers.arxiv_2308_00598.CGState`,
  `cgInit`, `cgStep`, `cgIter`,
  `Papers.arxiv_2308_00598.cgX`, `Papers.arxiv_2308_00598.cgG`, `Papers.arxiv_2308_00598.cgD`,
  `Papers.arxiv_2308_00598.cgAlpha`, `Papers.arxiv_2308_00598.cgBeta`.
- **Euclidean matrix bridge**: `Papers.arxiv_2308_00598.matrixQuadObj`,
  `Papers.arxiv_2308_00598.matrixQuadGrad`, `Papers.arxiv_2308_00598.inner_eq_dotProduct`,
  `Papers.arxiv_2308_00598.inner_toEuclideanCLM_eq_dotProduct`,
  `quadObj_toEuclideanCLM`, `quadGrad_toEuclideanCLM`.

## Source correspondence

- `NewCGQM.tex`:
  - Eq. (1.1): `quadObj`, `quadGrad`, `matrixQuadObj`, `matrixQuadGrad`.
  - Eq. (1.2), Eq. (1.3): `CGState`, `cgInit`, `cgStep`, `cgIter`, `cgX`, `cgG`,
    `cgD`, `cgX_succ`, `cgD_zero`, `cgD_succ`.
  - Eq. (1.4), Eq. (1.5): `exactStep`, `cgAlpha`,
    `quadGrad_add_exactStep_inner_eq_zero`, `isExactLineSearchStep_quadObj_iff`,
    `isPositiveExactLineSearchStep_quadObj_iff`.
  - Eq. (1.6) and Section 1 FR/HS/PRP/DY formulas: `betaConj`, `betaFR`, `betaHS`,
    `betaPRP`, `betaDY`, `cgBeta`, `inner_neg_add_smul_betaConj_eq_zero`.
-/

@[expose] public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2308_00598

section QuadraticObjective

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Quadratic objective and gradient -/

/-- The convex quadratic objective `f(x) = (1 / 2) * ⟪x, A x⟫_ℝ + ⟪b, x⟫_ℝ` associated with a
bounded linear operator `A : E →L[ℝ] E` and vector `b : E`. -/
noncomputable def quadObj (A : E →L[ℝ] E) (b x : E) : ℝ :=
  (1 / 2 : ℝ) * ⟪x, A x⟫_ℝ + ⟪b, x⟫_ℝ

/-- Definitional unfolding of `quadObj`. -/
theorem quadObj_def (A : E →L[ℝ] E) (b x : E) :
    quadObj A b x = (1 / 2 : ℝ) * ⟪x, A x⟫_ℝ + ⟪b, x⟫_ℝ :=
  rfl

@[simp, grind =]
theorem quadObj_zero (A : E →L[ℝ] E) (b : E) : quadObj A b 0 = 0 := by
  simp [quadObj_def]

/-- The gradient `g(x) = A x + b` of the quadratic objective `quadObj A b` at `x`. -/
def quadGrad (A : E →L[ℝ] E) (b x : E) : E :=
  A x + b

/-- Definitional unfolding of `quadGrad`. -/
theorem quadGrad_def (A : E →L[ℝ] E) (b x : E) : quadGrad A b x = A x + b :=
  rfl

@[simp, grind =]
theorem quadGrad_zero (A : E →L[ℝ] E) (b : E) : quadGrad A b 0 = b := by
  simp [quadGrad_def]

/-- Relation between `quadObj A b` and `Optimization.quadraticEnergy A (-b)`. -/
theorem quadObj_eq_quadraticEnergy (A : E →L[ℝ] E) (b x : E) :
    quadObj A b x = Optimization.quadraticEnergy A (-b) x := by
  rw [quadObj_def, Optimization.quadraticEnergy_def, inner_neg_right, real_inner_comm x b]
  ring

/-- Relation between `quadGrad A b` and `-Optimization.linearResidual A (-b)`. -/
theorem quadGrad_eq_neg_linearResidual (A : E →L[ℝ] E) (b x : E) :
    quadGrad A b x = -Optimization.linearResidual A (-b) x := by
  rw [quadGrad_def, Optimization.linearResidual_def]
  abel

/-- Exact affine update law for the quadratic gradient along a ray `x + t • d`. -/
theorem quadGrad_add_smul (A : E →L[ℝ] E) (b x d : E) (t : ℝ) :
    quadGrad A b (x + t • d) = quadGrad A b x + t • A d := by
  simp only [quadGrad_def, map_add, map_smul]
  abel

/-- Difference of quadratic gradients along a ray `x + t • d`. -/
theorem quadGrad_add_smul_sub (A : E →L[ℝ] E) (b x d : E) (t : ℝ) :
    quadGrad A b (x + t • d) - quadGrad A b x = t • A d := by
  rw [quadGrad_add_smul]
  abel

end QuadraticObjective

section QuadraticCalculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Exact second-order expansion of `quadObj A b (x + t • d)` for a self-adjoint operator `A`. -/
theorem quadObj_add_smul {A : E →L[ℝ] E} (hA : IsSelfAdjoint A) (b x d : E) (t : ℝ) :
    quadObj A b (x + t • d) =
      quadObj A b x + t * ⟪quadGrad A b x, d⟫_ℝ + (1 / 2 : ℝ) * t ^ 2 * ⟪d, A d⟫_ℝ := by
  rw [quadObj_eq_quadraticEnergy, Optimization.quadraticEnergy_add hA (-b) x (t • d),
    ← quadObj_eq_quadraticEnergy, quadGrad_eq_neg_linearResidual, inner_neg_left,
    map_smul, inner_smul_right, inner_smul_left, inner_smul_right]
  simp only [conj_trivial]
  ring

/-- Exact Fréchet gradient of `quadObj A b` at `x` for any self-adjoint bounded linear operator
`A : E →L[ℝ] E`. -/
theorem hasGradientAt_quadObj {A : E →L[ℝ] E} (hA : IsSelfAdjoint A) (b x : E) :
    HasGradientAt (quadObj A b) (quadGrad A b x) x := by
  have hfun : quadObj A b = Optimization.quadraticEnergy A (-b) :=
    funext fun y ↦ quadObj_eq_quadraticEnergy A b y
  have hgrad : quadGrad A b x = A x - (-b) := by
    rw [quadGrad_def, sub_neg_eq_add]
  rw [hfun, hgrad]
  exact Optimization.hasGradientAt_quadraticEnergy hA (-b) x

/-- A point `x : E` globally minimizes `quadObj A b` if and only if `quadGrad A b x = 0`, when `A`
is SPD. -/
theorem isMinOn_quadObj_iff_quadGrad_eq_zero {A : E →L[ℝ] E} (hA : Optimization.IsSPD A)
    (b x : E) :
    IsMinOn (quadObj A b) Set.univ x ↔ quadGrad A b x = 0 := by
  have hfun : quadObj A b = Optimization.quadraticEnergy A (-b) :=
    funext fun y ↦ quadObj_eq_quadraticEnergy A b y
  rw [hfun, Optimization.isMinOn_quadraticEnergy_iff_eq hA (-b) x, quadGrad_def,
    add_eq_zero_iff_eq_neg]

/-- Stationary points of `quadObj A b` are unique when `A` is SPD. -/
theorem eq_of_quadGrad_eq_zero {A : E →L[ℝ] E} (hA : Optimization.IsSPD A) {b x₁ x₂ : E}
    (hx₁ : quadGrad A b x₁ = 0) (hx₂ : quadGrad A b x₂ = 0) :
    x₁ = x₂ := by
  rw [quadGrad_def, add_eq_zero_iff_eq_neg] at hx₁ hx₂
  exact hA.injective (hx₁.trans hx₂.symm)

/-- When `x_star` is the solution satisfying `quadGrad A b x_star = 0` for an SPD operator `A`,
`quadGrad A b x = 0` holds if and only if `x = x_star`. -/
theorem quadGrad_eq_zero_iff_eq_of_quadGrad_eq_zero {A : E →L[ℝ] E} (hA : Optimization.IsSPD A)
    {b x x_star : E} (hstar : quadGrad A b x_star = 0) :
    quadGrad A b x = 0 ↔ x = x_star :=
  ⟨fun hx ↦ eq_of_quadGrad_eq_zero hA hx hstar, fun h ↦ h ▸ hstar⟩

end QuadraticCalculus

section ExactLineSearchStep

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Exact line-search step size -/

/-- The exact quadratic line-search step size `-⟪g, d⟫_ℝ / ⟪d, A d⟫_ℝ` for gradient `g` and
direction `d`. (Follows totalized real division `· / 0 = 0`; nondegeneracy lemmas guard
`d ≠ 0`.) -/
noncomputable def exactStep (A : E →L[ℝ] E) (g d : E) : ℝ :=
  -⟪g, d⟫_ℝ / ⟪d, A d⟫_ℝ

/-- Definitional unfolding of `exactStep`. -/
theorem exactStep_def (A : E →L[ℝ] E) (g d : E) :
    exactStep A g d = -⟪g, d⟫_ℝ / ⟪d, A d⟫_ℝ :=
  rfl

@[simp, grind =]
theorem exactStep_zero_left (A : E →L[ℝ] E) (d : E) : exactStep A 0 d = 0 := by
  simp [exactStep_def]

@[simp, grind =]
theorem exactStep_zero_right (A : E →L[ℝ] E) (g : E) : exactStep A g 0 = 0 := by
  simp [exactStep_def]

section Hilbert

variable [CompleteSpace E]

/-- For an SPD operator `A`, a nonzero direction `d` satisfying the descent condition
`⟪g, d⟫_ℝ < 0` has strictly positive exact line-search step size `exactStep A g d > 0`. -/
theorem exactStep_pos_of_inner_neg {A : E →L[ℝ] E} (hA : Optimization.IsSPD A) {g d : E}
    (hd : d ≠ 0) (hgd : ⟪g, d⟫_ℝ < 0) :
    0 < exactStep A g d := by
  rw [exactStep_def]
  exact div_pos (neg_pos.mpr hgd) (hA.inner_pos hd)

/-- Orthogonality of the updated gradient to the search direction after an exact quadratic
line-search step: `⟪quadGrad A b (x + exactStep A (quadGrad A b x) d • d), d⟫_ℝ = 0`. -/
theorem quadGrad_add_exactStep_inner_eq_zero {A : E →L[ℝ] E} (hA : Optimization.IsSPD A)
    (b x : E) {d : E} (hd : d ≠ 0) :
    ⟪quadGrad A b (x + exactStep A (quadGrad A b x) d • d), d⟫_ℝ = 0 := by
  have hdAd : ⟪d, A d⟫_ℝ ≠ 0 := (hA.inner_pos hd).ne'
  rw [quadGrad_add_smul, inner_add_left, inner_smul_left, exactStep_def,
    ← hA.inner_symm d d]
  simp only [conj_trivial]
  field_simp [hdAd]
  ring

/-- Characterization of global exact line-search minimizers along a nonzero direction `d` for
`quadObj A b` with SPD `A`: `α` is a global minimizer if and only if `α = exactStep A (g x) d`. -/
theorem isExactLineSearchStep_quadObj_iff {A : E →L[ℝ] E} (hA : Optimization.IsSPD A)
    (b x : E) {d : E} (hd : d ≠ 0) (α : ℝ) :
    Optimization.IsExactLineSearchStep (fun t ↦ quadObj A b (x + t • d)) α ↔
      α = exactStep A (quadGrad A b x) d := by
  have hdAd : 0 < ⟪d, A d⟫_ℝ := hA.inner_pos hd
  have hfun : (fun t : ℝ ↦ quadObj A b (x + t • d)) =
      fun t : ℝ ↦ ((1 / 2 : ℝ) * ⟪d, A d⟫_ℝ) * t ^ 2 + ⟪quadGrad A b x, d⟫_ℝ * t +
        quadObj A b x := by
    ext t
    rw [quadObj_add_smul hA.isSelfAdjoint b x d t]
    ring
  rw [hfun]
  refine ⟨fun hmin ↦ ?_, fun hα ↦ ?_⟩
  · have hle := hmin.le (exactStep A (quadGrad A b x) d)
    have hdiff :
        (((1 / 2 : ℝ) * ⟪d, A d⟫_ℝ) * α ^ 2 + ⟪quadGrad A b x, d⟫_ℝ * α + quadObj A b x) -
          (((1 / 2 : ℝ) * ⟪d, A d⟫_ℝ) * (exactStep A (quadGrad A b x) d) ^ 2 +
            ⟪quadGrad A b x, d⟫_ℝ * exactStep A (quadGrad A b x) d + quadObj A b x) =
          (1 / 2 : ℝ) * ⟪d, A d⟫_ℝ * (α - exactStep A (quadGrad A b x) d) ^ 2 := by
      rw [exactStep_def]
      field_simp [hdAd.ne']
      ring
    have hsq : (α - exactStep A (quadGrad A b x) d) ^ 2 ≤ 0 := by nlinarith
    have hzero : α - exactStep A (quadGrad A b x) d = 0 :=
      sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
    linarith
  · rw [hα]
    have hstep : exactStep A (quadGrad A b x) d =
        -⟪quadGrad A b x, d⟫_ℝ / (2 * ((1 / 2 : ℝ) * ⟪d, A d⟫_ℝ)) := by
      rw [exactStep_def]
      ring
    rw [hstep]
    exact Optimization.isExactLineSearchStep_quadratic (by positivity)

/-- Along a nonzero direction `d` for `quadObj A b` with SPD `A`, `α` is a global exact
line-search step if and only if the updated gradient is orthogonal to `d`. -/
theorem isExactLineSearchStep_quadObj_iff_inner_grad_eq_zero {A : E →L[ℝ] E}
    (hA : Optimization.IsSPD A) (b x : E) {d : E} (hd : d ≠ 0) (α : ℝ) :
    Optimization.IsExactLineSearchStep (fun t ↦ quadObj A b (x + t • d)) α ↔
      ⟪quadGrad A b (x + α • d), d⟫_ℝ = 0 := by
  have hdAd : ⟪d, A d⟫_ℝ ≠ 0 := (hA.inner_pos hd).ne'
  rw [isExactLineSearchStep_quadObj_iff hA b x hd α, quadGrad_add_smul, inner_add_left,
    inner_smul_left, ← hA.inner_symm d d, exactStep_def]
  simp only [conj_trivial]
  constructor
  · intro hα
    rw [hα]
    field_simp [hdAd]
    ring
  · intro horth
    apply eq_div_of_mul_eq hdAd
    linarith

/-- Characterization of positive-ray exact line-search minimizers along a nonzero descent direction
`d` (`⟪quadGrad A b x, d⟫_ℝ < 0`) for `quadObj A b` with SPD `A`. -/
theorem isPositiveExactLineSearchStep_quadObj_iff {A : E →L[ℝ] E} (hA : Optimization.IsSPD A)
    (b x : E) {d : E} (hd : d ≠ 0) (hdesc : ⟪quadGrad A b x, d⟫_ℝ < 0) (α : ℝ) :
    Optimization.IsPositiveExactLineSearchStep (fun t ↦ quadObj A b (x + t • d)) α ↔
      α = exactStep A (quadGrad A b x) d := by
  have hpos : 0 < exactStep A (quadGrad A b x) d := exactStep_pos_of_inner_neg hA hd hdesc
  have hdAd : 0 < ⟪d, A d⟫_ℝ := hA.inner_pos hd
  constructor
  · intro hmin
    have hle := hmin.le hpos
    rw [quadObj_add_smul hA.isSelfAdjoint b x d α,
      quadObj_add_smul hA.isSelfAdjoint b x d (exactStep A (quadGrad A b x) d)] at hle
    have hdiff :
        (quadObj A b x + α * ⟪quadGrad A b x, d⟫_ℝ + (1 / 2 : ℝ) * α ^ 2 * ⟪d, A d⟫_ℝ) -
          (quadObj A b x + exactStep A (quadGrad A b x) d * ⟪quadGrad A b x, d⟫_ℝ +
            (1 / 2 : ℝ) * (exactStep A (quadGrad A b x) d) ^ 2 * ⟪d, A d⟫_ℝ) =
          (1 / 2 : ℝ) * ⟪d, A d⟫_ℝ * (α - exactStep A (quadGrad A b x) d) ^ 2 := by
      rw [exactStep_def]
      field_simp [hdAd.ne']
      ring
    have hsq : (α - exactStep A (quadGrad A b x) d) ^ 2 ≤ 0 := by nlinarith
    have hzero : α - exactStep A (quadGrad A b x) d = 0 :=
      sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
    linarith
  · intro hα
    rw [hα]
    exact ((isExactLineSearchStep_quadObj_iff hA b x hd _).mpr rfl).isPositiveExactLineSearchStep
      hpos

/-- Existence and uniqueness of the positive-ray exact line-search step for `quadObj A b` along a
nonzero descent direction `d` when `A` is SPD. -/
theorem existsUnique_isPositiveExactLineSearchStep_quadObj {A : E →L[ℝ] E}
    (hA : Optimization.IsSPD A) (b x : E) {d : E} (hd : d ≠ 0)
    (hdesc : ⟪quadGrad A b x, d⟫_ℝ < 0) :
    ∃! α : ℝ, Optimization.IsPositiveExactLineSearchStep (fun t ↦ quadObj A b (x + t • d)) α := by
  refine ⟨exactStep A (quadGrad A b x) d, ?_, ?_⟩
  · exact (isPositiveExactLineSearchStep_quadObj_iff hA b x hd hdesc _).mpr rfl
  · intro α hα
    exact (isPositiveExactLineSearchStep_quadObj_iff hA b x hd hdesc α).mp hα

end Hilbert

end ExactLineSearchStep

section BetaFR

variable {E : Type*} [NormedAddCommGroup E]

/-- The Fletcher–Reeves conjugate gradient parameter `‖g_curr‖ ^ 2 / ‖g_prev‖ ^ 2`. -/
noncomputable def betaFR (g_prev g_curr : E) : ℝ :=
  ‖g_curr‖ ^ 2 / ‖g_prev‖ ^ 2

/-- Definitional unfolding of `betaFR`. -/
theorem betaFR_def (g_prev g_curr : E) : betaFR g_prev g_curr = ‖g_curr‖ ^ 2 / ‖g_prev‖ ^ 2 :=
  rfl

@[simp, grind =]
theorem betaFR_zero_left (g_curr : E) : betaFR 0 g_curr = 0 := by
  simp [betaFR_def]

@[simp, grind =]
theorem betaFR_zero_right (g_prev : E) : betaFR g_prev 0 = 0 := by
  simp [betaFR_def]

end BetaFR

section BetaFormulas

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Conjugate-direction parameter formulas -/

/-- The `A`-conjugacy parameter `β = ⟪g_curr, A d_prev⟫_ℝ / ⟪d_prev, A d_prev⟫_ℝ` making
`-g_curr + β • d_prev` conjugate to `d_prev` with respect to `A`. -/
noncomputable def betaConj (A : E →L[ℝ] E) (g_curr d_prev : E) : ℝ :=
  ⟪g_curr, A d_prev⟫_ℝ / ⟪d_prev, A d_prev⟫_ℝ

/-- Definitional unfolding of `betaConj`. -/
theorem betaConj_def (A : E →L[ℝ] E) (g_curr d_prev : E) :
    betaConj A g_curr d_prev = ⟪g_curr, A d_prev⟫_ℝ / ⟪d_prev, A d_prev⟫_ℝ :=
  rfl

@[simp, grind =]
theorem betaConj_zero_left (A : E →L[ℝ] E) (d_prev : E) : betaConj A 0 d_prev = 0 := by
  simp [betaConj_def]

@[simp, grind =]
theorem betaConj_zero_right (A : E →L[ℝ] E) (g_curr : E) : betaConj A g_curr 0 = 0 := by
  simp [betaConj_def]

/-- The Hestenes–Stiefel conjugate gradient parameter
`⟪g_curr, g_curr - g_prev⟫_ℝ / ⟪d_prev, g_curr - g_prev⟫_ℝ`. -/
noncomputable def betaHS (g_prev g_curr d_prev : E) : ℝ :=
  ⟪g_curr, g_curr - g_prev⟫_ℝ / ⟪d_prev, g_curr - g_prev⟫_ℝ

/-- Definitional unfolding of `betaHS`. -/
theorem betaHS_def (g_prev g_curr d_prev : E) :
    betaHS g_prev g_curr d_prev = ⟪g_curr, g_curr - g_prev⟫_ℝ / ⟪d_prev, g_curr - g_prev⟫_ℝ :=
  rfl

@[simp, grind =]
theorem betaHS_zero_middle (g_prev d_prev : E) : betaHS g_prev 0 d_prev = 0 := by
  simp [betaHS_def]

@[simp, grind =]
theorem betaHS_zero_right (g_prev g_curr : E) : betaHS g_prev g_curr 0 = 0 := by
  simp [betaHS_def]

/-- The Polak–Ribière–Polyak conjugate gradient parameter
`⟪g_curr, g_curr - g_prev⟫_ℝ / ‖g_prev‖ ^ 2`. -/
noncomputable def betaPRP (g_prev g_curr : E) : ℝ :=
  ⟪g_curr, g_curr - g_prev⟫_ℝ / ‖g_prev‖ ^ 2

/-- Definitional unfolding of `betaPRP`. -/
theorem betaPRP_def (g_prev g_curr : E) :
    betaPRP g_prev g_curr = ⟪g_curr, g_curr - g_prev⟫_ℝ / ‖g_prev‖ ^ 2 :=
  rfl

@[simp, grind =]
theorem betaPRP_zero_left (g_curr : E) : betaPRP 0 g_curr = 0 := by
  simp [betaPRP_def]

@[simp, grind =]
theorem betaPRP_zero_right (g_prev : E) : betaPRP g_prev 0 = 0 := by
  simp [betaPRP_def]

/-- The Dai–Yuan conjugate gradient parameter
`‖g_curr‖ ^ 2 / ⟪d_prev, g_curr - g_prev⟫_ℝ`. -/
noncomputable def betaDY (g_prev g_curr d_prev : E) : ℝ :=
  ‖g_curr‖ ^ 2 / ⟪d_prev, g_curr - g_prev⟫_ℝ

/-- Definitional unfolding of `betaDY`. -/
theorem betaDY_def (g_prev g_curr d_prev : E) :
    betaDY g_prev g_curr d_prev = ‖g_curr‖ ^ 2 / ⟪d_prev, g_curr - g_prev⟫_ℝ :=
  rfl

@[simp, grind =]
theorem betaDY_zero_middle (g_prev d_prev : E) : betaDY g_prev 0 d_prev = 0 := by
  simp [betaDY_def]

@[simp, grind =]
theorem betaDY_zero_right (g_prev g_curr : E) : betaDY g_prev g_curr 0 = 0 := by
  simp [betaDY_def]

/-- Choosing `β = betaConj A g d` makes the updated search direction `-g + β • d` `A`-conjugate
to `d` whenever `A` is SPD and `d ≠ 0`. -/
theorem inner_neg_add_smul_betaConj_eq_zero [CompleteSpace E] {A : E →L[ℝ] E}
    (hA : Optimization.IsSPD A) (g : E) {d : E} (hd : d ≠ 0) :
    ⟪-g + betaConj A g d • d, A d⟫_ℝ = 0 := by
  have hdAd : ⟪d, A d⟫_ℝ ≠ 0 := (hA.inner_pos hd).ne'
  rw [inner_add_left, inner_neg_left, inner_smul_left, betaConj_def]
  simp only [conj_trivial]
  field_simp [hdAd]
  ring

end BetaFormulas

section CGRecurrence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Linear conjugate gradient state and iteration -/

/-- State of a linear conjugate gradient iteration, storing the current iterate `x` and current
search direction `d`. -/
@[ext]
structure CGState (E : Type*) where
  /-- Current iterate `x_k`. -/
  x : E
  /-- Current search direction `d_k`. -/
  d : E

/-- Initial state `(x₀, -g₀)` of the linear conjugate gradient method from initial point `x₀`. -/
def cgInit (A : E →L[ℝ] E) (b x₀ : E) : CGState E :=
  ⟨x₀, -quadGrad A b x₀⟩

/-- Definitional unfolding of `cgInit`. -/
theorem cgInit_def (A : E →L[ℝ] E) (b x₀ : E) :
    cgInit A b x₀ = ⟨x₀, -quadGrad A b x₀⟩ :=
  rfl

@[simp, grind =]
theorem cgInit_x (A : E →L[ℝ] E) (b x₀ : E) : (cgInit A b x₀).x = x₀ :=
  rfl

@[simp, grind =]
theorem cgInit_d (A : E →L[ℝ] E) (b x₀ : E) : (cgInit A b x₀).d = -quadGrad A b x₀ :=
  rfl

/-- One iteration of the linear conjugate gradient method using the exact line-search step size
`exactStep` and the `A`-conjugacy parameter `betaConj`. -/
noncomputable def cgStep (A : E →L[ℝ] E) (b : E) (st : CGState E) : CGState E :=
  let g := quadGrad A b st.x
  let α := exactStep A g st.d
  let x' := st.x + α • st.d
  let g' := quadGrad A b x'
  let β := betaConj A g' st.d
  ⟨x', -g' + β • st.d⟩

/-- Definitional unfolding of `cgStep`. -/
theorem cgStep_def (A : E →L[ℝ] E) (b : E) (st : CGState E) :
    cgStep A b st =
      ⟨st.x + exactStep A (quadGrad A b st.x) st.d • st.d,
        -quadGrad A b (st.x + exactStep A (quadGrad A b st.x) st.d • st.d) +
          betaConj A (quadGrad A b (st.x + exactStep A (quadGrad A b st.x) st.d • st.d)) st.d •
            st.d⟩ :=
  rfl

@[simp, grind =]
theorem cgStep_x (A : E →L[ℝ] E) (b : E) (st : CGState E) :
    (cgStep A b st).x = st.x + exactStep A (quadGrad A b st.x) st.d • st.d :=
  rfl

@[simp, grind =]
theorem cgStep_d (A : E →L[ℝ] E) (b : E) (st : CGState E) :
    (cgStep A b st).d =
      -quadGrad A b (cgStep A b st).x +
        betaConj A (quadGrad A b (cgStep A b st).x) st.d • st.d :=
  rfl

/-- The `k`-th state `CGState E` produced by the linear conjugate gradient method starting from
`x₀`. -/
noncomputable def cgIter (A : E →L[ℝ] E) (b x₀ : E) : ℕ → CGState E
  | 0 => cgInit A b x₀
  | k + 1 => cgStep A b (cgIter A b x₀ k)

@[simp, grind =]
theorem cgIter_zero (A : E →L[ℝ] E) (b x₀ : E) : cgIter A b x₀ 0 = cgInit A b x₀ :=
  rfl

@[simp, grind =]
theorem cgIter_succ (A : E →L[ℝ] E) (b x₀ : E) (k : ℕ) :
    cgIter A b x₀ (k + 1) = cgStep A b (cgIter A b x₀ k) :=
  rfl

/-- The `k`-th iterate `x_k` of the linear conjugate gradient method. -/
noncomputable def cgX (A : E →L[ℝ] E) (b x₀ : E) (k : ℕ) : E :=
  (cgIter A b x₀ k).x

/-- Definitional unfolding of `cgX`. -/
theorem cgX_def (A : E →L[ℝ] E) (b x₀ : E) (k : ℕ) : cgX A b x₀ k = (cgIter A b x₀ k).x :=
  rfl

/-- The `k`-th gradient `g_k = A x_k + b` of the linear conjugate gradient method. -/
noncomputable def cgG (A : E →L[ℝ] E) (b x₀ : E) (k : ℕ) : E :=
  quadGrad A b (cgX A b x₀ k)

/-- Definitional unfolding of `cgG`. -/
theorem cgG_def (A : E →L[ℝ] E) (b x₀ : E) (k : ℕ) : cgG A b x₀ k = quadGrad A b (cgX A b x₀ k) :=
  rfl

/-- The `k`-th search direction `d_k` of the linear conjugate gradient method. -/
noncomputable def cgD (A : E →L[ℝ] E) (b x₀ : E) (k : ℕ) : E :=
  (cgIter A b x₀ k).d

/-- Definitional unfolding of `cgD`. -/
theorem cgD_def (A : E →L[ℝ] E) (b x₀ : E) (k : ℕ) : cgD A b x₀ k = (cgIter A b x₀ k).d :=
  rfl

/-- The `k`-th exact line-search step size `α_k` of the linear conjugate gradient method. -/
noncomputable def cgAlpha (A : E →L[ℝ] E) (b x₀ : E) (k : ℕ) : ℝ :=
  exactStep A (cgG A b x₀ k) (cgD A b x₀ k)

/-- Definitional unfolding of `cgAlpha`. -/
theorem cgAlpha_def (A : E →L[ℝ] E) (b x₀ : E) (k : ℕ) :
    cgAlpha A b x₀ k = exactStep A (cgG A b x₀ k) (cgD A b x₀ k) :=
  rfl

/-- The `k`-th conjugacy parameter `β_k` of the linear conjugate gradient method (`β_k =
betaConj A g_k d_{k-1}` for `k > 0`). -/
noncomputable def cgBeta (A : E →L[ℝ] E) (b x₀ : E) (k : ℕ) : ℝ :=
  betaConj A (cgG A b x₀ k) (cgD A b x₀ (k - 1))

/-- Definitional unfolding of `cgBeta`. -/
theorem cgBeta_def (A : E →L[ℝ] E) (b x₀ : E) (k : ℕ) :
    cgBeta A b x₀ k = betaConj A (cgG A b x₀ k) (cgD A b x₀ (k - 1)) :=
  rfl

@[simp, grind =]
theorem cgX_zero (A : E →L[ℝ] E) (b x₀ : E) : cgX A b x₀ 0 = x₀ :=
  rfl

@[simp, grind =]
theorem cgG_zero (A : E →L[ℝ] E) (b x₀ : E) : cgG A b x₀ 0 = quadGrad A b x₀ :=
  rfl

@[simp, grind =]
theorem cgD_zero (A : E →L[ℝ] E) (b x₀ : E) : cgD A b x₀ 0 = -cgG A b x₀ 0 :=
  rfl

@[simp, grind =]
theorem cgBeta_succ (A : E →L[ℝ] E) (b x₀ : E) (k : ℕ) :
    cgBeta A b x₀ (k + 1) = betaConj A (cgG A b x₀ (k + 1)) (cgD A b x₀ k) :=
  rfl

@[simp, grind =]
theorem cgX_succ (A : E →L[ℝ] E) (b x₀ : E) (k : ℕ) :
    cgX A b x₀ (k + 1) = cgX A b x₀ k + cgAlpha A b x₀ k • cgD A b x₀ k :=
  rfl

@[simp, grind =]
theorem cgG_succ (A : E →L[ℝ] E) (b x₀ : E) (k : ℕ) :
    cgG A b x₀ (k + 1) = cgG A b x₀ k + cgAlpha A b x₀ k • A (cgD A b x₀ k) := by
  rw [cgG_def, cgX_succ, quadGrad_add_smul, ← cgG_def]

@[simp, grind =]
theorem cgD_succ (A : E →L[ℝ] E) (b x₀ : E) (k : ℕ) :
    cgD A b x₀ (k + 1) = -cgG A b x₀ (k + 1) + cgBeta A b x₀ (k + 1) • cgD A b x₀ k :=
  rfl

/-- Gradient difference identity `g_{k+1} - g_k = α_k • A d_k`. -/
theorem cgG_succ_sub (A : E →L[ℝ] E) (b x₀ : E) (k : ℕ) :
    cgG A b x₀ (k + 1) - cgG A b x₀ k = cgAlpha A b x₀ k • A (cgD A b x₀ k) := by
  rw [cgG_succ]
  abel

end CGRecurrence

section EuclideanMatrixBridge

variable {ι : Type*} [Fintype ι]

/-! ### Finite-dimensional Euclidean matrix bridge -/

/-- The finite-dimensional convex quadratic objective `(1 / 2) * (x ⬝ᵥ A *ᵥ x) + b ⬝ᵥ x`
associated with a real matrix `A : Matrix ι ι ℝ` and vector `b : EuclideanSpace ℝ ι`. -/
noncomputable def matrixQuadObj (A : Matrix ι ι ℝ) (b x : EuclideanSpace ℝ ι) : ℝ :=
  (1 / 2 : ℝ) * ((x : ι → ℝ) ⬝ᵥ A *ᵥ (x : ι → ℝ)) + (b : ι → ℝ) ⬝ᵥ (x : ι → ℝ)

/-- Definitional unfolding of `matrixQuadObj`. -/
theorem matrixQuadObj_def (A : Matrix ι ι ℝ) (b x : EuclideanSpace ℝ ι) :
    matrixQuadObj A b x =
      (1 / 2 : ℝ) * ((x : ι → ℝ) ⬝ᵥ A *ᵥ (x : ι → ℝ)) + (b : ι → ℝ) ⬝ᵥ (x : ι → ℝ) :=
  rfl

/-- The real inner product on `EuclideanSpace ℝ ι` coincides with the standard dot product. -/
theorem inner_eq_dotProduct (u v : EuclideanSpace ℝ ι) :
    ⟪u, v⟫_ℝ = (u : ι → ℝ) ⬝ᵥ (v : ι → ℝ) := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

section DecidableIndex

variable [DecidableEq ι]

/-- The finite-dimensional quadratic gradient `A *ᵥ x + b` as an element of
`EuclideanSpace ℝ ι`. -/
noncomputable def matrixQuadGrad (A : Matrix ι ι ℝ) (b x : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  A.toEuclideanLin x + b

/-- Definitional unfolding of `matrixQuadGrad`. -/
theorem matrixQuadGrad_def (A : Matrix ι ι ℝ) (b x : EuclideanSpace ℝ ι) :
    matrixQuadGrad A b x = A.toEuclideanLin x + b :=
  rfl

/-- Coordinatewise evaluation of `matrixQuadGrad`. -/
theorem matrixQuadGrad_apply (A : Matrix ι ι ℝ) (b x : EuclideanSpace ℝ ι) (i : ι) :
    matrixQuadGrad A b x i = (A *ᵥ (x : ι → ℝ)) i + b i := by
  simp [matrixQuadGrad_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply]

/-- The bilinear form `⟪u, A.toEuclideanLin.toContinuousLinearMap v⟫_ℝ` coincides with
`u ⬝ᵥ A *ᵥ v`. -/
theorem inner_toEuclideanCLM_eq_dotProduct (A : Matrix ι ι ℝ) (u v : EuclideanSpace ℝ ι) :
    ⟪u, A.toEuclideanLin.toContinuousLinearMap v⟫_ℝ = (u : ι → ℝ) ⬝ᵥ A *ᵥ (v : ι → ℝ) := by
  simp [PiLp.inner_apply, dotProduct, Matrix.toEuclideanLin, Matrix.toLpLin_apply, mul_comm]

/-- The Hilbert-space quadratic objective `quadObj` for `A.toEuclideanLin.toContinuousLinearMap`
equals `matrixQuadObj A`. -/
theorem quadObj_toEuclideanCLM (A : Matrix ι ι ℝ) (b x : EuclideanSpace ℝ ι) :
    quadObj A.toEuclideanLin.toContinuousLinearMap b x = matrixQuadObj A b x := by
  rw [quadObj_def, matrixQuadObj_def, inner_toEuclideanCLM_eq_dotProduct, inner_eq_dotProduct]

/-- The Hilbert-space quadratic gradient `quadGrad` for `A.toEuclideanLin.toContinuousLinearMap`
equals `matrixQuadGrad A`. -/
theorem quadGrad_toEuclideanCLM (A : Matrix ι ι ℝ) (b x : EuclideanSpace ℝ ι) :
    quadGrad A.toEuclideanLin.toContinuousLinearMap b x = matrixQuadGrad A b x :=
  rfl

end DecidableIndex

end EuclideanMatrixBridge

end Papers.arxiv_2308_00598
