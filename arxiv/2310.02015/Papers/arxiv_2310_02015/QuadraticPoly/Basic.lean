module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baptiste Goujaud, Aymeric Dieuleveut,
   Adrien Taylor, "On Fundamental Proof Structures in First-Order Optimization",
   arXiv:2310.02015, https://arxiv.org/abs/2310.02015. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Convex Quadratic Objectives and First-Order Span Conditions

Formalization of the first half of Section 2.1 (*Convex quadratic optimization*) of Baptiste
Goujaud, Aymeric Dieuleveut, and Adrien Taylor, *On Fundamental Proof Structures in First-Order
Optimization* (`arXiv:2310.02015`, `arxiv_version.tex`).

We formalize the explicit quadratic objective `quadObj` and gradient `quadGrad` on
`EuclideanSpace ℝ (Fin d)`, prove Fréchet differentiability, gradient evaluation, global
minimality, convexity, `μ`-strong convexity, `L`-smoothness (`TauCeti.HasLipschitzGrad`), the
first-order span predicate `InFirstOrderSpan`, and stepwise polynomial degree bounds
`HasStepwiseDegBound`.

## Main declarations

* `Papers.arxiv_2310_02015.quadObj`, `Papers.arxiv_2310_02015.quadGrad`,
  `Papers.arxiv_2310_02015.quadObj_def`, `Papers.arxiv_2310_02015.quadGrad_def`,
  `Papers.arxiv_2310_02015.quadObj_self`, `Papers.arxiv_2310_02015.quadGrad_self`:
  explicit quadratic objective `(1 / 2) * (x - xStar)ᵀ H (x - xStar) + fStar` and gradient
  `H (x - xStar)` on `EuclideanSpace ℝ (Fin d)`.
* `Papers.arxiv_2310_02015.hasFDerivAt_quadObj`,
  `Papers.arxiv_2310_02015.hasGradientAt_quadObj`,
  `Papers.arxiv_2310_02015.isMinOn_quadObj_of_posSemidef`,
  `Papers.arxiv_2310_02015.strongConvexOn_quadObj_of_sub_posSemidef`,
  `Papers.arxiv_2310_02015.convexOn_quadObj_of_posSemidef`,
  `Papers.arxiv_2310_02015.quadObj_upper_bound_of_sub_posSemidef`,
  `Papers.arxiv_2310_02015.hasLipschitzGrad_quadObj`:
  first-order calculus, minimality, strong convexity, quadratic upper bound, and `L`-smoothness.
* `Papers.arxiv_2310_02015.InFirstOrderSpan`,
  `Papers.arxiv_2310_02015.inFirstOrderSpan_def`,
  `Papers.arxiv_2310_02015.inFirstOrderSpan_iff`:
  first-order span condition `x (t + 1) - x 0 ∈ span {g (x 0), ..., g (x t)}`.
* `Papers.arxiv_2310_02015.HasStepwiseDegBound`,
  `Papers.arxiv_2310_02015.hasStepwiseDegBound_def`,
  `Papers.arxiv_2310_02015.hasStepwiseDegBound_iff`,
  `Papers.arxiv_2310_02015.HasStepwiseDegBound.natDegree_le`,
  `Papers.arxiv_2310_02015.poly_ne_zero_of_eval_zero_eq_one`:
  stepwise polynomial degree bound and non-vanishing under `P(0) = 1`.

## Source correspondence

From `arxiv_version.tex` (`arXiv:2310.02015`, Section 2.1):

* Section 2.1 (lines 112–116): `quadObj`, `quadGrad`, `hasFDerivAt_quadObj`,
  `hasGradientAt_quadObj`, `isMinOn_quadObj_of_posSemidef`,
  `strongConvexOn_quadObj_of_sub_posSemidef`, `convexOn_quadObj_of_posSemidef`,
  `quadObj_upper_bound_of_sub_posSemidef`, `hasLipschitzGrad_quadObj`.
* Eq. `(2)` (line 126): `InFirstOrderSpan`.
* Proposition 2.1 (lines 128–131): `HasStepwiseDegBound`,
  `HasStepwiseDegBound.natDegree_le`, `poly_ne_zero_of_eval_zero_eq_one`.

## Formalization Notes

None.
-/

public section

open scoped RealInnerProductSpace Polynomial Matrix

namespace Papers.arxiv_2310_02015

/-! ### Explicit quadratic objective and gradient -/

section QuadObj

variable {d : ℕ}

/-- Explicit quadratic objective `f(x) = (1 / 2) * (x - xStar)ᵀ H (x - xStar) + fStar` on
`EuclideanSpace ℝ (Fin d)`. -/
@[nolint defsWithUnderscore]
noncomputable def quadObj (H : Matrix (Fin d) (Fin d) ℝ) (xStar : EuclideanSpace ℝ (Fin d))
    (fStar : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2) * dotProduct (x.ofLp - xStar.ofLp) (H.mulVec (x.ofLp - xStar.ofLp)) + fStar

/-- Explicit gradient field `x ↦ H (x - xStar)` of `quadObj H xStar fStar` on
`EuclideanSpace ℝ (Fin d)`. -/
@[nolint defsWithUnderscore]
def quadGrad (H : Matrix (Fin d) (Fin d) ℝ) (xStar x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (H.mulVec (x.ofLp - xStar.ofLp))

/-- Definitional formula for `quadObj`. -/
theorem quadObj_def (H : Matrix (Fin d) (Fin d) ℝ) (xStar : EuclideanSpace ℝ (Fin d)) (fStar : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    quadObj H xStar fStar x =
      (1 / 2) * dotProduct (x.ofLp - xStar.ofLp) (H.mulVec (x.ofLp - xStar.ofLp)) + fStar := by
  unfold quadObj
  rfl

/-- Definitional formula for `quadGrad`. -/
theorem quadGrad_def (H : Matrix (Fin d) (Fin d) ℝ) (xStar x : EuclideanSpace ℝ (Fin d)) :
    quadGrad H xStar x = WithLp.toLp 2 (H.mulVec (x.ofLp - xStar.ofLp)) := by
  unfold quadGrad
  rfl

/-- Evaluating `quadObj` at `xStar` returns `fStar`. -/
@[simp, grind =]
theorem quadObj_self (H : Matrix (Fin d) (Fin d) ℝ) (xStar : EuclideanSpace ℝ (Fin d))
    (fStar : ℝ) :
    quadObj H xStar fStar xStar = fStar := by
  simp [quadObj]

/-- Evaluating `quadGrad` at `xStar` returns `0`. -/
@[simp, grind =]
theorem quadGrad_self (H : Matrix (Fin d) (Fin d) ℝ) (xStar : EuclideanSpace ℝ (Fin d)) :
    quadGrad H xStar xStar = 0 := by
  ext i
  simp [quadGrad]

private lemma dotProduct_mulVec_comm_of_isSymm {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsSymm)
    (u v : Fin d → ℝ) :
    dotProduct u (H.mulVec v) = dotProduct v (H.mulVec u) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hH.eq, dotProduct_comm]

private lemma quadObj_expand {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsSymm)
    (xStar : EuclideanSpace ℝ (Fin d)) (fStar : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    quadObj H xStar fStar x =
      quadObj H xStar fStar y + ⟪quadGrad H xStar y, x - y⟫ +
        (1 / 2) * dotProduct (x.ofLp - y.ofLp) (H.mulVec (x.ofLp - y.ofLp)) := by
  set u : Fin d → ℝ := y.ofLp - xStar.ofLp
  set h : Fin d → ℝ := x.ofLp - y.ofLp
  have hdiff : x.ofLp - xStar.ofLp = u + h := by
    ext i
    simp [u, h]
  have hsym : dotProduct h (H.mulVec u) = dotProduct u (H.mulVec h) :=
    dotProduct_mulVec_comm_of_isSymm hH h u
  have hinner : ⟪quadGrad H xStar y, x - y⟫ = dotProduct h (H.mulVec u) := by
    simp [quadGrad, EuclideanSpace.inner_eq_star_dotProduct, h, u]
  rw [quadObj, quadObj, hdiff, hinner, Matrix.mulVec_add, dotProduct_add, add_dotProduct,
    add_dotProduct, hsym]
  ring

private lemma quadObj_dotProduct_one (v : EuclideanSpace ℝ (Fin d)) :
    dotProduct v.ofLp ((1 : Matrix (Fin d) (Fin d) ℝ).mulVec v.ofLp) = ‖v‖ ^ 2 := by
  rw [Matrix.one_mulVec, EuclideanSpace.real_norm_sq_eq, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma quadObj_posSemidef_nonneg {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef)
    (v : Fin d → ℝ) : 0 ≤ dotProduct v (A.mulVec v) := by
  simpa using hA.dotProduct_mulVec_nonneg v

private lemma quadGrad_sub_eq (H : Matrix (Fin d) (Fin d) ℝ)
    (xStar x y : EuclideanSpace ℝ (Fin d)) :
    quadGrad H xStar x - quadGrad H xStar y =
      WithLp.toLp 2 (H.mulVec (x.ofLp - y.ofLp)) := by
  have hsub : (x.ofLp - xStar.ofLp) - (y.ofLp - xStar.ofLp) = x.ofLp - y.ofLp := by
    ext j
    simp
  apply WithLp.ofLp_injective 2
  rw [WithLp.ofLp_sub, quadGrad, quadGrad, WithLp.ofLp_toLp, WithLp.ofLp_toLp, WithLp.ofLp_toLp,
    ← Matrix.mulVec_sub, hsub]

/-- For a symmetric matrix `H`, the Fréchet derivative of `quadObj H xStar fStar` at `x` is
`innerSL ℝ (quadGrad H xStar x)`. -/
theorem hasFDerivAt_quadObj {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsSymm)
    (xStar : EuclideanSpace ℝ (Fin d)) (fStar : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (quadObj H xStar fStar) (innerSL ℝ (quadGrad H xStar x)) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  set C : ℝ := ∑ i : Fin d, ∑ j : Fin d, |H i j|
  have hC_nonneg : 0 ≤ C :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hbound : ∀ h : EuclideanSpace ℝ (Fin d),
      ‖quadObj H xStar fStar (x + h) - quadObj H xStar fStar x -
        innerSL ℝ (quadGrad H xStar x) h‖ ≤ (1 / 2 * C) * (‖h‖ * ‖h‖) := by
    intro h
    have hexp := quadObj_expand hH xStar fStar (x + h) x
    have hxh : (x + h) - x = h := add_sub_cancel_left x h
    have hxh_lp : (x + h).ofLp - x.ofLp = h.ofLp := by
      ext i
      simp
    rw [hxh, hxh_lp] at hexp
    have hrem :
        quadObj H xStar fStar (x + h) - quadObj H xStar fStar x -
          innerSL ℝ (quadGrad H xStar x) h =
          (1 / 2) * dotProduct h.ofLp (H.mulVec h.ofLp) := by
      simp only [innerSL_apply_apply]
      linarith
    rw [hrem, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
    have hdot : |dotProduct h.ofLp (H.mulVec h.ofLp)| ≤ C * (‖h‖ * ‖h‖) := by
      calc |dotProduct h.ofLp (H.mulVec h.ofLp)|
          = |∑ i : Fin d, h.ofLp i * ∑ j : Fin d, H i j * h.ofLp j| := by
            simp [dotProduct, Matrix.mulVec]
        _ ≤ ∑ i : Fin d, |h.ofLp i * ∑ j : Fin d, H i j * h.ofLp j| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin d, ∑ j : Fin d, |H i j| * (‖h‖ * ‖h‖) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [abs_mul]
            calc |h.ofLp i| * |∑ j : Fin d, H i j * h.ofLp j|
                ≤ |h.ofLp i| * ∑ j : Fin d, |H i j * h.ofLp j| :=
                  mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
              _ = ∑ j : Fin d, |H i j| * (|h.ofLp i| * |h.ofLp j|) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun j _ ↦ ?_
                  rw [abs_mul]
                  ring
              _ ≤ ∑ j : Fin d, |H i j| * (‖h‖ * ‖h‖) := by
                  refine Finset.sum_le_sum fun j _ ↦ ?_
                  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
                  have hi : |h.ofLp i| ≤ ‖h‖ := by
                    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le h i
                  have hj : |h.ofLp j| ≤ ‖h‖ := by
                    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le h j
                  exact mul_le_mul hi hj (abs_nonneg _) (norm_nonneg _)
        _ = C * (‖h‖ * ‖h‖) := by
            simp [C, Finset.sum_mul]
    calc (1 / 2) * |dotProduct h.ofLp (H.mulVec h.ofLp)|
        ≤ (1 / 2) * (C * (‖h‖ * ‖h‖)) := mul_le_mul_of_nonneg_left hdot (by positivity)
      _ = (1 / 2 * C) * (‖h‖ * ‖h‖) := by ring
  refine Asymptotics.isLittleO_iff.2 fun c hc ↦ ?_
  have hpos : 0 < c / (1 / 2 * C + 1) := div_pos hc (by linarith)
  refine Metric.eventually_nhds_iff.2 ⟨c / (1 / 2 * C + 1), hpos, fun h hh ↦ ?_⟩
  rw [dist_zero_right] at hh
  calc ‖quadObj H xStar fStar (x + h) - quadObj H xStar fStar x -
          innerSL ℝ (quadGrad H xStar x) h‖
      ≤ (1 / 2 * C) * (‖h‖ * ‖h‖) := hbound h
    _ = ((1 / 2 * C) * ‖h‖) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg h)
        have hlt : 1 / 2 * C < 1 / 2 * C + 1 := lt_add_one _
        have h1 : (1 / 2 * C) * ‖h‖ ≤ (1 / 2 * C + 1) * (c / (1 / 2 * C + 1)) :=
          mul_le_mul hlt.le hh.le (norm_nonneg h) (by linarith)
        have hne : (1 / 2 * C + 1 : ℝ) ≠ 0 := by linarith
        rwa [mul_div_cancel₀ _ hne] at h1

/-- For a symmetric matrix `H`, the gradient (`HasGradientAt`) of `quadObj H xStar fStar` at `x`
is `quadGrad H xStar x`. -/
theorem hasGradientAt_quadObj {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsSymm)
    (xStar : EuclideanSpace ℝ (Fin d)) (fStar : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (quadObj H xStar fStar) (quadGrad H xStar x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  exact hasFDerivAt_quadObj hH xStar fStar x

/-- If `H` is positive semidefinite, then `xStar` is a global minimizer of
`quadObj H xStar fStar`. -/
theorem isMinOn_quadObj_of_posSemidef {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosSemidef)
    (xStar : EuclideanSpace ℝ (Fin d)) (fStar : ℝ) :
    IsMinOn (quadObj H xStar fStar) Set.univ xStar := by
  intro x _
  change quadObj H xStar fStar xStar ≤ quadObj H xStar fStar x
  rw [quadObj_self, quadObj_def]
  have hnonneg : 0 ≤ dotProduct (x.ofLp - xStar.ofLp) (H.mulVec (x.ofLp - xStar.ofLp)) :=
    quadObj_posSemidef_nonneg hH _
  linarith

/-- If `H - μ • 1` is positive semidefinite, then `quadObj H xStar fStar` is `μ`-strongly convex
on `Set.univ`. -/
theorem strongConvexOn_quadObj_of_sub_posSemidef {H : Matrix (Fin d) (Fin d) ℝ} {μ : ℝ}
    (hH : (H - μ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef)
    (xStar : EuclideanSpace ℝ (Fin d)) (fStar : ℝ) :
    StrongConvexOn Set.univ μ (quadObj H xStar fStar) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hH_symm : H.IsSymm := by
    have hsub : (H - μ • (1 : Matrix (Fin d) (Fin d) ℝ)).IsSymm :=
      Matrix.isHermitian_iff_isSymm.1 hH.isHermitian
    have h1 : (μ • (1 : Matrix (Fin d) (Fin d) ℝ)).IsSymm := by
      simp [Matrix.IsSymm]
    have := hsub.add h1
    simpa [sub_add_cancel] using this
  set u : Fin d → ℝ := x.ofLp - xStar.ofLp
  set v : Fin d → ℝ := y.ofLp - xStar.ofLp
  have hcomb : (a • x + b • y).ofLp - xStar.ofLp = a • u + b • v := by
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, u, v]
    linear_combination xStar.ofLp i * hab
  have hsym : dotProduct u (H.mulVec v) = dotProduct v (H.mulVec u) :=
    dotProduct_mulVec_comm_of_isSymm hH_symm u v
  have hdiff : u - v = (x - y).ofLp := by
    ext i
    simp [u, v]
  have hpsd : 0 ≤ dotProduct (u - v) ((H - μ • (1 : Matrix (Fin d) (Fin d) ℝ)).mulVec (u - v)) :=
    quadObj_posSemidef_nonneg hH (u - v)
  have hquad_sub :
      dotProduct (u - v) ((H - μ • (1 : Matrix (Fin d) (Fin d) ℝ)).mulVec (u - v)) =
        dotProduct (u - v) (H.mulVec (u - v)) - μ * ‖x - y‖ ^ 2 := by
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      hdiff, quadObj_dotProduct_one (x - y)]
  have hquad_uv :
      dotProduct (u - v) (H.mulVec (u - v)) =
        dotProduct u (H.mulVec u) - 2 * dotProduct u (H.mulVec v) + dotProduct v (H.mulVec v) := by
    rw [Matrix.mulVec_sub, dotProduct_sub]
    simp only [sub_dotProduct, hsym]
    ring
  have hquad_ab :
      dotProduct (a • u + b • v) (H.mulVec (a • u + b • v)) =
        a ^ 2 * dotProduct u (H.mulVec u) + 2 * a * b * dotProduct u (H.mulVec v) +
          b ^ 2 * dotProduct v (H.mulVec v) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
      add_dotProduct]
    simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul, hsym]
    ring
  have hbound : μ * ‖x - y‖ ^ 2 ≤ dotProduct (u - v) (H.mulVec (u - v)) := by linarith
  have hab_nonneg : 0 ≤ a * b := mul_nonneg ha hb
  have hmul :
      (a * b / 2) * (μ * ‖x - y‖ ^ 2) ≤ (a * b / 2) * dotProduct (u - v) (H.mulVec (u - v)) :=
    mul_le_mul_of_nonneg_left hbound (by positivity)
  have hdiff_id :
      a * quadObj H xStar fStar x + b * quadObj H xStar fStar y -
          quadObj H xStar fStar (a • x + b • y) =
        (a * b / 2) * dotProduct (u - v) (H.mulVec (u - v)) := by
    rw [quadObj_def, quadObj_def, quadObj_def, hcomb, hquad_ab, hquad_uv]
    have ha' : a - a ^ 2 = a * b := by linear_combination -a * hab
    have hb' : b - b ^ 2 = a * b := by linear_combination -b * hab
    linear_combination
      fStar * hab +
      (1 / 2 * dotProduct u (H.mulVec u)) * ha' +
      (1 / 2 * dotProduct v (H.mulVec v)) * hb'
  simp only [smul_eq_mul]
  linarith

/-- If `H` is positive semidefinite, then `quadObj H xStar fStar` is convex on `Set.univ`. -/
theorem convexOn_quadObj_of_posSemidef {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosSemidef)
    (xStar : EuclideanSpace ℝ (Fin d)) (fStar : ℝ) :
    ConvexOn ℝ Set.univ (quadObj H xStar fStar) := by
  have hsub : (H - (0 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := by
    simpa using hH
  exact strongConvexOn_zero.1 (strongConvexOn_quadObj_of_sub_posSemidef hsub xStar fStar)

/-- If `L • 1 - H` is positive semidefinite, then `quadObj H xStar fStar` satisfies the global
`L`-quadratic upper bound. -/
theorem quadObj_upper_bound_of_sub_posSemidef {H : Matrix (Fin d) (Fin d) ℝ} {L : ℝ}
    (hHL : (L • (1 : Matrix (Fin d) (Fin d) ℝ) - H).PosSemidef)
    (xStar : EuclideanSpace ℝ (Fin d)) (fStar : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    quadObj H xStar fStar x ≤
      quadObj H xStar fStar y + ⟪quadGrad H xStar y, x - y⟫ + L / 2 * ‖x - y‖ ^ 2 := by
  have hH_symm : H.IsSymm := by
    have hsub : (L • (1 : Matrix (Fin d) (Fin d) ℝ) - H).IsSymm :=
      Matrix.isHermitian_iff_isSymm.1 hHL.isHermitian
    have h1 : (L • (1 : Matrix (Fin d) (Fin d) ℝ)).IsSymm := by
      simp [Matrix.IsSymm]
    have := h1.sub hsub
    simpa [sub_sub_cancel] using this
  have hexp := quadObj_expand hH_symm xStar fStar x y
  have hpsd :
      0 ≤ dotProduct (x - y).ofLp ((L • (1 : Matrix (Fin d) (Fin d) ℝ) - H).mulVec (x - y).ofLp) :=
    quadObj_posSemidef_nonneg hHL (x - y).ofLp
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    quadObj_dotProduct_one (x - y)] at hpsd
  have hxy : x.ofLp - y.ofLp = (x - y).ofLp := rfl
  rw [hxy] at hexp
  linarith

/-- If `0 ≤ L`, `H` is positive semidefinite, and `L • 1 - H` is positive semidefinite, then
`quadObj H xStar fStar` is `L`-smooth with gradient `quadGrad H xStar`. -/
theorem hasLipschitzGrad_quadObj {H : Matrix (Fin d) (Fin d) ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hH : H.PosSemidef) (hHL : (L • (1 : Matrix (Fin d) (Fin d) ℝ) - H).PosSemidef)
    (xStar : EuclideanSpace ℝ (Fin d)) (fStar : ℝ) :
    TauCeti.HasLipschitzGrad L (quadObj H xStar fStar) (quadGrad H xStar) := by
  have hH_herm : H.IsHermitian := hH.isHermitian
  have hH_symm : H.IsSymm := Matrix.isHermitian_iff_isSymm.1 hH_herm
  refine ⟨hL, fun x ↦ hasFDerivAt_quadObj hH_symm xStar fStar x, fun x y ↦ ?_⟩
  rw [quadGrad_sub_eq]
  set v : EuclideanSpace ℝ (Fin d) := x - y
  have hdiff : x.ofLp - y.ofLp = v.ofLp := rfl
  rw [hdiff]
  let b := hH_herm.eigenvectorBasis
  have heig_nonneg : ∀ i : Fin d, 0 ≤ hH_herm.eigenvalues i := hH.eigenvalues_nonneg
  have heig_le : ∀ i : Fin d, hH_herm.eigenvalues i ≤ L := by
    intro i
    have hpsd := quadObj_posSemidef_nonneg hHL (b i).ofLp
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      quadObj_dotProduct_one (b i), b.orthonormal.1 i, one_pow, mul_one] at hpsd
    have hbv : H.mulVec (b i).ofLp = hH_herm.eigenvalues i • (b i).ofLp :=
      hH_herm.mulVec_eigenvectorBasis i
    rw [hbv, dotProduct_smul, smul_eq_mul] at hpsd
    have hbb : dotProduct (b i).ofLp (b i).ofLp = 1 := by
      have h1 := quadObj_dotProduct_one (b i)
      rw [Matrix.one_mulVec, b.orthonormal.1 i, one_pow] at h1
      exact h1
    rw [hbb, mul_one] at hpsd
    linarith
  have hinner_Hv : ∀ i : Fin d,
      ⟪b i, WithLp.toLp 2 (H.mulVec v.ofLp)⟫ = hH_herm.eigenvalues i * ⟪b i, v⟫ := by
    intro i
    have hbv : H.mulVec (b i).ofLp = hH_herm.eigenvalues i • (b i).ofLp :=
      hH_herm.mulVec_eigenvectorBasis i
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial]
    rw [dotProduct_comm (H.mulVec v.ofLp), dotProduct_mulVec_comm_of_isSymm hH_symm (b i).ofLp,
      hbv, dotProduct_smul, smul_eq_mul, dotProduct_comm]
  have hsq : ‖WithLp.toLp 2 (H.mulVec v.ofLp)‖ ^ 2 ≤ (L * ‖v‖) ^ 2 := by
    rw [← b.sum_sq_inner_right (WithLp.toLp 2 (H.mulVec v.ofLp)), mul_pow,
      ← b.sum_sq_inner_right v, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [hinner_Hv i, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    nlinarith [heig_nonneg i, heig_le i]
  exact le_of_sq_le_sq hsq (mul_nonneg hL (norm_nonneg v))

end QuadObj

/-! ### First-order spans and stepwise polynomial degree bounds -/

section FirstOrderSpan

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- First-order span condition: for every `t : ℕ`, `x (t + 1) - x 0` lies in the real linear
span of the gradients `g (x 0), ..., g (x t)`. -/
@[nolint defsWithUnderscore]
def InFirstOrderSpan (g : E → E) (x : ℕ → E) : Prop :=
  ∀ t : ℕ, x (t + 1) - x 0 ∈ Submodule.span ℝ (Set.range fun s : Fin (t + 1) ↦ g (x s))

/-- Definitional formula for `InFirstOrderSpan`. -/
theorem inFirstOrderSpan_def (g : E → E) (x : ℕ → E) :
    InFirstOrderSpan g x =
      (∀ t : ℕ, x (t + 1) - x 0 ∈ Submodule.span ℝ (Set.range fun s : Fin (t + 1) ↦ g (x s))) := by
  unfold InFirstOrderSpan
  rfl

/-- Characterization of `InFirstOrderSpan` by membership in the span of previous gradients. -/
@[grind =]
theorem inFirstOrderSpan_iff {g : E → E} {x : ℕ → E} :
    InFirstOrderSpan g x ↔
      ∀ t : ℕ, x (t + 1) - x 0 ∈ Submodule.span ℝ (Set.range fun s : Fin (t + 1) ↦ g (x s)) := by
  unfold InFirstOrderSpan
  rfl

end FirstOrderSpan

section StepwiseDegBound

/-- Stepwise degree bound for a sequence of real polynomials: `P 0` has degree `0`, and each
`P (t + 1)` has degree at most `1` plus the maximum degree among `P 0, ..., P t`. -/
@[nolint defsWithUnderscore]
def HasStepwiseDegBound (P : ℕ → ℝ[X]) : Prop :=
  (P 0).natDegree = 0 ∧
    ∀ t : ℕ, (P (t + 1)).natDegree ≤ 1 + (Finset.range (t + 1)).sup (fun s ↦ (P s).natDegree)

/-- Definitional formula for `HasStepwiseDegBound`. -/
theorem hasStepwiseDegBound_def (P : ℕ → ℝ[X]) :
    HasStepwiseDegBound P =
      ((P 0).natDegree = 0 ∧
        ∀ t : ℕ,
          (P (t + 1)).natDegree ≤ 1 + (Finset.range (t + 1)).sup (fun s ↦ (P s).natDegree)) := by
  unfold HasStepwiseDegBound
  rfl

/-- Characterization of `HasStepwiseDegBound`. -/
@[grind =]
theorem hasStepwiseDegBound_iff {P : ℕ → ℝ[X]} :
    HasStepwiseDegBound P ↔
      (P 0).natDegree = 0 ∧
        ∀ t : ℕ,
          (P (t + 1)).natDegree ≤ 1 + (Finset.range (t + 1)).sup (fun s ↦ (P s).natDegree) := by
  unfold HasStepwiseDegBound
  rfl

/-- Any polynomial sequence satisfying `HasStepwiseDegBound` satisfies `(P t).natDegree ≤ t`
for all `t : ℕ`. -/
theorem HasStepwiseDegBound.natDegree_le {P : ℕ → ℝ[X]} (hP : HasStepwiseDegBound P) :
    ∀ t : ℕ, (P t).natDegree ≤ t := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    cases t with
    | zero => exact hP.1.le
    | succ k =>
      have hsup : (Finset.range (k + 1)).sup (fun s ↦ (P s).natDegree) ≤ k := by
        refine Finset.sup_le fun s hs ↦ ?_
        have hlt : s < k + 1 := Finset.mem_range.1 hs
        exact (ih s hlt).trans (Nat.lt_succ_iff.1 hlt)
      calc (P (k + 1)).natDegree
          ≤ 1 + (Finset.range (k + 1)).sup (fun s ↦ (P s).natDegree) := hP.2 k
        _ ≤ 1 + k := Nat.add_le_add_left hsup 1
        _ = k + 1 := Nat.add_comm 1 k

/-- Any real polynomial evaluating to `1` at `0` is nonzero. -/
theorem poly_ne_zero_of_eval_zero_eq_one {p : ℝ[X]} (hp : p.eval 0 = 1) : p ≠ 0 := by
  rintro rfl
  norm_num at hp

end StepwiseDegBound

end Papers.arxiv_2310_02015
