module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shuigen Liu, Sebastian Reich, and Xin T. Tong, "Dropout ensemble Kalman inversion for high
dimensional inverse problems", arXiv:2308.16784, https://arxiv.org/abs/2308.16784 (published in
SIAM J. Numer. Anal., 2025, https://doi.org/10.1137/23m159860x). Original paper copyright (c) 2025
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.CStarAlgebra.Matrix

import Mathlib.Algebra.Order.Star.Real

/-!
# Query Complexity Lower Bound for Zeroth-Order Linear Inversion

This module formalizes the Tikhonov regularized linear inverse problem with identity prior
covariance, adaptive zeroth-order query algorithms, and the linear-in-dimension query complexity
lower bound from Section 3.4 and Appendix A.4 of Shuigen Liu, Sebastian Reich, and Xin T. Tong,
*Dropout ensemble Kalman inversion for high dimensional inverse problems* (`arXiv:2308.16784`,
SIAM J. Numer. Anal., 2025).

## Main declarations

* **Linear Tikhonov regularization**: `Papers.arxiv_2308_16784.tikhonovLossLinear`,
  `Papers.arxiv_2308_16784.tikhonovLossLinear_def`,
  `Papers.arxiv_2308_16784.tikhonovOptLinear`,
  `Papers.arxiv_2308_16784.tikhonovOptLinear_def`,
  `Papers.arxiv_2308_16784.tikhonovOptLinear_zero`,
  `Papers.arxiv_2308_16784.posDef_transpose_mul_self_add_one`,
  `Papers.arxiv_2308_16784.tikhonovLossLinear_sub_opt`,
  `Papers.arxiv_2308_16784.isMinOn_tikhonovOptLinear`,
  `Papers.arxiv_2308_16784.eq_tikhonovOptLinear_of_isMin`,
  `Papers.arxiv_2308_16784.norm_tikhonovOptLinear_le`.
* **Adaptive zeroth-order algorithms**: `Papers.arxiv_2308_16784.ZerothOrderAlgo`,
  `Papers.arxiv_2308_16784.ZerothOrderAlgo.queries`,
  `Papers.arxiv_2308_16784.ZerothOrderAlgo.queries_def`,
  `Papers.arxiv_2308_16784.ZerothOrderAlgo.run`,
  `Papers.arxiv_2308_16784.ZerothOrderAlgo.run_def`,
  `Papers.arxiv_2308_16784.ZerothOrderAlgo.queries_eq_of_eq_on_queries`,
  `Papers.arxiv_2308_16784.ZerothOrderAlgo.run_eq_of_eq_on_queries`,
  `Papers.arxiv_2308_16784.exampleZerothOrderAlgo`,
  `Papers.arxiv_2308_16784.exampleZerothOrderAlgo_queries_zero`,
  `Papers.arxiv_2308_16784.exampleZerothOrderAlgo_queries_one`,
  `Papers.arxiv_2308_16784.exampleZerothOrderAlgo_run`,
  `Papers.arxiv_2308_16784.exampleZerothOrderAlgo_adaptive`,
  `Papers.arxiv_2308_16784.exists_exampleZerothOrderAlgo_lower_bound`.
* **Query complexity lower bounds**: `Papers.arxiv_2308_16784.query_complexity_lower_bound_of_lt`,
  `Papers.arxiv_2308_16784.query_complexity_lower_bound`,
  `Papers.arxiv_2308_16784.query_complexity_lower_bound_nonadaptive`,
  `Papers.arxiv_2308_16784.lt_sSup_query_complexity_error`.

## Source correspondence

From `DEKI.tex`:
* Section 1 (`\label{eq:TikReg}`, lines 56–60) and Section 3.4 (`\label{prop:complexity}`,
  lines 567–589): adaptive zeroth-order algorithms and the lower bound requiring more than
  `d_u / 2` queries (`ZerothOrderAlgo`, `query_complexity_lower_bound`,
  `query_complexity_lower_bound_nonadaptive`, `lt_sSup_query_complexity_error`).
* Appendix A.4 (`\label{eq:pfOptSoluForm}`, lines 1013–1167): closed-form Tikhonov minimizer
  (`tikhonovOptLinear`, `isMinOn_tikhonovOptLinear`, `eq_tikhonovOptLinear_of_isMin`)
  and adversarial indistinguishability argument (`query_complexity_lower_bound_of_lt`, proved
  via a rank-1 perturbation orthogonal to the adaptive query span).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_16784

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace

/-! ### Tikhonov optimal solution for linear forward maps -/

section TikhonovLinear

/-- Tikhonov regularized least-squares objective
`(1 / 2) * ‖y - G u‖² + (1 / 2) * ‖u‖²` for a linear forward map `G` with prior precision `I`. -/
noncomputable def tikhonovLossLinear {d_u d_y : ℕ} (G : Matrix (Fin d_y) (Fin d_u) ℝ)
    (y : EuclideanSpace ℝ (Fin d_y)) (u : EuclideanSpace ℝ (Fin d_u)) : ℝ :=
  (1 / 2 : ℝ) * ‖y - WithLp.toLp 2 (G *ᵥ u.ofLp)‖ ^ 2 + (1 / 2 : ℝ) * ‖u‖ ^ 2

/-- Unfolding lemma for `tikhonovLossLinear`. -/
theorem tikhonovLossLinear_def {d_u d_y : ℕ} (G : Matrix (Fin d_y) (Fin d_u) ℝ)
    (y : EuclideanSpace ℝ (Fin d_y)) (u : EuclideanSpace ℝ (Fin d_u)) :
    tikhonovLossLinear G y u =
      (1 / 2 : ℝ) * ‖y - WithLp.toLp 2 (G *ᵥ u.ofLp)‖ ^ 2 + (1 / 2 : ℝ) * ‖u‖ ^ 2 :=
  rfl

/-- Closed-form minimizer `(Gᵀ * G + 1)⁻¹ * Gᵀ * y` of `tikhonovLossLinear`. -/
noncomputable def tikhonovOptLinear {d_u d_y : ℕ} (G : Matrix (Fin d_y) (Fin d_u) ℝ)
    (y : EuclideanSpace ℝ (Fin d_y)) : EuclideanSpace ℝ (Fin d_u) :=
  WithLp.toLp 2 (((Gᵀ * G + 1)⁻¹ * Gᵀ) *ᵥ y.ofLp)

/-- Unfolding lemma for `tikhonovOptLinear`. -/
theorem tikhonovOptLinear_def {d_u d_y : ℕ} (G : Matrix (Fin d_y) (Fin d_u) ℝ)
    (y : EuclideanSpace ℝ (Fin d_y)) :
    tikhonovOptLinear G y = WithLp.toLp 2 (((Gᵀ * G + 1)⁻¹ * Gᵀ) *ᵥ y.ofLp) :=
  rfl

/-- The Tikhonov minimizer for the zero forward map vanishes. -/
@[simp]
theorem tikhonovOptLinear_zero {d_u d_y : ℕ} (y : EuclideanSpace ℝ (Fin d_y)) :
    tikhonovOptLinear (0 : Matrix (Fin d_y) (Fin d_u) ℝ) y = 0 := by
  simp [tikhonovOptLinear]

/-- For any real matrix `G`, the regularized normal matrix `Gᵀ * G + 1` is positive definite. -/
theorem posDef_transpose_mul_self_add_one {d_u d_y : ℕ}
    (G : Matrix (Fin d_y) (Fin d_u) ℝ) : (Gᵀ * G + 1).PosDef := by
  have hpsd : (Gᵀ * G).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self G
  exact Matrix.PosDef.posSemidef_add hpsd Matrix.PosDef.one

private lemma normalEq_tikhonovOptLinear {d_u d_y : ℕ}
    (G : Matrix (Fin d_y) (Fin d_u) ℝ) (y : EuclideanSpace ℝ (Fin d_y)) :
    Gᵀ *ᵥ (G *ᵥ (tikhonovOptLinear G y).ofLp - y.ofLp) +
      (tikhonovOptLinear G y).ofLp = 0 := by
  have hunit : IsUnit (Gᵀ * G + 1).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (posDef_transpose_mul_self_add_one G).isUnit
  have hmul :
      (Gᵀ * G + 1) *ᵥ (tikhonovOptLinear G y).ofLp = Gᵀ *ᵥ y.ofLp := by
    rw [tikhonovOptLinear_def]
    simp only
    rw [WithLp.ofLp_toLp, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hunit, Matrix.one_mul]
  have hsplit :
      (Gᵀ * G + 1) *ᵥ (tikhonovOptLinear G y).ofLp =
        Gᵀ *ᵥ (G *ᵥ (tikhonovOptLinear G y).ofLp) + (tikhonovOptLinear G y).ofLp := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
  calc
    Gᵀ *ᵥ (G *ᵥ (tikhonovOptLinear G y).ofLp - y.ofLp) + (tikhonovOptLinear G y).ofLp =
        (Gᵀ *ᵥ (G *ᵥ (tikhonovOptLinear G y).ofLp) + (tikhonovOptLinear G y).ofLp) -
          Gᵀ *ᵥ y.ofLp := by
      rw [Matrix.mulVec_sub]
      abel
    _ = 0 := by
      rw [← hsplit, hmul, sub_self]

/-- Exact quadratic excess of `tikhonovLossLinear` around `tikhonovOptLinear`. -/
theorem tikhonovLossLinear_sub_opt {d_u d_y : ℕ} (G : Matrix (Fin d_y) (Fin d_u) ℝ)
    (y : EuclideanSpace ℝ (Fin d_y)) (u : EuclideanSpace ℝ (Fin d_u)) :
    tikhonovLossLinear G y u - tikhonovLossLinear G y (tikhonovOptLinear G y) =
      (1 / 2 : ℝ) * ‖WithLp.toLp 2 (G *ᵥ (u - tikhonovOptLinear G y).ofLp)‖ ^ 2 +
        (1 / 2 : ℝ) * ‖u - tikhonovOptLinear G y‖ ^ 2 := by
  set uOpt := tikhonovOptLinear G y
  set h := u - uOpt
  set GuOpt : EuclideanSpace ℝ (Fin d_y) := WithLp.toLp 2 (G *ᵥ uOpt.ofLp)
  set Gh : EuclideanSpace ℝ (Fin d_y) := WithLp.toLp 2 (G *ᵥ h.ofLp)
  have hu : u = uOpt + h := (add_sub_cancel uOpt u).symm
  have hGu : WithLp.toLp 2 (G *ᵥ u.ofLp) = GuOpt + Gh := by
    apply WithLp.ofLp_injective 2
    change G *ᵥ u.ofLp = G *ᵥ uOpt.ofLp + G *ᵥ h.ofLp
    rw [← Matrix.mulVec_add]
    congr 1
    ext j
    simp [h]
  have hyGu : y - WithLp.toLp 2 (G *ᵥ u.ofLp) = (y - GuOpt) - Gh := by
    rw [hGu, sub_add_eq_sub_sub]
  have hcross : ⟪uOpt, h⟫_ℝ - ⟪y - GuOpt, Gh⟫_ℝ = 0 := by
    have h1 : ⟪uOpt, h⟫_ℝ = uOpt.ofLp ⬝ᵥ h.ofLp := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    have h2 :
        ⟪y - GuOpt, Gh⟫_ℝ = (y.ofLp - G *ᵥ uOpt.ofLp) ⬝ᵥ (G *ᵥ h.ofLp) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      rfl
    have h3 :
        (G *ᵥ uOpt.ofLp - y.ofLp) ⬝ᵥ (G *ᵥ h.ofLp) =
          (Gᵀ *ᵥ (G *ᵥ uOpt.ofLp - y.ofLp)) ⬝ᵥ h.ofLp := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rw [h1, h2, sub_eq_add_neg, ← neg_dotProduct, neg_sub, h3, ← add_dotProduct, add_comm]
    rw [normalEq_tikhonovOptLinear G y, zero_dotProduct]
  rw [tikhonovLossLinear_def, tikhonovLossLinear_def, hyGu]
  nth_rw 1 [hu]
  rw [norm_sub_sq_real, norm_add_sq_real]
  linarith

/-- `tikhonovOptLinear G y` is a global minimizer of `tikhonovLossLinear G y`. -/
theorem isMinOn_tikhonovOptLinear {d_u d_y : ℕ} (G : Matrix (Fin d_y) (Fin d_u) ℝ)
    (y : EuclideanSpace ℝ (Fin d_y)) :
    IsMinOn (tikhonovLossLinear G y) Set.univ (tikhonovOptLinear G y) := by
  rw [isMinOn_univ_iff]
  intro u
  have hsub := tikhonovLossLinear_sub_opt G y u
  have hnonneg :
      0 ≤ (1 / 2 : ℝ) * ‖WithLp.toLp 2 (G *ᵥ (u - tikhonovOptLinear G y).ofLp)‖ ^ 2 +
        (1 / 2 : ℝ) * ‖u - tikhonovOptLinear G y‖ ^ 2 := by
    positivity
  linarith

/-- `tikhonovOptLinear G y` is the unique global minimizer of `tikhonovLossLinear G y`. -/
theorem eq_tikhonovOptLinear_of_isMin {d_u d_y : ℕ} (G : Matrix (Fin d_y) (Fin d_u) ℝ)
    (y : EuclideanSpace ℝ (Fin d_y)) {u : EuclideanSpace ℝ (Fin d_u)}
    (hu : IsMinOn (tikhonovLossLinear G y) Set.univ u) :
    u = tikhonovOptLinear G y := by
  have hle : tikhonovLossLinear G y u ≤ tikhonovLossLinear G y (tikhonovOptLinear G y) :=
    isMinOn_univ_iff.mp hu (tikhonovOptLinear G y)
  have hsub := tikhonovLossLinear_sub_opt G y u
  have hfirst :
      0 ≤ (1 / 2 : ℝ) * ‖WithLp.toLp 2 (G *ᵥ (u - tikhonovOptLinear G y).ofLp)‖ ^ 2 := by
    positivity
  have hnorm_sq : ‖u - tikhonovOptLinear G y‖ ^ 2 ≤ 0 := by linarith
  have hnorm : ‖u - tikhonovOptLinear G y‖ = 0 := by
    nlinarith [norm_nonneg (u - tikhonovOptLinear G y)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

/-- Uniform norm bound `‖tikhonovOptLinear G y‖ ≤ (1 / 2) * ‖y‖` valid for all `G`. -/
theorem norm_tikhonovOptLinear_le {d_u d_y : ℕ} (G : Matrix (Fin d_y) (Fin d_u) ℝ)
    (y : EuclideanSpace ℝ (Fin d_y)) :
    ‖tikhonovOptLinear G y‖ ≤ (1 / 2 : ℝ) * ‖y‖ := by
  set uOpt := tikhonovOptLinear G y
  set Gu : EuclideanSpace ℝ (Fin d_y) := WithLp.toLp 2 (G *ᵥ uOpt.ofLp)
  have hdot :
      (G *ᵥ uOpt.ofLp - y.ofLp) ⬝ᵥ (G *ᵥ uOpt.ofLp) + uOpt.ofLp ⬝ᵥ uOpt.ofLp = 0 := by
    have h := congr_arg (fun v ↦ v ⬝ᵥ uOpt.ofLp) (normalEq_tikhonovOptLinear G y)
    simpa [add_dotProduct, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose] using h
  have hnorm_id : ‖Gu‖ ^ 2 + ‖uOpt‖ ^ 2 = ⟪y, Gu⟫_ℝ := by
    have hGu : Gu.ofLp ⬝ᵥ Gu.ofLp = ‖Gu‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    have huOpt : uOpt.ofLp ⬝ᵥ uOpt.ofLp = ‖uOpt‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    have hyGu : y.ofLp ⬝ᵥ Gu.ofLp = ⟪y, Gu⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    rw [sub_dotProduct] at hdot
    change Gu.ofLp ⬝ᵥ Gu.ofLp - y.ofLp ⬝ᵥ Gu.ofLp + uOpt.ofLp ⬝ᵥ uOpt.ofLp = 0 at hdot
    linarith
  have hcs : ⟪y, Gu⟫_ℝ ≤ ‖y‖ * ‖Gu‖ := real_inner_le_norm y Gu
  have hsq_nonneg : 0 ≤ (‖Gu‖ - (1 / 2 : ℝ) * ‖y‖) ^ 2 := sq_nonneg _
  have hsq_le : ‖uOpt‖ ^ 2 ≤ ((1 / 2 : ℝ) * ‖y‖) ^ 2 := by linarith
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq_le

end TikhonovLinear

/-! ### Adaptive zeroth-order algorithms -/

section ZerothOrderAlgo

/-- An adaptive `n`-query zeroth-order algorithm for solving inverse problems in
`EuclideanSpace ℝ (Fin d_u)` from observations in `EuclideanSpace ℝ (Fin d_y)` using black-box
evaluations of the forward map. -/
@[ext]
structure ZerothOrderAlgo (d_u d_y n : ℕ) where
  /-- Adaptive rule selecting query `i` from `y` and all previous queries and evaluations. -/
  queryRule : (i : Fin n) → EuclideanSpace ℝ (Fin d_y) →
    (Fin i → EuclideanSpace ℝ (Fin d_u)) → (Fin i → EuclideanSpace ℝ (Fin d_y)) →
    EuclideanSpace ℝ (Fin d_u)
  /-- Final estimator combining all `n` query points, evaluations, and observation `y`. -/
  output : (Fin n → EuclideanSpace ℝ (Fin d_u)) → (Fin n → EuclideanSpace ℝ (Fin d_y)) →
    EuclideanSpace ℝ (Fin d_y) → EuclideanSpace ℝ (Fin d_u)

/-- Adaptive sequence of `n` query points generated by `alg` on forward map `G` and data `y`. -/
def ZerothOrderAlgo.queries {d_u d_y n : ℕ} (alg : ZerothOrderAlgo d_u d_y n)
    (G : EuclideanSpace ℝ (Fin d_u) → EuclideanSpace ℝ (Fin d_y))
    (y : EuclideanSpace ℝ (Fin d_y)) (i : Fin n) : EuclideanSpace ℝ (Fin d_u) :=
  (Nat.lt_wfRel.wf.fix (C := fun k ↦ k < n → EuclideanSpace ℝ (Fin d_u))
    (fun k rec hk ↦
      alg.queryRule ⟨k, hk⟩ y
        (fun j ↦ rec j.1 j.2 (lt_trans j.2 hk))
        (fun j ↦ G (rec j.1 j.2 (lt_trans j.2 hk))))) i.1 i.2

/-- Recursive evaluation equation for `ZerothOrderAlgo.queries`. -/
theorem ZerothOrderAlgo.queries_def {d_u d_y n : ℕ} (alg : ZerothOrderAlgo d_u d_y n)
    (G : EuclideanSpace ℝ (Fin d_u) → EuclideanSpace ℝ (Fin d_y))
    (y : EuclideanSpace ℝ (Fin d_y)) (i : Fin n) :
    alg.queries G y i =
      alg.queryRule i y
        (fun j ↦ alg.queries G y ⟨j.1, lt_trans j.2 i.2⟩)
        (fun j ↦ G (alg.queries G y ⟨j.1, lt_trans j.2 i.2⟩)) := by
  unfold ZerothOrderAlgo.queries
  rw [WellFounded.fix_eq]

/-- Execution of an adaptive zeroth-order algorithm `alg` on forward map `G` and observation `y`. -/
def ZerothOrderAlgo.run {d_u d_y n : ℕ} (alg : ZerothOrderAlgo d_u d_y n)
    (G : EuclideanSpace ℝ (Fin d_u) → EuclideanSpace ℝ (Fin d_y))
    (y : EuclideanSpace ℝ (Fin d_y)) : EuclideanSpace ℝ (Fin d_u) :=
  alg.output (alg.queries G y) (fun i ↦ G (alg.queries G y i)) y

/-- Unfolding lemma for `ZerothOrderAlgo.run`. -/
theorem ZerothOrderAlgo.run_def {d_u d_y n : ℕ} (alg : ZerothOrderAlgo d_u d_y n)
    (G : EuclideanSpace ℝ (Fin d_u) → EuclideanSpace ℝ (Fin d_y))
    (y : EuclideanSpace ℝ (Fin d_y)) :
    alg.run G y = alg.output (alg.queries G y) (fun i ↦ G (alg.queries G y i)) y :=
  rfl

/-- If `G` and `G'` agree on all queries made by `alg` under `G'`, then `alg` generates the
identical sequence of queries under `G`. -/
theorem ZerothOrderAlgo.queries_eq_of_eq_on_queries {d_u d_y n : ℕ}
    (alg : ZerothOrderAlgo d_u d_y n)
    {G G' : EuclideanSpace ℝ (Fin d_u) → EuclideanSpace ℝ (Fin d_y)}
    {y : EuclideanSpace ℝ (Fin d_y)}
    (hG : ∀ i : Fin n, G (alg.queries G' y i) = G' (alg.queries G' y i)) :
    alg.queries G y = alg.queries G' y := by
  have hmain : ∀ k (hk : k < n), alg.queries G y ⟨k, hk⟩ = alg.queries G' y ⟨k, hk⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      rw [alg.queries_def G y ⟨k, hk⟩, alg.queries_def G' y ⟨k, hk⟩]
      have hprev :
          (fun j : Fin k ↦ alg.queries G y ⟨j.1, lt_trans j.2 hk⟩) =
            fun j : Fin k ↦ alg.queries G' y ⟨j.1, lt_trans j.2 hk⟩ := by
        funext j
        exact ih j.1 j.2 (lt_trans j.2 hk)
      have hvals :
          (fun j : Fin k ↦ G (alg.queries G y ⟨j.1, lt_trans j.2 hk⟩)) =
            fun j : Fin k ↦ G' (alg.queries G' y ⟨j.1, lt_trans j.2 hk⟩) := by
        funext j
        rw [ih j.1 j.2 (lt_trans j.2 hk), hG ⟨j.1, lt_trans j.2 hk⟩]
      congr 1
  funext i
  exact hmain i.1 i.2

/-- If `G` and `G'` agree on all queries made by `alg` under `G'`, then
`alg.run G y = alg.run G' y`. -/
theorem ZerothOrderAlgo.run_eq_of_eq_on_queries {d_u d_y n : ℕ}
    (alg : ZerothOrderAlgo d_u d_y n)
    {G G' : EuclideanSpace ℝ (Fin d_u) → EuclideanSpace ℝ (Fin d_y)}
    {y : EuclideanSpace ℝ (Fin d_y)}
    (hG : ∀ i : Fin n, G (alg.queries G' y i) = G' (alg.queries G' y i)) :
    alg.run G y = alg.run G' y := by
  have hq : alg.queries G y = alg.queries G' y := alg.queries_eq_of_eq_on_queries hG
  rw [alg.run_def, alg.run_def, hq]
  have hy :
      (fun i : Fin n ↦ G (alg.queries G' y i)) = fun i : Fin n ↦ G' (alg.queries G' y i) := by
    funext i
    exact hG i
  rw [hy]

/-- Concrete nontrivial adaptive 2-query zeroth-order algorithm in dimension `d_u = 4, d_y = 2`. -/
noncomputable def exampleZerothOrderAlgo : ZerothOrderAlgo 4 2 2 where
  queryRule i y prevU prevY :=
    if h : i.1 = 0 then
      WithLp.toLp 2 ![1, 0, 0, 0]
    else
      prevU ⟨0, Nat.pos_of_ne_zero h⟩ +
        ⟪y, prevY ⟨0, Nat.pos_of_ne_zero h⟩⟫_ℝ • WithLp.toLp 2 ![0, 1, 0, 0]
  output U Y y :=
    WithLp.toLp 2 ![U 0 0, U 1 1, Y 1 0 - y 0, Y 0 1]

/-- First query of `exampleZerothOrderAlgo`. -/
theorem exampleZerothOrderAlgo_queries_zero
    (G : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 2)) (y : EuclideanSpace ℝ (Fin 2)) :
    exampleZerothOrderAlgo.queries G y 0 = WithLp.toLp 2 ![1, 0, 0, 0] := by
  rw [ZerothOrderAlgo.queries_def]
  simp [exampleZerothOrderAlgo]

/-- Second query of `exampleZerothOrderAlgo`, showing adaptive dependence on `G(u_0)` and
`y`. -/
theorem exampleZerothOrderAlgo_queries_one
    (G : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 2)) (y : EuclideanSpace ℝ (Fin 2)) :
    exampleZerothOrderAlgo.queries G y 1 =
      WithLp.toLp 2 ![1, 0, 0, 0] +
        ⟪y, G (WithLp.toLp 2 ![1, 0, 0, 0])⟫_ℝ • WithLp.toLp 2 ![0, 1, 0, 0] := by
  rw [ZerothOrderAlgo.queries_def]
  change exampleZerothOrderAlgo.queries G y ⟨0, by omega⟩ +
      ⟪y, G (exampleZerothOrderAlgo.queries G y ⟨0, by omega⟩)⟫_ℝ •
        WithLp.toLp 2 ![0, 1, 0, 0] = _
  rw [show (⟨0, by omega⟩ : Fin 2) = 0 from rfl, exampleZerothOrderAlgo_queries_zero]

/-- Output evaluation for `exampleZerothOrderAlgo`. -/
theorem exampleZerothOrderAlgo_run
    (G : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 2)) (y : EuclideanSpace ℝ (Fin 2)) :
    exampleZerothOrderAlgo.run G y =
      WithLp.toLp 2
        ![exampleZerothOrderAlgo.queries G y 0 0,
          exampleZerothOrderAlgo.queries G y 1 1,
          G (exampleZerothOrderAlgo.queries G y 1) 0 - y 0,
          G (exampleZerothOrderAlgo.queries G y 0) 1] := by
  rfl

end ZerothOrderAlgo

/-! ### Query complexity lower bound -/

section ComplexityLowerBound

private lemma rankOne_mulVec {d_u d_y : ℕ}
    (y : EuclideanSpace ℝ (Fin d_y)) (w u : EuclideanSpace ℝ (Fin d_u)) :
    WithLp.toLp 2 ((‖y‖⁻¹ • Matrix.vecMulVec y.ofLp w.ofLp) *ᵥ u.ofLp) =
      (‖y‖⁻¹ * ⟪w, u⟫_ℝ) • y := by
  ext i
  have hinner : w.ofLp ⬝ᵥ u.ofLp = ⟪w, u⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  rw [WithLp.ofLp_toLp, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec]
  simp only [Pi.smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
    hinner, PiLp.smul_apply]
  ring

private lemma l2OpNorm_rankOne_le_one {d_u d_y : ℕ}
    (y : EuclideanSpace ℝ (Fin d_y)) {w : EuclideanSpace ℝ (Fin d_u)} (hw : ‖w‖ = 1) :
    ‖‖y‖⁻¹ • Matrix.vecMulVec y.ofLp w.ofLp‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
  have happ :
      ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin d_y) (n := Fin d_u)).trans
        LinearMap.toContinuousLinearMap) (‖y‖⁻¹ • Matrix.vecMulVec y.ofLp w.ofLp) u =
        WithLp.toLp 2 ((‖y‖⁻¹ • Matrix.vecMulVec y.ofLp w.ofLp) *ᵥ u.ofLp) := rfl
  rw [happ, rankOne_mulVec, norm_smul, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg y))]
  by_cases hy : y = 0
  · simp [hy]
  · have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hinv : ‖y‖⁻¹ * |⟪w, u⟫_ℝ| * ‖y‖ = |⟪w, u⟫_ℝ| := by
      field_simp [hypos.ne']
    rw [hinv, one_mul]
    simpa [hw] using abs_real_inner_le_norm w u

private lemma transpose_rankOne_mulVec {d_u d_y : ℕ}
    (y : EuclideanSpace ℝ (Fin d_y)) (w : EuclideanSpace ℝ (Fin d_u)) (v : Fin d_y → ℝ) :
    (‖y‖⁻¹ • Matrix.vecMulVec y.ofLp w.ofLp)ᵀ *ᵥ v =
      (‖y‖⁻¹ * (y.ofLp ⬝ᵥ v)) • w.ofLp := by
  rw [Matrix.transpose_smul, Matrix.transpose_vecMulVec, Matrix.smul_mulVec,
    Matrix.vecMulVec_mulVec]
  ext i
  simp [smul_eq_mul, mul_assoc]

private lemma tikhonovOptLinear_rankOne {d_u d_y : ℕ}
    {y : EuclideanSpace ℝ (Fin d_y)} (hy : y ≠ 0)
    {w : EuclideanSpace ℝ (Fin d_u)} (hw : ‖w‖ = 1) :
    tikhonovOptLinear (‖y‖⁻¹ • Matrix.vecMulVec y.ofLp w.ofLp) y =
      ((1 / 2 : ℝ) * ‖y‖) • w := by
  set G₁ : Matrix (Fin d_y) (Fin d_u) ℝ := ‖y‖⁻¹ • Matrix.vecMulVec y.ofLp w.ofLp
  have hy_norm : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  have hy_dot : y.ofLp ⬝ᵥ y.ofLp = ‖y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have hw_dot : w.ofLp ⬝ᵥ w.ofLp = 1 := by
    have hinner : w.ofLp ⬝ᵥ w.ofLp = ⟪w, w⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [hinner, real_inner_self_eq_norm_sq, hw, one_pow]
  have hG₁w : G₁ *ᵥ w.ofLp = ‖y‖⁻¹ • y.ofLp := by
    have h1 := congr_arg WithLp.ofLp (rankOne_mulVec y w w)
    rw [WithLp.ofLp_toLp, WithLp.ofLp_smul, real_inner_self_eq_norm_sq, hw, one_pow, mul_one] at h1
    exact h1
  have hG₁Ty : G₁ᵀ *ᵥ y.ofLp = ‖y‖ • w.ofLp := by
    rw [transpose_rankOne_mulVec, hy_dot]
    congr 1
    field_simp [hy_norm]
  have hG₁TG₁w : G₁ᵀ *ᵥ (G₁ *ᵥ w.ofLp) = w.ofLp := by
    rw [hG₁w, Matrix.mulVec_smul, hG₁Ty, smul_smul, inv_mul_cancel₀ hy_norm, one_smul]
  have hsys : (G₁ᵀ * G₁ + 1) *ᵥ (((1 / 2 : ℝ) * ‖y‖) • w.ofLp) = G₁ᵀ *ᵥ y.ofLp := by
    rw [Matrix.mulVec_smul, Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
      hG₁TG₁w, hG₁Ty]
    ext i
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  have hunit : IsUnit (G₁ᵀ * G₁ + 1).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (posDef_transpose_mul_self_add_one G₁).isUnit
  have hsol : ((1 / 2 : ℝ) * ‖y‖) • w.ofLp = ((G₁ᵀ * G₁ + 1)⁻¹ * G₁ᵀ) *ᵥ y.ofLp := by
    calc
      ((1 / 2 : ℝ) * ‖y‖) • w.ofLp =
          ((G₁ᵀ * G₁ + 1)⁻¹ * (G₁ᵀ * G₁ + 1)) *ᵥ (((1 / 2 : ℝ) * ‖y‖) • w.ofLp) := by
        rw [Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
      _ = (G₁ᵀ * G₁ + 1)⁻¹ *ᵥ (G₁ᵀ *ᵥ y.ofLp) := by
        rw [← Matrix.mulVec_mulVec, hsys]
      _ = ((G₁ᵀ * G₁ + 1)⁻¹ * G₁ᵀ) *ᵥ y.ofLp := by
        rw [Matrix.mulVec_mulVec]
  ext i
  rw [tikhonovOptLinear_def, WithLp.ofLp_toLp, ← hsol]
  rfl

/-- Strict query-count lower bound: whenever `n < d_u` and `y ≠ 0`, every adaptive `n`-query
zeroth-order algorithm incurs Tikhonov solution error at least `(1 / 4) * ‖y‖` on some linear
forward map `G` with `‖G‖ ≤ 2`. -/
theorem query_complexity_lower_bound_of_lt {d_u d_y n : ℕ} (hn : n < d_u)
    (alg : ZerothOrderAlgo d_u d_y n) {y : EuclideanSpace ℝ (Fin d_y)} (hy : y ≠ 0) :
    ∃ G : Matrix (Fin d_y) (Fin d_u) ℝ,
      ‖G‖ ≤ 2 ∧
        (1 / 4 : ℝ) * ‖y‖ ≤
          ‖alg.run (fun u ↦ WithLp.toLp 2 (G *ᵥ u.ofLp)) y - tikhonovOptLinear G y‖ := by
  let f₀ : EuclideanSpace ℝ (Fin d_u) → EuclideanSpace ℝ (Fin d_y) :=
    fun u ↦ WithLp.toLp 2 ((0 : Matrix (Fin d_y) (Fin d_u) ℝ) *ᵥ u.ofLp)
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin d_u)) :=
    Submodule.span ℝ (Set.range (alg.queries f₀ y))
  have hS_dim : Module.finrank ℝ S ≤ n := by
    simpa [Set.finrank] using (finrank_range_le_card (R := ℝ) (alg.queries f₀ y))
  have hsum_dim : Module.finrank ℝ S + Module.finrank ℝ Sᗮ = d_u := by
    rw [S.finrank_add_finrank_orthogonal, finrank_euclideanSpace_fin]
  have horth_pos : 0 < Module.finrank ℝ Sᗮ := by omega
  have horth_ne_bot : Sᗮ ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at horth_pos
    exact lt_irrefl 0 horth_pos
  obtain ⟨w₀, hw₀_mem, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne_bot
  let w : EuclideanSpace ℝ (Fin d_u) := ‖w₀‖⁻¹ • w₀
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw₀_ne)]
  have hw_mem : w ∈ Sᗮ := Sᗮ.smul_mem ‖w₀‖⁻¹ hw₀_mem
  let G₁ : Matrix (Fin d_y) (Fin d_u) ℝ := ‖y‖⁻¹ • Matrix.vecMulVec y.ofLp w.ofLp
  let f₁ : EuclideanSpace ℝ (Fin d_u) → EuclideanSpace ℝ (Fin d_y) :=
    fun u ↦ WithLp.toLp 2 (G₁ *ᵥ u.ofLp)
  have heq_queries : ∀ i : Fin n, f₁ (alg.queries f₀ y i) = f₀ (alg.queries f₀ y i) := by
    intro i
    have hi_mem : alg.queries f₀ y i ∈ S := Submodule.subset_span (Set.mem_range_self i)
    have hinner : ⟪w, alg.queries f₀ y i⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal' S w).mp hw_mem _ hi_mem
    have hf₀ : f₀ (alg.queries f₀ y i) = 0 := by
      ext j
      simp [f₀]
    rw [hf₀]
    change WithLp.toLp 2 (G₁ *ᵥ (alg.queries f₀ y i).ofLp) = 0
    rw [rankOne_mulVec, hinner, mul_zero, zero_smul]
  have hrun_eq : alg.run f₁ y = alg.run f₀ y := alg.run_eq_of_eq_on_queries heq_queries
  have hdist : ‖tikhonovOptLinear (0 : Matrix (Fin d_y) (Fin d_u) ℝ) y -
      tikhonovOptLinear G₁ y‖ = (1 / 2 : ℝ) * ‖y‖ := by
    rw [tikhonovOptLinear_zero, tikhonovOptLinear_rankOne hy hw_norm, zero_sub, norm_neg,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), hw_norm, mul_one]
  have htri :
      (1 / 2 : ℝ) * ‖y‖ ≤
        ‖alg.run f₀ y - tikhonovOptLinear (0 : Matrix (Fin d_y) (Fin d_u) ℝ) y‖ +
          ‖alg.run f₁ y - tikhonovOptLinear G₁ y‖ := by
    calc
      (1 / 2 : ℝ) * ‖y‖ =
          ‖tikhonovOptLinear (0 : Matrix (Fin d_y) (Fin d_u) ℝ) y - tikhonovOptLinear G₁ y‖ :=
        hdist.symm
      _ = ‖(alg.run f₁ y - tikhonovOptLinear G₁ y) -
            (alg.run f₀ y - tikhonovOptLinear (0 : Matrix (Fin d_y) (Fin d_u) ℝ) y)‖ := by
        rw [hrun_eq, sub_sub_sub_cancel_left]
      _ ≤ ‖alg.run f₁ y - tikhonovOptLinear G₁ y‖ +
            ‖alg.run f₀ y - tikhonovOptLinear (0 : Matrix (Fin d_y) (Fin d_u) ℝ) y‖ :=
        norm_sub_le _ _
      _ = ‖alg.run f₀ y - tikhonovOptLinear (0 : Matrix (Fin d_y) (Fin d_u) ℝ) y‖ +
            ‖alg.run f₁ y - tikhonovOptLinear G₁ y‖ :=
        add_comm _ _
  by_cases h0 :
      (1 / 4 : ℝ) * ‖y‖ ≤
        ‖alg.run f₀ y - tikhonovOptLinear (0 : Matrix (Fin d_y) (Fin d_u) ℝ) y‖
  · refine ⟨0, ?_, h0⟩
    simp
  · refine ⟨G₁, (l2OpNorm_rankOne_le_one y hw_norm).trans (by norm_num), ?_⟩
    linarith

/-- Half-dimension query complexity lower bound: for `0 < d_u`, `2 * n ≤ d_u`, and `y ≠ 0`, every
adaptive `n`-query zeroth-order algorithm incurs Tikhonov solution error strictly greater than
`(1 / 10) * ‖y‖` on some linear forward map `G` with `‖G‖ ≤ 2`. -/
theorem query_complexity_lower_bound {d_u d_y n : ℕ} (hd : 0 < d_u) (hn : 2 * n ≤ d_u)
    (alg : ZerothOrderAlgo d_u d_y n) {y : EuclideanSpace ℝ (Fin d_y)} (hy : y ≠ 0) :
    ∃ G : Matrix (Fin d_y) (Fin d_u) ℝ,
      ‖G‖ ≤ 2 ∧
        (1 / 10 : ℝ) * ‖y‖ <
          ‖alg.run (fun u ↦ WithLp.toLp 2 (G *ᵥ u.ofLp)) y - tikhonovOptLinear G y‖ := by
  have hlt : n < d_u := by omega
  obtain ⟨G, hG_norm, hG_err⟩ := query_complexity_lower_bound_of_lt hlt alg hy
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  exact ⟨G, hG_norm, lt_of_lt_of_le (by linarith) hG_err⟩

/-- Non-adaptive matrix specialization of the half-dimension query complexity lower bound: for any
fixed query matrix `U : Matrix (Fin d_u) (Fin n) ℝ` with `0 < d_u`, `2 * n ≤ d_u`, and `y ≠ 0`,
any reconstruction map `A U (G * U) y` fails to achieve accuracy `(1 / 10) * ‖y‖` for some `G` with
`‖G‖ ≤ 2`. -/
theorem query_complexity_lower_bound_nonadaptive {d_u d_y n : ℕ}
    (hd : 0 < d_u) (hn : 2 * n ≤ d_u)
    (A : Matrix (Fin d_u) (Fin n) ℝ → Matrix (Fin d_y) (Fin n) ℝ →
      EuclideanSpace ℝ (Fin d_y) → EuclideanSpace ℝ (Fin d_u))
    (U : Matrix (Fin d_u) (Fin n) ℝ)
    {y : EuclideanSpace ℝ (Fin d_y)} (hy : y ≠ 0) :
    ∃ G : Matrix (Fin d_y) (Fin d_u) ℝ,
      ‖G‖ ≤ 2 ∧ (1 / 10 : ℝ) * ‖y‖ < ‖A U (G * U) y - tikhonovOptLinear G y‖ := by
  let alg : ZerothOrderAlgo d_u d_y n :=
    { queryRule := fun i _ _ _ ↦ WithLp.toLp 2 (U.col i)
      output := fun _ Y y' ↦ A U (Matrix.of fun r c ↦ (Y c).ofLp r) y' }
  obtain ⟨G, hG_norm, hG_err⟩ := query_complexity_lower_bound hd hn alg hy
  have hrun : alg.run (fun u ↦ WithLp.toLp 2 (G *ᵥ u.ofLp)) y = A U (G * U) y := by
    rw [alg.run_def]
    have hq : ∀ i : Fin n,
        alg.queries (fun u ↦ WithLp.toLp 2 (G *ᵥ u.ofLp)) y i = WithLp.toLp 2 (U.col i) := by
      intro i
      rw [alg.queries_def]
    have hmat :
        (Matrix.of fun r c ↦
          (WithLp.toLp 2
            (G *ᵥ (alg.queries (fun u ↦ WithLp.toLp 2 (G *ᵥ u.ofLp)) y c).ofLp)).ofLp r) =
          G * U := by
      ext r c
      rw [Matrix.of_apply, hq c, WithLp.ofLp_toLp, WithLp.ofLp_toLp, Matrix.mulVec,
        Matrix.mul_apply]
      rfl
    change A U (Matrix.of fun r c ↦
      (WithLp.toLp 2
        (G *ᵥ (alg.queries (fun u ↦ WithLp.toLp 2 (G *ᵥ u.ofLp)) y c).ofLp)).ofLp r) y =
      A U (G * U) y
    rw [hmat]
  rw [hrun] at hG_err
  exact ⟨G, hG_norm, hG_err⟩

/-- Supremum formulation of the half-dimension query complexity lower bound whenever the error set
over `{G | ‖G‖ ≤ 2}` is bounded above. -/
theorem lt_sSup_query_complexity_error {d_u d_y n : ℕ} (hd : 0 < d_u) (hn : 2 * n ≤ d_u)
    (alg : ZerothOrderAlgo d_u d_y n) {y : EuclideanSpace ℝ (Fin d_y)} (hy : y ≠ 0)
    (hbdd : BddAbove
      {‖alg.run (fun u ↦ WithLp.toLp 2 (G *ᵥ u.ofLp)) y - tikhonovOptLinear G y‖ |
        (G : Matrix (Fin d_y) (Fin d_u) ℝ) (_ : ‖G‖ ≤ 2)}) :
    (1 / 10 : ℝ) * ‖y‖ <
      sSup {‖alg.run (fun u ↦ WithLp.toLp 2 (G *ᵥ u.ofLp)) y - tikhonovOptLinear G y‖ |
        (G : Matrix (Fin d_y) (Fin d_u) ℝ) (_ : ‖G‖ ≤ 2)} := by
  obtain ⟨G, hG_norm, hG_err⟩ := query_complexity_lower_bound hd hn alg hy
  exact lt_csSup_of_lt hbdd ⟨G, hG_norm, rfl⟩ hG_err

/-- Concrete intended-domain witness applying `query_complexity_lower_bound` to
`exampleZerothOrderAlgo` with `d_u = 4`, `d_y = 2`, and `n = 2`. -/
theorem exists_exampleZerothOrderAlgo_lower_bound :
    ∃ G : Matrix (Fin 2) (Fin 4) ℝ,
      ‖G‖ ≤ 2 ∧
        (1 / 10 : ℝ) * ‖WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)‖ <
          ‖exampleZerothOrderAlgo.run (fun u ↦ WithLp.toLp 2 (G *ᵥ u.ofLp))
              (WithLp.toLp 2 ![1, 0]) -
            tikhonovOptLinear G (WithLp.toLp 2 ![1, 0])‖ := by
  have hy : (WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)) ≠ 0 := by
    intro h
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp at h0
  exact query_complexity_lower_bound (d_u := 4) (d_y := 2) (n := 2) (by decide) (by decide)
    exampleZerothOrderAlgo hy

/-- Concrete adaptive separation witness for `exampleZerothOrderAlgo`: changing the forward
map at the first query changes the second query point. -/
theorem exampleZerothOrderAlgo_adaptive :
    let y₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let G₀ : Matrix (Fin 2) (Fin 4) ℝ := 0
    let G₁ : Matrix (Fin 2) (Fin 4) ℝ :=
      Matrix.of fun r c ↦ if r = 0 ∧ c = 0 then 1 else 0
    exampleZerothOrderAlgo.queries (fun u ↦ WithLp.toLp 2 (G₁ *ᵥ u.ofLp)) y₀ 1 ≠
      exampleZerothOrderAlgo.queries (fun u ↦ WithLp.toLp 2 (G₀ *ᵥ u.ofLp)) y₀ 1 := by
  intro y₀ G₀ G₁ h
  have hcoord := congr_arg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 1) h
  have h1 :
      exampleZerothOrderAlgo.queries (fun u ↦ WithLp.toLp 2 (G₁ *ᵥ u.ofLp)) y₀ 1 1 = 1 := by
    rw [exampleZerothOrderAlgo_queries_one]
    have hmul :
        WithLp.toLp 2 (G₁ *ᵥ (WithLp.toLp 2 (![1, 0, 0, 0] : Fin 4 → ℝ)).ofLp) = y₀ := by
      ext r
      fin_cases r <;> simp [G₁, y₀, Matrix.mulVec, dotProduct]
    rw [hmul, real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq]
    simp [y₀]
  have h0 :
      exampleZerothOrderAlgo.queries (fun u ↦ WithLp.toLp 2 (G₀ *ᵥ u.ofLp)) y₀ 1 1 = 0 := by
    rw [exampleZerothOrderAlgo_queries_one]
    have hmul :
        WithLp.toLp 2 (G₀ *ᵥ (WithLp.toLp 2 (![1, 0, 0, 0] : Fin 4 → ℝ)).ofLp) = 0 := by
      ext r
      simp [G₀]
    rw [hmul, inner_zero_right]
    simp
  rw [h1, h0] at hcoord
  norm_num at hcoord

end ComplexityLowerBound

end Papers.arxiv_2308_16784
