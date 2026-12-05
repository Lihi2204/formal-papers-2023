module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Huang, Ziyang Meng, Jian Sun, Wei Ren,
   "A Unified Distributed Method for Constrained Networked Optimization via Saddle-Point
   Dynamics", arXiv:2307.07318, https://arxiv.org/abs/2307.07318. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_07318.SaddleDynamics

/-!
# Convergence and Ergodic Rates for Primal-Dual OGDA and EG Saddle-Point Dynamics

Formalization of Appendix A (Lemmas 1–3) and Section III.C (Theorems 1–2) of Yi Huang, Ziyang Meng,
Jian Sun, and Wei Ren, *A Unified Distributed Method for Constrained Networked Optimization via
Saddle-Point Dynamics* (`arXiv:2307.07318`).

## Main declarations

- **Appendix A (`Papers.arxiv_2307_07318`)**: `isMonotoneOperatorOn_saddleOperator`,
  `norm_saddleOperator_sub_le`, `norm_saddleOperator_sub_le_global`,
  `saddle_prox_perturbation_norm_sq`, `ergodic_saddleOperator_gap_le`.
- **Section III.C (`Papers.arxiv_2307_07318`)**: `saddle_ogda_convergence_of_lipschitz`,
  `saddle_ogda_convergence_of_lipschitz_global`,
  `ogda_saddle_convergence`,
  `ogda_saddle_convergence_of_lt_inv`, `ogda_saddle_convergence_global`,
  `saddle_eg_convergence_of_lipschitz`, `saddle_eg_convergence_of_lipschitz_global`,
  `eg_saddle_convergence`, `eg_saddle_convergence_of_lt_inv`, `eg_saddle_convergence_global`.

## Source correspondence

Anchored to `Saddle_point_TAC_7r.tex` (`arXiv:2307.07318`): Section III.C and Appendix A
(Lemmas 1–3,
`\eqref{p0}`, `\eqref{lm1}`, Theorems 1–2, `\eqref{th1}`, `\eqref{th2}`, lines 426–449,
638–789).

## Formalization Notes

- **Theorems 1–2 (`\eqref{th1}`, `\eqref{th2}`, lines 432, 442, 748, 788 in `arXiv:2307.07318`)**:
  The paper states $|f(\hat{x}_T, \hat{y}_T) - f(x^*, y^*)| \le \frac{1}{2\alpha T} \|z_0 - z^*\|^2$
  from $f(\hat{x}_T, \hat{y}_T) \le f(\hat{x}_T, y^*)$ and
  $f(\hat{x}_T, \hat{y}_T) \ge f(x^*, \hat{y}_T)$ on line 748, which fail for finite $T$ on
  `[-10, 10]^2` with $f(x, y) = x y$ (`erratum1_eg_ergodic_abs_counterexample`,
  `erratum1_ogda_ergodic_abs_counterexample` in `Examples.lean`). Repaired statements prove sharp
  $O(1/T)$ bounds for the primal-dual gap and both one-sided gaps and
  $f(\hat{x}_T, \hat{y}_T) \to f(x^*, y^*)$.
-/

@[expose] public section

open Filter Set Topology Optimization
open scoped InnerProductSpace Gradient

namespace Papers.arxiv_2307_07318

/-! ### Appendix A — Lemmas 1, 2, and 3 -/

section AppendixALemmas

section AppendixASaddle

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]

/-- **Appendix A, Lemma 1(i)**: `Optimization.saddleOperator f` is monotone on `prodSetLp X Y`. -/
theorem isMonotoneOperatorOn_saddleOperator {X : Set E₁} {Y : Set E₂} {f : E₁ → E₂ → ℝ}
    (hconv : ∀ y ∈ Y, ConvexOn ℝ X (fun x ↦ f x y)) (hconc : ∀ x ∈ X, ConcaveOn ℝ Y (fun y ↦ f x y))
    (hdx : ∀ x ∈ X, ∀ y ∈ Y, DifferentiableAt ℝ (fun x' ↦ f x' y) x)
    (hdy : ∀ x ∈ X, ∀ y ∈ Y, DifferentiableAt ℝ (fun y' ↦ f x y') y) :
    GameTheory.IsMonotoneOperatorOn (prodSetLp X Y) (saddleOperator f) :=
  isMonotoneOperatorOn_saddleGradOp hconv hconc
    (fun x hx y hy ↦
      Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp (hdx x hx y hy).hasGradientAt)
    (fun x hx y hy ↦
      Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp (hdy x hx y hy).hasGradientAt)
/-- **Appendix A, Lemma 1(ii)**: block-Lipschitz gradient bounds on `X × Y` yield operator
Lipschitz continuity of `Optimization.saddleOperator f`. -/
theorem norm_saddleOperator_sub_le {X : Set E₁} {Y : Set E₂} {f : E₁ → E₂ → ℝ}
    {lxx lxy lyx lyy : ℝ}
    (hlxx : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ∀ y ∈ Y,
      ‖∇ (fun x' ↦ f x' y) x₁ - ∇ (fun x' ↦ f x' y) x₂‖ ≤ lxx * ‖x₁ - x₂‖)
    (hlxy : ∀ x ∈ X, ∀ y₁ ∈ Y, ∀ y₂ ∈ Y,
      ‖∇ (fun x' ↦ f x' y₁) x - ∇ (fun x' ↦ f x' y₂) x‖ ≤ lxy * ‖y₁ - y₂‖)
    (hlyx : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ∀ y ∈ Y,
      ‖∇ (fun y' ↦ f x₁ y') y - ∇ (fun y' ↦ f x₂ y') y‖ ≤ lyx * ‖x₁ - x₂‖)
    (hlyy : ∀ x ∈ X, ∀ y₁ ∈ Y, ∀ y₂ ∈ Y,
      ‖∇ (fun y' ↦ f x y') y₁ - ∇ (fun y' ↦ f x y') y₂‖ ≤ lyy * ‖y₁ - y₂‖)
    {z₁ z₂ : WithLp 2 (E₁ × E₂)} (hz₁ : z₁ ∈ prodSetLp X Y) (hz₂ : z₂ ∈ prodSetLp X Y) :
    ‖saddleOperator f z₁ - saddleOperator f z₂‖ ≤
      saddleBlockLipConst lxx lxy lyx lyy * ‖z₁ - z₂‖ :=
  norm_saddleGradOp_sub_le hlxx hlxy hlyx hlyy hz₁ hz₂
/-- Global block-Lipschitz variant of Appendix A Lemma 1(ii) on all of `WithLp 2 (E₁ × E₂)`. -/
theorem norm_saddleOperator_sub_le_global {f : E₁ → E₂ → ℝ} {lxx lxy lyx lyy : ℝ}
    (hlxx : ∀ x₁ x₂ y, ‖∇ (fun x' ↦ f x' y) x₁ - ∇ (fun x' ↦ f x' y) x₂‖ ≤ lxx * ‖x₁ - x₂‖)
    (hlxy : ∀ x y₁ y₂, ‖∇ (fun x' ↦ f x' y₁) x - ∇ (fun x' ↦ f x' y₂) x‖ ≤ lxy * ‖y₁ - y₂‖)
    (hlyx : ∀ x₁ x₂ y, ‖∇ (fun y' ↦ f x₁ y') y - ∇ (fun y' ↦ f x₂ y') y‖ ≤ lyx * ‖x₁ - x₂‖)
    (hlyy : ∀ x y₁ y₂, ‖∇ (fun y' ↦ f x y') y₁ - ∇ (fun y' ↦ f x y') y₂‖ ≤ lyy * ‖y₁ - y₂‖)
    (z₁ z₂ : WithLp 2 (E₁ × E₂)) :
    ‖saddleOperator f z₁ - saddleOperator f z₂‖ ≤
      saddleBlockLipConst lxx lxy lyx lyy * ‖z₁ - z₂‖ :=
  norm_saddleGradOp_sub_le_global hlxx hlxy hlyx hlyy z₁ z₂
/-- **Appendix A, Lemma 3**: Jensen ergodic saddle-gap bound along `z (k + 1)` for `1 ≤ T`. -/
theorem ergodic_saddleOperator_gap_le {X : Set E₁} {Y : Set E₂} {f : E₁ → E₂ → ℝ}
    (hconv : ∀ y ∈ Y, ConvexOn ℝ X (fun x ↦ f x y)) (hconc : ∀ x ∈ X, ConcaveOn ℝ Y (fun y ↦ f x y))
    (hdx : ∀ x ∈ X, ∀ y ∈ Y, DifferentiableAt ℝ (fun x' ↦ f x' y) x)
    (hdy : ∀ x ∈ X, ∀ y ∈ Y, DifferentiableAt ℝ (fun y' ↦ f x y') y)
    {z : ℕ → WithLp 2 (E₁ × E₂)} {T : ℕ} (hT : 1 ≤ T) (hz : ∀ k < T, z (k + 1) ∈ prodSetLp X Y)
    {xStar : E₁} {yStar : E₂} (hxStar : xStar ∈ X) (hyStar : yStar ∈ Y) :
    f ((T : ℝ)⁻¹ • ∑ k ∈ Finset.range T, (z (k + 1)).fst) yStar -
        f xStar ((T : ℝ)⁻¹ • ∑ k ∈ Finset.range T, (z (k + 1)).snd) ≤
      (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T,
        ⟪z (k + 1) - WithLp.toLp 2 (xStar, yStar), saddleOperator f (z (k + 1))⟫_ℝ := by
  have h := saddle_gap_ergodicAvg_le hconv hconc
    (fun x hx y hy ↦
      Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp (hdx x hx y hy).hasGradientAt)
    (fun x hx y hy ↦
      Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp (hdy x hx y hy).hasGradientAt)
    (seq := fun k ↦ z (k + 1)) hT hz (w := WithLp.toLp 2 (xStar, yStar)) ⟨hxStar, hyStar⟩
  rw [ergodicAvg_prod_fst, ergodicAvg_prod_snd, ergodicAvg_def, ergodicAvg_def,
    ← saddleOperator_def] at h
  simpa only [WithLp.toLp_fst, WithLp.toLp_snd] using h

end AppendixASaddle

/-- **Appendix A, Lemma 2**: exact three-point norm identity for the perturbed proximal update
`zSeq (k + 1) = zSeq k - α • F (zSeq (k + 1)) + ε k`. -/
theorem saddle_prox_perturbation_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {F : H → H} {α : ℝ} {zSeq ε : ℕ → H}
    (hstep : ∀ k, zSeq (k + 1) = zSeq k - α • F (zSeq (k + 1)) + ε k) (z : H) (k : ℕ) :
    ‖zSeq (k + 1) - z‖ ^ 2 = ‖zSeq k - z‖ ^ 2 - 2 * α * ⟪zSeq (k + 1) - z, F (zSeq (k + 1))⟫_ℝ -
      ‖zSeq (k + 1) - zSeq k‖ ^ 2 + 2 * ⟪ε k, zSeq (k + 1) - z⟫_ℝ :=
  norm_sub_sq_eq_of_prox_perturbation (hstep k) z

end AppendixALemmas

/-! ### Section III.C — Theorems 1 and 2 (Convergence and Sharp Ergodic Rates) -/

section ConvergenceTheory

variable {E₁ E₂ : Type*}

private lemma abs_saddle_sub_le_norm_operator
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    {X : Set E₁} {Y : Set E₂} {f : E₁ → E₂ → ℝ}
    (hconv : ∀ y ∈ Y, ConvexOn ℝ X (fun x ↦ f x y)) (hconc : ∀ x ∈ X, ConcaveOn ℝ Y (fun y ↦ f x y))
    (hdx : ∀ x ∈ X, ∀ y ∈ Y, DifferentiableAt ℝ (fun x' ↦ f x' y) x)
    (hdy : ∀ x ∈ X, ∀ y ∈ Y, DifferentiableAt ℝ (fun y' ↦ f x y') y)
    {xStar : E₁} {yStar : E₂} (hxStar : xStar ∈ X) (hyStar : yStar ∈ Y)
    (hsaddle : IsSaddlePointOn X Y f xStar yStar) {x : E₁} (hx : x ∈ X) {y : E₂} (hy : y ∈ Y) :
    |f x y - f xStar yStar| ≤
      ‖saddleOperator f (WithLp.toLp 2 (x, y))‖ * (‖x - xStar‖ + ‖y - yStar‖) := by
  have hnorm_fst : ‖∇ (fun u ↦ f u y) x‖ ≤ ‖saddleOperator f (WithLp.toLp 2 (x, y))‖ := by
    have hsq : ‖(saddleOperator f (WithLp.toLp 2 (x, y))).fst‖ ^ 2 ≤
        ‖saddleOperator f (WithLp.toLp 2 (x, y))‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; exact le_add_of_nonneg_right (sq_nonneg _)
    change ‖(saddleOperator f (WithLp.toLp 2 (x, y))).fst‖ ≤ _
    nlinarith [norm_nonneg (saddleOperator f (WithLp.toLp 2 (x, y))).fst,
      norm_nonneg (saddleOperator f (WithLp.toLp 2 (x, y)))]
  have hnorm_snd : ‖∇ (fun v ↦ f x v) y‖ ≤ ‖saddleOperator f (WithLp.toLp 2 (x, y))‖ := by
    have hsq : ‖(saddleOperator f (WithLp.toLp 2 (x, y))).snd‖ ^ 2 ≤
        ‖saddleOperator f (WithLp.toLp 2 (x, y))‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; exact le_add_of_nonneg_left (sq_nonneg _)
    have heq : ‖∇ (fun v ↦ f x v) y‖ = ‖(saddleOperator f (WithLp.toLp 2 (x, y))).snd‖ := by
      simp only [saddleOperator_snd, WithLp.toLp_fst, WithLp.toLp_snd, norm_neg]
    rw [heq]; nlinarith [norm_nonneg (saddleOperator f (WithLp.toLp 2 (x, y))).snd,
      norm_nonneg (saddleOperator f (WithLp.toLp 2 (x, y)))]
  have hdx_g := Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp (hdx x hx y hy).hasGradientAt
  have hdy_g := Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp (hdy x hx y hy).hasGradientAt
  have h1 : f x y - f xStar yStar ≤ ‖saddleOperator f (WithLp.toLp 2 (x, y))‖ * ‖x - xStar‖ := by
    have hg := saddle_gap_le_inner_saddleGradOp (gx := fun a b ↦ ∇ (fun a' ↦ f a' b) a)
      (gy := fun a b ↦ ∇ (fun b' ↦ f a b') b) (z := WithLp.toLp 2 (x, y))
      (w := WithLp.toLp 2 (xStar, y)) ⟨hx, hy⟩ ⟨hxStar, hy⟩ (hconv y hy) (hconc x hx) hdx_g hdy_g
    rw [WithLp.prod_inner_apply] at hg; change f x y - f xStar y ≤
      ⟪x - xStar, ∇ (fun a' ↦ f a' y) x⟫_ℝ + ⟪y - y, -∇ (fun b' ↦ f x b') y⟫_ℝ at hg
    simp only [sub_self, inner_zero_left, add_zero] at hg
    exact (sub_le_sub_left (hsaddle xStar hxStar y hy) _).trans <| hg.trans <|
      ((real_inner_le_norm _ _).trans_eq (mul_comm _ _)).trans
        (mul_le_mul_of_nonneg_right hnorm_fst (norm_nonneg _))
  have h2 : f xStar yStar - f x y ≤ ‖saddleOperator f (WithLp.toLp 2 (x, y))‖ * ‖y - yStar‖ := by
    have hg := saddle_gap_le_inner_saddleGradOp (gx := fun a b ↦ ∇ (fun a' ↦ f a' b) a)
      (gy := fun a b ↦ ∇ (fun b' ↦ f a b') b) (z := WithLp.toLp 2 (x, y))
      (w := WithLp.toLp 2 (x, yStar)) ⟨hx, hy⟩ ⟨hx, hyStar⟩ (hconv y hy) (hconc x hx) hdx_g hdy_g
    rw [WithLp.prod_inner_apply] at hg; change f x yStar - f x y ≤
      ⟪x - x, ∇ (fun a' ↦ f a' y) x⟫_ℝ + ⟪y - yStar, -∇ (fun b' ↦ f x b') y⟫_ℝ at hg
    simp only [sub_self, inner_zero_left, zero_add] at hg
    exact (sub_le_sub_right (hsaddle x hx yStar hyStar) _).trans <| hg.trans <|
      ((real_inner_le_norm _ _).trans_eq (by rw [norm_neg, mul_comm])).trans
        (mul_le_mul_of_nonneg_right hnorm_snd (norm_nonneg _))
  rw [abs_le]; have hM := norm_nonneg (saddleOperator f (WithLp.toLp 2 (x, y)))
  exact ⟨by have := mul_le_mul_of_nonneg_left (norm_nonneg (x - xStar)) hM; linarith,
    by have := mul_le_mul_of_nonneg_left (norm_nonneg (y - yStar)) hM; linarith⟩

private lemma convergence_from_product_vi
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    {X : Set E₁} (hconvX : Convex ℝ X) {Y : Set E₂} (hconvY : Convex ℝ Y) {f : E₁ → E₂ → ℝ}
    (hconv : ∀ y ∈ Y, ConvexOn ℝ X (fun x ↦ f x y)) (hconc : ∀ x ∈ X, ConcaveOn ℝ Y (fun y ↦ f x y))
    (hdx : ∀ x ∈ X, ∀ y ∈ Y, DifferentiableAt ℝ (fun x' ↦ f x' y) x)
    (hdy : ∀ x ∈ X, ∀ y ∈ Y, DifferentiableAt ℝ (fun y' ↦ f x y') y)
    {zSeq zEval : ℕ → WithLp 2 (E₁ × E₂)} {xSeq xEval : ℕ → E₁} {ySeq yEval : ℕ → E₂}
    (hxSeq : xSeq = fun k ↦ (zSeq k).fst) (hySeq : ySeq = fun k ↦ (zSeq k).snd)
    (hxEval : xEval = fun k ↦ (zEval k).fst) (hyEval : yEval = fun k ↦ (zEval k).snd)
    (hz_mem : ∀ k, zEval k ∈ prodSetLp X Y) {z₀ zInf : WithLp 2 (E₁ × E₂)}
    (hzInf_sol : GameTheory.IsVariationalInequalitySol (prodSetLp X Y) (saddleOperator f) zInf)
    (hlim : Tendsto zSeq atTop (𝓝 zInf)) (hlim_eval : Tendsto zEval atTop (𝓝 zInf)) {κ α : ℝ}
    (hlip : ∀ z₁ ∈ prodSetLp X Y, ∀ z₂ ∈ prodSetLp X Y,
      ‖saddleOperator f z₁ - saddleOperator f z₂‖ ≤ κ * ‖z₁ - z₂‖)
    (hvi_bound : ∀ zStar ∈ prodSetLp X Y, ∀ T : ℕ,
      (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T, ⟪zEval k - zStar, saddleOperator f (zEval k)⟫_ℝ ≤
        (2 * α * (T : ℝ))⁻¹ * ‖z₀ - zStar‖ ^ 2) :
    (let xHat : ℕ → E₁ := ergodicAvg xEval; let yHat : ℕ → E₂ := ergodicAvg yEval
    (∃ xInf ∈ X, ∃ yInf ∈ Y, IsSaddlePointOn X Y f xInf yInf ∧
      Tendsto xSeq atTop (𝓝 xInf) ∧ Tendsto ySeq atTop (𝓝 yInf)) ∧
    (∀ xStar ∈ X, ∀ yStar ∈ Y, IsSaddlePointOn X Y f xStar yStar →
      (∀ T : ℕ, 1 ≤ T → let B := (2 * α * (T : ℝ))⁻¹ * (‖z₀.fst - xStar‖ ^ 2 + ‖z₀.snd - yStar‖ ^ 2)
        (0 ≤ f (xHat T) yStar - f xStar (yHat T) ∧ f (xHat T) yStar - f xStar (yHat T) ≤ B) ∧
        (0 ≤ f (xHat T) yStar - f xStar yStar ∧ f (xHat T) yStar - f xStar yStar ≤ B) ∧
        (0 ≤ f xStar yStar - f xStar (yHat T) ∧ f xStar yStar - f xStar (yHat T) ≤ B)) ∧
      Tendsto (fun T ↦ f (xHat T) (yHat T)) atTop (𝓝 (f xStar yStar)))) := by
  have hzInf_sad : IsSaddlePointOn X Y f zInf.fst zInf.snd :=
    (isSaddlePointOn_iff_saddleOperator_vi hzInf_sol.1.1 hzInf_sol.1.2 hconv hconc
      (hdx _ hzInf_sol.1.1 _ hzInf_sol.1.2) (hdy _ hzInf_sol.1.1 _ hzInf_sol.1.2)).mpr
      (by rwa [show WithLp.toLp 2 (zInf.fst, zInf.snd) = zInf from rfl])
  refine ⟨⟨zInf.fst, hzInf_sol.1.1, zInf.snd, hzInf_sol.1.2, hzInf_sad,
    hxSeq ▸ (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 E₁ E₂)).continuousAt.tendsto.comp
      hlim,
    hySeq ▸ (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 E₁ E₂)).continuousAt.tendsto.comp
      hlim⟩, ?_⟩
  intro xStar hxStar yStar hyStar hsaddle; subst hxEval hyEval
  let xH := ergodicAvg fun k ↦ (zEval k).fst; let yH := ergodicAvg fun k ↦ (zEval k).snd
  have hxM : ∀ T, 1 ≤ T → xH T ∈ X :=
    fun _ hT ↦ ergodicAvg_mem_convex hconvX hT fun k _ ↦ (hz_mem k).1
  have hyM : ∀ T, 1 ≤ T → yH T ∈ Y :=
    fun _ hT ↦ ergodicAvg_mem_convex hconvY hT fun k _ ↦ (hz_mem k).2
  refine ⟨fun T hT ↦ ?_, ?_⟩
  · have hgap := saddle_gap_ergodicAvg_le hconv hconc
      (fun x hx y hy ↦
        Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp (hdx x hx y hy).hasGradientAt)
      (fun x hx y hy ↦
        Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp (hdy x hx y hy).hasGradientAt)
      (seq := zEval) hT (fun k _ ↦ hz_mem k) (w := WithLp.toLp 2 (xStar, yStar)) ⟨hxStar, hyStar⟩
    have hvi := hvi_bound (WithLp.toLp 2 (xStar, yStar)) ⟨hxStar, hyStar⟩ T
    have hnorm : ‖z₀ - WithLp.toLp 2 (xStar, yStar)‖ ^ 2 =
        ‖z₀.fst - xStar‖ ^ 2 + ‖z₀.snd - yStar‖ ^ 2 := by rw [WithLp.prod_norm_sq_eq_of_L2]; rfl
    rw [hnorm] at hvi; rw [← saddleOperator_def] at hgap
    simp only [ergodicAvg_prod_fst, ergodicAvg_prod_snd, WithLp.toLp_fst, WithLp.toLp_snd] at hgap
    have hle := hgap.trans hvi; have h1 := hsaddle (xH T) (hxM T hT) yStar hyStar
    have h2 := hsaddle xStar hxStar (yH T) (hyM T hT)
    exact ⟨⟨by linarith, hle⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · have hval_eq : f zInf.fst zInf.snd = f xStar yStar := by
      have := hzInf_sad zInf.fst hzInf_sol.1.1 yStar hyStar
      have := hzInf_sad xStar hxStar zInf.snd hzInf_sol.1.2
      have := hsaddle xStar hxStar zInf.snd hzInf_sol.1.2
      have := hsaddle zInf.fst hzInf_sol.1.1 yStar hyStar; linarith
    have hx_lim : Tendsto xH atTop (𝓝 zInf.fst) := tendsto_ergodicAvg_of_tendsto
      ((continuous_fst.comp (WithLp.prod_continuous_ofLp 2 E₁ E₂)).continuousAt.tendsto.comp
        hlim_eval)
    have hy_lim : Tendsto yH atTop (𝓝 zInf.snd) := tendsto_ergodicAvg_of_tendsto
      ((continuous_snd.comp (WithLp.prod_continuous_ofLp 2 E₁ E₂)).continuousAt.tendsto.comp
        hlim_eval)
    have hz_lim : Tendsto (fun T ↦ WithLp.toLp 2 (xH T, yH T)) atTop (𝓝 zInf) :=
      (WithLp.prod_continuous_toLp 2 E₁ E₂).continuousAt.tendsto.comp (hx_lim.prodMk_nhds hy_lim)
    have hnorm_lim : Tendsto (fun T ↦ (‖saddleOperator f zInf‖ + max κ 0 *
        ‖WithLp.toLp 2 (xH T, yH T) - zInf‖) * (‖xH T - zInf.fst‖ + ‖yH T - zInf.snd‖))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun T ↦ ‖saddleOperator f zInf‖ + max κ 0 *
          ‖WithLp.toLp 2 (xH T, yH T) - zInf‖) atTop (𝓝 ‖saddleOperator f zInf‖) := by
        simpa only [sub_self, norm_zero, mul_zero, add_zero] using
          tendsto_const_nhds.add (tendsto_const_nhds.mul (hz_lim.sub_const zInf).norm)
      have h2 : Tendsto (fun T ↦ ‖xH T - zInf.fst‖ + ‖yH T - zInf.snd‖) atTop (𝓝 0) := by
        simpa only [sub_self, norm_zero, add_zero] using
          (hx_lim.sub_const zInf.fst).norm.add (hy_lim.sub_const zInf.snd).norm
      simpa only [mul_zero] using h1.mul h2
    have hbd : ∀ᶠ T in atTop, |f (xH T) (yH T) - f zInf.fst zInf.snd| ≤
        (‖saddleOperator f zInf‖ + max κ 0 * ‖WithLp.toLp 2 (xH T, yH T) - zInf‖) *
          (‖xH T - zInf.fst‖ + ‖yH T - zInf.snd‖) := by
      filter_upwards [eventually_ge_atTop 1] with T hT
      have hbase := abs_saddle_sub_le_norm_operator hconv hconc hdx hdy hzInf_sol.1.1
        hzInf_sol.1.2 hzInf_sad (hxM T hT) (hyM T hT)
      have hop : ‖saddleOperator f (WithLp.toLp 2 (xH T, yH T))‖ ≤
          ‖saddleOperator f zInf‖ + max κ 0 * ‖WithLp.toLp 2 (xH T, yH T) - zInf‖ := by
        have := norm_le_norm_add_norm_sub'
          (saddleOperator f (WithLp.toLp 2 (xH T, yH T))) (saddleOperator f zInf)
        have := (hlip (WithLp.toLp 2 (xH T, yH T)) ⟨hxM T hT, hyM T hT⟩ zInf hzInf_sol.1).trans
          (mul_le_mul_of_nonneg_right (le_max_left κ 0) (norm_nonneg _))
        linarith
      exact hbase.trans (mul_le_mul_of_nonneg_right hop
        (add_nonneg (norm_nonneg _) (norm_nonneg _)))
    rw [← hval_eq]
    have habs := squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) hbd hnorm_lim
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using habs)

private lemma max_zero_mul_lt_one {c κ : ℝ} (h : c * κ < 1) : c * max κ 0 < 1 := by
  rcases le_or_gt κ 0 with hle | hlt
  · rw [max_eq_right hle, mul_zero]; exact zero_lt_one
  · rw [max_eq_left hlt.le]; exact h

private lemma exists_vi_sol_of_saddle
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    {X : Set E₁} {Y : Set E₂} {f : E₁ → E₂ → ℝ}
    (hconv : ∀ y ∈ Y, ConvexOn ℝ X (fun x ↦ f x y)) (hconc : ∀ x ∈ X, ConcaveOn ℝ Y (fun y ↦ f x y))
    (hdx : ∀ x ∈ X, ∀ y ∈ Y, DifferentiableAt ℝ (fun x' ↦ f x' y) x)
    (hdy : ∀ x ∈ X, ∀ y ∈ Y, DifferentiableAt ℝ (fun y' ↦ f x y') y)
    (hex : ∃ xStar ∈ X, ∃ yStar ∈ Y, IsSaddlePointOn X Y f xStar yStar) :
    ∃ zStar, GameTheory.IsVariationalInequalitySol (prodSetLp X Y) (saddleOperator f) zStar :=
  let ⟨xStar, hxStar, yStar, hyStar, hs⟩ := hex
  ⟨WithLp.toLp 2 (xStar, yStar),
    (isSaddlePointOn_iff_saddleOperator_vi hxStar hyStar hconv hconc
      (hdx xStar hxStar yStar hyStar) (hdy xStar hxStar yStar hyStar)).mp hs⟩

section FiniteDimensionalConvergence

variable [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
variable {X : Set E₁} (hneX : X.Nonempty) (hclX : IsClosed X) (hconvX : Convex ℝ X)
  {Y : Set E₂} (hneY : Y.Nonempty) (hclY : IsClosed Y) (hconvY : Convex ℝ Y) {f : E₁ → E₂ → ℝ}

private lemma ogda_eqs (f : E₁ → E₂ → ℝ) (α : ℝ) (x₀ : E₁) (y₀ : E₂) :
    (primalDualOgdaX X hneX hclX.isComplete hconvX Y hneY hclY.isComplete hconvY f α x₀ x₀ y₀ y₀ =
      fun k ↦ (optimisticGradSeq (prodSetLp X Y) (nonempty_prodSetLp hneX hneY)
        (isComplete_prodSetLp hclX.isComplete hclY.isComplete) (convex_prodSetLp hconvX hconvY)
        (saddleOperator f) α (WithLp.toLp 2 (x₀, y₀)) k).fst) ∧
    (primalDualOgdaY X hneX hclX.isComplete hconvX Y hneY hclY.isComplete hconvY f α x₀ x₀ y₀ y₀ =
      fun k ↦ (optimisticGradSeq (prodSetLp X Y) (nonempty_prodSetLp hneX hneY)
        (isComplete_prodSetLp hclX.isComplete hclY.isComplete) (convex_prodSetLp hconvX hconvY)
        (saddleOperator f) α (WithLp.toLp 2 (x₀, y₀)) k).snd) :=
  ⟨funext (primalDualOgdaX_eq_optimisticGradSeq_fst X hneX hclX.isComplete hconvX Y hneY
      hclY.isComplete hconvY f α x₀ y₀),
    funext (primalDualOgdaY_eq_optimisticGradSeq_snd X hneX hclX.isComplete hconvX Y hneY
      hclY.isComplete hconvY f α x₀ y₀)⟩

private lemma eg_eqs (f : E₁ → E₂ → ℝ) (α : ℝ) (x₀ : E₁) (y₀ : E₂) :
    (primalDualEgX X hneX hclX.isComplete hconvX Y hneY hclY.isComplete hconvY f α x₀ y₀ =
      fun k ↦ (extragradientSeq (prodSetLp X Y) (nonempty_prodSetLp hneX hneY)
        (isComplete_prodSetLp hclX.isComplete hclY.isComplete) (convex_prodSetLp hconvX hconvY)
        (saddleOperator f) α (WithLp.toLp 2 (x₀, y₀)) k).fst) ∧
    (primalDualEgY X hneX hclX.isComplete hconvX Y hneY hclY.isComplete hconvY f α x₀ y₀ =
      fun k ↦ (extragradientSeq (prodSetLp X Y) (nonempty_prodSetLp hneX hneY)
        (isComplete_prodSetLp hclX.isComplete hclY.isComplete) (convex_prodSetLp hconvX hconvY)
        (saddleOperator f) α (WithLp.toLp 2 (x₀, y₀)) k).snd) ∧
    (primalDualEgMidX X hneX hclX.isComplete hconvX Y hneY hclY.isComplete hconvY f α x₀ y₀ =
      fun k ↦ (extragradientMidSeq (prodSetLp X Y) (nonempty_prodSetLp hneX hneY)
        (isComplete_prodSetLp hclX.isComplete hclY.isComplete) (convex_prodSetLp hconvX hconvY)
        (saddleOperator f) α (WithLp.toLp 2 (x₀, y₀)) k).fst) ∧
    (primalDualEgMidY X hneX hclX.isComplete hconvX Y hneY hclY.isComplete hconvY f α x₀ y₀ =
      fun k ↦ (extragradientMidSeq (prodSetLp X Y) (nonempty_prodSetLp hneX hneY)
        (isComplete_prodSetLp hclX.isComplete hclY.isComplete) (convex_prodSetLp hconvX hconvY)
        (saddleOperator f) α (WithLp.toLp 2 (x₀, y₀)) k).snd) :=
  ⟨funext (primalDualEgX_eq_extragradientSeq_fst X hneX hclX.isComplete hconvX Y hneY
      hclY.isComplete hconvY f α x₀ y₀),
    funext (primalDualEgY_eq_extragradientSeq_snd X hneX hclX.isComplete hconvX Y hneY
      hclY.isComplete hconvY f α x₀ y₀),
    funext (primalDualEgMidX_eq_extragradientMidSeq_fst X hneX hclX.isComplete hconvX Y hneY
      hclY.isComplete hconvY f α x₀ y₀),
    funext (primalDualEgMidY_eq_extragradientMidSeq_snd X hneX hclX.isComplete hconvX Y hneY
      hclY.isComplete hconvY f α x₀ y₀)⟩

/-- Operator-Lipschitz OGDA convergence on `prodSetLp X Y` from `(x₀, y₀) ∈ X × Y`. -/
theorem saddle_ogda_convergence_of_lipschitz
    (hconv : ∀ y ∈ Y, ConvexOn ℝ X (fun x ↦ f x y)) (hconc : ∀ x ∈ X, ConcaveOn ℝ Y (fun y ↦ f x y))
    (hdx : ∀ x ∈ X, ∀ y ∈ Y, DifferentiableAt ℝ (fun x' ↦ f x' y) x)
    (hdy : ∀ x ∈ X, ∀ y ∈ Y, DifferentiableAt ℝ (fun y' ↦ f x y') y)
    (hex : ∃ xStar ∈ X, ∃ yStar ∈ Y, IsSaddlePointOn X Y f xStar yStar) {κ α : ℝ}
    (hlip : ∀ z₁ ∈ prodSetLp X Y, ∀ z₂ ∈ prodSetLp X Y,
      ‖saddleOperator f z₁ - saddleOperator f z₂‖ ≤ κ * ‖z₁ - z₂‖)
    (hα : 0 < α) (hstep : 2 * α * κ < 1) {x₀ : E₁} (hx₀ : x₀ ∈ X) {y₀ : E₂} (hy₀ : y₀ ∈ Y) :
    (let xSeq := primalDualOgdaX X hneX hclX.isComplete hconvX Y hneY hclY.isComplete hconvY f α
      x₀ x₀ y₀ y₀
    let ySeq := primalDualOgdaY X hneX hclX.isComplete hconvX Y hneY hclY.isComplete hconvY f α
      x₀ x₀ y₀ y₀
    let xHat := ergodicAvg fun k ↦ xSeq (k + 1); let yHat := ergodicAvg fun k ↦ ySeq (k + 1)
    (∃ xInf ∈ X, ∃ yInf ∈ Y, IsSaddlePointOn X Y f xInf yInf ∧
      Tendsto xSeq atTop (𝓝 xInf) ∧ Tendsto ySeq atTop (𝓝 yInf)) ∧
    (∀ xStar ∈ X, ∀ yStar ∈ Y, IsSaddlePointOn X Y f xStar yStar →
      (∀ T : ℕ, 1 ≤ T → let B := (2 * α * (T : ℝ))⁻¹ * (‖x₀ - xStar‖ ^ 2 + ‖y₀ - yStar‖ ^ 2)
        (0 ≤ f (xHat T) yStar - f xStar (yHat T) ∧ f (xHat T) yStar - f xStar (yHat T) ≤ B) ∧
        (0 ≤ f (xHat T) yStar - f xStar yStar ∧ f (xHat T) yStar - f xStar yStar ≤ B) ∧
        (0 ≤ f xStar yStar - f xStar (yHat T) ∧ f xStar yStar - f xStar (yHat T) ≤ B)) ∧
      Tendsto (fun T ↦ f (xHat T) (yHat T)) atTop (𝓝 (f xStar yStar)))) := by
  have hlip' : ∀ z₁ ∈ prodSetLp X Y, ∀ z₂ ∈ prodSetLp X Y,
      ‖saddleOperator f z₁ - saddleOperator f z₂‖ ≤ max κ 0 * ‖z₁ - z₂‖ := fun z₁ hz₁ z₂ hz₂ ↦
    (hlip z₁ hz₁ z₂ hz₂).trans (mul_le_mul_of_nonneg_right (le_max_left κ 0) (norm_nonneg _))
  have hstep' := max_zero_mul_lt_one hstep
  obtain ⟨zInf, hzInf_sol, hlim⟩ := exists_tendsto_optimisticGradSeq (nonempty_prodSetLp hneX hneY)
    (isClosed_prodSetLp hclX hclY) (convex_prodSetLp hconvX hconvY) hα (le_max_right κ 0) hstep'
    (isMonotoneOperatorOn_saddleOperator hconv hconc hdx hdy) hlip'
    (⟨hx₀, hy₀⟩ : WithLp.toLp 2 (x₀, y₀) ∈ prodSetLp X Y)
    (exists_vi_sol_of_saddle hconv hconc hdx hdy hex)
  have he := ogda_eqs hneX hclX hconvX hneY hclY hconvY f α x₀ y₀
  exact convergence_from_product_vi hconvX hconvY hconv hconc hdx hdy he.1 he.2
    (congrArg (fun g k ↦ g (k + 1)) he.1) (congrArg (fun g k ↦ g (k + 1)) he.2)
    (fun k ↦ optimisticGradSeq_mem_of_pos _ _ _ _ _ _ _ (Nat.succ_pos k)) hzInf_sol hlim
    ((tendsto_add_atTop_iff_nat 1).mpr hlim) hlip (fun _ hzStar T ↦ ergodic_vi_optimisticGrad_le
      (nonempty_prodSetLp hneX hneY) (isComplete_prodSetLp hclX.isComplete hclY.isComplete)
      (convex_prodSetLp hconvX hconvY) hα (le_max_right κ 0) hstep'.le hlip'
      (⟨hx₀, hy₀⟩ : WithLp.toLp 2 (x₀, y₀) ∈ prodSetLp X Y) hzStar T)
/-- Global operator-Lipschitz OGDA convergence theorem from arbitrary `(x₀, y₀)`. -/
theorem saddle_ogda_convergence_of_lipschitz_global
    (hconv : ∀ y ∈ Y, ConvexOn ℝ X (fun x ↦ f x y)) (hconc : ∀ x ∈ X, ConcaveOn ℝ Y (fun y ↦ f x y))
    (hdx : ∀ x ∈ X, ∀ y ∈ Y, DifferentiableAt ℝ (fun x' ↦ f x' y) x)
    (hdy : ∀ x ∈ X, ∀ y ∈ Y, DifferentiableAt ℝ (fun y' ↦ f x y') y)
    (hex : ∃ xStar ∈ X, ∃ yStar ∈ Y, IsSaddlePointOn X Y f xStar yStar) {κ α : ℝ}
    (hlip : ∀ z₁ z₂ : WithLp 2 (E₁ × E₂),
      ‖saddleOperator f z₁ - saddleOperator f z₂‖ ≤ κ * ‖z₁ - z₂‖)
    (hα : 0 < α) (hstep : 2 * α * κ < 1) (x₀ : E₁) (y₀ : E₂) :
    (let xSeq := primalDualOgdaX X hneX hclX.isComplete hconvX Y hneY hclY.isComplete hconvY f α
      x₀ x₀ y₀ y₀
    let ySeq := primalDualOgdaY X hneX hclX.isComplete hconvX Y hneY hclY.isComplete hconvY f α
      x₀ x₀ y₀ y₀
    let xHat := ergodicAvg fun k ↦ xSeq (k + 1); let yHat := ergodicAvg fun k ↦ ySeq (k + 1)
    (∃ xInf ∈ X, ∃ yInf ∈ Y, IsSaddlePointOn X Y f xInf yInf ∧
      Tendsto xSeq atTop (𝓝 xInf) ∧ Tendsto ySeq atTop (𝓝 yInf)) ∧
    (∀ xStar ∈ X, ∀ yStar ∈ Y, IsSaddlePointOn X Y f xStar yStar →
      (∀ T : ℕ, 1 ≤ T → let B := (2 * α * (T : ℝ))⁻¹ * (‖x₀ - xStar‖ ^ 2 + ‖y₀ - yStar‖ ^ 2)
        (0 ≤ f (xHat T) yStar - f xStar (yHat T) ∧ f (xHat T) yStar - f xStar (yHat T) ≤ B) ∧
        (0 ≤ f (xHat T) yStar - f xStar yStar ∧ f (xHat T) yStar - f xStar yStar ≤ B) ∧
        (0 ≤ f xStar yStar - f xStar (yHat T) ∧ f xStar yStar - f xStar (yHat T) ≤ B)) ∧
      Tendsto (fun T ↦ f (xHat T) (yHat T)) atTop (𝓝 (f xStar yStar)))) := by
  have hlip' : ∀ z₁ z₂ : WithLp 2 (E₁ × E₂),
      ‖saddleOperator f z₁ - saddleOperator f z₂‖ ≤ max κ 0 * ‖z₁ - z₂‖ := fun z₁ z₂ ↦
    (hlip z₁ z₂).trans (mul_le_mul_of_nonneg_right (le_max_left κ 0) (norm_nonneg _))
  have hstep' := max_zero_mul_lt_one hstep
  obtain ⟨zInf, hzInf_sol, hlim⟩ := exists_tendsto_optimisticGradSeq_global
    (nonempty_prodSetLp hneX hneY) (isClosed_prodSetLp hclX hclY) (convex_prodSetLp hconvX hconvY)
    hα (le_max_right κ 0) hstep' (isMonotoneOperatorOn_saddleOperator hconv hconc hdx hdy) hlip'
    (WithLp.toLp 2 (x₀, y₀)) (exists_vi_sol_of_saddle hconv hconc hdx hdy hex)
  have he := ogda_eqs hneX hclX hconvX hneY hclY hconvY f α x₀ y₀
  exact convergence_from_product_vi hconvX hconvY hconv hconc hdx hdy he.1 he.2
    (congrArg (fun g k ↦ g (k + 1)) he.1) (congrArg (fun g k ↦ g (k + 1)) he.2)
    (fun k ↦ optimisticGradSeq_mem_of_pos _ _ _ _ _ _ _ (Nat.succ_pos k)) hzInf_sol hlim
    ((tendsto_add_atTop_iff_nat 1).mpr hlim) (fun z₁ _ z₂ _ ↦ hlip z₁ z₂)
    (fun _ hzStar T ↦ ergodic_vi_optimisticGrad_le_global (nonempty_prodSetLp hneX hneY)
      (isComplete_prodSetLp hclX.isComplete hclY.isComplete) (convex_prodSetLp hconvX hconvY) hα
      (le_max_right κ 0) hstep'.le hlip' (WithLp.toLp 2 (x₀, y₀)) hzStar T)
/-- **Section III.C, Theorem 1** (repaired ergodic statement): under `2 * α * κ_m < 1`,
primal-dual OGDA from `(x₀, y₀) ∈ X × Y` (`x₀ = x_{-1}`, `y₀ = y_{-1}`) converges to a saddle
point with sharp $O(1/T)$ ergodic gaps and `f (xHat T) (yHat T) → f xStar yStar`. -/
theorem ogda_saddle_convergence
    (hconv : ∀ y ∈ Y, ConvexOn ℝ X (fun x ↦ f x y)) (hconc : ∀ x ∈ X, ConcaveOn ℝ Y (fun y ↦ f x y))
    (hdx : ∀ x ∈ X, ∀ y ∈ Y, DifferentiableAt ℝ (fun x' ↦ f x' y) x)
    (hdy : ∀ x ∈ X, ∀ y ∈ Y, DifferentiableAt ℝ (fun y' ↦ f x y') y) {lxx lxy lyx lyy : ℝ}
    (hlxx : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ∀ y ∈ Y,
      ‖∇ (fun x' ↦ f x' y) x₁ - ∇ (fun x' ↦ f x' y) x₂‖ ≤ lxx * ‖x₁ - x₂‖)
    (hlxy : ∀ x ∈ X, ∀ y₁ ∈ Y, ∀ y₂ ∈ Y,
      ‖∇ (fun x' ↦ f x' y₁) x - ∇ (fun x' ↦ f x' y₂) x‖ ≤ lxy * ‖y₁ - y₂‖)
    (hlyx : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ∀ y ∈ Y,
      ‖∇ (fun y' ↦ f x₁ y') y - ∇ (fun y' ↦ f x₂ y') y‖ ≤ lyx * ‖x₁ - x₂‖)
    (hlyy : ∀ x ∈ X, ∀ y₁ ∈ Y, ∀ y₂ ∈ Y,
      ‖∇ (fun y' ↦ f x y') y₁ - ∇ (fun y' ↦ f x y') y₂‖ ≤ lyy * ‖y₁ - y₂‖)
    (hex : ∃ xStar ∈ X, ∃ yStar ∈ Y, IsSaddlePointOn X Y f xStar yStar)
    {α : ℝ} (hα : 0 < α) (hstep : 2 * α * saddleBlockLipConst lxx lxy lyx lyy < 1)
    {x₀ : E₁} (hx₀ : x₀ ∈ X) {y₀ : E₂} (hy₀ : y₀ ∈ Y) :
    (let xSeq := primalDualOgdaX X hneX hclX.isComplete hconvX Y hneY hclY.isComplete hconvY f α
      x₀ x₀ y₀ y₀
    let ySeq := primalDualOgdaY X hneX hclX.isComplete hconvX Y hneY hclY.isComplete hconvY f α
      x₀ x₀ y₀ y₀
    let xHat := ergodicAvg fun k ↦ xSeq (k + 1); let yHat := ergodicAvg fun k ↦ ySeq (k + 1)
    (∃ xInf ∈ X, ∃ yInf ∈ Y, IsSaddlePointOn X Y f xInf yInf ∧
      Tendsto xSeq atTop (𝓝 xInf) ∧ Tendsto ySeq atTop (𝓝 yInf)) ∧
    (∀ xStar ∈ X, ∀ yStar ∈ Y, IsSaddlePointOn X Y f xStar yStar →
      (∀ T : ℕ, 1 ≤ T → let B := (2 * α * (T : ℝ))⁻¹ * (‖x₀ - xStar‖ ^ 2 + ‖y₀ - yStar‖ ^ 2)
        (0 ≤ f (xHat T) yStar - f xStar (yHat T) ∧ f (xHat T) yStar - f xStar (yHat T) ≤ B) ∧
        (0 ≤ f (xHat T) yStar - f xStar yStar ∧ f (xHat T) yStar - f xStar yStar ≤ B) ∧
        (0 ≤ f xStar yStar - f xStar (yHat T) ∧ f xStar yStar - f xStar (yHat T) ≤ B)) ∧
      Tendsto (fun T ↦ f (xHat T) (yHat T)) atTop (𝓝 (f xStar yStar)))) :=
  saddle_ogda_convergence_of_lipschitz hneX hclX hconvX hneY hclY hconvY hconv hconc hdx hdy hex
    (fun _ hz₁ _ hz₂ ↦ norm_saddleOperator_sub_le hlxx hlxy hlyx hlyy hz₁ hz₂) hα hstep hx₀ hy₀
/-- Corollary of `Optimization.ogda_saddle_convergence` under `0 < κ_m` and `α < 1 / (2 * κ_m)`. -/
theorem ogda_saddle_convergence_of_lt_inv
    (hconv : ∀ y ∈ Y, ConvexOn ℝ X (fun x ↦ f x y)) (hconc : ∀ x ∈ X, ConcaveOn ℝ Y (fun y ↦ f x y))
    (hdx : ∀ x ∈ X, ∀ y ∈ Y, DifferentiableAt ℝ (fun x' ↦ f x' y) x)
    (hdy : ∀ x ∈ X, ∀ y ∈ Y, DifferentiableAt ℝ (fun y' ↦ f x y') y) {lxx lxy lyx lyy : ℝ}
    (hlxx : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ∀ y ∈ Y,
      ‖∇ (fun x' ↦ f x' y) x₁ - ∇ (fun x' ↦ f x' y) x₂‖ ≤ lxx * ‖x₁ - x₂‖)
    (hlxy : ∀ x ∈ X, ∀ y₁ ∈ Y, ∀ y₂ ∈ Y,
      ‖∇ (fun x' ↦ f x' y₁) x - ∇ (fun x' ↦ f x' y₂) x‖ ≤ lxy * ‖y₁ - y₂‖)
    (hlyx : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ∀ y ∈ Y,
      ‖∇ (fun y' ↦ f x₁ y') y - ∇ (fun y' ↦ f x₂ y') y‖ ≤ lyx * ‖x₁ - x₂‖)
    (hlyy : ∀ x ∈ X, ∀ y₁ ∈ Y, ∀ y₂ ∈ Y,
      ‖∇ (fun y' ↦ f x y') y₁ - ∇ (fun y' ↦ f x y') y₂‖ ≤ lyy * ‖y₁ - y₂‖)
    (hex : ∃ xStar ∈ X, ∃ yStar ∈ Y, IsSaddlePointOn X Y f xStar yStar)
    (hκ_pos : 0 < saddleBlockLipConst lxx lxy lyx lyy)
    {α : ℝ} (hα : 0 < α) (hα_lt : α < 1 / (2 * saddleBlockLipConst lxx lxy lyx lyy))
    {x₀ : E₁} (hx₀ : x₀ ∈ X) {y₀ : E₂} (hy₀ : y₀ ∈ Y) :
    (let xSeq := primalDualOgdaX X hneX hclX.isComplete hconvX Y hneY hclY.isComplete hconvY f α
      x₀ x₀ y₀ y₀
    let ySeq := primalDualOgdaY X hneX hclX.isComplete hconvX Y hneY hclY.isComplete hconvY f α
      x₀ x₀ y₀ y₀
    let xHat := ergodicAvg fun k ↦ xSeq (k + 1); let yHat := ergodicAvg fun k ↦ ySeq (k + 1)
    (∃ xInf ∈ X, ∃ yInf ∈ Y, IsSaddlePointOn X Y f xInf yInf ∧
      Tendsto xSeq atTop (𝓝 xInf) ∧ Tendsto ySeq atTop (𝓝 yInf)) ∧
    (∀ xStar ∈ X, ∀ yStar ∈ Y, IsSaddlePointOn X Y f xStar yStar →
      (∀ T : ℕ, 1 ≤ T → let B := (2 * α * (T : ℝ))⁻¹ * (‖x₀ - xStar‖ ^ 2 + ‖y₀ - yStar‖ ^ 2)
        (0 ≤ f (xHat T) yStar - f xStar (yHat T) ∧ f (xHat T) yStar - f xStar (yHat T) ≤ B) ∧
        (0 ≤ f (xHat T) yStar - f xStar yStar ∧ f (xHat T) yStar - f xStar yStar ≤ B) ∧
        (0 ≤ f xStar yStar - f xStar (yHat T) ∧ f xStar yStar - f xStar (yHat T) ≤ B)) ∧
      Tendsto (fun T ↦ f (xHat T) (yHat T)) atTop (𝓝 (f xStar yStar)))) :=
  ogda_saddle_convergence hneX hclX hconvX hneY hclY hconvY hconv hconc hdx hdy hlxx hlxy hlyx hlyy
    hex hα (by have : 0 < 2 * saddleBlockLipConst lxx lxy lyx lyy := by positivity
               linarith [(lt_div_iff₀ this).mp hα_lt]) hx₀ hy₀
/-- Global block-Lipschitz variant of Theorem 1 (`Optimization.ogda_saddle_convergence`). -/
theorem ogda_saddle_convergence_global
    (hconv : ∀ y ∈ Y, ConvexOn ℝ X (fun x ↦ f x y)) (hconc : ∀ x ∈ X, ConcaveOn ℝ Y (fun y ↦ f x y))
    (hdx : ∀ x ∈ X, ∀ y ∈ Y, DifferentiableAt ℝ (fun x' ↦ f x' y) x)
    (hdy : ∀ x ∈ X, ∀ y ∈ Y, DifferentiableAt ℝ (fun y' ↦ f x y') y) {lxx lxy lyx lyy : ℝ}
    (hlxx : ∀ x₁ x₂ y, ‖∇ (fun x' ↦ f x' y) x₁ - ∇ (fun x' ↦ f x' y) x₂‖ ≤ lxx * ‖x₁ - x₂‖)
    (hlxy : ∀ x y₁ y₂, ‖∇ (fun x' ↦ f x' y₁) x - ∇ (fun x' ↦ f x' y₂) x‖ ≤ lxy * ‖y₁ - y₂‖)
    (hlyx : ∀ x₁ x₂ y, ‖∇ (fun y' ↦ f x₁ y') y - ∇ (fun y' ↦ f x₂ y') y‖ ≤ lyx * ‖x₁ - x₂‖)
    (hlyy : ∀ x y₁ y₂, ‖∇ (fun y' ↦ f x y') y₁ - ∇ (fun y' ↦ f x y') y₂‖ ≤ lyy * ‖y₁ - y₂‖)
    (hex : ∃ xStar ∈ X, ∃ yStar ∈ Y, IsSaddlePointOn X Y f xStar yStar)
    {α : ℝ} (hα : 0 < α) (hstep : 2 * α * saddleBlockLipConst lxx lxy lyx lyy < 1)
    (x₀ : E₁) (y₀ : E₂) :
    (let xSeq := primalDualOgdaX X hneX hclX.isComplete hconvX Y hneY hclY.isComplete hconvY f α
      x₀ x₀ y₀ y₀
    let ySeq := primalDualOgdaY X hneX hclX.isComplete hconvX Y hneY hclY.isComplete hconvY f α
      x₀ x₀ y₀ y₀
    let xHat := ergodicAvg fun k ↦ xSeq (k + 1); let yHat := ergodicAvg fun k ↦ ySeq (k + 1)
    (∃ xInf ∈ X, ∃ yInf ∈ Y, IsSaddlePointOn X Y f xInf yInf ∧
      Tendsto xSeq atTop (𝓝 xInf) ∧ Tendsto ySeq atTop (𝓝 yInf)) ∧
    (∀ xStar ∈ X, ∀ yStar ∈ Y, IsSaddlePointOn X Y f xStar yStar →
      (∀ T : ℕ, 1 ≤ T → let B := (2 * α * (T : ℝ))⁻¹ * (‖x₀ - xStar‖ ^ 2 + ‖y₀ - yStar‖ ^ 2)
        (0 ≤ f (xHat T) yStar - f xStar (yHat T) ∧ f (xHat T) yStar - f xStar (yHat T) ≤ B) ∧
        (0 ≤ f (xHat T) yStar - f xStar yStar ∧ f (xHat T) yStar - f xStar yStar ≤ B) ∧
        (0 ≤ f xStar yStar - f xStar (yHat T) ∧ f xStar yStar - f xStar (yHat T) ≤ B)) ∧
      Tendsto (fun T ↦ f (xHat T) (yHat T)) atTop (𝓝 (f xStar yStar)))) :=
  saddle_ogda_convergence_of_lipschitz_global hneX hclX hconvX hneY hclY hconvY hconv hconc hdx hdy
    hex (norm_saddleOperator_sub_le_global hlxx hlxy hlyx hlyy) hα hstep x₀ y₀
/-- Operator-Lipschitz EG convergence on `prodSetLp X Y` from `(x₀, y₀) ∈ X × Y`. -/
theorem saddle_eg_convergence_of_lipschitz
    (hconv : ∀ y ∈ Y, ConvexOn ℝ X (fun x ↦ f x y)) (hconc : ∀ x ∈ X, ConcaveOn ℝ Y (fun y ↦ f x y))
    (hdx : ∀ x ∈ X, ∀ y ∈ Y, DifferentiableAt ℝ (fun x' ↦ f x' y) x)
    (hdy : ∀ x ∈ X, ∀ y ∈ Y, DifferentiableAt ℝ (fun y' ↦ f x y') y)
    (hex : ∃ xStar ∈ X, ∃ yStar ∈ Y, IsSaddlePointOn X Y f xStar yStar) {κ α : ℝ}
    (hlip : ∀ z₁ ∈ prodSetLp X Y, ∀ z₂ ∈ prodSetLp X Y,
      ‖saddleOperator f z₁ - saddleOperator f z₂‖ ≤ κ * ‖z₁ - z₂‖)
    (hα : 0 < α) (hstep : α * κ < 1) {x₀ : E₁} (hx₀ : x₀ ∈ X) {y₀ : E₂} (hy₀ : y₀ ∈ Y) :
    (let xSeq := primalDualEgX X hneX hclX.isComplete hconvX Y hneY hclY.isComplete hconvY f α x₀ y₀
    let ySeq := primalDualEgY X hneX hclX.isComplete hconvX Y hneY hclY.isComplete hconvY f α x₀ y₀
    let xHat := ergodicAvg (primalDualEgMidX X hneX hclX.isComplete hconvX Y hneY hclY.isComplete
      hconvY f α x₀ y₀)
    let yHat := ergodicAvg (primalDualEgMidY X hneX hclX.isComplete hconvX Y hneY hclY.isComplete
      hconvY f α x₀ y₀)
    (∃ xInf ∈ X, ∃ yInf ∈ Y, IsSaddlePointOn X Y f xInf yInf ∧
      Tendsto xSeq atTop (𝓝 xInf) ∧ Tendsto ySeq atTop (𝓝 yInf)) ∧
    (∀ xStar ∈ X, ∀ yStar ∈ Y, IsSaddlePointOn X Y f xStar yStar →
      (∀ T : ℕ, 1 ≤ T → let B := (2 * α * (T : ℝ))⁻¹ * (‖x₀ - xStar‖ ^ 2 + ‖y₀ - yStar‖ ^ 2)
        (0 ≤ f (xHat T) yStar - f xStar (yHat T) ∧ f (xHat T) yStar - f xStar (yHat T) ≤ B) ∧
        (0 ≤ f (xHat T) yStar - f xStar yStar ∧ f (xHat T) yStar - f xStar yStar ≤ B) ∧
        (0 ≤ f xStar yStar - f xStar (yHat T) ∧ f xStar yStar - f xStar (yHat T) ≤ B)) ∧
      Tendsto (fun T ↦ f (xHat T) (yHat T)) atTop (𝓝 (f xStar yStar)))) := by
  have hlip' : ∀ z₁ ∈ prodSetLp X Y, ∀ z₂ ∈ prodSetLp X Y,
      ‖saddleOperator f z₁ - saddleOperator f z₂‖ ≤ max κ 0 * ‖z₁ - z₂‖ := fun z₁ hz₁ z₂ hz₂ ↦
    (hlip z₁ hz₁ z₂ hz₂).trans (mul_le_mul_of_nonneg_right (le_max_left κ 0) (norm_nonneg _))
  have hstep' := max_zero_mul_lt_one hstep
  obtain ⟨zInf, hzInf_sol, hlim, hlim_mid⟩ := exists_tendsto_extragradientSeq
    (nonempty_prodSetLp hneX hneY) (isClosed_prodSetLp hclX hclY) (convex_prodSetLp hconvX hconvY)
    hα (le_max_right κ 0) hstep' (isMonotoneOperatorOn_saddleOperator hconv hconc hdx hdy) hlip'
    (⟨hx₀, hy₀⟩ : WithLp.toLp 2 (x₀, y₀) ∈ prodSetLp X Y)
    (exists_vi_sol_of_saddle hconv hconc hdx hdy hex)
  have he := eg_eqs hneX hclX hconvX hneY hclY hconvY f α x₀ y₀
  exact convergence_from_product_vi hconvX hconvY hconv hconc hdx hdy he.1 he.2.1 he.2.2.1 he.2.2.2
    (fun k ↦ extragradientMidSeq_mem _ _ _ _ _ _ _ k) hzInf_sol hlim hlim_mid hlip
    (fun _ hzStar T ↦ ergodic_vi_extragradient_le (nonempty_prodSetLp hneX hneY)
      (isComplete_prodSetLp hclX.isComplete hclY.isComplete) (convex_prodSetLp hconvX hconvY) hα
      (le_max_right κ 0) hstep'.le hlip' (⟨hx₀, hy₀⟩ : WithLp.toLp 2 (x₀, y₀) ∈ prodSetLp X Y)
      hzStar T)
/-- Global operator-Lipschitz EG convergence theorem from arbitrary `(x₀, y₀)`. -/
theorem saddle_eg_convergence_of_lipschitz_global
    (hconv : ∀ y ∈ Y, ConvexOn ℝ X (fun x ↦ f x y)) (hconc : ∀ x ∈ X, ConcaveOn ℝ Y (fun y ↦ f x y))
    (hdx : ∀ x ∈ X, ∀ y ∈ Y, DifferentiableAt ℝ (fun x' ↦ f x' y) x)
    (hdy : ∀ x ∈ X, ∀ y ∈ Y, DifferentiableAt ℝ (fun y' ↦ f x y') y)
    (hex : ∃ xStar ∈ X, ∃ yStar ∈ Y, IsSaddlePointOn X Y f xStar yStar) {κ α : ℝ}
    (hlip : ∀ z₁ z₂ : WithLp 2 (E₁ × E₂),
      ‖saddleOperator f z₁ - saddleOperator f z₂‖ ≤ κ * ‖z₁ - z₂‖)
    (hα : 0 < α) (hstep : α * κ < 1) (x₀ : E₁) (y₀ : E₂) :
    (let xSeq := primalDualEgX X hneX hclX.isComplete hconvX Y hneY hclY.isComplete hconvY f α x₀ y₀
    let ySeq := primalDualEgY X hneX hclX.isComplete hconvX Y hneY hclY.isComplete hconvY f α x₀ y₀
    let xHat := ergodicAvg (primalDualEgMidX X hneX hclX.isComplete hconvX Y hneY hclY.isComplete
      hconvY f α x₀ y₀)
    let yHat := ergodicAvg (primalDualEgMidY X hneX hclX.isComplete hconvX Y hneY hclY.isComplete
      hconvY f α x₀ y₀)
    (∃ xInf ∈ X, ∃ yInf ∈ Y, IsSaddlePointOn X Y f xInf yInf ∧
      Tendsto xSeq atTop (𝓝 xInf) ∧ Tendsto ySeq atTop (𝓝 yInf)) ∧
    (∀ xStar ∈ X, ∀ yStar ∈ Y, IsSaddlePointOn X Y f xStar yStar →
      (∀ T : ℕ, 1 ≤ T → let B := (2 * α * (T : ℝ))⁻¹ * (‖x₀ - xStar‖ ^ 2 + ‖y₀ - yStar‖ ^ 2)
        (0 ≤ f (xHat T) yStar - f xStar (yHat T) ∧ f (xHat T) yStar - f xStar (yHat T) ≤ B) ∧
        (0 ≤ f (xHat T) yStar - f xStar yStar ∧ f (xHat T) yStar - f xStar yStar ≤ B) ∧
        (0 ≤ f xStar yStar - f xStar (yHat T) ∧ f xStar yStar - f xStar (yHat T) ≤ B)) ∧
      Tendsto (fun T ↦ f (xHat T) (yHat T)) atTop (𝓝 (f xStar yStar)))) := by
  have hlip' : ∀ z₁ z₂ : WithLp 2 (E₁ × E₂),
      ‖saddleOperator f z₁ - saddleOperator f z₂‖ ≤ max κ 0 * ‖z₁ - z₂‖ := fun z₁ z₂ ↦
    (hlip z₁ z₂).trans (mul_le_mul_of_nonneg_right (le_max_left κ 0) (norm_nonneg _))
  have hstep' := max_zero_mul_lt_one hstep
  obtain ⟨zInf, hzInf_sol, hlim, hlim_mid⟩ := exists_tendsto_extragradientSeq_global
    (nonempty_prodSetLp hneX hneY) (isClosed_prodSetLp hclX hclY) (convex_prodSetLp hconvX hconvY)
    hα (le_max_right κ 0) hstep' (isMonotoneOperatorOn_saddleOperator hconv hconc hdx hdy) hlip'
    (WithLp.toLp 2 (x₀, y₀)) (exists_vi_sol_of_saddle hconv hconc hdx hdy hex)
  have he := eg_eqs hneX hclX hconvX hneY hclY hconvY f α x₀ y₀
  exact convergence_from_product_vi hconvX hconvY hconv hconc hdx hdy he.1 he.2.1 he.2.2.1 he.2.2.2
    (fun k ↦ extragradientMidSeq_mem _ _ _ _ _ _ _ k) hzInf_sol hlim hlim_mid
    (fun z₁ _ z₂ _ ↦ hlip z₁ z₂) (fun _ hzStar T ↦ ergodic_vi_extragradient_le_global
      (nonempty_prodSetLp hneX hneY) (isComplete_prodSetLp hclX.isComplete hclY.isComplete)
      (convex_prodSetLp hconvX hconvY) hα (le_max_right κ 0) hstep'.le hlip'
      (WithLp.toLp 2 (x₀, y₀)) hzStar T)
/-- **Section III.C, Theorem 2** (repaired ergodic statement): under `α * κ_m < 1`, primal-dual
EG from `(x₀, y₀) ∈ X × Y` converges to a saddle point with sharp $O(1/T)$ midpoint ergodic gaps
and `f (xHat T) (yHat T) → f xStar yStar`. -/
theorem eg_saddle_convergence
    (hconv : ∀ y ∈ Y, ConvexOn ℝ X (fun x ↦ f x y)) (hconc : ∀ x ∈ X, ConcaveOn ℝ Y (fun y ↦ f x y))
    (hdx : ∀ x ∈ X, ∀ y ∈ Y, DifferentiableAt ℝ (fun x' ↦ f x' y) x)
    (hdy : ∀ x ∈ X, ∀ y ∈ Y, DifferentiableAt ℝ (fun y' ↦ f x y') y) {lxx lxy lyx lyy : ℝ}
    (hlxx : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ∀ y ∈ Y,
      ‖∇ (fun x' ↦ f x' y) x₁ - ∇ (fun x' ↦ f x' y) x₂‖ ≤ lxx * ‖x₁ - x₂‖)
    (hlxy : ∀ x ∈ X, ∀ y₁ ∈ Y, ∀ y₂ ∈ Y,
      ‖∇ (fun x' ↦ f x' y₁) x - ∇ (fun x' ↦ f x' y₂) x‖ ≤ lxy * ‖y₁ - y₂‖)
    (hlyx : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ∀ y ∈ Y,
      ‖∇ (fun y' ↦ f x₁ y') y - ∇ (fun y' ↦ f x₂ y') y‖ ≤ lyx * ‖x₁ - x₂‖)
    (hlyy : ∀ x ∈ X, ∀ y₁ ∈ Y, ∀ y₂ ∈ Y,
      ‖∇ (fun y' ↦ f x y') y₁ - ∇ (fun y' ↦ f x y') y₂‖ ≤ lyy * ‖y₁ - y₂‖)
    (hex : ∃ xStar ∈ X, ∃ yStar ∈ Y, IsSaddlePointOn X Y f xStar yStar)
    {α : ℝ} (hα : 0 < α) (hstep : α * saddleBlockLipConst lxx lxy lyx lyy < 1)
    {x₀ : E₁} (hx₀ : x₀ ∈ X) {y₀ : E₂} (hy₀ : y₀ ∈ Y) :
    (let xSeq := primalDualEgX X hneX hclX.isComplete hconvX Y hneY hclY.isComplete hconvY f α x₀ y₀
    let ySeq := primalDualEgY X hneX hclX.isComplete hconvX Y hneY hclY.isComplete hconvY f α x₀ y₀
    let xHat := ergodicAvg (primalDualEgMidX X hneX hclX.isComplete hconvX Y hneY hclY.isComplete
      hconvY f α x₀ y₀)
    let yHat := ergodicAvg (primalDualEgMidY X hneX hclX.isComplete hconvX Y hneY hclY.isComplete
      hconvY f α x₀ y₀)
    (∃ xInf ∈ X, ∃ yInf ∈ Y, IsSaddlePointOn X Y f xInf yInf ∧
      Tendsto xSeq atTop (𝓝 xInf) ∧ Tendsto ySeq atTop (𝓝 yInf)) ∧
    (∀ xStar ∈ X, ∀ yStar ∈ Y, IsSaddlePointOn X Y f xStar yStar →
      (∀ T : ℕ, 1 ≤ T → let B := (2 * α * (T : ℝ))⁻¹ * (‖x₀ - xStar‖ ^ 2 + ‖y₀ - yStar‖ ^ 2)
        (0 ≤ f (xHat T) yStar - f xStar (yHat T) ∧ f (xHat T) yStar - f xStar (yHat T) ≤ B) ∧
        (0 ≤ f (xHat T) yStar - f xStar yStar ∧ f (xHat T) yStar - f xStar yStar ≤ B) ∧
        (0 ≤ f xStar yStar - f xStar (yHat T) ∧ f xStar yStar - f xStar (yHat T) ≤ B)) ∧
      Tendsto (fun T ↦ f (xHat T) (yHat T)) atTop (𝓝 (f xStar yStar)))) :=
  saddle_eg_convergence_of_lipschitz hneX hclX hconvX hneY hclY hconvY hconv hconc hdx hdy hex
    (fun _ hz₁ _ hz₂ ↦ norm_saddleOperator_sub_le hlxx hlxy hlyx hlyy hz₁ hz₂) hα hstep hx₀ hy₀
/-- Corollary of `Optimization.eg_saddle_convergence` under `0 < κ_m` and `α < 1 / κ_m`. -/
theorem eg_saddle_convergence_of_lt_inv
    (hconv : ∀ y ∈ Y, ConvexOn ℝ X (fun x ↦ f x y)) (hconc : ∀ x ∈ X, ConcaveOn ℝ Y (fun y ↦ f x y))
    (hdx : ∀ x ∈ X, ∀ y ∈ Y, DifferentiableAt ℝ (fun x' ↦ f x' y) x)
    (hdy : ∀ x ∈ X, ∀ y ∈ Y, DifferentiableAt ℝ (fun y' ↦ f x y') y) {lxx lxy lyx lyy : ℝ}
    (hlxx : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ∀ y ∈ Y,
      ‖∇ (fun x' ↦ f x' y) x₁ - ∇ (fun x' ↦ f x' y) x₂‖ ≤ lxx * ‖x₁ - x₂‖)
    (hlxy : ∀ x ∈ X, ∀ y₁ ∈ Y, ∀ y₂ ∈ Y,
      ‖∇ (fun x' ↦ f x' y₁) x - ∇ (fun x' ↦ f x' y₂) x‖ ≤ lxy * ‖y₁ - y₂‖)
    (hlyx : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ∀ y ∈ Y,
      ‖∇ (fun y' ↦ f x₁ y') y - ∇ (fun y' ↦ f x₂ y') y‖ ≤ lyx * ‖x₁ - x₂‖)
    (hlyy : ∀ x ∈ X, ∀ y₁ ∈ Y, ∀ y₂ ∈ Y,
      ‖∇ (fun y' ↦ f x y') y₁ - ∇ (fun y' ↦ f x y') y₂‖ ≤ lyy * ‖y₁ - y₂‖)
    (hex : ∃ xStar ∈ X, ∃ yStar ∈ Y, IsSaddlePointOn X Y f xStar yStar)
    (hκ_pos : 0 < saddleBlockLipConst lxx lxy lyx lyy)
    {α : ℝ} (hα : 0 < α) (hα_lt : α < 1 / saddleBlockLipConst lxx lxy lyx lyy)
    {x₀ : E₁} (hx₀ : x₀ ∈ X) {y₀ : E₂} (hy₀ : y₀ ∈ Y) :
    (let xSeq := primalDualEgX X hneX hclX.isComplete hconvX Y hneY hclY.isComplete hconvY f α x₀ y₀
    let ySeq := primalDualEgY X hneX hclX.isComplete hconvX Y hneY hclY.isComplete hconvY f α x₀ y₀
    let xHat := ergodicAvg (primalDualEgMidX X hneX hclX.isComplete hconvX Y hneY hclY.isComplete
      hconvY f α x₀ y₀)
    let yHat := ergodicAvg (primalDualEgMidY X hneX hclX.isComplete hconvX Y hneY hclY.isComplete
      hconvY f α x₀ y₀)
    (∃ xInf ∈ X, ∃ yInf ∈ Y, IsSaddlePointOn X Y f xInf yInf ∧
      Tendsto xSeq atTop (𝓝 xInf) ∧ Tendsto ySeq atTop (𝓝 yInf)) ∧
    (∀ xStar ∈ X, ∀ yStar ∈ Y, IsSaddlePointOn X Y f xStar yStar →
      (∀ T : ℕ, 1 ≤ T → let B := (2 * α * (T : ℝ))⁻¹ * (‖x₀ - xStar‖ ^ 2 + ‖y₀ - yStar‖ ^ 2)
        (0 ≤ f (xHat T) yStar - f xStar (yHat T) ∧ f (xHat T) yStar - f xStar (yHat T) ≤ B) ∧
        (0 ≤ f (xHat T) yStar - f xStar yStar ∧ f (xHat T) yStar - f xStar yStar ≤ B) ∧
        (0 ≤ f xStar yStar - f xStar (yHat T) ∧ f xStar yStar - f xStar (yHat T) ≤ B)) ∧
      Tendsto (fun T ↦ f (xHat T) (yHat T)) atTop (𝓝 (f xStar yStar)))) :=
  eg_saddle_convergence hneX hclX hconvX hneY hclY hconvY hconv hconc hdx hdy
    hlxx hlxy hlyx hlyy hex hα ((lt_div_iff₀ hκ_pos).mp hα_lt) hx₀ hy₀
/-- Global block-Lipschitz variant of Theorem 2 (`Optimization.eg_saddle_convergence`). -/
theorem eg_saddle_convergence_global
    (hconv : ∀ y ∈ Y, ConvexOn ℝ X (fun x ↦ f x y)) (hconc : ∀ x ∈ X, ConcaveOn ℝ Y (fun y ↦ f x y))
    (hdx : ∀ x ∈ X, ∀ y ∈ Y, DifferentiableAt ℝ (fun x' ↦ f x' y) x)
    (hdy : ∀ x ∈ X, ∀ y ∈ Y, DifferentiableAt ℝ (fun y' ↦ f x y') y) {lxx lxy lyx lyy : ℝ}
    (hlxx : ∀ x₁ x₂ y, ‖∇ (fun x' ↦ f x' y) x₁ - ∇ (fun x' ↦ f x' y) x₂‖ ≤ lxx * ‖x₁ - x₂‖)
    (hlxy : ∀ x y₁ y₂, ‖∇ (fun x' ↦ f x' y₁) x - ∇ (fun x' ↦ f x' y₂) x‖ ≤ lxy * ‖y₁ - y₂‖)
    (hlyx : ∀ x₁ x₂ y, ‖∇ (fun y' ↦ f x₁ y') y - ∇ (fun y' ↦ f x₂ y') y‖ ≤ lyx * ‖x₁ - x₂‖)
    (hlyy : ∀ x y₁ y₂, ‖∇ (fun y' ↦ f x y') y₁ - ∇ (fun y' ↦ f x y') y₂‖ ≤ lyy * ‖y₁ - y₂‖)
    (hex : ∃ xStar ∈ X, ∃ yStar ∈ Y, IsSaddlePointOn X Y f xStar yStar)
    {α : ℝ} (hα : 0 < α) (hstep : α * saddleBlockLipConst lxx lxy lyx lyy < 1)
    (x₀ : E₁) (y₀ : E₂) :
    (let xSeq := primalDualEgX X hneX hclX.isComplete hconvX Y hneY hclY.isComplete hconvY f α x₀ y₀
    let ySeq := primalDualEgY X hneX hclX.isComplete hconvX Y hneY hclY.isComplete hconvY f α x₀ y₀
    let xHat := ergodicAvg (primalDualEgMidX X hneX hclX.isComplete hconvX Y hneY hclY.isComplete
      hconvY f α x₀ y₀)
    let yHat := ergodicAvg (primalDualEgMidY X hneX hclX.isComplete hconvX Y hneY hclY.isComplete
      hconvY f α x₀ y₀)
    (∃ xInf ∈ X, ∃ yInf ∈ Y, IsSaddlePointOn X Y f xInf yInf ∧
      Tendsto xSeq atTop (𝓝 xInf) ∧ Tendsto ySeq atTop (𝓝 yInf)) ∧
    (∀ xStar ∈ X, ∀ yStar ∈ Y, IsSaddlePointOn X Y f xStar yStar →
      (∀ T : ℕ, 1 ≤ T → let B := (2 * α * (T : ℝ))⁻¹ * (‖x₀ - xStar‖ ^ 2 + ‖y₀ - yStar‖ ^ 2)
        (0 ≤ f (xHat T) yStar - f xStar (yHat T) ∧ f (xHat T) yStar - f xStar (yHat T) ≤ B) ∧
        (0 ≤ f (xHat T) yStar - f xStar yStar ∧ f (xHat T) yStar - f xStar yStar ≤ B) ∧
        (0 ≤ f xStar yStar - f xStar (yHat T) ∧ f xStar yStar - f xStar (yHat T) ≤ B)) ∧
      Tendsto (fun T ↦ f (xHat T) (yHat T)) atTop (𝓝 (f xStar yStar)))) :=
  saddle_eg_convergence_of_lipschitz_global hneX hclX hconvX hneY hclY hconvY hconv hconc hdx hdy
    hex (norm_saddleOperator_sub_le_global hlxx hlxy hlyx hlyy) hα hstep x₀ y₀

end FiniteDimensionalConvergence

end ConvergenceTheory

end Papers.arxiv_2307_07318
