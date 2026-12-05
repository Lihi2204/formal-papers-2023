module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaouad Mourtada, Tomas Vaškevičius, Nikita
   Zhivotovskiy, "Local Risk Bounds for Statistical Aggregation", arXiv:2306.17151v1,
   https://arxiv.org/abs/2306.17151. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2306_17151.GaussianPriors
public import TauCeti.Probability.Distributions.Rademacher.Basic

import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Random-Design Excess Risk Bounds for Improper Ridge Estimators

This module formalizes the random-design improper ridge regression procedures and leave-one-out
excess risk bounds for *"Local Risk Bounds for Statistical Aggregation"* (`arXiv:2306.17151v1`) in
Lean with standard Lean axioms:

1. **Ridge leverage score, improper ridge estimators, and symmetric truncation**:
   `ridgeLeverageScore` ($[0, 1]$ bounds via Sherman–Morrison), `ridgeFWEstimator`,
   `truncationMap` (boundedness and quadratic contraction), `truncatedRidgeEstimator`,
   `empiricalMaxAbs`, and `adaptiveTruncatedRidgeEstimator`.
2. **Rank-one ridge leverage update identity**: `posDef_add_vecMulVec_self`,
   `inv_add_vecMulVec_toEuclideanLin_self`, `inner_update_ridge_sub_eq`,
   `loo_ridge_residual_sq_eq`, and `sum_loo_ridgeLeverageScore_eq_trace`.
3. **Concavity and Jensen bound for the effective-dimension trace**:
   `concaveOn_trace_inv_add_mul_posSemidef` and `integral_trace_sampleCovMatrix_le`.
4. **Random-design excess risk bounds**: `ridgeFW_excess_risk_le`,
   `truncatedRidge_excess_risk_le`, `adaptiveTruncatedRidge_excess_risk_le`,
   `improperRidge_excess_risk_bounds`, and `sInf`/`BddBelow` API lemmas.
5. **Refutation of the unbound $m^2$ symbol at $m = 0$**: `improperRidge_m_zero_counterexample`.

## Main declarations

- `Papers.arxiv_2306_17151.ridgeLeverageScore`,
  `Papers.arxiv_2306_17151.ridgeLeverageScore_nonneg`,
  `Papers.arxiv_2306_17151.ridgeLeverageScore_le_one`,
  `Papers.arxiv_2306_17151.ridgeFWEstimator`, `Papers.arxiv_2306_17151.truncationMap`,
  `Papers.arxiv_2306_17151.truncatedRidgeEstimator`,
  `Papers.arxiv_2306_17151.empiricalMaxAbs`,
  `Papers.arxiv_2306_17151.adaptiveTruncatedRidgeEstimator`.
- `Papers.arxiv_2306_17151.posDef_add_vecMulVec_self`,
  `Papers.arxiv_2306_17151.inv_add_vecMulVec_toEuclideanLin_self`,
  `Papers.arxiv_2306_17151.inner_update_ridge_sub_eq`,
  `Papers.arxiv_2306_17151.loo_ridge_residual_sq_eq`,
  `Papers.arxiv_2306_17151.sum_loo_ridgeLeverageScore_eq_trace`.
- `Papers.arxiv_2306_17151.concaveOn_trace_inv_add_mul_posSemidef`,
  `Papers.arxiv_2306_17151.integral_trace_sampleCovMatrix_le`,
  `Papers.arxiv_2306_17151.bddBelow_populationRisk_linearPredictor_add_norm_sq`,
  `Papers.arxiv_2306_17151.iInf_populationRisk_linearPredictor_add_norm_sq_eq_sInf`,
  `Papers.arxiv_2306_17151.ridgeFW_excess_risk_le`,
  `Papers.arxiv_2306_17151.truncatedRidge_excess_risk_le`,
  `Papers.arxiv_2306_17151.adaptiveTruncatedRidge_excess_risk_le`,
  `Papers.arxiv_2306_17151.improperRidge_excess_risk_bounds`,
  `Papers.arxiv_2306_17151.improperRidge_m_zero_counterexample`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2306.17151v1`):
- Section 3.3 (`\label{sec:improperridge}`, lines 859–995) — `\label{eq:ridge-leverage}`,
  Theorem 4: `ridgeLeverageScore`, `ridgeFWEstimator`,
  `truncationMap`, `truncatedRidgeEstimator`, `empiricalMaxAbs`,
  `adaptiveTruncatedRidgeEstimator`, `ridgeFW_excess_risk_le`, `truncatedRidge_excess_risk_le`,
  `adaptiveTruncatedRidge_excess_risk_le`, `improperRidge_excess_risk_bounds`.
- Appendix A.8.3 (`\label{sec:proof-truncated}`, lines 3104–3243) —
  `\label{eq:proof-loo-bound}`, Lemma 6:
  `posDef_add_vecMulVec_self`, `inv_add_vecMulVec_toEuclideanLin_self`,
  `inner_update_ridge_sub_eq`, `loo_ridge_residual_sq_eq`, `sum_loo_ridgeLeverageScore_eq_trace`,
  `concaveOn_trace_inv_add_mul_posSemidef`, `integral_trace_sampleCovMatrix_le`.

## Formalization Notes

In `arXiv:2306.17151v1`, displays `\eqref{eq:ridge-fw}` and `\eqref{eq:truncated-ridge-bound}` of
Theorem 4 write an unbound symbol $m^2$ in place of $b^2$, whereas the theorem hypothesis
$|Y| \le b$ almost surely, display `\eqref{eq:adaptive-truncated-bound}`, and the proof in
Section A.8.3 (lines 3154 and 3183) use $b^2$. Theorem `improperRidge_m_zero_counterexample`
exhibits an explicit probability distribution $P$ on $\mathbb{R}^1 \times \mathbb{R}$ satisfying
$|Y| \le 1$ almost surely and $\mathbb{E}[\lVert X \rVert^2] < \infty$ for which, at $m = 0$ (with
$n = 1$, $\lambda = 1$, $b = 1$), both $\mathbb{E}[R(\widehat{f}_\lambda)]$ and
$\mathbb{E}[R(\widehat{g}_{\lambda, b})]$ strictly exceed
$\inf_{\theta \in \mathbb{R}^1} \{R(f_\theta) + \lambda \lVert\theta\rVert^2\}$, confirming that
$m^2$ in `\eqref{eq:ridge-fw}` and `\eqref{eq:truncated-ridge-bound}` must be $b^2$.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Topology RealInnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2306_17151

/-! ### 1. Rank-One Gram Updates, Sherman–Morrison Leverage Identity, and Improper Estimators -/

section LeverageAndEstimators

private lemma inner_toEuclideanLin_eq_dot {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) : ⟪u, A.toEuclideanLin v⟫ = u.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := by
  rw [DFunLike.congr_fun (Matrix.coe_toEuclideanCLM_eq_toEuclideanLin A).symm v]
  exact Matrix.inner_toEuclideanCLM A u v
private lemma toEuclideanLin_mul_apply' {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  have h (M : Matrix (Fin d) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin d)) :=
    DFunLike.congr_fun (Matrix.coe_toEuclideanCLM_eq_toEuclideanLin M).symm y
  rw [h, h B, h A, map_mul]; rfl
private lemma toEuclideanLin_one_apply' {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin x = x := by
  rw [DFunLike.congr_fun (Matrix.coe_toEuclideanCLM_eq_toEuclideanLin 1).symm x, map_one]; rfl
private lemma toEuclideanLin_smul_apply {d : ℕ} (c : ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : (c • A).toEuclideanLin x = c • A.toEuclideanLin x := by
  have h (M : Matrix (Fin d) (Fin d) ℝ) :=
    DFunLike.congr_fun (Matrix.coe_toEuclideanCLM_eq_toEuclideanLin M).symm x
  rw [h, h A, map_smul]; rfl
private lemma toEuclideanLin_mul_inv_cancel' {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (b : EuclideanSpace ℝ (Fin d)) :
    A.toEuclideanLin (A⁻¹.toEuclideanLin b) = b := by
  rw [← toEuclideanLin_mul_apply',
    Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA.det_pos.ne'), toEuclideanLin_one_apply']
private lemma toEuclideanLin_inv_mul_cancel' {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (b : EuclideanSpace ℝ (Fin d)) :
    A⁻¹.toEuclideanLin (A.toEuclideanLin b) = b := by
  rw [← toEuclideanLin_mul_apply',
    Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA.det_pos.ne'), toEuclideanLin_one_apply']
private lemma vecMulVec_toEuclideanLin_apply {d : ℕ} (x u : EuclideanSpace ℝ (Fin d)) :
    (Matrix.vecMulVec x.ofLp x.ofLp).toEuclideanLin u = ⟪u, x⟫ • x := by
  apply ext_inner_left ℝ; intro v
  rw [inner_toEuclideanLin_eq_dot, Matrix.vecMulVec_mulVec, dotProduct_smul,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, inner_smul_right,
    EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, star_trivial, dotProduct_comm x.ofLp u.ofLp, dotProduct_comm x.ofLp v.ofLp,
    mul_comm]
private lemma inner_posSemidef_nonneg' {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) (u : EuclideanSpace ℝ (Fin d)) : 0 ≤ ⟪A.toEuclideanLin u, u⟫ := by
  rw [real_inner_comm, inner_toEuclideanLin_eq_dot]
  simpa [star_trivial] using hA.dotProduct_mulVec_nonneg u.ofLp

/-- Adding a symmetric rank-one outer product $x x^\top$ to a positive definite matrix preserves
positive definiteness. -/
theorem posDef_add_vecMulVec_self {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (x : EuclideanSpace ℝ (Fin d)) : (A + Matrix.vecMulVec x.ofLp x.ofLp).PosDef := by
  simpa only [star_trivial] using hA.add_vecMulVec_self_star x.ofLp

/-- **Sherman–Morrison rank-one vector identity**: for positive definite $A$ and $A' = A + x x^\top$
with $h = \langle A'^{-1} x, x \rangle$, one has $0 \le h < 1$,
$h = \langle A^{-1} x, x \rangle / (1 + \langle A^{-1} x, x \rangle)$, and
$A'^{-1} x = (1 - h) A^{-1} x$. -/
theorem inv_add_vecMulVec_toEuclideanLin_self {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (x : EuclideanSpace ℝ (Fin d)) :
    let A' := A + Matrix.vecMulVec x.ofLp x.ofLp
    let h := ⟪A'⁻¹.toEuclideanLin x, x⟫
    let s := ⟪A⁻¹.toEuclideanLin x, x⟫
    0 ≤ h ∧ h < 1 ∧ h = s / (1 + s) ∧
      A'⁻¹.toEuclideanLin x = (1 - h) • A⁻¹.toEuclideanLin x := by
  intro A' h s
  have hA' : A'.PosDef := posDef_add_vecMulVec_self hA x
  have hs : 0 ≤ s := inner_posSemidef_nonneg' hA.inv.posSemidef x
  have h1s : 0 < 1 + s := by linarith
  have hmul : A'.toEuclideanLin (A⁻¹.toEuclideanLin x) = (1 + s) • x := by
    dsimp only [A']; rw [map_add, LinearMap.add_apply, toEuclideanLin_mul_inv_cancel' hA x,
      vecMulVec_toEuclideanLin_apply, add_smul, one_smul]
  have hvec : A'⁻¹.toEuclideanLin x = (1 + s)⁻¹ • A⁻¹.toEuclideanLin x := by
    have h1 := congrArg A'⁻¹.toEuclideanLin hmul
    rw [toEuclideanLin_inv_mul_cancel' hA', map_smul] at h1
    rw [h1, smul_smul, inv_mul_cancel₀ h1s.ne', one_smul]
  have hh_eq : h = s / (1 + s) := by
    dsimp only [h]; rw [hvec, inner_smul_left, RCLike.conj_to_real, div_eq_inv_mul]
  have h1h : 1 - h = (1 + s)⁻¹ := by rw [hh_eq]; field_simp [h1s.ne']; ring
  exact ⟨hh_eq ▸ div_nonneg hs h1s.le, hh_eq ▸ (div_lt_one h1s).mpr (by linarith),
    hh_eq, h1h.symm ▸ hvec⟩

/-- **Rank-one ridge residual update identity**: for positive definite $A$, vector
$b \in \mathbb{R}^d$, $\theta = A^{-1} b$, new pair $(x, y) \in \mathbb{R}^d \times \mathbb{R}$,
updated Gram matrix $A' = A + x x^\top$, updated parameter $\theta' = A'^{-1}(b + y x)$, and
leverage $h = \langle A'^{-1} x, x \rangle$, one has
$\langle \theta', x \rangle - y = (1 - h)(\langle \theta, x \rangle - y)$. -/
theorem inner_update_ridge_sub_eq {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (bVec x : EuclideanSpace ℝ (Fin d)) (y : ℝ) :
    let θ := A⁻¹.toEuclideanLin bVec
    let A' := A + Matrix.vecMulVec x.ofLp x.ofLp
    let θ' := A'⁻¹.toEuclideanLin (bVec + y • x)
    let h := ⟪A'⁻¹.toEuclideanLin x, x⟫
    ⟪θ', x⟫ - y = (1 - h) * (⟪θ, x⟫ - y) := by
  intro θ A' θ' h
  have hA' : A'.PosDef := posDef_add_vecMulVec_self hA x
  obtain ⟨_, _, hh_eq, hvec⟩ := inv_add_vecMulVec_toEuclideanLin_self hA x
  set s := ⟪A⁻¹.toEuclideanLin x, x⟫
  have h1s : 0 < 1 + s := by linarith [inner_posSemidef_nonneg' hA.inv.posSemidef x]
  have hsymA := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA.inv.isHermitian
  have hsymA' := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA'.inv.isHermitian
  have h_theta' : ⟪θ', x⟫ = (1 - h) * ⟪θ, x⟫ + (1 - h) * s * y := by
    rw [hsymA' (bVec + y • x) x, hvec, inner_add_left, inner_smul_right, inner_smul_right,
      inner_smul_left, RCLike.conj_to_real, (hsymA bVec x).symm,
      real_inner_comm (A⁻¹.toEuclideanLin x) x]; ring
  have h_hs : (1 - h) * s = h := by
    change (1 - ⟪A'⁻¹.toEuclideanLin x, x⟫) * s = ⟪A'⁻¹.toEuclideanLin x, x⟫
    rw [hh_eq]; field_simp [h1s.ne']; ring
  rw [h_theta', h_hs]; ring

/-- The **ridge leverage score**
$h_\lambda(x) = \langle (\sum_{i=1}^n X_i X_i^\top + \lambda n I_d + x x^\top)^{-1} x, x \rangle$
of a query covariate $x \in \mathbb{R}^d$. -/
noncomputable def ridgeLeverageScore {n d : ℕ} (lam : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪(∑ i : Fin n, Matrix.vecMulVec (X i).ofLp (X i).ofLp +
      (lam * (n : ℝ)) • 1 + Matrix.vecMulVec x.ofLp x.ofLp)⁻¹.toEuclideanLin x, x⟫

/-- Defining formula for `ridgeLeverageScore`. -/
theorem ridgeLeverageScore_def {n d : ℕ} (lam : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    ridgeLeverageScore lam X = fun x ↦
      ⟪(∑ i : Fin n, Matrix.vecMulVec (X i).ofLp (X i).ofLp +
          (lam * (n : ℝ)) • 1 + Matrix.vecMulVec x.ofLp x.ofLp)⁻¹.toEuclideanLin x, x⟫ := by rfl

@[simp, grind =]
theorem ridgeLeverageScore_apply {n d : ℕ} (lam : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    ridgeLeverageScore lam X x =
      ⟪(∑ i : Fin n, Matrix.vecMulVec (X i).ofLp (X i).ofLp +
          (lam * (n : ℝ)) • 1 + Matrix.vecMulVec x.ofLp x.ofLp)⁻¹.toEuclideanLin x, x⟫ := by rfl

/-- Evaluation of `ridgeLeverageScore` at the origin vanishes. -/
@[grind =]
theorem ridgeLeverageScore_zero {n d : ℕ} (lam : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    ridgeLeverageScore lam X 0 = 0 := by simp
private lemma sum_vecMulVec_eq_smul_sampleCovMatrix {n d : ℕ} (hn : 1 ≤ n)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin n, Matrix.vecMulVec (X i).ofLp (X i).ofLp = (n : ℝ) • sampleCovMatrix X := by
  rw [sampleCovMatrix_def, smul_smul, mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega)),
    one_smul]
private lemma posDef_gram_add_smul_one {n d : ℕ} (hn : 1 ≤ n) {lam : ℝ} (hlam : 0 < lam)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    (∑ i : Fin n, Matrix.vecMulVec (X i).ofLp (X i).ofLp +
      (lam * (n : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [sum_vecMulVec_eq_smul_sampleCovMatrix hn X]
  exact posDef_smul_sampleCovMatrix_add_smul_one X hn_pos.le (mul_pos hlam hn_pos)

/-- Nonnegativity of `ridgeLeverageScore` for $\lambda > 0$ and $n \ge 1$. -/
theorem ridgeLeverageScore_nonneg {n d : ℕ} (hn : 1 ≤ n) {lam : ℝ} (hlam : 0 < lam)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ ridgeLeverageScore lam X x :=
  (inv_add_vecMulVec_toEuclideanLin_self (posDef_gram_add_smul_one hn hlam X) x).1

/-- Strict upper bound `ridgeLeverageScore lam X x < 1` for $\lambda > 0$ and $n \ge 1$. -/
theorem ridgeLeverageScore_lt_one {n d : ℕ} (hn : 1 ≤ n) {lam : ℝ} (hlam : 0 < lam)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    ridgeLeverageScore lam X x < 1 :=
  (inv_add_vecMulVec_toEuclideanLin_self (posDef_gram_add_smul_one hn hlam X) x).2.1

/-- Upper bound `ridgeLeverageScore lam X x ≤ 1` for $\lambda > 0$ and $n \ge 1$. -/
theorem ridgeLeverageScore_le_one {n d : ℕ} (hn : 1 ≤ n) {lam : ℝ} (hlam : 0 < lam)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    ridgeLeverageScore lam X x ≤ 1 :=
  (ridgeLeverageScore_lt_one hn hlam X x).le

/-- The **ridge Forster–Warmuth (ridge FW) estimator**
$\widehat{f}_\lambda(x) = (1 - h_{\lambda'}(x))^2 \langle \widehat{\theta}_{\lambda'}, x \rangle$
with $\lambda' = (1 + 1/n)\lambda$. -/
noncomputable def ridgeFWEstimator {n d : ℕ} (lam : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (Y : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 - ridgeLeverageScore ((1 + 1 / (n : ℝ)) * lam) X x) ^ 2 *
    linearPredictor (ridgeEstimator ((1 + 1 / (n : ℝ)) * lam) X Y) x

/-- Defining formula for `ridgeFWEstimator`. -/
theorem ridgeFWEstimator_def {n d : ℕ} (lam : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (Y : Fin n → ℝ) : ridgeFWEstimator lam X Y = fun x ↦
      (1 - ridgeLeverageScore ((1 + 1 / (n : ℝ)) * lam) X x) ^ 2 *
        linearPredictor (ridgeEstimator ((1 + 1 / (n : ℝ)) * lam) X Y) x := by rfl

@[simp, grind =]
theorem ridgeFWEstimator_apply {n d : ℕ} (lam : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (Y : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ridgeFWEstimator lam X Y x =
      (1 - ridgeLeverageScore ((1 + 1 / (n : ℝ)) * lam) X x) ^ 2 *
        linearPredictor (ridgeEstimator ((1 + 1 / (n : ℝ)) * lam) X Y) x := by rfl

/-- Evaluation of `ridgeFWEstimator` at the origin vanishes. -/
@[grind =]
theorem ridgeFWEstimator_zero {n d : ℕ} (lam : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (Y : Fin n → ℝ) : ridgeFWEstimator lam X Y 0 = 0 := by simp

/-- The **symmetric truncation map** $\psi_b(u) = \max(-b, \min(b, u))$ projecting $\mathbb{R}$
onto $[-b, b]$ when $b \ge 0$. -/
def truncationMap (b u : ℝ) : ℝ := max (-b) (min b u)

/-- Defining formula for `truncationMap`. -/
theorem truncationMap_def (b : ℝ) : truncationMap b = fun u ↦ max (-b) (min b u) := by rfl

@[simp, grind =]
theorem truncationMap_apply (b u : ℝ) : truncationMap b u = max (-b) (min b u) := by rfl

/-- Truncation at radius $b = 0$ vanishes identically. -/
@[grind =]
theorem truncationMap_zero_left (u : ℝ) : truncationMap 0 u = 0 := by simp

/-- Symmetric interval bound $|\psi_b(u)| \le b$ for $b \ge 0$. -/
theorem abs_truncationMap_le {b : ℝ} (hb : 0 ≤ b) (u : ℝ) : |truncationMap b u| ≤ b :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left b u)⟩

/-- Fixed-point property $\psi_b(u) = u$ whenever $|u| \le b$. -/
theorem truncationMap_eq_self_of_abs_le {b u : ℝ} (hu : |u| ≤ b) : truncationMap b u = u := by
  obtain ⟨h1, h2⟩ := abs_le.mp hu; rw [truncationMap_apply, min_eq_right h2, max_eq_right h1]

/-- **Quadratic contraction of `truncationMap`**: for $b \ge 0$ and $|y| \le b$,
$(\psi_b(u) - y)^2 \le (u - y)^2$. -/
theorem sq_truncationMap_sub_le {b u y : ℝ} (hb : 0 ≤ b) (hy : |y| ≤ b) :
    (truncationMap b u - y) ^ 2 ≤ (u - y) ^ 2 := by
  obtain ⟨hy1, hy2⟩ := abs_le.mp hy; rw [truncationMap_apply]
  rcases lt_or_ge b u with hbu | hub
  · rw [min_eq_left hbu.le, max_eq_right (by linarith)]; nlinarith
  · rw [min_eq_right hub]
    rcases lt_or_ge u (-b) with hub' | hbu'
    · rw [max_eq_left hub'.le]; nlinarith
    · rw [max_eq_right hbu']

/-- The **truncated ridge estimator**
$\widehat{g}_{\lambda, b}(x) = \psi_b(\langle \widehat{\theta}_{\lambda'}, x \rangle)$ with
$\lambda' = (1 + 1/n)\lambda$. -/
noncomputable def truncatedRidgeEstimator {n d : ℕ} (lam b : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  truncationMap b (linearPredictor (ridgeEstimator ((1 + 1 / (n : ℝ)) * lam) X Y) x)

/-- Defining formula for `truncatedRidgeEstimator`. -/
theorem truncatedRidgeEstimator_def {n d : ℕ} (lam b : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (Y : Fin n → ℝ) : truncatedRidgeEstimator lam b X Y = fun x ↦
      truncationMap b (linearPredictor (ridgeEstimator ((1 + 1 / (n : ℝ)) * lam) X Y) x) := by rfl

@[simp, grind =]
theorem truncatedRidgeEstimator_apply {n d : ℕ} (lam b : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (Y : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin d)) : truncatedRidgeEstimator lam b X Y x =
      truncationMap b (linearPredictor (ridgeEstimator ((1 + 1 / (n : ℝ)) * lam) X Y) x) := by rfl

/-- At truncation radius $b = 0$, `truncatedRidgeEstimator` vanishes identically. -/
@[grind =]
theorem truncatedRidgeEstimator_zero_bound {n d : ℕ} (lam : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    truncatedRidgeEstimator lam 0 X Y x = 0 := by simp

/-- The **empirical maximum absolute response** $\widehat{b} = \max_{1 \le i \le n} |Y_i|$ (with
value $0$ when $n = 0$). -/
noncomputable def empiricalMaxAbs {n : ℕ} (Y : Fin n → ℝ) : ℝ :=
  ((Finset.univ.sup (fun i : Fin n ↦ ‖Y i‖₊) : ℝ≥0) : ℝ)

/-- Defining formula for `empiricalMaxAbs`. -/
theorem empiricalMaxAbs_def {n : ℕ} :
    empiricalMaxAbs (n := n) =
      fun Y ↦ ((Finset.univ.sup (fun i : Fin n ↦ ‖Y i‖₊) : ℝ≥0) : ℝ) := by rfl

@[simp, grind =]
theorem empiricalMaxAbs_apply {n : ℕ} (Y : Fin n → ℝ) :
    empiricalMaxAbs Y = ((Finset.univ.sup (fun i : Fin n ↦ ‖Y i‖₊) : ℝ≥0) : ℝ) := by rfl

/-- On the zero response vector, `empiricalMaxAbs` vanishes. -/
@[grind =]
theorem empiricalMaxAbs_zero {n : ℕ} : empiricalMaxAbs (0 : Fin n → ℝ) = 0 := by simp

/-- Nonnegativity of `empiricalMaxAbs`. -/
theorem empiricalMaxAbs_nonneg {n : ℕ} (Y : Fin n → ℝ) : 0 ≤ empiricalMaxAbs Y :=
  NNReal.coe_nonneg _

/-- Every sample response is bounded in absolute value by `empiricalMaxAbs Y`. -/
theorem abs_le_empiricalMaxAbs {n : ℕ} (Y : Fin n → ℝ) (i : Fin n) :
    |Y i| ≤ empiricalMaxAbs Y := by
  rw [empiricalMaxAbs_apply, ← Real.norm_eq_abs, ← coe_nnNorm]
  exact NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun j : Fin n ↦ ‖Y j‖₊) (Finset.mem_univ i))

/-- Upper bound on `empiricalMaxAbs Y` from a uniform response bound. -/
theorem empiricalMaxAbs_le {n : ℕ} {Y : Fin n → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hY : ∀ i : Fin n, |Y i| ≤ b) : empiricalMaxAbs Y ≤ b := by
  rw [empiricalMaxAbs_apply, ← NNReal.coe_mk b hb, NNReal.coe_le_coe]
  refine Finset.sup_le fun i _ ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_mk, Real.norm_eq_abs]; exact hY i

/-- For $n \ge 1$, `empiricalMaxAbs Y` equals `Finset.univ.sup'` of `i ↦ |Y i|`. -/
theorem empiricalMaxAbs_eq_sup' {n : ℕ} (hn : 1 ≤ n) (Y : Fin n → ℝ) :
    empiricalMaxAbs Y = Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i : Fin n ↦ |Y i|) :=
  le_antisymm
    (empiricalMaxAbs_le ((abs_nonneg (Y ⟨0, hn⟩)).trans
      (Finset.le_sup' (fun j : Fin n ↦ |Y j|) (Finset.mem_univ ⟨0, hn⟩)))
      fun i ↦ Finset.le_sup' (fun j : Fin n ↦ |Y j|) (Finset.mem_univ i))
    (Finset.sup'_le _ _ fun i _ ↦ abs_le_empiricalMaxAbs Y i)

/-- The **adaptive truncated ridge estimator**
$\widehat{g}_\lambda(x) = \widehat{g}_{\lambda, \widehat{b}}(x)$ with
$\widehat{b} = \max_{1 \le i \le n} |Y_i|$. -/
noncomputable def adaptiveTruncatedRidgeEstimator {n d : ℕ} (lam : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  truncatedRidgeEstimator lam (empiricalMaxAbs Y) X Y x

/-- Defining formula for `adaptiveTruncatedRidgeEstimator`. -/
theorem adaptiveTruncatedRidgeEstimator_def {n d : ℕ} (lam : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ) :
    adaptiveTruncatedRidgeEstimator lam X Y =
      truncatedRidgeEstimator lam (empiricalMaxAbs Y) X Y := by rfl

@[simp, grind =]
theorem adaptiveTruncatedRidgeEstimator_apply {n d : ℕ} (lam : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    adaptiveTruncatedRidgeEstimator lam X Y x =
      truncatedRidgeEstimator lam (empiricalMaxAbs Y) X Y x := by rfl

/-! ### 2. Leave-One-Out Ridge Residual Identity and Leverage Trace Sum -/

private lemma inv_smul_posDef {d : ℕ} {c : ℝ} (hc : c ≠ 0) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) : (c • A)⁻¹ = c⁻¹ • A⁻¹ :=
  Matrix.inv_eq_right_inv (by
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hc,
      Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA.det_pos.ne'), one_smul])

private lemma ridgeEstimator_eq_gram_inv {n d : ℕ} (hn : 1 ≤ n) {lam : ℝ} (hlam : 0 < lam)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ) :
    ridgeEstimator lam X Y =
      (∑ i : Fin n, Matrix.vecMulVec (X i).ofLp (X i).ofLp + (lam * (n : ℝ)) • 1)⁻¹.toEuclideanLin
        (∑ i : Fin n, Y i • X i) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hgram : ∑ i : Fin n, Matrix.vecMulVec (X i).ofLp (X i).ofLp + (lam * (n : ℝ)) • 1 =
      (n : ℝ) • (sampleCovMatrix X + lam • 1) := by
    rw [sum_vecMulVec_eq_smul_sampleCovMatrix hn X, smul_add, smul_smul, mul_comm]
  rw [ridgeEstimator_eq, hgram, inv_smul_posDef hn_pos.ne'
    (posDef_sampleCovMatrix_add_smul_one X hlam), toEuclideanLin_smul_apply, map_smul, one_div]

/-- **Leave-one-out ridge squared-residual identity**: for an $(n+1)$-sample with $n \ge 1$ and
$\lambda > 0$, letting $\lambda' = (1 + 1/n)\lambda$, $X^{(-i)} = X \circ i.\mathrm{succAbove}$,
$Y^{(-i)} = Y \circ i.\mathrm{succAbove}$, and
$h_i = \mathrm{ridgeLeverageScore}\ \lambda'\ X^{(-i)}\ X_i$, one has
$(\langle \widehat{\theta}_{\lambda}(X, Y), X_i \rangle - Y_i)^2 =
(1 - h_i)^2 (\langle \widehat{\theta}_{\lambda'}(X^{(-i)}, Y^{(-i)}), X_i \rangle - Y_i)^2$. -/
theorem loo_ridge_residual_sq_eq {n d : ℕ} (hn : 1 ≤ n) {lam : ℝ} (hlam : 0 < lam)
    (X : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (Y : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    let lam' := (1 + 1 / (n : ℝ)) * lam
    let X_i := fun j : Fin n ↦ X (i.succAbove j)
    let Y_i := fun j : Fin n ↦ Y (i.succAbove j)
    let h_i := ridgeLeverageScore lam' X_i (X i)
    (linearPredictor (ridgeEstimator lam X Y) (X i) - Y i) ^ 2 =
      (1 - h_i) ^ 2 * (linearPredictor (ridgeEstimator lam' X_i Y_i) (X i) - Y i) ^ 2 := by
  intro lam' X_i Y_i h_i
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlam' : 0 < lam' := by dsimp only [lam']; positivity
  have hlam'_mul : lam' * (n : ℝ) = lam * ((n + 1 : ℕ) : ℝ) := by
    dsimp only [lam']; push_cast; field_simp [hn_pos.ne']
  set A := ∑ j : Fin n, Matrix.vecMulVec (X_i j).ofLp (X_i j).ofLp + (lam' * (n : ℝ)) • 1
  have hA : A.PosDef := posDef_gram_add_smul_one hn hlam' X_i
  set bVec := ∑ j : Fin n, Y_i j • X_i j
  have hA'_eq : A + Matrix.vecMulVec (X i).ofLp (X i).ofLp =
      ∑ j : Fin (n + 1), Matrix.vecMulVec (X j).ofLp (X j).ofLp +
        (lam * ((n + 1 : ℕ) : ℝ)) • 1 := by
    dsimp only [A, X_i]
    rw [Fin.sum_univ_succAbove (fun j : Fin (n + 1) ↦ Matrix.vecMulVec (X j).ofLp (X j).ofLp) i,
      hlam'_mul]; abel
  have hb'_eq : bVec + Y i • X i = ∑ j : Fin (n + 1), Y j • X j := by
    dsimp only [bVec, X_i, Y_i]
    rw [Fin.sum_univ_succAbove (fun j : Fin (n + 1) ↦ Y j • X j) i, add_comm]
  have hθ_loo : ridgeEstimator lam' X_i Y_i = A⁻¹.toEuclideanLin bVec :=
    ridgeEstimator_eq_gram_inv hn hlam' X_i Y_i
  have hθ_full : ridgeEstimator lam X Y =
      (A + Matrix.vecMulVec (X i).ofLp (X i).ofLp)⁻¹.toEuclideanLin (bVec + Y i • X i) := by
    rw [ridgeEstimator_eq_gram_inv (Nat.le_add_left 1 n) hlam X Y, ← hA'_eq, ← hb'_eq]
  have h_upd := inner_update_ridge_sub_eq hA bVec (X i) (Y i)
  dsimp only at h_upd
  have hh_eq : ⟪(A + Matrix.vecMulVec (X i).ofLp (X i).ofLp)⁻¹.toEuclideanLin (X i), X i⟫ = h_i :=
    by dsimp only [h_i, A]; rw [ridgeLeverageScore_apply]
  rw [hh_eq] at h_upd
  rw [linearPredictor_apply, linearPredictor_apply, hθ_full, hθ_loo, h_upd, mul_pow]

/-- **Leave-one-out ridge leverage trace identity**: for an $(n+1)$-sample with $n \ge 1$ and
$\lambda > 0$, letting $\lambda' = (1 + 1/n)\lambda$, the sum of leave-one-out leverage scores
equals the empirical effective dimension $\mathrm{tr}((\widehat{\Sigma}_{n+1} + \lambda I_d)^{-1}
\widehat{\Sigma}_{n+1})$. -/
theorem sum_loo_ridgeLeverageScore_eq_trace {n d : ℕ} (hn : 1 ≤ n) {lam : ℝ} (hlam : 0 < lam)
    (X : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :
    let lam' := (1 + 1 / (n : ℝ)) * lam
    (∑ i : Fin (n + 1), ridgeLeverageScore lam' (fun j : Fin n ↦ X (i.succAbove j)) (X i)) =
      ((sampleCovMatrix X + lam • 1)⁻¹ * sampleCovMatrix X).trace := by
  intro lam'
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1_pos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hlam'_mul : lam' * (n : ℝ) = lam * ((n + 1 : ℕ) : ℝ) := by
    dsimp only [lam']; push_cast; field_simp [hn_pos.ne']
  set G := ∑ j : Fin (n + 1), Matrix.vecMulVec (X j).ofLp (X j).ofLp +
    (lam * ((n + 1 : ℕ) : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hG_eq : G = ((n + 1 : ℕ) : ℝ) • (sampleCovMatrix X + lam • 1) := by
    dsimp only [G]
    rw [sum_vecMulVec_eq_smul_sampleCovMatrix (Nat.le_add_left 1 n) X, smul_add, smul_smul,
      mul_comm]
  have hS_pos := posDef_sampleCovMatrix_add_smul_one X hlam
  have h_each (i : Fin (n + 1)) :
      ridgeLeverageScore lam' (fun j : Fin n ↦ X (i.succAbove j)) (X i) =
        (G⁻¹ * Matrix.vecMulVec (X i).ofLp (X i).ofLp).trace := by
    rw [ridgeLeverageScore_apply]
    have hmat : ∑ j : Fin n, Matrix.vecMulVec (X (i.succAbove j)).ofLp (X (i.succAbove j)).ofLp +
        (lam' * (n : ℝ)) • 1 + Matrix.vecMulVec (X i).ofLp (X i).ofLp = G := by
      dsimp only [G]
      rw [Fin.sum_univ_succAbove
        (fun j : Fin (n + 1) ↦ Matrix.vecMulVec (X j).ofLp (X j).ofLp) i, hlam'_mul]; abel
    rw [hmat, real_inner_comm, inner_toEuclideanLin_eq_dot]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
      dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [h_each, ← Matrix.trace_sum, ← Finset.mul_sum]
  rw [sum_vecMulVec_eq_smul_sampleCovMatrix (Nat.le_add_left 1 n) X, hG_eq,
    inv_smul_posDef hn1_pos.ne' hS_pos, smul_mul_smul_comm, inv_mul_cancel₀ hn1_pos.ne', one_smul]

end LeverageAndEstimators

/-! ### 3. Concavity and Jensen Bound for the Effective-Dimension Trace -/

section TraceConcavity

private lemma trace_nonneg_of_posSemidef {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) : 0 ≤ M.trace := by
  rw [Matrix.trace]; refine Finset.sum_nonneg fun i _ ↦ ?_
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using
    hM.dotProduct_mulVec_nonneg (Pi.single i (1 : ℝ))

private lemma trace_mono_loewner {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ} (h : A ≤ B) :
    A.trace ≤ B.trace := by
  have h0 := trace_nonneg_of_posSemidef (Matrix.le_iff.mp h); rw [Matrix.trace_sub] at h0; linarith

private lemma posDef_add_smul_one_posSemidef {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    (M + lam • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
  Matrix.PosDef.of_dotProduct_mulVec_pos (hM.1.add (Matrix.PosDef.one.smul hlam).1) fun x hx ↦ by
    rw [Matrix.add_mulVec, dotProduct_add]
    exact add_pos_of_nonneg_of_pos (hM.dotProduct_mulVec_nonneg x)
      ((Matrix.PosDef.one.smul hlam).dotProduct_mulVec_pos hx)

private lemma trace_inv_add_smul_mul_eq_sub {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    ((M + lam • 1)⁻¹ * M).trace = (d : ℝ) - lam * (M + lam • 1)⁻¹.trace := by
  set A := M + lam • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hA : A.PosDef := posDef_add_smul_one_posSemidef hM hlam
  have hM_eq : M = A - lam • 1 := by dsimp only [A]; abel
  have hinv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA.det_pos.ne')
  rw [show (M + lam • 1)⁻¹ * M = A⁻¹ * (A - lam • 1) by rw [← hM_eq], mul_sub, hinv,
    Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin,
    Matrix.trace_smul, smul_eq_mul]

private lemma trace_inv_add_smul_mul_bounds {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    0 ≤ ((M + lam • 1)⁻¹ * M).trace ∧ ((M + lam • 1)⁻¹ * M).trace ≤ (d : ℝ) := by
  have hA := posDef_add_smul_one_posSemidef hM hlam
  have h_eq := trace_inv_add_smul_mul_eq_sub hM hlam
  have h_tr_nonneg : 0 ≤ (M + lam • 1)⁻¹.trace := trace_nonneg_of_posSemidef hA.inv.posSemidef
  have h_loew : lam • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ M + lam • 1 := by
    rw [Matrix.le_iff]; simpa using hM
  have h_smul_inv : (lam • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ = lam⁻¹ • 1 :=
    Matrix.inv_eq_right_inv (by
      rw [smul_mul_smul_comm, mul_inv_cancel₀ hlam.ne', Matrix.mul_one, one_smul])
  have h_tr_le := trace_mono_loewner (h_smul_inv ▸ (Matrix.PosDef.one.smul hlam).inv_le_inv h_loew)
  rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at h_tr_le
  have hmul := mul_le_mul_of_nonneg_left h_tr_le hlam.le
  rw [← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul] at hmul
  exact ⟨by linarith, by linarith [mul_nonneg hlam.le h_tr_nonneg]⟩

/-- **Concavity of the effective-dimension functional**: for $\lambda > 0$,
$M \mapsto \mathrm{tr}((M + \lambda I_d)^{-1} M)$ is concave on the positive semidefinite cone
$\{M \in \mathbb{R}^{d \times d} \mid M \succeq 0\}$. -/
theorem concaveOn_trace_inv_add_mul_posSemidef {d : ℕ} {lam : ℝ} (hlam : 0 < lam) :
    ConcaveOn ℝ {M : Matrix (Fin d) (Fin d) ℝ | M.PosSemidef}
      (fun M ↦ ((M + lam • 1)⁻¹ * M).trace) := by
  refine ⟨fun M₁ hM₁ M₂ hM₂ a b ha hb _ ↦ (hM₁.smul ha).add (hM₂.smul hb),
    fun M₁ hM₁ M₂ hM₂ a b ha hb hab ↦ ?_⟩
  obtain rfl : a = 1 - b := by linarith
  have hconv : (1 - b) • M₁ + b • M₂ ∈ {M : Matrix (Fin d) (Fin d) ℝ | M.PosSemidef} :=
    (hM₁.smul ha).add (hM₂.smul hb)
  have hA₁ := posDef_add_smul_one_posSemidef hM₁ hlam
  have hA₂ := posDef_add_smul_one_posSemidef hM₂ hlam
  have hcomb : ((1 - b) • M₁ + b • M₂) + lam • 1 =
      (1 - b) • (M₁ + lam • 1) + b • (M₂ + lam • 1) := by
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have htr_le := trace_mono_loewner (hcomb ▸ hA₁.inv_one_sub_smul_add_smul_le hA₂ ⟨hb, by linarith⟩)
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul] at htr_le
  dsimp only; simp only [smul_eq_mul]
  rw [trace_inv_add_smul_mul_eq_sub hM₁ hlam, trace_inv_add_smul_mul_eq_sub hM₂ hlam,
    trace_inv_add_smul_mul_eq_sub hconv hlam]; nlinarith

private lemma isClosed_setOf_posSemidef_pi (d : ℕ) :
    IsClosed {F : Fin d → Fin d → ℝ | (Matrix.of F).PosSemidef} := by
  have heq : {F : Fin d → Fin d → ℝ | (Matrix.of F).PosSemidef} =
      {F : Fin d → Fin d → ℝ | (Matrix.of F)ᴴ = Matrix.of F} ∩
        ⋂ x : Fin d → ℝ, {F : Fin d → Fin d → ℝ | 0 ≤ star x ⬝ᵥ (Matrix.of F *ᵥ x)} := by
    ext F; simp only [Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun h ↦ ⟨h.1, h.dotProduct_mulVec_nonneg⟩,
      fun ⟨h1, h2⟩ ↦ Matrix.PosSemidef.of_dotProduct_mulVec_nonneg h1 h2⟩
  rw [heq]
  let hc : Continuous (Matrix.of : (Fin d → Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) := continuous_id
  exact IsClosed.inter (isClosed_eq hc.matrix_conjTranspose hc)
    (isClosed_iInter fun _ ↦ isClosed_le continuous_const
      (continuous_const.dotProduct (hc.matrix_mulVec continuous_const)))

private lemma continuous_entry_pi (d : ℕ) (i j : Fin d) :
    Continuous (fun F : Fin d → Fin d → ℝ ↦ F i j) := (continuous_apply j).comp (continuous_apply i)

private lemma trace_inv_add_mul_pi_eq {d : ℕ} (lam : ℝ) :
    (fun F : Fin d → Fin d → ℝ ↦ ((Matrix.of F + lam • 1)⁻¹ * Matrix.of F).trace) =
      fun F ↦ ∑ i : Fin d, ∑ j : Fin d,
        (((Matrix.of F + lam • 1).det)⁻¹ * (Matrix.of F + lam • 1).adjugate i j) * F j i := by
  ext F; simp [Matrix.trace, Matrix.mul_apply, Matrix.inv_def, Ring.inverse_eq_inv', Finset.mul_sum,
    mul_assoc]

private lemma continuousOn_trace_inv_add_mul_pi {d : ℕ} {lam : ℝ} (hlam : 0 < lam) :
    ContinuousOn (fun F : Fin d → Fin d → ℝ ↦ ((Matrix.of F + lam • 1)⁻¹ * Matrix.of F).trace)
      {F : Fin d → Fin d → ℝ | (Matrix.of F).PosSemidef} := by
  have hcont_add : Continuous (fun F : Fin d → Fin d → ℝ ↦ Matrix.of F + lam • 1) :=
    (continuous_id : Continuous (Matrix.of : _ → Matrix (Fin d) (Fin d) ℝ)).add continuous_const
  rw [trace_inv_add_mul_pi_eq lam]
  refine continuousOn_finsetSum Finset.univ fun i _ ↦
    continuousOn_finsetSum Finset.univ fun j _ ↦ ?_
  exact ((hcont_add.matrix_det.continuousOn.inv₀
    fun _ hF ↦ (posDef_add_smul_one_posSemidef hF hlam).det_pos.ne').mul
    ((continuous_entry_pi d i j).comp hcont_add.matrix_adjugate).continuousOn).mul
    (continuous_entry_pi d j i).continuousOn

private lemma measurable_trace_inv_add_mul_pi {d : ℕ} (lam : ℝ) :
    Measurable (fun F : Fin d → Fin d → ℝ ↦ ((Matrix.of F + lam • 1)⁻¹ * Matrix.of F).trace) := by
  have hcont_add : Continuous (fun F : Fin d → Fin d → ℝ ↦ Matrix.of F + lam • 1) :=
    (continuous_id : Continuous (Matrix.of : _ → Matrix (Fin d) (Fin d) ℝ)).add continuous_const
  rw [trace_inv_add_mul_pi_eq lam]
  refine Finset.measurable_sum Finset.univ fun i _ ↦ Finset.measurable_sum Finset.univ fun j _ ↦ ?_
  exact (hcont_add.matrix_det.measurable.inv.mul
    ((continuous_entry_pi d i j).comp hcont_add.matrix_adjugate).measurable).mul
    (continuous_entry_pi d j i).measurable

/-- **Expected sample-covariance effective-dimension Jensen bound**: for identically distributed
observations $Z_0, \dots, Z_n \sim P$ on a probability space with $X \in L^2(P)$ and $\lambda > 0$,
$\mathbb{E}[\mathrm{tr}((\widehat{\Sigma}_{n+1} + \lambda I_d)^{-1}\widehat{\Sigma}_{n+1})] \le
\mathrm{tr}((\Sigma + \lambda I_d)^{-1}\Sigma)$. -/
theorem integral_trace_sampleCovMatrix_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n d : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} (hX : MemLp Prod.fst 2 P)
    {Z : Fin (n + 1) → Ω → EuclideanSpace ℝ (Fin d) × ℝ}
    (hZ_law : ∀ j : Fin (n + 1), HasLaw (Z j) P μ) :
    (∫ ω, ((sampleCovMatrix (fun j ↦ (Z j ω).1) + lam • 1)⁻¹ *
        sampleCovMatrix (fun j ↦ (Z j ω).1)).trace ∂μ) ≤
      ((popSecondMomentMatrix P + lam • 1)⁻¹ * popSecondMomentMatrix P).trace := by
  set F : Ω → Fin d → Fin d → ℝ := fun ω a b ↦ sampleCovMatrix (fun j ↦ (Z j ω).1) a b
  set s := {M : Fin d → Fin d → ℝ | (Matrix.of M).PosSemidef}
  set g : (Fin d → Fin d → ℝ) → ℝ := fun M ↦ ((Matrix.of M + lam • 1)⁻¹ * Matrix.of M).trace
  have hn1_pos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hcoord_P (a : Fin d) : MemLp (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ z.1 a) 2 P := by
    simpa [Function.comp_def] using
      (EuclideanSpace.proj a : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).comp_memLp' hX
  have hentry_P (a b : Fin d) :
      Integrable (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ z.1 a * z.1 b) P :=
    (hcoord_P a).integrable_mul (hcoord_P b)
  have hentry_Z (j : Fin (n + 1)) (a b : Fin d) :
      Integrable (fun ω ↦ (Z j ω).1 a * (Z j ω).1 b) μ ∧
        (∫ ω, (Z j ω).1 a * (Z j ω).1 b ∂μ) = popSecondMomentMatrix P a b := by
    have hmap : μ.map (Z j) = P := (hZ_law j).map_eq
    have hint_map : Integrable (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ z.1 a * z.1 b)
        (μ.map (Z j)) := hmap.symm ▸ hentry_P a b
    refine ⟨hint_map.comp_aemeasurable (hZ_law j).aemeasurable, ?_⟩
    rw [popSecondMomentMatrix_apply, ← hmap,
      integral_map (hZ_law j).aemeasurable hint_map.aestronglyMeasurable]
  have hF_entry (a b : Fin d) :
      Integrable (fun ω ↦ F ω a b) μ ∧ (∫ ω, F ω a b ∂μ) = popSecondMomentMatrix P a b := by
    have hpt : (fun ω ↦ F ω a b) = fun ω ↦
        (1 / ((n + 1 : ℕ) : ℝ)) * ∑ j : Fin (n + 1), (Z j ω).1 a * (Z j ω).1 b := by
      ext ω; simp only [F, sampleCovMatrix_def, Matrix.smul_apply, Matrix.sum_apply,
        Matrix.vecMulVec_apply, smul_eq_mul]
    rw [hpt]
    have hsum_int : Integrable (fun ω ↦ ∑ j : Fin (n + 1), (Z j ω).1 a * (Z j ω).1 b) μ :=
      integrable_finsetSum Finset.univ fun j _ ↦ (hentry_Z j a b).1
    refine ⟨hsum_int.const_mul _, ?_⟩
    rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦ (hentry_Z j a b).1]
    simp_rw [(hentry_Z _ a b).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]; field_simp [hn1_pos.ne']
  have hF_int : Integrable F μ :=
    integrable_pi_iff.mpr fun a ↦ integrable_pi_iff.mpr fun b ↦ (hF_entry a b).1
  have hF_mean : Matrix.of (∫ ω, F ω ∂μ) = popSecondMomentMatrix P := by
    ext a b
    let ev : (Fin d → Fin d → ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) b).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ Fin d → ℝ) a)
    exact (ev.integral_comp_comm hF_int).symm.trans (hF_entry a b).2
  have hg_conc : ConcaveOn ℝ s g :=
    ⟨fun _ hM₁ _ hM₂ _ _ ha hb _ ↦ (hM₁.smul ha).add (hM₂.smul hb),
      fun _ hM₁ _ hM₂ _ _ ha hb hab ↦
        (concaveOn_trace_inv_add_mul_posSemidef (d := d) hlam).2 hM₁ hM₂ ha hb hab⟩
  have hF_mem : ∀ ω, F ω ∈ s := fun _ ↦ posSemidef_sampleCovMatrix _
  have hgF_meas : AEStronglyMeasurable (g ∘ F) μ :=
    ((measurable_trace_inv_add_mul_pi lam).comp_aemeasurable
      hF_int.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have hgF_int : Integrable (g ∘ F) μ :=
    Integrable.of_bound hgF_meas (d : ℝ) (.of_forall fun ω ↦ by
      obtain ⟨h0, hd⟩ := trace_inv_add_smul_mul_bounds (hF_mem ω) hlam
      change ‖g (F ω)‖ ≤ (d : ℝ); rwa [Real.norm_of_nonneg h0])
  have hjensen := hg_conc.le_map_integral (continuousOn_trace_inv_add_mul_pi hlam)
    (isClosed_setOf_posSemidef_pi d) (.of_forall hF_mem) hF_int hgF_int
  have hMat (ω : Ω) : Matrix.of (F ω) = sampleCovMatrix (fun j ↦ (Z j ω).1) := by ext a b; rfl
  change (∫ x, ((Matrix.of (F x) + lam • 1)⁻¹ * Matrix.of (F x)).trace ∂μ) ≤
    ((Matrix.of (∫ x, F x ∂μ) + lam • 1)⁻¹ * Matrix.of (∫ x, F x ∂μ)).trace at hjensen
  rw [hF_mean] at hjensen; simp_rw [hMat] at hjensen; exact hjensen

end TraceConcavity

/-! ### 4. Random-Design Excess Risk Bounds for Improper Ridge Estimators -/

section ExcessRiskBounds

/-- Nonnegativity implies `BddBelow` for the regularized linear population risk
$\theta \mapsto R(f_\theta) + \lambda \lVert\theta\rVert^2$ when $\lambda \ge 0$. -/
theorem bddBelow_populationRisk_linearPredictor_add_norm_sq {d : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) {lam : ℝ} (hlam : 0 ≤ lam) :
    BddBelow (Set.range fun θ : EuclideanSpace ℝ (Fin d) ↦
      populationRisk P (linearPredictor θ) + lam * ‖θ‖ ^ 2) :=
  ⟨0, by
    rintro _ ⟨θ, rfl⟩
    exact add_nonneg (populationRisk_nonneg P _) (mul_nonneg hlam (sq_nonneg _))⟩

/-- Equivalence between `⨅` and `sInf` for the regularized linear population risk. -/
theorem iInf_populationRisk_linearPredictor_add_norm_sq_eq_sInf {d : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) (lam : ℝ) :
    (⨅ θ : EuclideanSpace ℝ (Fin d),
        (populationRisk P (linearPredictor θ) + lam * ‖θ‖ ^ 2)) =
      sInf (Set.range fun θ : EuclideanSpace ℝ (Fin d) ↦
        populationRisk P (linearPredictor θ) + lam * ‖θ‖ ^ 2) := by rfl

private lemma continuous_inv_of_posDef {α : Type*} [TopologicalSpace α] {d : ℕ}
    {A : α → Matrix (Fin d) (Fin d) ℝ} (hA_cont : Continuous A) (hA_pos : ∀ x, (A x).PosDef) :
    Continuous (fun x ↦ (A x)⁻¹) := by
  have heq : (fun x ↦ (A x)⁻¹) = fun x ↦ ((A x).det)⁻¹ • (A x).adjugate := by
    ext x i j; rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [heq]
  exact (hA_cont.matrix_det.inv₀ fun x ↦ (hA_pos x).det_pos.ne').smul hA_cont.matrix_adjugate

private lemma continuous_toEuclideanLin_apply {α : Type*} [TopologicalSpace α] {d : ℕ}
    {A : α → Matrix (Fin d) (Fin d) ℝ} {v : α → EuclideanSpace ℝ (Fin d)}
    (hA : Continuous A) (hv : Continuous v) :
    Continuous (fun x ↦ (A x).toEuclideanLin (v x)) := by
  let e := EuclideanSpace.equiv (Fin d) ℝ
  have heq : (fun x ↦ (A x).toEuclideanLin (v x)) =
      fun x ↦ e.symm (fun i ↦ ∑ j : Fin d, A x i j * e (v x) j) := by
    ext x i
    have hdot : ((A x).toEuclideanLin (v x)) i = ∑ j : Fin d, A x i j * (v x) j := by
      simp [dotProduct, Matrix.mulVec]
    simpa [e] using hdot
  rw [heq]; refine e.symm.continuous.comp
    (continuous_pi fun i ↦ continuous_finsetSum Finset.univ fun j _ ↦ ?_)
  exact ((continuous_entry_pi d i j).comp hA).mul ((continuous_apply j).comp (e.continuous.comp hv))

private lemma continuous_sampleCovMatrix_obs {n d : ℕ} :
    Continuous (fun z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
      sampleCovMatrix (fun i ↦ (z i).1)) := by
  refine continuous_matrix fun a b ↦ ?_
  have heq : (fun z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
      sampleCovMatrix (fun i ↦ (z i).1) a b) =
      fun z ↦ (1 / (n : ℝ)) * ∑ i : Fin n, (z i).1 a * (z i).1 b := by
    ext z; simp only [sampleCovMatrix_def, Matrix.smul_apply, Matrix.sum_apply,
      Matrix.vecMulVec_apply, smul_eq_mul]
  rw [heq]; refine continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦ ?_)
  have hi : Continuous (fun z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦ (z i).1) :=
    continuous_fst.comp (continuous_apply i)
  exact ((EuclideanSpace.proj a).continuous.comp hi).mul
    ((EuclideanSpace.proj b).continuous.comp hi)

private lemma continuous_ridgeEstimator_obs {n d : ℕ} {lam : ℝ} (hlam : 0 < lam) :
    Continuous (fun z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
      ridgeEstimator lam (fun i ↦ (z i).1) (fun i ↦ (z i).2)) := by
  have heq : (fun z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
      ridgeEstimator lam (fun i ↦ (z i).1) (fun i ↦ (z i).2)) =
      fun z ↦ (sampleCovMatrix (fun i ↦ (z i).1) + lam • 1)⁻¹.toEuclideanLin
        ((1 / (n : ℝ)) • ∑ i : Fin n, (z i).2 • (z i).1) :=
    funext fun _ ↦ ridgeEstimator_eq lam _ _
  rw [heq]; refine continuous_toEuclideanLin_apply
    (continuous_inv_of_posDef (continuous_sampleCovMatrix_obs.add continuous_const)
      fun _ ↦ posDef_sampleCovMatrix_add_smul_one _ hlam) ?_
  have hsum : Continuous (fun z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
      ∑ i : Fin n, (z i).2 • (z i).1) :=
    continuous_finsetSum Finset.univ fun i _ ↦ by
      have hi : Continuous (fun z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦ z i) :=
        continuous_apply i
      exact (continuous_snd.comp hi).smul (continuous_fst.comp hi)
  exact (continuous_const (y := (1 / (n : ℝ)))).smul hsum

private lemma continuous_ridgeLeverageScore_obs {n d : ℕ} (hn : 1 ≤ n) {lam : ℝ}
    (hlam : 0 < lam) :
    Continuous (fun p : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d) ↦
      ridgeLeverageScore lam (fun i ↦ (p.1 i).1) p.2) := by
  let G : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d) →
      Matrix (Fin d) (Fin d) ℝ :=
    fun p ↦ ∑ i : Fin n, Matrix.vecMulVec (p.1 i).1.ofLp (p.1 i).1.ofLp +
      (lam * (n : ℝ)) • 1 + Matrix.vecMulVec p.2.ofLp p.2.ofLp
  have hG_cont : Continuous G := by
    refine continuous_matrix fun a b ↦ ?_
    have heq : (fun p : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d) ↦
        G p a b) = fun p ↦ (∑ i : Fin n, (p.1 i).1 a * (p.1 i).1 b) +
          (lam * (n : ℝ)) * (1 : Matrix (Fin d) (Fin d) ℝ) a b + p.2 a * p.2 b := by
      ext p; simp only [G, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, smul_eq_mul]
    rw [heq]; refine ((continuous_finsetSum Finset.univ fun i _ ↦ ?_).add continuous_const).add
      (((EuclideanSpace.proj a).continuous.comp continuous_snd).mul
        ((EuclideanSpace.proj b).continuous.comp continuous_snd))
    have hi : Continuous (fun p :
        (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d) ↦ (p.1 i).1) :=
      continuous_fst.comp ((continuous_apply i).comp continuous_fst)
    exact ((EuclideanSpace.proj a).continuous.comp hi).mul
      ((EuclideanSpace.proj b).continuous.comp hi)
  have hG_pos (p) : (G p).PosDef :=
    posDef_add_vecMulVec_self (posDef_gram_add_smul_one hn hlam (fun i ↦ (p.1 i).1)) p.2
  simpa only [ridgeLeverageScore_apply] using
    (continuous_toEuclideanLin_apply (continuous_inv_of_posDef hG_cont hG_pos)
      continuous_snd).inner continuous_snd

private lemma continuous_empiricalMaxAbs_obs {n : ℕ} :
    Continuous (fun z : Fin n → ℝ ↦ empiricalMaxAbs z) := by
  have h (s : Finset (Fin n)) :
      Continuous (fun z : Fin n → ℝ ↦ (s.sup (fun i : Fin n ↦ ‖z i‖₊) : ℝ≥0)) := by
    induction s using Finset.cons_induction with
    | empty => simpa using continuous_const
    | cons a s _ ih =>
        simp_rw [Finset.sup_cons]; exact (continuous_nnNorm.comp (continuous_apply a)).sup ih
  rw [empiricalMaxAbs_def]; exact NNReal.continuous_coe.comp (h Finset.univ)
private lemma norm_ridgeEstimator_sq_le {n d : ℕ} (hn : 1 ≤ n) {lam b : ℝ}
    (hlam : 0 < lam) (X : Fin n → EuclideanSpace ℝ (Fin d))
    {Y : Fin n → ℝ} (hY : ∀ i : Fin n, |Y i| ≤ b) :
    lam * ‖ridgeEstimator lam X Y‖ ^ 2 ≤ b ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hopt := isMinOn_ridgeEstimator hlam X Y (Set.mem_univ (0 : EuclideanSpace ℝ (Fin d)))
  have her0 : empiricalRisk X Y (linearPredictor 0) ≤ b ^ 2 := by
    rw [empiricalRisk_def]; simp_rw [linearPredictor_zero_left, zero_sub, neg_sq]
    rw [div_le_iff₀ hn_pos]
    calc ∑ i : Fin n, (Y i) ^ 2 ≤ ∑ _i : Fin n, b ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hY i) 2
      _ = b ^ 2 * (n : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  have hnonneg := empiricalRisk_nonneg X Y (linearPredictor (ridgeEstimator lam X Y))
  simp only [Set.mem_ofPred_eq, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, add_zero] at hopt
  linarith
private lemma loo_excess_risk_master {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n d : ℕ} (hn : 1 ≤ n) {lam b : ℝ} (hlam : 0 < lam)
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P]
    (hY : ∀ᵐ z ∂P, |z.2| ≤ b) (hX : MemLp Prod.fst 2 P)
    {Z : Fin n → Ω → EuclideanSpace ℝ (Fin d) × ℝ}
    (hZ_indep : iIndepFun Z μ) (hZ_meas : ∀ i, Measurable (Z i))
    (hZ_law : ∀ i, HasLaw (Z i) P μ)
    (F : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (hF_cont : Continuous
      (fun p : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d) ↦ F p.1 p.2))
    (hF_lin_bound : ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ, (∀ i, |(z i).2| ≤ b) →
        ∀ x : EuclideanSpace ℝ (Fin d), |F z x| ≤ C₁ * ‖x‖ + C₂)
    {κ δ : ℝ} (hκ : 0 ≤ κ)
    (h_loo_pt : ∀ w : Fin (n + 1) → EuclideanSpace ℝ (Fin d) × ℝ,
      (∀ i : Fin (n + 1), |(w i).2| ≤ b) →
      (∑ i : Fin (n + 1),
        ((F (fun j : Fin n ↦ w (i.succAbove j)) (w i).1 - (w i).2) ^ 2 -
          (linearPredictor (ridgeEstimator lam (fun j ↦ (w j).1) (fun j ↦ (w j).2)) (w i).1 -
            (w i).2) ^ 2)) ≤
        κ * (∑ i : Fin (n + 1),
          ridgeLeverageScore ((1 + 1 / (n : ℝ)) * lam)
            (fun j : Fin n ↦ (w (i.succAbove j)).1) (w i).1) + δ) :
    (∫ ω, populationRisk P (F (fun i ↦ Z i ω)) ∂μ) ≤
      (⨅ θ : EuclideanSpace ℝ (Fin d),
        (populationRisk P (linearPredictor θ) + lam * ‖θ‖ ^ 2)) +
      κ * (((popSecondMomentMatrix P + lam • 1)⁻¹ * popSecondMomentMatrix P).trace /
        (n + 1 : ℝ)) +
      δ / (n + 1 : ℝ) := by
  have : IsProbabilityMeasure μ := (hZ_law ⟨0, hn⟩).isProbabilityMeasure
  let 𝓧 := EuclideanSpace ℝ (Fin d) × ℝ
  set μn : Measure (Fin n → 𝓧) := Measure.pi fun _ : Fin n ↦ P
  set μn1 : Measure (Fin (n + 1) → 𝓧) := Measure.pi fun _ : Fin (n + 1) ↦ P
  have hn1_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hn1_cast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  have hZ_pi : HasLaw (fun ω i ↦ Z i ω) μn μ := hZ_indep.hasLaw_pi hZ_law
  have hae_μn : ∀ᵐ z ∂μn, ∀ i : Fin n, |(z i).2| ≤ b :=
    Filter.eventually_all.mpr fun i ↦
      (measurePreserving_eval (fun _ : Fin n ↦ P) i).quasiMeasurePreserving.ae hY
  have hae_μn1 : ∀ᵐ w ∂μn1, ∀ i : Fin (n + 1), |(w i).2| ≤ b :=
    Filter.eventually_all.mpr fun i ↦
      (measurePreserving_eval (fun _ : Fin (n + 1) ↦ P) i).quasiMeasurePreserving.ae hY
  obtain ⟨C₁, C₂, _, _, hF_bd⟩ := hF_lin_bound
  let L : 𝓧 × (Fin n → 𝓧) → ℝ := fun p ↦ (F p.2 p.1.1 - p.1.2) ^ 2
  have hL_cont : Continuous L :=
    ((hF_cont.comp (continuous_snd.prodMk
      (continuous_fst.comp continuous_fst))).sub (continuous_snd.comp continuous_fst)).pow 2
  have hdom_prod : Integrable
      (fun p : 𝓧 × (Fin n → 𝓧) ↦ 2 * C₁ ^ 2 * ‖p.1.1‖ ^ 2 + 2 * (C₂ + b) ^ 2) (P.prod μn) :=
    (((hX.integrable_norm_pow two_ne_zero).const_mul (2 * C₁ ^ 2)).comp_fst μn).add
      (integrable_const _)
  have hae_prod : ∀ᵐ p ∂(P.prod μn), |p.1.2| ≤ b ∧ ∀ i : Fin n, |(p.2 i).2| ≤ b :=
    (Measure.quasiMeasurePreserving_fst.ae hY).and (Measure.quasiMeasurePreserving_snd.ae hae_μn)
  have hL_int : Integrable L (P.prod μn) := by
    refine hdom_prod.mono' hL_cont.aestronglyMeasurable ?_
    filter_upwards [hae_prod] with p ⟨hy0, hy_tr⟩
    dsimp only [L]; rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h2 : |F p.2 p.1.1 - p.1.2| ≤ C₁ * ‖p.1.1‖ + (C₂ + b) := by
      linarith [hF_bd p.2 hy_tr p.1.1, abs_sub (F p.2 p.1.1) p.1.2]
    have hsq : (F p.2 p.1.1 - p.1.2) ^ 2 ≤ (C₁ * ‖p.1.1‖ + (C₂ + b)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    nlinarith [sq_nonneg (C₁ * ‖p.1.1‖ - (C₂ + b))]
  have hR_int_μn : Integrable (fun z : Fin n → 𝓧 ↦ populationRisk P (F z)) μn := by
    simpa only [populationRisk_def, L] using hL_int.integral_prod_right
  have hE_eq_prod : (∫ ω, populationRisk P (F (fun i ↦ Z i ω)) ∂μ) = ∫ p, L p ∂(P.prod μn) := by
    have hmap : μ.map (fun ω i ↦ Z i ω) = μn := hZ_pi.map_eq
    have hR_map : Integrable (fun z : Fin n → 𝓧 ↦ populationRisk P (F z))
        (μ.map (fun ω i ↦ Z i ω)) := hmap.symm ▸ hR_int_μn
    calc (∫ ω, populationRisk P (F (fun i ↦ Z i ω)) ∂μ)
        = ∫ z, populationRisk P (F z) ∂(μ.map (fun ω i ↦ Z i ω)) :=
          (integral_map (Measurable.of_eval fun i ↦ hZ_meas i).aemeasurable
            hR_map.aestronglyMeasurable).symm
      _ = ∫ p, L p ∂(P.prod μn) := by
          rw [hmap]; simpa only [populationRisk_def, L] using (integral_prod_symm L hL_int).symm
  let looLoss (i : Fin (n + 1)) (w : Fin (n + 1) → 𝓧) : ℝ :=
    (F (fun j : Fin n ↦ w (i.succAbove j)) (w i).1 - (w i).2) ^ 2
  have hloo_each (i : Fin (n + 1)) :
      Integrable (looLoss i) μn1 ∧ (∫ w, looLoss i w ∂μn1) = ∫ p, L p ∂(P.prod μn) := by
    have hmp : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ 𝓧) i)
        μn1 (P.prod μn) := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ P) i
    exact ⟨hmp.integrable_comp_of_integrable hL_int, hmp.integral_comp' L⟩
  have hE_eq_loo : (∫ ω, populationRisk P (F (fun i ↦ Z i ω)) ∂μ) =
      ∫ w, (∑ i : Fin (n + 1), looLoss i w) / (n + 1 : ℝ) ∂μn1 := by
    rw [hE_eq_prod, integral_div, integral_finsetSum Finset.univ fun i _ ↦ (hloo_each i).1]
    simp_rw [(hloo_each _).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hn1_cast]; field_simp [hn1_pos.ne']
  have hY_memLp : MemLp Prod.snd 2 P :=
    (memLp_two_iff_integrable_sq measurable_snd.aestronglyMeasurable).mpr
      (Integrable.of_bound (measurable_snd.pow_const 2).aestronglyMeasurable (b ^ 2) (by
        filter_upwards [hY] with z hz
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hz 2))
  let ridgeLoss (i : Fin (n + 1)) (w : Fin (n + 1) → 𝓧) : ℝ :=
    (linearPredictor (ridgeEstimator lam (fun j ↦ (w j).1) (fun j ↦ (w j).2)) (w i).1 - (w i).2) ^ 2
  let ridgeEmp (w : Fin (n + 1) → 𝓧) : ℝ :=
    empiricalRisk (fun j ↦ (w j).1) (fun j ↦ (w j).2)
      (linearPredictor (ridgeEstimator lam (fun j ↦ (w j).1) (fun j ↦ (w j).2)))
  have hridgeLoss_cont (i : Fin (n + 1)) : Continuous (ridgeLoss i) := by
    dsimp only [ridgeLoss]; simp_rw [linearPredictor_apply]
    exact (((continuous_ridgeEstimator_obs hlam).inner
      (continuous_fst.comp (continuous_apply i))).sub
      (continuous_snd.comp (continuous_apply i))).pow 2
  have hridgeEmp_dom : Integrable
      (fun w : Fin (n + 1) → 𝓧 ↦ (∑ i : Fin (n + 1), (w i).2 ^ 2) / ((n + 1 : ℕ) : ℝ)) μn1 :=
    (integrable_finsetSum Finset.univ fun i _ ↦
      (measurePreserving_eval (fun _ : Fin (n + 1) ↦ P) i).integrable_comp_of_integrable
        hY_memLp.integrable_sq).div_const _
  have hridgeEmp_le_zero (w : Fin (n + 1) → 𝓧) :
      ridgeEmp w ≤ (∑ i : Fin (n + 1), (w i).2 ^ 2) / ((n + 1 : ℕ) : ℝ) := by
    have hopt := isMinOn_ridgeEstimator hlam (fun j ↦ (w j).1) (fun j ↦ (w j).2)
      (Set.mem_univ (0 : EuclideanSpace ℝ (Fin d)))
    have h0 : empiricalRisk (fun j ↦ (w j).1) (fun j ↦ (w j).2) (linearPredictor 0) =
        (∑ i : Fin (n + 1), (w i).2 ^ 2) / ((n + 1 : ℕ) : ℝ) := by
      rw [empiricalRisk_def]; simp_rw [linearPredictor_zero_left, zero_sub, neg_sq]
    simp only [Set.mem_ofPred_eq, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, add_zero] at hopt
    change ridgeEmp w +
        lam * ‖ridgeEstimator lam (fun j ↦ (w j).1) (fun j ↦ (w j).2)‖ ^ 2 ≤ _ at hopt
    linarith [mul_nonneg hlam.le (sq_nonneg
      ‖ridgeEstimator lam (fun j ↦ (w j).1) (fun j ↦ (w j).2)‖)]
  have hridgeLoss_int (i : Fin (n + 1)) : Integrable (ridgeLoss i) μn1 := by
    refine (hridgeEmp_dom.const_mul ((n + 1 : ℕ) : ℝ)).mono'
      (hridgeLoss_cont i).aestronglyMeasurable (.of_forall fun w ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 := Finset.single_le_sum (f := fun j ↦ ridgeLoss j w)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    have h2 := mul_le_mul_of_nonneg_left (hridgeEmp_le_zero w) (Nat.cast_nonneg (n + 1))
    dsimp only [ridgeEmp] at h2
    rw [empiricalRisk_def, mul_div_cancel₀ _ (Nat.cast_pos.mpr (Nat.succ_pos n)).ne'] at h2
    linarith
  have hridgeEmp_int : Integrable ridgeEmp μn1 := by
    have heq : ridgeEmp = fun w ↦ (∑ i : Fin (n + 1), ridgeLoss i w) / (n + 1 : ℝ) := by
      ext w; dsimp only [ridgeEmp]; rw [empiricalRisk_def, hn1_cast]
    rw [heq]; exact (integrable_finsetSum Finset.univ fun i _ ↦ hridgeLoss_int i).div_const _
  have hinf_ge : (∫ w, ridgeEmp w ∂μn1) ≤
      ⨅ θ : EuclideanSpace ℝ (Fin d),
        (populationRisk P (linearPredictor θ) + lam * ‖θ‖ ^ 2) := by
    refine le_ciInf fun θ ↦ ?_
    have hlin : MemLp (fun z : 𝓧 ↦ linearPredictor θ z.1) 2 P := by
      dsimp only [𝓧]; simpa only [Function.comp_def, linearPredictor_apply, innerSL_apply_apply]
        using ((innerSL ℝ) θ).comp_memLp' hX
    have hθ_int_P := (hlin.sub hY_memLp).integrable_sq
    have hθ_cont : Continuous (fun z : 𝓧 ↦ (linearPredictor θ z.1 - z.2) ^ 2) := by
      simp_rw [linearPredictor_apply]
      exact ((continuous_const.inner continuous_fst).sub continuous_snd).pow 2
    have hθ_each (i : Fin (n + 1)) :
        Integrable (fun w : Fin (n + 1) → 𝓧 ↦ (linearPredictor θ (w i).1 - (w i).2) ^ 2) μn1 ∧
          (∫ w, (linearPredictor θ (w i).1 - (w i).2) ^ 2 ∂μn1) =
            populationRisk P (linearPredictor θ) := by
      have hmp := measurePreserving_eval (fun _ : Fin (n + 1) ↦ P) i
      refine ⟨hmp.integrable_comp_of_integrable hθ_int_P, ?_⟩
      rw [populationRisk_def, ← hmp.map_eq,
        integral_map (measurable_pi_apply i).aemeasurable hθ_cont.aestronglyMeasurable]
    have hθ_er_int : Integrable (fun w : Fin (n + 1) → 𝓧 ↦
        empiricalRisk (fun j ↦ (w j).1) (fun j ↦ (w j).2) (linearPredictor θ)) μn1 := by
      simp_rw [empiricalRisk_def]
      exact (integrable_finsetSum Finset.univ fun i _ ↦ (hθ_each i).1).div_const _
    have hpt_le (w : Fin (n + 1) → 𝓧) :
        ridgeEmp w ≤ empiricalRisk (fun j ↦ (w j).1) (fun j ↦ (w j).2) (linearPredictor θ) +
          lam * ‖θ‖ ^ 2 := by
      have hopt := isMinOn_ridgeEstimator hlam (fun j ↦ (w j).1) (fun j ↦ (w j).2) (Set.mem_univ θ)
      simp only [Set.mem_ofPred_eq] at hopt
      change ridgeEmp w +
          lam * ‖ridgeEstimator lam (fun j ↦ (w j).1) (fun j ↦ (w j).2)‖ ^ 2 ≤ _ at hopt
      linarith [mul_nonneg hlam.le (sq_nonneg
        ‖ridgeEstimator lam (fun j ↦ (w j).1) (fun j ↦ (w j).2)‖)]
    calc (∫ w, ridgeEmp w ∂μn1)
        ≤ ∫ w, (empiricalRisk (fun j ↦ (w j).1) (fun j ↦ (w j).2) (linearPredictor θ) +
            lam * ‖θ‖ ^ 2) ∂μn1 :=
          integral_mono hridgeEmp_int (hθ_er_int.add (integrable_const _)) hpt_le
      _ = populationRisk P (linearPredictor θ) + lam * ‖θ‖ ^ 2 := by
          rw [integral_add hθ_er_int (integrable_const _)]
          simp_rw [empiricalRisk_def, integral_div,
            integral_finsetSum Finset.univ fun i _ ↦ (hθ_each i).1, (hθ_each _).2,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, integral_const,
            probReal_univ, one_smul]
          rw [mul_div_cancel_left₀ _ (Nat.cast_pos.mpr (Nat.succ_pos n)).ne']
  let trTerm (w : Fin (n + 1) → 𝓧) : ℝ :=
    ((sampleCovMatrix (fun j ↦ (w j).1) + lam • 1)⁻¹ * sampleCovMatrix (fun j ↦ (w j).1)).trace
  have htr_cont : Continuous trTerm :=
    (continuousOn_trace_inv_add_mul_pi hlam).comp_continuous
      (continuous_pi fun a ↦ continuous_pi fun c ↦
        (continuous_entry_pi d a c).comp (continuous_sampleCovMatrix_obs (n := n + 1) (d := d)))
      fun w ↦ posSemidef_sampleCovMatrix (fun j ↦ (w j).1)
  have htr_int : Integrable trTerm μn1 :=
    Integrable.of_bound htr_cont.aestronglyMeasurable (d : ℝ) (.of_forall fun w ↦ by
      obtain ⟨h0, hd⟩ := trace_inv_add_smul_mul_bounds
        (posSemidef_sampleCovMatrix (fun j ↦ (w j).1)) hlam
      dsimp only [trTerm]; rwa [Real.norm_of_nonneg h0])
  have hcoord_law (j : Fin (n + 1)) : HasLaw (fun w : Fin (n + 1) → 𝓧 ↦ w j) P μn1 :=
    ⟨(measurable_pi_apply j).aemeasurable,
      (measurePreserving_eval (fun _ : Fin (n + 1) ↦ P) j).map_eq⟩
  have htr_jensen : (∫ w, trTerm w ∂μn1) ≤
      ((popSecondMomentMatrix P + lam • 1)⁻¹ * popSecondMomentMatrix P).trace :=
    integral_trace_sampleCovMatrix_le hlam hX hcoord_law
  have hdiff_int : Integrable (fun w : Fin (n + 1) → 𝓧 ↦
      (∑ i : Fin (n + 1), (looLoss i w - ridgeLoss i w)) / (n + 1 : ℝ)) μn1 :=
    (integrable_finsetSum Finset.univ fun i _ ↦ (hloo_each i).1.sub (hridgeLoss_int i)).div_const _
  have hrhs_int : Integrable (fun w : Fin (n + 1) → 𝓧 ↦ (κ * trTerm w + δ) / (n + 1 : ℝ)) μn1 :=
    ((htr_int.const_mul κ).add (integrable_const δ)).div_const _
  have hdiff_le := integral_mono_ae hdiff_int hrhs_int (by
    filter_upwards [hae_μn1] with w hw; refine div_le_div_of_nonneg_right ?_ hn1_pos.le
    have hpt := h_loo_pt w hw
    rwa [sum_loo_ridgeLeverageScore_eq_trace hn hlam (fun j ↦ (w j).1)] at hpt)
  have hdiff_lhs : (∫ w, (∑ i : Fin (n + 1), (looLoss i w - ridgeLoss i w)) / (n + 1 : ℝ) ∂μn1) =
      (∫ ω, populationRisk P (F (fun i ↦ Z i ω)) ∂μ) - ∫ w, ridgeEmp w ∂μn1 := by
    have hsplit : (fun w : Fin (n + 1) → 𝓧 ↦
        (∑ i : Fin (n + 1), (looLoss i w - ridgeLoss i w)) / (n + 1 : ℝ)) =
        fun w ↦ (∑ i : Fin (n + 1), looLoss i w) / (n + 1 : ℝ) - ridgeEmp w := by
      ext w; dsimp only [ridgeEmp]
      rw [Finset.sum_sub_distrib, sub_div, empiricalRisk_def, hn1_cast]
    rw [hsplit, integral_sub
      ((integrable_finsetSum Finset.univ fun i _ ↦ (hloo_each i).1).div_const _) hridgeEmp_int,
      ← hE_eq_loo]
  have hdiff_rhs : (∫ w, (κ * trTerm w + δ) / (n + 1 : ℝ) ∂μn1) =
      κ * ((∫ w, trTerm w ∂μn1) / (n + 1 : ℝ)) + δ / (n + 1 : ℝ) := by
    have hsplit : (fun w : Fin (n + 1) → 𝓧 ↦ (κ * trTerm w + δ) / (n + 1 : ℝ)) =
        fun w ↦ κ * (trTerm w / (n + 1 : ℝ)) + δ / (n + 1 : ℝ) := by ext w; ring
    rw [hsplit, integral_add ((htr_int.div_const _).const_mul κ) (integrable_const _),
      integral_const_mul, integral_div, integral_const, probReal_univ, one_smul]
  rw [hdiff_lhs, hdiff_rhs] at hdiff_le
  linarith [mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right htr_jensen hn1_pos.le) hκ]

/-- **Random-design excess risk bound for the ridge Forster–Warmuth estimator**: for $n \ge 1$,
$\lambda > 0$, $|Y| \le b$ almost surely under $P$, $X \in L^2(P)$, and i.i.d. observations
$Z_1, \dots, Z_n \sim P$,
$\mathbb{E}[R(\widehat{f}_\lambda)] \le \inf_{\theta \in \mathbb{R}^d}
\{R(f_\theta) + \lambda \lVert\theta\rVert^2\} + 2 b^2 \frac{\mathrm{tr}((\Sigma + \lambda
I_d)^{-1}\Sigma)}{n + 1}$. -/
theorem ridgeFW_excess_risk_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n d : ℕ} (hn : 1 ≤ n) {lam b : ℝ} (hlam : 0 < lam)
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P]
    (hY : ∀ᵐ z ∂P, |z.2| ≤ b) (hX : MemLp Prod.fst 2 P)
    {Z : Fin n → Ω → EuclideanSpace ℝ (Fin d) × ℝ}
    (hZ_indep : iIndepFun Z μ) (hZ_meas : ∀ i, Measurable (Z i))
    (hZ_law : ∀ i, HasLaw (Z i) P μ) :
    (∫ ω, populationRisk P
        (ridgeFWEstimator lam (fun i ↦ (Z i ω).1) (fun i ↦ (Z i ω).2)) ∂μ) ≤
      (⨅ θ : EuclideanSpace ℝ (Fin d),
        (populationRisk P (linearPredictor θ) + lam * ‖θ‖ ^ 2)) +
      2 * b ^ 2 * (((popSecondMomentMatrix P + lam • 1)⁻¹ * popSecondMomentMatrix P).trace /
        (n + 1 : ℝ)) := by
  set lam' := (1 + 1 / (n : ℝ)) * lam
  have hlam' : 0 < lam' := by dsimp only [lam']; positivity
  let F : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun z x ↦ ridgeFWEstimator lam (fun i ↦ (z i).1) (fun i ↦ (z i).2) x
  have hF_cont : Continuous
      (fun p : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d) ↦ F p.1 p.2) := by
    dsimp only [F]; simp_rw [ridgeFWEstimator_apply, linearPredictor_apply]
    exact ((continuous_const.sub (continuous_ridgeLeverageScore_obs hn hlam')).pow 2).mul
      (((continuous_ridgeEstimator_obs hlam').comp continuous_fst).inner continuous_snd)
  have hF_bd : ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ, (∀ i, |(z i).2| ≤ b) →
        ∀ x : EuclideanSpace ℝ (Fin d), |F z x| ≤ C₁ * ‖x‖ + C₂ := by
    refine ⟨Real.sqrt (b ^ 2 / lam'), 0, Real.sqrt_nonneg _, le_rfl, fun z hz x ↦ ?_⟩
    dsimp only [F]; rw [ridgeFWEstimator_apply, linearPredictor_apply, add_zero, abs_mul]
    have hh0 := ridgeLeverageScore_nonneg hn hlam' (fun i ↦ (z i).1) x
    have hh1 := ridgeLeverageScore_le_one hn hlam' (fun i ↦ (z i).1) x
    have h1h_le : |(1 - ridgeLeverageScore lam' (fun i ↦ (z i).1) x) ^ 2| ≤ 1 := by
      rw [abs_of_nonneg (sq_nonneg _)]; nlinarith
    have hθ_sq := norm_ridgeEstimator_sq_le hn hlam' (fun i ↦ (z i).1) hz
    have hθ_le : ‖ridgeEstimator lam' (fun i ↦ (z i).1) (fun i ↦ (z i).2)‖ ≤
        Real.sqrt (b ^ 2 / lam') := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt ((le_div_iff₀ hlam').mpr (by linarith))
    exact (mul_le_mul h1h_le (abs_real_inner_le_norm _ _) (abs_nonneg _) zero_le_one).trans
      (by rw [one_mul]; exact mul_le_mul_of_nonneg_right hθ_le (norm_nonneg _))
  have h_pt (w : Fin (n + 1) → EuclideanSpace ℝ (Fin d) × ℝ)
      (hw : ∀ i : Fin (n + 1), |(w i).2| ≤ b) :
      (∑ i : Fin (n + 1),
        ((F (fun j : Fin n ↦ w (i.succAbove j)) (w i).1 - (w i).2) ^ 2 -
          (linearPredictor (ridgeEstimator lam (fun j ↦ (w j).1) (fun j ↦ (w j).2)) (w i).1 -
            (w i).2) ^ 2)) ≤
        (2 * b ^ 2) * (∑ i : Fin (n + 1),
          ridgeLeverageScore lam' (fun j : Fin n ↦ (w (i.succAbove j)).1) (w i).1) + 0 := by
    rw [add_zero, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    set X_i := fun j : Fin n ↦ (w (i.succAbove j)).1
    set Y_i := fun j : Fin n ↦ (w (i.succAbove j)).2
    set h_i := ridgeLeverageScore lam' X_i (w i).1
    set u_i := linearPredictor (ridgeEstimator lam' X_i Y_i) (w i).1
    have h_upd := loo_ridge_residual_sq_eq hn hlam (fun j ↦ (w j).1) (fun j ↦ (w j).2) i
    dsimp only at h_upd
    have hF_eq : F (fun j : Fin n ↦ w (i.succAbove j)) (w i).1 = (1 - h_i) ^ 2 * u_i := rfl
    rw [hF_eq, h_upd]
    change ((1 - h_i) ^ 2 * u_i - (w i).2) ^ 2 - (1 - h_i) ^ 2 * (u_i - (w i).2) ^ 2 ≤
      2 * b ^ 2 * h_i
    have hh0 : 0 ≤ h_i := ridgeLeverageScore_nonneg hn hlam' X_i (w i).1
    have hh1 : h_i ≤ 1 := ridgeLeverageScore_le_one hn hlam' X_i (w i).1
    have hy_sq : (w i).2 ^ 2 ≤ b ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hw i) 2
    have halg : ((1 - h_i) ^ 2 * u_i - (w i).2) ^ 2 - (1 - h_i) ^ 2 * (u_i - (w i).2) ^ 2 =
        -(1 - h_i) ^ 2 * (1 - (1 - h_i) ^ 2) * u_i ^ 2 + (2 * h_i - h_i ^ 2) * (w i).2 ^ 2 := by
      ring
    have hneg : 0 ≤ (1 - h_i) ^ 2 * (1 - (1 - h_i) ^ 2) * u_i ^ 2 :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (by nlinarith)) (sq_nonneg _)
    linarith [mul_le_mul_of_nonneg_left hy_sq (show 0 ≤ 2 * h_i - h_i ^ 2 by nlinarith),
      mul_le_mul_of_nonneg_right (show 2 * h_i - h_i ^ 2 ≤ 2 * h_i by nlinarith [sq_nonneg h_i])
        (sq_nonneg b)]
  simpa only [F, zero_div, add_zero] using loo_excess_risk_master hn hlam hY hX hZ_indep
    hZ_meas hZ_law F hF_cont hF_bd (by positivity : 0 ≤ 2 * b ^ 2) h_pt

private lemma contraction_leverage_bound {b u U y h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1)
    (hU : |U| ≤ b) (hy : |y| ≤ b) (hcontr : (U - y) ^ 2 ≤ (u - y) ^ 2) :
    (U - y) ^ 2 - (1 - h) ^ 2 * (u - y) ^ 2 ≤ 8 * b ^ 2 * h := by
  have hdiff_abs : |U - y| ≤ 2 * b := by linarith [abs_sub U y]
  have hdiff_sq : (U - y) ^ 2 ≤ 4 * b ^ 2 := by
    have h1 : (U - y) ^ 2 ≤ (2 * b) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdiff_abs 2
    linarith [show (2 * b) ^ 2 = 4 * b ^ 2 by ring]
  have hm := mul_le_mul_of_nonneg_left hcontr (sq_nonneg (1 - h))
  have h1 : (U - y) ^ 2 - (1 - h) ^ 2 * (u - y) ^ 2 ≤ (2 * h - h ^ 2) * (U - y) ^ 2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_left hdiff_sq (show 0 ≤ 2 * h - h ^ 2 by nlinarith),
    mul_le_mul_of_nonneg_right (show 2 * h - h ^ 2 ≤ 2 * h by nlinarith [sq_nonneg h])
      (by positivity : 0 ≤ 4 * b ^ 2)]

private lemma truncated_loo_pointwise_le {b' b h u y : ℝ} (hb' : 0 ≤ b') (hb'_le : b' ≤ b)
    (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (hy_b' : |y| ≤ b') :
    (truncationMap b' u - y) ^ 2 - (1 - h) ^ 2 * (u - y) ^ 2 ≤ 8 * b ^ 2 * h :=
  contraction_leverage_bound hh0 hh1 ((abs_truncationMap_le hb' u).trans hb'_le)
    (hy_b'.trans hb'_le) (sq_truncationMap_sub_le hb' hy_b')

/-- **Random-design excess risk bound for the truncated ridge estimator**: for $n \ge 1$,
$\lambda > 0$, $|Y| \le b$ almost surely under $P$, $X \in L^2(P)$, and i.i.d. observations
$Z_1, \dots, Z_n \sim P$,
$\mathbb{E}[R(\widehat{g}_{\lambda, b})] \le \inf_{\theta \in \mathbb{R}^d}
\{R(f_\theta) + \lambda \lVert\theta\rVert^2\} + 8 b^2 \frac{\mathrm{tr}((\Sigma + \lambda
I_d)^{-1}\Sigma)}{n + 1}$. -/
theorem truncatedRidge_excess_risk_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n d : ℕ} (hn : 1 ≤ n) {lam b : ℝ} (hlam : 0 < lam)
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P]
    (hY : ∀ᵐ z ∂P, |z.2| ≤ b) (hX : MemLp Prod.fst 2 P)
    {Z : Fin n → Ω → EuclideanSpace ℝ (Fin d) × ℝ}
    (hZ_indep : iIndepFun Z μ) (hZ_meas : ∀ i, Measurable (Z i))
    (hZ_law : ∀ i, HasLaw (Z i) P μ) :
    (∫ ω, populationRisk P
        (truncatedRidgeEstimator lam b (fun i ↦ (Z i ω).1) (fun i ↦ (Z i ω).2)) ∂μ) ≤
      (⨅ θ : EuclideanSpace ℝ (Fin d),
        (populationRisk P (linearPredictor θ) + lam * ‖θ‖ ^ 2)) +
      8 * b ^ 2 * (((popSecondMomentMatrix P + lam • 1)⁻¹ * popSecondMomentMatrix P).trace /
        (n + 1 : ℝ)) := by
  have hb : 0 ≤ b := by obtain ⟨z, hz⟩ := hY.exists; exact (abs_nonneg _).trans hz
  set lam' := (1 + 1 / (n : ℝ)) * lam
  have hlam' : 0 < lam' := by dsimp only [lam']; positivity
  let F : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun z x ↦ truncatedRidgeEstimator lam b (fun i ↦ (z i).1) (fun i ↦ (z i).2) x
  have hF_cont : Continuous
      (fun p : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d) ↦ F p.1 p.2) := by
    dsimp only [F]
    simp_rw [truncatedRidgeEstimator_apply, truncationMap_apply, linearPredictor_apply]
    exact continuous_const.max (continuous_const.min
      (((continuous_ridgeEstimator_obs hlam').comp continuous_fst).inner continuous_snd))
  have hF_bd : ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ, (∀ i, |(z i).2| ≤ b) →
        ∀ x : EuclideanSpace ℝ (Fin d), |F z x| ≤ C₁ * ‖x‖ + C₂ :=
    ⟨0, b, le_rfl, hb, fun _ _ _ ↦ by rw [zero_mul, zero_add]; exact abs_truncationMap_le hb _⟩
  simpa only [F, zero_div, add_zero] using loo_excess_risk_master (κ := 8 * b ^ 2) (δ := 0)
    hn hlam hY hX hZ_indep hZ_meas hZ_law F hF_cont hF_bd (by positivity) fun w hw ↦ by
      rw [add_zero, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
      have h_upd := loo_ridge_residual_sq_eq hn hlam (fun j ↦ (w j).1) (fun j ↦ (w j).2) i
      dsimp only at h_upd; rw [h_upd]
      exact truncated_loo_pointwise_le hb le_rfl
        (ridgeLeverageScore_nonneg hn hlam' _ _) (ridgeLeverageScore_le_one hn hlam' _ _) (hw i)

private lemma sum_indicator_gt_loo_max_le_one {n : ℕ} (Y : Fin (n + 1) → ℝ) :
    (∑ i : Fin (n + 1),
      if empiricalMaxAbs (fun j : Fin n ↦ Y (i.succAbove j)) < |Y i| then (1 : ℝ) else 0) ≤ 1 := by
  classical
  let E : Finset (Fin (n + 1)) := Finset.univ.filter fun i : Fin (n + 1) ↦
    empiricalMaxAbs (fun j : Fin n ↦ Y (i.succAbove j)) < |Y i|
  have hcard : E.card ≤ 1 := Finset.card_le_one.mpr fun i₁ hi₁ i₂ hi₂ ↦ by
    by_contra hne
    obtain ⟨j₁, hj₁⟩ := Fin.exists_succAbove_eq (Ne.symm hne)
    obtain ⟨j₂, hj₂⟩ := Fin.exists_succAbove_eq hne
    have hle₁ : |Y i₂| ≤ empiricalMaxAbs (fun j : Fin n ↦ Y (i₁.succAbove j)) := by
      simpa only [hj₁] using abs_le_empiricalMaxAbs (fun j : Fin n ↦ Y (i₁.succAbove j)) j₁
    have hle₂ : |Y i₁| ≤ empiricalMaxAbs (fun j : Fin n ↦ Y (i₂.succAbove j)) := by
      simpa only [hj₂] using abs_le_empiricalMaxAbs (fun j : Fin n ↦ Y (i₂.succAbove j)) j₂
    linarith [(Finset.mem_filter.mp hi₁).2, (Finset.mem_filter.mp hi₂).2]
  have hsum : (∑ i : Fin (n + 1),
      if empiricalMaxAbs (fun j : Fin n ↦ Y (i.succAbove j)) < |Y i| then (1 : ℝ) else 0) =
      (E.card : ℝ) := by rw [← Finset.sum_filter]; simp [E]
  rw [hsum]; exact_mod_cast hcard

private lemma adaptive_loo_pointwise_le {b' b h u y : ℝ} (hb' : 0 ≤ b') (hb'_le : b' ≤ b)
    (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (hy : |y| ≤ b) :
    (truncationMap b' u - y) ^ 2 - (1 - h) ^ 2 * (u - y) ^ 2 ≤
      8 * b ^ 2 * h + b ^ 2 * (if b' < |y| then (1 : ℝ) else 0) := by
  have hb : 0 ≤ b := hb'.trans hb'_le
  obtain ⟨hy1, hy2⟩ := abs_le.mp hy
  split_ifs with hgt
  · rw [mul_one]
    rcases le_or_gt (u * y) 0 with hopp | hsame
    · have hcontr : (truncationMap b' u - y) ^ 2 ≤ (u - y) ^ 2 := by
        rw [truncationMap_apply]
        rcases lt_trichotomy u 0 with huneg | rfl | hupos
        · have hy0 : 0 ≤ y := by nlinarith
          rw [min_eq_right (huneg.le.trans hb')]
          rcases le_or_gt (-b') u with hmax | hmax
          · rw [max_eq_right hmax]
          · rw [max_eq_left hmax.le]; nlinarith
        · rw [min_eq_right hb', max_eq_right (by linarith)]
        · have hy0 : y ≤ 0 := by nlinarith
          rcases le_or_gt b' u with hmin | hmin
          · rw [min_eq_left hmin, max_eq_right (by linarith)]; nlinarith
          · rw [min_eq_right hmin.le, max_eq_right (by linarith)]
      linarith [contraction_leverage_bound hh0 hh1
        ((abs_truncationMap_le hb' u).trans hb'_le) hy hcontr, sq_nonneg b]
    · have hsame_sq : (truncationMap b' u - y) ^ 2 ≤ b ^ 2 := by
        rw [truncationMap_apply]
        rcases lt_or_ge 0 u with hupos | hunp
        · have hypos : 0 < y := by nlinarith
          have hmin0 : 0 ≤ min b' u := le_min hb' hupos.le
          have hmin_b : min b' u ≤ b := (min_le_left b' u).trans hb'_le
          rw [max_eq_right (by linarith : -b' ≤ min b' u)]; nlinarith
        · have huneg : u < 0 := lt_of_le_of_ne hunp fun h0 ↦ by simp [h0] at hsame
          have hyneg : y < 0 := by nlinarith
          rw [min_eq_right (huneg.le.trans hb')]
          have hmax_le0 : max (-b') u ≤ 0 := max_le (by linarith) huneg.le
          have hmax_geb : -b ≤ max (-b') u := (by linarith : -b ≤ -b').trans (le_max_left _ _)
          nlinarith
      linarith [mul_nonneg (sq_nonneg (1 - h)) (sq_nonneg (u - y)),
        (by positivity : 0 ≤ 8 * b ^ 2 * h)]
  · rw [mul_zero, add_zero]; exact truncated_loo_pointwise_le hb' hb'_le hh0 hh1 (not_lt.mp hgt)

/-- **Random-design excess risk bound for the adaptive truncated ridge estimator**: for $n \ge 1$,
$\lambda > 0$, $|Y| \le b$ almost surely under $P$, $X \in L^2(P)$, and i.i.d. observations
$Z_1, \dots, Z_n \sim P$, letting $\widehat{b} = \max_{1 \le i \le n} |Y_i|$ and
$\widehat{g}_\lambda = \widehat{g}_{\lambda, \widehat{b}}$,
$\mathbb{E}[R(\widehat{g}_\lambda)] \le \inf_{\theta \in \mathbb{R}^d}
\{R(f_\theta) + \lambda \lVert\theta\rVert^2\} + 8 b^2 \frac{\mathrm{tr}((\Sigma + \lambda
I_d)^{-1}\Sigma)}{n + 1} + \frac{b^2}{n + 1}$. -/
theorem adaptiveTruncatedRidge_excess_risk_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n d : ℕ} (hn : 1 ≤ n) {lam b : ℝ} (hlam : 0 < lam)
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P]
    (hY : ∀ᵐ z ∂P, |z.2| ≤ b) (hX : MemLp Prod.fst 2 P)
    {Z : Fin n → Ω → EuclideanSpace ℝ (Fin d) × ℝ}
    (hZ_indep : iIndepFun Z μ) (hZ_meas : ∀ i, Measurable (Z i))
    (hZ_law : ∀ i, HasLaw (Z i) P μ) :
    (∫ ω, populationRisk P
        (adaptiveTruncatedRidgeEstimator lam (fun i ↦ (Z i ω).1) (fun i ↦ (Z i ω).2)) ∂μ) ≤
      (⨅ θ : EuclideanSpace ℝ (Fin d),
        (populationRisk P (linearPredictor θ) + lam * ‖θ‖ ^ 2)) +
      8 * b ^ 2 * (((popSecondMomentMatrix P + lam • 1)⁻¹ * popSecondMomentMatrix P).trace /
        (n + 1 : ℝ)) +
      b ^ 2 / (n + 1 : ℝ) := by
  have hb : 0 ≤ b := by obtain ⟨z, hz⟩ := hY.exists; exact (abs_nonneg _).trans hz
  set lam' := (1 + 1 / (n : ℝ)) * lam
  have hlam' : 0 < lam' := by dsimp only [lam']; positivity
  let F : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun z x ↦ adaptiveTruncatedRidgeEstimator lam (fun i ↦ (z i).1) (fun i ↦ (z i).2) x
  have hY_vec_cont : Continuous
      (fun p : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d) ↦
        empiricalMaxAbs (fun i ↦ (p.1 i).2)) :=
    continuous_empiricalMaxAbs_obs.comp
      (continuous_pi fun i ↦ continuous_snd.comp ((continuous_apply i).comp continuous_fst))
  have hF_cont : Continuous
      (fun p : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d) ↦ F p.1 p.2) := by
    dsimp only [F]; simp_rw [adaptiveTruncatedRidgeEstimator_apply, truncatedRidgeEstimator_apply,
      truncationMap_apply, linearPredictor_apply]
    exact hY_vec_cont.neg.max (hY_vec_cont.min
      (((continuous_ridgeEstimator_obs hlam').comp continuous_fst).inner continuous_snd))
  have hF_bd : ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ, (∀ i, |(z i).2| ≤ b) →
        ∀ x : EuclideanSpace ℝ (Fin d), |F z x| ≤ C₁ * ‖x‖ + C₂ := by
    refine ⟨0, b, le_rfl, hb, fun z hz x ↦ ?_⟩
    rw [zero_mul, zero_add]; dsimp only [F]
    rw [adaptiveTruncatedRidgeEstimator_apply, truncatedRidgeEstimator_apply]
    exact (abs_truncationMap_le (empiricalMaxAbs_nonneg _) _).trans (empiricalMaxAbs_le hb hz)
  refine loo_excess_risk_master hn hlam hY hX hZ_indep hZ_meas hZ_law F hF_cont hF_bd
    (by positivity : 0 ≤ 8 * b ^ 2) fun w hw ↦ ?_
  have hsum_i (i : Fin (n + 1)) :
      (F (fun j : Fin n ↦ w (i.succAbove j)) (w i).1 - (w i).2) ^ 2 -
        (linearPredictor (ridgeEstimator lam (fun j ↦ (w j).1) (fun j ↦ (w j).2)) (w i).1 -
          (w i).2) ^ 2 ≤
        8 * b ^ 2 * ridgeLeverageScore lam' (fun j : Fin n ↦ (w (i.succAbove j)).1) (w i).1 +
          b ^ 2 * (if empiricalMaxAbs (fun j : Fin n ↦ (w (i.succAbove j)).2) < |(w i).2|
            then (1 : ℝ) else 0) := by
    have h_upd := loo_ridge_residual_sq_eq hn hlam (fun j ↦ (w j).1) (fun j ↦ (w j).2) i
    dsimp only at h_upd; rw [h_upd]
    exact adaptive_loo_pointwise_le (empiricalMaxAbs_nonneg _)
      (empiricalMaxAbs_le hb fun j ↦ hw (i.succAbove j))
      (ridgeLeverageScore_nonneg hn hlam' _ _) (ridgeLeverageScore_le_one hn hlam' _ _) (hw i)
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hsum_i i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  linarith [mul_le_mul_of_nonneg_left
    (sum_indicator_gt_loo_max_le_one (fun k ↦ (w k).2)) (sq_nonneg b)]

/-- **Combined random-design excess risk guarantees** for `ridgeFWEstimator`,
`truncatedRidgeEstimator`, and `adaptiveTruncatedRidgeEstimator`. -/
theorem improperRidge_excess_risk_bounds {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n d : ℕ} (hn : 1 ≤ n) {lam b : ℝ} (hlam : 0 < lam)
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P]
    (hY : ∀ᵐ z ∂P, |z.2| ≤ b) (hX : MemLp Prod.fst 2 P)
    {Z : Fin n → Ω → EuclideanSpace ℝ (Fin d) × ℝ}
    (hZ_indep : iIndepFun Z μ) (hZ_meas : ∀ i, Measurable (Z i))
    (hZ_law : ∀ i, HasLaw (Z i) P μ) :
    let R_inf := ⨅ θ : EuclideanSpace ℝ (Fin d),
      (populationRisk P (linearPredictor θ) + lam * ‖θ‖ ^ 2)
    let d_eff := ((popSecondMomentMatrix P + lam • 1)⁻¹ * popSecondMomentMatrix P).trace
    (∫ ω, populationRisk P
        (ridgeFWEstimator lam (fun i ↦ (Z i ω).1) (fun i ↦ (Z i ω).2)) ∂μ) ≤
      R_inf + 2 * b ^ 2 * (d_eff / (n + 1 : ℝ)) ∧
    (∫ ω, populationRisk P
        (truncatedRidgeEstimator lam b (fun i ↦ (Z i ω).1) (fun i ↦ (Z i ω).2)) ∂μ) ≤
      R_inf + 8 * b ^ 2 * (d_eff / (n + 1 : ℝ)) ∧
    (∫ ω, populationRisk P
        (adaptiveTruncatedRidgeEstimator lam (fun i ↦ (Z i ω).1) (fun i ↦ (Z i ω).2)) ∂μ) ≤
      R_inf + 8 * b ^ 2 * (d_eff / (n + 1 : ℝ)) + b ^ 2 / (n + 1 : ℝ) :=
  ⟨ridgeFW_excess_risk_le hn hlam hY hX hZ_indep hZ_meas hZ_law,
    truncatedRidge_excess_risk_le hn hlam hY hX hZ_indep hZ_meas hZ_law,
    adaptiveTruncatedRidge_excess_risk_le hn hlam hY hX hZ_indep hZ_meas hZ_law⟩

end ExcessRiskBounds

/-! ### 5. Counterexample Refuting Universal $m \ge 0$ in the Unbound $m^2$ Typo -/

section ErrataCounterexample

private lemma dirac_prod_rademacher_eq {𝒳 : Type*} [MeasurableSpace 𝒳] (x₀ : 𝒳) :
    (Measure.dirac x₀).prod rademacherMeasure =
      (1 / 2 : ℝ≥0) • Measure.dirac (x₀, (-1 : ℝ)) +
        (1 / 2 : ℝ≥0) • Measure.dirac (x₀, (1 : ℝ)) := by
  rw [rademacherMeasure_eq, Measure.prod_add, Measure.prod_smul_right, Measure.prod_smul_right,
    Measure.dirac_prod_dirac, Measure.dirac_prod_dirac]

private lemma integral_dirac_prod_rademacher {𝒳 : Type*} [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] (x₀ : 𝒳) (g : 𝒳 × ℝ → ℝ) :
    (∫ z, g z ∂((Measure.dirac x₀).prod rademacherMeasure)) =
      (1 / 2 : ℝ) * g (x₀, -1) + (1 / 2 : ℝ) * g (x₀, 1) := by
  have hint (y : ℝ) : Integrable g ((1 / 2 : ℝ≥0) • Measure.dirac (x₀, y)) :=
    (integrable_dirac (a := (x₀, y)) (by simp)).smul_measure (by simp)
  rw [dirac_prod_rademacher_eq x₀, integral_add_measure (hint (-1)) (hint 1)]
  simp [integral_smul_nnreal_measure, NNReal.smul_def]

/-- **Counterexample to universal $m \ge 0$ when $m^2$ replaces $b^2$**: on $d = 1$, $n = 1$,
$\lambda = 1$, and $b = 1$, let $e_0 = (1) \in \mathbb{R}^1$ and
$P = \delta_{e_0} \otimes \mathrm{rademacherMeasure}$. Then $P$ is a probability measure satisfying
$|Y| \le 1$ almost surely and $X \in L^2(P)$, a single sample $Z_0 \sim P$ satisfies all i.i.d.
hypotheses, $\inf_{\theta \in \mathbb{R}^1} \{R(f_\theta) + \lVert\theta\rVert^2\} = 1$, and at
$m = 0$ both $\mathbb{E}[R(\widehat{f}_1)]$ and $\mathbb{E}[R(\widehat{g}_{1, 1})]$ strictly exceed
$\inf_\theta \{R(f_\theta) + \lVert\theta\rVert^2\} + 0$. -/
theorem improperRidge_m_zero_counterexample :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let P : Measure (EuclideanSpace ℝ (Fin 1) × ℝ) := (Measure.dirac e₀).prod rademacherMeasure
    let Z : Fin 1 → (EuclideanSpace ℝ (Fin 1) × ℝ) → EuclideanSpace ℝ (Fin 1) × ℝ := fun _ z ↦ z
    let R_inf := ⨅ θ : EuclideanSpace ℝ (Fin 1),
      (populationRisk P (linearPredictor θ) + (1 : ℝ) * ‖θ‖ ^ 2)
    let d_eff := ((popSecondMomentMatrix P + (1 : ℝ) • 1)⁻¹ * popSecondMomentMatrix P).trace
    IsProbabilityMeasure P ∧ (∀ᵐ z ∂P, |z.2| ≤ (1 : ℝ)) ∧ MemLp Prod.fst 2 P ∧
      iIndepFun Z P ∧ (∀ i : Fin 1, Measurable (Z i)) ∧ (∀ i : Fin 1, HasLaw (Z i) P P) ∧
      R_inf = 1 ∧
      R_inf + 2 * (0 : ℝ) ^ 2 * (d_eff / (1 + 1 : ℝ)) <
        (∫ ω, populationRisk P
          (ridgeFWEstimator 1 (fun i ↦ (Z i ω).1) (fun i ↦ (Z i ω).2)) ∂P) ∧
      R_inf + 8 * (0 : ℝ) ^ 2 * (d_eff / (1 + 1 : ℝ)) <
        (∫ ω, populationRisk P
          (truncatedRidgeEstimator 1 1 (fun i ↦ (Z i ω).1) (fun i ↦ (Z i ω).2)) ∂P) := by
  intro e₀ P Z R_inf d_eff
  have hae_two : ∀ᵐ z ∂P, z = (e₀, (-1 : ℝ)) ∨ z = (e₀, (1 : ℝ)) := by
    rw [ae_iff]
    have hEq : {z : EuclideanSpace ℝ (Fin 1) × ℝ |
        ¬(z = (e₀, (-1 : ℝ)) ∨ z = (e₀, (1 : ℝ)))} =
        {(e₀, (-1 : ℝ)), (e₀, (1 : ℝ))}ᶜ := by ext z; simp [or_comm]
    rw [hEq]; dsimp only [P]; rw [dirac_prod_rademacher_eq e₀]; simp
  have hY_ae : ∀ᵐ z ∂P, |z.2| ≤ (1 : ℝ) := by
    filter_upwards [hae_two] with z hz; rcases hz with rfl | rfl <;> norm_num
  have hX_memLp : MemLp Prod.fst 2 P :=
    (memLp_const e₀).ae_eq (by filter_upwards [hae_two] with z hz; rcases hz with rfl | rfl <;> rfl)
  have hZ_indep : iIndepFun Z P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro s _ _
    rcases Finset.eq_empty_or_nonempty s with rfl | ⟨i₀, hi₀⟩
    · simp
    · have hs_eq : s = {0} := by
        ext j; simp only [Finset.mem_singleton]
        exact ⟨fun _ ↦ Subsingleton.elim j 0, fun hj ↦ hj ▸ Subsingleton.elim i₀ 0 ▸ hi₀⟩
      subst hs_eq; simp
  have hpop_eq (g : EuclideanSpace ℝ (Fin 1) → ℝ) : populationRisk P g = (g e₀) ^ 2 + 1 := by
    rw [populationRisk_def]; dsimp only [P]; rw [integral_dirac_prod_rademacher e₀]; ring
  have hR_inf : R_inf = 1 := by
    dsimp only [R_inf]
    refine ciInf_eq_of_forall_ge_of_forall_gt_exists_lt (fun θ ↦ ?_) (fun _ hw ↦ ⟨0, ?_⟩)
    · rw [hpop_eq]; nlinarith [sq_nonneg (linearPredictor θ e₀), sq_nonneg ‖θ‖]
    · rw [hpop_eq, linearPredictor_zero_left]; simpa using hw
  let X₁ : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ e₀
  let Y₁ : Fin 1 → ℝ := fun _ ↦ 1
  let lam2 : ℝ := (1 + 1 / ((1 : ℕ) : ℝ)) * 1
  have hlam2 : 0 < lam2 := by dsimp only [lam2]; positivity
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by
    simpa [e₀] using congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0
  have hu_pos : 0 < linearPredictor (ridgeEstimator lam2 X₁ Y₁) e₀ := by
    have hA := posDef_sampleCovMatrix_add_smul_one X₁ hlam2
    have hsum_eq : ((1 / ((1 : ℕ) : ℝ)) • ∑ i : Fin 1, Y₁ i • X₁ i) = e₀ := by simp [X₁, Y₁]
    rw [linearPredictor_apply, ridgeEstimator_eq, hsum_eq, real_inner_comm,
      inner_toEuclideanLin_eq_dot]
    simpa [star_trivial] using hA.inv.dotProduct_mulVec_pos
      (fun h ↦ he₀_ne (WithLp.ofLp_injective 2 h))
  have hfw_pos : 0 < ridgeFWEstimator 1 X₁ Y₁ e₀ := by
    rw [ridgeFWEstimator_apply]
    have hh_lt := ridgeLeverageScore_lt_one (le_rfl : 1 ≤ 1) hlam2 X₁ e₀
    dsimp only [lam2] at hh_lt hu_pos
    exact mul_pos (sq_pos_of_pos (by linarith)) hu_pos
  have htr_pos : 0 < truncatedRidgeEstimator 1 1 X₁ Y₁ e₀ := by
    rw [truncatedRidgeEstimator_apply, truncationMap_apply]
    exact lt_of_lt_of_le (lt_min zero_lt_one hu_pos)
      (le_max_right (-1) (min 1 (linearPredictor (ridgeEstimator lam2 X₁ Y₁) e₀)))
  have hfw_gt : R_inf + 2 * (0 : ℝ) ^ 2 * (d_eff / (1 + 1 : ℝ)) <
      (∫ ω, populationRisk P
        (ridgeFWEstimator 1 (fun i ↦ (Z i ω).1) (fun i ↦ (Z i ω).2)) ∂P) := by
    rw [hR_inf]; simp_rw [hpop_eq]; dsimp only [P, Z]; rw [integral_dirac_prod_rademacher e₀]
    have hsq0 : 0 ≤ (ridgeFWEstimator 1 (fun _ : Fin 1 ↦ e₀) (fun _ : Fin 1 ↦ -1) e₀) ^ 2 :=
      sq_nonneg _
    have hsq1 : 0 < (ridgeFWEstimator 1 X₁ Y₁ e₀) ^ 2 := sq_pos_of_pos hfw_pos
    dsimp only [X₁, Y₁] at hsq1; linarith
  have htr_gt : R_inf + 8 * (0 : ℝ) ^ 2 * (d_eff / (1 + 1 : ℝ)) <
      (∫ ω, populationRisk P
        (truncatedRidgeEstimator 1 1 (fun i ↦ (Z i ω).1) (fun i ↦ (Z i ω).2)) ∂P) := by
    rw [hR_inf]; simp_rw [hpop_eq]; dsimp only [P, Z]; rw [integral_dirac_prod_rademacher e₀]
    have hsq0 : 0 ≤
        (truncatedRidgeEstimator 1 1 (fun _ : Fin 1 ↦ e₀) (fun _ : Fin 1 ↦ -1) e₀) ^ 2 :=
      sq_nonneg _
    have hsq1 : 0 < (truncatedRidgeEstimator 1 1 X₁ Y₁ e₀) ^ 2 := sq_pos_of_pos htr_pos
    dsimp only [X₁, Y₁] at hsq1; linarith
  exact ⟨inferInstance, hY_ae, hX_memLp, hZ_indep, fun _ ↦ measurable_id,
    fun _ ↦ ⟨measurable_id.aemeasurable, Measure.map_id⟩, hR_inf, hfw_gt, htr_gt⟩

end ErrataCounterexample

end Papers.arxiv_2306_17151
