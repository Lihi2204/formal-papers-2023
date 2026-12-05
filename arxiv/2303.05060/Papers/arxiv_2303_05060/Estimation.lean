module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gladwin James V., Thomas Xavier, Nicy
   Sebastian, "Stress-strength reliability estimation for type-1 pathway generated exponential
   distribution with applications to AIDS incubation time", arXiv:2303.05060 (v1),
   https://arxiv.org/abs/2303.05060v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_05060.Distribution

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Maximum Likelihood Estimation for PGE-1 Stress-Strength Reliability

Formalizes Section 3.1 of James, Xavier, and Sebastian on two-sample maximum likelihood
estimation for independent $\mathrm{PGE\text{-}1}(a, \delta, \lambda, \eta_1, q)$ and
$\mathrm{PGE\text{-}1}(a, \delta, \lambda, \eta_2, q)$ samples: joint likelihood, log-likelihood,
exact first-order score functions with coordinate-wise `HasDerivAt` proofs, closed-form
conditional MLEs $\hat{\eta}_1, \hat{\eta}_2$, and plug-in stress-strength reliability
$\hat{R} = (\hat{\eta}_2 + 1 - \hat{q})/(\hat{\eta}_1 + \hat{\eta}_2 + 2(1 - \hat{q}))$.

## Main declarations

- `Papers.arxiv_2303_05060.pge1JointLikelihood`, `pge1LogLikelihood`,
  `exp_pge1LogLikelihood_eq_jointLikelihood`: two-sample joint likelihood and log-likelihood
  functions for independent samples `x : Fin n₁ → ℝ` and `y : Fin n₂ → ℝ`.
- `Papers.arxiv_2303_05060.pge1ScoreA`, `pge1ScoreDelta`, `pge1ScoreEta1`, `pge1ScoreEta2`,
  `pge1ScoreLam`, `pge1ScoreQ`: exact first-order partial derivatives of `pge1LogLikelihood` with
  coordinate-wise `HasDerivAt` theorems `hasDerivAt_pge1LogLikelihood_a` through
  `hasDerivAt_pge1LogLikelihood_q`.
- `Papers.arxiv_2303_05060.pge1MleEta1`, `pge1MleEta2`, `pge1MleEta1_pos`, `pge1MleEta2_pos`,
  `pge1ScoreEta1_eq_zero_iff`, `pge1ScoreEta2_eq_zero_iff`: closed-form conditional MLEs of
  `η₁` and `η₂` given `(a, δ, lam, q)`.

## Source correspondence

Compiled from `TPE.tex` (`arXiv:2303.05060v1`), Section 3.1
(lines 209–252).

## Formalization Notes

In `TPE.tex` (`arXiv:2303.05060v1`), line 224 prints upper limit $n_1$ instead of $n_2$ on the
final $Y$-sample sum in $\ell$, and line 244 prints $+n_1/(\eta_1+1-q) + n_2/(\eta_2+1-q)$
instead of $-n_1/(\eta_1+1-q) - n_2/(\eta_2+1-q)$ in $\partial\ell / \partial q$; both are
repaired here and witnessed by counterexamples in `Papers/arxiv_2303_05060/Counterexamples.lean`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2303_05060

/-! ### Private calculus helpers for first-order log-likelihood derivatives -/

private lemma hasDerivAt_var (x : ℝ) : HasDerivAt (fun t : ℝ ↦ t) 1 x := hasDerivAt_id x

private lemma pge1_u_pos {lam z : ℝ} (hlam : 0 < lam) (hz : 0 < z) :
    0 < 1 - Real.exp (-lam * z) :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))

private lemma hasDerivAt_pge1_base_a (a δ lam q z : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 1 - t * (1 - q) * (1 - Real.exp (-lam * z)) ^ δ)
      (-(1 - q) * (1 - Real.exp (-lam * z)) ^ δ) a :=
  ((((hasDerivAt_var a).mul_const (1 - q)).mul_const
    ((1 - Real.exp (-lam * z)) ^ δ)).const_sub 1).congr_deriv (by ring)

private lemma hasDerivAt_pge1_uPow_delta (δ : ℝ) {lam z : ℝ} (hlam : 0 < lam) (hz : 0 < z) :
    HasDerivAt (fun t : ℝ ↦ (1 - Real.exp (-lam * z)) ^ t)
      ((1 - Real.exp (-lam * z)) ^ δ * Real.log (1 - Real.exp (-lam * z))) δ :=
  ((hasDerivAt_var δ).const_rpow (pge1_u_pos hlam hz)).congr_deriv (by ring)

private lemma hasDerivAt_pge1_base_delta (a δ q : ℝ) {lam z : ℝ} (hlam : 0 < lam) (hz : 0 < z) :
    HasDerivAt (fun t : ℝ ↦ 1 - a * (1 - q) * (1 - Real.exp (-lam * z)) ^ t)
      (-a * (1 - q) * (1 - Real.exp (-lam * z)) ^ δ * Real.log (1 - Real.exp (-lam * z))) δ :=
  (((hasDerivAt_pge1_uPow_delta δ hlam hz).const_mul (a * (1 - q))).const_sub 1).congr_deriv
    (by ring)

private lemma hasDerivAt_pge1_neg_mul (lam z : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -t * z) (-z) lam :=
  ((hasDerivAt_var lam).neg.mul_const z).congr_deriv (by simp)

private lemma hasDerivAt_pge1_u_lam (lam z : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-t * z)) (z * Real.exp (-lam * z)) lam :=
  ((hasDerivAt_pge1_neg_mul lam z).exp.const_sub 1).congr_deriv (by ring)

private lemma hasDerivAt_pge1_log_u_lam {lam z : ℝ} (hlam : 0 < lam) (hz : 0 < z) :
    HasDerivAt (fun t : ℝ ↦ Real.log (1 - Real.exp (-t * z)))
      (z * Real.exp (-lam * z) / (1 - Real.exp (-lam * z))) lam :=
  (hasDerivAt_pge1_u_lam lam z).log (pge1_u_pos hlam hz).ne'

private lemma hasDerivAt_pge1_uPow_lam (δ : ℝ) {lam z : ℝ} (hlam : 0 < lam) (hz : 0 < z) :
    HasDerivAt (fun t : ℝ ↦ (1 - Real.exp (-t * z)) ^ δ)
      (δ * z * Real.exp (-lam * z) * (1 - Real.exp (-lam * z)) ^ (δ - 1)) lam :=
  ((hasDerivAt_pge1_u_lam lam z).rpow_const (p := δ)
    (Or.inl (pge1_u_pos hlam hz).ne')).congr_deriv (by ring)

private lemma hasDerivAt_pge1_base_lam (a δ q : ℝ) {lam z : ℝ} (hlam : 0 < lam) (hz : 0 < z) :
    HasDerivAt (fun t : ℝ ↦ 1 - a * (1 - q) * (1 - Real.exp (-t * z)) ^ δ)
      (-a * (1 - q) * δ * z * Real.exp (-lam * z) * (1 - Real.exp (-lam * z)) ^ (δ - 1)) lam :=
  (((hasDerivAt_pge1_uPow_lam δ hlam hz).const_mul (a * (1 - q))).const_sub 1).congr_deriv
    (by ring)

private lemma hasDerivAt_pge1_base_q (a δ lam q z : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 1 - a * (1 - t) * (1 - Real.exp (-lam * z)) ^ δ)
      (a * (1 - Real.exp (-lam * z)) ^ δ) q :=
  ((((hasDerivAt_var q).const_sub 1).const_mul a).mul_const
    ((1 - Real.exp (-lam * z)) ^ δ)).const_sub 1 |>.congr_deriv (by ring)

private lemma hasDerivAt_sum_log_base_a {n : ℕ} {z : Fin n → ℝ} {a δ lam q : ℝ} (c : ℝ)
    (ha : 0 < a) (hδ : 0 < δ) (hlam : 0 < lam) (hq : q < 1)
    (htrunc : (a * (1 - q)) ^ (-(1 / δ)) < 1)
    (hz : ∀ i, 0 < z i ∧ z i < pge1UpperBound a δ lam q) :
    HasDerivAt
      (fun t : ℝ ↦ c * ∑ i : Fin n, Real.log (1 - t * (1 - q) * (1 - Real.exp (-lam * z i)) ^ δ))
      (-(c * (1 - q)) * ∑ i : Fin n, (1 - Real.exp (-lam * z i)) ^ δ /
        (1 - a * (1 - q) * (1 - Real.exp (-lam * z i)) ^ δ)) a := by
  refine ((HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    (hasDerivAt_pge1_base_a a δ lam q (z i)).log
      (pge1Base_pos_and_lt_one ha hδ hlam hq htrunc (hz i).1 (hz i).2).1.ne').const_mul
    c).congr_deriv ?_
  rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring

private lemma hasDerivAt_sum_log_base_delta {n : ℕ} {z : Fin n → ℝ} {a δ lam q : ℝ} (c : ℝ)
    (ha : 0 < a) (hδ : 0 < δ) (hlam : 0 < lam) (hq : q < 1)
    (htrunc : (a * (1 - q)) ^ (-(1 / δ)) < 1)
    (hz : ∀ i, 0 < z i ∧ z i < pge1UpperBound a δ lam q) :
    HasDerivAt
      (fun t : ℝ ↦ c * ∑ i : Fin n, Real.log (1 - a * (1 - q) * (1 - Real.exp (-lam * z i)) ^ t))
      (-(c * (1 - q)) * ∑ i : Fin n, a * (1 - Real.exp (-lam * z i)) ^ δ *
        Real.log (1 - Real.exp (-lam * z i)) /
        (1 - a * (1 - q) * (1 - Real.exp (-lam * z i)) ^ δ)) δ := by
  refine ((HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    (hasDerivAt_pge1_base_delta a δ q hlam (hz i).1).log
      (pge1Base_pos_and_lt_one ha hδ hlam hq htrunc (hz i).1 (hz i).2).1.ne').const_mul
    c).congr_deriv ?_
  rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring

private lemma hasDerivAt_sum_log_u_lam {n : ℕ} {z : Fin n → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hz : ∀ i, 0 < z i) :
    HasDerivAt (fun t : ℝ ↦ ∑ i : Fin n, Real.log (1 - Real.exp (-t * z i)))
      (∑ i : Fin n, z i * Real.exp (-lam * z i) / (1 - Real.exp (-lam * z i))) lam :=
  HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hasDerivAt_pge1_log_u_lam hlam (hz i)

private lemma hasDerivAt_sum_log_base_lam {n : ℕ} {z : Fin n → ℝ} {a δ lam q : ℝ} (c : ℝ)
    (ha : 0 < a) (hδ : 0 < δ) (hlam : 0 < lam) (hq : q < 1)
    (htrunc : (a * (1 - q)) ^ (-(1 / δ)) < 1)
    (hz : ∀ i, 0 < z i ∧ z i < pge1UpperBound a δ lam q) :
    HasDerivAt
      (fun t : ℝ ↦ c * ∑ i : Fin n, Real.log (1 - a * (1 - q) * (1 - Real.exp (-t * z i)) ^ δ))
      (-∑ i : Fin n, c * (1 - q) * a * δ * z i * Real.exp (-lam * z i) *
        (1 - Real.exp (-lam * z i)) ^ (δ - 1) /
        (1 - a * (1 - q) * (1 - Real.exp (-lam * z i)) ^ δ)) lam := by
  refine ((HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    (hasDerivAt_pge1_base_lam a δ q hlam (hz i).1).log
      (pge1Base_pos_and_lt_one ha hδ hlam hq htrunc (hz i).1 (hz i).2).1.ne').const_mul
    c).congr_deriv ?_
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring

private lemma hasDerivAt_sum_log_base_q {n : ℕ} {z : Fin n → ℝ} {a δ lam q : ℝ} (ha : 0 < a)
    (hδ : 0 < δ) (hlam : 0 < lam) (hq : q < 1) (htrunc : (a * (1 - q)) ^ (-(1 / δ)) < 1)
    (hz : ∀ i, 0 < z i ∧ z i < pge1UpperBound a δ lam q) :
    HasDerivAt
      (fun t : ℝ ↦ ∑ i : Fin n, Real.log (1 - a * (1 - t) * (1 - Real.exp (-lam * z i)) ^ δ))
      (∑ i : Fin n, a * (1 - Real.exp (-lam * z i)) ^ δ /
        (1 - a * (1 - q) * (1 - Real.exp (-lam * z i)) ^ δ)) q :=
  HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    (hasDerivAt_pge1_base_q a δ lam q (z i)).log
      (pge1Base_pos_and_lt_one ha hδ hlam hq htrunc (hz i).1 (hz i).2).1.ne'

/-! ### Joint Likelihood, Log-Likelihood, First-Order Scores, and MLEs -/

/-- Joint likelihood `L(x, y)` of independent samples `x : Fin n₁ → ℝ` and `y : Fin n₂ → ℝ`. -/
noncomputable def pge1JointLikelihood (n₁ n₂ : ℕ) (x : Fin n₁ → ℝ) (y : Fin n₂ → ℝ)
    (a δ lam η₁ η₂ q : ℝ) : ℝ :=
  (∏ i : Fin n₁, pge1Pdf a δ lam η₁ q (x i)) * (∏ j : Fin n₂, pge1Pdf a δ lam η₂ q (y j))

/-- Evaluation formula for `pge1JointLikelihood`. -/
@[simp]
theorem pge1JointLikelihood_apply (n₁ n₂ : ℕ) (x : Fin n₁ → ℝ) (y : Fin n₂ → ℝ)
    (a δ lam η₁ η₂ q : ℝ) :
    pge1JointLikelihood n₁ n₂ x y a δ lam η₁ η₂ q =
      (∏ i : Fin n₁, pge1Pdf a δ lam η₁ q (x i)) *
        (∏ j : Fin n₂, pge1Pdf a δ lam η₂ q (y j)) := by rfl

/-- Joint log-likelihood `ℓ(a, δ, lam, η₁, η₂, q)` for samples `x`, `y`. -/
noncomputable def pge1LogLikelihood (n₁ n₂ : ℕ) (x : Fin n₁ → ℝ) (y : Fin n₂ → ℝ)
    (a δ lam η₁ η₂ q : ℝ) : ℝ :=
  (n₁ : ℝ) * Real.log (η₁ + 1 - q) + (n₂ : ℝ) * Real.log (η₂ + 1 - q) +
    ((n₁ + n₂ : ℕ) : ℝ) * Real.log (a * δ * lam) -
    lam * (∑ i : Fin n₁, x i + ∑ j : Fin n₂, y j) +
    (δ - 1) * (∑ i : Fin n₁, Real.log (1 - Real.exp (-lam * x i)) +
      ∑ j : Fin n₂, Real.log (1 - Real.exp (-lam * y j))) +
    (η₁ / (1 - q)) * ∑ i : Fin n₁,
      Real.log (1 - a * (1 - q) * (1 - Real.exp (-lam * x i)) ^ δ) +
    (η₂ / (1 - q)) * ∑ j : Fin n₂,
      Real.log (1 - a * (1 - q) * (1 - Real.exp (-lam * y j)) ^ δ)

/-- Evaluation formula for `pge1LogLikelihood`. -/
@[simp]
theorem pge1LogLikelihood_apply (n₁ n₂ : ℕ) (x : Fin n₁ → ℝ) (y : Fin n₂ → ℝ)
    (a δ lam η₁ η₂ q : ℝ) :
    pge1LogLikelihood n₁ n₂ x y a δ lam η₁ η₂ q =
      (n₁ : ℝ) * Real.log (η₁ + 1 - q) + (n₂ : ℝ) * Real.log (η₂ + 1 - q) +
        ((n₁ + n₂ : ℕ) : ℝ) * Real.log (a * δ * lam) -
        lam * (∑ i : Fin n₁, x i + ∑ j : Fin n₂, y j) +
        (δ - 1) * (∑ i : Fin n₁, Real.log (1 - Real.exp (-lam * x i)) +
          ∑ j : Fin n₂, Real.log (1 - Real.exp (-lam * y j))) +
        (η₁ / (1 - q)) * ∑ i : Fin n₁,
          Real.log (1 - a * (1 - q) * (1 - Real.exp (-lam * x i)) ^ δ) +
        (η₂ / (1 - q)) * ∑ j : Fin n₂,
          Real.log (1 - a * (1 - q) * (1 - Real.exp (-lam * y j)) ^ δ) := by rfl

private lemma pge1Pdf_eq_exp_log_terms {a δ lam η q z : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hlam : 0 < lam) (hη : 0 < η) (hq : q < 1) (htrunc : (a * (1 - q)) ^ (-(1 / δ)) < 1)
    (hz0 : 0 < z) (hzb : z < pge1UpperBound a δ lam q) :
    pge1Pdf a δ lam η q z =
      Real.exp (Real.log (η + 1 - q) + Real.log (a * δ * lam) + (-lam * z) +
        (δ - 1) * Real.log (1 - Real.exp (-lam * z)) +
        (η / (1 - q)) * Real.log (1 - a * (1 - q) * (1 - Real.exp (-lam * z)) ^ δ)) := by
  have hu := pge1_u_pos hlam hz0
  have hB := (pge1Base_pos_and_lt_one ha hδ hlam hq htrunc hz0 hzb).1
  rw [pge1Pdf_apply, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hz0, hzb⟩ h,
    Real.rpow_def_of_pos hu, Real.rpow_def_of_pos hB,
    Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add,
    Real.exp_log (by linarith), Real.exp_log (by positivity)]
  ring

/-- Exponential of `pge1LogLikelihood` equals `pge1JointLikelihood` on interior sample points. -/
theorem exp_pge1LogLikelihood_eq_jointLikelihood {n₁ n₂ : ℕ} {x : Fin n₁ → ℝ} {y : Fin n₂ → ℝ}
    {a δ lam η₁ η₂ q : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hlam : 0 < lam) (hη₁ : 0 < η₁)
    (hη₂ : 0 < η₂) (hq : q < 1) (htrunc : (a * (1 - q)) ^ (-(1 / δ)) < 1)
    (hx : ∀ i, 0 < x i ∧ x i < pge1UpperBound a δ lam q)
    (hy : ∀ j, 0 < y j ∧ y j < pge1UpperBound a δ lam q) :
    Real.exp (pge1LogLikelihood n₁ n₂ x y a δ lam η₁ η₂ q) =
      pge1JointLikelihood n₁ n₂ x y a δ lam η₁ η₂ q := by
  rw [pge1JointLikelihood_apply]
  have hx_prod : (∏ i : Fin n₁, pge1Pdf a δ lam η₁ q (x i)) =
      Real.exp (∑ i : Fin n₁,
        (Real.log (η₁ + 1 - q) + Real.log (a * δ * lam) + (-lam * x i) +
          (δ - 1) * Real.log (1 - Real.exp (-lam * x i)) +
          (η₁ / (1 - q)) * Real.log (1 - a * (1 - q) * (1 - Real.exp (-lam * x i)) ^ δ))) := by
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun i _ ↦
      pge1Pdf_eq_exp_log_terms ha hδ hlam hη₁ hq htrunc (hx i).1 (hx i).2
  have hy_prod : (∏ j : Fin n₂, pge1Pdf a δ lam η₂ q (y j)) =
      Real.exp (∑ j : Fin n₂,
        (Real.log (η₂ + 1 - q) + Real.log (a * δ * lam) + (-lam * y j) +
          (δ - 1) * Real.log (1 - Real.exp (-lam * y j)) +
          (η₂ / (1 - q)) * Real.log (1 - a * (1 - q) * (1 - Real.exp (-lam * y j)) ^ δ))) := by
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun j _ ↦
      pge1Pdf_eq_exp_log_terms ha hδ hlam hη₂ hq htrunc (hy j).1 (hy j).2
  rw [hx_prod, hy_prod, ← Real.exp_add, pge1LogLikelihood_apply]
  congr 1
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, Nat.cast_add]
  ring

/-- First-order partial derivative `∂ℓ / ∂a`. -/
noncomputable def pge1ScoreA (n₁ n₂ : ℕ) (x : Fin n₁ → ℝ) (y : Fin n₂ → ℝ)
    (a δ lam η₁ η₂ q : ℝ) : ℝ :=
  ((n₁ + n₂ : ℕ) : ℝ) / a -
    η₁ * ∑ i : Fin n₁, (1 - Real.exp (-lam * x i)) ^ δ /
      (1 - a * (1 - q) * (1 - Real.exp (-lam * x i)) ^ δ) -
    η₂ * ∑ j : Fin n₂, (1 - Real.exp (-lam * y j)) ^ δ /
      (1 - a * (1 - q) * (1 - Real.exp (-lam * y j)) ^ δ)

/-- Evaluation formula for `pge1ScoreA`. -/
@[simp]
theorem pge1ScoreA_apply (n₁ n₂ : ℕ) (x : Fin n₁ → ℝ) (y : Fin n₂ → ℝ) (a δ lam η₁ η₂ q : ℝ) :
    pge1ScoreA n₁ n₂ x y a δ lam η₁ η₂ q =
      ((n₁ + n₂ : ℕ) : ℝ) / a -
        η₁ * ∑ i : Fin n₁, (1 - Real.exp (-lam * x i)) ^ δ /
          (1 - a * (1 - q) * (1 - Real.exp (-lam * x i)) ^ δ) -
        η₂ * ∑ j : Fin n₂, (1 - Real.exp (-lam * y j)) ^ δ /
          (1 - a * (1 - q) * (1 - Real.exp (-lam * y j)) ^ δ) := by rfl

/-- First-order partial derivative `∂ℓ / ∂δ`. -/
noncomputable def pge1ScoreDelta (n₁ n₂ : ℕ) (x : Fin n₁ → ℝ) (y : Fin n₂ → ℝ)
    (a δ lam η₁ η₂ q : ℝ) : ℝ :=
  ((n₁ + n₂ : ℕ) : ℝ) / δ +
    (∑ i : Fin n₁, Real.log (1 - Real.exp (-lam * x i)) +
      ∑ j : Fin n₂, Real.log (1 - Real.exp (-lam * y j))) -
    η₁ * ∑ i : Fin n₁, a * (1 - Real.exp (-lam * x i)) ^ δ *
      Real.log (1 - Real.exp (-lam * x i)) /
      (1 - a * (1 - q) * (1 - Real.exp (-lam * x i)) ^ δ) -
    η₂ * ∑ j : Fin n₂, a * (1 - Real.exp (-lam * y j)) ^ δ *
      Real.log (1 - Real.exp (-lam * y j)) /
      (1 - a * (1 - q) * (1 - Real.exp (-lam * y j)) ^ δ)

/-- Evaluation formula for `pge1ScoreDelta`. -/
@[simp]
theorem pge1ScoreDelta_apply (n₁ n₂ : ℕ) (x : Fin n₁ → ℝ) (y : Fin n₂ → ℝ) (a δ lam η₁ η₂ q : ℝ) :
    pge1ScoreDelta n₁ n₂ x y a δ lam η₁ η₂ q =
      ((n₁ + n₂ : ℕ) : ℝ) / δ +
        (∑ i : Fin n₁, Real.log (1 - Real.exp (-lam * x i)) +
          ∑ j : Fin n₂, Real.log (1 - Real.exp (-lam * y j))) -
        η₁ * ∑ i : Fin n₁, a * (1 - Real.exp (-lam * x i)) ^ δ *
          Real.log (1 - Real.exp (-lam * x i)) /
          (1 - a * (1 - q) * (1 - Real.exp (-lam * x i)) ^ δ) -
        η₂ * ∑ j : Fin n₂, a * (1 - Real.exp (-lam * y j)) ^ δ *
          Real.log (1 - Real.exp (-lam * y j)) /
          (1 - a * (1 - q) * (1 - Real.exp (-lam * y j)) ^ δ) := by rfl

/-- First-order partial derivative `∂ℓ / ∂η₁`. -/
noncomputable def pge1ScoreEta1 (n₁ : ℕ) (x : Fin n₁ → ℝ) (a δ lam η₁ q : ℝ) : ℝ :=
  (n₁ : ℝ) / (η₁ + 1 - q) +
    (1 / (1 - q)) * ∑ i : Fin n₁, Real.log (1 - a * (1 - q) * (1 - Real.exp (-lam * x i)) ^ δ)

/-- Evaluation formula for `pge1ScoreEta1`. -/
@[simp]
theorem pge1ScoreEta1_apply (n₁ : ℕ) (x : Fin n₁ → ℝ) (a δ lam η₁ q : ℝ) :
    pge1ScoreEta1 n₁ x a δ lam η₁ q =
      (n₁ : ℝ) / (η₁ + 1 - q) +
        (1 / (1 - q)) *
          ∑ i : Fin n₁, Real.log (1 - a * (1 - q) * (1 - Real.exp (-lam * x i)) ^ δ) := by rfl

/-- First-order partial derivative `∂ℓ / ∂η₂`. -/
noncomputable def pge1ScoreEta2 (n₂ : ℕ) (y : Fin n₂ → ℝ) (a δ lam η₂ q : ℝ) : ℝ :=
  (n₂ : ℝ) / (η₂ + 1 - q) +
    (1 / (1 - q)) * ∑ j : Fin n₂, Real.log (1 - a * (1 - q) * (1 - Real.exp (-lam * y j)) ^ δ)

/-- Evaluation formula for `pge1ScoreEta2`. -/
@[simp]
theorem pge1ScoreEta2_apply (n₂ : ℕ) (y : Fin n₂ → ℝ) (a δ lam η₂ q : ℝ) :
    pge1ScoreEta2 n₂ y a δ lam η₂ q =
      (n₂ : ℝ) / (η₂ + 1 - q) +
        (1 / (1 - q)) *
          ∑ j : Fin n₂, Real.log (1 - a * (1 - q) * (1 - Real.exp (-lam * y j)) ^ δ) := by rfl

/-- First-order partial derivative `∂ℓ / ∂lam`. -/
noncomputable def pge1ScoreLam (n₁ n₂ : ℕ) (x : Fin n₁ → ℝ) (y : Fin n₂ → ℝ)
    (a δ lam η₁ η₂ q : ℝ) : ℝ :=
  ((n₁ + n₂ : ℕ) : ℝ) / lam - (∑ i : Fin n₁, x i + ∑ j : Fin n₂, y j) +
    (δ - 1) * (∑ i : Fin n₁, x i * Real.exp (-lam * x i) / (1 - Real.exp (-lam * x i)) +
      ∑ j : Fin n₂, y j * Real.exp (-lam * y j) / (1 - Real.exp (-lam * y j))) -
    ∑ i : Fin n₁, η₁ * δ * a * x i * Real.exp (-lam * x i) *
      (1 - Real.exp (-lam * x i)) ^ (δ - 1) /
      (1 - a * (1 - q) * (1 - Real.exp (-lam * x i)) ^ δ) -
    ∑ j : Fin n₂, η₂ * δ * a * y j * Real.exp (-lam * y j) *
      (1 - Real.exp (-lam * y j)) ^ (δ - 1) /
      (1 - a * (1 - q) * (1 - Real.exp (-lam * y j)) ^ δ)

/-- Evaluation formula for `pge1ScoreLam`. -/
@[simp]
theorem pge1ScoreLam_apply (n₁ n₂ : ℕ) (x : Fin n₁ → ℝ) (y : Fin n₂ → ℝ) (a δ lam η₁ η₂ q : ℝ) :
    pge1ScoreLam n₁ n₂ x y a δ lam η₁ η₂ q =
      ((n₁ + n₂ : ℕ) : ℝ) / lam - (∑ i : Fin n₁, x i + ∑ j : Fin n₂, y j) +
        (δ - 1) * (∑ i : Fin n₁, x i * Real.exp (-lam * x i) / (1 - Real.exp (-lam * x i)) +
          ∑ j : Fin n₂, y j * Real.exp (-lam * y j) / (1 - Real.exp (-lam * y j))) -
        ∑ i : Fin n₁, η₁ * δ * a * x i * Real.exp (-lam * x i) *
          (1 - Real.exp (-lam * x i)) ^ (δ - 1) /
          (1 - a * (1 - q) * (1 - Real.exp (-lam * x i)) ^ δ) -
        ∑ j : Fin n₂, η₂ * δ * a * y j * Real.exp (-lam * y j) *
          (1 - Real.exp (-lam * y j)) ^ (δ - 1) /
          (1 - a * (1 - q) * (1 - Real.exp (-lam * y j)) ^ δ) := by rfl

/-- First-order partial derivative `∂ℓ / ∂q`. -/
noncomputable def pge1ScoreQ (n₁ n₂ : ℕ) (x : Fin n₁ → ℝ) (y : Fin n₂ → ℝ)
    (a δ lam η₁ η₂ q : ℝ) : ℝ :=
  -(n₁ : ℝ) / (η₁ + 1 - q) - (n₂ : ℝ) / (η₂ + 1 - q) +
    (η₁ / (1 - q) ^ 2) *
      ∑ i : Fin n₁, Real.log (1 - a * (1 - q) * (1 - Real.exp (-lam * x i)) ^ δ) +
    (η₂ / (1 - q) ^ 2) *
      ∑ j : Fin n₂, Real.log (1 - a * (1 - q) * (1 - Real.exp (-lam * y j)) ^ δ) +
    (η₁ / (1 - q)) * ∑ i : Fin n₁, a * (1 - Real.exp (-lam * x i)) ^ δ /
      (1 - a * (1 - q) * (1 - Real.exp (-lam * x i)) ^ δ) +
    (η₂ / (1 - q)) * ∑ j : Fin n₂, a * (1 - Real.exp (-lam * y j)) ^ δ /
      (1 - a * (1 - q) * (1 - Real.exp (-lam * y j)) ^ δ)

/-- Evaluation formula for `pge1ScoreQ`. -/
@[simp]
theorem pge1ScoreQ_apply (n₁ n₂ : ℕ) (x : Fin n₁ → ℝ) (y : Fin n₂ → ℝ) (a δ lam η₁ η₂ q : ℝ) :
    pge1ScoreQ n₁ n₂ x y a δ lam η₁ η₂ q =
      -(n₁ : ℝ) / (η₁ + 1 - q) - (n₂ : ℝ) / (η₂ + 1 - q) +
        (η₁ / (1 - q) ^ 2) *
          ∑ i : Fin n₁, Real.log (1 - a * (1 - q) * (1 - Real.exp (-lam * x i)) ^ δ) +
        (η₂ / (1 - q) ^ 2) *
          ∑ j : Fin n₂, Real.log (1 - a * (1 - q) * (1 - Real.exp (-lam * y j)) ^ δ) +
        (η₁ / (1 - q)) * ∑ i : Fin n₁, a * (1 - Real.exp (-lam * x i)) ^ δ /
          (1 - a * (1 - q) * (1 - Real.exp (-lam * x i)) ^ δ) +
        (η₂ / (1 - q)) * ∑ j : Fin n₂, a * (1 - Real.exp (-lam * y j)) ^ δ /
          (1 - a * (1 - q) * (1 - Real.exp (-lam * y j)) ^ δ) := by rfl

/-- Derivative of `pge1LogLikelihood` with respect to `a`. -/
theorem hasDerivAt_pge1LogLikelihood_a {n₁ n₂ : ℕ} {x : Fin n₁ → ℝ} {y : Fin n₂ → ℝ}
    {a δ lam η₁ η₂ q : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hlam : 0 < lam) (hq : q < 1)
    (htrunc : (a * (1 - q)) ^ (-(1 / δ)) < 1)
    (hx : ∀ i, 0 < x i ∧ x i < pge1UpperBound a δ lam q)
    (hy : ∀ j, 0 < y j ∧ y j < pge1UpperBound a δ lam q) :
    HasDerivAt (fun t : ℝ ↦ pge1LogLikelihood n₁ n₂ x y t δ lam η₁ η₂ q)
      (pge1ScoreA n₁ n₂ x y a δ lam η₁ η₂ q) a := by
  simp only [pge1LogLikelihood_apply, pge1ScoreA_apply]
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq.ne'
  have hadl : a * δ * lam ≠ 0 := by positivity
  have hd_log := ((((hasDerivAt_var a).mul_const δ).mul_const lam).log hadl).const_mul
    (((n₁ + n₂ : ℕ) : ℝ))
  refine (((((hasDerivAt_const a _).fun_add hd_log).sub_const _).add_const _).fun_add
    (hasDerivAt_sum_log_base_a (η₁ / (1 - q)) ha hδ hlam hq htrunc hx)).fun_add
    (hasDerivAt_sum_log_base_a (η₂ / (1 - q)) ha hδ hlam hq htrunc hy) |>.congr_deriv ?_
  rw [div_mul_cancel₀ _ h1q, div_mul_cancel₀ _ h1q]
  simp only [zero_add, sub_eq_add_neg, neg_mul]; congr 2
  field_simp [ha.ne', hδ.ne', hlam.ne']

/-- Derivative of `pge1LogLikelihood` with respect to `δ`. -/
theorem hasDerivAt_pge1LogLikelihood_delta {n₁ n₂ : ℕ} {x : Fin n₁ → ℝ} {y : Fin n₂ → ℝ}
    {a δ lam η₁ η₂ q : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hlam : 0 < lam) (hq : q < 1)
    (htrunc : (a * (1 - q)) ^ (-(1 / δ)) < 1)
    (hx : ∀ i, 0 < x i ∧ x i < pge1UpperBound a δ lam q)
    (hy : ∀ j, 0 < y j ∧ y j < pge1UpperBound a δ lam q) :
    HasDerivAt (fun t : ℝ ↦ pge1LogLikelihood n₁ n₂ x y a t lam η₁ η₂ q)
      (pge1ScoreDelta n₁ n₂ x y a δ lam η₁ η₂ q) δ := by
  simp only [pge1LogLikelihood_apply, pge1ScoreDelta_apply]
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq.ne'
  have hadl : a * δ * lam ≠ 0 := by positivity
  have hd_log := ((((hasDerivAt_var δ).const_mul a).mul_const lam).log hadl).const_mul
    (((n₁ + n₂ : ℕ) : ℝ))
  have hd_lin := ((hasDerivAt_var δ).sub_const 1).mul_const
    (∑ i : Fin n₁, Real.log (1 - Real.exp (-lam * x i)) +
      ∑ j : Fin n₂, Real.log (1 - Real.exp (-lam * y j)))
  refine (((((hasDerivAt_const δ _).fun_add hd_log).sub_const _).fun_add hd_lin).fun_add
    (hasDerivAt_sum_log_base_delta (η₁ / (1 - q)) ha hδ hlam hq htrunc hx)).fun_add
    (hasDerivAt_sum_log_base_delta (η₂ / (1 - q)) ha hδ hlam hq htrunc hy) |>.congr_deriv ?_
  rw [div_mul_cancel₀ _ h1q, div_mul_cancel₀ _ h1q]
  simp only [zero_add, one_mul, sub_eq_add_neg, neg_mul]; congr 3
  field_simp [ha.ne', hδ.ne', hlam.ne']

/-- Derivative of `pge1LogLikelihood` with respect to `η₁`. -/
theorem hasDerivAt_pge1LogLikelihood_eta1 {n₁ n₂ : ℕ} {x : Fin n₁ → ℝ} {y : Fin n₂ → ℝ}
    {a δ lam η₁ η₂ q : ℝ} (hη₁ : 0 < η₁) (hq : q < 1) :
    HasDerivAt (fun t : ℝ ↦ pge1LogLikelihood n₁ n₂ x y a δ lam t η₂ q)
      (pge1ScoreEta1 n₁ x a δ lam η₁ q) η₁ := by
  simp only [pge1LogLikelihood_apply, pge1ScoreEta1_apply]
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq.ne'
  have hden : η₁ + 1 - q ≠ 0 := by linarith
  have hd1 := ((((hasDerivAt_var η₁).add_const 1).sub_const q).log hden).const_mul (n₁ : ℝ)
  have hd2 := ((hasDerivAt_var η₁).div_const (1 - q)).mul_const
    (∑ i : Fin n₁, Real.log (1 - a * (1 - q) * (1 - Real.exp (-lam * x i)) ^ δ))
  refine ((((((hd1.add_const _).add_const _).sub_const _).add_const _).fun_add hd2).add_const
    _).congr_deriv ?_
  field_simp [hden, h1q]

/-- Derivative of `pge1LogLikelihood` with respect to `η₂`. -/
theorem hasDerivAt_pge1LogLikelihood_eta2 {n₁ n₂ : ℕ} {x : Fin n₁ → ℝ} {y : Fin n₂ → ℝ}
    {a δ lam η₁ η₂ q : ℝ} (hη₂ : 0 < η₂) (hq : q < 1) :
    HasDerivAt (fun t : ℝ ↦ pge1LogLikelihood n₁ n₂ x y a δ lam η₁ t q)
      (pge1ScoreEta2 n₂ y a δ lam η₂ q) η₂ := by
  simp only [pge1LogLikelihood_apply, pge1ScoreEta2_apply]
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq.ne'
  have hden : η₂ + 1 - q ≠ 0 := by linarith
  have hd1 := ((((hasDerivAt_var η₂).add_const 1).sub_const q).log hden).const_mul (n₂ : ℝ)
  have hd2 := ((hasDerivAt_var η₂).div_const (1 - q)).mul_const
    (∑ j : Fin n₂, Real.log (1 - a * (1 - q) * (1 - Real.exp (-lam * y j)) ^ δ))
  refine ((((((hasDerivAt_const η₂ _).fun_add hd1).add_const _).sub_const _).add_const _).add_const
    _ |>.fun_add hd2).congr_deriv ?_
  field_simp [hden, h1q]; ring

/-- Derivative of `pge1LogLikelihood` with respect to `lam`. -/
theorem hasDerivAt_pge1LogLikelihood_lam {n₁ n₂ : ℕ} {x : Fin n₁ → ℝ} {y : Fin n₂ → ℝ}
    {a δ lam η₁ η₂ q : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hlam : 0 < lam) (hq : q < 1)
    (htrunc : (a * (1 - q)) ^ (-(1 / δ)) < 1)
    (hx : ∀ i, 0 < x i ∧ x i < pge1UpperBound a δ lam q)
    (hy : ∀ j, 0 < y j ∧ y j < pge1UpperBound a δ lam q) :
    HasDerivAt (fun t : ℝ ↦ pge1LogLikelihood n₁ n₂ x y a δ t η₁ η₂ q)
      (pge1ScoreLam n₁ n₂ x y a δ lam η₁ η₂ q) lam := by
  simp only [pge1LogLikelihood_apply, pge1ScoreLam_apply]
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq.ne'
  have hadl : a * δ * lam ≠ 0 := by positivity
  have hd_log := (((hasDerivAt_var lam).const_mul (a * δ)).log hadl).const_mul
    (((n₁ + n₂ : ℕ) : ℝ))
  have hd_lin := (hasDerivAt_var lam).mul_const (∑ i : Fin n₁, x i + ∑ j : Fin n₂, y j)
  have hux := hasDerivAt_sum_log_u_lam hlam fun i ↦ (hx i).1
  have huy := hasDerivAt_sum_log_u_lam hlam fun j ↦ (hy j).1
  refine (((((hasDerivAt_const lam _).fun_add hd_log).fun_sub hd_lin).fun_add
    ((hux.fun_add huy).const_mul (δ - 1))).fun_add
    (hasDerivAt_sum_log_base_lam (η₁ / (1 - q)) ha hδ hlam hq htrunc hx)).fun_add
    (hasDerivAt_sum_log_base_lam (η₂ / (1 - q)) ha hδ hlam hq htrunc hy) |>.congr_deriv ?_
  have hd0 : ((n₁ + n₂ : ℕ) : ℝ) * (a * δ * 1 / (a * δ * lam)) = ((n₁ + n₂ : ℕ) : ℝ) / lam := by
    field_simp [ha.ne', hδ.ne', hlam.ne']
  rw [div_mul_cancel₀ _ h1q, div_mul_cancel₀ _ h1q, hd0]
  simp only [zero_add, one_mul, sub_eq_add_neg]; ring

/-- Derivative of `pge1LogLikelihood` with respect to `q`. -/
theorem hasDerivAt_pge1LogLikelihood_q {n₁ n₂ : ℕ} {x : Fin n₁ → ℝ} {y : Fin n₂ → ℝ}
    {a δ lam η₁ η₂ q : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hlam : 0 < lam) (hη₁ : 0 < η₁)
    (hη₂ : 0 < η₂) (hq : q < 1) (htrunc : (a * (1 - q)) ^ (-(1 / δ)) < 1)
    (hx : ∀ i, 0 < x i ∧ x i < pge1UpperBound a δ lam q)
    (hy : ∀ j, 0 < y j ∧ y j < pge1UpperBound a δ lam q) :
    HasDerivAt (fun t : ℝ ↦ pge1LogLikelihood n₁ n₂ x y a δ lam η₁ η₂ t)
      (pge1ScoreQ n₁ n₂ x y a δ lam η₁ η₂ q) q := by
  simp only [pge1LogLikelihood_apply, pge1ScoreQ_apply]
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq.ne'
  have hden1 : η₁ + 1 - q ≠ 0 := by linarith
  have hden2 : η₂ + 1 - q ≠ 0 := by linarith
  have hd1q := (hasDerivAt_var q).const_sub 1
  have hd_n1 := (((hasDerivAt_var q).const_sub (η₁ + 1)).log hden1).const_mul (n₁ : ℝ)
  have hd_n2 := (((hasDerivAt_var q).const_sub (η₂ + 1)).log hden2).const_mul (n₂ : ℝ)
  have hd_sx := ((hasDerivAt_const q η₁).fun_div hd1q h1q).fun_mul
    (hasDerivAt_sum_log_base_q ha hδ hlam hq htrunc hx)
  have hd_sy := ((hasDerivAt_const q η₂).fun_div hd1q h1q).fun_mul
    (hasDerivAt_sum_log_base_q ha hδ hlam hq htrunc hy)
  refine (((((hd_n1.fun_add hd_n2).add_const _).sub_const _).add_const _).fun_add
    hd_sx).fun_add hd_sy |>.congr_deriv ?_
  ring

/-- Closed-form conditional MLE of `η₁` given `(a, δ, lam, q)` from sample `x : Fin n₁ → ℝ`. -/
noncomputable def pge1MleEta1 (n₁ : ℕ) (x : Fin n₁ → ℝ) (a δ lam q : ℝ) : ℝ :=
  -((n₁ : ℝ) * (1 - q)) /
      (∑ i : Fin n₁, Real.log (1 - a * (1 - q) * (1 - Real.exp (-lam * x i)) ^ δ)) -
    (1 - q)

/-- Evaluation formula for `pge1MleEta1`. -/
@[simp]
theorem pge1MleEta1_apply (n₁ : ℕ) (x : Fin n₁ → ℝ) (a δ lam q : ℝ) :
    pge1MleEta1 n₁ x a δ lam q =
      -((n₁ : ℝ) * (1 - q)) /
          (∑ i : Fin n₁, Real.log (1 - a * (1 - q) * (1 - Real.exp (-lam * x i)) ^ δ)) -
        (1 - q) := by rfl

/-- Closed-form conditional MLE of `η₂` given `(a, δ, lam, q)` from sample `y : Fin n₂ → ℝ`. -/
noncomputable def pge1MleEta2 (n₂ : ℕ) (y : Fin n₂ → ℝ) (a δ lam q : ℝ) : ℝ :=
  -((n₂ : ℝ) * (1 - q)) /
      (∑ j : Fin n₂, Real.log (1 - a * (1 - q) * (1 - Real.exp (-lam * y j)) ^ δ)) -
    (1 - q)

/-- Evaluation formula for `pge1MleEta2`. -/
@[simp]
theorem pge1MleEta2_apply (n₂ : ℕ) (y : Fin n₂ → ℝ) (a δ lam q : ℝ) :
    pge1MleEta2 n₂ y a δ lam q =
      -((n₂ : ℝ) * (1 - q)) /
          (∑ j : Fin n₂, Real.log (1 - a * (1 - q) * (1 - Real.exp (-lam * y j)) ^ δ)) -
        (1 - q) := by rfl

private lemma sum_log_pge1Base_neg {n : ℕ} {z : Fin n → ℝ} {a δ lam q : ℝ} (hn : 1 ≤ n)
    (ha : 0 < a) (hδ : 0 < δ) (hlam : 0 < lam) (hq : q < 1)
    (htrunc : (a * (1 - q)) ^ (-(1 / δ)) < 1)
    (hz : ∀ i, 0 < z i ∧ z i < pge1UpperBound a δ lam q) :
    ∑ i : Fin n, Real.log (1 - a * (1 - q) * (1 - Real.exp (-lam * z i)) ^ δ) < 0 := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  refine Finset.sum_neg (fun i _ ↦ ?_) Finset.univ_nonempty
  have hB := pge1Base_pos_and_lt_one ha hδ hlam hq htrunc (hz i).1 (hz i).2
  exact Real.log_neg hB.1 hB.2

private lemma pge1ScoreEta_eq_zero_iff {n : ℕ} {z : Fin n → ℝ} {a δ lam η q : ℝ} (hn : 1 ≤ n)
    (ha : 0 < a) (hδ : 0 < δ) (hlam : 0 < lam) (hη : 0 < η) (hq : q < 1)
    (htrunc : (a * (1 - q)) ^ (-(1 / δ)) < 1)
    (hz : ∀ i, 0 < z i ∧ z i < pge1UpperBound a δ lam q) :
    (n : ℝ) / (η + 1 - q) +
        (1 / (1 - q)) * ∑ i : Fin n, Real.log (1 - a * (1 - q) * (1 - Real.exp (-lam * z i)) ^ δ) =
      0 ↔
      η = -((n : ℝ) * (1 - q)) /
          (∑ i : Fin n, Real.log (1 - a * (1 - q) * (1 - Real.exp (-lam * z i)) ^ δ)) -
        (1 - q) := by
  have hS := sum_log_pge1Base_neg hn ha hδ hlam hq htrunc hz
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq.ne'
  have hden : η + 1 - q ≠ 0 := by linarith
  set S := ∑ i : Fin n, Real.log (1 - a * (1 - q) * (1 - Real.exp (-lam * z i)) ^ δ)
  constructor
  · intro h
    have hmul : (η + 1 - q) * S + (n : ℝ) * (1 - q) = 0 := by
      have := congrArg (fun t ↦ t * ((η + 1 - q) * (1 - q))) h
      field_simp [hden, h1q] at this; linarith
    have hdiv : η + 1 - q = -((n : ℝ) * (1 - q)) / S := by rw [eq_div_iff hS.ne]; linarith
    linarith
  · intro h
    have hdiv : η + 1 - q = -((n : ℝ) * (1 - q)) / S := by linarith
    rw [hdiv]; field_simp [hS.ne, h1q]; ring

/-- Positivity of `pge1MleEta1` when `(n₁ : ℝ) + ∑ i, Real.log B_i > 0`. -/
theorem pge1MleEta1_pos {n₁ : ℕ} {x : Fin n₁ → ℝ} {a δ lam q : ℝ} (hn₁ : 1 ≤ n₁)
    (ha : 0 < a) (hδ : 0 < δ) (hlam : 0 < lam) (hq : q < 1)
    (htrunc : (a * (1 - q)) ^ (-(1 / δ)) < 1)
    (hx : ∀ i, 0 < x i ∧ x i < pge1UpperBound a δ lam q)
    (hsum : 0 < (n₁ : ℝ) +
      ∑ i : Fin n₁, Real.log (1 - a * (1 - q) * (1 - Real.exp (-lam * x i)) ^ δ)) :
    0 < pge1MleEta1 n₁ x a δ lam q := by
  have hS := sum_log_pge1Base_neg hn₁ ha hδ hlam hq htrunc hx
  have h1q : 0 < 1 - q := sub_pos.mpr hq
  rw [pge1MleEta1_apply, sub_pos, lt_div_iff_of_neg hS]; nlinarith

/-- Positivity of `pge1MleEta2` when `(n₂ : ℝ) + ∑ j, Real.log C_j > 0`. -/
theorem pge1MleEta2_pos {n₂ : ℕ} {y : Fin n₂ → ℝ} {a δ lam q : ℝ} (hn₂ : 1 ≤ n₂)
    (ha : 0 < a) (hδ : 0 < δ) (hlam : 0 < lam) (hq : q < 1)
    (htrunc : (a * (1 - q)) ^ (-(1 / δ)) < 1)
    (hy : ∀ j, 0 < y j ∧ y j < pge1UpperBound a δ lam q)
    (hsum : 0 < (n₂ : ℝ) +
      ∑ j : Fin n₂, Real.log (1 - a * (1 - q) * (1 - Real.exp (-lam * y j)) ^ δ)) :
    0 < pge1MleEta2 n₂ y a δ lam q := by
  have hS := sum_log_pge1Base_neg hn₂ ha hδ hlam hq htrunc hy
  have h1q : 0 < 1 - q := sub_pos.mpr hq
  rw [pge1MleEta2_apply, sub_pos, lt_div_iff_of_neg hS]; nlinarith

/-- Characterization of the stationary equation `∂ℓ / ∂η₁ = 0` by `η₁ = pge1MleEta1`. -/
theorem pge1ScoreEta1_eq_zero_iff {n₁ : ℕ} {x : Fin n₁ → ℝ} {a δ lam η₁ q : ℝ} (hn₁ : 1 ≤ n₁)
    (ha : 0 < a) (hδ : 0 < δ) (hlam : 0 < lam) (hη₁ : 0 < η₁) (hq : q < 1)
    (htrunc : (a * (1 - q)) ^ (-(1 / δ)) < 1)
    (hx : ∀ i, 0 < x i ∧ x i < pge1UpperBound a δ lam q) :
    pge1ScoreEta1 n₁ x a δ lam η₁ q = 0 ↔ η₁ = pge1MleEta1 n₁ x a δ lam q := by
  rw [pge1ScoreEta1_apply, pge1MleEta1_apply]
  exact pge1ScoreEta_eq_zero_iff hn₁ ha hδ hlam hη₁ hq htrunc hx

/-- Characterization of the stationary equation `∂ℓ / ∂η₂ = 0` by `η₂ = pge1MleEta2`. -/
theorem pge1ScoreEta2_eq_zero_iff {n₂ : ℕ} {y : Fin n₂ → ℝ} {a δ lam η₂ q : ℝ} (hn₂ : 1 ≤ n₂)
    (ha : 0 < a) (hδ : 0 < δ) (hlam : 0 < lam) (hη₂ : 0 < η₂) (hq : q < 1)
    (htrunc : (a * (1 - q)) ^ (-(1 / δ)) < 1)
    (hy : ∀ j, 0 < y j ∧ y j < pge1UpperBound a δ lam q) :
    pge1ScoreEta2 n₂ y a δ lam η₂ q = 0 ↔ η₂ = pge1MleEta2 n₂ y a δ lam q := by
  rw [pge1ScoreEta2_apply, pge1MleEta2_apply]
  exact pge1ScoreEta_eq_zero_iff hn₂ ha hδ hlam hη₂ hq htrunc hy

end Papers.arxiv_2303_05060
