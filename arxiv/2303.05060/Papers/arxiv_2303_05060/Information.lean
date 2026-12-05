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

public import Papers.arxiv_2303_05060.Estimation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Hessian and Observed Fisher Information Matrix for PGE-1

Formalizes Section 3.2 (information matrix setup) and the Appendix of James, Xavier, and
Sebastian: all 21 second-order partial derivatives of the two-sample $\mathrm{PGE\text{-}1}$
log-likelihood, coordinate-wise `HasDerivAt` proofs verifying that every entry equals the exact
derivative of the corresponding first-order score function, and the symmetric $6 \times 6$
observed information matrix $I = -H$.

## Main declarations

- `Papers.arxiv_2303_05060.pge1HessAA` through `pge1HessLamQ`: all 21 distinct second-order
  partial derivatives of `pge1LogLikelihood`.
- `Papers.arxiv_2303_05060.hasDerivAt_pge1ScoreA_a` through `hasDerivAt_pge1ScoreLam_q`: exact
  coordinate-wise derivative proofs for every Hessian entry.
- `Papers.arxiv_2303_05060.pge1ObservedInfo` and `pge1ObservedInfo_isSymm`: the symmetric
  $6 \times 6$ observed information matrix $I = -H$ indexed by `(a, δ, η₁, η₂, lam, q)`.

## Source correspondence

Compiled from `TPE.tex` (`arXiv:2303.05060v1`), Section 3.2
(lines 253–267) and Appendix (lines 454–488).

## Formalization Notes

In `TPE.tex` (`arXiv:2303.05060v1`), lines 458–486 contain sign, exponent, or missing-factor
slips in nine Appendix second-order partial derivatives (`∂²ℓ/∂a²`, `∂²ℓ/∂δ²`, `∂²ℓ/∂λ²`,
`∂²ℓ/∂q²`, `∂²ℓ/∂a∂δ`, `∂²ℓ/∂a∂λ`, `∂²ℓ/∂δ∂λ`, `∂²ℓ/∂δ∂q`, and `∂²ℓ/∂η₁∂q`); all are repaired
here and witnessed by counterexamples in `Papers/arxiv_2303_05060/Counterexamples.lean`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Matrix Topology

namespace Papers.arxiv_2303_05060

/-! ### Private calculus helpers for second-order log-likelihood derivatives -/

private lemma hasDerivAt_var (x : ℝ) : HasDerivAt (fun t : ℝ ↦ t) 1 x := hasDerivAt_id x

private lemma pge1_u_pos {lam z : ℝ} (hlam : 0 < lam) (hz : 0 < z) :
    0 < 1 - Real.exp (-lam * z) :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))

private lemma pge1_u_rpow_two_mul {lam z : ℝ} (δ : ℝ) (hlam : 0 < lam) (hz : 0 < z) :
    (1 - Real.exp (-lam * z)) ^ (2 * δ) =
      (1 - Real.exp (-lam * z)) ^ δ * (1 - Real.exp (-lam * z)) ^ δ := by
  rw [← Real.rpow_add (pge1_u_pos hlam hz)]; congr 1; ring

private lemma pge1_u_rpow_two_mul_sub_one {lam z : ℝ} (δ : ℝ) (hlam : 0 < lam) (hz : 0 < z) :
    (1 - Real.exp (-lam * z)) ^ (2 * δ - 1) =
      (1 - Real.exp (-lam * z)) ^ (δ - 1) * (1 - Real.exp (-lam * z)) ^ δ := by
  rw [← Real.rpow_add (pge1_u_pos hlam hz)]; congr 1; ring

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

private lemma hasDerivAt_sum_uPow_div_base_a {n : ℕ} {z : Fin n → ℝ} {a δ lam q : ℝ} (η : ℝ)
    (ha : 0 < a) (hδ : 0 < δ) (hlam : 0 < lam) (hq : q < 1)
    (htrunc : (a * (1 - q)) ^ (-(1 / δ)) < 1)
    (hz : ∀ i, 0 < z i ∧ z i < pge1UpperBound a δ lam q) :
    HasDerivAt
      (fun t : ℝ ↦
        η * ∑ i : Fin n, (1 - Real.exp (-lam * z i)) ^ δ /
          (1 - t * (1 - q) * (1 - Real.exp (-lam * z i)) ^ δ))
      (η * (1 - q) * ∑ i : Fin n, (1 - Real.exp (-lam * z i)) ^ (2 * δ) /
        (1 - a * (1 - q) * (1 - Real.exp (-lam * z i)) ^ δ) ^ 2) a := by
  refine ((HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    (hasDerivAt_const a ((1 - Real.exp (-lam * z i)) ^ δ)).fun_div
      (hasDerivAt_pge1_base_a a δ lam q (z i))
      (pge1Base_pos_and_lt_one ha hδ hlam hq htrunc (hz i).1 (hz i).2).1.ne').const_mul
    η).congr_deriv ?_
  rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pge1_u_rpow_two_mul δ hlam (hz i).1]; ring

private lemma hasDerivAt_sum_uPow_div_base_delta {n : ℕ} {z : Fin n → ℝ} {a δ lam q : ℝ} (η : ℝ)
    (ha : 0 < a) (hδ : 0 < δ) (hlam : 0 < lam) (hq : q < 1)
    (htrunc : (a * (1 - q)) ^ (-(1 / δ)) < 1)
    (hz : ∀ i, 0 < z i ∧ z i < pge1UpperBound a δ lam q) :
    HasDerivAt
      (fun t : ℝ ↦
        η * ∑ i : Fin n, (1 - Real.exp (-lam * z i)) ^ t /
          (1 - a * (1 - q) * (1 - Real.exp (-lam * z i)) ^ t))
      (η * ∑ i : Fin n, (1 - Real.exp (-lam * z i)) ^ δ * Real.log (1 - Real.exp (-lam * z i)) /
        (1 - a * (1 - q) * (1 - Real.exp (-lam * z i)) ^ δ) ^ 2) δ := by
  refine ((HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    (hasDerivAt_pge1_uPow_delta δ hlam (hz i).1).fun_div
      (hasDerivAt_pge1_base_delta a δ q hlam (hz i).1)
      (pge1Base_pos_and_lt_one ha hδ hlam hq htrunc (hz i).1 (hz i).2).1.ne').const_mul
    η).congr_deriv ?_
  rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring

private lemma hasDerivAt_sum_uPow_log_div_base_delta {n : ℕ} {z : Fin n → ℝ} {a δ lam q : ℝ}
    (η : ℝ) (ha : 0 < a) (hδ : 0 < δ) (hlam : 0 < lam) (hq : q < 1)
    (htrunc : (a * (1 - q)) ^ (-(1 / δ)) < 1)
    (hz : ∀ i, 0 < z i ∧ z i < pge1UpperBound a δ lam q) :
    HasDerivAt
      (fun t : ℝ ↦
        η * ∑ i : Fin n, a * (1 - Real.exp (-lam * z i)) ^ t *
          Real.log (1 - Real.exp (-lam * z i)) /
          (1 - a * (1 - q) * (1 - Real.exp (-lam * z i)) ^ t))
      (η * ∑ i : Fin n, a * (1 - Real.exp (-lam * z i)) ^ δ *
        (Real.log (1 - Real.exp (-lam * z i))) ^ 2 /
        (1 - a * (1 - q) * (1 - Real.exp (-lam * z i)) ^ δ) ^ 2) δ := by
  refine ((HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    (((hasDerivAt_pge1_uPow_delta δ hlam (hz i).1).const_mul a).mul_const
      (Real.log (1 - Real.exp (-lam * z i)))).fun_div
      (hasDerivAt_pge1_base_delta a δ q hlam (hz i).1)
      (pge1Base_pos_and_lt_one ha hδ hlam hq htrunc (hz i).1 (hz i).2).1.ne').const_mul
    η).congr_deriv ?_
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

private lemma hasDerivAt_sum_uPow_div_base_lam {n : ℕ} {z : Fin n → ℝ} {a δ lam q : ℝ} (η : ℝ)
    (ha : 0 < a) (hδ : 0 < δ) (hlam : 0 < lam) (hq : q < 1)
    (htrunc : (a * (1 - q)) ^ (-(1 / δ)) < 1)
    (hz : ∀ i, 0 < z i ∧ z i < pge1UpperBound a δ lam q) :
    HasDerivAt
      (fun t : ℝ ↦
        η * ∑ i : Fin n, (1 - Real.exp (-t * z i)) ^ δ /
          (1 - a * (1 - q) * (1 - Real.exp (-t * z i)) ^ δ))
      (∑ i : Fin n, η * δ * z i * Real.exp (-lam * z i) *
        (1 - Real.exp (-lam * z i)) ^ (δ - 1) /
        (1 - a * (1 - q) * (1 - Real.exp (-lam * z i)) ^ δ) ^ 2) lam := by
  refine ((HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    (hasDerivAt_pge1_uPow_lam δ hlam (hz i).1).fun_div
      (hasDerivAt_pge1_base_lam a δ q hlam (hz i).1)
      (pge1Base_pos_and_lt_one ha hδ hlam hq htrunc (hz i).1 (hz i).2).1.ne').const_mul
    η).congr_deriv ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring

private lemma hasDerivAt_sum_uPow_log_div_base_lam {n : ℕ} {z : Fin n → ℝ} {a δ lam q : ℝ}
    (η : ℝ) (ha : 0 < a) (hδ : 0 < δ) (hlam : 0 < lam) (hq : q < 1)
    (htrunc : (a * (1 - q)) ^ (-(1 / δ)) < 1)
    (hz : ∀ i, 0 < z i ∧ z i < pge1UpperBound a δ lam q) :
    HasDerivAt
      (fun t : ℝ ↦
        η * ∑ i : Fin n, a * (1 - Real.exp (-t * z i)) ^ δ *
          Real.log (1 - Real.exp (-t * z i)) /
          (1 - a * (1 - q) * (1 - Real.exp (-t * z i)) ^ δ))
      (∑ i : Fin n, η * a * z i * Real.exp (-lam * z i) *
        (1 - Real.exp (-lam * z i)) ^ (δ - 1) *
        (δ * Real.log (1 - Real.exp (-lam * z i)) +
          (1 - a * (1 - q) * (1 - Real.exp (-lam * z i)) ^ δ)) /
        (1 - a * (1 - q) * (1 - Real.exp (-lam * z i)) ^ δ) ^ 2) lam := by
  refine ((HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    (((hasDerivAt_pge1_uPow_lam δ hlam (hz i).1).const_mul a).fun_mul
      (hasDerivAt_pge1_log_u_lam hlam (hz i).1)).fun_div
      (hasDerivAt_pge1_base_lam a δ q hlam (hz i).1)
      (pge1Base_pos_and_lt_one ha hδ hlam hq htrunc (hz i).1 (hz i).2).1.ne').const_mul
    η).congr_deriv ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hu := pge1_u_pos hlam (hz i).1
  have hpow : (1 - Real.exp (-lam * z i)) ^ δ =
      (1 - Real.exp (-lam * z i)) ^ (δ - 1) * (1 - Real.exp (-lam * z i)) := by
    rw [← Real.rpow_add_one hu.ne']; congr 1; ring
  set E := Real.exp (-lam * z i)
  set U := 1 - E
  set U1 := U ^ (δ - 1)
  set L := Real.log U
  have hu' : U ≠ 0 := hu.ne'
  rw [hpow]; field_simp [hu']; ring

private lemma hasDerivAt_sum_scoreLam_u_lam {n : ℕ} {z : Fin n → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hz : ∀ i, 0 < z i) :
    HasDerivAt (fun t : ℝ ↦ ∑ i : Fin n, z i * Real.exp (-t * z i) / (1 - Real.exp (-t * z i)))
      (-∑ i : Fin n, z i ^ 2 * Real.exp (-lam * z i) / (1 - Real.exp (-lam * z i)) ^ 2) lam := by
  refine (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    (((hasDerivAt_pge1_neg_mul lam (z i)).exp.const_mul (z i)).fun_div
      (hasDerivAt_pge1_u_lam lam (z i)) (pge1_u_pos hlam (hz i)).ne')).congr_deriv ?_
  rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring

private lemma hasDerivAt_sum_scoreLam_base_lam {n : ℕ} {z : Fin n → ℝ} {a δ lam q : ℝ} (η : ℝ)
    (ha : 0 < a) (hδ : 0 < δ) (hlam : 0 < lam) (hq : q < 1)
    (htrunc : (a * (1 - q)) ^ (-(1 / δ)) < 1)
    (hz : ∀ i, 0 < z i ∧ z i < pge1UpperBound a δ lam q) :
    HasDerivAt
      (fun t : ℝ ↦
        ∑ i : Fin n, η * δ * a * z i * Real.exp (-t * z i) *
          (1 - Real.exp (-t * z i)) ^ (δ - 1) /
          (1 - a * (1 - q) * (1 - Real.exp (-t * z i)) ^ δ))
      (∑ i : Fin n, η * a * δ * z i ^ 2 * Real.exp (-lam * z i) *
        (1 - Real.exp (-lam * z i)) ^ (δ - 2) *
        (a * (1 - q) * δ * Real.exp (-lam * z i) * (1 - Real.exp (-lam * z i)) ^ δ +
          ((δ - 1) * Real.exp (-lam * z i) - (1 - Real.exp (-lam * z i))) *
            (1 - a * (1 - q) * (1 - Real.exp (-lam * z i)) ^ δ)) /
        (1 - a * (1 - q) * (1 - Real.exp (-lam * z i)) ^ δ) ^ 2) lam := by
  refine (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    ((((hasDerivAt_pge1_neg_mul lam (z i)).exp.const_mul (η * δ * a * z i)).fun_mul
      ((hasDerivAt_pge1_u_lam lam (z i)).rpow_const (p := δ - 1)
        (Or.inl (pge1_u_pos hlam (hz i).1).ne'))).fun_div
      (hasDerivAt_pge1_base_lam a δ q hlam (hz i).1)
      (pge1Base_pos_and_lt_one ha hδ hlam hq htrunc (hz i).1 (hz i).2).1.ne')).congr_deriv ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hu := pge1_u_pos hlam (hz i).1
  have hd_sub : δ - 1 - 1 = δ - 2 := by ring
  have hpow1 : (1 - Real.exp (-lam * z i)) ^ (δ - 1) =
      (1 - Real.exp (-lam * z i)) ^ (δ - 2) * (1 - Real.exp (-lam * z i)) := by
    rw [← Real.rpow_add_one hu.ne']; congr 1; ring
  have hpow0 : (1 - Real.exp (-lam * z i)) ^ δ =
      (1 - Real.exp (-lam * z i)) ^ (δ - 2) * (1 - Real.exp (-lam * z i)) ^ 2 := by
    rw [← Real.rpow_two, ← Real.rpow_add hu]; congr 1; ring
  rw [hd_sub, hpow1, hpow0]
  set E := Real.exp (-lam * z i)
  set U2 := (1 - E) ^ (δ - 2)
  ring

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

private lemma hasDerivAt_sum_div_base_q {n : ℕ} {z : Fin n → ℝ} {a δ lam q : ℝ} (c : Fin n → ℝ)
    (ha : 0 < a) (hδ : 0 < δ) (hlam : 0 < lam) (hq : q < 1)
    (htrunc : (a * (1 - q)) ^ (-(1 / δ)) < 1)
    (hz : ∀ i, 0 < z i ∧ z i < pge1UpperBound a δ lam q) :
    HasDerivAt
      (fun t : ℝ ↦ ∑ i : Fin n, c i / (1 - a * (1 - t) * (1 - Real.exp (-lam * z i)) ^ δ))
      (-∑ i : Fin n, c i * a * (1 - Real.exp (-lam * z i)) ^ δ /
        (1 - a * (1 - q) * (1 - Real.exp (-lam * z i)) ^ δ) ^ 2) q := by
  refine (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    (hasDerivAt_const q (c i)).fun_div (hasDerivAt_pge1_base_q a δ lam q (z i))
      (pge1Base_pos_and_lt_one ha hδ hlam hq htrunc (hz i).1 (hz i).2).1.ne').congr_deriv ?_
  rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring

private lemma hasDerivAt_pge1_scoreQ_sample {n : ℕ} {z : Fin n → ℝ} {a δ lam η q : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hlam : 0 < lam) (hq : q < 1)
    (htrunc : (a * (1 - q)) ^ (-(1 / δ)) < 1)
    (hz : ∀ i, 0 < z i ∧ z i < pge1UpperBound a δ lam q) :
    HasDerivAt
      (fun t : ℝ ↦
        η / (1 - t) ^ 2 *
            ∑ i : Fin n, Real.log (1 - a * (1 - t) * (1 - Real.exp (-lam * z i)) ^ δ) +
          η / (1 - t) * ∑ i : Fin n, a * (1 - Real.exp (-lam * z i)) ^ δ /
            (1 - a * (1 - t) * (1 - Real.exp (-lam * z i)) ^ δ))
      ((2 / (1 - q) ^ 3) *
          ∑ i : Fin n, η * Real.log (1 - a * (1 - q) * (1 - Real.exp (-lam * z i)) ^ δ) +
        (2 / (1 - q) ^ 2) * ∑ i : Fin n, η * a * (1 - Real.exp (-lam * z i)) ^ δ /
          (1 - a * (1 - q) * (1 - Real.exp (-lam * z i)) ^ δ) -
        (1 / (1 - q)) * ∑ i : Fin n, η * a ^ 2 * (1 - Real.exp (-lam * z i)) ^ (2 * δ) /
          (1 - a * (1 - q) * (1 - Real.exp (-lam * z i)) ^ δ) ^ 2) q := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq.ne'
  have hd1q := (hasDerivAt_var q).const_sub 1
  have hd_q2 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ 2) (2 * (1 - q) ^ (2 - 1) * -1) q := by
    simpa only [sq] using (hd1q.fun_mul hd1q).congr_deriv (by ring)
  have hd_l := ((hasDerivAt_const q η).fun_div hd_q2 (pow_ne_zero 2 h1q)).fun_mul
    (hasDerivAt_sum_log_base_q ha hδ hlam hq htrunc hz)
  have hd_i := ((hasDerivAt_const q η).fun_div hd1q h1q).fun_mul
    (hasDerivAt_sum_div_base_q (fun i ↦ a * (1 - Real.exp (-lam * z i)) ^ δ)
      ha hδ hlam hq htrunc hz)
  refine (hd_l.fun_add hd_i).congr_deriv ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    show η / (1 - q) * -∑ i : Fin n,
        a * (1 - Real.exp (-lam * z i)) ^ δ * a * (1 - Real.exp (-lam * z i)) ^ δ /
          (1 - a * (1 - q) * (1 - Real.exp (-lam * z i)) ^ δ) ^ 2 =
      -∑ i : Fin n, η / (1 - q) *
        (a * (1 - Real.exp (-lam * z i)) ^ δ * a * (1 - Real.exp (-lam * z i)) ^ δ /
          (1 - a * (1 - q) * (1 - Real.exp (-lam * z i)) ^ δ) ^ 2) by
      rw [mul_neg, Finset.mul_sum],
    Finset.mul_sum, ← add_assoc, ← sub_eq_add_neg, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  congr 1; ext i
  have hBi := (pge1Base_pos_and_lt_one ha hδ hlam hq htrunc (hz i).1 (hz i).2).1.ne'
  rw [pge1_u_rpow_two_mul δ hlam (hz i).1]
  set u := (1 - Real.exp (-lam * z i)) ^ δ
  set L := Real.log (1 - a * (1 - q) * u)
  have hBi' : 1 - a * (1 - q) * u ≠ 0 := hBi
  field_simp [h1q, hBi']; ring

/-! ### Twenty-one second-order partial derivatives (`∂²ℓ`) -/

/-- Second-order partial derivative `∂²ℓ / ∂a²`. -/
noncomputable def pge1HessAA (n₁ n₂ : ℕ) (x : Fin n₁ → ℝ) (y : Fin n₂ → ℝ)
    (a δ lam η₁ η₂ q : ℝ) : ℝ :=
  -((n₁ + n₂ : ℕ) : ℝ) / a ^ 2 -
    η₁ * (1 - q) * ∑ i : Fin n₁, (1 - Real.exp (-lam * x i)) ^ (2 * δ) /
      (1 - a * (1 - q) * (1 - Real.exp (-lam * x i)) ^ δ) ^ 2 -
    η₂ * (1 - q) * ∑ j : Fin n₂, (1 - Real.exp (-lam * y j)) ^ (2 * δ) /
      (1 - a * (1 - q) * (1 - Real.exp (-lam * y j)) ^ δ) ^ 2

/-- Second-order partial derivative `∂²ℓ / ∂δ²`. -/
noncomputable def pge1HessDeltaDelta (n₁ n₂ : ℕ) (x : Fin n₁ → ℝ) (y : Fin n₂ → ℝ)
    (a δ lam η₁ η₂ q : ℝ) : ℝ :=
  -((n₁ + n₂ : ℕ) : ℝ) / δ ^ 2 -
    η₁ * ∑ i : Fin n₁, a * (1 - Real.exp (-lam * x i)) ^ δ *
      (Real.log (1 - Real.exp (-lam * x i))) ^ 2 /
      (1 - a * (1 - q) * (1 - Real.exp (-lam * x i)) ^ δ) ^ 2 -
    η₂ * ∑ j : Fin n₂, a * (1 - Real.exp (-lam * y j)) ^ δ *
      (Real.log (1 - Real.exp (-lam * y j))) ^ 2 /
      (1 - a * (1 - q) * (1 - Real.exp (-lam * y j)) ^ δ) ^ 2

/-- Second-order partial derivative `∂²ℓ / ∂η₁²`. -/
noncomputable def pge1HessEta1Eta1 (n₁ : ℕ) (η₁ q : ℝ) : ℝ := -(n₁ : ℝ) / (η₁ + 1 - q) ^ 2

/-- Second-order partial derivative `∂²ℓ / ∂η₂²`. -/
noncomputable def pge1HessEta2Eta2 (n₂ : ℕ) (η₂ q : ℝ) : ℝ := -(n₂ : ℝ) / (η₂ + 1 - q) ^ 2

/-- Second-order partial derivative `∂²ℓ / ∂lam²`. -/
noncomputable def pge1HessLamLam (n₁ n₂ : ℕ) (x : Fin n₁ → ℝ) (y : Fin n₂ → ℝ)
    (a δ lam η₁ η₂ q : ℝ) : ℝ :=
  -((n₁ + n₂ : ℕ) : ℝ) / lam ^ 2 -
    (δ - 1) *
      (∑ i : Fin n₁, x i ^ 2 * Real.exp (-lam * x i) / (1 - Real.exp (-lam * x i)) ^ 2 +
        ∑ j : Fin n₂, y j ^ 2 * Real.exp (-lam * y j) / (1 - Real.exp (-lam * y j)) ^ 2) -
    ∑ i : Fin n₁, η₁ * a * δ * x i ^ 2 * Real.exp (-lam * x i) *
      (1 - Real.exp (-lam * x i)) ^ (δ - 2) *
      (a * (1 - q) * δ * Real.exp (-lam * x i) * (1 - Real.exp (-lam * x i)) ^ δ +
        ((δ - 1) * Real.exp (-lam * x i) - (1 - Real.exp (-lam * x i))) *
          (1 - a * (1 - q) * (1 - Real.exp (-lam * x i)) ^ δ)) /
      (1 - a * (1 - q) * (1 - Real.exp (-lam * x i)) ^ δ) ^ 2 -
    ∑ j : Fin n₂, η₂ * a * δ * y j ^ 2 * Real.exp (-lam * y j) *
      (1 - Real.exp (-lam * y j)) ^ (δ - 2) *
      (a * (1 - q) * δ * Real.exp (-lam * y j) * (1 - Real.exp (-lam * y j)) ^ δ +
        ((δ - 1) * Real.exp (-lam * y j) - (1 - Real.exp (-lam * y j))) *
          (1 - a * (1 - q) * (1 - Real.exp (-lam * y j)) ^ δ)) /
      (1 - a * (1 - q) * (1 - Real.exp (-lam * y j)) ^ δ) ^ 2

/-- Second-order partial derivative `∂²ℓ / ∂q²`. -/
noncomputable def pge1HessQQ (n₁ n₂ : ℕ) (x : Fin n₁ → ℝ) (y : Fin n₂ → ℝ)
    (a δ lam η₁ η₂ q : ℝ) : ℝ :=
  -(n₁ : ℝ) / (η₁ + 1 - q) ^ 2 - (n₂ : ℝ) / (η₂ + 1 - q) ^ 2 +
    (2 / (1 - q) ^ 3) *
      (∑ i : Fin n₁, η₁ * Real.log (1 - a * (1 - q) * (1 - Real.exp (-lam * x i)) ^ δ) +
        ∑ j : Fin n₂, η₂ * Real.log (1 - a * (1 - q) * (1 - Real.exp (-lam * y j)) ^ δ)) +
    (2 / (1 - q) ^ 2) *
      (∑ i : Fin n₁, η₁ * a * (1 - Real.exp (-lam * x i)) ^ δ /
          (1 - a * (1 - q) * (1 - Real.exp (-lam * x i)) ^ δ) +
        ∑ j : Fin n₂, η₂ * a * (1 - Real.exp (-lam * y j)) ^ δ /
          (1 - a * (1 - q) * (1 - Real.exp (-lam * y j)) ^ δ)) -
    (1 / (1 - q)) *
      (∑ i : Fin n₁, η₁ * a ^ 2 * (1 - Real.exp (-lam * x i)) ^ (2 * δ) /
          (1 - a * (1 - q) * (1 - Real.exp (-lam * x i)) ^ δ) ^ 2 +
        ∑ j : Fin n₂, η₂ * a ^ 2 * (1 - Real.exp (-lam * y j)) ^ (2 * δ) /
          (1 - a * (1 - q) * (1 - Real.exp (-lam * y j)) ^ δ) ^ 2)

/-- Mixed second-order partial derivative `∂²ℓ / ∂a∂δ`. -/
noncomputable def pge1HessADelta (n₁ n₂ : ℕ) (x : Fin n₁ → ℝ) (y : Fin n₂ → ℝ)
    (a δ lam η₁ η₂ q : ℝ) : ℝ :=
  -η₁ * ∑ i : Fin n₁, (1 - Real.exp (-lam * x i)) ^ δ * Real.log (1 - Real.exp (-lam * x i)) /
      (1 - a * (1 - q) * (1 - Real.exp (-lam * x i)) ^ δ) ^ 2 -
    η₂ * ∑ j : Fin n₂, (1 - Real.exp (-lam * y j)) ^ δ * Real.log (1 - Real.exp (-lam * y j)) /
      (1 - a * (1 - q) * (1 - Real.exp (-lam * y j)) ^ δ) ^ 2

/-- Mixed second-order partial derivative `∂²ℓ / ∂a∂η₁`. -/
noncomputable def pge1HessAEta1 (n₁ : ℕ) (x : Fin n₁ → ℝ) (a δ lam q : ℝ) : ℝ :=
  -∑ i : Fin n₁, (1 - Real.exp (-lam * x i)) ^ δ /
    (1 - a * (1 - q) * (1 - Real.exp (-lam * x i)) ^ δ)

/-- Mixed second-order partial derivative `∂²ℓ / ∂a∂η₂`. -/
noncomputable def pge1HessAEta2 (n₂ : ℕ) (y : Fin n₂ → ℝ) (a δ lam q : ℝ) : ℝ :=
  -∑ j : Fin n₂, (1 - Real.exp (-lam * y j)) ^ δ /
    (1 - a * (1 - q) * (1 - Real.exp (-lam * y j)) ^ δ)

/-- Mixed second-order partial derivative `∂²ℓ / ∂a∂lam`. -/
noncomputable def pge1HessALam (n₁ n₂ : ℕ) (x : Fin n₁ → ℝ) (y : Fin n₂ → ℝ)
    (a δ lam η₁ η₂ q : ℝ) : ℝ :=
  -∑ i : Fin n₁, η₁ * δ * x i * Real.exp (-lam * x i) *
      (1 - Real.exp (-lam * x i)) ^ (δ - 1) /
      (1 - a * (1 - q) * (1 - Real.exp (-lam * x i)) ^ δ) ^ 2 -
    ∑ j : Fin n₂, η₂ * δ * y j * Real.exp (-lam * y j) *
      (1 - Real.exp (-lam * y j)) ^ (δ - 1) /
      (1 - a * (1 - q) * (1 - Real.exp (-lam * y j)) ^ δ) ^ 2

/-- Mixed second-order partial derivative `∂²ℓ / ∂a∂q`. -/
noncomputable def pge1HessAQ (n₁ n₂ : ℕ) (x : Fin n₁ → ℝ) (y : Fin n₂ → ℝ)
    (a δ lam η₁ η₂ q : ℝ) : ℝ :=
  ∑ i : Fin n₁, η₁ * a * (1 - Real.exp (-lam * x i)) ^ (2 * δ) /
      (1 - a * (1 - q) * (1 - Real.exp (-lam * x i)) ^ δ) ^ 2 +
    ∑ j : Fin n₂, η₂ * a * (1 - Real.exp (-lam * y j)) ^ (2 * δ) /
      (1 - a * (1 - q) * (1 - Real.exp (-lam * y j)) ^ δ) ^ 2

/-- Mixed second-order partial derivative `∂²ℓ / ∂δ∂η₁`. -/
noncomputable def pge1HessDeltaEta1 (n₁ : ℕ) (x : Fin n₁ → ℝ) (a δ lam q : ℝ) : ℝ :=
  -∑ i : Fin n₁, a * (1 - Real.exp (-lam * x i)) ^ δ * Real.log (1 - Real.exp (-lam * x i)) /
    (1 - a * (1 - q) * (1 - Real.exp (-lam * x i)) ^ δ)

/-- Mixed second-order partial derivative `∂²ℓ / ∂δ∂η₂`. -/
noncomputable def pge1HessDeltaEta2 (n₂ : ℕ) (y : Fin n₂ → ℝ) (a δ lam q : ℝ) : ℝ :=
  -∑ j : Fin n₂, a * (1 - Real.exp (-lam * y j)) ^ δ * Real.log (1 - Real.exp (-lam * y j)) /
    (1 - a * (1 - q) * (1 - Real.exp (-lam * y j)) ^ δ)

/-- Mixed second-order partial derivative `∂²ℓ / ∂δ∂lam`. -/
noncomputable def pge1HessDeltaLam (n₁ n₂ : ℕ) (x : Fin n₁ → ℝ) (y : Fin n₂ → ℝ)
    (a δ lam η₁ η₂ q : ℝ) : ℝ :=
  ∑ i : Fin n₁, (x i * Real.exp (-lam * x i) / (1 - Real.exp (-lam * x i)) -
      η₁ * a * x i * Real.exp (-lam * x i) * (1 - Real.exp (-lam * x i)) ^ (δ - 1) *
        (δ * Real.log (1 - Real.exp (-lam * x i)) +
          (1 - a * (1 - q) * (1 - Real.exp (-lam * x i)) ^ δ)) /
        (1 - a * (1 - q) * (1 - Real.exp (-lam * x i)) ^ δ) ^ 2) +
    ∑ j : Fin n₂, (y j * Real.exp (-lam * y j) / (1 - Real.exp (-lam * y j)) -
      η₂ * a * y j * Real.exp (-lam * y j) * (1 - Real.exp (-lam * y j)) ^ (δ - 1) *
        (δ * Real.log (1 - Real.exp (-lam * y j)) +
          (1 - a * (1 - q) * (1 - Real.exp (-lam * y j)) ^ δ)) /
        (1 - a * (1 - q) * (1 - Real.exp (-lam * y j)) ^ δ) ^ 2)

/-- Mixed second-order partial derivative `∂²ℓ / ∂δ∂q`. -/
noncomputable def pge1HessDeltaQ (n₁ n₂ : ℕ) (x : Fin n₁ → ℝ) (y : Fin n₂ → ℝ)
    (a δ lam η₁ η₂ q : ℝ) : ℝ :=
  ∑ i : Fin n₁, η₁ * a ^ 2 * (1 - Real.exp (-lam * x i)) ^ (2 * δ) *
      Real.log (1 - Real.exp (-lam * x i)) /
      (1 - a * (1 - q) * (1 - Real.exp (-lam * x i)) ^ δ) ^ 2 +
    ∑ j : Fin n₂, η₂ * a ^ 2 * (1 - Real.exp (-lam * y j)) ^ (2 * δ) *
      Real.log (1 - Real.exp (-lam * y j)) /
      (1 - a * (1 - q) * (1 - Real.exp (-lam * y j)) ^ δ) ^ 2

/-- Mixed second-order partial derivative `∂²ℓ / ∂η₁∂η₂`. -/
def pge1HessEta1Eta2 : ℝ := 0

/-- Mixed second-order partial derivative `∂²ℓ / ∂η₁∂lam`. -/
noncomputable def pge1HessEta1Lam (n₁ : ℕ) (x : Fin n₁ → ℝ) (a δ lam q : ℝ) : ℝ :=
  -∑ i : Fin n₁, a * δ * x i * Real.exp (-lam * x i) *
    (1 - Real.exp (-lam * x i)) ^ (δ - 1) /
    (1 - a * (1 - q) * (1 - Real.exp (-lam * x i)) ^ δ)

/-- Mixed second-order partial derivative `∂²ℓ / ∂η₁∂q`. -/
noncomputable def pge1HessEta1Q (n₁ : ℕ) (x : Fin n₁ → ℝ) (a δ lam η₁ q : ℝ) : ℝ :=
  (n₁ : ℝ) / (η₁ + 1 - q) ^ 2 +
    ∑ i : Fin n₁,
      (Real.log (1 - a * (1 - q) * (1 - Real.exp (-lam * x i)) ^ δ) / (1 - q) ^ 2 +
        a * (1 - Real.exp (-lam * x i)) ^ δ /
          ((1 - q) * (1 - a * (1 - q) * (1 - Real.exp (-lam * x i)) ^ δ)))

/-- Mixed second-order partial derivative `∂²ℓ / ∂η₂∂lam`. -/
noncomputable def pge1HessEta2Lam (n₂ : ℕ) (y : Fin n₂ → ℝ) (a δ lam q : ℝ) : ℝ :=
  -∑ j : Fin n₂, a * δ * y j * Real.exp (-lam * y j) *
    (1 - Real.exp (-lam * y j)) ^ (δ - 1) /
    (1 - a * (1 - q) * (1 - Real.exp (-lam * y j)) ^ δ)

/-- Mixed second-order partial derivative `∂²ℓ / ∂η₂∂q`. -/
noncomputable def pge1HessEta2Q (n₂ : ℕ) (y : Fin n₂ → ℝ) (a δ lam η₂ q : ℝ) : ℝ :=
  (n₂ : ℝ) / (η₂ + 1 - q) ^ 2 +
    ∑ j : Fin n₂,
      (Real.log (1 - a * (1 - q) * (1 - Real.exp (-lam * y j)) ^ δ) / (1 - q) ^ 2 +
        a * (1 - Real.exp (-lam * y j)) ^ δ /
          ((1 - q) * (1 - a * (1 - q) * (1 - Real.exp (-lam * y j)) ^ δ)))

/-- Mixed second-order partial derivative `∂²ℓ / ∂lam∂q`. -/
noncomputable def pge1HessLamQ (n₁ n₂ : ℕ) (x : Fin n₁ → ℝ) (y : Fin n₂ → ℝ)
    (a δ lam η₁ η₂ q : ℝ) : ℝ :=
  ∑ i : Fin n₁, η₁ * a ^ 2 * δ * x i * Real.exp (-lam * x i) *
      (1 - Real.exp (-lam * x i)) ^ (2 * δ - 1) /
      (1 - a * (1 - q) * (1 - Real.exp (-lam * x i)) ^ δ) ^ 2 +
    ∑ j : Fin n₂, η₂ * a ^ 2 * δ * y j * Real.exp (-lam * y j) *
      (1 - Real.exp (-lam * y j)) ^ (2 * δ - 1) /
      (1 - a * (1 - q) * (1 - Real.exp (-lam * y j)) ^ δ) ^ 2

/-! ### Coordinate-wise derivative proofs for all 21 Hessian entries -/

/-- Derivative of `pge1ScoreA` with respect to `a` (`∂²ℓ / ∂a²`). -/
theorem hasDerivAt_pge1ScoreA_a {n₁ n₂ : ℕ} {x : Fin n₁ → ℝ} {y : Fin n₂ → ℝ}
    {a δ lam η₁ η₂ q : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hlam : 0 < lam) (hq : q < 1)
    (htrunc : (a * (1 - q)) ^ (-(1 / δ)) < 1)
    (hx : ∀ i, 0 < x i ∧ x i < pge1UpperBound a δ lam q)
    (hy : ∀ j, 0 < y j ∧ y j < pge1UpperBound a δ lam q) :
    HasDerivAt (fun t : ℝ ↦ pge1ScoreA n₁ n₂ x y t δ lam η₁ η₂ q)
      (pge1HessAA n₁ n₂ x y a δ lam η₁ η₂ q) a := by
  simp only [pge1ScoreA_apply]
  have hd0 := (hasDerivAt_const a (((n₁ + n₂ : ℕ) : ℝ))).fun_div (hasDerivAt_var a) ha.ne'
  refine ((hd0.fun_sub (hasDerivAt_sum_uPow_div_base_a η₁ ha hδ hlam hq htrunc hx)).fun_sub
    (hasDerivAt_sum_uPow_div_base_a η₂ ha hδ hlam hq htrunc hy)).congr_deriv ?_
  dsimp [pge1HessAA]; ring

/-- Derivative of `pge1ScoreDelta` with respect to `δ` (`∂²ℓ / ∂δ²`). -/
theorem hasDerivAt_pge1ScoreDelta_delta {n₁ n₂ : ℕ} {x : Fin n₁ → ℝ} {y : Fin n₂ → ℝ}
    {a δ lam η₁ η₂ q : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hlam : 0 < lam) (hq : q < 1)
    (htrunc : (a * (1 - q)) ^ (-(1 / δ)) < 1)
    (hx : ∀ i, 0 < x i ∧ x i < pge1UpperBound a δ lam q)
    (hy : ∀ j, 0 < y j ∧ y j < pge1UpperBound a δ lam q) :
    HasDerivAt (fun t : ℝ ↦ pge1ScoreDelta n₁ n₂ x y a t lam η₁ η₂ q)
      (pge1HessDeltaDelta n₁ n₂ x y a δ lam η₁ η₂ q) δ := by
  simp only [pge1ScoreDelta_apply]
  have hd0 := (hasDerivAt_const δ (((n₁ + n₂ : ℕ) : ℝ))).fun_div (hasDerivAt_var δ) hδ.ne'
  refine (((hd0.add_const (∑ i : Fin n₁, Real.log (1 - Real.exp (-lam * x i)) +
      ∑ j : Fin n₂, Real.log (1 - Real.exp (-lam * y j)))).fun_sub
    (hasDerivAt_sum_uPow_log_div_base_delta η₁ ha hδ hlam hq htrunc hx)).fun_sub
    (hasDerivAt_sum_uPow_log_div_base_delta η₂ ha hδ hlam hq htrunc hy)).congr_deriv ?_
  dsimp [pge1HessDeltaDelta]; ring

/-- Derivative of `pge1ScoreEta1` with respect to `η₁` (`∂²ℓ / ∂η₁²`). -/
theorem hasDerivAt_pge1ScoreEta1_eta1 {n₁ : ℕ} {x : Fin n₁ → ℝ} {a δ lam η₁ q : ℝ}
    (hη₁ : 0 < η₁) (hq : q < 1) :
    HasDerivAt (fun t : ℝ ↦ pge1ScoreEta1 n₁ x a δ lam t q) (pge1HessEta1Eta1 n₁ η₁ q) η₁ := by
  simp only [pge1ScoreEta1_apply]
  have hden : η₁ + 1 - q ≠ 0 := by linarith
  have hd1 := (hasDerivAt_const η₁ (n₁ : ℝ)).fun_div
    (((hasDerivAt_var η₁).add_const 1).sub_const q) hden
  refine (hd1.add_const _).congr_deriv ?_; dsimp [pge1HessEta1Eta1]; ring

/-- Derivative of `pge1ScoreEta2` with respect to `η₂` (`∂²ℓ / ∂η₂²`). -/
theorem hasDerivAt_pge1ScoreEta2_eta2 {n₂ : ℕ} {y : Fin n₂ → ℝ} {a δ lam η₂ q : ℝ}
    (hη₂ : 0 < η₂) (hq : q < 1) :
    HasDerivAt (fun t : ℝ ↦ pge1ScoreEta2 n₂ y a δ lam t q) (pge1HessEta2Eta2 n₂ η₂ q) η₂ := by
  simp only [pge1ScoreEta2_apply]
  have hden : η₂ + 1 - q ≠ 0 := by linarith
  have hd1 := (hasDerivAt_const η₂ (n₂ : ℝ)).fun_div
    (((hasDerivAt_var η₂).add_const 1).sub_const q) hden
  refine (hd1.add_const _).congr_deriv ?_; dsimp [pge1HessEta2Eta2]; ring

/-- Derivative of `pge1ScoreLam` with respect to `lam` (`∂²ℓ / ∂lam²`). -/
theorem hasDerivAt_pge1ScoreLam_lam {n₁ n₂ : ℕ} {x : Fin n₁ → ℝ} {y : Fin n₂ → ℝ}
    {a δ lam η₁ η₂ q : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hlam : 0 < lam) (hq : q < 1)
    (htrunc : (a * (1 - q)) ^ (-(1 / δ)) < 1)
    (hx : ∀ i, 0 < x i ∧ x i < pge1UpperBound a δ lam q)
    (hy : ∀ j, 0 < y j ∧ y j < pge1UpperBound a δ lam q) :
    HasDerivAt (fun t : ℝ ↦ pge1ScoreLam n₁ n₂ x y a δ t η₁ η₂ q)
      (pge1HessLamLam n₁ n₂ x y a δ lam η₁ η₂ q) lam := by
  simp only [pge1ScoreLam_apply]
  have hd0 := (hasDerivAt_const lam (((n₁ + n₂ : ℕ) : ℝ))).fun_div (hasDerivAt_var lam) hlam.ne'
  have hux := hasDerivAt_sum_scoreLam_u_lam hlam fun i ↦ (hx i).1
  have huy := hasDerivAt_sum_scoreLam_u_lam hlam fun j ↦ (hy j).1
  refine ((((hd0.sub_const (∑ i : Fin n₁, x i + ∑ j : Fin n₂, y j)).fun_add
    ((hux.fun_add huy).const_mul (δ - 1))).fun_sub
    (hasDerivAt_sum_scoreLam_base_lam η₁ ha hδ hlam hq htrunc hx)).fun_sub
    (hasDerivAt_sum_scoreLam_base_lam η₂ ha hδ hlam hq htrunc hy)).congr_deriv ?_
  dsimp [pge1HessLamLam]; ring

/-- Derivative of `pge1ScoreQ` with respect to `q` (`∂²ℓ / ∂q²`). -/
theorem hasDerivAt_pge1ScoreQ_q {n₁ n₂ : ℕ} {x : Fin n₁ → ℝ} {y : Fin n₂ → ℝ}
    {a δ lam η₁ η₂ q : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hlam : 0 < lam) (hη₁ : 0 < η₁)
    (hη₂ : 0 < η₂) (hq : q < 1) (htrunc : (a * (1 - q)) ^ (-(1 / δ)) < 1)
    (hx : ∀ i, 0 < x i ∧ x i < pge1UpperBound a δ lam q)
    (hy : ∀ j, 0 < y j ∧ y j < pge1UpperBound a δ lam q) :
    HasDerivAt (fun t : ℝ ↦ pge1ScoreQ n₁ n₂ x y a δ lam η₁ η₂ t)
      (pge1HessQQ n₁ n₂ x y a δ lam η₁ η₂ q) q := by
  simp only [pge1ScoreQ_apply]
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq.ne'
  have hden1 : η₁ + 1 - q ≠ 0 := by linarith
  have hden2 : η₂ + 1 - q ≠ 0 := by linarith
  have hd_n1 := (hasDerivAt_const q (-(n₁ : ℝ))).fun_div
    ((hasDerivAt_var q).const_sub (η₁ + 1)) hden1
  have hd_n2 := (hasDerivAt_const q (n₂ : ℝ)).fun_div
    ((hasDerivAt_var q).const_sub (η₂ + 1)) hden2
  have hqx := hasDerivAt_pge1_scoreQ_sample (η := η₁) ha hδ hlam hq htrunc hx
  have hqy := hasDerivAt_pge1_scoreQ_sample (η := η₂) ha hδ hlam hq htrunc hy
  have hfun : (fun t : ℝ ↦
      -(n₁ : ℝ) / (η₁ + 1 - t) - (n₂ : ℝ) / (η₂ + 1 - t) +
        (η₁ / (1 - t) ^ 2) *
          ∑ i : Fin n₁, Real.log (1 - a * (1 - t) * (1 - Real.exp (-lam * x i)) ^ δ) +
        (η₂ / (1 - t) ^ 2) *
          ∑ j : Fin n₂, Real.log (1 - a * (1 - t) * (1 - Real.exp (-lam * y j)) ^ δ) +
        (η₁ / (1 - t)) * ∑ i : Fin n₁, a * (1 - Real.exp (-lam * x i)) ^ δ /
          (1 - a * (1 - t) * (1 - Real.exp (-lam * x i)) ^ δ) +
        (η₂ / (1 - t)) * ∑ j : Fin n₂, a * (1 - Real.exp (-lam * y j)) ^ δ /
          (1 - a * (1 - t) * (1 - Real.exp (-lam * y j)) ^ δ)) =
      fun t : ℝ ↦
        (-(n₁ : ℝ) / (η₁ + 1 - t) - (n₂ : ℝ) / (η₂ + 1 - t)) +
          (η₁ / (1 - t) ^ 2 *
              ∑ i : Fin n₁, Real.log (1 - a * (1 - t) * (1 - Real.exp (-lam * x i)) ^ δ) +
            η₁ / (1 - t) * ∑ i : Fin n₁, a * (1 - Real.exp (-lam * x i)) ^ δ /
              (1 - a * (1 - t) * (1 - Real.exp (-lam * x i)) ^ δ)) +
          (η₂ / (1 - t) ^ 2 *
              ∑ j : Fin n₂, Real.log (1 - a * (1 - t) * (1 - Real.exp (-lam * y j)) ^ δ) +
            η₂ / (1 - t) * ∑ j : Fin n₂, a * (1 - Real.exp (-lam * y j)) ^ δ /
              (1 - a * (1 - t) * (1 - Real.exp (-lam * y j)) ^ δ)) := by
    ext t; ring
  rw [hfun]
  refine (((hd_n1.fun_sub hd_n2).fun_add hqx).fun_add hqy).congr_deriv ?_
  dsimp [pge1HessQQ]; field_simp [hden1, hden2, h1q]; ring

/-- Mixed derivative of `pge1ScoreA` with respect to `δ` (`∂²ℓ / ∂a∂δ`). -/
theorem hasDerivAt_pge1ScoreA_delta {n₁ n₂ : ℕ} {x : Fin n₁ → ℝ} {y : Fin n₂ → ℝ}
    {a δ lam η₁ η₂ q : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hlam : 0 < lam) (hq : q < 1)
    (htrunc : (a * (1 - q)) ^ (-(1 / δ)) < 1)
    (hx : ∀ i, 0 < x i ∧ x i < pge1UpperBound a δ lam q)
    (hy : ∀ j, 0 < y j ∧ y j < pge1UpperBound a δ lam q) :
    HasDerivAt (fun t : ℝ ↦ pge1ScoreA n₁ n₂ x y a t lam η₁ η₂ q)
      (pge1HessADelta n₁ n₂ x y a δ lam η₁ η₂ q) δ := by
  simp only [pge1ScoreA_apply]
  refine (((hasDerivAt_const δ (((n₁ + n₂ : ℕ) : ℝ) / a)).fun_sub
    (hasDerivAt_sum_uPow_div_base_delta η₁ ha hδ hlam hq htrunc hx)).fun_sub
    (hasDerivAt_sum_uPow_div_base_delta η₂ ha hδ hlam hq htrunc hy)).congr_deriv ?_
  dsimp [pge1HessADelta]; ring

/-- Mixed derivative of `pge1ScoreA` with respect to `η₁` (`∂²ℓ / ∂a∂η₁`). -/
theorem hasDerivAt_pge1ScoreA_eta1 (n₁ n₂ : ℕ) (x : Fin n₁ → ℝ) (y : Fin n₂ → ℝ)
    (a δ lam η₁ η₂ q : ℝ) :
    HasDerivAt (fun t : ℝ ↦ pge1ScoreA n₁ n₂ x y a δ lam t η₂ q)
      (pge1HessAEta1 n₁ x a δ lam q) η₁ := by
  simp only [pge1ScoreA_apply]
  have hd := (hasDerivAt_var η₁).mul_const
    (∑ i : Fin n₁, (1 - Real.exp (-lam * x i)) ^ δ /
      (1 - a * (1 - q) * (1 - Real.exp (-lam * x i)) ^ δ))
  refine (((hasDerivAt_const η₁ _).fun_sub hd).sub_const _).congr_deriv ?_
  dsimp [pge1HessAEta1]; ring

/-- Mixed derivative of `pge1ScoreA` with respect to `η₂` (`∂²ℓ / ∂a∂η₂`). -/
theorem hasDerivAt_pge1ScoreA_eta2 (n₁ n₂ : ℕ) (x : Fin n₁ → ℝ) (y : Fin n₂ → ℝ)
    (a δ lam η₁ η₂ q : ℝ) :
    HasDerivAt (fun t : ℝ ↦ pge1ScoreA n₁ n₂ x y a δ lam η₁ t q)
      (pge1HessAEta2 n₂ y a δ lam q) η₂ := by
  simp only [pge1ScoreA_apply]
  have hd := (hasDerivAt_var η₂).mul_const
    (∑ j : Fin n₂, (1 - Real.exp (-lam * y j)) ^ δ /
      (1 - a * (1 - q) * (1 - Real.exp (-lam * y j)) ^ δ))
  refine ((hasDerivAt_const η₂ _).fun_sub hd).congr_deriv ?_; dsimp [pge1HessAEta2]; ring

/-- Mixed derivative of `pge1ScoreA` with respect to `lam` (`∂²ℓ / ∂a∂lam`). -/
theorem hasDerivAt_pge1ScoreA_lam {n₁ n₂ : ℕ} {x : Fin n₁ → ℝ} {y : Fin n₂ → ℝ}
    {a δ lam η₁ η₂ q : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hlam : 0 < lam) (hq : q < 1)
    (htrunc : (a * (1 - q)) ^ (-(1 / δ)) < 1)
    (hx : ∀ i, 0 < x i ∧ x i < pge1UpperBound a δ lam q)
    (hy : ∀ j, 0 < y j ∧ y j < pge1UpperBound a δ lam q) :
    HasDerivAt (fun t : ℝ ↦ pge1ScoreA n₁ n₂ x y a δ t η₁ η₂ q)
      (pge1HessALam n₁ n₂ x y a δ lam η₁ η₂ q) lam := by
  simp only [pge1ScoreA_apply]
  refine (((hasDerivAt_const lam (((n₁ + n₂ : ℕ) : ℝ) / a)).fun_sub
    (hasDerivAt_sum_uPow_div_base_lam η₁ ha hδ hlam hq htrunc hx)).fun_sub
    (hasDerivAt_sum_uPow_div_base_lam η₂ ha hδ hlam hq htrunc hy)).congr_deriv ?_
  dsimp [pge1HessALam]; ring

/-- Mixed derivative of `pge1ScoreA` with respect to `q` (`∂²ℓ / ∂a∂q`). -/
theorem hasDerivAt_pge1ScoreA_q {n₁ n₂ : ℕ} {x : Fin n₁ → ℝ} {y : Fin n₂ → ℝ}
    {a δ lam η₁ η₂ q : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hlam : 0 < lam) (hq : q < 1)
    (htrunc : (a * (1 - q)) ^ (-(1 / δ)) < 1)
    (hx : ∀ i, 0 < x i ∧ x i < pge1UpperBound a δ lam q)
    (hy : ∀ j, 0 < y j ∧ y j < pge1UpperBound a δ lam q) :
    HasDerivAt (fun t : ℝ ↦ pge1ScoreA n₁ n₂ x y a δ lam η₁ η₂ t)
      (pge1HessAQ n₁ n₂ x y a δ lam η₁ η₂ q) q := by
  simp only [pge1ScoreA_apply]
  have hdx := (hasDerivAt_sum_div_base_q (fun i ↦ (1 - Real.exp (-lam * x i)) ^ δ)
    ha hδ hlam hq htrunc hx).const_mul η₁
  have hdy := (hasDerivAt_sum_div_base_q (fun j ↦ (1 - Real.exp (-lam * y j)) ^ δ)
    ha hδ hlam hq htrunc hy).const_mul η₂
  refine (((hasDerivAt_const q (((n₁ + n₂ : ℕ) : ℝ) / a)).fun_sub hdx).fun_sub hdy).congr_deriv ?_
  dsimp [pge1HessAQ]
  rw [zero_sub, sub_eq_add_neg, mul_neg, neg_neg, mul_neg, neg_neg,
    Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pge1_u_rpow_two_mul δ hlam (hx i).1]; ring
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pge1_u_rpow_two_mul δ hlam (hy j).1]; ring

/-- Mixed derivative of `pge1ScoreDelta` with respect to `η₁` (`∂²ℓ / ∂δ∂η₁`). -/
theorem hasDerivAt_pge1ScoreDelta_eta1 (n₁ n₂ : ℕ) (x : Fin n₁ → ℝ) (y : Fin n₂ → ℝ)
    (a δ lam η₁ η₂ q : ℝ) :
    HasDerivAt (fun t : ℝ ↦ pge1ScoreDelta n₁ n₂ x y a δ lam t η₂ q)
      (pge1HessDeltaEta1 n₁ x a δ lam q) η₁ := by
  simp only [pge1ScoreDelta_apply]
  have hd := (hasDerivAt_var η₁).mul_const
    (∑ i : Fin n₁, a * (1 - Real.exp (-lam * x i)) ^ δ *
      Real.log (1 - Real.exp (-lam * x i)) /
      (1 - a * (1 - q) * (1 - Real.exp (-lam * x i)) ^ δ))
  refine (((hasDerivAt_const η₁ _).fun_sub hd).sub_const _).congr_deriv ?_
  dsimp [pge1HessDeltaEta1]; ring

/-- Mixed derivative of `pge1ScoreDelta` with respect to `η₂` (`∂²ℓ / ∂δ∂η₂`). -/
theorem hasDerivAt_pge1ScoreDelta_eta2 (n₁ n₂ : ℕ) (x : Fin n₁ → ℝ) (y : Fin n₂ → ℝ)
    (a δ lam η₁ η₂ q : ℝ) :
    HasDerivAt (fun t : ℝ ↦ pge1ScoreDelta n₁ n₂ x y a δ lam η₁ t q)
      (pge1HessDeltaEta2 n₂ y a δ lam q) η₂ := by
  simp only [pge1ScoreDelta_apply]
  have hd := (hasDerivAt_var η₂).mul_const
    (∑ j : Fin n₂, a * (1 - Real.exp (-lam * y j)) ^ δ *
      Real.log (1 - Real.exp (-lam * y j)) /
      (1 - a * (1 - q) * (1 - Real.exp (-lam * y j)) ^ δ))
  refine ((hasDerivAt_const η₂ _).fun_sub hd).congr_deriv ?_; dsimp [pge1HessDeltaEta2]; ring

/-- Mixed derivative of `pge1ScoreDelta` with respect to `lam` (`∂²ℓ / ∂δ∂lam`). -/
theorem hasDerivAt_pge1ScoreDelta_lam {n₁ n₂ : ℕ} {x : Fin n₁ → ℝ} {y : Fin n₂ → ℝ}
    {a δ lam η₁ η₂ q : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hlam : 0 < lam) (hq : q < 1)
    (htrunc : (a * (1 - q)) ^ (-(1 / δ)) < 1)
    (hx : ∀ i, 0 < x i ∧ x i < pge1UpperBound a δ lam q)
    (hy : ∀ j, 0 < y j ∧ y j < pge1UpperBound a δ lam q) :
    HasDerivAt (fun t : ℝ ↦ pge1ScoreDelta n₁ n₂ x y a δ t η₁ η₂ q)
      (pge1HessDeltaLam n₁ n₂ x y a δ lam η₁ η₂ q) lam := by
  simp only [pge1ScoreDelta_apply]
  have hux := hasDerivAt_sum_log_u_lam hlam fun i ↦ (hx i).1
  have huy := hasDerivAt_sum_log_u_lam hlam fun j ↦ (hy j).1
  refine ((((hasDerivAt_const lam (((n₁ + n₂ : ℕ) : ℝ) / δ)).fun_add
    (hux.fun_add huy)).fun_sub
    (hasDerivAt_sum_uPow_log_div_base_lam η₁ ha hδ hlam hq htrunc hx)).fun_sub
    (hasDerivAt_sum_uPow_log_div_base_lam η₂ ha hδ hlam hq htrunc hy)).congr_deriv ?_
  dsimp [pge1HessDeltaLam]
  have hrearr : ∀ A B C D : ℝ, 0 + (A + B) - C - D = (A - C) + (B - D) :=
    fun A B C D ↦ by ring
  rw [hrearr]; congr 1
  · rw [← Finset.sum_sub_distrib]
  · rw [← Finset.sum_sub_distrib]

/-- Mixed derivative of `pge1ScoreDelta` with respect to `q` (`∂²ℓ / ∂δ∂q`). -/
theorem hasDerivAt_pge1ScoreDelta_q {n₁ n₂ : ℕ} {x : Fin n₁ → ℝ} {y : Fin n₂ → ℝ}
    {a δ lam η₁ η₂ q : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hlam : 0 < lam) (hq : q < 1)
    (htrunc : (a * (1 - q)) ^ (-(1 / δ)) < 1)
    (hx : ∀ i, 0 < x i ∧ x i < pge1UpperBound a δ lam q)
    (hy : ∀ j, 0 < y j ∧ y j < pge1UpperBound a δ lam q) :
    HasDerivAt (fun t : ℝ ↦ pge1ScoreDelta n₁ n₂ x y a δ lam η₁ η₂ t)
      (pge1HessDeltaQ n₁ n₂ x y a δ lam η₁ η₂ q) q := by
  simp only [pge1ScoreDelta_apply]
  have hdx := (hasDerivAt_sum_div_base_q
    (fun i ↦ a * (1 - Real.exp (-lam * x i)) ^ δ * Real.log (1 - Real.exp (-lam * x i)))
    ha hδ hlam hq htrunc hx).const_mul η₁
  have hdy := (hasDerivAt_sum_div_base_q
    (fun j ↦ a * (1 - Real.exp (-lam * y j)) ^ δ * Real.log (1 - Real.exp (-lam * y j)))
    ha hδ hlam hq htrunc hy).const_mul η₂
  refine (((hasDerivAt_const q (((n₁ + n₂ : ℕ) : ℝ) / δ +
      (∑ i : Fin n₁, Real.log (1 - Real.exp (-lam * x i)) +
        ∑ j : Fin n₂, Real.log (1 - Real.exp (-lam * y j))))).fun_sub hdx).fun_sub
    hdy).congr_deriv ?_
  dsimp [pge1HessDeltaQ]
  rw [zero_sub, sub_eq_add_neg, mul_neg, neg_neg, mul_neg, neg_neg,
    Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pge1_u_rpow_two_mul δ hlam (hx i).1]; ring
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pge1_u_rpow_two_mul δ hlam (hy j).1]; ring

/-- Mixed derivative of `pge1ScoreEta1` with respect to `η₂` (`∂²ℓ / ∂η₁∂η₂ = 0`). -/
theorem hasDerivAt_pge1ScoreEta1_eta2 (n₁ : ℕ) (x : Fin n₁ → ℝ) (a δ lam η₁ η₂ q : ℝ) :
    HasDerivAt (fun _ : ℝ ↦ pge1ScoreEta1 n₁ x a δ lam η₁ q) pge1HessEta1Eta2 η₂ :=
  hasDerivAt_const η₂ _

/-- Mixed derivative of `pge1ScoreEta1` with respect to `lam` (`∂²ℓ / ∂η₁∂lam`). -/
theorem hasDerivAt_pge1ScoreEta1_lam {n₁ : ℕ} {x : Fin n₁ → ℝ} {a δ lam η₁ q : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hlam : 0 < lam) (hq : q < 1)
    (htrunc : (a * (1 - q)) ^ (-(1 / δ)) < 1)
    (hx : ∀ i, 0 < x i ∧ x i < pge1UpperBound a δ lam q) :
    HasDerivAt (fun t : ℝ ↦ pge1ScoreEta1 n₁ x a δ t η₁ q)
      (pge1HessEta1Lam n₁ x a δ lam q) lam := by
  simp only [pge1ScoreEta1_apply]
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq.ne'
  refine ((hasDerivAt_const lam _).fun_add
    (hasDerivAt_sum_log_base_lam (1 / (1 - q)) ha hδ hlam hq htrunc hx)).congr_deriv ?_
  dsimp [pge1HessEta1Lam]; simp only [zero_add, one_div_mul_cancel h1q, one_mul]

/-- Mixed derivative of `pge1ScoreEta1` with respect to `q` (`∂²ℓ / ∂η₁∂q`). -/
theorem hasDerivAt_pge1ScoreEta1_q {n₁ : ℕ} {x : Fin n₁ → ℝ} {a δ lam η₁ q : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hlam : 0 < lam) (hη₁ : 0 < η₁) (hq : q < 1)
    (htrunc : (a * (1 - q)) ^ (-(1 / δ)) < 1)
    (hx : ∀ i, 0 < x i ∧ x i < pge1UpperBound a δ lam q) :
    HasDerivAt (fun t : ℝ ↦ pge1ScoreEta1 n₁ x a δ lam η₁ t)
      (pge1HessEta1Q n₁ x a δ lam η₁ q) q := by
  simp only [pge1ScoreEta1_apply]
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq.ne'
  have hden : η₁ + 1 - q ≠ 0 := by linarith
  have hd1 := (hasDerivAt_const q (n₁ : ℝ)).fun_div
    ((hasDerivAt_var q).const_sub (η₁ + 1)) hden
  have hdc := (hasDerivAt_const q (1 : ℝ)).fun_div ((hasDerivAt_var q).const_sub 1) h1q
  refine (hd1.fun_add (hdc.fun_mul
    (hasDerivAt_sum_log_base_q ha hδ hlam hq htrunc hx))).congr_deriv ?_
  dsimp [pge1HessEta1Q]; simp only [zero_mul, zero_sub, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun i _ ↦ ?_; field_simp [h1q]

/-- Mixed derivative of `pge1ScoreEta2` with respect to `lam` (`∂²ℓ / ∂η₂∂lam`). -/
theorem hasDerivAt_pge1ScoreEta2_lam {n₂ : ℕ} {y : Fin n₂ → ℝ} {a δ lam η₂ q : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hlam : 0 < lam) (hq : q < 1)
    (htrunc : (a * (1 - q)) ^ (-(1 / δ)) < 1)
    (hy : ∀ j, 0 < y j ∧ y j < pge1UpperBound a δ lam q) :
    HasDerivAt (fun t : ℝ ↦ pge1ScoreEta2 n₂ y a δ t η₂ q)
      (pge1HessEta2Lam n₂ y a δ lam q) lam := by
  simp only [pge1ScoreEta2_apply]
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq.ne'
  refine ((hasDerivAt_const lam _).fun_add
    (hasDerivAt_sum_log_base_lam (1 / (1 - q)) ha hδ hlam hq htrunc hy)).congr_deriv ?_
  dsimp [pge1HessEta2Lam]; simp only [zero_add, one_div_mul_cancel h1q, one_mul]

/-- Mixed derivative of `pge1ScoreEta2` with respect to `q` (`∂²ℓ / ∂η₂∂q`). -/
theorem hasDerivAt_pge1ScoreEta2_q {n₂ : ℕ} {y : Fin n₂ → ℝ} {a δ lam η₂ q : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hlam : 0 < lam) (hη₂ : 0 < η₂) (hq : q < 1)
    (htrunc : (a * (1 - q)) ^ (-(1 / δ)) < 1)
    (hy : ∀ j, 0 < y j ∧ y j < pge1UpperBound a δ lam q) :
    HasDerivAt (fun t : ℝ ↦ pge1ScoreEta2 n₂ y a δ lam η₂ t)
      (pge1HessEta2Q n₂ y a δ lam η₂ q) q := by
  simp only [pge1ScoreEta2_apply]
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq.ne'
  have hden : η₂ + 1 - q ≠ 0 := by linarith
  have hd1 := (hasDerivAt_const q (n₂ : ℝ)).fun_div
    ((hasDerivAt_var q).const_sub (η₂ + 1)) hden
  have hdc := (hasDerivAt_const q (1 : ℝ)).fun_div ((hasDerivAt_var q).const_sub 1) h1q
  refine (hd1.fun_add (hdc.fun_mul
    (hasDerivAt_sum_log_base_q ha hδ hlam hq htrunc hy))).congr_deriv ?_
  dsimp [pge1HessEta2Q]; simp only [zero_mul, zero_sub, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun j _ ↦ ?_; field_simp [h1q]

/-- Mixed derivative of `pge1ScoreLam` with respect to `q` (`∂²ℓ / ∂lam∂q`). -/
theorem hasDerivAt_pge1ScoreLam_q {n₁ n₂ : ℕ} {x : Fin n₁ → ℝ} {y : Fin n₂ → ℝ}
    {a δ lam η₁ η₂ q : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hlam : 0 < lam) (hq : q < 1)
    (htrunc : (a * (1 - q)) ^ (-(1 / δ)) < 1)
    (hx : ∀ i, 0 < x i ∧ x i < pge1UpperBound a δ lam q)
    (hy : ∀ j, 0 < y j ∧ y j < pge1UpperBound a δ lam q) :
    HasDerivAt (fun t : ℝ ↦ pge1ScoreLam n₁ n₂ x y a δ lam η₁ η₂ t)
      (pge1HessLamQ n₁ n₂ x y a δ lam η₁ η₂ q) q := by
  simp only [pge1ScoreLam_apply]
  have hdx := hasDerivAt_sum_div_base_q
    (fun i ↦ η₁ * δ * a * x i * Real.exp (-lam * x i) * (1 - Real.exp (-lam * x i)) ^ (δ - 1))
    ha hδ hlam hq htrunc hx
  have hdy := hasDerivAt_sum_div_base_q
    (fun j ↦ η₂ * δ * a * y j * Real.exp (-lam * y j) * (1 - Real.exp (-lam * y j)) ^ (δ - 1))
    ha hδ hlam hq htrunc hy
  refine (((hasDerivAt_const q
      (((n₁ + n₂ : ℕ) : ℝ) / lam - (∑ i : Fin n₁, x i + ∑ j : Fin n₂, y j) +
        (δ - 1) * (∑ i : Fin n₁, x i * Real.exp (-lam * x i) / (1 - Real.exp (-lam * x i)) +
          ∑ j : Fin n₂, y j * Real.exp (-lam * y j) / (1 - Real.exp (-lam * y j))))).fun_sub
    hdx).fun_sub hdy).congr_deriv ?_
  dsimp [pge1HessLamQ]
  rw [zero_sub, sub_neg_eq_add, neg_neg]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pge1_u_rpow_two_mul_sub_one δ hlam (hx i).1]; ring
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pge1_u_rpow_two_mul_sub_one δ hlam (hy j).1]; ring

/-! ### Symmetric `6 × 6` Observed Information Matrix -/

/-- Symmetric `6 × 6` observed information matrix `I = -H` indexed by `(a, δ, η₁, η₂, lam, q)`. -/
noncomputable def pge1ObservedInfo (n₁ n₂ : ℕ) (x : Fin n₁ → ℝ) (y : Fin n₂ → ℝ)
    (a δ lam η₁ η₂ q : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  -!![pge1HessAA n₁ n₂ x y a δ lam η₁ η₂ q, pge1HessADelta n₁ n₂ x y a δ lam η₁ η₂ q,
      pge1HessAEta1 n₁ x a δ lam q, pge1HessAEta2 n₂ y a δ lam q,
      pge1HessALam n₁ n₂ x y a δ lam η₁ η₂ q, pge1HessAQ n₁ n₂ x y a δ lam η₁ η₂ q;
     pge1HessADelta n₁ n₂ x y a δ lam η₁ η₂ q, pge1HessDeltaDelta n₁ n₂ x y a δ lam η₁ η₂ q,
      pge1HessDeltaEta1 n₁ x a δ lam q, pge1HessDeltaEta2 n₂ y a δ lam q,
      pge1HessDeltaLam n₁ n₂ x y a δ lam η₁ η₂ q, pge1HessDeltaQ n₁ n₂ x y a δ lam η₁ η₂ q;
     pge1HessAEta1 n₁ x a δ lam q, pge1HessDeltaEta1 n₁ x a δ lam q,
      pge1HessEta1Eta1 n₁ η₁ q, pge1HessEta1Eta2,
      pge1HessEta1Lam n₁ x a δ lam q, pge1HessEta1Q n₁ x a δ lam η₁ q;
     pge1HessAEta2 n₂ y a δ lam q, pge1HessDeltaEta2 n₂ y a δ lam q,
      pge1HessEta1Eta2, pge1HessEta2Eta2 n₂ η₂ q,
      pge1HessEta2Lam n₂ y a δ lam q, pge1HessEta2Q n₂ y a δ lam η₂ q;
     pge1HessALam n₁ n₂ x y a δ lam η₁ η₂ q, pge1HessDeltaLam n₁ n₂ x y a δ lam η₁ η₂ q,
      pge1HessEta1Lam n₁ x a δ lam q, pge1HessEta2Lam n₂ y a δ lam q,
      pge1HessLamLam n₁ n₂ x y a δ lam η₁ η₂ q, pge1HessLamQ n₁ n₂ x y a δ lam η₁ η₂ q;
     pge1HessAQ n₁ n₂ x y a δ lam η₁ η₂ q, pge1HessDeltaQ n₁ n₂ x y a δ lam η₁ η₂ q,
      pge1HessEta1Q n₁ x a δ lam η₁ q, pge1HessEta2Q n₂ y a δ lam η₂ q,
      pge1HessLamQ n₁ n₂ x y a δ lam η₁ η₂ q, pge1HessQQ n₁ n₂ x y a δ lam η₁ η₂ q]

/-- Symmetry of the `6 × 6` observed information matrix `pge1ObservedInfo`. -/
theorem pge1ObservedInfo_isSymm (n₁ n₂ : ℕ) (x : Fin n₁ → ℝ) (y : Fin n₂ → ℝ)
    (a δ lam η₁ η₂ q : ℝ) :
    (pge1ObservedInfo n₁ n₂ x y a δ lam η₁ η₂ q).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

end Papers.arxiv_2303_05060
