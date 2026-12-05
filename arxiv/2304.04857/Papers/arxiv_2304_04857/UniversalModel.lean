module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. G. Kupriyanov, M. A. Kurkov, P. Vitale,
   "Lie-Poisson gauge theories and $\kappa$-Minkowski electrodynamics", arXiv:2304.04857 (v2),
   https://arxiv.org/abs/2304.04857, DOI: https://doi.org/10.1007/JHEP11(2023)200. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_04857.MasterEquationsAndAdjoint

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic
import Papers.arxiv_2304_04857.UniversalPolyIdentities

/-!
# Universal Poisson Gauge Model Solution of the Master Equations

This module proves that the convergent universal series matrices `universalGamma sc` and
`universalRho sc` satisfy the first and second master equations (`FirstMasterEquationOn`,
`SecondMasterEquationOn`, `MasterEquationsOn`) on `universalDomain sc`
($\|\mathrm{i}\hat{A}\|_\infty < 2\pi$), and provides a counterexample showing that the literal
printed series `universalGammaPrinted` (using `bernoulli 1 = -1/2`) does not satisfy the
first master equation at $A = 0$ for any non-abelian Lie algebra.

## Main declarations

* `Papers.«arxiv-2304.04857».firstMasterEquationOn_universal`: The universal matrix
  $\gamma(A) = \sum_{n=0}^{\infty} \frac{B_n^+}{n!}(\mathrm{i}\hat{A})^n$ solves the first
  master equation (1.12) on `universalDomain sc`.
* `Papers.«arxiv-2304.04857».secondMasterEquationOn_universal`: The pair
  $(\gamma(A), \rho(A))$ solves the second master equation (1.12) on
  `universalDomain sc`.
* `Papers.«arxiv-2304.04857».masterEquationsOn_universal`: Combined proof of both master
  equations (1.12) on `universalDomain sc`.
* `Papers.«arxiv-2304.04857».not_firstMasterEquationOn_universalPrinted` and
  `Papers.«arxiv-2304.04857».not_firstMasterEquation_universalPrinted`: Counterexamples showing
  that the printed series `universalGammaPrinted` with $B_1^- = -1/2$ fails the first master
  equation at $A = 0$ whenever `∃ j k l, sc.f j k l ≠ 0`.

## Source correspondence

* Section 1, Eq. (1.12) (lines 203–210): `firstMasterEquationOn_universal`,
  `secondMasterEquationOn_universal`, `masterEquationsOn_universal`
* Section 1, Eqs. (1.15) and (1.16) (lines 241–253):
  `not_firstMasterEquationOn_universalPrinted`, `not_firstMasterEquation_universalPrinted`

## Formalization notes

In Section 1, Eq. (1.16) (`main.tex` lines 251–253, `arXiv:2304.04857v2`), using the
literal printed coefficient `bernoulli 1 = -1/2` ($B_1^-$) defines `universalGammaPrinted`,
which does not satisfy the first master equation at $A = 0$ whenever $f \neq 0$
(`not_firstMasterEquationOn_universalPrinted`). Replacing `bernoulli` by `bernoulli'` ($B_1^+ =
+1/2$) to match $G(p) = \frac{\mathrm{i}p}{2} + \frac{p}{2}\cot\frac{p}{2}$ gives
`universalGamma`, which satisfies both master equations on `universalDomain sc`. See
`Papers/arxiv-2304.04857/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2304_04857

open Dynamics (partialDeriv)
open scoped BigOperators Matrix Nat

section UniversalMasterEquations

variable {d : ℕ}

private lemma universalSeriesCoeff_eq_ratCast (r : ℕ) :
    universalSeriesCoeff r = ((bernoulli' r / (r ! : ℚ) : ℚ) : ℝ) := by
  rw [universalSeriesCoeff_def]
  push_cast
  rfl

private lemma universalRhoCoeff_eq_ratCast (r : ℕ) :
    universalRhoCoeff r = ((1 / ((r + 1)! : ℚ) : ℚ) : ℝ) := by
  rw [universalRhoCoeff_def]
  push_cast
  rfl

private lemma firstMaster_term1 (sc : LieStructureConstants d) (A : Fin d → ℝ)
    (j k l : Fin d) (u n : ℕ) :
    (∑ i : Fin d,
      universalSeriesCoeff u * ((adjMatrix sc A) ^ u) j i *
        (universalSeriesCoeff n *
          partialDeriv i (fun A' ↦ ((adjMatrix sc A') ^ n) k l) A)) =
      if n = 0 then (0 : ℝ)
      else
        polyEvalMat (adjMatrix sc A) (adjBasisMatrix sc j)
          (algebraMap ℚ (MvPolynomial (Fin 2) ℚ)
              (bernoulli' u / (u ! : ℚ) * (bernoulli' n / (n ! : ℚ))) *
            (polyY ^ u * homogSumPoly polyX1 polyX0 n)) k l := by
  rcases n with _ | m
  · simp [Matrix.one_apply]
  · simp only [Nat.succ_ne_zero, ↓reduceIte, partialDeriv_adjMatrix_pow_entry]
    have hmat (p : ℕ) :
        ((adjMatrix sc A) ^ p *
            (∑ i : Fin d, ((adjMatrix sc A) ^ u) j i • adjBasisMatrix sc i) *
            (adjMatrix sc A) ^ (m - p)) k l =
          ∑ i : Fin d, ((adjMatrix sc A) ^ u) j i *
            ((adjMatrix sc A) ^ p * adjBasisMatrix sc i * (adjMatrix sc A) ^ (m - p)) k l := by
      rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
    have hcomm :
        (∑ i : Fin d,
          universalSeriesCoeff u * ((adjMatrix sc A) ^ u) j i *
            (universalSeriesCoeff (m + 1) *
              ∑ p ∈ Finset.range (m + 1),
                ((adjMatrix sc A) ^ p * adjBasisMatrix sc i * (adjMatrix sc A) ^ (m - p)) k l)) =
        universalSeriesCoeff u * universalSeriesCoeff (m + 1) *
          ∑ p ∈ Finset.range (m + 1),
            ((adjMatrix sc A) ^ p *
                (∑ i : Fin d, ((adjMatrix sc A) ^ u) j i • adjBasisMatrix sc i) *
              (adjMatrix sc A) ^ (m - p)) k l := by
      calc
        (∑ i : Fin d,
            universalSeriesCoeff u * ((adjMatrix sc A) ^ u) j i *
              (universalSeriesCoeff (m + 1) *
                ∑ p ∈ Finset.range (m + 1),
                  ((adjMatrix sc A) ^ p * adjBasisMatrix sc i *
                    (adjMatrix sc A) ^ (m - p)) k l))
          = ∑ i : Fin d, ∑ p ∈ Finset.range (m + 1),
              universalSeriesCoeff u * universalSeriesCoeff (m + 1) *
                (((adjMatrix sc A) ^ u) j i *
                  ((adjMatrix sc A) ^ p * adjBasisMatrix sc i *
                    (adjMatrix sc A) ^ (m - p)) k l) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun p _ ↦ by ring
        _ = ∑ p ∈ Finset.range (m + 1), ∑ i : Fin d,
              universalSeriesCoeff u * universalSeriesCoeff (m + 1) *
                (((adjMatrix sc A) ^ u) j i *
                  ((adjMatrix sc A) ^ p * adjBasisMatrix sc i *
                    (adjMatrix sc A) ^ (m - p)) k l) :=
              Finset.sum_comm
        _ = universalSeriesCoeff u * universalSeriesCoeff (m + 1) *
              ∑ p ∈ Finset.range (m + 1),
                ((adjMatrix sc A) ^ p *
                    (∑ i : Fin d, ((adjMatrix sc A) ^ u) j i • adjBasisMatrix sc i) *
                    (adjMatrix sc A) ^ (m - p)) k l := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              rw [← Finset.mul_sum, hmat p]
    rw [hcomm, sum_adjMatrix_pow_smul_adjBasisMatrix, ← polyEvalMat_polyY_pow, polyY_def]
    rw [← Matrix.sum_apply (s := Finset.range (m + 1)) (g := fun p ↦
      (adjMatrix sc A) ^ p *
        polyEvalMat (adjMatrix sc A) (adjBasisMatrix sc j)
          ((MvPolynomial.X 1 - MvPolynomial.X 0) ^ u) *
        (adjMatrix sc A) ^ (m - p))]
    rw [polyEvalMat_sum_pow_mul_pow, ← polyY_def, ← polyX1_def, ← polyX0_def]
    rw [polyEvalMat_smul_rat, Matrix.smul_apply, smul_eq_mul, Rat.cast_mul,
      ← universalSeriesCoeff_eq_ratCast u, ← universalSeriesCoeff_eq_ratCast (m + 1)]

private lemma firstMaster_term2 (sc : LieStructureConstants d) (A : Fin d → ℝ)
    (j k l : Fin d) (u n : ℕ) :
    (∑ i : Fin d,
      universalSeriesCoeff u * ((adjMatrix sc A) ^ u) k i *
        (universalSeriesCoeff n *
          partialDeriv i (fun A' ↦ ((adjMatrix sc A') ^ n) j l) A)) =
      -(if n = 0 then (0 : ℝ)
        else
          polyEvalMat (adjMatrix sc A) (adjBasisMatrix sc j)
            (algebraMap ℚ (MvPolynomial (Fin 2) ℚ)
                (bernoulli' u / (u ! : ℚ) * (bernoulli' n / (n ! : ℚ))) *
              (polyX0 ^ u * homogSumPoly polyX1 polyY n)) k l) := by
  rcases n with _ | m
  · simp [Matrix.one_apply]
  · simp only [Nat.succ_ne_zero, ↓reduceIte, partialDeriv_adjMatrix_pow_entry]
    have hwayB :
        (∑ i : Fin d,
          universalSeriesCoeff u * ((adjMatrix sc A) ^ u) k i *
            (universalSeriesCoeff (m + 1) *
              ∑ p ∈ Finset.range (m + 1),
                ((adjMatrix sc A) ^ p * adjBasisMatrix sc i * (adjMatrix sc A) ^ (m - p)) j l)) =
        -(universalSeriesCoeff u * universalSeriesCoeff (m + 1) *
          ((adjMatrix sc A) ^ u * ∑ p ∈ Finset.range (m + 1),
            (adL (adjMatrix sc A))^[p] (adjBasisMatrix sc j) *
              (adjMatrix sc A) ^ (m - p)) k l) := by
      simp_rw [adjMatrix_pow_mul_adjBasisMatrix_mul_pow sc A _ _ _ j l]
      rw [Matrix.mul_sum, Matrix.sum_apply]
      calc
        (∑ i : Fin d,
            universalSeriesCoeff u * ((adjMatrix sc A) ^ u) k i *
              (universalSeriesCoeff (m + 1) *
                ∑ p ∈ Finset.range (m + 1),
                  -((adL (adjMatrix sc A))^[p] (adjBasisMatrix sc j) *
                    (adjMatrix sc A) ^ (m - p)) i l))
          = -(∑ i : Fin d, ∑ p ∈ Finset.range (m + 1),
              universalSeriesCoeff u * universalSeriesCoeff (m + 1) *
                (((adjMatrix sc A) ^ u) k i *
                  ((adL (adjMatrix sc A))^[p] (adjBasisMatrix sc j) *
                    (adjMatrix sc A) ^ (m - p)) i l)) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun p _ ↦ by ring
        _ = -(universalSeriesCoeff u * universalSeriesCoeff (m + 1) *
              ∑ p ∈ Finset.range (m + 1),
                ((adjMatrix sc A) ^ u *
                  ((adL (adjMatrix sc A))^[p] (adjBasisMatrix sc j) *
                    (adjMatrix sc A) ^ (m - p))) k l) := by
              congr 1
              rw [Finset.sum_comm, Finset.mul_sum]
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              rw [← Finset.mul_sum, Matrix.mul_apply]
    have hpoly :
        (adjMatrix sc A) ^ u *
            (∑ p ∈ Finset.range (m + 1),
              (adL (adjMatrix sc A))^[p] (adjBasisMatrix sc j) * (adjMatrix sc A) ^ (m - p)) =
          polyEvalMat (adjMatrix sc A) (adjBasisMatrix sc j)
            (polyX0 ^ u * homogSumPoly polyX1 polyY (m + 1)) := by
      have h0 :
          (∑ p ∈ Finset.range (m + 1),
            (adL (adjMatrix sc A))^[p] (adjBasisMatrix sc j) * (adjMatrix sc A) ^ (m - p)) =
            polyEvalMat (adjMatrix sc A) (adjBasisMatrix sc j)
              (homogSumPoly polyX1 polyY (m + 1)) := by
        simpa using polyEvalMat_sum_adL_mul_pow (adjMatrix sc A) (adjBasisMatrix sc j) m 0
      rw [h0, ← polyEvalMat_polyX0_pow_mul]
    rw [hwayB, hpoly, polyEvalMat_smul_rat, Matrix.smul_apply, smul_eq_mul, Rat.cast_mul,
      ← universalSeriesCoeff_eq_ratCast u, ← universalSeriesCoeff_eq_ratCast (m + 1)]

private lemma firstMaster_degree_match (sc : LieStructureConstants d) (A : Fin d → ℝ)
    (j k l : Fin d) (N : ℕ) :
    (∑ i : Fin d, ∑ uv ∈ Finset.antidiagonal N,
      (universalSeriesCoeff uv.1 * ((adjMatrix sc A) ^ uv.1) j i *
          (universalSeriesCoeff uv.2 * partialDeriv i (fun A' ↦ ((adjMatrix sc A') ^ uv.2) k l) A) -
        universalSeriesCoeff uv.1 * ((adjMatrix sc A) ^ uv.1) k i *
          (universalSeriesCoeff uv.2 *
            partialDeriv i (fun A' ↦ ((adjMatrix sc A') ^ uv.2) j l) A))) =
      match N with
      | 0 => 0
      | m + 1 =>
        ∑ i : Fin d, (universalSeriesCoeff m * ((adjMatrix sc A) ^ m) i l) * sc.f j k i := by
  have hsub_term (uv : ℕ × ℕ) :
      (∑ i : Fin d,
        (universalSeriesCoeff uv.1 * ((adjMatrix sc A) ^ uv.1) j i *
            (universalSeriesCoeff uv.2 *
              partialDeriv i (fun A' ↦ ((adjMatrix sc A') ^ uv.2) k l) A) -
          universalSeriesCoeff uv.1 * ((adjMatrix sc A) ^ uv.1) k i *
            (universalSeriesCoeff uv.2 *
              partialDeriv i (fun A' ↦ ((adjMatrix sc A') ^ uv.2) j l) A))) =
        (if uv.2 = 0 then (0 : ℝ) else
          polyEvalMat (adjMatrix sc A) (adjBasisMatrix sc j)
            (algebraMap ℚ (MvPolynomial (Fin 2) ℚ)
                (bernoulli' uv.1 / (uv.1 ! : ℚ) * (bernoulli' uv.2 / (uv.2 ! : ℚ))) *
              (polyY ^ uv.1 * homogSumPoly polyX1 polyX0 uv.2)) k l) +
        (if uv.2 = 0 then (0 : ℝ) else
          polyEvalMat (adjMatrix sc A) (adjBasisMatrix sc j)
            (algebraMap ℚ (MvPolynomial (Fin 2) ℚ)
                (bernoulli' uv.1 / (uv.1 ! : ℚ) * (bernoulli' uv.2 / (uv.2 ! : ℚ))) *
              (polyX0 ^ uv.1 * homogSumPoly polyX1 polyY uv.2)) k l) := by
    rw [Finset.sum_sub_distrib, firstMaster_term1 sc A j k l uv.1 uv.2,
      firstMaster_term2 sc A j k l uv.1 uv.2, sub_neg_eq_add]
  rw [Finset.sum_comm]
  simp_rw [hsub_term]
  rcases N with _ | M_deg
  · simp
  · have hsum_poly :
        (∑ uv ∈ Finset.antidiagonal (M_deg + 1),
          ((if uv.2 = 0 then (0 : ℝ) else
              polyEvalMat (adjMatrix sc A) (adjBasisMatrix sc j)
                (algebraMap ℚ (MvPolynomial (Fin 2) ℚ)
                    (bernoulli' uv.1 / (uv.1 ! : ℚ) * (bernoulli' uv.2 / (uv.2 ! : ℚ))) *
                  (polyY ^ uv.1 * homogSumPoly polyX1 polyX0 uv.2)) k l) +
            (if uv.2 = 0 then (0 : ℝ) else
              polyEvalMat (adjMatrix sc A) (adjBasisMatrix sc j)
                (algebraMap ℚ (MvPolynomial (Fin 2) ℚ)
                    (bernoulli' uv.1 / (uv.1 ! : ℚ) * (bernoulli' uv.2 / (uv.2 ! : ℚ))) *
                  (polyX0 ^ uv.1 * homogSumPoly polyX1 polyY uv.2)) k l))) =
        polyEvalMat (adjMatrix sc A) (adjBasisMatrix sc j)
          (∑ uv ∈ Finset.antidiagonal (M_deg + 1),
            if uv.2 = 0 then (0 : MvPolynomial (Fin 2) ℚ)
            else
              algebraMap ℚ (MvPolynomial (Fin 2) ℚ)
                  (bernoulli' uv.1 / (uv.1 ! : ℚ) * (bernoulli' uv.2 / (uv.2 ! : ℚ))) *
                (polyY ^ uv.1 * homogSumPoly polyX1 polyX0 uv.2 +
                  polyX0 ^ uv.1 * homogSumPoly polyX1 polyY uv.2)) k l := by
      rw [map_sum, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun uv _ ↦ ?_
      by_cases hv : uv.2 = 0
      · simp [hv]
      · simp only [hv, ↓reduceIte, mul_add, map_add, Matrix.add_apply]
    rw [hsum_poly, firstMaster_poly_identity, polyEvalMat_smul_rat, Matrix.smul_apply,
      smul_eq_mul, ← universalSeriesCoeff_eq_ratCast M_deg]
    have hx1 :
        polyEvalMat (adjMatrix sc A) (adjBasisMatrix sc j) (polyX1 ^ M_deg) =
          adjBasisMatrix sc j * (adjMatrix sc A) ^ M_deg := by
      have h := polyEvalMat_polyX1_pow_mul (adjMatrix sc A) (adjBasisMatrix sc j) M_deg 1
      rwa [mul_one, polyEvalMat_one] at h
    rw [hx1, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [adjBasisMatrix_apply]
    ring

private lemma secondMaster_term1 (sc : LieStructureConstants d) (A : Fin d → ℝ)
    (a i j : Fin d) (u n : ℕ) :
    (∑ l : Fin d,
      universalSeriesCoeff u * ((adjMatrix sc A) ^ u) j l *
        (universalRhoCoeff n * partialDeriv l (fun A' ↦ ((adjMatrix sc A') ^ n) i a) A)) =
      if n = 0 then (0 : ℝ)
      else
        polyEvalMat (adjMatrix sc A) (adjBasisMatrix sc j)
          (algebraMap ℚ (MvPolynomial (Fin 2) ℚ)
              (bernoulli' u / (u ! : ℚ) * (1 / ((n + 1)! : ℚ))) *
            (polyY ^ u * homogSumPoly polyX1 polyX0 n)) i a := by
  rcases n with _ | m
  · simp [Matrix.one_apply]
  · simp only [Nat.succ_ne_zero, ↓reduceIte, partialDeriv_adjMatrix_pow_entry]
    have hmat (p : ℕ) :
        ((adjMatrix sc A) ^ p *
            (∑ l : Fin d, ((adjMatrix sc A) ^ u) j l • adjBasisMatrix sc l) *
            (adjMatrix sc A) ^ (m - p)) i a =
          ∑ l : Fin d, ((adjMatrix sc A) ^ u) j l *
            ((adjMatrix sc A) ^ p * adjBasisMatrix sc l * (adjMatrix sc A) ^ (m - p)) i a := by
      rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
    have hcomm :
        (∑ l : Fin d,
          universalSeriesCoeff u * ((adjMatrix sc A) ^ u) j l *
            (universalRhoCoeff (m + 1) *
              ∑ p ∈ Finset.range (m + 1),
                ((adjMatrix sc A) ^ p * adjBasisMatrix sc l * (adjMatrix sc A) ^ (m - p)) i a)) =
        universalSeriesCoeff u * universalRhoCoeff (m + 1) *
          ∑ p ∈ Finset.range (m + 1),
            ((adjMatrix sc A) ^ p *
                (∑ l : Fin d, ((adjMatrix sc A) ^ u) j l • adjBasisMatrix sc l) *
              (adjMatrix sc A) ^ (m - p)) i a := by
      calc
        (∑ l : Fin d,
            universalSeriesCoeff u * ((adjMatrix sc A) ^ u) j l *
              (universalRhoCoeff (m + 1) *
                ∑ p ∈ Finset.range (m + 1),
                  ((adjMatrix sc A) ^ p * adjBasisMatrix sc l *
                    (adjMatrix sc A) ^ (m - p)) i a))
          = ∑ l : Fin d, ∑ p ∈ Finset.range (m + 1),
              universalSeriesCoeff u * universalRhoCoeff (m + 1) *
                (((adjMatrix sc A) ^ u) j l *
                  ((adjMatrix sc A) ^ p * adjBasisMatrix sc l *
                    (adjMatrix sc A) ^ (m - p)) i a) := by
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun p _ ↦ by ring
        _ = ∑ p ∈ Finset.range (m + 1), ∑ l : Fin d,
              universalSeriesCoeff u * universalRhoCoeff (m + 1) *
                (((adjMatrix sc A) ^ u) j l *
                  ((adjMatrix sc A) ^ p * adjBasisMatrix sc l *
                    (adjMatrix sc A) ^ (m - p)) i a) :=
              Finset.sum_comm
        _ = universalSeriesCoeff u * universalRhoCoeff (m + 1) *
              ∑ p ∈ Finset.range (m + 1),
                ((adjMatrix sc A) ^ p *
                    (∑ l : Fin d, ((adjMatrix sc A) ^ u) j l • adjBasisMatrix sc l) *
                    (adjMatrix sc A) ^ (m - p)) i a := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              rw [← Finset.mul_sum, hmat p]
    rw [hcomm, sum_adjMatrix_pow_smul_adjBasisMatrix, ← polyEvalMat_polyY_pow, polyY_def]
    rw [← Matrix.sum_apply (s := Finset.range (m + 1)) (g := fun p ↦
      (adjMatrix sc A) ^ p *
        polyEvalMat (adjMatrix sc A) (adjBasisMatrix sc j)
          ((MvPolynomial.X 1 - MvPolynomial.X 0) ^ u) *
        (adjMatrix sc A) ^ (m - p))]
    rw [polyEvalMat_sum_pow_mul_pow, ← polyY_def, ← polyX1_def, ← polyX0_def]
    rw [polyEvalMat_smul_rat, Matrix.smul_apply, smul_eq_mul, Rat.cast_mul,
      ← universalSeriesCoeff_eq_ratCast u, ← universalRhoCoeff_eq_ratCast (m + 1)]

private lemma secondMaster_term2 (sc : LieStructureConstants d) (A : Fin d → ℝ)
    (a i j : Fin d) (m v : ℕ) :
    (∑ l : Fin d,
      universalRhoCoeff v * ((adjMatrix sc A) ^ v) l a *
        (universalSeriesCoeff m * partialDeriv i (fun A' ↦ ((adjMatrix sc A') ^ m) j l) A)) =
      -(if m = 0 then (0 : ℝ)
        else
          polyEvalMat (adjMatrix sc A) (adjBasisMatrix sc j)
            (algebraMap ℚ (MvPolynomial (Fin 2) ℚ)
                (bernoulli' m / (m ! : ℚ) * (1 / ((v + 1)! : ℚ))) *
              (homogSumPoly polyX1 polyY m * polyX1 ^ v)) i a) := by
  rcases m with _ | p'
  · simp [Matrix.one_apply]
  · simp only [Nat.succ_ne_zero, ↓reduceIte, partialDeriv_adjMatrix_pow_entry]
    have hmul_sum :
        (∑ l : Fin d,
          universalRhoCoeff v * ((adjMatrix sc A) ^ v) l a *
            (universalSeriesCoeff (p' + 1) *
              ∑ p ∈ Finset.range (p' + 1),
                ((adjMatrix sc A) ^ p * adjBasisMatrix sc i * (adjMatrix sc A) ^ (p' - p)) j l)) =
        universalSeriesCoeff (p' + 1) * universalRhoCoeff v *
          ∑ p ∈ Finset.range (p' + 1),
            ((adjMatrix sc A) ^ p * adjBasisMatrix sc i * (adjMatrix sc A) ^ (p' - p + v)) j a := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hmul_v :
          ((adjMatrix sc A) ^ p * adjBasisMatrix sc i * (adjMatrix sc A) ^ (p' - p + v)) j a =
            ∑ l : Fin d,
              ((adjMatrix sc A) ^ p * adjBasisMatrix sc i * (adjMatrix sc A) ^ (p' - p)) j l *
                ((adjMatrix sc A) ^ v) l a := by
        rw [pow_add, ← Matrix.mul_assoc, Matrix.mul_apply]
      rw [hmul_v, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hmul_sum]
    simp_rw [adjMatrix_pow_mul_adjBasisMatrix_mul_pow sc A _ _ i j a, Finset.sum_neg_distrib,
      mul_neg]
    congr 1
    rw [← Matrix.sum_apply, polyEvalMat_sum_adL_mul_pow, polyEvalMat_smul_rat, Matrix.smul_apply,
      smul_eq_mul, Rat.cast_mul, ← universalSeriesCoeff_eq_ratCast (p' + 1),
      ← universalRhoCoeff_eq_ratCast v]

private lemma secondMaster_degree_match (sc : LieStructureConstants d) (A : Fin d → ℝ)
    (a i j : Fin d) (N : ℕ) :
    (∑ l : Fin d, ∑ uv ∈ Finset.antidiagonal N,
      (universalSeriesCoeff uv.1 * ((adjMatrix sc A) ^ uv.1) j l *
          (universalRhoCoeff uv.2 * partialDeriv l (fun A' ↦ ((adjMatrix sc A') ^ uv.2) i a) A) +
        universalRhoCoeff uv.2 * ((adjMatrix sc A) ^ uv.2) l a *
          (universalSeriesCoeff uv.1 *
            partialDeriv i (fun A' ↦ ((adjMatrix sc A') ^ uv.1) j l) A))) = 0 := by
  have hadd_term (uv : ℕ × ℕ) :
      (∑ l : Fin d,
        (universalSeriesCoeff uv.1 * ((adjMatrix sc A) ^ uv.1) j l *
            (universalRhoCoeff uv.2 * partialDeriv l (fun A' ↦ ((adjMatrix sc A') ^ uv.2) i a) A) +
          universalRhoCoeff uv.2 * ((adjMatrix sc A) ^ uv.2) l a *
            (universalSeriesCoeff uv.1 *
              partialDeriv i (fun A' ↦ ((adjMatrix sc A') ^ uv.1) j l) A))) =
        (if uv.2 = 0 then (0 : ℝ) else
          polyEvalMat (adjMatrix sc A) (adjBasisMatrix sc j)
            (algebraMap ℚ (MvPolynomial (Fin 2) ℚ)
                (bernoulli' uv.1 / (uv.1 ! : ℚ) * (1 / ((uv.2 + 1)! : ℚ))) *
              (polyY ^ uv.1 * homogSumPoly polyX1 polyX0 uv.2)) i a) -
        (if uv.1 = 0 then (0 : ℝ) else
          polyEvalMat (adjMatrix sc A) (adjBasisMatrix sc j)
            (algebraMap ℚ (MvPolynomial (Fin 2) ℚ)
                (bernoulli' uv.1 / (uv.1 ! : ℚ) * (1 / ((uv.2 + 1)! : ℚ))) *
              (homogSumPoly polyX1 polyY uv.1 * polyX1 ^ uv.2)) i a) := by
    rw [Finset.sum_add_distrib, secondMaster_term1 sc A a i j uv.1 uv.2,
      secondMaster_term2 sc A a i j uv.1 uv.2, ← sub_eq_add_neg]
  rw [Finset.sum_comm]
  simp_rw [hadd_term, Finset.sum_sub_distrib]
  have hs1 :
      (∑ uv ∈ Finset.antidiagonal N,
        if uv.2 = 0 then (0 : ℝ)
        else
          polyEvalMat (adjMatrix sc A) (adjBasisMatrix sc j)
            (algebraMap ℚ (MvPolynomial (Fin 2) ℚ)
                (bernoulli' uv.1 / (uv.1 ! : ℚ) * (1 / ((uv.2 + 1)! : ℚ))) *
              (polyY ^ uv.1 * homogSumPoly polyX1 polyX0 uv.2)) i a) =
      polyEvalMat (adjMatrix sc A) (adjBasisMatrix sc j)
        (∑ uv ∈ Finset.antidiagonal N,
          if uv.2 = 0 then (0 : MvPolynomial (Fin 2) ℚ)
          else
            algebraMap ℚ (MvPolynomial (Fin 2) ℚ)
                (bernoulli' uv.1 / (uv.1 ! : ℚ) * (1 / ((uv.2 + 1)! : ℚ))) *
              (polyY ^ uv.1 * homogSumPoly polyX1 polyX0 uv.2)) i a := by
    rw [map_sum, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun uv _ ↦ ?_
    by_cases hv : uv.2 = 0 <;> simp [hv]
  have hs2 :
      (∑ uv ∈ Finset.antidiagonal N,
        if uv.1 = 0 then (0 : ℝ)
        else
          polyEvalMat (adjMatrix sc A) (adjBasisMatrix sc j)
            (algebraMap ℚ (MvPolynomial (Fin 2) ℚ)
                (bernoulli' uv.1 / (uv.1 ! : ℚ) * (1 / ((uv.2 + 1)! : ℚ))) *
              (homogSumPoly polyX1 polyY uv.1 * polyX1 ^ uv.2)) i a) =
      polyEvalMat (adjMatrix sc A) (adjBasisMatrix sc j)
        (∑ mv ∈ Finset.antidiagonal N,
          if mv.1 = 0 then (0 : MvPolynomial (Fin 2) ℚ)
          else
            algebraMap ℚ (MvPolynomial (Fin 2) ℚ)
                (bernoulli' mv.1 / (mv.1 ! : ℚ) * (1 / ((mv.2 + 1)! : ℚ))) *
              (homogSumPoly polyX1 polyY mv.1 * polyX1 ^ mv.2)) i a := by
    rw [map_sum, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun mv _ ↦ ?_
    by_cases hm : mv.1 = 0 <;> simp [hm]
  rw [hs1, hs2, ← Matrix.sub_apply, ← map_sub, secondMaster_poly_identity]
  simp

private lemma cauchy_prod_row_summable (f g : ℕ → ℝ)
    (hf : Summable fun n ↦ ‖f n‖) (hg : Summable fun n ↦ ‖g n‖) :
    Summable fun N : ℕ ↦ ∑ uv ∈ Finset.antidiagonal N, f uv.1 * g uv.2 := by
  have hs := summable_norm_sum_mul_antidiagonal_of_summable_norm hf hg
  exact Summable.of_norm_bounded hs fun N ↦ le_rfl

private noncomputable def fmProdTerm (sc : LieStructureConstants d) (A : Fin d → ℝ)
    (j k l i : Fin d) (uv : ℕ × ℕ) : ℝ :=
  universalSeriesCoeff uv.1 * ((adjMatrix sc A) ^ uv.1) j i *
    (universalSeriesCoeff uv.2 *
      partialDeriv i (fun A' ↦ ((adjMatrix sc A') ^ uv.2) k l) A)

private noncomputable def smProdTerm1 (sc : LieStructureConstants d) (A : Fin d → ℝ)
    (a i j l : Fin d) (uv : ℕ × ℕ) : ℝ :=
  universalSeriesCoeff uv.1 * ((adjMatrix sc A) ^ uv.1) j l *
    (universalRhoCoeff uv.2 *
      partialDeriv l (fun A' ↦ ((adjMatrix sc A') ^ uv.2) i a) A)

private noncomputable def smProdTerm2 (sc : LieStructureConstants d) (A : Fin d → ℝ)
    (a i j l : Fin d) (uv : ℕ × ℕ) : ℝ :=
  universalRhoCoeff uv.2 * ((adjMatrix sc A) ^ uv.2) l a *
    (universalSeriesCoeff uv.1 *
      partialDeriv i (fun A' ↦ ((adjMatrix sc A') ^ uv.1) j l) A)

private lemma firstMaster_degree_match_split (sc : LieStructureConstants d) (A : Fin d → ℝ)
    (j k l : Fin d) (N : ℕ) :
    (∑ i : Fin d, ∑ uv ∈ Finset.antidiagonal N, fmProdTerm sc A j k l i uv) -
    (∑ i : Fin d, ∑ uv ∈ Finset.antidiagonal N, fmProdTerm sc A k j l i uv) =
      match N with
      | 0 => 0
      | m + 1 =>
        ∑ i : Fin d, (universalSeriesCoeff m * ((adjMatrix sc A) ^ m) i l) * sc.f j k i := by
  simp only [fmProdTerm]
  rw [← Finset.sum_sub_distrib]
  have hsub_in (i : Fin d) :
      (∑ uv ∈ Finset.antidiagonal N,
        universalSeriesCoeff uv.1 * ((adjMatrix sc A) ^ uv.1) j i *
          (universalSeriesCoeff uv.2 *
            partialDeriv i (fun A' ↦ ((adjMatrix sc A') ^ uv.2) k l) A)) -
      (∑ uv ∈ Finset.antidiagonal N,
        universalSeriesCoeff uv.1 * ((adjMatrix sc A) ^ uv.1) k i *
          (universalSeriesCoeff uv.2 *
            partialDeriv i (fun A' ↦ ((adjMatrix sc A') ^ uv.2) j l) A)) =
      ∑ uv ∈ Finset.antidiagonal N,
        (universalSeriesCoeff uv.1 * ((adjMatrix sc A) ^ uv.1) j i *
            (universalSeriesCoeff uv.2 *
              partialDeriv i (fun A' ↦ ((adjMatrix sc A') ^ uv.2) k l) A) -
          universalSeriesCoeff uv.1 * ((adjMatrix sc A) ^ uv.1) k i *
            (universalSeriesCoeff uv.2 *
              partialDeriv i (fun A' ↦ ((adjMatrix sc A') ^ uv.2) j l) A)) :=
    (Finset.sum_sub_distrib _ _).symm
  simp_rw [hsub_in]
  exact firstMaster_degree_match sc A j k l N

private lemma secondMaster_degree_match_split (sc : LieStructureConstants d) (A : Fin d → ℝ)
    (a i j : Fin d) (N : ℕ) :
    (∑ l : Fin d, ∑ uv ∈ Finset.antidiagonal N, smProdTerm1 sc A a i j l uv) +
    (∑ l : Fin d, ∑ uv ∈ Finset.antidiagonal N, smProdTerm2 sc A a i j l uv) = 0 := by
  simp only [smProdTerm1, smProdTerm2]
  rw [← Finset.sum_add_distrib]
  have hadd_in (l : Fin d) :
      (∑ uv ∈ Finset.antidiagonal N,
        universalSeriesCoeff uv.1 * ((adjMatrix sc A) ^ uv.1) j l *
          (universalRhoCoeff uv.2 *
            partialDeriv l (fun A' ↦ ((adjMatrix sc A') ^ uv.2) i a) A)) +
      (∑ uv ∈ Finset.antidiagonal N,
        universalRhoCoeff uv.2 * ((adjMatrix sc A) ^ uv.2) l a *
          (universalSeriesCoeff uv.1 *
            partialDeriv i (fun A' ↦ ((adjMatrix sc A') ^ uv.1) j l) A)) =
      ∑ uv ∈ Finset.antidiagonal N,
        (universalSeriesCoeff uv.1 * ((adjMatrix sc A) ^ uv.1) j l *
            (universalRhoCoeff uv.2 *
              partialDeriv l (fun A' ↦ ((adjMatrix sc A') ^ uv.2) i a) A) +
          universalRhoCoeff uv.2 * ((adjMatrix sc A) ^ uv.2) l a *
            (universalSeriesCoeff uv.1 *
              partialDeriv i (fun A' ↦ ((adjMatrix sc A') ^ uv.1) j l) A)) :=
    Finset.sum_add_distrib.symm
  simp_rw [hadd_in]
  exact secondMaster_degree_match sc A a i j N

/-- The universal matrix function `universalGamma sc` satisfies the first master equation
(1.12) on `universalDomain sc` ($\|\mathrm{i}\hat{A}\|_\infty < 2\pi$). -/
theorem firstMasterEquationOn_universal (sc : LieStructureConstants d) :
    FirstMasterEquationOn sc (universalDomain sc) (universalGamma sc) := by
  rw [firstMasterEquationOn_iff]
  intro A hA j k l
  have hs_gam : ∀ r s : Fin d, Summable fun n : ℕ ↦ ‖universalGammaTerm sc n A r s‖ :=
    fun r s ↦ summable_norm_universalGammaTerm hA r s
  have hs_dgam :
      ∀ i r s : Fin d,
        Summable fun n : ℕ ↦
          ‖universalSeriesCoeff n * partialDeriv i (fun A' ↦ ((adjMatrix sc A') ^ n) r s) A‖ :=
    fun i r s ↦ summable_norm_partialDeriv_universalGamma_entry sc hA i r s
  have hrow :
      ∀ j' k' i : Fin d,
        universalGamma sc A j' i * partialDeriv i (fun A' ↦ universalGamma sc A' k' l) A =
          ∑' N : ℕ, ∑ uv ∈ Finset.antidiagonal N, fmProdTerm sc A j' k' l i uv := by
    intro j' k' i
    rw [universalGamma_apply, partialDeriv_universalGamma sc hA]
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (hs_gam j' i) (hs_dgam i k' l)]
    simp only [universalGammaTerm_apply, fmProdTerm]
  have hs_gam' :
      ∀ r s : Fin d,
        Summable fun n : ℕ ↦ ‖universalSeriesCoeff n * ((adjMatrix sc A) ^ n) r s‖ :=
    fun r s ↦ (hs_gam r s).congr fun n ↦ by simp [universalGammaTerm_apply]
  have ha :
      ∀ j' k' i : Fin d,
        Summable fun N : ℕ ↦ ∑ uv ∈ Finset.antidiagonal N, fmProdTerm sc A j' k' l i uv := by
    intro j' k' i
    have hs := cauchy_prod_row_summable
      (fun n ↦ universalSeriesCoeff n * ((adjMatrix sc A) ^ n) j' i)
      (fun n ↦ universalSeriesCoeff n *
        partialDeriv i (fun A' ↦ ((adjMatrix sc A') ^ n) k' l) A)
      (hs_gam' j' i) (hs_dgam i k' l)
    exact hs.congr fun N ↦ Finset.sum_congr rfl fun uv _ ↦ (by simp only [fmProdTerm])
  have hsum1 :
      (∑ i : Fin d,
        universalGamma sc A j i * partialDeriv i (fun A' ↦ universalGamma sc A' k l) A) =
        ∑' N : ℕ, ∑ i : Fin d, ∑ uv ∈ Finset.antidiagonal N, fmProdTerm sc A j k l i uv :=
    (Finset.sum_congr rfl fun i _ ↦ hrow j k i).trans
      (Summable.tsum_finsetSum fun i _ ↦ ha j k i).symm
  have hsum2 :
      (∑ i : Fin d,
        universalGamma sc A k i * partialDeriv i (fun A' ↦ universalGamma sc A' j l) A) =
        ∑' N : ℕ, ∑ i : Fin d, ∑ uv ∈ Finset.antidiagonal N, fmProdTerm sc A k j l i uv :=
    (Finset.sum_congr rfl fun i _ ↦ hrow k j i).trans
      (Summable.tsum_finsetSum fun i _ ↦ ha k j i).symm
  have hs_rhs :
      Summable fun m : ℕ ↦
        ∑ i : Fin d, (universalSeriesCoeff m * ((adjMatrix sc A) ^ m) i l) * sc.f j k i :=
    summable_sum fun i _ ↦
      ((summable_universalGammaTerm hA i l).congr fun m ↦ by
        simp [universalGammaTerm_apply]).mul_right (sc.f j k i)
  have hshift :
      (∑' N : ℕ,
        match N with
        | 0 => (0 : ℝ)
        | m + 1 =>
          ∑ i : Fin d, (universalSeriesCoeff m * ((adjMatrix sc A) ^ m) i l) * sc.f j k i) =
      ∑' m : ℕ,
        ∑ i : Fin d, (universalSeriesCoeff m * ((adjMatrix sc A) ^ m) i l) * sc.f j k i := by
    have h0 :
        Summable fun N : ℕ ↦
          match N with
          | 0 => (0 : ℝ)
          | m + 1 =>
            ∑ i : Fin d, (universalSeriesCoeff m * ((adjMatrix sc A) ^ m) i l) * sc.f j k i :=
      (summable_nat_add_iff 1).mp hs_rhs
    rw [Summable.tsum_eq_zero_add h0, zero_add]
  calc
    (∑ i : Fin d,
        (universalGamma sc A j i * partialDeriv i (fun A' ↦ universalGamma sc A' k l) A -
          universalGamma sc A k i * partialDeriv i (fun A' ↦ universalGamma sc A' j l) A))
      = (∑ i : Fin d,
            universalGamma sc A j i * partialDeriv i (fun A' ↦ universalGamma sc A' k l) A) -
          (∑ i : Fin d,
            universalGamma sc A k i * partialDeriv i (fun A' ↦ universalGamma sc A' j l) A) :=
          Finset.sum_sub_distrib _ _
    _ = (∑' N : ℕ, ∑ i : Fin d, ∑ uv ∈ Finset.antidiagonal N, fmProdTerm sc A j k l i uv) -
          (∑' N : ℕ, ∑ i : Fin d, ∑ uv ∈ Finset.antidiagonal N, fmProdTerm sc A k j l i uv) := by
          rw [hsum1, hsum2]
    _ = ∑' N : ℕ,
          ((∑ i : Fin d, ∑ uv ∈ Finset.antidiagonal N, fmProdTerm sc A j k l i uv) -
            (∑ i : Fin d, ∑ uv ∈ Finset.antidiagonal N, fmProdTerm sc A k j l i uv)) :=
          (Summable.tsum_sub (summable_sum fun i _ ↦ ha j k i)
            (summable_sum fun i _ ↦ ha k j i)).symm
    _ = ∑' N : ℕ,
          match N with
          | 0 => (0 : ℝ)
          | m + 1 =>
            ∑ i : Fin d, (universalSeriesCoeff m * ((adjMatrix sc A) ^ m) i l) * sc.f j k i :=
          tsum_congr fun N ↦ firstMaster_degree_match_split sc A j k l N
    _ = ∑' m : ℕ,
          ∑ i : Fin d, (universalSeriesCoeff m * ((adjMatrix sc A) ^ m) i l) * sc.f j k i := hshift
    _ = ∑ i : Fin d,
          ∑' m : ℕ, (universalSeriesCoeff m * ((adjMatrix sc A) ^ m) i l) * sc.f j k i :=
          Summable.tsum_finsetSum fun i _ ↦
            ((summable_universalGammaTerm hA i l).congr fun m ↦ by
              simp [universalGammaTerm_apply]).mul_right (sc.f j k i)
    _ = ∑ i : Fin d, universalGamma sc A i l * sc.f j k i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [tsum_mul_right, universalGamma_apply]
          simp only [universalGammaTerm_apply]

/-- The universal pair `(universalGamma sc, universalRho sc)` satisfies the second master equation
(1.12) on `universalDomain sc` ($\|\mathrm{i}\hat{A}\|_\infty < 2\pi$). -/
theorem secondMasterEquationOn_universal (sc : LieStructureConstants d) :
    SecondMasterEquationOn (universalDomain sc) (universalGamma sc) (universalRho sc) := by
  rw [secondMasterEquationOn_iff]
  intro A hA a i j
  have hs_gam : ∀ r s : Fin d, Summable fun n : ℕ ↦ ‖universalGammaTerm sc n A r s‖ :=
    fun r s ↦ summable_norm_universalGammaTerm hA r s
  have hs_drho :
      ∀ l r s : Fin d,
        Summable fun n : ℕ ↦
          ‖universalRhoCoeff n * partialDeriv l (fun A' ↦ ((adjMatrix sc A') ^ n) r s) A‖ :=
    fun l r s ↦ summable_norm_partialDeriv_universalRho_entry sc A l r s
  have hs_rho : ∀ r s : Fin d, Summable fun n : ℕ ↦ ‖universalRhoTerm sc n A r s‖ :=
    fun r s ↦ summable_norm_universalRhoTerm sc A r s
  have hs_dgam :
      ∀ l r s : Fin d,
        Summable fun n : ℕ ↦
          ‖universalSeriesCoeff n * partialDeriv l (fun A' ↦ ((adjMatrix sc A') ^ n) r s) A‖ :=
    fun l r s ↦ summable_norm_partialDeriv_universalGamma_entry sc hA l r s
  have hrow1 :
      ∀ l : Fin d,
        universalGamma sc A j l * partialDeriv l (fun A' ↦ universalRho sc A' i a) A =
          ∑' N : ℕ, ∑ uv ∈ Finset.antidiagonal N, smProdTerm1 sc A a i j l uv := by
    intro l
    rw [universalGamma_apply, partialDeriv_universalRho sc A]
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (hs_gam j l) (hs_drho l i a)]
    simp only [universalGammaTerm_apply, smProdTerm1]
  have hrow2 :
      ∀ l : Fin d,
        universalRho sc A l a * partialDeriv i (fun A' ↦ universalGamma sc A' j l) A =
          ∑' N : ℕ, ∑ uv ∈ Finset.antidiagonal N, smProdTerm2 sc A a i j l uv := by
    intro l
    rw [universalRho_apply, partialDeriv_universalGamma sc hA, mul_comm]
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (hs_dgam i j l) (hs_rho l a)]
    refine tsum_congr fun N ↦ Finset.sum_congr rfl fun uv _ ↦ ?_
    simp only [universalRhoTerm_apply, smProdTerm2]
    ring
  have hs_gam' :
      ∀ r s : Fin d,
        Summable fun n : ℕ ↦ ‖universalSeriesCoeff n * ((adjMatrix sc A) ^ n) r s‖ :=
    fun r s ↦ (hs_gam r s).congr fun n ↦ by simp [universalGammaTerm_apply]
  have hs_rho' :
      ∀ r s : Fin d,
        Summable fun n : ℕ ↦ ‖universalRhoCoeff n * ((adjMatrix sc A) ^ n) r s‖ :=
    fun r s ↦ (hs_rho r s).congr fun n ↦ by simp [universalRhoTerm_apply]
  have ha1 :
      ∀ l : Fin d,
        Summable fun N : ℕ ↦ ∑ uv ∈ Finset.antidiagonal N, smProdTerm1 sc A a i j l uv := by
    intro l
    have hs := cauchy_prod_row_summable
      (fun n ↦ universalSeriesCoeff n * ((adjMatrix sc A) ^ n) j l)
      (fun n ↦ universalRhoCoeff n *
        partialDeriv l (fun A' ↦ ((adjMatrix sc A') ^ n) i a) A)
      (hs_gam' j l) (hs_drho l i a)
    exact hs.congr fun N ↦ Finset.sum_congr rfl fun uv _ ↦ (by simp only [smProdTerm1])
  have ha2 :
      ∀ l : Fin d,
        Summable fun N : ℕ ↦ ∑ uv ∈ Finset.antidiagonal N, smProdTerm2 sc A a i j l uv := by
    intro l
    have hs := cauchy_prod_row_summable
      (fun n ↦ universalSeriesCoeff n *
        partialDeriv i (fun A' ↦ ((adjMatrix sc A') ^ n) j l) A)
      (fun n ↦ universalRhoCoeff n * ((adjMatrix sc A) ^ n) l a)
      (hs_dgam i j l) (hs_rho' l a)
    refine hs.congr fun N ↦ Finset.sum_congr rfl fun uv _ ↦ ?_
    simp only [smProdTerm2]
    ring
  have hsum1 :
      (∑ l : Fin d,
        universalGamma sc A j l * partialDeriv l (fun A' ↦ universalRho sc A' i a) A) =
        ∑' N : ℕ, ∑ l : Fin d, ∑ uv ∈ Finset.antidiagonal N, smProdTerm1 sc A a i j l uv :=
    (Finset.sum_congr rfl fun l _ ↦ hrow1 l).trans
      (Summable.tsum_finsetSum fun l _ ↦ ha1 l).symm
  have hsum2 :
      (∑ l : Fin d,
        universalRho sc A l a * partialDeriv i (fun A' ↦ universalGamma sc A' j l) A) =
        ∑' N : ℕ, ∑ l : Fin d, ∑ uv ∈ Finset.antidiagonal N, smProdTerm2 sc A a i j l uv :=
    (Finset.sum_congr rfl fun l _ ↦ hrow2 l).trans
      (Summable.tsum_finsetSum fun l _ ↦ ha2 l).symm
  calc
    (∑ l : Fin d,
        (universalGamma sc A j l * partialDeriv l (fun A' ↦ universalRho sc A' i a) A +
          universalRho sc A l a * partialDeriv i (fun A' ↦ universalGamma sc A' j l) A))
      = (∑ l : Fin d,
            universalGamma sc A j l * partialDeriv l (fun A' ↦ universalRho sc A' i a) A) +
          (∑ l : Fin d,
            universalRho sc A l a * partialDeriv i (fun A' ↦ universalGamma sc A' j l) A) :=
          Finset.sum_add_distrib
    _ = (∑' N : ℕ, ∑ l : Fin d, ∑ uv ∈ Finset.antidiagonal N, smProdTerm1 sc A a i j l uv) +
          (∑' N : ℕ, ∑ l : Fin d, ∑ uv ∈ Finset.antidiagonal N, smProdTerm2 sc A a i j l uv) := by
          rw [hsum1, hsum2]
    _ = ∑' N : ℕ,
          ((∑ l : Fin d, ∑ uv ∈ Finset.antidiagonal N, smProdTerm1 sc A a i j l uv) +
            (∑ l : Fin d, ∑ uv ∈ Finset.antidiagonal N, smProdTerm2 sc A a i j l uv)) :=
          (Summable.tsum_add (summable_sum fun l _ ↦ ha1 l)
            (summable_sum fun l _ ↦ ha2 l)).symm
    _ = ∑' _ : ℕ, (0 : ℝ) := tsum_congr fun N ↦ secondMaster_degree_match_split sc A a i j N
    _ = 0 := tsum_zero

/-- The universal pair `(universalGamma sc, universalRho sc)` solves both master equations
(1.12) on `universalDomain sc` ($\|\mathrm{i}\hat{A}\|_\infty < 2\pi$). -/
theorem masterEquationsOn_universal (sc : LieStructureConstants d) :
    MasterEquationsOn sc (universalDomain sc) (universalGamma sc) (universalRho sc) :=
  (masterEquationsOn_iff sc (universalDomain sc) (universalGamma sc) (universalRho sc)).mpr
    ⟨firstMasterEquationOn_universal sc, secondMasterEquationOn_universal sc⟩

/-- Counterexample demonstrating the sign discrepancy in Eq. (1.16) (`bernoulli` with
$B_1^- = -1/2$ vs `bernoulli'` with $B_1^+ = +1/2$; see `README.md` `## Formalization Notes`):
for any non-abelian Lie structure constants `sc` (`∃ j k l, sc.f j k l ≠ 0`) and any domain `U`
containing `0` (in particular `universalDomain sc`), `universalGammaPrinted sc` does not satisfy
the first master equation at `A = 0`. -/
theorem not_firstMasterEquationOn_universalPrinted {sc : LieStructureConstants d}
    {U : Set (Fin d → ℝ)} (h0 : (0 : Fin d → ℝ) ∈ U)
    (hne : ∃ j k l : Fin d, sc.f j k l ≠ 0) :
    ¬ FirstMasterEquationOn sc U (universalGammaPrinted sc) := by
  intro hfirst
  rw [firstMasterEquationOn_iff] at hfirst
  obtain ⟨j, k, l, hjk⟩ := hne
  have h := hfirst 0 h0 j k l
  have hderiv :
      ∀ i r s : Fin d,
        partialDeriv i (fun A' ↦ universalGammaPrinted sc A' r s) 0 =
          -(1 / 2 : ℝ) * sc.f i r s := by
    intro i r s
    rw [partialDeriv_universalGammaPrinted sc (zero_mem_universalDomain sc) i r s]
    have hterm :
        (fun n : ℕ ↦
          universalSeriesCoeffPrinted n *
            partialDeriv i (fun A' ↦ ((adjMatrix sc A') ^ n) r s) 0) =
        fun n ↦ if n = 1 then -(1 / 2 : ℝ) * sc.f i r s else 0 := by
      ext n
      rw [partialDeriv_adjMatrix_pow_entry]
      rcases n with _ | _ | m
      · simp
      · simp only [↓reduceIte, universalSeriesCoeffPrinted_one, Nat.zero_add, Finset.range_one,
          Finset.sum_singleton, pow_zero, Matrix.one_mul, Nat.sub_self, Matrix.mul_one,
          adjBasisMatrix_apply]
        ring
      · dsimp only
        have hzero :
            (∑ p ∈ Finset.range (m + 2),
              ((adjMatrix sc 0) ^ p * adjBasisMatrix sc i *
                (adjMatrix sc 0) ^ (m + 1 - p)) r s) = 0 := by
          rw [adjMatrix_zero]
          refine Finset.sum_eq_zero fun p hp ↦ ?_
          have hp_lt : p ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
          rcases p with _ | p
          · have hsub : m + 1 - 0 = m + 1 := by omega
            rw [hsub, zero_pow (Nat.succ_ne_zero m), Matrix.mul_zero, Matrix.zero_apply]
          · rw [zero_pow (Nat.succ_ne_zero p), Matrix.zero_mul, Matrix.zero_mul,
              Matrix.zero_apply]
        rw [hzero, mul_zero]
        simp
    rw [hterm, tsum_ite_eq]
  simp_rw [universalGammaPrinted_zero, hderiv, Matrix.one_apply] at h
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
  rw [sc.skew k j l] at h
  exact hjk (by linarith)

/-- Global form of `not_firstMasterEquationOn_universalPrinted`: `universalGammaPrinted sc` fails
`FirstMasterEquation sc` for every non-abelian Lie algebra. -/
theorem not_firstMasterEquation_universalPrinted {sc : LieStructureConstants d}
    (hne : ∃ j k l : Fin d, sc.f j k l ≠ 0) :
    ¬ FirstMasterEquation sc (universalGammaPrinted sc) := by
  rw [← firstMasterEquationOn_univ_iff]
  exact not_firstMasterEquationOn_universalPrinted (Set.mem_univ 0) hne

end UniversalMasterEquations

end Papers.arxiv_2304_04857
