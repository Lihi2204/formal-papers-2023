module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bart Jacobs, Dario Stein, "Overdrawing Urns
   using Categories of Signed Probabilities", arXiv:2312.12453,
   https://arxiv.org/abs/2312.12453, DOI: https://doi.org/10.4204/EPTCS.397.11. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_12453.SignedHypergeometric
public import PaperLib.Analysis.Polynomial.DualBernstein.DualBasis
public import PaperLib.Analysis.MvPolynomial.DualMultinomial.DualBasis

import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.Polynomial

/-!
# The Bivariate Case, Dual Bernstein Polynomials, and Explicit Overdrawing Examples

Formalizes Appendix C (`BivariateAppendix`, `Figures/bernstein.pdf`, `Figures/dual.pdf`) of Bart
Jacobs and Dario Stein, *Overdrawing Urns using Categories of Signed Probabilities*
(`arXiv:2312.12453`, EPTCS 397, 2023, pp. 172–189), under standard Lean axioms.

Develops the canonical two-color identifications `StdSimplex ℝ (Fin 2) ≃ [0, 1]` and
`MltK (Fin 2) K ≃ Fin (K + 1)`, defines the binomial channel `binomialDst` (`bn[K]`) and proves
its commuting square with `multinomialDst`, connects Bernstein polynomials, the change-of-basis
matrix `B = Polynomial.bernsteinMatrix K`, and the Hilbert matrix
`S = Matrix.hilbertMatrix ℝ (K + 1)` to Jüttler's dual Bernstein basis via `(B * S)⁻¹`, proves a
degree-2 counterexample showing that the paper's `(Bᵀ * S)⁻¹` fails biorthogonality in both
columns and rows, witnesses negative values and sign changes of the degree-4 dual Bernstein basis
matching `Figures/dual.pdf`, defines the bivariate signed hypergeometric channel
`bivariateSgnHypergeometric` (`bshg[L, K]`) via `BivariateEqn` and proves its commuting square
with `signedHypergeometricDst 2 K`, and verifies the exact rational overdrawing distributions
`bshg[3, 4](2)` and `bshg[3, 5](2)`.

## Main declarations

* `Papers.arxiv_2312_12453.dstTwoEquivUnitInterval`,
  `Papers.arxiv_2312_12453.mltTwoEquivFin`,
  `Papers.arxiv_2312_12453.mltKEquivPiAntidiag_mltTwoEquivFin_symm`.
* `Papers.arxiv_2312_12453.binomialDst`,
  `Papers.arxiv_2312_12453.multinomialDst_finTwo_map_mltTwoEquivFin`,
  `Papers.arxiv_2312_12453.multinomialDst_map_mltTwoEquivFin_eq_binomialDst`.
* `Papers.arxiv_2312_12453.bernsteinPolynomial_eval_eq_sum`,
  `Papers.arxiv_2312_12453.bernsteinMatrix_entry_sub`,
  `Papers.arxiv_2312_12453.hilbertMatrix_entry_eq_integral`,
  `Papers.arxiv_2312_12453.dualBernsteinPoly_monomial_formula`,
  `Papers.arxiv_2312_12453.dualBernsteinPoly_monomial_formula_row`,
  `Papers.arxiv_2312_12453.bernsteinMatrix_mul_hilbertMatrix_mul_inv`,
  `Papers.arxiv_2312_12453.dualBernsteinPoly_two_eval`,
  `Papers.arxiv_2312_12453.bernsteinMatrix_mul_hilbert_mul_transpose_inv_ne_one`,
  `Papers.arxiv_2312_12453.bernsteinMatrix_mul_hilbert_mul_transpose_inv_transpose_ne_one`,
  `Papers.arxiv_2312_12453.dualBernsteinPoly_four_one_eq`.
* `Papers.arxiv_2312_12453.bivariateSgnHypergeometricWeight`,
  `Papers.arxiv_2312_12453.bivariateSgnHypergeometric`,
  `Papers.arxiv_2312_12453.dualDirichletDensity_fin_two`,
  `Papers.arxiv_2312_12453.signedHypergeometricDst_finTwo_map_mltTwoEquivFin`.
* `Papers.arxiv_2312_12453.bivariateSgnHypergeometric_three_four_two_apply`,
  `Papers.arxiv_2312_12453.bivariateSgnHypergeometric_three_five_two_apply`.

## Source correspondence

From `act_main.tex` (`arXiv:2312.12453`, Appendix C):
* Canonical identifications & binomial square (L2470–2488): `dstTwoEquivUnitInterval`,
  `mltTwoEquivFin`, `binomialDst`, `multinomialDst_finTwo_map_mltTwoEquivFin`.
* Bernstein expansion, `B`, `S`, and dual basis (L2490–2545, `Figures/bernstein.pdf`,
  `Figures/dual.pdf`): `bernsteinPolynomial_eval_eq_sum`, `bernsteinMatrix_entry_sub`,
  `hilbertMatrix_entry_eq_integral`, `dualBernsteinPoly_monomial_formula`,
  `dualBernsteinPoly_monomial_formula_row`, `bernsteinMatrix_mul_hilbertMatrix_mul_inv`,
  `dualBernsteinPoly_four_one_eq`.
* Bivariate signed hypergeometric (Eq. (13), L2546–2590):
  `bivariateSgnHypergeometric`, `signedHypergeometricDst_finTwo_map_mltTwoEquivFin`.
* Concrete examples (Example 6, L2591–2617): `bivariateSgnHypergeometric_three_four_two_apply`,
  `bivariateSgnHypergeometric_three_five_two_apply`.

## Formalization Notes

* `act_main.tex:2541` (`arXiv:2312.12453`): The text states that the dual basis of the Bernstein
  polynomials is given by `(Bᵀ · S)⁻¹`, where row `i` of `B` holds the monomial coefficients of
  `b_i` (`act_main.tex:2517`). In fact, `∫_0^1 b_i(r) r^j dr = (B · S)_{i, j}`, so the dual basis
  monomial coefficients appear in the columns of `(B · S)⁻¹`
  (`dualBernsteinPoly_monomial_formula`, backed by `Polynomial.dualBernsteinPoly_eq_sum_inv_mul`),
  or equivalently in the rows of `(S · Bᵀ)⁻¹ = ((B · S)⁻¹)ᵀ`
  (`dualBernsteinPoly_monomial_formula_row`), not `(Bᵀ · S)⁻¹`. For `K = 2`, neither the
  columns nor the rows of `(Bᵀ · S)⁻¹` satisfy biorthogonality against `b_i`: both
  `(B · S) · (Bᵀ · S)⁻¹ ≠ 1` (with `(0, 0)` entry `0 ≠ 1`) and `(B · S) · ((Bᵀ · S)⁻¹)ᵀ ≠ 1`
  (with `(0, 0)` entry `3 ≠ 1`). Proved in
  `bernsteinMatrix_mul_hilbert_mul_transpose_inv_ne_one`,
  `bernsteinMatrix_mul_hilbert_mul_transpose_inv_transpose_ne_one`, and
  `integral_Icc_bernstein_two_transpose_inv_ne_one`.
-/

public section

noncomputable section

open Convexity Finset MeasureTheory MvPolynomial ProbabilityTheory Set
open Convexity.StdSimplex
  (toSignedDist_apply toSignedDist_injective toSignedDist_join
    toSignedDist_map toSignedDist_single)
open scoped BigOperators Nat Matrix

namespace Papers.arxiv_2312_12453

/-! ### Canonical identifications for `n = 2` (`BivariateAppendix`, L2470–2480) -/

section BivariateIdentifications

/-- Canonical bijection `D(Fin 2) ≃ [0, 1]` sending `ω` to `ω(0)` and `r` to `r|0⟩ + (1-r)|1⟩`. -/
def dstTwoEquivUnitInterval : StdSimplex ℝ (Fin 2) ≃ {r : ℝ // r ∈ Set.Icc (0 : ℝ) 1} where
  toFun ω :=
    ⟨ω.weights 0, ω.nonneg 0, by
      have h0 : 0 ≤ ω.weights 0 := ω.nonneg 0
      have h1 : 0 ≤ ω.weights 1 := ω.nonneg 1
      have htot : ω.weights 0 + ω.weights 1 = 1 := by
        have h := ω.total_of_fintype
        simp only [Fin.sum_univ_two] at h
        exact h
      linarith⟩
  invFun r :=
    { weights := Finsupp.equivFunOnFinite.symm ![r.1, 1 - r.1]
      nonneg := Fin.forall_fin_two.mpr ⟨by simpa using r.2.1, by simpa using sub_nonneg.mpr r.2.2⟩
      total := by
        rw [Finsupp.sum_fintype _ _ (by simp)]
        simp [Fin.sum_univ_two] }
  left_inv ω := by
    ext i
    have htot : ω.weights 0 + ω.weights 1 = 1 := by
      have h := ω.total_of_fintype
      simp only [Fin.sum_univ_two] at h
      exact h
    revert i
    refine Fin.forall_fin_two.mpr ⟨by simp, ?_⟩
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    linarith
  right_inv r := by
    ext
    simp

@[simp]
theorem dstTwoEquivUnitInterval_apply (ω : StdSimplex ℝ (Fin 2)) :
    (dstTwoEquivUnitInterval ω).1 = ω.weights 0 :=
  (rfl)

@[simp]
theorem dstTwoEquivUnitInterval_symm_weights (r : {r : ℝ // r ∈ Set.Icc (0 : ℝ) 1}) (x : Fin 2) :
    (dstTwoEquivUnitInterval.symm r).weights x = ![r.1, 1 - r.1] x := by
  simp [dstTwoEquivUnitInterval]

theorem dstTwoEquivUnitInterval_symm_weights_fun (r : {r : ℝ // r ∈ Set.Icc (0 : ℝ) 1}) :
    (dstTwoEquivUnitInterval.symm r).weights = Finsupp.equivFunOnFinite.symm ![r.1, 1 - r.1] :=
  (rfl)

/-- Canonical bijection `M[K](Fin 2) ≃ Fin (K + 1)` sending `m` to `m(0)` and `i` to
`i|0⟩ + (K - i)|1⟩`. -/
def mltTwoEquivFin (K : ℕ) : MltK (Fin 2) K ≃ Fin (K + 1) where
  toFun m :=
    ⟨m.1 0, by
      have hsum : m.1 0 + m.1 1 = K := by
        have h := m.2
        simp only [mltSize_eq_sum_fintype, Fin.sum_univ_two] at h
        exact h
      omega⟩
  invFun i :=
    ⟨Finsupp.equivFunOnFinite.symm ![(i : ℕ), K - i], by
      have hiK : (i : ℕ) ≤ K := Nat.lt_succ_iff.mp i.isLt
      rw [mltSize_eq_sum_fintype, Fin.sum_univ_two]
      simp [hiK]⟩
  left_inv m := by
    apply Subtype.ext
    ext x
    have hsum : m.1 0 + m.1 1 = K := by
      have h := m.2
      simp only [mltSize_eq_sum_fintype, Fin.sum_univ_two] at h
      exact h
    revert x
    refine Fin.forall_fin_two.mpr ⟨by simp, ?_⟩
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    omega
  right_inv i := Fin.ext rfl

@[simp]
theorem mltTwoEquivFin_apply (K : ℕ) (m : MltK (Fin 2) K) :
    (mltTwoEquivFin K m : ℕ) = m.1 0 :=
  (rfl)

@[simp]
theorem mltTwoEquivFin_symm_apply_zero (K : ℕ) (i : Fin (K + 1)) :
    ((mltTwoEquivFin K).symm i).1 0 = i := by
  simp [mltTwoEquivFin]

@[simp]
theorem mltTwoEquivFin_symm_apply_one (K : ℕ) (i : Fin (K + 1)) :
    ((mltTwoEquivFin K).symm i).1 1 = K - i := by
  simp [mltTwoEquivFin]

theorem mltTwoEquivFin_symm_eq_single (K : ℕ) (i : Fin (K + 1)) :
    ((mltTwoEquivFin K).symm i).1 =
      Finsupp.single 0 (i : ℕ) + Finsupp.single 1 (K - (i : ℕ)) := by
  ext x
  revert x
  refine Fin.forall_fin_two.mpr ⟨by simp, by simp⟩

private lemma mltCoeff_mltTwoEquivFin_symm (K : ℕ) (i : Fin (K + 1)) :
    mltCoeff ((mltTwoEquivFin K).symm i).1 = K.choose (i : ℕ) := by
  have hiK : (i : ℕ) ≤ K := Nat.lt_succ_iff.mp i.isLt
  have hfact : mltFact ((mltTwoEquivFin K).symm i).1 = (i : ℕ)! * (K - i)! := by
    rw [mltFact_eq_prod_fintype, Fin.prod_univ_two, mltTwoEquivFin_symm_apply_zero,
      mltTwoEquivFin_symm_apply_one]
  have h1 : mltCoeff ((mltTwoEquivFin K).symm i).1 * ((i : ℕ)! * (K - i)!) = K ! := by
    rw [← hfact, mltCoeff_mul_mltFact, ((mltTwoEquivFin K).symm i).2]
  have h2 : K.choose (i : ℕ) * ((i : ℕ)! * (K - i)!) = K ! := by
    rw [← Nat.mul_assoc]
    exact Nat.choose_mul_factorial_mul_factorial hiK
  exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
    (h1.trans h2.symm)

theorem mltKEquivPiAntidiag_mltTwoEquivFin_symm (K : ℕ) (i : Fin (K + 1)) :
    mltKEquivPiAntidiag (Fin 2) K ((mltTwoEquivFin K).symm i) = MvPolynomial.finTwoPair i := by
  let m : PiAntidiagIdx (Fin 2) K := mltKEquivPiAntidiag (Fin 2) K ((mltTwoEquivFin K).symm i)
  have h1 :
      simplexIntegral (Fin 2) (fun r ↦
        MvPolynomial.eval r (MvPolynomial.multinomialPoly (Fin 2) m.toFun) *
          MvPolynomial.eval r
            (MvPolynomial.dualMultinomialPoly (Fin 2) K (MvPolynomial.finTwoPair i))) =
        if m = MvPolynomial.finTwoPair i then 1 else 0 :=
    MvPolynomial.simplexIntegral_multinomialPoly_mul_dualMultinomialPoly (Fin 2) K m
      (MvPolynomial.finTwoPair i)
  have h2 :
      simplexIntegral (Fin 2) (fun r ↦
        MvPolynomial.eval r (MvPolynomial.multinomialPoly (Fin 2) m.toFun) *
          MvPolynomial.eval r
            (MvPolynomial.dualMultinomialPoly (Fin 2) K (MvPolynomial.finTwoPair i))) = 1 := by
    rw [simplexIntegral_fin_two]
    have hcongr : ∀ r : ℝ,
        MvPolynomial.eval ![r, 1 - r] (MvPolynomial.multinomialPoly (Fin 2) m.toFun) *
            MvPolynomial.eval ![r, 1 - r]
              (MvPolynomial.dualMultinomialPoly (Fin 2) K (MvPolynomial.finTwoPair i)) =
          (bernsteinPolynomial ℝ K i).eval r * (Polynomial.dualBernsteinPoly K i).eval r := by
      intro r
      rw [MvPolynomial.eval_dualMultinomialPoly_fin_two, MvPolynomial.eval_multinomialPoly]
      have hm_eq : m.toFun = fun x : Fin 2 ↦ ((mltTwoEquivFin K).symm i).1 x :=
        funext fun x ↦ mltKEquivPiAntidiag_apply K ((mltTwoEquivFin K).symm i) x
      rw [hm_eq, ← mltCoeff_cast_eq_multinomialCoeff, mltCoeff_mltTwoEquivFin_symm,
        Fin.prod_univ_two]
      dsimp only
      rw [mltTwoEquivFin_symm_apply_zero, mltTwoEquivFin_symm_apply_one, bernsteinPolynomial]
      simp [mul_assoc]
    rw [setIntegral_congr_fun measurableSet_Icc fun r _ ↦ hcongr r,
      Polynomial.integral_Icc_bernsteinPolynomial_mul_dualBernsteinPoly K i i, ite_eq_left rfl]
  rw [h2] at h1
  by_contra hne
  rw [ite_eq_right hne] at h1
  norm_num at h1

theorem mltTwoEquivFin_symm_eq_finTwoPair (K : ℕ) (i : Fin (K + 1)) :
    (mltTwoEquivFin K).symm i =
      (mltKEquivPiAntidiag (Fin 2) K).symm (MvPolynomial.finTwoPair i) := by
  rw [← mltKEquivPiAntidiag_mltTwoEquivFin_symm]
  exact ((mltKEquivPiAntidiag (Fin 2) K).left_inv _).symm

end BivariateIdentifications

/-! ### Binomial channel `bn[K]` and multinomial commuting square (`BivariateAppendix`,
L2472–2488) -/

section BinomialChannel

/-- The binomial channel `bn[K] : [0, 1] ⇝ Fin (K + 1)` (`BivariateAppendix`, L2483–2488). -/
def binomialDst (K : ℕ) (r : {r : ℝ // r ∈ Set.Icc (0 : ℝ) 1}) : StdSimplex ℝ (Fin (K + 1)) where
  weights := Finsupp.equivFunOnFinite.symm fun i : Fin (K + 1) ↦
    (K.choose (i : ℕ) : ℝ) * r.1 ^ (i : ℕ) * (1 - r.1) ^ (K - (i : ℕ))
  nonneg := fun i ↦ by
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
    have hr0 : 0 ≤ r.1 := r.2.1
    have hr1 : 0 ≤ 1 - r.1 := sub_nonneg.mpr r.2.2
    positivity
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ (K.choose i : ℝ) * r.1 ^ i * (1 - r.1) ^ (K - i))]
    calc
      ∑ i ∈ Finset.range (K + 1), (K.choose i : ℝ) * r.1 ^ i * (1 - r.1) ^ (K - i)
          = ∑ m ∈ Finset.range (K + 1), r.1 ^ m * (1 - r.1) ^ (K - m) * (K.choose m : ℝ) := by
              refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (r.1 + (1 - r.1)) ^ K := (add_pow r.1 (1 - r.1) K).symm
      _ = 1 := by simp

@[simp]
theorem binomialDst_weights_apply (K : ℕ) (r : {r : ℝ // r ∈ Set.Icc (0 : ℝ) 1})
    (i : Fin (K + 1)) :
    (binomialDst K r).weights i =
      (K.choose (i : ℕ) : ℝ) * r.1 ^ (i : ℕ) * (1 - r.1) ^ (K - (i : ℕ)) := by
  simp [binomialDst]

theorem binomialDst_weights_eq_eval_bernsteinPolynomial (K : ℕ)
    (r : {r : ℝ // r ∈ Set.Icc (0 : ℝ) 1}) (i : Fin (K + 1)) :
    (binomialDst K r).weights i = (bernsteinPolynomial ℝ K i).eval r.1 := by
  rw [binomialDst_weights_apply, bernsteinPolynomial]
  simp [mul_assoc]

/-- Commuting square relating `multinomialDst K` on `Fin 2` and `binomialDst K`
(`BivariateAppendix`, L2475–2480). -/
theorem multinomialDst_finTwo_map_mltTwoEquivFin (K : ℕ)
    (r : {r : ℝ // r ∈ Set.Icc (0 : ℝ) 1}) :
    (multinomialDst K (dstTwoEquivUnitInterval.symm r)).map (mltTwoEquivFin K) =
      binomialDst K r := by
  apply toSignedDist_injective
  ext i
  rw [toSignedDist_map, toSignedDist_apply, binomialDst_weights_apply]
  conv_lhs =>
    rw [show i = mltTwoEquivFin K ((mltTwoEquivFin K).symm i) from
      ((mltTwoEquivFin K).right_inv i).symm]
  rw [SignedDist.map_apply_of_injective (mltTwoEquivFin K).injective, toSignedDist_apply,
    multinomialDst_weights_apply_fintype, mltCoeff_mltTwoEquivFin_symm, Fin.prod_univ_two,
    dstTwoEquivUnitInterval_symm_weights, dstTwoEquivUnitInterval_symm_weights,
    mltTwoEquivFin_symm_apply_zero, mltTwoEquivFin_symm_apply_one]
  simp [mul_assoc]

theorem multinomialDst_map_mltTwoEquivFin_eq_binomialDst (K : ℕ)
    (ω : StdSimplex ℝ (Fin 2)) :
    (multinomialDst K ω).map (mltTwoEquivFin K) =
      binomialDst K (dstTwoEquivUnitInterval ω) := by
  conv_lhs => rw [← dstTwoEquivUnitInterval.left_inv ω]
  exact multinomialDst_finTwo_map_mltTwoEquivFin K (dstTwoEquivUnitInterval ω)

end BinomialChannel

/-! ### Bernstein expansion, `B`, `S`, `(B * S)⁻¹`, and the `(Bᵀ * S)⁻¹` erratum
(`BivariateAppendix`, L2490–2545) -/

section BernsteinMatricesAndErratum

/-- Monomial expansion of the Bernstein polynomials (`BivariateAppendix`, L2491–2502):
`b_i(r) = ∑_{j=0}^{K-i} choose(K, i) choose(K - i, j) (-1)^{K - i - j} r^{K - j}`. -/
theorem bernsteinPolynomial_eval_eq_sum (K : ℕ) (i : Fin (K + 1)) (r : ℝ) :
    (bernsteinPolynomial ℝ K i).eval r =
      ∑ j ∈ Finset.range (K - (i : ℕ) + 1),
        (K.choose (i : ℕ) : ℝ) * ((K - (i : ℕ)).choose j : ℝ) *
          (-1 : ℝ) ^ (K - (i : ℕ) - j) * r ^ (K - j) := by
  have hiK : (i : ℕ) ≤ K := Nat.lt_succ_iff.mp i.isLt
  rw [bernsteinPolynomial]
  simp only [Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one]
  rw [show (1 - r : ℝ) = 1 + (-r) by ring, add_pow]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjK : j ≤ K - (i : ℕ) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hpow : (i : ℕ) + (K - (i : ℕ) - j) = K - j := by omega
  rw [show (-r : ℝ) = (-1 : ℝ) * r by ring, mul_pow, one_pow, one_mul]
  calc
    (K.choose (i : ℕ) : ℝ) * r ^ (i : ℕ) *
        (((-1 : ℝ) ^ (K - (i : ℕ) - j) * r ^ (K - (i : ℕ) - j)) *
          ((K - (i : ℕ)).choose j : ℝ))
        = (K.choose (i : ℕ) : ℝ) * ((K - (i : ℕ)).choose j : ℝ) *
            (-1 : ℝ) ^ (K - (i : ℕ) - j) * (r ^ (i : ℕ) * r ^ (K - (i : ℕ) - j)) := by ring
    _ = _ := by rw [← pow_add, hpow]

/-- Explicit entry `B_{i, K - j}` (`act_main.tex:2517`). -/
theorem bernsteinMatrix_entry_sub (K : ℕ) (i j : Fin (K + 1)) (hj : (j : ℕ) ≤ K - i) :
    Polynomial.bernsteinMatrix K i ⟨K - j, by omega⟩ =
      (K.choose (i : ℕ) : ℝ) * ((K - (i : ℕ)).choose (j : ℕ) : ℝ) *
        (-1 : ℝ) ^ (K - (i : ℕ) - (j : ℕ)) :=
  Polynomial.bernsteinMatrix_apply_sub K i j hj

/-- Integral and rational formula for the Hilbert matrix `S = Matrix.hilbertMatrix ℝ (K + 1)`
(`act_main.tex:2530–2538`). -/
theorem hilbertMatrix_entry_eq_integral (K : ℕ) (i j : Fin (K + 1)) :
    Matrix.hilbertMatrix ℝ (K + 1) i j =
        ∫ r in Set.Icc (0 : ℝ) 1, r ^ (i : ℕ) * r ^ (j : ℕ) ∧
      Matrix.hilbertMatrix ℝ (K + 1) i j = ((i : ℝ) + j + 1)⁻¹ :=
  ⟨by rw [Matrix.hilbertMatrix_apply, Polynomial.integral_Icc_pow_mul_pow],
    Matrix.hilbertMatrix_apply (K + 1) i j⟩

/-- `L²([0, 1])` inner product of `b_i` with a polynomial of degree `≤ K` expressed via
`B * S`. -/
theorem integral_Icc_bernsteinPolynomial_mul_sum_monomial (K : ℕ) (i : Fin (K + 1))
    (c : Fin (K + 1) → ℝ) :
    ∫ r in Set.Icc (0 : ℝ) 1,
        (bernsteinPolynomial ℝ K i).eval r *
          (∑ s : Fin (K + 1), Polynomial.C (c s) * Polynomial.X ^ (s : ℕ)).eval r =
      ((Polynomial.bernsteinMatrix K * Matrix.hilbertMatrix ℝ (K + 1)).mulVec c) i := by
  have hBi : ∀ r : ℝ, (bernsteinPolynomial ℝ K i).eval r =
      ∑ m : Fin (K + 1), Polynomial.bernsteinMatrix K i m * r ^ (m : ℕ) := fun r ↦ by
    rw [Polynomial.bernsteinPolynomial_eq_sum_bernsteinMatrix K i, Polynomial.eval_finsetSum]
    simp
  have hCx : ∀ r : ℝ,
      (∑ s : Fin (K + 1), Polynomial.C (c s) * Polynomial.X ^ (s : ℕ)).eval r =
        ∑ s : Fin (K + 1), c s * r ^ (s : ℕ) := fun r ↦ by
    rw [Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  have hcongr : ∀ r : ℝ,
      (bernsteinPolynomial ℝ K i).eval r *
          (∑ s : Fin (K + 1), Polynomial.C (c s) * Polynomial.X ^ (s : ℕ)).eval r =
        ∑ m : Fin (K + 1), ∑ s : Fin (K + 1),
          (Polynomial.bernsteinMatrix K i m * c s) * (r ^ (m : ℕ) * r ^ (s : ℕ)) := fun r ↦ by
    rw [hBi r, hCx r, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ by ring
  have hint : ∀ m s : Fin (K + 1),
      IntegrableOn (fun r : ℝ ↦
        (Polynomial.bernsteinMatrix K i m * c s) * (r ^ (m : ℕ) * r ^ (s : ℕ)))
        (Set.Icc 0 1) volume := fun m s ↦
    (ContinuousOn.integrableOn_Icc (by fun_prop))
  rw [setIntegral_congr_fun measurableSet_Icc fun r _ ↦ hcongr r,
    integral_finsetSum _ fun m _ ↦ integrable_finsetSum _ fun s _ ↦ hint m s]
  simp_rw [integral_finsetSum _ fun s _ ↦ hint _ s, integral_const_mul,
    Polynomial.integral_Icc_pow_mul_pow]
  simp only [Matrix.mulVec, Matrix.mul_apply, Matrix.hilbertMatrix_apply, dotProduct,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring

/-- Dual Bernstein basis representation in the monomial basis via `(B * S)⁻¹`. -/
theorem dualBernsteinPoly_monomial_formula (K : ℕ) (j : Fin (K + 1)) :
    Polynomial.dualBernsteinPoly K j =
      ∑ r : Fin (K + 1),
        Polynomial.C
            (((Polynomial.bernsteinMatrix K * Matrix.hilbertMatrix ℝ (K + 1))⁻¹) r j) *
          Polynomial.X ^ (r : ℕ) :=
  Polynomial.dualBernsteinPoly_eq_sum_inv_mul K j

/-- Equivalent row-oriented dual Bernstein basis representation via `(S * Bᵀ)⁻¹ = ((B * S)⁻¹)ᵀ`,
contrasting with the transposed factor order `(Bᵀ * S)⁻¹` printed at `act_main.tex:2541`. -/
theorem dualBernsteinPoly_monomial_formula_row (K : ℕ) (j : Fin (K + 1)) :
    Polynomial.dualBernsteinPoly K j =
      ∑ r : Fin (K + 1),
        Polynomial.C
            (((Matrix.hilbertMatrix ℝ (K + 1) * (Polynomial.bernsteinMatrix K)ᵀ)⁻¹) j r) *
          Polynomial.X ^ (r : ℕ) := by
  have hS : (Matrix.hilbertMatrix ℝ (K + 1))ᵀ = Matrix.hilbertMatrix ℝ (K + 1) := by
    ext a b
    simp [Matrix.hilbertMatrix_apply, add_comm]
  have hT : (Polynomial.bernsteinMatrix K * Matrix.hilbertMatrix ℝ (K + 1))ᵀ =
      Matrix.hilbertMatrix ℝ (K + 1) * (Polynomial.bernsteinMatrix K)ᵀ := by
    rw [Matrix.transpose_mul, hS]
  rw [dualBernsteinPoly_monomial_formula]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← hT, ← Matrix.transpose_nonsing_inv, Matrix.transpose_apply]

theorem bernsteinMatrix_mul_hilbertMatrix_mul_inv (K : ℕ) :
    Polynomial.bernsteinMatrix K * Matrix.hilbertMatrix ℝ (K + 1) *
        (Polynomial.bernsteinMatrix K * Matrix.hilbertMatrix ℝ (K + 1))⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (Polynomial.isUnit_bernsteinMatrix_mul_hilbertMatrix_det K)

private lemma bernsteinMatrix_two_eq :
    Polynomial.bernsteinMatrix 2 = Matrix.of ![![1, -2, 1], ![0, 2, -2], ![0, 0, 1]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> first
    | (rw [Polynomial.bernsteinMatrix_apply_of_lt 2 (by decide)]; simp)
    | (rw [Polynomial.bernsteinMatrix_apply_le 2 (by decide)]; norm_num)

/-- Explicit `(B * S)⁻¹` matrix for `K = 2`. -/
theorem bernsteinMatrix_two_mul_hilbertMatrix_inv :
    (Polynomial.bernsteinMatrix 2 * Matrix.hilbertMatrix ℝ 3)⁻¹ =
      Matrix.of ![![9, -9, 3], ![-36, 60, -24], ![30, -60, 30]] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;>
    (simp_rw [Matrix.mul_apply]
     simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, bernsteinMatrix_two_eq,
       Matrix.hilbertMatrix_apply, Matrix.of_apply, Fin.isValue, Fin.val_zero, Fin.val_succ,
       Matrix.cons_val_zero, Matrix.cons_val_succ]
     norm_num)

/-- Explicit degree-2 dual Bernstein polynomials `dualBernsteinPoly 2 j` matching `(B * S)⁻¹`,
including negative values (`-9 < 0` at `0` for `j = 1`). -/
theorem dualBernsteinPoly_two_eval (r : ℝ) :
    (Polynomial.dualBernsteinPoly 2 0).eval r = 9 - 36 * r + 30 * r ^ 2 ∧
      (Polynomial.dualBernsteinPoly 2 1).eval r = -9 + 60 * r - 60 * r ^ 2 ∧
      (Polynomial.dualBernsteinPoly 2 1).eval 0 < 0 ∧
      (Polynomial.dualBernsteinPoly 2 2).eval r = 3 - 24 * r + 30 * r ^ 2 := by
  have h0 := dualBernsteinPoly_monomial_formula 2 0
  have h1 := dualBernsteinPoly_monomial_formula 2 1
  have h2 := dualBernsteinPoly_monomial_formula 2 2
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two] at h0 h1 h2
  rw [h0, h1, h2, bernsteinMatrix_two_mul_hilbertMatrix_inv]
  simp_rw [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.isValue, Fin.val_zero,
    Fin.val_succ, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_succ, Matrix.head_cons, Matrix.tail_cons]
  refine ⟨by ring, by ring, by norm_num, by ring⟩

/-- Explicit `(Bᵀ * S)⁻¹` matrix for `K = 2` (`act_main.tex:2541`). -/
theorem bernsteinMatrix_two_transpose_mul_hilbertMatrix_inv :
    ((Polynomial.bernsteinMatrix 2)ᵀ * Matrix.hilbertMatrix ℝ 3)⁻¹ =
      Matrix.of ![![3, 12, 30], ![-24, -84, -180], ![30, 90, 180]] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;>
    (simp_rw [Matrix.mul_apply]
     simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Matrix.transpose_apply,
       bernsteinMatrix_two_eq, Matrix.hilbertMatrix_apply, Matrix.of_apply, Fin.isValue,
       Fin.val_zero, Fin.val_succ, Matrix.cons_val_zero, Matrix.cons_val_succ]
     norm_num)

/-- **Erratum check (`act_main.tex:2541`, `K = 2`, column orientation)**: the `(0, 0)` entry of
`(B * S) * (Bᵀ * S)⁻¹` is `0 ≠ 1`. -/
theorem bernsteinMatrix_mul_hilbert_mul_transpose_inv_apply_zero_zero :
    (Polynomial.bernsteinMatrix 2 * Matrix.hilbertMatrix ℝ 3 *
      ((Polynomial.bernsteinMatrix 2)ᵀ * Matrix.hilbertMatrix ℝ 3)⁻¹) 0 0 = 0 := by
  rw [bernsteinMatrix_two_transpose_mul_hilbertMatrix_inv]
  simp_rw [Matrix.mul_apply]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, bernsteinMatrix_two_eq,
    Matrix.hilbertMatrix_apply, Matrix.of_apply, Fin.isValue, Fin.val_zero, Fin.val_succ,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  norm_num

/-- **Erratum counterexample (`act_main.tex:2541`, `K = 2`, column orientation)**:
`B * S * (Bᵀ * S)⁻¹ ≠ 1`, so columns of `(Bᵀ * S)⁻¹` fail biorthogonality. -/
theorem bernsteinMatrix_mul_hilbert_mul_transpose_inv_ne_one :
    Polynomial.bernsteinMatrix 2 * Matrix.hilbertMatrix ℝ 3 *
      ((Polynomial.bernsteinMatrix 2)ᵀ * Matrix.hilbertMatrix ℝ 3)⁻¹ ≠ 1 := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 0) h
  rw [bernsteinMatrix_mul_hilbert_mul_transpose_inv_apply_zero_zero, Matrix.one_apply_eq] at h00
  norm_num at h00

theorem bernsteinMatrix_mul_hilbert_mul_transpose_inv_exists_ne :
    ∃ i j : Fin 3,
      (Polynomial.bernsteinMatrix 2 * Matrix.hilbertMatrix ℝ 3 *
        ((Polynomial.bernsteinMatrix 2)ᵀ * Matrix.hilbertMatrix ℝ 3)⁻¹) i j ≠
        if i = j then 1 else 0 := by
  refine ⟨0, 0, ?_⟩
  rw [bernsteinMatrix_mul_hilbert_mul_transpose_inv_apply_zero_zero]
  norm_num

/-- **Erratum check (`act_main.tex:2541`, `K = 2`, row orientation)**: the `(0, 0)` entry of
`(B * S) * ((Bᵀ * S)⁻¹)ᵀ` is `3 ≠ 1`. -/
theorem bernsteinMatrix_mul_hilbert_mul_transpose_inv_transpose_apply_zero_zero :
    (Polynomial.bernsteinMatrix 2 * Matrix.hilbertMatrix ℝ 3 *
      (((Polynomial.bernsteinMatrix 2)ᵀ * Matrix.hilbertMatrix ℝ 3)⁻¹)ᵀ) 0 0 = 3 := by
  rw [bernsteinMatrix_two_transpose_mul_hilbertMatrix_inv]
  simp_rw [Matrix.mul_apply]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Matrix.transpose_apply,
    bernsteinMatrix_two_eq, Matrix.hilbertMatrix_apply, Matrix.of_apply, Fin.isValue,
    Fin.val_zero, Fin.val_succ, Matrix.cons_val_zero, Matrix.cons_val_succ]
  norm_num

/-- **Erratum counterexample (`act_main.tex:2541`, `K = 2`, row orientation)**:
`B * S * ((Bᵀ * S)⁻¹)ᵀ ≠ 1`, so rows of `(Bᵀ * S)⁻¹` also fail biorthogonality. -/
theorem bernsteinMatrix_mul_hilbert_mul_transpose_inv_transpose_ne_one :
    Polynomial.bernsteinMatrix 2 * Matrix.hilbertMatrix ℝ 3 *
      (((Polynomial.bernsteinMatrix 2)ᵀ * Matrix.hilbertMatrix ℝ 3)⁻¹)ᵀ ≠ 1 := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 0) h
  rw [bernsteinMatrix_mul_hilbert_mul_transpose_inv_transpose_apply_zero_zero,
    Matrix.one_apply_eq] at h00
  norm_num at h00

theorem bernsteinMatrix_mul_hilbert_mul_transpose_inv_transpose_exists_ne :
    ∃ i j : Fin 3,
      (Polynomial.bernsteinMatrix 2 * Matrix.hilbertMatrix ℝ 3 *
        (((Polynomial.bernsteinMatrix 2)ᵀ * Matrix.hilbertMatrix ℝ 3)⁻¹)ᵀ) i j ≠
        if i = j then 1 else 0 := by
  refine ⟨0, 0, ?_⟩
  rw [bernsteinMatrix_mul_hilbert_mul_transpose_inv_transpose_apply_zero_zero]
  norm_num

/-- Integral form of the `K = 2` erratum: neither the 0th column nor the 0th row of `(Bᵀ * S)⁻¹`
produces a polynomial pairing to `1` against `b_0` on `[0, 1]`. -/
theorem integral_Icc_bernstein_two_transpose_inv_ne_one :
    (∫ r in Set.Icc (0 : ℝ) 1,
        (bernsteinPolynomial ℝ 2 0).eval r *
          (∑ s : Fin 3,
            Polynomial.C
                ((((Polynomial.bernsteinMatrix 2)ᵀ * Matrix.hilbertMatrix ℝ 3)⁻¹) s 0) *
              Polynomial.X ^ (s : ℕ)).eval r) ≠ 1 ∧
      (∫ r in Set.Icc (0 : ℝ) 1,
        (bernsteinPolynomial ℝ 2 0).eval r *
          (∑ s : Fin 3,
            Polynomial.C
                ((((Polynomial.bernsteinMatrix 2)ᵀ * Matrix.hilbertMatrix ℝ 3)⁻¹) 0 s) *
              Polynomial.X ^ (s : ℕ)).eval r) ≠ 1 := by
  constructor
  · have hcol := integral_Icc_bernsteinPolynomial_mul_sum_monomial 2 0
      (fun s ↦ (((Polynomial.bernsteinMatrix 2)ᵀ * Matrix.hilbertMatrix ℝ 3)⁻¹) s 0)
    simp only [Fin.val_zero] at hcol
    rw [hcol]
    have h0 := bernsteinMatrix_mul_hilbert_mul_transpose_inv_apply_zero_zero
    simp only [Matrix.mulVec, dotProduct]
    change (∑ x : Fin 3, (Polynomial.bernsteinMatrix 2 * Matrix.hilbertMatrix ℝ 3) 0 x *
      (((Polynomial.bernsteinMatrix 2)ᵀ * Matrix.hilbertMatrix ℝ 3)⁻¹) x 0) ≠ 1
    rw [← Matrix.mul_apply, h0]
    norm_num
  · have hrow := integral_Icc_bernsteinPolynomial_mul_sum_monomial 2 0
      (fun s ↦ (((Polynomial.bernsteinMatrix 2)ᵀ * Matrix.hilbertMatrix ℝ 3)⁻¹) 0 s)
    simp only [Fin.val_zero] at hrow
    rw [hrow]
    have h0 := bernsteinMatrix_mul_hilbert_mul_transpose_inv_transpose_apply_zero_zero
    simp only [Matrix.mulVec, dotProduct]
    change (∑ x : Fin 3, (Polynomial.bernsteinMatrix 2 * Matrix.hilbertMatrix ℝ 3) 0 x *
      ((((Polynomial.bernsteinMatrix 2)ᵀ * Matrix.hilbertMatrix ℝ 3)⁻¹)ᵀ) x 0) ≠ 1
    rw [← Matrix.mul_apply, h0]
    norm_num

private lemma bernsteinMatrix_four_entry (i j : Fin (4 + 1)) :
    Polynomial.bernsteinMatrix 4 i j =
      (Matrix.of ![![1, -4, 6, -4, 1], ![0, 4, -12, 12, -4], ![0, 0, 6, -12, 6],
        ![0, 0, 0, 4, -4], ![0, 0, 0, 0, 1]]) i j := by
  fin_cases i <;> fin_cases j <;> first
    | (rw [Polynomial.bernsteinMatrix_apply_of_lt 4 (by decide)]; simp)
    | (rw [Polynomial.bernsteinMatrix_apply_le 4 (by decide)]; norm_num [Nat.choose])

/-- Explicit formula for the degree-4 dual Bernstein polynomial `dualBernsteinPoly 4 1` plotted in
`Figures/dual.pdf` (orange curve taking value `-50` at `0` and oscillating across zero). -/
theorem dualBernsteinPoly_four_one_eq :
    Polynomial.dualBernsteinPoly 4 1 =
      ∑ r : Fin 5,
        Polynomial.C ((![-50, 900, -3675, 5320, -2520] : Fin 5 → ℝ) r) *
          Polynomial.X ^ (r : ℕ) := by
  symm
  refine Polynomial.eq_dualBernsteinPoly_of_integral_eq 4 1 ?_ fun i ↦ ?_
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun r _ ↦ ?_
    refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_X_pow_le _).trans ?_)
    exact Nat.lt_succ_iff.mp r.isLt
  · have hint := integral_Icc_bernsteinPolynomial_mul_sum_monomial 4 i
      (![-50, 900, -3675, 5320, -2520] : Fin 5 → ℝ)
    rw [hint]
    simp_rw [Matrix.mulVec, dotProduct, Matrix.mul_apply]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, bernsteinMatrix_four_entry,
      Matrix.hilbertMatrix_apply, Matrix.of_apply, Fin.isValue, Fin.val_zero, Fin.val_succ,
      Matrix.cons_val_zero, Matrix.cons_val_succ]
    fin_cases i <;> norm_num

/-- Sign-change witness matching `Figures/dual.pdf`: `dualBernsteinPoly 4 1` evaluates to
`-50 < 0` at `0`, `2691 / 125 > 0` at `1 / 5`, and `-25 < 0` at `1`. -/
theorem dualBernsteinPoly_four_one_sign_change :
    (Polynomial.dualBernsteinPoly 4 1).eval 0 = -50 ∧
      (Polynomial.dualBernsteinPoly 4 1).eval 0 < 0 ∧
      0 < (Polynomial.dualBernsteinPoly 4 1).eval (1 / 5 : ℝ) ∧
      (Polynomial.dualBernsteinPoly 4 1).eval 1 = -25 := by
  rw [dualBernsteinPoly_four_one_eq]
  simp_rw [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  simp only [Fin.sum_univ_five, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]
  norm_num

end BernsteinMatricesAndErratum

/-! ### Bivariate signed hypergeometric channel `bshg[L, K]` (`BivariateEqn`, L2546–2590) -/

section BivariateSgnHypergeometric

/-- Explicit scalar weight of `bshg[L, K](j)` at outcome `i : Fin (K + 1)` from `BivariateEqn`
(`act_main.tex:2566–2583`). -/
def bivariateSgnHypergeometricWeight (L K : ℕ) (j : Fin (L + 1)) (i : Fin (K + 1)) : ℝ :=
  (K.choose (i : ℕ) : ℝ) / (((K + L + 1 : ℕ) : ℝ) * (L.choose (j : ℕ) : ℝ)) *
    ∑ ℓ : Fin (L + 1), ((-1 : ℝ) ^ ((j : ℕ) + ℓ) / ((K + L).choose ((i : ℕ) + ℓ) : ℝ)) *
      ∑ k ∈ Finset.range (min (j : ℕ) ℓ + 1),
        (2 * (k : ℝ) + 1) * ((L + k + 1).choose (L - j) : ℝ) * ((L - k).choose (L - j) : ℝ) *
          ((L + k + 1).choose (L - ℓ) : ℝ) * ((L - k).choose (L - ℓ) : ℝ)

theorem bivariateSgnHypergeometricWeight_def (L K : ℕ) (j : Fin (L + 1)) (i : Fin (K + 1)) :
    bivariateSgnHypergeometricWeight L K j i =
      (K.choose (i : ℕ) : ℝ) / (((K + L + 1 : ℕ) : ℝ) * (L.choose (j : ℕ) : ℝ)) *
        ∑ ℓ : Fin (L + 1), ((-1 : ℝ) ^ ((j : ℕ) + ℓ) / ((K + L).choose ((i : ℕ) + ℓ) : ℝ)) *
          ∑ k ∈ Finset.range (min (j : ℕ) ℓ + 1),
            (2 * (k : ℝ) + 1) * ((L + k + 1).choose (L - j) : ℝ) *
              ((L - k).choose (L - j) : ℝ) * ((L + k + 1).choose (L - ℓ) : ℝ) *
              ((L - k).choose (L - ℓ) : ℝ) :=
  (rfl)

theorem bivariateSgnHypergeometricWeight_eq_integral (L K : ℕ) (j : Fin (L + 1))
    (i : Fin (K + 1)) :
    bivariateSgnHypergeometricWeight L K j i =
      ∫ x in Set.Icc (0 : ℝ) 1,
        (bernsteinPolynomial ℝ K i).eval x *
          (Polynomial.dualBernsteinPoly L j).eval x :=
  (Polynomial.integral_Icc_bernsteinPolynomial_mul_dualBernsteinPoly_general K L i j).symm

theorem sum_bivariateSgnHypergeometricWeight (L K : ℕ) (j : Fin (L + 1)) :
    ∑ i : Fin (K + 1), bivariateSgnHypergeometricWeight L K j i = 1 := by
  simp_rw [bivariateSgnHypergeometricWeight_eq_integral]
  have hint : ∀ i : Fin (K + 1),
      IntegrableOn (fun x : ℝ ↦ (bernsteinPolynomial ℝ K i).eval x *
        (Polynomial.dualBernsteinPoly L j).eval x) (Set.Icc 0 1) volume :=
    fun i ↦ ((bernsteinPolynomial ℝ K i).continuous.mul
      (Polynomial.dualBernsteinPoly L j).continuous).continuousOn.integrableOn_Icc
  rw [← integral_finsetSum _ fun i _ ↦ hint i]
  have hcongr : ∀ x : ℝ,
      (∑ i : Fin (K + 1), (bernsteinPolynomial ℝ K i).eval x *
        (Polynomial.dualBernsteinPoly L j).eval x) =
        (Polynomial.dualBernsteinPoly L j).eval x := fun x ↦ by
    rw [← Finset.sum_mul, ← Polynomial.eval_finsetSum, Fin.sum_univ_eq_sum_range,
      bernsteinPolynomial.sum ℝ K, Polynomial.eval_one, one_mul]
  rw [setIntegral_congr_fun measurableSet_Icc fun x _ ↦ hcongr x,
    Polynomial.integral_Icc_dualBernsteinPoly L j]

/-- Bivariate signed hypergeometric channel `bshg[L, K] : Fin (L + 1) → Sgn (Fin (K + 1))`
(`BivariateEqn`, `act_main.tex:2566–2583`). -/
def bivariateSgnHypergeometric (L K : ℕ) (j : Fin (L + 1)) : Sgn (Fin (K + 1)) where
  weights := Finsupp.equivFunOnFinite.symm fun i ↦ bivariateSgnHypergeometricWeight L K j i
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
    exact sum_bivariateSgnHypergeometricWeight L K j

@[simp]
theorem bivariateSgnHypergeometric_apply (L K : ℕ) (j : Fin (L + 1)) (i : Fin (K + 1)) :
    bivariateSgnHypergeometric L K j i = bivariateSgnHypergeometricWeight L K j i := by
  rw [← SignedDist.weights_apply, bivariateSgnHypergeometric]
  simp

/-- Dual Dirichlet signed density for `n = 2` evaluated along `r ↦ ![r, 1 - r]` agrees with
Jüttler's univariate dual Bernstein polynomial `dualBernsteinPoly L j`. -/
theorem dualDirichletDensity_fin_two (L : ℕ) (j : Fin (L + 1)) (r : ℝ) :
    dualDirichletDensity 2 ((mltTwoEquivFin L).symm j) ![r, 1 - r] =
      (Polynomial.dualBernsteinPoly L j).eval r := by
  rw [dualDirichletDensity_apply, dualMultinomialPoly_eq,
    mltKEquivPiAntidiag_mltTwoEquivFin_symm]
  exact MvPolynomial.eval_dualMultinomialPoly_fin_two L j r

/-- Commuting square (`BivariateAppendix`, `act_main.tex:2550–2556`) relating
`signedHypergeometricDst 2 K` and `bivariateSgnHypergeometric L K`. -/
theorem signedHypergeometricDst_finTwo_map_mltTwoEquivFin (L K : ℕ) (j : Fin (L + 1)) :
    (signedHypergeometricDst 2 K ((mltTwoEquivFin L).symm j)).map (mltTwoEquivFin K) =
      bivariateSgnHypergeometric L K j := by
  ext i
  rw [bivariateSgnHypergeometric_apply, bivariateSgnHypergeometricWeight_eq_integral]
  conv_lhs =>
    rw [show i = mltTwoEquivFin K ((mltTwoEquivFin K).symm i) from
      ((mltTwoEquivFin K).right_inv i).symm]
  rw [SignedDist.map_apply_of_injective (mltTwoEquivFin K).injective,
    signedHypergeometricDst_apply, simplexIntegral_fin_two]
  refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
  have hL : MvPolynomial.eval ![x, 1 - x] (multinomialVec ((mltTwoEquivFin K).symm i)).1.1 =
      (bernsteinPolynomial ℝ K i).eval x := by
    rw [eval_multinomialVec, mltCoeff_mltTwoEquivFin_symm, Fin.prod_univ_two,
      mltTwoEquivFin_symm_apply_zero, mltTwoEquivFin_symm_apply_one,
      bernsteinPolynomial]
    simp [mul_assoc]
  rw [hL, dualDirichletDensity_fin_two]

/-- Conservative extension in the bivariate case: `bshg[L, K](j)` is nonnegative whenever
`K ≤ L`. -/
theorem bivariateSgnHypergeometric_nonneg_of_le {L K : ℕ} (hKL : K ≤ L) (j : Fin (L + 1))
    (i : Fin (K + 1)) :
    0 ≤ bivariateSgnHypergeometric L K j i := by
  rw [← signedHypergeometricDst_finTwo_map_mltTwoEquivFin L K j]
  conv_rhs =>
    rw [show i = mltTwoEquivFin K ((mltTwoEquivFin K).symm i) from
      ((mltTwoEquivFin K).right_inv i).symm]
  rw [SignedDist.map_apply_of_injective (mltTwoEquivFin K).injective]
  exact signedHypergeometricDst_nonneg_of_le 2 K hKL _ _

end BivariateSgnHypergeometric

/-! ### Concrete examples (`BivariateAppendix`, `act_main.tex:2591–2617`) -/

section ConcreteExamples

private lemma eval_bshg_3_2 (K : ℕ) (i : Fin (K + 1)) :
    bivariateSgnHypergeometric 3 K 2 i =
      (K.choose (i : ℕ) : ℝ) / (((K + 4 : ℕ) : ℝ) * 3) *
        (48 / ((K + 3).choose (i : ℕ) : ℝ) -
          516 / ((K + 3).choose ((i : ℕ) + 1) : ℝ) +
          624 / ((K + 3).choose ((i : ℕ) + 2) : ℝ) -
          72 / ((K + 3).choose ((i : ℕ) + 3) : ℝ)) := by
  rw [bivariateSgnHypergeometric_apply, bivariateSgnHypergeometricWeight_def]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.isValue, Fin.val_zero,
    Fin.val_succ, zero_add]
  norm_num [Finset.sum_range_succ, Nat.choose]
  ring

/-- Exact weights of `bshg[3, 4](2)` (`act_main.tex:2598–2603`):
`17/210 |0⟩ - 34/105 |1⟩ + 17/35 |2⟩ + 106/105 |3⟩ - 53/210 |4⟩`. -/
theorem bivariateSgnHypergeometric_three_four_two_apply (i : Fin 5) :
    bivariateSgnHypergeometric 3 4 2 i =
      ![17 / 210, -34 / 105, 17 / 35, 106 / 105, -53 / 210] i := by
  rw [eval_bshg_3_2]
  fin_cases i <;> norm_num [Nat.choose]

theorem bivariateSgnHypergeometric_three_four_two_zero :
    bivariateSgnHypergeometric 3 4 2 0 = 17 / 210 :=
  bivariateSgnHypergeometric_three_four_two_apply 0

theorem bivariateSgnHypergeometric_three_four_two_one :
    bivariateSgnHypergeometric 3 4 2 1 = -34 / 105 :=
  bivariateSgnHypergeometric_three_four_two_apply 1

theorem bivariateSgnHypergeometric_three_four_two_two :
    bivariateSgnHypergeometric 3 4 2 2 = 17 / 35 :=
  bivariateSgnHypergeometric_three_four_two_apply 2

theorem bivariateSgnHypergeometric_three_four_two_three :
    bivariateSgnHypergeometric 3 4 2 3 = 106 / 105 :=
  bivariateSgnHypergeometric_three_four_two_apply 3

theorem bivariateSgnHypergeometric_three_four_two_four :
    bivariateSgnHypergeometric 3 4 2 4 = -53 / 210 :=
  bivariateSgnHypergeometric_three_four_two_apply 4

theorem bivariateSgnHypergeometric_three_four_two_one_neg :
    bivariateSgnHypergeometric 3 4 2 1 < 0 := by
  rw [bivariateSgnHypergeometric_three_four_two_one]
  norm_num

theorem bivariateSgnHypergeometric_three_four_two_four_neg :
    bivariateSgnHypergeometric 3 4 2 4 < 0 := by
  rw [bivariateSgnHypergeometric_three_four_two_four]
  norm_num

/-- Exact weights of `bshg[3, 5](2)` (`act_main.tex:2610–2616`):
`1/6 |0⟩ - 3/7 |1⟩ + 1/21 |2⟩ + 16/21 |3⟩ + 37/42 |4⟩ - 3/7 |5⟩`. -/
theorem bivariateSgnHypergeometric_three_five_two_apply (i : Fin 6) :
    bivariateSgnHypergeometric 3 5 2 i =
      ![1 / 6, -3 / 7, 1 / 21, 16 / 21, 37 / 42, -3 / 7] i := by
  rw [eval_bshg_3_2]
  fin_cases i <;> norm_num [Nat.choose]

theorem bivariateSgnHypergeometric_three_five_two_zero :
    bivariateSgnHypergeometric 3 5 2 0 = 1 / 6 :=
  bivariateSgnHypergeometric_three_five_two_apply 0

theorem bivariateSgnHypergeometric_three_five_two_one :
    bivariateSgnHypergeometric 3 5 2 1 = -3 / 7 :=
  bivariateSgnHypergeometric_three_five_two_apply 1

theorem bivariateSgnHypergeometric_three_five_two_two :
    bivariateSgnHypergeometric 3 5 2 2 = 1 / 21 :=
  bivariateSgnHypergeometric_three_five_two_apply 2

theorem bivariateSgnHypergeometric_three_five_two_three :
    bivariateSgnHypergeometric 3 5 2 3 = 16 / 21 :=
  bivariateSgnHypergeometric_three_five_two_apply 3

theorem bivariateSgnHypergeometric_three_five_two_four :
    bivariateSgnHypergeometric 3 5 2 4 = 37 / 42 :=
  bivariateSgnHypergeometric_three_five_two_apply 4

theorem bivariateSgnHypergeometric_three_five_two_five :
    bivariateSgnHypergeometric 3 5 2 5 = -3 / 7 :=
  bivariateSgnHypergeometric_three_five_two_apply 5

theorem bivariateSgnHypergeometric_three_five_two_one_neg :
    bivariateSgnHypergeometric 3 5 2 1 < 0 := by
  rw [bivariateSgnHypergeometric_three_five_two_one]
  norm_num

theorem bivariateSgnHypergeometric_three_five_two_five_neg :
    bivariateSgnHypergeometric 3 5 2 5 < 0 := by
  rw [bivariateSgnHypergeometric_three_five_two_five]
  norm_num

end ConcreteExamples

end Papers.arxiv_2312_12453
