module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Marrelec, A. Giron, "Inferring the
   finest pattern of mutual independence from data", arXiv:2306.12984 (v1),
   https://arxiv.org/abs/2306.12984v1, DOI: https://doi.org/10.1007/s00362-023-01455-8. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.BlockGaussian
public import Papers.arxiv_2306_12984.Defs
public import TauCeti.Probability.Distributions.ChiSquared.Basic

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.CDF
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.StrongLaw

/-!
# Gaussian Minimum Discrimination Information Statistic and Individual Test Consistency

This module formalizes Section 3.3.1 and the individual test consistency
property used in Appendix D of G. Marrelec and A. Giron, *Inferring the
finest pattern of mutual independence from data*, `arXiv:2306.12984v1` (DOI
`10.1007/s00362-023-01455-8`, *Statistical Papers* 65, 1677–1702 (2024)), under standard Lean
axioms.

1. **Minimum discrimination information (MDI) statistic (`mdiStat`, Equation
   `\label{eq:mdis:def}`)**: for sample size `k`, matrix `R : Matrix n n ℝ`, and subset
   `a : Finset n`,
   $$2 \hat{I}_{a \mid \bar{a}} = (k - 1)
     \ln \frac{\det(R_{aa})\det(R_{\bar{a}\bar{a}})}{\det(R)}.$$
   We connect `mdiStat k R a` to twice the Kullback–Leibler divergence between
   $\mathcal{N}(0, R)$ and its block-diagonalization via
   `InformationTheory.toReal_klDiv_multivariateGaussian_blockDiagOfPartition_eq_prod`, establishing
   nonnegativity (`mdiStat_nonneg`), vanishing iff cross-block entries vanish
   (`mdiStat_eq_zero_iff`), complement symmetry (`mdiStat_compl`), and invariance under invertible
   diagonal rescaling between covariance and correlation matrices (`mdiStat_diagonal_congruence`).
2. **Degrees of freedom and noncentrality parameter (`mdiDegreesOfFreedom`,
   `mdiNoncentralityParam`)**: exact algebraic identities
   $\frac{n(n+1)}{2} - \frac{n_a(n_a+1)}{2} - \frac{n_{\bar{a}}(n_{\bar{a}}+1)}{2} =
   n_a n_{\bar{a}}$ and $\frac{(n + 1) n_a n_{\bar{a}}}{2(k - 1)} \to 0$ as $k \to \infty$.
3. **Asymptotic $\chi^2$ $p$-value and consistency (`chiSqUpperTail`, `mdiPValue`,
   `tendsto_mdiPValue_zero_of_tendsto_posDef`, `tendsto_prob_mdiPValue_gt_zero_of_ae_tendsto`,
   `gaussianSampleCov`, `tendsto_prob_mdiPValue_gaussianSampleCov_gt_zero`)**: upper-tail $\chi^2$
   $p$-values converge to $0$ deterministically whenever $\hat{R}_k \to R_0 > 0$ with nonzero
   cross-block entries, in probability under any almost-surely consistent matrix estimator, and
   unconditionally for the empirical sample covariance matrix of i.i.d. centered multivariate
   Gaussian observations via Kolmogorov's strong law of large numbers.

## Main declarations

- `Papers.arxiv_2306_12984.mdiStat`,
  `Papers.arxiv_2306_12984.mdiStat_eq_two_mul_toReal_klDiv`,
  `Papers.arxiv_2306_12984.mdiStat_nonneg`, `Papers.arxiv_2306_12984.mdiStat_eq_zero_iff`,
  `Papers.arxiv_2306_12984.mdiStat_compl`,
  `Papers.arxiv_2306_12984.mdiStat_diagonal_congruence`:
  the Gaussian MDI statistic and its information-theoretic and invariance properties.
- `Papers.arxiv_2306_12984.mdiDegreesOfFreedom`,
  `Papers.arxiv_2306_12984.mdiDegreesOfFreedom_eq_half_diff`,
  `Papers.arxiv_2306_12984.mdiNoncentralityParam`,
  `Papers.arxiv_2306_12984.mdiNoncentralityParam_eq_factor`,
  `Papers.arxiv_2306_12984.tendsto_mdiNoncentralityParam_atTop`: degrees of freedom and
  noncentrality parameter formulas.
- `Papers.arxiv_2306_12984.chiSqUpperTail`, `Papers.arxiv_2306_12984.mdiPValue`,
  `Papers.arxiv_2306_12984.tendsto_mdiStat_atTop_of_tendsto_posDef`,
  `Papers.arxiv_2306_12984.tendsto_mdiPValue_zero_of_tendsto_posDef`,
  `Papers.arxiv_2306_12984.tendsto_prob_mdiPValue_gt_zero_of_ae_tendsto`,
  `Papers.arxiv_2306_12984.gaussianSampleCov`,
  `Papers.arxiv_2306_12984.ae_tendsto_gaussianSampleCov`,
  `Papers.arxiv_2306_12984.tendsto_prob_mdiPValue_gaussianSampleCov_gt_zero`: asymptotic
  $\chi^2$ $p$-value and individual test consistency.

## Source correspondence

- `manuscript.tex` (`arXiv:2306.12984v1`):
  - Section 3.3.1 (`\label{sss:test}`, lines 339–379, Equation `\label{eq:mdis:def}`): `mdiStat`,
    `mdiStat_eq_two_mul_toReal_klDiv`, `mdiStat_nonneg`, `mdiStat_eq_zero_iff`, `mdiStat_compl`,
    `mdiStat_diagonal_congruence`, `mdiDegreesOfFreedom`, `mdiDegreesOfFreedom_eq_half_diff`,
    `mdiNoncentralityParam`, `mdiNoncentralityParam_eq_factor`,
    `tendsto_mdiNoncentralityParam_atTop`, `chiSqUpperTail`, `mdiPValue`,
    `tendsto_mdiStat_atTop_of_tendsto_posDef`, `tendsto_mdiPValue_zero_of_tendsto_posDef`.
  - Appendix D (`\label{an:consist}`, line 682):
    `tendsto_prob_mdiPValue_gt_zero_of_ae_tendsto`, `gaussianSampleCov`,
    `ae_tendsto_gaussianSampleCov`, `tendsto_prob_mdiPValue_gaussianSampleCov_gt_zero`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for manuscript-level notes).
-/

public section

namespace Papers.arxiv_2306_12984

open MeasureTheory ProbabilityTheory Real Set Filter Topology TauCeti.Probability
open scoped ENNReal NNReal Matrix MatrixOrder

/-! ### 1. Minimum Discrimination Information Statistic -/

section MDIStatistic

/-- The Gaussian minimum discrimination information (MDI) statistic
$2 \hat{I}_{a \mid \bar{a}} = (k - 1) \ln \frac{\det(R_{aa}) \det(R_{\bar{a}\bar{a}})}{\det(R)}$
for testing dichotomic independence $X_a \perp X_{\bar{a}}$ from sample size `k`
(Equation `\label{eq:mdis:def}`, line 366). -/
noncomputable def mdiStat (k : ℕ) {n : Type*} [Fintype n] [DecidableEq n]
    (R : Matrix n n ℝ) (a : Finset n) : ℝ :=
  ((k : ℝ) - 1) * Real.log
    ((R.submatrix (fun x : {i : n // i ∈ a} ↦ x.1) (fun x : {i : n // i ∈ a} ↦ x.1)).det *
      (R.submatrix (fun x : {i : n // i ∉ a} ↦ x.1) (fun x : {i : n // i ∉ a} ↦ x.1)).det /
      R.det)

/-- Definitional unfolding of `mdiStat`. -/
theorem mdiStat_def (k : ℕ) {n : Type*} [Fintype n] [DecidableEq n]
    (R : Matrix n n ℝ) (a : Finset n) :
    mdiStat k R a =
      ((k : ℝ) - 1) * Real.log
        ((R.submatrix (fun x : {i : n // i ∈ a} ↦ x.1) (fun x : {i : n // i ∈ a} ↦ x.1)).det *
          (R.submatrix (fun x : {i : n // i ∉ a} ↦ x.1) (fun x : {i : n // i ∉ a} ↦ x.1)).det /
          R.det) := by
  rfl

private lemma det_blockDiagOfPartition_decide_mem {n : Type*} [Fintype n] [DecidableEq n]
    (R : Matrix n n ℝ) (a : Finset n) :
    (Matrix.blockDiagOfPartition (fun i : n ↦ decide (i ∈ a)) R).det =
      (R.submatrix (fun x : {i : n // i ∈ a} ↦ x.1) (fun x : {i : n // i ∈ a} ↦ x.1)).det *
        (R.submatrix (fun x : {i : n // i ∉ a} ↦ x.1) (fun x : {i : n // i ∉ a} ↦ x.1)).det := by
  rw [Matrix.det_blockDiagOfPartition, Fintype.prod_bool]
  let eTrue : {i : n // decide (i ∈ a) = true} ≃ {i : n // i ∈ a} :=
    { toFun := fun x ↦ ⟨x.1, decide_eq_true_eq.mp x.2⟩
      invFun := fun x ↦ ⟨x.1, decide_eq_true_eq.mpr x.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  let eFalse : {i : n // decide (i ∈ a) = false} ≃ {i : n // i ∉ a} :=
    { toFun := fun x ↦ ⟨x.1, decide_eq_false_iff_not.mp x.2⟩
      invFun := fun x ↦ ⟨x.1, decide_eq_false_iff_not.mpr x.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  have h1 : (R.submatrix (fun x : {i : n // decide (i ∈ a) = true} ↦ x.1)
      (fun x : {i : n // decide (i ∈ a) = true} ↦ x.1)).det =
      (R.submatrix (fun x : {i : n // i ∈ a} ↦ x.1)
        (fun x : {i : n // i ∈ a} ↦ x.1)).det := by
    rw [← Matrix.det_submatrix_equiv_self eTrue]
    rfl
  have h2 : (R.submatrix (fun x : {i : n // decide (i ∈ a) = false} ↦ x.1)
      (fun x : {i : n // decide (i ∈ a) = false} ↦ x.1)).det =
      (R.submatrix (fun x : {i : n // i ∉ a} ↦ x.1)
        (fun x : {i : n // i ∉ a} ↦ x.1)).det := by
    rw [← Matrix.det_submatrix_equiv_self eFalse]
    rfl
  rw [h1, h2]

private lemma mdiStat_eq_mul_log_blockDiagOfPartition (k : ℕ) {n : Type*} [Fintype n]
    [DecidableEq n] (R : Matrix n n ℝ) (a : Finset n) :
    mdiStat k R a =
      ((k : ℝ) - 1) *
        Real.log ((Matrix.blockDiagOfPartition (fun i : n ↦ decide (i ∈ a)) R).det / R.det) := by
  rw [mdiStat_def, det_blockDiagOfPartition_decide_mem]

/-- **Kullback–Leibler representation of the MDI statistic**: for positive-definite `R`,
`mdiStat k R a` equals `(k - 1)` times twice the KL divergence between $\mathcal{N}(0, R)$ and
its block-diagonalization along `a | aᶜ`. -/
theorem mdiStat_eq_two_mul_toReal_klDiv (k : ℕ) {n : Type*} [Fintype n] [DecidableEq n]
    {R : Matrix n n ℝ} (hR : R.PosDef) (a : Finset n) :
    mdiStat k R a =
      ((k : ℝ) - 1) * (2 *
        (InformationTheory.klDiv
          (ProbabilityTheory.multivariateGaussian 0 R)
          (ProbabilityTheory.multivariateGaussian 0
            (Matrix.blockDiagOfPartition (fun i : n ↦ decide (i ∈ a)) R))).toReal) := by
  rw [mdiStat_eq_mul_log_blockDiagOfPartition,
    InformationTheory.toReal_klDiv_multivariateGaussian_blockDiagOfPartition 0 hR]
  ring

/-- Nonnegativity of `mdiStat k R a` for positive-definite `R` and sample size `1 ≤ k`. -/
theorem mdiStat_nonneg {k : ℕ} (hk : 1 ≤ k) {n : Type*} [Fintype n] [DecidableEq n]
    {R : Matrix n n ℝ} (hR : R.PosDef) (a : Finset n) :
    0 ≤ mdiStat k R a := by
  rw [mdiStat_eq_two_mul_toReal_klDiv k hR a]
  have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    linarith
  exact mul_nonneg hk1 (mul_nonneg zero_le_two ENNReal.toReal_nonneg)

/-- Vanishing characterization of the MDI statistic: for `R.PosDef` and `1 < k`,
`mdiStat k R a = 0` holds if and only if all cross-block entries `R i j` (`i ∈ a`, `j ∉ a`)
vanish. -/
theorem mdiStat_eq_zero_iff {k : ℕ} (hk : 1 < k) {n : Type*} [Fintype n] [DecidableEq n]
    {R : Matrix n n ℝ} (hR : R.PosDef) (a : Finset n) :
    mdiStat k R a = 0 ↔ ∀ i ∈ a, ∀ j ∉ a, R i j = 0 := by
  have hk1 : (k : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (k : ℝ) := Nat.one_lt_cast.mpr hk
    linarith
  rw [mdiStat_eq_two_mul_toReal_klDiv k hR a, mul_eq_zero, or_iff_right hk1, mul_eq_zero,
    or_iff_right (two_ne_zero' ℝ)]
  have hfin : InformationTheory.klDiv (ProbabilityTheory.multivariateGaussian 0 R)
      (ProbabilityTheory.multivariateGaussian 0
        (Matrix.blockDiagOfPartition (fun i : n ↦ decide (i ∈ a)) R)) ≠ ⊤ :=
    InformationTheory.klDiv_multivariateGaussian_ne_top hR
      (hR.blockDiagOfPartition (fun i : n ↦ decide (i ∈ a)))
  rw [ENNReal.toReal_eq_zero_iff, or_iff_left hfin,
    InformationTheory.klDiv_multivariateGaussian_blockDiagOfPartition_eq_zero_iff 0 hR]
  refine ⟨fun h i hi j hj ↦ h i j (by simp [hi, hj]), fun h i j hij ↦ ?_⟩
  by_cases hi : i ∈ a
  · have hj : j ∉ a := fun hja ↦ hij (by simp [hi, hja])
    exact h i hi j hj
  · have hj : j ∈ a := by
      by_contra hja
      exact hij (by simp [hi, hja])
    rw [← hR.isHermitian.apply i j, star_trivial]
    exact h j hj i hi

/-- Symmetry of the MDI statistic under subset complementation $a \mapsto \bar{a}$. -/
theorem mdiStat_compl (k : ℕ) {n : Type*} [Fintype n] [DecidableEq n]
    (R : Matrix n n ℝ) (a : Finset n) :
    mdiStat k R aᶜ = mdiStat k R a := by
  rw [mdiStat_def, mdiStat_def]
  let e₁ : {i : n // i ∈ aᶜ} ≃ {i : n // i ∉ a} :=
    { toFun := fun x ↦ ⟨x.1, Finset.mem_compl.mp x.2⟩
      invFun := fun x ↦ ⟨x.1, Finset.mem_compl.mpr x.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  let e₂ : {i : n // i ∉ aᶜ} ≃ {i : n // i ∈ a} :=
    { toFun := fun x ↦ ⟨x.1, not_not.mp (mt Finset.mem_compl.mpr x.2)⟩
      invFun := fun x ↦ ⟨x.1, mt Finset.mem_compl.mp (not_not.mpr x.2)⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  have h1 : (R.submatrix (fun x : {i : n // i ∈ aᶜ} ↦ x.1)
      (fun x : {i : n // i ∈ aᶜ} ↦ x.1)).det =
      (R.submatrix (fun x : {i : n // i ∉ a} ↦ x.1)
        (fun x : {i : n // i ∉ a} ↦ x.1)).det := by
    rw [← Matrix.det_submatrix_equiv_self e₁]
    rfl
  have h2 : (R.submatrix (fun x : {i : n // i ∉ aᶜ} ↦ x.1)
      (fun x : {i : n // i ∉ aᶜ} ↦ x.1)).det =
      (R.submatrix (fun x : {i : n // i ∈ a} ↦ x.1)
        (fun x : {i : n // i ∈ a} ↦ x.1)).det := by
    rw [← Matrix.det_submatrix_equiv_self e₂]
    rfl
  rw [h1, h2]
  congr 3
  exact mul_comm _ _

private lemma posDef_diagonal_mul_mul_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    {d : n → ℝ} (hd : ∀ i, d i ≠ 0) {R : Matrix n n ℝ} (hR : R.PosDef) :
    (Matrix.diagonal d * R * Matrix.diagonal d).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, star_trivial]
    have hRij : R j i = R i j := by simpa using (hR.isHermitian.apply j i).symm
    rw [hRij]
    ring
  · have hdv : Matrix.diagonal d *ᵥ v ≠ 0 := by
      intro h0
      apply hv
      ext i
      have hi := congrFun h0 i
      simp only [Matrix.mulVec_diagonal, Pi.zero_apply] at hi
      exact mul_left_cancel₀ (hd i) (hi.trans (mul_zero (d i)).symm)
    have hquad : star v ⬝ᵥ (Matrix.diagonal d * R * Matrix.diagonal d) *ᵥ v =
        star (Matrix.diagonal d *ᵥ v) ⬝ᵥ R *ᵥ (Matrix.diagonal d *ᵥ v) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.diagonal_apply,
        ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, Pi.star_apply, star_trivial, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hquad]
    exact hR.re_dotProduct_pos hdv

/-- **Scale invariance of the MDI statistic**: rescaling a positive-definite covariance matrix
$\Sigma = \mathrm{diag}(d) R \mathrm{diag}(d)$ by nonzero diagonal entries `d i ≠ 0`
leaves `mdiStat k · a` unchanged. -/
theorem mdiStat_diagonal_congruence (k : ℕ) {n : Type*} [Fintype n] [DecidableEq n]
    {d : n → ℝ} (hd : ∀ i, d i ≠ 0) {R : Matrix n n ℝ} (hR : R.PosDef) (a : Finset n) :
    mdiStat k (Matrix.diagonal d * R * Matrix.diagonal d) a = mdiStat k R a := by
  have hS : (Matrix.diagonal d * R * Matrix.diagonal d).PosDef :=
    posDef_diagonal_mul_mul_diagonal hd hR
  rw [mdiStat_eq_two_mul_toReal_klDiv k hS a, mdiStat_eq_two_mul_toReal_klDiv k hR a,
    InformationTheory.klDiv_multivariateGaussian_blockDiagOfPartition_diagonal_congruence 0 hd hR]

end MDIStatistic

/-! ### 2. Degrees of Freedom and Noncentrality Parameter (lines 368–375) -/

section AsymptoticParameters

/-- Asymptotic $\chi^2$ degrees of freedom $n_a n_{\bar{a}} = n_a (n - n_a)$ for the MDI test of
a bipartition $a \mid \bar{a}$ on `n` variables (line 369). -/
def mdiDegreesOfFreedom (n n_a : ℕ) : ℕ :=
  n_a * (n - n_a)

/-- Definitional unfolding of `mdiDegreesOfFreedom`. -/
theorem mdiDegreesOfFreedom_def (n n_a : ℕ) :
    mdiDegreesOfFreedom n n_a = n_a * (n - n_a) := by
  rfl

/-- Integer difference-of-triangular-numbers identity for `mdiDegreesOfFreedom` (line 369):
$n(n+1) - n_a(n_a+1) - n_{\bar{a}}(n_{\bar{a}}+1) = 2 n_a n_{\bar{a}}$. -/
theorem mdiDegreesOfFreedom_eq_half_diff_int {n n_a : ℕ} (h : n_a ≤ n) :
    ((n * (n + 1) : ℤ) - (n_a : ℤ) * (n_a + 1) -
        ((n - n_a : ℕ) : ℤ) * ((n - n_a : ℕ) + 1)) =
      2 * ((mdiDegreesOfFreedom n n_a : ℕ) : ℤ) := by
  rw [mdiDegreesOfFreedom_def]
  zify [h]
  ring

/-- Natural-number half-difference identity for `mdiDegreesOfFreedom` (line 369):
$\frac{n(n+1)}{2} - \frac{n_a(n_a+1)}{2} - \frac{(n - n_a)(n - n_a + 1)}{2} = n_a(n - n_a)$. -/
theorem mdiDegreesOfFreedom_eq_half_diff {n n_a : ℕ} (h : n_a ≤ n) :
    (n * (n + 1)) / 2 - (n_a * (n_a + 1)) / 2 - ((n - n_a) * (n - n_a + 1)) / 2 =
      mdiDegreesOfFreedom n n_a := by
  have h1 : (n * (n + 1)) / 2 * 2 = n * (n + 1) :=
    Nat.div_mul_cancel (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))
  have h2 : (n_a * (n_a + 1)) / 2 * 2 = n_a * (n_a + 1) :=
    Nat.div_mul_cancel (even_iff_two_dvd.mp (Nat.even_mul_succ_self n_a))
  have h3 : ((n - n_a) * (n - n_a + 1)) / 2 * 2 = (n - n_a) * (n - n_a + 1) :=
    Nat.div_mul_cancel (even_iff_two_dvd.mp (Nat.even_mul_succ_self (n - n_a)))
  have hnat : n * (n + 1) =
      n_a * (n_a + 1) + (n - n_a) * (n - n_a + 1) + 2 * (n_a * (n - n_a)) := by
    zify [h]
    ring
  rw [mdiDegreesOfFreedom_def]
  omega

/-- Finite-sample noncentrality parameter of the approximating noncentral $\chi^2$ distribution
for `mdiStat` (line 373). -/
noncomputable def mdiNoncentralityParam (k n n_a : ℕ) : ℝ :=
  (1 / (12 * ((k : ℝ) - 1))) *
    ((2 * (n : ℝ) ^ 3 + 3 * (n : ℝ) ^ 2 - (n : ℝ)) -
     (2 * (n_a : ℝ) ^ 3 + 3 * (n_a : ℝ) ^ 2 - (n_a : ℝ)) -
     (2 * ((n - n_a : ℕ) : ℝ) ^ 3 + 3 * ((n - n_a : ℕ) : ℝ) ^ 2 - ((n - n_a : ℕ) : ℝ)))

/-- Definitional unfolding of `mdiNoncentralityParam`. -/
theorem mdiNoncentralityParam_def (k n n_a : ℕ) :
    mdiNoncentralityParam k n n_a =
      (1 / (12 * ((k : ℝ) - 1))) *
        ((2 * (n : ℝ) ^ 3 + 3 * (n : ℝ) ^ 2 - (n : ℝ)) -
         (2 * (n_a : ℝ) ^ 3 + 3 * (n_a : ℝ) ^ 2 - (n_a : ℝ)) -
         (2 * ((n - n_a : ℕ) : ℝ) ^ 3 + 3 * ((n - n_a : ℕ) : ℝ) ^ 2 - ((n - n_a : ℕ) : ℝ))) := by
  rfl

/-- Factored form $\frac{(n + 1) n_a (n - n_a)}{2(k - 1)}$ of `mdiNoncentralityParam` for `k ≠ 1`
and `n_a ≤ n`. -/
theorem mdiNoncentralityParam_eq_factor {k n n_a : ℕ} (hk : k ≠ 1) (h : n_a ≤ n) :
    mdiNoncentralityParam k n n_a =
      (((n : ℝ) + 1) * (n_a : ℝ) * ((n - n_a : ℕ) : ℝ)) / (2 * ((k : ℝ) - 1)) := by
  rw [mdiNoncentralityParam_def, Nat.cast_sub h]
  have hk1 : (k : ℝ) - 1 ≠ 0 := by
    intro heq
    have hkeq : (k : ℝ) = (1 : ℕ) := by simpa using sub_eq_zero.mp heq
    exact hk (Nat.cast_injective hkeq)
  field_simp [hk1]
  ring

/-- Vanishing of the finite-sample noncentrality parameter as the sample size $k \to \infty$
(line 374). -/
theorem tendsto_mdiNoncentralityParam_atTop (n n_a : ℕ) :
    Filter.Tendsto (fun k ↦ mdiNoncentralityParam k n n_a) Filter.atTop (nhds 0) := by
  let c : ℝ :=
    (2 * (n : ℝ) ^ 3 + 3 * (n : ℝ) ^ 2 - (n : ℝ)) -
    (2 * (n_a : ℝ) ^ 3 + 3 * (n_a : ℝ) ^ 2 - (n_a : ℝ)) -
    (2 * ((n - n_a : ℕ) : ℝ) ^ 3 + 3 * ((n - n_a : ℕ) : ℝ) ^ 2 - ((n - n_a : ℕ) : ℝ))
  have heq : (fun k ↦ mdiNoncentralityParam k n n_a) =
      fun k : ℕ ↦ c / (12 * ((k : ℝ) - 1)) := by
    ext k
    rw [mdiNoncentralityParam_def]
    ring
  rw [heq]
  have hden : Filter.Tendsto (fun k : ℕ ↦ 12 * ((k : ℝ) - 1)) Filter.atTop Filter.atTop := by
    refine Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 12) ?_
    exact Filter.tendsto_atTop_add_const_right Filter.atTop (-1 : ℝ) tendsto_natCast_atTop_atTop
  exact tendsto_const_nhds.div_atTop hden

end AsymptoticParameters

/-! ### 3. Asymptotic $\chi^2$ $p$-Value and Individual Test Consistency -/

section Consistency

/-- Upper-tail survival function $x \mapsto 1 - F_{\chi^2_{\mathrm{df}}}(x)$ of the $\chi^2$
distribution with `df` degrees of freedom. -/
noncomputable def chiSqUpperTail (df x : ℝ) : ℝ :=
  1 - ProbabilityTheory.cdf (TauCeti.Probability.chiSquaredMeasure df) x

/-- Definitional unfolding of `chiSqUpperTail`. -/
theorem chiSqUpperTail_def (df x : ℝ) :
    chiSqUpperTail df x =
      1 - ProbabilityTheory.cdf (TauCeti.Probability.chiSquaredMeasure df) x := by
  rfl

/-- `chiSqUpperTail df x` is nonnegative. -/
theorem chiSqUpperTail_nonneg (df x : ℝ) : 0 ≤ chiSqUpperTail df x :=
  sub_nonneg.mpr (ProbabilityTheory.cdf_le_one (TauCeti.Probability.chiSquaredMeasure df) x)

/-- `chiSqUpperTail df x` is at most `1`. -/
theorem chiSqUpperTail_le_one (df x : ℝ) : chiSqUpperTail df x ≤ 1 :=
  sub_le_self 1 (ProbabilityTheory.cdf_nonneg (TauCeti.Probability.chiSquaredMeasure df) x)

/-- `chiSqUpperTail df` is antitone (monotone decreasing) in `x`. -/
theorem chiSqUpperTail_antitone (df : ℝ) : Antitone (chiSqUpperTail df) :=
  fun _ _ h ↦
    sub_le_sub_left (ProbabilityTheory.monotone_cdf (TauCeti.Probability.chiSquaredMeasure df) h) 1

/-- For `0 ≤ df`, the $\chi^2_{\mathrm{df}}$ upper-tail probability converges to `0` as
$x \to +\infty$. -/
theorem tendsto_chiSqUpperTail_atTop {df : ℝ} (hdf : 0 ≤ df) :
    Filter.Tendsto (chiSqUpperTail df) Filter.atTop (nhds 0) := by
  have : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure df) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hdf
  have hlim : Filter.Tendsto
      (fun x ↦ 1 - ProbabilityTheory.cdf (TauCeti.Probability.chiSquaredMeasure df) x)
      Filter.atTop (nhds (1 - 1)) :=
    tendsto_const_nhds.sub
      (ProbabilityTheory.tendsto_cdf_atTop (TauCeti.Probability.chiSquaredMeasure df))
  rw [sub_self] at hlim
  exact hlim

/-- Asymptotic $\chi^2$ $p$-value of the MDI test for bipartition `a | aᶜ` on `R : Matrix n n ℝ`
with sample size `k` (lines 374–376). -/
noncomputable def mdiPValue (k : ℕ) {n : Type*} [Fintype n] [DecidableEq n]
    (R : Matrix n n ℝ) (a : Finset n) : ℝ :=
  chiSqUpperTail (mdiDegreesOfFreedom (Fintype.card n) a.card : ℝ) (mdiStat k R a)

/-- Definitional unfolding of `mdiPValue`. -/
theorem mdiPValue_def (k : ℕ) {n : Type*} [Fintype n] [DecidableEq n]
    (R : Matrix n n ℝ) (a : Finset n) :
    mdiPValue k R a =
      chiSqUpperTail (mdiDegreesOfFreedom (Fintype.card n) a.card : ℝ) (mdiStat k R a) := by
  rfl

/-- Every MDI $p$-value lies in `[0, 1]`. -/
theorem mdiPValue_mem_Icc (k : ℕ) {n : Type*} [Fintype n] [DecidableEq n]
    (R : Matrix n n ℝ) (a : Finset n) :
    mdiPValue k R a ∈ Set.Icc 0 1 :=
  ⟨chiSqUpperTail_nonneg _ _, chiSqUpperTail_le_one _ _⟩

/-- **Deterministic divergence of `mdiStat` under false null hypothesis**: if `R_hat k → R₀` with
`R₀.PosDef` and at least one nonzero cross-block entry `R₀ i j ≠ 0` (`i ∈ a`, `j ∉ a`), then
`mdiStat k (R_hat k) a → +∞` as $k \to \infty$. -/
theorem tendsto_mdiStat_atTop_of_tendsto_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {R_hat : ℕ → Matrix n n ℝ} {R₀ : Matrix n n ℝ} {a : Finset n}
    (hR_hat : Filter.Tendsto R_hat Filter.atTop (nhds R₀)) (hR₀ : R₀.PosDef)
    (hoff : ∃ i ∈ a, ∃ j ∉ a, R₀ i j ≠ 0) :
    Filter.Tendsto (fun k ↦ mdiStat k (R_hat k) a) Filter.atTop Filter.atTop := by
  let f : n → Bool := fun i ↦ decide (i ∈ a)
  let g : Matrix n n ℝ → ℝ := fun M ↦ Real.log ((Matrix.blockDiagOfPartition f M).det / M.det)
  have hcont : ContinuousAt g R₀ :=
    Matrix.continuousAt_log_det_blockDiagOfPartition_div f hR₀
  have hg_tendsto : Filter.Tendsto (fun k ↦ g (R_hat k)) Filter.atTop (nhds (g R₀)) :=
    hcont.tendsto.comp hR_hat
  have hg_pos : 0 < g R₀ := by
    have hkl :
        (InformationTheory.klDiv (ProbabilityTheory.multivariateGaussian 0 R₀)
          (ProbabilityTheory.multivariateGaussian 0
            (Matrix.blockDiagOfPartition f R₀))).toReal =
          2⁻¹ * g R₀ :=
      InformationTheory.toReal_klDiv_multivariateGaussian_blockDiagOfPartition 0 hR₀ f
    have hkl_nonneg : 0 ≤ 2⁻¹ * g R₀ := hkl ▸ ENNReal.toReal_nonneg
    have hg_nonneg : 0 ≤ g R₀ := by linarith
    refine lt_of_le_of_ne hg_nonneg fun hg_zero ↦ ?_
    have htoReal_zero :
        (InformationTheory.klDiv (ProbabilityTheory.multivariateGaussian 0 R₀)
          (ProbabilityTheory.multivariateGaussian 0
            (Matrix.blockDiagOfPartition f R₀))).toReal = 0 := by
      rw [hkl, ← hg_zero, mul_zero]
    have hfin : InformationTheory.klDiv (ProbabilityTheory.multivariateGaussian 0 R₀)
        (ProbabilityTheory.multivariateGaussian 0
          (Matrix.blockDiagOfPartition f R₀)) ≠ ⊤ :=
      InformationTheory.klDiv_multivariateGaussian_ne_top hR₀ (hR₀.blockDiagOfPartition f)
    rw [ENNReal.toReal_eq_zero_iff, or_iff_left hfin,
      InformationTheory.klDiv_multivariateGaussian_blockDiagOfPartition_eq_zero_iff 0 hR₀ f]
      at htoReal_zero
    obtain ⟨i, hi, j, hj, hij⟩ := hoff
    exact hij (htoReal_zero i j (by simp [f, hi, hj]))
  have hk_tendsto : Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) - 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right Filter.atTop (-1 : ℝ) tendsto_natCast_atTop_atTop
  have heq : (fun k : ℕ ↦ mdiStat k (R_hat k) a) = fun k : ℕ ↦ ((k : ℝ) - 1) * g (R_hat k) :=
    funext fun k ↦ mdiStat_eq_mul_log_blockDiagOfPartition k (R_hat k) a
  rw [heq]
  exact Filter.Tendsto.atTop_mul_pos hg_pos hk_tendsto hg_tendsto

/-- **Deterministic consistency of the individual MDI test (line 377)**: whenever
`R_hat k → R₀` with `R₀.PosDef` and nonzero cross-block covariance between `a` and `aᶜ`,
the $p$-value `mdiPValue k (R_hat k) a` converges to `0` as $k \to \infty$. -/
theorem tendsto_mdiPValue_zero_of_tendsto_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {R_hat : ℕ → Matrix n n ℝ} {R₀ : Matrix n n ℝ} {a : Finset n}
    (hR_hat : Filter.Tendsto R_hat Filter.atTop (nhds R₀)) (hR₀ : R₀.PosDef)
    (hoff : ∃ i ∈ a, ∃ j ∉ a, R₀ i j ≠ 0) :
    Filter.Tendsto (fun k ↦ mdiPValue k (R_hat k) a) Filter.atTop (nhds 0) :=
  (tendsto_chiSqUpperTail_atTop (Nat.cast_nonneg _)).comp
    (tendsto_mdiStat_atTop_of_tendsto_posDef hR_hat hR₀ hoff)

/-- Measurability of `mdiPValue k · a` on `Matrix n n ℝ`. -/
theorem measurable_mdiPValue (k : ℕ) {n : Type*} [Fintype n] [DecidableEq n] (a : Finset n) :
    Measurable (fun R : Matrix n n ℝ ↦ mdiPValue k R a) := by
  have hstat : Measurable (fun R : Matrix n n ℝ ↦ mdiStat k R a) := by
    simp only [mdiStat_def]
    refine measurable_const.mul (Real.measurable_log.comp ?_)
    have h1 : Measurable (fun R : Matrix n n ℝ ↦
        (R.submatrix (fun x : {i : n // i ∈ a} ↦ x.1)
          (fun x : {i : n // i ∈ a} ↦ x.1)).det) := by
      fun_prop
    have h2 : Measurable (fun R : Matrix n n ℝ ↦
        (R.submatrix (fun x : {i : n // i ∉ a} ↦ x.1)
          (fun x : {i : n // i ∉ a} ↦ x.1)).det) := by
      fun_prop
    have h3 : Measurable (fun R : Matrix n n ℝ ↦ R.det) := by fun_prop
    exact (h1.mul h2).div h3
  exact (chiSqUpperTail_antitone _).measurable.comp hstat

/-- **In-probability consistency of the individual MDI test (Appendix D, line 682)**: for any
almost-surely consistent matrix estimator `R_hat k → R₀` a.s. with `R₀.PosDef` and nonzero
cross-block entries `R₀ i j ≠ 0` (`i ∈ a`, `j ∉ a`), and every rejection threshold `τ > 0`, the
type-II error probability `P.real {ω | τ < mdiPValue k (R_hat k ω) a}` converges to `0` as
$k \to \infty$. -/
theorem tendsto_prob_mdiPValue_gt_zero_of_ae_tendsto {Ω n : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype n] [DecidableEq n]
    {R_hat : ℕ → Ω → Matrix n n ℝ} {R₀ : Matrix n n ℝ} {a : Finset n}
    (hmeas : ∀ k, Measurable (R_hat k))
    (hae : ∀ᵐ ω ∂P, Filter.Tendsto (fun k ↦ R_hat k ω) Filter.atTop (nhds R₀))
    (hR₀ : R₀.PosDef) (hoff : ∃ i ∈ a, ∃ j ∉ a, R₀ i j ≠ 0) {τ : ℝ} (hτ : 0 < τ) :
    Filter.Tendsto (fun k ↦ P.real {ω | τ < mdiPValue k (R_hat k ω) a}) Filter.atTop (nhds 0) := by
  let S : ℕ → Set Ω := fun k ↦ {ω | τ < mdiPValue k (R_hat k ω) a}
  have hS_meas : ∀ k, MeasurableSet (S k) := fun k ↦
    measurableSet_lt measurable_const ((measurable_mdiPValue k a).comp (hmeas k))
  let f : ℕ → Ω → ℝ := fun k ↦ (S k).indicator 1
  have hint_eq : ∀ k, ∫ ω, f k ω ∂P = P.real (S k) := fun k ↦
    MeasureTheory.integral_indicator_one (hS_meas k)
  have hf_meas : ∀ k, AEStronglyMeasurable (f k) P := fun k ↦
    (stronglyMeasurable_const.indicator (hS_meas k)).aestronglyMeasurable
  have hf_bound : ∀ k, ∀ᵐ ω ∂P, ‖f k ω‖ ≤ (1 : ℝ) := fun k ↦
    Filter.Eventually.of_forall fun ω ↦ by
      by_cases hω : ω ∈ S k <;> simp [f, hω]
  have hf_lim : ∀ᵐ ω ∂P, Filter.Tendsto (fun k ↦ f k ω) Filter.atTop (nhds 0) := by
    filter_upwards [hae] with ω hω
    have hp : Filter.Tendsto (fun k ↦ mdiPValue k (R_hat k ω) a) Filter.atTop (nhds 0) :=
      tendsto_mdiPValue_zero_of_tendsto_posDef hω hR₀ hoff
    have hev : ∀ᶠ k in Filter.atTop, mdiPValue k (R_hat k ω) a < τ :=
      hp.eventually (Iio_mem_nhds hτ)
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [hev] with k hk
    have hnot : ω ∉ S k := not_lt.mpr hk.le
    exact Set.indicator_of_notMem hnot 1
  have hdom := MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ : Ω ↦ (1 : ℝ))
    hf_meas (integrable_const 1) hf_bound hf_lim
  simpa [hint_eq] using hdom

/-- Empirical sample second-moment / covariance matrix
$\hat{\Sigma}_k(\omega)_{ij} = \frac{1}{k} \sum_{t=0}^{k-1} Y_t(\omega)_i Y_t(\omega)_j$
of a sequence of vector observations `Y : ℕ → Ω → (n → ℝ)`. -/
noncomputable def gaussianSampleCov {Ω n : Type*} (Y : ℕ → Ω → (n → ℝ)) (k : ℕ) (ω : Ω) :
    Matrix n n ℝ :=
  Matrix.of fun i j ↦ (k : ℝ)⁻¹ * ∑ t ∈ Finset.range k, Y t ω i * Y t ω j

/-- Definitional unfolding of `gaussianSampleCov`. -/
theorem gaussianSampleCov_def {Ω n : Type*} (Y : ℕ → Ω → (n → ℝ)) (k : ℕ) (ω : Ω) :
    gaussianSampleCov Y k ω =
      Matrix.of fun i j ↦ (k : ℝ)⁻¹ * ∑ t ∈ Finset.range k, Y t ω i * Y t ω j := by
  rfl

/-- Entrywise evaluation of `gaussianSampleCov`. -/
@[simp, grind =]
theorem gaussianSampleCov_apply {Ω n : Type*} (Y : ℕ → Ω → (n → ℝ)) (k : ℕ) (ω : Ω) (i j : n) :
    gaussianSampleCov Y k ω i j =
      (k : ℝ)⁻¹ * ∑ t ∈ Finset.range k, Y t ω i * Y t ω j := by
  rfl

/-- Measurability of `gaussianSampleCov Y k` when each observation `Y t` is measurable. -/
theorem measurable_gaussianSampleCov {Ω n : Type*} [MeasurableSpace Ω]
    {Y : ℕ → Ω → (n → ℝ)} (hY : ∀ t, Measurable (Y t)) (k : ℕ) :
    Measurable (gaussianSampleCov Y k) := by
  refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
  simp only [gaussianSampleCov_apply]
  refine measurable_const.mul (Finset.measurable_sum _ fun t _ ↦ ?_)
  exact ((measurable_pi_apply i).comp (hY t)).mul ((measurable_pi_apply j).comp (hY t))

private lemma integral_coord_mul_multivariateGaussian_zero {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS : S.PosSemidef) (i j : n) :
    ∫ x : EuclideanSpace ℝ n, x i * x j ∂ProbabilityTheory.multivariateGaussian 0 S = S i j := by
  let γ := ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ n) S
  have hmem_i : MemLp (fun x : EuclideanSpace ℝ n ↦ x i) 2 γ := by
    simpa using (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' (IsGaussian.memLp_two_id (μ := γ))
  have hmem_j : MemLp (fun x : EuclideanSpace ℝ n ↦ x j) 2 γ := by
    simpa using (EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' (IsGaussian.memLp_two_id (μ := γ))
  have hmean_i : γ[fun x : EuclideanSpace ℝ n ↦ x i] = 0 := by
    change ∫ x : EuclideanSpace ℝ n, EuclideanSpace.proj (𝕜 := ℝ) i x ∂γ = 0
    rw [(EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_id_comm IsGaussian.integrable_id,
      ProbabilityTheory.integral_id_multivariateGaussian]
    simp
  have hmean_j : γ[fun x : EuclideanSpace ℝ n ↦ x j] = 0 := by
    change ∫ x : EuclideanSpace ℝ n, EuclideanSpace.proj (𝕜 := ℝ) j x ∂γ = 0
    rw [(EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_id_comm IsGaussian.integrable_id,
      ProbabilityTheory.integral_id_multivariateGaussian]
    simp
  have hcov := ProbabilityTheory.covariance_eq_sub hmem_i hmem_j
  rw [ProbabilityTheory.covariance_eval_multivariateGaussian hS i j, hmean_i, hmean_j,
    mul_zero, sub_zero] at hcov
  exact hcov.symm

private lemma integrable_coord_mul_multivariateGaussian {n : Type*} [Fintype n] [DecidableEq n]
    (m : EuclideanSpace ℝ n) (S : Matrix n n ℝ) (i j : n) :
    Integrable (fun x : EuclideanSpace ℝ n ↦ x i * x j)
      (ProbabilityTheory.multivariateGaussian m S) := by
  let γ := ProbabilityTheory.multivariateGaussian m S
  have hmem_i : MemLp (fun x : EuclideanSpace ℝ n ↦ x i) 2 γ := by
    simpa using (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' (IsGaussian.memLp_two_id (μ := γ))
  have hmem_j : MemLp (fun x : EuclideanSpace ℝ n ↦ x j) 2 γ := by
    simpa using (EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' (IsGaussian.memLp_two_id (μ := γ))
  exact hmem_i.integrable_mul hmem_j

/-- **Almost-sure convergence of the Gaussian empirical sample covariance matrix**: for i.i.d.
centered multivariate Gaussian observations `Y t ~ N(0, S)`, `gaussianSampleCov Y k → S` almost
surely as $k \to \infty$ by Kolmogorov's strong law of large numbers. -/
theorem ae_tendsto_gaussianSampleCov {Ω n : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype n] [DecidableEq n]
    {Y : ℕ → Ω → (n → ℝ)} {S : Matrix n n ℝ} (hS : S.PosSemidef)
    (hindep : ProbabilityTheory.iIndepFun Y P)
    (hlaw : ∀ t : ℕ, ProbabilityTheory.HasLaw (fun ω ↦ WithLp.toLp 2 (Y t ω))
      (ProbabilityTheory.multivariateGaussian 0 S) P) :
    ∀ᵐ ω ∂P, Filter.Tendsto (fun k ↦ gaussianSampleCov Y k ω) Filter.atTop (nhds S) := by
  have hentry : ∀ i j : n, ∀ᵐ ω ∂P,
      Filter.Tendsto (fun k ↦ gaussianSampleCov Y k ω i j) Filter.atTop (nhds (S i j)) := by
    intro i j
    let Z : ℕ → Ω → ℝ := fun t ω ↦ Y t ω i * Y t ω j
    have hint0 : Integrable (Z 0) P :=
      (hlaw 0).integrable_comp (integrable_coord_mul_multivariateGaussian 0 S i j)
    have hindepZ : Pairwise fun s t ↦ IndepFun (Z s) (Z t) P := by
      intro s t hst
      have g_meas : Measurable (fun v : n → ℝ ↦ v i * v j) :=
        (measurable_pi_apply i).mul (measurable_pi_apply j)
      exact (hindep.indepFun hst).comp g_meas g_meas
    have hidentZ : ∀ t : ℕ, IdentDistrib (Z t) (Z 0) P P := by
      intro t
      have g_meas : Measurable (fun x : EuclideanSpace ℝ n ↦ x i * x j) :=
        (EuclideanSpace.proj i).continuous.measurable.mul
          (EuclideanSpace.proj j).continuous.measurable
      exact ((hlaw t).identDistrib (hlaw 0)).comp g_meas
    have hmean0 : ∫ ω, Z 0 ω ∂P = S i j := by
      have h := (hlaw 0).integral_comp
        (integrable_coord_mul_multivariateGaussian 0 S i j).aestronglyMeasurable
      change ∫ ω, ((fun x : EuclideanSpace ℝ n ↦ x i * x j) ∘
        fun ω ↦ WithLp.toLp 2 (Y 0 ω)) ω ∂P = S i j
      rw [h, integral_coord_mul_multivariateGaussian_zero hS i j]
    have hslln := ProbabilityTheory.strong_law_ae_real Z hint0 hindepZ hidentZ
    rw [hmean0] at hslln
    filter_upwards [hslln] with ω hω
    simpa [Z, gaussianSampleCov_apply, div_eq_inv_mul] using hω
  have hentry' : ∀ᵐ ω ∂P, ∀ i j : n,
      Filter.Tendsto (fun k ↦ gaussianSampleCov Y k ω i j) Filter.atTop (nhds (S i j)) :=
    eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ hentry i j
  filter_upwards [hentry'] with ω hω
  exact tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ hω i j

/-- **Unconditional consistency of the individual Gaussian MDI test (Section 3.3.1 & Appendix D,
line 682)**: for i.i.d. centered multivariate Gaussian observations `Y t ~ N(0, S)` with
`S.PosDef` and nonzero cross-block covariance `S i j ≠ 0` (`i ∈ a`, `j ∉ a`), the type-II error
probability `P.real {ω | τ < mdiPValue k (gaussianSampleCov Y k ω) a}` converges to `0` as
$k \to \infty$ for every rejection threshold `τ > 0`. -/
theorem tendsto_prob_mdiPValue_gaussianSampleCov_gt_zero {Ω n : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype n] [DecidableEq n]
    {Y : ℕ → Ω → (n → ℝ)} (hY : ∀ t, Measurable (Y t))
    {S : Matrix n n ℝ} (hS : S.PosDef) (a : Finset n)
    (hindep : ProbabilityTheory.iIndepFun Y P)
    (hlaw : ∀ t : ℕ, ProbabilityTheory.HasLaw (fun ω ↦ WithLp.toLp 2 (Y t ω))
      (ProbabilityTheory.multivariateGaussian 0 S) P)
    (hoff : ∃ i ∈ a, ∃ j ∉ a, S i j ≠ 0) {τ : ℝ} (hτ : 0 < τ) :
    Filter.Tendsto (fun k ↦ P.real {ω | τ < mdiPValue k (gaussianSampleCov Y k ω) a})
      Filter.atTop (nhds 0) :=
  tendsto_prob_mdiPValue_gt_zero_of_ae_tendsto
    (measurable_gaussianSampleCov hY)
    (ae_tendsto_gaussianSampleCov hS.posSemidef hindep hlaw)
    hS hoff hτ

end Consistency

end Papers.arxiv_2306_12984
