module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kim Klinger-Logan, Ksenia Fedosova,
   "Shifted convolution sums motivated by string theory", arXiv:2307.03144,
   https://arxiv.org/abs/2307.03144, DOI: https://doi.org/10.1016/j.jnt.2024.01.012. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.ShiftedDivisorConjectures
public import Papers.arxiv_2307_03144.Defs

/-!
# Formal Analytic-Continuation Evaluations and Shifted-Convolution Conjectures (`arXiv:2307.03144`)

This module formalizes the formal analytic-continuation-interchange calculations, weight-kernel
decompositions, and open-conjecture connections from Section 1 of Ksenia Fedosova and Kim
Klinger-Logan, *"Shifted convolution sums motivated by string theory"* (`arXiv:2307.03144`,
`Draft3.tex`):

1. **Formal interchange evaluators (`formalPolyEval`, `formalLogEval`)**: closed forms of the
   meromorphically continued principal terms from `\eqref{eq:false_equation1}` and
   `\eqref{eq:false_equation2}` together with their special values at `(r₁, r₂) = (2, 2)` and
   `(0, 0)`.
2. **Exact weight-kernel decompositions**: monomial decompositions of the Chester--Green--Pufu--
   Wang--Wen kernel (`chesterKernel_eq_decomp`), both kernels of Conjecture 1.3
   (`fklKernel₁_eq_decomp`, `fklKernel₁_cast_eq_decomp`, `fklKernel₂_eq_decomp`), and the general
   Footnote 3 family (`footnote3Kernel`, `fklKernel₁_eq_footnote3Kernel`,
   `fklKernel₂_eq_footnote3Kernel`).
3. **Formal-interchange algebra**: unconditional finite linear-combination identities recovering
   the right-hand sides of `\eqref{eq:Chester_conjecture}` (`formal_eval_chester`), Conjecture 1.3
   (`formal_eval_fkl_first`, `formal_eval_fkl_second`), and Footnote 3 (`formal_eval_footnote3`),
   plus their `LinearMap` derivation corollaries (`linearMap_eval_*`).
4. **Canonical open-conjecture bridges**: exact equivalences linking
   `ArithmeticFunction.ChesterShiftedConvolutionConjecture`,
   `ArithmeticFunction.FedosovaKlingerLoganFirstConjecture`,
   `ArithmeticFunction.FedosovaKlingerLoganSecondConjecture`, and
   `ArithmeticFunction.FedosovaKlingerLoganZeroConjecture` to the paper's `intSigma` statements,
   together with unconditional `intSigma` summability.

## Main declarations

- `Papers.«arxiv-2307.03144».formalPolyEval`, `Papers.«arxiv-2307.03144».formalLogEval`,
  `Papers.«arxiv-2307.03144».footnote3Kernel`
- `Papers.«arxiv-2307.03144».chesterKernel_eq_decomp`,
  `Papers.«arxiv-2307.03144».fklKernel₁_eq_decomp`,
  `Papers.«arxiv-2307.03144».fklKernel₁_cast_eq_decomp`,
  `Papers.«arxiv-2307.03144».fklKernel₂_eq_decomp`
- `Papers.«arxiv-2307.03144».formal_eval_chester`,
  `Papers.«arxiv-2307.03144».formal_eval_fkl_first`,
  `Papers.«arxiv-2307.03144».formal_eval_fkl_second`,
  `Papers.«arxiv-2307.03144».formal_eval_footnote3`
- `Papers.«arxiv-2307.03144».linearMap_eval_chester`,
  `Papers.«arxiv-2307.03144».linearMap_eval_fkl_first`,
  `Papers.«arxiv-2307.03144».linearMap_eval_fkl_second`,
  `Papers.«arxiv-2307.03144».linearMap_eval_footnote3`
- `Papers.«arxiv-2307.03144».chesterShiftedConvolutionConjecture_iff_intSigma`,
  `Papers.«arxiv-2307.03144».fklFirstConjecture_iff_intSigma`,
  `Papers.«arxiv-2307.03144».fklSecondConjecture_iff_intSigma`,
  `Papers.«arxiv-2307.03144».fklZeroConjecture_iff_intSigma`

## Source correspondence

- `Draft3.tex` (`arXiv:2307.03144`), Section 1:
  - `\eqref{eq:Chester_conjecture}` (Eq. (1.1), L101–110): `chesterKernel_eq_decomp`,
    `formal_eval_chester`, `linearMap_eval_chester`, `summable_chesterShiftedConv_intSigma`,
    `chesterShiftedConvolutionConjecture_iff_intSigma`.
  - `\eqref{eq:false_equation1a}`–`\eqref{eq:false_equation1}` (L164–174): `formalPolyEval`.
  - `\eqref{eq:false_equation2}` (L207–218): `formalLogEval`.
  - Conjecture 1.3 (`\label{conj:zeros}`, `\eqref{eq:divisor_formula_1}`, L220–236):
    `fklKernel₁_eq_decomp`, `fklKernel₁_cast_eq_decomp`, `fklKernel₂_eq_decomp`,
    `formal_eval_fkl_first`, `formal_eval_fkl_second`, `linearMap_eval_fkl_first`,
    `linearMap_eval_fkl_second`, `summable_fklFirst_intSigma`, `summable_fklSecond_intSigma`,
    `fklFirstConjecture_iff_intSigma`, `fklSecondConjecture_iff_intSigma`,
    `fklZeroConjecture_iff_intSigma`.
  - Footnote 3 (L237–245): `footnote3Kernel`, `fklKernel₁_eq_footnote3Kernel`,
    `fklKernel₂_eq_footnote3Kernel`, `formal_eval_footnote3`, `linearMap_eval_footnote3`.
-/

public section

namespace Papers.arxiv_2307_03144

open Complex Real Finset ArithmeticFunction

/-! ### 1. Formal Analytic-Continuation-Interchange Evaluators -/

private lemma riemannZeta_neg_two : riemannZeta (-2 : ℂ) = 0 := by
  have h := riemannZeta_neg_two_mul_nat_add_one 0; norm_num at h; exact h

private lemma log_four_pi_sq_mul_abs {n : ℤ} (hn : n ≠ 0) :
    Real.log (4 * Real.pi ^ 2 * |(n : ℝ)|) =
      2 * Real.log (2 * Real.pi) + Real.log |(n : ℝ)| := by
  have hn_pos : 0 < |(n : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn)
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have h4 : 4 * Real.pi ^ 2 = (2 * Real.pi) ^ 2 := by ring
  rw [h4, Real.log_mul (pow_pos h2pi_pos 2).ne' hn_pos.ne', Real.log_pow]; norm_num

private lemma log_sqrt_abs_div_two_pi {n : ℤ} (hn : n ≠ 0) :
    Real.log (Real.sqrt |(n : ℝ)| / (2 * Real.pi)) =
      Real.log |(n : ℝ)| / 2 - Real.log (2 * Real.pi) := by
  have hn_pos : 0 < |(n : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn)
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  rw [Real.log_div (Real.sqrt_pos.mpr hn_pos).ne' h2pi_pos.ne', Real.log_sqrt hn_pos.le]

/-- Formal analytic-continuation-interchange value (`\eqref{eq:false_equation1}`) assigned to
$\sum_{n_1 + n_2 = n} \sigma_{r_1}(n_1)\,\sigma_{r_2}(n_2)\,n_2^P$ when $r_2 \in 2\mathbb{Z}$ and
$r_2 + P \in \mathbb{N}_0$. -/
noncomputable def formalPolyEval (n : ℤ) (r₁ : ℂ) (r₂ P : ℤ) : ℂ :=
  -(n : ℂ) ^ P * intSigma (r₂ : ℂ) n * riemannZeta (-r₁) +
    if r₂ + P = 0 then -riemannZeta (r₂ : ℂ) * intSigma r₁ n else 0

/-- Definitional unfolding of `formalPolyEval`. -/
theorem formalPolyEval_def (n : ℤ) (r₁ : ℂ) (r₂ P : ℤ) :
    formalPolyEval n r₁ r₂ P =
      -(n : ℂ) ^ P * intSigma (r₂ : ℂ) n * riemannZeta (-r₁) +
        if r₂ + P = 0 then -riemannZeta (r₂ : ℂ) * intSigma r₁ n else 0 := by rfl

/-- Evaluation of `formalPolyEval` at `n = 0`. -/
@[simp, grind =]
theorem formalPolyEval_zero_left (r₁ : ℂ) (r₂ P : ℤ) : formalPolyEval 0 r₁ r₂ P = 0 := by
  rw [formalPolyEval_def]; split_ifs <;> simp

/-- Evaluation of `formalPolyEval` when `r₂ + P = 0`. -/
theorem formalPolyEval_of_add_eq_zero (n : ℤ) (r₁ : ℂ) {r₂ P : ℤ} (h : r₂ + P = 0) :
    formalPolyEval n r₁ r₂ P =
      -(n : ℂ) ^ P * intSigma (r₂ : ℂ) n * riemannZeta (-r₁) -
        riemannZeta (r₂ : ℂ) * intSigma r₁ n := by
  rw [formalPolyEval_def, ite_eq_left h]; ring

/-- Evaluation of `formalPolyEval` when `r₂ + P ≠ 0`. -/
theorem formalPolyEval_of_add_ne_zero (n : ℤ) (r₁ : ℂ) {r₂ P : ℤ} (h : r₂ + P ≠ 0) :
    formalPolyEval n r₁ r₂ P =
      -(n : ℂ) ^ P * intSigma (r₂ : ℂ) n * riemannZeta (-r₁) := by
  rw [formalPolyEval_def, ite_eq_right h, add_zero]

/-- Special value `formalPolyEval n 2 2 0 = 0` (since `riemannZeta (-2) = 0`). -/
@[simp]
theorem formalPolyEval_two_two_zero (n : ℤ) : formalPolyEval n 2 2 0 = 0 := by
  rw [formalPolyEval_of_add_ne_zero n 2 (by omega), riemannZeta_neg_two, mul_zero]

/-- Special value `formalPolyEval n 2 2 (-1) = 0` (since `riemannZeta (-2) = 0`). -/
@[simp]
theorem formalPolyEval_two_two_neg_one (n : ℤ) : formalPolyEval n 2 2 (-1) = 0 := by
  rw [formalPolyEval_of_add_ne_zero n 2 (by omega), riemannZeta_neg_two, mul_zero]

/-- Special value `formalPolyEval n 2 2 (-2) = -riemannZeta 2 * intSigma 2 n`. -/
@[simp]
theorem formalPolyEval_two_two_neg_two (n : ℤ) :
    formalPolyEval n 2 2 (-2) = -riemannZeta 2 * intSigma 2 n := by
  rw [formalPolyEval_of_add_eq_zero n 2 (by omega), riemannZeta_neg_two]; norm_num

/-- Special value `formalPolyEval n 0 0 0 = intSigma 0 n` (since `riemannZeta 0 = -1 / 2`). -/
@[simp]
theorem formalPolyEval_zero_zero_zero (n : ℤ) : formalPolyEval n 0 0 0 = intSigma 0 n := by
  rw [formalPolyEval_of_add_eq_zero n 0 (by omega)]
  simp only [Int.cast_zero, zpow_zero, neg_zero, riemannZeta_zero]; ring

/-- Special value `formalPolyEval n 0 0 P = (1 / 2) * n ^ P * intSigma 0 n` for `P ≠ 0`. -/
theorem formalPolyEval_zero_zero_of_ne_zero (n : ℤ) {P : ℤ} (hP : P ≠ 0) :
    formalPolyEval n 0 0 P = (1 / 2 : ℂ) * (n : ℂ) ^ P * intSigma 0 n := by
  rw [formalPolyEval_of_add_ne_zero n 0 (by omega)]
  simp only [Int.cast_zero, neg_zero, riemannZeta_zero]; ring

/-- Formal analytic-continuation-interchange value (`\eqref{eq:false_equation2}`) assigned to
$\sum_{n_1 + n_2 = n} \sigma_{r_1}(n_1)\,\sigma_{r_2}(n_2)\,n_2^Q \log |n_2|$ on the three
regimes `0 < Q ∧ 0 < r₂ + Q`, `Q = 0 ∧ r₁ = 0 ∧ r₂ = 0`, and `Q = 0 ∧ 0 < r₁ ∧ 0 < r₂`. -/
noncomputable def formalLogEval (n : ℤ) (r₁ r₂ Q : ℤ) : ℂ :=
  if 0 < Q ∧ 0 < r₂ + Q then
    -riemannZeta (-(r₁ : ℂ)) * intSigma (r₂ : ℂ) n * (n : ℂ) ^ Q * (Real.log |(n : ℝ)| : ℂ)
  else if Q = 0 ∧ r₁ = 0 ∧ r₂ = 0 then
    ((Real.log |(n : ℝ)| : ℂ) / 2 - (Real.log (2 * Real.pi) : ℂ)) * intSigma 0 n
  else if Q = 0 ∧ 0 < r₁ ∧ 0 < r₂ then
    intSigma (r₁ : ℂ) n * deriv riemannZeta (-(r₂ : ℂ))
  else 0

/-- Definitional unfolding of `formalLogEval`. -/
theorem formalLogEval_def (n : ℤ) (r₁ r₂ Q : ℤ) :
    formalLogEval n r₁ r₂ Q =
      if 0 < Q ∧ 0 < r₂ + Q then
        -riemannZeta (-(r₁ : ℂ)) * intSigma (r₂ : ℂ) n * (n : ℂ) ^ Q * (Real.log |(n : ℝ)| : ℂ)
      else if Q = 0 ∧ r₁ = 0 ∧ r₂ = 0 then
        ((Real.log |(n : ℝ)| : ℂ) / 2 - (Real.log (2 * Real.pi) : ℂ)) * intSigma 0 n
      else if Q = 0 ∧ 0 < r₁ ∧ 0 < r₂ then
        intSigma (r₁ : ℂ) n * deriv riemannZeta (-(r₂ : ℂ))
      else 0 := by rfl

/-- Evaluation of `formalLogEval` at `n = 0`. -/
@[simp, grind =]
theorem formalLogEval_zero_left (r₁ r₂ Q : ℤ) : formalLogEval 0 r₁ r₂ Q = 0 := by
  rw [formalLogEval_def]; split_ifs <;> simp

/-- Evaluation of `formalLogEval` in the first branch `0 < Q` and `0 < r₂ + Q`. -/
theorem formalLogEval_of_pos (n r₁ : ℤ) {r₂ Q : ℤ} (hQ : 0 < Q) (hrQ : 0 < r₂ + Q) :
    formalLogEval n r₁ r₂ Q =
      -riemannZeta (-(r₁ : ℂ)) * intSigma (r₂ : ℂ) n * (n : ℂ) ^ Q * (Real.log |(n : ℝ)| : ℂ) := by
  rw [formalLogEval_def, ite_eq_left ⟨hQ, hrQ⟩]

/-- Evaluation of `formalLogEval` in the `(0, 0, 0)` branch. -/
@[simp]
theorem formalLogEval_zero_zero_zero (n : ℤ) :
    formalLogEval n 0 0 0 =
      ((Real.log |(n : ℝ)| : ℂ) / 2 - (Real.log (2 * Real.pi) : ℂ)) * intSigma 0 n := by
  rw [formalLogEval_def, ite_eq_right (by omega), ite_eq_left ⟨rfl, rfl, rfl⟩]

/-- Evaluation of `formalLogEval` in the `Q = 0`, `0 < r₁`, `0 < r₂` branch. -/
theorem formalLogEval_zero_of_pos (n : ℤ) {r₁ r₂ : ℤ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    formalLogEval n r₁ r₂ 0 = intSigma (r₁ : ℂ) n * deriv riemannZeta (-(r₂ : ℂ)) := by
  rw [formalLogEval_def, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left ⟨rfl, hr₁, hr₂⟩]

/-- Special value `formalLogEval n 2 2 0 = intSigma 2 n * deriv riemannZeta (-2)`. -/
@[simp]
theorem formalLogEval_two_two_zero (n : ℤ) :
    formalLogEval n 2 2 0 = intSigma 2 n * deriv riemannZeta (-2) := by
  rw [formalLogEval_zero_of_pos n (by omega) (by omega)]; norm_num

/-- Special value `formalLogEval n 2 2 1 = 0` (since `riemannZeta (-2) = 0`). -/
@[simp]
theorem formalLogEval_two_two_one (n : ℤ) : formalLogEval n 2 2 1 = 0 := by
  rw [formalLogEval_of_pos n 2 (by omega) (by omega)]; norm_num [riemannZeta_neg_two]

/-- Special value `formalLogEval n 0 0 Q = (1 / 2) * intSigma 0 n * n ^ Q * log |n|` for `0 < Q`. -/
theorem formalLogEval_zero_zero_of_pos (n : ℤ) {Q : ℤ} (hQ : 0 < Q) :
    formalLogEval n 0 0 Q =
      (1 / 2 : ℂ) * intSigma 0 n * (n : ℂ) ^ Q * (Real.log |(n : ℝ)| : ℂ) := by
  rw [formalLogEval_of_pos n 0 hQ (by omega)]
  simp only [Int.cast_zero, neg_zero, riemannZeta_zero]; ring

/-! ### 2. Exact Weight-Kernel Decompositions -/

/-- Monomial decomposition of `(chesterKernel n n₁ n₂ : ℂ)` matching the formal-interchange
summands of `\eqref{eq:Chester_conjecture}`. -/
theorem chesterKernel_eq_decomp (n n₁ n₂ : ℤ) :
    (chesterKernel n n₁ n₂ : ℂ) =
      30 * (n₂ : ℂ) ^ (0 : ℤ)
        - ((n : ℂ) ^ 2 / 4) * (n₁ : ℂ) ^ (-2 : ℤ)
        - ((n : ℂ) ^ 2 / 4) * (n₂ : ℂ) ^ (-2 : ℤ)
        - 3 * (n : ℂ) * (n₁ : ℂ) ^ (-1 : ℤ)
        - 3 * (n : ℂ) * (n₂ : ℂ) ^ (-1 : ℤ)
        + 15 * ((n₁ : ℂ) ^ (0 : ℤ) * (Real.log |(n₁ : ℝ)| : ℂ))
        - (30 / (n : ℂ)) * ((n₁ : ℂ) ^ (1 : ℤ) * (Real.log |(n₁ : ℝ)| : ℂ))
        + 15 * ((n₂ : ℂ) ^ (0 : ℤ) * (Real.log |(n₂ : ℝ)| : ℂ))
        - (30 / (n : ℂ)) * ((n₂ : ℂ) ^ (1 : ℤ) * (Real.log |(n₂ : ℝ)| : ℂ)) := by
  rw [chesterKernel_def]; push_cast
  simp only [zpow_zero, zpow_one, zpow_neg, zpow_two, div_eq_mul_inv]; ring

/-- Real-valued decomposition of the first kernel of Conjecture 1.3 (`\eqref{eq:divisor_formula_1}`)
on shifted pairs `n₁ + n₂ = n` with `n, n₁, n₂ ≠ 0`. -/
theorem fklKernel₁_eq_decomp {n n₁ n₂ : ℤ} (hn : n ≠ 0) (hn₁ : n₁ ≠ 0) (hn₂ : n₂ ≠ 0)
    (hadd : n₁ + n₂ = n) :
    fedosovaKlingerLoganKernel₁ n n₁ n₂ =
      2 + (1 - 2 * (n₁ : ℝ) / (n : ℝ)) * Real.log |(n₁ : ℝ)|
        + (1 - 2 * (n₂ : ℝ) / (n : ℝ)) * Real.log |(n₂ : ℝ)| := by
  have hnR : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hn₁_pos : 0 < |(n₁ : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn₁)
  have hn₂_pos : 0 < |(n₂ : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn₂)
  have hcast : (n₁ : ℝ) + (n₂ : ℝ) = (n : ℝ) := by exact_mod_cast hadd
  have hc₁ : ((n₂ : ℝ) - (n₁ : ℝ)) / (n : ℝ) = 1 - 2 * (n₁ : ℝ) / (n : ℝ) := by
    field_simp [hnR]; linarith
  have hc₂ : -(((n₂ : ℝ) - (n₁ : ℝ)) / (n : ℝ)) = 1 - 2 * (n₂ : ℝ) / (n : ℝ) := by
    field_simp [hnR]; linarith
  rw [fedosovaKlingerLoganKernel₁_def, Real.log_div hn₁_pos.ne' hn₂_pos.ne']
  calc 2 + ((n₂ : ℝ) - (n₁ : ℝ)) / (n : ℝ) * (Real.log |(n₁ : ℝ)| - Real.log |(n₂ : ℝ)|)
      = 2 + (((n₂ : ℝ) - (n₁ : ℝ)) / (n : ℝ)) * Real.log |(n₁ : ℝ)|
          + (-(((n₂ : ℝ) - (n₁ : ℝ)) / (n : ℝ))) * Real.log |(n₂ : ℝ)| := by ring
    _ = 2 + (1 - 2 * (n₁ : ℝ) / (n : ℝ)) * Real.log |(n₁ : ℝ)|
          + (1 - 2 * (n₂ : ℝ) / (n : ℝ)) * Real.log |(n₂ : ℝ)| := by rw [hc₂, hc₁]

/-- Complex monomial decomposition of `(fedosovaKlingerLoganKernel₁ n n₁ n₂ : ℂ)` on shifted pairs
`n₁ + n₂ = n` with `n, n₁, n₂ ≠ 0`. -/
theorem fklKernel₁_cast_eq_decomp {n n₁ n₂ : ℤ} (hn : n ≠ 0) (hn₁ : n₁ ≠ 0) (hn₂ : n₂ ≠ 0)
    (hadd : n₁ + n₂ = n) :
    (fedosovaKlingerLoganKernel₁ n n₁ n₂ : ℂ) =
      2 * (n₂ : ℂ) ^ (0 : ℤ)
        + ((n₁ : ℂ) ^ (0 : ℤ) * (Real.log |(n₁ : ℝ)| : ℂ)
          - (2 / (n : ℂ)) * ((n₁ : ℂ) ^ (1 : ℤ) * (Real.log |(n₁ : ℝ)| : ℂ)))
        + ((n₂ : ℂ) ^ (0 : ℤ) * (Real.log |(n₂ : ℝ)| : ℂ)
          - (2 / (n : ℂ)) * ((n₂ : ℂ) ^ (1 : ℤ) * (Real.log |(n₂ : ℝ)| : ℂ))) := by
  rw [fklKernel₁_eq_decomp hn hn₁ hn₂ hadd]; push_cast
  simp only [zpow_zero, zpow_one, div_eq_mul_inv]; ring

/-- Complex monomial decomposition of `(fedosovaKlingerLoganKernel₂ n n₁ n₂ : ℂ)` matching the
formal-interchange summands of the second identity of Conjecture 1.3. -/
theorem fklKernel₂_eq_decomp (n n₁ n₂ : ℤ) :
    (fedosovaKlingerLoganKernel₂ n n₁ n₂ : ℂ) =
      (11 / 3 : ℂ) * (n₁ : ℂ) ^ (0 : ℤ)
        - (20 / (n : ℂ)) * (n₁ : ℂ) ^ (1 : ℤ)
        + (20 / (n : ℂ) ^ 2) * (n₁ : ℂ) ^ (2 : ℤ)
        + ((n₁ : ℂ) ^ (0 : ℤ) * (Real.log |(n₁ : ℝ)| : ℂ)
          - (12 / (n : ℂ)) * ((n₁ : ℂ) ^ (1 : ℤ) * (Real.log |(n₁ : ℝ)| : ℂ))
          + (30 / (n : ℂ) ^ 2) * ((n₁ : ℂ) ^ (2 : ℤ) * (Real.log |(n₁ : ℝ)| : ℂ))
          - (20 / (n : ℂ) ^ 3) * ((n₁ : ℂ) ^ (3 : ℤ) * (Real.log |(n₁ : ℝ)| : ℂ)))
        + ((n₂ : ℂ) ^ (0 : ℤ) * (Real.log |(n₂ : ℝ)| : ℂ)
          - (12 / (n : ℂ)) * ((n₂ : ℂ) ^ (1 : ℤ) * (Real.log |(n₂ : ℝ)| : ℂ))
          + (30 / (n : ℂ) ^ 2) * ((n₂ : ℂ) ^ (2 : ℤ) * (Real.log |(n₂ : ℝ)| : ℂ))
          - (20 / (n : ℂ) ^ 3) * ((n₂ : ℂ) ^ (3 : ℤ) * (Real.log |(n₂ : ℝ)| : ℂ))) := by
  rw [fedosovaKlingerLoganKernel₂_def]; push_cast
  have hz2 (z : ℂ) : z ^ (2 : ℤ) = z ^ 2 := by norm_cast
  have hz3 (z : ℂ) : z ^ (3 : ℤ) = z ^ 3 := by norm_cast
  simp only [zpow_zero, zpow_one, hz2, hz3, div_eq_mul_inv]; ring

/-- Polynomial-logarithmic weight kernel of Footnote 3 (`Draft3.tex`, Section 1):
$\varphi(n_1, n_2) = \sum_{j = 0}^d \bigl(a_j n_1^j + b_j n_2^j + c_j n_1^j \log |n_1|
  + e_j n_2^j \log |n_2|\bigr)$. -/
noncomputable def footnote3Kernel (d : ℕ) (a b c e : ℕ → ℂ) (n₁ n₂ : ℤ) : ℂ :=
  ∑ j ∈ Finset.range (d + 1),
    (a j * (n₁ : ℂ) ^ (j : ℤ) + b j * (n₂ : ℂ) ^ (j : ℤ) +
      c j * ((n₁ : ℂ) ^ (j : ℤ) * (Real.log |(n₁ : ℝ)| : ℂ)) +
      e j * ((n₂ : ℂ) ^ (j : ℤ) * (Real.log |(n₂ : ℝ)| : ℂ)))

/-- Definitional unfolding of `footnote3Kernel`. -/
theorem footnote3Kernel_def (d : ℕ) (a b c e : ℕ → ℂ) (n₁ n₂ : ℤ) :
    footnote3Kernel d a b c e n₁ n₂ =
      ∑ j ∈ Finset.range (d + 1),
        (a j * (n₁ : ℂ) ^ (j : ℤ) + b j * (n₂ : ℂ) ^ (j : ℤ) +
          c j * ((n₁ : ℂ) ^ (j : ℤ) * (Real.log |(n₁ : ℝ)| : ℂ)) +
          e j * ((n₂ : ℂ) ^ (j : ℤ) * (Real.log |(n₂ : ℝ)| : ℂ))) := by rfl

/-- The first kernel of Conjecture 1.3 is a degree-`1` instance of `footnote3Kernel` on shifted
pairs `n₁ + n₂ = n` with `n, n₁, n₂ ≠ 0`. -/
theorem fklKernel₁_eq_footnote3Kernel {n n₁ n₂ : ℤ} (hn : n ≠ 0) (hn₁ : n₁ ≠ 0) (hn₂ : n₂ ≠ 0)
    (hadd : n₁ + n₂ = n) :
    (fedosovaKlingerLoganKernel₁ n n₁ n₂ : ℂ) =
      footnote3Kernel 1
        (fun | 0 => 2 | _ => 0)
        (fun _ ↦ 0)
        (fun | 0 => 1 | 1 => -(2 / (n : ℂ)) | _ => 0)
        (fun | 0 => 1 | 1 => -(2 / (n : ℂ)) | _ => 0)
        n₁ n₂ := by
  rw [fklKernel₁_cast_eq_decomp hn hn₁ hn₂ hadd, footnote3Kernel_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
    zpow_zero, zpow_one]; ring

/-- The second kernel of Conjecture 1.3 is a degree-`3` instance of `footnote3Kernel`. -/
theorem fklKernel₂_eq_footnote3Kernel (n n₁ n₂ : ℤ) :
    (fedosovaKlingerLoganKernel₂ n n₁ n₂ : ℂ) =
      footnote3Kernel 3
        (fun | 0 => 11 / 3 | 1 => -(20 / (n : ℂ)) | 2 => 20 / (n : ℂ) ^ 2 | _ => 0)
        (fun _ ↦ 0)
        (fun | 0 => 1 | 1 => -(12 / (n : ℂ)) | 2 => 30 / (n : ℂ) ^ 2
             | 3 => -(20 / (n : ℂ) ^ 3) | _ => 0)
        (fun | 0 => 1 | 1 => -(12 / (n : ℂ)) | 2 => 30 / (n : ℂ) ^ 2
             | 3 => -(20 / (n : ℂ) ^ 3) | _ => 0)
        n₁ n₂ := by
  rw [fklKernel₂_eq_decomp, footnote3Kernel_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat]; ring

/-! ### 3. Unconditional Formal-Interchange Closed-Form Evaluations -/

/-- Exact formal-interchange evaluation recovering `\eqref{eq:Chester_conjecture}` (Eq. (1.1))
from `\eqref{eq:false_equation1}` and `\eqref{eq:false_equation2}`. -/
theorem formal_eval_chester (n : ℤ) :
    30 * formalPolyEval n 2 2 0
      - ((n : ℂ) ^ 2 / 4) * formalPolyEval n 2 2 (-2)
      - ((n : ℂ) ^ 2 / 4) * formalPolyEval n 2 2 (-2)
      - 3 * (n : ℂ) * formalPolyEval n 2 2 (-1)
      - 3 * (n : ℂ) * formalPolyEval n 2 2 (-1)
      + 15 * formalLogEval n 2 2 0 - (30 / (n : ℂ)) * formalLogEval n 2 2 1
      + 15 * formalLogEval n 2 2 0 - (30 / (n : ℂ)) * formalLogEval n 2 2 1 =
    2 * intSigma 2 n * (riemannZeta 2 * (n : ℂ) ^ 2 / 4 + 15 * deriv riemannZeta (-2)) := by
  simp only [formalPolyEval_two_two_zero, formalPolyEval_two_two_neg_one,
    formalPolyEval_two_two_neg_two, formalLogEval_two_two_zero, formalLogEval_two_two_one]
  ring

/-- Exact formal-interchange evaluation recovering the first identity of Conjecture 1.3
(`\eqref{eq:divisor_formula_1}`) from `\eqref{eq:false_equation1}` and
`\eqref{eq:false_equation2}`. -/
theorem formal_eval_fkl_first {n : ℤ} (hn : n ≠ 0) :
    2 * formalPolyEval n 0 0 0
      + (formalLogEval n 0 0 0 - (2 / (n : ℂ)) * formalLogEval n 0 0 1)
      + (formalLogEval n 0 0 0 - (2 / (n : ℂ)) * formalLogEval n 0 0 1) =
    intSigma 0 n * (2 - (Real.log (4 * Real.pi ^ 2 * |(n : ℝ)|) : ℂ)) := by
  have hnC : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
  rw [formalPolyEval_zero_zero_zero, formalLogEval_zero_zero_zero,
    formalLogEval_zero_zero_of_pos n (by omega : (0 : ℤ) < 1), zpow_one,
    log_four_pi_sq_mul_abs hn]
  push_cast; field_simp [hnC]; ring

/-- Exact formal-interchange evaluation recovering the second identity of Conjecture 1.3 from
`\eqref{eq:false_equation1}` and `\eqref{eq:false_equation2}`. -/
theorem formal_eval_fkl_second {n : ℤ} (hn : n ≠ 0) :
    (11 / 3 : ℂ) * formalPolyEval n 0 0 0
      - (20 / (n : ℂ)) * formalPolyEval n 0 0 1
      + (20 / (n : ℂ) ^ 2) * formalPolyEval n 0 0 2
      + 2 * (formalLogEval n 0 0 0 - (12 / (n : ℂ)) * formalLogEval n 0 0 1
        + (30 / (n : ℂ) ^ 2) * formalLogEval n 0 0 2
        - (20 / (n : ℂ) ^ 3) * formalLogEval n 0 0 3) =
    intSigma 0 n * ((11 / 3 : ℂ) - (Real.log (4 * Real.pi ^ 2 * |(n : ℝ)|) : ℂ)) := by
  have hnC : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hz2 : (n : ℂ) ^ (2 : ℤ) = (n : ℂ) ^ 2 := by norm_cast
  have hz3 : (n : ℂ) ^ (3 : ℤ) = (n : ℂ) ^ 3 := by norm_cast
  rw [formalPolyEval_zero_zero_zero,
    formalPolyEval_zero_zero_of_ne_zero n (by omega : (1 : ℤ) ≠ 0),
    formalPolyEval_zero_zero_of_ne_zero n (by omega : (2 : ℤ) ≠ 0),
    formalLogEval_zero_zero_zero,
    formalLogEval_zero_zero_of_pos n (by omega : (0 : ℤ) < 1),
    formalLogEval_zero_zero_of_pos n (by omega : (0 : ℤ) < 2),
    formalLogEval_zero_zero_of_pos n (by omega : (0 : ℤ) < 3),
    zpow_one, hz2, hz3, log_four_pi_sq_mul_abs hn]
  push_cast; field_simp [hnC]; ring

private lemma sum_range_succ_eq_zero_add_Icc {α : Type*} [AddCommMonoid α] (d : ℕ) (f : ℕ → α) :
    ∑ j ∈ Finset.range (d + 1), f j = f 0 + ∑ j ∈ Finset.Icc 1 d, f j := by
  rw [Finset.sum_range_succ', add_comm]; congr 1
  refine Finset.sum_nbij (· + 1) ?_ (fun _ _ _ _ h ↦ Nat.succ.inj h) ?_ (fun _ _ ↦ rfl)
  · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
  · intro j hj; rw [Finset.mem_coe, Finset.mem_Icc] at hj
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_range]; exact ⟨j - 1, by omega, by omega⟩

/-- Exact formal-interchange evaluation recovering Footnote 3 (`Draft3.tex`, Section 1) for any
degree `d : ℕ`, nonzero shift `n ≠ 0`, and complex coefficients `a b c e : ℕ → ℂ`. -/
theorem formal_eval_footnote3 (d : ℕ) {n : ℤ} (hn : n ≠ 0) (a b c e : ℕ → ℂ) :
    (∑ j ∈ Finset.range (d + 1),
      ((a j + b j) * formalPolyEval n 0 0 j + (c j + e j) * formalLogEval n 0 0 j)) =
    intSigma 0 n *
      (a 0 + b 0 + (c 0 + e 0) * (Real.log (Real.sqrt |(n : ℝ)| / (2 * Real.pi)) : ℂ) +
        (1 / 2 : ℂ) * ∑ j ∈ Finset.Icc 1 d,
          (a j + b j + (c j + e j) * (Real.log |(n : ℝ)| : ℂ)) * (n : ℂ) ^ j) := by
  rw [sum_range_succ_eq_zero_add_Icc]
  have h0 :
      (a 0 + b 0) * formalPolyEval n 0 0 (0 : ℕ) + (c 0 + e 0) * formalLogEval n 0 0 (0 : ℕ) =
        intSigma 0 n *
          (a 0 + b 0 + (c 0 + e 0) * (Real.log (Real.sqrt |(n : ℝ)| / (2 * Real.pi)) : ℂ)) := by
    simp only [Nat.cast_zero, formalPolyEval_zero_zero_zero, formalLogEval_zero_zero_zero,
      log_sqrt_abs_div_two_pi hn]; push_cast; ring
  have hpos :
      ∑ j ∈ Finset.Icc 1 d,
          ((a j + b j) * formalPolyEval n 0 0 j + (c j + e j) * formalLogEval n 0 0 j) =
        intSigma 0 n * ((1 / 2 : ℂ) * ∑ j ∈ Finset.Icc 1 d,
          (a j + b j + (c j + e j) * (Real.log |(n : ℝ)| : ℂ)) * (n : ℂ) ^ j) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_pos : (0 : ℤ) < (j : ℤ) := by have := (Finset.mem_Icc.mp hj).1; omega
    rw [formalPolyEval_zero_zero_of_ne_zero n hj_pos.ne',
      formalLogEval_zero_zero_of_pos n hj_pos, zpow_natCast]; ring
  rw [h0, hpos]; ring

/-! ### 4. Linear-Functional Formal-Interchange Derivations -/

/-- Formal-linearity derivation of `\eqref{eq:Chester_conjecture}`: any `ℂ`-linear functional `L`
on `ShiftedConvPair n → ℂ` assigning `formalPolyEval n 2 2 P` and `formalLogEval n 2 2 Q` to the
monomial terms of `chesterKernel` yields the right-hand side of Eq. (1.1). -/
theorem linearMap_eval_chester (n : ℤ) (L : (ShiftedConvPair n → ℂ) →ₗ[ℂ] ℂ)
    (hpoly₁ : ∀ P ∈ ({-2, -1} : Finset ℤ),
      L (fun p ↦ intSigma 2 p.fst * intSigma 2 p.snd * (p.fst : ℂ) ^ P) =
        formalPolyEval n 2 2 P)
    (hpoly₂ : ∀ P ∈ ({-2, -1, 0} : Finset ℤ),
      L (fun p ↦ intSigma 2 p.fst * intSigma 2 p.snd * (p.snd : ℂ) ^ P) =
        formalPolyEval n 2 2 P)
    (hlog₁ : ∀ Q ∈ ({0, 1} : Finset ℤ),
      L (fun p ↦ intSigma 2 p.fst * intSigma 2 p.snd *
          ((p.fst : ℂ) ^ Q * (Real.log |(p.fst : ℝ)| : ℂ))) =
        formalLogEval n 2 2 Q)
    (hlog₂ : ∀ Q ∈ ({0, 1} : Finset ℤ),
      L (fun p ↦ intSigma 2 p.fst * intSigma 2 p.snd *
          ((p.snd : ℂ) ^ Q * (Real.log |(p.snd : ℝ)| : ℂ))) =
        formalLogEval n 2 2 Q) :
    L (fun p ↦ (chesterKernel n p.fst p.snd : ℂ) * intSigma 2 p.fst * intSigma 2 p.snd) =
      2 * intSigma 2 n * (riemannZeta 2 * (n : ℂ) ^ 2 / 4 + 15 * deriv riemannZeta (-2)) := by
  let pf (P : ℤ) : ShiftedConvPair n → ℂ :=
    fun p ↦ intSigma 2 p.fst * intSigma 2 p.snd * (p.fst : ℂ) ^ P
  let ps (P : ℤ) : ShiftedConvPair n → ℂ :=
    fun p ↦ intSigma 2 p.fst * intSigma 2 p.snd * (p.snd : ℂ) ^ P
  let lf (Q : ℤ) : ShiftedConvPair n → ℂ :=
    fun p ↦ intSigma 2 p.fst * intSigma 2 p.snd * ((p.fst : ℂ) ^ Q * (Real.log |(p.fst : ℝ)| : ℂ))
  let ls (Q : ℤ) : ShiftedConvPair n → ℂ :=
    fun p ↦ intSigma 2 p.fst * intSigma 2 p.snd * ((p.snd : ℂ) ^ Q * (Real.log |(p.snd : ℝ)| : ℂ))
  have hfun : (fun p : ShiftedConvPair n ↦
        (chesterKernel n p.fst p.snd : ℂ) * intSigma 2 p.fst * intSigma 2 p.snd) =
      (30 : ℂ) • ps 0 - ((n : ℂ) ^ 2 / 4) • pf (-2) - ((n : ℂ) ^ 2 / 4) • ps (-2)
        - (3 * (n : ℂ)) • pf (-1) - (3 * (n : ℂ)) • ps (-1)
        + (15 : ℂ) • lf 0 - (30 / (n : ℂ)) • lf 1
        + (15 : ℂ) • ls 0 - (30 / (n : ℂ)) • ls 1 := by
    funext p; dsimp only [pf, ps, lf, ls]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, chesterKernel_eq_decomp]
    set s := intSigma 2 p.fst * intSigma 2 p.snd; ring
  rw [hfun]; simp only [map_add, map_sub, map_smul, smul_eq_mul]
  rw [hpoly₂ 0 (by decide), hpoly₁ (-2) (by decide), hpoly₂ (-2) (by decide),
    hpoly₁ (-1) (by decide), hpoly₂ (-1) (by decide), hlog₁ 0 (by decide), hlog₁ 1 (by decide),
    hlog₂ 0 (by decide), hlog₂ 1 (by decide)]
  exact formal_eval_chester n

/-- Formal-linearity derivation of the first identity of Conjecture 1.3
(`\eqref{eq:divisor_formula_1}`). -/
theorem linearMap_eval_fkl_first {n : ℤ} (hn : n ≠ 0) (L : (ShiftedConvPair n → ℂ) →ₗ[ℂ] ℂ)
    (hpoly₂ : L (fun p ↦ intSigma 0 p.fst * intSigma 0 p.snd * (p.snd : ℂ) ^ (0 : ℤ)) =
      formalPolyEval n 0 0 0)
    (hlog₁ : ∀ Q ∈ ({0, 1} : Finset ℤ),
      L (fun p ↦ intSigma 0 p.fst * intSigma 0 p.snd *
          ((p.fst : ℂ) ^ Q * (Real.log |(p.fst : ℝ)| : ℂ))) =
        formalLogEval n 0 0 Q)
    (hlog₂ : ∀ Q ∈ ({0, 1} : Finset ℤ),
      L (fun p ↦ intSigma 0 p.fst * intSigma 0 p.snd *
          ((p.snd : ℂ) ^ Q * (Real.log |(p.snd : ℝ)| : ℂ))) =
        formalLogEval n 0 0 Q) :
    L (fun p ↦ intSigma 0 p.fst * intSigma 0 p.snd *
        (fedosovaKlingerLoganKernel₁ n p.fst p.snd : ℂ)) =
      intSigma 0 n * (2 - (Real.log (4 * Real.pi ^ 2 * |(n : ℝ)|) : ℂ)) := by
  let ps0 : ShiftedConvPair n → ℂ :=
    fun p ↦ intSigma 0 p.fst * intSigma 0 p.snd * (p.snd : ℂ) ^ (0 : ℤ)
  let lf (Q : ℤ) : ShiftedConvPair n → ℂ :=
    fun p ↦ intSigma 0 p.fst * intSigma 0 p.snd * ((p.fst : ℂ) ^ Q * (Real.log |(p.fst : ℝ)| : ℂ))
  let ls (Q : ℤ) : ShiftedConvPair n → ℂ :=
    fun p ↦ intSigma 0 p.fst * intSigma 0 p.snd * ((p.snd : ℂ) ^ Q * (Real.log |(p.snd : ℝ)| : ℂ))
  have hfun : (fun p : ShiftedConvPair n ↦ intSigma 0 p.fst * intSigma 0 p.snd *
        (fedosovaKlingerLoganKernel₁ n p.fst p.snd : ℂ)) =
      (2 : ℂ) • ps0 + (lf 0 - (2 / (n : ℂ)) • lf 1) + (ls 0 - (2 / (n : ℂ)) • ls 1) := by
    funext p; dsimp only [ps0, lf, ls]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      fklKernel₁_cast_eq_decomp hn p.fst_ne_zero p.snd_ne_zero p.add_eq]
    set s := intSigma 0 p.fst * intSigma 0 p.snd; ring
  rw [hfun]; simp only [map_add, map_sub, map_smul, smul_eq_mul]
  rw [hpoly₂, hlog₁ 0 (by decide), hlog₁ 1 (by decide), hlog₂ 0 (by decide), hlog₂ 1 (by decide)]
  exact formal_eval_fkl_first hn

/-- Formal-linearity derivation of the second identity of Conjecture 1.3. -/
theorem linearMap_eval_fkl_second {n : ℤ} (hn : n ≠ 0) (L : (ShiftedConvPair n → ℂ) →ₗ[ℂ] ℂ)
    (hpoly₁ : ∀ P ∈ ({0, 1, 2} : Finset ℤ),
      L (fun p ↦ intSigma 0 p.fst * intSigma 0 p.snd * (p.fst : ℂ) ^ P) =
        formalPolyEval n 0 0 P)
    (hlog₁ : ∀ Q ∈ ({0, 1, 2, 3} : Finset ℤ),
      L (fun p ↦ intSigma 0 p.fst * intSigma 0 p.snd *
          ((p.fst : ℂ) ^ Q * (Real.log |(p.fst : ℝ)| : ℂ))) =
        formalLogEval n 0 0 Q)
    (hlog₂ : ∀ Q ∈ ({0, 1, 2, 3} : Finset ℤ),
      L (fun p ↦ intSigma 0 p.fst * intSigma 0 p.snd *
          ((p.snd : ℂ) ^ Q * (Real.log |(p.snd : ℝ)| : ℂ))) =
        formalLogEval n 0 0 Q) :
    L (fun p ↦ intSigma 0 p.fst * intSigma 0 p.snd *
        (fedosovaKlingerLoganKernel₂ n p.fst p.snd : ℂ)) =
      intSigma 0 n * ((11 / 3 : ℂ) - (Real.log (4 * Real.pi ^ 2 * |(n : ℝ)|) : ℂ)) := by
  let pf (P : ℤ) : ShiftedConvPair n → ℂ :=
    fun p ↦ intSigma 0 p.fst * intSigma 0 p.snd * (p.fst : ℂ) ^ P
  let lf (Q : ℤ) : ShiftedConvPair n → ℂ :=
    fun p ↦ intSigma 0 p.fst * intSigma 0 p.snd * ((p.fst : ℂ) ^ Q * (Real.log |(p.fst : ℝ)| : ℂ))
  let ls (Q : ℤ) : ShiftedConvPair n → ℂ :=
    fun p ↦ intSigma 0 p.fst * intSigma 0 p.snd * ((p.snd : ℂ) ^ Q * (Real.log |(p.snd : ℝ)| : ℂ))
  have hfun : (fun p : ShiftedConvPair n ↦ intSigma 0 p.fst * intSigma 0 p.snd *
        (fedosovaKlingerLoganKernel₂ n p.fst p.snd : ℂ)) =
      (11 / 3 : ℂ) • pf 0 - (20 / (n : ℂ)) • pf 1 + (20 / (n : ℂ) ^ 2) • pf 2
        + (lf 0 - (12 / (n : ℂ)) • lf 1 + (30 / (n : ℂ) ^ 2) • lf 2 - (20 / (n : ℂ) ^ 3) • lf 3)
        + (ls 0 - (12 / (n : ℂ)) • ls 1 + (30 / (n : ℂ) ^ 2) • ls 2 - (20 / (n : ℂ) ^ 3) • ls 3) :=
    by
      funext p; dsimp only [pf, lf, ls]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, fklKernel₂_eq_decomp]
      set s := intSigma 0 p.fst * intSigma 0 p.snd; ring
  rw [hfun]; simp only [map_add, map_sub, map_smul, smul_eq_mul]
  rw [hpoly₁ 0 (by decide), hpoly₁ 1 (by decide), hpoly₁ 2 (by decide),
    hlog₁ 0 (by decide), hlog₁ 1 (by decide), hlog₁ 2 (by decide), hlog₁ 3 (by decide),
    hlog₂ 0 (by decide), hlog₂ 1 (by decide), hlog₂ 2 (by decide), hlog₂ 3 (by decide),
    ← formal_eval_fkl_second hn]
  ring

/-- Formal-linearity derivation of Footnote 3 (`Draft3.tex`, Section 1): any `ℂ`-linear functional
`L` on `ShiftedConvPair n → ℂ` assigning `formalPolyEval n 0 0 j` and `formalLogEval n 0 0 j` to
each degree-`j` monomial evaluates the weighted `footnote3Kernel` summand to the closed form of
Footnote 3. -/
theorem linearMap_eval_footnote3 (d : ℕ) {n : ℤ} (hn : n ≠ 0) (a b c e : ℕ → ℂ)
    (L : (ShiftedConvPair n → ℂ) →ₗ[ℂ] ℂ)
    (hpoly₁ : ∀ j ∈ Finset.range (d + 1),
      L (fun p ↦ intSigma 0 p.fst * intSigma 0 p.snd * (p.fst : ℂ) ^ (j : ℤ)) =
        formalPolyEval n 0 0 j)
    (hpoly₂ : ∀ j ∈ Finset.range (d + 1),
      L (fun p ↦ intSigma 0 p.fst * intSigma 0 p.snd * (p.snd : ℂ) ^ (j : ℤ)) =
        formalPolyEval n 0 0 j)
    (hlog₁ : ∀ j ∈ Finset.range (d + 1),
      L (fun p ↦ intSigma 0 p.fst * intSigma 0 p.snd *
          ((p.fst : ℂ) ^ (j : ℤ) * (Real.log |(p.fst : ℝ)| : ℂ))) =
        formalLogEval n 0 0 j)
    (hlog₂ : ∀ j ∈ Finset.range (d + 1),
      L (fun p ↦ intSigma 0 p.fst * intSigma 0 p.snd *
          ((p.snd : ℂ) ^ (j : ℤ) * (Real.log |(p.snd : ℝ)| : ℂ))) =
        formalLogEval n 0 0 j) :
    L (fun p ↦ intSigma 0 p.fst * intSigma 0 p.snd * footnote3Kernel d a b c e p.fst p.snd) =
      intSigma 0 n *
        (a 0 + b 0 + (c 0 + e 0) * (Real.log (Real.sqrt |(n : ℝ)| / (2 * Real.pi)) : ℂ) +
          (1 / 2 : ℂ) * ∑ j ∈ Finset.Icc 1 d,
            (a j + b j + (c j + e j) * (Real.log |(n : ℝ)| : ℂ)) * (n : ℂ) ^ j) := by
  let pf (j : ℕ) : ShiftedConvPair n → ℂ :=
    fun p ↦ intSigma 0 p.fst * intSigma 0 p.snd * (p.fst : ℂ) ^ (j : ℤ)
  let ps (j : ℕ) : ShiftedConvPair n → ℂ :=
    fun p ↦ intSigma 0 p.fst * intSigma 0 p.snd * (p.snd : ℂ) ^ (j : ℤ)
  let lf (j : ℕ) : ShiftedConvPair n → ℂ :=
    fun p ↦ intSigma 0 p.fst * intSigma 0 p.snd *
      ((p.fst : ℂ) ^ (j : ℤ) * (Real.log |(p.fst : ℝ)| : ℂ))
  let ls (j : ℕ) : ShiftedConvPair n → ℂ :=
    fun p ↦ intSigma 0 p.fst * intSigma 0 p.snd *
      ((p.snd : ℂ) ^ (j : ℤ) * (Real.log |(p.snd : ℝ)| : ℂ))
  have hfun : (fun p : ShiftedConvPair n ↦
        intSigma 0 p.fst * intSigma 0 p.snd * footnote3Kernel d a b c e p.fst p.snd) =
      ∑ j ∈ Finset.range (d + 1), (a j • pf j + b j • ps j + c j • lf j + e j • ls j) := by
    funext p; dsimp only [pf, ps, lf, ls]
    simp only [footnote3Kernel_def, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  rw [hfun, map_sum, ← formal_eval_footnote3 d hn a b c e]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  simp only [map_add, map_smul, smul_eq_mul]
  rw [hpoly₁ j hj, hpoly₂ j hj, hlog₁ j hj, hlog₂ j hj]; ring

/-! ### 5. Bridges to Canonical `PaperLib` Open Conjectures -/

private lemma intSigma_two_eq (m : ℤ) : intSigma 2 m = (sigma 2 m.natAbs : ℂ) := by
  simpa using intSigma_natCast_left 2 m

private lemma intSigma_zero_eq (m : ℤ) : intSigma 0 m = (sigma 0 m.natAbs : ℂ) := by
  simpa using intSigma_natCast_left 0 m

/-- Unconditional summability of the Chester--Green--Pufu--Wang--Wen shifted convolution written
in terms of `intSigma 2`. -/
theorem summable_chesterShiftedConv_intSigma {n : ℤ} (hn : n ≠ 0) :
    Summable (fun p : ShiftedConvPair n ↦
      (chesterKernel n p.fst p.snd : ℂ) * intSigma 2 p.fst * intSigma 2 p.snd) := by
  simpa only [intSigma_two_eq] using summable_chesterShiftedConv hn

/-- Unconditional summability of the first Conjecture 1.3 series written in terms of
`intSigma 0`. -/
theorem summable_fklFirst_intSigma {n : ℤ} (hn : n ≠ 0) :
    Summable (fun p : ShiftedConvPair n ↦
      intSigma 0 p.fst * intSigma 0 p.snd *
        (fedosovaKlingerLoganKernel₁ n p.fst p.snd : ℂ)) := by
  simpa only [intSigma_zero_eq] using summable_fedosovaKlingerLoganFirst_complex hn

/-- Unconditional summability of the second Conjecture 1.3 series written in terms of
`intSigma 0`. -/
theorem summable_fklSecond_intSigma {n : ℤ} (hn : n ≠ 0) :
    Summable (fun p : ShiftedConvPair n ↦
      intSigma 0 p.fst * intSigma 0 p.snd *
        (fedosovaKlingerLoganKernel₂ n p.fst p.snd : ℂ)) := by
  simpa only [intSigma_zero_eq] using summable_fedosovaKlingerLoganSecond_complex hn

/-- Exact equivalence between `ArithmeticFunction.ChesterShiftedConvolutionConjecture` and the
`intSigma 2` statement of `\eqref{eq:Chester_conjecture}` (Eq. (1.1)). -/
theorem chesterShiftedConvolutionConjecture_iff_intSigma :
    ChesterShiftedConvolutionConjecture ↔
      ∀ {n : ℤ}, n ≠ 0 →
        (∑' p : ShiftedConvPair n,
          (chesterKernel n p.fst p.snd : ℂ) * intSigma 2 p.fst * intSigma 2 p.snd) =
          2 * intSigma 2 n *
            (riemannZeta 2 * (n : ℂ) ^ 2 / 4 + 15 * deriv riemannZeta (-2)) := by
  rw [chesterShiftedConvolutionConjecture_iff]; simp only [intSigma_two_eq]

/-- Exact equivalence between `ArithmeticFunction.FedosovaKlingerLoganFirstConjecture` and the
complex `intSigma 0` statement of Conjecture 1.3 (`\eqref{eq:divisor_formula_1}`). -/
theorem fklFirstConjecture_iff_intSigma :
    FedosovaKlingerLoganFirstConjecture ↔
      ∀ {n : ℤ}, n ≠ 0 →
        (∑' p : ShiftedConvPair n,
          intSigma 0 p.fst * intSigma 0 p.snd *
            (fedosovaKlingerLoganKernel₁ n p.fst p.snd : ℂ)) =
          intSigma 0 n * (2 - (Real.log (4 * Real.pi ^ 2 * |(n : ℝ)|) : ℂ)) := by
  rw [fedosovaKlingerLoganFirstConjecture_iff]
  refine forall_congr' fun n ↦ imp_congr_right fun _ ↦ ?_
  rw [← Complex.ofReal_injective.eq_iff, Complex.ofReal_tsum]
  simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_ofNat,
    Complex.ofReal_natCast, intSigma_zero_eq]

/-- Exact equivalence between `ArithmeticFunction.FedosovaKlingerLoganSecondConjecture` and the
complex `intSigma 0` statement of the second identity of Conjecture 1.3. -/
theorem fklSecondConjecture_iff_intSigma :
    FedosovaKlingerLoganSecondConjecture ↔
      ∀ {n : ℤ}, n ≠ 0 →
        (∑' p : ShiftedConvPair n,
          intSigma 0 p.fst * intSigma 0 p.snd *
            (fedosovaKlingerLoganKernel₂ n p.fst p.snd : ℂ)) =
          intSigma 0 n * ((11 / 3 : ℂ) - (Real.log (4 * Real.pi ^ 2 * |(n : ℝ)|) : ℂ)) := by
  rw [fedosovaKlingerLoganSecondConjecture_iff]
  refine forall_congr' fun n ↦ imp_congr_right fun _ ↦ ?_
  rw [← Complex.ofReal_injective.eq_iff, Complex.ofReal_tsum]
  simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_ofNat,
    Complex.ofReal_natCast, intSigma_zero_eq]

/-- Exact equivalence between `ArithmeticFunction.FedosovaKlingerLoganZeroConjecture` and the
conjunction of both complex `intSigma 0` identities of Conjecture 1.3. -/
theorem fklZeroConjecture_iff_intSigma :
    FedosovaKlingerLoganZeroConjecture ↔
      (∀ {n : ℤ}, n ≠ 0 →
        (∑' p : ShiftedConvPair n,
          intSigma 0 p.fst * intSigma 0 p.snd *
            (fedosovaKlingerLoganKernel₁ n p.fst p.snd : ℂ)) =
          intSigma 0 n * (2 - (Real.log (4 * Real.pi ^ 2 * |(n : ℝ)|) : ℂ))) ∧
      (∀ {n : ℤ}, n ≠ 0 →
        (∑' p : ShiftedConvPair n,
          intSigma 0 p.fst * intSigma 0 p.snd *
            (fedosovaKlingerLoganKernel₂ n p.fst p.snd : ℂ)) =
          intSigma 0 n * ((11 / 3 : ℂ) - (Real.log (4 * Real.pi ^ 2 * |(n : ℝ)|) : ℂ))) := by
  rw [fedosovaKlingerLoganZeroConjecture_iff, fklFirstConjecture_iff_intSigma,
    fklSecondConjecture_iff_intSigma]

end Papers.arxiv_2307_03144
