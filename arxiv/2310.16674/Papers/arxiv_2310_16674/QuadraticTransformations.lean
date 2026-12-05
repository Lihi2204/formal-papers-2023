module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Quesne, "Connecting exceptional
   orthogonal polynomials of different kind", arXiv:2310.16674,
   https://arxiv.org/abs/2310.16674, DOI: https://doi.org/10.1063/5.0186779. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_16674.ExceptionalHermite
public import Papers.arxiv_2310_16674.ExceptionalLaguerreTypeIII

/-!
# Quadratic Transformations Relating Hermite to Laguerre Exceptional Orthogonal Polynomials

Formalizes Section IV of C. Quesne, *Connecting exceptional orthogonal polynomials of different
kind* (`arXiv:2310.16674`), establishing the quadratic transformations connecting type-III
$X_{2m}$-Hermite exceptional orthogonal polynomials to type-III $X_m$-Laguerre exceptional
orthogonal polynomials.

Specifically:
* Classical monic Hermite--Laguerre quadratic transformations.
* Intermediate Laguerre and Hermite quadratic bracket expansions and the
  even-degree $X_{2m}$-Hermite quadratic transformation in both complex
  (`xHermiteIII`) and real (`xHermiteIIIReal`) models, together with pointwise evaluation forms and
  codimension-`0` classical reduction consistency.
* Odd-degree $X_{2m}$-Hermite Hermite and Laguerre quadratic bracket decompositions (`m ≤ n`).
* Lowest odd degree (`n = m ≥ 1`) collapse to `X * (xLaguerreIII _ (-3/2) (m - 1) m).comp (X ^ 2)`.
* Explicit positive-codimension witness at `m = 1, n = 2` (`xHermiteIII 2 4`) and algebraic
  obstruction at `m = 1, n = 2` (`xHermiteIII 2 5`) proving that odd $X_{2m}$-Hermite polynomials
  for `n > m` do not admit a factorization `c X \widehat{L}_n^{(\mathrm{III}, m')}(X^2; α)` for any
  `c, α : ℂ` and `m' : ℕ`.

## Main declarations

* Classical quadratic transformation evaluation forms:
  - `Papers.arxiv_2310_16674.eval_monicHermite_even_eq_monicLaguerre_sq`
  - `Papers.arxiv_2310_16674.eval_monicHermite_odd_eq_mul_monicLaguerre_sq`
* Even $X_{2m}$-Hermite quadratic transformation:
  - `Papers.arxiv_2310_16674.xLaguerreIII_comp_sq_eq_bracket`
  - `Papers.arxiv_2310_16674.xHermiteIII_two_mul_eq_hermite_bracket`
  - `Papers.arxiv_2310_16674.xHermiteIII_two_mul_eq_laguerre_bracket`
  - `Papers.arxiv_2310_16674.xHermiteIII_two_mul_eq_xLaguerreIII_comp_sq`
  - `Papers.arxiv_2310_16674.eval_xHermiteIII_two_mul`
  - `Papers.arxiv_2310_16674.xHermiteIIIReal_two_mul_eq_xLaguerreIII_comp_sq`
  - `Papers.arxiv_2310_16674.eval_xHermiteIIIReal_two_mul`
  - `Papers.arxiv_2310_16674.xHermiteIII_zero_two_mul_eq_xLaguerreIII_comp_sq`
  - `Papers.arxiv_2310_16674.xHermiteIII_zero_two_mul_eq_monicLaguerre_sq`
* Odd $X_{2m}$-Hermite quadratic bracket decompositions:
  - `Papers.arxiv_2310_16674.xHermiteIII_two_mul_add_one_eq_hermite_bracket`
  - `Papers.arxiv_2310_16674.xHermiteIII_two_mul_add_one_eq_laguerre_bracket`
  - `Papers.arxiv_2310_16674.xHermiteIIIReal_two_mul_add_one_eq_laguerre_bracket`
* Lowest odd degree (`n = m`) quadratic identity:
  - `Papers.arxiv_2310_16674.xHermiteIII_two_mul_add_one_diag_hermite`
  - `Papers.arxiv_2310_16674.xHermiteIII_two_mul_add_one_diag_eq_monicHermite`
  - `Papers.arxiv_2310_16674.xHermiteIII_two_mul_add_one_diag_eq_monicLaguerre`
  - `Papers.arxiv_2310_16674.xLaguerreIII_pred_self`
  - `Papers.arxiv_2310_16674.xLaguerreIII_pred_self_comp_sq`
  - `Papers.arxiv_2310_16674.xHermiteIII_two_mul_add_one_diag_eq_xLaguerreIII`
  - `Papers.arxiv_2310_16674.eval_xHermiteIII_two_mul_add_one_diag`
  - `Papers.arxiv_2310_16674.xHermiteIIIReal_two_mul_add_one_diag_eq_xLaguerreIII`
  - `Papers.arxiv_2310_16674.eval_xHermiteIIIReal_two_mul_add_one_diag`
* Intended-domain witness and odd-degree (`n > m`) obstruction:
  - `Papers.arxiv_2310_16674.xHermiteIII_two_four_quadratic_witness`
  - `Papers.arxiv_2310_16674.xHermiteIII_two_five_eq`
  - `not_exists_xHermiteIII_two_five_eq_X_mul_xLaguerreIII_comp_sq`

## Source correspondence

* `main.tex`: Section IV (lines 625–735):
  - `\label{eq:hl-even}` (line 632): re-exported
    `Polynomial.monicHermite_two_mul_eq_monicLaguerre_comp_sq`, plus
    `Papers.arxiv_2310_16674.eval_monicHermite_even_eq_monicLaguerre_sq`.
  - `\label{eq:hl-odd}` (line 638): re-exported
    `Polynomial.monicHermite_two_mul_add_one_eq_X_mul_monicLaguerre_comp_sq`, plus
    `Papers.arxiv_2310_16674.eval_monicHermite_odd_eq_mul_monicLaguerre_sq`.
  - `\label{eq:hl3}` (line 648) and line 655:
    `Papers.arxiv_2310_16674.xHermiteIII_two_mul_eq_xLaguerreIII_comp_sq`,
    `Papers.arxiv_2310_16674.eval_xHermiteIII_two_mul`,
    `Papers.arxiv_2310_16674.xHermiteIIIReal_two_mul_eq_xLaguerreIII_comp_sq`,
    `Papers.arxiv_2310_16674.eval_xHermiteIIIReal_two_mul`,
    `Papers.arxiv_2310_16674.xHermiteIII_zero_two_mul_eq_xLaguerreIII_comp_sq`,
    `Papers.arxiv_2310_16674.xHermiteIII_zero_two_mul_eq_monicLaguerre_sq`.
  - `\label{eq:bracket}` (line 676) and lines 662, 669:
    `Papers.arxiv_2310_16674.xLaguerreIII_comp_sq_eq_bracket`,
    `Papers.arxiv_2310_16674.xHermiteIII_two_mul_eq_hermite_bracket`,
    `Papers.arxiv_2310_16674.xHermiteIII_two_mul_eq_laguerre_bracket`.
  - Odd-degree decompositions and `n = m` identity (lines 687–731):
    `Papers.arxiv_2310_16674.xHermiteIII_two_mul_add_one_eq_hermite_bracket`,
    `Papers.arxiv_2310_16674.xHermiteIII_two_mul_add_one_eq_laguerre_bracket`,
    `Papers.arxiv_2310_16674.xHermiteIIIReal_two_mul_add_one_eq_laguerre_bracket`,
    `Papers.arxiv_2310_16674.xHermiteIII_two_mul_add_one_diag_hermite`,
    `Papers.arxiv_2310_16674.xHermiteIII_two_mul_add_one_diag_eq_monicHermite`,
    `Papers.arxiv_2310_16674.xHermiteIII_two_mul_add_one_diag_eq_monicLaguerre`,
    `Papers.arxiv_2310_16674.xLaguerreIII_pred_self`,
    `Papers.arxiv_2310_16674.xLaguerreIII_pred_self_comp_sq`,
    `Papers.arxiv_2310_16674.xHermiteIII_two_mul_add_one_diag_eq_xLaguerreIII`,
    `Papers.arxiv_2310_16674.xHermiteIIIReal_two_mul_add_one_diag_eq_xLaguerreIII`.
  - Odd `n > m` obstruction (lines 698, 733):
    `not_exists_xHermiteIII_two_five_eq_X_mul_xLaguerreIII_comp_sq`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Polynomial


namespace Papers.arxiv_2310_16674

/-! ### Private Helpers -/

section Helpers

private lemma comp_I_mul_X_sq : (C Complex.I * X : ℂ[X]) ^ 2 = -X ^ 2 := by
  have hII : (C Complex.I * C Complex.I : ℂ[X]) = -1 := by
    rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
  linear_combination X ^ 2 * hII

private lemma monicHermite_even_comp_I_mul_X (m : ℕ) :
    (monicHermite ℂ (2 * m)).comp (C Complex.I * X) =
      (monicLaguerre ℂ (-(1 / 2 : ℂ)) m).comp (-X ^ 2) := by
  have h := congrArg (·.comp (C Complex.I * X))
    (monicHermite_two_mul_eq_monicLaguerre_comp_sq ℂ m)
  rwa [comp_assoc, pow_comp, X_comp, comp_I_mul_X_sq] at h

private lemma monicHermite_odd_comp_I_mul_X (k : ℕ) :
    (monicHermite ℂ (2 * k + 1)).comp (C Complex.I * X) =
      C Complex.I * X * (monicLaguerre ℂ (1 / 2 : ℂ) k).comp (-X ^ 2) := by
  have h := congrArg (·.comp (C Complex.I * X))
    (monicHermite_two_mul_add_one_eq_X_mul_monicLaguerre_comp_sq ℂ k)
  rwa [mul_comp, X_comp, comp_assoc, pow_comp, X_comp, comp_I_mul_X_sq] at h

private lemma C_I_mul_nat_comp_odd (m : ℕ) :
    C (Complex.I * (m : ℂ)) * (monicHermite ℂ (2 * m - 1)).comp (C Complex.I * X) =
      -C (m : ℂ) * X * (monicLaguerre ℂ (1 / 2 : ℂ) (m - 1)).comp (-X ^ 2) := by
  cases m with
  | zero => simp
  | succ k =>
    have hsub : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    have hc : C (Complex.I * ((k + 1 : ℕ) : ℂ)) * C Complex.I = -C ((k + 1 : ℕ) : ℂ) := by
      rw [← map_mul, ← map_neg]
      congr 1
      calc Complex.I * ((k + 1 : ℕ) : ℂ) * Complex.I
          = (Complex.I * Complex.I) * ((k + 1 : ℕ) : ℂ) := by ring
        _ = -((k + 1 : ℕ) : ℂ) := by rw [Complex.I_mul_I, neg_one_mul]
    rw [hsub, Nat.add_sub_cancel, monicHermite_odd_comp_I_mul_X k]
    linear_combination X * (monicLaguerre ℂ (1 / 2 : ℂ) k).comp (-X ^ 2) * hc

private lemma map_xLaguerreIII {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
    (f : K →+* L) (α : K) (m n : ℕ) :
    (xLaguerreIII K α m n).map f = xLaguerreIII L (f α) m n := by
  by_cases hn0 : n = 0
  · subst hn0
    simp
  by_cases hn : m + 1 ≤ n
  · rw [xLaguerreIII_of_ge K α hn, xLaguerreIII_of_ge L (f α) hn]
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_comp,
      Polynomial.map_neg, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_natCast,
      map_monicLaguerre, map_pow, map_neg, map_one, map_natCast, map_add, map_sub]
  · have hn1 : 1 ≤ n := by omega
    have hnm : n ≤ m := by omega
    rw [xLaguerreIII_of_missing K α hn1 hnm, xLaguerreIII_of_missing L (f α) hn1 hnm,
      Polynomial.map_zero]

end Helpers

/-! ### Section 1: Classical Monic Hermite--Laguerre Quadratic Transformations -/

section ClassicalQuadratic

variable (K : Type*) [Field K] [CharZero K]

/-- Pointwise evaluation form of the classical even-degree monic Hermite--Laguerre quadratic
transformation: `\widehat{H}_{2n}(x) = \widehat{L}_n^{(-1/2)}(x^2)` for every `n : ℕ` and
`x : K`. -/
theorem eval_monicHermite_even_eq_monicLaguerre_sq (n : ℕ) (x : K) :
    (monicHermite K (2 * n)).eval x = (monicLaguerre K (-(1 / 2 : K)) n).eval (x ^ 2) := by
  simpa [eval_comp] using
    congrArg (eval x) (monicHermite_two_mul_eq_monicLaguerre_comp_sq K n)

/-- Pointwise evaluation form of the classical odd-degree monic Hermite--Laguerre quadratic
transformation: `\widehat{H}_{2n+1}(x) = x \widehat{L}_n^{(1/2)}(x^2)` for every `n : ℕ` and
`x : K`. -/
theorem eval_monicHermite_odd_eq_mul_monicLaguerre_sq (n : ℕ) (x : K) :
    (monicHermite K (2 * n + 1)).eval x =
      x * (monicLaguerre K (1 / 2 : K) n).eval (x ^ 2) := by
  simpa [eval_comp] using
    congrArg (eval x) (monicHermite_two_mul_add_one_eq_X_mul_monicLaguerre_comp_sq K n)

end ClassicalQuadratic

/-! ### Section 2: Even $X_{2m}$-Hermite Quadratic Transformation -/

section EvenExceptionalQuadratic

/-- Quadratic substitution into `xLaguerreIII K α m n` for `m + 1 ≤ n`, expressing
`\widehat{L}_n^{(\mathrm{III}, m)}(X^2; α)` as a signed bracket of monic Laguerre polynomials
evaluated at `-X^2` and `X^2`. -/
theorem xLaguerreIII_comp_sq_eq_bracket {K : Type*} [Field K] [CharZero K] (α : K)
    {m n : ℕ} (hn : m + 1 ≤ n) :
    (xLaguerreIII K α m n).comp (X ^ 2) =
      C ((-1 : K) ^ m) *
        ((monicLaguerre K (-α) m).comp (-X ^ 2) *
            (monicLaguerre K (α - 1) (n - m)).comp (X ^ 2) -
          C (m : K) * X ^ 2 * (monicLaguerre K (-α + 1) (m - 1)).comp (-X ^ 2) *
            (monicLaguerre K α (n - m - 1)).comp (X ^ 2)) := by
  have h := congrArg (·.comp (X ^ 2)) (xLaguerreIII_of_ge K α hn)
  simpa only [mul_comp, sub_comp, C_comp, X_comp, comp_assoc, neg_comp] using h

/-- Monic Hermite bracket representation of the even-degree $X_{2m}$-Hermite polynomial
`xHermiteIII (2 * m) (2 * n)` for `m + 1 ≤ n` (valid for all `m : ℕ`, with `m = 0` annihilating
the second summand). -/
theorem xHermiteIII_two_mul_eq_hermite_bracket {m n : ℕ} (hn : m + 1 ≤ n) :
    xHermiteIII (2 * m) (2 * n) =
      C ((-1 : ℂ) ^ m) *
        ((monicHermite ℂ (2 * m)).comp (C Complex.I * X) * monicHermite ℂ (2 * n - 2 * m) +
          C (Complex.I * (m : ℂ)) * (monicHermite ℂ (2 * m - 1)).comp (C Complex.I * X) *
            monicHermite ℂ (2 * n - 2 * m - 1)) := by
  have hge : 2 * m + 1 ≤ 2 * n := by omega
  have hIpow : Complex.I ^ (2 * m) = (-1 : ℂ) ^ m := by rw [pow_mul, Complex.I_sq]
  have hdiv : ((2 * m : ℕ) : ℂ) / 2 = (m : ℂ) := by push_cast; ring
  rw [xHermiteIII_of_ge hge, hIpow, hdiv]

/-- Monic Laguerre quadratic bracket representation of the even-degree $X_{2m}$-Hermite polynomial
`xHermiteIII (2 * m) (2 * n)` for `m + 1 ≤ n`. -/
theorem xHermiteIII_two_mul_eq_laguerre_bracket {m n : ℕ} (hn : m + 1 ≤ n) :
    xHermiteIII (2 * m) (2 * n) =
      C ((-1 : ℂ) ^ m) *
        ((monicLaguerre ℂ (-(1 / 2 : ℂ)) m).comp (-X ^ 2) *
            (monicLaguerre ℂ (-(1 / 2 : ℂ)) (n - m)).comp (X ^ 2) -
          C (m : ℂ) * X ^ 2 * (monicLaguerre ℂ (1 / 2 : ℂ) (m - 1)).comp (-X ^ 2) *
            (monicLaguerre ℂ (1 / 2 : ℂ) (n - m - 1)).comp (X ^ 2)) := by
  have hsub1 : 2 * n - 2 * m = 2 * (n - m) := by omega
  have hsub2 : 2 * n - 2 * m - 1 = 2 * (n - m - 1) + 1 := by omega
  rw [xHermiteIII_two_mul_eq_hermite_bracket hn, hsub2, hsub1, monicHermite_even_comp_I_mul_X m,
    monicHermite_two_mul_eq_monicLaguerre_comp_sq ℂ (n - m), C_I_mul_nat_comp_odd m,
    monicHermite_two_mul_add_one_eq_X_mul_monicLaguerre_comp_sq ℂ (n - m - 1)]
  ring

/-- Quadratic transformation relating even-degree type-III $X_{2m}$-Hermite polynomials to
type-III $X_m$-Laguerre polynomials at parameter `α = 1 / 2`:
`\widehat{H}_{2n}^{(\mathrm{III}, 2m)}(X) = \widehat{L}_n^{(\mathrm{III}, m)}(X^2; 1/2)` for every
admissible degree `n = 0 ∨ m + 1 ≤ n`. -/
theorem xHermiteIII_two_mul_eq_xLaguerreIII_comp_sq {m n : ℕ} (hn : n = 0 ∨ m + 1 ≤ n) :
    xHermiteIII (2 * m) (2 * n) = (xLaguerreIII ℂ (1 / 2 : ℂ) m n).comp (X ^ 2) := by
  rcases hn with rfl | hn
  · simp
  · rw [xHermiteIII_two_mul_eq_laguerre_bracket hn,
      xLaguerreIII_comp_sq_eq_bracket (1 / 2 : ℂ) hn,
      show (1 / 2 : ℂ) - 1 = -(1 / 2 : ℂ) by norm_num,
      show -(1 / 2 : ℂ) + 1 = (1 / 2 : ℂ) by norm_num]

/-- Pointwise evaluation form of the even-degree $X_{2m}$-Hermite quadratic transformation:
`\widehat{H}_{2n}^{(\mathrm{III}, 2m)}(z) = \widehat{L}_n^{(\mathrm{III}, m)}(z^2; 1/2)` for every
`n = 0 ∨ m + 1 ≤ n` and `z : ℂ`. -/
theorem eval_xHermiteIII_two_mul {m n : ℕ} (hn : n = 0 ∨ m + 1 ≤ n) (z : ℂ) :
    (xHermiteIII (2 * m) (2 * n)).eval z =
      (xLaguerreIII ℂ (1 / 2 : ℂ) m n).eval (z ^ 2) := by
  simpa [eval_comp] using congrArg (eval z) (xHermiteIII_two_mul_eq_xLaguerreIII_comp_sq hn)

/-- Real polynomial model of the even-degree $X_{2m}$-Hermite quadratic transformation:
`xHermiteIIIReal m (2 * n) = (xLaguerreIII ℝ (1 / 2) m n).comp (X ^ 2)` for every
`n = 0 ∨ m + 1 ≤ n`. -/
theorem xHermiteIIIReal_two_mul_eq_xLaguerreIII_comp_sq {m n : ℕ} (hn : n = 0 ∨ m + 1 ≤ n) :
    xHermiteIIIReal m (2 * n) = (xLaguerreIII ℝ (1 / 2 : ℝ) m n).comp (X ^ 2) := by
  apply Polynomial.map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective
  rw [xHermiteIIIReal_map, xHermiteIII_two_mul_eq_xLaguerreIII_comp_sq hn, Polynomial.map_comp,
    map_xLaguerreIII, Polynomial.map_pow, Polynomial.map_X]
  congr 2
  norm_num

/-- Pointwise real evaluation form of the even-degree $X_{2m}$-Hermite quadratic transformation
for `n = 0 ∨ m + 1 ≤ n` and `x : ℝ`. -/
theorem eval_xHermiteIIIReal_two_mul {m n : ℕ} (hn : n = 0 ∨ m + 1 ≤ n) (x : ℝ) :
    (xHermiteIIIReal m (2 * n)).eval x =
      (xLaguerreIII ℝ (1 / 2 : ℝ) m n).eval (x ^ 2) := by
  simpa [eval_comp] using
    congrArg (eval x) (xHermiteIIIReal_two_mul_eq_xLaguerreIII_comp_sq hn)

/-- Codimension-`0` specialization: `xHermiteIII 0 (2 * n) = (xLaguerreIII ℂ (1/2) 0 n).comp (X^2)`
holds unconditionally for all `n : ℕ`. -/
theorem xHermiteIII_zero_two_mul_eq_xLaguerreIII_comp_sq (n : ℕ) :
    xHermiteIII 0 (2 * n) = (xLaguerreIII ℂ (1 / 2 : ℂ) 0 n).comp (X ^ 2) :=
  xHermiteIII_two_mul_eq_xLaguerreIII_comp_sq (m := 0) (by omega)

/-- At codimension `m = 0`, both sides of the exceptional quadratic transformation reduce to the
classical even-degree monic Hermite and Laguerre polynomials for all `n : ℕ`. -/
theorem xHermiteIII_zero_two_mul_eq_monicLaguerre_sq (n : ℕ) :
    xHermiteIII 0 (2 * n) = monicHermite ℂ (2 * n) ∧
      (xLaguerreIII ℂ (1 / 2 : ℂ) 0 n).comp (X ^ 2) =
        (monicLaguerre ℂ (-(1 / 2 : ℂ)) n).comp (X ^ 2) := by
  cases n with
  | zero => simp
  | succ k =>
    have hk : 0 + 1 ≤ k + 1 := by omega
    have h2k : 0 + 1 ≤ 2 * (k + 1) := by omega
    refine ⟨?_, ?_⟩
    · simp [xHermiteIII_of_ge h2k]
    · rw [xLaguerreIII_comp_sq_eq_bracket (1 / 2 : ℂ) hk,
        show (1 / 2 : ℂ) - 1 = -(1 / 2 : ℂ) by norm_num]
      simp

end EvenExceptionalQuadratic

/-! ### Section 3: Odd $X_{2m}$-Hermite Quadratic Bracket Decompositions -/

section OddExceptionalDecomposition

/-- Monic Hermite bracket decomposition of the odd-degree $X_{2m}$-Hermite polynomial
`xHermiteIII (2 * m) (2 * n + 1)` for `m ≤ n` (valid for all `m ≤ n`, with `m = 0` annihilating
the second summand). -/
theorem xHermiteIII_two_mul_add_one_eq_hermite_bracket {m n : ℕ} (hmn : m ≤ n) :
    xHermiteIII (2 * m) (2 * n + 1) =
      C ((-1 : ℂ) ^ m) *
        ((monicHermite ℂ (2 * m)).comp (C Complex.I * X) * monicHermite ℂ (2 * n - 2 * m + 1) +
          C (Complex.I * (m : ℂ)) * (monicHermite ℂ (2 * m - 1)).comp (C Complex.I * X) *
            monicHermite ℂ (2 * n - 2 * m)) := by
  have hge : 2 * m + 1 ≤ 2 * n + 1 := by omega
  have hsub1 : 2 * n + 1 - 2 * m = 2 * n - 2 * m + 1 := by omega
  have hsub2 : 2 * n + 1 - 2 * m - 1 = 2 * n - 2 * m := by omega
  have hIpow : Complex.I ^ (2 * m) = (-1 : ℂ) ^ m := by rw [pow_mul, Complex.I_sq]
  have hdiv : ((2 * m : ℕ) : ℂ) / 2 = (m : ℂ) := by push_cast; ring
  rw [xHermiteIII_of_ge hge, hsub2, hsub1, hIpow, hdiv]

/-- Monic Laguerre quadratic bracket decomposition of the odd-degree $X_{2m}$-Hermite polynomial
`xHermiteIII (2 * m) (2 * n + 1)` for `m ≤ n`. -/
theorem xHermiteIII_two_mul_add_one_eq_laguerre_bracket {m n : ℕ} (hmn : m ≤ n) :
    xHermiteIII (2 * m) (2 * n + 1) =
      C ((-1 : ℂ) ^ m) * X *
        ((monicLaguerre ℂ (-(1 / 2 : ℂ)) m).comp (-X ^ 2) *
            (monicLaguerre ℂ (1 / 2 : ℂ) (n - m)).comp (X ^ 2) -
          C (m : ℂ) * (monicLaguerre ℂ (1 / 2 : ℂ) (m - 1)).comp (-X ^ 2) *
            (monicLaguerre ℂ (-(1 / 2 : ℂ)) (n - m)).comp (X ^ 2)) := by
  have hsub1 : 2 * n - 2 * m + 1 = 2 * (n - m) + 1 := by omega
  have hsub2 : 2 * n - 2 * m = 2 * (n - m) := by omega
  rw [xHermiteIII_two_mul_add_one_eq_hermite_bracket hmn, hsub1, hsub2,
    monicHermite_even_comp_I_mul_X m,
    monicHermite_two_mul_add_one_eq_X_mul_monicLaguerre_comp_sq ℂ (n - m),
    C_I_mul_nat_comp_odd m, monicHermite_two_mul_eq_monicLaguerre_comp_sq ℂ (n - m)]
  ring

/-- Real polynomial model of the odd-degree $X_{2m}$-Hermite Laguerre quadratic bracket
decomposition for `m ≤ n`. -/
theorem xHermiteIIIReal_two_mul_add_one_eq_laguerre_bracket {m n : ℕ} (hmn : m ≤ n) :
    xHermiteIIIReal m (2 * n + 1) =
      C ((-1 : ℝ) ^ m) * X *
        ((monicLaguerre ℝ (-(1 / 2 : ℝ)) m).comp (-X ^ 2) *
            (monicLaguerre ℝ (1 / 2 : ℝ) (n - m)).comp (X ^ 2) -
          C (m : ℝ) * (monicLaguerre ℝ (1 / 2 : ℝ) (m - 1)).comp (-X ^ 2) *
            (monicLaguerre ℝ (-(1 / 2 : ℝ)) (n - m)).comp (X ^ 2)) := by
  apply Polynomial.map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective
  rw [xHermiteIIIReal_map, xHermiteIII_two_mul_add_one_eq_laguerre_bracket hmn]
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_comp,
    Polynomial.map_neg, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_natCast,
    map_monicLaguerre, map_pow, map_neg, map_one, map_natCast]
  have h12 : (algebraMap ℝ ℂ) (1 / 2 : ℝ) = (1 / 2 : ℂ) := by norm_num
  rw [h12]

end OddExceptionalDecomposition

/-! ### Section 4: Lowest Odd Degree ($n = m$) Quadratic Identity -/

section LowestOddDegree

/-- Specialization of the odd-degree $X_{2m}$-Hermite decomposition to the lowest odd non-missing
degree `2 * m + 1` (`n = m`):
`\widehat{H}_{2m+1}^{(\mathrm{III}, 2m)}(X) = (-1)^m (X \widehat{H}_{2m}(i X)`
`+ i m \widehat{H}_{2m-1}(i X))`. -/
theorem xHermiteIII_two_mul_add_one_diag_hermite (m : ℕ) :
    xHermiteIII (2 * m) (2 * m + 1) =
      C ((-1 : ℂ) ^ m) *
        (X * (monicHermite ℂ (2 * m)).comp (C Complex.I * X) +
          C (Complex.I * (m : ℂ)) * (monicHermite ℂ (2 * m - 1)).comp (C Complex.I * X)) := by
  rw [xHermiteIII_two_mul_add_one_eq_hermite_bracket (le_rfl : m ≤ m), Nat.sub_self, zero_add,
    monicHermite_one, monicHermite_zero]
  ring

/-- Collapse of `xHermiteIII (2 * m) (2 * m + 1)` to a single imaginary-scaled classical monic
Hermite polynomial:
`\widehat{H}_{2m+1}^{(\mathrm{III}, 2m)}(X) = (-1)^{m+1} i \widehat{H}_{2m+1}(i X)`. -/
theorem xHermiteIII_two_mul_add_one_diag_eq_monicHermite (m : ℕ) :
    xHermiteIII (2 * m) (2 * m + 1) =
      C ((-1 : ℂ) ^ (m + 1) * Complex.I) *
        (monicHermite ℂ (2 * m + 1)).comp (C Complex.I * X) := by
  have hraise := derivative_sub_two_X_mul_monicHermite ℂ (2 * m)
  rw [derivative_monicHermite] at hraise
  have hcomp := congrArg (·.comp (C Complex.I * X)) hraise
  simp only [sub_comp, mul_comp, C_comp, X_comp, neg_comp, ofNat_comp] at hcomp
  have hc1 : C (Complex.I / 2) * C ((2 * m : ℕ) : ℂ) = C (Complex.I * (m : ℂ)) := by
    rw [← map_mul]; congr 1; push_cast; ring
  have hc2 : C (Complex.I / 2) * (2 : ℂ[X]) * C Complex.I = -1 := by
    rw [← C_ofNat, ← map_mul, ← map_mul]
    have hI : Complex.I / 2 * 2 * Complex.I = -1 := by
      calc Complex.I / 2 * 2 * Complex.I
          = Complex.I * Complex.I := by ring
        _ = -1 := Complex.I_mul_I
    rw [hI, map_neg, map_one]
  have hc3 : C (Complex.I / 2) * (-2 : ℂ[X]) = -C Complex.I := by
    rw [mul_neg, ← C_ofNat, ← map_mul, show Complex.I / 2 * 2 = Complex.I by ring]
  have hcomb : X * (monicHermite ℂ (2 * m)).comp (C Complex.I * X) +
      C (Complex.I * (m : ℂ)) * (monicHermite ℂ (2 * m - 1)).comp (C Complex.I * X) =
      -C Complex.I * (monicHermite ℂ (2 * m + 1)).comp (C Complex.I * X) := by
    linear_combination C (Complex.I / 2) * hcomp -
      (monicHermite ℂ (2 * m - 1)).comp (C Complex.I * X) * hc1 +
      X * (monicHermite ℂ (2 * m)).comp (C Complex.I * X) * hc2 +
      (monicHermite ℂ (2 * m + 1)).comp (C Complex.I * X) * hc3
  rw [xHermiteIII_two_mul_add_one_diag_hermite, hcomb, pow_succ]
  simp only [map_mul, map_neg, map_one]
  ring

/-- Expression of `xHermiteIII (2 * m) (2 * m + 1)` in terms of a single classical monic Laguerre
polynomial:
`\widehat{H}_{2m+1}^{(\mathrm{III}, 2m)}(X) = (-1)^m X \widehat{L}_m^{(1/2)}(-X^2)`. -/
theorem xHermiteIII_two_mul_add_one_diag_eq_monicLaguerre (m : ℕ) :
    xHermiteIII (2 * m) (2 * m + 1) =
      C ((-1 : ℂ) ^ m) * X * (monicLaguerre ℂ (1 / 2 : ℂ) m).comp (-X ^ 2) := by
  rw [xHermiteIII_two_mul_add_one_diag_eq_monicHermite, monicHermite_odd_comp_I_mul_X]
  have hc : C ((-1 : ℂ) ^ (m + 1) * Complex.I) * C Complex.I = C ((-1 : ℂ) ^ m) := by
    rw [← map_mul, pow_succ]
    congr 1
    calc (-1 : ℂ) ^ m * (-1) * Complex.I * Complex.I
        = (-1 : ℂ) ^ m * (-1) * (Complex.I * Complex.I) := by ring
      _ = (-1 : ℂ) ^ m := by rw [Complex.I_mul_I]; ring
  linear_combination X * (monicLaguerre ℂ (1 / 2 : ℂ) m).comp (-X ^ 2) * hc

/-- At degree `m` with codimension `m - 1` (`1 ≤ m`), `xLaguerreIII K α (m - 1) m` collapses to
`(-1)^m \widehat{L}_m^{(-α-1)}(-X)`. -/
theorem xLaguerreIII_pred_self {K : Type*} [Field K] [CharZero K] (α : K) {m : ℕ} (hm : 1 ≤ m) :
    xLaguerreIII K α (m - 1) m =
      C ((-1 : K) ^ m) * (monicLaguerre K (-α - 1) m).comp (-X) := by
  have hge : (m - 1) + 1 ≤ m := by omega
  have hsub : m - (m - 1) - 1 = 0 := by omega
  rw [xLaguerreIII_eq_liaw K α hge, Nat.sub_add_cancel hm, hsub]
  simp

/-- Quadratic substitution into `xLaguerreIII K α (m - 1) m` for `1 ≤ m`:
`\widehat{L}_m^{(\mathrm{III}, m-1)}(X^2; α) = (-1)^m \widehat{L}_m^{(-α-1)}(-X^2)`. -/
theorem xLaguerreIII_pred_self_comp_sq {K : Type*} [Field K] [CharZero K] (α : K) {m : ℕ}
    (hm : 1 ≤ m) :
    (xLaguerreIII K α (m - 1) m).comp (X ^ 2) =
      C ((-1 : K) ^ m) * (monicLaguerre K (-α - 1) m).comp (-X ^ 2) := by
  have h := congrArg (·.comp (X ^ 2)) (xLaguerreIII_pred_self α hm)
  simpa only [mul_comp, C_comp, comp_assoc, neg_comp, X_comp] using h

/-- Lowest odd degree quadratic transformation (`n = m ≥ 1`):
`\widehat{H}_{2m+1}^{(\mathrm{III}, 2m)}(X) = X \widehat{L}_m^{(\mathrm{III}, m-1)}(X^2; -3/2)`. -/
theorem xHermiteIII_two_mul_add_one_diag_eq_xLaguerreIII {m : ℕ} (hm : 1 ≤ m) :
    xHermiteIII (2 * m) (2 * m + 1) =
      X * (xLaguerreIII ℂ (-(3 / 2 : ℂ)) (m - 1) m).comp (X ^ 2) := by
  rw [xHermiteIII_two_mul_add_one_diag_eq_monicLaguerre,
    xLaguerreIII_pred_self_comp_sq (-(3 / 2 : ℂ)) hm,
    show -(-(3 / 2 : ℂ)) - 1 = (1 / 2 : ℂ) by norm_num]
  ring

/-- Pointwise evaluation form of the lowest odd degree quadratic identity (`1 ≤ m`) over `ℂ`. -/
theorem eval_xHermiteIII_two_mul_add_one_diag {m : ℕ} (hm : 1 ≤ m) (z : ℂ) :
    (xHermiteIII (2 * m) (2 * m + 1)).eval z =
      z * (xLaguerreIII ℂ (-(3 / 2 : ℂ)) (m - 1) m).eval (z ^ 2) := by
  simpa [eval_comp] using
    congrArg (eval z) (xHermiteIII_two_mul_add_one_diag_eq_xLaguerreIII hm)

/-- Real polynomial model of the lowest odd degree quadratic identity (`1 ≤ m`):
`xHermiteIIIReal m (2 * m + 1) = X * (xLaguerreIII ℝ (-3/2) (m - 1) m).comp (X ^ 2)`. -/
theorem xHermiteIIIReal_two_mul_add_one_diag_eq_xLaguerreIII {m : ℕ} (hm : 1 ≤ m) :
    xHermiteIIIReal m (2 * m + 1) =
      X * (xLaguerreIII ℝ (-(3 / 2 : ℝ)) (m - 1) m).comp (X ^ 2) := by
  apply Polynomial.map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective
  rw [xHermiteIIIReal_map, xHermiteIII_two_mul_add_one_diag_eq_xLaguerreIII hm,
    Polynomial.map_mul, Polynomial.map_X, Polynomial.map_comp, map_xLaguerreIII,
    Polynomial.map_pow, Polynomial.map_X]
  congr 3
  norm_num

/-- Pointwise evaluation form of the lowest odd degree quadratic identity (`1 ≤ m`) over `ℝ`. -/
theorem eval_xHermiteIIIReal_two_mul_add_one_diag {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    (xHermiteIIIReal m (2 * m + 1)).eval x =
      x * (xLaguerreIII ℝ (-(3 / 2 : ℝ)) (m - 1) m).eval (x ^ 2) := by
  simpa [eval_comp] using
    congrArg (eval x) (xHermiteIIIReal_two_mul_add_one_diag_eq_xLaguerreIII hm)

end LowestOddDegree

/-! ### Section 5: Intended-Domain Witness and Odd-Degree ($n > m$) Obstruction -/

section WitnessAndObstruction

/-- Positive-codimension intended-domain witness (`m = 1, n = 2`): both `xHermiteIII 2 4` and
`(xLaguerreIII ℂ (1/2) 1 2).comp (X ^ 2)` equal the monic degree-`4` polynomial
`X ^ 4 + X ^ 2 - 1 / 4`. -/
theorem xHermiteIII_two_four_quadratic_witness :
    xHermiteIII 2 4 = X ^ 4 + X ^ 2 - C (1 / 4 : ℂ) ∧
      (xLaguerreIII ℂ (1 / 2 : ℂ) 1 2).comp (X ^ 2) = X ^ 4 + X ^ 2 - C (1 / 4 : ℂ) ∧
      (xHermiteIII 2 4).Monic ∧
      (xHermiteIII 2 4).natDegree = 4 := by
  have hn : (2 : ℕ) = 0 ∨ 1 + 1 ≤ 2 := Or.inr (by omega)
  have hn4 : (4 : ℕ) = 0 ∨ 2 + 1 ≤ 4 := Or.inr (by omega)
  have hlag : (xLaguerreIII ℂ (1 / 2 : ℂ) 1 2).comp (X ^ 2) =
      X ^ 4 + X ^ 2 - C (1 / 4 : ℂ) := by
    rw [xLaguerreIII_comp_sq_eq_bracket (1 / 2 : ℂ) (by omega : 1 + 1 ≤ 2),
      show (1 / 2 : ℂ) - 1 = -(1 / 2 : ℂ) by norm_num,
      show -(1 / 2 : ℂ) + 1 = (1 / 2 : ℂ) by norm_num]
    simp only [Nat.reduceSub, pow_one, Nat.cast_one, map_neg, map_one, monicLaguerre_one,
      monicLaguerre_zero, one_comp, mul_one, sub_comp, C_comp, X_comp]
    rw [show (-(1 / 2 : ℂ) + 1) = (1 / 2 : ℂ) by norm_num,
      show C (1 / 4 : ℂ) = C (1 / 2 : ℂ) * C (1 / 2 : ℂ) by rw [← map_mul]; norm_num]
    ring
  have hher : xHermiteIII 2 4 = X ^ 4 + X ^ 2 - C (1 / 4 : ℂ) := by
    simpa using (xHermiteIII_two_mul_eq_xLaguerreIII_comp_sq (m := 1) (n := 2) hn).trans hlag
  exact ⟨hher, hlag, monic_xHermiteIII (even_two_mul 1) hn4, natDegree_xHermiteIII hn4⟩

/-- Closed-form degree-`5` polynomial `xHermiteIII 2 5 = X ^ 5 - (5 / 4) X` (`m = 1, n = 2`). -/
theorem xHermiteIII_two_five_eq :
    xHermiteIII 2 5 = X ^ 5 - C (5 / 4 : ℂ) * X := by
  have h := xHermiteIII_two_mul_add_one_eq_laguerre_bracket (m := 1) (n := 2) (by omega)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, pow_one, Nat.cast_one, map_neg, map_one,
    monicLaguerre_one, monicLaguerre_zero, one_comp, one_mul, sub_comp, C_comp, X_comp] at h
  have hhalf : 2 * C (1 / 2 : ℂ) = 1 := by
    rw [← C_ofNat, ← map_mul]; norm_num
  rw [h, show (-(1 / 2 : ℂ) + 1) = (1 / 2 : ℂ) by norm_num,
    show C ((1 / 2 : ℂ) + 1) = 3 * C (1 / 2 : ℂ) by rw [← C_ofNat, ← map_mul]; congr 1; norm_num,
    show C (5 / 4 : ℂ) = 5 * (C (1 / 2 : ℂ) * C (1 / 2 : ℂ)) by
      rw [← C_ofNat, ← map_mul, ← map_mul]; congr 1; norm_num]
  linear_combination -(X ^ 3 - X * C (1 / 2 : ℂ)) * hhalf

private lemma odd_obstruction_quad_ne (c B D : ℂ) (hrel : D * 4 = B * (B - 2) ∨ D * 4 = B * (B + 2))
    (heq : X ^ 5 - C (5 / 4 : ℂ) * X =
      C c * X * (X ^ 2 - C B * X + C D).comp (X ^ 2)) : False := by
  have h1 := congrArg (eval 1) heq
  have h2 := congrArg (eval 2) heq
  have h3 := congrArg (eval 3) heq
  simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_comp] at h1 h2 h3
  have hc : c = 1 := by
    linear_combination -(1 / 120 : ℂ) * h3 + (1 / 30 : ℂ) * h2 - (1 / 24 : ℂ) * h1
  subst hc
  have hB : B = 0 := by linear_combination (1 / 6 : ℂ) * h2 - (1 / 3 : ℂ) * h1
  rw [hB] at h1
  have hD : D = -(5 / 4 : ℂ) := by linear_combination -h1
  rcases hrel with hrel | hrel <;>
    { rw [hB, hD] at hrel; norm_num at hrel }

/-- Algebraic obstruction for odd-degree $X_{2m}$-Hermite polynomials above the lowest degree
(`n > m`): at `m = 1, n = 2` (`xHermiteIII 2 5`), there do not exist `c, α : ℂ` and `m' : ℕ`
such that `xHermiteIII 2 5 = C c * X * (xLaguerreIII ℂ α m' 2).comp (X ^ 2)`. -/
theorem not_exists_xHermiteIII_two_five_eq_X_mul_xLaguerreIII_comp_sq :
    ¬ ∃ (c α : ℂ) (m' : ℕ),
      xHermiteIII 2 5 = C c * X * (xLaguerreIII ℂ α m' 2).comp (X ^ 2) := by
  rintro ⟨c, α, m', heq⟩
  rw [xHermiteIII_two_five_eq] at heq
  rcases lt_or_ge m' 2 with hm' | hm'
  · interval_cases m'
    · have hl0 : xLaguerreIII ℂ α 0 2 =
          X ^ 2 - C (2 * α + 2) * X + C (α * (α + 1)) := by
        rw [xLaguerreIII_of_ge ℂ α (by omega : 0 + 1 ≤ 2), Nat.sub_zero, Nat.cast_zero, map_zero,
          zero_mul, zero_mul, zero_mul, sub_zero, pow_zero, map_one, monicLaguerre_zero, one_comp,
          one_mul, one_mul, monicLaguerre_two,
          show 2 * (α - 1) + 4 = 2 * α + 2 by ring,
          show (α - 1 + 1) * (α - 1 + 2) = α * (α + 1) by ring]
      rw [hl0] at heq
      exact odd_obstruction_quad_ne c (2 * α + 2) (α * (α + 1)) (Or.inl (by ring)) heq
    · have hl1 : xLaguerreIII ℂ α 1 2 =
          X ^ 2 - C (2 * α - 2) * X + C (α * (α - 1)) := by
        rw [xLaguerreIII_of_ge ℂ α (by omega : 1 + 1 ≤ 2)]
        simp only [Nat.reduceSub, pow_one, Nat.cast_one, map_neg, map_one, monicLaguerre_one,
          monicLaguerre_zero, one_comp, mul_one, one_mul, sub_comp, C_comp, X_comp]
        rw [show (α - 1 + 1) = α by ring, show (-α + 1) = 1 - α by ring]
        simp only [map_sub, map_mul, map_ofNat, map_one]
        ring
      rw [hl1] at heq
      exact odd_obstruction_quad_ne c (2 * α - 2) (α * (α - 1)) (Or.inr (by ring)) heq
  · rw [xLaguerreIII_of_missing ℂ α (by omega : 1 ≤ 2) hm', zero_comp, mul_zero] at heq
    have h1 := congrArg (eval 1) heq
    simp only [eval_sub, eval_pow, eval_mul, eval_C, eval_X, eval_zero] at h1
    norm_num at h1

end WitnessAndObstruction

end Papers.arxiv_2310_16674
