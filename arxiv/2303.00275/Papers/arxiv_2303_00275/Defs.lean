module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Taekyun Kim, Dae San Kim, and Hye Kyung Kim, "Multi-Stirling
numbers of the second kind", arXiv:2303.00275 (2023-03-01),
https://arxiv.org/abs/2303.00275. Original paper copyright (c) 2023 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv_2303_00275/README.md. -/

public import PaperLib.Combinatorics.Enumerative.ExponentialBell
public import PaperLib.Combinatorics.Enumerative.FubiniPolynomial
public import PaperLib.Combinatorics.Enumerative.Stirling
public import PaperLib.Combinatorics.Enumerative.StirlingGenerating
public import PaperLib.NumberTheory.BernoulliPolynomial.HigherOrderBernoulli
public import PaperLib.NumberTheory.BernoulliPolynomial.NegativeOrder
public import PaperLib.NumberTheory.MultipleZeta.MultiStirling
public import PaperLib.NumberTheory.MultipleZeta.MultiplePolylog
public import Mathlib.RingTheory.PowerSeries.Log
public import Mathlib.RingTheory.PowerSeries.Substitution
public import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Basic

/-!
# Core Definitions for Multi-Stirling Numbers of the Second Kind (`arXiv:2303.00275`)

This module defines the shared mathematical objects of Taekyun Kim, Dae San Kim, and Hye Kyung
Kim, *Multi-Stirling numbers of the second kind* (`arXiv:2303.00275`), strictly inside
`namespace Papers.arxiv_2303_00275` and directly on canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers:

- Multiple polylogarithm coefficients `multiLogCoeff` and formal series `multiLogSeries`
  (`MultiLogarithm.multiLogCoeff` and `PowerSeries.multiLog`), shifted factor
  `shiftedMultiLogSeries`, and unit-disk complex multiple polylogarithm `complexMultiPolylog`.
- Unsigned and signed multi-Stirling numbers of the first kind `unsignedMultiStirlingFirst`
  (`MultiLogarithm.multiStirlingFirst`, equation (28)) and `signedMultiStirlingFirst` (equation
  (11)).
- Multi-Bernoulli series and numbers `multiBernoulliSeries` and `multiBernoulli` (equation (7)).
- Multi-Lah series and numbers `multiLahSeries` and `multiLah` (equation (8)).
- Fubini polynomials of order $r$ `fubiniOrder` (`Polynomial.degenerateFubiniOrder ℚ r 0 n`,
  equation (17)) and generating series `fubiniOrderSeries` (equation (15)).
- Multi-Stirling numbers of the second kind and generating series `multiStirlingSecondSeries` and
  `multiStirlingSecond` (equation (18)).
-/

@[expose] public section

namespace Papers.arxiv_2303_00275

open PaperLib

/-- Rational Taylor coefficient $[X^n]\mathrm{Li}_{k_1,\dots,k_r}(X)$ of the formal multiple
polylogarithm, reusing canonical `MultiLogarithm.multiLogCoeff`. -/
abbrev multiLogCoeff : List ℤ → ℕ → ℚ :=
  MultiLogarithm.multiLogCoeff

/-- Formal multiple polylogarithm power series $\mathrm{Li}_{k_1,\dots,k_r}(X) \in R\llbracket X
\rrbracket$ (equation (4)), reusing canonical `PowerSeries.multiLog`. -/
noncomputable abbrev multiLogSeries
    (R : Type*) [CommRing R] [Algebra ℚ R] : List ℤ → PowerSeries R :=
  PowerSeries.multiLog R

/-- Shifted multiple polylogarithm power series
$\widetilde{\mathrm{Li}}_k(X) = \sum_{n=0}^{\infty} [X^{n + |k|}]\mathrm{Li}_k(X)\, X^n \in
\mathbb{Q}\llbracket X \rrbracket$. -/
noncomputable def shiftedMultiLogSeries (k : List ℤ) : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ MultiLogarithm.multiLogCoeff k (n + k.length)

/-- Definitional unfolding of `shiftedMultiLogSeries`. -/
theorem shiftedMultiLogSeries_def (k : List ℤ) :
    shiftedMultiLogSeries k =
      PowerSeries.mk fun n ↦ MultiLogarithm.multiLogCoeff k (n + k.length) :=
  rfl

/-- Coefficient of $X^n$ in `shiftedMultiLogSeries k`. -/
@[simp, grind =]
theorem coeff_shiftedMultiLogSeries (k : List ℤ) (n : ℕ) :
    PowerSeries.coeff n (shiftedMultiLogSeries k) = MultiLogarithm.multiLogCoeff k (n + k.length) :=
  PowerSeries.coeff_mk n _

/-- Complex analytic multiple polylogarithm $\mathrm{Li}_{k_1,\dots,k_r}(z) =
\sum_{n=0}^{\infty} [X^n]\mathrm{Li}_k(X)\, z^n$ for arbitrary integer indices $k \in \mathbb{Z}^r$
on the open unit disk $\lVert z \rVert < 1$ (equation (4)). -/
noncomputable def complexMultiPolylog (k : List ℤ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, (MultiLogarithm.multiLogCoeff k n : ℂ) * z ^ n

/-- Definitional unfolding of `complexMultiPolylog`. -/
theorem complexMultiPolylog_def (k : List ℤ) (z : ℂ) :
    complexMultiPolylog k z = ∑' n : ℕ, (MultiLogarithm.multiLogCoeff k n : ℂ) * z ^ n :=
  rfl

/-- Unsigned multi-Stirling numbers of the first kind
$\genfrac{[}{]}{0pt}{}{n}{k_1, \dots, k_r} \in \mathbb{Q}$ (equation (28)), reusing canonical
`MultiLogarithm.multiStirlingFirst`. -/
abbrev unsignedMultiStirlingFirst : List ℤ → ℕ → ℚ :=
  MultiLogarithm.multiStirlingFirst

/-- Signed multi-Stirling numbers of the first kind $S^{(k_1, \dots, k_r)}(n, r) \in \mathbb{Q}$,
defined by $(-1)^r \mathrm{Li}_{k_1, \dots, k_r}(-t) =
\sum_{n=r}^{\infty} S^{(k_1, \dots, k_r)}(n, r) \frac{t^n}{n!}$ (equation (11)). -/
noncomputable def signedMultiStirlingFirst (k : List ℤ) (n : ℕ) : ℚ :=
  (n.factorial : ℚ) *
    PowerSeries.coeff n
      ((-1 : ℚ) ^ k.length • PowerSeries.evalNegHom (PowerSeries.multiLog ℚ k))

/-- Definitional unfolding of `signedMultiStirlingFirst`. -/
theorem signedMultiStirlingFirst_def (k : List ℤ) (n : ℕ) :
    signedMultiStirlingFirst k n =
      (n.factorial : ℚ) *
        PowerSeries.coeff n
          ((-1 : ℚ) ^ k.length • PowerSeries.evalNegHom (PowerSeries.multiLog ℚ k)) :=
  rfl

/-- Formal exponential generating power series of the multi-Bernoulli numbers:
$\mathcal{B}^{(k)}(X) = \widetilde{\mathrm{Li}}_k(1 - e^{-X}) \in \mathbb{Q}\llbracket X
\rrbracket$, satisfying $(1 - e^{-X})^{|k|} \mathcal{B}^{(k)}(X) = \mathrm{Li}_k(1 - e^{-X})$
(equation (7)). -/
noncomputable def multiBernoulliSeries (k : List ℤ) : PowerSeries ℚ :=
  (shiftedMultiLogSeries k).subst (1 - PowerSeries.evalNegHom (PowerSeries.exp ℚ))

/-- Definitional unfolding of `multiBernoulliSeries`. -/
theorem multiBernoulliSeries_def (k : List ℤ) :
    multiBernoulliSeries k =
      (shiftedMultiLogSeries k).subst (1 - PowerSeries.evalNegHom (PowerSeries.exp ℚ)) :=
  rfl

/-- Multi-Bernoulli numbers $B_n^{(k_1, \dots, k_r)} \in \mathbb{Q}$ (equation (7)):
$\frac{1}{(1 - e^{-t})^r} \mathrm{Li}_{k_1, \dots, k_r}(1 - e^{-t}) =
\sum_{n=0}^{\infty} B_n^{(k_1, \dots, k_r)} \frac{t^n}{n!}$. -/
noncomputable def multiBernoulli (k : List ℤ) (n : ℕ) : ℚ :=
  (n.factorial : ℚ) * PowerSeries.coeff n (multiBernoulliSeries k)

/-- Definitional unfolding of `multiBernoulli`. -/
theorem multiBernoulli_def (k : List ℤ) (n : ℕ) :
    multiBernoulli k n = (n.factorial : ℚ) * PowerSeries.coeff n (multiBernoulliSeries k) :=
  rfl

/-- Formal exponential generating power series of the multi-Lah numbers:
$\mathcal{L}^{(k)}(X) = (1 - X)^{-|k|} \mathrm{Li}_k(1 - e^{-X}) \in
\mathbb{Q}\llbracket X \rrbracket$ (equation (8)). -/
noncomputable def multiLahSeries (k : List ℤ) : PowerSeries ℚ :=
  (PowerSeries.invOneSubPow ℚ k.length).val *
    (PowerSeries.multiLog ℚ k).subst (1 - PowerSeries.evalNegHom (PowerSeries.exp ℚ))

/-- Definitional unfolding of `multiLahSeries`. -/
theorem multiLahSeries_def (k : List ℤ) :
    multiLahSeries k =
      (PowerSeries.invOneSubPow ℚ k.length).val *
        (PowerSeries.multiLog ℚ k).subst (1 - PowerSeries.evalNegHom (PowerSeries.exp ℚ)) :=
  rfl

/-- Multi-Lah numbers $L^{(k_1, \dots, k_r)}(n, r) \in \mathbb{Q}$ (equation (8)):
$\frac{\mathrm{Li}_{k_1, \dots, k_r}(1 - e^{-t})}{(1 - t)^r} =
\sum_{n=r}^{\infty} L^{(k_1, \dots, k_r)}(n, r) \frac{t^n}{n!}$. -/
noncomputable def multiLah (k : List ℤ) (n : ℕ) : ℚ :=
  (n.factorial : ℚ) * PowerSeries.coeff n (multiLahSeries k)

/-- Definitional unfolding of `multiLah`. -/
theorem multiLah_def (k : List ℤ) (n : ℕ) :
    multiLah k n = (n.factorial : ℚ) * PowerSeries.coeff n (multiLahSeries k) :=
  rfl

/-- Fubini polynomial of order $r \in \mathbb{N}$ and index $n \in \mathbb{N}$ (equation (17)):
$F_n^{(r)}(X) = \sum_{k=0}^n \genfrac{\{}{\}}{0pt}{}{n}{k} k! \binom{r + k - 1}{k} X^k \in
\mathbb{Q}[X]$, reusing canonical `Polynomial.degenerateFubiniOrder ℚ r 0 n`. -/
noncomputable abbrev fubiniOrder (r n : ℕ) : Polynomial ℚ :=
  Polynomial.degenerateFubiniOrder ℚ r 0 n

/-- Formal exponential generating series of the Fubini polynomials of order $r \in \mathbb{N}$
(equation (15)): $\bigl(1 - x(e^X - 1)\bigr)^{-r} \in R\llbracket X \rrbracket$. -/
noncomputable abbrev fubiniOrderSeries
    (R : Type*) [CommRing R] [Algebra ℚ R] (r : ℕ) (x : R) : PowerSeries R :=
  (PowerSeries.invOneSubPow R r).val.subst (PowerSeries.C x * (PowerSeries.exp R - 1))

/-- Formal exponential generating power series of the multi-Stirling numbers of the second kind:
$\mathcal{S}_2^{(k)}(X) = \mathrm{Li}_{k_1, \dots, k_r}(1 - e^{1 - e^X}) \in
\mathbb{Q}\llbracket X \rrbracket$ (equation (18)). -/
noncomputable def multiStirlingSecondSeries (k : List ℤ) : PowerSeries ℚ :=
  (PowerSeries.multiLog ℚ k).subst (1 - (PowerSeries.exp ℚ).subst (1 - PowerSeries.exp ℚ))

/-- Definitional unfolding of `multiStirlingSecondSeries`. -/
theorem multiStirlingSecondSeries_def (k : List ℤ) :
    multiStirlingSecondSeries k =
      (PowerSeries.multiLog ℚ k).subst (1 - (PowerSeries.exp ℚ).subst (1 - PowerSeries.exp ℚ)) :=
  rfl

/-- Multi-Stirling numbers of the second kind
$\genfrac{\{}{\}}{0pt}{}{n}{k_1, \dots, k_r} \in \mathbb{Q}$ (equation (18)):
$\mathrm{Li}_{k_1, \dots, k_r}(1 - e^{1 - e^t}) =
\sum_{n=r}^{\infty} \genfrac{\{}{\}}{0pt}{}{n}{k_1, \dots, k_r} \frac{t^n}{n!}$. -/
noncomputable def multiStirlingSecond (k : List ℤ) (n : ℕ) : ℚ :=
  (n.factorial : ℚ) * PowerSeries.coeff n (multiStirlingSecondSeries k)

/-- Definitional unfolding of `multiStirlingSecond`. -/
theorem multiStirlingSecond_def (k : List ℤ) (n : ℕ) :
    multiStirlingSecond k n =
      (n.factorial : ℚ) * PowerSeries.coeff n (multiStirlingSecondSeries k) :=
  rfl

end Papers.arxiv_2303_00275
