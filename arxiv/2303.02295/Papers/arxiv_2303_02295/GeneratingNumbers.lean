module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, Hye Kyung Kim,
   "Some identities on degenerate hyperbolic functions arising from $p$-adic integrals on
   $\mathbb{Z}_p$", arXiv:2303.02295, https://arxiv.org/abs/2303.02295v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.NumberTheory.Padics.DegenerateMoments
public import Papers.arxiv_2303_02295.CauchyNumbers

/-!
# Degenerate Bernoulli Numbers, Degenerate Euler Numbers, and $p$-adic Integral Moments

Formal exponential generating series, classical $\lambda \to 0$ limits, sharp ultrametric
convergence, and Volkenborn / fermionic $p$-adic integral representations for:
- the fully degenerate Bernoulli numbers $\beta_{n, \lambda}$ defined by
  $L_\lambda(t) / (e_\lambda(t) - 1) = \sum_{n=0}^\infty \beta_{n, \lambda} t^n / n!$, and
- the Carlitz degenerate Euler numbers $\mathcal{E}_{n, \lambda}$ defined by
  $2 / (e_\lambda(t) + 1) = \sum_{n=0}^\infty \mathcal{E}_{n, \lambda} t^n / n!$.

All declarations recall canonical carriers and theorems from
`PaperLib.NumberTheory.Bernoulli.FullyDegenerate`,
`PaperLib.NumberTheory.BernoulliPolynomial.DegenerateEuler`, and
`PaperLib.NumberTheory.Padics.DegenerateMoments`, while re-exporting the Cauchy number
formalization from `Papers.arxiv_2303_02295.CauchyNumbers`. All results are proved using
standard Lean axioms.

## Main declarations
- `Papers.arxiv_2303_02295.degExpSubOneDivX`, `Papers.arxiv_2303_02295.degLogDivX`,
  `Papers.arxiv_2303_02295.degBernoulliSeries`, `Papers.arxiv_2303_02295.degBernoulli`,
  `Papers.arxiv_2303_02295.degBernoulli_zero_left`,
  `Papers.arxiv_2303_02295.tendsto_degBernoulli_zero`.
- `Papers.arxiv_2303_02295.degEulerSeries`, `Papers.arxiv_2303_02295.degEuler`,
  `Papers.arxiv_2303_02295.degEuler_zero_left`,
  `Papers.arxiv_2303_02295.tendsto_degEuler_zero`.
- `Papers.arxiv_2303_02295.isBoundedPadic_degBernoulliSeries`,
  `Papers.arxiv_2303_02295.isBoundedPadic_degEulerSeries`,
  `Papers.arxiv_2303_02295.ultrametricEval_degBernoulliSeries`,
  `Papers.arxiv_2303_02295.ultrametricEval_degEulerSeries`.
- `Papers.arxiv_2303_02295.volkenbornIntegral_degenerateExp`,
  `Papers.arxiv_2303_02295.volkenbornIntegral_degenerateExp_eq_tsum`,
  `Papers.arxiv_2303_02295.tsum_degBernoulli_div_factorial`,
  `Papers.arxiv_2303_02295.volkenbornIntegral_degenerateDescFactorial`,
  `Papers.arxiv_2303_02295.volkenbornIntegral_exp_mul`,
  `Papers.arxiv_2303_02295.volkenbornIntegral_exp_mul_eq_tsum`.
- `Papers.arxiv_2303_02295.fermionicIntegral_degenerateExp`,
  `Papers.arxiv_2303_02295.fermionicIntegral_degenerateExp_eq_tsum`,
  `Papers.arxiv_2303_02295.tsum_degEuler_div_factorial`,
  `Papers.arxiv_2303_02295.fermionicIntegral_degenerateDescFactorial`,
  `Papers.arxiv_2303_02295.fermionicIntegral_exp_mul`,
  `Papers.arxiv_2303_02295.fermionicIntegral_exp_mul_eq_tsum`.

## Source correspondence
Formalizes Section 1 (`main.tex`, `arXiv:2303.02295v1`,
lines 75–180):
- Equations `\eqref{eq03}` and `\eqref{eq04}`: canonical `PadicInt.fermionicIntegral`,
  `PadicInt.tendsto_fermionicSum`, and `PadicInt.fermionicIntegral_shift_add` from
  `PaperLib.NumberTheory.Padics.FermionicDistribution`.
- Equations `\eqref{eq05}` and `\eqref{eq06}`: `volkenbornIntegral_exp_mul`,
  `volkenbornIntegral_exp_mul_eq_tsum`, `fermionicIntegral_exp_mul`,
  `fermionicIntegral_exp_mul_eq_tsum`.
- Cauchy numbers of the first kind (`main.tex`, lines 124–129): re-exported from
  `Papers.arxiv_2303_02295.CauchyNumbers`.
- Equation `\eqref{eq08}`: `degBernoulliSeries`, `degBernoulli`,
  `volkenbornIntegral_degenerateExp`, `volkenbornIntegral_degenerateExp_eq_tsum`,
  `tsum_degBernoulli_div_factorial`.
- Equation `\eqref{eq09}`: `degEulerSeries`, `degEuler`, `fermionicIntegral_degenerateExp`,
  `fermionicIntegral_degenerateExp_eq_tsum`, `tsum_degEuler_div_factorial`.
- Equation `\eqref{eq10}`: `volkenbornIntegral_degenerateDescFactorial`,
  `fermionicIntegral_degenerateDescFactorial`.

## Formalization notes
None in this module (see `Papers.arxiv_2303_02295.CauchyNumbers` for the Cauchy number
convergence-domain analysis).
-/

public section

open Filter Topology
open scoped Nat PowerSeries

namespace Papers.arxiv_2303_02295

/-! ### 1. Fully degenerate Bernoulli numbers and generating series -/

section DegenerateBernoulli

/-- The shifted degenerate exponential series $(e_\lambda(X) - 1) / X \in R\llbracket X \rrbracket$,
recalling `PaperLib.PowerSeries.degExpSubOneDivX`. -/
noncomputable abbrev degExpSubOneDivX := PaperLib.PowerSeries.degExpSubOneDivX

/-- The shifted degenerate logarithm series $L_\lambda(X) / X \in R\llbracket X \rrbracket$,
recalling `PaperLib.PowerSeries.degLogDivX`. -/
noncomputable abbrev degLogDivX := PaperLib.PowerSeries.degLogDivX

/-- The exponential generating series
$\sum_{n=0}^\infty \beta_{n, \lambda} \frac{X^n}{n!} \in R\llbracket X \rrbracket$
of the fully degenerate Bernoulli numbers, recalling `PaperLib.PowerSeries.fullyDegBernoulli`. -/
noncomputable abbrev degBernoulliSeries := PaperLib.PowerSeries.fullyDegBernoulli

/-- The $n$-th fully degenerate Bernoulli number $\beta_{n, \lambda} \in R$, recalling
`PaperLib.Bernoulli.fullyDegBernoulli`. -/
noncomputable abbrev degBernoulli {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R) (n : ℕ) : R :=
  PaperLib.Bernoulli.fullyDegBernoulli lam n

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Definitional unfolding of `degBernoulli`. -/
theorem degBernoulli_def (lam : R) (n : ℕ) :
    degBernoulli lam n = (n.factorial : R) * PowerSeries.coeff n (degBernoulliSeries R lam) :=
  PaperLib.Bernoulli.fullyDegBernoulli_def lam n

/-- Constant term of `degExpSubOneDivX R lam`. -/
theorem constantCoeff_degExpSubOneDivX (lam : R) :
    PowerSeries.constantCoeff (degExpSubOneDivX R lam) = 1 :=
  PaperLib.PowerSeries.constantCoeff_degExpSubOneDivX lam

/-- Shifting identity `X * degExpSubOneDivX R lam = degExp lam 1 - 1`. -/
theorem X_mul_degExpSubOneDivX (lam : R) :
    (PowerSeries.X : R⟦X⟧) * degExpSubOneDivX R lam = PowerSeries.degExp lam (1 : R) - 1 :=
  PaperLib.PowerSeries.X_mul_degExpSubOneDivX lam

/-- Shifting identity `X * degLogDivX R lam = degLog lam`. -/
theorem X_mul_degLogDivX (lam : R) :
    (PowerSeries.X : R⟦X⟧) * degLogDivX R lam = PowerSeries.degLog lam :=
  PaperLib.PowerSeries.X_mul_degLogDivX lam

/-- Formal generating relation
$(e_\lambda(X) - 1) \sum_{n=0}^\infty \beta_{n, \lambda} \frac{X^n}{n!} = L_\lambda(X)$. -/
theorem degExp_sub_one_mul_degBernoulliSeries (lam : R) :
    (PowerSeries.degExp lam (1 : R) - 1) * degBernoulliSeries R lam = PowerSeries.degLog lam :=
  PaperLib.PowerSeries.degExp_sub_one_mul_fullyDegBernoulli lam

/-- Coefficient formula `coeff n (degBernoulliSeries R lam) = degBernoulli lam n / n!` over a
`ℚ`-algebra `R`. -/
theorem coeff_degBernoulliSeries (lam : R) (n : ℕ) :
    PowerSeries.coeff n (degBernoulliSeries R lam) =
      algebraMap ℚ R (n.factorial : ℚ)⁻¹ * degBernoulli lam n :=
  PaperLib.PowerSeries.coeff_fullyDegBernoulli lam n

/-- Base value $\beta_{0, \lambda} = 1$. -/
theorem degBernoulli_zero (lam : R) : degBernoulli lam 0 = 1 :=
  PaperLib.Bernoulli.fullyDegBernoulli_zero lam

/-- First fully degenerate Bernoulli number $\beta_{1, \lambda} = -1 / 2$. -/
theorem degBernoulli_one (lam : R) : degBernoulli lam 1 = algebraMap ℚ R (-1 / 2) :=
  PaperLib.Bernoulli.fullyDegBernoulli_one lam

/-- Second fully degenerate Bernoulli number $\beta_{2, \lambda} = \frac{1}{6}(1 + 3\lambda)$. -/
theorem degBernoulli_two (lam : R) :
    degBernoulli lam 2 = algebraMap ℚ R (1 / 6) * (1 + 3 * lam) :=
  PaperLib.Bernoulli.fullyDegBernoulli_two lam

/-- Classical specialization at $\lambda = 0$: $\beta_{n, 0} = B_n$. -/
theorem degBernoulli_zero_left (n : ℕ) :
    degBernoulli (0 : R) n = algebraMap ℚ R (_root_.bernoulli n) :=
  PaperLib.Bernoulli.fullyDegBernoulli_zero_left n

/-- Classical limit $\lim_{\lambda \to 0} \beta_{n, \lambda} = B_n$ in any topological
$\mathbb{Q}$-algebra. -/
theorem tendsto_degBernoulli_zero {K : Type*} [CommRing K] [TopologicalSpace K]
    [IsTopologicalRing K] [Algebra ℚ K] (n : ℕ) :
    Tendsto (fun lam : K ↦ degBernoulli lam n)
      (𝓝 (0 : K)) (𝓝 (algebraMap ℚ K (_root_.bernoulli n))) :=
  PaperLib.Bernoulli.tendsto_fullyDegBernoulli_zero n

end DegenerateBernoulli

/-! ### 2. Carlitz degenerate Euler numbers and generating series -/

section DegenerateEuler

/-- The exponential generating series
$\sum_{n=0}^\infty \mathcal{E}_{n, \lambda} \frac{X^n}{n!} \in R\llbracket X \rrbracket$
of the Carlitz degenerate Euler numbers, recalling `PowerSeries.degenerateEulerPoly`. -/
noncomputable abbrev degEulerSeries (R : Type*) [CommRing R] [Algebra ℚ R] (lam : R) : R⟦X⟧ :=
  PowerSeries.degenerateEulerPoly (R := R) lam 0

/-- The $n$-th Carlitz degenerate Euler number $\mathcal{E}_{n, \lambda} \in R$, recalling
`Bernoulli.degenerateEulerNumber`. -/
noncomputable abbrev degEuler {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R) (n : ℕ) : R :=
  Bernoulli.degenerateEulerNumber lam n

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Definitional unfolding of `degEuler`. -/
theorem degEuler_def (lam : R) (n : ℕ) :
    degEuler lam n = (n.factorial : R) * PowerSeries.coeff n (degEulerSeries R lam) :=
  Bernoulli.degenerateEulerNumber_def lam n

/-- Formal generating relation
$(e_\lambda(X) + 1) \sum_{n=0}^\infty \mathcal{E}_{n, \lambda} \frac{X^n}{n!} = 2$. -/
theorem degExp_add_one_mul_degEulerSeries (lam : R) :
    (PowerSeries.degExp lam (1 : R) + 1) * degEulerSeries R lam = 2 :=
  PowerSeries.degExp_add_one_mul_degenerateEulerPoly_zero lam

/-- Coefficient formula `coeff n (degEulerSeries R lam) = degEuler lam n / n!`. -/
theorem coeff_degEulerSeries (lam : R) (n : ℕ) :
    PowerSeries.coeff n (degEulerSeries R lam) =
      algebraMap ℚ R (n.factorial : ℚ)⁻¹ * degEuler lam n := by
  rw [PowerSeries.coeff_degenerateEulerPoly_zero, Algebra.smul_def]

/-- Base value $\mathcal{E}_{0, \lambda} = 1$. -/
theorem degEuler_zero (lam : R) : degEuler lam 0 = 1 :=
  Bernoulli.degenerateEulerNumber_zero lam

/-- First degenerate Euler number $\mathcal{E}_{1, \lambda} = -1 / 2$. -/
theorem degEuler_one (lam : R) : degEuler lam 1 = algebraMap ℚ R (-1 / 2) :=
  Bernoulli.degenerateEulerNumber_one lam

/-- Second degenerate Euler number $\mathcal{E}_{2, \lambda} = \frac{1}{2} \lambda$. -/
theorem degEuler_two (lam : R) : degEuler lam 2 = algebraMap ℚ R (1 / 2) * lam :=
  Bernoulli.degenerateEulerNumber_two lam

/-- Classical specialization at $\lambda = 0$: $\mathcal{E}_{n, 0} = E_n(0)$. -/
theorem degEuler_zero_left (n : ℕ) :
    degEuler (0 : R) n = Polynomial.aeval (0 : R) (Polynomial.euler n) :=
  Bernoulli.degenerateEulerNumber_zero_left n

/-- Classical limit $\lim_{\lambda \to 0} \mathcal{E}_{n, \lambda} = E_n(0)$ in any topological
$\mathbb{Q}$-algebra. -/
theorem tendsto_degEuler_zero {K : Type*} [CommRing K] [TopologicalSpace K]
    [IsTopologicalRing K] [Algebra ℚ K] (n : ℕ) :
    Tendsto (fun lam : K ↦ degEuler lam n)
      (𝓝 (0 : K)) (𝓝 (algebraMap ℚ K ((Polynomial.euler n).eval 0))) :=
  PaperLib.Bernoulli.tendsto_degenerateEulerNumber_zero n

end DegenerateEuler

/-! ### 3. $p$-adic convergence, Volkenborn integrals, and fermionic $p$-adic integrals -/

section PadicMoments

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K]

/-- Sharp convergence radius for `degBernoulliSeries K lam`: when `1 ≤ ‖lam‖` and
`0 ≤ r` satisfies `r * ‖lam‖ ≤ Padic.expRadius p`, `degBernoulliSeries K lam` is bounded at `r`. -/
theorem isBoundedPadic_degBernoulliSeries [Algebra ℚ K] {lam : K} (hlam : 1 ≤ ‖lam‖) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r * ‖lam‖ ≤ Padic.expRadius p) :
    PowerSeries.IsBoundedPadic r (degBernoulliSeries K lam) :=
  PaperLib.Padic.isBoundedPadic_fullyDegBernoulli (p := p) hr0 (by rwa [max_eq_right hlam])

/-- Existence of a positive convergence radius `r ≤ expRadius p` for `degBernoulliSeries K lam`. -/
theorem exists_isBoundedPadic_degBernoulliSeries [Algebra ℚ K] (lam : K) :
    ∃ r : ℝ, 0 < r ∧ r ≤ Padic.expRadius p ∧
      PowerSeries.IsBoundedPadic r (degBernoulliSeries K lam) :=
  PaperLib.Padic.exists_isBoundedPadic_fullyDegBernoulli (p := p) lam

/-- Sharp convergence radius for `degEulerSeries K lam` when `p ≠ 2` and `1 ≤ ‖lam‖`. -/
theorem isBoundedPadic_degEulerSeries [Algebra ℚ K] (hp2 : p ≠ 2) {lam : K} (hlam : 1 ≤ ‖lam‖)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r * ‖lam‖ ≤ Padic.expRadius p) :
    PowerSeries.IsBoundedPadic r (degEulerSeries K lam) :=
  PaperLib.Padic.isBoundedPadic_degenerateEuler_zero (p := p) hp2 hr0 (by rwa [max_eq_right hlam])

/-- Existence of a positive convergence radius `r ≤ expRadius p` for `degEulerSeries K lam`. -/
theorem exists_isBoundedPadic_degEulerSeries [Algebra ℚ K] (lam : K) :
    ∃ r : ℝ, 0 < r ∧ r ≤ Padic.expRadius p ∧
      PowerSeries.IsBoundedPadic r (degEulerSeries K lam) :=
  PaperLib.Padic.exists_isBoundedPadic_degenerateEuler (p := p) lam

variable [CompleteSpace K]

/-- Ultrametric evaluation of `degBernoulliSeries K lam` for `1 ≤ ‖lam‖`, `t ≠ 0`, and
`‖lam * t‖ < Padic.expRadius p`. -/
theorem ultrametricEval_degBernoulliSeries [Algebra ℚ K] {lam t : K} (hlam : 1 ≤ ‖lam‖)
    (ht0 : t ≠ 0) (ht : ‖lam * t‖ < Padic.expRadius p) :
    PowerSeries.ultrametricEval (degBernoulliSeries K lam) t =
      Padic.degLog lam t / (Padic.degenerateExp lam 1 t - 1) :=
  PaperLib.Padic.ultrametricEval_fullyDegBernoulli (p := p) ht0
    (by rwa [max_eq_right hlam, ← norm_mul])

/-- Ultrametric evaluation of `degEulerSeries K lam` for odd `p`, `1 ≤ ‖lam‖`, and
`‖lam * t‖ < Padic.expRadius p`. -/
theorem ultrametricEval_degEulerSeries [Algebra ℚ K] (hp2 : p ≠ 2) {lam t : K}
    (hlam : 1 ≤ ‖lam‖) (ht : ‖lam * t‖ < Padic.expRadius p) :
    PowerSeries.ultrametricEval (degEulerSeries K lam) t =
      2 / (Padic.degenerateExp lam 1 t + 1) :=
  PaperLib.Padic.ultrametricEval_degenerateEuler_zero (p := p) hp2
    (by rwa [max_eq_right hlam, ← norm_mul])

/-- Volkenborn integral of the degenerate exponential: for `1 ≤ ‖lam‖`, `t ≠ 0`, and
`‖lam * t‖ < Padic.expRadius p`,
$\int_{\mathbb{Z}_p} e_\lambda^x(t)\,d\mu(x) = \frac{L_\lambda(t)}{e_\lambda(t) - 1}$. -/
theorem volkenbornIntegral_degenerateExp {lam t : K} (hlam : 1 ≤ ‖lam‖) (ht0 : t ≠ 0)
    (ht : ‖lam * t‖ < Padic.expRadius p) :
    PadicInt.volkenbornIntegral
        (fun x : ℤ_[p] ↦ Padic.degenerateExp lam (algebraMap ℚ_[p] K (x : ℚ_[p])) t) =
      Padic.degLog lam t / (Padic.degenerateExp lam 1 t - 1) :=
  PaperLib.PadicInt.volkenbornIntegral_degenerateExp ht0 (by rwa [max_eq_right hlam, ← norm_mul])

/-- Volkenborn integral generating series of fully degenerate Bernoulli numbers (including `t = 0`):
$\int_{\mathbb{Z}_p} e_\lambda^x(t)\,d\mu(x) =
\sum_{n=0}^\infty \beta_{n, \lambda} \frac{t^n}{n!}$. -/
theorem volkenbornIntegral_degenerateExp_eq_tsum [Algebra ℚ K] {lam t : K} (hlam : 1 ≤ ‖lam‖)
    (ht : ‖lam * t‖ < Padic.expRadius p) :
    PadicInt.volkenbornIntegral
        (fun x : ℤ_[p] ↦ Padic.degenerateExp lam (algebraMap ℚ_[p] K (x : ℚ_[p])) t) =
      ∑' n : ℕ, degBernoulli lam n * (t ^ n / (n.factorial : K)) :=
  PaperLib.PadicInt.volkenbornIntegral_degenerateExp_eq_tsum
    (by rwa [max_eq_right hlam, ← norm_mul])

/-- Exponential generating series identity for `degBernoulli`:
$\sum_{n=0}^\infty \beta_{n, \lambda} \frac{t^n}{n!} = \frac{L_\lambda(t)}{e_\lambda(t) - 1}$. -/
theorem tsum_degBernoulli_div_factorial [Algebra ℚ K] {lam t : K} (hlam : 1 ≤ ‖lam‖)
    (ht0 : t ≠ 0) (ht : ‖lam * t‖ < Padic.expRadius p) :
    (∑' n : ℕ, degBernoulli lam n * (t ^ n / (n.factorial : K))) =
      Padic.degLog lam t / (Padic.degenerateExp lam 1 t - 1) :=
  PaperLib.PadicInt.tsum_fullyDegBernoulli_div_factorial (p := p) ht0
    (by rwa [max_eq_right hlam, ← norm_mul])

/-- Volkenborn integral of degenerate falling factorials: for `1 ≤ ‖lam‖` and `n : ℕ`,
$\int_{\mathbb{Z}_p} (x)_{n, \lambda}\,d\mu(x) = \beta_{n, \lambda}$. -/
theorem volkenbornIntegral_degenerateDescFactorial [Algebra ℚ K] {lam : K} (hlam : 1 ≤ ‖lam‖)
    (n : ℕ) :
    PadicInt.volkenbornIntegral
        (fun x : ℤ_[p] ↦ degenerateDescFactorial lam (algebraMap ℚ_[p] K (x : ℚ_[p])) n) =
      degBernoulli lam n :=
  have _ := hlam
  PaperLib.PadicInt.volkenbornIntegral_degenerateDescFactorial lam n

/-- Fermionic $p$-adic integral of the degenerate exponential: for odd `p`, `1 ≤ ‖lam‖`, and
`‖lam * t‖ < Padic.expRadius p`,
$\int_{\mathbb{Z}_p} e_\lambda^x(t)\,d\mu_{-1}(x) = \frac{2}{e_\lambda(t) + 1}$. -/
theorem fermionicIntegral_degenerateExp (hp2 : p ≠ 2) {lam t : K} (hlam : 1 ≤ ‖lam‖)
    (ht : ‖lam * t‖ < Padic.expRadius p) :
    PadicInt.fermionicIntegral p hp2 (K := K)
        ⟨fun x : ℤ_[p] ↦ Padic.degenerateExp lam (algebraMap ℚ_[p] K (x : ℚ_[p])) t, by
          simpa only [zero_add] using Padic.continuous_degenerateExp_add (p := p) (lam := lam)
            (x := (0 : K)) (t := t)
            (by rwa [norm_zero, max_eq_right (norm_nonneg lam), max_eq_right hlam, ← norm_mul])⟩ =
      2 / (Padic.degenerateExp lam 1 t + 1) :=
  PaperLib.PadicInt.fermionicIntegral_degenerateExp hp2 (by rwa [max_eq_right hlam, ← norm_mul])

/-- Fermionic $p$-adic integral generating series of degenerate Euler numbers for odd `p`:
$\int_{\mathbb{Z}_p} e_\lambda^x(t)\,d\mu_{-1}(x) =
\sum_{n=0}^\infty \mathcal{E}_{n, \lambda} \frac{t^n}{n!}$. -/
theorem fermionicIntegral_degenerateExp_eq_tsum [Algebra ℚ K] (hp2 : p ≠ 2) {lam t : K}
    (hlam : 1 ≤ ‖lam‖) (ht : ‖lam * t‖ < Padic.expRadius p) :
    PadicInt.fermionicIntegral p hp2 (K := K)
        ⟨fun x : ℤ_[p] ↦ Padic.degenerateExp lam (algebraMap ℚ_[p] K (x : ℚ_[p])) t, by
          simpa only [zero_add] using Padic.continuous_degenerateExp_add (p := p) (lam := lam)
            (x := (0 : K)) (t := t)
            (by rwa [norm_zero, max_eq_right (norm_nonneg lam), max_eq_right hlam, ← norm_mul])⟩ =
      ∑' n : ℕ, degEuler lam n * (t ^ n / (n.factorial : K)) :=
  PaperLib.PadicInt.fermionicIntegral_degenerateExp_eq_tsum hp2
    (by rwa [max_eq_right hlam, ← norm_mul])

/-- Exponential generating series identity for `degEuler`:
$\sum_{n=0}^\infty \mathcal{E}_{n, \lambda} \frac{t^n}{n!} = \frac{2}{e_\lambda(t) + 1}$. -/
theorem tsum_degEuler_div_factorial [Algebra ℚ K] (hp2 : p ≠ 2) {lam t : K} (hlam : 1 ≤ ‖lam‖)
    (ht : ‖lam * t‖ < Padic.expRadius p) :
    (∑' n : ℕ, degEuler lam n * (t ^ n / (n.factorial : K))) =
      2 / (Padic.degenerateExp lam 1 t + 1) :=
  PaperLib.PadicInt.tsum_degenerateEulerNumber_div_factorial (p := p) hp2
    (by rwa [max_eq_right hlam, ← norm_mul])

/-- Fermionic $p$-adic integral of degenerate falling factorials: for odd `p`, `1 ≤ ‖lam‖`, and
`n : ℕ`, $\int_{\mathbb{Z}_p} (x)_{n, \lambda}\,d\mu_{-1}(x) = \mathcal{E}_{n, \lambda}$. -/
theorem fermionicIntegral_degenerateDescFactorial [Algebra ℚ K] (hp2 : p ≠ 2) {lam : K}
    (hlam : 1 ≤ ‖lam‖) (n : ℕ) :
    PadicInt.fermionicIntegral p hp2 (K := K)
        ⟨fun x : ℤ_[p] ↦ degenerateDescFactorial lam (algebraMap ℚ_[p] K (x : ℚ_[p])) n,
          by simpa only [zero_add] using
            Padic.continuous_degenerateDescFactorial_add (p := p) lam 0 n⟩ =
      degEuler lam n :=
  have _ := hlam
  PaperLib.PadicInt.fermionicIntegral_degenerateDescFactorial hp2 lam n

/-- Classical Volkenborn integral of $\exp(x t)$ for `0 < ‖t‖ < Padic.expRadius p`:
$\int_{\mathbb{Z}_p} e^{x t}\,d\mu(x) = \frac{t}{e^t - 1}$. -/
theorem volkenbornIntegral_exp_mul {t : K} (ht0 : t ≠ 0) (ht : ‖t‖ < Padic.expRadius p) :
    PadicInt.volkenbornIntegral
        (fun x : ℤ_[p] ↦ Padic.exp (algebraMap ℚ_[p] K (x : ℚ_[p]) * t)) =
      t / (Padic.exp t - 1) :=
  PaperLib.PadicInt.volkenbornIntegral_exp_mul ht0 ht

/-- Classical Volkenborn integral generating series of Bernoulli numbers (including `t = 0`):
$\int_{\mathbb{Z}_p} e^{x t}\,d\mu(x) = \sum_{n=0}^\infty B_n \frac{t^n}{n!}$. -/
theorem volkenbornIntegral_exp_mul_eq_tsum [Algebra ℚ K] {t : K} (ht : ‖t‖ < Padic.expRadius p) :
    PadicInt.volkenbornIntegral
        (fun x : ℤ_[p] ↦ Padic.exp (algebraMap ℚ_[p] K (x : ℚ_[p]) * t)) =
      ∑' n : ℕ, algebraMap ℚ K (_root_.bernoulli n) * (t ^ n / (n.factorial : K)) :=
  PaperLib.PadicInt.volkenbornIntegral_exp_mul_eq_tsum ht

/-- Classical fermionic $p$-adic integral of $\exp(x t)$ for odd `p` and `‖t‖ < Padic.expRadius p`:
$\int_{\mathbb{Z}_p} e^{x t}\,d\mu_{-1}(x) = \frac{2}{e^t + 1}$. -/
theorem fermionicIntegral_exp_mul (hp2 : p ≠ 2) {t : K} (ht : ‖t‖ < Padic.expRadius p) :
    PadicInt.fermionicIntegral p hp2 (K := K)
        ⟨fun x : ℤ_[p] ↦ Padic.exp (algebraMap ℚ_[p] K (x : ℚ_[p]) * t), by
          simpa only [zero_add, Padic.degenerateExp_zero_left] using
            Padic.continuous_degenerateExp_add (p := p) (lam := (0 : K)) (x := (0 : K))
              (by simpa only [norm_zero, max_self, max_eq_left zero_le_one, one_mul] using ht)⟩ =
      2 / (Padic.exp t + 1) :=
  PaperLib.PadicInt.fermionicIntegral_exp_mul hp2 ht

/-- Classical fermionic $p$-adic integral generating series of Euler numbers for odd `p`:
$\int_{\mathbb{Z}_p} e^{x t}\,d\mu_{-1}(x) = \sum_{n=0}^\infty E_n(0) \frac{t^n}{n!}$. -/
theorem fermionicIntegral_exp_mul_eq_tsum [Algebra ℚ K] (hp2 : p ≠ 2) {t : K}
    (ht : ‖t‖ < Padic.expRadius p) :
    PadicInt.fermionicIntegral p hp2 (K := K)
        ⟨fun x : ℤ_[p] ↦ Padic.exp (algebraMap ℚ_[p] K (x : ℚ_[p]) * t), by
          simpa only [zero_add, Padic.degenerateExp_zero_left] using
            Padic.continuous_degenerateExp_add (p := p) (lam := (0 : K)) (x := (0 : K))
              (by simpa only [norm_zero, max_self, max_eq_left zero_le_one, one_mul] using ht)⟩ =
      ∑' n : ℕ, degEuler (0 : K) n * (t ^ n / (n.factorial : K)) :=
  PaperLib.PadicInt.fermionicIntegral_exp_mul_eq_tsum hp2 ht

end PadicMoments

end Papers.arxiv_2303_02295
