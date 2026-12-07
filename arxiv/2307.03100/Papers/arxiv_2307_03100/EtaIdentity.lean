module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. S. Dowker, "Note on a numerical equality
   regarding the eta invariant on Berger spheres", arXiv:2307.03100 (v2),
   https://arxiv.org/abs/2307.03100. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ArsinhRatio
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2307_03100.BarnesConformalAnomaly
public import Papers.arxiv_2307_03100.BergerMetric
public import Papers.arxiv_2307_03100.NorlundNumbers

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Berger-Sphere Dirac Eta Invariant and Even-Sphere Conformal Anomaly Identity

This module formalizes under standard Lean axioms the core equivalence, analytic generating
series, spin-factor identity, and benchmark evaluations of J. S. Dowker, *"Note on a numerical
equality regarding the eta invariant on Berger spheres"*, `arXiv:2307.03100v2`:

1. **Three independent definitions of the Berger-sphere Dirac $\eta$-invariant and their
   equivalence**:
   - Weingart's extrinsic generating series `weingartSeries` and `bergerEta n ρ`, vanishing on
     the round sphere (`ρ = 0`) and in odd parity;
   - Habel's conjectured finite-sum coefficient `habelCoeff n`;
   - The Nörlund / higher-order Bernoulli coefficient `etaCoeff n = D_n^{(n)} / (2^{n-1} n!)`.
   We prove `bergerEta n ρ = (etaCoeff n : ℝ) * ρ ^ n` for all `n`, and `etaCoeff n = habelCoeff n`
   together with `bergerEta n ρ = (habelCoeff n : ℝ) * ρ ^ n` for all even `n ≥ 2`.
2. **Real-analytic Weingart generating function and sharp disk convergence (`|ρ * z| < 2`)**:
   We define `weingartGenFun ρ z = arsinhRatio (ρ * z / 2) / √(1 + (ρ * z / 2) ^ 2)`, identify it
   with the logarithmic derivative `z * d/dz log (2 * arsinh (ρ z / 2))`, extend it holomorphically
   to the unit disk `{w : ℂ | ‖w‖ < 1}`, match its Taylor power series with
   `weingartUnitSeries ℂ`, and deduce unconditional `HasSum` convergence on the full open disk
   `|ρ * z| < 2`.
3. **Seven benchmark values and historical footnotes**:
   We verify `etaCoeff` and `habelCoeff` for `n ∈ {2, 4, 6, 8, 10, 12, 14}` against Dowker's
   explicit rational list, examine the sign convention in Habel and Peter's formula, and check the
   numerator/denominator cancellation in Nörlund's `n = 12` table entry.
4. **Even-sphere conformal anomaly spin-factor identity and printed `(ceen)` discrepancy**:
   For every even `n ≥ 2`, we prove `diracZetaEvenSphere n 0 = 2 ^ (n / 2) * etaCoeff n`, express
   it directly on the Riemannian Berger sphere `(S^{2n-1}, bergerSphereMetric (n - 1) ρ)` for
   `ρ > -1`, `ρ ≠ 0`, incorporate the fermionic sign `fermionicConformalAnomalyEvenSphere`, and
   exhibit the factor-of-2 discrepancy at `n = 2` in the first line of `(ceen)`.
5. **Extreme oblate limit, spin-1 signature remark, Hirzebruch $\hat{A}$ top term, and joint
   non-vacuity**:
   We prove the adiabatic limit `ρ → -1` paired with Reeb-fiber radical collapse, the spin-1
   signature evaluation `2 * ρ ^ 2 / 3` on $\widetilde{\mathrm{S}}^3$, the top-degree
   $\hat{A}(2X)^n$ formula for `etaCoeff n`, and a joint non-vacuity witness on the genuine
   7-dimensional Berger sphere $\widetilde{\mathrm{S}}^7$.

## Main declarations

- `Papers.«arxiv-2307.03100».weingartSeries`, `Papers.«arxiv-2307.03100».bergerEta`,
  `Papers.«arxiv-2307.03100».habelCoeff`, `Papers.«arxiv-2307.03100».etaCoeff`,
  `Papers.«arxiv-2307.03100».weingartSeries_eq`,
  `Papers.«arxiv-2307.03100».bergerEta_eq_etaCoeff_mul_pow`,
  `Papers.«arxiv-2307.03100».etaCoeff_eq_habelCoeff`,
  `Papers.«arxiv-2307.03100».bergerEta_eq_habelCoeff_mul_pow`.
- `Papers.«arxiv-2307.03100».weingartGenFun`,
  `Papers.«arxiv-2307.03100».mul_deriv_log_two_mul_arsinh_eq_weingartGenFun`,
  `Papers.«arxiv-2307.03100».hasSum_bergerEta_weingartGenFun`,
  `Papers.«arxiv-2307.03100».tsum_bergerEta_succ_eq_mul_deriv_log`.
- `Papers.«arxiv-2307.03100».etaCoeff_two` .. `Papers.«arxiv-2307.03100».etaCoeff_fourteen`,
  `Papers.«arxiv-2307.03100».habelCoeff_two` .. `Papers.«arxiv-2307.03100».habelCoeff_fourteen`.
- `Papers.«arxiv-2307.03100».diracZetaEvenSphere_zero_eq_spinFactor_mul_etaCoeff`,
  `Papers.«arxiv-2307.03100».bergerSphere_bergerEta_div_pow_eq_diracZetaEvenSphere`,
  `Papers.«arxiv-2307.03100».fermionicConformalAnomalyEvenSphere`,
  `Papers.«arxiv-2307.03100».ceen_printed_factor_four_counterexample_two`.
- `Papers.«arxiv-2307.03100».tendsto_bergerEta_neg_one_even`,
  `Papers.«arxiv-2307.03100».bergerSignatureEta3`,
  `Papers.«arxiv-2307.03100».etaCoeff_eq_coeff_diag_rescale_two_aHatSeries_pow`,
  `Papers.«arxiv-2307.03100».bergerSphere7_intended_domain_nonvacuity`.

## Source correspondence

- `main.tex` (`arXiv:2307.03100v2`):
  - Section 1, round-sphere vanishing (line 2364): `bergerEta_zero_right`.
  - Section 2, eq. `(Wein)` and monomial scaling (lines 2386–2400): `weingartSeries`,
    `bergerEta`, `weingartSeries_eq`, `weingartGenFun`,
    `mul_deriv_log_two_mul_arsinh_eq_weingartGenFun`, `hasSum_bergerEta_weingartGenFun`.
  - Section 2, eq. `(hab)` and Footnote 4 (lines 2401–2409): `habelCoeff`,
    `etaCoeff_eq_habelCoeff`, `bergerEta_eq_habelCoeff_mul_pow`.
  - Section 2, eq. `(values)` (lines 2411–2415): `etaCoeff_two` .. `etaCoeff_fourteen`,
    `habelCoeff_two` .. `habelCoeff_fourteen`.
  - Section 3, spin-factor identity, eq. `(ceen)`, and Footnote 6 (lines 2417–2444):
    `etaCoeff`, `diracZetaEvenSphere_zero_eq_spinFactor_mul_etaCoeff`,
    `fermionicConformalAnomalyEvenSphere_eq`, `ceen_printed_factor_four_counterexample_two`.
  - Section 4, adiabatic limit `ρ → -1`, spin-1 signature on $\widetilde{\mathrm{S}}^3$, and
    $\hat{A}$ top term (lines 2448–2454): `tendsto_bergerEta_neg_one_even`, `bergerSignatureEta3`,
    `etaCoeff_eq_coeff_diag_rescale_two_aHatSeries_pow`.
-/

public section

open Filter Topology
open scoped Manifold Polynomial PowerSeries NNReal

namespace Papers.arxiv_2307_03100

/-! ### 1. Three independent definitions and their equivalence -/

section ThreeDefinitions

/-- Weingart's formal generating series
$1 + \frac{1}{2} \sum_{n=1}^{\infty} \eta_n(\rho) X^n = \mathrm{weingartUnitSeries}(R)(\rho X / 2)$
over a commutative $\mathbb{Q}$-algebra $R$. -/
noncomputable def weingartSeries (R : Type*) [CommRing R] [Algebra ℚ R] (ρ : R) : R⟦X⟧ :=
  PowerSeries.rescale (algebraMap ℚ R (1 / 2) * ρ) (weingartUnitSeries R)

/-- Definitional unfolding of `weingartSeries`. -/
theorem weingartSeries_def (R : Type*) [CommRing R] [Algebra ℚ R] (ρ : R) :
    weingartSeries R ρ =
      PowerSeries.rescale (algebraMap ℚ R (1 / 2) * ρ) (weingartUnitSeries R) := by
  rfl

/-- Coefficient of $X^n$ in `weingartSeries R ρ`. -/
@[simp, grind =]
theorem coeff_weingartSeries {R : Type*} [CommRing R] [Algebra ℚ R] (ρ : R) (n : ℕ) :
    PowerSeries.coeff n (weingartSeries R ρ) =
      (algebraMap ℚ R (1 / 2) * ρ) ^ n * PowerSeries.coeff n (weingartUnitSeries R) := by
  rw [weingartSeries_def, PowerSeries.coeff_rescale]

/-- Constant coefficient of `weingartSeries R ρ`. -/
@[simp, grind =]
theorem constantCoeff_weingartSeries {R : Type*} [CommRing R] [Algebra ℚ R] (ρ : R) :
    PowerSeries.constantCoeff (weingartSeries R ρ) = 1 := by
  rw [weingartSeries_def, PowerSeries.constantCoeff_rescale, constantCoeff_weingartUnitSeries]

/-- On the round sphere (`ρ = 0`), `weingartSeries R 0` reduces to `1`. -/
@[simp, grind =]
theorem weingartSeries_zero (R : Type*) [CommRing R] [Algebra ℚ R] :
    weingartSeries R 0 = 1 := by
  rw [weingartSeries_def, mul_zero, PowerSeries.rescale_zero, RingHom.comp_apply,
    constantCoeff_weingartUnitSeries, map_one]

/-- Weingart's extrinsic Dirac $\eta$-invariant $\eta_n(\rho)$ on the $(2n - 1)$-dimensional Berger
sphere, extracted from `weingartSeries ℝ ρ`. -/
noncomputable def bergerEta (n : ℕ) (ρ : ℝ) : ℝ :=
  if n = 0 then 0 else 2 * PowerSeries.coeff n (weingartSeries ℝ ρ)

/-- Definitional unfolding of `bergerEta`. -/
theorem bergerEta_def (n : ℕ) (ρ : ℝ) :
    bergerEta n ρ = if n = 0 then 0 else 2 * PowerSeries.coeff n (weingartSeries ℝ ρ) := by
  rfl

/-- At $n = 0$, `bergerEta 0 ρ = 0`. -/
@[simp, grind =]
theorem bergerEta_zero_left (ρ : ℝ) : bergerEta 0 ρ = 0 := by
  simp [bergerEta_def]

/-- On the round odd sphere (`ρ = 0`), the Dirac spectrum is symmetric and `bergerEta n 0 = 0`. -/
@[simp, grind =]
theorem bergerEta_zero_right (n : ℕ) : bergerEta n 0 = 0 := by
  by_cases hn : n = 0
  · subst hn; simp
  · rw [bergerEta_def, ite_eq_right hn, weingartSeries_zero, PowerSeries.coeff_one,
      ite_eq_right hn, mul_zero]

/-- Formal generating-series identity $1 + \frac{1}{2} \sum_{n=1}^{\infty} \eta_n(\rho) X^n =
\mathrm{weingartSeries}\;\mathbb{R}\;\rho$. -/
theorem weingartSeries_eq (ρ : ℝ) :
    1 + (1 / 2 : ℝ) • PowerSeries.mk (fun n ↦ bergerEta n ρ) = weingartSeries ℝ ρ := by
  ext n
  rw [map_add, PowerSeries.coeff_one, PowerSeries.coeff_smul, PowerSeries.coeff_mk, smul_eq_mul]
  by_cases hn : n = 0
  · subst hn
    rw [ite_eq_left rfl, bergerEta_zero_left, mul_zero, add_zero,
      PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_weingartSeries]
  · rw [ite_eq_right hn, zero_add, bergerEta_def, ite_eq_right hn]; ring

/-- Habel's conjectured rational coefficient $c_n$ from the finite sum over Bernoulli polynomials
and derivatives of `risingFactPoly n`. -/
noncomputable def habelCoeff (n : ℕ) : ℚ :=
  if n = 0 then 0
  else
    -(2 / ((n - 1).factorial : ℚ)) *
      ∑ l ∈ Finset.range n,
        (Polynomial.eval ((n : ℚ) / 2 - 1) (Polynomial.bernoulli (l + 1)) /
            ((l + 1).factorial : ℚ)) *
          Polynomial.eval (1 - (n : ℚ) / 2) (Polynomial.derivative^[l] (risingFactPoly n))

/-- Definitional unfolding of `habelCoeff`. -/
theorem habelCoeff_def (n : ℕ) :
    habelCoeff n =
      if n = 0 then 0
      else
        -(2 / ((n - 1).factorial : ℚ)) *
          ∑ l ∈ Finset.range n,
            (Polynomial.eval ((n : ℚ) / 2 - 1) (Polynomial.bernoulli (l + 1)) /
                ((l + 1).factorial : ℚ)) *
              Polynomial.eval (1 - (n : ℚ) / 2)
                (Polynomial.derivative^[l] (risingFactPoly n)) := by
  rfl

/-- Base value `habelCoeff 0 = 0`. -/
@[simp, grind =]
theorem habelCoeff_zero : habelCoeff 0 = 0 := by
  simp [habelCoeff_def]

/-- Nörlund / higher-order Bernoulli coefficient $c_n = \frac{1}{2^{n - 1} n!} D_n^{(n)}$
(with $c_0 = 0$). -/
noncomputable def etaCoeff (n : ℕ) : ℚ :=
  if n = 0 then 0 else 1 / ((2 : ℚ) ^ (n - 1) * (n.factorial : ℚ)) * norlundD n n

/-- Definitional unfolding of `etaCoeff`. -/
theorem etaCoeff_def (n : ℕ) :
    etaCoeff n =
      if n = 0 then 0 else 1 / ((2 : ℚ) ^ (n - 1) * (n.factorial : ℚ)) * norlundD n n := by
  rfl

/-- Base value `etaCoeff 0 = 0`. -/
@[simp, grind =]
theorem etaCoeff_zero : etaCoeff 0 = 0 := by
  simp [etaCoeff_def]

/-- Odd-index vanishing of `etaCoeff`. -/
theorem etaCoeff_of_odd {n : ℕ} (hodd : Odd n) : etaCoeff n = 0 := by
  have hn : n ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hodd
  rw [etaCoeff_def, ite_eq_right hn, norlundD_eq_zero_of_odd hodd, mul_zero]

/-- Higher-order Bernoulli polynomial expression
$c_n = \frac{2}{n!} B_n^{(n)}(n / 2)$ for every $n \ge 1$. -/
theorem etaCoeff_eq_two_div_factorial_mul_higherOrderBernoulli {n : ℕ} (hn : 1 ≤ n) :
    etaCoeff n =
      (2 : ℚ) / (n.factorial : ℚ) *
        Polynomial.aeval ((n : ℚ) / 2) (Polynomial.higherOrderBernoulli n n) := by
  rw [etaCoeff_def, ite_eq_right (by omega), two_div_factorial_mul_higherOrderBernoulli_half hn]

/-- Homogeneous monomial scaling $\eta_n(\rho) = c_n \rho^n$ for all $n \in \mathbb{N}$ and
$\rho \in \mathbb{R}$. -/
theorem bergerEta_eq_etaCoeff_mul_pow (n : ℕ) (ρ : ℝ) :
    bergerEta n ρ = (etaCoeff n : ℝ) * ρ ^ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [Nat.succ_eq_add_one, bergerEta_def, ite_eq_right hn, etaCoeff_def, ite_eq_right hn,
      coeff_weingartSeries, coeff_weingartUnitSeries ℝ (m + 1), Nat.add_sub_cancel]
    have hm_ne : ((m + 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
    have h2pow : (1 / 2 : ℝ) ^ m * (2 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
    simp only [eq_ratCast, Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_pow,
      Rat.cast_ofNat, Rat.cast_natCast, pow_succ']
    field_simp [hm_ne]
    linear_combination (ρ * ρ ^ m * (norlundD (m + 1) (m + 1) : ℝ)) * h2pow

/-- Odd-dimension vanishing $\eta_n(\rho) = 0$ for all odd $n$ and all $\rho \in \mathbb{R}$. -/
theorem bergerEta_of_odd {n : ℕ} (hodd : Odd n) (ρ : ℝ) : bergerEta n ρ = 0 := by
  rw [bergerEta_eq_etaCoeff_mul_pow, etaCoeff_of_odd hodd, Rat.cast_zero, zero_mul]

/-- Proof of Habel's conjecture: `etaCoeff n = habelCoeff n` for every even integer $n \ge 2$. -/
theorem etaCoeff_eq_habelCoeff {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    etaCoeff n = habelCoeff n := by
  rw [etaCoeff_def, habelCoeff_def, ite_eq_right (by omega), ite_eq_right (by omega)]
  exact norlundD_diag_eq_habel_sum hn heven

/-- Exact agreement between Weingart's extrinsic $\eta$-invariant and Habel's conjectured sum:
$\eta_n(\rho) = c_n^{\mathrm{Hab}} \rho^n$ for every even integer $n \ge 2$ and
$\rho \in \mathbb{R}$. -/
theorem bergerEta_eq_habelCoeff_mul_pow {n : ℕ} (hn : 2 ≤ n) (heven : Even n) (ρ : ℝ) :
    bergerEta n ρ = (habelCoeff n : ℝ) * ρ ^ n := by
  rw [bergerEta_eq_etaCoeff_mul_pow, etaCoeff_eq_habelCoeff hn heven]

end ThreeDefinitions

/-! ### 2. Real-analytic Weingart generating function and sharp disk convergence -/

section AnalyticGeneratingFunction

/-- Smooth real-analytic generating function
$W(\rho, z) = \frac{\rho z / 2}{\mathrm{arsinh}(\rho z / 2) \sqrt{1 + (\rho z / 2)^2}}$,
continuously extended by $1$ along $\rho z = 0$. -/
noncomputable def weingartGenFun (ρ z : ℝ) : ℝ :=
  Real.arsinhRatio (ρ * z / 2) / Real.sqrt (1 + (ρ * z / 2) ^ 2)

/-- Definitional unfolding of `weingartGenFun`. -/
theorem weingartGenFun_def (ρ z : ℝ) :
    weingartGenFun ρ z =
      Real.arsinhRatio (ρ * z / 2) / Real.sqrt (1 + (ρ * z / 2) ^ 2) := by
  rfl

/-- Value at $z = 0$: `weingartGenFun ρ 0 = 1`. -/
@[simp, grind =]
theorem weingartGenFun_zero_right (ρ : ℝ) : weingartGenFun ρ 0 = 1 := by
  simp [weingartGenFun_def]

/-- Value at $\rho = 0$: `weingartGenFun 0 z = 1`. -/
@[simp, grind =]
theorem weingartGenFun_zero_left (z : ℝ) : weingartGenFun 0 z = 1 := by
  simp [weingartGenFun_def]

/-- Even parity in $z$: `weingartGenFun ρ (-z) = weingartGenFun ρ z`. -/
@[simp, grind =]
theorem weingartGenFun_neg_right (ρ z : ℝ) : weingartGenFun ρ (-z) = weingartGenFun ρ z := by
  simp [weingartGenFun_def, mul_neg, neg_div]

private lemma hasDerivAt_two_mul_arsinh (ρ z : ℝ) :
    HasDerivAt (fun w : ℝ ↦ 2 * Real.arsinh (ρ * w / 2))
      (ρ / Real.sqrt (1 + (ρ * z / 2) ^ 2)) z := by
  have hlin : HasDerivAt (fun w : ℝ ↦ ρ * w / 2) (ρ / 2) z := by
    simpa only [mul_one] using ((hasDerivAt_id' z).const_mul ρ).div_const 2
  have hcomp := (Real.hasDerivAt_arsinh (ρ * z / 2)).comp z hlin
  refine (hcomp.const_mul 2).congr_deriv ?_
  ring

/-- Derivative of $\log(2\,\mathrm{arsinh}(\rho w / 2))$ at any point with $\rho z > 0$. -/
theorem hasDerivAt_log_two_mul_arsinh {ρ z : ℝ} (hpos : 0 < ρ * z) :
    HasDerivAt (fun w : ℝ ↦ Real.log (2 * Real.arsinh (ρ * w / 2)))
      (weingartGenFun ρ z / z) z := by
  have hu_pos : 0 < ρ * z / 2 := by linarith
  have hars_pos : 0 < Real.arsinh (ρ * z / 2) := Real.arsinh_pos_iff.mpr hu_pos
  have h2_ne : 2 * Real.arsinh (ρ * z / 2) ≠ 0 := (mul_pos zero_lt_two hars_pos).ne'
  have hz_ne : z ≠ 0 := right_ne_zero_of_mul hpos.ne'
  refine ((hasDerivAt_two_mul_arsinh ρ z).log h2_ne).congr_deriv ?_
  rw [weingartGenFun_def, Real.arsinhRatio_of_ne_zero hu_pos.ne']
  have hsqrt_ne : Real.sqrt (1 + (ρ * z / 2) ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hz_ne, hars_pos.ne', hsqrt_ne]

/-- Logarithmic-derivative identity
$z \frac{\mathrm{d}}{\mathrm{d}z} \log\bigl(2\,\mathrm{arsinh}(\rho z / 2)\bigr) =
\mathrm{weingartGenFun}\;\rho\;z$ whenever $\rho z > 0$. -/
theorem mul_deriv_log_two_mul_arsinh_eq_weingartGenFun {ρ z : ℝ} (hpos : 0 < ρ * z) :
    z * deriv (fun w : ℝ ↦ Real.log (2 * Real.arsinh (ρ * w / 2))) z = weingartGenFun ρ z := by
  have hz_ne : z ≠ 0 := right_ne_zero_of_mul hpos.ne'
  rw [(hasDerivAt_log_two_mul_arsinh hpos).deriv, mul_div_cancel₀ _ hz_ne]

/-- Logarithmic-derivative identity with absolute value
$z \frac{\mathrm{d}}{\mathrm{d}z} \log\bigl|2\,\mathrm{arsinh}(\rho z / 2)\bigr| =
\mathrm{weingartGenFun}\;\rho\;z$ for all $\rho z \ne 0$. -/
theorem mul_deriv_log_abs_two_mul_arsinh_eq_weingartGenFun {ρ z : ℝ} (hne : ρ * z ≠ 0) :
    z * deriv (fun w : ℝ ↦ Real.log |2 * Real.arsinh (ρ * w / 2)|) z = weingartGenFun ρ z := by
  have hu_ne : ρ * z / 2 ≠ 0 := div_ne_zero hne two_ne_zero
  have hars_ne : Real.arsinh (ρ * z / 2) ≠ 0 := Real.arsinh_eq_zero_iff.not.mpr hu_ne
  have h2_ne : 2 * Real.arsinh (ρ * z / 2) ≠ 0 := mul_ne_zero two_ne_zero hars_ne
  have hz_ne : z ≠ 0 := right_ne_zero_of_mul hne
  have hlog : (fun w : ℝ ↦ Real.log |2 * Real.arsinh (ρ * w / 2)|) =
      fun w : ℝ ↦ Real.log (2 * Real.arsinh (ρ * w / 2)) := by
    ext w; exact Real.log_abs _
  have hd : HasDerivAt (fun w : ℝ ↦ Real.log |2 * Real.arsinh (ρ * w / 2)|)
      ((ρ / Real.sqrt (1 + (ρ * z / 2) ^ 2)) / (2 * Real.arsinh (ρ * z / 2))) z := by
    rw [hlog]
    exact (hasDerivAt_two_mul_arsinh ρ z).log h2_ne
  rw [hd.deriv, weingartGenFun_def, Real.arsinhRatio_of_ne_zero hu_ne]
  have hsqrt_ne : Real.sqrt (1 + (ρ * z / 2) ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hz_ne, hars_ne, hsqrt_ne]

/-! #### Holomorphic extension to the complex unit disk `‖w‖ < 1` -/

private noncomputable def weingartSqrt (w : ℂ) : ℂ :=
  (1 + w ^ 2) ^ (1 / 2 : ℂ)

private noncomputable def weingartLog (w : ℂ) : ℂ :=
  Complex.log (w + weingartSqrt w)

private noncomputable def weingartArsinhRatio (w : ℂ) : ℂ :=
  dslope weingartLog 0 w

private noncomputable def weingartGenFunC (w : ℂ) : ℂ :=
  (weingartSqrt w * weingartArsinhRatio w)⁻¹

private lemma one_add_sq_re_pos {w : ℂ} (hw : ‖w‖ < 1) : 0 < (1 + w ^ 2).re := by
  have hw2 : ‖w ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg w) hw two_ne_zero
  have hre : -(w ^ 2).re ≤ ‖w ^ 2‖ :=
    neg_le.mp (abs_le.mp (Complex.abs_re_le_norm (w ^ 2))).1
  simp only [Complex.add_re, Complex.one_re]
  linarith

private lemma one_add_sq_mem_slitPlane {w : ℂ} (hw : ‖w‖ < 1) :
    1 + w ^ 2 ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (one_add_sq_re_pos hw))

private lemma one_add_sq_ne_zero {w : ℂ} (hw : ‖w‖ < 1) : 1 + w ^ 2 ≠ 0 :=
  Complex.slitPlane_ne_zero (one_add_sq_mem_slitPlane hw)

private lemma weingartSqrt_sq {w : ℂ} (hw : ‖w‖ < 1) : weingartSqrt w ^ 2 = 1 + w ^ 2 := by
  rw [weingartSqrt, sq, ← Complex.cpow_add _ _ (one_add_sq_ne_zero hw)]
  norm_num

private lemma weingartSqrt_re_pos {w : ℂ} (hw : ‖w‖ < 1) : 0 < (weingartSqrt w).re := by
  set z : ℂ := 1 + w ^ 2
  have hz_re : 0 < z.re := one_add_sq_re_pos hw
  have hz_ne : z ≠ 0 := one_add_sq_ne_zero hw
  have harg : |z.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz_re)
  rw [weingartSqrt]
  change 0 < (z ^ (1 / 2 : ℂ)).re
  rw [Complex.cpow_def_of_ne_zero hz_ne]
  have hprod : Complex.log z * (1 / 2 : ℂ) =
      ↑(Real.log ‖z‖ / 2) + ↑(z.arg / 2) * Complex.I := by
    apply Complex.ext
    · simp [Complex.log_re]; ring
    · simp [Complex.log_im]; ring
  rw [hprod, Complex.exp_add, Complex.mul_re, ← Complex.ofReal_exp, Complex.ofReal_re,
    Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]
  have hcos : 0 < Real.cos (z.arg / 2) := by
    apply Real.cos_pos_of_mem_Ioo
    have hpi := Real.pi_pos
    rw [abs_lt] at harg
    constructor <;> linarith
  exact mul_pos (Real.exp_pos _) hcos

private lemma weingartSqrt_ne_zero {w : ℂ} (hw : ‖w‖ < 1) : weingartSqrt w ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  rw [Complex.zero_re] at hre
  exact (weingartSqrt_re_pos hw).ne' hre

private lemma weingartSqrt_zero : weingartSqrt 0 = 1 := by
  simp [weingartSqrt]

private lemma weingartLog_zero : weingartLog 0 = 0 := by
  simp [weingartLog, weingartSqrt_zero]

private lemma add_weingartSqrt_mem_slitPlane {w : ℂ} (hw : ‖w‖ < 1) :
    w + weingartSqrt w ∈ Complex.slitPlane := by
  set z : ℂ := w + weingartSqrt w
  have hprod : z * (weingartSqrt w - w) = 1 := by
    dsimp only [z]
    linear_combination weingartSqrt_sq hw
  have hz_ne : z ≠ 0 := left_ne_zero_of_mul_eq_one hprod
  rw [Complex.mem_slitPlane_iff]
  by_contra hnot
  push Not at hnot
  set x : ℝ := z.re
  have hre_lt : x < 0 := lt_of_le_of_ne hnot.1 fun hre0 ↦ hz_ne (Complex.ext hre0 hnot.2)
  have hz_real : z = (x : ℂ) := Complex.ext rfl hnot.2
  have hinv_real : weingartSqrt w - w = (x⁻¹ : ℂ) := by
    apply eq_inv_of_mul_eq_one_right
    rw [← hz_real, hprod]
  have hsum : 2 * weingartSqrt w = ((x + x⁻¹ : ℝ) : ℂ) := by
    have h1 : 2 * weingartSqrt w = z + (weingartSqrt w - w) := by dsimp only [z]; ring
    rw [h1, hz_real, hinv_real, Complex.ofReal_add, Complex.ofReal_inv]
  have hre_eq := congrArg Complex.re hsum
  simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero,
    Complex.ofReal_re] at hre_eq
  have hneg : x + x⁻¹ < 0 := add_neg hre_lt (inv_lt_zero.mpr hre_lt)
  linarith [weingartSqrt_re_pos hw]

private lemma hasDerivAt_weingartSqrt {w : ℂ} (hw : ‖w‖ < 1) :
    HasDerivAt weingartSqrt (w / weingartSqrt w) w := by
  have hz_slit := one_add_sq_mem_slitPlane hw
  have hinner : HasDerivAt (fun z : ℂ ↦ 1 + z ^ 2) (2 * w) w :=
    ((hasDerivAt_pow 2 w).const_add 1).congr_deriv (by simp)
  have hcpow := hinner.cpow_const (c := (1 / 2 : ℂ)) hz_slit
  refine hcpow.congr_deriv ?_
  have hexp : (1 + w ^ 2) ^ (1 / 2 - 1 : ℂ) = (weingartSqrt w)⁻¹ := by
    rw [weingartSqrt, ← Complex.cpow_neg, show (1 / 2 - 1 : ℂ) = -(1 / 2 : ℂ) by ring]
  rw [hexp]
  ring

private lemma hasDerivAt_weingartLog {w : ℂ} (hw : ‖w‖ < 1) :
    HasDerivAt weingartLog (weingartSqrt w)⁻¹ w := by
  have hsum : HasDerivAt (fun z : ℂ ↦ z + weingartSqrt z) (1 + w / weingartSqrt w) w :=
    (hasDerivAt_id' w).add (hasDerivAt_weingartSqrt hw)
  have hclog := hsum.clog (add_weingartSqrt_mem_slitPlane hw)
  refine hclog.congr_deriv ?_
  have hs_ne := weingartSqrt_ne_zero hw
  have hz_ne : w + weingartSqrt w ≠ 0 :=
    Complex.slitPlane_ne_zero (add_weingartSqrt_mem_slitPlane hw)
  field_simp [hs_ne, hz_ne]
  ring

private lemma differentiableOn_weingartSqrt :
    DifferentiableOn ℂ weingartSqrt {w : ℂ | ‖w‖ < 1} := fun _ hw ↦
  (hasDerivAt_weingartSqrt hw).differentiableAt.differentiableWithinAt

private lemma differentiableOn_weingartLog :
    DifferentiableOn ℂ weingartLog {w : ℂ | ‖w‖ < 1} := fun _ hw ↦
  (hasDerivAt_weingartLog hw).differentiableAt.differentiableWithinAt

private lemma differentiableOn_weingartArsinhRatio :
    DifferentiableOn ℂ weingartArsinhRatio {w : ℂ | ‖w‖ < 1} := by
  have hnhds : {w : ℂ | ‖w‖ < 1} ∈ 𝓝 (0 : ℂ) :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds (by simp)
  exact (Complex.differentiableOn_dslope hnhds).mpr differentiableOn_weingartLog

private lemma weingartLog_eq_zero_iff {w : ℂ} (hw : ‖w‖ < 1) : weingartLog w = 0 ↔ w = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h, weingartLog_zero]⟩
  have hz_ne : w + weingartSqrt w ≠ 0 :=
    Complex.slitPlane_ne_zero (add_weingartSqrt_mem_slitPlane hw)
  have hexp : w + weingartSqrt w = 1 := by
    rw [← Complex.exp_log hz_ne]; change Complex.exp (weingartLog w) = 1; rw [h, Complex.exp_zero]
  have hs : weingartSqrt w = 1 - w := by linear_combination hexp
  have hsq : 1 + w ^ 2 = (1 - w) ^ 2 := by rw [← weingartSqrt_sq hw, hs]
  have hw2 : 2 * w = 0 := by linear_combination hsq
  exact (mul_eq_zero.mp hw2).resolve_left two_ne_zero

private lemma weingartArsinhRatio_ne_zero {w : ℂ} (hw : ‖w‖ < 1) : weingartArsinhRatio w ≠ 0 := by
  by_cases hw0 : w = 0
  · subst hw0
    rw [weingartArsinhRatio, dslope_same, (hasDerivAt_weingartLog (by simp)).deriv,
      weingartSqrt_zero, inv_one]
    exact one_ne_zero
  · rw [weingartArsinhRatio, dslope_of_ne _ hw0, slope_def_field, sub_zero, weingartLog_zero,
      sub_zero]
    exact div_ne_zero ((weingartLog_eq_zero_iff hw).not.mpr hw0) hw0

private lemma differentiableOn_weingartGenFunC :
    DifferentiableOn ℂ weingartGenFunC {w : ℂ | ‖w‖ < 1} := fun w hw ↦
  (((differentiableOn_weingartSqrt w hw).mul
    (differentiableOn_weingartArsinhRatio w hw)).inv
    (mul_ne_zero (weingartSqrt_ne_zero hw) (weingartArsinhRatio_ne_zero hw)))

private lemma analyticAt_of_differentiableOn_unitBall {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {w : ℂ | ‖w‖ < 1}) : AnalyticAt ℂ f 0 :=
  (hf.analyticOnNhd (isOpen_lt continuous_norm continuous_const)) 0 (by simp)

private noncomputable def taylorPS (f : ℂ → ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun k ↦ iteratedDeriv k f 0 / (k.factorial : ℂ)

private lemma coeff_taylorPS (f : ℂ → ℂ) (k : ℕ) :
    PowerSeries.coeff k (taylorPS f) = iteratedDeriv k f 0 / (k.factorial : ℂ) :=
  PowerSeries.coeff_mk _ _

private lemma constantCoeff_taylorPS (f : ℂ → ℂ) :
    PowerSeries.constantCoeff (taylorPS f) = f 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_taylorPS, iteratedDeriv_zero,
    Nat.factorial_zero, Nat.cast_one, div_one]

private lemma taylorPS_congr {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 (0 : ℂ)] g) :
    taylorPS f = taylorPS g := by
  ext k; rw [coeff_taylorPS, coeff_taylorPS, h.iteratedDeriv_eq k]

private lemma taylorPS_const (c : ℂ) : taylorPS (fun _ ↦ c) = PowerSeries.C c := by
  ext (_ | k)
  · simp [coeff_taylorPS]
  · rw [coeff_taylorPS, iteratedDeriv_const, PowerSeries.coeff_C]
    simp

private lemma taylorPS_id : taylorPS (id : ℂ → ℂ) = PowerSeries.X := by
  ext k
  rw [coeff_taylorPS, iteratedDeriv_id, PowerSeries.coeff_X]
  rcases eq_or_ne k 1 with rfl | hk
  · simp
  · rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · simp [hk, hk0]

private lemma taylorPS_mul (f g : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylorPS (f * g) = taylorPS f * taylorPS g := by
  ext n
  have hcf : ContDiffAt ℂ n f 0 := hf.contDiffAt.of_le le_top
  have hcg : ContDiffAt ℂ n g 0 := hg.contDiffAt.of_le le_top
  rw [coeff_taylorPS, iteratedDeriv_mul hcf hcg,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [coeff_taylorPS, coeff_taylorPS]
  have hch : (n.choose i : ℂ) * (i.factorial : ℂ) * ((n - i).factorial : ℂ) =
      (n.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hin
  have hn0 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hi0 : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hni0 : ((n - i).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))
  field_simp [hn0, hi0, hni0]
  linear_combination (iteratedDeriv i f 0 * iteratedDeriv (n - i) g 0) * hch

private lemma taylorPS_add (f g : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylorPS (f + g) = taylorPS f + taylorPS g := by
  ext n
  have hcf : ContDiffAt ℂ n f 0 := hf.contDiffAt.of_le le_top
  have hcg : ContDiffAt ℂ n g 0 := hg.contDiffAt.of_le le_top
  rw [coeff_taylorPS, iteratedDeriv_add hcf hcg, add_div, map_add, coeff_taylorPS, coeff_taylorPS]

private lemma taylorPS_deriv (f : ℂ → ℂ) : taylorPS (deriv f) = d⁄dX (taylorPS f) := by
  ext n
  rw [coeff_taylorPS, PowerSeries.coeff_derivative, coeff_taylorPS, ← iteratedDeriv_succ',
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hnf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hn1, hnf]

private lemma taylorPS_weingartSqrt :
    taylorPS weingartSqrt =
      PowerSeries.subst (PowerSeries.X ^ 2 : ℂ⟦X⟧) (PowerSeries.binomialSeries ℂ (1 / 2 : ℚ)) := by
  let U : ℂ⟦X⟧ :=
    PowerSeries.subst (PowerSeries.X ^ 2 : ℂ⟦X⟧) (PowerSeries.binomialSeries ℂ (1 / 2 : ℚ))
  have hS_ana : AnalyticAt ℂ weingartSqrt 0 :=
    analyticAt_of_differentiableOn_unitBall differentiableOn_weingartSqrt
  have hball : {w : ℂ | ‖w‖ < 1} ∈ 𝓝 (0 : ℂ) :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds (by simp)
  have hev : (weingartSqrt * weingartSqrt) =ᶠ[𝓝 (0 : ℂ)] ((fun _ ↦ (1 : ℂ)) + id * id) :=
    Filter.eventually_of_mem hball fun w hw ↦ by
      change weingartSqrt w * weingartSqrt w = 1 + w * w
      rw [← sq, ← sq, weingartSqrt_sq hw]
  have hT_sq : taylorPS weingartSqrt ^ 2 = 1 + PowerSeries.X ^ 2 := by
    have h1 : taylorPS ((fun _ ↦ (1 : ℂ)) + id * id) = 1 + PowerSeries.X ^ 2 := by
      rw [taylorPS_add _ _ analyticAt_const (analyticAt_id.mul analyticAt_id), taylorPS_const,
        taylorPS_mul _ _ analyticAt_id analyticAt_id, taylorPS_id, ← sq, map_one]
    rw [sq, ← taylorPS_mul _ _ hS_ana hS_ana, taylorPS_congr hev, h1]
  have hU_sq : U ^ 2 = 1 + PowerSeries.X ^ 2 := by
    have hsub : PowerSeries.HasSubst (PowerSeries.X ^ 2 : ℂ⟦X⟧) :=
      PowerSeries.HasSubst.X_pow (by decide)
    have hb : PowerSeries.binomialSeries ℂ (1 / 2 : ℚ) ^ 2 = 1 + PowerSeries.X := by
      rw [sq, ← PowerSeries.binomialSeries_add,
        show (1 / 2 : ℚ) + (1 / 2 : ℚ) = (1 : ℕ) by norm_num, PowerSeries.binomialSeries_nat,
        pow_one]
    dsimp only [U]
    rw [← PowerSeries.subst_pow hsub, hb, PowerSeries.subst_add hsub, PowerSeries.subst_X hsub,
      ← PowerSeries.coe_substAlgHom hsub, map_one]
  have hprod : (taylorPS weingartSqrt - U) * (taylorPS weingartSqrt + U) = 0 := by
    linear_combination hT_sq - hU_sq
  have hsum_ne : taylorPS weingartSqrt + U ≠ 0 := by
    intro h0
    have hc := congrArg PowerSeries.constantCoeff h0
    have hU0 : PowerSeries.constantCoeff U = 1 := by
      dsimp only [U]
      rw [PowerSeries.constantCoeff_subst_X_pow (by decide : 2 ≠ 0),
        PowerSeries.binomialSeries_constantCoeff, map_one]
    rw [map_add, constantCoeff_taylorPS, weingartSqrt_zero, hU0, map_zero] at hc
    norm_num at hc
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hsum_ne)

private lemma taylorPS_weingartLog : taylorPS weingartLog = arsinhSeries ℂ := by
  have : HasUniqueDiv ℂ := .of_module_rat ℂ
  let U : ℂ⟦X⟧ :=
    PowerSeries.subst (PowerSeries.X ^ 2 : ℂ⟦X⟧) (PowerSeries.binomialSeries ℂ (1 / 2 : ℚ))
  let V : ℂ⟦X⟧ :=
    PowerSeries.subst (PowerSeries.X ^ 2 : ℂ⟦X⟧) (PowerSeries.binomialSeries ℂ (-1 / 2 : ℚ))
  have hS_ana : AnalyticAt ℂ weingartSqrt 0 :=
    analyticAt_of_differentiableOn_unitBall differentiableOn_weingartSqrt
  have hL_ana : AnalyticAt ℂ weingartLog 0 :=
    analyticAt_of_differentiableOn_unitBall differentiableOn_weingartLog
  have hball : {w : ℂ | ‖w‖ < 1} ∈ 𝓝 (0 : ℂ) :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds (by simp)
  have hev : (weingartSqrt * deriv weingartLog) =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ 1 :=
    Filter.eventually_of_mem hball fun w hw ↦ by
      change weingartSqrt w * deriv weingartLog w = 1
      rw [(hasDerivAt_weingartLog hw).deriv, mul_inv_cancel₀ (weingartSqrt_ne_zero hw)]
  have hT_mul : taylorPS weingartSqrt * d⁄dX (taylorPS weingartLog) = 1 := by
    rw [← taylorPS_deriv, ← taylorPS_mul _ _ hS_ana hL_ana.deriv, taylorPS_congr hev,
      taylorPS_const, map_one]
  have hUV : U * V = 1 := by
    have hsub : PowerSeries.HasSubst (PowerSeries.X ^ 2 : ℂ⟦X⟧) :=
      PowerSeries.HasSubst.X_pow (by decide)
    dsimp only [U, V]
    rw [← PowerSeries.subst_mul hsub, ← PowerSeries.binomialSeries_add,
      show (1 / 2 : ℚ) + (-1 / 2 : ℚ) = 0 by ring, PowerSeries.binomialSeries_zero,
      ← PowerSeries.coe_substAlgHom hsub, map_one]
  refine PowerSeries.derivative.ext ?_ ?_
  · rw [derivative_arsinhSeries ℂ]
    change d⁄dX (taylorPS weingartLog) = V
    dsimp only [U] at hUV
    rw [← taylorPS_weingartSqrt] at hUV
    calc
      d⁄dX (taylorPS weingartLog)
          = (V * taylorPS weingartSqrt) * d⁄dX (taylorPS weingartLog) := by
              rw [mul_comm V, hUV, one_mul]
      _ = V * (taylorPS weingartSqrt * d⁄dX (taylorPS weingartLog)) := by ring
      _ = V := by rw [hT_mul, mul_one]
  · change PowerSeries.constantCoeff (taylorPS weingartLog) =
      PowerSeries.constantCoeff (arsinhSeries ℂ)
    rw [constantCoeff_taylorPS, weingartLog_zero, constantCoeff_arsinhSeries]

private lemma taylorPS_weingartArsinhRatio :
    taylorPS weingartArsinhRatio = arsinhOverXSeries ℂ := by
  have hA_ana : AnalyticAt ℂ weingartArsinhRatio 0 :=
    analyticAt_of_differentiableOn_unitBall differentiableOn_weingartArsinhRatio
  have hball : {w : ℂ | ‖w‖ < 1} ∈ 𝓝 (0 : ℂ) :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds (by simp)
  have hev : (id * weingartArsinhRatio) =ᶠ[𝓝 (0 : ℂ)] weingartLog :=
    Filter.eventually_of_mem hball fun w _ ↦ by
      change w * weingartArsinhRatio w = weingartLog w
      by_cases hw0 : w = 0
      · subst hw0; simp [weingartLog_zero]
      · dsimp only [weingartArsinhRatio]
        rw [dslope_of_ne _ hw0, slope_def_field, sub_zero, weingartLog_zero, sub_zero,
          mul_div_cancel₀ _ hw0]
  have hmul : PowerSeries.X * taylorPS weingartArsinhRatio =
      PowerSeries.X * arsinhOverXSeries ℂ := by
    calc
      PowerSeries.X * taylorPS weingartArsinhRatio
          = taylorPS id * taylorPS weingartArsinhRatio := by rw [taylorPS_id]
      _ = taylorPS (id * weingartArsinhRatio) := (taylorPS_mul _ _ analyticAt_id hA_ana).symm
      _ = taylorPS weingartLog := taylorPS_congr hev
      _ = arsinhSeries ℂ := taylorPS_weingartLog
      _ = PowerSeries.X * arsinhOverXSeries ℂ := arsinhSeries_def ℂ
  exact PowerSeries.X_mul_inj.mp hmul

private lemma taylorPS_weingartGenFunC :
    taylorPS weingartGenFunC = weingartUnitSeries ℂ := by
  have hW_ana : AnalyticAt ℂ weingartGenFunC 0 :=
    analyticAt_of_differentiableOn_unitBall differentiableOn_weingartGenFunC
  have hS_ana : AnalyticAt ℂ weingartSqrt 0 :=
    analyticAt_of_differentiableOn_unitBall differentiableOn_weingartSqrt
  have hA_ana : AnalyticAt ℂ weingartArsinhRatio 0 :=
    analyticAt_of_differentiableOn_unitBall differentiableOn_weingartArsinhRatio
  have hball : {w : ℂ | ‖w‖ < 1} ∈ 𝓝 (0 : ℂ) :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds (by simp)
  have hev : (weingartGenFunC * (weingartSqrt * weingartArsinhRatio)) =ᶠ[𝓝 (0 : ℂ)]
      fun _ ↦ 1 :=
    Filter.eventually_of_mem hball fun w hw ↦ by
      change weingartGenFunC w * (weingartSqrt w * weingartArsinhRatio w) = 1
      dsimp only [weingartGenFunC]
      rw [inv_mul_cancel₀ (mul_ne_zero (weingartSqrt_ne_zero hw) (weingartArsinhRatio_ne_zero hw))]
  have hmul : taylorPS weingartGenFunC * (taylorPS weingartSqrt * taylorPS weingartArsinhRatio) =
      1 := by
    rw [← taylorPS_mul _ _ hS_ana hA_ana, ← taylorPS_mul _ _ hW_ana (hS_ana.mul hA_ana),
      taylorPS_congr hev, taylorPS_const, map_one]
  rw [taylorPS_weingartSqrt, taylorPS_weingartArsinhRatio] at hmul
  have hunit := weingartUnitSeries_mul_arsinhOverXSeries_mul_sqrt ℂ
  calc
    taylorPS weingartGenFunC
        = taylorPS weingartGenFunC *
            ((arsinhOverXSeries ℂ *
              PowerSeries.subst (PowerSeries.X ^ 2 : ℂ⟦X⟧)
                (PowerSeries.binomialSeries ℂ (1 / 2 : ℚ))) * weingartUnitSeries ℂ) := by
          rw [mul_comm _ (weingartUnitSeries ℂ), hunit, mul_one]
    _ = (taylorPS weingartGenFunC *
            (PowerSeries.subst (PowerSeries.X ^ 2 : ℂ⟦X⟧)
              (PowerSeries.binomialSeries ℂ (1 / 2 : ℚ)) * arsinhOverXSeries ℂ)) *
          weingartUnitSeries ℂ := by ring
    _ = weingartUnitSeries ℂ := by rw [hmul, one_mul]

private lemma cauchyPowerSeries_weingartGenFunC_apply {R : ℝ} (hR0 : 0 < R) (hR : R < 1)
    (k : ℕ) (w : ℂ) :
    cauchyPowerSeries weingartGenFunC 0 R k (fun _ ↦ w) =
      PowerSeries.coeff k (weingartUnitSeries ℂ) * w ^ k := by
  have hd : DifferentiableOn ℂ weingartGenFunC (Metric.closedBall 0 R) := by
    refine differentiableOn_weingartGenFunC.mono fun z hz ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    exact lt_of_le_of_lt hz hR
  have hRnn : (0 : ℝ≥0) < ⟨R, hR0.le⟩ := by exact_mod_cast hR0
  have hfac := (hd.hasFPowerSeriesOnBall hRnn).factorial_smul 1 k
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const_one, one_smul] at hfac
  have hcoeff : iteratedDeriv k weingartGenFunC 0 =
      (k.factorial : ℂ) * PowerSeries.coeff k (weingartUnitSeries ℂ) := by
    rw [← taylorPS_weingartGenFunC, coeff_taylorPS,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]
  rw [hcoeff] at hfac
  have hone : cauchyPowerSeries weingartGenFunC 0 R k (fun _ ↦ (1 : ℂ)) =
      PowerSeries.coeff k (weingartUnitSeries ℂ) := by
    have hfk : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [nsmul_eq_mul] at hfac
    exact mul_left_cancel₀ hfk hfac
  have hw : cauchyPowerSeries weingartGenFunC 0 R k (fun _ ↦ w) =
      w ^ k * cauchyPowerSeries weingartGenFunC 0 R k (fun _ ↦ (1 : ℂ)) := by
    have hfun : (fun _ : Fin k ↦ w) = fun _ : Fin k ↦ w • (1 : ℂ) := by ext; simp
    conv_lhs => rw [hfun]
    rw [(cauchyPowerSeries weingartGenFunC 0 R k).map_smul_univ]; simp
  rw [hw, hone]; ring

private lemma hasSum_weingartGenFunC {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun k : ℕ ↦ PowerSeries.coeff k (weingartUnitSeries ℂ) * w ^ k)
      (weingartGenFunC w) := by
  let R : ℝ := (‖w‖ + 1) / 2
  have hR0 : 0 < R := by dsimp only [R]; linarith [norm_nonneg w]
  have hR : R < 1 := by dsimp only [R]; linarith
  have hwR : ‖w‖ < R := by dsimp only [R]; linarith
  have hd : DifferentiableOn ℂ weingartGenFunC (Metric.closedBall 0 R) := by
    refine differentiableOn_weingartGenFunC.mono fun z hz ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    exact lt_of_le_of_lt hz hR
  let Rnn : ℝ≥0 := ⟨R, hR0.le⟩
  have hRnn : (0 : ℝ≥0) < Rnn := by exact_mod_cast hR0
  have hmem : w ∈ Metric.eball (0 : ℂ) Rnn := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_lt_coe]; exact_mod_cast hwR
  have hsum := (hd.hasFPowerSeriesOnBall hRnn).hasSum hmem
  rw [zero_add] at hsum
  exact hsum.congr_fun fun k ↦ (cauchyPowerSeries_weingartGenFunC_apply hR0 hR k w).symm

private lemma weingartGenFunC_ofReal (u : ℝ) :
    weingartGenFunC (u : ℂ) = ((Real.arsinhRatio u / Real.sqrt (1 + u ^ 2) : ℝ) : ℂ) := by
  have hu2_pos : 0 < 1 + u ^ 2 := by positivity
  have hsqrt : weingartSqrt (u : ℂ) = (Real.sqrt (1 + u ^ 2) : ℂ) := by
    rw [weingartSqrt, ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_add,
      Real.sqrt_eq_rpow, Complex.ofReal_cpow hu2_pos.le]
    simp
  have hsum_pos : 0 < u + Real.sqrt (1 + u ^ 2) := by
    have hlt : |u| < Real.sqrt (1 + u ^ 2) := by
      rw [Real.lt_sqrt (abs_nonneg u), sq_abs]; linarith
    linarith [neg_le_abs u, neg_abs_le u]
  have hlog : weingartLog (u : ℂ) = (Real.arsinh u : ℂ) := by
    rw [weingartLog, hsqrt, ← Complex.ofReal_add, ← Complex.ofReal_log hsum_pos.le]
    rfl
  by_cases hu0 : u = 0
  · subst hu0
    have h0 : ‖(0 : ℂ)‖ < 1 := by simp
    dsimp only [weingartGenFunC, weingartArsinhRatio]
    rw [hsqrt, Complex.ofReal_zero, dslope_same, (hasDerivAt_weingartLog h0).deriv,
      weingartSqrt_zero, inv_one, mul_one]
    simp
  · have huc : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu0
    dsimp only [weingartGenFunC, weingartArsinhRatio]
    rw [hsqrt, dslope_of_ne _ huc, slope_def_field, sub_zero, weingartLog_zero, sub_zero, hlog,
      Real.arsinhRatio_of_ne_zero hu0]
    have hsqrt_ne : (Real.sqrt (1 + u ^ 2) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hu2_pos).ne'
    have hars_ne : (Real.arsinh u : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.arsinh_eq_zero_iff.not.mpr hu0)
    push_cast
    field_simp [hsqrt_ne, hars_ne, huc]

/-- **Sharp open-disk Taylor convergence of Weingart's generating series**: for all real
parameters $\rho, z \in \mathbb{R}$ with $|\rho z| < 2$,
$\sum_{n=0}^{\infty} a_n(\rho) z^n = W(\rho, z)$, where $a_0(\rho) = 1$ and
$a_n(\rho) = \frac{1}{2} \eta_n(\rho)$ for $n \ge 1$. -/
theorem hasSum_bergerEta_weingartGenFun {ρ z : ℝ} (hz : |ρ * z| < 2) :
    HasSum (fun n : ℕ ↦ if n = 0 then (1 : ℝ) else (1 / 2 : ℝ) * bergerEta n ρ * z ^ n)
      (weingartGenFun ρ z) := by
  let u : ℝ := ρ * z / 2
  have hu : ‖(u : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    dsimp only [u]
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2)]
    linarith
  have hC := hasSum_weingartGenFunC hu
  rw [weingartGenFunC_ofReal u] at hC
  refine Complex.hasSum_ofReal.mp (hC.congr_fun fun n ↦ ?_)
  rw [coeff_weingartUnitSeries ℂ n]
  by_cases hn : n = 0
  · subst hn
    simp [norlundD_zero_right]
  · rw [ite_eq_right hn, bergerEta_eq_etaCoeff_mul_pow, etaCoeff_def, ite_eq_right hn]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [Nat.succ_eq_add_one, Nat.add_sub_cancel]
    have hm0 : ((m + 1).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
    have h2pow : (1 / 2 : ℂ) ^ m * (2 : ℂ) ^ m = 1 := by rw [← mul_pow]; norm_num
    dsimp only [u]
    simp only [eq_ratCast, Rat.cast_div, Rat.cast_mul, Rat.cast_one, Rat.cast_pow,
      Rat.cast_ofNat, Rat.cast_natCast, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow,
      Complex.ofReal_ratCast, Complex.ofReal_ofNat, Complex.ofReal_one]
    field_simp [hm0]
    linear_combination
      -((norlundD (m + 1) (m + 1) : ℂ) * (ρ : ℂ) * (ρ : ℂ) ^ m * (z : ℂ) * (z : ℂ) ^ m *
        (Nat.factorial (m + 1) : ℂ)) * h2pow

/-- `tsum` form of `hasSum_bergerEta_weingartGenFun` on the open disk $|\rho z| < 2$. -/
theorem tsum_bergerEta_eq_weingartGenFun {ρ z : ℝ} (hz : |ρ * z| < 2) :
    (∑' n : ℕ, if n = 0 then (1 : ℝ) else (1 / 2 : ℝ) * bergerEta n ρ * z ^ n) =
      weingartGenFun ρ z :=
  (hasSum_bergerEta_weingartGenFun hz).tsum_eq

/-- Shifted `HasSum` form for $n \ge 1$ on $0 < \rho z < 2$, directly matching
$z \frac{\mathrm{d}}{\mathrm{d}z} \log(2\,\mathrm{arsinh}(\rho z / 2)) - 1$. -/
theorem hasSum_bergerEta_succ_eq_mul_deriv_log {ρ z : ℝ} (hpos : 0 < ρ * z) (hlt : ρ * z < 2) :
    HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) * bergerEta (n + 1) ρ * z ^ (n + 1))
      (z * deriv (fun w : ℝ ↦ Real.log (2 * Real.arsinh (ρ * w / 2))) z - 1) := by
  have hz : |ρ * z| < 2 := abs_lt.mpr ⟨by linarith, hlt⟩
  have h := (hasSum_nat_add_iff' 1).mpr (hasSum_bergerEta_weingartGenFun hz)
  simp only [Finset.sum_range_one, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at h
  rwa [mul_deriv_log_two_mul_arsinh_eq_weingartGenFun hpos]

/-- Literal Weingart series identity on $0 < \rho z < 2$:
$1 + \frac{1}{2} \sum_{n=0}^{\infty} \eta_{n+1}(\rho) z^{n+1} =
z \frac{\mathrm{d}}{\mathrm{d}z} \log\bigl(2\,\mathrm{arsinh}(\rho z / 2)\bigr)$. -/
theorem tsum_bergerEta_succ_eq_mul_deriv_log {ρ z : ℝ} (hpos : 0 < ρ * z) (hlt : ρ * z < 2) :
    1 + (1 / 2 : ℝ) * ∑' n : ℕ, bergerEta (n + 1) ρ * z ^ (n + 1) =
      z * deriv (fun w : ℝ ↦ Real.log (2 * Real.arsinh (ρ * w / 2))) z := by
  have h := hasSum_bergerEta_succ_eq_mul_deriv_log hpos hlt
  have hts : (∑' n : ℕ, (1 / 2 : ℝ) * (bergerEta (n + 1) ρ * z ^ (n + 1))) =
      z * deriv (fun w : ℝ ↦ Real.log (2 * Real.arsinh (ρ * w / 2))) z - 1 := by
    rw [← h.tsum_eq]
    exact tsum_congr fun n ↦ by ring
  rw [tsum_mul_left] at hts
  linarith

end AnalyticGeneratingFunction

/-! ### 3. Benchmark rational values and footnotes -/

section BenchmarkValuesAndFootnotes

/-- Exact value `etaCoeff 2 = -1 / 6` for $\widetilde{\mathrm{S}}^3$. -/
theorem etaCoeff_two : etaCoeff 2 = -1 / 6 := by
  rw [etaCoeff_def, ite_eq_right (by decide), etaCoeff_norlundD_two]

/-- Exact value `etaCoeff 4 = 11 / 360` for $\widetilde{\mathrm{S}}^7$. -/
theorem etaCoeff_four : etaCoeff 4 = 11 / 360 := by
  rw [etaCoeff_def, ite_eq_right (by decide), etaCoeff_norlundD_four]

/-- Exact value `etaCoeff 6 = -191 / 30240` for $\widetilde{\mathrm{S}}^{11}$. -/
theorem etaCoeff_six : etaCoeff 6 = -191 / 30240 := by
  rw [etaCoeff_def, ite_eq_right (by decide), etaCoeff_norlundD_six]

/-- Exact value `etaCoeff 8 = 2497 / 1814400` for $\widetilde{\mathrm{S}}^{15}$. -/
theorem etaCoeff_eight : etaCoeff 8 = 2497 / 1814400 := by
  rw [etaCoeff_def, ite_eq_right (by decide), etaCoeff_norlundD_eight]

/-- Exact value `etaCoeff 10 = -14797 / 47900160` for $\widetilde{\mathrm{S}}^{19}$. -/
theorem etaCoeff_ten : etaCoeff 10 = -14797 / 47900160 := by
  rw [etaCoeff_def, ite_eq_right (by decide), etaCoeff_norlundD_ten]

/-- Exact value `etaCoeff 12 = 92427157 / 1307674368000` for $\widetilde{\mathrm{S}}^{23}$. -/
theorem etaCoeff_twelve : etaCoeff 12 = 92427157 / 1307674368000 := by
  rw [etaCoeff_def, ite_eq_right (by decide), etaCoeff_norlundD_twelve]

/-- Exact value `etaCoeff 14 = -36740617 / 2241727488000` for $\widetilde{\mathrm{S}}^{27}$. -/
theorem etaCoeff_fourteen : etaCoeff 14 = -36740617 / 2241727488000 := by
  rw [etaCoeff_def, ite_eq_right (by decide), etaCoeff_norlundD_fourteen]

/-- Exact value `habelCoeff 2 = -1 / 6` for $\widetilde{\mathrm{S}}^3$. -/
theorem habelCoeff_two : habelCoeff 2 = -1 / 6 := by
  rw [← etaCoeff_eq_habelCoeff (by decide) (by decide), etaCoeff_two]

/-- Exact value `habelCoeff 4 = 11 / 360` for $\widetilde{\mathrm{S}}^7$. -/
theorem habelCoeff_four : habelCoeff 4 = 11 / 360 := by
  rw [← etaCoeff_eq_habelCoeff (by decide) (by decide), etaCoeff_four]

/-- Exact value `habelCoeff 6 = -191 / 30240` for $\widetilde{\mathrm{S}}^{11}$. -/
theorem habelCoeff_six : habelCoeff 6 = -191 / 30240 := by
  rw [← etaCoeff_eq_habelCoeff (by decide) (by decide), etaCoeff_six]

/-- Exact value `habelCoeff 8 = 2497 / 1814400` for $\widetilde{\mathrm{S}}^{15}$. -/
theorem habelCoeff_eight : habelCoeff 8 = 2497 / 1814400 := by
  rw [← etaCoeff_eq_habelCoeff (by decide) (by decide), etaCoeff_eight]

/-- Exact value `habelCoeff 10 = -14797 / 47900160` for $\widetilde{\mathrm{S}}^{19}$. -/
theorem habelCoeff_ten : habelCoeff 10 = -14797 / 47900160 := by
  rw [← etaCoeff_eq_habelCoeff (by decide) (by decide), etaCoeff_ten]

/-- Exact value `habelCoeff 12 = 92427157 / 1307674368000` for $\widetilde{\mathrm{S}}^{23}$. -/
theorem habelCoeff_twelve : habelCoeff 12 = 92427157 / 1307674368000 := by
  rw [← etaCoeff_eq_habelCoeff (by decide) (by decide), etaCoeff_twelve]

/-- Exact value `habelCoeff 14 = -36740617 / 2241727488000` for $\widetilde{\mathrm{S}}^{27}$. -/
theorem habelCoeff_fourteen : habelCoeff 14 = -36740617 / 2241727488000 := by
  rw [← etaCoeff_eq_habelCoeff (by decide) (by decide), etaCoeff_fourteen]

/-- Habel-type sum where both `Polynomial.bernoulli` and `risingFactPoly` are evaluated at
`1 - (n : ℚ) / 2`. -/
noncomputable def sameNegHabelSum (n : ℕ) : ℚ :=
  if n = 0 then 0
  else
    -(2 / ((n - 1).factorial : ℚ)) *
      ∑ l ∈ Finset.range n,
        (Polynomial.eval (1 - (n : ℚ) / 2) (Polynomial.bernoulli (l + 1)) /
            ((l + 1).factorial : ℚ)) *
          Polynomial.eval (1 - (n : ℚ) / 2) (Polynomial.derivative^[l] (risingFactPoly n))

/-- Definitional unfolding of `sameNegHabelSum`. -/
theorem sameNegHabelSum_def (n : ℕ) :
    sameNegHabelSum n =
      if n = 0 then 0
      else
        -(2 / ((n - 1).factorial : ℚ)) *
          ∑ l ∈ Finset.range n,
            (Polynomial.eval (1 - (n : ℚ) / 2) (Polynomial.bernoulli (l + 1)) /
                ((l + 1).factorial : ℚ)) *
              Polynomial.eval (1 - (n : ℚ) / 2) (Polynomial.derivative^[l] (risingFactPoly n)) := by
  rfl

/-- Habel-type sum where both `Polynomial.bernoulli` and `risingFactPoly` are evaluated at
`(n : ℚ) / 2 - 1`. -/
noncomputable def samePosHabelSum (n : ℕ) : ℚ :=
  if n = 0 then 0
  else
    -(2 / ((n - 1).factorial : ℚ)) *
      ∑ l ∈ Finset.range n,
        (Polynomial.eval ((n : ℚ) / 2 - 1) (Polynomial.bernoulli (l + 1)) /
            ((l + 1).factorial : ℚ)) *
          Polynomial.eval ((n : ℚ) / 2 - 1) (Polynomial.derivative^[l] (risingFactPoly n))

/-- Definitional unfolding of `samePosHabelSum`. -/
theorem samePosHabelSum_def (n : ℕ) :
    samePosHabelSum n =
      if n = 0 then 0
      else
        -(2 / ((n - 1).factorial : ℚ)) *
          ∑ l ∈ Finset.range n,
            (Polynomial.eval ((n : ℚ) / 2 - 1) (Polynomial.bernoulli (l + 1)) /
                ((l + 1).factorial : ℚ)) *
              Polynomial.eval ((n : ℚ) / 2 - 1) (Polynomial.derivative^[l] (risingFactPoly n)) := by
  rfl

private lemma risingFactPoly_four :
    risingFactPoly 4 =
      Polynomial.X ^ 3 + Polynomial.C 3 * Polynomial.X ^ 2 + Polynomial.C 2 * Polynomial.X := by
  rw [risingFactPoly_def]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat]
  apply Polynomial.funext; intro x
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C]
  ring

private lemma deriv_risingFactPoly_four :
    Polynomial.derivative (risingFactPoly 4) =
      Polynomial.C 3 * Polynomial.X ^ 2 + Polynomial.C 6 * Polynomial.X + Polynomial.C 2 := by
  rw [risingFactPoly_four]
  simp only [map_add, Polynomial.derivative_X_pow, Polynomial.derivative_C_mul_X_pow,
    Polynomial.derivative_C_mul_X]
  apply Polynomial.funext; intro x
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C]
  ring

private lemma deriv2_risingFactPoly_four :
    Polynomial.derivative^[2] (risingFactPoly 4) =
      Polynomial.C 6 * Polynomial.X + Polynomial.C 6 := by
  rw [Function.iterate_succ_apply', Function.iterate_one, deriv_risingFactPoly_four]
  simp only [map_add, Polynomial.derivative_C_mul_X_pow, Polynomial.derivative_C_mul_X,
    Polynomial.derivative_C, add_zero]
  apply Polynomial.funext; intro x
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C]
  ring

private lemma deriv3_risingFactPoly_four :
    Polynomial.derivative^[3] (risingFactPoly 4) = Polynomial.C 6 := by
  rw [Function.iterate_succ_apply', deriv2_risingFactPoly_four]
  simp only [map_add, Polynomial.derivative_C_mul_X, Polynomial.derivative_C, add_zero]

private lemma bernoulli_poly_one :
    Polynomial.bernoulli 1 = Polynomial.X - Polynomial.C (1 / 2) := by
  rw [Polynomial.bernoulli_one]; norm_num

private lemma bernoulli_poly_two :
    Polynomial.bernoulli 2 = Polynomial.X ^ 2 - Polynomial.X + Polynomial.C (1 / 6) := by
  rw [Polynomial.bernoulli_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  apply Polynomial.funext; intro x
  norm_num [Nat.choose, _root_.bernoulli_zero, _root_.bernoulli_one, _root_.bernoulli_two]; ring

private lemma bernoulli_poly_three :
    Polynomial.bernoulli 3 =
      Polynomial.X ^ 3 - Polynomial.C (3 / 2) * Polynomial.X ^ 2 +
        Polynomial.C (1 / 2) * Polynomial.X := by
  have hb3q : _root_.bernoulli 3 = 0 :=
    _root_.bernoulli_eq_zero_of_odd (⟨1, rfl⟩ : Odd 3) (by decide)
  rw [Polynomial.bernoulli_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hb3q]
  apply Polynomial.funext; intro x
  norm_num [Nat.choose, _root_.bernoulli_zero, _root_.bernoulli_one, _root_.bernoulli_two]; ring

private lemma bernoulli_poly_four :
    Polynomial.bernoulli 4 =
      Polynomial.X ^ 4 - Polynomial.C 2 * Polynomial.X ^ 3 + Polynomial.X ^ 2 -
        Polynomial.C (1 / 30) := by
  have hb3q : _root_.bernoulli 3 = 0 :=
    _root_.bernoulli_eq_zero_of_odd (⟨1, rfl⟩ : Odd 3) (by decide)
  have hb4q : _root_.bernoulli 4 = -1 / 30 := by
    have h := sum_bernoulli 5
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hb3q] at h
    norm_num [Nat.choose, _root_.bernoulli_zero, _root_.bernoulli_one, _root_.bernoulli_two] at h
    linarith
  rw [Polynomial.bernoulli_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hb3q, hb4q]
  apply Polynomial.funext; intro x
  norm_num [Nat.choose, _root_.bernoulli_zero, _root_.bernoulli_one, _root_.bernoulli_two]; ring

/-- At $n = 4$, using the same argument $1 - n / 2 = -1$ in both `Polynomial.bernoulli` and
`risingFactPoly` agrees with `etaCoeff 4 = 11 / 360` by root-telescoping of `risingFactPoly 4` at
`-1` and `-2`. -/
theorem sameNegHabelSum_four_eq_etaCoeff_four : sameNegHabelSum 4 = etaCoeff 4 := by
  rw [sameNegHabelSum, ite_eq_right (by decide : (4 : ℕ) ≠ 0), etaCoeff_four]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Function.iterate_zero_apply, Function.iterate_one]
  rw [deriv3_risingFactPoly_four, deriv2_risingFactPoly_four, deriv_risingFactPoly_four,
    risingFactPoly_four, bernoulli_poly_two, bernoulli_poly_four]
  norm_num [Nat.factorial]

/-- At $n = 4$, evaluating both `Polynomial.bernoulli` and `risingFactPoly` at `n / 2 - 1 = 1`
gives `-469 / 360 ≠ etaCoeff 4`, demonstrating the necessity of opposite signs between the two
arguments. -/
theorem samePosHabelSum_four_ne_etaCoeff_four : samePosHabelSum 4 ≠ etaCoeff 4 := by
  rw [samePosHabelSum, ite_eq_right (by decide : (4 : ℕ) ≠ 0), etaCoeff_four]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Function.iterate_zero_apply, Function.iterate_one]
  rw [deriv3_risingFactPoly_four, deriv2_risingFactPoly_four, deriv_risingFactPoly_four,
    risingFactPoly_four, bernoulli_poly_one, bernoulli_poly_two, bernoulli_poly_three,
    bernoulli_poly_four]
  norm_num [Nat.factorial]

/-- Reduced numerator of $D_{12}^{(12)} = 94645408768 / 1365$. -/
theorem norlundD_twelve_twelve_num : (norlundD 12 12).num = 94645408768 := by
  rw [norlundD_twelve_twelve]; norm_num

/-- Reduced denominator of $D_{12}^{(12)} = 94645408768 / 1365$. -/
theorem norlundD_twelve_twelve_den : (norlundD 12 12).den = 1365 := by
  rw [norlundD_twelve_twelve]; norm_num

/-- Reducedness of $D_{12}^{(12)} = 94645408768 / 1365$: its numerator and denominator are coprime.
-/
theorem coprime_norlundD_twelve_twelve_num_den :
    Nat.Coprime (norlundD 12 12).num.natAbs (norlundD 12 12).den :=
  (norlundD 12 12).reduced

/-- Nontrivial factor cancellation (`gcd = 1024 > 1`) between the numerator of $D_{12}^{(12)}$ and
$2^{11} \cdot 12! \cdot \mathrm{den}(D_{12}^{(12)})$ when forming
$c_{12} = 92427157 / 1307674368000$. -/
theorem one_lt_gcd_norlundD_twelve_twelve_num_mul :
    1 < Nat.gcd (norlundD 12 12).num.natAbs
      (2 ^ 11 * Nat.factorial 12 * (norlundD 12 12).den) := by
  have hnum : (norlundD 12 12).num.natAbs = 94645408768 := by
    rw [norlundD_twelve_twelve_num]; decide
  rw [hnum, norlundD_twelve_twelve_den]
  decide

/-- Nontrivial factor cancellation (`gcd = 105 > 1`) between $12! \cdot \mathrm{num}(D_{12}^{(12)})$
and $\mathrm{den}(D_{12}^{(12)})$. -/
theorem one_lt_gcd_factorial_twelve_mul_norlundD_twelve_twelve :
    1 < Nat.gcd (Nat.factorial 12 * (norlundD 12 12).num.natAbs) (norlundD 12 12).den := by
  have hnum : (norlundD 12 12).num.natAbs = 94645408768 := by
    rw [norlundD_twelve_twelve_num]; decide
  rw [hnum, norlundD_twelve_twelve_den]
  decide

end BenchmarkValuesAndFootnotes

/-! ### 4. Even-sphere conformal anomaly spin-factor identity and `(ceen)` discrepancy -/

section SpinFactorAndErratum

/-- **Headline spin-factor identity**: for every even integer $n \ge 2$, the round $n$-sphere
Dirac conformal anomaly equals the spinor bundle rank $2^{n / 2}$ times `etaCoeff n`:
$\zeta_{D^2(S^n)}(0) = 2^{n / 2} c_n$. -/
theorem diracZetaEvenSphere_zero_eq_spinFactor_mul_etaCoeff {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    diracZetaEvenSphere n 0 = (2 : ℂ) ^ (n / 2) * algebraMap ℚ ℂ (etaCoeff n) := by
  rw [diracZetaEvenSphere_zero_even heven,
    ← etaCoeff_eq_two_div_factorial_mul_higherOrderBernoulli (by omega : 1 ≤ n),
    map_mul, map_pow, map_ofNat]

/-- Per-component spinor anomaly equals `etaCoeff n`:
$2^{-n/2} \zeta_{D^2(S^n)}(0) = c_n$ for every even integer $n \ge 2$. -/
theorem inv_spinFactor_mul_diracZetaEvenSphere_zero_eq_etaCoeff {n : ℕ} (hn : 2 ≤ n)
    (heven : Even n) :
    ((2 : ℂ) ^ (n / 2))⁻¹ * diracZetaEvenSphere n 0 = algebraMap ℚ ℂ (etaCoeff n) := by
  rw [diracZetaEvenSphere_zero_eq_spinFactor_mul_etaCoeff hn heven, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), one_mul]

/-- Per-component spinor anomaly equals `habelCoeff n` for every even integer $n \ge 2$. -/
theorem inv_spinFactor_mul_diracZetaEvenSphere_zero_eq_habelCoeff {n : ℕ} (hn : 2 ≤ n)
    (heven : Even n) :
    ((2 : ℂ) ^ (n / 2))⁻¹ * diracZetaEvenSphere n 0 = algebraMap ℚ ℂ (habelCoeff n) := by
  rw [inv_spinFactor_mul_diracZetaEvenSphere_zero_eq_etaCoeff hn heven,
    etaCoeff_eq_habelCoeff hn heven]

/-- Direct Berger-sphere identity on the genuine Riemannian manifold
`(S^{2n-1}, bergerSphereMetric (n - 1) ρ)` for every even $n \ge 2$ and every squashing
parameter $\rho > -1$ with $\rho \ne 0$: `bergerSphereMetric (n - 1) ρ` is strictly
positive-definite everywhere on $\widetilde{\mathrm{S}}^{2n-1}$, and
$\eta_n(\rho) / \rho^n = 2^{-n/2} \zeta_{D^2(S^n)}(0)$. -/
theorem bergerSphere_bergerEta_div_pow_eq_diracZetaEvenSphere {n : ℕ} (hn : 2 ≤ n)
    (heven : Even n) {ρ : ℝ} (hρ_gt : -1 < ρ) (hρ_ne : ρ ≠ 0) :
    (∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (n - 1) + 2))) 1,
      ∀ u : TangentSpace (𝓡 (2 * (n - 1) + 1)) p,
        u ≠ 0 → 0 < bergerSphereMetric (n - 1) ρ p u u) ∧
      ((bergerEta n ρ / ρ ^ n : ℝ) : ℂ) = ((2 : ℂ) ^ (n / 2))⁻¹ * diracZetaEvenSphere n 0 := by
  refine ⟨fun p ↦ (bergerSphereMetric_pos_def_iff (n - 1) ρ p).mpr hρ_gt, ?_⟩
  rw [inv_spinFactor_mul_diracZetaEvenSphere_zero_eq_etaCoeff hn heven,
    bergerEta_eq_etaCoeff_mul_pow, mul_div_cancel_right₀ _ (pow_ne_zero n hρ_ne), eq_ratCast,
    Complex.ofReal_ratCast]

/-- Fermionic integrated conformal anomaly $-\zeta_{D^2(S^n)}(0)$ on the round sphere $S^n$. -/
noncomputable def fermionicConformalAnomalyEvenSphere (n : ℕ) : ℂ :=
  -diracZetaEvenSphere n 0

/-- Definitional unfolding of `fermionicConformalAnomalyEvenSphere`. -/
theorem fermionicConformalAnomalyEvenSphere_def (n : ℕ) :
    fermionicConformalAnomalyEvenSphere n = -diracZetaEvenSphere n 0 := by
  rfl

/-- Exact spin-factor formula for the fermionic conformal anomaly on round even spheres $S^n$:
`fermionicConformalAnomalyEvenSphere n = -(2 ^ (n / 2) * etaCoeff n)` for all even $n \ge 2$. -/
theorem fermionicConformalAnomalyEvenSphere_eq {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    fermionicConformalAnomalyEvenSphere n = -((2 : ℂ) ^ (n / 2) * algebraMap ℚ ℂ (etaCoeff n)) := by
  rw [fermionicConformalAnomalyEvenSphere_def,
    diracZetaEvenSphere_zero_eq_spinFactor_mul_etaCoeff hn heven]

/-- Exact factor-of-$2$ discrepancy between the prefactor $\frac{4}{n!}$ and the true Dirac
$\eta$-coefficient prefactor $\frac{2}{n!}$: for every $n \ge 1$,
$\frac{4}{n!} B_n^{(n)}(n / 2) = 2 c_n$. -/
theorem four_div_factorial_mul_higherOrderBernoulli_eq_two_mul_etaCoeff {n : ℕ} (hn : 1 ≤ n) :
    (4 : ℚ) / (n.factorial : ℚ) *
        Polynomial.aeval ((n : ℚ) / 2) (Polynomial.higherOrderBernoulli n n) =
      2 * etaCoeff n := by
  rw [etaCoeff_eq_two_div_factorial_mul_higherOrderBernoulli hn]
  ring

/-- Counterexample on the genuine Riemannian $3$-dimensional Berger sphere (`n = 2`, `ρ > -1`,
`ρ ≠ 0`) refuting the prefactor $\frac{4}{n!}$:
`bergerEta 2 ρ / ρ ^ 2 = -1 / 6`, `etaCoeff 2 = -1 / 6`, `habelCoeff 2 = -1 / 6`, while
$\frac{4}{2!} B_2^{(2)}(2 / 2) = -1 / 3 \ne -1 / 6$. -/
theorem ceen_printed_factor_four_counterexample_two {ρ : ℝ} (hρ_gt : -1 < ρ) (hρ_ne : ρ ≠ 0) :
    (∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ∀ u : TangentSpace (𝓡 3) p, u ≠ 0 → 0 < bergerSphereMetric 1 ρ p u u) ∧
      bergerEta 2 ρ / ρ ^ 2 = -1 / 6 ∧
      etaCoeff 2 = -1 / 6 ∧
      habelCoeff 2 = -1 / 6 ∧
      (4 : ℚ) / (Nat.factorial 2 : ℚ) *
        Polynomial.aeval ((2 : ℚ) / 2) (Polynomial.higherOrderBernoulli 2 2) = -1 / 3 ∧
      (4 : ℚ) / (Nat.factorial 2 : ℚ) *
        Polynomial.aeval ((2 : ℚ) / 2) (Polynomial.higherOrderBernoulli 2 2) ≠ -1 / 6 := by
  have hceen : (4 : ℚ) / (Nat.factorial 2 : ℚ) *
      Polynomial.aeval ((2 : ℚ) / 2) (Polynomial.higherOrderBernoulli 2 2) = -1 / 3 := by
    have h2 := four_div_factorial_mul_higherOrderBernoulli_eq_two_mul_etaCoeff (n := 2) (by decide)
    rw [etaCoeff_two] at h2
    norm_num at h2 ⊢
  refine ⟨fun p ↦ (bergerSphereMetric_pos_def_iff 1 ρ p).mpr hρ_gt, ?_, etaCoeff_two,
    habelCoeff_two, hceen, ?_⟩
  · rw [bergerEta_eq_etaCoeff_mul_pow, etaCoeff_two, mul_div_cancel_right₀ _ (pow_ne_zero 2 hρ_ne)]
    norm_num
  · rw [hceen]; norm_num

end SpinFactorAndErratum

/-! ### 5. Adiabatic collapse `ρ → -1`, spin-1 signature, Hirzebruch `Â` top term, and
non-vacuity -/

section AdiabaticSignatureAHatAndNonvacuity

/-- Exact value of the Berger-sphere $\eta$-invariant at the extreme oblate boundary $\rho = -1$
for every even $n$: $\eta_n(-1) = c_n$. -/
theorem bergerEta_neg_one_even {n : ℕ} (heven : Even n) :
    bergerEta n (-1) = (etaCoeff n : ℝ) := by
  rw [bergerEta_eq_etaCoeff_mul_pow, heven.neg_one_pow, mul_one]

/-- Extreme oblate limit $\lim_{\rho \to -1} \eta_n(\rho) = c_n$ for every even $n$. -/
theorem tendsto_bergerEta_neg_one_even {n : ℕ} (heven : Even n) :
    Filter.Tendsto (bergerEta n) (nhds (-1)) (nhds (etaCoeff n : ℝ)) := by
  have heq : bergerEta n = fun ρ : ℝ ↦ (etaCoeff n : ℝ) * ρ ^ n :=
    funext fun ρ ↦ bergerEta_eq_etaCoeff_mul_pow n ρ
  rw [heq]
  have hcont : Continuous (fun ρ : ℝ ↦ (etaCoeff n : ℝ) * ρ ^ n) :=
    continuous_const.mul (continuous_pow n)
  have hval : (etaCoeff n : ℝ) * (-1 : ℝ) ^ n = (etaCoeff n : ℝ) := by
    rw [heven.neg_one_pow, mul_one]
  simpa [hval] using hcont.tendsto (-1)

/-- Combined extreme oblate adiabatic collapse on $\widetilde{\mathrm{S}}^{2n-1}$ for even
$n \ge 2$: as $\rho \to -1$, $\eta_n(\rho) \to c_n = c_n^{\mathrm{Hab}}$, while at $\rho = -1$ the
radical of `bergerSphereMetric (n - 1) (-1)` is precisely the $1$-dimensional Hopf fiber Reeb line.
-/
theorem bergerSphere_adiabatic_collapse_eta {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    Filter.Tendsto (bergerEta n) (nhds (-1)) (nhds (habelCoeff n : ℝ)) ∧
      (∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (n - 1) + 2))) 1,
        ∀ u : TangentSpace (𝓡 (2 * (n - 1) + 1)) p,
          (∀ v, bergerSphereMetric (n - 1) (-1) p u v = 0) ↔
            u ∈ Submodule.span ℝ {(TauCeti.Manifold.stdSphereSasakianStructure (n - 1)).ξ p}) := by
  refine ⟨?_, fun p u ↦ bergerSphereMetric_neg_one_radical_iff (n - 1) p u⟩
  rw [← etaCoeff_eq_habelCoeff hn heven]
  exact tendsto_bergerEta_neg_one_even heven

/-- Weingart's spin-$1$ signature $\eta$-invariant on the Berger $3$-sphere
$\widetilde{\mathrm{S}}^3$ with squashing parameter $\rho$, defined from the quadratic coefficient
of `PowerSeries.rescale ρ (weingartSignatureUnitSeries ℝ)`. -/
noncomputable def bergerSignatureEta3 (ρ : ℝ) : ℝ :=
  PowerSeries.coeff 2 (PowerSeries.rescale ρ (weingartSignatureUnitSeries ℝ))

/-- Definitional unfolding of `bergerSignatureEta3`. -/
theorem bergerSignatureEta3_def (ρ : ℝ) :
    bergerSignatureEta3 ρ =
      PowerSeries.coeff 2 (PowerSeries.rescale ρ (weingartSignatureUnitSeries ℝ)) := by
  rfl

private lemma coeff_two_weingartSignatureUnitSeries_real :
    PowerSeries.coeff 2 (weingartSignatureUnitSeries ℝ) = 2 / 3 := by
  have hc1 := congrArg (PowerSeries.coeff 1)
    (PowerSeries.logDeriv_mul (artanhOverXSeries ℝ) constantCoeff_artanhOverXSeries)
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_one, PowerSeries.coeff_derivative] at hc1
  simp only [Nat.sub_zero, Nat.sub_self, coeff_artanhOverXSeries,
    show ¬Even 1 by decide, show Even 0 by decide, show Even 2 by decide, ↓reduceIte,
    eq_ratCast, Rat.cast_one, Rat.cast_div] at hc1
  have hw2 : PowerSeries.coeff 2 (weingartSignatureUnitSeries ℝ) =
      PowerSeries.coeff 1 (PowerSeries.logDeriv (artanhOverXSeries ℝ)) := by
    rw [weingartSignatureUnitSeries_def, map_add, PowerSeries.coeff_one,
      ite_eq_right (by decide : (2 : ℕ) ≠ 0), zero_add]
    exact PowerSeries.coeff_succ_X_mul (φ := PowerSeries.logDeriv (artanhOverXSeries ℝ)) 1
  rw [hw2]
  norm_num at hc1
  linarith

/-- Spin-$1$ / signature $\eta$-invariant evaluation on $\widetilde{\mathrm{S}}^3$:
`bergerSignatureEta3 ρ = 2 * ρ ^ 2 / 3`. -/
theorem bergerSignatureEta3_eq (ρ : ℝ) : bergerSignatureEta3 ρ = 2 * ρ ^ 2 / 3 := by
  rw [bergerSignatureEta3_def, PowerSeries.coeff_rescale,
    coeff_two_weingartSignatureUnitSeries_real]
  ring

/-- Squared Hirzebruch $L$-series comparison in degree $2$:
$[X^2](L(X)^2) \cdot \rho^2 = 2 \rho^2 / 3$. -/
theorem coeff_two_hirzebruchLSeries_sq_mul_pow (ρ : ℝ) :
    PowerSeries.coeff 2 (TauCeti.hirzebruchLSeries ℝ ^ 2) * ρ ^ 2 = 2 * ρ ^ 2 / 3 := by
  have h2 : PowerSeries.coeff 2 (TauCeti.hirzebruchLSeries ℝ ^ 2) = 2 / 3 := by
    rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, Nat.sub_self, show 2 - 1 = 1 from rfl,
      PowerSeries.coeff_zero_eq_constantCoeff, TauCeti.constantCoeff_hirzebruchLSeries,
      TauCeti.coeff_hirzebruchLSeries_of_odd ℝ odd_one, TauCeti.coeff_two_hirzebruchLSeries,
      eq_ratCast]
    norm_num
  rw [h2]
  ring

/-- Hirzebruch $\hat{A}$ top-term relation for $n \ge 1$:
$c_n = 2^{-(n - 1)} [X^n]\bigl(\hat{A}(2 X)^n\bigr)$. -/
theorem etaCoeff_eq_coeff_diag_rescale_two_aHatSeries_pow {n : ℕ} (hn : 1 ≤ n) :
    etaCoeff n =
      (1 / (2 : ℚ) ^ (n - 1)) *
        PowerSeries.coeff n (PowerSeries.rescale 2 (TauCeti.aHatSeries ℚ) ^ n) := by
  rw [etaCoeff_def, ite_eq_right (by omega), coeff_diag_rescale_two_aHatSeries_pow]
  ring

/-- Joint intended-domain non-vacuity witness on the genuine Riemannian $7$-dimensional Berger
sphere $\widetilde{\mathrm{S}}^7$ ($n = 4$, $m = 3$, $\rho = 1 > -1$, evaluation point $z = 1$
inside $|\rho z| = 1 < 2$). -/
theorem bergerSphere7_intended_domain_nonvacuity :
    (∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 8)) 1,
      ∀ u : TangentSpace (𝓡 7) p, u ≠ 0 → 0 < bergerSphereMetric 3 1 p u u) ∧
      HasSum (fun k : ℕ ↦ if k = 0 then (1 : ℝ) else (1 / 2 : ℝ) * bergerEta k 1 * (1 : ℝ) ^ k)
        (deriv (fun w : ℝ ↦ Real.log (2 * Real.arsinh (w / 2))) 1) ∧
      bergerEta 4 1 = (11 / 360 : ℝ) ∧
      habelCoeff 4 = 11 / 360 ∧
      etaCoeff 4 = 11 / 360 ∧
      diracZetaEvenSphere 4 0 = (2 : ℂ) ^ 2 * (11 / 360 : ℂ) := by
  refine ⟨fun p ↦ (bergerSphereMetric_pos_def_iff 3 1 p).mpr (by norm_num), ?_, ?_, habelCoeff_four,
    etaCoeff_four, ?_⟩
  · have hsum := hasSum_bergerEta_weingartGenFun (ρ := (1 : ℝ)) (z := (1 : ℝ)) (by norm_num)
    have hderiv := mul_deriv_log_two_mul_arsinh_eq_weingartGenFun (ρ := (1 : ℝ)) (z := (1 : ℝ))
      (by norm_num)
    simp only [one_mul] at hderiv
    rwa [hderiv]
  · rw [bergerEta_eq_etaCoeff_mul_pow, etaCoeff_four]; norm_num
  · rw [diracZetaEvenSphere_four_zero]; norm_num

end AdiabaticSignatureAHatAndNonvacuity

end Papers.arxiv_2307_03100
