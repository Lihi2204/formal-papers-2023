module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rima Alaifari, Francesca Bartolucci,
   Matthias Wellershoff, "Uncovering the limits of uniqueness in sampled Gabor phase retrieval:
   A dense set of counterexamples in $L^2(\mathbb{R})$", arXiv:2307.03940 (v1),
   https://arxiv.org/abs/2307.03940, DOI: https://doi.org/10.1109/SampTA59647.2023.10301382.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_03940.Defs
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Density of Counterexamples to Sampled Gabor Phase Retrieval

This module formalizes Section 3 (`\label{sec:density}`) of Alaifari, Bartolucci, and
Wellershoff (`arXiv:2307.03940v1`), proving that the set $\mathfrak{C}(\Lambda)$ of
counterexamples to uniqueness in sampled Gabor phase retrieval is dense in $L^2(\mathbb{R})$
whenever $\Lambda \subset \mathbb{R}^2$ is a set of equidistant parallel lines or a lattice.

## Main declarations

* `prelimCounterexampleFun`, `prelimCounterexampleSignal`, `bargmannTransform_translateSignal`,
  `bargmannTransform_prelimCounterexampleSignal`,
  `bargmannTransform_translateSignal_prelimCounterexampleSignal`: preliminary counterexample
  signals $h^\pm$, Bargmann translation covariance, and Bargmann transforms of $h^\pm$ and
  $T_{-(a/\pi)\log\delta} h^\pm$.
* `fockMultiplier`, `rotatedFockMultiplier`, `norm_rotatedFockMultiplier_eq_on_parallelLinesSet`:
  Fock-space multipliers $H^\pm_\delta$ (`\label{eq:Fock_multipliers}`) and their modulus equality
  on rotated and shifted equidistant parallel lines.
* `memLp_poly_mul_cexp_gaussianPlanarMeasure`, `memLp_poly_gaussianPlanarMeasure`,
  `differentiable_poly_eval`, `exists_nonzero_poly_dist_lt`, `polyFockPerturb`,
  `polyPerturbedSignal`, `norm_gaborTransform_polyPerturbedSignal_eq`,
  `not_phaseEquiv_polyPerturbedSignal`, `norm_polyFockPerturb_sub_zero`: polynomial
  $L^2(\mathbb{C}, \mu_\pi)$ membership, polynomial density in $\mathcal{F}^2(\mathbb{C})$, and
  Fock-multiplier perturbations.
* `dense_counterexampleSet_horizontalLines` (Theorem 3.1, `\label{thm:main_proof}`),
  `exists_counterexample_perturb_of_memLp` (Remark 3.2, `\label{rem:interesting_examples}`),
  `dense_counterexampleSet_parallelLines`, `dense_counterexampleSet_lattice`,
  `dense_counterexampleSet` (Theorem 3.3, `\label{thm:main}`).
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate Complex

namespace Papers.arxiv_2307_03940

/-! ### Preliminary Counterexamples and Bargmann Translation Covariance -/

/-- Preliminary counterexample function `h^±(t) = φ(t) (cosh(π t / a) ± i sinh(π t / a))`
(`Section 3` of `arXiv:2307.03940v1`), parameterized by `sgn : Bool` (`true` for `+`, `false`
for `-`). -/
def prelimCounterexampleFun (a : ℝ) (sgn : Bool) (t : ℝ) : ℂ :=
  normalizedGaussianFun t *
    (Complex.cosh ((Real.pi : ℂ) * (t : ℂ) / (a : ℂ)) +
      (if sgn then 1 else -1) * Complex.I *
        Complex.sinh ((Real.pi : ℂ) * (t : ℂ) / (a : ℂ)))

/-- Definitional unfolding of `prelimCounterexampleFun`. -/
theorem prelimCounterexampleFun_def (a : ℝ) (sgn : Bool) (t : ℝ) :
    prelimCounterexampleFun a sgn t =
      normalizedGaussianFun t *
        (Complex.cosh ((Real.pi : ℂ) * (t : ℂ) / (a : ℂ)) +
          (if sgn then 1 else -1) * Complex.I *
            Complex.sinh ((Real.pi : ℂ) * (t : ℂ) / (a : ℂ))) := by rfl

/-- Pointwise evaluation of `prelimCounterexampleFun`. -/
@[simp]
theorem prelimCounterexampleFun_apply (a : ℝ) (sgn : Bool) (t : ℝ) :
    prelimCounterexampleFun a sgn t =
      normalizedGaussianFun t *
        (Complex.cosh ((Real.pi : ℂ) * (t : ℂ) / (a : ℂ)) +
          (if sgn then 1 else -1) * Complex.I *
            Complex.sinh ((Real.pi : ℂ) * (t : ℂ) / (a : ℂ))) := by rfl

private lemma integrable_exp_neg_two_pi_sq_add_linear (b : ℝ) :
    Integrable (fun t : ℝ ↦ Real.exp (-2 * Real.pi * t ^ 2 + b * t)) (volume : Measure ℝ) := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have heq : (fun t : ℝ ↦ Real.exp (-2 * Real.pi * t ^ 2 + b * t)) =
      fun t : ℝ ↦ Real.exp (b ^ 2 / (8 * Real.pi)) *
        Real.exp (-(2 * Real.pi) * (t - b / (4 * Real.pi)) ^ 2) := by
    ext t
    rw [← Real.exp_add]
    congr 1
    field_simp [Real.pi_pos.ne']
    ring
  rw [heq]
  exact ((integrable_exp_neg_mul_sq hpi).comp_sub_right (b / (4 * Real.pi))).const_mul _

private lemma norm_prelimCounterexampleFun_sq_le (a : ℝ) (sgn : Bool) (t : ℝ) :
    ‖prelimCounterexampleFun a sgn t‖ ^ 2 ≤
      4 * Real.sqrt 2 * (Real.exp (-2 * Real.pi * t ^ 2 + 2 * (Real.pi / a) * t) +
        Real.exp (-2 * Real.pi * t ^ 2 + (-2 * (Real.pi / a)) * t)) := by
  let r : ℝ := Real.pi / a * t
  have hrC : (Real.pi : ℂ) * (t : ℂ) / (a : ℂ) = (r : ℂ) := by
    simp only [r, Complex.ofReal_div, Complex.ofReal_mul]; ring
  rw [prelimCounterexampleFun_apply, normalizedGaussianFun_apply, hrC,
    ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), Complex.norm_exp]
  have hre : (-(Real.pi : ℂ) * (t : ℂ) ^ 2).re = -Real.pi * t ^ 2 := by
    simp [sq]
  rw [hre]
  have hfactor : ‖(Real.cosh r : ℂ) + (if sgn then 1 else -1) * Complex.I * (Real.sinh r : ℂ)‖ ≤
      Real.exp r + Real.exp (-r) := by
    calc ‖(Real.cosh r : ℂ) + (if sgn then 1 else -1) * Complex.I * (Real.sinh r : ℂ)‖
        ≤ ‖(Real.cosh r : ℂ)‖ + ‖(if sgn then 1 else -1) * Complex.I * (Real.sinh r : ℂ)‖ :=
          norm_add_le _ _
      _ = Real.cosh r + |Real.sinh r| := by
          rw [Complex.norm_real, Real.norm_of_nonneg (Real.cosh_pos r).le, norm_mul, norm_mul,
            Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
          have hsgn : ‖(if sgn then (1 : ℂ) else -1)‖ = 1 := by cases sgn <;> simp
          rw [hsgn, one_mul]
      _ ≤ Real.exp r + Real.exp (-r) := by
          rw [Real.cosh_eq, Real.sinh_eq]
          have h2pos : (0 : ℝ) < 2 := by norm_num
          have hsub : |(Real.exp r - Real.exp (-r)) / 2| ≤ (Real.exp r + Real.exp (-r)) / 2 := by
            rw [abs_div, abs_of_pos h2pos]
            gcongr
            exact (abs_sub _ _).trans (by
              rw [abs_of_pos (Real.exp_pos r), abs_of_pos (Real.exp_pos (-r))])
          linarith
  have h2 : ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
      show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  have hexp_sq : Real.exp (-Real.pi * t ^ 2) ^ 2 = Real.exp (-2 * Real.pi * t ^ 2) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hsum_sq : (Real.exp r + Real.exp (-r)) ^ 2 ≤
      4 * (Real.exp (2 * r) + Real.exp (-2 * r)) := by
    have h1 : (Real.exp r + Real.exp (-r)) ^ 2 ≤ 2 * (Real.exp r ^ 2 + Real.exp (-r) ^ 2) := by
      nlinarith [sq_nonneg (Real.exp r - Real.exp (-r))]
    have he1 : Real.exp r ^ 2 = Real.exp (2 * r) := by
      rw [← Real.exp_nat_mul]; congr 1
    have he2 : Real.exp (-r) ^ 2 = Real.exp (-2 * r) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hpos1 : 0 < Real.exp (2 * r) := Real.exp_pos _
    have hpos2 : 0 < Real.exp (-2 * r) := Real.exp_pos _
    rw [he1, he2] at h1
    linarith
  calc ((2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-Real.pi * t ^ 2) *
          ‖(Real.cosh r : ℂ) + (if sgn then 1 else -1) * Complex.I * (Real.sinh r : ℂ)‖) ^ 2
      ≤ ((2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-Real.pi * t ^ 2) *
          (Real.exp r + Real.exp (-r))) ^ 2 := by
        gcongr
    _ = Real.sqrt 2 * Real.exp (-2 * Real.pi * t ^ 2) * (Real.exp r + Real.exp (-r)) ^ 2 := by
        rw [mul_pow, mul_pow, h2, hexp_sq]
    _ ≤ Real.sqrt 2 * Real.exp (-2 * Real.pi * t ^ 2) *
          (4 * (Real.exp (2 * r) + Real.exp (-2 * r))) := by
        gcongr
    _ = 4 * Real.sqrt 2 * (Real.exp (-2 * Real.pi * t ^ 2 + 2 * (Real.pi / a) * t) +
          Real.exp (-2 * Real.pi * t ^ 2 + (-2 * (Real.pi / a)) * t)) := by
        dsimp only [r]
        rw [mul_add, Real.exp_add, Real.exp_add]
        have hlin1 : 2 * (Real.pi / a * t) = 2 * (Real.pi / a) * t := by ring
        have hlin2 : -2 * (Real.pi / a * t) = -2 * (Real.pi / a) * t := by ring
        rw [hlin1, hlin2]
        ring

/-- Every `prelimCounterexampleFun a sgn` belongs to `L²(ℝ, ℂ)`. -/
theorem memLp_prelimCounterexampleFun (a : ℝ) (sgn : Bool) :
    MemLp (prelimCounterexampleFun a sgn) 2 (volume : Measure ℝ) := by
  have hcont : Continuous (prelimCounterexampleFun a sgn) := by
    have hfun : prelimCounterexampleFun a sgn = fun t : ℝ ↦
        (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * (t : ℂ) ^ 2) *
          (Complex.cosh ((Real.pi : ℂ) * (t : ℂ) / (a : ℂ)) +
            (if sgn then 1 else -1) * Complex.I *
              Complex.sinh ((Real.pi : ℂ) * (t : ℂ) / (a : ℂ))) := by
      ext t; simp only [prelimCounterexampleFun_apply, normalizedGaussianFun_apply]
    rw [hfun]
    fun_prop
  rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable]
  refine (((integrable_exp_neg_two_pi_sq_add_linear (2 * (Real.pi / a))).add
    (integrable_exp_neg_two_pi_sq_add_linear (-2 * (Real.pi / a)))).const_mul
    (4 * Real.sqrt 2)).mono' (hcont.norm.pow 2).aestronglyMeasurable
    (.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact norm_prelimCounterexampleFun_sq_le a sgn t

/-- The preliminary counterexample signal `h^± ∈ L²(ℝ)` (`Section 3` of `arXiv:2307.03940v1`). -/
def prelimCounterexampleSignal (a : ℝ) (sgn : Bool) : Lp ℂ 2 (volume : Measure ℝ) :=
  (memLp_prelimCounterexampleFun a sgn).toLp (prelimCounterexampleFun a sgn)

/-- Definitional unfolding of `prelimCounterexampleSignal`. -/
theorem prelimCounterexampleSignal_def (a : ℝ) (sgn : Bool) :
    prelimCounterexampleSignal a sgn =
      (memLp_prelimCounterexampleFun a sgn).toLp (prelimCounterexampleFun a sgn) := by rfl

/-- Almost-everywhere representative of `prelimCounterexampleSignal a sgn`. -/
theorem coeFn_prelimCounterexampleSignal (a : ℝ) (sgn : Bool) :
    (⇑(prelimCounterexampleSignal a sgn) : ℝ → ℂ) =ᵐ[volume] prelimCounterexampleFun a sgn :=
  (memLp_prelimCounterexampleFun a sgn).coeFn_toLp

/-- Bargmann translation covariance (`Section 3`, `final.tex:307` of `arXiv:2307.03940v1`):
`\mathcal{B}(T_u f)(z) = \mathcal{B} f(z - u) e^{\pi u z - \frac{\pi}{2} u^2}`. -/
theorem bargmannTransform_translateSignal (u : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) (z : ℂ) :
    bargmannTransform (translateSignal u f) z =
      bargmannTransform f (z - (u : ℂ)) *
        Complex.exp ((Real.pi : ℂ) * (u : ℂ) * z - ((Real.pi / 2 : ℂ) * (u : ℂ) ^ 2)) := by
  rw [bargmannTransform_eq_integral, bargmannTransform_eq_integral]
  have htr : ∫ t : ℝ, (translateSignal u f : ℝ → ℂ) t *
        Complex.exp (2 * Real.pi * (t : ℂ) * z - Real.pi * (t : ℂ) ^ 2 -
          (Real.pi / 2 : ℂ) * z ^ 2) =
      ∫ t : ℝ, (f : ℝ → ℂ) (t - u) *
        Complex.exp (2 * Real.pi * (t : ℂ) * z - Real.pi * (t : ℂ) ^ 2 -
          (Real.pi / 2 : ℂ) * z ^ 2) :=
    integral_congr_ae ((coeFn_translateSignal u f).mono fun t ht ↦ by dsimp only; rw [ht])
  rw [htr, ← integral_add_right_eq_self _ u]
  have hpull : (∫ t : ℝ, (f : ℝ → ℂ) (t + u - u) *
        Complex.exp (2 * Real.pi * ((t + u : ℝ) : ℂ) * z - Real.pi * ((t + u : ℝ) : ℂ) ^ 2 -
          (Real.pi / 2 : ℂ) * z ^ 2)) =
      Complex.exp ((Real.pi : ℂ) * (u : ℂ) * z - ((Real.pi / 2 : ℂ) * (u : ℂ) ^ 2)) *
        ∫ t : ℝ, (f : ℝ → ℂ) t *
          Complex.exp (2 * Real.pi * (t : ℂ) * (z - (u : ℂ)) - Real.pi * (t : ℂ) ^ 2 -
            (Real.pi / 2 : ℂ) * (z - (u : ℂ)) ^ 2) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only
    rw [add_sub_cancel_right, mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hpull]
  ring

private lemma integral_gauss_exp_linear (c z : ℂ) :
    ∫ t : ℝ, Complex.exp (-(Real.pi : ℂ) * (t : ℂ) ^ 2 + c * (t : ℂ)) *
        Complex.exp (2 * Real.pi * (t : ℂ) * z - Real.pi * (t : ℂ) ^ 2 -
          (Real.pi / 2 : ℂ) * z ^ 2) =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) *
        Complex.exp ((c / 2) * z + c ^ 2 / (8 * (Real.pi : ℂ))) := by
  have hfun : (fun t : ℝ ↦ Complex.exp (-(Real.pi : ℂ) * (t : ℂ) ^ 2 + c * (t : ℂ)) *
        Complex.exp (2 * Real.pi * (t : ℂ) * z - Real.pi * (t : ℂ) ^ 2 -
          (Real.pi / 2 : ℂ) * z ^ 2)) =
      fun t : ℝ ↦ Complex.exp ((-2 * (Real.pi : ℂ)) * (t : ℂ) ^ 2 +
        (2 * (Real.pi : ℂ) * z + c) * (t : ℂ) + (-((Real.pi / 2 : ℂ) * z ^ 2))) := by
    ext t
    rw [← Complex.exp_add]
    congr 1
    ring
  have hre : (-2 * (Real.pi : ℂ)).re < 0 := by
    simp [Complex.mul_re, Real.pi_pos]
  rw [hfun, integral_cexp_quadratic hre]
  congr 1
  · have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have hdiv : (Real.pi : ℂ) / -(-2 * (Real.pi : ℂ)) = (((1 / 2 : ℝ) : ℝ) : ℂ) := by
      field_simp [hpi0]
      norm_num
    have hcpow : (((1 / 2 : ℝ) : ℝ) : ℂ) ^ (((1 / 2 : ℝ) : ℝ) : ℂ) =
        (((1 / 2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) :=
      (Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 1 / 2) (1 / 2 : ℝ)).symm
    rw [hdiv, show (1 : ℂ) / 2 = (((1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; rfl, hcpow,
      ← Real.sqrt_eq_rpow, Real.sqrt_div zero_le_one, Real.sqrt_one]
  · congr 1
    have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    field_simp [hpi0]
    ring

private lemma cosh_add_sgn_I_sinh (sgn : Bool) (w : ℂ) :
    Complex.cosh w + (if sgn then 1 else -1) * Complex.I * Complex.sinh w =
      ((1 + (if sgn then 1 else -1) * Complex.I) / 2) * Complex.exp w +
        ((1 - (if sgn then 1 else -1) * Complex.I) / 2) * Complex.exp (-w) := by
  rw [Complex.cosh, Complex.sinh]
  ring

/-- Explicit Bargmann transform of `prelimCounterexampleSignal a sgn` (`final.tex:303` of
`arXiv:2307.03940v1`). -/
theorem bargmannTransform_prelimCounterexampleSignal {a : ℝ} (ha : a ≠ 0) (sgn : Bool) (z : ℂ) :
    bargmannTransform (prelimCounterexampleSignal a sgn) z =
      ((1 / 2 : ℂ) * Complex.exp ((Real.pi : ℂ) / (8 * (a : ℂ) ^ 2))) *
        ((1 - (if sgn then 1 else -1) * Complex.I +
          (1 + (if sgn then 1 else -1) * Complex.I) *
            Complex.exp ((Real.pi : ℂ) * z / (a : ℂ))) *
          Complex.exp (-((Real.pi : ℂ) * z / (2 * (a : ℂ))))) := by
  let σ : ℂ := if sgn then 1 else -1
  let c : ℂ := (Real.pi : ℂ) / (a : ℂ)
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  rw [bargmannTransform_eq_integral]
  have hae : (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
        ∫ t : ℝ, (prelimCounterexampleSignal a sgn : ℝ → ℂ) t *
          Complex.exp (2 * Real.pi * (t : ℂ) * z - Real.pi * (t : ℂ) ^ 2 -
            (Real.pi / 2 : ℂ) * z ^ 2) =
      ∫ t : ℝ,
        (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
          (((1 + σ * Complex.I) / 2) *
              (Complex.exp (-(Real.pi : ℂ) * (t : ℂ) ^ 2 + c * (t : ℂ)) *
                Complex.exp (2 * Real.pi * (t : ℂ) * z - Real.pi * (t : ℂ) ^ 2 -
                  (Real.pi / 2 : ℂ) * z ^ 2)) +
            ((1 - σ * Complex.I) / 2) *
              (Complex.exp (-(Real.pi : ℂ) * (t : ℂ) ^ 2 + (-c) * (t : ℂ)) *
                Complex.exp (2 * Real.pi * (t : ℂ) * z - Real.pi * (t : ℂ) ^ 2 -
                  (Real.pi / 2 : ℂ) * z ^ 2))) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ((coeFn_prelimCounterexampleSignal a sgn).mono fun t ht ↦ ?_)
    dsimp only
    rw [ht, prelimCounterexampleFun_apply, normalizedGaussianFun_apply]
    have harg : (Real.pi : ℂ) * (t : ℂ) / (a : ℂ) = c * (t : ℂ) := by
      dsimp only [c]; ring
    rw [harg, cosh_add_sgn_I_sinh]
    dsimp only [σ]
    have hexp1 : Complex.exp (-(Real.pi : ℂ) * (t : ℂ) ^ 2) * Complex.exp (c * (t : ℂ)) =
        Complex.exp (-(Real.pi : ℂ) * (t : ℂ) ^ 2 + c * (t : ℂ)) :=
      (Complex.exp_add _ _).symm
    have hexp2 : Complex.exp (-(Real.pi : ℂ) * (t : ℂ) ^ 2) * Complex.exp (-(c * (t : ℂ))) =
        Complex.exp (-(Real.pi : ℂ) * (t : ℂ) ^ 2 + (-c) * (t : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    calc (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
          ((((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * (t : ℂ) ^ 2) *
            (((1 + σ * Complex.I) / 2) * Complex.exp (c * (t : ℂ)) +
              ((1 - σ * Complex.I) / 2) * Complex.exp (-(c * (t : ℂ)))) *
            Complex.exp (2 * Real.pi * (t : ℂ) * z - Real.pi * (t : ℂ) ^ 2 -
              (Real.pi / 2 : ℂ) * z ^ 2))
        = (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
            (((1 + σ * Complex.I) / 2) *
              ((Complex.exp (-(Real.pi : ℂ) * (t : ℂ) ^ 2) * Complex.exp (c * (t : ℂ))) *
                Complex.exp (2 * Real.pi * (t : ℂ) * z - Real.pi * (t : ℂ) ^ 2 -
                  (Real.pi / 2 : ℂ) * z ^ 2)) +
            ((1 - σ * Complex.I) / 2) *
              ((Complex.exp (-(Real.pi : ℂ) * (t : ℂ) ^ 2) * Complex.exp (-(c * (t : ℂ)))) *
                Complex.exp (2 * Real.pi * (t : ℂ) * z - Real.pi * (t : ℂ) ^ 2 -
                  (Real.pi / 2 : ℂ) * z ^ 2))) := by ring
      _ = _ := by rw [hexp1, hexp2]
  have hint1 : Integrable (fun t : ℝ ↦
      Complex.exp (-(Real.pi : ℂ) * (t : ℂ) ^ 2 + c * (t : ℂ)) *
        Complex.exp (2 * Real.pi * (t : ℂ) * z - Real.pi * (t : ℂ) ^ 2 -
          (Real.pi / 2 : ℂ) * z ^ 2)) volume := by
    have hfun : (fun t : ℝ ↦ Complex.exp (-(Real.pi : ℂ) * (t : ℂ) ^ 2 + c * (t : ℂ)) *
          Complex.exp (2 * Real.pi * (t : ℂ) * z - Real.pi * (t : ℂ) ^ 2 -
            (Real.pi / 2 : ℂ) * z ^ 2)) =
        fun t : ℝ ↦ Complex.exp (-(2 * (Real.pi : ℂ)) * (t : ℂ) ^ 2 +
          (2 * (Real.pi : ℂ) * z + c) * (t : ℂ) + (-((Real.pi / 2 : ℂ) * z ^ 2))) := by
      ext t; rw [← Complex.exp_add]; congr 1; ring
    have hre_pos : 0 < (2 * (Real.pi : ℂ)).re := by
      simp [Real.pi_pos]
    rw [hfun]; exact integrable_cexp_quadratic (b := 2 * (Real.pi : ℂ)) hre_pos _ _
  have hint2 : Integrable (fun t : ℝ ↦
      Complex.exp (-(Real.pi : ℂ) * (t : ℂ) ^ 2 + (-c) * (t : ℂ)) *
        Complex.exp (2 * Real.pi * (t : ℂ) * z - Real.pi * (t : ℂ) ^ 2 -
          (Real.pi / 2 : ℂ) * z ^ 2)) volume := by
    have hfun : (fun t : ℝ ↦ Complex.exp (-(Real.pi : ℂ) * (t : ℂ) ^ 2 + (-c) * (t : ℂ)) *
          Complex.exp (2 * Real.pi * (t : ℂ) * z - Real.pi * (t : ℂ) ^ 2 -
            (Real.pi / 2 : ℂ) * z ^ 2)) =
        fun t : ℝ ↦ Complex.exp (-(2 * (Real.pi : ℂ)) * (t : ℂ) ^ 2 +
          (2 * (Real.pi : ℂ) * z + (-c)) * (t : ℂ) + (-((Real.pi / 2 : ℂ) * z ^ 2))) := by
      ext t; rw [← Complex.exp_add]; congr 1; ring
    have hre_pos : 0 < (2 * (Real.pi : ℂ)).re := by
      simp [Real.pi_pos]
    rw [hfun]; exact integrable_cexp_quadratic (b := 2 * (Real.pi : ℂ)) hre_pos _ _
  rw [hae, integral_const_mul, integral_add (hint1.const_mul _) (hint2.const_mul _),
    integral_const_mul, integral_const_mul,
    integral_gauss_exp_linear c z, integral_gauss_exp_linear (-c) z]
  have h2_cancel : (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
      (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = 1 := by
    norm_cast
    rw [← Real.rpow_add zero_lt_two, show (1 : ℝ) / 4 + 1 / 4 = 1 / 2 by norm_num,
      ← Real.sqrt_eq_rpow, mul_one_div_cancel (Real.sqrt_ne_zero'.mpr zero_lt_two)]
  have hexp_pos : (c / 2) * z + c ^ 2 / (8 * (Real.pi : ℂ)) =
      (Real.pi : ℂ) * z / (2 * (a : ℂ)) + (Real.pi : ℂ) / (8 * (a : ℂ) ^ 2) := by
    dsimp only [c]; field_simp [haC, hpiC]
  have hexp_neg : (-c / 2) * z + (-c) ^ 2 / (8 * (Real.pi : ℂ)) =
      -((Real.pi : ℂ) * z / (2 * (a : ℂ))) + (Real.pi : ℂ) / (8 * (a : ℂ) ^ 2) := by
    dsimp only [c]; field_simp [haC, hpiC]
  have hsplit : Complex.exp ((Real.pi : ℂ) * z / (2 * (a : ℂ))) =
      Complex.exp ((Real.pi : ℂ) * z / (a : ℂ)) *
        Complex.exp (-((Real.pi : ℂ) * z / (2 * (a : ℂ)))) := by
    rw [← Complex.exp_add]; congr 1; field_simp [haC]; ring
  rw [hexp_pos, hexp_neg, Complex.exp_add, Complex.exp_add, hsplit]
  dsimp only [σ]
  calc (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
        ((1 + (if sgn then 1 else -1) * Complex.I) / 2 *
            (((1 / Real.sqrt 2 : ℝ) : ℂ) *
              (Complex.exp ((Real.pi : ℂ) * z / (a : ℂ)) *
                Complex.exp (-((Real.pi : ℂ) * z / (2 * (a : ℂ)))) *
                Complex.exp ((Real.pi : ℂ) / (8 * (a : ℂ) ^ 2)))) +
          (1 - (if sgn then 1 else -1) * Complex.I) / 2 *
            (((1 / Real.sqrt 2 : ℝ) : ℂ) *
              (Complex.exp (-((Real.pi : ℂ) * z / (2 * (a : ℂ)))) *
                Complex.exp ((Real.pi : ℂ) / (8 * (a : ℂ) ^ 2)))))
      = ((((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
          ((1 / Real.sqrt 2 : ℝ) : ℂ)) *
          (((1 / 2 : ℂ) * Complex.exp ((Real.pi : ℂ) / (8 * (a : ℂ) ^ 2))) *
            ((1 - (if sgn then 1 else -1) * Complex.I +
              (1 + (if sgn then 1 else -1) * Complex.I) *
                Complex.exp ((Real.pi : ℂ) * z / (a : ℂ))) *
              Complex.exp (-((Real.pi : ℂ) * z / (2 * (a : ℂ)))))) := by ring
    _ = _ := by rw [h2_cancel, one_mul]

/-- Explicit Bargmann transform of the time-shifted counterexample
`T_{-(a/π) log δ} h^±` (`final.tex:311` of `arXiv:2307.03940v1`). -/
theorem bargmannTransform_translateSignal_prelimCounterexampleSignal
    {a δ : ℝ} (ha : a ≠ 0) (hδ : 0 < δ) (sgn : Bool) (z : ℂ) :
    bargmannTransform
        (translateSignal (-(a / Real.pi) * Real.log δ) (prelimCounterexampleSignal a sgn)) z =
      (((1 / 2 : ℂ) * Complex.exp ((Real.pi : ℂ) / (8 * (a : ℂ) ^ 2))) *
        Complex.exp ((Real.pi : ℂ) * ((-(a / Real.pi) * Real.log δ : ℝ) : ℂ) / (2 * (a : ℂ)) -
          ((Real.pi / 2 : ℂ) * ((-(a / Real.pi) * Real.log δ : ℝ) : ℂ) ^ 2))) *
        ((1 - (if sgn then 1 else -1) * Complex.I +
          (1 + (if sgn then 1 else -1) * Complex.I) * (δ : ℂ) *
            Complex.exp ((Real.pi : ℂ) * z / (a : ℂ))) *
          (δ : ℂ) ^ (-(a : ℂ) * z) *
          Complex.exp (-((Real.pi : ℂ) * z / (2 * (a : ℂ))))) := by
  let u : ℝ := -(a / Real.pi) * Real.log δ
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hδC : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
  have huC : (u : ℂ) = -((a : ℂ) / (Real.pi : ℂ)) * (Real.log δ : ℂ) := by
    simp only [u, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div]
  have hlog : Complex.exp (Real.log δ : ℂ) = (δ : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log hδ]
  have hexp_shift : Complex.exp ((Real.pi : ℂ) * (z - (u : ℂ)) / (a : ℂ)) =
      (δ : ℂ) * Complex.exp ((Real.pi : ℂ) * z / (a : ℂ)) := by
    have harg : (Real.pi : ℂ) * (z - (u : ℂ)) / (a : ℂ) =
        (Real.log δ : ℂ) + (Real.pi : ℂ) * z / (a : ℂ) := by
      rw [huC]; field_simp [haC, hpiC]; ring
    rw [harg, Complex.exp_add, hlog]
  have hcpow : (δ : ℂ) ^ (-(a : ℂ) * z) = Complex.exp ((Real.pi : ℂ) * (u : ℂ) * z) := by
    rw [Complex.cpow_def_of_ne_zero hδC, ← Complex.ofReal_log hδ.le]
    congr 1
    rw [huC]
    field_simp [hpiC]
  have hexp_half : Complex.exp (-((Real.pi : ℂ) * (z - (u : ℂ)) / (2 * (a : ℂ)))) *
        Complex.exp ((Real.pi : ℂ) * (u : ℂ) * z - ((Real.pi / 2 : ℂ) * (u : ℂ) ^ 2)) =
      Complex.exp ((Real.pi : ℂ) * (u : ℂ) / (2 * (a : ℂ)) -
          ((Real.pi / 2 : ℂ) * (u : ℂ) ^ 2)) *
        ((δ : ℂ) ^ (-(a : ℂ) * z) * Complex.exp (-((Real.pi : ℂ) * z / (2 * (a : ℂ))))) := by
    rw [hcpow, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    field_simp [haC]
    ring
  change bargmannTransform (translateSignal u (prelimCounterexampleSignal a sgn)) z = _
  rw [bargmannTransform_translateSignal, bargmannTransform_prelimCounterexampleSignal ha,
    hexp_shift]
  dsimp only [u] at hexp_half ⊢
  calc ((1 / 2 : ℂ) * Complex.exp ((Real.pi : ℂ) / (8 * (a : ℂ) ^ 2))) *
        ((1 - (if sgn then 1 else -1) * Complex.I +
          (1 + (if sgn then 1 else -1) * Complex.I) *
            ((δ : ℂ) * Complex.exp ((Real.pi : ℂ) * z / (a : ℂ)))) *
          Complex.exp (-((Real.pi : ℂ) * (z - (u : ℂ)) / (2 * (a : ℂ))))) *
        Complex.exp ((Real.pi : ℂ) * (u : ℂ) * z - ((Real.pi / 2 : ℂ) * (u : ℂ) ^ 2))
      = ((1 / 2 : ℂ) * Complex.exp ((Real.pi : ℂ) / (8 * (a : ℂ) ^ 2))) *
          (1 - (if sgn then 1 else -1) * Complex.I +
            (1 + (if sgn then 1 else -1) * Complex.I) * (δ : ℂ) *
              Complex.exp ((Real.pi : ℂ) * z / (a : ℂ))) *
          (Complex.exp (-((Real.pi : ℂ) * (z - (u : ℂ)) / (2 * (a : ℂ)))) *
            Complex.exp ((Real.pi : ℂ) * (u : ℂ) * z - ((Real.pi / 2 : ℂ) * (u : ℂ) ^ 2))) := by
        ring
    _ = _ := by rw [hexp_half]; ring

/-! ### Fock Multipliers (`\label{eq:Fock_multipliers}`) -/

/-- The horizontal Fock multiplier `H^±_δ(z) = 1 ± i δ exp(π z / a)`
(`\label{eq:Fock_multipliers}`, `final.tex:319` of `arXiv:2307.03940v1`). -/
def fockMultiplier (a δ : ℝ) (sgn : Bool) (z : ℂ) : ℂ :=
  1 + (if sgn then 1 else -1) * Complex.I * (δ : ℂ) *
    Complex.exp ((Real.pi : ℂ) * z / (a : ℂ))

/-- Definitional unfolding of `fockMultiplier`. -/
theorem fockMultiplier_def (a δ : ℝ) (sgn : Bool) (z : ℂ) :
    fockMultiplier a δ sgn z =
      1 + (if sgn then 1 else -1) * Complex.I * (δ : ℂ) *
        Complex.exp ((Real.pi : ℂ) * z / (a : ℂ)) := by rfl

/-- Pointwise evaluation of `fockMultiplier`. -/
@[simp]
theorem fockMultiplier_apply (a δ : ℝ) (sgn : Bool) (z : ℂ) :
    fockMultiplier a δ sgn z =
      1 + (if sgn then 1 else -1) * Complex.I * (δ : ℂ) *
        Complex.exp ((Real.pi : ℂ) * z / (a : ℂ)) := by rfl

/-- Algebraic normalization from `1 ∓ i + (1 ± i) δ exp(π z / a)` to `H^±_δ(z)` via
multiplication by `(1 ± i) / 2` (`final.tex:315--321` of `arXiv:2307.03940v1`). -/
theorem fockMultiplier_eq_mul_shifted (a δ : ℝ) (sgn : Bool) (z : ℂ) :
    ((1 + (if sgn then 1 else -1) * Complex.I) / 2) *
        (1 - (if sgn then 1 else -1) * Complex.I +
          (1 + (if sgn then 1 else -1) * Complex.I) * (δ : ℂ) *
            Complex.exp ((Real.pi : ℂ) * z / (a : ℂ))) =
      fockMultiplier a δ sgn z := by
  rw [fockMultiplier_apply]
  cases sgn
  · simp only [Bool.false_eq_true, ↓reduceIte]
    calc ((1 + -1 * Complex.I) / 2) *
          (1 - -1 * Complex.I +
            (1 + -1 * Complex.I) * (δ : ℂ) * Complex.exp ((Real.pi : ℂ) * z / (a : ℂ)))
        = (1 - Complex.I ^ 2) / 2 +
            ((1 - 2 * Complex.I + Complex.I ^ 2) / 2) *
              ((δ : ℂ) * Complex.exp ((Real.pi : ℂ) * z / (a : ℂ))) := by ring
      _ = 1 + -1 * Complex.I * (δ : ℂ) * Complex.exp ((Real.pi : ℂ) * z / (a : ℂ)) := by
          rw [Complex.I_sq]; ring
  · simp only [↓reduceIte]
    calc ((1 + 1 * Complex.I) / 2) *
          (1 - 1 * Complex.I +
            (1 + 1 * Complex.I) * (δ : ℂ) * Complex.exp ((Real.pi : ℂ) * z / (a : ℂ)))
        = (1 - Complex.I ^ 2) / 2 +
            ((1 + 2 * Complex.I + Complex.I ^ 2) / 2) *
              ((δ : ℂ) * Complex.exp ((Real.pi : ℂ) * z / (a : ℂ))) := by ring
      _ = 1 + 1 * Complex.I * (δ : ℂ) * Complex.exp ((Real.pi : ℂ) * z / (a : ℂ)) := by
          rw [Complex.I_sq]; ring

/-- The rotated and shifted Fock multiplier
`H^±_δ(z) = 1 ± i δ exp((π e^{i θ} / a)(z - \overline{λ_0}))`
(`final.tex:373` of `arXiv:2307.03940v1`). -/
def rotatedFockMultiplier (θ a δ : ℝ) (lam0 : ℝ × ℝ) (sgn : Bool) (z : ℂ) : ℂ :=
  1 + (if sgn then 1 else -1) * Complex.I * (δ : ℂ) *
    Complex.exp ((Real.pi : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) / (a : ℂ) *
      (z - ((lam0.1 : ℂ) - (lam0.2 : ℂ) * Complex.I)))

/-- Definitional unfolding of `rotatedFockMultiplier`. -/
theorem rotatedFockMultiplier_def (θ a δ : ℝ) (lam0 : ℝ × ℝ) (sgn : Bool) (z : ℂ) :
    rotatedFockMultiplier θ a δ lam0 sgn z =
      1 + (if sgn then 1 else -1) * Complex.I * (δ : ℂ) *
        Complex.exp ((Real.pi : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) / (a : ℂ) *
          (z - ((lam0.1 : ℂ) - (lam0.2 : ℂ) * Complex.I))) := by rfl

/-- Pointwise evaluation of `rotatedFockMultiplier`. -/
@[simp]
theorem rotatedFockMultiplier_apply (θ a δ : ℝ) (lam0 : ℝ × ℝ) (sgn : Bool) (z : ℂ) :
    rotatedFockMultiplier θ a δ lam0 sgn z =
      1 + (if sgn then 1 else -1) * Complex.I * (δ : ℂ) *
        Complex.exp ((Real.pi : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) / (a : ℂ) *
          (z - ((lam0.1 : ℂ) - (lam0.2 : ℂ) * Complex.I))) := by rfl

/-- When `θ = 0` and `lam0 = (0, 0)`, `rotatedFockMultiplier` reduces to `fockMultiplier`. -/
theorem rotatedFockMultiplier_zero (a δ : ℝ) (sgn : Bool) (z : ℂ) :
    rotatedFockMultiplier 0 a δ (0, 0) sgn z = fockMultiplier a δ sgn z := by
  simp only [rotatedFockMultiplier_apply, fockMultiplier_apply, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, mul_one, zero_mul, sub_zero, div_mul_eq_mul_div]

/-- Modulus equality `‖H^+_δ(x - i ω)‖ = ‖H^-_δ(x - i ω)‖` for every `(x, ω)` in the set of
equidistant parallel lines `R_θ(ℝ × a ℤ) + λ_0` (`final.tex:377` of `arXiv:2307.03940v1`). -/
theorem norm_rotatedFockMultiplier_eq_on_parallelLinesSet {θ a δ : ℝ} (ha : a ≠ 0)
    (lam0 : ℝ × ℝ) {p : ℝ × ℝ} (hp : p ∈ parallelLinesSet θ a lam0) :
    ‖rotatedFockMultiplier θ a δ lam0 true ((p.1 : ℂ) - (p.2 : ℂ) * Complex.I)‖ =
      ‖rotatedFockMultiplier θ a δ lam0 false ((p.1 : ℂ) - (p.2 : ℂ) * Complex.I)‖ := by
  rcases mem_parallelLinesSet_iff.mp hp with ⟨t, k, rfl⟩
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  let w : ℂ := (Real.pi : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) / (a : ℂ) *
    (((((rot2D θ (t, a * (k : ℝ))).1 + lam0.1 : ℝ) : ℂ) -
        (((rot2D θ (t, a * (k : ℝ))).2 + lam0.2 : ℝ) : ℂ) * Complex.I) -
      ((lam0.1 : ℂ) - (lam0.2 : ℂ) * Complex.I))
  have hw : w = ((Real.pi * t / a : ℝ) : ℂ) - (k : ℂ) * (Real.pi : ℂ) * Complex.I := by
    dsimp only [w]
    rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [rot2D_apply, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_intCast, Complex.ofReal_div]
    have htrig : ((Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2) = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq θ
    have hprod : ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) *
        (((Real.cos θ : ℂ) * (t : ℂ) - (Real.sin θ : ℂ) * ((a : ℂ) * (k : ℂ))) -
          ((Real.sin θ : ℂ) * (t : ℂ) + (Real.cos θ : ℂ) * ((a : ℂ) * (k : ℂ))) * Complex.I) =
        ((t : ℂ) - (a : ℂ) * (k : ℂ) * Complex.I) := by
      have hfac : ((Real.cos θ : ℂ) * (t : ℂ) - (Real.sin θ : ℂ) * ((a : ℂ) * (k : ℂ))) -
            ((Real.sin θ : ℂ) * (t : ℂ) + (Real.cos θ : ℂ) * ((a : ℂ) * (k : ℂ))) * Complex.I =
          ((Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I) *
            ((t : ℂ) - (a : ℂ) * (k : ℂ) * Complex.I) -
          (Real.sin θ : ℂ) * ((a : ℂ) * (k : ℂ)) * (1 + Complex.I ^ 2) := by
        ring
      rw [hfac, Complex.I_sq, add_neg_cancel, mul_zero, sub_zero, ← mul_assoc]
      have hunit : ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) *
          ((Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I) = 1 := by
        calc ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) *
              ((Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I)
            = (Real.cos θ : ℂ) ^ 2 - (Real.sin θ : ℂ) ^ 2 * Complex.I ^ 2 := by ring
          _ = (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
          _ = 1 := htrig
      rw [hunit, one_mul]
    have hsub_lam : (((Real.cos θ : ℂ) * (t : ℂ) - (Real.sin θ : ℂ) * ((a : ℂ) * (k : ℂ)) +
          (lam0.1 : ℂ)) - (((Real.sin θ : ℂ) * (t : ℂ) +
          (Real.cos θ : ℂ) * ((a : ℂ) * (k : ℂ)) + (lam0.2 : ℂ)) * Complex.I)) -
          ((lam0.1 : ℂ) - (lam0.2 : ℂ) * Complex.I) =
        ((Real.cos θ : ℂ) * (t : ℂ) - (Real.sin θ : ℂ) * ((a : ℂ) * (k : ℂ))) -
          ((Real.sin θ : ℂ) * (t : ℂ) + (Real.cos θ : ℂ) * ((a : ℂ) * (k : ℂ))) * Complex.I := by
      ring
    rw [hsub_lam, div_mul_eq_mul_div, mul_assoc (Real.pi : ℂ), hprod]
    field_simp [haC]
  have him : ((δ : ℂ) * Complex.exp w).im = 0 := by
    rw [hw, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.exp_im]
    have hw_im : (((Real.pi * t / a : ℝ) : ℂ) - (k : ℂ) * (Real.pi : ℂ) * Complex.I).im =
        -((k : ℝ) * Real.pi) := by
      simp
    rw [hw_im, Real.sin_neg, Real.sin_int_mul_pi, neg_zero, mul_zero, mul_zero]
  have hconj : star ((δ : ℂ) * Complex.exp w) = (δ : ℂ) * Complex.exp w :=
    Complex.conj_eq_iff_im.mpr him
  have hstar : rotatedFockMultiplier θ a δ lam0 false
        ((((rot2D θ (t, a * (k : ℝ))).1 + lam0.1 : ℝ) : ℂ) -
          (((rot2D θ (t, a * (k : ℝ))).2 + lam0.2 : ℝ) : ℂ) * Complex.I) =
      star (rotatedFockMultiplier θ a δ lam0 true
        ((((rot2D θ (t, a * (k : ℝ))).1 + lam0.1 : ℝ) : ℂ) -
          (((rot2D θ (t, a * (k : ℝ))).2 + lam0.2 : ℝ) : ℂ) * Complex.I)) := by
    simp only [rotatedFockMultiplier_apply, ↓reduceIte, Bool.false_eq_true, star_add, star_one,
      star_mul', mul_assoc]
    change 1 + -1 * (Complex.I * ((δ : ℂ) * Complex.exp w)) =
      1 + 1 * (star Complex.I * (star (δ : ℂ) * star (Complex.exp w)))
    rw [← star_mul', hconj, Complex.star_def, Complex.conj_I]
    ring
  rw [hstar, norm_star]

/-- Specialization of `norm_rotatedFockMultiplier_eq_on_parallelLinesSet` to horizontal lines
`ℝ × a ℤ` (`final.tex:317` of `arXiv:2307.03940v1`). -/
theorem norm_fockMultiplier_eq_on_horizontalLines {a δ : ℝ} (ha : a ≠ 0)
    {p : ℝ × ℝ} (hp : p ∈ parallelLinesSet 0 a (0, 0)) :
    ‖fockMultiplier a δ true ((p.1 : ℂ) - (p.2 : ℂ) * Complex.I)‖ =
      ‖fockMultiplier a δ false ((p.1 : ℂ) - (p.2 : ℂ) * Complex.I)‖ := by
  simpa [div_mul_eq_mul_div] using
    norm_rotatedFockMultiplier_eq_on_parallelLinesSet (θ := 0) (δ := δ) ha (0, 0) hp

/-! ### Polynomial Density and Fock-Space Perturbations -/

/-- Complex polynomial evaluation `z ↦ P.eval z` is entire on `ℂ`. -/
@[fun_prop]
theorem differentiable_poly_eval (P : Polynomial ℂ) : Differentiable ℂ (fun z : ℂ ↦ P.eval z) :=
  P.differentiable

private lemma norm_poly_eval_sq_le (Q : Polynomial ℂ) (w : ℂ) :
    ‖Q.eval w‖ ^ 2 ≤
      2 * (∑ i ∈ Q.support, ‖Q.coeff i‖) ^ 2 * (1 + ‖w‖ ^ (2 * Q.natDegree)) := by
  let C : ℝ := ∑ i ∈ Q.support, ‖Q.coeff i‖
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hlin : ‖Q.eval w‖ ≤ C * (1 + ‖w‖ ^ Q.natDegree) := by
    rw [Q.eval_eq_sum]
    calc ‖∑ i ∈ Q.support, Q.coeff i * w ^ i‖
        ≤ ∑ i ∈ Q.support, ‖Q.coeff i * w ^ i‖ := norm_sum_le _ _
      _ = ∑ i ∈ Q.support, ‖Q.coeff i‖ * ‖w‖ ^ i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_mul, norm_pow]
      _ ≤ ∑ i ∈ Q.support, ‖Q.coeff i‖ * (1 + ‖w‖ ^ Q.natDegree) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          have hle : i ≤ Q.natDegree := Polynomial.le_natDegree_of_mem_supp i hi
          rcases le_total ‖w‖ 1 with hw1 | hw1
          · exact (pow_le_one₀ (norm_nonneg w) hw1).trans (le_add_of_nonneg_right (by positivity))
          · exact (pow_le_pow_right₀ hw1 hle).trans (le_add_of_nonneg_left zero_le_one)
      _ = C * (1 + ‖w‖ ^ Q.natDegree) := by rw [← Finset.sum_mul]
  have hsq1 : ‖Q.eval w‖ ^ 2 ≤ (C * (1 + ‖w‖ ^ Q.natDegree)) ^ 2 := by gcongr
  have hsq2 : (1 + ‖w‖ ^ Q.natDegree) ^ 2 ≤ 2 * (1 + ‖w‖ ^ (2 * Q.natDegree)) := by
    have hpow : (‖w‖ ^ Q.natDegree) ^ 2 = ‖w‖ ^ (2 * Q.natDegree) := by
      rw [← pow_mul, mul_comm]
    nlinarith [sq_nonneg (1 - ‖w‖ ^ Q.natDegree)]
  calc ‖Q.eval w‖ ^ 2
      ≤ C ^ 2 * (1 + ‖w‖ ^ Q.natDegree) ^ 2 := by simpa [mul_pow] using hsq1
    _ ≤ C ^ 2 * (2 * (1 + ‖w‖ ^ (2 * Q.natDegree))) := by gcongr
    _ = 2 * C ^ 2 * (1 + ‖w‖ ^ (2 * Q.natDegree)) := by ring

/-- Products of complex polynomials and complex-affine exponentials belong to
`L²(ℂ, gaussianPlanarMeasure π)`. -/
theorem memLp_poly_mul_cexp_gaussianPlanarMeasure (P : Polynomial ℂ) (c d : ℂ) :
    MemLp (fun z : ℂ ↦ P.eval z * Complex.exp (c * z + d)) 2
      (Complex.gaussianPlanarMeasure Real.pi) := by
  have hcont : Continuous (fun z : ℂ ↦ P.eval z * Complex.exp (c * z + d)) := by fun_prop
  rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable,
    Complex.integrable_gaussianPlanarMeasure_iff Real.pi_pos.le]
  let z0 : ℂ := conj c / (Real.pi : ℂ)
  let Q : Polynomial ℂ := P.comp (Polynomial.X + Polynomial.C z0)
  let M : ℝ := Real.exp (Real.pi * ‖z0‖ ^ 2 + 2 * d.re) *
    (2 * (∑ i ∈ Q.support, ‖Q.coeff i‖) ^ 2)
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hdom_base : Integrable
      (fun w : ℂ ↦ M * ((1 + ‖w‖ ^ (2 * Q.natDegree)) * Real.exp (-Real.pi * ‖w‖ ^ 2)))
      volume := by
    have h0 := (Complex.integrable_gaussianPlanarMeasure_iff Real.pi_pos.le).mp
      (Complex.integrable_norm_pow_gaussianPlanarMeasure Real.pi_pos 0)
    have hk := (Complex.integrable_gaussianPlanarMeasure_iff Real.pi_pos.le).mp
      (Complex.integrable_norm_pow_gaussianPlanarMeasure Real.pi_pos (2 * Q.natDegree))
    simp only [div_self Real.pi_pos.ne', one_mul, pow_zero, smul_eq_mul, mul_one] at h0 hk
    have hsum : Integrable
        (fun w : ℂ ↦ (1 + ‖w‖ ^ (2 * Q.natDegree)) * Real.exp (-Real.pi * ‖w‖ ^ 2)) volume := by
      exact (h0.add hk).congr (.of_forall fun w ↦ by simp; ring)
    exact hsum.const_mul M
  refine (hdom_base.comp_sub_right z0).mono'
    (by fun_prop : Continuous fun z : ℂ ↦
      ((Real.pi / Real.pi) * Real.exp (-Real.pi * ‖z‖ ^ 2)) •
        ‖P.eval z * Complex.exp (c * z + d)‖ ^ 2).aestronglyMeasurable
    (.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), smul_eq_mul, div_self Real.pi_pos.ne', one_mul,
    norm_mul, mul_pow, Complex.norm_exp, ← Real.exp_nat_mul, Nat.cast_ofNat]
  have hexp_sq : Real.exp (-Real.pi * ‖z‖ ^ 2) * Real.exp (2 * (c * z + d).re) =
      Real.exp (Real.pi * ‖z0‖ ^ 2 + 2 * d.re) * Real.exp (-Real.pi * ‖z - z0‖ ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    have hc : c = (Real.pi : ℂ) * conj z0 := by
      dsimp only [z0]
      rw [map_div₀, Complex.conj_ofReal, Complex.conj_conj, mul_div_cancel₀ _ hpi0]
    have hnorm_sub : ‖z - z0‖ ^ 2 = ‖z‖ ^ 2 - 2 * (conj z0 * z).re + ‖z0‖ ^ 2 := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    have hre : (c * z + d).re = Real.pi * (conj z0 * z).re + d.re := by
      rw [hc, Complex.add_re, mul_assoc, Complex.re_ofReal_mul]
    rw [hnorm_sub, hre]
    ring
  have hQ_eval : P.eval z = Q.eval (z - z0) := by
    simp [Q, Polynomial.eval_comp]
  calc Real.exp (-Real.pi * ‖z‖ ^ 2) * (‖P.eval z‖ ^ 2 * Real.exp (2 * (c * z + d).re))
      = (Real.exp (-Real.pi * ‖z‖ ^ 2) * Real.exp (2 * (c * z + d).re)) *
          ‖Q.eval (z - z0)‖ ^ 2 := by
        rw [hQ_eval]; ring
    _ ≤ (Real.exp (Real.pi * ‖z0‖ ^ 2 + 2 * d.re) * Real.exp (-Real.pi * ‖z - z0‖ ^ 2)) *
          ((2 * (∑ i ∈ Q.support, ‖Q.coeff i‖) ^ 2) *
            (1 + ‖z - z0‖ ^ (2 * Q.natDegree))) := by
        rw [hexp_sq]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact norm_poly_eval_sq_le Q (z - z0)
    _ = M * ((1 + ‖z - z0‖ ^ (2 * Q.natDegree)) * Real.exp (-Real.pi * ‖z - z0‖ ^ 2)) := by
        dsimp only [M]; ring

/-- Every complex polynomial `P : Polynomial ℂ` belongs to `L²(ℂ, gaussianPlanarMeasure π)`. -/
theorem memLp_poly_gaussianPlanarMeasure (P : Polynomial ℂ) :
    MemLp (fun z : ℂ ↦ P.eval z) 2 (Complex.gaussianPlanarMeasure Real.pi) := by
  simpa using memLp_poly_mul_cexp_gaussianPlanarMeasure P 0 0

private def polyToFock (P : Polynomial ℂ) : Complex.BargmannFockSpace Real.pi :=
  Complex.BargmannFockSpace.ofEntire (differentiable_poly_eval P)
    (memLp_poly_gaussianPlanarMeasure P)

private lemma polyToFock_apply (P : Polynomial ℂ) (z : ℂ) :
    polyToFock P z = P.eval z :=
  Complex.BargmannFockSpace.ofEntire_apply _ _ z

/-- Density of nonzero complex polynomials in `BargmannFockSpace π`
(`final.tex:333--339` of `arXiv:2307.03940v1`). -/
theorem exists_nonzero_poly_dist_lt (F : Complex.BargmannFockSpace Real.pi)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Polynomial ℂ, P ≠ 0 ∧
      ‖F - Complex.BargmannFockSpace.ofEntire (differentiable_poly_eval P)
        (memLp_poly_gaussianPlanarMeasure P)‖ < ε := by
  let b := Complex.fockMonomialBasis Real.pi
  have hsum := (b.hasSum_repr F).tendsto_sum_nat
  rcases (Metric.tendsto_atTop.mp hsum (ε / 2) (half_pos hε)) with ⟨N, hN⟩
  have hs := hN N le_rfl
  let s : Finset ℕ := Finset.range N
  let P0 : Polynomial ℂ := ∑ n ∈ s,
    Polynomial.monomial n (b.repr F n * ((Real.sqrt (Real.pi ^ n / Nat.factorial n) : ℝ) : ℂ))
  have hcoe_sum : ∀ (t : Finset ℕ) (u : ℕ → Complex.BargmannFockSpace Real.pi) (z : ℂ),
      ((∑ n ∈ t, u n : Complex.BargmannFockSpace Real.pi) : ℂ → ℂ) z =
        ∑ n ∈ t, (u n : ℂ → ℂ) z := by
    intro t u z
    induction t using Finset.induction_on with
    | empty => simp [RKHS.coe_zero]
    | @insert a t ha ih =>
      simp only [Finset.sum_insert ha, RKHS.coe_add, Pi.add_apply, ih]
  have hpoly_sum : ∀ (t : Finset ℕ) (u : ℕ → Polynomial ℂ) (z : ℂ),
      (∑ n ∈ t, u n).eval z = ∑ n ∈ t, (u n).eval z := by
    intro t u z
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      simp only [Finset.sum_insert ha, Polynomial.eval_add, ih]
  have hP0_eq : polyToFock P0 = ∑ n ∈ s, b.repr F n • b n := by
    ext z
    rw [polyToFock_apply, hcoe_sum]
    dsimp only [P0]
    rw [hpoly_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [b, Polynomial.eval_monomial, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul,
      Complex.coe_fockMonomialBasis, Complex.fockMonomial_apply]
    ring
  by_cases hP0 : P0 = 0
  · let c : ℂ := ((ε / 2 : ℝ) : ℂ)
    refine ⟨Polynomial.C c, Polynomial.C_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (half_pos hε).ne'),
      ?_⟩
    have hF_norm : ‖F‖ < ε / 2 := by
      rw [← hP0_eq, hP0] at hs
      have h0 : polyToFock 0 = 0 := by
        ext z; simp [polyToFock_apply]
      rw [h0, dist_zero_left] at hs
      exact hs
    have hC_norm : ‖polyToFock (Polynomial.C c)‖ = ε / 2 := by
      have hsq : ‖polyToFock (Polynomial.C c)‖ ^ 2 = (ε / 2) ^ 2 := by
        rw [Complex.BargmannFockSpace.norm_sq_eq_integral]
        simp only [polyToFock_apply, Polynomial.eval_C, c, Complex.norm_real,
          Real.norm_of_nonneg (half_pos hε).le, integral_const, probReal_univ, one_smul]
      nlinarith [norm_nonneg (polyToFock (Polynomial.C c)), half_pos hε]
    change ‖F - polyToFock (Polynomial.C c)‖ < ε
    calc ‖F - polyToFock (Polynomial.C c)‖
        ≤ ‖F‖ + ‖polyToFock (Polynomial.C c)‖ := norm_sub_le _ _
      _ < ε / 2 + ε / 2 := by linarith
      _ = ε := add_halves ε
  · refine ⟨P0, hP0, ?_⟩
    change ‖F - polyToFock P0‖ < ε
    rw [dist_eq_norm, norm_sub_rev, ← hP0_eq] at hs
    linarith

/-- Product `z ↦ P.eval z * rotatedFockMultiplier θ a δ lam0 sgn z` is entire on `ℂ`. -/
@[fun_prop]
theorem differentiable_poly_mul_rotatedFockMultiplier (P : Polynomial ℂ) (θ a δ : ℝ)
    (lam0 : ℝ × ℝ) (sgn : Bool) :
    Differentiable ℂ (fun z : ℂ ↦ P.eval z * rotatedFockMultiplier θ a δ lam0 sgn z) := by
  simp only [rotatedFockMultiplier_apply]
  fun_prop

/-- Product `z ↦ P.eval z * rotatedFockMultiplier θ a δ lam0 sgn z` belongs to
`L²(ℂ, gaussianPlanarMeasure π)`. -/
theorem memLp_poly_mul_rotatedFockMultiplier (P : Polynomial ℂ) (θ a δ : ℝ)
    (lam0 : ℝ × ℝ) (sgn : Bool) :
    MemLp (fun z : ℂ ↦ P.eval z * rotatedFockMultiplier θ a δ lam0 sgn z) 2
      (Complex.gaussianPlanarMeasure Real.pi) := by
  let c : ℂ := (Real.pi : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) / (a : ℂ)
  let d : ℂ := -(c * ((lam0.1 : ℂ) - (lam0.2 : ℂ) * Complex.I))
  let α : ℂ := (if sgn then 1 else -1) * Complex.I * (δ : ℂ)
  have hfun : (fun z : ℂ ↦ P.eval z * rotatedFockMultiplier θ a δ lam0 sgn z) =
      fun z : ℂ ↦ P.eval z + α * (P.eval z * Complex.exp (c * z + d)) := by
    ext z
    simp only [rotatedFockMultiplier_apply, α, c, d]
    have hexp : (Real.pi : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) / (a : ℂ) *
          (z - ((lam0.1 : ℂ) - (lam0.2 : ℂ) * Complex.I)) =
        (Real.pi : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) / (a : ℂ) * z +
          -((Real.pi : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) / (a : ℂ) *
            ((lam0.1 : ℂ) - (lam0.2 : ℂ) * Complex.I)) := by ring
    rw [hexp]
    ring
  rw [hfun]
  exact (memLp_poly_gaussianPlanarMeasure P).add
    ((memLp_poly_mul_cexp_gaussianPlanarMeasure P c d).const_mul α)

/-- Perturbed polynomial element `P · H^±_δ ∈ BargmannFockSpace π`
(`final.tex:340` of `arXiv:2307.03940v1`). -/
def polyFockPerturb (P : Polynomial ℂ) (θ a δ : ℝ) (lam0 : ℝ × ℝ) (sgn : Bool) :
    Complex.BargmannFockSpace Real.pi :=
  Complex.BargmannFockSpace.ofEntire
    (differentiable_poly_mul_rotatedFockMultiplier P θ a δ lam0 sgn)
    (memLp_poly_mul_rotatedFockMultiplier P θ a δ lam0 sgn)

/-- Definitional unfolding of `polyFockPerturb`. -/
theorem polyFockPerturb_def (P : Polynomial ℂ) (θ a δ : ℝ) (lam0 : ℝ × ℝ) (sgn : Bool) :
    polyFockPerturb P θ a δ lam0 sgn =
      Complex.BargmannFockSpace.ofEntire
        (differentiable_poly_mul_rotatedFockMultiplier P θ a δ lam0 sgn)
        (memLp_poly_mul_rotatedFockMultiplier P θ a δ lam0 sgn) := by rfl

/-- Pointwise evaluation of `polyFockPerturb`. -/
@[simp]
theorem polyFockPerturb_apply (P : Polynomial ℂ) (θ a δ : ℝ) (lam0 : ℝ × ℝ) (sgn : Bool)
    (z : ℂ) :
    polyFockPerturb P θ a δ lam0 sgn z =
      P.eval z * rotatedFockMultiplier θ a δ lam0 sgn z :=
  Complex.BargmannFockSpace.ofEntire_apply _ _ z

/-- Time-domain signal `g^±_δ = \mathcal{B}^{-1}(P · H^±_δ) ∈ L²(ℝ)`
(`final.tex:340` of `arXiv:2307.03940v1`). -/
def polyPerturbedSignal (P : Polynomial ℂ) (θ a δ : ℝ) (lam0 : ℝ × ℝ) (sgn : Bool) :
    Lp ℂ 2 (volume : Measure ℝ) :=
  bargmannTransform.symm (polyFockPerturb P θ a δ lam0 sgn)

/-- Definitional unfolding of `polyPerturbedSignal`. -/
theorem polyPerturbedSignal_def (P : Polynomial ℂ) (θ a δ : ℝ) (lam0 : ℝ × ℝ) (sgn : Bool) :
    polyPerturbedSignal P θ a δ lam0 sgn =
      bargmannTransform.symm (polyFockPerturb P θ a δ lam0 sgn) := by rfl

/-- Bargmann transform of `polyPerturbedSignal` recovers `polyFockPerturb`. -/
@[simp]
theorem bargmannTransform_polyPerturbedSignal (P : Polynomial ℂ) (θ a δ : ℝ) (lam0 : ℝ × ℝ)
    (sgn : Bool) :
    bargmannTransform (polyPerturbedSignal P θ a δ lam0 sgn) =
      polyFockPerturb P θ a δ lam0 sgn :=
  bargmannTransform.apply_symm_apply _

/-- Equal Gabor magnitudes of `polyPerturbedSignal ... true` and `polyPerturbedSignal ... false`
on `parallelLinesSet θ a lam0` (`final.tex:340, 377` of `arXiv:2307.03940v1`). -/
theorem norm_gaborTransform_polyPerturbedSignal_eq (P : Polynomial ℂ) {θ a δ : ℝ} (ha : 0 < a)
    (lam0 : ℝ × ℝ) {p : ℝ × ℝ} (hp : p ∈ parallelLinesSet θ a lam0) :
    ‖gaborTransform (polyPerturbedSignal P θ a δ lam0 true) p.1 p.2‖ =
      ‖gaborTransform (polyPerturbedSignal P θ a δ lam0 false) p.1 p.2‖ := by
  rw [norm_gaborTransform_eq_norm_bargmannTransform, norm_gaborTransform_eq_norm_bargmannTransform,
    bargmannTransform_polyPerturbedSignal, bargmannTransform_polyPerturbedSignal,
    polyFockPerturb_apply, polyFockPerturb_apply, norm_mul, norm_mul,
    norm_rotatedFockMultiplier_eq_on_parallelLinesSet ha.ne' lam0 hp]

/-- Non-phase-equivalence of `polyPerturbedSignal ... true` and `polyPerturbedSignal ... false`
whenever `P ≠ 0`, `0 < a`, and `δ ≠ 0`, proved via the infinitely many zeros of `H^+_δ` and
finitely many roots of `P` (`final.tex:340` of `arXiv:2307.03940v1`). -/
theorem not_phaseEquiv_polyPerturbedSignal {P : Polynomial ℂ} (hP : P ≠ 0) {θ a δ : ℝ}
    (ha : 0 < a) (hδ : δ ≠ 0) (lam0 : ℝ × ℝ) :
    ¬ PhaseEquiv (polyPerturbedSignal P θ a δ lam0 true)
      (polyPerturbedSignal P θ a δ lam0 false) := by
  intro hpeq
  rcases (bargmann_phaseEquiv_iff _ _).mp hpeq with ⟨α, hα⟩
  rw [bargmannTransform_polyPerturbedSignal, bargmannTransform_polyPerturbedSignal] at hα
  let c : ℂ := (Real.pi : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) / (a : ℂ)
  let w0 : ℂ := (lam0.1 : ℂ) - (lam0.2 : ℂ) * Complex.I
  let s : ℂ := if 0 < δ then 1 else -1
  have hc : c ≠ 0 := by
    dsimp only [c]
    exact div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
      (Complex.exp_ne_zero _)) (Complex.ofReal_ne_zero.mpr ha.ne')
  obtain ⟨r, habs_pos, hδ_cases⟩ : ∃ r : ℝ, 0 < r ∧ (δ = r ∨ δ = -r) := by
    rcases lt_trichotomy δ 0 with hneg | rfl | hpos
    · exact ⟨-δ, neg_pos.mpr hneg, Or.inr (neg_neg δ).symm⟩
    · exact absurd rfl hδ
    · exact ⟨δ, hpos, Or.inl rfl⟩
  have habsC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr habs_pos.ne'
  have hs_sq : s ^ 2 = 1 := by
    dsimp only [s]; split_ifs <;> norm_num
  have hδ_decomp : (δ : ℂ) = s * (r : ℂ) := by
    dsimp only [s]
    split_ifs with hpos
    · rw [hδ_cases.resolve_right (by linarith), one_mul]
    · rw [hδ_cases.resolve_left (by linarith), Complex.ofReal_neg]; ring
  have hexp_sI : Complex.exp (s * (Real.pi / 2 : ℂ) * Complex.I) = s * Complex.I := by
    dsimp only [s]
    split_ifs
    · simp [Complex.exp_pi_div_two_mul_I]
    · rw [show (-1 : ℂ) * (Real.pi / 2 : ℂ) * Complex.I =
        -((Real.pi / 2 : ℂ) * Complex.I) by ring, Complex.exp_neg,
        Complex.exp_pi_div_two_mul_I, Complex.inv_I]
      ring
  let zseq : ℕ → ℂ := fun k ↦
    w0 + ((-(Real.log r : ℂ) +
      (s * (Real.pi / 2 : ℂ) + 2 * (Real.pi : ℂ) * (k : ℂ)) * Complex.I) / c)
  have hzseq_inj : Function.Injective zseq := by
    intro k₁ k₂ hzk
    dsimp only [zseq] at hzk
    have h1 := add_left_cancel hzk
    have h2 := div_left_inj₀ hc |>.mp h1
    have h3 : (2 * (Real.pi : ℂ) * (k₁ : ℂ)) * Complex.I =
        (2 * (Real.pi : ℂ) * (k₂ : ℂ)) * Complex.I := by
      linear_combination h2
    have hpi2I : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
        Complex.I_ne_zero
    have hkC : (k₁ : ℂ) = (k₂ : ℂ) := by
      apply mul_left_cancel₀ hpi2I
      linear_combination h3
    exact Nat.cast_injective hkC
  have hmul_val : ∀ k : ℕ,
      (δ : ℂ) * Complex.exp ((Real.pi : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) / (a : ℂ) *
        (zseq k - ((lam0.1 : ℂ) - (lam0.2 : ℂ) * Complex.I))) = Complex.I := fun k ↦ by
    change (δ : ℂ) * Complex.exp (c * (zseq k - w0)) = Complex.I
    have harg : c * (zseq k - w0) =
        -(Real.log r : ℂ) + s * (Real.pi / 2 : ℂ) * Complex.I +
          (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      dsimp only [zseq]
      rw [add_sub_cancel_left, mul_div_cancel₀ _ hc]
      ring
    have hlog : Complex.exp (-(Real.log r : ℂ)) = (r : ℂ)⁻¹ := by
      rw [Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log habs_pos]
    rw [harg, Complex.exp_add, Complex.exp_add, hlog, hexp_sI,
      Complex.exp_nat_mul_two_pi_mul_I, mul_one, hδ_decomp]
    calc (s * (r : ℂ)) * ((r : ℂ)⁻¹ * (s * Complex.I))
        = s ^ 2 * ((r : ℂ) * (r : ℂ)⁻¹) * Complex.I := by ring
      _ = Complex.I := by rw [hs_sq, mul_inv_cancel₀ habsC, one_mul, one_mul]
  have hnot_all_zero : ∃ k : ℕ, P.eval (zseq k) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.range (P.natDegree + 1)).image zseq ⊆ P.roots.toFinset := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨k, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP]
      exact hall k
    have hcard1 : ((Finset.range (P.natDegree + 1)).image zseq).card = P.natDegree + 1 := by
      rw [Finset.card_image_of_injective _ hzseq_inj, Finset.card_range]
    have hcard2 : P.roots.toFinset.card ≤ P.natDegree :=
      (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P)
    have hle := Finset.card_le_card hsub
    omega
  rcases hnot_all_zero with ⟨k, hPk⟩
  have heval := congrFun (congrArg (fun F : Complex.BargmannFockSpace Real.pi ↦ (F : ℂ → ℂ)) hα)
    (zseq k)
  simp only [polyFockPerturb_apply, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul,
    rotatedFockMultiplier_apply, ↓reduceIte, Bool.false_eq_true, mul_assoc] at heval
  rw [hmul_val k] at heval
  have hlhs : P.eval (zseq k) * (1 + 1 * (Complex.I * Complex.I)) = 0 := by
    linear_combination P.eval (zseq k) * Complex.I_sq
  have hrhs : Complex.exp (Complex.I * (α : ℂ)) *
      (P.eval (zseq k) * (1 + -1 * (Complex.I * Complex.I))) ≠ 0 := by
    have htwo : (1 : ℂ) + -1 * (Complex.I * Complex.I) = 2 := by
      linear_combination -Complex.I_sq
    rw [htwo]
    exact mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero hPk two_ne_zero)
  exact hrhs (heval.symm.trans hlhs)

/-- Entire function `z ↦ P.eval z * exp((π e^{i θ} / a)(z - \overline{λ_0}))`. -/
@[fun_prop]
theorem differentiable_poly_mul_rotExp (P : Polynomial ℂ) (θ a : ℝ) (lam0 : ℝ × ℝ) :
    Differentiable ℂ (fun z : ℂ ↦ P.eval z *
      Complex.exp ((Real.pi : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) / (a : ℂ) *
        (z - ((lam0.1 : ℂ) - (lam0.2 : ℂ) * Complex.I)))) := by
  fun_prop

/-- `z ↦ P.eval z * exp((π e^{i θ} / a)(z - \overline{λ_0}))` belongs to
`L²(ℂ, gaussianPlanarMeasure π)`. -/
theorem memLp_poly_mul_rotExp (P : Polynomial ℂ) (θ a : ℝ) (lam0 : ℝ × ℝ) :
    MemLp (fun z : ℂ ↦ P.eval z *
      Complex.exp ((Real.pi : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) / (a : ℂ) *
        (z - ((lam0.1 : ℂ) - (lam0.2 : ℂ) * Complex.I))))
      2 (Complex.gaussianPlanarMeasure Real.pi) := by
  let c : ℂ := (Real.pi : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) / (a : ℂ)
  let d : ℂ := -(c * ((lam0.1 : ℂ) - (lam0.2 : ℂ) * Complex.I))
  have hfun : (fun z : ℂ ↦ P.eval z *
        Complex.exp ((Real.pi : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) / (a : ℂ) *
          (z - ((lam0.1 : ℂ) - (lam0.2 : ℂ) * Complex.I)))) =
      fun z : ℂ ↦ P.eval z * Complex.exp (c * z + d) := by
    ext z; dsimp only [c, d]; congr 2; ring
  rw [hfun]
  exact memLp_poly_mul_cexp_gaussianPlanarMeasure P c d

/-- Fock-norm perturbation bound (`final.tex:342` of `arXiv:2307.03940v1`):
`‖P · H^±_δ - P‖_F = |δ| ‖z ↦ P(z) exp((π e^{i θ} / a)(z - \overline{λ_0}))‖_F`. -/
theorem norm_polyFockPerturb_sub_zero (P : Polynomial ℂ) (θ a δ : ℝ) (lam0 : ℝ × ℝ)
    (sgn : Bool) :
    ‖polyFockPerturb P θ a δ lam0 sgn - polyFockPerturb P θ a 0 lam0 sgn‖ =
      |δ| * ‖Complex.BargmannFockSpace.ofEntire
        (differentiable_poly_mul_rotExp P θ a lam0)
        (memLp_poly_mul_rotExp P θ a lam0)‖ := by
  let α : ℂ := (if sgn then 1 else -1) * Complex.I * (δ : ℂ)
  have hdiff : polyFockPerturb P θ a δ lam0 sgn - polyFockPerturb P θ a 0 lam0 sgn =
      α • Complex.BargmannFockSpace.ofEntire
        (differentiable_poly_mul_rotExp P θ a lam0)
        (memLp_poly_mul_rotExp P θ a lam0) := by
    ext z
    simp only [RKHS.coe_sub, RKHS.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      polyFockPerturb_apply, Complex.BargmannFockSpace.ofEntire_apply, rotatedFockMultiplier_apply,
      Complex.ofReal_zero, mul_zero, zero_mul, add_zero, α]
    ring
  have hnorm_α : ‖α‖ = |δ| := by
    dsimp only [α]
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have hsgn : ‖(if sgn then (1 : ℂ) else -1)‖ = 1 := by cases sgn <;> simp
    rw [hsgn, one_mul]
  rw [hdiff, norm_smul, hnorm_α]

/-! ### Theorems 3.1, 3.3, Remark 3.2, and Example 3.4 -/

/-- Density of `counterexampleSet (parallelLinesSet θ a lam0)` in `L²(ℝ)` for every `θ : ℝ`,
`a > 0`, and `lam0 : ℝ × ℝ` (`Section 3` of `arXiv:2307.03940v1`). -/
theorem dense_counterexampleSet_parallelLinesSet (θ : ℝ) {a : ℝ} (ha : 0 < a) (lam0 : ℝ × ℝ) :
    Dense (counterexampleSet (parallelLinesSet θ a lam0)) := by
  rw [Metric.dense_iff]
  intro f ε hε
  rcases exists_nonzero_poly_dist_lt (bargmannTransform f) (half_pos hε) with ⟨P, hP, hP_dist⟩
  have hP0 : polyFockPerturb P θ a 0 lam0 true =
      Complex.BargmannFockSpace.ofEntire (differentiable_poly_eval P)
        (memLp_poly_gaussianPlanarMeasure P) := by
    ext z
    simp [polyFockPerturb_apply, rotatedFockMultiplier_apply,
      Complex.BargmannFockSpace.ofEntire_apply]
  let R : ℝ := ‖Complex.BargmannFockSpace.ofEntire
    (differentiable_poly_mul_rotExp P θ a lam0) (memLp_poly_mul_rotExp P θ a lam0)‖
  let δ : ℝ := (ε / 2) / (R + 1)
  have hR_nonneg : 0 ≤ R := norm_nonneg _
  have hδ_pos : 0 < δ := div_pos (half_pos hε) (by linarith)
  refine ⟨polyPerturbedSignal P θ a δ lam0 true, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm, ← bargmannTransform.norm_map, map_sub,
      bargmannTransform_polyPerturbedSignal]
    have hpert_lt : ‖polyFockPerturb P θ a δ lam0 true - polyFockPerturb P θ a 0 lam0 true‖ <
        ε / 2 := by
      rw [norm_polyFockPerturb_sub_zero, abs_of_pos hδ_pos]
      change δ * R < ε / 2
      dsimp only [δ]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
      nlinarith
    calc ‖polyFockPerturb P θ a δ lam0 true - bargmannTransform f‖
        ≤ ‖polyFockPerturb P θ a δ lam0 true - polyFockPerturb P θ a 0 lam0 true‖ +
            ‖polyFockPerturb P θ a 0 lam0 true - bargmannTransform f‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = ‖polyFockPerturb P θ a δ lam0 true - polyFockPerturb P θ a 0 lam0 true‖ +
            ‖bargmannTransform f - polyFockPerturb P θ a 0 lam0 true‖ := by
          rw [norm_sub_rev (polyFockPerturb P θ a 0 lam0 true)]
      _ < ε / 2 + ε / 2 := by rw [hP0] at hpert_lt ⊢; linarith
      _ = ε := add_halves ε
  · rw [mem_counterexampleSet_iff]
    exact ⟨polyPerturbedSignal P θ a δ lam0 false,
      fun p hp ↦ norm_gaborTransform_polyPerturbedSignal_eq P ha lam0 hp,
      not_phaseEquiv_polyPerturbedSignal hP ha hδ_pos.ne' lam0⟩

/-- Theorem 3.1 (`\label{thm:main_proof}`, `final.tex:323` of `arXiv:2307.03940v1`):
for `a > 0`, `counterexampleSet (parallelLinesSet 0 a (0, 0))` is dense in `L²(ℝ)`. -/
theorem dense_counterexampleSet_horizontalLines {a : ℝ} (ha : 0 < a) :
    Dense (counterexampleSet (parallelLinesSet 0 a (0, 0))) :=
  dense_counterexampleSet_parallelLinesSet 0 ha (0, 0)

/-- Equivalence between `parallelLinesSet 0 a (0, 0)` and `{p : ℝ × ℝ | ∃ k : ℤ, p.2 = a * k}`. -/
theorem parallelLinesSet_zero_zero (a : ℝ) :
    parallelLinesSet 0 a (0, 0) = {p : ℝ × ℝ | ∃ k : ℤ, p.2 = a * (k : ℝ)} := by
  ext ⟨x, y⟩
  simp only [mem_parallelLinesSet_iff, rot2D_apply, Real.cos_zero, Real.sin_zero, one_mul,
    zero_mul, sub_zero, zero_add, add_zero, mem_ofPred_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨_, k, _, rfl⟩; exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩; exact ⟨x, k, rfl, rfl⟩

/-- Coordinate form of Theorem 3.1 (`\label{thm:main_proof}`):
`counterexampleSet {p : ℝ × ℝ | ∃ k : ℤ, p.2 = a * k}` is dense in `L²(ℝ)` for `a > 0`. -/
theorem dense_counterexampleSet_horizontalLines_set {a : ℝ} (ha : 0 < a) :
    Dense (counterexampleSet {p : ℝ × ℝ | ∃ k : ℤ, p.2 = a * (k : ℝ)}) := by
  rw [← parallelLinesSet_zero_zero]
  exact dense_counterexampleSet_horizontalLines ha

private lemma not_phaseEquiv_fock_mul_fockMultiplier
    {F : Complex.BargmannFockSpace Real.pi} (hF : F ≠ 0) {a δ : ℝ} (ha : 0 < a) (hδ : δ ≠ 0)
    (hm : MemLp (fun z : ℂ ↦ (F : ℂ → ℂ) z * Complex.exp ((Real.pi : ℂ) * z / (a : ℂ))) 2
      (Complex.gaussianPlanarMeasure Real.pi)) :
    let Fp : Complex.BargmannFockSpace Real.pi :=
      Complex.BargmannFockSpace.ofEntire (by fun_prop)
        (F.memLp.add (hm.const_mul (Complex.I * (δ : ℂ))))
    let Fm : Complex.BargmannFockSpace Real.pi :=
      Complex.BargmannFockSpace.ofEntire (by fun_prop)
        (F.memLp.add (hm.const_mul (-Complex.I * (δ : ℂ))))
    ¬ PhaseEquiv (bargmannTransform.symm Fp) (bargmannTransform.symm Fm) := by
  intro Fp Fm hpeq
  rcases (bargmann_phaseEquiv_iff _ _).mp hpeq with ⟨α, hα⟩
  rw [bargmannTransform.apply_symm_apply, bargmannTransform.apply_symm_apply] at hα
  have hw0 : ∃ w0 : ℂ, (F : ℂ → ℂ) w0 ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hF
    ext z
    simp [RKHS.coe_zero, hall z]
  rcases hw0 with ⟨w0, hw0⟩
  let c : ℂ := (Real.pi : ℂ) / (a : ℂ)
  let c0 : ℂ := Complex.exp (Complex.I * (α : ℂ))
  have hc : c ≠ 0 :=
    div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne') (Complex.ofReal_ne_zero.mpr ha.ne')
  have hδC : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ
  have hU_open : IsOpen {z : ℂ | (F : ℂ → ℂ) z ≠ 0} := isOpen_ne.preimage F.continuous
  have hU_nhds : {z : ℂ | (F : ℂ → ℂ) z ≠ 0} ∈ 𝓝 w0 := hU_open.mem_nhds hw0
  have heq_on_U : ∀ z ∈ {z : ℂ | (F : ℂ → ℂ) z ≠ 0},
      ((1 + c0) * Complex.I * (δ : ℂ)) * Complex.exp (c * z) = c0 - 1 := by
    intro z hz
    have hev := congrFun (congrArg (fun G : Complex.BargmannFockSpace Real.pi ↦ (G : ℂ → ℂ)) hα) z
    simp only [Fp, Fm, Complex.BargmannFockSpace.ofEntire_apply, RKHS.coe_smul, Pi.smul_apply,
      Pi.add_apply, smul_eq_mul] at hev
    have hcz : (Real.pi : ℂ) * z / (a : ℂ) = c * z := by
      dsimp only [c]; ring
    rw [hcz] at hev
    have hcancel : (F : ℂ → ℂ) z * (1 + Complex.I * (δ : ℂ) * Complex.exp (c * z)) =
        (F : ℂ → ℂ) z * (c0 * (1 - Complex.I * (δ : ℂ) * Complex.exp (c * z))) := by
      dsimp only [c0]
      linear_combination hev
    have hmult := mul_left_cancel₀ hz hcancel
    linear_combination hmult
  have hd_lhs : HasDerivAt
      (fun z : ℂ ↦ ((1 + c0) * Complex.I * (δ : ℂ)) * Complex.exp (c * z))
      (((1 + c0) * Complex.I * (δ : ℂ)) * (Complex.exp (c * w0) * c)) w0 := by
    have h1 : HasDerivAt (fun z : ℂ ↦ c * z) c w0 := by
      simpa using (hasDerivAt_id w0).const_mul c
    exact (h1.cexp).const_mul _
  have hd_rhs : HasDerivAt (fun _ : ℂ ↦ c0 - 1) 0 w0 := hasDerivAt_const w0 (c0 - 1)
  have hd_eq : HasDerivAt
      (fun z : ℂ ↦ ((1 + c0) * Complex.I * (δ : ℂ)) * Complex.exp (c * z)) 0 w0 :=
    hd_rhs.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem hU_nhds heq_on_U)
  have hderiv0 := hd_lhs.unique hd_eq
  have h1c0 : 1 + c0 = 0 := by
    rcases mul_eq_zero.mp hderiv0 with hleft | hright
    · rcases mul_eq_zero.mp hleft with hleft2 | hδ0
      · rcases mul_eq_zero.mp hleft2 with hsum | hI
        · exact hsum
        · exact absurd hI Complex.I_ne_zero
      · exact absurd hδ0 hδC
    · rcases mul_eq_zero.mp hright with hexp0 | hc0
      · exact absurd hexp0 (Complex.exp_ne_zero _)
      · exact absurd hc0 hc
  have hw0_eq := heq_on_U w0 hw0
  rw [h1c0, zero_mul, zero_mul, zero_mul] at hw0_eq
  have hc0_one : c0 = 1 := by linear_combination -hw0_eq
  rw [hc0_one] at h1c0
  norm_num at h1c0

/-- Remark 3.2 (`\label{rem:interesting_examples}`, `final.tex:356--369` of `arXiv:2307.03940v1`):
whenever `f ≠ 0` has `z ↦ \mathcal{B} f(z) e^{\pi z / a} \in L^2(\mathbb{C}, \mu_\pi)`, for all
sufficiently small `δ > 0`, `g^+_δ := \mathcal{B}^{-1}(\mathcal{B} f \cdot H^+_δ)` lies in
`counterexampleSet (parallelLinesSet 0 a (0, 0))` and satisfies `dist f g^+_δ < ε`. -/
theorem exists_counterexample_perturb_of_memLp
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : f ≠ 0) {a : ℝ} (ha : 0 < a)
    (hm : MemLp (fun z : ℂ ↦ (bargmannTransform f : ℂ → ℂ) z *
      Complex.exp ((Real.pi : ℂ) * z / (a : ℂ))) 2 (Complex.gaussianPlanarMeasure Real.pi))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      bargmannTransform.symm (Complex.BargmannFockSpace.ofEntire (by fun_prop)
        ((bargmannTransform f).memLp.add (hm.const_mul (Complex.I * (δ : ℂ))))) ∈
          counterexampleSet (parallelLinesSet 0 a (0, 0)) ∧
        dist f (bargmannTransform.symm (Complex.BargmannFockSpace.ofEntire (by fun_prop)
          ((bargmannTransform f).memLp.add (hm.const_mul (Complex.I * (δ : ℂ)))))) < ε := by
  let E : Complex.BargmannFockSpace Real.pi :=
    Complex.BargmannFockSpace.ofEntire (by fun_prop) hm
  let R : ℝ := ‖E‖
  have hR_nonneg : 0 ≤ R := norm_nonneg _
  refine ⟨ε / (R + 1), div_pos hε (by linarith), fun δ hδ_pos hδ_lt ↦ ?_⟩
  let Fp : Complex.BargmannFockSpace Real.pi :=
    Complex.BargmannFockSpace.ofEntire (by fun_prop)
      ((bargmannTransform f).memLp.add (hm.const_mul (Complex.I * (δ : ℂ))))
  let Fm : Complex.BargmannFockSpace Real.pi :=
    Complex.BargmannFockSpace.ofEntire (by fun_prop)
      ((bargmannTransform f).memLp.add (hm.const_mul (-Complex.I * (δ : ℂ))))
  have hBf : bargmannTransform f ≠ 0 := by
    intro h0
    exact hf (bargmannTransform.injective (by simpa using h0))
  refine ⟨?_, ?_⟩
  · rw [mem_counterexampleSet_iff]
    refine ⟨bargmannTransform.symm Fm, fun p hp ↦ ?_,
      not_phaseEquiv_fock_mul_fockMultiplier hBf ha hδ_pos.ne' hm⟩
    rw [norm_gaborTransform_eq_norm_bargmannTransform,
      norm_gaborTransform_eq_norm_bargmannTransform,
      bargmannTransform.apply_symm_apply, bargmannTransform.apply_symm_apply]
    let z : ℂ := (p.1 : ℂ) - (p.2 : ℂ) * Complex.I
    have hFp_val : (Fp : ℂ → ℂ) z =
        (bargmannTransform f : ℂ → ℂ) z * fockMultiplier a δ true z := by
      simp only [Fp, Complex.BargmannFockSpace.ofEntire_apply, Pi.add_apply, fockMultiplier_apply,
        ↓reduceIte]
      ring
    have hFm_val : (Fm : ℂ → ℂ) z =
        (bargmannTransform f : ℂ → ℂ) z * fockMultiplier a δ false z := by
      simp only [Fm, Complex.BargmannFockSpace.ofEntire_apply, Pi.add_apply, fockMultiplier_apply,
        Bool.false_eq_true, ite_false]
      ring
    change ‖(Fp : ℂ → ℂ) z‖ * Real.exp (-(Real.pi / 2) * (p.1 ^ 2 + p.2 ^ 2)) =
      ‖(Fm : ℂ → ℂ) z‖ * Real.exp (-(Real.pi / 2) * (p.1 ^ 2 + p.2 ^ 2))
    rw [hFp_val, hFm_val, norm_mul, norm_mul,
      norm_fockMultiplier_eq_on_horizontalLines ha.ne' hp]
  · rw [dist_eq_norm, ← bargmannTransform.norm_map, map_sub, bargmannTransform.apply_symm_apply]
    have hsub : bargmannTransform f - Fp = (-(Complex.I * (δ : ℂ))) • E := by
      ext z
      simp only [Fp, E, RKHS.coe_sub, RKHS.coe_smul, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
        smul_eq_mul, Complex.BargmannFockSpace.ofEntire_apply]
      ring
    rw [hsub, norm_smul, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hδ_pos.le]
    change δ * R < ε
    rw [lt_div_iff₀ (by linarith)] at hδ_lt
    nlinarith

/-- Theorem 3.3, part 1 (`\label{thm:main}`, `final.tex:381` of `arXiv:2307.03940v1`):
for any set `Λ` of equidistant parallel lines in `ℝ²`, `counterexampleSet Λ` is dense in `L²(ℝ)`. -/
theorem dense_counterexampleSet_parallelLines {Λ : Set (ℝ × ℝ)}
    (hΛ : IsEquidistantParallelLines Λ) :
    Dense (counterexampleSet Λ) := by
  rw [isEquidistantParallelLines_iff] at hΛ
  rcases hΛ with ⟨θ, a, lam0, ha, rfl⟩
  exact dense_counterexampleSet_parallelLinesSet θ ha lam0

/-- Theorem 3.3, part 2 (`\label{thm:main}`, `final.tex:381` of `arXiv:2307.03940v1`):
for any lattice `Λ` in `ℝ²`, `counterexampleSet Λ` is dense in `L²(ℝ)`. -/
theorem dense_counterexampleSet_lattice {Λ : Set (ℝ × ℝ)} (hΛ : IsLattice2D Λ) :
    Dense (counterexampleSet Λ) := by
  rcases hΛ.subset_parallelLines with ⟨θ, a, ha, hsub⟩
  exact (dense_counterexampleSet_parallelLinesSet θ ha (0, 0)).mono (counterexampleSet_anti hsub)

/-- Theorem 3.3 (`\label{thm:main}`, `final.tex:381` of `arXiv:2307.03940v1`):
if `Λ ⊂ ℝ²` is a set of equidistant parallel lines or a lattice, then `counterexampleSet Λ` is
dense in `L²(ℝ)`. -/
theorem dense_counterexampleSet {Λ : Set (ℝ × ℝ)}
    (hΛ : IsEquidistantParallelLines Λ ∨ IsLattice2D Λ) :
    Dense (counterexampleSet Λ) := by
  rcases hΛ with hpar | hlat
  · exact dense_counterexampleSet_parallelLines hpar
  · exact dense_counterexampleSet_lattice hlat

end Papers.arxiv_2307_03940
