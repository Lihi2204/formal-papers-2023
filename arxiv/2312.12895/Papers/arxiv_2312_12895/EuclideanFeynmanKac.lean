module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georg Junker, "On the Path Integral
   Formulation of Wigner-Dunkl Quantum Mechanics", arXiv:2312.12895,
   https://arxiv.org/abs/2312.12895, DOI: https://doi.org/10.1088/1751-8121/ad213d. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_12895.DunklHeatProcess
public import Papers.arxiv_2312_12895.DunklFeynmanKac
public import Papers.arxiv_2312_12895.DunklHarmonicPropagator
public import Papers.arxiv_2312_12895.BesselHarmonicOscillator

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Euclidean Dunkl Harmonic Oscillator Kernel, PDE, and Path Integral

Formalization of the Wick-rotated Euclidean Wigner–Dunkl harmonic oscillator kernel
(`\\eqref{FKHO}`), its Dunkl-to-Bessel decomposition, semigroup composition, Euclidean PDE, exact
discrete-time convergence, continuous-path Bessel expectation reduction for half-integer
parameters, and the exponent counterexample for `\\eqref{FKHO}` in Georg Junker, *"On the Path
Integral Formulation of Wigner-Dunkl Quantum Mechanics"* (`arXiv:2312.12895v1`), under standard
Lean axioms.

Unnumbered Section 1 completeness/orthogonality equations (`\\eqref{unitop&ortho}` and
`\\eqref{BesselOrth}`) are formalized via Plancherel/Parseval unitarity in `DunklTransform.lean`;
time-sliced Feynman path-integral representations (`\\eqref{KfreeE}`, `\\eqref{KPI2}`,
`\\eqref{PIformal}`) are formalized in `DunklFreePropagator.lean` and `FeynmanPathIntegral.lean`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ComplexConjugate ENNReal NNReal ProbabilityTheory Real

namespace Papers.arxiv_2312_12895

/-! ### 3. Euclidean Dunkl Harmonic Oscillator Kernel, PDE, Convergence, and Erratum #7
(`\eqref{FKHO}`) -/

/-- Euclidean Wigner–Dunkl harmonic oscillator kernel `⟨x | exp(τ(L^{(ν)} - ω^2 x^2 / 2)) | y⟩`
(`\eqref{FKHO}`, with corrected exponent `-(ω / 2) (x^2 + y^2) coth (ω τ)`). -/
def dunklEuclideanHOKernel (ν ω τ x y : ℝ) : ℝ :=
  if 0 < ω ∧ 0 < τ then
    (dunklNormConst ν)⁻¹ * (ω / Real.sinh (ω * τ)) ^ (ν + 1 / 2) *
      Real.exp (-(ω / 2) * (x ^ 2 + y ^ 2) * Real.coth (ω * τ)) *
      (dunklKernel ν ((ω * x * y / Real.sinh (ω * τ) : ℝ) : ℂ)).re
  else 0

/-- Definitional unfolding of `dunklEuclideanHOKernel`. -/
theorem dunklEuclideanHOKernel_def (ν ω τ x y : ℝ) :
    dunklEuclideanHOKernel ν ω τ x y =
      if 0 < ω ∧ 0 < τ then
        (dunklNormConst ν)⁻¹ * (ω / Real.sinh (ω * τ)) ^ (ν + 1 / 2) *
          Real.exp (-(ω / 2) * (x ^ 2 + y ^ 2) * Real.coth (ω * τ)) *
          (dunklKernel ν ((ω * x * y / Real.sinh (ω * τ) : ℝ) : ℂ)).re
      else 0 := by rfl

/-- Symmetry of `dunklEuclideanHOKernel` in `x` and `y`. -/
theorem dunklEuclideanHOKernel_comm (ν ω τ x y : ℝ) :
    dunklEuclideanHOKernel ν ω τ x y = dunklEuclideanHOKernel ν ω τ y x := by
  simp only [dunklEuclideanHOKernel_def, add_comm (x ^ 2) (y ^ 2), mul_assoc, mul_comm x y]

/-- Reflection invariance `d^{HO}(-x, -y) = d^{HO}(x, y)`. -/
theorem dunklEuclideanHOKernel_neg_neg (ν ω τ x y : ℝ) :
    dunklEuclideanHOKernel ν ω τ (-x) (-y) = dunklEuclideanHOKernel ν ω τ x y := by
  simp only [dunklEuclideanHOKernel_def, neg_sq, mul_neg, neg_mul, neg_neg]

/-- Representation of `dunklEuclideanHOKernel` as a Gaussian gauge factor times
`dunklHeatKernel ν (sinh (ω τ) / ω) x y`. -/
theorem dunklEuclideanHOKernel_eq_rescaled_heat (ν : ℝ) {ω τ : ℝ} (hω : 0 < ω) (hτ : 0 < τ)
    (x y : ℝ) :
    dunklEuclideanHOKernel ν ω τ x y =
      Real.exp (-((Real.cosh (ω * τ) - 1) / (2 * (Real.sinh (ω * τ) / ω))) * (x ^ 2 + y ^ 2)) *
        dunklHeatKernel ν (Real.sinh (ω * τ) / ω) x y := by
  have hs : 0 < Real.sinh (ω * τ) := Real.sinh_pos_iff.mpr (mul_pos hω hτ)
  have hu : 0 < Real.sinh (ω * τ) / ω := div_pos hs hω
  rw [dunklEuclideanHOKernel_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hω, hτ⟩ h,
    dunklHeatKernel_def, ite_eq_left_iff.mpr fun h ↦ absurd hu h, Real.coth_def,
    show (dunklNormConst ν * (Real.sinh (ω * τ) / ω) ^ (ν + 1 / 2))⁻¹ =
      (dunklNormConst ν)⁻¹ * (ω / Real.sinh (ω * τ)) ^ (ν + 1 / 2) by
      rw [mul_inv, ← Real.inv_rpow hu.le, inv_div],
    show x * y / (Real.sinh (ω * τ) / ω) = ω * x * y / Real.sinh (ω * τ) by
      field_simp [hω.ne', hs.ne']]
  have hexp : Real.exp (-((Real.cosh (ω * τ) - 1) / (2 * (Real.sinh (ω * τ) / ω))) *
        (x ^ 2 + y ^ 2)) * Real.exp (-(x ^ 2 + y ^ 2) / (2 * (Real.sinh (ω * τ) / ω))) =
      Real.exp (-(ω / 2) * (x ^ 2 + y ^ 2) * (Real.cosh (ω * τ) / Real.sinh (ω * τ))) := by
    rw [← Real.exp_add]; congr 1; field_simp [hω.ne', hs.ne']; ring
  linear_combination (dunklNormConst ν)⁻¹ * (ω / Real.sinh (ω * τ)) ^ (ν + 1 / 2) *
    (dunklKernel ν ((ω * x * y / Real.sinh (ω * τ) : ℝ) : ℂ)).re * hexp.symm

/-- **Dunkl-to-Bessel Euclidean harmonic oscillator decomposition (`\eqref{FKHO}` via
`\eqref{denstiyrelation}`)**: for `-1 / 2 < ν`, `0 < ω`, `0 < τ`, and all `x, y : ℝ`,
`dunklEuclideanHOKernel ν ω τ x y = besselHOKernel (ν - 1/2) ω τ |x| |y| + x * y *
besselHOKernel (ν + 1/2) ω τ |x| |y|`. -/
theorem dunklEuclideanHOKernel_eq_besselHOKernel {ν ω τ : ℝ} (hν : -1 / 2 < ν) (hω : 0 < ω)
    (hτ : 0 < τ) (x y : ℝ) :
    dunklEuclideanHOKernel ν ω τ x y =
      besselHOKernel (ν - 1 / 2) ω τ |x| |y| +
        x * y * besselHOKernel (ν + 1 / 2) ω τ |x| |y| := by
  have hu : 0 < Real.sinh (ω * τ) / ω := div_pos (Real.sinh_pos_iff.mpr (mul_pos hω hτ)) hω
  rw [dunklEuclideanHOKernel_eq_rescaled_heat ν hω hτ x y,
    dunklHeatKernel_eq_besselTransitionDensity hν hu x y]
  simp only [besselHOKernel_def, hω, hτ, and_self, ↓reduceIte, sq_abs]
  ring

/-- Strict positivity of `dunklEuclideanHOKernel` for `0 ≤ ν`, `0 < ω`, `0 < τ`, and all
`x, y : ℝ`. -/
theorem dunklEuclideanHOKernel_pos {ν ω τ : ℝ} (hν : 0 ≤ ν) (hω : 0 < ω) (hτ : 0 < τ)
    (x y : ℝ) : 0 < dunklEuclideanHOKernel ν ω τ x y := by
  rw [dunklEuclideanHOKernel_eq_rescaled_heat ν hω hτ x y]
  exact mul_pos (Real.exp_pos _)
    (dunklHeatKernel_pos hν (div_pos (Real.sinh_pos_iff.mpr (mul_pos hω hτ)) hω) x y)

/-- Analytic complex-time continuation of the real-time Wigner–Dunkl harmonic oscillator
propagator `K^{HO}(x, y; z)` (`\eqref{KHO}`). -/
def dunklHOComplexKernel (ν ħ ω : ℝ) (m z : ℂ) (x y : ℝ) : ℂ :=
  ((dunklNormConst ν)⁻¹ : ℂ) *
    (m * (ω : ℂ) / (Complex.I * (ħ : ℂ) * Complex.sin ((ω : ℂ) * z))) ^ ((ν + 1 / 2 : ℝ) : ℂ) *
    Complex.exp (Complex.I * m * (ω : ℂ) / (2 * (ħ : ℂ)) * ((x ^ 2 + y ^ 2 : ℝ) : ℂ) *
      (Complex.cos ((ω : ℂ) * z) / Complex.sin ((ω : ℂ) * z))) *
    dunklKernel ν (m * (ω : ℂ) * ((x * y : ℝ) : ℂ) /
      (Complex.I * (ħ : ℂ) * Complex.sin ((ω : ℂ) * z)))

/-- Real-time agreement of `dunklHOComplexKernel` with `dunklHOKernel` (`\eqref{KHO}`). -/
theorem dunklHOComplexKernel_ofReal (ν : ℝ) {ħ ω t : ℝ} (hħ : 0 < ħ) (hω : 0 < ω) (ht : 0 < t)
    (hsin : 0 < Real.sin (ω * t)) {m : ℂ} (hm : m ≠ 0) (x y : ℝ) :
    dunklHOComplexKernel ν ħ ω m (t : ℂ) x y = dunklHOKernel ν ħ ω t m x y := by
  rw [dunklHOComplexKernel, dunklHOKernel_def,
    ite_eq_left_iff.mpr fun h ↦ absurd ⟨hħ, hω, ht, hsin, hm⟩ h]
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_div]

/-- **Wick rotation identity (`\eqref{FKHO}` from `\eqref{KHO}`)**: evaluating
`dunklHOComplexKernel` at `ħ = 1, m = 1` and imaginary time `z = -i τ` (`τ = i t > 0`) yields
the Euclidean harmonic oscillator kernel `dunklEuclideanHOKernel ν ω τ x y`. -/
theorem dunklEuclideanHOKernel_eq_wick_dunklHOKernel {ν ω τ : ℝ} (hν : -1 / 2 < ν) (hω : 0 < ω)
    (hτ : 0 < τ) (x y : ℝ) :
    (dunklEuclideanHOKernel ν ω τ x y : ℂ) =
      dunklHOComplexKernel ν 1 ω 1 (-Complex.I * (τ : ℂ)) x y := by
  have hs : 0 < Real.sinh (ω * τ) := Real.sinh_pos_iff.mpr (mul_pos hω hτ)
  have hsC : (Real.sinh (ω * τ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hsin : Complex.sin ((ω : ℂ) * (-Complex.I * (τ : ℂ))) =
      -Complex.I * (Real.sinh (ω * τ) : ℂ) := by
    rw [show (ω : ℂ) * (-Complex.I * (τ : ℂ)) = -(((ω * τ : ℝ) : ℂ) * Complex.I) by
        push_cast; ring, Complex.sin_neg, Complex.sin_mul_I, Complex.ofReal_sinh]; ring
  have hcos : Complex.cos ((ω : ℂ) * (-Complex.I * (τ : ℂ))) = (Real.cosh (ω * τ) : ℂ) := by
    rw [show (ω : ℂ) * (-Complex.I * (τ : ℂ)) = -(((ω * τ : ℝ) : ℂ) * Complex.I) by
        push_cast; ring, Complex.cos_neg, Complex.cos_mul_I, Complex.ofReal_cosh]
  have hker : dunklKernel ν ((ω * x * y / Real.sinh (ω * τ) : ℝ) : ℂ) =
      (((dunklKernel ν ((ω * x * y / Real.sinh (ω * τ) : ℝ) : ℂ)).re : ℝ) : ℂ) :=
    Complex.ext rfl (by rw [Complex.ofReal_im]; exact dunklKernel_ofReal_im hν _)
  rw [dunklEuclideanHOKernel_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hω, hτ⟩ h,
    dunklHOComplexKernel, hsin, hcos]
  simp only [Complex.ofReal_one, one_mul, mul_one]
  rw [show (ω : ℂ) / (Complex.I * (-Complex.I * (Real.sinh (ω * τ) : ℂ))) =
      ((ω / Real.sinh (ω * τ) : ℝ) : ℂ) by
      push_cast; field_simp [Complex.I_ne_zero, hsC]; rw [Complex.I_sq]; ring,
    show Complex.I * (ω : ℂ) / 2 * ((x ^ 2 + y ^ 2 : ℝ) : ℂ) *
      ((Real.cosh (ω * τ) : ℂ) / (-Complex.I * (Real.sinh (ω * τ) : ℂ))) =
      ((-(ω / 2) * (x ^ 2 + y ^ 2) * Real.coth (ω * τ) : ℝ) : ℂ) by
      rw [Real.coth_def]; push_cast; field_simp [Complex.I_ne_zero, hsC],
    show (ω : ℂ) * ((x * y : ℝ) : ℂ) / (Complex.I * (-Complex.I * (Real.sinh (ω * τ) : ℂ))) =
      ((ω * x * y / Real.sinh (ω * τ) : ℝ) : ℂ) by
      push_cast; field_simp [Complex.I_ne_zero, hsC]; rw [Complex.I_sq]; ring,
    ← Complex.ofReal_cpow (div_pos hω hs).le, ← Complex.ofReal_exp]
  conv_rhs => rw [hker]
  push_cast; ring

/-- Undeformed (`ν = 0`) Euclidean harmonic oscillator kernel (Euclidean Mehler kernel). -/
theorem dunklEuclideanHOKernel_zero_order {ω τ : ℝ} (hω : 0 < ω) (hτ : 0 < τ) (x y : ℝ) :
    dunklEuclideanHOKernel 0 ω τ x y =
      Real.sqrt (ω / (2 * Real.pi * Real.sinh (ω * τ))) *
        Real.exp (-(ω / (2 * Real.sinh (ω * τ))) *
          ((x ^ 2 + y ^ 2) * Real.cosh (ω * τ) - 2 * x * y)) := by
  have hs : 0 < Real.sinh (ω * τ) := Real.sinh_pos_iff.mpr (mul_pos hω hτ)
  rw [dunklEuclideanHOKernel_eq_rescaled_heat 0 hω hτ x y,
    dunklHeatKernel_zero_order (div_pos hs hω) x y, mul_left_comm, ← Real.exp_add]
  congr 1
  · rw [← Real.sqrt_inv, show (2 * Real.pi * (Real.sinh (ω * τ) / ω))⁻¹ =
      ω / (2 * Real.pi * Real.sinh (ω * τ)) by field_simp [hω.ne', hs.ne', Real.pi_ne_zero]]
  · congr 1; field_simp [hω.ne', hs.ne']; ring

/-- Zero-frequency limit: `dunklEuclideanHOKernel ν ω τ x y → dunklHeatKernel ν τ x y` as
`ω → 0⁺`. -/
theorem tendsto_dunklEuclideanHOKernel_omega_zero {ν τ : ℝ} (hν : -1 / 2 < ν) (hτ : 0 < τ)
    (x y : ℝ) :
    Tendsto (fun ω : ℝ ↦ dunklEuclideanHOKernel ν ω τ x y) (𝓝[>] 0)
      (𝓝 (dunklHeatKernel ν τ x y)) := by
  have hsum := (tendsto_besselHOKernel_omega_zero (ν - 1 / 2) hτ |x| |y|).add
    ((tendsto_besselHOKernel_omega_zero (ν + 1 / 2) hτ |x| |y|).const_mul (x * y))
  rw [← dunklHeatKernel_eq_besselTransitionDensity hν hτ x y] at hsum
  exact hsum.congr' (eventually_nhdsWithin_of_forall fun ω (hω : 0 < ω) ↦
    (dunklEuclideanHOKernel_eq_besselHOKernel hν hω hτ x y).symm)

private lemma besselTransitionDensity_le_gauss_ho {α τ : ℝ} (hα : -1 < α) (hτ : 0 < τ) (R : ℝ) :
    ∃ K > 0, ∀ z ∈ Set.Icc (-R) R, ∀ y : ℝ,
      besselTransitionDensity α τ z y ≤ K * Real.exp (-y ^ 2 / (4 * τ)) := by
  obtain ⟨_, c₂, _, hc₂, hbd⟩ := Real.exists_besselI_bounds hα
  let C : ℝ := max (Real.Gamma (α + 1))⁻¹ (2 ^ (α + 1) * c₂)
  have hC : 0 < C := lt_max_of_lt_left (inv_pos.mpr (Real.Gamma_pos_of_pos (by linarith)))
  have hF_le (w : ℝ) (hw : 0 ≤ w) :
      (Complex.regularizedHGFun 0 {((α + 1 : ℝ) : ℂ)} (((w / 2) ^ 2 : ℝ) : ℂ)).re ≤
        C * Real.exp (3 / 2 * w) := by
    rcases hw.eq_or_lt with rfl | hw0
    · rw [show ((0 / 2 : ℝ) ^ 2 : ℝ) = 0 by norm_num, Complex.ofReal_zero,
        Complex.regularizedHGFun_zero_singleton_ofReal_zero_re, mul_zero, Real.exp_zero, mul_one]
      exact le_max_left (Real.Gamma (α + 1))⁻¹ (2 ^ (α + 1) * c₂)
    · have hw2 : 0 < w / 2 := half_pos hw0
      have hF_eq : (Complex.regularizedHGFun 0 {((α + 1 : ℝ) : ℂ)} (((w / 2) ^ 2 : ℝ) : ℂ)).re =
          (w / 2) ^ (-α) * Real.besselI α w := by
        rw [Real.besselI_eq_rpow_mul, ← mul_assoc, ← Real.rpow_add hw2, neg_add_cancel,
          Real.rpow_zero, one_mul]
      have h1w : (1 + w) ^ (-α - 1 / 2) ≤ 2 * Real.exp (w / 2) := by
        rcases le_or_gt (-α - 1 / 2) 0 with hexp | hexp
        · exact (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) hexp).trans
            (by linarith [Real.one_le_exp (by linarith : 0 ≤ w / 2)])
        · have hle1 := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 1 + w)
            (by linarith : -α - 1 / 2 ≤ 1)
          rw [Real.rpow_one] at hle1; linarith [Real.add_one_le_exp (w / 2)]
      have hpow_c : (w / 2) ^ (-α) * w ^ α = 2 ^ α := by
        rw [Real.div_rpow hw0.le zero_le_two, Real.rpow_neg hw0.le, Real.rpow_neg zero_le_two,
          div_inv_eq_mul, mul_right_comm, inv_mul_cancel₀ (Real.rpow_pos_of_pos hw0 _).ne',
          one_mul]
      rw [hF_eq]
      calc (w / 2) ^ (-α) * Real.besselI α w
          ≤ (w / 2) ^ (-α) * (c₂ * w ^ α * (1 + w) ^ (-α - 1 / 2) * Real.exp w) :=
            mul_le_mul_of_nonneg_left (hbd w hw0).2 (by positivity)
        _ = 2 ^ α * c₂ * (1 + w) ^ (-α - 1 / 2) * Real.exp w := by
            linear_combination c₂ * (1 + w) ^ (-α - 1 / 2) * Real.exp w * hpow_c
        _ ≤ 2 ^ α * c₂ * (2 * Real.exp (w / 2)) * Real.exp w := by gcongr
        _ = (2 ^ (α + 1) * c₂) * Real.exp (3 / 2 * w) := by
            rw [← mul_assoc (2 ^ α * c₂), mul_right_comm (2 ^ α) c₂ 2,
              ← Real.rpow_add_one two_ne_zero, mul_assoc, ← Real.exp_add,
              show w / 2 + w = 3 / 2 * w by ring]
        _ ≤ C * Real.exp (3 / 2 * w) := by gcongr; exact le_max_right _ _
  let K : ℝ := (2 * τ) ^ (-(α + 1)) * C * Real.exp (7 * R ^ 2 / (4 * τ))
  refine ⟨K, by positivity, fun z hz y ↦ ?_⟩
  have hF := hF_le (|z * y| / τ) (by positivity)
  rw [show (|z * y| / τ / 2) ^ 2 = (z * y / (2 * τ)) ^ 2 by rw [div_pow, div_pow, sq_abs]; ring]
    at hF
  have hz_sq : z ^ 2 ≤ R ^ 2 := by
    rw [← sq_abs z]; exact pow_le_pow_left₀ (abs_nonneg z) (abs_le.mpr hz) 2
  have hexp_le : Real.exp (-(z ^ 2 + y ^ 2) / (2 * τ)) * Real.exp (3 / 2 * (|z * y| / τ)) ≤
      Real.exp (7 * R ^ 2 / (4 * τ)) * Real.exp (-y ^ 2 / (4 * τ)) := by
    rw [← Real.exp_add, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hsq : 0 ≤ (|y| - 3 * |z|) ^ 2 / (4 * τ) := by positivity
    have hz_le : 7 * z ^ 2 / (4 * τ) ≤ 7 * R ^ 2 / (4 * τ) := by gcongr
    have halg : -(z ^ 2 + y ^ 2) / (2 * τ) + 3 / 2 * (|z * y| / τ) =
        7 * z ^ 2 / (4 * τ) + -y ^ 2 / (4 * τ) - (|y| - 3 * |z|) ^ 2 / (4 * τ) := by
      rw [abs_mul]; field_simp [hτ.ne']; nlinarith [sq_abs y, sq_abs z]
    linarith
  rw [besselTransitionDensity_def, ite_eq_left_iff.mpr fun h ↦ absurd hτ h]
  calc _ ≤ (2 * τ) ^ (-(α + 1)) * C *
          (Real.exp (-(z ^ 2 + y ^ 2) / (2 * τ)) * Real.exp (3 / 2 * (|z * y| / τ))) := by
        calc _ ≤ (2 * τ) ^ (-(α + 1)) * Real.exp (-(z ^ 2 + y ^ 2) / (2 * τ)) *
              (C * Real.exp (3 / 2 * (|z * y| / τ))) := by gcongr
          _ = _ := by ring
    _ ≤ (2 * τ) ^ (-(α + 1)) * C *
          (Real.exp (7 * R ^ 2 / (4 * τ)) * Real.exp (-y ^ 2 / (4 * τ))) := by gcongr
    _ = K * Real.exp (-y ^ 2 / (4 * τ)) := by dsimp [K]; ring

private lemma integrable_abs_rpow_mul_exp_dunkl_ho {ν c : ℝ} (hν : -1 / 2 < ν) (hc : 0 < c)
    (m : ℕ) : Integrable (fun z : ℝ ↦ |z| ^ m * Real.exp (-c * z ^ 2)) (dunklMeasure ν) := by
  rw [integrable_dunklMeasure_iff]
  have hIoi := integrableOn_rpow_mul_exp_neg_mul_sq hc (s := 2 * ν + (m : ℝ))
    (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hIci : IntegrableOn (fun z : ℝ ↦ |z| ^ (2 * ν + (m : ℝ)) * Real.exp (-c * z ^ 2))
      (Set.Ici 0) volume := by
    rw [IntegrableOn, ← Measure.restrict_congr_set Ioi_ae_eq_Ici]
    exact hIoi.congr_fun (fun z (hz : 0 < z) ↦ by rw [abs_of_pos hz]) measurableSet_Ioi
  have hIic : IntegrableOn (fun z : ℝ ↦ |z| ^ (2 * ν + (m : ℝ)) * Real.exp (-c * z ^ 2))
      (Set.Iic 0) volume := by
    have hneg := (Homeomorph.neg ℝ).measurableEmbedding.integrableOn_map_iff
      (μ := (volume : Measure ℝ))
      (f := fun z : ℝ ↦ |z| ^ (2 * ν + (m : ℝ)) * Real.exp (-c * z ^ 2)) (s := Set.Iic 0)
    change IntegrableOn _ (Set.Iic 0) (Measure.map Neg.neg volume) ↔ _ at hneg
    rw [Measure.map_neg_eq_self] at hneg
    rw [hneg, show (Homeomorph.neg ℝ : ℝ → ℝ) ⁻¹' Set.Iic 0 = Set.Ici 0 by ext z; simp]
    exact hIci.congr_fun (fun z _ ↦ by simp [abs_neg]) measurableSet_Ici
  refine ((by simpa [Set.Iic_union_Ici, integrableOn_univ] using hIic.union hIci :
    Integrable (fun z : ℝ ↦ |z| ^ (2 * ν + (m : ℝ)) * Real.exp (-c * z ^ 2)) volume)).congr ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with z hz0
  rw [smul_eq_mul, ← mul_assoc, Real.rpow_add (abs_pos.mpr hz0), Real.rpow_natCast]

private lemma integrable_dunkl_gauss_mul_ho {ν c₁ c₂ K₁ K₂ : ℝ} (hν : -1 / 2 < ν)
    (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) (m₁ m₂ : ℕ) {A B : ℝ → ℝ}
    (hmA : Measurable A) (hmB : Measurable B)
    (hA : ∀ z : ℝ, |A z| ≤ K₁ * |z| ^ m₁ * Real.exp (-c₁ * z ^ 2))
    (hB : ∀ z : ℝ, |B z| ≤ K₂ * |z| ^ m₂ * Real.exp (-c₂ * z ^ 2)) :
    Integrable (fun z ↦ A z * B z) (dunklMeasure ν) := by
  refine ((integrable_abs_rpow_mul_exp_dunkl_ho hν (add_pos_of_pos_of_nonneg hc₁ hc₂)
    (m₁ + m₂)).const_mul (max K₁ 0 * max K₂ 0)).mono'
    (hmA.mul hmB).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, pow_add]
  have h1 : |A z| ≤ max K₁ 0 * |z| ^ m₁ * Real.exp (-c₁ * z ^ 2) :=
    (hA z).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (by positivity)) (Real.exp_pos _).le)
  have h2 : |B z| ≤ max K₂ 0 * |z| ^ m₂ * Real.exp (-c₂ * z ^ 2) :=
    (hB z).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (by positivity)) (Real.exp_pos _).le)
  refine (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_mul_mul_comm, ← Real.exp_add]; ring_nf

private lemma integral_dunklMeasure_parity_conv_gauss_ho {ν c₁ c₂ K₁ K₂ K₃ K₄ : ℝ}
    (hν : -1 / 2 < ν) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) {A₀ A₁ B₀ B₁ : ℝ → ℝ}
    (hA₀ : IsEvenFun A₀) (hA₁ : IsOddFun A₁) (hB₀ : IsEvenFun B₀) (hB₁ : IsOddFun B₁)
    (hmA₀ : Measurable A₀) (hmA₁ : Measurable A₁) (hmB₀ : Measurable B₀) (hmB₁ : Measurable B₁)
    (hbA₀ : ∀ z, |A₀ z| ≤ K₁ * |z| ^ 0 * Real.exp (-c₁ * z ^ 2))
    (hbA₁ : ∀ z, |A₁ z| ≤ K₂ * |z| ^ 1 * Real.exp (-c₁ * z ^ 2))
    (hbB₀ : ∀ z, |B₀ z| ≤ K₃ * |z| ^ 0 * Real.exp (-c₂ * z ^ 2))
    (hbB₁ : ∀ z, |B₁ z| ≤ K₄ * |z| ^ 1 * Real.exp (-c₂ * z ^ 2)) :
    ∫ z, (A₀ z + A₁ z) * (B₀ z + B₁ z) ∂(dunklMeasure ν) =
      (2 * ∫ z in Set.Ioi (0 : ℝ), z ^ (2 * ν) * (A₀ z * B₀ z)) +
        (2 * ∫ z in Set.Ioi (0 : ℝ), z ^ (2 * ν) * (A₁ z * B₁ z)) := by
  have h00 := integrable_dunkl_gauss_mul_ho hν hc₁ hc₂.le 0 0 hmA₀ hmB₀ hbA₀ hbB₀
  have h11 := integrable_dunkl_gauss_mul_ho hν hc₁ hc₂.le 1 1 hmA₁ hmB₁ hbA₁ hbB₁
  have h01 := integrable_dunkl_gauss_mul_ho hν hc₁ hc₂.le 0 1 hmA₀ hmB₁ hbA₀ hbB₁
  have h10 := integrable_dunkl_gauss_mul_ho hν hc₁ hc₂.le 1 0 hmA₁ hmB₀ hbA₁ hbB₀
  have hev00 : IsEvenFun (fun z ↦ A₀ z * B₀ z) :=
    (isEvenFun_def _).mpr fun z ↦ by rw [(isEvenFun_def _).mp hA₀ z, (isEvenFun_def _).mp hB₀ z]
  have hev11 : IsEvenFun (fun z ↦ A₁ z * B₁ z) := (isEvenFun_def _).mpr fun z ↦ by
    rw [(isOddFun_def _).mp hA₁ z, (isOddFun_def _).mp hB₁ z]; ring
  have hodd : IsOddFun (fun z ↦ A₀ z * B₁ z + A₁ z * B₀ z) := (isOddFun_def _).mpr fun z ↦ by
    rw [(isEvenFun_def _).mp hA₀ z, (isOddFun_def _).mp hA₁ z,
      (isEvenFun_def _).mp hB₀ z, (isOddFun_def _).mp hB₁ z]; ring
  have hrew : (fun z ↦ (A₀ z + A₁ z) * (B₀ z + B₁ z)) =
      fun z ↦ (A₀ z * B₀ z + A₁ z * B₁ z) + (A₀ z * B₁ z + A₁ z * B₀ z) :=
    funext fun _ ↦ by ring
  have h_add1 : ∫ z, (A₀ z * B₀ z + A₁ z * B₁ z) + (A₀ z * B₁ z + A₁ z * B₀ z)
      ∂(dunklMeasure ν) =
      ∫ z, A₀ z * B₀ z + A₁ z * B₁ z ∂(dunklMeasure ν) +
        ∫ z, A₀ z * B₁ z + A₁ z * B₀ z ∂(dunklMeasure ν) :=
    integral_add (h00.add h11) (h01.add h10)
  rw [hrew, h_add1, integral_dunklMeasure_of_isOddFun ν hodd, add_zero, integral_add h00 h11,
    integral_dunklMeasure_of_isEvenFun ν hev00, integral_dunklMeasure_of_isEvenFun ν hev11,
    integral_besselMeasure1D_eq_setIntegral, integral_besselMeasure1D_eq_setIntegral]
  simp only [smul_eq_mul]

private lemma integral_dunklMeasure_split_parity_ho {ν : ℝ} (_hν : -1 / 2 < ν)
    {K₀ K₁ g : ℝ → ℝ} (hK₀ : IsEvenFun K₀) (hK₁ : IsOddFun K₁)
    (hi0 : Integrable (fun x ↦ K₀ x * g x) (dunklMeasure ν))
    (hi1 : Integrable (fun x ↦ K₁ x * g x) (dunklMeasure ν)) :
    (IsEvenFun g → ∫ x, (K₀ x + K₁ x) * g x ∂(dunklMeasure ν) =
        2 * ∫ x in Set.Ioi (0 : ℝ), x ^ (2 * ν) * (K₀ x * g x)) ∧
      (IsOddFun g → ∫ x, (K₀ x + K₁ x) * g x ∂(dunklMeasure ν) =
        2 * ∫ x in Set.Ioi (0 : ℝ), x ^ (2 * ν) * (K₁ x * g x)) := by
  have hrew : (fun x ↦ (K₀ x + K₁ x) * g x) = fun x ↦ K₀ x * g x + K₁ x * g x :=
    funext fun _ ↦ by ring
  refine ⟨fun hg ↦ ?_, fun hg ↦ ?_⟩
  · have hodd_p : IsOddFun (fun x ↦ K₁ x * g x) := (isOddFun_def _).mpr fun x ↦ by
      rw [(isOddFun_def _).mp hK₁ x, (isEvenFun_def _).mp hg x]; ring
    rw [hrew, integral_add hi0 hi1, integral_dunklMeasure_of_isOddFun ν hodd_p, add_zero,
      integral_dunklMeasure_of_isEvenFun ν ((isEvenFun_def _).mpr fun x ↦ by
        rw [(isEvenFun_def _).mp hK₀ x, (isEvenFun_def _).mp hg x]),
      integral_besselMeasure1D_eq_setIntegral]
    simp only [smul_eq_mul]
  · have hodd_p : IsOddFun (fun x ↦ K₀ x * g x) := (isOddFun_def _).mpr fun x ↦ by
      rw [(isEvenFun_def _).mp hK₀ x, (isOddFun_def _).mp hg x]; ring
    rw [hrew, integral_add hi0 hi1, integral_dunklMeasure_of_isOddFun ν hodd_p, zero_add,
      integral_dunklMeasure_of_isEvenFun ν ((isEvenFun_def _).mpr fun x ↦ by
        rw [(isOddFun_def _).mp hK₁ x, (isOddFun_def _).mp hg x]; ring),
      integral_besselMeasure1D_eq_setIntegral]
    simp only [smul_eq_mul]

private lemma besselHOKernel_le_gauss {α ω τ : ℝ} (hα : -1 < α) (hω : 0 < ω) (hτ : 0 < τ)
    (R : ℝ) :
    ∃ K > 0, ∀ a ∈ Set.Icc (-R) R, ∀ b : ℝ,
      0 ≤ besselHOKernel α ω τ a b ∧
        besselHOKernel α ω τ a b ≤ K * Real.exp (-b ^ 2 / (4 * (Real.sinh (ω * τ) / ω))) := by
  obtain ⟨K, hK, hbd⟩ := besselTransitionDensity_le_gauss_ho hα
    (div_pos (Real.sinh_pos_iff.mpr (mul_pos hω hτ)) hω) R
  refine ⟨K, hK, fun a ha b ↦ ⟨(besselHOKernel_pos hα hω hτ a b).le, ?_⟩⟩
  rw [besselHOKernel_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hω, hτ⟩ h]
  have he : Real.exp (-((Real.cosh (ω * τ) - 1) / (2 * (Real.sinh (ω * τ) / ω))) *
      (a ^ 2 + b ^ 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_mul, neg_nonpos]
    exact mul_nonneg (div_nonneg (by linarith [Real.one_le_cosh (ω * τ)]) (by positivity))
      (by positivity)
  exact (mul_le_mul he (hbd a ha b) (besselTransitionDensity_nonneg hα _ a b) zero_le_one).trans_eq
    (one_mul _)

private lemma measurable_besselHOKernel_abs {α ω τ a : ℝ} (hω : 0 < ω) (hτ : 0 < τ) :
    Measurable fun z : ℝ ↦ besselHOKernel α ω τ a |z| := by
  have hu : 0 < Real.sinh (ω * τ) / ω := div_pos (Real.sinh_pos_iff.mpr (mul_pos hω hτ)) hω
  have heq : (fun z : ℝ ↦ besselHOKernel α ω τ a |z|) = fun z ↦
      Real.exp (-((Real.cosh (ω * τ) - 1) / (2 * (Real.sinh (ω * τ) / ω))) * (a ^ 2 + |z| ^ 2)) *
        besselTransitionDensity α (Real.sinh (ω * τ) / ω) a |z| :=
    funext fun z ↦ by rw [besselHOKernel_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hω, hτ⟩ h]
  rw [heq]
  exact (Real.continuous_exp.comp (continuous_const.mul (continuous_const.add
    (continuous_abs.pow 2)))).measurable.mul
    ((continuous_besselTransitionDensity hu).comp
      (continuous_const.prodMk continuous_abs)).measurable

/-- **Chapman–Kolmogorov semigroup identity** for `dunklEuclideanHOKernel` under `dunklMeasure ν`
(`-1 / 2 < ν`, `0 < ω`, `0 < τ₁`, `0 < τ₂`). -/
theorem dunklEuclideanHOKernel_add {ν ω τ₁ τ₂ : ℝ} (hν : -1 / 2 < ν) (hω : 0 < ω)
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (x y : ℝ) :
    ∫ z, dunklEuclideanHOKernel ν ω τ₂ x z * dunklEuclideanHOKernel ν ω τ₁ z y ∂(dunklMeasure ν) =
      dunklEuclideanHOKernel ν ω (τ₁ + τ₂) x y := by
  have hα₁ : -1 < ν - 1 / 2 := by linarith
  have hα₂ : -1 < ν + 1 / 2 := by linarith
  let u₁ := Real.sinh (ω * τ₁) / ω; let u₂ := Real.sinh (ω * τ₂) / ω
  have hu₁ : 0 < u₁ := div_pos (Real.sinh_pos_iff.mpr (mul_pos hω hτ₁)) hω
  have hu₂ : 0 < u₂ := div_pos (Real.sinh_pos_iff.mpr (mul_pos hω hτ₂)) hω
  let A₀ : ℝ → ℝ := fun z ↦ besselHOKernel (ν - 1 / 2) ω τ₂ |x| |z|
  let A₁ : ℝ → ℝ := fun z ↦ x * z * besselHOKernel (ν + 1 / 2) ω τ₂ |x| |z|
  let B₀ : ℝ → ℝ := fun z ↦ besselHOKernel (ν - 1 / 2) ω τ₁ |z| |y|
  let B₁ : ℝ → ℝ := fun z ↦ z * y * besselHOKernel (ν + 1 / 2) ω τ₁ |z| |y|
  obtain ⟨K₁, _, hK₁⟩ := besselHOKernel_le_gauss hα₁ hω hτ₂ |x|
  obtain ⟨K₂, _, hK₂⟩ := besselHOKernel_le_gauss hα₂ hω hτ₂ |x|
  obtain ⟨K₃, _, hK₃⟩ := besselHOKernel_le_gauss hα₁ hω hτ₁ |y|
  obtain ⟨K₄, _, hK₄⟩ := besselHOKernel_le_gauss hα₂ hω hτ₁ |y|
  have hA₀ (z : ℝ) : |A₀ z| ≤ K₁ * |z| ^ 0 * Real.exp (-(4 * u₂)⁻¹ * z ^ 2) := by
    have ⟨hn, hle⟩ := hK₁ |x| ⟨neg_le_self (abs_nonneg _), le_rfl⟩ |z|; rw [sq_abs] at hle
    rw [abs_of_nonneg hn, pow_zero, mul_one]; exact hle.trans_eq (by dsimp [u₂]; ring_nf)
  have hA₁ (z : ℝ) : |A₁ z| ≤ (|x| * K₂) * |z| ^ 1 * Real.exp (-(4 * u₂)⁻¹ * z ^ 2) := by
    have ⟨hn, hle⟩ := hK₂ |x| ⟨neg_le_self (abs_nonneg _), le_rfl⟩ |z|; rw [sq_abs] at hle
    dsimp only [A₁]; rw [abs_mul, abs_mul, abs_of_nonneg hn, pow_one]
    exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (by dsimp [u₂]; ring_nf)
  have hB₀ (z : ℝ) : |B₀ z| ≤ K₃ * |z| ^ 0 * Real.exp (-(4 * u₁)⁻¹ * z ^ 2) := by
    have ⟨hn, hle⟩ := hK₃ |y| ⟨neg_le_self (abs_nonneg _), le_rfl⟩ |z|; rw [sq_abs] at hle
    dsimp only [B₀]; rw [besselHOKernel_comm, abs_of_nonneg hn, pow_zero, mul_one]
    exact hle.trans_eq (by dsimp [u₁]; ring_nf)
  have hB₁ (z : ℝ) : |B₁ z| ≤ (|y| * K₄) * |z| ^ 1 * Real.exp (-(4 * u₁)⁻¹ * z ^ 2) := by
    have ⟨hn, hle⟩ := hK₄ |y| ⟨neg_le_self (abs_nonneg _), le_rfl⟩ |z|; rw [sq_abs] at hle
    dsimp only [B₁]; rw [besselHOKernel_comm, abs_mul, abs_mul, abs_of_nonneg hn, pow_one]
    exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (by dsimp [u₁]; ring_nf)
  have hmA₀ : Measurable A₀ := measurable_besselHOKernel_abs hω hτ₂
  have hmA₁ : Measurable A₁ :=
    (measurable_const.mul measurable_id).mul (measurable_besselHOKernel_abs hω hτ₂)
  have hmB₀ : Measurable B₀ := by
    simpa only [B₀, besselHOKernel_comm] using measurable_besselHOKernel_abs (α := ν - 1 / 2) hω hτ₁
  have hmB₁ : Measurable B₁ := (measurable_id.mul measurable_const).mul (by
    simpa only [besselHOKernel_comm] using measurable_besselHOKernel_abs (α := ν + 1 / 2) hω hτ₁)
  have hcongr : (fun z ↦ dunklEuclideanHOKernel ν ω τ₂ x z * dunklEuclideanHOKernel ν ω τ₁ z y) =
      fun z ↦ (A₀ z + A₁ z) * (B₀ z + B₁ z) := funext fun z ↦ by
    rw [dunklEuclideanHOKernel_eq_besselHOKernel hν hω hτ₂ x z,
      dunklEuclideanHOKernel_eq_besselHOKernel hν hω hτ₁ z y]
  rw [hcongr, integral_dunklMeasure_parity_conv_gauss_ho hν (by positivity) (by positivity)
    ((isEvenFun_def _).mpr fun z ↦ by simp [A₀])
    ((isOddFun_def _).mpr fun z ↦ by simp [A₁])
    ((isEvenFun_def _).mpr fun z ↦ by simp [B₀])
    ((isOddFun_def _).mpr fun z ↦ by simp [B₁])
    hmA₀ hmA₁ hmB₀ hmB₁ hA₀ hA₁ hB₀ hB₁,
    dunklEuclideanHOKernel_eq_besselHOKernel hν hω (add_pos hτ₁ hτ₂) x y]
  congr 1
  · rw [add_comm τ₁ τ₂, ← besselHOKernel_add hα₁ hω hτ₂ hτ₁ |x| |y|,
      integral_besselSpeedMeasure_eq_setIntegral, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun z (hz : 0 < z) ↦ by
      simp only [A₀, B₀, abs_of_pos hz, smul_eq_mul]
      rw [show 2 * (ν - 1 / 2) + 1 = 2 * ν by ring]; ring
  · rw [add_comm τ₁ τ₂, ← besselHOKernel_add hα₂ hω hτ₂ hτ₁ |x| |y|,
      integral_besselSpeedMeasure_eq_setIntegral, ← integral_const_mul, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun z (hz : 0 < z) ↦ by
      have hpow : z ^ (2 * (ν + 1 / 2) + 1) = z ^ (2 * ν) * z ^ 2 := by
        rw [show 2 * (ν + 1 / 2) + 1 = 2 * ν + 2 by ring, Real.rpow_add hz, Real.rpow_two]
      simp only [A₁, B₁, abs_of_pos hz, smul_eq_mul, hpow]; ring

/-- **Euclidean Dunkl harmonic oscillator PDE (`\eqref{FKHO}`)**: for `-1 / 2 < ν`, `0 < ω`,
`0 < τ`, `x ≠ 0`, and all `y : ℝ`,
`∂_τ d^{HO}(x, y; τ) = L^{(ν)}_x d^{HO}(x, y; τ) - (ω^2 x^2 / 2) d^{HO}(x, y; τ)`. -/
theorem dunklEuclideanHO_pde {ν ω τ : ℝ} (hν : -1 / 2 < ν) (hω : 0 < ω) (hτ : 0 < τ)
    {x : ℝ} (hx : x ≠ 0) (y : ℝ) :
    ((deriv (fun t ↦ dunklEuclideanHOKernel ν ω t x y) τ : ℝ) : ℂ) =
      dunklGenExpr ν (fun z ↦ (dunklEuclideanHOKernel ν ω τ z y : ℂ)) x -
        ((ω ^ 2 * x ^ 2 / 2 : ℝ) : ℂ) * (dunklEuclideanHOKernel ν ω τ x y : ℂ) := by
  have hs : 0 < Real.sinh (ω * τ) := Real.sinh_pos_iff.mpr (mul_pos hω hτ)
  let s0 := Real.sinh (ω * τ); let c0 := Real.cosh (ω * τ)
  let α : ℂ := ((-((ω * c0 / s0) / 2) : ℝ) : ℂ); let β : ℂ := ((ω * y / s0 : ℝ) : ℂ)
  let C_x : ℂ := (((dunklNormConst ν)⁻¹ * (ω / s0) ^ (ν + 1 / 2) *
    Real.exp (-(ω / 2) * y ^ 2 * (c0 / s0)) : ℝ) : ℂ)
  let u : ℝ → ℂ := fun z ↦ Complex.exp (α * (z : ℂ) ^ 2) * dunklKernel ν (β * (z : ℂ))
  have hker_ofReal (r : ℝ) : (((dunklKernel ν (r : ℂ)).re : ℝ) : ℂ) = dunklKernel ν (r : ℂ) :=
    Complex.ext rfl (by rw [Complex.ofReal_im]; exact (dunklKernel_ofReal_im hν r).symm)
  have hKx : (fun z : ℝ ↦ (dunklEuclideanHOKernel ν ω τ z y : ℂ)) = fun z ↦ C_x * u z := by
    ext z; rw [dunklEuclideanHOKernel_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hω, hτ⟩ h,
      Real.coth_def, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul, hker_ofReal,
      Complex.ofReal_exp]
    have hexp : Complex.exp (((-(ω / 2) * (z ^ 2 + y ^ 2) * (c0 / s0) : ℝ) : ℂ)) =
        Complex.exp (((-(ω / 2) * y ^ 2 * (c0 / s0) : ℝ) : ℂ)) *
          Complex.exp (α * (z : ℂ) ^ 2) := by
      rw [← Complex.exp_add]; congr 1; dsimp [α]; push_cast; ring
    dsimp only [C_x, u, s0, c0] at hexp ⊢
    rw [hexp, show ((ω * z * y / Real.sinh (ω * τ) : ℝ) : ℂ) = β * (z : ℂ) by
      dsimp [β, s0]; push_cast; ring]
    push_cast; ring
  have hDu (z : ℝ) : dunklDeriv ν u z = (2 * α * (z : ℂ) + β) * u z := by
    have hz_d : HasDerivAt (fun r : ℝ ↦ (r : ℂ)) 1 z := (hasDerivAt_id' z).ofReal_comp
    have hsq : HasDerivAt (fun r : ℝ ↦ (r : ℂ) ^ 2) (2 * (z : ℂ)) z :=
      (hz_d.pow 2).congr_deriv (by simp)
    have h1 : HasDerivAt (fun r : ℝ ↦ Complex.exp (α * (r : ℂ) ^ 2))
        (2 * α * (z : ℂ) * Complex.exp (α * (z : ℂ) ^ 2)) z :=
      (hsq.const_mul α).cexp.congr_deriv (by ring)
    have h2 : HasDerivAt (fun r : ℝ ↦ dunklKernel ν (β * (r : ℂ)))
        (β * deriv (dunklKernel ν) (β * (z : ℂ))) z :=
      ((((differentiable_dunklKernel hν _).hasDerivAt.comp (z : ℂ)
        ((hasDerivAt_id (z : ℂ)).const_mul β)).comp_ofReal).congr_deriv
        (by simp only [id_eq]; ring))
    have h_diff : HasDerivAt u (2 * α * (z : ℂ) * u z +
        Complex.exp (α * (z : ℂ) ^ 2) * (β * deriv (dunklKernel ν) (β * (z : ℂ)))) z :=
      (h1.mul h2).congr_deriv (by dsimp [u]; ring)
    by_cases hz : z = 0
    · subst hz; rw [dunklDeriv_zero, h_diff.deriv]
      simp only [u, deriv_dunklKernel_zero hν, dunklKernel_zero, Complex.ofReal_add,
        Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_zero,
        mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Complex.exp_zero,
        one_mul, mul_one, zero_add]
      have h21 : (2 * (ν : ℂ) + 1) ≠ 0 := by exact_mod_cast (by linarith : 2 * ν + 1 ≠ 0)
      rw [show (1 + 2 * (ν : ℂ)) = 2 * (ν : ℂ) + 1 by ring, mul_left_comm, mul_inv_cancel₀ h21,
        mul_one]
    · rw [dunklDeriv_of_ne_zero ν u hz, h_diff.deriv]
      have hne : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
      set Kpos := dunklKernel ν (β * (z : ℂ))
      set dK := deriv (dunklKernel ν) (β * (z : ℂ))
      set Kneg := dunklKernel ν (-(β * (z : ℂ)))
      have hker := mul_deriv_dunklKernel_add hν (β * (z : ℂ))
      rw [show u z = Complex.exp (α * (z : ℂ) ^ 2) * Kpos from rfl,
        show u (-z) = Complex.exp (α * (z : ℂ) ^ 2) * Kneg by
          dsimp [u, Kneg]; rw [Complex.ofReal_neg, neg_sq, mul_neg]]
      have hmul : (z : ℂ) * (β * dK) + (ν : ℂ) * (Kpos - Kneg) = (z : ℂ) * (β * Kpos) := by
        linear_combination hker
      field_simp [hne]; linear_combination hmul
  have hD1 : dunklDeriv ν (fun z : ℝ ↦ (dunklEuclideanHOKernel ν ω τ z y : ℂ)) =
      fun z : ℝ ↦ C_x * ((2 * α * (z : ℂ) + β) * u z) := by
    rw [hKx]; change dunklDeriv ν (C_x • u) = _; rw [dunklDeriv_smul]
    ext z; exact congrArg (C_x * ·) (hDu z)
  have hu_diff : DifferentiableAt ℝ u x :=
    ((by fun_prop : Differentiable ℝ fun z : ℝ ↦ Complex.exp (α * (z : ℂ) ^ 2)) x).mul
      ((((differentiable_dunklKernel hν (β * (x : ℂ))).comp (x : ℂ)
        (differentiableAt_id.const_mul β)).hasDerivAt.comp_ofReal).differentiableAt)
  have hD2 : dunklDeriv ν (dunklDeriv ν (fun z : ℝ ↦ (dunklEuclideanHOKernel ν ω τ z y : ℂ))) x =
      C_x * (((2 * α * (x : ℂ) + β) ^ 2 + 2 * α) * u x + 4 * (ν : ℂ) * α * u (-x)) := by
    rw [hD1]
    have hmul : HasDerivAt (fun z : ℝ ↦ (2 * α * (z : ℂ) + β) * u z)
        (2 * α * u x + (2 * α * (x : ℂ) + β) * deriv u x) x :=
      ((((hasDerivAt_id' x).ofReal_comp.const_mul (2 * α)).add_const β).congr_deriv
        (by simp)).mul hu_diff.hasDerivAt
    have hD_u : (x : ℂ) * deriv u x + (ν : ℂ) * (u x - u (-x)) =
        (x : ℂ) * ((2 * α * (x : ℂ) + β) * u x) := by
      have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
      have h1 := congrArg ((x : ℂ) * ·) ((dunklDeriv_of_ne_zero ν u hx).symm.trans (hDu x))
      rwa [mul_add, ← mul_assoc, mul_div_cancel₀ _ hxC] at h1
    change dunklDeriv ν (C_x • fun z : ℝ ↦ (2 * α * (z : ℂ) + β) * u z) x = _
    rw [dunklDeriv_smul, Pi.smul_apply, smul_eq_mul, dunklDeriv_of_ne_zero ν _ hx, hmul.deriv,
      Complex.ofReal_neg]
    congr 1; field_simp [Complex.ofReal_ne_zero.mpr hx]
    linear_combination (2 * α * (x : ℂ) + β) * hD_u
  have hdt : ((deriv (fun t ↦ dunklEuclideanHOKernel ν ω t x y) τ : ℝ) : ℂ) =
      C_x * ((-(ν + 1 / 2 : ℂ) * (ω : ℂ) * ((c0 / s0 : ℝ) : ℂ) +
        (ω : ℂ) ^ 2 / (2 * (s0 : ℂ) ^ 2) * ((x ^ 2 + y ^ 2 : ℝ) : ℂ)) * u x -
        (ω : ℂ) * ((c0 / s0 : ℝ) : ℂ) * (β * (x : ℂ) * deriv (dunklKernel ν) (β * (x : ℂ))) *
          Complex.exp (α * (x : ℂ) ^ 2)) := by
    let P_c : ℂ := ((dunklNormConst ν : ℂ)⁻¹)
    let f_pow : ℝ → ℂ := fun t ↦ (((ω / Real.sinh (ω * t)) ^ (ν + 1 / 2) : ℝ) : ℂ)
    let f_exp : ℝ → ℂ := fun t ↦ Complex.exp
      (((-(ω / 2) * (x ^ 2 + y ^ 2) * (Real.cosh (ω * t) / Real.sinh (ω * t)) : ℝ) : ℂ))
    let f_ker : ℝ → ℂ := fun t ↦ dunklKernel ν ((ω * x * y / Real.sinh (ω * t) : ℝ) : ℂ)
    have hev : (fun t ↦ (dunklEuclideanHOKernel ν ω t x y : ℂ)) =ᶠ[𝓝 τ]
        fun t ↦ P_c * f_pow t * f_exp t * f_ker t := by
      filter_upwards [isOpen_Ioi.mem_nhds hτ] with t (ht : 0 < t)
      rw [dunklEuclideanHOKernel_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hω, ht⟩ h, Real.coth_def]
      dsimp only [P_c, f_pow, f_exp, f_ker]
      rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_inv,
        Complex.ofReal_exp, hker_ofReal]
    have hs_d : HasDerivAt (fun t ↦ Real.sinh (ω * t)) (ω * c0) τ :=
      ((Real.hasDerivAt_sinh (ω * τ)).comp τ ((hasDerivAt_id' τ).const_mul ω)).congr_deriv
        (by dsimp [c0]; ring)
    have hc_d : HasDerivAt (fun t ↦ Real.cosh (ω * t)) (ω * s0) τ :=
      ((Real.hasDerivAt_cosh (ω * τ)).comp τ ((hasDerivAt_id' τ).const_mul ω)).congr_deriv
        (by dsimp [s0]; ring)
    have hrat_d :
        HasDerivAt (fun t ↦ ω / Real.sinh (ω * t)) (-(ω / s0) * (ω * (c0 / s0))) τ := by
      exact ((hasDerivAt_const τ ω).div hs_d hs.ne').congr_deriv
        (by dsimp [s0]; field_simp [hs.ne']; ring)
    have hpow_d : HasDerivAt f_pow
        ((-(ν + 1 / 2 : ℂ) * (ω : ℂ) * ((c0 / s0 : ℝ) : ℂ)) * f_pow τ) τ := by
      have hr : HasDerivAt (fun t ↦ (ω / Real.sinh (ω * t)) ^ (ν + 1 / 2))
          ((ν + 1 / 2) * (ω / s0) ^ (ν + 1 / 2 - 1) * (-(ω / s0) * (ω * (c0 / s0)))) τ :=
        (hrat_d.rpow_const (Or.inl (div_pos hω hs).ne')).congr_deriv (by ring)
      have hr' : (ν + 1 / 2) * (ω / s0) ^ (ν + 1 / 2 - 1) * (-(ω / s0) * (ω * (c0 / s0))) =
          (-(ν + 1 / 2) * ω * (c0 / s0)) * (ω / s0) ^ (ν + 1 / 2) := by
        have h1 : (ω / s0) ^ (ν + 1 / 2 - 1) * (ω / s0) = (ω / s0) ^ (ν + 1 / 2) := by
          rw [← Real.rpow_add_one (div_pos hω hs).ne']; congr 1; ring
        linear_combination -(ν + 1 / 2) * (ω * (c0 / s0)) * h1
      exact (hr.congr_deriv hr').ofReal_comp.congr_deriv (by dsimp [f_pow, s0]; push_cast; ring)
    have hcot_d :
        HasDerivAt (fun t ↦ Real.cosh (ω * t) / Real.sinh (ω * t)) (-(ω / s0 ^ 2)) τ := by
      refine (hc_d.div hs_d hs.ne').congr_deriv ?_
      change (ω * s0 * s0 - c0 * (ω * c0)) / s0 ^ 2 = -(ω / s0 ^ 2)
      linear_combination -(ω / s0 ^ 2) * Real.cosh_sq_sub_sinh_sq (ω * τ)
    have hexp_d : HasDerivAt f_exp
        ((((ω ^ 2 / (2 * s0 ^ 2) * (x ^ 2 + y ^ 2) : ℝ) : ℂ)) * f_exp τ) τ := by
      have harg := (hcot_d.const_mul (-(ω / 2) * (x ^ 2 + y ^ 2))).ofReal_comp
      refine harg.cexp.congr_deriv ?_
      dsimp [f_exp]; push_cast; field_simp [hs.ne']
    have hker_d : HasDerivAt f_ker
        (-((ω : ℂ) * ((c0 / s0 : ℝ) : ℂ)) * (β * (x : ℂ) * deriv (dunklKernel ν) (β * (x : ℂ))))
        τ := by
      have harg_d : HasDerivAt (fun t ↦ ((ω * x * y / Real.sinh (ω * t) : ℝ) : ℂ))
          (-((ω : ℂ) * ((c0 / s0 : ℝ) : ℂ)) * (β * (x : ℂ))) τ := by
        have h1 : (fun t ↦ ((ω * x * y / Real.sinh (ω * t) : ℝ) : ℂ)) =
            fun t ↦ ((x * y : ℝ) : ℂ) * ((ω / Real.sinh (ω * t) : ℝ) : ℂ) := by
          ext t; push_cast; ring
        rw [h1]; refine (hrat_d.ofReal_comp.const_mul _).congr_deriv ?_
        dsimp [β, s0]; push_cast; field_simp [hs.ne']
      have hd := ((differentiable_dunklKernel hν _).hasDerivAt).comp τ harg_d
      rw [show ((ω * x * y / Real.sinh (ω * τ) : ℝ) : ℂ) = β * (x : ℂ) by
        dsimp [β, s0]; push_cast; ring] at hd
      exact hd.congr_deriv (by ring)
    have hderiv_c : deriv (fun t ↦ (dunklEuclideanHOKernel ν ω t x y : ℂ)) τ =
        ((deriv (fun t ↦ dunklEuclideanHOKernel ν ω t x y) τ : ℝ) : ℂ) := by
      have hdiff_r : DifferentiableAt ℝ (fun t ↦ dunklEuclideanHOKernel ν ω t x y) τ := by
        have hre : (fun t ↦ dunklEuclideanHOKernel ν ω t x y) =ᶠ[𝓝 τ]
            fun t ↦ (P_c * f_pow t * f_exp t * f_ker t).re :=
          hev.mono fun _ ht ↦ congrArg Complex.re ht
        exact (Complex.reCLM.differentiableAt.comp τ
          (((hpow_d.differentiableAt.const_mul P_c).mul hexp_d.differentiableAt).mul
            hker_d.differentiableAt)).congr_of_eventuallyEq hre
      exact hdiff_r.hasDerivAt.ofReal_comp.deriv
    have hprod := (((hpow_d.const_mul P_c).mul hexp_d).mul hker_d).deriv
    rw [← hderiv_c, hev.deriv_eq,
      show (fun t ↦ P_c * f_pow t * f_exp t * f_ker t) =
        (fun t ↦ P_c * f_pow t) * f_exp * f_ker from rfl, hprod]
    have hPf : P_c * f_pow τ * f_exp τ = C_x * Complex.exp (α * (x : ℂ) ^ 2) := by
      dsimp only [P_c, f_pow, f_exp, C_x, α, s0, c0]
      conv_rhs =>
        rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_exp,
          mul_assoc _ (Complex.exp _), ← Complex.exp_add]
      congr 2; push_cast; ring
    have hft : f_ker τ = dunklKernel ν (β * (x : ℂ)) := by
      dsimp [f_ker, β, s0]; congr 1; push_cast; ring
    have hmul_prod : ((fun y ↦ P_c * f_pow y) * f_exp) τ = P_c * f_pow τ * f_exp τ := rfl
    rw [hft, hmul_prod]
    calc _ = (P_c * f_pow τ * f_exp τ) * ((-(ν + 1 / 2 : ℂ) * (ω : ℂ) * ((c0 / s0 : ℝ) : ℂ) +
              ((ω ^ 2 / (2 * s0 ^ 2) * (x ^ 2 + y ^ 2) : ℝ) : ℂ)) * dunklKernel ν (β * (x : ℂ)) -
              (ω : ℂ) * ((c0 / s0 : ℝ) : ℂ) *
                (β * (x : ℂ) * deriv (dunklKernel ν) (β * (x : ℂ)))) := by ring
      _ = _ := by rw [hPf]; dsimp [u]; push_cast; ring
  have hE_rel : β * (x : ℂ) * deriv (dunklKernel ν) (β * (x : ℂ)) =
      (β * (x : ℂ) - (ν : ℂ)) * dunklKernel ν (β * (x : ℂ)) +
        (ν : ℂ) * dunklKernel ν (-(β * (x : ℂ))) := by
    linear_combination mul_deriv_dunklKernel_add hν (β * (x : ℂ))
  have huneg : Complex.exp (α * (x : ℂ) ^ 2) * dunklKernel ν (-(β * (x : ℂ))) = u (-x) := by
    dsimp [u]; rw [Complex.ofReal_neg, neg_sq, mul_neg]
  have hKval : (dunklEuclideanHOKernel ν ω τ x y : ℂ) = C_x * u x := congrFun hKx x
  have hcs : ((c0 : ℂ) ^ 2 - (s0 : ℂ) ^ 2) = 1 := by exact_mod_cast Real.cosh_sq_sub_sinh_sq (ω * τ)
  rw [hdt, dunklGenExpr_apply, hD2, hKval, hE_rel]
  have hrel1 : ((β * (x : ℂ) - (ν : ℂ)) * dunklKernel ν (β * (x : ℂ)) +
      (ν : ℂ) * dunklKernel ν (-(β * (x : ℂ)))) * Complex.exp (α * (x : ℂ) ^ 2) =
      (β * (x : ℂ) - (ν : ℂ)) * u x + (ν : ℂ) * u (-x) := by
    dsimp [u] at huneg ⊢; rw [add_mul, mul_assoc _ (dunklKernel ν (-(β * (x : ℂ)))),
      mul_comm (dunklKernel ν (-(β * (x : ℂ)))) _, huneg]; ring
  rw [mul_assoc ((ω : ℂ) * ((c0 / s0 : ℝ) : ℂ)) _ (Complex.exp _), hrel1]
  have hs0C : (s0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hcoeff1 : (-(ν + 1 / 2 : ℂ) * (ω : ℂ) * ((c0 / s0 : ℝ) : ℂ) +
        (ω : ℂ) ^ 2 / (2 * (s0 : ℂ) ^ 2) * ((x ^ 2 + y ^ 2 : ℝ) : ℂ) -
        (ω : ℂ) * ((c0 / s0 : ℝ) : ℂ) * (β * (x : ℂ) - (ν : ℂ))) =
      (1 / 2 : ℂ) * ((2 * α * (x : ℂ) + β) ^ 2 + 2 * α) -
        ((ω ^ 2 * x ^ 2 / 2 : ℝ) : ℂ) := by
    dsimp [α, β]; push_cast; field_simp [hs0C]; ring_nf
    linear_combination (-(ω : ℂ) ^ 2 * (x : ℂ) ^ 2) * hcs
  have hcoeff2 : -((ω : ℂ) * ((c0 / s0 : ℝ) : ℂ) * (ν : ℂ)) =
      (1 / 2 : ℂ) * (4 * (ν : ℂ) * α) := by dsimp [α]; push_cast; field_simp [hs0C]; ring
  linear_combination C_x * u x * hcoeff1 + C_x * u (-x) * hcoeff2

/-- **Exact discrete-time Dunkl harmonic oscillator Feynman–Kac convergence (`\eqref{FKHO}`)**
for ALL `-1 / 2 < ν`, `0 < ω`, `0 < τ`, and ALL `x, y : ℝ`. -/
theorem tendsto_dunklFKKernelN_ho {ν ω τ : ℝ} (hν : -1 / 2 < ν) (hω : 0 < ω) (hτ : 0 < τ)
    (x y : ℝ) :
    Tendsto (fun N : ℕ ↦ dunklFKKernelN ν τ (fun z ↦ ω ^ 2 * z ^ 2 / 2) N x y)
      atTop (𝓝 (dunklEuclideanHOKernel ν ω τ x y)) := by
  have hlim := (tendsto_besselFKKernelN_ho (by linarith : -1 < ν - 1 / 2) hω hτ |x| |y|).add
    ((tendsto_besselFKKernelN_ho (by linarith : -1 < ν + 1 / 2) hω hτ |x| |y|).const_mul (x * y))
  rw [← dunklEuclideanHOKernel_eq_besselHOKernel hν hω hτ x y] at hlim
  exact hlim.congr' (eventually_atTop.mpr ⟨1, fun N hN ↦
    (dunklFKKernelN_eq_besselFKKernelN hν hτ ((isEvenFun_def _).mpr fun z ↦ by simp)
      (by fun_prop) ⟨0, fun z ↦ by positivity⟩ hN x y).symm⟩)

/-- **Continuous-path Bessel harmonic oscillator reduction (`\eqref{FKDunkl2}` + `\eqref{FKHO}`)**
for half-integer/integer Dunkl parameter `ν = k / 2` (`k : ℕ`, so `d₁ = k + 1` and `d₂ = k + 3`):
the Euclidean Dunkl harmonic oscillator expectation against `f₀(x) + x f₁(x)` equals the sum of
two continuous-path `besselPathFKExpectation` integrals on `C(ℝ≥0, ℝ)`. -/
theorem dunklEuclideanHO_eq_besselPathFKExpectation_halfInt (k : ℕ)
    (y₁ : EuclideanSpace ℝ (Fin (k + 1))) (y₂ : EuclideanSpace ℝ (Fin (k + 3)))
    {y ω τ : ℝ} (hy₁ : ‖y₁‖ = |y|) (hy₂ : ‖y₂‖ = |y|) (hω : 0 < ω) (hτ : 0 < τ)
    {f₀ f₁ : ℝ → ℝ} (hf₀_ev : IsEvenFun f₀) (hf₀_cont : Continuous f₀)
    (hf₀_bd : ∃ M₀, ∀ z, |f₀ z| ≤ M₀) (hf₁_ev : IsEvenFun f₁) (hf₁_cont : Continuous f₁)
    (hf₁_bd : ∃ M₁, ∀ z, |f₁ z| ≤ M₁) :
    ∫ x, dunklEuclideanHOKernel ((k : ℝ) / 2) ω τ x y * (f₀ x + x * f₁ x)
        ∂(dunklMeasure ((k : ℝ) / 2)) =
      besselPathFKExpectation (k + 1) y₁ τ hτ.le (fun z ↦ ω ^ 2 * z ^ 2 / 2) f₀ +
        y * besselPathFKExpectation (k + 3) y₂ τ hτ.le (fun z ↦ ω ^ 2 * z ^ 2 / 2) f₁ := by
  let ν : ℝ := (k : ℝ) / 2
  have hν' : -1 / 2 < ν := by dsimp [ν]; linarith [Nat.cast_nonneg (α := ℝ) k]
  let u := Real.sinh (ω * τ) / ω
  have hu : 0 < u := div_pos (Real.sinh_pos_iff.mpr (mul_pos hω hτ)) hω
  obtain ⟨M₀, hM₀⟩ := hf₀_bd; obtain ⟨M₁, hM₁⟩ := hf₁_bd
  obtain ⟨K₁, _, hK₁⟩ := besselHOKernel_le_gauss (by linarith : -1 < ν - 1 / 2) hω hτ |y|
  obtain ⟨K₂, _, hK₂⟩ := besselHOKernel_le_gauss (by linarith : -1 < ν + 1 / 2) hω hτ |y|
  have hm₀ : Measurable fun x ↦ besselHOKernel (ν - 1 / 2) ω τ |x| |y| := by
    simpa only [besselHOKernel_comm] using
      measurable_besselHOKernel_abs (α := ν - 1 / 2) (a := |y|) hω hτ
  have hm₁ : Measurable fun x ↦ x * y * besselHOKernel (ν + 1 / 2) ω τ |x| |y| := by
    have hm₁' : Measurable fun x : ℝ ↦ besselHOKernel (ν + 1 / 2) ω τ |x| |y| := by
      simpa only [besselHOKernel_comm] using
        measurable_besselHOKernel_abs (α := ν + 1 / 2) (a := |y|) hω hτ
    exact (measurable_id.mul measurable_const).mul hm₁'
  have hb₀ (x : ℝ) : |(besselHOKernel (ν - 1 / 2) ω τ |x| |y|)| ≤
      K₁ * |x| ^ 0 * Real.exp (-(4 * u)⁻¹ * x ^ 2) := by
    have ⟨hn, hle⟩ := hK₁ |y| ⟨neg_le_self (abs_nonneg _), le_rfl⟩ |x|; rw [sq_abs] at hle
    rw [besselHOKernel_comm, abs_of_nonneg hn, pow_zero,
      mul_one]; exact hle.trans_eq (by dsimp [u]; ring_nf)
  have hb₁ (x : ℝ) : |(x * y * besselHOKernel (ν + 1 / 2) ω τ |x| |y|)| ≤
      (|y| * K₂) * |x| ^ 1 * Real.exp (-(4 * u)⁻¹ * x ^ 2) := by
    have ⟨hn, hle⟩ := hK₂ |y| ⟨neg_le_self (abs_nonneg _), le_rfl⟩ |x|; rw [sq_abs] at hle
    rw [besselHOKernel_comm, abs_mul, abs_mul, abs_of_nonneg hn, pow_one]
    exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (by dsimp [u]; ring_nf)
  have hf₀m (x : ℝ) : |f₀ x| ≤ M₀ * |x| ^ 0 * Real.exp (-0 * x ^ 2) := by simpa using hM₀ x
  have hf₁m (x : ℝ) : |x * f₁ x| ≤ M₁ * |x| ^ 1 * Real.exp (-0 * x ^ 2) := by
    rw [abs_mul, pow_one, neg_zero, zero_mul, Real.exp_zero, mul_one, mul_comm M₁]
    exact mul_le_mul_of_nonneg_left (hM₁ x) (abs_nonneg x)
  have hm_xf : Measurable (fun x : ℝ ↦ x * f₁ x) := measurable_id.mul hf₁_cont.measurable
  have hi00 := integrable_dunkl_gauss_mul_ho hν' (by positivity) le_rfl 0 0 hm₀ hf₀_cont.measurable
    hb₀ hf₀m
  have hi10 := integrable_dunkl_gauss_mul_ho hν' (by positivity) le_rfl 1 0 hm₁ hf₀_cont.measurable
    hb₁ hf₀m
  have hi01 := integrable_dunkl_gauss_mul_ho hν' (by positivity) le_rfl 0 1 hm₀ hm_xf hb₀ hf₁m
  have hi11 := integrable_dunkl_gauss_mul_ho hν' (by positivity) le_rfl 1 1 hm₁ hm_xf hb₁ hf₁m
  have hk_eq (x : ℝ) := dunklEuclideanHOKernel_eq_besselHOKernel hν' hω hτ x y
  have hadd : (fun x ↦ dunklEuclideanHOKernel ν ω τ x y * (f₀ x + x * f₁ x)) = fun x ↦
      (besselHOKernel (ν - 1 / 2) ω τ |x| |y| + x * y * besselHOKernel (ν + 1 / 2) ω τ |x| |y|) *
        f₀ x +
      (besselHOKernel (ν - 1 / 2) ω τ |x| |y| + x * y * besselHOKernel (ν + 1 / 2) ω τ |x| |y|) *
        (x * f₁ x) := funext fun x ↦ by rw [hk_eq x, mul_add]
  rw [hadd, integral_add ((hi00.add hi10).congr (ae_of_all _ fun _ ↦ by
      dsimp only [Pi.add_apply]; ring))
      ((hi01.add hi11).congr (ae_of_all _ fun _ ↦ by dsimp only [Pi.add_apply]; ring)),
    (integral_dunklMeasure_split_parity_ho hν' ((isEvenFun_def _).mpr fun x ↦ by simp)
      ((isOddFun_def _).mpr fun x ↦ by simp) hi00 hi10).1 hf₀_ev,
    (integral_dunklMeasure_split_parity_ho hν' ((isEvenFun_def _).mpr fun x ↦ by simp)
      ((isOddFun_def _).mpr fun x ↦ by simp) hi01 hi11).2
      ((isOddFun_def _).mpr fun x ↦ by simp [(isEvenFun_def _).mp hf₁_ev x]),
    besselPathFKExpectation_ho (Nat.succ_pos k) y₁ hω hτ hf₀_cont ⟨M₀, hM₀⟩,
    besselPathFKExpectation_ho (Nat.succ_pos _) y₂ hω hτ hf₁_cont ⟨M₁, hM₁⟩, hy₁, hy₂,
    show (((k + 1 : ℕ) : ℝ) / 2 - 1) = ν - 1 / 2 by dsimp [ν]; push_cast; ring,
    show (((k + 3 : ℕ) : ℝ) / 2 - 1) = ν + 1 / 2 by dsimp [ν]; push_cast; ring,
    integral_besselSpeedMeasure_eq_setIntegral, integral_besselSpeedMeasure_eq_setIntegral,
    ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  congr 1
  · exact setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ by
      rw [smul_eq_mul, abs_of_pos hx, show 2 * (ν - 1 / 2) + 1 = 2 * ν by ring]; ring
  · exact setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ by
      have hpow : x ^ (2 * (ν + 1 / 2) + 1) = x ^ (2 * ν) * x ^ 2 := by
        rw [show 2 * (ν + 1 / 2) + 1 = 2 * ν + 2 by ring, Real.rpow_add hx, Real.rpow_two]
      rw [smul_eq_mul, abs_of_pos hx, hpow]; ring

/-- **Erratum #7 counterexample (`\eqref{FKHO}`)**: the printed formula in `\eqref{FKHO}`
has exponent `-(1 / (2 τ)) (x^2 + y^2) coth (ω τ)` instead of `-(ω / 2) (x^2 + y^2) coth (ω τ)`.
At `ν = 0, ω = 2, τ = 1, x = 1, y = 0`, the printed expression strictly exceeds and differs from
`dunklEuclideanHOKernel 0 2 1 1 0`. -/
theorem erratum_euclidean_ho_exponent_counterexample :
    let printedHO : ℝ :=
      (dunklNormConst 0)⁻¹ * (2 / Real.sinh (2 * 1)) ^ (0 + 1 / 2 : ℝ) *
        Real.exp (-(1 / (2 * 1)) * (1 ^ 2 + 0 ^ 2) * Real.coth (2 * 1)) *
        (dunklKernel 0 ((2 * 1 * 0 / Real.sinh (2 * 1) : ℝ) : ℂ)).re
    dunklEuclideanHOKernel 0 2 1 1 0 < printedHO ∧
      printedHO ≠ dunklEuclideanHOKernel 0 2 1 1 0 := by
  intro printedHO
  have hlt : dunklEuclideanHOKernel 0 2 1 1 0 < printedHO := by
    rw [dunklEuclideanHOKernel_def,
      ite_eq_left_iff.mpr fun h ↦ absurd ⟨by norm_num, by norm_num⟩ h]
    dsimp only [printedHO]
    have hcot : 0 < Real.coth 2 := by
      rw [Real.coth_def]; exact div_pos (Real.cosh_pos _) (Real.sinh_pos_iff.mpr (by norm_num))
    have hpref : 0 < (dunklNormConst 0)⁻¹ * (2 / Real.sinh 2) ^ (1 / 2 : ℝ) := by
      have : 0 < dunklNormConst 0 := dunklNormConst_pos (by norm_num)
      have : 0 < Real.sinh 2 := Real.sinh_pos_iff.mpr (by norm_num)
      positivity
    rw [dunklNormConst_zero] at hpref
    norm_num [dunklKernel_zero] at hpref ⊢
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) hpref
  exact ⟨hlt, hlt.ne'⟩

end Papers.arxiv_2312_12895

end
