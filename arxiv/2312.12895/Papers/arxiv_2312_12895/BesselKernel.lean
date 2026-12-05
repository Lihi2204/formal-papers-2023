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

public import Papers.arxiv_2312_12895.BesselGenerator
public import PaperLib.Analysis.Fourier.BesselHankel.Defs
public import TauCeti.Analysis.SpecialFunctions.BesselI

import PaperLib.Analysis.Fourier.BesselHankel.HeatKernel
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Asymptotics
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Symmetric and Asymmetric Bessel Transition Densities

Formalization of the Bessel transition probability densities (`\eqref{Bdensity}`,
`\eqref{altBdensity}`), strict positivity, continuity, Markov normalization, Chapman–Kolmogorov
convolution (`\eqref{Bconvolution}`), and exact Neumann (`α = -1/2`) and Dirichlet (`α = 1/2`)
kernels from Appendix A and Section 5 of Georg Junker, *"On the Path Integral Formulation of
Wigner-Dunkl Quantum Mechanics"* (`arXiv:2312.12895v1`), under standard Lean axioms.

## Main declarations

* `besselTransitionDensity`: symmetric transition density `b_τ^{(α)}(x, y)` on `ℝ × ℝ`.
* `besselTransitionDensity_eq_besselHeatKernel1D`, `besselTransitionDensity_eq_besselI`:
  canonical bridge to `MeasureTheory.besselHeatKernel1D` and `\eqref{Bdensity}`.
* `besselTransitionDensity_pos`, `continuous_besselTransitionDensity`,
  `integral_mul_besselTransitionDensity`, `besselTransitionDensity_add`: positivity, joint
  continuity, normalization, and Chapman–Kolmogorov identity (`\eqref{Bconvolution}`).
* `besselAsymmDensity`, `besselAsymmDensity_eq_besselI`, `integral_besselAsymmDensity`:
  asymmetric transition density `\tilde{b}_τ^{(α)}(x, y)` (`\eqref{altBdensity}`).
* `besselTransitionDensity_neg_one_half`, `mul_besselTransitionDensity_one_half`,
  `besselTransitionDensity_one_half`: concrete reflected and absorbed Gaussian identities.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal Nat Real

namespace Papers.arxiv_2312_12895

/-- Symmetric Bessel transition density `b_τ^{(α)}(x, y)` (`\eqref{Bdensity}`), defined smoothly
on `ℝ × ℝ` via `Complex.regularizedHGFun 0 {α + 1}` for `τ > 0` and `0` for `τ ≤ 0`. -/
def besselTransitionDensity (α τ x y : ℝ) : ℝ :=
  if 0 < τ then
    (2 * τ) ^ (-(α + 1)) * Real.exp (-(x ^ 2 + y ^ 2) / (2 * τ)) *
      (Complex.regularizedHGFun 0 {((α + 1 : ℝ) : ℂ)} (((x * y / (2 * τ)) ^ 2 : ℝ) : ℂ)).re
  else 0

/-- Definitional unfolding of `besselTransitionDensity`. -/
theorem besselTransitionDensity_def (α τ x y : ℝ) :
    besselTransitionDensity α τ x y =
      if 0 < τ then
        (2 * τ) ^ (-(α + 1)) * Real.exp (-(x ^ 2 + y ^ 2) / (2 * τ)) *
          (Complex.regularizedHGFun 0 {((α + 1 : ℝ) : ℂ)} (((x * y / (2 * τ)) ^ 2 : ℝ) : ℂ)).re
      else 0 := by rfl

/-- Zero value of `besselTransitionDensity` for `τ ≤ 0`. -/
@[simp]
theorem besselTransitionDensity_of_nonpos {α τ : ℝ} (hτ : τ ≤ 0) (x y : ℝ) :
    besselTransitionDensity α τ x y = 0 := by
  simp [besselTransitionDensity_def, not_lt.mpr hτ]

/-- Symmetry of `besselTransitionDensity` in `x` and `y`. -/
theorem besselTransitionDensity_comm (α τ x y : ℝ) :
    besselTransitionDensity α τ x y = besselTransitionDensity α τ y x := by
  simp only [besselTransitionDensity_def, mul_comm x y, add_comm (x ^ 2) (y ^ 2)]

/-- Even parity of `besselTransitionDensity` in `x`. -/
theorem besselTransitionDensity_neg_left (α τ x y : ℝ) :
    besselTransitionDensity α τ (-x) y = besselTransitionDensity α τ x y := by
  simp only [besselTransitionDensity_def, neg_sq, neg_mul, neg_div]

/-- Even parity of `besselTransitionDensity` in `y`. -/
theorem besselTransitionDensity_neg_right (α τ x y : ℝ) :
    besselTransitionDensity α τ x (-y) = besselTransitionDensity α τ x y := by
  simp only [besselTransitionDensity_def, neg_sq, mul_neg, neg_div]

/-- Boundary evaluation `b_τ^{(α)}(0, y)` for `τ > 0`. -/
@[simp]
theorem besselTransitionDensity_zero_left (α : ℝ) {τ : ℝ} (hτ : 0 < τ) (y : ℝ) :
    besselTransitionDensity α τ 0 y =
      (2 * τ) ^ (-(α + 1)) * Real.exp (-y ^ 2 / (2 * τ)) * (Real.Gamma (α + 1))⁻¹ := by
  rw [besselTransitionDensity_def, ite_eq_left_iff.mpr fun h ↦ absurd hτ h]
  have hz : (((0 * y / (2 * τ)) ^ 2 : ℝ) : ℂ) = 0 := by norm_num
  rw [hz, Complex.regularizedHGFun_zero_singleton_ofReal_zero_re]; simp

/-- Boundary evaluation `b_τ^{(α)}(x, 0)` for `τ > 0`. -/
@[simp]
theorem besselTransitionDensity_zero_right (α : ℝ) {τ : ℝ} (hτ : 0 < τ) (x : ℝ) :
    besselTransitionDensity α τ x 0 =
      (2 * τ) ^ (-(α + 1)) * Real.exp (-x ^ 2 / (2 * τ)) * (Real.Gamma (α + 1))⁻¹ := by
  rw [besselTransitionDensity_comm, besselTransitionDensity_zero_left α hτ x]

/-- Bridge between `besselTransitionDensity` and `MeasureTheory.besselHeatKernel1D`
(`τ, x, y > 0`). -/
theorem besselTransitionDensity_eq_besselHeatKernel1D (α : ℝ) {τ x y : ℝ}
    (hτ : 0 < τ) (hx : 0 < x) (hy : 0 < y) :
    besselTransitionDensity α τ x y =
      (1 / 2) * MeasureTheory.besselHeatKernel1D (2 * α + 1) (τ / 2) x y := by
  rw [besselTransitionDensity_def, ite_eq_left_iff.mpr fun h ↦ absurd hτ h,
    MeasureTheory.besselHeatKernel1D_def, show (2 * α + 1 - 1) / 2 = α by ring,
    show -(2 * α + 1 - 1) / 2 = -α by ring, show 2 * (τ / 2) = τ by ring,
    show 4 * (τ / 2) = 2 * τ by ring, Real.besselI_eq_rpow_mul]
  have hxy : 0 < x * y := mul_pos hx hy
  have h2τ : 0 < 2 * τ := by positivity
  have hpow : (x * y) ^ (-α) * (x * y / τ / 2) ^ α = (2 * τ) ^ (-α) := by
    rw [show x * y / τ / 2 = (x * y) / (2 * τ) by ring, Real.div_rpow hxy.le h2τ.le,
      div_eq_mul_inv, ← mul_assoc, ← Real.rpow_add hxy, neg_add_cancel, Real.rpow_zero, one_mul,
      Real.rpow_neg h2τ.le]
  have h2τ_pow : (2 * τ) ^ (-(α + 1)) = τ⁻¹ / 2 * (2 * τ) ^ (-α) := by
    rw [show -(α + 1) = (-1 : ℝ) + (-α) by ring, Real.rpow_add h2τ, Real.rpow_neg_one]; ring
  rw [show (x * y / τ / 2) ^ 2 = (x * y / (2 * τ)) ^ 2 by ring, h2τ_pow, ← hpow]; ring

/-- Explicit modified-Bessel formula `\eqref{Bdensity}` for `τ, x, y > 0`. -/
theorem besselTransitionDensity_eq_besselI (α : ℝ) {τ x y : ℝ}
    (hτ : 0 < τ) (hx : 0 < x) (hy : 0 < y) :
    besselTransitionDensity α τ x y =
      (2 * τ)⁻¹ * (x * y) ^ (-α) * Real.exp (-(x ^ 2 + y ^ 2) / (2 * τ)) *
        Real.besselI α (x * y / τ) := by
  rw [besselTransitionDensity_eq_besselHeatKernel1D α hτ hx hy,
    MeasureTheory.besselHeatKernel1D_def, show (2 * α + 1 - 1) / 2 = α by ring,
    show -(2 * α + 1 - 1) / 2 = -α by ring, show 2 * (τ / 2) = τ by ring,
    show 4 * (τ / 2) = 2 * τ by ring]; ring

/-- Strict positivity of `besselTransitionDensity` for ALL `-1 < α`, `0 < τ`, and `x, y : ℝ`. -/
theorem besselTransitionDensity_pos {α τ : ℝ} (hα : -1 < α) (hτ : 0 < τ) (x y : ℝ) :
    0 < besselTransitionDensity α τ x y := by
  rw [besselTransitionDensity_def, ite_eq_left_iff.mpr fun h ↦ absurd hτ h]
  have hs := Complex.hasSum_regularizedHGFun_zero_singleton_ofReal_re (α + 1)
    ((x * y / (2 * τ)) ^ 2)
  have hF : 0 < (Complex.regularizedHGFun 0 {((α + 1 : ℝ) : ℂ)}
      (((x * y / (2 * τ)) ^ 2 : ℝ) : ℂ)).re :=
    hasSum_lt (f := 0) (i := 0) (fun n ↦ by
      have := Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n] : 0 < α + 1 + n)
      positivity) (by simpa using Real.Gamma_pos_of_pos (by linarith : 0 < α + 1)) hasSum_zero hs
  have h1 : 0 < (2 * τ) ^ (-(α + 1)) := Real.rpow_pos_of_pos (by positivity) _
  have h2 : 0 < Real.exp (-(x ^ 2 + y ^ 2) / (2 * τ)) := Real.exp_pos _
  positivity

/-- Nonnegativity of `besselTransitionDensity` for all `-1 < α` and `τ, x, y : ℝ`. -/
theorem besselTransitionDensity_nonneg {α : ℝ} (hα : -1 < α) (τ x y : ℝ) :
    0 ≤ besselTransitionDensity α τ x y := by
  rcases le_or_gt τ 0 with hτ | hτ
  · simp [hτ]
  · exact (besselTransitionDensity_pos hα hτ x y).le

private lemma continuousAt_besselTransitionDensity {α τ : ℝ} (hτ : 0 < τ) (x y : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ besselTransitionDensity α p.1 p.2.1 p.2.2) (τ, x, y) := by
  have hev : (fun p : ℝ × ℝ × ℝ ↦ (2 * p.1) ^ (-(α + 1)) *
      Real.exp (-(p.2.1 ^ 2 + p.2.2 ^ 2) / (2 * p.1)) *
      (Complex.regularizedHGFun 0 {((α + 1 : ℝ) : ℂ)}
        (((p.2.1 * p.2.2 / (2 * p.1)) ^ 2 : ℝ) : ℂ)).re) =ᶠ[𝓝 (τ, x, y)]
      fun p : ℝ × ℝ × ℝ ↦ besselTransitionDensity α p.1 p.2.1 p.2.2 := by
    filter_upwards [(isOpen_Ioi.preimage continuous_fst).mem_nhds hτ] with p (hp : 0 < p.1)
    rw [besselTransitionDensity_def, ite_eq_left_iff.mpr fun h ↦ absurd hp h]
  refine ContinuousAt.congr ?_ hev
  have hne : 2 * τ ≠ 0 := by positivity
  have hp1 : ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ p.1) (τ, x, y) := continuous_fst.continuousAt
  have hp21 : ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ p.2.1) (τ, x, y) :=
    (continuous_fst.comp continuous_snd).continuousAt
  have hp22 : ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ p.2.2) (τ, x, y) :=
    (continuous_snd.comp continuous_snd).continuousAt
  have h1 := (continuousAt_const.mul hp1).rpow (continuousAt_const (y := -(α + 1))) (Or.inl hne)
  have h2 := Real.continuous_exp.continuousAt.comp
    (f := fun p : ℝ × ℝ × ℝ ↦ -(p.2.1 ^ 2 + p.2.2 ^ 2) / (2 * p.1))
    ((((hp21.pow 2).add (hp22.pow 2)).neg).div (continuousAt_const.mul hp1) hne)
  have h3 := Complex.continuous_regularizedHGFun_zero_singleton_ofReal_re.continuousAt.comp
    (f := fun p : ℝ × ℝ × ℝ ↦ (α + 1, (p.2.1 * p.2.2 / (2 * p.1)) ^ 2))
    ((continuousAt_const (y := α + 1)).prodMk
      (((hp21.mul hp22).div (continuousAt_const.mul hp1) hne).pow 2))
  exact (h1.mul h2).mul h3

/-- Joint continuity of `(τ, x, y) ↦ besselTransitionDensity α τ x y` on `(0, ∞) × ℝ × ℝ`. -/
theorem continuousOn_besselTransitionDensity (α : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ besselTransitionDensity α p.1 p.2.1 p.2.2)
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
  fun p hp ↦ (continuousAt_besselTransitionDensity hp.1 p.2.1 p.2.2).continuousWithinAt

/-- Joint continuity of `(x, y) ↦ besselTransitionDensity α τ x y` on `ℝ × ℝ` for `τ > 0`. -/
theorem continuous_besselTransitionDensity {α τ : ℝ} (hτ : 0 < τ) :
    Continuous fun p : ℝ × ℝ ↦ besselTransitionDensity α τ p.1 p.2 :=
  continuous_iff_continuousAt.mpr fun p ↦
    (continuousAt_besselTransitionDensity hτ p.1 p.2).comp
      (f := fun q : ℝ × ℝ ↦ (τ, q.1, q.2)) (by fun_prop)

private lemma besselTransitionDensity_le_gauss {α τ : ℝ} (hα : -1 < α) (hτ : 0 < τ) (R : ℝ) :
    ∃ K > 0, ∀ z ∈ Set.Icc (-R) R, ∀ y : ℝ,
      besselTransitionDensity α τ z y ≤ K * Real.exp (-y ^ 2 / (4 * τ)) := by
  obtain ⟨_, c₂, _, hc₂, hbd⟩ := Real.exists_besselI_bounds hα
  let C : ℝ := max (Real.Gamma (α + 1))⁻¹ (2 ^ (α + 1) * c₂)
  have hC : 0 < C := lt_max_of_lt_left (inv_pos.mpr (Real.Gamma_pos_of_pos (by linarith)))
  have hF_le : ∀ w : ℝ, 0 ≤ w →
      (Complex.regularizedHGFun 0 {((α + 1 : ℝ) : ℂ)} (((w / 2) ^ 2 : ℝ) : ℂ)).re ≤
        C * Real.exp (3 / 2 * w) := by
    intro w hw
    rcases hw.eq_or_lt with rfl | hw0
    · have hz : (((0 / 2 : ℝ) ^ 2 : ℝ) : ℂ) = 0 := by norm_num
      rw [hz, Complex.regularizedHGFun_zero_singleton_ofReal_zero_re, mul_zero, Real.exp_zero,
        mul_one]; exact le_max_left _ _
    · have hw2 : 0 < w / 2 := half_pos hw0
      have hF_eq : (Complex.regularizedHGFun 0 {((α + 1 : ℝ) : ℂ)}
          (((w / 2) ^ 2 : ℝ) : ℂ)).re = (w / 2) ^ (-α) * Real.besselI α w := by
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

/-- Integrability of `y ↦ 2 * y ^ (2 * α + 1) * besselTransitionDensity α τ x y` on `(0, ∞)`. -/
theorem integrableOn_mul_besselTransitionDensity {α τ : ℝ} (hα : -1 < α) (hτ : 0 < τ) (x : ℝ) :
    IntegrableOn (fun y : ℝ ↦ 2 * y ^ (2 * α + 1) * besselTransitionDensity α τ x y)
      (Set.Ioi 0) volume := by
  obtain ⟨K, _, hK⟩ := besselTransitionDensity_le_gauss hα hτ |x|
  have hdom := (integrableOn_rpow_mul_exp_neg_mul_sq (by positivity : 0 < (4 * τ)⁻¹)
    (by linarith : -1 < 2 * α + 1)).const_mul (2 * K)
  have hc : Continuous (fun y : ℝ ↦ besselTransitionDensity α τ x y) :=
    (continuous_besselTransitionDensity hτ).comp (f := fun y : ℝ ↦ (x, y)) (by fun_prop)
  refine hdom.mono' (((measurable_const.mul (measurable_id.pow_const _)).mul
    hc.measurable).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (besselTransitionDensity_nonneg hα τ x y))]
  calc 2 * y ^ (2 * α + 1) * besselTransitionDensity α τ x y
      ≤ 2 * y ^ (2 * α + 1) * (K * Real.exp (-y ^ 2 / (4 * τ))) := by
        gcongr; exact hK x ⟨neg_abs_le x, le_abs_self x⟩ y
    _ = 2 * K * (y ^ (2 * α + 1) * Real.exp (-(4 * τ)⁻¹ * y ^ 2)) := by
        rw [show -(4 * τ)⁻¹ * y ^ 2 = -y ^ 2 / (4 * τ) by ring]; ring

/-- Exact Markov normalization of `besselTransitionDensity` on `(0, ∞)` for ALL `-1 < α`,
`0 < τ`, and `x : ℝ`. -/
theorem integral_mul_besselTransitionDensity {α τ : ℝ} (hα : -1 < α) (hτ : 0 < τ) (x : ℝ) :
    ∫ y in Set.Ioi (0 : ℝ), 2 * y ^ (2 * α + 1) * besselTransitionDensity α τ x y = 1 := by
  wlog! hx0 : 0 ≤ x
  · simpa [besselTransitionDensity_neg_left] using this hα hτ (-x) (by linarith)
  rcases hx0.eq_or_lt with rfl | hx
  · have hcongr : ∫ y in Set.Ioi (0 : ℝ), 2 * y ^ (2 * α + 1) * besselTransitionDensity α τ 0 y =
        2 * (2 * τ) ^ (-(α + 1)) * (Real.Gamma (α + 1))⁻¹ *
          ∫ y in Set.Ioi (0 : ℝ), y ^ (2 * α + 1) * Real.exp (-(2 * τ)⁻¹ * y ^ 2) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
      rw [besselTransitionDensity_zero_left α hτ y,
        show -(2 * τ)⁻¹ * y ^ 2 = -y ^ 2 / (2 * τ) by ring]; ring
    rw [hcongr, MeasureTheory.integral_rpow_mul_exp_neg_mul_sq_Ioi
      (by linarith : -1 < 2 * α + 1) (by positivity : 0 < (2 * τ)⁻¹),
      show (2 * α + 1 + 1) / 2 = α + 1 by ring,
      show -(2 * α + 1 + 1) / 2 = -(α + 1) by ring,
      Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv]
    have hΓ : Real.Gamma (α + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have h2τ : (2 * τ) ^ (α + 1) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
    field_simp [hΓ, h2τ]
  · have hcongr : ∫ y in Set.Ioi (0 : ℝ), 2 * y ^ (2 * α + 1) * besselTransitionDensity α τ x y =
        ∫ y in Set.Ioi (0 : ℝ),
          MeasureTheory.besselHeatKernel1D (2 * α + 1) (τ / 2) x y * y ^ (2 * α + 1) :=
      setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ by
        rw [besselTransitionDensity_eq_besselHeatKernel1D α hτ hx hy]; ring
    rw [hcongr]
    exact MeasureTheory.integral_besselHeatKernel1D_mul_rpow
      (by linarith : -1 < 2 * α + 1) (half_pos hτ) hx

/-- Exact Markov normalization of `besselTransitionDensity` against `besselSpeedMeasure`. -/
theorem integral_besselTransitionDensity_speedMeasure {α τ : ℝ} (hα : -1 < α) (hτ : 0 < τ)
    (x : ℝ) :
    ∫ y, besselTransitionDensity α τ x y ∂(besselSpeedMeasure α) = 1 := by
  rw [integral_besselSpeedMeasure_eq_setIntegral]
  simpa [smul_eq_mul] using integral_mul_besselTransitionDensity hα hτ x

private lemma besselTransitionDensity_add_of_pos {α τ₁ τ₂ : ℝ} (hα : -1 < α)
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) {z x : ℝ} (hz : 0 < z) (hx : 0 < x) :
    besselTransitionDensity α (τ₁ + τ₂) z x =
      ∫ y in Set.Ioi (0 : ℝ),
        2 * y ^ (2 * α + 1) * besselTransitionDensity α τ₂ z y *
          besselTransitionDensity α τ₁ y x := by
  have hck := MeasureTheory.besselHeatKernel1D_add
    (by linarith : -1 < 2 * α + 1) (half_pos hτ₂) (half_pos hτ₁) hz hx
  rw [MeasureTheory.integral_besselMeasure1DSub_eq_setIntegral (2 * α + 1)
    (fun w ↦ besselHeatKernel1D (2 * α + 1) (τ₂ / 2) z w *
      besselHeatKernel1D (2 * α + 1) (τ₁ / 2) w x)] at hck
  have h1 : besselTransitionDensity α (τ₁ + τ₂) z x =
      (1 / 2) * MeasureTheory.besselHeatKernel1D (2 * α + 1) (τ₂ / 2 + τ₁ / 2) z x := by
    rw [show τ₂ / 2 + τ₁ / 2 = (τ₁ + τ₂) / 2 by ring]
    exact besselTransitionDensity_eq_besselHeatKernel1D α (add_pos hτ₁ hτ₂) hz hx
  rw [h1, hck, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
  rw [besselTransitionDensity_eq_besselHeatKernel1D α hτ₂ hz hy,
    besselTransitionDensity_eq_besselHeatKernel1D α hτ₁ hy hx, smul_eq_mul]; ring

private lemma besselTransitionDensity_add_zero_left {α τ₁ τ₂ : ℝ} (hα : -1 < α)
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (x : ℝ)
    (hpos : ∀ z : ℝ, 0 < z →
      besselTransitionDensity α (τ₁ + τ₂) z x =
        ∫ y in Set.Ioi (0 : ℝ),
          2 * y ^ (2 * α + 1) * besselTransitionDensity α τ₂ z y *
            besselTransitionDensity α τ₁ y x) :
    besselTransitionDensity α (τ₁ + τ₂) 0 x =
      ∫ y in Set.Ioi (0 : ℝ),
        2 * y ^ (2 * α + 1) * besselTransitionDensity α τ₂ 0 y *
          besselTransitionDensity α τ₁ y x := by
  obtain ⟨K₂, _, hK₂⟩ := besselTransitionDensity_le_gauss hα hτ₂ 1
  obtain ⟨K₁, _, hK₁⟩ := besselTransitionDensity_le_gauss hα hτ₁ |x|
  let a : ℝ := (4 * τ₂)⁻¹ + (4 * τ₁)⁻¹
  let bound : ℝ → ℝ := fun y ↦ (2 * K₂ * K₁) * (y ^ (2 * α + 1) * Real.exp (-a * y ^ 2))
  let seq : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hseq_tend : Tendsto seq atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let F : ℕ → ℝ → ℝ := fun n y ↦ 2 * y ^ (2 * α + 1) *
    besselTransitionDensity α τ₂ (seq n) y * besselTransitionDensity α τ₁ y x
  have hc2 : Continuous (fun y : ℝ ↦ besselTransitionDensity α τ₁ y x) :=
    (continuous_besselTransitionDensity hτ₁).comp (f := fun y : ℝ ↦ (y, x)) (by fun_prop)
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) (volume.restrict (Set.Ioi 0)) := fun n ↦ by
    have hc1 : Continuous (fun y : ℝ ↦ besselTransitionDensity α τ₂ (seq n) y) :=
      (continuous_besselTransitionDensity hτ₂).comp (f := fun y : ℝ ↦ (seq n, y)) (by fun_prop)
    exact (((measurable_const.mul (measurable_id.pow_const _)).mul hc1.measurable).mul
      hc2.measurable).aestronglyMeasurable
  have hF_bound : ∀ n : ℕ, ∀ᵐ y ∂(volume.restrict (Set.Ioi 0)), ‖F n y‖ ≤ bound y := fun n ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
    have hsn : 0 < seq n := by dsimp [seq]; positivity
    have hnn : 0 ≤ F n y := mul_nonneg (mul_nonneg (by positivity)
      (besselTransitionDensity_nonneg hα τ₂ (seq n) y)) (besselTransitionDensity_nonneg hα τ₁ y x)
    rw [Real.norm_of_nonneg hnn]
    have h1 := hK₂ (seq n) ⟨by linarith, inv_le_one_of_one_le₀ (by linarith)⟩ y
    have h2 : besselTransitionDensity α τ₁ y x ≤ K₁ * Real.exp (-y ^ 2 / (4 * τ₁)) := by
      rw [besselTransitionDensity_comm]; exact hK₁ x ⟨neg_abs_le x, le_abs_self x⟩ y
    calc F n y
        ≤ 2 * y ^ (2 * α + 1) * (K₂ * Real.exp (-y ^ 2 / (4 * τ₂))) *
            besselTransitionDensity α τ₁ y x :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity))
            (besselTransitionDensity_nonneg hα τ₁ y x)
      _ ≤ 2 * y ^ (2 * α + 1) * (K₂ * Real.exp (-y ^ 2 / (4 * τ₂))) *
            (K₁ * Real.exp (-y ^ 2 / (4 * τ₁))) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = bound y := by
          dsimp [bound, a]
          rw [show 2 * y ^ (2 * α + 1) * (K₂ * Real.exp (-y ^ 2 / (4 * τ₂))) *
              (K₁ * Real.exp (-y ^ 2 / (4 * τ₁))) =
              2 * K₂ * K₁ * (y ^ (2 * α + 1) *
                (Real.exp (-y ^ 2 / (4 * τ₂)) * Real.exp (-y ^ 2 / (4 * τ₁)))) by ring,
            ← Real.exp_add]
          ring_nf
  have hrhs := MeasureTheory.tendsto_integral_of_dominated_convergence bound hF_meas
    ((integrableOn_rpow_mul_exp_neg_mul_sq (by positivity)
      (by linarith : -1 < 2 * α + 1)).const_mul _) hF_bound (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y _
      have hc : Continuous (fun z' : ℝ ↦ besselTransitionDensity α τ₂ z' y) :=
        (continuous_besselTransitionDensity hτ₂).comp (f := fun z' : ℝ ↦ (z', y)) (by fun_prop)
      exact (tendsto_const_nhds.mul (hc.continuousAt.tendsto.comp hseq_tend)).mul
        tendsto_const_nhds)
  have hlhs : Tendsto (fun n ↦ ∫ y in Set.Ioi (0 : ℝ), F n y) atTop
      (𝓝 (besselTransitionDensity α (τ₁ + τ₂) 0 x)) := by
    rw [show (fun n ↦ ∫ y in Set.Ioi (0 : ℝ), F n y) =
        fun n ↦ besselTransitionDensity α (τ₁ + τ₂) (seq n) x from
      funext fun n ↦ (hpos (seq n) (by dsimp [seq]; positivity)).symm]
    exact ((continuous_besselTransitionDensity (add_pos hτ₁ hτ₂)).comp
      (f := fun z' : ℝ ↦ (z', x)) (by fun_prop)).continuousAt.tendsto.comp hseq_tend
  exact tendsto_nhds_unique hlhs hrhs

/-- **Chapman–Kolmogorov convolution identity (`\eqref{Bconvolution}`)** for ALL `-1 < α`,
`0 < τ₁`, `0 < τ₂`, and ALL `z, x : ℝ` (including `z = 0` and `x = 0`). -/
theorem besselTransitionDensity_add {α τ₁ τ₂ : ℝ} (hα : -1 < α)
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (z x : ℝ) :
    besselTransitionDensity α (τ₁ + τ₂) z x =
      ∫ y in Set.Ioi (0 : ℝ),
        2 * y ^ (2 * α + 1) * besselTransitionDensity α τ₂ z y *
          besselTransitionDensity α τ₁ y x := by
  wlog! hz0 : 0 ≤ z
  · simpa [besselTransitionDensity_neg_left] using this hα hτ₁ hτ₂ (-z) x (by linarith)
  wlog! hx0 : 0 ≤ x
  · simpa [besselTransitionDensity_neg_right] using this hα hτ₁ hτ₂ z (-x) hz0 (by linarith)
  have hright_pos : ∀ (z' x' : ℝ), 0 ≤ z' → 0 < x' →
      besselTransitionDensity α (τ₁ + τ₂) z' x' =
        ∫ y in Set.Ioi (0 : ℝ),
          2 * y ^ (2 * α + 1) * besselTransitionDensity α τ₂ z' y *
            besselTransitionDensity α τ₁ y x' := fun z' x' hz' hx' ↦ by
    rcases hz'.eq_or_lt with rfl | hz'_pos
    · exact besselTransitionDensity_add_zero_left hα hτ₁ hτ₂ x'
        fun u hu ↦ besselTransitionDensity_add_of_pos hα hτ₁ hτ₂ hu hx'
    · exact besselTransitionDensity_add_of_pos hα hτ₁ hτ₂ hz'_pos hx'
  rcases hx0.eq_or_lt with rfl | hx_pos
  · rw [add_comm τ₁ τ₂, besselTransitionDensity_comm]
    rw [besselTransitionDensity_add_zero_left hα hτ₂ hτ₁ z fun u hu ↦ by
      rw [add_comm τ₂ τ₁, besselTransitionDensity_comm]
      have hcongr : ∫ y in Set.Ioi (0 : ℝ), 2 * y ^ (2 * α + 1) *
            besselTransitionDensity α τ₁ u y * besselTransitionDensity α τ₂ y z =
          ∫ y in Set.Ioi (0 : ℝ), 2 * y ^ (2 * α + 1) *
            besselTransitionDensity α τ₂ z y * besselTransitionDensity α τ₁ y u :=
        setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by
          rw [besselTransitionDensity_comm α τ₂ y z, besselTransitionDensity_comm α τ₁ u y]; ring
      rw [hcongr]; exact hright_pos z u hz0 hu]
    exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by
      rw [besselTransitionDensity_comm α τ₁ 0 y, besselTransitionDensity_comm α τ₂ y z]; ring
  · exact hright_pos z x hz0 hx_pos

/-- **Chapman–Kolmogorov identity** against `besselSpeedMeasure`. -/
theorem besselTransitionDensity_add_speedMeasure {α τ₁ τ₂ : ℝ} (hα : -1 < α)
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (z x : ℝ) :
    besselTransitionDensity α (τ₁ + τ₂) z x =
      ∫ y, besselTransitionDensity α τ₂ z y * besselTransitionDensity α τ₁ y x
        ∂(besselSpeedMeasure α) := by
  rw [integral_besselSpeedMeasure_eq_setIntegral, besselTransitionDensity_add hα hτ₁ hτ₂ z x]
  exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by rw [smul_eq_mul]; ring

/-- Asymmetric Bessel transition density `\tilde{b}_τ^{(α)}(x, y)` (`\eqref{altBdensity}`). -/
def besselAsymmDensity (α τ x y : ℝ) : ℝ :=
  2 * x ^ (2 * α + 1) * besselTransitionDensity α τ x y

/-- Definitional unfolding of `besselAsymmDensity`. -/
theorem besselAsymmDensity_def (α τ x y : ℝ) :
    besselAsymmDensity α τ x y = 2 * x ^ (2 * α + 1) * besselTransitionDensity α τ x y := by rfl

/-- Explicit modified-Bessel formula `\eqref{altBdensity}` for `τ, x, y > 0`. -/
theorem besselAsymmDensity_eq_besselI (α : ℝ) {τ x y : ℝ}
    (hτ : 0 < τ) (hx : 0 < x) (hy : 0 < y) :
    besselAsymmDensity α τ x y =
      (x / τ) * (x / y) ^ α * Real.exp (-(x ^ 2 + y ^ 2) / (2 * τ)) *
        Real.besselI α (x * y / τ) := by
  rw [besselAsymmDensity_def, besselTransitionDensity_eq_besselI α hτ hx hy]
  have hpow : x ^ (2 * α + 1) * (x * y) ^ (-α) = x * (x / y) ^ α := by
    rw [Real.mul_rpow hx.le hy.le, Real.div_rpow hx.le hy.le, Real.rpow_add_one hx.ne',
      Real.rpow_neg hx.le, Real.rpow_neg hy.le,
      show x ^ (2 * α) = x ^ α * x ^ α by rw [← Real.rpow_add hx]; congr 1; ring]
    field_simp [(Real.rpow_pos_of_pos hx _).ne']
  calc 2 * x ^ (2 * α + 1) * ((2 * τ)⁻¹ * (x * y) ^ (-α) *
          Real.exp (-(x ^ 2 + y ^ 2) / (2 * τ)) * Real.besselI α (x * y / τ))
      = 2 * (2 * τ)⁻¹ * (x ^ (2 * α + 1) * (x * y) ^ (-α)) *
          Real.exp (-(x ^ 2 + y ^ 2) / (2 * τ)) * Real.besselI α (x * y / τ) := by ring
    _ = _ := by rw [hpow]; field_simp [hτ.ne']

/-- Exact normalization `∫ x in Ioi 0, \tilde{b}_τ^{(α)}(x, y) dx = 1` (`-1 < α`, `0 < τ`). -/
theorem integral_besselAsymmDensity {α τ : ℝ} (hα : -1 < α) (hτ : 0 < τ) (y : ℝ) :
    ∫ x in Set.Ioi (0 : ℝ), besselAsymmDensity α τ x y = 1 := by
  have hcongr : ∫ x in Set.Ioi (0 : ℝ), besselAsymmDensity α τ x y =
      ∫ x in Set.Ioi (0 : ℝ), 2 * x ^ (2 * α + 1) * besselTransitionDensity α τ y x :=
    setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
      rw [besselAsymmDensity_def, besselTransitionDensity_comm]
  rw [hcongr]
  exact integral_mul_besselTransitionDensity hα hτ y

private lemma eq_of_continuous_on_pos_quadrant (f g : ℝ → ℝ → ℝ)
    (hf : Continuous fun p : ℝ × ℝ ↦ f p.1 p.2)
    (hg : Continuous fun p : ℝ × ℝ ↦ g p.1 p.2)
    (hpos : ∀ a b : ℝ, 0 < a → 0 < b → f a b = g a b) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    f x y = g x y := by
  have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hseq : Tendsto (fun n : ℕ ↦ (x + ((n : ℝ) + 1)⁻¹, y + ((n : ℝ) + 1)⁻¹)) atTop
      (𝓝 (x, y)) := by
    rw [nhds_prod_eq]
    simpa using ((tendsto_const_nhds (x := x)).add h0).prodMk
      ((tendsto_const_nhds (x := y)).add h0)
  exact tendsto_nhds_unique (hf.continuousAt.tendsto.comp hseq)
    ((hg.continuousAt.tendsto.comp hseq).congr fun n ↦
      have hinv : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
      (hpos (x + ((n : ℝ) + 1)⁻¹) (y + ((n : ℝ) + 1)⁻¹) (by linarith) (by linarith)).symm)

/-- Concrete Neumann (`α = -1 / 2`) reflected-Gaussian transition density on all of `ℝ × ℝ`. -/
theorem besselTransitionDensity_neg_one_half {τ : ℝ} (hτ : 0 < τ) (x y : ℝ) :
    besselTransitionDensity (-1 / 2) τ x y =
      (Real.sqrt (2 * Real.pi * τ))⁻¹ *
        (Real.exp (-(x - y) ^ 2 / (2 * τ)) + Real.exp (-(x + y) ^ 2 / (2 * τ))) / 2 := by
  wlog! hx : 0 ≤ x
  · have h := this hτ (-x) y (by linarith)
    rw [besselTransitionDensity_neg_left, show (-x - y) ^ 2 = (x + y) ^ 2 by ring,
      show (-x + y) ^ 2 = (x - y) ^ 2 by ring,
      add_comm (Real.exp (-(x + y) ^ 2 / (2 * τ)))] at h
    exact h
  wlog! hy : 0 ≤ y
  · have h := this hτ x (-y) hx (by linarith)
    rw [besselTransitionDensity_neg_right, show (x - -y) ^ 2 = (x + y) ^ 2 by ring,
      show (x + -y) ^ 2 = (x - y) ^ 2 by ring,
      add_comm (Real.exp (-(x + y) ^ 2 / (2 * τ)))] at h
    exact h
  refine eq_of_continuous_on_pos_quadrant
    (fun a b ↦ besselTransitionDensity (-1 / 2) τ a b)
    (fun a b ↦ (Real.sqrt (2 * Real.pi * τ))⁻¹ *
      (Real.exp (-(a - b) ^ 2 / (2 * τ)) + Real.exp (-(a + b) ^ 2 / (2 * τ))) / 2)
    (continuous_besselTransitionDensity hτ) (by fun_prop) (fun a b ha hb ↦ ?_) hx hy
  rw [besselTransitionDensity_eq_besselHeatKernel1D (-1 / 2) hτ ha hb,
    show 2 * (-1 / 2 : ℝ) + 1 = 0 by norm_num,
    MeasureTheory.besselHeatKernel1D_zero (half_pos hτ) ha hb,
    show 4 * Real.pi * (τ / 2) = 2 * Real.pi * τ by ring, show 4 * (τ / 2) = 2 * τ by ring]
  ring

/-- Concrete Dirichlet (`α = 1 / 2`) absorbed-Gaussian identity on all of `ℝ × ℝ`. -/
theorem mul_besselTransitionDensity_one_half {τ : ℝ} (hτ : 0 < τ) (x y : ℝ) :
    x * y * besselTransitionDensity (1 / 2) τ x y =
      (Real.sqrt (2 * Real.pi * τ))⁻¹ *
        (Real.exp (-(x - y) ^ 2 / (2 * τ)) - Real.exp (-(x + y) ^ 2 / (2 * τ))) / 2 := by
  wlog! hx : 0 ≤ x
  · have h := this hτ (-x) y (by linarith)
    rw [besselTransitionDensity_neg_left, show (-x - y) ^ 2 = (x + y) ^ 2 by ring,
      show (-x + y) ^ 2 = (x - y) ^ 2 by ring] at h; linarith
  wlog! hy : 0 ≤ y
  · have h := this hτ x (-y) hx (by linarith)
    rw [besselTransitionDensity_neg_right, show (x - -y) ^ 2 = (x + y) ^ 2 by ring,
      show (x + -y) ^ 2 = (x - y) ^ 2 by ring] at h; linarith
  refine eq_of_continuous_on_pos_quadrant
    (fun a b ↦ a * b * besselTransitionDensity (1 / 2) τ a b)
    (fun a b ↦ (Real.sqrt (2 * Real.pi * τ))⁻¹ *
      (Real.exp (-(a - b) ^ 2 / (2 * τ)) - Real.exp (-(a + b) ^ 2 / (2 * τ))) / 2)
    ((continuous_fst.mul continuous_snd).mul (continuous_besselTransitionDensity hτ))
    (by fun_prop) (fun a b ha hb ↦ ?_) hx hy
  have hab : 0 < a * b := mul_pos ha hb
  have hs : Real.sqrt (a * b) ≠ 0 := (Real.sqrt_pos.mpr hab).ne'
  have hpow : a * b * (a * b) ^ (-(1 / 2 : ℝ)) = Real.sqrt (a * b) := by
    rw [Real.rpow_neg hab.le, ← Real.sqrt_eq_rpow, mul_inv_eq_iff_eq_mul₀ hs,
      Real.mul_self_sqrt hab.le]
  have hsqrt_prod : Real.sqrt (a * b) * Real.sqrt (2 / (Real.pi * (a * b / τ))) =
      Real.sqrt (2 * τ / Real.pi) := by
    rw [← Real.sqrt_mul hab.le]; congr 1; field_simp [hab.ne', hτ.ne', Real.pi_ne_zero]
  have hsqrt_pref : (2 * τ)⁻¹ * Real.sqrt (2 * τ / Real.pi) =
      (Real.sqrt (2 * Real.pi * τ))⁻¹ := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity), inv_pow, Real.sq_sqrt (by positivity)]
    field_simp [hτ.ne', Real.pi_ne_zero]
  rw [besselTransitionDensity_eq_besselI (1 / 2) hτ ha hb,
    Real.besselI_one_half (by positivity : 0 < a * b / τ), Real.sinh_eq]
  calc a * b * ((2 * τ)⁻¹ * (a * b) ^ (-(1 / 2 : ℝ)) * Real.exp (-(a ^ 2 + b ^ 2) / (2 * τ)) *
          (Real.sqrt (2 / (Real.pi * (a * b / τ))) *
            ((Real.exp (a * b / τ) - Real.exp (-(a * b / τ))) / 2)))
      = (2 * τ)⁻¹ * (a * b * (a * b) ^ (-(1 / 2 : ℝ))) *
          Real.sqrt (2 / (Real.pi * (a * b / τ))) *
          ((Real.exp (a * b / τ) - Real.exp (-(a * b / τ))) *
            Real.exp (-(a ^ 2 + b ^ 2) / (2 * τ)) / 2) := by ring
    _ = (Real.sqrt (2 * Real.pi * τ))⁻¹ *
          (Real.exp (-(a - b) ^ 2 / (2 * τ)) - Real.exp (-(a + b) ^ 2 / (2 * τ))) / 2 := by
        rw [hpow, mul_assoc (2 * τ)⁻¹, hsqrt_prod, hsqrt_pref, sub_mul, ← Real.exp_add,
          ← Real.exp_add,
          show a * b / τ + -(a ^ 2 + b ^ 2) / (2 * τ) = -(a - b) ^ 2 / (2 * τ) by ring,
          show -(a * b / τ) + -(a ^ 2 + b ^ 2) / (2 * τ) = -(a + b) ^ 2 / (2 * τ) by ring]
        ring

/-- Concrete Dirichlet (`α = 1 / 2`) transition density formula for `x ≠ 0, y ≠ 0`. -/
theorem besselTransitionDensity_one_half {τ : ℝ} (hτ : 0 < τ) {x y : ℝ}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    besselTransitionDensity (1 / 2) τ x y =
      (x * y)⁻¹ * (Real.sqrt (2 * Real.pi * τ))⁻¹ *
        (Real.exp (-(x - y) ^ 2 / (2 * τ)) - Real.exp (-(x + y) ^ 2 / (2 * τ))) / 2 := by
  have h := mul_besselTransitionDensity_one_half hτ x y
  calc besselTransitionDensity (1 / 2) τ x y =
        (x * y)⁻¹ * (x * y * besselTransitionDensity (1 / 2) τ x y) := by field_simp [hx, hy]
    _ = _ := by rw [h]; ring

end Papers.arxiv_2312_12895

end
