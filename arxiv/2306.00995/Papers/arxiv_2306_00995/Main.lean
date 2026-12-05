module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Louis Krivine, "A note about
   Grothendieck's constant", arXiv:2306.00995, https://arxiv.org/abs/2306.00995v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
public import Papers.arxiv_2306_00995.Bound
public import Papers.arxiv_2306_00995.Reduction

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Main Theorem and Probabilistic-Analytic Synthesis for Krivine's Construction

Complete synthesis of Jean-Louis Krivine's note *"A note about Grothendieck's constant"*
(`arXiv:2306.00995v1`) under standard Lean axioms.

We verify the joint Gaussian coordinate model (`main.tex:58-59`), establish real oddness,
real analyticity at `0`, uniqueness of the complex-analytic continuation on `unitStrip`, and
reality of `Φ_{F,G}(i) / i` (`main.tex:70-76`), verify the `H₂` Hermite polynomial identity
(`main.tex:90`), prove the `ε = 0` sharpness equality `(2 / π) ln(1 + √2)`, and assemble
Krivine's explicit `n = 3`, `ε = 57 / 500` (`η = 0.228`) construction proving the main theorem
(`\label{contr}`, `main.tex:79-82`).

## Main declarations

* `iIndepFun_coordPair_jointBivariateStdGaussian`, `map_coordPair_jointBivariateStdGaussian`,
  `map_fst_coord_jointBivariateStdGaussian`, `map_snd_coord_jointBivariateStdGaussian`,
  `integral_coord_mul_jointBivariateStdGaussian`: independence, standard normal marginals, and
  covariance `𝔼[Xᵢ Yᵢ] = t` of the `n` coordinate pairs under `jointBivariateStdGaussian n t`.
* `phiReal_neg`, `analyticAt_phiReal_zero`, `eqOn_phiComplex_of_analyticOnNhd`,
  `im_phiComplex_I_div_I_eq_zero`, `re_phiComplex_I_div_I_eq_phiIDivI`: parity, analyticity
  around `0`, uniqueness of analytic continuation to `unitStrip`, and reality of `Φ_{F,G}(i) / i`.
* `hermiteTwo_eq_aeval_hermite`: probabilist's `H₂` Hermite polynomial identity.
* `phiIDivI_krivine_zero`, `krivineReducedIntegral_zero`: baseline sharpness witness at `ε = 0`
  achieving equality `(2 / π) ln(1 + √2)`.
* `phiIDivI_krivine_gt_two_div_pi_mul_log`, `phiComplex_krivine_I_div_I_gt`,
  `exists_odd_measurable_phiIDivI_gt_two_div_pi_mul_log`,
  `exists_odd_phiIDivI_gt_two_div_pi_mul_log`: explicit `n = 3` witness and main existence
  theorem exceeding `(2 / π) ln(1 + √2)`.

## Source correspondence

* `main.tex:58-59`:
  `iIndepFun_coordPair_jointBivariateStdGaussian`, `map_coordPair_jointBivariateStdGaussian`,
  `map_fst_coord_jointBivariateStdGaussian`, `map_snd_coord_jointBivariateStdGaussian`,
  `integral_coord_mul_jointBivariateStdGaussian`.
* `main.tex:70-76`:
  `phiReal_neg`, `analyticAt_phiReal_zero`, `eqOn_phiComplex_of_analyticOnNhd`,
  `im_phiComplex_I_div_I_eq_zero`, `re_phiComplex_I_div_I_eq_phiIDivI`.
* `main.tex:79-82`:
  `exists_odd_measurable_phiIDivI_gt_two_div_pi_mul_log`,
  `exists_odd_phiIDivI_gt_two_div_pi_mul_log`, `phiIDivI_krivine_gt_two_div_pi_mul_log`,
  `phiComplex_krivine_I_div_I_gt`.
* `main.tex:90`: `hermiteTwo_eq_aeval_hermite`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Complex Filter Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2306_00995

/-! ### Coordinate Model Verification (`main.tex:58-59`) -/

private lemma measurable_pairToEuclidean (n : ℕ) :
    Measurable (fun w : Fin n → ℝ × ℝ ↦
      (WithLp.toLp 2 (fun i ↦ (w i).1), WithLp.toLp 2 (fun i ↦ (w i).2))) := by
  refine ((PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i))).prodMk ?_
  exact (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun i ↦ measurable_snd.comp (measurable_pi_apply i))

private lemma measurable_coordPair (n : ℕ) (i : Fin n) :
    Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ (p.1 i, p.2 i)) :=
  ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp measurable_fst).prodMk
    ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp measurable_snd)

/-- `jointBivariateStdGaussian n t` is a probability measure on `ℝⁿ × ℝⁿ`. -/
instance isProbabilityMeasure_jointBivariateStdGaussian (n : ℕ) (t : ℝ) :
    IsProbabilityMeasure (jointBivariateStdGaussian n t) := by
  rw [jointBivariateStdGaussian_def]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_pairToEuclidean n).aemeasurable).2
    inferInstance

/-- Each coordinate pair `p ↦ (p.1 i, p.2 i)` under `jointBivariateStdGaussian n t` has law
`bivariateStdGaussian t`. -/
theorem map_coordPair_jointBivariateStdGaussian (n : ℕ) (t : ℝ) (i : Fin n) :
    (jointBivariateStdGaussian n t).map (fun p ↦ (p.1 i, p.2 i)) = bivariateStdGaussian t := by
  rw [jointBivariateStdGaussian_def,
    Measure.map_map (measurable_coordPair n i) (measurable_pairToEuclidean n)]
  have hcomp : ((fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ (p.1 i, p.2 i)) ∘
      (fun w : Fin n → ℝ × ℝ ↦
        (WithLp.toLp 2 (fun j ↦ (w j).1), WithLp.toLp 2 (fun j ↦ (w j).2)))) =
      Function.eval i := by
    funext w
    rfl
  rw [hcomp]
  exact (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ bivariateStdGaussian t) i).map_eq

/-- Under `jointBivariateStdGaussian n t`, the `n` coordinate pairs `p ↦ (p.1 i, p.2 i)` are
mutually independent. -/
theorem iIndepFun_coordPair_jointBivariateStdGaussian (n : ℕ) (t : ℝ) :
    iIndepFun
      (fun (i : Fin n) (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦ (p.1 i, p.2 i))
      (jointBivariateStdGaussian n t) := by
  rw [iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (measurable_coordPair n i).aemeasurable]
  simp_rw [map_coordPair_jointBivariateStdGaussian]
  have hm : Measurable
      (fun (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (i : Fin n) ↦
        (p.1 i, p.2 i)) :=
    measurable_pi_iff.mpr (measurable_coordPair n)
  rw [jointBivariateStdGaussian_def, Measure.map_map hm (measurable_pairToEuclidean n)]
  have hid : ((fun (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (i : Fin n) ↦
        (p.1 i, p.2 i)) ∘
      (fun w : Fin n → ℝ × ℝ ↦
        (WithLp.toLp 2 (fun j ↦ (w j).1), WithLp.toLp 2 (fun j ↦ (w j).2)))) = id := by
    funext w i
    rfl
  rw [hid, Measure.map_id]

/-- Each first coordinate `p ↦ p.1 i` has standard normal marginal law `gaussianReal 0 1`. -/
theorem map_fst_coord_jointBivariateStdGaussian (n : ℕ) (t : ℝ) (i : Fin n) :
    (jointBivariateStdGaussian n t).map (fun p ↦ p.1 i) = gaussianReal 0 1 := by
  have hfst : (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ p.1 i) =
      Prod.fst ∘ (fun p ↦ (p.1 i, p.2 i)) := rfl
  rw [hfst, ← Measure.map_map measurable_fst (measurable_coordPair n i),
    map_coordPair_jointBivariateStdGaussian, map_fst_bivariateStdGaussian]

/-- For `t ∈ [-1, 1]`, each second coordinate `p ↦ p.2 i` has standard normal marginal law
`gaussianReal 0 1`. -/
theorem map_snd_coord_jointBivariateStdGaussian (n : ℕ) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1)
    (i : Fin n) :
    (jointBivariateStdGaussian n t).map (fun p ↦ p.2 i) = gaussianReal 0 1 := by
  have hsnd : (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ p.2 i) =
      Prod.snd ∘ (fun p ↦ (p.1 i, p.2 i)) := rfl
  rw [hsnd, ← Measure.map_map measurable_snd (measurable_coordPair n i),
    map_coordPair_jointBivariateStdGaussian, map_snd_bivariateStdGaussian ht]

/-- Each coordinate pair `(Xᵢ, Yᵢ)` satisfies `𝔼[Xᵢ Yᵢ] = t` under
`jointBivariateStdGaussian n t`. -/
theorem integral_coord_mul_jointBivariateStdGaussian (n : ℕ) (t : ℝ) (i : Fin n) :
    (∫ p, p.1 i * p.2 i ∂(jointBivariateStdGaussian n t)) = t := by
  have hmap := integral_map (μ := jointBivariateStdGaussian n t)
    (measurable_coordPair n i).aemeasurable
    (f := fun q : ℝ × ℝ ↦ q.1 * q.2) (by fun_prop)
  dsimp only at hmap
  rw [← hmap, map_coordPair_jointBivariateStdGaussian, bivariateStdGaussian_def,
    integral_map (by fun_prop) (by fun_prop)]
  set s : ℝ := Real.sqrt (1 - t ^ 2)
  have hexp : (fun p : ℝ × ℝ ↦ p.1 * (t * p.1 + s * p.2)) =
      fun p : ℝ × ℝ ↦ t * p.1 ^ 2 + s * (p.1 * p.2) := by
    funext p; ring
  have hid_mem : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) :=
    memLp_id_gaussianReal 2
  have hid_int : Integrable (fun u : ℝ ↦ u) (gaussianReal 0 1) :=
    hid_mem.integrable one_le_two
  have hsq_int : Integrable (fun u : ℝ ↦ u ^ 2) (gaussianReal 0 1) :=
    hid_mem.integrable_sq
  have h1 : Integrable (fun p : ℝ × ℝ ↦ t * p.1 ^ 2)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    simpa only [mul_one] using
      (hsq_int.const_mul t).mul_prod (integrable_const (1 : ℝ))
  have h2 : Integrable (fun p : ℝ × ℝ ↦ s * (p.1 * p.2))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (hid_int.mul_prod hid_int).const_mul s
  have hmean : ∫ u : ℝ, u ∂(gaussianReal 0 1) = 0 := integral_id_gaussianReal
  have hsec : ∫ u : ℝ, u ^ 2 ∂(gaussianReal 0 1) = 1 := by
    have hvar : Var[id; gaussianReal 0 1] = 1 := by simp [variance_id_gaussianReal]
    rw [variance_eq_integral measurable_id.aemeasurable] at hvar
    simpa [hmean] using hvar
  rw [hexp, integral_add h1 h2, integral_const_mul, integral_const_mul,
    show (fun a : ℝ × ℝ ↦ a.1 ^ 2) = fun a : ℝ × ℝ ↦ a.1 ^ 2 * (1 : ℝ) by funext a; ring,
    integral_prod_mul (fun u : ℝ ↦ u ^ 2) (fun _ : ℝ ↦ (1 : ℝ)),
    integral_prod_mul (fun u : ℝ ↦ u) (fun v : ℝ ↦ v),
    hsec, hmean, integral_const, probReal_univ]
  simp

/-! ### Real Parity, Analyticity at `0`, Uniqueness & Reality at `i` (`main.tex:70-76`) -/

/-- For odd measurable `F` and `G`, `phiReal n F G` is an odd function on `(-1, 1)`. -/
theorem phiReal_neg {n : ℕ} {F G : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : Measurable F) (hG : Measurable G)
    (hF_odd : Function.Odd F) (hG_odd : Function.Odd G)
    {t : ℝ} (ht1 : -1 < t) (ht2 : t < 1) :
    phiReal n F G (-t) = -phiReal n F G t := by
  have hz : (t : ℂ) ∈ unitStrip := by
    rw [mem_unitStrip_iff, Complex.ofReal_re, abs_lt]
    exact ⟨ht1, ht2⟩
  have hneg := phiComplex_neg hF hG hF_odd hG_odd hz
  rw [← Complex.ofReal_neg, ← phiReal_eq_phiComplex hF hG (by linarith) (by linarith),
    ← phiReal_eq_phiComplex hF hG ht1 ht2, ← Complex.ofReal_neg] at hneg
  exact Complex.ofReal_injective hneg

/-- For measurable `F` and `G`, `phiReal n F G` is real-analytic in a neighborhood of `0`. -/
theorem analyticAt_phiReal_zero {n : ℕ} {F G : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : Measurable F) (hG : Measurable G) :
    AnalyticAt ℝ (phiReal n F G) 0 := by
  have h0 : (0 : ℂ) ∈ unitStrip := by simp [mem_unitStrip_iff]
  have hre : AnalyticAt ℝ (fun t : ℝ ↦ (phiComplex n F G (t : ℂ)).re) 0 := by
    simpa using ((analyticOnNhd_phiComplex hF hG) 0 h0).re_ofReal
  refine hre.congr ?_
  filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)]
    with t ht
  have heq := congrArg Complex.re (phiReal_eq_phiComplex hF hG ht.1 ht.2)
  simpa using heq.symm

/-- `phiComplex n F G` is the unique complex-analytic function on `unitStrip` extending
`phiReal n F G` from `(-1, 1)`. -/
theorem eqOn_phiComplex_of_analyticOnNhd {n : ℕ} {F G : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : Measurable F) (hG : Measurable G) {Φ : ℂ → ℂ}
    (hΦ : AnalyticOnNhd ℂ Φ unitStrip)
    (hreal : ∀ t ∈ Ioo (-1 : ℝ) 1, Φ (t : ℂ) = (phiReal n F G t : ℂ)) :
    EqOn Φ (phiComplex n F G) unitStrip := by
  have h0 : (0 : ℂ) ∈ unitStrip := by simp [mem_unitStrip_iff]
  refine hΦ.eqOn_of_preconnected_of_frequently_eq (analyticOnNhd_phiComplex hF hG)
    isPreconnected_unitStrip h0 ?_
  rw [Filter.frequently_iff]
  intro U hU
  rw [mem_nhdsWithin] at hU
  obtain ⟨V, hV_open, h0V, hVU⟩ := hU
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hV_open 0 h0V
  let r : ℝ := min (δ / 2) (1 / 2)
  have hr_pos : 0 < r := lt_min (half_pos hδ_pos) (by positivity)
  have hr_lt_one : r < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hr_lt_δ : r < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  refine ⟨(r : ℂ), hVU ⟨hball ?_, ?_⟩, ?_⟩
  · rw [Metric.mem_ball, Complex.dist_eq, sub_zero, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr_pos]
    exact hr_lt_δ
  · exact Complex.ofReal_ne_zero.mpr hr_pos.ne'
  · rw [hreal r ⟨by linarith, hr_lt_one⟩, phiReal_eq_phiComplex hF hG (by linarith) hr_lt_one]

/-- For odd measurable `F` and `G`, `Φ_{F,G}(i) / i` has zero imaginary part (is real). -/
theorem im_phiComplex_I_div_I_eq_zero {n : ℕ} {F G : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : Measurable F) (hG : Measurable G)
    (hF_odd : Function.Odd F) (hG_odd : Function.Odd G) :
    (phiComplex n F G Complex.I / Complex.I).im = 0 := by
  rw [phiComplex_I_div_I_eq_phiIDivI hF hG hF_odd hG_odd, Complex.ofReal_im]

/-- For odd measurable `F` and `G`, the real part of `Φ_{F,G}(i) / i` is `phiIDivI n F G`. -/
theorem re_phiComplex_I_div_I_eq_phiIDivI {n : ℕ} {F G : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : Measurable F) (hG : Measurable G)
    (hF_odd : Function.Odd F) (hG_odd : Function.Odd G) :
    (phiComplex n F G Complex.I / Complex.I).re = phiIDivI n F G := by
  rw [phiComplex_I_div_I_eq_phiIDivI hF hG hF_odd hG_odd, Complex.ofReal_re]

/-! ### Hermite Identity & Baseline Sharpness at `ε = 0` (`main.tex:90`) -/

/-- `hermiteTwo` coincides with the evaluation of `Polynomial.hermite 2`. -/
theorem hermiteTwo_eq_aeval_hermite (x : ℝ) :
    hermiteTwo x = Polynomial.aeval x (Polynomial.hermite 2) := by
  have h2 : Polynomial.hermite 2 = Polynomial.X ^ 2 - 1 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, Polynomial.hermite_succ, Polynomial.hermite_succ,
      Polynomial.hermite_zero]
    simp; ring
  rw [h2, hermiteTwo_apply]
  simp

/-- At `ε = 0`, Krivine's three-variable construction degenerates to one-dimensional linear sign
observables and achieves the classical equality `Φ_{F,G}(i) / i = (2 / π) ln(1 + √2)`. -/
theorem phiIDivI_krivine_zero :
    phiIDivI 3 (krivineF 0) (krivineG 0) = (2 / Real.pi) * Real.log (1 + Real.sqrt 2) := by
  let Φ₀ : ℂ → ℂ := fun z ↦ ((2 / Real.pi : ℝ) : ℂ) * arcsinStrip z
  have hΦ₀_an : AnalyticOnNhd ℂ Φ₀ unitStrip :=
    analyticOnNhd_const.mul analyticOnNhd_arcsinStrip
  have hΦ₀_real : ∀ t ∈ Ioo (-1 : ℝ) 1,
      Φ₀ (t : ℂ) = (phiReal 3 (krivineF 0) (krivineG 0) t : ℂ) := by
    intro t ht
    rw [phiReal_krivine_eq_expectation 0 ht.1 ht.2]
    simp only [zero_mul, Real.cos_zero, mul_one, integral_const, probReal_univ, smul_eq_mul,
      one_mul]
    dsimp only [Φ₀]
    rw [arcsinStrip_ofReal ht.1 ht.2, Complex.ofReal_mul]
  have hI_mem : Complex.I ∈ unitStrip := by simp [mem_unitStrip_iff]
  have heqI : Φ₀ Complex.I = phiComplex 3 (krivineF 0) (krivineG 0) Complex.I :=
    eqOn_phiComplex_of_analyticOnNhd (measurable_krivineF 0) (measurable_krivineG 0)
      hΦ₀_an hΦ₀_real hI_mem
  have hdiv := phiComplex_I_div_I_eq_phiIDivI (measurable_krivineF 0) (measurable_krivineG 0)
    (krivineF_neg 0) (krivineG_neg 0)
  rw [← heqI] at hdiv
  have harcI : arcsinStrip Complex.I = Complex.I * (Real.log (1 + Real.sqrt 2) : ℂ) := by
    have h1 := arcsinStrip_I_mul_ofReal 1
    simp only [Complex.ofReal_one, mul_one] at h1
    rw [h1]
    congr 2
    rw [Real.arsinh]
    norm_num [add_comm]
  have hΦ₀_div : Φ₀ Complex.I / Complex.I =
      (((2 / Real.pi) * Real.log (1 + Real.sqrt 2) : ℝ) : ℂ) := by
    dsimp only [Φ₀]
    rw [harcI, Complex.ofReal_mul]
    field_simp [Complex.I_ne_zero]
  exact Complex.ofReal_injective (hdiv.symm.trans hΦ₀_div)

/-- At `η = 0`, Krivine's reduced integral equals `(2 / π) ln(1 + √2)`. -/
theorem krivineReducedIntegral_zero :
    krivineReducedIntegral 0 = (2 / Real.pi) * Real.log (1 + Real.sqrt 2) := by
  have h := phiIDivI_krivine_eq_krivineReducedIntegral 0
  rw [mul_zero] at h
  exact h.symm.trans phiIDivI_krivine_zero

/-! ### Explicit `n = 3` Witness and Main Theorem (`main.tex:79-82`) -/

/-- With `ε = 57 / 500` (`η = 2 ε = 57 / 250 = 0.228`), Krivine's odd measurable functions on `ℝ³`
satisfy `phiIDivI 3 (krivineF (57 / 500)) (krivineG (57 / 500)) > (2 / π) ln(1 + √2)`. -/
theorem phiIDivI_krivine_gt_two_div_pi_mul_log :
    (2 / Real.pi) * Real.log (1 + Real.sqrt 2) <
      phiIDivI 3 (krivineF (57 / 500)) (krivineG (57 / 500)) := by
  have hred := phiIDivI_krivine_eq_krivineReducedIntegral (57 / 500)
  rw [show (2 : ℝ) * (57 / 500) = 57 / 250 by norm_num] at hred
  rw [hred]
  exact krivineReducedIntegral_gt_two_div_pi_mul_log

/-- With `ε = 57 / 500` (`η = 0.228`), the complex analytic continuation evaluated at `i` satisfies
`Im(Φ_{F,G}(i) / i) = 0` and `Re(Φ_{F,G}(i) / i) > (2 / π) ln(1 + √2)`. -/
theorem phiComplex_krivine_I_div_I_gt :
    (phiComplex 3 (krivineF (57 / 500)) (krivineG (57 / 500)) Complex.I / Complex.I).im = 0 ∧
      (2 / Real.pi) * Real.log (1 + Real.sqrt 2) <
        (phiComplex 3 (krivineF (57 / 500)) (krivineG (57 / 500)) Complex.I / Complex.I).re := by
  refine ⟨im_phiComplex_I_div_I_eq_zero (measurable_krivineF _) (measurable_krivineG _)
    (krivineF_neg _) (krivineG_neg _), ?_⟩
  rw [re_phiComplex_I_div_I_eq_phiIDivI (measurable_krivineF _) (measurable_krivineG _)
    (krivineF_neg _) (krivineG_neg _)]
  exact phiIDivI_krivine_gt_two_div_pi_mul_log

/-- Existence of an integer `n ≥ 1` and two odd measurable functions `F, G : ℝⁿ → ℝ` whose
analytic Gaussian sign correlation at `i` is real after dividing by `i` and strictly exceeds
`(2 / π) ln(1 + √2)`. -/
theorem exists_odd_measurable_phiIDivI_gt_two_div_pi_mul_log :
    ∃ (n : ℕ) (_ : 1 ≤ n) (F G : EuclideanSpace ℝ (Fin n) → ℝ),
      Measurable F ∧ Measurable G ∧ Function.Odd F ∧ Function.Odd G ∧
        (phiComplex n F G Complex.I / Complex.I).im = 0 ∧
        (phiComplex n F G Complex.I / Complex.I).re = phiIDivI n F G ∧
        (2 / Real.pi) * Real.log (1 + Real.sqrt 2) < phiIDivI n F G :=
  ⟨3, by decide, krivineF (57 / 500), krivineG (57 / 500),
    measurable_krivineF _, measurable_krivineG _, krivineF_neg _, krivineG_neg _,
    im_phiComplex_I_div_I_eq_zero (measurable_krivineF _) (measurable_krivineG _)
      (krivineF_neg _) (krivineG_neg _),
    re_phiComplex_I_div_I_eq_phiIDivI (measurable_krivineF _) (measurable_krivineG _)
      (krivineF_neg _) (krivineG_neg _),
    phiIDivI_krivine_gt_two_div_pi_mul_log⟩

/-- Existence of an integer `n ≥ 1` and two odd functions `F, G : ℝⁿ → ℝ` such that
`Φ_{F,G}(i) / i > (2 / π) ln(1 + √2)`. -/
theorem exists_odd_phiIDivI_gt_two_div_pi_mul_log :
    ∃ (n : ℕ) (_ : 1 ≤ n) (F G : EuclideanSpace ℝ (Fin n) → ℝ),
      Function.Odd F ∧ Function.Odd G ∧
        (2 / Real.pi) * Real.log (1 + Real.sqrt 2) < phiIDivI n F G :=
  ⟨3, by decide, krivineF (57 / 500), krivineG (57 / 500),
    krivineF_neg _, krivineG_neg _, phiIDivI_krivine_gt_two_div_pi_mul_log⟩

end Papers.arxiv_2306_00995

end
