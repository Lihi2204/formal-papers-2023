module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Bessonov, "On rate of convergence for
   universality limits", arXiv:2306.13722v1, https://arxiv.org/abs/2306.13722. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.SzegoEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.Analysis.Complex.Poisson.Integral

/-!
# Radial Asymptotics of Szegő Relative Entropy for Hölder Weights

Formalizes Theorem 2 of Roman Bessonov's *On rate of convergence for universality limits*
(`arXiv:2306.13722v1`) under standard Lean axioms: two-sided radial asymptotics of
`szegoEntropy μ (ρ * ζ)` as `ρ → 1⁻` for absolutely continuous Szegő probability measures
`μ = w dm` on `Circle` satisfying `k₁ ‖ξ - ζ‖ ^ s ≤ |w ξ - w ζ| ≤ k₂ ‖ξ - ζ‖ ^ s` near `ζ`.

## Main declarations

* `Papers.arxiv_2306_13722.holderEntropyRate`, `holderEntropyRate_def`,
  `holderEntropyRate_of_half_lt`, `holderEntropyRate_half`, `holderEntropyRate_of_lt_half`.
* `Papers.arxiv_2306_13722.szegoEntropy_radial_asymp_of_holder`,
  `szegoEntropy_radial_asymp_of_half_lt`, `szegoEntropy_radial_asymp_half`,
  `szegoEntropy_radial_asymp_of_lt_half`.
* `Papers.arxiv_2306_13722.szegoEntropy_radial_asymp_poissonKernel_witness` and
  `Papers.arxiv_2306_13722.erratum_t2_constants_depend_on_log_L1`.

## Source correspondence

* `RatesArxiv.tex` (`arXiv:2306.13722v1`), Section 1, Theorem 2 and Section 3:
  `szegoEntropy_radial_asymp_of_holder`, proved under standard Lean axioms.

## Formalization Notes

* `RatesArxiv.tex` (`arXiv:2306.13722v1`), Section 1 and Section 3: the upper-bound
  constant also depends on `∫_{𝕋 \ I} |log w| dm`, and the lower bound needs neither
  `log w ∈ L^2(𝕋 \ I)` nor `log w - log w(ζ) ≥ 0` on `I` (`erratum_t2_constants_depend_on_log_L1`).
-/
@[expose] public section
noncomputable section
open Complex Filter MeasureTheory Metric Real Set Topology
open scoped ENNReal NNReal
namespace Papers.arxiv_2306_13722

/-- The radial asymptotic rate function for Szegő relative entropy at Hölder exponent `s > 0`. -/
def holderEntropyRate (s r : ℝ) : ℝ :=
  if 1 / 2 < s then 1 - r else if s = 1 / 2 then (1 - r) * |Real.log (1 - r)| else (1 - r) ^ (2 * s)

/-- Definitional unfolding of `holderEntropyRate`. -/
theorem holderEntropyRate_def (s r : ℝ) : holderEntropyRate s r = if 1 / 2 < s then 1 - r
    else if s = 1 / 2 then (1 - r) * |Real.log (1 - r)| else (1 - r) ^ (2 * s) := rfl

/-- Regime `1 / 2 < s` of `holderEntropyRate`. -/
theorem holderEntropyRate_of_half_lt {s : ℝ} (hs : 1 / 2 < s) (r : ℝ) :
    holderEntropyRate s r = 1 - r := by rw [holderEntropyRate_def]; split_ifs; rfl

/-- Critical regime `s = 1 / 2` of `holderEntropyRate`. -/
theorem holderEntropyRate_half (r : ℝ) :
    holderEntropyRate (1 / 2) r = (1 - r) * |Real.log (1 - r)| := by
  rw [holderEntropyRate_def]; split_ifs with h1 h2 <;> [exact absurd h1 (lt_irrefl _); rfl;
    exact absurd rfl h2]

/-- Regime `s < 1 / 2` of `holderEntropyRate`. -/
theorem holderEntropyRate_of_lt_half {s : ℝ} (hs : s < 1 / 2) (r : ℝ) :
    holderEntropyRate s r = (1 - r) ^ (2 * s) := by
  rw [holderEntropyRate_def]; split_ifs <;> [linarith; linarith; rfl]

/-! ### Elementary Exponential, Logarithm, and Circle Shell Estimates -/

private lemma exp_sub_one_sub_nonneg (x : ℝ) : 0 ≤ Real.exp x - 1 - x := by
  linarith [Real.add_one_le_exp x]

private lemma exp_sub_one_sub_le_sq {x : ℝ} (hx : |x| ≤ 1) : Real.exp x - 1 - x ≤ x ^ 2 := by
  have hb := Complex.norm_exp_sub_one_sub_id_le (by simpa [Complex.norm_real] using hx :
    ‖(x : ℂ)‖ ≤ 1)
  have hre : ((Complex.exp (x : ℂ) - 1 - (x : ℂ)) : ℂ) = ((Real.exp x - 1 - x : ℝ) : ℂ) := by
    push_cast [Complex.exp_ofReal_re]; rw [← Complex.ofReal_exp]
  rw [hre, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs] at hb
  exact (le_abs_self _).trans hb

private lemma exp_sub_one_sub_ge_sq {x : ℝ} (hx : |x| ≤ 2) :
    Real.exp (-2) / 2 * x ^ 2 ≤ Real.exp x - 1 - x := by
  let c : ℝ := Real.exp (-2); let g' : ℝ → ℝ := fun t ↦ Real.exp t - 1 - c * t
  let g : ℝ → ℝ := fun t ↦ Real.exp t - 1 - t - c / 2 * t ^ 2
  have hg'_deriv : ∀ t, HasDerivAt g' (Real.exp t - c) t := fun t ↦ (((Real.hasDerivAt_exp t).sub
    (hasDerivAt_const t 1)).sub ((hasDerivAt_id t).const_mul c)).congr_deriv (by ring)
  have hg'_mono : MonotoneOn g' (Icc (-2) 2) := monotoneOn_of_deriv_nonneg (convex_Icc (-2) 2)
    ((Real.continuous_exp.sub continuous_const).sub
      (continuous_const.mul continuous_id)).continuousOn
    (fun t _ ↦ (hg'_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
      rw [(hg'_deriv t).deriv]; exact sub_nonneg.mpr (Real.exp_le_exp.mpr (interior_subset ht).1)
  have hg_deriv : ∀ t, HasDerivAt g (g' t) t := fun t ↦ ((((Real.hasDerivAt_exp t).sub
    (hasDerivAt_const t 1)).sub (hasDerivAt_id t)).sub (((hasDerivAt_id t).pow 2).const_mul
    (c / 2))).congr_deriv (by dsimp [g']; ring)
  have hg_cont : ContinuousOn g (Icc (-2) 2) := (((Real.continuous_exp.sub continuous_const).sub
    continuous_id).sub (continuous_const.mul (continuous_id.pow 2))).continuousOn
  have hmem0 : (0 : ℝ) ∈ Icc (-2) 2 := ⟨by norm_num, by norm_num⟩; have hbounds := abs_le.mp hx
  have hx0' : 0 ≤ g x := by
    rcases le_total 0 x with h0x | hx0
    · simpa [g] using (monotoneOn_of_deriv_nonneg (convex_Icc 0 2) (hg_cont.mono fun t ht ↦
        ⟨by linarith [ht.1], ht.2⟩) (fun t _ ↦ (hg_deriv t).differentiableAt.differentiableWithinAt)
        fun t ht ↦ by have ht' := interior_subset ht; rw [(hg_deriv t).deriv, ← (by simp [g'] :
          g' 0 = 0)]; exact hg'_mono hmem0 ⟨by linarith [ht'.1], ht'.2⟩ ht'.1)
        ⟨le_rfl, by norm_num⟩ ⟨h0x, hbounds.2⟩ h0x
    · simpa [g] using (antitoneOn_of_deriv_nonpos (convex_Icc (-2) 0) (hg_cont.mono fun t ht ↦
        ⟨ht.1, by linarith [ht.2]⟩) (fun t _ ↦ (hg_deriv t).differentiableAt.differentiableWithinAt)
        fun t ht ↦ by have ht' := interior_subset ht; rw [(hg_deriv t).deriv, ← (by simp [g'] :
          g' 0 = 0)]; exact hg'_mono ⟨ht'.1, by linarith [ht'.2]⟩ hmem0 ht'.2)
        ⟨hbounds.1, hx0⟩ ⟨by norm_num, le_rfl⟩ hx0
  dsimp only [g] at hx0'; exact sub_nonneg.mp hx0'

private lemma abs_log_div_bounds {w₀ w₁ : ℝ} (hw₀ : 0 < w₀)
    (hlo : w₀ / 2 ≤ w₁) (hhi : w₁ ≤ 2 * w₀) :
    0 < w₁ ∧ |Real.log w₁ - Real.log w₀| ≤ 1 ∧ 1 / (2 * w₀) * |w₁ - w₀| ≤
      |Real.log w₁ - Real.log w₀| ∧ |Real.log w₁ - Real.log w₀| ≤ 2 / w₀ * |w₁ - w₀| := by
  have hw₁ : 0 < w₁ := lt_of_lt_of_le (half_pos hw₀) hlo
  let x : ℝ := w₁ / w₀; have hx_pos : 0 < x := div_pos hw₁ hw₀
  have hx_lo : 1 / 2 ≤ x := (le_div_iff₀ hw₀).mpr (by linarith)
  have hx_hi : x ≤ 2 := (div_le_iff₀ hw₀).mpr (by linarith)
  have hlog_eq : Real.log w₁ - Real.log w₀ = Real.log x := (Real.log_div hw₁.ne' hw₀.ne').symm
  have hsub_eq : |w₁ - w₀| = w₀ * |x - 1| := by
    rw [show w₁ - w₀ = w₀ * (x - 1) by dsimp [x]; field_simp [hw₀.ne'], abs_mul, abs_of_pos hw₀]
  have hlog2_le_one : Real.log 2 ≤ 1 := (Real.log_le_log zero_lt_two
    (by linarith [Real.add_one_le_exp (1 : ℝ)])).trans_eq (Real.log_exp 1)
  have h_abs_log : |Real.log x| ≤ Real.log 2 := abs_le.mpr ⟨(by
    rw [← show Real.log (1 / 2 : ℝ) = -Real.log 2 by simp]
    exact Real.log_le_log (by norm_num) hx_lo), Real.log_le_log hx_pos hx_hi⟩
  have h_lower_x : 1 / 2 * |x - 1| ≤ |Real.log x| := by
    rcases le_total 1 x with h1x | hx1
    · have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hx_pos); rw [Real.log_inv] at h1
      have hdiv : (x - 1) / 2 ≤ 1 - x⁻¹ := (div_le_div_of_nonneg_left (sub_nonneg.mpr h1x) hx_pos
        hx_hi).trans_eq (by field_simp [hx_pos.ne'])
      rw [abs_of_nonneg (sub_nonneg.mpr h1x), abs_of_nonneg (Real.log_nonneg h1x)]; linarith
    · have h1 := Real.log_le_sub_one_of_pos hx_pos
      rw [abs_of_nonpos (sub_nonpos.mpr hx1), abs_of_nonpos (Real.log_nonpos hx_pos.le hx1)]
      linarith
  have h_upper_x : |Real.log x| ≤ 2 * |x - 1| := by
    rcases le_total 1 x with h1x | hx1
    · have h1 := Real.log_le_sub_one_of_pos hx_pos
      rw [abs_of_nonneg (sub_nonneg.mpr h1x), abs_of_nonneg (Real.log_nonneg h1x)]; linarith
    · have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hx_pos); rw [Real.log_inv] at h1
      have hdiv : x⁻¹ - 1 ≤ 2 * (1 - x) := by
        rw [show x⁻¹ - 1 = (1 - x) / x by field_simp [hx_pos.ne'], div_le_iff₀ hx_pos]
        nlinarith [sub_nonneg.mpr hx1]
      rw [abs_of_nonpos (sub_nonpos.mpr hx1), abs_of_nonpos (Real.log_nonpos hx_pos.le hx1)]
      linarith
  refine ⟨hw₁, hlog_eq ▸ h_abs_log.trans hlog2_le_one, (hlog_eq ▸ hsub_eq ▸ (by field_simp
    [hw₀.ne'] : 1 / (2 * w₀) * (w₀ * |x - 1|) = 1 / 2 * |x - 1|).trans_le h_lower_x),
    (hlog_eq ▸ hsub_eq ▸ h_upper_x.trans_eq (by field_simp [hw₀.ne']))⟩

private lemma circleLebesgueMeasure_singleton (ζ : Circle) : circleLebesgueMeasure {ζ} = 0 := by
  have h0 := circleLebesgueMeasure_exp_image_Icc le_rfl Real.pi_pos.le
  rw [zero_div, ENNReal.ofReal_zero, show Circle.exp '' Icc (-0 : ℝ) 0 = {(1 : Circle)} by simp]
    at h0; rw [← (measurePreserving_mul_circleLebesgueMeasure ζ).measure_preimage
    (measurableSet_singleton ζ).nullMeasurableSet,
    show (fun z : Circle ↦ ζ * z) ⁻¹' {ζ} = {(1 : Circle)} by ext z; simp, h0]

private lemma circleLebesgueMeasure_exp_image_Icc_sub {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b)
    (hbπ : b ≤ π) :
    circleLebesgueMeasure (Circle.exp '' Icc a b) = ENNReal.ofReal ((b - a) / (2 * π)) := by
  let δ : ℝ := (b - a) / 2; let m : ℝ := (a + b) / 2; have himg : Circle.exp '' Icc a b =
      (fun z : Circle ↦ Circle.exp (-m) * z) ⁻¹' (Circle.exp '' Icc (-δ) δ) := by
    ext z; simp only [mem_preimage, mem_image, mem_Icc]; constructor
    · rintro ⟨θ, ⟨haθ, hθb⟩, rfl⟩; exact ⟨θ - m, ⟨by dsimp [δ, m]; linarith,
        by dsimp [δ, m]; linarith⟩, by rw [← Circle.exp_add]; congr 1; ring⟩
    · rintro ⟨t, ⟨ht1, ht2⟩, hz⟩; refine ⟨m + t, ⟨by dsimp [δ, m] at ht1 ⊢; linarith,
        by dsimp [δ, m] at ht2 ⊢; linarith⟩, ?_⟩
      rw [show z = Circle.exp m * (Circle.exp (-m) * z) by rw [← mul_assoc, ← Circle.exp_add,
        add_neg_cancel, Circle.exp_zero, one_mul], ← hz, ← Circle.exp_add]
  rw [himg, (measurePreserving_mul_circleLebesgueMeasure (Circle.exp (-m))).measure_preimage
    (isCompact_Icc.image Circle.exp.continuous).isClosed.measurableSet.nullMeasurableSet,
    circleLebesgueMeasure_exp_image_Icc (by dsimp [δ]; linarith) (by dsimp [δ]; linarith)]
  congr 1; dsimp [δ]; field_simp [Real.pi_pos.ne']

private lemma circleLebesgueMeasure_real_shell_ge {ζ : Circle} {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (h12 : r₁ ≤ r₂) (hr₂ : r₂ ≤ 2) : (r₂ - r₁) / (2 * π) ≤
      circleLebesgueMeasure.real (Metric.closedBall ζ r₂ \ Metric.closedBall ζ r₁) := by
  rcases eq_or_lt_of_le h12 with rfl | hlt
  · simp [sub_self]
  let θ₁ : ℝ := 2 * Real.arcsin (r₁ / 2); let θ₂ : ℝ := 2 * Real.arcsin (r₂ / 2)
  have hθ₁0 : 0 ≤ θ₁ := mul_nonneg zero_le_two (Real.arcsin_nonneg.mpr (by linarith))
  have hθ₁₂ : θ₁ < θ₂ := by
    nlinarith [Real.arcsin_lt_arcsin (by linarith) (by linarith : r₁ / 2 < r₂ / 2) (by linarith)]
  have hθ₂π : θ₂ ≤ π := by
    have hle := Real.arcsin_le_arcsin (by linarith : r₂ / 2 ≤ 1); rw [Real.arcsin_one] at hle
    dsimp [θ₂]; linarith
  have hs1 : Real.sin (θ₁ / 2) = r₁ / 2 := by
    dsimp [θ₁]; rw [mul_div_cancel_left₀ _ two_ne_zero, Real.sin_arcsin (by linarith) (by linarith)]
  have hs2 : Real.sin (θ₂ / 2) = r₂ / 2 := by
    dsimp [θ₂]; rw [mul_div_cancel_left₀ _ two_ne_zero, Real.sin_arcsin (by linarith) (by linarith)]
  have hsub : (fun z : Circle ↦ ζ * z) '' (Circle.exp '' Ioc θ₁ θ₂) ⊆
      Metric.closedBall ζ r₂ \ Metric.closedBall ζ r₁ := by
    rintro _ ⟨w, ⟨θ, hθ, rfl⟩, rfl⟩
    have hdist : dist (ζ * Circle.exp θ) ζ = 2 * |Real.sin (θ / 2)| := by
      change dist ((ζ * Circle.exp θ : Circle) : ℂ) (ζ : ℂ) = _
      rw [Complex.dist_eq, Circle.coe_mul, show (ζ : ℂ) * (Circle.exp θ : ℂ) - (ζ : ℂ) =
        (ζ : ℂ) * ((Circle.exp θ : ℂ) - 1) by ring, norm_mul, Circle.norm_coe, one_mul,
        Complex.norm_circleExp_sub_one]
    have hsin_nn : 0 ≤ Real.sin (θ / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ₁0, hθ.1]) (by linarith [hθ.2, hθ₂π])
    have h1_lt : r₁ / 2 < Real.sin (θ / 2) := hs1 ▸ Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith [Real.neg_pi_div_two_le_arcsin (r₁ / 2)]) (by linarith [hθ.2, hθ₂π])
      (by linarith [hθ.1])
    have h2_le : Real.sin (θ / 2) ≤ r₂ / 2 := hs2 ▸ Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [Real.pi_pos, hθ₁0, hθ.1], by linarith [hθ.2, hθ₂π]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.arcsin_le_pi_div_two (r₂ / 2)]⟩
      (by linarith [hθ.2])
    rw [Set.mem_sdiff, mem_closedBall, mem_closedBall, not_le, hdist, abs_of_nonneg hsin_nn]
    exact ⟨by linarith, by linarith⟩
  have hpre_eq : (fun z : Circle ↦ ζ⁻¹ * z) ⁻¹' (Circle.exp '' Ioc θ₁ θ₂) =
      (fun z : Circle ↦ ζ * z) '' (Circle.exp '' Ioc θ₁ θ₂) := by
    ext z; simp only [mem_preimage, mem_image]; exact ⟨fun hz ↦ ⟨ζ⁻¹ * z, hz, by group⟩,
      fun ⟨w, hw, hwz⟩ ↦ hwz ▸ by simpa [← mul_assoc] using hw⟩
  have hmeas_Ioc : MeasurableSet (Circle.exp '' Ioc θ₁ θ₂) := by
    have heq : Circle.exp '' Ioc θ₁ θ₂ = (Circle.exp '' Icc θ₁ θ₂) \ {Circle.exp θ₁} := by
      ext z; simp only [mem_image, Set.mem_sdiff, mem_Ioc, mem_Icc, mem_singleton_iff]; constructor
      · rintro ⟨θ, ⟨h1, h2⟩, rfl⟩; refine ⟨⟨θ, ⟨h1.le, h2⟩, rfl⟩, fun h ↦ ?_⟩
        linarith [Circle.exp_injOn_Ioc (a := -π) (b := π) (by linarith) ⟨by linarith [hθ₁0,
          Real.pi_pos, h1], by linarith [hθ₂π, h2]⟩ ⟨by linarith [hθ₁0, Real.pi_pos], by linarith⟩
          h]
      · rintro ⟨⟨θ, ⟨h1, h2⟩, rfl⟩, hne⟩; exact ⟨θ, ⟨lt_of_le_of_ne h1 (fun h ↦ hne (h ▸ rfl)),
          h2⟩, rfl⟩
    rw [heq]; exact (isCompact_Icc.image Circle.exp.continuous).isClosed.measurableSet.diff
      (measurableSet_singleton _)
  have hm_Ioc : ENNReal.ofReal ((θ₂ - θ₁) / (2 * π)) ≤
      circleLebesgueMeasure (Circle.exp '' Ioc θ₁ θ₂) := by
    have hcov : Circle.exp '' Icc θ₁ θ₂ ⊆ (Circle.exp '' Ioc θ₁ θ₂) ∪ {Circle.exp θ₁} := by
      rintro z ⟨θ, ⟨h1, h2⟩, rfl⟩
      rcases eq_or_lt_of_le h1 with rfl | hlt1 <;>
        [exact Or.inr rfl; exact Or.inl ⟨θ, ⟨hlt1, h2⟩, rfl⟩]
    have hle := (measure_mono (μ := circleLebesgueMeasure) hcov).trans (measure_union_le _ _)
    rwa [circleLebesgueMeasure_singleton, add_zero,
      circleLebesgueMeasure_exp_image_Icc_sub hθ₁0 hθ₁₂.le hθ₂π] at hle
  have hsin_diff : r₂ - r₁ ≤ θ₂ - θ₁ := by
    have h1 := Real.abs_sin_sub_sin_le (θ₂ / 2) (θ₁ / 2)
    rw [hs1, hs2, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at h1; linarith
  rw [measureReal_def, ← ENNReal.toReal_ofReal (div_nonneg (sub_nonneg.mpr h12) (by positivity))]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (((ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right hsin_diff (by positivity))).trans hm_Ioc).trans
    (((measurePreserving_mul_circleLebesgueMeasure ζ⁻¹).measure_preimage
    hmeas_Ioc.nullMeasurableSet).symm.trans_le (hpre_eq ▸ measure_mono hsub)))

private lemma circleLebesgueMeasure_real_closedBall_le {ζ : Circle} {r : ℝ} (hr0 : 0 ≤ r)
    (hr2 : r ≤ 2) : circleLebesgueMeasure.real (Metric.closedBall ζ r) ≤ r / 2 := by
  rw [measureReal_def, ← ENNReal.toReal_ofReal (by positivity : 0 ≤ r / 2)]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (circleLebesgueMeasure_closedBall_le hr0 hr2)

private lemma circleLebesgueMeasure_real_closedBall_ge {ζ : Circle} {r : ℝ} (hr0 : 0 ≤ r)
    (hr2 : r ≤ 2) : r / π ≤ circleLebesgueMeasure.real (Metric.closedBall ζ r) := by
  rw [measureReal_def, ← ENNReal.toReal_ofReal (div_nonneg hr0 Real.pi_pos.le)]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (circleLebesgueMeasure_closedBall_ge hr0 hr2)

/-! ### Radial Poisson Kernel Bounds and Continuity Point Convergence -/

private lemma norm_radial_circle_lt {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (ζ : Circle) :
    ‖(ρ : ℂ) * (ζ : ℂ)‖ < 1 := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0, Circle.norm_coe, mul_one]; exact hρ1

private lemma poissonKernel_circle_radial_eq {ρ : ℝ} (hρ0 : 0 ≤ ρ) (ζ ξ : Circle) :
    poissonKernel 0 ((ρ : ℂ) * (ζ : ℂ)) (ξ : ℂ) =
      (1 - ρ ^ 2) / ((1 - ρ) ^ 2 + ρ * ‖(ξ : ℂ) - (ζ : ℂ)‖ ^ 2) := by
  rw [poissonKernel_def, sub_zero, sub_zero, Circle.norm_coe, one_pow, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hρ0, Circle.norm_coe, mul_one,
    Complex.norm_sub_r_smul_sq ξ ζ ρ]

private lemma poissonKernel_circle_radial_pos {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (ζ ξ : Circle) :
    0 < poissonKernel 0 ((ρ : ℂ) * (ζ : ℂ)) (ξ : ℂ) := by
  rw [poissonKernel_circle_radial_eq hρ0]; have := sq_pos_of_pos (sub_pos.mpr hρ1)
  have hnn : (0 : ℝ) ≤ ρ * ‖(ξ : ℂ) - (ζ : ℂ)‖ ^ 2 := by positivity
  exact div_pos (by nlinarith) (by linarith)

private lemma poissonKernel_circle_radial_continuous {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (ζ : Circle) : Continuous (fun ξ : Circle ↦ poissonKernel 0 ((ρ : ℂ) * (ζ : ℂ)) (ξ : ℂ)) := by
  have hden : ∀ ξ : Circle, ‖(ξ : ℂ) - (ρ : ℂ) * (ζ : ℂ)‖ ^ 2 ≠ 0 := fun ξ ↦ by
    have hn : ‖(ρ : ℂ) * (ζ : ℂ)‖ = ρ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0, Circle.norm_coe, mul_one]
    have htri := norm_sub_norm_le (ξ : ℂ) ((ρ : ℂ) * (ζ : ℂ)); rw [Circle.norm_coe, hn] at htri
    exact pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le (sub_pos.mpr hρ1) (by linarith)))
  simp_rw [poissonKernel_def, sub_zero, Circle.norm_coe, one_pow]
  exact continuous_const.div (((continuous_subtype_val.sub continuous_const).norm).pow 2) hden

private lemma poissonKernel_circle_radial_le_of_dist_ge {ρ r : ℝ} (hρ_half : 1 / 2 ≤ ρ)
    (hρ1 : ρ < 1) (hr : 0 < r) {ζ ξ : Circle} (hdist : r ≤ ‖(ξ : ℂ) - (ζ : ℂ)‖) :
    poissonKernel 0 ((ρ : ℂ) * (ζ : ℂ)) (ξ : ℂ) ≤ (4 / r ^ 2) * (1 - ρ) := by
  rw [poissonKernel_circle_radial_eq (by linarith)]
  have hnum : 1 - ρ ^ 2 ≤ 2 * (1 - ρ) := by nlinarith [sq_nonneg (1 - ρ)]
  have hden : 1 / 2 * r ^ 2 ≤ (1 - ρ) ^ 2 + ρ * ‖(ξ : ℂ) - (ζ : ℂ)‖ ^ 2 := by
    nlinarith [sq_nonneg (1 - ρ), (by nlinarith : r ^ 2 ≤ ‖(ξ : ℂ) - (ζ : ℂ)‖ ^ 2)]
  exact (div_le_div₀ (by nlinarith) hnum (by positivity) hden).trans_eq
    (by field_simp [hr.ne']; ring)

private lemma poissonKernel_circle_radial_le_near {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (ζ ξ : Circle) : poissonKernel 0 ((ρ : ℂ) * (ζ : ℂ)) (ξ : ℂ) ≤ 2 / (1 - ρ) := by
  rw [poissonKernel_circle_radial_eq hρ0]
  have hnum : 1 - ρ ^ 2 ≤ 2 * (1 - ρ) := by nlinarith [sq_nonneg (1 - ρ)]
  have hden : (1 - ρ) ^ 2 ≤ (1 - ρ) ^ 2 + ρ * ‖(ξ : ℂ) - (ζ : ℂ)‖ ^ 2 := by
    linarith [(by positivity : 0 ≤ ρ * ‖(ξ : ℂ) - (ζ : ℂ)‖ ^ 2)]
  exact (div_le_div₀ (by nlinarith [sub_pos.mpr hρ1]) hnum (sq_pos_of_pos (sub_pos.mpr hρ1))
    hden).trans_eq (by field_simp [(sub_pos.mpr hρ1).ne'])

private lemma poissonKernel_circle_radial_ge_of_dist_le {ρ R : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hR : 0 < R) (h1mρ : 1 - ρ ≤ R) {ζ ξ : Circle} (hdist : ‖(ξ : ℂ) - (ζ : ℂ)‖ ≤ R) :
    (1 - ρ) / (2 * R ^ 2) ≤ poissonKernel 0 ((ρ : ℂ) * (ζ : ℂ)) (ξ : ℂ) := by
  rw [poissonKernel_circle_radial_eq hρ0]
  have hnum : 1 - ρ ≤ 1 - ρ ^ 2 := by rw [show 1 - ρ ^ 2 = (1 - ρ) * (1 + ρ) by ring]; nlinarith
  have hden_pos : 0 < (1 - ρ) ^ 2 + ρ * ‖(ξ : ℂ) - (ζ : ℂ)‖ ^ 2 := by
    have := sq_pos_of_pos (sub_pos.mpr hρ1); linarith [show (0 : ℝ) ≤ ρ * ‖(ξ : ℂ) - (ζ : ℂ)‖ ^ 2
      by positivity]
  have hden : (1 - ρ) ^ 2 + ρ * ‖(ξ : ℂ) - (ζ : ℂ)‖ ^ 2 ≤ 2 * R ^ 2 := by
    nlinarith [sq_nonneg (1 - ρ), (by nlinarith [sub_pos.mpr hρ1] : (1 - ρ) ^ 2 ≤ R ^ 2),
      (by nlinarith [norm_nonneg ((ξ : ℂ) - (ζ : ℂ))] : ‖(ξ : ℂ) - (ζ : ℂ)‖ ^ 2 ≤ R ^ 2)]
  exact div_le_div₀ (by linarith) hnum hden_pos hden

private lemma tendsto_integral_mul_poissonKernel_of_continuousOn {w : Circle → ℝ}
    (hw_int : Integrable w circleLebesgueMeasure) {ζ : Circle} {I : Set Circle}
    (hI : I ∈ 𝓝 ζ) (hw_cont : ContinuousOn w I) : Tendsto (fun ρ : ℝ ↦ ∫ ξ : Circle,
      w ξ * poissonKernel 0 ((ρ : ℂ) * (ζ : ℂ)) (ξ : ℂ) ∂circleLebesgueMeasure)
      (𝓝[<] 1) (𝓝 (w ζ)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  obtain ⟨r, hr, hr_cont⟩ := Metric.continuousAt_iff.mp (hw_cont.continuousAt hI) (ε / 2)
    (half_pos hε)
  let M : ℝ := ∫ ξ : Circle, |w ξ - w ζ| ∂circleLebesgueMeasure
  have hdiff_int := hw_int.sub (integrable_const (w ζ))
  have hM_nn : 0 ≤ M := integral_nonneg fun _ ↦ abs_nonneg _
  let δ₀ : ℝ := min (1 / 2) (ε / (2 * (4 / r ^ 2 * M + 1)))
  refine ⟨δ₀, lt_min (by norm_num) (div_pos hε (by positivity)), fun {ρ} hρ1 hdist ↦ ?_⟩
  have h1mρ_lt : 1 - ρ < δ₀ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hρ1), neg_sub] at hdist; exact hdist
  have hρ_half : 1 / 2 ≤ ρ := by linarith [h1mρ_lt.trans_le (min_le_left _ _)]
  have hρ0 : 0 ≤ ρ := by linarith
  let P : Circle → ℝ := fun ξ ↦ poissonKernel 0 ((ρ : ℂ) * (ζ : ℂ)) (ξ : ℂ)
  have hP_cont : Continuous P := poissonKernel_circle_radial_continuous hρ0 hρ1 ζ
  have hP_pos : ∀ ξ : Circle, 0 < P ξ := fun ξ ↦ poissonKernel_circle_radial_pos hρ0 hρ1 ζ ξ
  have hP_one := integral_poissonKernel_circleLebesgueMeasure (norm_radial_circle_lt hρ0 hρ1 ζ)
  obtain ⟨C_P, hC_P⟩ := isCompact_univ.exists_bound_of_continuousOn hP_cont.continuousOn
  have hmul : ∀ {f : Circle → ℝ}, Integrable f circleLebesgueMeasure →
      Integrable (fun ξ ↦ f ξ * P ξ) circleLebesgueMeasure := fun hf ↦
    (hf.bdd_mul hP_cont.aestronglyMeasurable
      (Eventually.of_forall fun ξ ↦ hC_P ξ (mem_univ ξ))).congr
      (Eventually.of_forall fun _ ↦ mul_comm _ _)
  have hP_int : Integrable P circleLebesgueMeasure :=
    hP_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hnear : ∫ ξ in Metric.ball ζ r, |w ξ - w ζ| * P ξ ∂circleLebesgueMeasure ≤ ε / 2 :=
    (setIntegral_mono_on (hmul hdiff_int.abs).integrableOn (hP_int.const_mul (ε / 2)).integrableOn
      measurableSet_ball fun ξ hξ ↦ mul_le_mul_of_nonneg_right (hr_cont hξ).le
      (hP_pos ξ).le).trans ((setIntegral_le_integral (hP_int.const_mul (ε / 2))
      (Eventually.of_forall fun ξ ↦ mul_nonneg (half_pos hε).le (hP_pos ξ).le)).trans_eq
      (by rw [integral_const_mul, hP_one, mul_one]))
  let C_far : ℝ := (4 / r ^ 2) * (1 - ρ)
  have hfar : ∫ ξ in (Metric.ball ζ r)ᶜ, |w ξ - w ζ| * P ξ ∂circleLebesgueMeasure ≤ C_far * M :=
    (setIntegral_mono_on (hmul hdiff_int.abs).integrableOn
      (hdiff_int.abs.const_mul C_far).integrableOn measurableSet_ball.compl fun ξ hξ ↦ by
        rw [mem_compl_iff, mem_ball, not_lt] at hξ
        change r ≤ dist (ξ : ℂ) (ζ : ℂ) at hξ; rw [Complex.dist_eq] at hξ
        exact (mul_le_mul_of_nonneg_left (poissonKernel_circle_radial_le_of_dist_ge hρ_half hρ1 hr
          hξ) (abs_nonneg _)).trans_eq (mul_comm _ C_far)).trans ((setIntegral_le_integral
      (hdiff_int.abs.const_mul C_far) (Eventually.of_forall fun _ ↦ mul_nonneg (mul_nonneg
      (by positivity) (sub_pos.mpr hρ1).le) (abs_nonneg _))).trans_eq (integral_const_mul _ _))
  have hsmall : C_far * M < ε / 2 := by
    have hlt := mul_lt_mul_of_pos_left (h1mρ_lt.trans_le (min_le_right _ _))
      (by positivity : 0 < 4 / r ^ 2 * M + 1)
    rw [show (4 / r ^ 2 * M + 1) * (ε / (2 * (4 / r ^ 2 * M + 1))) = ε / 2 by
      field_simp [(by positivity : (4 / r ^ 2 * M + 1 : ℝ) ≠ 0)]] at hlt
    nlinarith [sub_pos.mpr hρ1, show C_far * M ≤ (4 / r ^ 2 * M + 1) * (1 - ρ) by
      dsimp [C_far]; nlinarith [sub_pos.mpr hρ1]]
  have hbound : ∫ ξ : Circle, |w ξ - w ζ| * P ξ ∂circleLebesgueMeasure ≤ ε / 2 + C_far * M :=
    (integral_add_compl measurableSet_ball (hmul hdiff_int.abs)).symm ▸ add_le_add hnear hfar
  have hnorm_le := norm_integral_le_integral_norm (μ := circleLebesgueMeasure)
    (fun ξ : Circle ↦ (w ξ - w ζ) * P ξ)
  simp only [Real.norm_eq_abs, show (fun ξ : Circle ↦ |(w ξ - w ζ) * P ξ|) =
    fun ξ ↦ |w ξ - w ζ| * P ξ by ext ξ; rw [abs_mul, abs_of_pos (hP_pos ξ)]] at hnorm_le
  rw [Real.dist_eq, show (∫ ξ, w ξ * P ξ ∂circleLebesgueMeasure) - w ζ =
    ∫ ξ, (w ξ - w ζ) * P ξ ∂circleLebesgueMeasure by rw [show (fun ξ ↦ (w ξ - w ζ) * P ξ) =
      fun ξ ↦ w ξ * P ξ - w ζ * P ξ by ext; ring, integral_sub (hmul hw_int)
      (hmul (integrable_const (w ζ))), integral_const_mul, hP_one, mul_one]]; linarith

/-! ### Radon-Nikodym Identification and Entropy Representations -/

private lemma ae_rnDeriv_eq_of_withDensity {μ : Measure Circle} [IsProbabilityMeasure μ]
    (hμ : IsSzegoMeasure μ) {w : Circle → ℝ} (hw_meas : Measurable w) (hw_nn : ∀ ξ, 0 ≤ w ξ)
    (hμ_eq : μ = circleLebesgueMeasure.withDensity (fun ξ ↦ ENNReal.ofReal (w ξ))) :
    (∀ᵐ ξ : Circle ∂circleLebesgueMeasure, (μ.rnDeriv circleLebesgueMeasure ξ).toReal = w ξ) ∧
    (∀ᵐ ξ : Circle ∂circleLebesgueMeasure, 0 < w ξ) ∧ Integrable w circleLebesgueMeasure ∧
    Integrable (fun ξ : Circle ↦ Real.log (w ξ)) circleLebesgueMeasure := by
  have hrn_real : ∀ᵐ ξ : Circle ∂circleLebesgueMeasure,
      (μ.rnDeriv circleLebesgueMeasure ξ).toReal = w ξ := (hμ_eq ▸
    Measure.rnDeriv_withDensity circleLebesgueMeasure hw_meas.ennreal_ofReal).mono fun ξ hξ ↦ by
    rw [hξ, ENNReal.toReal_ofReal (hw_nn ξ)]
  have hw_pos : ∀ᵐ ξ : Circle ∂circleLebesgueMeasure, 0 < w ξ := by
    filter_upwards [hμ.1, hrn_real] with ξ hpos heq; rwa [← heq]
  have hrn_int := integrable_toReal_of_lintegral_ne_top
    (Measure.measurable_rnDeriv μ circleLebesgueMeasure).aemeasurable (lt_of_le_of_lt
    (Measure.lintegral_rnDeriv_le (μ := μ) (ν := circleLebesgueMeasure))
    (measure_lt_top μ Set.univ)).ne
  exact ⟨hrn_real, hw_pos, hrn_int.congr hrn_real, hμ.2.congr (hrn_real.mono fun _ h ↦ by simp [h])⟩

private lemma szegoEntropy_upper_and_exact {μ : Measure Circle} [IsProbabilityMeasure μ]
    (hμ : IsSzegoMeasure μ) {w : Circle → ℝ} (hw_meas : Measurable w) (hw_nn : ∀ ξ, 0 ≤ w ξ)
    (hμ_eq : μ = circleLebesgueMeasure.withDensity (fun ξ ↦ ENNReal.ofReal (w ξ)))
    {ζ : Circle} (hwζ : 0 < w ζ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    let P : Circle → ℝ := fun ξ ↦ poissonKernel 0 ((ρ : ℂ) * (ζ : ℂ)) (ξ : ℂ)
    let A : ℝ := ∫ ξ : Circle, w ξ * P ξ ∂circleLebesgueMeasure
    let u : Circle → ℝ := fun ξ ↦ Real.log (w ξ) - Real.log (w ζ)
    let c : ℝ := Real.log A - Real.log (w ζ)
    0 < A ∧ szegoEntropy μ ((ρ : ℂ) * (ζ : ℂ)) ≤
        ∫ ξ : Circle, (Real.exp (u ξ) - 1 - u ξ) * P ξ ∂circleLebesgueMeasure ∧
      szegoEntropy μ ((ρ : ℂ) * (ζ : ℂ)) =
        ∫ ξ : Circle, (Real.exp (u ξ - c) - 1 - (u ξ - c)) * P ξ ∂circleLebesgueMeasure ∧
      Integrable (fun ξ : Circle ↦ (Real.exp (u ξ - c) - 1 - (u ξ - c)) * P ξ)
        circleLebesgueMeasure := by
  intro P A u c; obtain ⟨hrn_real, hw_pos, hw_int, hlog_int⟩ :=
    ae_rnDeriv_eq_of_withDensity hμ hw_meas hw_nn hμ_eq
  have hP_cont : Continuous P := poissonKernel_circle_radial_continuous hρ0 hρ1 ζ
  have hP_one := integral_poissonKernel_circleLebesgueMeasure (norm_radial_circle_lt hρ0 hρ1 ζ)
  obtain ⟨C_P, hC_P⟩ := isCompact_univ.exists_bound_of_continuousOn hP_cont.continuousOn
  have hmul : ∀ {f : Circle → ℝ}, Integrable f circleLebesgueMeasure →
      Integrable (fun ξ ↦ f ξ * P ξ) circleLebesgueMeasure := fun hf ↦
    (hf.bdd_mul hP_cont.aestronglyMeasurable
      (Eventually.of_forall fun ξ ↦ hC_P ξ (mem_univ ξ))).congr
      (Eventually.of_forall fun _ ↦ mul_comm _ _)
  have hwP_int := hmul hw_int; have hlogP_int := hmul hlog_int
  have hP_int : Integrable P circleLebesgueMeasure :=
    hP_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have huP_int : Integrable (fun ξ ↦ u ξ * P ξ) circleLebesgueMeasure :=
    (show (fun ξ ↦ u ξ * P ξ) = fun ξ ↦ Real.log (w ξ) * P ξ - Real.log (w ζ) * P ξ by
      ext ξ; dsimp [u]; ring) ▸ hlogP_int.sub (hP_int.const_mul (Real.log (w ζ)))
  have hA_eq : ∫ ξ : Circle, P ξ ∂μ = A := by
    rw [hμ_eq, integral_withDensity_eq_integral_toReal_smul hw_meas.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (Eventually.of_forall fun ξ ↦ by
      dsimp only [P]; rw [ENNReal.toReal_ofReal (hw_nn ξ), smul_eq_mul, mul_comm])
  have hA_pos : 0 < A := by
    let C₁ : ℝ := (1 - ρ) / (2 * 2 ^ 2); have hP_intμ : Integrable P μ :=
      hP_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h1 := integral_mono (integrable_const C₁) hP_intμ fun ξ ↦
      poissonKernel_circle_radial_ge_of_dist_le hρ0 hρ1 (by norm_num) (by linarith) (by
        have := norm_sub_le (ξ : ℂ) (ζ : ℂ); rw [Circle.norm_coe, Circle.norm_coe] at this
        linarith)
    rw [integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul]
      at h1; linarith [show 0 < C₁ by have := sub_pos.mpr hρ1; positivity]
  have hS_eq : szegoEntropy μ ((ρ : ℂ) * (ζ : ℂ)) =
      c - ∫ ξ : Circle, u ξ * P ξ ∂circleLebesgueMeasure := by
    rw [szegoEntropy_def, hA_eq, integral_congr_ae (hrn_real.mono fun ξ hξ ↦ by
        dsimp only; rw [hξ] : (fun ξ ↦ Real.log (μ.rnDeriv circleLebesgueMeasure ξ).toReal * P ξ)
        =ᵐ[circleLebesgueMeasure] fun ξ ↦ Real.log (w ξ) * P ξ),
      show ∫ ξ, u ξ * P ξ ∂circleLebesgueMeasure = (∫ ξ, Real.log (w ξ) * P ξ
        ∂circleLebesgueMeasure) - Real.log (w ζ) by rw [show (fun ξ ↦ u ξ * P ξ) = fun ξ ↦
        Real.log (w ξ) * P ξ - Real.log (w ζ) * P ξ by ext ξ; dsimp [u]; ring,
        integral_sub hlogP_int (hP_int.const_mul (Real.log (w ζ))), integral_const_mul,
        hP_one, mul_one]]; dsimp [c]; ring
  have hae_uc : (fun ξ ↦ (Real.exp (u ξ - c) - 1 - (u ξ - c)) * P ξ) =ᵐ[circleLebesgueMeasure]
      fun ξ ↦ ((w ξ * P ξ) / A - P ξ) - (u ξ * P ξ - c * P ξ) := by
    filter_upwards [hw_pos] with ξ hξ; rw [show Real.exp (u ξ - c) = w ξ / A by
      rw [show u ξ - c = Real.log (w ξ) - Real.log A by dsimp [u, c]; ring, Real.exp_sub,
        Real.exp_log hξ, Real.exp_log hA_pos]]; ring
  have hint1_uc := (hwP_int.div_const A).sub hP_int
  have hint2_uc := huP_int.sub (hP_int.const_mul c)
  refine ⟨hA_pos, ?_, ?_, (hint1_uc.sub hint2_uc).congr hae_uc.symm⟩
  · have hlog_le : c ≤ A / w ζ - 1 := by
      dsimp [c]; exact (Real.log_div hA_pos.ne' hwζ.ne').symm ▸
        Real.log_le_sub_one_of_pos (div_pos hA_pos hwζ)
    have hae : (fun ξ ↦ (Real.exp (u ξ) - 1 - u ξ) * P ξ) =ᵐ[circleLebesgueMeasure]
        fun ξ ↦ ((w ξ * P ξ) / w ζ - P ξ) - u ξ * P ξ := by
      filter_upwards [hw_pos] with ξ hξ; rw [show Real.exp (u ξ) = w ξ / w ζ by
        dsimp [u]; rw [Real.exp_sub, Real.exp_log hξ, Real.exp_log hwζ]]; ring
    have h1 := integral_sub ((hwP_int.div_const (w ζ)).sub hP_int) huP_int
    have h2 := integral_sub (hwP_int.div_const (w ζ)) hP_int; simp only [Pi.sub_apply] at h1 h2
    rw [integral_congr_ae hae, h1, h2, integral_div, hP_one]; linarith
  · have h1 := integral_sub hint1_uc hint2_uc; have h2 := integral_sub (hwP_int.div_const A) hP_int
    have h3 := integral_sub huP_int (hP_int.const_mul c); simp only [Pi.sub_apply] at h1 h2 h3
    rw [hS_eq, integral_congr_ae hae_uc, h1, h2, h3, integral_div, integral_const_mul, hP_one,
      div_self hA_pos.ne', sub_self, mul_one]; ring

/-! ### Upper Bound via Dyadic Shell Decomposition -/

private lemma setIntegral_union_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {A B : Set α} (hA : MeasurableSet A) (hB : MeasurableSet B) {f : α → ℝ}
    (hf_int : Integrable f μ) (hf_nn : ∀ x, 0 ≤ f x) :
    ∫ x in A ∪ B, f x ∂μ ≤ (∫ x in A, f x ∂μ) + ∫ x in B, f x ∂μ := by
  rw [← integral_indicator (hA.union hB), ← integral_indicator hA, ← integral_indicator hB,
    ← integral_add (hf_int.indicator hA) (hf_int.indicator hB)]
  refine integral_mono (hf_int.indicator (hA.union hB)) ((hf_int.indicator hA).add
    (hf_int.indicator hB)) fun x ↦ by by_cases hx1 : x ∈ A <;> by_cases hx2 : x ∈ B <;>
    simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx1, hx2, hf_nn x]

private lemma setIntegral_biUnion_finset_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) (S : ι → Set α) (hS : ∀ i ∈ s, MeasurableSet (S i))
    {f : α → ℝ} (hf_int : Integrable f μ) (hf_nn : ∀ x, 0 ≤ f x) :
    ∫ x in ⋃ i ∈ s, S i, f x ∂μ ≤ ∑ i ∈ s, ∫ x in S i, f x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (setIntegral_union_le (hS a (Finset.mem_insert_self a s)) (Finset.measurableSet_biUnion s
      fun i hi ↦ hS i (Finset.mem_insert_of_mem hi)) hf_int hf_nn).trans (add_le_add le_rfl
      (ih fun i hi ↦ hS i (Finset.mem_insert_of_mem hi)))

private lemma one_sub_le_holderEntropyRate {s ρ : ℝ} (hs : 0 < s) (hρ0 : 0 ≤ ρ)
    (hρ_exp : ρ ≥ 1 - Real.exp (-1)) (hρ1 : ρ < 1) : 1 - ρ ≤ holderEntropyRate s ρ := by
  have h1mρ_pos : 0 < 1 - ρ := sub_pos.mpr hρ1; have h1mρ_le1 : 1 - ρ ≤ 1 := by linarith
  rcases lt_trichotomy s (1 / 2) with hs_lt | rfl | hs_gt
  · simpa [holderEntropyRate_of_lt_half hs_lt] using
      Real.rpow_le_rpow_of_exponent_ge h1mρ_pos h1mρ_le1 (by linarith : 2 * s ≤ 1)
  · rw [holderEntropyRate_half]
    have hlog_le := (Real.log_le_log h1mρ_pos (by linarith)).trans_eq (Real.log_exp (-1))
    exact le_mul_of_one_le_right h1mρ_pos.le (by rw [abs_of_nonpos (by linarith)]; linarith)
  · rw [holderEntropyRate_of_half_lt hs_gt]

private lemma rpow_two_mul_le_holderEntropyRate {s ρ : ℝ} (hs : 0 < s) (hρ0 : 0 ≤ ρ)
    (hρ_exp : ρ ≥ 1 - Real.exp (-1)) (hρ1 : ρ < 1) :
    (1 - ρ) ^ (2 * s) ≤ holderEntropyRate s ρ := by
  have h1mρ_pos : 0 < 1 - ρ := sub_pos.mpr hρ1; have h1mρ_le1 : 1 - ρ ≤ 1 := by linarith
  rcases lt_trichotomy s (1 / 2) with hs_lt | rfl | hs_gt
  · rw [holderEntropyRate_of_lt_half hs_lt]
  · rw [holderEntropyRate_half, show (1 - ρ) ^ (2 * (1 / 2 : ℝ)) = 1 - ρ by norm_num]
    exact (one_sub_le_holderEntropyRate (by norm_num) hρ0 hρ_exp hρ1).trans_eq
      (holderEntropyRate_half ρ)
  · simpa [holderEntropyRate_of_half_lt hs_gt] using
      Real.rpow_le_rpow_of_exponent_ge h1mρ_pos h1mρ_le1 (by linarith : 1 ≤ 2 * s)

private lemma pow_floor_log_le {q x : ℝ} (hq : 1 < q) (hx : 1 ≤ x) :
    q ^ Nat.floor (Real.log x / Real.log q) ≤ x := by
  have h1 := (le_div_iff₀ (Real.log_pos hq)).mp (Nat.floor_le (div_nonneg (Real.log_nonneg hx)
    (Real.log_pos hq).le)); rw [← Real.rpow_natCast q, Real.rpow_def_of_pos (by linarith)]
  exact (Real.exp_le_exp.mpr (by linarith)).trans_eq (Real.exp_log (by linarith))

private lemma lt_pow_succ_floor_log {q x : ℝ} (hq : 1 < q) (hx : 0 < x) :
    x < q ^ (Nat.floor (Real.log x / Real.log q) + 1) := by
  have h1 : Real.log x < ((Nat.floor (Real.log x / Real.log q) + 1 : ℕ) : ℝ) * Real.log q := by
    push_cast; exact (div_lt_iff₀ (Real.log_pos hq)).mp (Nat.lt_floor_add_one _)
  rw [← Real.rpow_natCast q, Real.rpow_def_of_pos (by linarith)]
  exact (Real.exp_log hx).symm.trans_lt (Real.exp_lt_exp.mpr (by linarith))

private lemma dist_le_of_mem_closedBall {ζ ξ : Circle} {r : ℝ} (hξ : ξ ∈ Metric.closedBall ζ r) :
    ‖(ξ : ℂ) - (ζ : ℂ)‖ ≤ r := by change dist (ξ : ℂ) (ζ : ℂ) ≤ r at hξ; rwa [Complex.dist_eq] at hξ

private lemma dist_bounds_of_mem_sdiff {ζ ξ : Circle} {r₁ r₂ : ℝ}
    (hξ : ξ ∈ Metric.closedBall ζ r₂ \ Metric.closedBall ζ r₁) :
    r₁ ≤ ‖(ξ : ℂ) - (ζ : ℂ)‖ ∧ ‖(ξ : ℂ) - (ζ : ℂ)‖ ≤ r₂ :=
  ⟨(by have h' := hξ.2; rw [mem_closedBall, not_le] at h'; change r₁ < dist (ξ : ℂ) (ζ : ℂ) at h'
       rwa [Complex.dist_eq] at h' : r₁ < ‖(ξ : ℂ) - (ζ : ℂ)‖).le, dist_le_of_mem_closedBall hξ.1⟩

private lemma upper_shell_geom_sum_le {s R ε : ℝ} (hs : 0 < s) (hR0 : 0 < R) (hR1 : R ≤ 1)
    (hε_pos : 0 < ε) (hε_le_R : ε ≤ R) (hε_le_exp : ε ≤ Real.exp (-1)) :
    let J : ℕ := Nat.floor (Real.log (R / ε) / Real.log 2)
    let C_shell : ℝ := if 1 / 2 < s then (2 : ℝ) ^ (2 * s - 1) / ((2 : ℝ) ^ (2 * s - 1) - 1)
      else if s = 1 / 2 then 1 / Real.log 2 + 1 else 1 / (1 - (2 : ℝ) ^ (2 * s - 1))
    ε ^ (2 * s) * ∑ j ∈ Finset.range (J + 1), ((2 : ℝ) ^ (2 * s - 1)) ^ j ≤
      C_shell * holderEntropyRate s (1 - ε) := by
  intro J C_shell; have hR_div_ge : 1 ≤ R / ε := (one_le_div hε_pos).mpr hε_le_R
  have hJ_le := Nat.floor_le (div_nonneg (Real.log_nonneg hR_div_ge) (Real.log_pos one_lt_two).le)
  have hpow_J_le : (2 : ℝ) ^ J * ε ≤ R :=
    (le_div_iff₀ hε_pos).mp (pow_floor_log_le one_lt_two hR_div_ge)
  dsimp [C_shell]; split_ifs with h1 h2
  · rw [holderEntropyRate_of_half_lt h1, show 1 - (1 - ε) = ε by ring]
    let r : ℝ := (2 : ℝ) ^ (2 * s - 1)
    have hr_gt1 : 1 < r := Real.one_lt_rpow (by norm_num) (by linarith)
    have hgeom : ∑ j ∈ Finset.range (J + 1), r ^ j ≤ r ^ (J + 1) / (r - 1) :=
      (geom_sum_eq hr_gt1.ne' (J + 1)).symm ▸
        div_le_div_of_nonneg_right (by linarith) (sub_pos.mpr hr_gt1).le
    have hpow_prod : ε ^ (2 * s) * r ^ (J + 1) ≤ (2 : ℝ) ^ (2 * s - 1) * ε := by
      have heq : ε ^ (2 * s) * r ^ (J + 1) = ε * ((2 : ℝ) ^ (J + 1) * ε) ^ (2 * s - 1) := by
        rw [Real.mul_rpow (by positivity) hε_pos.le, ← Real.rpow_natCast (2 : ℝ) (J + 1),
          ← Real.rpow_mul zero_le_two, mul_comm ((J + 1 : ℕ) : ℝ) (2 * s - 1),
          Real.rpow_mul zero_le_two, Real.rpow_natCast, show ε ^ (2 * s) = ε * ε ^ (2 * s - 1) by
            rw [← Real.rpow_one_add' hε_pos.le (by linarith : 1 + (2 * s - 1) ≠ 0)]; congr 1; ring]
        dsimp [r]; ring
      have hrpow_le := Real.rpow_le_rpow (by positivity) (by rw [pow_succ]; linarith :
        (2 : ℝ) ^ (J + 1) * ε ≤ 2) (by linarith : 0 ≤ 2 * s - 1)
      rw [heq]; nlinarith
    exact (mul_le_mul_of_nonneg_left hgeom (by positivity)).trans (by
      rw [mul_div_assoc']; exact (div_le_div_of_nonneg_right hpow_prod
        (sub_pos.mpr hr_gt1).le).trans_eq (by ring))
  · subst h2; rw [holderEntropyRate_half, show 1 - (1 - ε) = ε by ring,
      show ε ^ (2 * (1 / 2 : ℝ)) = ε by norm_num]
    have hlog_ε : 1 ≤ |Real.log ε| := by
      have hle := (Real.log_le_log hε_pos hε_le_exp).trans_eq (Real.log_exp (-1))
      rw [abs_of_nonpos (by linarith)]; linarith
    have hR_le : Real.log (R / ε) ≤ |Real.log ε| := by
      have h2 := Real.log_le_log (div_pos hR0 hε_pos) (div_le_div_of_nonneg_right hR1 hε_pos.le)
      rw [one_div, Real.log_inv] at h2
      rwa [← abs_of_nonpos (Real.log_nonpos hε_pos.le (hε_le_R.trans hR1))] at h2
    have hJ_bound : (J : ℝ) + 1 ≤ (1 / Real.log 2 + 1) * |Real.log ε| := by
      have hJ1 := hJ_le.trans (div_le_div_of_nonneg_right hR_le (Real.log_pos one_lt_two).le)
      linarith [show |Real.log ε| / Real.log 2 + |Real.log ε| =
        (1 / Real.log 2 + 1) * |Real.log ε| by ring]
    rw [show ∑ j ∈ Finset.range (J + 1), ((2 : ℝ) ^ (2 * (1 / 2 : ℝ) - 1)) ^ j =
      (J : ℝ) + 1 by simp]; exact (mul_le_mul_of_nonneg_left hJ_bound hε_pos.le).trans_eq (by ring)
  · have hs_lt : s < 1 / 2 := lt_of_le_of_ne (not_lt.mp h1) h2
    rw [holderEntropyRate_of_lt_half hs_lt, show 1 - (1 - ε) = ε by ring]
    let r : ℝ := (2 : ℝ) ^ (2 * s - 1)
    have hr_lt1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have hgeom : ∑ j ∈ Finset.range (J + 1), r ^ j ≤ 1 / (1 - r) := by
      rw [geom_sum_eq hr_lt1.ne (J + 1), show (r ^ (J + 1) - 1) / (r - 1) =
        (1 - r ^ (J + 1)) / (1 - r) by
          field_simp [sub_ne_zero.mpr hr_lt1.ne, (sub_pos.mpr hr_lt1).ne']; ring]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (by positivity : 0 ≤ r) (J + 1)])
        (sub_pos.mpr hr_lt1).le
    exact (mul_le_mul_of_nonneg_left hgeom (by positivity)).trans_eq (by ring)

private lemma szegoEntropy_upper_holder {μ : Measure Circle} [IsProbabilityMeasure μ]
    (hμ : IsSzegoMeasure μ) {w : Circle → ℝ} (hw_meas : Measurable w) (hw_nn : ∀ ξ, 0 ≤ w ξ)
    (hμ_eq : μ = circleLebesgueMeasure.withDensity (fun ξ ↦ ENNReal.ofReal (w ξ)))
    {ζ : Circle} (hwζ : 0 < w ζ) {R s k₂' : ℝ} (hR0 : 0 < R) (hR1 : R ≤ 1)
    (hs : 0 < s) (hk₂' : 0 < k₂')
    (hu_bdd : ∀ ξ ∈ Metric.closedBall ζ R, |Real.log (w ξ) - Real.log (w ζ)| ≤ 1 ∧
      |Real.log (w ξ) - Real.log (w ζ)| ≤ k₂' * ‖(ξ : ℂ) - (ζ : ℂ)‖ ^ s) :
    ∃ C_up ρ₀ : ℝ, 0 < C_up ∧ ρ₀ < 1 ∧ ∀ ρ : ℝ, ρ₀ ≤ ρ → ρ < 1 →
      szegoEntropy μ ((ρ : ℂ) * (ζ : ℂ)) ≤ C_up * holderEntropyRate s ρ := by
  obtain ⟨_, hw_pos, hw_int, hlog_int⟩ := ae_rnDeriv_eq_of_withDensity hμ hw_meas hw_nn hμ_eq
  let u : Circle → ℝ := fun ξ ↦ Real.log (w ξ) - Real.log (w ζ)
  let g : Circle → ℝ := fun ξ ↦ Real.exp (u ξ) - 1 - u ξ
  have hg_int : Integrable g circleLebesgueMeasure := by
    refine (((hw_int.div_const (w ζ)).sub (integrable_const 1)).sub
      (hlog_int.sub (integrable_const (Real.log (w ζ))))).congr ?_
    filter_upwards [hw_pos] with ξ hξ
    dsimp only [g, u]; rw [Real.exp_sub, Real.exp_log hξ, Real.exp_log hwζ]; rfl
  let M_g : ℝ := ∫ ξ : Circle, g ξ ∂circleLebesgueMeasure
  have hMg_nn : 0 ≤ M_g := integral_nonneg fun ξ ↦ exp_sub_one_sub_nonneg (u ξ)
  let C_shell : ℝ :=
    if 1 / 2 < s then (2 : ℝ) ^ (2 * s - 1) / ((2 : ℝ) ^ (2 * s - 1) - 1)
    else if s = 1 / 2 then 1 / Real.log 2 + 1 else 1 / (1 - (2 : ℝ) ^ (2 * s - 1))
  have hCshell_pos : 0 < C_shell := by
    dsimp [C_shell]; split_ifs with h1 h2
    · exact div_pos (by positivity) (sub_pos.mpr (Real.one_lt_rpow (by norm_num) (by linarith)))
    · positivity
    · exact div_pos zero_lt_one (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
        (by linarith [lt_of_le_of_ne (not_lt.mp h1) h2])))
  let C_up : ℝ := (4 / R ^ 2) * M_g + k₂' ^ 2 * (1 + 4 * (2 : ℝ) ^ (2 * s) * C_shell) + 1
  refine ⟨C_up, max (1 / 2) (max (1 - R) (1 - Real.exp (-1))), by positivity, max_lt (by norm_num)
    (max_lt (by linarith) (by linarith [Real.exp_pos (-1)])), fun ρ hρ₀ hρ1 ↦ ?_⟩
  have hρ_half : 1 / 2 ≤ ρ := (le_max_left _ _).trans hρ₀; have hρ0 : 0 ≤ ρ := by linarith
  have hρ_exp : 1 - Real.exp (-1) ≤ ρ := ((le_max_right _ _).trans (le_max_right _ _)).trans hρ₀
  let ε : ℝ := 1 - ρ; have hε_pos : 0 < ε := sub_pos.mpr hρ1
  have hε_le_R : ε ≤ R := by dsimp [ε]; linarith
    [((le_max_left _ _).trans (le_max_right _ _)).trans hρ₀]
  have hε_le_exp : ε ≤ Real.exp (-1) := by dsimp [ε]; linarith
  let P : Circle → ℝ := fun ξ ↦ poissonKernel 0 ((ρ : ℂ) * (ζ : ℂ)) (ξ : ℂ)
  have hP_cont : Continuous P := poissonKernel_circle_radial_continuous hρ0 hρ1 ζ
  have hP_pos : ∀ ξ : Circle, 0 < P ξ := fun ξ ↦ poissonKernel_circle_radial_pos hρ0 hρ1 ζ ξ
  obtain ⟨C_P, hC_P⟩ := isCompact_univ.exists_bound_of_continuousOn hP_cont.continuousOn
  have hgP_int : Integrable (fun ξ : Circle ↦ g ξ * P ξ) circleLebesgueMeasure :=
    (hg_int.bdd_mul hP_cont.aestronglyMeasurable
      (Eventually.of_forall fun ξ ↦ hC_P ξ (mem_univ ξ))).congr
      (Eventually.of_forall fun _ ↦ mul_comm _ _)
  let I' : Set Circle := Metric.closedBall ζ R
  have hfar : ∫ ξ in I'ᶜ, g ξ * P ξ ∂circleLebesgueMeasure ≤ (4 / R ^ 2) * M_g * ε := by
    let C_far : ℝ := (4 / R ^ 2) * ε
    exact (setIntegral_mono_on hgP_int.integrableOn (hg_int.const_mul C_far).integrableOn
      measurableSet_closedBall.compl fun ξ hξ ↦ by
        rw [mem_compl_iff, mem_closedBall, not_le] at hξ
        change R < dist (ξ : ℂ) (ζ : ℂ) at hξ; rw [Complex.dist_eq] at hξ
        exact (mul_le_mul_of_nonneg_left (poissonKernel_circle_radial_le_of_dist_ge hρ_half hρ1
          hR0 hξ.le) (exp_sub_one_sub_nonneg _)).trans_eq (mul_comm _ C_far)).trans
      ((setIntegral_le_integral (hg_int.const_mul C_far) (Eventually.of_forall fun _ ↦
        mul_nonneg (by positivity) (exp_sub_one_sub_nonneg _))).trans_eq (by
        rw [integral_const_mul]; dsimp [M_g, C_far]; ring))
  have hnear : ∫ ξ in I', g ξ * P ξ ∂circleLebesgueMeasure ≤
      k₂' ^ 2 * (1 + 4 * (2 : ℝ) ^ (2 * s) * C_shell) * holderEntropyRate s ρ := by
    let h_rad : Circle → ℝ := fun ξ ↦ ‖(ξ : ℂ) - (ζ : ℂ)‖ ^ (2 * s)
    have hhP_cont : Continuous (fun ξ : Circle ↦ h_rad ξ * P ξ) :=
      ((((continuous_subtype_val : Continuous fun ξ : Circle ↦ (ξ : ℂ)).sub
        continuous_const).norm).rpow_const fun _ ↦ Or.inr (by positivity)).mul hP_cont
    have hhP_int : Integrable (fun ξ : Circle ↦ h_rad ξ * P ξ) circleLebesgueMeasure :=
      hhP_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hhP_nn : ∀ ξ, 0 ≤ h_rad ξ * P ξ := fun ξ ↦
      mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hP_pos ξ).le
    have h_g_le : ∫ ξ in I', g ξ * P ξ ∂circleLebesgueMeasure ≤
        k₂' ^ 2 * ∫ ξ in I', h_rad ξ * P ξ ∂circleLebesgueMeasure := by
      rw [← integral_const_mul]; refine setIntegral_mono_on hgP_int.integrableOn
        (hhP_int.const_mul (k₂' ^ 2)).integrableOn measurableSet_closedBall fun ξ hξ ↦ ?_
      have h1 := pow_le_pow_left₀ (abs_nonneg _) (hu_bdd ξ hξ).2 2
      rw [sq_abs, mul_pow, ← Real.rpow_natCast (‖(ξ : ℂ) - (ζ : ℂ)‖ ^ s) 2,
        ← Real.rpow_mul (norm_nonneg _)] at h1; push_cast at h1; rw [mul_comm s 2] at h1
      exact (mul_le_mul_of_nonneg_right ((exp_sub_one_sub_le_sq (hu_bdd ξ hξ).1).trans h1)
        (hP_pos ξ).le).trans_eq (by ring)
    let B₀ := Metric.closedBall ζ ε
    have hsplit_rad := (setIntegral_mono_set (s := I') (t := B₀ ∪ (I' \ B₀))
      hhP_int.integrableOn (Eventually.of_forall hhP_nn)
      (ae_of_all _ fun ξ hξ ↦ by
        by_cases h : ξ ∈ B₀ <;> [exact Or.inl h; exact Or.inr ⟨hξ, h⟩])).trans
      (setIntegral_union_le measurableSet_closedBall (measurableSet_closedBall.diff
        measurableSet_closedBall) hhP_int hhP_nn)
    have hB₀_bound : ∫ ξ in B₀, h_rad ξ * P ξ ∂circleLebesgueMeasure ≤ ε ^ (2 * s) :=
      ((setIntegral_mono_on hhP_int.integrableOn (integrableOn_const (C := ε ^ (2 * s) * (2 / ε)))
        measurableSet_closedBall fun ξ hξ ↦ mul_le_mul (Real.rpow_le_rpow (norm_nonneg _)
        (dist_le_of_mem_closedBall hξ) (by positivity)) (poissonKernel_circle_radial_le_near hρ0 hρ1
        ζ ξ) (hP_pos ξ).le (by positivity)).trans_eq (by rw [setIntegral_const, smul_eq_mul])).trans
        ((mul_le_mul_of_nonneg_right (circleLebesgueMeasure_real_closedBall_le hε_pos.le
        (by linarith)) (by positivity)).trans_eq (by field_simp [hε_pos.ne']))
    let J := Nat.floor (Real.log (R / ε) / Real.log 2); let S : ℕ → Set Circle := fun j ↦
      Metric.closedBall ζ (min R ((2 : ℝ) ^ (j + 1) * ε)) \ Metric.ball ζ ((2 : ℝ) ^ j * ε)
    have hcov : I' \ B₀ ⊆ ⋃ j ∈ Finset.range (J + 1), S j := fun ξ hξ ↦ by
      have hξ_R := dist_le_of_mem_closedBall hξ.1; have hξ_ε : ε < ‖(ξ : ℂ) - (ζ : ℂ)‖ := by
        have h1 := hξ.2; rw [mem_closedBall, not_le] at h1
        change ε < dist (ξ : ℂ) (ζ : ℂ) at h1; rwa [Complex.dist_eq] at h1
      let j := Nat.floor (Real.log (‖(ξ : ℂ) - (ζ : ℂ)‖ / ε) / Real.log 2)
      refine mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
        (Nat.floor_mono (div_le_div_of_nonneg_right (Real.log_le_log (div_pos (hε_pos.trans hξ_ε)
        hε_pos) (div_le_div_of_nonneg_right hξ_R hε_pos.le)) (Real.log_pos one_lt_two).le))),
        ?_⟩⟩
      rw [Set.mem_sdiff, mem_closedBall, mem_ball, not_lt]; change dist (ξ : ℂ) (ζ : ℂ) ≤
        min R ((2 : ℝ) ^ (j + 1) * ε) ∧ (2 : ℝ) ^ j * ε ≤ dist (ξ : ℂ) (ζ : ℂ); rw [Complex.dist_eq]
      exact ⟨le_min hξ_R ((div_lt_iff₀ hε_pos).mp (lt_pow_succ_floor_log one_lt_two
        (div_pos (hε_pos.trans hξ_ε) hε_pos))).le, (le_div_iff₀ hε_pos).mp (pow_floor_log_le
        one_lt_two ((one_le_div hε_pos).mpr hξ_ε.le))⟩
    have hshell_bound : ∀ j : ℕ, ∫ ξ in S j, h_rad ξ * P ξ ∂circleLebesgueMeasure ≤
        4 * (2 : ℝ) ^ (2 * s) * ε ^ (2 * s) * ((2 : ℝ) ^ (2 * s - 1)) ^ j := fun j ↦ by
      let r_lo := (2 : ℝ) ^ j * ε
      let C_j := ((2 : ℝ) ^ (j + 1) * ε) ^ (2 * s) * ((4 / r_lo ^ 2) * ε)
      have hmono : ∫ ξ in S j, h_rad ξ * P ξ ∂circleLebesgueMeasure ≤
          circleLebesgueMeasure.real (S j) * C_j :=
        ((setIntegral_mono_on hhP_int.integrableOn (integrableOn_const (C := C_j))
          (measurableSet_closedBall.diff measurableSet_ball) fun ξ hξ ↦ by
            rw [Set.mem_sdiff, mem_closedBall, mem_ball, not_lt] at hξ
            have h1 : dist (ξ : ℂ) (ζ : ℂ) ≤ min R ((2 : ℝ) ^ (j + 1) * ε) := hξ.1
            have h2 : r_lo ≤ dist (ξ : ℂ) (ζ : ℂ) := hξ.2; rw [Complex.dist_eq] at h1 h2
            exact mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) (h1.trans (min_le_right _ _))
              (by positivity)) (poissonKernel_circle_radial_le_of_dist_ge hρ_half hρ1
              (by positivity) h2) (hP_pos ξ).le (by positivity)).trans_eq
          (by rw [setIntegral_const, smul_eq_mul]))
      have hm_le : circleLebesgueMeasure.real (S j) ≤ r_lo :=
        ((measureReal_mono Set.sdiff_subset).trans (circleLebesgueMeasure_real_closedBall_le
          (le_min hR0.le (by positivity)) ((min_le_left _ _).trans (by linarith)))).trans
          ((div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two).trans_eq
            (by dsimp [r_lo]; rw [pow_succ]; ring))
      have hpow1 : ((2 : ℝ) ^ (j + 1) * ε) ^ (2 * s) =
          (2 : ℝ) ^ (2 * s) * ((2 : ℝ) ^ (2 * s)) ^ j * ε ^ (2 * s) := by
        rw [pow_succ', mul_assoc, Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (2 : ℝ) j,
          ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast ((2 : ℝ) ^ (2 * s)) j,
          ← Real.rpow_mul zero_le_two, mul_comm (2 * s) (j : ℝ)]; ring
      exact (hmono.trans (mul_le_mul_of_nonneg_right hm_le (by positivity))).trans_eq (by
        dsimp [C_j, r_lo]; rw [hpow1, ← show ((2 : ℝ) ^ (2 * s)) ^ j / (2 : ℝ) ^ j =
          ((2 : ℝ) ^ (2 * s - 1)) ^ j by rw [← div_pow, Real.rpow_sub zero_lt_two, Real.rpow_one]]
        field_simp [pow_ne_zero j two_ne_zero, hε_pos.ne'])
    have h4 := upper_shell_geom_sum_le hs hR0 hR1 hε_pos hε_le_R hε_le_exp
    rw [show 1 - ε = ρ by dsimp [ε]; ring] at h4
    have hs2 : ∀ n : ℕ, ∑ j ∈ Finset.range n,
        4 * (2 : ℝ) ^ (2 * s) * ε ^ (2 * s) * ((2 : ℝ) ^ (2 * s - 1)) ^ j = 4 * (2 : ℝ) ^ (2 * s) *
        (ε ^ (2 * s) * ∑ j ∈ Finset.range n, ((2 : ℝ) ^ (2 * s - 1)) ^ j) := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]; ring
    have hsum_shells : ∫ ξ in I' \ B₀, h_rad ξ * P ξ ∂circleLebesgueMeasure ≤
        4 * (2 : ℝ) ^ (2 * s) * C_shell * holderEntropyRate s ρ :=
      (((setIntegral_mono_set hhP_int.integrableOn (Eventually.of_forall hhP_nn)
        (ae_of_all _ fun _ h ↦ hcov h)).trans
        (setIntegral_biUnion_finset_le (Finset.range (J + 1)) S
        (fun _ _ ↦ measurableSet_closedBall.diff measurableSet_ball) hhP_int hhP_nn)).trans
        ((Finset.sum_le_sum fun j _ ↦ hshell_bound j).trans_eq (hs2 (J + 1)))).trans
        ((mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq (by ring))
    have hsum_rad : ∫ ξ in I', h_rad ξ * P ξ ∂circleLebesgueMeasure ≤
        (1 + 4 * (2 : ℝ) ^ (2 * s) * C_shell) * holderEntropyRate s ρ := by
      linarith [hsplit_rad, hB₀_bound, hsum_shells, rpow_two_mul_le_holderEntropyRate hs hρ0 hρ_exp
        hρ1]
    exact ((mul_le_mul_of_nonneg_left hsum_rad (sq_nonneg k₂')).trans' h_g_le).trans_eq (by ring)
  have h1mρ_le := one_sub_le_holderEntropyRate hs hρ0 hρ_exp hρ1
  exact ((szegoEntropy_upper_and_exact hμ hw_meas hw_nn hμ_eq hwζ hρ0 hρ1).2.1.trans_eq
    (integral_add_compl measurableSet_closedBall hgP_int).symm).trans ((add_le_add hnear
    (hfar.trans (mul_le_mul_of_nonneg_left h1mρ_le (by positivity)))).trans (by
    dsimp [C_up]; nlinarith [hε_pos.le.trans h1mρ_le]))

/-! ### Lower Bound via Two-Shell Dichotomy -/

private lemma szegoEntropy_ge_setIntegral_sq_on {μ : Measure Circle} [IsProbabilityMeasure μ]
    (hμ : IsSzegoMeasure μ) {w : Circle → ℝ} (hw_meas : Measurable w) (hw_nn : ∀ ξ, 0 ≤ w ξ)
    (hμ_eq : μ = circleLebesgueMeasure.withDensity (fun ξ ↦ ENNReal.ofReal (w ξ)))
    {ζ : Circle} {I : Set Circle} (hI : I ∈ 𝓝 ζ) (hw_cont : ContinuousOn w I) (hwζ : 0 < w ζ)
    {R : ℝ} (hu_abs : ∀ ξ ∈ Metric.closedBall ζ R, |Real.log (w ξ) - Real.log (w ζ)| ≤ 1) :
    ∃ ρ₁ : ℝ, 1 / 2 ≤ ρ₁ ∧ ρ₁ < 1 ∧ ∀ ρ : ℝ, ρ₁ ≤ ρ → ρ < 1 →
      let P : Circle → ℝ := fun ξ ↦ poissonKernel 0 ((ρ : ℂ) * (ζ : ℂ)) (ξ : ℂ)
      let c : ℝ := Real.log (∫ x : Circle, w x * P x ∂circleLebesgueMeasure) - Real.log (w ζ)
      IntegrableOn (fun ξ : Circle ↦ (Real.log (w ξ) - Real.log (w ζ) - c) ^ 2 * P ξ)
        (Metric.closedBall ζ R) circleLebesgueMeasure ∧
      Real.exp (-2) / 2 * ∫ ξ in Metric.closedBall ζ R,
        (Real.log (w ξ) - Real.log (w ζ) - c) ^ 2 * P ξ ∂circleLebesgueMeasure ≤
        szegoEntropy μ ((ρ : ℂ) * (ζ : ℂ)) := by
  obtain ⟨_, _, hw_int, _⟩ := ae_rnDeriv_eq_of_withDensity hμ hw_meas hw_nn hμ_eq
  obtain ⟨δ, _, hδ_ball⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (tendsto_integral_mul_poissonKernel_of_continuousOn hw_int hI hw_cont) (w ζ / 2) (half_pos hwζ)
  refine ⟨max (1 / 2) (1 - δ / 2), le_max_left _ _, max_lt (by norm_num) (by linarith),
    fun ρ hρ₁ hρ1 ↦ ?_⟩
  have hρ0 : 0 ≤ ρ := by linarith [(le_max_left _ _).trans hρ₁]
  let P : Circle → ℝ := fun ξ ↦ poissonKernel 0 ((ρ : ℂ) * (ζ : ℂ)) (ξ : ℂ)
  let A : ℝ := ∫ x : Circle, w x * P x ∂circleLebesgueMeasure
  let u : Circle → ℝ := fun ξ ↦ Real.log (w ξ) - Real.log (w ζ)
  let c : ℝ := Real.log A - Real.log (w ζ); have hc_abs : |c| ≤ 1 := by
    have hA : |A - w ζ| < w ζ / 2 := by simpa [Real.dist_eq] using hδ_ball hρ1 (by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hρ1), neg_sub]
      linarith [(le_max_right _ _).trans hρ₁])
    exact (abs_log_div_bounds (w₁ := A) hwζ (by linarith [(abs_lt.mp hA).1])
      (by linarith [(abs_lt.mp hA).2])).2.1
  have hP_pos := poissonKernel_circle_radial_pos hρ0 hρ1 ζ
  obtain ⟨_, _, hS_eq, hG_int⟩ := szegoEntropy_upper_and_exact hμ hw_meas hw_nn hμ_eq hwζ hρ0 hρ1
  let f : Circle → ℝ := fun ξ ↦ (u ξ - c) ^ 2 * P ξ
  let G : Circle → ℝ := fun ξ ↦ (Real.exp (u ξ - c) - 1 - (u ξ - c)) * P ξ
  have hf_le_G : ∀ ξ ∈ Metric.closedBall ζ R, Real.exp (-2) / 2 * f ξ ≤ G ξ := fun ξ hξ ↦ by
    dsimp only [f, G]; rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (exp_sub_one_sub_ge_sq ((abs_sub _ _).trans
      ((add_le_add (hu_abs ξ hξ) hc_abs).trans (by norm_num)))) (hP_pos ξ).le
  have hf_int : IntegrableOn f (Metric.closedBall ζ R) circleLebesgueMeasure := by
    refine (hG_int.const_mul (2 / Real.exp (-2))).integrableOn.mono' ((((hw_meas.log.sub_const
      (Real.log (w ζ))).sub_const c).pow_const 2).mul (poissonKernel_circle_radial_continuous hρ0
      hρ1 ζ).measurable).aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with ξ hξ
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hP_pos ξ).le)]
    exact ((by field_simp [(Real.exp_pos (-2)).ne'] : f ξ = (2 / Real.exp (-2)) * (Real.exp (-2) /
      2 * f ξ)).trans_le (mul_le_mul_of_nonneg_left (hf_le_G ξ hξ) (by positivity)))
  exact ⟨hf_int, hS_eq ▸ ((integral_const_mul _ _).symm.trans_le ((setIntegral_mono_on
    (hf_int.const_mul _) hG_int.integrableOn measurableSet_closedBall hf_le_G).trans
    (setIntegral_le_integral hG_int (Eventually.of_forall fun ξ ↦ mul_nonneg
    (exp_sub_one_sub_nonneg _) (hP_pos ξ).le))))⟩

private lemma dichotomy_on_shells {u : Circle → ℝ} {c k₁ k₂ s r₁ r₂ α : ℝ} {B₁ B₂ : Set Circle}
    (h₁ : ∀ ξ ∈ B₁, |u ξ| ≤ k₂ * r₁ ^ s) (h₂ : ∀ ξ ∈ B₂, k₁ * r₂ ^ s ≤ |u ξ|)
    (hgap : 2 * α ≤ k₁ * r₂ ^ s - k₂ * r₁ ^ s) :
    (∀ ξ ∈ B₁, α ≤ |u ξ - c|) ∨ (∀ ξ ∈ B₂, α ≤ |u ξ - c|) := by
  by_cases hB₁ : ∀ ξ ∈ B₁, α ≤ |u ξ - c|
  · exact Or.inl hB₁
  · push Not at hB₁; obtain ⟨ξ₁, hξ₁, _⟩ := hB₁
    exact Or.inr fun ξ₂ hξ₂ ↦ by
      linarith [h₁ ξ₁ hξ₁, h₂ ξ₂ hξ₂, abs_sub_abs_le_abs_sub (u ξ₂) (u ξ₁),
        abs_sub_le (u ξ₂) c (u ξ₁), abs_sub_comm c (u ξ₁)]

private lemma shell_sq_poisson_lower {u : Circle → ℝ} {c α ρ R R_hi m_lo : ℝ}
    {B : Set Circle} {ζ : Circle} (hB_meas : MeasurableSet B) (hB_sub : B ⊆ Metric.closedBall ζ R)
    (hB_hi : ∀ ξ ∈ B, ‖(ξ : ℂ) - (ζ : ℂ)‖ ≤ R_hi) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hR_hi : 0 < R_hi) (h1mρ : 1 - ρ ≤ R_hi) (hα : 0 ≤ α)
    (hm_B : m_lo ≤ circleLebesgueMeasure.real B) (hu_ge : ∀ ξ ∈ B, α ≤ |u ξ - c|)
    (hint : IntegrableOn (fun ξ : Circle ↦ (u ξ - c) ^ 2 * poissonKernel 0 ((ρ : ℂ) * (ζ : ℂ))
      (ξ : ℂ)) (Metric.closedBall ζ R) circleLebesgueMeasure) :
    α ^ 2 * ((1 - ρ) / (2 * R_hi ^ 2)) * m_lo ≤ ∫ ξ in B, (u ξ - c) ^ 2 *
      poissonKernel 0 ((ρ : ℂ) * (ζ : ℂ)) (ξ : ℂ) ∂circleLebesgueMeasure := by
  let K : ℝ := α ^ 2 * ((1 - ρ) / (2 * R_hi ^ 2)); have hK_nn : 0 ≤ K := mul_nonneg (sq_nonneg _)
    (div_nonneg (sub_pos.mpr hρ1).le (mul_nonneg zero_le_two (sq_nonneg _)))
  exact ((mul_comm K m_lo).symm ▸ mul_le_mul_of_nonneg_right hm_B hK_nn).trans ((by
    rw [setIntegral_const, smul_eq_mul] : circleLebesgueMeasure.real B * K =
      ∫ _ in B, K ∂circleLebesgueMeasure).symm ▸ setIntegral_mono_on (integrableOn_const (C := K))
    (hint.mono_set hB_sub) hB_meas fun ξ hξ ↦ by
      have hsq : α ^ 2 ≤ (u ξ - c) ^ 2 := by
        rw [← sq_abs (u ξ - c)]; exact pow_le_pow_left₀ hα (hu_ge ξ hξ) 2
      simpa [K, mul_assoc] using mul_le_mul hsq (poissonKernel_circle_radial_ge_of_dist_le hρ0 hρ1
        hR_hi h1mρ (hB_hi ξ hξ)) (div_nonneg (sub_pos.mpr hρ1).le (mul_nonneg zero_le_two
        (sq_nonneg _))) (sq_nonneg _))

private lemma dichotomy_setIntegral_ge {u : Circle → ℝ} {c k₁ k₂ s r₁ r₂ α ρ R R_hi m_lo : ℝ}
    {ζ : Circle} {B₁ B₂ E : Set Circle} (hB₁_meas : MeasurableSet B₁)
    (hB₂_meas : MeasurableSet B₂) (hB₁_sub : B₁ ⊆ E) (hB₂_sub : B₂ ⊆ E)
    (hE_sub : E ⊆ Metric.closedBall ζ R) (hB₁_hi : ∀ ξ ∈ B₁, ‖(ξ : ℂ) - (ζ : ℂ)‖ ≤ R_hi)
    (hB₂_hi : ∀ ξ ∈ B₂, ‖(ξ : ℂ) - (ζ : ℂ)‖ ≤ R_hi) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hR_hi : 0 < R_hi)
    (h1mρ : 1 - ρ ≤ R_hi) (hα : 0 ≤ α) (hm₁ : m_lo ≤ circleLebesgueMeasure.real B₁)
    (hm₂ : m_lo ≤ circleLebesgueMeasure.real B₂) (h₁ : ∀ ξ ∈ B₁, |u ξ| ≤ k₂ * r₁ ^ s)
    (h₂ : ∀ ξ ∈ B₂, k₁ * r₂ ^ s ≤ |u ξ|) (hgap : 2 * α ≤ k₁ * r₂ ^ s - k₂ * r₁ ^ s)
    (hint : IntegrableOn (fun ξ : Circle ↦ (u ξ - c) ^ 2 * poissonKernel 0 ((ρ : ℂ) * (ζ : ℂ))
      (ξ : ℂ)) (Metric.closedBall ζ R) circleLebesgueMeasure) :
    α ^ 2 * ((1 - ρ) / (2 * R_hi ^ 2)) * m_lo ≤ ∫ ξ in E, (u ξ - c) ^ 2 *
      poissonKernel 0 ((ρ : ℂ) * (ζ : ℂ)) (ξ : ℂ) ∂circleLebesgueMeasure := by
  have hf_nn : ∀ ξ : Circle, 0 ≤ (u ξ - c) ^ 2 * poissonKernel 0 ((ρ : ℂ) * (ζ : ℂ)) (ξ : ℂ) :=
    fun ξ ↦ mul_nonneg (sq_nonneg _) (poissonKernel_circle_radial_pos hρ0 hρ1 ζ ξ).le
  rcases dichotomy_on_shells (c := c) h₁ h₂ hgap with hB₁ | hB₂
  · exact (shell_sq_poisson_lower hB₁_meas (hB₁_sub.trans hE_sub) hB₁_hi hρ0 hρ1 hR_hi h1mρ
      hα hm₁ hB₁ hint).trans (setIntegral_mono_set (hint.mono_set hE_sub)
      (Eventually.of_forall hf_nn) (ae_of_all _ fun _ h ↦ hB₁_sub h))
  · exact (shell_sq_poisson_lower hB₂_meas (hB₂_sub.trans hE_sub) hB₂_hi hρ0 hρ1 hR_hi h1mρ
      hα hm₂ hB₂ hint).trans (setIntegral_mono_set (hint.mono_set hE_sub)
      (Eventually.of_forall hf_nn) (ae_of_all _ fun _ h ↦ hB₂_sub h))

private lemma szegoEntropy_lower_lt_half {μ : Measure Circle} [IsProbabilityMeasure μ]
    (hμ : IsSzegoMeasure μ) {w : Circle → ℝ} (hw_meas : Measurable w) (hw_nn : ∀ ξ, 0 ≤ w ξ)
    (hμ_eq : μ = circleLebesgueMeasure.withDensity (fun ξ ↦ ENNReal.ofReal (w ξ)))
    {ζ : Circle} {I : Set Circle} (hI : I ∈ 𝓝 ζ) (hw_cont : ContinuousOn w I) (hwζ : 0 < w ζ)
    {R s k₁' k₂' : ℝ} (hR0 : 0 < R) (hR1 : R ≤ 1) (hs0 : 0 < s) (hs_lt : s < 1 / 2)
    (hk₁' : 0 < k₁') (hk₂' : 0 < k₂')
    (hu_bdd : ∀ ξ ∈ Metric.closedBall ζ R, |Real.log (w ξ) - Real.log (w ζ)| ≤ 1 ∧
      k₁' * ‖(ξ : ℂ) - (ζ : ℂ)‖ ^ s ≤ |Real.log (w ξ) - Real.log (w ζ)| ∧
      |Real.log (w ξ) - Real.log (w ζ)| ≤ k₂' * ‖(ξ : ℂ) - (ζ : ℂ)‖ ^ s) :
    ∃ C_lo ρ₀ : ℝ, 0 < C_lo ∧ ρ₀ < 1 ∧ ∀ ρ : ℝ, ρ₀ ≤ ρ → ρ < 1 →
      C_lo * holderEntropyRate s ρ ≤ szegoEntropy μ ((ρ : ℂ) * (ζ : ℂ)) := by
  obtain ⟨ρ₁, _, hρ₁_lt1, hS_ge⟩ := szegoEntropy_ge_setIntegral_sq_on hμ hw_meas hw_nn
    hμ_eq hI hw_cont hwζ (fun ξ hξ ↦ (hu_bdd ξ hξ).1)
  have h34_pos : 0 < (3 / 4 : ℝ) ^ s := Real.rpow_pos_of_pos (by norm_num) s
  let δ : ℝ := min (1 / 4) ((k₁' * (3 / 4 : ℝ) ^ s / (2 * k₂')) ^ (1 / s))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  have hδ_rpow : δ ^ s ≤ k₁' * (3 / 4 : ℝ) ^ s / (2 * k₂') := (Real.rpow_le_rpow hδ_pos.le
    (min_le_right _ _) hs0.le).trans_eq (by rw [← Real.rpow_mul (by positivity),
    one_div_mul_cancel hs0.ne', Real.rpow_one])
  let c₀ : ℝ := k₁' * (3 / 4 : ℝ) ^ s / 4; have hc₀_pos : 0 < c₀ := by positivity
  let C_lo : ℝ := Real.exp (-2) / 2 * (c₀ ^ 2 / 2 * (δ / (2 * π)))
  refine ⟨C_lo, max ρ₁ (1 - R), by positivity, max_lt hρ₁_lt1 (by linarith), fun ρ hρ₀ hρ1 ↦ ?_⟩
  rw [holderEntropyRate_of_lt_half hs_lt]
  let ε : ℝ := 1 - ρ; have hε_pos : 0 < ε := sub_pos.mpr hρ1
  have hδ_le : δ ≤ 1 / 4 := min_le_left _ _
  have hε_le_R : ε ≤ R := by dsimp [ε]; linarith [(le_max_right _ _).trans hρ₀]
  obtain ⟨hf_int, hS_int⟩ := hS_ge ρ ((le_max_left _ _).trans hρ₀) hρ1
  let P : Circle → ℝ := fun ξ ↦ poissonKernel 0 ((ρ : ℂ) * (ζ : ℂ)) (ξ : ℂ)
  let c := Real.log (∫ x : Circle, w x * P x ∂circleLebesgueMeasure) - Real.log (w ζ)
  let u : Circle → ℝ := fun ξ ↦ Real.log (w ξ) - Real.log (w ζ)
  let B₁ := Metric.closedBall ζ (δ * ε)
  let B₂ := Metric.closedBall ζ ε \ Metric.closedBall ζ ((1 - δ) * ε)
  have hB₁_sub : B₁ ⊆ Metric.closedBall ζ R := Metric.closedBall_subset_closedBall (by nlinarith)
  have hB₂_sub : B₂ ⊆ Metric.closedBall ζ R :=
    Set.sdiff_subset.trans (Metric.closedBall_subset_closedBall hε_le_R)
  have hgap : 2 * (c₀ * ε ^ s) ≤ k₁' * ((1 - δ) * ε) ^ s - k₂' * (δ * ε) ^ s := by
    rw [Real.mul_rpow (by linarith) hε_pos.le, Real.mul_rpow hδ_pos.le hε_pos.le]
    have hk₂ : k₂' * δ ^ s ≤ k₁' * (3 / 4 : ℝ) ^ s / 2 :=
      (mul_le_mul_of_nonneg_left hδ_rpow hk₂'.le).trans_eq (by field_simp [hk₂'.ne'])
    have hcoef : 2 * c₀ ≤ k₁' * (1 - δ) ^ s - k₂' * δ ^ s := by
      dsimp [c₀]; nlinarith [mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
        (by norm_num : (0 : ℝ) ≤ 3 / 4) (by linarith : (3 / 4 : ℝ) ≤ 1 - δ) hs0.le) hk₁'.le]
    nlinarith [Real.rpow_nonneg hε_pos.le s]
  have hm₁ : δ * ε / (2 * π) ≤ circleLebesgueMeasure.real B₁ := (div_le_div_of_nonneg_left
    (mul_nonneg hδ_pos.le hε_pos.le) Real.pi_pos (by linarith [Real.pi_pos])).trans
    (circleLebesgueMeasure_real_closedBall_ge (mul_nonneg hδ_pos.le hε_pos.le) (by nlinarith))
  have hm₂ : δ * ε / (2 * π) ≤ circleLebesgueMeasure.real B₂ := by
    simpa [show ε - (1 - δ) * ε = δ * ε by ring] using circleLebesgueMeasure_real_shell_ge
      (ζ := ζ) (r₁ := (1 - δ) * ε) (r₂ := ε) (mul_nonneg (by linarith) hε_pos.le)
      (mul_le_of_le_one_left hε_pos.le (by linarith)) (by linarith)
  have h_int_ge := dichotomy_setIntegral_ge (u := u) (c := c) measurableSet_closedBall
    (measurableSet_closedBall.diff measurableSet_closedBall) hB₁_sub hB₂_sub Subset.rfl
    (fun ξ hξ ↦ (dist_le_of_mem_closedBall hξ).trans (by nlinarith))
    (fun ξ hξ ↦ (dist_bounds_of_mem_sdiff hξ).2) (by linarith [(le_max_left _ _).trans hρ₀]) hρ1
    hε_pos (by linarith) (mul_nonneg hc₀_pos.le (Real.rpow_nonneg hε_pos.le s)) hm₁ hm₂
    (fun ξ hξ ↦ (hu_bdd ξ (hB₁_sub hξ)).2.2.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (norm_nonneg _) (dist_le_of_mem_closedBall hξ) hs0.le) hk₂'.le))
    (fun ξ hξ ↦ (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (mul_nonneg (by linarith) hε_pos.le)
      (dist_bounds_of_mem_sdiff hξ).1 hs0.le) hk₁'.le).trans
      (hu_bdd ξ (hB₂_sub hξ)).2.1) hgap hf_int
  have hrate_eq : (c₀ * ε ^ s) ^ 2 * (ε / (2 * ε ^ 2)) * (δ * ε / (2 * π)) =
      (c₀ ^ 2 / 2 * (δ / (2 * π))) * ε ^ (2 * s) := by
    rw [mul_pow, ← Real.rpow_natCast (ε ^ s) 2, ← Real.rpow_mul hε_pos.le]; push_cast
    field_simp [hε_pos.ne']
  exact hS_int.trans' ((mul_le_mul_of_nonneg_left (hrate_eq ▸ h_int_ge)
    (div_nonneg (Real.exp_pos (-2)).le zero_le_two)).trans' (le_of_eq (by dsimp [C_lo]; ring)))

private lemma szegoEntropy_lower_half {μ : Measure Circle} [IsProbabilityMeasure μ]
    (hμ : IsSzegoMeasure μ) {w : Circle → ℝ} (hw_meas : Measurable w) (hw_nn : ∀ ξ, 0 ≤ w ξ)
    (hμ_eq : μ = circleLebesgueMeasure.withDensity (fun ξ ↦ ENNReal.ofReal (w ξ)))
    {ζ : Circle} {I : Set Circle} (hI : I ∈ 𝓝 ζ) (hw_cont : ContinuousOn w I) (hwζ : 0 < w ζ)
    {R k₁' k₂' : ℝ} (hR0 : 0 < R) (hR1 : R ≤ 1) (hk₁' : 0 < k₁') (hk₂' : 0 < k₂')
    (hu_bdd : ∀ ξ ∈ Metric.closedBall ζ R, |Real.log (w ξ) - Real.log (w ζ)| ≤ 1 ∧
      k₁' * ‖(ξ : ℂ) - (ζ : ℂ)‖ ^ (1 / 2 : ℝ) ≤ |Real.log (w ξ) - Real.log (w ζ)| ∧
      |Real.log (w ξ) - Real.log (w ζ)| ≤ k₂' * ‖(ξ : ℂ) - (ζ : ℂ)‖ ^ (1 / 2 : ℝ)) :
    ∃ C_lo ρ₀ : ℝ, 0 < C_lo ∧ ρ₀ < 1 ∧ ∀ ρ : ℝ, ρ₀ ≤ ρ → ρ < 1 →
      C_lo * holderEntropyRate (1 / 2) ρ ≤ szegoEntropy μ ((ρ : ℂ) * (ζ : ℂ)) := by
  obtain ⟨ρ₁, _, hρ₁_lt1, hS_ge⟩ := szegoEntropy_ge_setIntegral_sq_on hμ hw_meas hw_nn
    hμ_eq hI hw_cont hwζ (fun ξ hξ ↦ (hu_bdd ξ hξ).1)
  let q : ℝ := max 2 ((4 * k₂' / k₁') ^ 2); have hq2 : 2 ≤ q := le_max_left _ _
  have hq_pos : 0 < q := by linarith
  have hq3_pos : 0 < q ^ 3 := pow_pos hq_pos 3
  have hq3_gt1 : 1 < q ^ 3 := one_lt_pow₀ (by linarith) (by norm_num)
  have hq_sqrt : 4 * k₂' ≤ k₁' * q ^ (1 / 2 : ℝ) := by
    have h2 := Real.le_sqrt_of_sq_le (le_max_right (2 : ℝ) ((4 * k₂' / k₁') ^ 2))
    rw [Real.sqrt_eq_rpow] at h2; have h3 := (div_le_iff₀ hk₁').mp h2; dsimp [q] at h3 ⊢; linarith
  let c₀ : ℝ := k₁' / 4; let c_q : ℝ := c₀ ^ 2 / (2 * q ^ 4) * ((q - 1) / (2 * π))
  have hc_q_pos : 0 < c_q := by positivity [hk₁', sub_pos.mpr (by linarith : 1 < q)]
  let C_lo : ℝ := Real.exp (-2) / 2 * (c_q / (4 * Real.log (q ^ 3)))
  refine ⟨C_lo, max ρ₁ (max (1 - R / q ^ 3) (max (1 - R ^ 2) (1 - Real.exp (-1)))),
    mul_pos (div_pos (Real.exp_pos _) two_pos) (div_pos hc_q_pos (mul_pos (by norm_num)
      (Real.log_pos hq3_gt1))), max_lt hρ₁_lt1 (max_lt (sub_lt_self _ (div_pos hR0 hq3_pos))
      (max_lt (sub_lt_self _ (sq_pos_of_pos hR0)) (sub_lt_self _ (Real.exp_pos _)))),
    fun ρ hρ₀ hρ1 ↦ ?_⟩
  rw [holderEntropyRate_half]; have hρ0 : 0 ≤ ρ := by linarith [(le_max_left _ _).trans hρ₀]
  let ε : ℝ := 1 - ρ; have hε_pos : 0 < ε := sub_pos.mpr hρ1; have hε_q3 : ε ≤ R / q ^ 3 := by
    dsimp [ε]; linarith [((le_max_left _ _).trans (le_max_right _ _)).trans hρ₀]
  have hε_R2 : ε ≤ R ^ 2 := by dsimp [ε]; linarith
    [((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hρ₀)]
  have hε_exp : ε ≤ Real.exp (-1) := by dsimp [ε]; linarith
    [((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hρ₀)]
  obtain ⟨hf_int, hS_int⟩ := hS_ge ρ ((le_max_left _ _).trans hρ₀) hρ1
  let P : Circle → ℝ := fun ξ ↦ poissonKernel 0 ((ρ : ℂ) * (ζ : ℂ)) (ξ : ℂ)
  let c := Real.log (∫ x : Circle, w x * P x ∂circleLebesgueMeasure) - Real.log (w ζ)
  let u : Circle → ℝ := fun ξ ↦ Real.log (w ξ) - Real.log (w ζ)
  let M : ℕ := Nat.floor (Real.log (R / ε) / Real.log (q ^ 3))
  have hq3_le_div : q ^ 3 ≤ R / ε := (le_div_iff₀ hε_pos).mpr
    ((mul_le_mul_of_nonneg_left hε_q3 hq3_pos.le).trans_eq (by field_simp [hq3_pos.ne']))
  have hM_ge1 : 1 ≤ M := Nat.floor_pos.mpr
    ((one_le_div (Real.log_pos hq3_gt1)).mpr (Real.log_le_log hq3_pos hq3_le_div))
  have hqM_le : q ^ (3 * M) * ε ≤ R := (le_div_iff₀ hε_pos).mp
    (by simpa only [← pow_mul] using pow_floor_log_le hq3_gt1 (hq3_gt1.le.trans hq3_le_div))
  let E : ℕ → Set Circle := fun m ↦
    Metric.closedBall ζ (q ^ (3 * m + 3) * ε) \ Metric.closedBall ζ (q ^ (3 * m) * ε)
  have hE_sub : ∀ m ∈ Finset.range M, E m ⊆ Metric.closedBall ζ R := fun m hm ↦
    Set.sdiff_subset.trans (Metric.closedBall_subset_closedBall ((mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by linarith) (by linarith [Finset.mem_range.mp hm]))
      hε_pos.le).trans hqM_le))
  have hE_disj : (Finset.range M : Set ℕ).PairwiseDisjoint E := fun m₁ _ m₂ _ hne ↦ by
    rw [Function.onFun, Set.disjoint_left]; intro ξ hξ₁ hξ₂
    have hlt : ∀ {k : ℕ}, ξ ∉ Metric.closedBall ζ (q ^ (3 * k) * ε) → q ^ (3 * k) * ε <
        ‖(ξ : ℂ) - (ζ : ℂ)‖ := fun h' ↦ by
      rw [mem_closedBall, not_le] at h'; change q ^ (3 * _) * ε < dist (ξ : ℂ) (ζ : ℂ) at h'
      rwa [Complex.dist_eq] at h'
    rcases lt_or_gt_of_ne hne with h12 | h21
    · have := dist_le_of_mem_closedBall hξ₁.1; have := hlt hξ₂.2; nlinarith [
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (a := q) (by linarith)
          (by omega : 3 * m₁ + 3 ≤ 3 * m₂)) hε_pos.le]
    · have := dist_le_of_mem_closedBall hξ₂.1; have := hlt hξ₁.2; nlinarith [
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (a := q) (by linarith)
          (by omega : 3 * m₂ + 3 ≤ 3 * m₁)) hε_pos.le]
  have hEm_ge : ∀ m ∈ Finset.range M,
      c_q * ε ≤ ∫ ξ in E m, (u ξ - c) ^ 2 * P ξ ∂circleLebesgueMeasure := fun m hm ↦ by
    let B₁ := Metric.closedBall ζ (q ^ (3 * m + 1) * ε) \ Metric.closedBall ζ (q ^ (3 * m) * ε)
    let B₂ := Metric.closedBall ζ (q ^ (3 * m + 3) * ε) \ Metric.closedBall ζ (q ^ (3 * m + 2) * ε)
    have hB₁_sub : B₁ ⊆ E m := Set.sdiff_subset_sdiff_left (Metric.closedBall_subset_closedBall
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by omega)) hε_pos.le))
    have hB₂_sub : B₂ ⊆ E m := Set.sdiff_subset_sdiff_right (Metric.closedBall_subset_closedBall
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by omega)) hε_pos.le))
    have hR_hi_le : q ^ (3 * m + 3) * ε ≤ R := (mul_le_mul_of_nonneg_right (pow_le_pow_right₀
      (by linarith) (by linarith [Finset.mem_range.mp hm])) hε_pos.le).trans hqM_le
    let α : ℝ := c₀ * (q ^ (3 * m + 2) * ε) ^ (1 / 2 : ℝ)
    have hgap : 2 * α ≤ k₁' * (q ^ (3 * m + 2) * ε) ^ (1 / 2 : ℝ) -
        k₂' * (q ^ (3 * m + 1) * ε) ^ (1 / 2 : ℝ) := by
      dsimp [α, c₀]; rw [show (q ^ (3 * m + 2) * ε) ^ (1 / 2 : ℝ) = q ^ (1 / 2 : ℝ) *
          (q ^ (3 * m + 1) * ε) ^ (1 / 2 : ℝ) by rw [show q ^ (3 * m + 2) * ε = q *
          (q ^ (3 * m + 1) * ε) by rw [pow_succ']; ring, Real.mul_rpow hq_pos.le (by positivity)]]
      nlinarith [show (0 : ℝ) ≤ (q ^ (3 * m + 1) * ε) ^ (1 / 2 : ℝ) by positivity]
    have hm₁ : (q - 1) * q ^ (3 * m) * ε / (2 * π) ≤ circleLebesgueMeasure.real B₁ := by
      have hle := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (a := q) (by linarith)
        (by omega : 3 * m + 1 ≤ 3 * m + 3)) hε_pos.le
      simpa [show q ^ (3 * m + 1) * ε - q ^ (3 * m) * ε = (q - 1) * q ^ (3 * m) * ε by
        rw [pow_succ]; ring] using circleLebesgueMeasure_real_shell_ge (ζ := ζ)
        (r₁ := q ^ (3 * m) * ε) (r₂ := q ^ (3 * m + 1) * ε) (by positivity)
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by omega)) hε_pos.le)
        (by linarith [hle.trans hR_hi_le])
    have hm₂ : (q - 1) * q ^ (3 * m) * ε / (2 * π) ≤ circleLebesgueMeasure.real B₂ :=
      (div_le_div_of_nonneg_right (by
        rw [show q ^ (3 * m + 3) * ε - q ^ (3 * m + 2) * ε = (q - 1) * q ^ (3 * m + 2) * ε by
          rw [pow_succ]; ring]
        nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (a := q)
          (by linarith) (by omega) : q ^ (3 * m) ≤ q ^ (3 * m + 2)) hε_pos.le)
          (by linarith : 0 ≤ q - 1)]) (by positivity)).trans (circleLebesgueMeasure_real_shell_ge
        (by positivity) (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by omega))
        hε_pos.le) (by linarith))
    have hsq : α ^ 2 = c₀ ^ 2 * (q ^ (3 * m + 2) * ε) := by
      rw [mul_pow, ← Real.rpow_natCast ((q ^ (3 * m + 2) * ε) ^ (1 / 2 : ℝ)) 2,
        ← Real.rpow_mul (by positivity)]; norm_num
    have hrate_eq : α ^ 2 * (ε / (2 * (q ^ (3 * m + 3) * ε) ^ 2)) *
        ((q - 1) * q ^ (3 * m) * ε / (2 * π)) = c_q * ε := by
      rw [hsq, pow_add q (3 * m) 3, pow_add q (3 * m) 2]
      dsimp [c_q]; field_simp [hε_pos.ne', hq_pos.ne', Real.pi_pos.ne']
    exact hrate_eq ▸ dichotomy_setIntegral_ge (u := u) (c := c)
      (measurableSet_closedBall.diff measurableSet_closedBall)
      (measurableSet_closedBall.diff measurableSet_closedBall) hB₁_sub hB₂_sub (hE_sub m hm)
      (fun ξ hξ ↦ (dist_bounds_of_mem_sdiff hξ).2.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by linarith) (by omega)) hε_pos.le))
      (fun ξ hξ ↦ (dist_bounds_of_mem_sdiff hξ).2) hρ0 hρ1 (mul_pos (pow_pos hq_pos _) hε_pos)
      (le_mul_of_one_le_left hε_pos.le (one_le_pow₀ (by linarith))) (by positivity) hm₁ hm₂
      (fun ξ hξ ↦ (hu_bdd ξ (hE_sub m hm (hB₁_sub hξ))).2.2.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) (dist_bounds_of_mem_sdiff hξ).2 (by norm_num)) hk₂'.le))
      (fun ξ hξ ↦ (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
        (dist_bounds_of_mem_sdiff hξ).1 (by norm_num)) hk₁'.le).trans
        (hu_bdd ξ (hE_sub m hm (hB₂_sub hξ))).2.1) hgap hf_int
  have hsum_le : ∑ m ∈ Finset.range M, ∫ ξ in E m, (u ξ - c) ^ 2 * P ξ ∂circleLebesgueMeasure ≤
      ∫ ξ in Metric.closedBall ζ R, (u ξ - c) ^ 2 * P ξ ∂circleLebesgueMeasure := by
    rw [← integral_biUnion_finset (Finset.range M) (fun _ _ ↦
      measurableSet_closedBall.diff measurableSet_closedBall) hE_disj fun m hm ↦
      hf_int.mono_set (hE_sub m hm)]
    exact setIntegral_mono_set hf_int (Eventually.of_forall fun ξ ↦ mul_nonneg (sq_nonneg _)
      (poissonKernel_circle_radial_pos hρ0 hρ1 ζ ξ).le)
      (ae_of_all _ fun _ h ↦ iUnion₂_subset hE_sub h)
  have hM_bd : |Real.log ε| / (4 * Real.log (q ^ 3)) ≤ (M : ℝ) := by
    have h1 := Real.log_le_log hε_pos hε_R2; rw [Real.log_pow, Nat.cast_ofNat] at h1
    have hlog_R_bd : -(Real.log ε) / 2 ≤ Real.log (R / ε) := by
      rw [Real.log_div hR0.ne' hε_pos.ne']; linarith
    have hlog_ε_abs : |Real.log ε| = -Real.log ε := abs_of_nonpos (Real.log_nonpos hε_pos.le
      (hε_exp.trans (Real.exp_le_one_iff.mpr (by norm_num))))
    have hM_succ : |Real.log ε| / (2 * Real.log (q ^ 3)) < (M : ℝ) + 1 :=
      (by rw [hlog_ε_abs, div_le_div_iff₀ (mul_pos two_pos (Real.log_pos hq3_gt1))
            (Real.log_pos hq3_gt1)]; nlinarith [Real.log_pos hq3_gt1] :
        |Real.log ε| / (2 * Real.log (q ^ 3)) ≤ Real.log (R / ε) / Real.log (q ^ 3)).trans_lt
        (Nat.lt_floor_add_one _)
    have hM_one : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge1
    linarith [show |Real.log ε| / (4 * Real.log (q ^ 3)) = |Real.log ε| / (2 * Real.log (q ^ 3)) /
      2 by ring]
  exact hS_int.trans' ((mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hM_bd
    (by positivity)).trans (((show (M : ℝ) * (c_q * ε) = ∑ _ ∈ Finset.range M, (c_q * ε) by
      simp).symm ▸ Finset.sum_le_sum hEm_ge).trans hsum_le))
    (div_nonneg (Real.exp_pos (-2)).le zero_le_two)).trans' (le_of_eq (by dsimp [C_lo]; ring)))

private lemma szegoEntropy_lower_half_lt {μ : Measure Circle} [IsProbabilityMeasure μ]
    (hμ : IsSzegoMeasure μ) {w : Circle → ℝ} (hw_meas : Measurable w) (hw_nn : ∀ ξ, 0 ≤ w ξ)
    (hμ_eq : μ = circleLebesgueMeasure.withDensity (fun ξ ↦ ENNReal.ofReal (w ξ)))
    {ζ : Circle} {I : Set Circle} (hI : I ∈ 𝓝 ζ) (hw_cont : ContinuousOn w I) (hwζ : 0 < w ζ)
    {R s k₁' k₂' : ℝ} (hR0 : 0 < R) (hR1 : R ≤ 1) (hs_gt : 1 / 2 < s) (hk₁' : 0 < k₁')
    (hk₂' : 0 < k₂') (hu_bdd : ∀ ξ ∈ Metric.closedBall ζ R, |Real.log (w ξ) - Real.log (w ζ)| ≤ 1 ∧
      k₁' * ‖(ξ : ℂ) - (ζ : ℂ)‖ ^ s ≤ |Real.log (w ξ) - Real.log (w ζ)| ∧
      |Real.log (w ξ) - Real.log (w ζ)| ≤ k₂' * ‖(ξ : ℂ) - (ζ : ℂ)‖ ^ s) :
    ∃ C_lo ρ₀ : ℝ, 0 < C_lo ∧ ρ₀ < 1 ∧ ∀ ρ : ℝ, ρ₀ ≤ ρ → ρ < 1 →
      C_lo * holderEntropyRate s ρ ≤ szegoEntropy μ ((ρ : ℂ) * (ζ : ℂ)) := by
  have hs : 0 < s := by linarith
  obtain ⟨ρ₁, _, hρ₁_lt1, hS_ge⟩ := szegoEntropy_ge_setIntegral_sq_on hμ hw_meas hw_nn
    hμ_eq hI hw_cont hwζ (fun ξ hξ ↦ (hu_bdd ξ hξ).1)
  let q : ℝ := max 2 ((4 * k₂' / k₁') ^ (1 / s)); have hq2 : 2 ≤ q := le_max_left _ _
  have hq_pos : 0 < q := by linarith
  have hq_rpow : 4 * k₂' ≤ k₁' * q ^ s := ((div_le_iff₀ hk₁').mp ((by rw [← Real.rpow_mul
    (by positivity), one_div_mul_cancel hs.ne', Real.rpow_one] : 4 * k₂' / k₁' =
    ((4 * k₂' / k₁') ^ (1 / s)) ^ s).trans_le (Real.rpow_le_rpow (by positivity)
    (le_max_right _ _) hs.le))).trans_eq (mul_comm _ _)
  let c₀ : ℝ := k₁' / 4; let m₀ : ℝ := (R / q ^ 2 - R / q ^ 3) / (2 * π)
  have hm₀_pos : 0 < m₀ := div_pos (sub_pos.mpr (div_lt_div_of_pos_left hR0 (pow_pos hq_pos 2)
    (by nlinarith))) (by positivity)
  let α : ℝ := c₀ * (R / q) ^ s; have hα_pos : 0 < α := mul_pos (div_pos hk₁' (by norm_num))
    (Real.rpow_pos_of_pos (div_pos hR0 hq_pos) _)
  let C_lo : ℝ := Real.exp (-2) / 2 * (α ^ 2 * (1 / (2 * R ^ 2)) * m₀)
  refine ⟨C_lo, max ρ₁ (1 - R), by positivity, max_lt hρ₁_lt1 (by linarith), fun ρ hρ₀ hρ1 ↦ ?_⟩
  rw [holderEntropyRate_of_half_lt hs_gt]
  obtain ⟨hf_int, hS_int⟩ := hS_ge ρ ((le_max_left _ _).trans hρ₀) hρ1
  let P : Circle → ℝ := fun ξ ↦ poissonKernel 0 ((ρ : ℂ) * (ζ : ℂ)) (ξ : ℂ)
  let c := Real.log (∫ x : Circle, w x * P x ∂circleLebesgueMeasure) - Real.log (w ζ)
  let u : Circle → ℝ := fun ξ ↦ Real.log (w ξ) - Real.log (w ζ)
  let A₁ := Metric.closedBall ζ (R / q ^ 2) \ Metric.closedBall ζ (R / q ^ 3)
  let A₂ := Metric.closedBall ζ R \ Metric.closedBall ζ (R / q)
  have hA₁_sub : A₁ ⊆ Metric.closedBall ζ R :=
    Set.sdiff_subset.trans (Metric.closedBall_subset_closedBall (div_le_self hR0.le (by nlinarith)))
  have hgap : 2 * α ≤ k₁' * (R / q) ^ s - k₂' * (R / q ^ 2) ^ s := by
    dsimp [α, c₀]; rw [show (R / q) ^ s = q ^ s * (R / q ^ 2) ^ s by
      rw [← Real.mul_rpow hq_pos.le (by positivity),
        show q * (R / q ^ 2) = R / q by field_simp [hq_pos.ne']]]
    nlinarith [show (0 : ℝ) ≤ (R / q ^ 2) ^ s by positivity]
  have hm₁ : m₀ ≤ circleLebesgueMeasure.real A₁ := circleLebesgueMeasure_real_shell_ge
    (by positivity) (div_le_div_of_nonneg_left hR0.le (pow_pos hq_pos 2) (by nlinarith))
    ((div_le_self hR0.le (by nlinarith)).trans (by linarith))
  have hm₂ : m₀ ≤ circleLebesgueMeasure.real A₂ :=
    (div_le_div_of_nonneg_right (by
      have : (R - R / q) - (R / q ^ 2 - R / q ^ 3) = R * (q - 1) * (q ^ 2 - 1) / q ^ 3 := by
        field_simp [hq_pos.ne']
      linarith [div_nonneg (mul_nonneg (mul_nonneg hR0.le (by linarith : 0 ≤ q - 1))
        (by nlinarith : 0 ≤ q ^ 2 - 1)) (by positivity : 0 ≤ q ^ 3)]) (by positivity)).trans
      (circleLebesgueMeasure_real_shell_ge (by positivity) (div_le_self hR0.le (by linarith))
        (by linarith))
  have h_int_ge := dichotomy_setIntegral_ge (u := u) (c := c)
    (measurableSet_closedBall.diff measurableSet_closedBall)
    (measurableSet_closedBall.diff measurableSet_closedBall) hA₁_sub Set.sdiff_subset Subset.rfl
    (fun ξ hξ ↦ (dist_bounds_of_mem_sdiff hξ).2.trans (div_le_self hR0.le (by nlinarith)))
    (fun ξ hξ ↦ (dist_bounds_of_mem_sdiff hξ).2) (by linarith [(le_max_left _ _).trans hρ₀]) hρ1
    hR0 (by linarith [(le_max_right _ _).trans hρ₀]) hα_pos.le hm₁ hm₂
    (fun ξ hξ ↦ (hu_bdd ξ (hA₁_sub hξ)).2.2.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) (dist_bounds_of_mem_sdiff hξ).2 hs.le) hk₂'.le))
    (fun ξ hξ ↦ (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
      (dist_bounds_of_mem_sdiff hξ).1 hs.le) hk₁'.le).trans (hu_bdd ξ (Set.sdiff_subset hξ)).2.1)
    hgap hf_int; exact hS_int.trans' ((mul_le_mul_of_nonneg_left h_int_ge
    (div_nonneg (Real.exp_pos _).le zero_le_two)).trans' (le_of_eq (by dsimp [C_lo]; ring)))

private lemma szegoEntropy_lower_holder {μ : Measure Circle} [IsProbabilityMeasure μ]
    (hμ : IsSzegoMeasure μ) {w : Circle → ℝ} (hw_meas : Measurable w) (hw_nn : ∀ ξ, 0 ≤ w ξ)
    (hμ_eq : μ = circleLebesgueMeasure.withDensity (fun ξ ↦ ENNReal.ofReal (w ξ)))
    {ζ : Circle} {I : Set Circle} (hI : I ∈ 𝓝 ζ) (hw_cont : ContinuousOn w I) (hwζ : 0 < w ζ)
    {R s k₁' k₂' : ℝ} (hR0 : 0 < R) (hR1 : R ≤ 1) (hs : 0 < s) (hk₁' : 0 < k₁') (hk₂' : 0 < k₂')
    (hu_bdd : ∀ ξ ∈ Metric.closedBall ζ R, |Real.log (w ξ) - Real.log (w ζ)| ≤ 1 ∧
      k₁' * ‖(ξ : ℂ) - (ζ : ℂ)‖ ^ s ≤ |Real.log (w ξ) - Real.log (w ζ)| ∧
      |Real.log (w ξ) - Real.log (w ζ)| ≤ k₂' * ‖(ξ : ℂ) - (ζ : ℂ)‖ ^ s) :
    ∃ C_lo ρ₀ : ℝ, 0 < C_lo ∧ ρ₀ < 1 ∧ ∀ ρ : ℝ, ρ₀ ≤ ρ → ρ < 1 →
      C_lo * holderEntropyRate s ρ ≤ szegoEntropy μ ((ρ : ℂ) * (ζ : ℂ)) := by
  rcases lt_trichotomy s (1 / 2) with hs_lt | rfl | hs_gt
  · exact szegoEntropy_lower_lt_half hμ hw_meas hw_nn hμ_eq hI hw_cont hwζ hR0 hR1 hs hs_lt hk₁'
      hk₂' hu_bdd
  · exact szegoEntropy_lower_half hμ hw_meas hw_nn hμ_eq hI hw_cont hwζ hR0 hR1 hk₁' hk₂' hu_bdd
  · exact szegoEntropy_lower_half_lt hμ hw_meas hw_nn hμ_eq hI hw_cont hwζ hR0 hR1 hs_gt hk₁' hk₂'
      hu_bdd

/-! ### Main Theorem and Regime Corollaries -/

/-- Radial asymptotics of Szegő relative entropy for locally Hölder densities: if `μ = w dm` is a
Szegő probability measure on `Circle` whose density `w` is continuous on a neighborhood `I` of `ζ`
with `w ζ > 0` and satisfies `k₁ ‖ξ - ζ‖ ^ s ≤ |w ξ - w ζ| ≤ k₂ ‖ξ - ζ‖ ^ s` on `I` for some
`s, k₁, k₂ > 0`, then `szegoEntropy μ (ρ * ζ)` is bounded above and below by positive constant
multiples of `holderEntropyRate s ρ` as `ρ → 1⁻`. -/
theorem szegoEntropy_radial_asymp_of_holder {μ : Measure Circle} [IsProbabilityMeasure μ]
    (hμ : IsSzegoMeasure μ) {w : Circle → ℝ} (hw_meas : Measurable w) (hw_nn : ∀ ξ, 0 ≤ w ξ)
    (hμ_eq : μ = circleLebesgueMeasure.withDensity (fun ξ ↦ ENNReal.ofReal (w ξ)))
    {ζ : Circle} {I : Set Circle} (hI : I ∈ 𝓝 ζ) (hw_cont : ContinuousOn w I) (hwζ : 0 < w ζ)
    {s k₁ k₂ : ℝ} (hs : 0 < s) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hsim : ∀ ξ ∈ I, k₁ * ‖(ξ : ℂ) - (ζ : ℂ)‖ ^ s ≤ |w ξ - w ζ| ∧
      |w ξ - w ζ| ≤ k₂ * ‖(ξ : ℂ) - (ζ : ℂ)‖ ^ s) :
    ∃ c₁ c₂ ρ₀ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ρ₀ < 1 ∧ ∀ ρ : ℝ, ρ₀ ≤ ρ → ρ < 1 →
      c₁ * holderEntropyRate s ρ ≤ szegoEntropy μ ((ρ : ℂ) * (ζ : ℂ)) ∧
      szegoEntropy μ ((ρ : ℂ) * (ζ : ℂ)) ≤ c₂ * holderEntropyRate s ρ := by
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.mem_nhds_iff.mp hI
  obtain ⟨r₂, hr₂, hr₂_cont⟩ := Metric.continuousAt_iff.mp (hw_cont.continuousAt hI)
    (w ζ / 2) (half_pos hwζ)
  let R : ℝ := min (1 : ℝ) (min (r₁ / 2) (r₂ / 2))
  have hR0 : 0 < R := lt_min zero_lt_one (lt_min (half_pos hr₁) (half_pos hr₂))
  have hR_I : Metric.closedBall ζ R ⊆ I := (Metric.closedBall_subset_ball (by
    linarith [min_le_right (1 : ℝ) (min (r₁ / 2) (r₂ / 2)),
      min_le_left (r₁ / 2) (r₂ / 2)])).trans hr₁_sub
  have hu_bdd : ∀ ξ ∈ Metric.closedBall ζ R, |Real.log (w ξ) - Real.log (w ζ)| ≤ 1 ∧
      (k₁ / (2 * w ζ)) * ‖(ξ : ℂ) - (ζ : ℂ)‖ ^ s ≤ |Real.log (w ξ) - Real.log (w ζ)| ∧
      |Real.log (w ξ) - Real.log (w ζ)| ≤ (2 * k₂ / w ζ) * ‖(ξ : ℂ) - (ζ : ℂ)‖ ^ s := fun ξ hξ ↦ by
    have hd_r₂ : dist ξ ζ < r₂ := by
      have hle : dist ξ ζ ≤ R := hξ
      linarith [hle.trans (min_le_right _ _), min_le_right (r₁ / 2) (r₂ / 2)]
    have hw_dist : |w ξ - w ζ| < w ζ / 2 := by simpa [Real.dist_eq] using hr₂_cont hd_r₂
    obtain ⟨_, h1, hlo, hhi⟩ := abs_log_div_bounds (w₁ := w ξ) hwζ
      (by linarith [(abs_lt.mp hw_dist).1]) (by linarith [(abs_lt.mp hw_dist).2])
    refine ⟨h1, ((by ring : (k₁ / (2 * w ζ)) * ‖(ξ : ℂ) - (ζ : ℂ)‖ ^ s = 1 / (2 * w ζ) *
        (k₁ * ‖(ξ : ℂ) - (ζ : ℂ)‖ ^ s)).trans_le (mul_le_mul_of_nonneg_left
        (hsim ξ (hR_I hξ)).1 (by positivity))).trans hlo, hhi.trans
      ((mul_le_mul_of_nonneg_left (hsim ξ (hR_I hξ)).2 (by positivity)).trans_eq (by ring))⟩
  obtain ⟨c₁, ρ_lo, hc₁, hρ_lo, hlo⟩ := szegoEntropy_lower_holder hμ hw_meas hw_nn hμ_eq hI
    hw_cont hwζ hR0 (min_le_left _ _) hs (by positivity) (by positivity) hu_bdd
  obtain ⟨c₂, ρ_up, hc₂, hρ_up, hhi⟩ := szegoEntropy_upper_holder hμ hw_meas hw_nn hμ_eq hwζ hR0
    (min_le_left _ _) hs (by positivity) (fun ξ hξ ↦ ⟨(hu_bdd ξ hξ).1, (hu_bdd ξ hξ).2.2⟩)
  exact ⟨c₁, c₂, max ρ_lo ρ_up, hc₁, hc₂, max_lt hρ_lo hρ_up, fun ρ hρ hρ1 ↦
    ⟨hlo ρ ((le_max_left _ _).trans hρ) hρ1, hhi ρ ((le_max_right _ _).trans hρ) hρ1⟩⟩

/-- Regime `1 / 2 < s` of `szegoEntropy_radial_asymp_of_holder`: linear rate `1 - ρ`. -/
theorem szegoEntropy_radial_asymp_of_half_lt {μ : Measure Circle} [IsProbabilityMeasure μ]
    (hμ : IsSzegoMeasure μ) {w : Circle → ℝ} (hw_meas : Measurable w) (hw_nn : ∀ ξ, 0 ≤ w ξ)
    (hμ_eq : μ = circleLebesgueMeasure.withDensity (fun ξ ↦ ENNReal.ofReal (w ξ)))
    {ζ : Circle} {I : Set Circle} (hI : I ∈ 𝓝 ζ) (hw_cont : ContinuousOn w I) (hwζ : 0 < w ζ)
    {s k₁ k₂ : ℝ} (hs : 1 / 2 < s) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hsim : ∀ ξ ∈ I, k₁ * ‖(ξ : ℂ) - (ζ : ℂ)‖ ^ s ≤ |w ξ - w ζ| ∧
      |w ξ - w ζ| ≤ k₂ * ‖(ξ : ℂ) - (ζ : ℂ)‖ ^ s) :
    ∃ c₁ c₂ ρ₀ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ρ₀ < 1 ∧ ∀ ρ : ℝ, ρ₀ ≤ ρ → ρ < 1 →
      c₁ * (1 - ρ) ≤ szegoEntropy μ ((ρ : ℂ) * (ζ : ℂ)) ∧
      szegoEntropy μ ((ρ : ℂ) * (ζ : ℂ)) ≤ c₂ * (1 - ρ) := by
  simpa only [holderEntropyRate_of_half_lt hs] using szegoEntropy_radial_asymp_of_holder
    hμ hw_meas hw_nn hμ_eq hI hw_cont hwζ (by linarith) hk₁ hk₂ hsim

/-- Critical regime `s = 1 / 2` of `szegoEntropy_radial_asymp_of_holder`. -/
theorem szegoEntropy_radial_asymp_half {μ : Measure Circle} [IsProbabilityMeasure μ]
    (hμ : IsSzegoMeasure μ) {w : Circle → ℝ} (hw_meas : Measurable w) (hw_nn : ∀ ξ, 0 ≤ w ξ)
    (hμ_eq : μ = circleLebesgueMeasure.withDensity (fun ξ ↦ ENNReal.ofReal (w ξ)))
    {ζ : Circle} {I : Set Circle} (hI : I ∈ 𝓝 ζ) (hw_cont : ContinuousOn w I) (hwζ : 0 < w ζ)
    {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hsim : ∀ ξ ∈ I, k₁ * ‖(ξ : ℂ) - (ζ : ℂ)‖ ^ (1 / 2 : ℝ) ≤ |w ξ - w ζ| ∧
      |w ξ - w ζ| ≤ k₂ * ‖(ξ : ℂ) - (ζ : ℂ)‖ ^ (1 / 2 : ℝ)) :
    ∃ c₁ c₂ ρ₀ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ρ₀ < 1 ∧ ∀ ρ : ℝ, ρ₀ ≤ ρ → ρ < 1 →
      c₁ * ((1 - ρ) * |Real.log (1 - ρ)|) ≤ szegoEntropy μ ((ρ : ℂ) * (ζ : ℂ)) ∧
      szegoEntropy μ ((ρ : ℂ) * (ζ : ℂ)) ≤ c₂ * ((1 - ρ) * |Real.log (1 - ρ)|) := by
  simpa only [holderEntropyRate_half] using szegoEntropy_radial_asymp_of_holder
    hμ hw_meas hw_nn hμ_eq hI hw_cont hwζ (by norm_num) hk₁ hk₂ hsim

/-- Regime `0 < s < 1 / 2` of `szegoEntropy_radial_asymp_of_holder`. -/
theorem szegoEntropy_radial_asymp_of_lt_half {μ : Measure Circle} [IsProbabilityMeasure μ]
    (hμ : IsSzegoMeasure μ) {w : Circle → ℝ} (hw_meas : Measurable w) (hw_nn : ∀ ξ, 0 ≤ w ξ)
    (hμ_eq : μ = circleLebesgueMeasure.withDensity (fun ξ ↦ ENNReal.ofReal (w ξ)))
    {ζ : Circle} {I : Set Circle} (hI : I ∈ 𝓝 ζ) (hw_cont : ContinuousOn w I) (hwζ : 0 < w ζ)
    {s k₁ k₂ : ℝ} (hs0 : 0 < s) (hs : s < 1 / 2) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hsim : ∀ ξ ∈ I, k₁ * ‖(ξ : ℂ) - (ζ : ℂ)‖ ^ s ≤ |w ξ - w ζ| ∧
      |w ξ - w ζ| ≤ k₂ * ‖(ξ : ℂ) - (ζ : ℂ)‖ ^ s) :
    ∃ c₁ c₂ ρ₀ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ρ₀ < 1 ∧ ∀ ρ : ℝ, ρ₀ ≤ ρ → ρ < 1 →
      c₁ * (1 - ρ) ^ (2 * s) ≤ szegoEntropy μ ((ρ : ℂ) * (ζ : ℂ)) ∧
      szegoEntropy μ ((ρ : ℂ) * (ζ : ℂ)) ≤ c₂ * (1 - ρ) ^ (2 * s) := by
  simpa only [holderEntropyRate_of_lt_half hs] using szegoEntropy_radial_asymp_of_holder
    hμ hw_meas hw_nn hμ_eq hI hw_cont hwζ hs0 hk₁ hk₂ hsim

/-! ### Non-Vacuity Witness and Erratum Witness -/

private lemma isSzego_prob_withDensity {w : Circle → ℝ} (hw_meas : Measurable w)
    (hw_pos : ∀ ξ : Circle, 0 < w ξ) (hw_int : Integrable w circleLebesgueMeasure)
    (hw_one : ∫ ξ : Circle, w ξ ∂circleLebesgueMeasure = 1)
    (hlog_int : Integrable (fun ξ : Circle ↦ Real.log (w ξ)) circleLebesgueMeasure) :
    let μ : Measure Circle := circleLebesgueMeasure.withDensity (fun ξ ↦ ENNReal.ofReal (w ξ))
    IsProbabilityMeasure μ ∧ IsSzegoMeasure μ := by
  intro μ
  have hrn_real : ∀ᵐ ξ : Circle ∂circleLebesgueMeasure,
      (μ.rnDeriv circleLebesgueMeasure ξ).toReal = w ξ :=
    (Measure.rnDeriv_withDensity circleLebesgueMeasure hw_meas.ennreal_ofReal).mono fun ξ hξ ↦ by
      simpa [ENNReal.toReal_ofReal (hw_pos ξ).le] using congrArg ENNReal.toReal hξ
  exact ⟨⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hw_int (Eventually.of_forall fun ξ ↦ (hw_pos ξ).le),
    hw_one, ENNReal.ofReal_one]⟩, hrn_real.mono fun ξ hξ ↦ hξ ▸ hw_pos ξ,
    hlog_int.congr (hrn_real.mono fun ξ hξ ↦ by simp [hξ])⟩

/-- Concrete non-vacuity witness for `szegoEntropy_radial_asymp_of_half_lt` via
`w(ξ) = poissonKernel 0 (1 / 2 : ℂ) ξ` at `ζ = 1` (`s = 2 > 1 / 2`). -/
theorem szegoEntropy_radial_asymp_poissonKernel_witness :
    let w : Circle → ℝ := fun ξ ↦ poissonKernel 0 (1 / 2 : ℂ) (ξ : ℂ)
    let μ : Measure Circle := circleLebesgueMeasure.withDensity (fun ξ ↦ ENNReal.ofReal (w ξ))
    IsProbabilityMeasure μ ∧ IsSzegoMeasure μ ∧
      ∃ c₁ c₂ ρ₀ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ρ₀ < 1 ∧ ∀ ρ : ℝ, ρ₀ ≤ ρ → ρ < 1 →
        c₁ * (1 - ρ) ≤ szegoEntropy μ ((ρ : ℂ) * ((1 : Circle) : ℂ)) ∧
        szegoEntropy μ ((ρ : ℂ) * ((1 : Circle) : ℂ)) ≤ c₂ * (1 - ρ) := by
  intro w μ
  have hw_eq : w = fun ξ : Circle ↦ poissonKernel 0 (((1 / 2 : ℝ) : ℂ) * ((1 : Circle) : ℂ))
      (ξ : ℂ) := by ext ξ; simp [w]
  have hw_cont := hw_eq ▸ poissonKernel_circle_radial_continuous (by norm_num) (by norm_num) 1
  have hw_pos : ∀ ξ, 0 < w ξ := fun ξ ↦ hw_eq ▸ poissonKernel_circle_radial_pos
    (by norm_num) (by norm_num) 1 ξ
  obtain ⟨hμ_prob, hμ_sz⟩ := isSzego_prob_withDensity hw_cont.measurable hw_pos
    (hw_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) (hw_eq ▸
      integral_poissonKernel_circleLebesgueMeasure (norm_radial_circle_lt (by norm_num)
      (by norm_num) 1)) ((hw_cont.log fun ξ ↦ (hw_pos ξ).ne').integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  have hw_val : ∀ ξ : Circle, w ξ = 3 / (1 + 2 * ‖(ξ : ℂ) - ((1 : Circle) : ℂ)‖ ^ 2) := fun ξ ↦ by
    have h := congrFun hw_eq ξ; rw [poissonKernel_circle_radial_eq (by norm_num) 1 ξ] at h
    rw [h]; field_simp [(by positivity : 0 < 1 + 2 * ‖(ξ : ℂ) - ((1 : Circle) : ℂ)‖ ^ 2).ne']; ring
  have hw1 : w 1 = 3 := by simp [hw_val]
  refine ⟨hμ_prob, hμ_sz, szegoEntropy_radial_asymp_of_half_lt hμ_sz hw_cont.measurable
    (fun ξ ↦ (hw_pos ξ).le) rfl Filter.univ_mem hw_cont.continuousOn (by linarith)
    (by norm_num : (1 / 2 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2 / 3) (by norm_num : (0 : ℝ) < 6)
    fun ξ _ ↦ ?_⟩
  have hr2 : ‖(ξ : ℂ) - ((1 : Circle) : ℂ)‖ ≤ 2 := by
    have h := norm_sub_le (ξ : ℂ) ((1 : Circle) : ℂ); rw [Circle.norm_coe, Circle.norm_coe] at h
    linarith
  have hdiff : |w ξ - w 1| = 6 * ‖(ξ : ℂ) - ((1 : Circle) : ℂ)‖ ^ 2 /
      (1 + 2 * ‖(ξ : ℂ) - ((1 : Circle) : ℂ)‖ ^ 2) := by
    rw [hw_val ξ, hw1, abs_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ (by positivity)).mpr (by
      nlinarith [sq_nonneg ‖(ξ : ℂ) - ((1 : Circle) : ℂ)‖]))), neg_sub]
    field_simp [(by positivity : 0 < 1 + 2 * ‖(ξ : ℂ) - ((1 : Circle) : ℂ)‖ ^ 2).ne']; ring
  rw [hdiff, Real.rpow_two]
  have hden_pos : ∀ x : Circle, 0 < 1 + 2 * ‖(x : ℂ) - ((1 : Circle) : ℂ)‖ ^ 2 := fun _ ↦ by
    positivity
  exact ⟨(div_le_div_of_nonneg_left (by positivity) (hden_pos ξ) (by
    nlinarith [norm_nonneg ((ξ : ℂ) - ((1 : Circle) : ℂ))] :
    1 + 2 * ‖(ξ : ℂ) - ((1 : Circle) : ℂ)‖ ^ 2 ≤ 9)).trans' (le_of_eq (by ring)),
    div_le_self (by positivity) (by linarith [sq_nonneg ‖(ξ : ℂ) - ((1 : Circle) : ℂ)‖])⟩

/-- Counterexample showing that in the radial entropy asymptotics for locally Hölder weights, for
every candidate bound `C : ℝ`, keeping `ζ = 1`, `I = Metric.closedBall 1 (1 / 2)`, `w(ζ) = 1 / 2`,
`s = 2`, and `k₁ = k₂ = 1 / 2` (in fact the entire restriction `w|_I`) fixed, one can choose an
absolutely continuous Szegő probability measure `μ = w dm` whose radial entropy `szegoEntropy μ
(ρ * 1)` exceeds `C * holderEntropyRate 2 ρ` for all `ρ` close enough to `1`. Thus the constants
necessarily depend on `∫_{𝕋 \ I} |log w| dm` as well. -/
theorem erratum_t2_constants_depend_on_log_L1 (C : ℝ) :
    let ζ : Circle := 1; let I : Set Circle := Metric.closedBall ζ (1 / 2)
    ∃ (w : Circle → ℝ) (_ : Measurable w) (_ : ∀ ξ : Circle, 0 ≤ w ξ) (μ : Measure Circle),
      μ = circleLebesgueMeasure.withDensity (fun ξ ↦ ENNReal.ofReal (w ξ)) ∧
      IsProbabilityMeasure μ ∧ IsSzegoMeasure μ ∧ I ∈ 𝓝 ζ ∧ ContinuousOn w I ∧ w ζ = 1 / 2 ∧
      (∀ ξ ∈ I, (1 / 2 : ℝ) * ‖(ξ : ℂ) - (ζ : ℂ)‖ ^ (2 : ℝ) ≤ |w ξ - w ζ| ∧
        |w ξ - w ζ| ≤ (1 / 2 : ℝ) * ‖(ξ : ℂ) - (ζ : ℂ)‖ ^ (2 : ℝ)) ∧
      ∃ ρ₀ : ℝ, ρ₀ < 1 ∧ ∀ ρ : ℝ, ρ₀ ≤ ρ → ρ < 1 →
        C * holderEntropyRate 2 ρ < szegoEntropy μ ((ρ : ℂ) * (ζ : ℂ)) := by
  classical
  intro ζ I
  let E₁ : Set Circle := Metric.closedBall (-1 : Circle) (1 / 2); let E₂ : Set Circle := (I ∪ E₁)ᶜ
  have hE₂_m : MeasurableSet E₂ := (measurableSet_closedBall.union measurableSet_closedBall).compl
  have hdisj : Disjoint I E₁ := Set.disjoint_left.mpr fun ξ (h1 : dist (ξ : ℂ) ((1 : Circle) : ℂ) ≤
      1 / 2) (h2 : dist (ξ : ℂ) ((-1 : Circle) : ℂ) ≤ 1 / 2) ↦ by
    have h2' : (2 : ℝ) = dist ((1 : Circle) : ℂ) ((-1 : Circle) : ℂ) := by
      rw [Complex.dist_eq]; norm_num
    linarith [dist_triangle ((1 : Circle) : ℂ) (ξ : ℂ) ((-1 : Circle) : ℂ),
      dist_comm (ξ : ℂ) ((1 : Circle) : ℂ)]
  have hmE₂_ge : 1 / 2 ≤ circleLebesgueMeasure.real E₂ := by
    have hc := measureReal_compl (μ := circleLebesgueMeasure) (s := I ∪ E₁)
      (measurableSet_closedBall.union measurableSet_closedBall)
    rw [measureReal_union hdisj measurableSet_closedBall, measureReal_def (s := Set.univ),
      measure_univ, ENNReal.toReal_one] at hc
    linarith [circleLebesgueMeasure_real_closedBall_le (ζ := ζ) (r := 1 / 2) (by norm_num)
      (by norm_num), circleLebesgueMeasure_real_closedBall_le (ζ := (-1 : Circle)) (r := 1 / 2)
      (by norm_num) (by norm_num)]
  let w₀ : Circle → ℝ := fun ξ ↦ 1 / 2 + 1 / 2 * ‖(ξ : ℂ) - (ζ : ℂ)‖ ^ 2
  have hw₀_cont : Continuous w₀ := continuous_const.add (continuous_const.mul
    (((continuous_subtype_val.sub continuous_const).norm).pow 2))
  let mI : ℝ := ∫ ξ in I, w₀ ξ ∂circleLebesgueMeasure; have hmI_ub : mI ≤ 5 / 32 :=
    ((setIntegral_mono_on (hw₀_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).integrableOn (integrableOn_const (C := (5 / 8 : ℝ)))
      measurableSet_closedBall fun ξ hξ ↦ by
        have := dist_le_of_mem_closedBall hξ; have := norm_nonneg ((ξ : ℂ) - (ζ : ℂ))
        dsimp [w₀]; nlinarith).trans_eq (by rw [setIntegral_const, smul_eq_mul])).trans (by
      nlinarith [circleLebesgueMeasure_real_closedBall_le (ζ := ζ) (r := 1 / 2) (by norm_num)
        (by norm_num)])
  let C' : ℝ := max C 0; let δ : ℝ := min (1 / 4) (Real.exp (-(16 * π * C' + 4)) / 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_log : Real.log (2 * δ) ≤ -(16 * π * C' + 4) := (Real.log_le_log (by positivity) (by
    linarith [min_le_right (1 / 4) (Real.exp (-(16 * π * C' + 4)) / 2)])).trans_eq (Real.log_exp _)
  let C₂ : ℝ := (1 - mI - δ * circleLebesgueMeasure.real E₁) / circleLebesgueMeasure.real E₂
  have hC₂_pos : 0 < C₂ := div_pos (by
    nlinarith [min_le_left (1 / 4) (Real.exp (-(16 * π * C' + 4)) / 2),
      circleLebesgueMeasure_real_closedBall_le (ζ := (-1 : Circle)) (r := 1 / 2) (by norm_num)
        (by norm_num)]) (by linarith)
  have hmI_nn : 0 ≤ mI :=
    setIntegral_nonneg measurableSet_closedBall fun ξ _ ↦ by dsimp [w₀]; positivity
  have hC₂_le : C₂ ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by
    linarith [hmI_nn, mul_nonneg hδ_pos.le (measureReal_nonneg (μ := circleLebesgueMeasure)
      (s := E₁))])
  let w : Circle → ℝ := fun ξ ↦ if ξ ∈ I then w₀ ξ else if ξ ∈ E₁ then δ else C₂
  have hw_meas : Measurable w := hw₀_cont.measurable.ite measurableSet_closedBall
    (measurable_const.ite measurableSet_closedBall measurable_const)
  have hw_pos : ∀ ξ, 0 < w ξ := fun ξ ↦ by
    dsimp [w]; split_ifs <;> first | (dsimp [w₀]; positivity) | exact hδ_pos | exact hC₂_pos
  have hw_int : Integrable w circleLebesgueMeasure := (integrable_const (2 : ℝ)).mono'
    hw_meas.aestronglyMeasurable (Eventually.of_forall fun ξ ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (hw_pos ξ)]; dsimp [w]; split_ifs with h1
      · have := dist_le_of_mem_closedBall h1; have := norm_nonneg ((ξ : ℂ) - (ζ : ℂ))
        dsimp [w₀]; nlinarith
      · exact (min_le_left (1 / 4 : ℝ) _).trans (by norm_num : (1 / 4 : ℝ) ≤ 2)
      · exact hC₂_le)
  have hlog_int : Integrable (fun ξ : Circle ↦ Real.log (w ξ)) circleLebesgueMeasure :=
    (integrable_const (max (Real.log 2) (max |Real.log δ| |Real.log C₂|))).mono'
      hw_meas.log.aestronglyMeasurable (Eventually.of_forall fun ξ ↦ by
      rw [Real.norm_eq_abs]; dsimp [w]; split_ifs with h1
      · have hlo := Real.log_le_log (by norm_num) (by
          dsimp [w₀]; linarith [sq_nonneg ‖(ξ : ℂ) - (ζ : ℂ)‖] : (1 / 2 : ℝ) ≤ w₀ ξ)
        have hhalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
        have hw0_hi : w₀ ξ ≤ 2 := by
          have := dist_le_of_mem_closedBall h1; have := norm_nonneg ((ξ : ℂ) - (ζ : ℂ))
          dsimp [w₀]; nlinarith
        exact abs_le.mpr ⟨by linarith [le_max_left (Real.log 2) (max |Real.log δ| |Real.log C₂|)],
          (Real.log_le_log (by dsimp [w₀]; positivity) hw0_hi).trans (le_max_left _ _)⟩
      · exact le_max_of_le_right (le_max_left _ _)
      · exact le_max_of_le_right (le_max_right _ _))
  have hwI : ∀ ξ ∈ I, w ξ = w₀ ξ := fun ξ hξ ↦ by
    dsimp [w]; exact ite_eq_left_iff.mpr fun h ↦ absurd hξ h
  have hwE₁ : ∀ ξ ∈ E₁, w ξ = δ := fun ξ hξ ↦ by
    dsimp [w]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Set.disjoint_right.mp hdisj hξ),
      ite_eq_left_iff.mpr fun h ↦ absurd hξ h]
  have hwE₂ : ∀ ξ ∈ E₂, w ξ = C₂ := fun ξ hξ ↦ by
    simp only [E₂, mem_compl_iff, mem_union, not_or] at hξ; dsimp [w]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hξ.1, ite_eq_right_iff.mpr fun h ↦ absurd h hξ.2]
  have hw_one : ∫ ξ : Circle, w ξ ∂circleLebesgueMeasure = 1 := by
    rw [← integral_add_compl (measurableSet_closedBall.union measurableSet_closedBall) hw_int,
      setIntegral_union hdisj measurableSet_closedBall hw_int.integrableOn hw_int.integrableOn]
    change (∫ ξ in I, w ξ ∂_) + (∫ ξ in E₁, w ξ ∂_) + (∫ ξ in E₂, w ξ ∂_) = 1
    rw [setIntegral_congr_fun measurableSet_closedBall hwI,
      setIntegral_congr_fun measurableSet_closedBall hwE₁, setIntegral_congr_fun hE₂_m hwE₂,
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_comm _ δ, mul_comm _ C₂]
    dsimp [C₂]; field_simp [(by linarith : circleLebesgueMeasure.real E₂ ≠ 0)]; ring
  let μ : Measure Circle := circleLebesgueMeasure.withDensity (fun ξ ↦ ENNReal.ofReal (w ξ))
  obtain ⟨hμ_prob, hμ_sz⟩ := isSzego_prob_withDensity hw_meas hw_pos hw_int hw_one hlog_int
  have hw_cont_on : ContinuousOn w I := hw₀_cont.continuousOn.congr hwI
  have hwζ : w ζ = 1 / 2 := by rw [hwI ζ (Metric.mem_closedBall_self (by norm_num))]; simp [w₀]
  refine ⟨w, hw_meas, fun ξ ↦ (hw_pos ξ).le, μ, rfl, hμ_prob, hμ_sz, Metric.closedBall_mem_nhds ζ
    (by norm_num), hw_cont_on, hwζ, fun ξ hξ ↦ ?_, ?_⟩
  · rw [hwI ξ hξ, hwζ]; dsimp [w₀]; rw [show 1 / 2 + 1 / 2 * ‖(ξ : ℂ) - (ζ : ℂ)‖ ^ 2 - 1 / 2 =
      1 / 2 * ‖(ξ : ℂ) - (ζ : ℂ)‖ ^ 2 by ring, Real.rpow_two, abs_of_nonneg (by positivity)]
    exact ⟨le_rfl, le_rfl⟩
  obtain ⟨δ_t, _, hδ_ball⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (tendsto_integral_mul_poissonKernel_of_continuousOn hw_int
      (Metric.closedBall_mem_nhds ζ (by norm_num)) hw_cont_on) (1 / 4) (by norm_num)
  refine ⟨max (1 / 2) (1 - δ_t / 2), max_lt (by norm_num) (by linarith), fun ρ hρ₀ hρ1 ↦ ?_⟩
  have hρ0 : 0 ≤ ρ := by linarith [le_max_left (1 / 2) (1 - δ_t / 2)]
  let P : Circle → ℝ := fun ξ ↦ poissonKernel 0 ((ρ : ℂ) * (ζ : ℂ)) (ξ : ℂ)
  let A : ℝ := ∫ ξ : Circle, w ξ * P ξ ∂circleLebesgueMeasure
  have hc_abs : |Real.log A - Real.log (1 / 2)| ≤ 1 := (abs_log_div_bounds (by norm_num)
    (by linarith [(abs_lt.mp (by simpa [Real.dist_eq, hwζ] using hδ_ball hρ1 (by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hρ1), neg_sub]
      linarith [le_max_right (1 / 2) (1 - δ_t / 2)]) : |A - 1 / 2| < 1 / 4)).1])
    (by linarith [(abs_lt.mp (by simpa [Real.dist_eq, hwζ] using hδ_ball hρ1 (by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hρ1), neg_sub]
      linarith [le_max_right (1 / 2) (1 - δ_t / 2)]) : |A - 1 / 2| < 1 / 4)).2])).2.1
  obtain ⟨_, _, hS_eq, hG_int⟩ := szegoEntropy_upper_and_exact hμ_sz hw_meas
    (fun ξ ↦ (hw_pos ξ).le) rfl (by rw [hwζ]; norm_num) hρ0 hρ1
  let c : ℝ := Real.log A - Real.log (w ζ)
  let G : Circle → ℝ := fun ξ ↦ (Real.exp (Real.log (w ξ) - Real.log (w ζ) - c) - 1 -
    (Real.log (w ξ) - Real.log (w ζ) - c)) * P ξ
  have hG_ge : ∀ ξ ∈ E₁, (16 * π * C' + 2) * ((1 - ρ) / 8) ≤ G ξ := fun ξ hξ ↦ by
    have hξw : w ξ = δ := by dsimp [w]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h
      (Set.disjoint_right.mp hdisj hξ), ite_eq_left_iff.mpr fun h ↦ absurd hξ h]
    have hu_eq : Real.log (w ξ) - Real.log (w ζ) = Real.log (2 * δ) := by rw [hξw, hwζ,
      Real.log_mul two_ne_zero hδ_pos.ne', show Real.log (1 / 2 : ℝ) = -Real.log 2 by simp]; ring
    have hc_ge : -1 ≤ c := by dsimp [c]; rw [hwζ]; exact (abs_le.mp hc_abs).1
    have hexp := Real.exp_pos (Real.log (w ξ) - Real.log (w ζ) - c); rw [hu_eq] at hexp
    exact mul_le_mul (by rw [hu_eq]; linarith [hδ_log]) ((poissonKernel_circle_radial_ge_of_dist_le
      hρ0 hρ1 (by norm_num : (0 : ℝ) < 2) (by linarith) (by
        have := norm_sub_le (ξ : ℂ) (ζ : ℂ); rw [Circle.norm_coe, Circle.norm_coe] at this
        linarith)).trans_eq' (by norm_num))
      (by linarith [sub_pos.mpr hρ1]) (exp_sub_one_sub_nonneg _)
  have hS_ge : (16 * π * C' + 2) * ((1 - ρ) / 8) * (1 / (2 * π)) ≤
      szegoEntropy μ ((ρ : ℂ) * (ζ : ℂ)) :=
    ((mul_le_mul_of_nonneg_left ((circleLebesgueMeasure_real_closedBall_ge (ζ := (-1 : Circle))
      (r := 1 / 2) (by norm_num) (by norm_num)).trans_eq' (by field_simp)) (mul_nonneg (by
        nlinarith [Real.pi_pos, le_max_right C 0]) (div_nonneg (sub_pos.mpr hρ1).le
        (by norm_num)))).trans_eq (by rw [setIntegral_const, smul_eq_mul, mul_comm])).trans
      ((setIntegral_mono_on (integrableOn_const (C := _)) hG_int.integrableOn
        measurableSet_closedBall hG_ge).trans ((setIntegral_le_integral hG_int
        (Eventually.of_forall fun ξ ↦ mul_nonneg (exp_sub_one_sub_nonneg _)
          (poissonKernel_circle_radial_pos hρ0 hρ1 ζ ξ).le)).trans_eq hS_eq.symm))
  rw [holderEntropyRate_of_half_lt (by norm_num : (1 / 2 : ℝ) < 2)]
  exact ((by field_simp [Real.pi_pos.ne']; ring : (16 * π * C' + 2) * ((1 - ρ) / 8) *
    (1 / (2 * π)) = (C' + 1 / (8 * π)) * (1 - ρ)) ▸ mul_lt_mul_of_pos_right (lt_add_of_le_of_pos
    (le_max_left C 0) (by positivity [Real.pi_pos])) (sub_pos.mpr hρ1)).trans_le hS_ge

end Papers.arxiv_2306_13722
