module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nils Gluth, Thomas Guhr, Alfred Hucht,
   "Random Matrices and the Free Energy of Ising-Like Models with Disorder", arXiv:2312.13231
   (v1), https://arxiv.org/abs/2312.13231, DOI: https://doi.org/10.21468/SciPostPhys.17.4.122.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2312_13231.CumulantAsymptotics
public import Papers.arxiv_2312_13231.SkewCirculant

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-!
# Scaling Regimes, Central Limit Theorem, and Half-Line Fourier Density

This module formalizes Section 5 (`sec4`, Eqs. (62)–(84)) and Section 6.2.1 (`sec:numsim`,
Eqs. (88)–(90)) of Nils Gluth, Thomas Guhr, and Alfred Hucht,
*Random Matrices and the Free Energy of Ising-Like Models with Disorder* (`arXiv:2312.13231v1`),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Coupling-strength rescaling and $M$-dependent variance (Section 5, Eqs. (62)–(63))**:
   - Variance rescaling $S \mapsto \sqrt{2\sigma^2}\,S$ in the Gaussian skew-circulant ensemble
     integral (Eq. (62)).
   - $M$-dependent inverse variance $1/(2\sigma^2) = M^\alpha$ (`scaledInvVar`, `scaledSigma`),
     scaled characteristic function `scaledSkewCirculantCharFun` (Eq. (63)), and exact
     identification with `skewCirculantCharFun`.
2. **Central Limit Theorem for the free energy (Section 5.1, Eqs. (64)–(67))**:
   - Phase invariance `identDistrib_modeLogNormSqAt` showing that for every unit-circle eigenvalue
     $w_0$ ($\|w_0\| = 1$), $\log|w_0 + w|^2$ has the exact same law under
     `modeGaussianMeasure σ` as `modeLogNormSq`.
   - Strict positivity `rescaledCumulant_two_pos` of the single-mode variance
     $\tilde{\kappa}_2(x) > 0$ for every $x > 0$.
   - Convergence in distribution (`tendstoInDistribution_freeEnergy_standardized`) and
     characteristic-function convergence (`tendsto_charFun_freeEnergy_standardized`) of the
     $(M/2)$-mode log-determinant free energy to a normal distribution with mean $\kappa_1$ and
     variance $\kappa_2$.
3. **Five scaling regimes for $1/(2\sigma^2) = M^\alpha$ (Section 5.2, Eqs. (68)–(84))**:
   - $\alpha < 0$ (Eqs. (68)–(72)): logarithmic mean growth with linear and $O(M^{1 + 2\alpha})$
     corrections, linear variance growth $\kappa_2(M, \alpha) / ((\pi^2/12) M) \to 1$, linear
     higher-order cumulant growth $\kappa_j(M, \alpha) / ((M/2) \psi^{(j-1)}(1)) \to 1$, and
     subleading exponent $1 + j\alpha$.
   - $\alpha = 0$ (Eqs. (73)–(74)): exact linear scaling with $M$-independent slopes.
   - $0 < \alpha < 1$ (Eqs. (75)–(78)): exponential suppression
     $\kappa_1(M, \alpha) < (M/2)\exp(-M^\alpha) \to 0$ and threshold exponent $1 - (j - 1)\alpha$.
   - $\alpha = 1$ (Eq. (79)): vanishing mean, $O(1)$ variance exponent $2 - 2 = 0$, and
     vanishing higher-order cumulants ($2 - j < 0$ for $j \ge 3$).
   - $\alpha > 1$: vanishing mean and negative scaling exponents $1 - (j - 1)\alpha < 0$ for all
     $j \ge 2$.
4. **Half-line real-part Fourier integral for the density (Section 6.2.1, Eqs. (88)–(90))**:
   - Reduction of $(2\pi)^{-1}\int_{-\infty}^\infty e^{-ikF}\chi_S(k \mid \sigma)\,dk$ to
     $\pi^{-1}\int_0^\infty \mathrm{Re}(e^{-ikF}\chi_S(k \mid \sigma))\,dk$ via
     `skewCirculantCharFun_neg`.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal Interval Matrix Nat NNReal Real Topology

namespace Papers.arxiv_2312_13231

/-! ### 1. Coupling-Strength Rescaling and `M`-Dependent Variance (Section 5, Eqs. (62)–(63)) -/

/-- Variance-rescaled coupling substitution `v ↦ √(2 σ²) • v` in the real skew-circulant
Gaussian ensemble integral (Section 5, Eq. (62)). -/
theorem couplingRescaledGaussianIntegral_eq {M : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (f : Matrix (Fin M) (Fin M) ℝ → ℝ) :
    (∫ v : Fin M → ℝ,
        ((2 * Real.pi * σ ^ 2) ^ (-(M : ℝ) / 2) *
          Real.exp (-Matrix.trace (skewCirculant v * (skewCirculant v)ᴴ) / (4 * σ ^ 2))) *
          f (skewCirculant v)) =
      ∫ u : Fin M → ℝ,
        (Real.pi ^ (-(M : ℝ) / 2) *
          Real.exp (-Matrix.trace (skewCirculant u * (skewCirculant u)ᴴ) / 2)) *
          f (skewCirculant (Real.sqrt (2 * σ ^ 2) • u)) := by
  let c : ℝ := Real.sqrt (2 * σ ^ 2)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hc_sq : c ^ 2 = 2 * σ ^ 2 := Real.sq_sqrt (by positivity)
  have hsub := Measure.integral_comp_smul (volume : Measure (Fin M → ℝ))
    (fun v : Fin M → ℝ ↦
      ((2 * Real.pi * σ ^ 2) ^ (-(M : ℝ) / 2) *
        Real.exp (-Matrix.trace (skewCirculant v * (skewCirculant v)ᴴ) / (4 * σ ^ 2))) *
        f (skewCirculant v)) c
  have hcard : Module.finrank ℝ (Fin M → ℝ) = M := by simp
  have hsub' :
      (∫ u : Fin M → ℝ,
          ((2 * Real.pi * σ ^ 2) ^ (-(M : ℝ) / 2) *
            Real.exp (-Matrix.trace (skewCirculant (c • u) * (skewCirculant (c • u))ᴴ) /
              (4 * σ ^ 2))) *
            f (skewCirculant (c • u))) =
        (c ^ M)⁻¹ *
          ∫ u : Fin M → ℝ,
            ((2 * Real.pi * σ ^ 2) ^ (-(M : ℝ) / 2) *
              Real.exp (-Matrix.trace (skewCirculant u * (skewCirculant u)ᴴ) / (4 * σ ^ 2))) *
              f (skewCirculant u) := by
    simpa only [hcard, abs_of_pos (inv_pos.mpr (pow_pos hc_pos M)), smul_eq_mul] using hsub
  have hcM : c ^ M * (2 * Real.pi * σ ^ 2) ^ (-(M : ℝ) / 2) =
      Real.pi ^ (-(M : ℝ) / 2) := by
    have h1 : c ^ M = (2 * σ ^ 2) ^ ((M : ℝ) / 2) := by
      rw [← Real.rpow_natCast c M,
        show c = (2 * σ ^ 2) ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow _,
        ← Real.rpow_mul (by positivity)]
      congr 1
      ring
    rw [h1, show 2 * Real.pi * σ ^ 2 = (2 * σ ^ 2) * Real.pi by ring,
      Real.mul_rpow (by positivity) Real.pi_pos.le, ← mul_assoc,
      ← Real.rpow_add (by positivity),
      show (M : ℝ) / 2 + -(M : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_mul]
  have htr_scale : ∀ u : Fin M → ℝ,
      -Matrix.trace (skewCirculant (c • u) * (skewCirculant (c • u))ᴴ) / (4 * σ ^ 2) =
        -Matrix.trace (skewCirculant u * (skewCirculant u)ᴴ) / 2 := by
    intro u
    rw [trace_skewCirculant_mul_conjTranspose_eq_sum_sq (c • u),
      trace_skewCirculant_mul_conjTranspose_eq_sum_sq u]
    have hsum : ∑ m : Fin M, (c • u) m ^ 2 = c ^ 2 * ∑ m : Fin M, u m ^ 2 := by
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    rw [hsum, hc_sq]
    have hσ2 : (4 * σ ^ 2 : ℝ) ≠ 0 := by positivity
    field_simp [hσ2]
    ring
  have hlin :
      (∫ v : Fin M → ℝ,
          ((2 * Real.pi * σ ^ 2) ^ (-(M : ℝ) / 2) *
            Real.exp (-Matrix.trace (skewCirculant v * (skewCirculant v)ᴴ) / (4 * σ ^ 2))) *
            f (skewCirculant v)) =
        c ^ M *
          ∫ u : Fin M → ℝ,
            ((2 * Real.pi * σ ^ 2) ^ (-(M : ℝ) / 2) *
              Real.exp (-Matrix.trace (skewCirculant (c • u) * (skewCirculant (c • u))ᴴ) /
                (4 * σ ^ 2))) *
              f (skewCirculant (c • u)) := by
    rw [hsub', ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero M hc_pos.ne'), one_mul]
  rw [hlin, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  dsimp only
  rw [htr_scale u]
  calc c ^ M *
        (((2 * Real.pi * σ ^ 2) ^ (-(M : ℝ) / 2) *
          Real.exp (-Matrix.trace (skewCirculant u * (skewCirculant u)ᴴ) / 2)) *
          f (skewCirculant (c • u)))
      = (c ^ M * (2 * Real.pi * σ ^ 2) ^ (-(M : ℝ) / 2)) *
          Real.exp (-Matrix.trace (skewCirculant u * (skewCirculant u)ᴴ) / 2) *
          f (skewCirculant (c • u)) := by ring
    _ = (Real.pi ^ (-(M : ℝ) / 2) *
          Real.exp (-Matrix.trace (skewCirculant u * (skewCirculant u)ᴴ) / 2)) *
          f (skewCirculant (c • u)) := by rw [hcM]

/-- Scaled inverse disorder variance `1 / (2 σ²) = M ^ α` (Section 5, Eq. (63)). -/
def scaledInvVar (M : ℕ) (α : ℝ) : ℝ :=
  (M : ℝ) ^ α

/-- Scaled disorder standard deviation `σ = (2 M ^ α) ^ (-1/2)` satisfying `1 / (2 σ²) = M ^ α`
for `0 < M` (Section 5, Eq. (63)). -/
def scaledSigma (M : ℕ) (α : ℝ) : ℝ :=
  (2 * (M : ℝ) ^ α) ^ (-(1 / 2 : ℝ))

/-- Positivity of `scaledSigma M α` for `0 < M`. -/
theorem scaledSigma_pos {M : ℕ} (hM : 0 < M) (α : ℝ) : 0 < scaledSigma M α := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  exact Real.rpow_pos_of_pos (by positivity) _

/-- Exact relation `1 / (2 * (scaledSigma M α) ^ 2) = M ^ α` for `0 < M`. -/
theorem one_div_two_mul_scaledSigma_sq {M : ℕ} (hM : 0 < M) (α : ℝ) :
    1 / (2 * (scaledSigma M α) ^ 2) = (M : ℝ) ^ α := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hbase : (0 : ℝ) < 2 * (M : ℝ) ^ α := by positivity
  have hsq : (scaledSigma M α) ^ 2 = (2 * (M : ℝ) ^ α)⁻¹ := by
    dsimp only [scaledSigma]
    rw [← Real.rpow_natCast ((2 * (M : ℝ) ^ α) ^ (-(1 / 2 : ℝ))) 2,
      ← Real.rpow_mul hbase.le,
      show -(1 / 2 : ℝ) * (2 : ℕ) = (-1 : ℝ) by norm_num,
      Real.rpow_neg_one]
  rw [hsq]
  field_simp [hbase.ne']

/-- Scaled characteristic function `χ_S(k | M ^ α)` under `1 / (2 σ²) = M ^ α`
(Section 5, Eq. (63)). -/
def scaledSkewCirculantCharFun (M : ℕ) (k α : ℝ) : ℂ :=
  (((M : ℂ) ^ (-Complex.I * α * k)) * Complex.Gamma (Complex.I * k + 1) *
    olverM (-Complex.I * k) 1 (-((M : ℝ) ^ α : ℝ))) ^ (M / 2)

/-- Unfolding identity for `scaledSkewCirculantCharFun`. -/
theorem scaledSkewCirculantCharFun_def (M : ℕ) (k α : ℝ) :
    scaledSkewCirculantCharFun M k α =
      (((M : ℂ) ^ (-Complex.I * α * k)) * Complex.Gamma (Complex.I * k + 1) *
        olverM (-Complex.I * k) 1 (-((M : ℝ) ^ α : ℝ))) ^ (M / 2) :=
  rfl

/-- Exact agreement `scaledSkewCirculantCharFun M k α = skewCirculantCharFun M k (scaledSigma M α)`
for `0 < M` (Section 5, Eq. (63)). -/
theorem scaledSkewCirculantCharFun_eq_skewCirculantCharFun {M : ℕ} (hM : 0 < M) (k α : ℝ) :
    scaledSkewCirculantCharFun M k α = skewCirculantCharFun M k (scaledSigma M α) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have h1 := one_div_two_mul_scaledSigma_sq hM α
  have h2σ2 : 2 * (scaledSigma M α) ^ 2 = ((M : ℝ) ^ α)⁻¹ := by
    calc 2 * (scaledSigma M α) ^ 2 = (1 / (2 * (scaledSigma M α) ^ 2))⁻¹ := by
          rw [one_div, inv_inv]
      _ = ((M : ℝ) ^ α)⁻¹ := by rw [h1]
  have hpow_eq :
      ((2 * (scaledSigma M α) ^ 2 : ℝ) : ℂ) ^ (Complex.I * k) =
        (M : ℂ) ^ (-Complex.I * α * k) := by
    have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    have hinv_pos : 0 < ((M : ℝ) ^ α)⁻¹ := inv_pos.mpr (Real.rpow_pos_of_pos hMpos α)
    rw [h2σ2, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hinv_pos.ne'),
      Complex.cpow_def_of_ne_zero hM_ne, ← Complex.ofReal_log hinv_pos.le,
      Real.log_inv, Real.log_rpow hMpos, ← Complex.ofReal_natCast,
      ← Complex.ofReal_log hMpos.le]
    congr 1
    push_cast
    ring
  rw [scaledSkewCirculantCharFun_def, skewCirculantCharFun_def, modeCharFun_def, h1, hpow_eq]

/-! ### 2. Phase Invariance and Central Limit Theorem (Section 5.1, Eqs. (64)–(67)) -/

/-- Shifted single-mode logarithmic squared modulus `Y_{w₀}(w) = log |w₀ + w|²` for a matrix
eigenvalue `w₀ : ℂ` (Section 5.1, Eq. (65)). -/
def modeLogNormSqAt (w₀ w : ℂ) : ℝ :=
  Real.log (Complex.normSq (w₀ + w))

/-- Unfolding identity for `modeLogNormSqAt`. -/
theorem modeLogNormSqAt_def (w₀ w : ℂ) :
    modeLogNormSqAt w₀ w = Real.log (Complex.normSq (w₀ + w)) :=
  rfl

/-- At `w₀ = 1`, `modeLogNormSqAt 1` coincides with `modeLogNormSq`. -/
@[simp]
theorem modeLogNormSqAt_one (w : ℂ) : modeLogNormSqAt 1 w = modeLogNormSq w :=
  rfl

private noncomputable def mulUnitEquiv {w₀ : ℂ} (hw₀ : ‖w₀‖ = 1) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun w := w₀ * w
  map_add' x y := mul_add w₀ x y
  map_smul' c x := by
    simp only [Complex.real_smul, RingHom.id_apply]
    ring
  invFun w := starRingEnd ℂ w₀ * w
  left_inv w := by
    have hmul : starRingEnd ℂ w₀ * w₀ = 1 := by
      have h1 : w₀ * starRingEnd ℂ w₀ = ((Complex.normSq w₀ : ℝ) : ℂ) := Complex.mul_conj w₀
      rw [Complex.normSq_eq_norm_sq, hw₀, one_pow, Complex.ofReal_one, mul_comm] at h1
      exact h1
    calc starRingEnd ℂ w₀ * (w₀ * w) = (starRingEnd ℂ w₀ * w₀) * w := by ring
      _ = w := by rw [hmul, one_mul]
  right_inv w := by
    have hmul : w₀ * starRingEnd ℂ w₀ = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw₀, one_pow, Complex.ofReal_one]
    calc w₀ * (starRingEnd ℂ w₀ * w) = (w₀ * starRingEnd ℂ w₀) * w := by ring
      _ = w := by rw [hmul, one_mul]
  norm_map' w := by
    change ‖w₀ * w‖ = ‖w‖
    rw [norm_mul, hw₀, one_mul]

private lemma measurePreserving_mul_unit_modeGaussianMeasure (σ : ℝ) {w₀ : ℂ} (hw₀ : ‖w₀‖ = 1) :
    MeasurePreserving (fun w : ℂ ↦ w₀ * w) (modeGaussianMeasure σ) (modeGaussianMeasure σ) := by
  let e := mulUnitEquiv hw₀
  have hvol : MeasurePreserving e volume volume := e.measurePreserving
  have hemb : MeasurableEmbedding e := e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hmeas : Measurable (fun w : ℂ ↦ w₀ * w) := measurable_const.mul measurable_id
  refine ⟨hmeas, ?_⟩
  ext s hs
  rw [Measure.map_apply hmeas hs, modeGaussianMeasure_def,
    withDensity_apply _ (hmeas hs), withDensity_apply _ hs]
  have hdens_inv : ∀ w : ℂ,
      ENNReal.ofReal ((2 * Real.pi * σ ^ 2)⁻¹ * Real.exp (-Complex.normSq (e w) / (2 * σ ^ 2))) =
        ENNReal.ofReal ((2 * Real.pi * σ ^ 2)⁻¹ * Real.exp (-Complex.normSq w / (2 * σ ^ 2))) := by
    intro w
    change ENNReal.ofReal ((2 * Real.pi * σ ^ 2)⁻¹ *
      Real.exp (-Complex.normSq (w₀ * w) / (2 * σ ^ 2))) = _
    have hnsq : Complex.normSq (w₀ * w) = Complex.normSq w := by
      rw [Complex.normSq_mul, Complex.normSq_eq_norm_sq, hw₀, one_pow, one_mul]
    rw [hnsq]
  have hmap_eq : (volume.map e) = volume := hvol.map_eq
  have hset_map :
      (∫⁻ z in s,
        ENNReal.ofReal ((2 * Real.pi * σ ^ 2)⁻¹ * Real.exp (-Complex.normSq z / (2 * σ ^ 2)))
        ∂(volume.map e)) =
      ∫⁻ w in e ⁻¹' s,
        ENNReal.ofReal ((2 * Real.pi * σ ^ 2)⁻¹ * Real.exp (-Complex.normSq (e w) / (2 * σ ^ 2))) :=
    setLIntegral_map hs (by fun_prop) hemb.measurable
  rw [hmap_eq] at hset_map
  have hpre : (fun z : ℂ ↦ w₀ * z) ⁻¹' s = e ⁻¹' s := rfl
  rw [hpre, hset_map]
  exact setLIntegral_congr_fun (e.continuous.measurable hs) fun w _ ↦ (hdens_inv w).symm

/-- **Phase invariance of the single-mode free-energy distribution (Section 5.1, Eq. (66))**:
for any unit-circle eigenvalue `w₀ : ℂ` (`‖w₀‖ = 1`), `modeLogNormSqAt w₀` has the exact same
distribution under `modeGaussianMeasure σ` as `modeLogNormSq`. -/
theorem identDistrib_modeLogNormSqAt (σ : ℝ) {w₀ : ℂ} (hw₀ : ‖w₀‖ = 1) :
    IdentDistrib (modeLogNormSqAt w₀) modeLogNormSq
      (modeGaussianMeasure σ) (modeGaussianMeasure σ) := by
  have hm : Measurable modeLogNormSq :=
    Real.measurable_log.comp
      (Complex.continuous_normSq.measurable.comp (measurable_const.add measurable_id))
  have hm₀ : Measurable (modeLogNormSqAt w₀) :=
    Real.measurable_log.comp
      (Complex.continuous_normSq.measurable.comp (measurable_const.add measurable_id))
  have hcomp : modeLogNormSqAt w₀ ∘ (fun w : ℂ ↦ w₀ * w) = modeLogNormSq := by
    ext w
    rw [Function.comp_apply, modeLogNormSqAt, modeLogNormSq_def]
    have hfac : w₀ + w₀ * w = w₀ * (1 + w) := by ring
    rw [hfac, Complex.normSq_mul, Complex.normSq_eq_norm_sq, hw₀, one_pow, one_mul]
  have hmap_mul : Measure.map (fun w : ℂ ↦ w₀ * w) (modeGaussianMeasure σ) =
      modeGaussianMeasure σ :=
    (measurePreserving_mul_unit_modeGaussianMeasure σ hw₀).map_eq
  refine ⟨hm₀.aemeasurable, hm.aemeasurable, ?_⟩
  calc Measure.map (modeLogNormSqAt w₀) (modeGaussianMeasure σ)
        = Measure.map (modeLogNormSqAt w₀)
            (Measure.map (fun w : ℂ ↦ w₀ * w) (modeGaussianMeasure σ)) := by rw [hmap_mul]
    _ = Measure.map (modeLogNormSqAt w₀ ∘ fun w : ℂ ↦ w₀ * w) (modeGaussianMeasure σ) :=
          Measure.map_map hm₀ (measurable_const.mul measurable_id)
    _ = Measure.map modeLogNormSq (modeGaussianMeasure σ) := by rw [hcomp]

/-- **Strict positivity of the single-mode free-energy variance**:
for every `0 < x`, `0 < rescaledCumulant 2 x`. -/
theorem rescaledCumulant_two_pos {x : ℝ} (hx : 0 < x) : 0 < rescaledCumulant 2 x := by
  set σ : ℝ := (2 * x) ^ (-(1 / 2 : ℝ))
  have hσ : 0 < σ := Real.rpow_pos_of_pos (by positivity) _
  have hx_eq : 1 / (2 * σ ^ 2) = x := by
    have hsq : σ ^ 2 = (2 * x)⁻¹ := by
      dsimp only [σ]
      rw [← Real.rpow_natCast ((2 * x) ^ (-(1 / 2 : ℝ))) 2,
        ← Real.rpow_mul (by positivity),
        show -(1 / 2 : ℝ) * (2 : ℕ) = (-1 : ℝ) by norm_num,
        Real.rpow_neg_one]
    rw [hsq]
    field_simp
  let P := modeGaussianMeasure σ
  have : IsProbabilityMeasure P := isProbabilityMeasure_modeGaussianMeasure hσ
  have hm : Measurable modeLogNormSq :=
    Real.measurable_log.comp
      (Complex.continuous_normSq.measurable.comp (measurable_const.add measurable_id))
  have h0_int := zero_mem_interior_integrableExpSet_modeLogNormSq hσ
  have hsq_int : Integrable (fun w : ℂ ↦ modeLogNormSq w ^ 2) P :=
    ProbabilityTheory.integrable_pow_of_zero_mem_interior_integrableExpSet h0_int 2
  have hmem : MemLp modeLogNormSq 2 P :=
    (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hsq_int
  have hcum2 : rescaledCumulant 2 x = ProbabilityTheory.variance modeLogNormSq P := by
    rw [← hx_eq, ← cumulant_modeLogNormSq_eq_rescaledCumulant hσ 2,
      ProbabilityTheory.cumulant_two_eq_variance h0_int]
  rw [hcum2, ProbabilityTheory.variance_eq_integral hm.aemeasurable]
  by_contra hnot
  push Not at hnot
  have hzero_int : ∫ w : ℂ, (modeLogNormSq w - ∫ y : ℂ, modeLogNormSq y ∂P) ^ 2 ∂P = 0 :=
    le_antisymm hnot (integral_nonneg fun _ ↦ sq_nonneg _)
  have hae_P : ∀ᵐ w : ℂ ∂P, (modeLogNormSq w - ∫ y : ℂ, modeLogNormSq y ∂P) ^ 2 = 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
      (hmem.sub (memLp_const _)).integrable_sq).mp hzero_int
  let μ₀ := ∫ y : ℂ, modeLogNormSq y ∂P
  have hae_vol : ∀ᵐ w : ℂ ∂volume, modeLogNormSq w = μ₀ := by
    rw [ae_iff] at hae_P
    rw [show P = modeGaussianMeasure σ from rfl, modeGaussianMeasure_def] at hae_P
    rw [withDensity_apply' _] at hae_P
    have hmeas_dens : Measurable fun w : ℂ ↦
        ENNReal.ofReal ((2 * Real.pi * σ ^ 2)⁻¹ * Real.exp (-Complex.normSq w / (2 * σ ^ 2))) := by
      fun_prop
    have hlt := (lintegral_eq_zero_iff' hmeas_dens.aemeasurable).mp hae_P
    have hs_meas : MeasurableSet {a : ℂ | ¬(modeLogNormSq a - μ₀) ^ 2 = 0} :=
      (((hm.sub measurable_const).pow_const 2) (measurableSet_singleton 0)).compl
    have hlt' := (ae_restrict_iff' hs_meas).mp hlt
    filter_upwards [hlt'] with w hw
    by_contra hne
    have hmem_set : w ∈ {a : ℂ | ¬(modeLogNormSq a - μ₀) ^ 2 = 0} := by
      simp only [mem_ofPred_eq, sq_eq_zero_iff, sub_eq_zero]
      exact hne
    have hpos_dens : 0 <
        ENNReal.ofReal ((2 * Real.pi * σ ^ 2)⁻¹ * Real.exp (-Complex.normSq w / (2 * σ ^ 2))) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    exact hpos_dens.ne' (hw hmem_set)
  have hcont0 : ContinuousAt modeLogNormSq (0 : ℂ) := by
    rw [show modeLogNormSq = fun w : ℂ ↦ Real.log (Complex.normSq (1 + w)) from
      funext modeLogNormSq_def]
    exact ContinuousAt.log (by fun_prop) (by norm_num)
  have hcont3 : ContinuousAt modeLogNormSq (3 : ℂ) := by
    rw [show modeLogNormSq = fun w : ℂ ↦ Real.log (Complex.normSq (1 + w)) from
      funext modeLogNormSq_def]
    exact ContinuousAt.log (by fun_prop) (by norm_num)
  have hval0 : modeLogNormSq (0 : ℂ) = 0 := by simp [modeLogNormSq_def]
  have hval3 : modeLogNormSq (3 : ℂ) = Real.log 16 := by
    rw [modeLogNormSq_def]
    norm_num [Complex.normSq_ofNat]
  have hlog16 : (1 : ℝ) < Real.log 16 := by
    have hexp : Real.exp 1 < 16 := Real.exp_one_lt_d9.trans (by norm_num)
    exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp
  have hball0 : ∀ᶠ w : ℂ in 𝓝 (0 : ℂ), |modeLogNormSq w - 0| < 1 / 2 :=
    (Metric.tendsto_nhds.mp hcont0.tendsto) (1 / 2) (by norm_num) |>.mono fun w hw ↦ by
      simpa [hval0, Real.dist_eq] using hw
  have hball3 : ∀ᶠ w : ℂ in 𝓝 (3 : ℂ), |modeLogNormSq w - Real.log 16| < 1 / 2 :=
    (Metric.tendsto_nhds.mp hcont3.tendsto) (1 / 2) (by norm_num) |>.mono fun w hw ↦ by
      simpa [hval3, Real.dist_eq] using hw
  obtain ⟨r₀, hr₀, hsub₀⟩ := Metric.mem_nhds_iff.mp hball0
  obtain ⟨r₃, hr₃, hsub₃⟩ := Metric.mem_nhds_iff.mp hball3
  have hnebot₀ : NeBot (ae (volume.restrict (Metric.ball (0 : ℂ) r₀))) :=
    ae_neBot.mpr (by simp [(Metric.measure_ball_pos volume (0 : ℂ) hr₀).ne'])
  have hnebot₃ : NeBot (ae (volume.restrict (Metric.ball (3 : ℂ) r₃))) :=
    ae_neBot.mpr (by simp [(Metric.measure_ball_pos volume (3 : ℂ) hr₃).ne'])
  obtain ⟨w₁, hw₁_ball, hw₁_eq⟩ :=
    ((ae_restrict_mem (μ := volume) (s := Metric.ball (0 : ℂ) r₀) measurableSet_ball).and
      (ae_restrict_of_ae hae_vol)).exists
  obtain ⟨w₂, hw₂_ball, hw₂_eq⟩ :=
    ((ae_restrict_mem (μ := volume) (s := Metric.ball (3 : ℂ) r₃) measurableSet_ball).and
      (ae_restrict_of_ae hae_vol)).exists
  have h1 : |μ₀| < 1 / 2 := by simpa [hw₁_eq] using hsub₀ hw₁_ball
  have h2 : |μ₀ - Real.log 16| < 1 / 2 := by simpa [hw₂_eq] using hsub₃ hw₂_ball
  linarith [(abs_lt.mp h1).2, (abs_lt.mp h2).1]

/-- For `0 < σ`, the infinite product Gaussian measure on `ℕ → ℂ` is a probability measure. -/
theorem isProbabilityMeasure_infinitePi_modeGaussian {σ : ℝ} (hσ : 0 < σ) :
    IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ ↦ modeGaussianMeasure σ) := by
  have : ∀ _ : ℕ, IsProbabilityMeasure (modeGaussianMeasure σ) :=
    fun _ ↦ isProbabilityMeasure_modeGaussianMeasure hσ
  infer_instance

/-- **Central Limit Theorem for the standardized free energy (Section 5.1, Eqs. (64)–(67))**:
for any `0 < σ` and any unit-circle eigenvalues `eigQ : ℕ → ℂ` (`∀ j, ‖eigQ j‖ = 1`), the
standardized sum of single-mode free-energy contributions
`(∑ j ∈ Finset.range n, log |eigQ j + z j|² - n * μ) / √(n * v)` under the product Gaussian
measure `Measure.infinitePi (fun _ : ℕ ↦ modeGaussianMeasure σ)` converges in distribution as
`n → ∞` to the standard normal distribution `gaussianReal 0 1`. -/
theorem tendstoInDistribution_freeEnergy_standardized {σ : ℝ} (hσ : 0 < σ)
    (eigQ : ℕ → ℂ) (heigQ : ∀ j : ℕ, ‖eigQ j‖ = 1)
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    let P_inf : Measure (ℕ → ℂ) := Measure.infinitePi fun _ : ℕ ↦ modeGaussianMeasure σ
    let μ : ℝ := rescaledCumulant 1 (1 / (2 * σ ^ 2))
    let v : ℝ := rescaledCumulant 2 (1 / (2 * σ ^ 2))
    @TendstoInDistribution ℕ ℝ Ω' (fun _ ↦ ℕ → ℂ) _ mΩ' _ _ _
      (fun n z ↦
        ((∑ j ∈ Finset.range n, modeLogNormSqAt (eigQ j) (z j)) - (n : ℝ) * μ) /
          Real.sqrt ((n : ℝ) * v))
      atTop Z (fun _ ↦ P_inf)
      (fun _ ↦ isProbabilityMeasure_infinitePi_modeGaussian hσ)
      P' ‹IsProbabilityMeasure P'› := by
  intro P_inf μ v
  have : IsProbabilityMeasure (modeGaussianMeasure σ) := isProbabilityMeasure_modeGaussianMeasure hσ
  have : ∀ _ : ℕ, IsProbabilityMeasure (modeGaussianMeasure σ) :=
    fun _ ↦ isProbabilityMeasure_modeGaussianMeasure hσ
  have : IsProbabilityMeasure P_inf := by dsimp only [P_inf]; infer_instance
  have hv_pos : 0 < v := rescaledCumulant_two_pos (by positivity)
  have hm : Measurable modeLogNormSq :=
    Real.measurable_log.comp
      (Complex.continuous_normSq.measurable.comp (measurable_const.add measurable_id))
  have hmAt : ∀ j : ℕ, Measurable (modeLogNormSqAt (eigQ j)) := fun _ ↦
    Real.measurable_log.comp
      (Complex.continuous_normSq.measurable.comp (measurable_const.add measurable_id))
  have h0_int := zero_mem_interior_integrableExpSet_modeLogNormSq hσ
  have hmem0 : MemLp modeLogNormSq 2 (modeGaussianMeasure σ) :=
    (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
      (ProbabilityTheory.integrable_pow_of_zero_mem_interior_integrableExpSet h0_int 2)
  have hmean0 : ∫ w : ℂ, modeLogNormSq w ∂modeGaussianMeasure σ = μ := by
    rw [← ProbabilityTheory.cumulant_one_eq_integral h0_int,
      cumulant_modeLogNormSq_eq_rescaledCumulant hσ 1]
  have hvar0 : ∫ w : ℂ, (modeLogNormSq w - μ) ^ 2 ∂modeGaussianMeasure σ = v := by
    rw [← hmean0, ← ProbabilityTheory.variance_eq_integral hm.aemeasurable,
      ← ProbabilityTheory.cumulant_two_eq_variance h0_int,
      cumulant_modeLogNormSq_eq_rescaledCumulant hσ 2]
  let X : ℕ → (ℕ → ℂ) → ℝ := fun j z ↦ (modeLogNormSqAt (eigQ j) (z j) - μ) / Real.sqrt v
  have hident_Y : ∀ j : ℕ,
      IdentDistrib (fun z : ℕ → ℂ ↦ modeLogNormSqAt (eigQ j) (z j)) modeLogNormSq
        P_inf (modeGaussianMeasure σ) := fun j ↦ by
    have hproj : IdentDistrib (fun z : ℕ → ℂ ↦ modeLogNormSqAt (eigQ j) (z j))
        (modeLogNormSqAt (eigQ j)) P_inf (modeGaussianMeasure σ) :=
      { aemeasurable_fst := ((hmAt j).comp (measurable_pi_apply j)).aemeasurable
        aemeasurable_snd := (hmAt j).aemeasurable
        map_eq := by
          change Measure.map (modeLogNormSqAt (eigQ j) ∘ fun z : ℕ → ℂ ↦ z j) P_inf = _
          rw [← Measure.map_map (hmAt j) (measurable_pi_apply j),
            Measure.infinitePi_map_eval] }
    exact hproj.trans (identDistrib_modeLogNormSqAt σ (heigQ j))
  have hident_X : ∀ j : ℕ, IdentDistrib (X j) (X 0) P_inf P_inf := fun j ↦ by
    have h1 := (hident_Y j).comp (u := fun y : ℝ ↦ (y - μ) / Real.sqrt v) (by fun_prop)
    have h0 := (hident_Y 0).comp (u := fun y : ℝ ↦ (y - μ) / Real.sqrt v) (by fun_prop)
    exact h1.trans h0.symm
  have hindep_base :
      iIndepFun (fun (j : ℕ) (z : ℕ → ℂ) ↦ modeLogNormSqAt (eigQ j) (z j)) P_inf :=
    ProbabilityTheory.iIndepFun_infinitePi fun j ↦ hmAt j
  have hindep_X : iIndepFun X P_inf :=
    hindep_base.comp (fun _ y ↦ (y - μ) / Real.sqrt v) (fun _ ↦ by fun_prop)
  have hX0_mean : ∫ z : ℕ → ℂ, X 0 z ∂P_inf = 0 := by
    have h0 := (hident_Y 0).comp (u := fun y : ℝ ↦ (y - μ) / Real.sqrt v) (by fun_prop)
    change ∫ z : ℕ → ℂ,
      ((fun y : ℝ ↦ (y - μ) / Real.sqrt v) ∘ fun z : ℕ → ℂ ↦ modeLogNormSqAt (eigQ 0) (z 0)) z
        ∂P_inf = 0
    rw [h0.integral_eq]
    simp_rw [Function.comp_apply, div_eq_mul_inv]
    rw [integral_mul_const, integral_sub (hmem0.integrable one_le_two) (integrable_const μ),
      integral_const, smul_eq_mul, probReal_univ, one_mul, hmean0, sub_self, zero_mul]
  have hX0_sq : ∫ z : ℕ → ℂ, X 0 z ^ 2 ∂P_inf = 1 := by
    have h0 := (hident_Y 0).comp (u := fun y : ℝ ↦ ((y - μ) / Real.sqrt v) ^ 2) (by fun_prop)
    change ∫ z : ℕ → ℂ,
      ((fun y : ℝ ↦ ((y - μ) / Real.sqrt v) ^ 2) ∘
        fun z : ℕ → ℂ ↦ modeLogNormSqAt (eigQ 0) (z 0)) z ∂P_inf = 1
    rw [h0.integral_eq]
    have hrew : ((fun y : ℝ ↦ ((y - μ) / Real.sqrt v) ^ 2) ∘ modeLogNormSq) =
        fun w : ℂ ↦ v⁻¹ * (modeLogNormSq w - μ) ^ 2 := by
      ext w
      dsimp only [Function.comp_apply]
      rw [div_pow, Real.sq_sqrt hv_pos.le, div_eq_inv_mul]
    rw [hrew, integral_const_mul, hvar0, inv_mul_cancel₀ hv_pos.ne']
  let c : ℕ → ℕ → ℝ := fun n _ ↦ (Real.sqrt (n : ℝ))⁻¹
  have hc_sq : Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range n, c n j ^ 2) atTop
      (𝓝 ((1 : ℝ≥0) : ℝ)) := by
    refine tendsto_atTop_of_eventually_const (i₀ := 1) fun n hn ↦ ?_
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    simp only [c, Finset.sum_const, Finset.card_range, nsmul_eq_mul, inv_pow,
      Real.sq_sqrt hnpos.le, NNReal.coe_one]
    exact mul_inv_cancel₀ hnpos.ne'
  have hc_max : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ j < n, |c n j| ≤ ε := by
    intro ε hε
    have ht : Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2) |>.comp
        tendsto_natCast_atTop_atTop |>.congr fun n ↦ (Real.sqrt_eq_rpow (n : ℝ)).symm)
    filter_upwards [(tendsto_order.mp ht).2 ε hε] with n hn j _
    dsimp only [c]
    rw [abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    exact hn.le
  have hclt := ProbabilityTheory.tendstoInDistribution_sum_mul_of_identDistrib
    hX0_mean hX0_sq hindep_X hident_X hc_sq hc_max hZ
  have hfg : (fun (n : ℕ) (z : ℕ → ℂ) ↦ ∑ j ∈ Finset.range n, c n j * X j z) =
      fun (n : ℕ) (z : ℕ → ℂ) ↦
        ((∑ j ∈ Finset.range n, modeLogNormSqAt (eigQ j) (z j)) - (n : ℝ) * μ) /
          Real.sqrt ((n : ℝ) * v) := by
    ext n z
    dsimp only [c, X]
    rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg n)]
    field_simp
  rwa [hfg] at hclt

/-- **Characteristic-function Gaussian convergence (Section 5.1, Eqs. (66)–(67))**:
for `0 < σ` and `k : ℝ`, with `μ = κ̃_1(1/(2σ²))` and `v = κ̃_2(1/(2σ²))`,
`modeCharFun (k / √(n v)) σ ^ n * exp(-i k n μ / √(n v)) → exp(-k² / 2)` as `n → ∞`. -/
theorem tendsto_charFun_freeEnergy_standardized {σ : ℝ} (hσ : 0 < σ) (k : ℝ) :
    let μ : ℝ := rescaledCumulant 1 (1 / (2 * σ ^ 2))
    let v : ℝ := rescaledCumulant 2 (1 / (2 * σ ^ 2))
    Tendsto
      (fun n : ℕ ↦
        (modeCharFun (k / Real.sqrt ((n : ℝ) * v)) σ) ^ n *
          Complex.exp (-Complex.I * k * ((n : ℝ) * μ) / Real.sqrt ((n : ℝ) * v)))
      atTop (𝓝 (Complex.exp (-(k : ℂ) ^ 2 / 2))) := by
  intro μ v
  let P_inf : Measure (ℕ → ℂ) := Measure.infinitePi fun _ : ℕ ↦ modeGaussianMeasure σ
  have : IsProbabilityMeasure (modeGaussianMeasure σ) := isProbabilityMeasure_modeGaussianMeasure hσ
  have : ∀ _ : ℕ, IsProbabilityMeasure (modeGaussianMeasure σ) :=
    fun _ ↦ isProbabilityMeasure_modeGaussianMeasure hσ
  have : IsProbabilityMeasure P_inf := by dsimp only [P_inf]; infer_instance
  have hv_pos : 0 < v := rescaledCumulant_two_pos (by positivity)
  have hm : Measurable modeLogNormSq :=
    Real.measurable_log.comp
      (Complex.continuous_normSq.measurable.comp (measurable_const.add measurable_id))
  have h0_int := zero_mem_interior_integrableExpSet_modeLogNormSq hσ
  have hmem0 : MemLp modeLogNormSq 2 (modeGaussianMeasure σ) :=
    (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
      (ProbabilityTheory.integrable_pow_of_zero_mem_interior_integrableExpSet h0_int 2)
  have hmean0 : ∫ w : ℂ, modeLogNormSq w ∂modeGaussianMeasure σ = μ := by
    rw [← ProbabilityTheory.cumulant_one_eq_integral h0_int,
      cumulant_modeLogNormSq_eq_rescaledCumulant hσ 1]
  have hvar0 : ∫ w : ℂ, (modeLogNormSq w - μ) ^ 2 ∂modeGaussianMeasure σ = v := by
    rw [← hmean0, ← ProbabilityTheory.variance_eq_integral hm.aemeasurable,
      ← ProbabilityTheory.cumulant_two_eq_variance h0_int,
      cumulant_modeLogNormSq_eq_rescaledCumulant hσ 2]
  let X : ℕ → (ℕ → ℂ) → ℝ := fun j z ↦ (modeLogNormSq (z j) - μ) / Real.sqrt v
  have hident_Y : ∀ j : ℕ,
      IdentDistrib (fun z : ℕ → ℂ ↦ modeLogNormSq (z j)) modeLogNormSq
        P_inf (modeGaussianMeasure σ) := fun j ↦
    { aemeasurable_fst := (hm.comp (measurable_pi_apply j)).aemeasurable
      aemeasurable_snd := hm.aemeasurable
      map_eq := by
        change Measure.map (modeLogNormSq ∘ fun z : ℕ → ℂ ↦ z j) P_inf = _
        rw [← Measure.map_map hm (measurable_pi_apply j), Measure.infinitePi_map_eval] }
  have hident_X : ∀ j : ℕ, IdentDistrib (X j) (X 0) P_inf P_inf := fun j ↦
    ((hident_Y j).comp (u := fun y : ℝ ↦ (y - μ) / Real.sqrt v) (by fun_prop)).trans
      ((hident_Y 0).comp (u := fun y : ℝ ↦ (y - μ) / Real.sqrt v) (by fun_prop)).symm
  have hindep_base : iIndepFun (fun (j : ℕ) (z : ℕ → ℂ) ↦ modeLogNormSq (z j)) P_inf :=
    ProbabilityTheory.iIndepFun_infinitePi fun _ ↦ hm
  have hindep_X : iIndepFun X P_inf :=
    hindep_base.comp (fun _ y ↦ (y - μ) / Real.sqrt v) (fun _ ↦ by fun_prop)
  have hX0_mem : MemLp (X 0) 2 P_inf := by
    have hsub_mem : MemLp (fun w : ℂ ↦ (Real.sqrt v)⁻¹ * (modeLogNormSq w - μ)) 2
        (modeGaussianMeasure σ) :=
      (hmem0.sub (memLp_const μ)).const_mul (Real.sqrt v)⁻¹
    have heq_fun : (fun w : ℂ ↦ (Real.sqrt v)⁻¹ * (modeLogNormSq w - μ)) =
        ((fun y : ℝ ↦ (y - μ) / Real.sqrt v) ∘ modeLogNormSq) := by
      ext w
      dsimp only [Function.comp_apply]
      rw [div_eq_inv_mul]
    rw [heq_fun] at hsub_mem
    exact ((hident_Y 0).comp (u := fun y : ℝ ↦ (y - μ) / Real.sqrt v) (by fun_prop)).memLp_iff.mpr
      hsub_mem
  have hX0_sq : ∫ z : ℕ → ℂ, X 0 z ^ 2 ∂P_inf = 1 := by
    have h0 := (hident_Y 0).comp (u := fun y : ℝ ↦ ((y - μ) / Real.sqrt v) ^ 2) (by fun_prop)
    change ∫ z : ℕ → ℂ,
      ((fun y : ℝ ↦ ((y - μ) / Real.sqrt v) ^ 2) ∘ fun z : ℕ → ℂ ↦ modeLogNormSq (z 0)) z
        ∂P_inf = 1
    rw [h0.integral_eq]
    have hrew : ((fun y : ℝ ↦ ((y - μ) / Real.sqrt v) ^ 2) ∘ modeLogNormSq) =
        fun w : ℂ ↦ v⁻¹ * (modeLogNormSq w - μ) ^ 2 := by
      ext w
      dsimp only [Function.comp_apply]
      rw [div_pow, Real.sq_sqrt hv_pos.le, div_eq_inv_mul]
    rw [hrew, integral_const_mul, hvar0, inv_mul_cancel₀ hv_pos.ne']
  let c : ℕ → ℕ → ℝ := fun n _ ↦ (Real.sqrt (n : ℝ))⁻¹
  have hc_sq : Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range n, c n j ^ 2) atTop
      (𝓝 ((1 : ℝ≥0) : ℝ)) := by
    refine tendsto_atTop_of_eventually_const (i₀ := 1) fun n hn ↦ ?_
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    simp only [c, Finset.sum_const, Finset.card_range, nsmul_eq_mul, inv_pow,
      Real.sq_sqrt hnpos.le, NNReal.coe_one]
    exact mul_inv_cancel₀ hnpos.ne'
  have hc_max : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ j < n, |c n j| ≤ ε := by
    intro ε hε
    have ht : Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2) |>.comp
        tendsto_natCast_atTop_atTop |>.congr fun n ↦ (Real.sqrt_eq_rpow (n : ℝ)).symm)
    filter_upwards [(tendsto_order.mp ht).2 ε hε] with n hn j _
    dsimp only [c]
    rw [abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    exact hn.le
  have hcf :=
    (isLindebergArray_mul_of_identDistrib hX0_mem hident_X hc_sq hc_max).tendsto_charFun_sum_exp
      (fun n ↦ (hindep_X.restrict (Finset.range n)).comp
        (fun j y ↦ c n j.1 * y) (fun _ ↦ by fun_prop))
      (fun n j _ ↦ by
        rw [integral_const_mul, (hident_X j).integral_eq]
        have h0 := (hident_Y 0).comp (u := fun y : ℝ ↦ (y - μ) / Real.sqrt v) (by fun_prop)
        change c n j * ∫ z : ℕ → ℂ,
          ((fun y : ℝ ↦ (y - μ) / Real.sqrt v) ∘ fun z : ℕ → ℂ ↦ modeLogNormSq (z 0)) z
            ∂P_inf = 0
        rw [h0.integral_eq]
        simp_rw [Function.comp_apply, div_eq_mul_inv]
        rw [integral_mul_const, integral_sub (hmem0.integrable one_le_two) (integrable_const μ),
          integral_const, smul_eq_mul, probReal_univ, one_mul, hmean0, sub_self,
          zero_mul, mul_zero])
      (hc_sq.congr fun n ↦ Finset.sum_congr rfl fun j _ ↦ by
        have hid_sq : IdentDistrib (fun z ↦ X j z ^ 2) (fun z ↦ X 0 z ^ 2) P_inf P_inf :=
          (hident_X j).comp (u := fun y : ℝ ↦ y ^ 2) (by fun_prop)
        simp_rw [mul_pow, integral_const_mul, hid_sq.integral_eq, hX0_sq, mul_one]) k
  have hcf_match :
      ∀ᶠ n : ℕ in atTop,
        MeasureTheory.charFun
          (P_inf.map fun z : ℕ → ℂ ↦ ∑ j ∈ Finset.range n, c n j * X j z) k =
        (modeCharFun (k / Real.sqrt ((n : ℝ) * v)) σ) ^ n *
          Complex.exp (-Complex.I * k * ((n : ℝ) * μ) / Real.sqrt ((n : ℝ) * v)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmeas_sum : Measurable fun z : ℕ → ℂ ↦ ∑ j ∈ Finset.range n, c n j * X j z :=
      Finset.measurable_sum _ fun j _ ↦
        measurable_const.mul (((hm.comp (measurable_pi_apply j)).sub measurable_const).div_const _)
    rw [MeasureTheory.charFun_apply_real, integral_map hmeas_sum.aemeasurable
      (by fun_prop : Continuous (fun y : ℝ ↦ Complex.exp ((k : ℂ) * (y : ℂ) * Complex.I))
        ).aestronglyMeasurable]
    let t : ℝ := k / Real.sqrt ((n : ℝ) * v)
    have hrew : (fun z : ℕ → ℂ ↦
        Complex.exp ((k : ℂ) * ((∑ j ∈ Finset.range n, c n j * X j z : ℝ) : ℂ) * Complex.I)) =
        fun z : ℕ → ℂ ↦
          Complex.exp (-Complex.I * k * ((n : ℝ) * μ) / Real.sqrt ((n : ℝ) * v)) *
            ∏ j ∈ Finset.range n,
              Complex.exp ((t : ℂ) * (modeLogNormSq (z j) : ℂ) * Complex.I) := by
      ext z
      have harg : (k : ℂ) * ((∑ j ∈ Finset.range n, c n j * X j z : ℝ) : ℂ) * Complex.I =
          (-Complex.I * k * ((n : ℝ) * μ) / Real.sqrt ((n : ℝ) * v)) +
            ∑ j ∈ Finset.range n, (t : ℂ) * (modeLogNormSq (z j) : ℂ) * Complex.I := by
        have harg_re : k * (∑ j ∈ Finset.range n, c n j * X j z) =
            -k * ((n : ℝ) * μ) / Real.sqrt ((n : ℝ) * v) +
              ∑ j ∈ Finset.range n, t * modeLogNormSq (z j) := by
          dsimp only [t, c, X]
          rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_range, nsmul_eq_mul, Real.sqrt_mul hnpos.le, ← Finset.mul_sum]
          have hn_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hnpos).ne'
          have hv_ne : Real.sqrt v ≠ 0 := (Real.sqrt_pos.mpr hv_pos).ne'
          field_simp [hn_ne, hv_ne]
          ring
        have hcast := congr_arg (fun r : ℝ ↦ (r : ℂ) * Complex.I) harg_re
        push_cast at hcast ⊢
        rw [hcast, add_mul, Finset.sum_mul]
        congr 1
        ring
      rw [harg, Complex.exp_add, Complex.exp_sum]
    rw [hrew, integral_const_mul, mul_comm]
    congr 1
    have hindep_exp :
        iIndepFun (fun (j : Fin n) (z : ℕ → ℂ) ↦
          Complex.exp ((t : ℂ) * (modeLogNormSq (z j.1) : ℂ) * Complex.I)) P_inf :=
      ((ProbabilityTheory.iIndepFun_infinitePi fun _ ↦ hm).precomp Fin.val_injective).comp
        (fun (_ : Fin n) (y : ℝ) ↦ Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I))
        (fun _ ↦ by fun_prop)
    have hprod_eq : (∫ z : ℕ → ℂ, ∏ j ∈ Finset.range n,
        Complex.exp ((t : ℂ) * (modeLogNormSq (z j) : ℂ) * Complex.I) ∂P_inf) =
        ∏ j : Fin n, ∫ z : ℕ → ℂ,
          Complex.exp ((t : ℂ) * (modeLogNormSq (z j.1) : ℂ) * Complex.I) ∂P_inf := by
      have h1 : (fun z : ℕ → ℂ ↦ ∏ j ∈ Finset.range n,
          Complex.exp ((t : ℂ) * (modeLogNormSq (z j) : ℂ) * Complex.I)) =
          fun z : ℕ → ℂ ↦ ∏ j : Fin n,
            Complex.exp ((t : ℂ) * (modeLogNormSq (z j.1) : ℂ) * Complex.I) := by
        ext z; rw [← Fin.prod_univ_eq_prod_range]
      rw [h1]
      simpa only [Finset.prod_apply] using hindep_exp.integral_prod_eq_prod_integral fun j ↦
        (by fun_prop : Measurable fun z : ℕ → ℂ ↦
          Complex.exp ((t : ℂ) * (modeLogNormSq (z j.1) : ℂ) * Complex.I)).aestronglyMeasurable
    rw [hprod_eq]
    have hmode : ∀ j : Fin n,
        (∫ z : ℕ → ℂ, Complex.exp ((t : ℂ) * (modeLogNormSq (z j.1) : ℂ) * Complex.I) ∂P_inf) =
          modeCharFun t σ := by
      intro j
      have hid := (hident_Y j.1).comp
        (u := fun y : ℝ ↦ Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I)) (by fun_prop)
      have hid_eq :
          (∫ z : ℕ → ℂ, Complex.exp ((t : ℂ) * (modeLogNormSq (z j.1) : ℂ) * Complex.I) ∂P_inf) =
            ∫ w : ℂ, Complex.exp ((t : ℂ) * (modeLogNormSq w : ℂ) * Complex.I)
              ∂modeGaussianMeasure σ :=
        hid.integral_eq
      rw [hid_eq, modeGaussianMeasure_def,
        integral_withDensity_eq_integral_toReal_smul
          (by fun_prop : Measurable fun w : ℂ ↦
            ENNReal.ofReal ((2 * Real.pi * σ ^ 2)⁻¹ * Real.exp (-Complex.normSq w / (2 * σ ^ 2))))
          (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      have hae : (fun w : ℂ ↦
          (ENNReal.ofReal ((2 * Real.pi * σ ^ 2)⁻¹ *
            Real.exp (-Complex.normSq w / (2 * σ ^ 2)))).toReal •
            Complex.exp ((t : ℂ) * (modeLogNormSq w : ℂ) * Complex.I)) =ᵐ[volume]
          fun w : ℂ ↦
            (((2 * Real.pi * σ ^ 2)⁻¹ * Real.exp (-Complex.normSq w / (2 * σ ^ 2)) : ℝ) : ℂ) *
              ((Complex.normSq (1 + w) : ℂ) ^ (Complex.I * t)) := by
        have hne : ∀ᵐ w : ℂ ∂volume, w ≠ -1 := by
          rw [ae_iff, show {w : ℂ | ¬ w ≠ -1} = {(-1 : ℂ)} by ext w; simp]; simp
        filter_upwards [hne] with w hw
        have hnsq : 0 < Complex.normSq (1 + w) :=
          Complex.normSq_pos.mpr fun h0 ↦ hw (by linear_combination h0)
        rw [ENNReal.toReal_ofReal (by positivity), Complex.real_smul]
        congr 1
        rw [modeLogNormSq_def,
          Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hnsq.ne'),
          ← Complex.ofReal_log hnsq.le]
        congr 1
        ring
      rw [integral_congr_ae hae, single_mode_complex_gaussian_integral t hσ (by simp)]
    simp_rw [hmode]
    rw [Finset.prod_const, Finset.card_fin]
  have hlim_eq : Complex.exp (-((1 : ℝ≥0) : ℂ) * (k : ℂ) ^ 2 / 2) =
      Complex.exp (-(k : ℂ) ^ 2 / 2) := by
    simp
  rw [hlim_eq] at hcf
  exact hcf.congr' hcf_match

/-! ### 3. Five Scaling Regimes for `1 / (2 σ²) = M ^ α` (Section 5.2, Eqs. (68)–(84)) -/

/-- Rescaled `j`-th cumulant `κ̃_j(M ^ α)` under `1 / (2 σ²) = M ^ α`
(Section 5.2, Eq. (71)). -/
def scaledRescaledCumulant (j M : ℕ) (α : ℝ) : ℝ :=
  rescaledCumulant j ((M : ℝ) ^ α)

/-- `j`-th cumulant `κ_j(M, α) = (M / 2) κ̃_j(M ^ α)` of the free energy under
`1 / (2 σ²) = M ^ α` (Section 5.2, Eqs. (68)–(84)). -/
def scaledFreeEnergyCumulant (j M : ℕ) (α : ℝ) : ℝ :=
  ((M : ℝ) / 2) * scaledRescaledCumulant j M α

/-- Subleading scaling exponent `1 + j * α` in the negative-`α` regime (Section 5.2.1,
Eq. (72)). -/
def negRegimeSubleadingExponent (j : ℕ) (α : ℝ) : ℝ :=
  1 + (j : ℝ) * α

/-- Leading scaling exponent `1 - (j - 1) * α` in the positive-`α` regime (Section 5.2.3,
Eq. (78)). -/
def posRegimeCumulantExponent (j : ℕ) (α : ℝ) : ℝ :=
  1 - ((j : ℝ) - 1) * α

private lemma tendsto_natCast_rpow_atTop_of_neg {α : ℝ} (hα : α < 0) :
    Tendsto (fun M : ℕ ↦ (M : ℝ) ^ α) atTop (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · have h := (tendsto_rpow_neg_atTop (neg_pos.mpr hα)).comp tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, neg_neg] using h
  · filter_upwards [eventually_ge_atTop 1] with M hM
    exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) α

/-- **Regime 1 (`α < 0`, Section 5.2.1, Eq. (69))**:
`κ̃_1(M ^ α) + α log M + γ → 0` as `M → ∞`. -/
theorem tendsto_scaledRescaledCumulant_one_add_log_add_eulerMascheroni {α : ℝ} (hα : α < 0) :
    Tendsto
      (fun M : ℕ ↦ scaledRescaledCumulant 1 M α + α * Real.log M + Real.eulerMascheroniConstant)
      atTop (𝓝 0) := by
  have hcomp := tendsto_upperIncompleteGamma_zero_add_log_add_eulerMascheroni.comp
    (tendsto_natCast_rpow_atTop_of_neg hα)
  refine hcomp.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with M hM
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  dsimp only [Function.comp_apply, scaledRescaledCumulant]
  rw [rescaledCumulant_one (Real.rpow_pos_of_pos hMpos α), Real.log_rpow hMpos]

/-- **Regime 1 next-order remainder bound (`α < 0`, Section 5.2.1, Eq. (69))**:
for `0 < M`,
`|κ_1(M, α) - (M / 2) (-α log M - γ + M ^ α)| ≤ M ^ (1 + 2 α) / 8`. -/
theorem abs_scaledFreeEnergyCumulant_one_sub_asymptotic_le {M : ℕ} (hM : 0 < M) (α : ℝ) :
    |scaledFreeEnergyCumulant 1 M α -
        ((M : ℝ) / 2) * (-α * Real.log M - Real.eulerMascheroniConstant + (M : ℝ) ^ α)| ≤
      (M : ℝ) ^ (1 + 2 * α) / 8 := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hxpos : (0 : ℝ) < (M : ℝ) ^ α := Real.rpow_pos_of_pos hMpos α
  have hrem := abs_upperIncompleteGamma_zero_sub_linear_le hxpos
  rw [Real.log_rpow hMpos] at hrem
  dsimp only [scaledFreeEnergyCumulant, scaledRescaledCumulant]
  rw [rescaledCumulant_one hxpos, ← mul_sub, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < (M : ℝ) / 2)]
  have hrem' :
      |Real.upperIncompleteGamma 0 ((M : ℝ) ^ α) -
          (-α * Real.log M - Real.eulerMascheroniConstant + (M : ℝ) ^ α)| ≤
        ((M : ℝ) ^ α) ^ 2 / 4 := by
    convert hrem using 3
    ring
  calc ((M : ℝ) / 2) *
        |Real.upperIncompleteGamma 0 ((M : ℝ) ^ α) -
          (-α * Real.log M - Real.eulerMascheroniConstant + (M : ℝ) ^ α)|
      ≤ ((M : ℝ) / 2) * (((M : ℝ) ^ α) ^ 2 / 4) := by gcongr
    _ = (M : ℝ) ^ (1 + 2 * α) / 8 := by
        rw [← Real.rpow_natCast ((M : ℝ) ^ α) 2, ← Real.rpow_mul hMpos.le,
          Real.rpow_add hMpos, Real.rpow_one]
        push_cast
        rw [mul_comm α 2]
        ring

/-- **Regime 1 higher-order linear scaling (`α < 0`, Section 5.2.1, Eq. (72))**:
for every `2 ≤ j`, `κ_j(M, α) / ((M / 2) ψ^{(j - 1)}(1)) → 1` as `M → ∞`. -/
theorem tendsto_scaledFreeEnergyCumulant_div_polygamma_of_neg {α : ℝ} (hα : α < 0)
    {j : ℕ} (hj : 2 ≤ j) :
    Tendsto
      (fun M : ℕ ↦
        scaledFreeEnergyCumulant j M α / (((M : ℝ) / 2) * Real.polygamma (j - 1) 1))
      atTop (𝓝 1) := by
  have hpoly_ne : Real.polygamma (j - 1) 1 ≠ 0 := by
    have hpos := Real.neg_one_pow_mul_polygamma_pos (m := j - 1) (by omega) zero_lt_one
    intro h0
    rw [h0, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  have hcomp := (tendsto_rescaledCumulant_nhdsGT_zero hj).comp
    (tendsto_natCast_rpow_atTop_of_neg hα)
  have hdiv : Tendsto (fun M : ℕ ↦ scaledRescaledCumulant j M α / Real.polygamma (j - 1) 1)
      atTop (𝓝 1) := by
    change Tendsto (fun M : ℕ ↦ rescaledCumulant j ((M : ℝ) ^ α) / Real.polygamma (j - 1) 1)
      atTop (𝓝 1)
    simpa [div_self hpoly_ne] using hcomp.div_const (Real.polygamma (j - 1) 1)
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with M hM
  have hMne : ((M : ℝ) / 2) ≠ 0 := by positivity
  dsimp only [scaledFreeEnergyCumulant, scaledRescaledCumulant]
  field_simp [hMne, hpoly_ne]

/-- **Regime 1 variance asymptotic (`α < 0`, Section 5.2.1, Eq. (70))**:
`κ_2(M, α) / ((π² / 12) M) → 1` as `M → ∞`. -/
theorem tendsto_scaledFreeEnergyCumulant_two_div_of_neg {α : ℝ} (hα : α < 0) :
    Tendsto (fun M : ℕ ↦ scaledFreeEnergyCumulant 2 M α / ((Real.pi ^ 2 / 12) * (M : ℝ)))
      atTop (𝓝 1) := by
  have h := tendsto_scaledFreeEnergyCumulant_div_polygamma_of_neg hα (by decide : 2 ≤ 2)
  refine h.congr fun M ↦ ?_
  have h21 : (2 : ℕ) - 1 = 1 := rfl
  rw [h21, Real.polygamma_one_one] at h
  simp only [h21, Real.polygamma_one_one]
  ring

/-- Subleading exponent classification `1 + j * α` in the negative-`α` regime (Section 5.2.1,
Eq. (72)). -/
theorem negRegimeSubleadingExponent_trichotomy {j : ℕ} (hj : 1 ≤ j) (α : ℝ) :
    (α < -((j : ℝ)⁻¹) → negRegimeSubleadingExponent j α < 0) ∧
      (α = -((j : ℝ)⁻¹) → negRegimeSubleadingExponent j α = 0) ∧
      (-((j : ℝ)⁻¹) < α → α < 0 →
        negRegimeSubleadingExponent j α ∈ Set.Ioo 0 1) := by
  have hjpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
  dsimp only [negRegimeSubleadingExponent]
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_, fun h3 h4 ↦ ⟨?_, ?_⟩⟩
  · have hmul : (j : ℝ) * α < (j : ℝ) * (-((j : ℝ)⁻¹)) := mul_lt_mul_of_pos_left h1 hjpos
    rw [mul_neg, mul_inv_cancel₀ hjpos.ne'] at hmul
    linarith
  · rw [h2, mul_neg, mul_inv_cancel₀ hjpos.ne', add_neg_cancel]
  · have hmul : (j : ℝ) * (-((j : ℝ)⁻¹)) < (j : ℝ) * α := mul_lt_mul_of_pos_left h3 hjpos
    rw [mul_neg, mul_inv_cancel₀ hjpos.ne'] at hmul
    linarith
  · have hmul : (j : ℝ) * α < 0 := mul_neg_of_pos_of_neg hjpos h4
    linarith

/-- **Regime 2 (`α = 0`, Section 5.2.2, Eqs. (73)–(74))**:
at `α = 0`, `κ_1(M, 0) = (M / 2) Γ(0, 1)` and `κ_2(M, 0) = (M / 2) κ̃_2(1)`. -/
theorem scaledFreeEnergyCumulant_zero_one_and_two {M : ℕ} (hM : 0 < M) :
    scaledFreeEnergyCumulant 1 M 0 = ((M : ℝ) / 2) * Real.upperIncompleteGamma 0 1 ∧
      scaledFreeEnergyCumulant 2 M 0 =
        ((M : ℝ) / 2) *
          (Real.pi ^ 2 / 6 - ((olverMParamDeriv 1 0 1 (-1)).re) ^ 2 +
            (olverMParamDeriv 2 0 1 (-1)).re) := by
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  dsimp only [scaledFreeEnergyCumulant, scaledRescaledCumulant]
  rw [Real.rpow_zero, rescaledCumulant_one zero_lt_one, rescaledCumulant_two zero_lt_one,
    Real.polygamma_one_one]
  refine ⟨rfl, ?_⟩
  norm_num

/-- **Regime 3 (`0 < α`, Section 5.2.3, Eq. (75))**:
for `1 ≤ M` and `0 ≤ α`, `κ_1(M, α) < (M / 2) exp(-M ^ α)`, and for every `0 < α`,
`κ_1(M, α) → 0` as `M → ∞`. -/
theorem scaledFreeEnergyCumulant_one_lt_exp_neg {M : ℕ} (hM : 1 ≤ M) {α : ℝ} (hα : 0 ≤ α) :
    scaledFreeEnergyCumulant 1 M α < ((M : ℝ) / 2) * Real.exp (-((M : ℝ) ^ α)) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM
  have hx1 : (1 : ℝ) ≤ (M : ℝ) ^ α := Real.one_le_rpow hM1 hα
  have hx0 : (0 : ℝ) < (M : ℝ) ^ α := by linarith
  dsimp only [scaledFreeEnergyCumulant, scaledRescaledCumulant]
  rw [rescaledCumulant_one hx0]
  exact mul_lt_mul_of_pos_left (upperIncompleteGamma_zero_lt_exp_neg hx1) (by positivity)

/-- Exponential vanishing `κ_1(M, α) → 0` as `M → ∞` for every `0 < α` (Section 5.2.3,
Eq. (75)). -/
theorem tendsto_scaledFreeEnergyCumulant_one_of_pos {α : ℝ} (hα : 0 < α) :
    Tendsto (fun M : ℕ ↦ scaledFreeEnergyCumulant 1 M α) atTop (𝓝 0) := by
  let N : ℕ := ⌈1 / α⌉₊
  have hpow_nat : Tendsto (fun x : ℝ ↦ x ^ N * Real.exp (-x)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero N
  have hpow : Tendsto (fun x : ℝ ↦ x ^ (1 / α) * Real.exp (-x)) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hpow_nat
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.exp_pos _).le
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      rw [← Real.rpow_natCast x N]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hx (Nat.le_ceil (1 / α))) (Real.exp_pos _).le
  have hcomp := hpow.comp ((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop)
  have hscale := hcomp.const_mul (1 / 2 : ℝ)
  rw [mul_zero] at hscale
  have hlim : Tendsto (fun M : ℕ ↦ ((M : ℝ) / 2) * Real.exp (-((M : ℝ) ^ α))) atTop (𝓝 0) := by
    refine hscale.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with M hM
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    dsimp only [Function.comp_apply]
    rw [← Real.rpow_mul hMpos.le, mul_one_div_cancel hα.ne', Real.rpow_one]
    ring
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_ge_atTop 1] with M hM
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have hxpos : (0 : ℝ) < (M : ℝ) ^ α := Real.rpow_pos_of_pos hMpos α
    dsimp only [scaledFreeEnergyCumulant, scaledRescaledCumulant]
    rw [rescaledCumulant_one hxpos]
    exact mul_nonneg (by positivity) (Real.upperIncompleteGamma_pos_of_pos_right (s := 0) hxpos).le
  · filter_upwards [eventually_ge_atTop 1] with M hM
    exact (scaledFreeEnergyCumulant_one_lt_exp_neg hM hα.le).le

/-- **Regimes 3–5 (`0 < α`, `α = 1`, `α > 1`, Sections 5.2.3–5.2.5, Eqs. (78)–(79))**:
trichotomy for the positive-`α` cumulant exponent `1 - (j - 1) * α` (`2 ≤ j`), specialization
`2 - j` at `α = 1`, and strict negativity for all `2 ≤ j` when `1 < α`. -/
theorem posRegimeCumulantExponent_classification {j : ℕ} (hj : 2 ≤ j) (α : ℝ) :
    (α < ((j : ℝ) - 1)⁻¹ → 0 < posRegimeCumulantExponent j α) ∧
      (α = ((j : ℝ) - 1)⁻¹ → posRegimeCumulantExponent j α = 0) ∧
      (((j : ℝ) - 1)⁻¹ < α → posRegimeCumulantExponent j α < 0) ∧
      (posRegimeCumulantExponent j 1 = 2 - (j : ℝ)) ∧
      (1 < α → posRegimeCumulantExponent j α < 0) := by
  have hj1 : (0 : ℝ) < (j : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj
    linarith
  have hj1_ge : (1 : ℝ) ≤ (j : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj
    linarith
  dsimp only [posRegimeCumulantExponent]
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_, fun h3 ↦ ?_, by ring, fun h4 ↦ ?_⟩
  · have hmul : ((j : ℝ) - 1) * α < ((j : ℝ) - 1) * ((j : ℝ) - 1)⁻¹ :=
      mul_lt_mul_of_pos_left h1 hj1
    rw [mul_inv_cancel₀ hj1.ne'] at hmul
    linarith
  · rw [h2, mul_inv_cancel₀ hj1.ne', sub_self]
  · have hmul : ((j : ℝ) - 1) * ((j : ℝ) - 1)⁻¹ < ((j : ℝ) - 1) * α :=
      mul_lt_mul_of_pos_left h3 hj1
    rw [mul_inv_cancel₀ hj1.ne'] at hmul
    linarith
  · nlinarith

/-! ### 4. Half-Line Real-Part Fourier Integral for the Density (Section 6.2.1, Eqs. (88)–(90)) -/

/-- Half-line real-part Fourier integral representation of the free-energy probability density
(Section 6.2.1, Eq. (90)): for any integrable characteristic function
`k ↦ skewCirculantCharFun M k σ`,
`(2π)⁻¹ ∫_{-∞}^∞ exp(-i k F) χ_S(k | σ) dk = π⁻¹ ∫_0^∞ Re(exp(-i k F) χ_S(k | σ)) dk`. -/
theorem freeEnergyDensity_integral_eq_halfLine (M : ℕ) (σ F : ℝ)
    (hint : Integrable (fun k : ℝ ↦ skewCirculantCharFun M k σ)) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        (∫ k : ℝ, Complex.exp (-Complex.I * k * F) * skewCirculantCharFun M k σ) =
      ((1 / Real.pi : ℝ) : ℂ) *
        ∫ k in Set.Ioi (0 : ℝ),
          ((Complex.exp (-Complex.I * k * F) * skewCirculantCharFun M k σ).re : ℂ) := by
  let g : ℝ → ℂ := fun k ↦ Complex.exp (-Complex.I * k * F) * skewCirculantCharFun M k σ
  have hg_int : Integrable g := by
    refine hint.norm.mono' ?_ (Eventually.of_forall fun k ↦ ?_)
    · exact ((Continuous.aestronglyMeasurable (by fun_prop)).mul hint.aestronglyMeasurable)
    · dsimp only [g]
      have hexp : Complex.exp (-Complex.I * (k : ℂ) * (F : ℂ)) =
          Complex.exp (((-k * F : ℝ) : ℂ) * Complex.I) := by
        congr 1; push_cast; ring
      rw [norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hg_neg : ∀ k : ℝ, g (-k) = starRingEnd ℂ (g k) := by
    intro k
    dsimp only [g]
    rw [skewCirculantCharFun_neg, map_mul, ← Complex.exp_conj]
    congr 2
    simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, ofReal_neg]
    ring
  have hsplit : (∫ k : ℝ, g k) =
      (∫ k in Set.Ioi (0 : ℝ), g k) + ∫ k in (Set.Ioi (0 : ℝ))ᶜ, g k :=
    (integral_add_compl measurableSet_Ioi hg_int).symm
  rw [hsplit]
  have hcompl : (Set.Ioi (0 : ℝ))ᶜ = Set.Iic (0 : ℝ) := Set.compl_Ioi
  rw [hcompl, integral_Iic_eq_integral_Iio]
  have hrefl : (∫ k in Set.Iio (0 : ℝ), g k) = ∫ k in Set.Ioi (0 : ℝ), g (-k) := by
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (Homeomorph.neg ℝ).measurableEmbedding (fun x : ℝ ↦ g (-x)) (Set.Ioi (0 : ℝ))
    have hpre : (Homeomorph.neg ℝ) ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
      ext k; simp
    simpa [hpre] using hmp
  rw [hrefl]
  have hsum_re :
      (∫ k in Set.Ioi (0 : ℝ), g k) + (∫ k in Set.Ioi (0 : ℝ), g (-k)) =
        2 * ∫ k in Set.Ioi (0 : ℝ), ((g k).re : ℂ) := by
    rw [← integral_add hg_int.integrableOn (hg_int.comp_neg).integrableOn]
    have hpt : ∀ k : ℝ, g k + g (-k) = 2 * ((g k).re : ℂ) := fun k ↦ by
      rw [hg_neg k, Complex.add_conj]
      simp
    simp_rw [hpt]
    rw [integral_const_mul]
  rw [hsum_re]
  change ((1 / (2 * Real.pi) : ℝ) : ℂ) * (2 * ∫ k in Set.Ioi (0 : ℝ), ((g k).re : ℂ)) =
    ((1 / Real.pi : ℝ) : ℂ) * ∫ k in Set.Ioi (0 : ℝ), ((g k).re : ℂ)
  push_cast
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]

end Papers.arxiv_2312_13231

end
