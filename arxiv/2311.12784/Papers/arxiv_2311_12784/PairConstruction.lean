module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trung Dang, Jasper C. H. Lee, Maoyuan Song,
   Paul Valiant, "Optimality in Mean Estimation: Beyond Worst-Case, Beyond Sub-Gaussian, and
   Beyond $1+\alpha$ Moments", arXiv:2311.12784, https://arxiv.org/abs/2311.12784. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_12784.Trimmed
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.MeasureTheory.Measure.Atom

/-!
# Indistinguishable Partner Distribution Construction

Formalization of `\label{def:q}` (`arXiv-main.tex:393-410`), `\label{sec:dq/dp}` (`L417-446`),
and `\label{lem:a_asym}` (`L812-864`) from Dang–Lee–Song–Valiant (`arXiv:2311.12784`) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2311_12784

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

private theorem rnDeriv_le_two_of_le_two_smul {p q : Measure ℝ} [IsFiniteMeasure p]
    (hq : q ≤ ENNReal.ofReal 2 • p) : ∀ᵐ x ∂p, q.rnDeriv p x ≤ 2 := by
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv q p)
    fun s _ _ ↦ (Measure.setLIntegral_rnDeriv_le s).trans ((hq s).trans_eq ?_)
  rw [smul_apply, smul_eq_mul, ENNReal.ofReal_ofNat, ← setLIntegral_const]

private theorem smul_measure_le_smul {c₁ c₂ : ℝ≥0∞} (hc : c₁ ≤ c₂) (μ : Measure ℝ) :
    c₁ • μ ≤ c₂ • μ :=
  Measure.le_iff.mpr fun s _ ↦ by simp only [smul_apply, smul_eq_mul]; gcongr

private theorem isFiniteMeasure_ofReal_smul (p : Measure ℝ) [IsFiniteMeasure p] (c : ℝ) :
    IsFiniteMeasure (ENNReal.ofReal c • p) :=
  ⟨by rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top p _)⟩

/-! ### Case split predicate (`def:q`) -/

/-- Case 1 predicate from `\label{def:q}`: trimmed mean shift exceeds `σ_{p^*} √(4.5 ld / n)`. -/
def isLargeMeanShiftCase (p : Measure ℝ) (n : ℕ) (δ : ℝ) : Prop :=
  distStdDev (stdTrimmed n δ p) * Real.sqrt (4.5 * Real.log (1 / δ) / (n : ℝ)) <
    |distMean p - distMean (stdTrimmed n δ p)|
/-- Unfolding characterization of `isLargeMeanShiftCase`. -/
theorem isLargeMeanShiftCase_iff (p : Measure ℝ) (n : ℕ) (δ : ℝ) :
    isLargeMeanShiftCase p n δ ↔
      distStdDev (stdTrimmed n δ p) * Real.sqrt (4.5 * Real.log (1 / δ) / (n : ℝ)) <
        |distMean p - distMean (stdTrimmed n δ p)| := by rfl
/-- Decidability of `isLargeMeanShiftCase`. -/
noncomputable instance instDecidableIsLargeMeanShiftCase (p : Measure ℝ) (n : ℕ) (δ : ℝ) :
    Decidable (isLargeMeanShiftCase p n δ) :=
  decidable_of_iff _ (isLargeMeanShiftCase_iff p n δ).symm

/-! ### Case 1 construction (`def:q`, `sec:dq/dp`) -/

/-- Case 1 partner distribution `(3 / 4) p + (1 / 4) p^*_{n,δ}` from `\label{def:q}`. -/
noncomputable def caseOnePartner (p : Measure ℝ) (n : ℕ) (δ : ℝ) : Measure ℝ :=
  ENNReal.ofReal (3 / 4 : ℝ) • p + ENNReal.ofReal (1 / 4 : ℝ) • stdTrimmed n δ p
/-- Defining equation for `caseOnePartner`. -/
theorem caseOnePartner_def (p : Measure ℝ) (n : ℕ) (δ : ℝ) : caseOnePartner p n δ =
    ENNReal.ofReal (3 / 4 : ℝ) • p + ENNReal.ofReal (1 / 4 : ℝ) • stdTrimmed n δ p := by rfl
/-- `caseOnePartner` is a probability measure when `stdTrimLevel n δ ∈ (0, 1)`. -/
theorem isProbabilityMeasure_caseOnePartner {p : Measure ℝ} [IsProbabilityMeasure p]
    [NullSingletonClass p] {n : ℕ} {δ : ℝ} (ht : stdTrimLevel n δ ∈ Ioo 0 1) :
    IsProbabilityMeasure (caseOnePartner p n δ) := by
  have : IsProbabilityMeasure (stdTrimmed n δ p) := by
    rw [stdTrimmed_def]; exact isProbabilityMeasure_trimmedDist ht
  exact ⟨by
    rw [caseOnePartner_def, add_apply, smul_apply, smul_apply, measure_univ, measure_univ,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num⟩
/-- `caseOnePartner` preserves `NullSingletonClass`. -/
theorem nullSingletonClass_caseOnePartner (p : Measure ℝ) [NullSingletonClass p] (n : ℕ)
    (δ : ℝ) : NullSingletonClass (caseOnePartner p n δ) := ⟨fun x ↦ by
  rw [caseOnePartner_def, add_apply, smul_apply, smul_apply, stdTrimmed_def,
    measure_singleton x, measure_singleton x, smul_zero, smul_zero, add_zero]⟩
/-- `caseOnePartner` preserves integrability of `id`. -/
theorem integrable_id_caseOnePartner {p : Measure ℝ} (hp : Integrable id p) (n : ℕ) (δ : ℝ) :
    Integrable id (caseOnePartner p n δ) := by
  rw [caseOnePartner_def, stdTrimmed_def]
  exact (hp.smul_measure ENNReal.ofReal_ne_top).add_measure
    ((integrable_id_trimmedDist p _).smul_measure ENNReal.ofReal_ne_top)
/-- `caseOnePartner` preserves `IsAtomlessFiniteMeanDist` when `stdTrimLevel n δ ∈ (0, 1)`. -/
theorem isAtomlessFiniteMeanDist_caseOnePartner {p : Measure ℝ} (hp : IsAtomlessFiniteMeanDist p)
    {n : ℕ} {δ : ℝ} (ht : stdTrimLevel n δ ∈ Ioo 0 1) :
    IsAtomlessFiniteMeanDist (caseOnePartner p n δ) := by
  have := hp.isProbabilityMeasure; have := hp.nullSingletonClass
  exact (isAtomlessFiniteMeanDist_iff _).mpr ⟨isProbabilityMeasure_caseOnePartner ht,
    nullSingletonClass_caseOnePartner p n δ, integrable_id_caseOnePartner hp.integrable_id n δ⟩
/-- Exact mean of `caseOnePartner`. -/
theorem distMean_caseOnePartner {p : Measure ℝ} (hp : Integrable id p) (n : ℕ) (δ : ℝ) :
    distMean (caseOnePartner p n δ) =
      (3 / 4 : ℝ) * distMean p + (1 / 4 : ℝ) * distMean (stdTrimmed n δ p) := by
  have h1 : Integrable (fun x : ℝ ↦ x) (ENNReal.ofReal (3 / 4 : ℝ) • p) :=
    hp.smul_measure ENNReal.ofReal_ne_top
  have h2 : Integrable (fun x : ℝ ↦ x) (ENNReal.ofReal (1 / 4 : ℝ) • stdTrimmed n δ p) := by
    rw [stdTrimmed_def]; exact (integrable_id_trimmedDist p _).smul_measure ENNReal.ofReal_ne_top
  rw [distMean_def, caseOnePartner_def, integral_add_measure h1 h2, integral_smul_measure,
    integral_smul_measure, ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_ofReal (by norm_num), smul_eq_mul, smul_eq_mul, ← distMean_def, ← distMean_def]
/-- Exact mean shift magnitude of `caseOnePartner` from `p`. -/
theorem distMean_caseOnePartner_sub {p : Measure ℝ} (hp : Integrable id p) (n : ℕ) (δ : ℝ) :
    |distMean (caseOnePartner p n δ) - distMean p| =
      (1 / 4 : ℝ) * |distMean (stdTrimmed n δ p) - distMean p| := by
  rw [distMean_caseOnePartner hp n δ,
    show (3 / 4 : ℝ) * distMean p + (1 / 4 : ℝ) * distMean (stdTrimmed n δ p) - distMean p =
      (1 / 4 : ℝ) * (distMean (stdTrimmed n δ p) - distMean p) by ring,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
/-- Density dominance `caseOnePartner p n δ ≤ 2 • p` whenever `stdTrimLevel n δ ∈ (0, 4 / 5]`. -/
theorem caseOnePartner_le_two_smul {p : Measure ℝ} [IsProbabilityMeasure p]
    [NullSingletonClass p] {n : ℕ} {δ : ℝ} (ht0 : 0 < stdTrimLevel n δ)
    (ht1 : stdTrimLevel n δ ≤ 4 / 5) : caseOnePartner p n δ ≤ ENNReal.ofReal 2 • p := by
  set t := stdTrimLevel n δ; have h1t : 0 < 1 - t := by linarith
  have htrim : stdTrimmed n δ p ≤ (ENNReal.ofReal (1 - t))⁻¹ • p := by
    rw [stdTrimmed_def]; exact trimmedDist_le_inv_smul ⟨ht0, by linarith⟩
  rw [caseOnePartner_def]
  calc ENNReal.ofReal (3 / 4 : ℝ) • p + ENNReal.ofReal (1 / 4 : ℝ) • stdTrimmed n δ p
      ≤ ENNReal.ofReal (3 / 4 : ℝ) • p +
          ENNReal.ofReal (1 / 4 : ℝ) • ((ENNReal.ofReal (1 - t))⁻¹ • p) :=
        add_le_add le_rfl (Measure.le_iff.mpr fun s _ ↦ by
          simp only [smul_apply, smul_eq_mul]; gcongr; exact htrim s)
    _ ≤ ENNReal.ofReal 2 • p := by
        rw [smul_smul, ← add_smul]; refine smul_measure_le_smul ?_ p
        rw [← ENNReal.ofReal_inv_of_pos h1t, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add (by norm_num) (mul_nonneg (by norm_num) (inv_nonneg.mpr h1t.le))]
        have : (1 / 4 : ℝ) * (1 - t)⁻¹ ≤ 5 / 4 := by
          rw [← div_eq_mul_inv, div_le_iff₀ h1t]; linarith
        exact ENNReal.ofReal_le_ofReal (by linarith)
/-- Pointwise Radon–Nikodym derivative bound for `caseOnePartner`. -/
theorem rnDeriv_caseOnePartner_le_two {p : Measure ℝ} [IsProbabilityMeasure p]
    [NullSingletonClass p] {n : ℕ} {δ : ℝ} (ht0 : 0 < stdTrimLevel n δ)
    (ht1 : stdTrimLevel n δ ≤ 4 / 5) : ∀ᵐ x ∂p, (caseOnePartner p n δ).rnDeriv p x ≤ 2 :=
  rnDeriv_le_two_of_le_two_smul (caseOnePartner_le_two_smul ht0 ht1)
/-- Exact Radon–Nikodym derivative of `caseOnePartner` on and off `trimmedInterval`. -/
theorem rnDeriv_caseOnePartner_ae {p : Measure ℝ} [IsProbabilityMeasure p]
    [NullSingletonClass p] {n : ℕ} {δ : ℝ} (ht : stdTrimLevel n δ ∈ Ioo 0 1) :
    ∀ᵐ x ∂p,
      (x ∈ trimmedInterval p (stdTrimLevel n δ) →
        (caseOnePartner p n δ).rnDeriv p x =
          ENNReal.ofReal ((1 - (3 / 4 : ℝ) * stdTrimLevel n δ) / (1 - stdTrimLevel n δ))) ∧
      (x ∉ trimmedInterval p (stdTrimLevel n δ) →
        (caseOnePartner p n δ).rnDeriv p x = ENNReal.ofReal (3 / 4 : ℝ)) := by
  have h1t : 0 < 1 - stdTrimLevel n δ := by linarith [ht.2]
  have : IsProbabilityMeasure (stdTrimmed n δ p) := by
    rw [stdTrimmed_def]; exact isProbabilityMeasure_trimmedDist ht
  have := isFiniteMeasure_ofReal_smul p (3 / 4)
  have := isFiniteMeasure_ofReal_smul (stdTrimmed n δ p) (1 / 4)
  have htrim := rnDeriv_trimmedDist_ae (p := p) ht; rw [← stdTrimmed_def n δ p] at htrim
  rw [caseOnePartner_def]
  filter_upwards [Measure.rnDeriv_add (ENNReal.ofReal (3 / 4 : ℝ) • p)
    (ENNReal.ofReal (1 / 4 : ℝ) • stdTrimmed n δ p) p,
    Measure.rnDeriv_smul_left_of_ne_top p p ENNReal.ofReal_ne_top,
    Measure.rnDeriv_smul_left_of_ne_top (stdTrimmed n δ p) p ENNReal.ofReal_ne_top,
    p.rnDeriv_self, htrim] with x hxa hx1 hx2 hxself hxt
  have hbase : (ENNReal.ofReal (3 / 4 : ℝ) • p +
      ENNReal.ofReal (1 / 4 : ℝ) • stdTrimmed n δ p).rnDeriv p x =
      ENNReal.ofReal (3 / 4 : ℝ) +
        ENNReal.ofReal (1 / 4 : ℝ) * (stdTrimmed n δ p).rnDeriv p x := by
    rw [hxa, Pi.add_apply, hx1, hx2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      hxself, mul_one]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rw [hbase, hxt.1 hx, ← ENNReal.ofReal_inv_of_pos h1t, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (mul_nonneg (by norm_num) (inv_nonneg.mpr h1t.le))]
    congr 1; field_simp [h1t.ne']; ring
  · rw [hbase, hxt.2 hx, mul_zero, add_zero]
/-- In Case 1, `caseOnePartner p n δ ≠ p`. -/
theorem caseOnePartner_ne_self {p : Measure ℝ} (hp : Integrable id p) {n : ℕ} {δ : ℝ}
    (hcase : isLargeMeanShiftCase p n δ) : caseOnePartner p n δ ≠ p := by
  intro heq; have hmean := distMean_caseOnePartner_sub hp n δ
  rw [heq, sub_self, abs_zero] at hmean
  have hzero : |distMean p - distMean (stdTrimmed n δ p)| = 0 := by rw [abs_sub_comm]; linarith
  rw [isLargeMeanShiftCase_iff, hzero] at hcase
  exact absurd hcase (not_lt.mpr (mul_nonneg (distStdDev_nonneg _) (Real.sqrt_nonneg _)))

/-! ### Clamped linear tilt, skewed measure, and `lem:a_asym` -/

/-- Clamped linear tilt density `1 + min 1 (max (-1) (a * x))` from `\label{def:q}`. -/
def tiltWeight (a x : ℝ) : ℝ := 1 + min 1 (max (-1) (a * x))
/-- Defining equation for `tiltWeight`. -/
theorem tiltWeight_def (a x : ℝ) : tiltWeight a x = 1 + min 1 (max (-1) (a * x)) := by rfl
private theorem clamp_neg (y : ℝ) : min 1 (max (-1) (-y)) = -min 1 (max (-1) y) := by
  rcases le_total y (-1) with h1 | h1
  · rw [max_eq_left h1, min_eq_right (by norm_num : (-1 : ℝ) ≤ 1),
      max_eq_right (by linarith : (-1 : ℝ) ≤ -y), min_eq_left (by linarith)]; norm_num
  · rcases le_total y 1 with h2 | h2
    · rw [max_eq_right h1, min_eq_right h2, max_eq_right (by linarith),
        min_eq_right (by linarith)]
    · rw [max_eq_left (by linarith : -y ≤ -1), min_eq_right (by norm_num : (-1 : ℝ) ≤ 1),
        max_eq_right h1, min_eq_left h2]
/-- `tiltWeight a x` is always nonnegative. -/
theorem tiltWeight_nonneg (a x : ℝ) : 0 ≤ tiltWeight a x := by
  rw [tiltWeight_def]; linarith [le_min (by norm_num : (-1 : ℝ) ≤ 1) (le_max_left (-1) (a * x))]
/-- `tiltWeight a x` is at most `2`. -/
theorem tiltWeight_le_two (a x : ℝ) : tiltWeight a x ≤ 2 := by
  rw [tiltWeight_def]; linarith [min_le_left (1 : ℝ) (max (-1) (a * x))]
/-- Opposite tilt parameters sum to `2`. -/
theorem tiltWeight_add_neg (a x : ℝ) : tiltWeight a x + tiltWeight (-a) x = 2 := by
  rw [tiltWeight_def, tiltWeight_def, neg_mul, clamp_neg]; ring
/-- Negating the input swaps `a` and `-a` in `tiltWeight`. -/
theorem tiltWeight_neg (a x : ℝ) : tiltWeight a (-x) = tiltWeight (-a) x := by
  rw [tiltWeight_def, tiltWeight_def, mul_neg, neg_mul]
/-- Zero tilt parameter gives weight `1`. -/
@[simp] theorem tiltWeight_zero (x : ℝ) : tiltWeight 0 x = 1 := by simp [tiltWeight_def]
private theorem measurable_tiltWeight (a : ℝ) : Measurable (tiltWeight a) :=
  measurable_const.add
    (measurable_const.min (measurable_const.max (measurable_const.mul measurable_id)))
/-- Unnormalized skewed measure `q^±` from `\label{def:q}` (`d q^+ / d p = tiltWeight a`). -/
noncomputable def skewedMeasure (p : Measure ℝ) (a : ℝ) : Measure ℝ :=
  p.withDensity fun x ↦ ENNReal.ofReal (tiltWeight a x)
/-- Defining equation for `skewedMeasure`. -/
theorem skewedMeasure_def (p : Measure ℝ) (a : ℝ) :
    skewedMeasure p a = p.withDensity fun x ↦ ENNReal.ofReal (tiltWeight a x) := by rfl
/-- `skewedMeasure p a` is dominated by `2 • p`. -/
theorem skewedMeasure_le_two_smul (p : Measure ℝ) (a : ℝ) :
    skewedMeasure p a ≤ ENNReal.ofReal 2 • p := by
  rw [skewedMeasure_def, ← withDensity_const]
  exact withDensity_mono (Filter.Eventually.of_forall fun x ↦
    ENNReal.ofReal_le_ofReal (tiltWeight_le_two a x))
/-- `skewedMeasure` preserves finite measures. -/
theorem isFiniteMeasure_skewedMeasure (p : Measure ℝ) [IsFiniteMeasure p] (a : ℝ) :
    IsFiniteMeasure (skewedMeasure p a) :=
  have := isFiniteMeasure_ofReal_smul p 2
  isFiniteMeasure_of_le (ENNReal.ofReal 2 • p) (skewedMeasure_le_two_smul p a)
/-- `skewedMeasure` preserves `NullSingletonClass`. -/
theorem nullSingletonClass_skewedMeasure (p : Measure ℝ) [NullSingletonClass p] (a : ℝ) :
    NullSingletonClass (skewedMeasure p a) :=
  ⟨fun x ↦ (by rw [skewedMeasure_def]; exact withDensity_absolutelyContinuous p _ :
    skewedMeasure p a ≪ p) (measure_singleton x)⟩
/-- `skewedMeasure` preserves integrability of `id`. -/
theorem integrable_id_skewedMeasure {p : Measure ℝ} (hp : Integrable id p) (a : ℝ) :
    Integrable id (skewedMeasure p a) :=
  (hp.smul_measure ENNReal.ofReal_ne_top).mono_measure (skewedMeasure_le_two_smul p a)
/-- Exact Radon–Nikodym derivative of `skewedMeasure p a` with respect to `p`. -/
theorem rnDeriv_skewedMeasure_ae (p : Measure ℝ) [SigmaFinite p] (a : ℝ) :
    (skewedMeasure p a).rnDeriv p =ᵐ[p] fun x ↦ ENNReal.ofReal (tiltWeight a x) := by
  rw [skewedMeasure_def]
  exact Measure.rnDeriv_withDensity p (measurable_tiltWeight a).ennreal_ofReal
private theorem integrable_tiltWeight (p : Measure ℝ) [IsFiniteMeasure p] (a : ℝ) :
    Integrable (tiltWeight a) p :=
  Integrable.of_bound (measurable_tiltWeight a).aestronglyMeasurable 2
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (tiltWeight_nonneg a x)]; exact tiltWeight_le_two a x)
private theorem skewedMeasure_real_univ_eq {p : Measure ℝ} [IsFiniteMeasure p] (a : ℝ) :
    (skewedMeasure p a).real univ = ∫ x, tiltWeight a x ∂p := by
  rw [Measure.real, skewedMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_tiltWeight p a)
      (Filter.Eventually.of_forall (tiltWeight_nonneg a)),
    ENNReal.toReal_ofReal (integral_nonneg (tiltWeight_nonneg a))]
/-- Total masses of `skewedMeasure p a` and `skewedMeasure p (-a)` sum to `2`. -/
theorem skewedMeasure_add_neg_univ (p : Measure ℝ) [IsProbabilityMeasure p] (a : ℝ) :
    (skewedMeasure p a).real univ + (skewedMeasure p (-a)).real univ = 2 := by
  rw [skewedMeasure_real_univ_eq, skewedMeasure_real_univ_eq,
    ← integral_add (integrable_tiltWeight p a) (integrable_tiltWeight p (-a))]
  simp_rw [tiltWeight_add_neg]; rw [integral_const, probReal_univ, one_smul]
/-- Reflecting `p` negates the skew parameter in `skewedMeasure`. -/
theorem skewedMeasure_neg_symm (p : Measure ℝ) (a : ℝ) :
    skewedMeasure (p.map (- ·)) a = (skewedMeasure p (-a)).map (- ·) := by
  ext s hs; rw [skewedMeasure_def, withDensity_apply _ hs,
    setLIntegral_map hs (measurable_tiltWeight a).ennreal_ofReal measurable_neg,
    Measure.map_apply measurable_neg hs, skewedMeasure_def,
    withDensity_apply _ (measurable_neg hs)]
  exact setLIntegral_congr_fun (measurable_neg hs) fun x _ ↦ by simp [tiltWeight_neg]
/-- Zero skew parameter returns `p`. -/
@[simp] theorem skewedMeasure_zero (p : Measure ℝ) : skewedMeasure p 0 = p := by
  simp [skewedMeasure_def]
/-- First-moment shift `∫ x * min 1 (max (-1) (a * x)) dp`. -/
noncomputable def skewFirstMomentShift (p : Measure ℝ) (a : ℝ) : ℝ :=
  ∫ x, x * min 1 (max (-1) (a * x)) ∂p
/-- Defining equation for `skewFirstMomentShift`. -/
theorem skewFirstMomentShift_def (p : Measure ℝ) (a : ℝ) :
    skewFirstMomentShift p a = ∫ x, x * min 1 (max (-1) (a * x)) ∂p := by rfl
private theorem abs_clamp_le_one (y : ℝ) : |min (1 : ℝ) (max (-1) y)| ≤ 1 :=
  abs_le.mpr ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩
private theorem integrable_tiltIntegrand {p : Measure ℝ} (hp : Integrable id p) (a : ℝ) :
    Integrable (fun x : ℝ ↦ x * min 1 (max (-1) (a * x))) p :=
  hp.mono (by fun_prop) (Filter.Eventually.of_forall fun x ↦ by
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, id_eq]
    exact mul_le_of_le_one_right (abs_nonneg x) (abs_clamp_le_one _))
/-- Zero tilt parameter gives zero first-moment shift. -/
@[simp] theorem skewFirstMomentShift_zero (p : Measure ℝ) : skewFirstMomentShift p 0 = 0 := by
  simp [skewFirstMomentShift_def]
/-- Negating the tilt parameter negates `skewFirstMomentShift`. -/
theorem skewFirstMomentShift_neg (p : Measure ℝ) (a : ℝ) :
    skewFirstMomentShift p (-a) = -skewFirstMomentShift p a := by
  rw [skewFirstMomentShift_def, skewFirstMomentShift_def, ← integral_neg]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
    dsimp only; rw [neg_mul, clamp_neg, mul_neg])
/-- For `0 < a` and `Integrable id p`, `skewFirstMomentShift` splits into three integrals. -/
theorem skewFirstMomentShift_eq_split {p : Measure ℝ} (hp : Integrable id p) {a : ℝ}
    (ha : 0 < a) : skewFirstMomentShift p a = (∫ x in Iio (-a⁻¹), (-x) ∂p) +
      a * (∫ x in Icc (-a⁻¹) a⁻¹, x ^ 2 ∂p) + ∫ x in Ioi a⁻¹, x ∂p := by
  have hf := integrable_tiltIntegrand hp a
  have hd1 : Disjoint (Iio (-a⁻¹)) (Icc (-a⁻¹) a⁻¹) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h1 h2.1
  have hd2 : Disjoint (Iic a⁻¹) (Ioi a⁻¹) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h2 h1
  rw [skewFirstMomentShift_def, ← setIntegral_univ, ← Iic_union_Ioi (a := a⁻¹),
    setIntegral_union hd2 measurableSet_Ioi hf.integrableOn hf.integrableOn,
    ← Iio_union_Icc_eq_Iic (by linarith [inv_pos.mpr ha] : -a⁻¹ ≤ a⁻¹),
    setIntegral_union hd1 measurableSet_Icc hf.integrableOn hf.integrableOn]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · exact setIntegral_congr_fun measurableSet_Iio fun x hx ↦ by
      have hax : a * x ≤ -1 := (mul_le_mul_of_nonneg_left (le_of_lt hx) ha.le).trans_eq
        (by rw [mul_neg, mul_inv_cancel₀ ha.ne'])
      rw [max_eq_left hax, min_eq_right (by norm_num : (-1 : ℝ) ≤ 1), mul_neg_one]
  · rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Icc fun x hx ↦ by
      have hlow : -1 ≤ a * x := (by rw [mul_neg, mul_inv_cancel₀ ha.ne'] :
        (-1 : ℝ) = a * (-a⁻¹)).trans_le (mul_le_mul_of_nonneg_left hx.1 ha.le)
      have hhi : a * x ≤ 1 :=
        (mul_le_mul_of_nonneg_left hx.2 ha.le).trans_eq (mul_inv_cancel₀ ha.ne')
      rw [max_eq_right hlow, min_eq_right hhi]; ring
  · exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
      have hax : 1 ≤ a * x :=
        (mul_inv_cancel₀ ha.ne').symm.trans_le (mul_le_mul_of_nonneg_left (le_of_lt hx) ha.le)
      rw [max_eq_right (by linarith), min_eq_left hax, mul_one]
/-- First moment shift `distMean (skewedMeasure p a) - distMean p = skewFirstMomentShift p a`. -/
theorem distMean_skewedMeasure_sub {p : Measure ℝ} (hp : Integrable id p) (a : ℝ) :
    distMean (skewedMeasure p a) - distMean p = skewFirstMomentShift p a := by
  rw [distMean_def, skewedMeasure_def, integral_withDensity_eq_integral_toReal_smul
    (measurable_tiltWeight a).ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hEq : (fun x : ℝ ↦ (ENNReal.ofReal (tiltWeight a x)).toReal • x) =
      fun x : ℝ ↦ x + x * min 1 (max (-1) (a * x)) := funext fun x ↦ by
    rw [ENNReal.toReal_ofReal (tiltWeight_nonneg a x), smul_eq_mul, tiltWeight_def]; ring
  have hp' : Integrable (fun x : ℝ ↦ x) p := hp
  rw [hEq, integral_add hp' (integrable_tiltIntegrand hp a), ← distMean_def,
    ← skewFirstMomentShift_def]; ring
/-- `skewFirstMomentShift p` is continuous in `a` whenever `Integrable id p`. -/
theorem continuous_skewFirstMomentShift {p : Measure ℝ} (hp : Integrable id p) :
    Continuous (skewFirstMomentShift p) := by
  change Continuous fun a ↦ ∫ x, x * min 1 (max (-1) (a * x)) ∂p
  refine continuous_of_dominated (bound := fun x : ℝ ↦ ‖x‖) (fun a ↦ (by fun_prop :
    Measurable fun x ↦ x * min 1 (max (-1) (a * x))).aestronglyMeasurable) (fun a ↦
    Filter.Eventually.of_forall fun x ↦ ?_) hp.norm
    (Filter.Eventually.of_forall fun _ ↦ by fun_prop)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg x) (abs_clamp_le_one _)
/-- `skewFirstMomentShift p` is monotone on `Ici 0`. -/
theorem monotoneOn_skewFirstMomentShift {p : Measure ℝ} (hp : Integrable id p) :
    MonotoneOn (skewFirstMomentShift p) (Ici 0) := fun a _ b _ hab ↦
  integral_mono (integrable_tiltIntegrand hp a) (integrable_tiltIntegrand hp b) fun x ↦ by
    rcases le_total 0 x with hx | hx
    · exact mul_le_mul_of_nonneg_left
        (min_le_min_left 1 (max_le_max_left (-1) (mul_le_mul_of_nonneg_right hab hx))) hx
    · exact mul_le_mul_of_nonpos_left
        (min_le_min_left 1 (max_le_max_left (-1) (mul_le_mul_of_nonpos_right hab hx))) hx
private theorem mul_measureReal_le_setIntegral {p : Measure ℝ} [IsFiniteMeasure p]
    {s s' : Set ℝ} (hs : MeasurableSet s) (hs' : MeasurableSet s') (hsub : s ⊆ s')
    {f : ℝ → ℝ} (hf : Integrable f p) (hnn : ∀ x ∈ s', 0 ≤ f x) {r : ℝ}
    (hle : ∀ x ∈ s, r ≤ f x) : r * p.real s ≤ ∫ x in s', f x ∂p :=
  (by rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
      exact setIntegral_mono_on (integrableOn_const (hs := measure_ne_top p _))
        hf.integrableOn hs hle : r * p.real s ≤ ∫ x in s, f x ∂p).trans
    (setIntegral_mono_set hf.integrableOn
      ((ae_restrict_iff' hs').mpr (Filter.Eventually.of_forall fun x hx ↦ hnn x hx))
      (Filter.Eventually.of_forall fun _ hx ↦ hsub hx))
/-- Key lower bound in `\label{lem:a_asym}` at `aMax = σ_{p^*_n}⁻¹ √(log (1 / δ) / n)`. -/
theorem skewFirstMomentShift_aMax_ge {p : Measure ℝ} (hp : IsAtomlessFiniteMeanDist p)
    (hμ : distMean p = 0) {n : ℕ} {δ : ℝ} (hn : 0 < n) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (ht_le : stdTrimLevel n δ ≤ 1 / 2) :
    0.45 * distStdDev (stdTrimmed n δ p) * Real.sqrt (Real.log (1 / δ) / (n : ℝ)) ≤
      skewFirstMomentShift p
        ((distStdDev (stdTrimmed n δ p))⁻¹ * Real.sqrt (Real.log (1 / δ) / (n : ℝ))) := by
  have := hp.isProbabilityMeasure; have := hp.nullSingletonClass
  set t := stdTrimLevel n δ; set r := trimmingRadius p t
  set σ := distStdDev (stdTrimmed n δ p); set s := Real.sqrt (Real.log (1 / δ) / (n : ℝ))
  set a := σ⁻¹ * s
  have ht : t ∈ Ioo 0 1 := ⟨stdTrimLevel_pos hn hδ0 hδ1, by linarith⟩
  have hlog : 0 < Real.log (1 / δ) := Real.log_pos (one_lt_one_div hδ0 hδ1)
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hσ_eq : σ = distStdDev (trimmedDist p t) := by dsimp [σ]; rw [stdTrimmed_def]
  have hσ : 0 < σ := by rw [hσ_eq]; exact distStdDev_pos_trimmedDist ht
  have ha : 0 < a := mul_pos (inv_pos.mpr hσ) hs
  have hr : 0 < r := trimmingRadius_pos ht
  have hsplit := skewFirstMomentShift_eq_split hp.integrable_id ha
  have hIio_nn : 0 ≤ ∫ x in Iio (-a⁻¹), (-x) ∂p :=
    setIntegral_nonneg measurableSet_Iio fun x (hx : x < -a⁻¹) ↦ by linarith [inv_pos.mpr ha]
  have hIcc_nn : 0 ≤ a * ∫ x in Icc (-a⁻¹) a⁻¹, x ^ 2 ∂p :=
    mul_nonneg ha.le (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)
  have hIoi_nn : 0 ≤ ∫ x in Ioi a⁻¹, x ∂p :=
    setIntegral_nonneg measurableSet_Ioi fun x (hx : a⁻¹ < x) ↦ by linarith [inv_pos.mpr ha]
  have htrim_eq : trimmedInterval p t = Icc (-r) r := by
    rw [trimmedInterval_def, hμ, zero_sub, zero_add]
  rcases le_total a r⁻¹ with har | har
  · have hsub : Icc (-r) r ⊆ Icc (-a⁻¹) a⁻¹ :=
      Icc_subset_Icc (by linarith [le_inv_of_le_inv₀ ha har]) (le_inv_of_le_inv₀ ha har)
    have hsq_int : IntegrableOn (fun x : ℝ ↦ x ^ 2) (Icc (-a⁻¹) a⁻¹) p := by
      refine IntegrableOn.of_bound (measure_lt_top _ _) (by fun_prop) ((a⁻¹) ^ 2) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      rw [Real.norm_eq_abs, abs_sq, sq_le_sq, abs_of_nonneg (inv_nonneg.mpr ha.le), abs_le]
      exact hx
    have hmono : ∫ x in Icc (-r) r, x ^ 2 ∂p ≤ ∫ x in Icc (-a⁻¹) a⁻¹, x ^ 2 ∂p :=
      setIntegral_mono_set hsq_int (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Filter.Eventually.of_forall fun _ hx ↦ hsub hx)
    have : IsProbabilityMeasure (trimmedDist p t) := isProbabilityMeasure_trimmedDist ht
    have hv := variance_id_le_integral_sub_sq (memLp_id_trimmedDist p t) 0
    simp only [sub_zero] at hv
    have hvar : σ ^ 2 ≤ (1 - t)⁻¹ * ∫ x in Icc (-r) r, x ^ 2 ∂p := by
      rw [hσ_eq, distStdDev_sq]
      exact hv.trans_eq (by rw [integral_trimmedDist ht, smul_eq_mul, htrim_eq])
    have h1t_pos : 0 < 1 - t := by linarith
    have hlow : (1 / 2 : ℝ) * σ ^ 2 ≤ ∫ x in Icc (-r) r, x ^ 2 ∂p := by
      have h1t : (1 - t) * σ ^ 2 ≤ ∫ x in Icc (-r) r, x ^ 2 ∂p :=
        (mul_le_mul_of_nonneg_left hvar h1t_pos.le).trans_eq
          (by rw [← mul_assoc, mul_inv_cancel₀ h1t_pos.ne', one_mul])
      nlinarith [sq_nonneg σ]
    have hcalc : (1 / 2 : ℝ) * σ * s ≤ a * ∫ x in Icc (-a⁻¹) a⁻¹, x ^ 2 ∂p := by
      calc (1 / 2 : ℝ) * σ * s = a * ((1 / 2 : ℝ) * σ ^ 2) := by dsimp [a]; field_simp [hσ.ne']
        _ ≤ a * ∫ x in Icc (-a⁻¹) a⁻¹, x ^ 2 ∂p :=
            mul_le_mul_of_nonneg_left (hlow.trans hmono) ha.le
    linarith [mul_nonneg hσ.le hs.le]
  · have har_inv : a⁻¹ ≤ r := inv_le_of_inv_le₀ hr har
    have hp_id : Integrable (fun x : ℝ ↦ x) p := hp.integrable_id
    have hp_neg : Integrable (fun x : ℝ ↦ -x) p := hp_id.neg
    have h1_le : r * p.real (Iio (-r)) ≤ ∫ x in Iio (-a⁻¹), (-x) ∂p :=
      mul_measureReal_le_setIntegral measurableSet_Iio measurableSet_Iio
        (Iio_subset_Iio (by linarith)) hp_neg
        (fun x (hx : x < -a⁻¹) ↦ by linarith [inv_pos.mpr ha]) fun x (hx : x < -r) ↦ by linarith
    have h2_le : r * p.real (Ioi r) ≤ ∫ x in Ioi a⁻¹, x ∂p :=
      mul_measureReal_le_setIntegral measurableSet_Ioi measurableSet_Ioi
        (Ioi_subset_Ioi har_inv) hp_id
        (fun x (hx : a⁻¹ < x) ↦ by linarith [inv_pos.mpr ha]) fun _ hx ↦ le_of_lt hx
    have hcompl_eq : p.real (Iio (-r)) + p.real (Ioi r) = t := by
      have hd : Disjoint (Iio (-r)) (Ioi r) :=
        Set.disjoint_left.mpr fun x hx1 hx2 ↦ by linarith [hx1.out, hx2.out]
      have hce : Iio (-r) ∪ Ioi r = (Icc (-r) r)ᶜ := by
        ext x; simp only [mem_union, mem_Iio, mem_Ioi, mem_compl_iff, mem_Icc, not_and_or, not_le]
      rw [← measureReal_union hd measurableSet_Ioi, hce, ← htrim_eq,
        measureReal_compl_trimmedInterval ht]
    have hrt : 0.45 * σ * s ≤ r * t := by
      have ht_eq : t = 0.45 * s ^ 2 := by
        rw [Real.sq_sqrt (by positivity), show t = stdTrimLevel n δ from rfl, stdTrimLevel_def]
        ring
      have ha_inv_eq : a⁻¹ = σ * s⁻¹ := by dsimp [a]; rw [mul_inv, inv_inv]
      calc 0.45 * σ * s = (σ * s⁻¹) * (0.45 * s ^ 2) := by field_simp [hs.ne']
        _ ≤ r * (0.45 * s ^ 2) := mul_le_mul_of_nonneg_right (ha_inv_eq ▸ har_inv) (by positivity)
        _ = r * t := by rw [← ht_eq]
    nlinarith
/-- Existence of tilt parameter `a ∈ (0, aMax]` achieving the target first-moment shift
`\label{lem:a_asym}`. -/
theorem exists_skewParam {p : Measure ℝ} (hp : IsAtomlessFiniteMeanDist p) (hμ : distMean p = 0)
    {n : ℕ} {δ target : ℝ} (hn : 0 < n) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (ht_le : stdTrimLevel n δ ≤ 1 / 2) (htgt0 : 0 < target) (htgt1 : target ≤ 0.45) :
    ∃ a ∈ Ioc 0 ((distStdDev (stdTrimmed n δ p))⁻¹ * Real.sqrt (Real.log (1 / δ) / (n : ℝ))),
      skewFirstMomentShift p a =
        target * distStdDev (stdTrimmed n δ p) * Real.sqrt (Real.log (1 / δ) / (n : ℝ)) := by
  have := hp.isProbabilityMeasure; have := hp.nullSingletonClass
  set σ := distStdDev (stdTrimmed n δ p); set s := Real.sqrt (Real.log (1 / δ) / (n : ℝ))
  have ht : stdTrimLevel n δ ∈ Ioo 0 1 := ⟨stdTrimLevel_pos hn hδ0 hδ1, by linarith⟩
  have hlog : 0 < Real.log (1 / δ) := Real.log_pos (one_lt_one_div hδ0 hδ1)
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hσ : 0 < σ := by dsimp [σ]; rw [stdTrimmed_def]; exact distStdDev_pos_trimmedDist ht
  have hT_pos : 0 < target * σ * s := by positivity
  have hT_le : target * σ * s ≤ skewFirstMomentShift p (σ⁻¹ * s) :=
    (by nlinarith [mul_nonneg hσ.le hs.le] : target * σ * s ≤ 0.45 * σ * s).trans
      (skewFirstMomentShift_aMax_ge hp hμ hn hδ0 hδ1 ht_le)
  obtain ⟨a, ha_mem, ha_eq⟩ := intermediate_value_Icc (mul_nonneg (inv_nonneg.mpr hσ.le) hs.le)
    (continuous_skewFirstMomentShift hp.integrable_id).continuousOn
    (by rw [skewFirstMomentShift_zero]; exact ⟨hT_pos.le, hT_le⟩)
  exact ⟨a, ⟨lt_of_le_of_ne ha_mem.1 fun h0 ↦ by
    rw [← h0, skewFirstMomentShift_zero] at ha_eq; linarith, ha_mem.2⟩, ha_eq⟩
/-- Exact paper specialization of `\label{lem:a_asym}` at `target = 1 / 8`. -/
theorem exists_skewParam_one_eighth {p : Measure ℝ} (hp : IsAtomlessFiniteMeanDist p)
    (hμ : distMean p = 0) {n : ℕ} {δ : ℝ} (hn : 0 < n) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (ht_le : stdTrimLevel n δ ≤ 1 / 2) :
    ∃ a ∈ Ioc 0 ((distStdDev (stdTrimmed n δ p))⁻¹ * Real.sqrt (Real.log (1 / δ) / (n : ℝ))),
      skewFirstMomentShift p a =
        (1 / 8 : ℝ) * distStdDev (stdTrimmed n δ p) * Real.sqrt (Real.log (1 / δ) / (n : ℝ)) :=
  exists_skewParam hp hμ hn hδ0 hδ1 ht_le (by norm_num) (by norm_num)
/-- Tighter specialization of `\label{lem:a_asym}` at `target = 1 / 3`. -/
theorem exists_skewParam_one_third {p : Measure ℝ} (hp : IsAtomlessFiniteMeanDist p)
    (hμ : distMean p = 0) {n : ℕ} {δ : ℝ} (hn : 0 < n) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (ht_le : stdTrimLevel n δ ≤ 1 / 2) :
    ∃ a ∈ Ioc 0 ((distStdDev (stdTrimmed n δ p))⁻¹ * Real.sqrt (Real.log (1 / δ) / (n : ℝ))),
      skewFirstMomentShift p a =
        (1 / 3 : ℝ) * distStdDev (stdTrimmed n δ p) * Real.sqrt (Real.log (1 / δ) / (n : ℝ)) :=
  exists_skewParam hp hμ hn hδ0 hδ1 ht_le (by norm_num) (by norm_num)

/-! ### Centering and Case 2 construction (`def:q`) -/

/-- Centered distribution `p.map (· - distMean p)` with zero mean. -/
noncomputable def centeredMeasure (p : Measure ℝ) : Measure ℝ := p.map (· - distMean p)
/-- Defining equation for `centeredMeasure`. -/
theorem centeredMeasure_def (p : Measure ℝ) : centeredMeasure p = p.map (· - distMean p) := by rfl
private theorem centeredMeasure_eq_map_add (p : Measure ℝ) :
    centeredMeasure p = p.map (· + (-distMean p)) := by rw [centeredMeasure_def]; congr 1
/-- `centeredMeasure` preserves `IsProbabilityMeasure`. -/
theorem isProbabilityMeasure_centeredMeasure {p : Measure ℝ} [IsProbabilityMeasure p] :
    IsProbabilityMeasure (centeredMeasure p) := by
  rw [centeredMeasure_eq_map_add]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
/-- `centeredMeasure` preserves `NullSingletonClass`. -/
theorem nullSingletonClass_centeredMeasure (p : Measure ℝ) [NullSingletonClass p] :
    NullSingletonClass (centeredMeasure p) := by
  rw [centeredMeasure_eq_map_add]
  exact Measure.nullSingletonClass_map_of_injective (by fun_prop) (add_left_injective _)
/-- `centeredMeasure` preserves `IsAtomlessFiniteMeanDist`. -/
theorem isAtomlessFiniteMeanDist_centeredMeasure {p : Measure ℝ} (hp : IsAtomlessFiniteMeanDist p) :
    IsAtomlessFiniteMeanDist (centeredMeasure p) := by
  rw [centeredMeasure_eq_map_add]; exact isAtomlessFiniteMeanDist_map_add_const hp (-distMean p)
/-- `centeredMeasure p` has mean zero. -/
theorem distMean_centeredMeasure {p : Measure ℝ} [IsProbabilityMeasure p] (hp : Integrable id p) :
    distMean (centeredMeasure p) = 0 := by
  rw [centeredMeasure_eq_map_add, distMean_map_add_const hp (-distMean p), add_neg_cancel]
/-- `stdTrimmed` commutes with centering. -/
theorem stdTrimmed_centeredMeasure {p : Measure ℝ} [IsProbabilityMeasure p] (hp : Integrable id p)
    (n : ℕ) (δ : ℝ) :
    stdTrimmed n δ (centeredMeasure p) = (stdTrimmed n δ p).map (· - distMean p) := by
  rw [centeredMeasure_eq_map_add, stdTrimmed_def, stdTrimmed_def,
    trimmedDist_map_add_const hp _ (-distMean p)]; congr 1
/-- Standard deviation of `stdTrimmed` is invariant under centering. -/
theorem distStdDev_stdTrimmed_centeredMeasure {p : Measure ℝ} [IsProbabilityMeasure p]
    [NullSingletonClass p] (hp : Integrable id p) {n : ℕ} {δ : ℝ}
    (ht : stdTrimLevel n δ ∈ Ioo 0 1) :
    distStdDev (stdTrimmed n δ (centeredMeasure p)) = distStdDev (stdTrimmed n δ p) := by
  have : IsProbabilityMeasure (stdTrimmed n δ p) := by
    rw [stdTrimmed_def]; exact isProbabilityMeasure_trimmedDist ht
  rw [stdTrimmed_centeredMeasure hp,
    show (fun x : ℝ ↦ x - distMean p) = fun x : ℝ ↦ x + (-distMean p) from rfl,
    distStdDev_map_add_const]
/-- `errorFn` is invariant under centering. -/
theorem errorFn_centeredMeasure {p : Measure ℝ} [IsProbabilityMeasure p] [NullSingletonClass p]
    (hp : Integrable id p) {n : ℕ} {δ : ℝ} (hn : 0 < n) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hbd : stdTrimLevel n δ < 1) : errorFn n δ (centeredMeasure p) = errorFn n δ p := by
  rw [centeredMeasure_eq_map_add]; exact errorFn_map_add_const hp hn hδ0 hδ1 hbd (-distMean p)

/-- Chosen tilt parameter `a` for Case 2 on `centeredMeasure p`. -/
noncomputable def skewParam (p : Measure ℝ) (n : ℕ) (δ target : ℝ) : ℝ :=
  @dite ℝ (IsAtomlessFiniteMeanDist p ∧ 0 < n ∧ 0 < δ ∧ δ < 1 ∧
      stdTrimLevel n δ ≤ 1 / 2 ∧ 0 < target ∧ target ≤ 0.45) (Classical.propDecidable _)
    (fun h ↦ have := h.1.isProbabilityMeasure
      (exists_skewParam (isAtomlessFiniteMeanDist_centeredMeasure h.1)
        (distMean_centeredMeasure h.1.integrable_id)
        h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2).choose)
    (fun _ ↦ 0)
private theorem skewParam_spec {p : Measure ℝ} (hp : IsAtomlessFiniteMeanDist p) {n : ℕ}
    {δ target : ℝ} (hn : 0 < n) (hδ0 : 0 < δ) (hδ1 : δ < 1) (ht_le : stdTrimLevel n δ ≤ 1 / 2)
    (htgt0 : 0 < target) (htgt1 : target ≤ 0.45) :
    skewParam p n δ target ∈
        Ioc 0 ((distStdDev (stdTrimmed n δ p))⁻¹ * Real.sqrt (Real.log (1 / δ) / (n : ℝ))) ∧
      skewFirstMomentShift (centeredMeasure p) (skewParam p n δ target) =
        target * distStdDev (stdTrimmed n δ p) * Real.sqrt (Real.log (1 / δ) / (n : ℝ)) := by
  classical
  have := hp.isProbabilityMeasure; have := hp.nullSingletonClass
  have ht : stdTrimLevel n δ ∈ Ioo 0 1 := ⟨stdTrimLevel_pos hn hδ0 hδ1, by linarith⟩
  rw [skewParam]; split_ifs with h
  · rw [← distStdDev_stdTrimmed_centeredMeasure hp.integrable_id ht]
    exact (exists_skewParam (isAtomlessFiniteMeanDist_centeredMeasure h.1)
      (distMean_centeredMeasure h.1.integrable_id)
      h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2).choose_spec
  · exact absurd ⟨hp, hn, hδ0, hδ1, ht_le, htgt0, htgt1⟩ h
/-- Positivity of `skewParam` under standing hypotheses. -/
theorem skewParam_pos {p : Measure ℝ} (hp : IsAtomlessFiniteMeanDist p) {n : ℕ} {δ target : ℝ}
    (hn : 0 < n) (hδ0 : 0 < δ) (hδ1 : δ < 1) (ht_le : stdTrimLevel n δ ≤ 1 / 2) (htgt0 : 0 < target)
    (htgt1 : target ≤ 0.45) : 0 < skewParam p n δ target :=
  (skewParam_spec hp hn hδ0 hδ1 ht_le htgt0 htgt1).1.1
/-- Upper bound `skewParam ≤ (distStdDev (stdTrimmed n δ p))⁻¹ * √(log (1 / δ) / n)`. -/
theorem skewParam_le_aMax {p : Measure ℝ} (hp : IsAtomlessFiniteMeanDist p) {n : ℕ} {δ target : ℝ}
    (hn : 0 < n) (hδ0 : 0 < δ) (hδ1 : δ < 1) (ht_le : stdTrimLevel n δ ≤ 1 / 2) (htgt0 : 0 < target)
    (htgt1 : target ≤ 0.45) : skewParam p n δ target ≤
      (distStdDev (stdTrimmed n δ p))⁻¹ * Real.sqrt (Real.log (1 / δ) / (n : ℝ)) :=
  (skewParam_spec hp hn hδ0 hδ1 ht_le htgt0 htgt1).1.2
/-- Exact first-moment shift equation satisfied by `skewParam`. -/
theorem skewParam_eq {p : Measure ℝ} (hp : IsAtomlessFiniteMeanDist p) {n : ℕ} {δ target : ℝ}
    (hn : 0 < n) (hδ0 : 0 < δ) (hδ1 : δ < 1) (ht_le : stdTrimLevel n δ ≤ 1 / 2) (htgt0 : 0 < target)
    (htgt1 : target ≤ 0.45) :
    skewFirstMomentShift (centeredMeasure p) (skewParam p n δ target) =
      target * distStdDev (stdTrimmed n δ p) * Real.sqrt (Real.log (1 / δ) / (n : ℝ)) :=
  (skewParam_spec hp hn hδ0 hδ1 ht_le htgt0 htgt1).2

/-- Selection of whichever of `skewedMeasure p a` and `skewedMeasure p (-a)` has mass `≥ 1`. -/
noncomputable def chosenSkewMeasure (p : Measure ℝ) (a : ℝ) : Measure ℝ :=
  if 1 ≤ (skewedMeasure p a).real univ then skewedMeasure p a else skewedMeasure p (-a)
/-- Defining equation for `chosenSkewMeasure`. -/
theorem chosenSkewMeasure_def (p : Measure ℝ) (a : ℝ) : chosenSkewMeasure p a =
    if 1 ≤ (skewedMeasure p a).real univ then skewedMeasure p a
    else skewedMeasure p (-a) := by rfl
/-- `chosenSkewMeasure` is dominated by `2 • p`. -/
theorem chosenSkewMeasure_le_two_smul (p : Measure ℝ) (a : ℝ) :
    chosenSkewMeasure p a ≤ ENNReal.ofReal 2 • p := by
  rw [chosenSkewMeasure_def]; split_ifs <;> exact skewedMeasure_le_two_smul p _
/-- For a probability measure `p`, `chosenSkewMeasure p a` has total mass at least `1`. -/
theorem chosenSkewMeasure_real_univ_ge_one (p : Measure ℝ) [IsProbabilityMeasure p] (a : ℝ) :
    1 ≤ (chosenSkewMeasure p a).real univ := by
  rw [chosenSkewMeasure_def]; split_ifs with h
  · exact h
  · linarith [skewedMeasure_add_neg_univ p a]
/-- For a probability measure `p`, `chosenSkewMeasure p a` has total mass at most `2`. -/
theorem chosenSkewMeasure_real_univ_le_two (p : Measure ℝ) [IsProbabilityMeasure p] (a : ℝ) :
    (chosenSkewMeasure p a).real univ ≤ 2 := by
  have := isFiniteMeasure_ofReal_smul p 2
  have h1 : (chosenSkewMeasure p a).real univ ≤ (ENNReal.ofReal 2 • p).real univ :=
    ENNReal.toReal_mono (measure_ne_top _ _) (chosenSkewMeasure_le_two_smul p a univ)
  simp only [Measure.real, smul_apply, smul_eq_mul, measure_univ, mul_one,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2)] at h1; exact h1

/-- Normalized probability measure obtained by scaling `chosenSkewMeasure p a` by `(mass)⁻¹`. -/
noncomputable def normalizedSkewMeasure (p : Measure ℝ) (a : ℝ) : Measure ℝ :=
  ENNReal.ofReal ((chosenSkewMeasure p a).real univ)⁻¹ • chosenSkewMeasure p a
/-- Defining equation for `normalizedSkewMeasure`. -/
theorem normalizedSkewMeasure_def (p : Measure ℝ) (a : ℝ) : normalizedSkewMeasure p a =
    ENNReal.ofReal ((chosenSkewMeasure p a).real univ)⁻¹ • chosenSkewMeasure p a := by rfl
/-- For a probability measure `p`, `normalizedSkewMeasure p a` is a probability measure. -/
theorem isProbabilityMeasure_normalizedSkewMeasure (p : Measure ℝ) [IsProbabilityMeasure p]
    (a : ℝ) : IsProbabilityMeasure (normalizedSkewMeasure p a) := by
  have := isFiniteMeasure_ofReal_smul p 2
  have := isFiniteMeasure_of_le (ENNReal.ofReal 2 • p) (chosenSkewMeasure_le_two_smul p a)
  have hge := lt_of_lt_of_le zero_lt_one (chosenSkewMeasure_real_univ_ge_one p a)
  exact ⟨by
    rw [normalizedSkewMeasure_def, smul_apply, smul_eq_mul,
      ← ENNReal.ofReal_toReal (measure_ne_top (chosenSkewMeasure p a) univ), ← measureReal_def,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hge.le), inv_mul_cancel₀ hge.ne', ENNReal.ofReal_one]⟩
/-- For a probability measure `p`, `normalizedSkewMeasure p a ≤ 2 • p`. -/
theorem normalizedSkewMeasure_le_two_smul (p : Measure ℝ) [IsProbabilityMeasure p] (a : ℝ) :
    normalizedSkewMeasure p a ≤ ENNReal.ofReal 2 • p := by
  have hle1 : ENNReal.ofReal ((chosenSkewMeasure p a).real univ)⁻¹ ≤ 1 := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal
      (inv_le_one_of_one_le₀ (chosenSkewMeasure_real_univ_ge_one p a))
  exact (smul_measure_le_smul hle1 (chosenSkewMeasure p a)).trans
    (by rw [one_smul]; exact chosenSkewMeasure_le_two_smul p a)
/-- Pointwise Radon–Nikodym derivative bound for `normalizedSkewMeasure`. -/
theorem rnDeriv_normalizedSkewMeasure_le_two (p : Measure ℝ) [IsProbabilityMeasure p]
    (a : ℝ) : ∀ᵐ x ∂p, (normalizedSkewMeasure p a).rnDeriv p x ≤ 2 :=
  rnDeriv_le_two_of_le_two_smul (normalizedSkewMeasure_le_two_smul p a)

/-- Case 2 partner distribution from `\label{def:q}`, constructed shift-equivariantly. -/
noncomputable def caseTwoPartner (p : Measure ℝ) (n : ℕ) (δ target : ℝ) : Measure ℝ :=
  (normalizedSkewMeasure (centeredMeasure p) (skewParam p n δ target)).map (· + distMean p)
/-- Defining equation for `caseTwoPartner`. -/
theorem caseTwoPartner_def (p : Measure ℝ) (n : ℕ) (δ target : ℝ) : caseTwoPartner p n δ target =
    (normalizedSkewMeasure (centeredMeasure p) (skewParam p n δ target)).map
      (· + distMean p) := by rfl
/-- Density dominance `caseTwoPartner p n δ target ≤ 2 • p`. -/
theorem caseTwoPartner_le_two_smul (p : Measure ℝ) [IsProbabilityMeasure p]
    (n : ℕ) (δ target : ℝ) : caseTwoPartner p n δ target ≤ ENNReal.ofReal 2 • p := by
  have := isProbabilityMeasure_centeredMeasure (p := p)
  have hmap := Measure.map_mono (normalizedSkewMeasure_le_two_smul (centeredMeasure p)
    (skewParam p n δ target)) (measurable_add_const (distMean p))
  rw [← caseTwoPartner_def, Measure.map_smul _ (by fun_prop), centeredMeasure_def,
    Measure.map_map (by fun_prop) (by fun_prop)] at hmap
  rwa [show (fun x : ℝ ↦ x + distMean p) ∘ (fun x : ℝ ↦ x - distMean p) = id from
    funext fun x ↦ by simp, Measure.map_id] at hmap
/-- `caseTwoPartner` preserves `IsAtomlessFiniteMeanDist`. -/
theorem isAtomlessFiniteMeanDist_caseTwoPartner {p : Measure ℝ}
    (hp : IsAtomlessFiniteMeanDist p) (n : ℕ) (δ target : ℝ) :
    IsAtomlessFiniteMeanDist (caseTwoPartner p n δ target) := by
  have := hp.isProbabilityMeasure; have := hp.nullSingletonClass
  have := isProbabilityMeasure_centeredMeasure (p := p)
  have := isProbabilityMeasure_normalizedSkewMeasure (centeredMeasure p) (skewParam p n δ target)
  have hle := caseTwoPartner_le_two_smul p n δ target
  exact (isAtomlessFiniteMeanDist_iff _).mpr
    ⟨by rw [caseTwoPartner_def]; exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr ‹_›,
      ⟨fun x ↦ le_antisymm ((hle {x}).trans (by simp [measure_singleton x])) bot_le⟩,
      (hp.integrable_id.smul_measure ENNReal.ofReal_ne_top).mono_measure hle⟩
/-- Pointwise Radon–Nikodym derivative bound for `caseTwoPartner`. -/
theorem rnDeriv_caseTwoPartner_le_two (p : Measure ℝ) [IsProbabilityMeasure p]
    (n : ℕ) (δ target : ℝ) : ∀ᵐ x ∂p, (caseTwoPartner p n δ target).rnDeriv p x ≤ 2 :=
  rnDeriv_le_two_of_le_two_smul (caseTwoPartner_le_two_smul p n δ target)
private theorem caseTwoPartner_mean_sub_eq {p : Measure ℝ} [IsProbabilityMeasure p]
    (hp : Integrable id p) (n : ℕ) (δ target : ℝ) :
    |distMean (caseTwoPartner p n δ target) - distMean p| =
      ((chosenSkewMeasure (centeredMeasure p) (skewParam p n δ target)).real univ)⁻¹ *
        |skewFirstMomentShift (centeredMeasure p) (skewParam p n δ target)| := by
  set p₀ := centeredMeasure p; set a := skewParam p n δ target; set q₀ := chosenSkewMeasure p₀ a
  have := isProbabilityMeasure_centeredMeasure (p := p)
  have hp₀_int : Integrable id p₀ := by
    rw [show p₀ = p.map (· + (-distMean p)) from centeredMeasure_eq_map_add p]
    exact (isFiniteMeanDist_map_add_const ((isFiniteMeanDist_iff p).mpr ⟨inferInstance, hp⟩)
      _).integrable_id
  have := isProbabilityMeasure_normalizedSkewMeasure p₀ a
  have hnorm_int : Integrable id (normalizedSkewMeasure p₀ a) :=
    (hp₀_int.smul_measure ENNReal.ofReal_ne_top).mono_measure
      (normalizedSkewMeasure_le_two_smul p₀ a)
  have hpos := lt_of_lt_of_le zero_lt_one (chosenSkewMeasure_real_univ_ge_one p₀ a)
  have h1 : distMean (caseTwoPartner p n δ target) - distMean p =
      distMean (normalizedSkewMeasure p₀ a) := by
    rw [caseTwoPartner_def, distMean_map_add_const hnorm_int (distMean p)]; ring
  have h2 : distMean (normalizedSkewMeasure p₀ a) = (q₀.real univ)⁻¹ * distMean q₀ := by
    rw [distMean_def, normalizedSkewMeasure_def, integral_smul_measure,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hpos.le), smul_eq_mul, ← distMean_def]
  have h3 : |distMean q₀| = |skewFirstMomentShift p₀ a| := by
    dsimp [q₀]; rw [chosenSkewMeasure_def]; split_ifs
    · have h := distMean_skewedMeasure_sub hp₀_int a
      rw [distMean_centeredMeasure hp, sub_zero] at h; rw [h]
    · have h := distMean_skewedMeasure_sub hp₀_int (-a)
      rw [distMean_centeredMeasure hp, sub_zero, skewFirstMomentShift_neg] at h; rw [h, abs_neg]
  rw [h1, h2, abs_mul, abs_of_pos (inv_pos.mpr hpos), h3]
/-- Mean shift lower bound for `caseTwoPartner` (`≥ (target / 2) * σ_{p^*_n} √(log(1/δ)/n)`). -/
theorem caseTwoPartner_mean_sub_ge {p : Measure ℝ} (hp : IsAtomlessFiniteMeanDist p) {n : ℕ}
    {δ target : ℝ} (hn : 0 < n) (hδ0 : 0 < δ) (hδ1 : δ < 1) (ht_le : stdTrimLevel n δ ≤ 1 / 2)
    (htgt0 : 0 < target) (htgt1 : target ≤ 0.45) :
    (target / 2 : ℝ) * distStdDev (stdTrimmed n δ p) * Real.sqrt (Real.log (1 / δ) / (n : ℝ)) ≤
      |distMean (caseTwoPartner p n δ target) - distMean p| := by
  have := hp.isProbabilityMeasure; have := isProbabilityMeasure_centeredMeasure (p := p)
  set T := target * distStdDev (stdTrimmed n δ p) * Real.sqrt (Real.log (1 / δ) / (n : ℝ))
  have hpos : 0 ≤ T := mul_nonneg (mul_nonneg htgt0.le (distStdDev_nonneg _)) (Real.sqrt_nonneg _)
  rw [caseTwoPartner_mean_sub_eq hp.integrable_id n δ target,
    skewParam_eq hp hn hδ0 hδ1 ht_le htgt0 htgt1, abs_of_nonneg hpos]
  have hge_half : (1 / 2 : ℝ) ≤
      ((chosenSkewMeasure (centeredMeasure p) (skewParam p n δ target)).real univ)⁻¹ := by
    rw [one_div]; exact inv_anti₀ (lt_of_lt_of_le zero_lt_one
      (chosenSkewMeasure_real_univ_ge_one _ _)) (chosenSkewMeasure_real_univ_le_two _ _)
  calc (target / 2 : ℝ) * distStdDev (stdTrimmed n δ p) * Real.sqrt (Real.log (1 / δ) / (n : ℝ))
      = (1 / 2 : ℝ) * T := by dsimp [T]; ring
    _ ≤ ((chosenSkewMeasure (centeredMeasure p) (skewParam p n δ target)).real univ)⁻¹ * T :=
        mul_le_mul_of_nonneg_right hge_half hpos
/-- Mean shift upper bound for `caseTwoPartner` (`≤ target * σ_{p^*_n} √(log(1/δ)/n)`). -/
theorem caseTwoPartner_mean_sub_le {p : Measure ℝ} (hp : IsAtomlessFiniteMeanDist p) {n : ℕ}
    {δ target : ℝ} (hn : 0 < n) (hδ0 : 0 < δ) (hδ1 : δ < 1) (ht_le : stdTrimLevel n δ ≤ 1 / 2)
    (htgt0 : 0 < target) (htgt1 : target ≤ 0.45) :
    |distMean (caseTwoPartner p n δ target) - distMean p| ≤
      target * distStdDev (stdTrimmed n δ p) * Real.sqrt (Real.log (1 / δ) / (n : ℝ)) := by
  have := hp.isProbabilityMeasure; have := isProbabilityMeasure_centeredMeasure (p := p)
  have hpos : 0 ≤ target * distStdDev (stdTrimmed n δ p) *
      Real.sqrt (Real.log (1 / δ) / (n : ℝ)) :=
    mul_nonneg (mul_nonneg htgt0.le (distStdDev_nonneg _)) (Real.sqrt_nonneg _)
  rw [caseTwoPartner_mean_sub_eq hp.integrable_id n δ target,
    skewParam_eq hp hn hδ0 hδ1 ht_le htgt0 htgt1, abs_of_nonneg hpos]
  simpa using mul_le_mul_of_nonneg_right
    (inv_le_one_of_one_le₀ (chosenSkewMeasure_real_univ_ge_one _ _)) hpos
/-- In Case 2, `caseTwoPartner p n δ target ≠ p`. -/
theorem caseTwoPartner_ne_self {p : Measure ℝ} (hp : IsAtomlessFiniteMeanDist p) {n : ℕ}
    {δ target : ℝ} (hn : 0 < n) (hδ0 : 0 < δ) (hδ1 : δ < 1) (ht_le : stdTrimLevel n δ ≤ 1 / 2)
    (htgt0 : 0 < target) (htgt1 : target ≤ 0.45) : caseTwoPartner p n δ target ≠ p := by
  have := hp.isProbabilityMeasure; have := hp.nullSingletonClass
  have hlog : 0 < Real.log (1 / δ) := Real.log_pos (one_lt_one_div hδ0 hδ1)
  have hσ : 0 < distStdDev (stdTrimmed n δ p) := by
    rw [stdTrimmed_def]
    exact distStdDev_pos_trimmedDist ⟨stdTrimLevel_pos hn hδ0 hδ1, by linarith⟩
  have hpos : 0 < (target / 2 : ℝ) * distStdDev (stdTrimmed n δ p) *
      Real.sqrt (Real.log (1 / δ) / (n : ℝ)) := by positivity
  have hle := caseTwoPartner_mean_sub_ge hp hn hδ0 hδ1 ht_le htgt0 htgt1
  intro heq; rw [heq, sub_self, abs_zero] at hle; linarith

/-! ### Combined partner distribution (`def:q`) -/

/-- Complete partner distribution `q_{n,δ}(p)` from `\label{def:q}`. -/
noncomputable def indistinguishablePartner (p : Measure ℝ) (n : ℕ) (δ target : ℝ) : Measure ℝ :=
  if isLargeMeanShiftCase p n δ then caseOnePartner p n δ else caseTwoPartner p n δ target
/-- Defining equation for `indistinguishablePartner`. -/
theorem indistinguishablePartner_def (p : Measure ℝ) (n : ℕ) (δ target : ℝ) :
    indistinguishablePartner p n δ target = if isLargeMeanShiftCase p n δ then caseOnePartner p n δ
      else caseTwoPartner p n δ target := by rfl
/-- `indistinguishablePartner` preserves `IsAtomlessFiniteMeanDist`. -/
theorem isAtomlessFiniteMeanDist_indistinguishablePartner {p : Measure ℝ}
    (hp : IsAtomlessFiniteMeanDist p) {n : ℕ} {δ : ℝ} (ht : stdTrimLevel n δ ∈ Ioo 0 1)
    (target : ℝ) : IsAtomlessFiniteMeanDist (indistinguishablePartner p n δ target) := by
  rw [indistinguishablePartner_def]; split_ifs
  · exact isAtomlessFiniteMeanDist_caseOnePartner hp ht
  · exact isAtomlessFiniteMeanDist_caseTwoPartner hp n δ target
/-- Density dominance `indistinguishablePartner p n δ target ≤ 2 • p`. -/
theorem indistinguishablePartner_le_two_smul {p : Measure ℝ} [IsProbabilityMeasure p]
    [NullSingletonClass p] {n : ℕ} {δ : ℝ} (ht0 : 0 < stdTrimLevel n δ)
    (ht1 : stdTrimLevel n δ ≤ 4 / 5) (target : ℝ) :
    indistinguishablePartner p n δ target ≤ ENNReal.ofReal 2 • p := by
  rw [indistinguishablePartner_def]; split_ifs
  · exact caseOnePartner_le_two_smul ht0 ht1
  · exact caseTwoPartner_le_two_smul p n δ target
/-- Pointwise Radon–Nikodym derivative bound `d q / d p ≤ 2`. -/
theorem rnDeriv_indistinguishablePartner_le_two {p : Measure ℝ} [IsProbabilityMeasure p]
    [NullSingletonClass p] {n : ℕ} {δ : ℝ} (ht0 : 0 < stdTrimLevel n δ)
    (ht1 : stdTrimLevel n δ ≤ 4 / 5) (target : ℝ) :
    ∀ᵐ x ∂p, (indistinguishablePartner p n δ target).rnDeriv p x ≤ 2 :=
  rnDeriv_le_two_of_le_two_smul (indistinguishablePartner_le_two_smul ht0 ht1 target)
/-- Under the standing hypotheses, `indistinguishablePartner p n δ target ≠ p`. -/
theorem indistinguishablePartner_ne_self {p : Measure ℝ} (hp : IsAtomlessFiniteMeanDist p)
    {n : ℕ} {δ target : ℝ} (hn : 0 < n) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (ht_le : stdTrimLevel n δ ≤ 1 / 2) (htgt0 : 0 < target) (htgt1 : target ≤ 0.45) :
    indistinguishablePartner p n δ target ≠ p := by
  rw [indistinguishablePartner_def]; split_ifs with hcase
  · exact caseOnePartner_ne_self hp.integrable_id hcase
  · exact caseTwoPartner_ne_self hp hn hδ0 hδ1 ht_le htgt0 htgt1

/-! ### Non-vacuity witness -/

/-- Non-vacuity sanity check on `TauCeti.Probability.uniformMeasure 0 1` at `n = 100`,
`δ = Real.exp (-2)`, `target = 1 / 8` and `target = 1 / 3`. -/
theorem exists_pairConstruction_witness :
    ∃ p : Measure ℝ, IsAtomlessFiniteMeanDist p ∧
      IsAtomlessFiniteMeanDist (indistinguishablePartner p 100 (Real.exp (-2)) (1 / 8)) ∧
      IsAtomlessFiniteMeanDist (indistinguishablePartner p 100 (Real.exp (-2)) (1 / 3)) ∧
      indistinguishablePartner p 100 (Real.exp (-2)) (1 / 8) ≠ p ∧
      indistinguishablePartner p 100 (Real.exp (-2)) (1 / 3) ≠ p ∧
      indistinguishablePartner p 100 (Real.exp (-2)) (1 / 8) ≤ ENNReal.ofReal 2 • p ∧
      indistinguishablePartner p 100 (Real.exp (-2)) (1 / 3) ≤ ENNReal.ofReal 2 • p ∧
      caseTwoPartner p 100 (Real.exp (-2)) (1 / 8) ≠ p ∧
      caseTwoPartner p 100 (Real.exp (-2)) (1 / 3) ≠ p := by
  have hlog : Real.log (1 / Real.exp (-2)) = 2 := by
    rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
  have ht_le : stdTrimLevel 100 (Real.exp (-2)) ≤ 1 / 2 := by
    rw [stdTrimLevel_def, hlog]; norm_num
  have hδ0 : (0 : ℝ) < Real.exp (-2) := Real.exp_pos _
  have hδ1 : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have ht0 : 0 < stdTrimLevel 100 (Real.exp (-2)) := stdTrimLevel_pos (by norm_num) hδ0 hδ1
  have ht : stdTrimLevel 100 (Real.exp (-2)) ∈ Ioo 0 1 := ⟨ht0, by linarith⟩
  have hp := isAtomlessFiniteMeanDist_uniformMeasure_zero_one
  have := hp.isProbabilityMeasure; have := hp.nullSingletonClass
  exact ⟨TauCeti.Probability.uniformMeasure 0 1, hp,
    isAtomlessFiniteMeanDist_indistinguishablePartner hp ht (1 / 8),
    isAtomlessFiniteMeanDist_indistinguishablePartner hp ht (1 / 3),
    indistinguishablePartner_ne_self hp (by norm_num) hδ0 hδ1 ht_le (by norm_num) (by norm_num),
    indistinguishablePartner_ne_self hp (by norm_num) hδ0 hδ1 ht_le (by norm_num) (by norm_num),
    indistinguishablePartner_le_two_smul ht0 (by linarith) (1 / 8),
    indistinguishablePartner_le_two_smul ht0 (by linarith) (1 / 3),
    caseTwoPartner_ne_self hp (by norm_num) hδ0 hδ1 ht_le (by norm_num) (by norm_num),
    caseTwoPartner_ne_self hp (by norm_num) hδ0 hδ1 ht_le (by norm_num) (by norm_num)⟩

end Papers.arxiv_2311_12784
