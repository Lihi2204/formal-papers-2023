module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yousef Oleyaeimotlagh, Taposh Banerjee,
   Ahmad Taha, Eugene John, "Quickest Change Detection in Statistically Periodic Processes with
   Unknown Post-Change Distribution", arXiv:2303.02826 (v1), https://arxiv.org/abs/2303.02826v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.PNat.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Stopping
public import Mathlib.Probability.ProductMeasure

import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Density
import TauCeti.Probability.Independence.InfinitePi

/-!
# Canonical I.P.I.D. Change-Point Carriers, Filtration, and Bayesian/KL Foundations

Foundational probability carriers, periodic density families, period-averaged Kullback–Leibler
divergence, canonical trajectory filtrations, positive-integer stopping times, change-point product
laws, finite-prefix likelihood-ratio change-of-measure formulas, and Bayesian false-alarm and
detection-delay functionals for quickest change detection in independent and periodically
identically distributed (i.p.i.d.) random processes under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2303_02826.slotIdx`: 0-based slot index `(n - 1) % T : Fin T` for `n ≥ 1`.
* `Papers.arxiv_2303_02826.IsDensity`, `Papers.arxiv_2303_02826.IsPosDensity`,
  `Papers.arxiv_2303_02826.densityMeasure`, `Papers.arxiv_2303_02826.periodicKLDiv`:
  probability densities, weighted measures, Radon–Nikodym and log-likelihood ratios, and
  period-averaged Kullback–Leibler divergence `I = T⁻¹ ∑ i, D(g_i ‖ f_i)`.
* `Papers.arxiv_2303_02826.IsIPID`, `Papers.arxiv_2303_02826.IsIPIDWithLaw`,
  `Papers.arxiv_2303_02826.isIPID_iff_exists_isIPIDWithLaw`: i.p.i.d. processes and single-period
  density characterization.
* `Papers.arxiv_2303_02826.obsFiltration`, `Papers.arxiv_2303_02826.IsObsStoppingTime`,
  `Papers.arxiv_2303_02826.preChangeLaw`, `Papers.arxiv_2303_02826.changePointLaw`,
  `Papers.arxiv_2303_02826.changePointLaw_apply_of_obsFiltration`,
  `Papers.arxiv_2303_02826.changePointLaw_apply_eq_setLIntegral_preChangeLaw`: observation
  filtration `σ(X_1, …, X_n)`, stopping times, trajectory laws, prefix agreement, and finite-prefix
  likelihood-ratio change-of-measure identities.
* `Papers.arxiv_2303_02826.IsChangePrior`, `Papers.arxiv_2303_02826.priorTail`,
  `Papers.arxiv_2303_02826.geomPrior`, `Papers.arxiv_2303_02826.avgChangePointLaw`,
  `Papers.arxiv_2303_02826.jointChangePointLaw`, `Papers.arxiv_2303_02826.falseAlarmProbWith`,
  `Papers.arxiv_2303_02826.falseAlarmProb`, `Papers.arxiv_2303_02826.falseAlarmClass`,
  `Papers.arxiv_2303_02826.avgDetectionDelay`, `Papers.arxiv_2303_02826.condDetectionDelay`:
  change-point priors, geometric prior, Bayesian joint/marginal laws, false alarm probability, and
  unconditional/conditional detection delays.

## Source correspondence

* `arXiv:2303.02826v1`,  (`main.tex:112-208`),
  (`main.tex:224-290`), and Section 4 (`main.tex:1171-1410`): Definition 2.1,
  `\eqref{eq:changepointmodel}`, `\eqref{eq:robustProb}`, `\eqref{eq:KLnumber}`, geometric prior,
  prior tail `Π_n = P(ν > n)`, and conditional detection delay `E[τ - ν | τ ≥ ν]`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_02826

open MeasureTheory ProbabilityTheory InformationTheory Filter Set Topology
open scoped ENNReal NNReal

/-! ### Periodic slot indexing -/

section SlotIdx

/-- The 0-based periodic slot index `(n - 1) % T` in `Fin T` for observation time `n : ℕ`. -/
def slotIdx (T : ℕ) [NeZero T] (n : ℕ) : Fin T := ⟨(n - 1) % T, Nat.mod_lt _ (NeZero.pos T)⟩
/-- Explicit constructor formula for `slotIdx`. -/
theorem slotIdx_def (T : ℕ) [NeZero T] (n : ℕ) :
    slotIdx T n = ⟨(n - 1) % T, Nat.mod_lt _ (NeZero.pos T)⟩ := rfl
/-- Underlying natural-number value of `slotIdx T n`. -/
@[simp, grind =]
theorem slotIdx_val (T : ℕ) [NeZero T] (n : ℕ) : (slotIdx T n).1 = (n - 1) % T := rfl
/-- At the first observation time `n = 1`, the periodic slot index is `0 : Fin T`. -/
@[simp, grind =]
theorem slotIdx_one (T : ℕ) [NeZero T] : slotIdx T 1 = 0 := by ext; simp
/-- Shifting any positive observation index `n ≥ 1` by period `T` preserves `slotIdx`. -/
@[simp, grind =]
theorem slotIdx_add_period (T : ℕ) [NeZero T] {n : ℕ} (hn : 1 ≤ n) :
    slotIdx T (n + T) = slotIdx T n := by ext; simp [Nat.sub_add_comm hn]

/-- Observation time `m * T + (i + 1)` lands in slot `i : Fin T` for every cycle `m : ℕ`. -/
@[simp, grind =]
theorem slotIdx_mul_add (T : ℕ) [NeZero T] (m : ℕ) (i : Fin T) :
    slotIdx T (m * T + (i.1 + 1)) = i := by
  ext
  have hsub : m * T + (i.1 + 1) - 1 = T * m + i.1 := by rw [Nat.mul_comm]; omega
  rw [slotIdx_val, hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt i.2]

end SlotIdx

/-! ### Probability densities, weighted measures, and periodic Kullback–Leibler divergence -/

section DensitiesAndKL

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- Probability density `f : 𝒳 → ℝ` with respect to `μ`: measurable, nonnegative, unit mass. -/
def IsDensity (μ : Measure 𝒳) (f : 𝒳 → ℝ) : Prop :=
  Measurable f ∧ (∀ x, 0 ≤ f x) ∧ ∫⁻ x, ENNReal.ofReal (f x) ∂μ = 1
/-- Definitional unfolding of `IsDensity`. -/
theorem isDensity_def (μ : Measure 𝒳) (f : 𝒳 → ℝ) :
    IsDensity μ f = (Measurable f ∧ (∀ x, 0 ≤ f x) ∧ ∫⁻ x, ENNReal.ofReal (f x) ∂μ = 1) := rfl
/-- Characterization of `IsDensity`. -/
@[simp, grind =]
theorem isDensity_iff {μ : Measure 𝒳} {f : 𝒳 → ℝ} :
    IsDensity μ f ↔ Measurable f ∧ (∀ x, 0 ≤ f x) ∧ ∫⁻ x, ENNReal.ofReal (f x) ∂μ = 1 := Iff.rfl
/-- Measurability of a probability density `f`. -/
theorem IsDensity.measurable {μ : Measure 𝒳} {f : 𝒳 → ℝ} (hf : IsDensity μ f) : Measurable f :=
  hf.1
/-- Pointwise nonnegativity of a probability density `f`. -/
theorem IsDensity.nonneg {μ : Measure 𝒳} {f : 𝒳 → ℝ} (hf : IsDensity μ f) (x : 𝒳) : 0 ≤ f x :=
  hf.2.1 x
/-- Lebesgue normalization `∫⁻ x, ENNReal.ofReal (f x) ∂μ = 1` of a probability density `f`. -/
theorem IsDensity.lintegral_eq_one {μ : Measure 𝒳} {f : 𝒳 → ℝ} (hf : IsDensity μ f) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂μ = 1 := hf.2.2

/-- A probability density `f` with respect to `μ` is Bochner integrable against `μ`. -/
theorem IsDensity.integrable {μ : Measure 𝒳} {f : 𝒳 → ℝ} (hf : IsDensity μ f) :
    Integrable f μ := by
  refine ⟨hf.measurable.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hf.nonneg), hf.lintegral_eq_one]
  exact ENNReal.one_lt_top

/-- Bochner normalization `∫ x, f x ∂μ = 1` of a probability density `f`. -/
theorem IsDensity.integral_eq_one {μ : Measure 𝒳} {f : 𝒳 → ℝ} (hf : IsDensity μ f) :
    ∫ x, f x ∂μ = 1 := by
  have hof : ENNReal.ofReal (∫ x, f x ∂μ) = 1 := by
    rw [ofReal_integral_eq_lintegral_ofReal hf.integrable (ae_of_all _ hf.nonneg),
      hf.lintegral_eq_one]
  simpa [ENNReal.toReal_ofReal (integral_nonneg hf.nonneg)] using congrArg ENNReal.toReal hof

/-- Strictly positive probability density `f : 𝒳 → ℝ` with respect to `μ`. -/
def IsPosDensity (μ : Measure 𝒳) (f : 𝒳 → ℝ) : Prop :=
  Measurable f ∧ (∀ x, 0 < f x) ∧ ∫⁻ x, ENNReal.ofReal (f x) ∂μ = 1
/-- Definitional unfolding of `IsPosDensity`. -/
theorem isPosDensity_def (μ : Measure 𝒳) (f : 𝒳 → ℝ) :
    IsPosDensity μ f = (Measurable f ∧ (∀ x, 0 < f x) ∧ ∫⁻ x, ENNReal.ofReal (f x) ∂μ = 1) := rfl
/-- Characterization of `IsPosDensity`. -/
@[simp, grind =]
theorem isPosDensity_iff {μ : Measure 𝒳} {f : 𝒳 → ℝ} :
    IsPosDensity μ f ↔ Measurable f ∧ (∀ x, 0 < f x) ∧ ∫⁻ x, ENNReal.ofReal (f x) ∂μ = 1 := Iff.rfl
/-- Every strictly positive probability density is a probability density. -/
theorem IsPosDensity.isDensity {μ : Measure 𝒳} {f : 𝒳 → ℝ} (hf : IsPosDensity μ f) :
    IsDensity μ f := ⟨hf.1, fun x ↦ (hf.2.1 x).le, hf.2.2⟩
/-- Measurability of a strictly positive probability density `f`. -/
theorem IsPosDensity.measurable {μ : Measure 𝒳} {f : 𝒳 → ℝ} (hf : IsPosDensity μ f) :
    Measurable f := hf.1
/-- Pointwise strict positivity of a strictly positive probability density `f`. -/
theorem IsPosDensity.pos {μ : Measure 𝒳} {f : 𝒳 → ℝ} (hf : IsPosDensity μ f) (x : 𝒳) :
    0 < f x := hf.2.1 x
/-- Lebesgue normalization `∫⁻ x, ENNReal.ofReal (f x) ∂μ = 1` of `IsPosDensity`. -/
theorem IsPosDensity.lintegral_eq_one {μ : Measure 𝒳} {f : 𝒳 → ℝ} (hf : IsPosDensity μ f) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂μ = 1 := hf.2.2

/-- The measure on `𝒳` having density `x ↦ ENNReal.ofReal (f x)` with respect to `μ`. -/
noncomputable def densityMeasure (μ : Measure 𝒳) (f : 𝒳 → ℝ) : Measure 𝒳 :=
  μ.withDensity (fun x ↦ ENNReal.ofReal (f x))
/-- Definitional unfolding of `densityMeasure`. -/
theorem densityMeasure_def (μ : Measure 𝒳) (f : 𝒳 → ℝ) :
    densityMeasure μ f = μ.withDensity (fun x ↦ ENNReal.ofReal (f x)) := rfl
/-- Evaluation of `densityMeasure μ f` on a measurable set `s`. -/
theorem densityMeasure_apply (μ : Measure 𝒳) (f : 𝒳 → ℝ) {s : Set 𝒳} (hs : MeasurableSet s) :
    densityMeasure μ f s = ∫⁻ x in s, ENNReal.ofReal (f x) ∂μ := withDensity_apply _ hs

/-- When `IsDensity μ f` holds, `densityMeasure μ f` is a probability measure. -/
theorem IsDensity.isProbabilityMeasure_densityMeasure {μ : Measure 𝒳} {f : 𝒳 → ℝ}
    (hf : IsDensity μ f) : IsProbabilityMeasure (densityMeasure μ f) :=
  ⟨by rw [densityMeasure_def, withDensity_apply _ .univ, Measure.restrict_univ,
    hf.lintegral_eq_one]⟩

/-- Lower Lebesgue integration against `densityMeasure μ f` pulls back to `μ`. -/
theorem lintegral_densityMeasure {μ : Measure 𝒳} {f : 𝒳 → ℝ} (hf : Measurable f)
    (h : 𝒳 → ℝ≥0∞) :
    ∫⁻ x, h x ∂densityMeasure μ f = ∫⁻ x, ENNReal.ofReal (f x) * h x ∂μ := by
  rw [densityMeasure_def, lintegral_withDensity_eq_lintegral_mul_non_measurable μ
    hf.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) h]; rfl

/-- Bochner integration against `densityMeasure μ f` pulls back to `f`-weighted integration. -/
theorem integral_densityMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure 𝒳} {f : 𝒳 → ℝ} (hf : IsDensity μ f) (h : 𝒳 → E) :
    ∫ x, h x ∂densityMeasure μ f = ∫ x, f x • h x ∂μ :=
  TauCeti.Probability.integral_withDensity_ofReal hf.measurable.aemeasurable
    (ae_of_all _ hf.nonneg) h

/-- Bochner integrability against `densityMeasure μ f` reduces to `f`-weighted integrability. -/
theorem integrable_densityMeasure_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure 𝒳} {f : 𝒳 → ℝ} (hf : IsDensity μ f) {h : 𝒳 → E} :
    Integrable h (densityMeasure μ f) ↔ Integrable (fun x ↦ f x • h x) μ :=
  TauCeti.Probability.integrable_withDensity_ofReal_iff hf.measurable.aemeasurable
    (ae_of_all _ hf.nonneg)

/-- If `f` is a strictly positive density, `μ` is absolutely continuous w.r.t. `densityMeasure`. -/
theorem IsPosDensity.self_absolutelyContinuous_densityMeasure {μ : Measure 𝒳} {f : 𝒳 → ℝ}
    (hf : IsPosDensity μ f) : μ ≪ densityMeasure μ f :=
  withDensity_absolutelyContinuous' hf.measurable.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun x ↦ (ENNReal.ofReal_pos.mpr (hf.pos x)).ne')

/-- Mutual absolute continuity `densityMeasure μ g ≪ densityMeasure μ f` for positive densities. -/
theorem IsPosDensity.absolutelyContinuous_densityMeasure {μ : Measure 𝒳} {g f : 𝒳 → ℝ}
    (hg : IsPosDensity μ g) (hf : IsPosDensity μ f) :
    densityMeasure μ g ≪ densityMeasure μ f := by
  let _ := hg.isDensity.isProbabilityMeasure_densityMeasure
  exact (withDensity_absolutelyContinuous μ _).trans hf.self_absolutelyContinuous_densityMeasure

/-- Radon–Nikodym derivative between `densityMeasure μ g` and `densityMeasure μ f`. -/
theorem rnDeriv_densityMeasure_ae_eq {μ : Measure 𝒳} [SigmaFinite μ] {g f : 𝒳 → ℝ}
    (hg : IsPosDensity μ g) (hf : IsPosDensity μ f) :
    (densityMeasure μ g).rnDeriv (densityMeasure μ f) =ᵐ[densityMeasure μ f]
      fun x ↦ ENNReal.ofReal (g x / f x) := by
  let _ := hg.isDensity.isProbabilityMeasure_densityMeasure
  let _ := hf.isDensity.isProbabilityMeasure_densityMeasure
  have hdiv := Measure.rnDeriv_eq_div (μ := densityMeasure μ g) (ν := densityMeasure μ f)
    (withDensity_absolutelyContinuous μ _) (withDensity_absolutelyContinuous μ _)
  have hrg := (withDensity_absolutelyContinuous μ (fun x ↦ ENNReal.ofReal (f x))).ae_le
    (Measure.rnDeriv_withDensity μ hg.measurable.ennreal_ofReal)
  have hrf := (withDensity_absolutelyContinuous μ (fun x ↦ ENNReal.ofReal (f x))).ae_le
    (Measure.rnDeriv_withDensity μ hf.measurable.ennreal_ofReal)
  filter_upwards [hdiv, hrg, hrf] with x hx hxg hxf
  rw [hx, densityMeasure_def, densityMeasure_def, hxg, hxf, ← ENNReal.ofReal_div_of_pos (hf.pos x)]

/-- Log-likelihood ratio between `densityMeasure μ g` and `densityMeasure μ f`. -/
theorem llr_densityMeasure_ae_eq {μ : Measure 𝒳} [SigmaFinite μ] {g f : 𝒳 → ℝ}
    (hg : IsPosDensity μ g) (hf : IsPosDensity μ f) :
    llr (densityMeasure μ g) (densityMeasure μ f) =ᵐ[densityMeasure μ g]
      fun x ↦ Real.log (g x / f x) := by
  filter_upwards [(hg.absolutelyContinuous_densityMeasure hf).ae_le
    (rnDeriv_densityMeasure_ae_eq hg hf)] with x hx
  simp only [llr_def, hx, ENNReal.toReal_ofReal (div_pos (hg.pos x) (hf.pos x)).le]

/-- Period-averaged Kullback–Leibler divergence between `T`-periodic densities `g` and `f`. -/
noncomputable def periodicKLDiv {T : ℕ} (μ : Measure 𝒳) (g f : Fin T → 𝒳 → ℝ) :
    ℝ≥0∞ :=
  (∑ i : Fin T, klDiv (densityMeasure μ (g i)) (densityMeasure μ (f i))) / (T : ℝ≥0∞)
/-- Definitional unfolding of `periodicKLDiv`. -/
theorem periodicKLDiv_def {T : ℕ} (μ : Measure 𝒳) (g f : Fin T → 𝒳 → ℝ) :
    periodicKLDiv μ g f =
      (∑ i : Fin T, klDiv (densityMeasure μ (g i)) (densityMeasure μ (f i))) / (T : ℝ≥0∞) := rfl

/-- Finiteness of `periodicKLDiv μ g f` iff every slot's Kullback–Leibler divergence is finite. -/
theorem periodicKLDiv_ne_top_iff {T : ℕ} [NeZero T] {μ : Measure 𝒳} {g f : Fin T → 𝒳 → ℝ} :
    periodicKLDiv μ g f ≠ ⊤ ↔
      ∀ i : Fin T, klDiv (densityMeasure μ (g i)) (densityMeasure μ (f i)) ≠ ⊤ := by
  have hT0 : (T : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne T)
  rw [periodicKLDiv_def, ne_eq, ENNReal.div_eq_top]; simp [hT0, ENNReal.sum_eq_top]

/-- Finiteness of `periodicKLDiv μ g f` iff `x ↦ log (g i x / f i x)` is `g i`-integrable. -/
theorem periodicKLDiv_ne_top_iff_integrable {T : ℕ} [NeZero T] {μ : Measure 𝒳} [SigmaFinite μ]
    {g f : Fin T → 𝒳 → ℝ} (hg : ∀ i, IsPosDensity μ (g i)) (hf : ∀ i, IsPosDensity μ (f i)) :
    periodicKLDiv μ g f ≠ ⊤ ↔
      ∀ i : Fin T, Integrable (fun x ↦ Real.log (g i x / f i x)) (densityMeasure μ (g i)) := by
  rw [periodicKLDiv_ne_top_iff]; refine forall_congr' fun i ↦ ?_
  rw [klDiv_ne_top_iff, and_iff_right ((hg i).absolutelyContinuous_densityMeasure (hf i))]
  exact integrable_congr (llr_densityMeasure_ae_eq (hg i) (hf i))

/-- Real value of `periodicKLDiv` as the average of `densityMeasure μ (g i)` LLR integrals. -/
theorem toReal_periodicKLDiv_eq_sum_integral_densityMeasure {T : ℕ} [NeZero T] {μ : Measure 𝒳}
    [SigmaFinite μ] {g f : Fin T → 𝒳 → ℝ} (hg : ∀ i, IsPosDensity μ (g i))
    (hf : ∀ i, IsPosDensity μ (f i)) (hfin : periodicKLDiv μ g f ≠ ⊤) :
    (periodicKLDiv μ g f).toReal =
      (∑ i : Fin T, ∫ x, Real.log (g i x / f i x) ∂densityMeasure μ (g i)) / (T : ℝ) := by
  have hslot := periodicKLDiv_ne_top_iff.mp hfin
  rw [periodicKLDiv_def, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_sum fun i _ ↦ hslot i]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  let _ := (hg i).isDensity.isProbabilityMeasure_densityMeasure
  let _ := (hf i).isDensity.isProbabilityMeasure_densityMeasure
  rw [toReal_klDiv_of_measure_eq ((hg i).absolutelyContinuous_densityMeasure (hf i)) (by simp)]
  exact integral_congr_ae (llr_densityMeasure_ae_eq (hg i) (hf i))

/-- Real value `(∑ i : Fin T, ∫ x, g i x * log (g i x / f i x) ∂μ) / T` of `periodicKLDiv`. -/
theorem toReal_periodicKLDiv {T : ℕ} [NeZero T] {μ : Measure 𝒳} [SigmaFinite μ]
    {g f : Fin T → 𝒳 → ℝ} (hg : ∀ i, IsPosDensity μ (g i)) (hf : ∀ i, IsPosDensity μ (f i))
    (hfin : periodicKLDiv μ g f ≠ ⊤) :
    (periodicKLDiv μ g f).toReal =
      (∑ i : Fin T, ∫ x, g i x * Real.log (g i x / f i x) ∂μ) / (T : ℝ) := by
  rw [toReal_periodicKLDiv_eq_sum_integral_densityMeasure hg hf hfin]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simpa [smul_eq_mul] using integral_densityMeasure (hg i).isDensity
    (fun x ↦ Real.log (g i x / f i x))

end DensitiesAndKL

/-! ### Independent and periodically identically distributed (i.p.i.d.) processes -/

section IPID

variable {𝒳 Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ω]

/-- Independent and periodically identically distributed (i.p.i.d.) process `{X_n}_{n ≥ 1}`. -/
def IsIPID (μ : Measure 𝒳) (P : Measure Ω) (X : ℕ → Ω → 𝒳) : Prop :=
  iIndepFun (fun k : ℕ+ ↦ X k) P ∧ ∃ (T : ℕ) (_ : 0 < T) (f : ℕ → 𝒳 → ℝ),
    (∀ n ≥ 1, IsDensity μ (f n) ∧ HasLaw (X n) (densityMeasure μ (f n)) P) ∧
    ∀ n ≥ 1, f (n + T) = f n
/-- Definitional unfolding of `IsIPID`. -/
theorem isIPID_def (μ : Measure 𝒳) (P : Measure Ω) (X : ℕ → Ω → 𝒳) :
    IsIPID μ P X = (iIndepFun (fun k : ℕ+ ↦ X k) P ∧ ∃ (T : ℕ) (_ : 0 < T) (f : ℕ → 𝒳 → ℝ),
      (∀ n ≥ 1, IsDensity μ (f n) ∧ HasLaw (X n) (densityMeasure μ (f n)) P) ∧
      ∀ n ≥ 1, f (n + T) = f n) := rfl
/-- Characterization of `IsIPID`. -/
@[simp, grind =]
theorem isIPID_iff {μ : Measure 𝒳} {P : Measure Ω} {X : ℕ → Ω → 𝒳} :
    IsIPID μ P X ↔ iIndepFun (fun k : ℕ+ ↦ X k) P ∧ ∃ (T : ℕ) (_ : 0 < T) (f : ℕ → 𝒳 → ℝ),
      (∀ n ≥ 1, IsDensity μ (f n) ∧ HasLaw (X n) (densityMeasure μ (f n)) P) ∧
      ∀ n ≥ 1, f (n + T) = f n := Iff.rfl

/-- An i.p.i.d. process `{X_n}_{n ≥ 1}` with explicit `T`-periodic density family `f`. -/
def IsIPIDWithLaw (μ : Measure 𝒳) {T : ℕ} [NeZero T] (f : Fin T → 𝒳 → ℝ) (P : Measure Ω)
    (X : ℕ → Ω → 𝒳) : Prop :=
  iIndepFun (fun k : ℕ+ ↦ X k) P ∧
    ∀ n ≥ 1, IsDensity μ (f (slotIdx T n)) ∧ HasLaw (X n) (densityMeasure μ (f (slotIdx T n))) P
/-- Definitional unfolding of `IsIPIDWithLaw`. -/
theorem isIPIDWithLaw_def (μ : Measure 𝒳) {T : ℕ} [NeZero T] (f : Fin T → 𝒳 → ℝ) (P : Measure Ω)
    (X : ℕ → Ω → 𝒳) :
    IsIPIDWithLaw μ f P X = (iIndepFun (fun k : ℕ+ ↦ X k) P ∧
      ∀ n ≥ 1, IsDensity μ (f (slotIdx T n)) ∧
        HasLaw (X n) (densityMeasure μ (f (slotIdx T n))) P) := rfl
/-- Characterization of `IsIPIDWithLaw`. -/
@[simp, grind =]
theorem isIPIDWithLaw_iff {μ : Measure 𝒳} {T : ℕ} [NeZero T] {f : Fin T → 𝒳 → ℝ} {P : Measure Ω}
    {X : ℕ → Ω → 𝒳} :
    IsIPIDWithLaw μ f P X ↔ iIndepFun (fun k : ℕ+ ↦ X k) P ∧
      ∀ n ≥ 1, IsDensity μ (f (slotIdx T n)) ∧
        HasLaw (X n) (densityMeasure μ (f (slotIdx T n))) P := Iff.rfl

private lemma periodic_add_mul {α : Type*} {T : ℕ} {f : ℕ → α}
    (hper : ∀ n ≥ 1, f (n + T) = f n) : ∀ (m : ℕ) {k : ℕ}, 1 ≤ k → f (k + m * T) = f k
  | 0, _, _ => by simp
  | m + 1, k, hk => by
      have h1 : k + (m + 1) * T = (k + m * T) + T := by ring
      rw [h1, hper (k + m * T) (by omega), periodic_add_mul hper m hk]

/-- A process is i.p.i.d. iff it is i.p.i.d. with law `f : Fin T → 𝒳 → ℝ` for some `T > 0`. -/
theorem isIPID_iff_exists_isIPIDWithLaw {μ : Measure 𝒳} {P : Measure Ω} {X : ℕ → Ω → 𝒳} :
    IsIPID μ P X ↔ ∃ (T : ℕ) (_ : NeZero T) (f : Fin T → 𝒳 → ℝ), IsIPIDWithLaw μ f P X := by
  constructor
  · rintro ⟨hindep, T, hT, f', hf', hper⟩
    let _ : NeZero T := ⟨hT.ne'⟩
    refine ⟨T, inferInstance, fun i ↦ f' (i.1 + 1), hindep, fun n hn ↦ ?_⟩
    have hdiv : n = ((n - 1) % T + 1) + ((n - 1) / T) * T := by
      have h := Nat.div_add_mod (n - 1) T; rw [Nat.mul_comm] at h; omega
    have hfn : f' n = f' ((slotIdx T n).1 + 1) := by
      conv_lhs => rw [hdiv]
      rw [slotIdx_val]; exact periodic_add_mul hper ((n - 1) / T) (by omega)
    simpa only [hfn] using hf' n hn
  · rintro ⟨T, hT, f, hindep, hf⟩
    refine ⟨hindep, T, NeZero.pos T, fun n ↦ f (slotIdx T n), hf, fun n hn ↦ ?_⟩
    dsimp only; rw [slotIdx_add_period T hn]

end IPID

/-! ### Canonical trajectory space, observation filtration, stopping times, and change-point laws -/

section TrajectoryAndChangePointLaws

/-- Canonical observation filtration `σ(X_1, …, X_n)` on `ℕ → 𝒳`. -/
def obsFiltration (𝒳 : Type*) [MeasurableSpace 𝒳] :
    Filtration ℕ (MeasurableSpace.pi (X := fun _ : ℕ ↦ 𝒳)) where
  seq n := Filtration.piFinset (X := fun _ : ℕ ↦ 𝒳) (Finset.Icc 1 n)
  mono' _ _ h := (Filtration.piFinset (X := fun _ : ℕ ↦ 𝒳)).mono (Finset.Icc_subset_Icc_right h)
  le' n := (Filtration.piFinset (X := fun _ : ℕ ↦ 𝒳)).le (Finset.Icc 1 n)
/-- At time `n`, `obsFiltration 𝒳 n` is the comap σ-algebra of `(Finset.Icc 1 n).restrict`. -/
theorem obsFiltration_apply (𝒳 : Type*) [MeasurableSpace 𝒳] (n : ℕ) :
    obsFiltration 𝒳 n = MeasurableSpace.pi.comap (Finset.Icc 1 n).restrict := rfl

/-- At time `0`, `obsFiltration 𝒳 0` is the trivial σ-algebra `⊥`. -/
@[simp]
theorem obsFiltration_zero_eq_bot (𝒳 : Type*) [MeasurableSpace 𝒳] :
    obsFiltration 𝒳 0 = ⊥ := by
  rw [eq_bot_iff]; rintro A ⟨B, _, rfl⟩
  have _ : Subsingleton (Finset.Icc 1 0 → 𝒳) := ⟨fun x y ↦ funext fun ⟨i, hi⟩ ↦ by simp at hi⟩
  rcases Set.eq_empty_or_nonempty B with rfl | ⟨z, hz⟩
  · simp
  · have huniv : B = Set.univ := Set.eq_univ_of_forall fun y ↦ Subsingleton.elim z y ▸ hz
    rw [huniv]; exact MeasurableSet.univ

/-- Coordinate evaluation `ω ↦ ω i` is `obsFiltration 𝒳 n`-measurable whenever `1 ≤ i ≤ n`. -/
theorem measurable_eval_obsFiltration {𝒳 : Type*} [MeasurableSpace 𝒳] {i n : ℕ}
    (hi : 1 ≤ i) (hin : i ≤ n) :
    Measurable[obsFiltration 𝒳 n] (fun ω : ℕ → 𝒳 ↦ ω i) :=
  (measurable_pi_apply (a := (⟨i, Finset.mem_Icc.mpr ⟨hi, hin⟩⟩ : Finset.Icc 1 n))).comp
    (comap_measurable (Finset.Icc 1 n).restrict)

/-- Cylinder characterization of `obsFiltration 𝒳 n`-measurable events via `Finset.Icc 1 n`. -/
theorem measurableSet_obsFiltration_iff {𝒳 : Type*} [MeasurableSpace 𝒳] {n : ℕ}
    {A : Set (ℕ → 𝒳)} :
    MeasurableSet[obsFiltration 𝒳 n] A ↔
      ∃ B : Set (Finset.Icc 1 n → 𝒳), MeasurableSet B ∧ (Finset.Icc 1 n).restrict ⁻¹' B = A :=
  MeasurableSpace.measurableSet_comap

/-- Positive-integer (or `⊤`) stopping time adapted to `obsFiltration 𝒳`. -/
def IsObsStoppingTime {𝒳 : Type*} [MeasurableSpace 𝒳] (τ : (ℕ → 𝒳) → ℕ∞) : Prop :=
  IsStoppingTime (obsFiltration 𝒳) τ ∧ ∀ ω, 1 ≤ τ ω
/-- Definitional unfolding of `IsObsStoppingTime`. -/
theorem isObsStoppingTime_def {𝒳 : Type*} [MeasurableSpace 𝒳] (τ : (ℕ → 𝒳) → ℕ∞) :
    IsObsStoppingTime τ = (IsStoppingTime (obsFiltration 𝒳) τ ∧ ∀ ω, 1 ≤ τ ω) := rfl
/-- Characterization of `IsObsStoppingTime`. -/
@[simp, grind =]
theorem isObsStoppingTime_iff {𝒳 : Type*} [MeasurableSpace 𝒳] {τ : (ℕ → 𝒳) → ℕ∞} :
    IsObsStoppingTime τ ↔ IsStoppingTime (obsFiltration 𝒳) τ ∧ ∀ ω, 1 ≤ τ ω := Iff.rfl
/-- Underlying `IsStoppingTime (obsFiltration 𝒳) τ` property. -/
theorem IsObsStoppingTime.isStoppingTime {𝒳 : Type*} [MeasurableSpace 𝒳] {τ : (ℕ → 𝒳) → ℕ∞}
    (hτ : IsObsStoppingTime τ) : IsStoppingTime (obsFiltration 𝒳) τ := hτ.1
/-- Pointwise lower bound `1 ≤ τ ω` of an observation stopping time. -/
theorem IsObsStoppingTime.one_le {𝒳 : Type*} [MeasurableSpace 𝒳] {τ : (ℕ → 𝒳) → ℕ∞}
    (hτ : IsObsStoppingTime τ) (ω : ℕ → 𝒳) : 1 ≤ τ ω := hτ.2 ω
/-- Any deterministic constant `N : ℕ∞` with `1 ≤ N` is an observation stopping time. -/
theorem isObsStoppingTime_const {𝒳 : Type*} [MeasurableSpace 𝒳] {N : ℕ∞} (hN : 1 ≤ N) :
    IsObsStoppingTime (fun _ : ℕ → 𝒳 ↦ N) := ⟨fun _ ↦ MeasurableSet.const _, fun _ ↦ hN⟩

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

private noncomputable def preChangeFactor {T : ℕ} [NeZero T] (μ : Measure 𝒳)
    (f : Fin T → 𝒳 → ℝ) (n : ℕ) : Measure 𝒳 :=
  if n = 0 then densityMeasure μ (f 0) else densityMeasure μ (f (slotIdx T n))

private noncomputable def changePointFactor {T : ℕ} [NeZero T] (μ : Measure 𝒳)
    (f g : Fin T → 𝒳 → ℝ) (ν n : ℕ) : Measure 𝒳 :=
  if n = 0 then densityMeasure μ (f 0)
  else if n < ν then densityMeasure μ (f (slotIdx T n))
  else densityMeasure μ (g (slotIdx T n))

private lemma isProbabilityMeasure_preChangeFactor {T : ℕ} [NeZero T] {μ : Measure 𝒳}
    {f : Fin T → 𝒳 → ℝ} (hf : ∀ i, IsDensity μ (f i)) (n : ℕ) :
    IsProbabilityMeasure (preChangeFactor μ f n) := by
  dsimp [preChangeFactor]; split_ifs <;> exact (hf _).isProbabilityMeasure_densityMeasure

private lemma isProbabilityMeasure_changePointFactor {T : ℕ} [NeZero T] {μ : Measure 𝒳}
    {f g : Fin T → 𝒳 → ℝ} (hf : ∀ i, IsDensity μ (f i)) (hg : ∀ i, IsDensity μ (g i))
    (ν n : ℕ) : IsProbabilityMeasure (changePointFactor μ f g ν n) := by
  dsimp [changePointFactor]
  split_ifs <;> [exact (hf _).isProbabilityMeasure_densityMeasure;
    exact (hf _).isProbabilityMeasure_densityMeasure;
    exact (hg _).isProbabilityMeasure_densityMeasure]

/-- Pre-change product law on `ℕ → 𝒳` with `T`-periodic density family `f`. -/
noncomputable def preChangeLaw {T : ℕ} [NeZero T] (μ : Measure 𝒳) (f : Fin T → 𝒳 → ℝ) :
    Measure (ℕ → 𝒳) :=
  Measure.infinitePi (fun n : ℕ ↦
    if n = 0 then densityMeasure μ (f 0) else densityMeasure μ (f (slotIdx T n)))
/-- Definitional unfolding of `preChangeLaw`. -/
theorem preChangeLaw_def {T : ℕ} [NeZero T] (μ : Measure 𝒳) (f : Fin T → 𝒳 → ℝ) :
    preChangeLaw μ f = Measure.infinitePi (fun n : ℕ ↦
      if n = 0 then densityMeasure μ (f 0) else densityMeasure μ (f (slotIdx T n))) := rfl

/-- Change-point product law on `ℕ → 𝒳` switching from `f` (`n < ν`) to `g` (`n ≥ ν`). -/
noncomputable def changePointLaw {T : ℕ} [NeZero T] (μ : Measure 𝒳) (f g : Fin T → 𝒳 → ℝ)
    (ν : ℕ) : Measure (ℕ → 𝒳) :=
  Measure.infinitePi (fun n : ℕ ↦
    if n = 0 then densityMeasure μ (f 0)
    else if n < ν then densityMeasure μ (f (slotIdx T n))
    else densityMeasure μ (g (slotIdx T n)))
/-- Definitional unfolding of `changePointLaw`. -/
theorem changePointLaw_def {T : ℕ} [NeZero T] (μ : Measure 𝒳) (f g : Fin T → 𝒳 → ℝ) (ν : ℕ) :
    changePointLaw μ f g ν = Measure.infinitePi (fun n : ℕ ↦
      if n = 0 then densityMeasure μ (f 0)
      else if n < ν then densityMeasure μ (f (slotIdx T n))
      else densityMeasure μ (g (slotIdx T n))) := rfl

/-- Every `preChangeLaw μ f` is a finite measure on `ℕ → 𝒳`. -/
instance instIsFiniteMeasurePreChangeLaw {T : ℕ} [NeZero T] (μ : Measure 𝒳) (f : Fin T → 𝒳 → ℝ) :
    IsFiniteMeasure (preChangeLaw μ f) := by
  classical
  change IsFiniteMeasure (Measure.infinitePi (preChangeFactor μ f))
  by_cases h : ∀ n, IsProbabilityMeasure (preChangeFactor μ f n)
  · let _ := h; infer_instance
  · rw [Measure.infinitePi, dite_eq_right h]; infer_instance

/-- Every `changePointLaw μ f g ν` is a finite measure on `ℕ → 𝒳`. -/
instance instIsFiniteMeasureChangePointLaw {T : ℕ} [NeZero T] (μ : Measure 𝒳)
    (f g : Fin T → 𝒳 → ℝ) (ν : ℕ) : IsFiniteMeasure (changePointLaw μ f g ν) := by
  classical
  change IsFiniteMeasure (Measure.infinitePi (changePointFactor μ f g ν))
  by_cases h : ∀ n, IsProbabilityMeasure (changePointFactor μ f g ν n)
  · let _ := h; infer_instance
  · rw [Measure.infinitePi, dite_eq_right h]; infer_instance

/-- When every slot of `f` is a density, `preChangeLaw μ f` is a probability measure. -/
theorem isProbabilityMeasure_preChangeLaw {T : ℕ} [NeZero T] {μ : Measure 𝒳} {f : Fin T → 𝒳 → ℝ}
    (hf : ∀ i, IsDensity μ (f i)) : IsProbabilityMeasure (preChangeLaw μ f) := by
  let _ := isProbabilityMeasure_preChangeFactor hf
  change IsProbabilityMeasure (Measure.infinitePi (preChangeFactor μ f)); infer_instance

/-- When every slot of `f, g` is a density, `changePointLaw μ f g ν` is a probability measure. -/
theorem isProbabilityMeasure_changePointLaw {T : ℕ} [NeZero T] {μ : Measure 𝒳}
    {f g : Fin T → 𝒳 → ℝ} (hf : ∀ i, IsDensity μ (f i)) (hg : ∀ i, IsDensity μ (g i)) (ν : ℕ) :
    IsProbabilityMeasure (changePointLaw μ f g ν) := by
  let _ := isProbabilityMeasure_changePointFactor hf hg ν
  change IsProbabilityMeasure (Measure.infinitePi (changePointFactor μ f g ν)); infer_instance

/-- Coordinate evaluations under `preChangeLaw μ f` form an i.p.i.d. process with law `f`. -/
theorem isIPIDWithLaw_preChangeLaw {T : ℕ} [NeZero T] {μ : Measure 𝒳} {f : Fin T → 𝒳 → ℝ}
    (hf : ∀ i, IsDensity μ (f i)) :
    IsIPIDWithLaw μ f (preChangeLaw μ f) (fun n ω ↦ ω n) := by
  let _ := isProbabilityMeasure_preChangeFactor hf
  change IsIPIDWithLaw μ f (Measure.infinitePi (preChangeFactor μ f)) (fun n ω ↦ ω n)
  refine ⟨(TauCeti.Probability.iIndepFun_eval_infinitePi _).precomp PNat.coe_injective,
    fun n hn ↦ ⟨hf _, ?_⟩⟩
  have hPn : preChangeFactor μ f n = densityMeasure μ (f (slotIdx T n)) :=
    ite_eq_right (by omega)
  rw [← hPn]; exact (measurePreserving_eval_infinitePi (preChangeFactor μ f) n).hasLaw

/-- Coordinate evaluations under `changePointLaw μ f g 1` form an i.p.i.d. process with law `g`. -/
theorem isIPIDWithLaw_changePointLaw_one {T : ℕ} [NeZero T] {μ : Measure 𝒳} {f g : Fin T → 𝒳 → ℝ}
    (hf : ∀ i, IsDensity μ (f i)) (hg : ∀ i, IsDensity μ (g i)) :
    IsIPIDWithLaw μ g (changePointLaw μ f g 1) (fun n ω ↦ ω n) := by
  let _ := isProbabilityMeasure_changePointFactor hf hg 1
  change IsIPIDWithLaw μ g (Measure.infinitePi (changePointFactor μ f g 1)) (fun n ω ↦ ω n)
  refine ⟨(TauCeti.Probability.iIndepFun_eval_infinitePi _).precomp PNat.coe_injective,
    fun n hn ↦ ⟨hg _, ?_⟩⟩
  have hPn : changePointFactor μ f g 1 n = densityMeasure μ (g (slotIdx T n)) := by
    dsimp [changePointFactor]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [← hPn]; exact (measurePreserving_eval_infinitePi (changePointFactor μ f g 1) n).hasLaw

/-- Pre-change prefix agreement: for `k < ν` and `MeasurableSet[obsFiltration 𝒳 k] A`,
`changePointLaw μ f g ν A = preChangeLaw μ f A`. -/
theorem changePointLaw_apply_of_obsFiltration {T : ℕ} [NeZero T] {μ : Measure 𝒳}
    {f g : Fin T → 𝒳 → ℝ} (hf : ∀ i, IsDensity μ (f i)) (hg : ∀ i, IsDensity μ (g i))
    {k ν : ℕ} (hkν : k < ν) {A : Set (ℕ → 𝒳)} (hA : MeasurableSet[obsFiltration 𝒳 k] A) :
    changePointLaw μ f g ν A = preChangeLaw μ f A := by
  obtain ⟨B, hB, rfl⟩ := measurableSet_obsFiltration_iff.mp hA
  let _ := isProbabilityMeasure_changePointFactor hf hg ν
  let _ := isProbabilityMeasure_preChangeFactor hf
  change Measure.infinitePi (changePointFactor μ f g ν) ((Finset.Icc 1 k).restrict ⁻¹' B) =
    Measure.infinitePi (preChangeFactor μ f) ((Finset.Icc 1 k).restrict ⁻¹' B)
  rw [← Measure.map_apply (Finset.measurable_restrict _) hB,
    ← Measure.map_apply (Finset.measurable_restrict _) hB,
    Measure.infinitePi_map_restrict, Measure.infinitePi_map_restrict]
  have hfun : (fun i : Finset.Icc 1 k ↦ changePointFactor μ f g ν i.1) =
      fun i : Finset.Icc 1 k ↦ preChangeFactor μ f i.1 := funext fun ⟨i, hi⟩ ↦ by
    obtain ⟨hi1, hik⟩ := Finset.mem_Icc.mp hi
    dsimp [changePointFactor, preChangeFactor]
    rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]
  rw [hfun]

/-- For `k < ν`, `changePointLaw μ f g₁ ν` and `changePointLaw μ f g₂ ν` agree on
`obsFiltration 𝒳 k`. -/
theorem changePointLaw_congr_of_obsFiltration {T : ℕ} [NeZero T] {μ : Measure 𝒳}
    {f g₁ g₂ : Fin T → 𝒳 → ℝ} (hf : ∀ i, IsDensity μ (f i)) (hg₁ : ∀ i, IsDensity μ (g₁ i))
    (hg₂ : ∀ i, IsDensity μ (g₂ i)) {k ν : ℕ} (hkν : k < ν) {A : Set (ℕ → 𝒳)}
    (hA : MeasurableSet[obsFiltration 𝒳 k] A) :
    changePointLaw μ f g₁ ν A = changePointLaw μ f g₂ ν A := by
  rw [changePointLaw_apply_of_obsFiltration hf hg₁ hkν hA,
    changePointLaw_apply_of_obsFiltration hf hg₂ hkν hA]

/-- Trimming `changePointLaw μ f g ν` and `preChangeLaw μ f` to `obsFiltration 𝒳 k` agrees for
`k < ν`. -/
theorem trim_changePointLaw_obsFiltration {T : ℕ} [NeZero T] {μ : Measure 𝒳}
    {f g : Fin T → 𝒳 → ℝ} (hf : ∀ i, IsDensity μ (f i)) (hg : ∀ i, IsDensity μ (g i))
    {k ν : ℕ} (hkν : k < ν) :
    (changePointLaw μ f g ν).trim ((obsFiltration 𝒳).le k) =
      (preChangeLaw μ f).trim ((obsFiltration 𝒳).le k) :=
  @Measure.ext _ (obsFiltration 𝒳 k) _ _ fun A hA ↦ by
    rw [trim_measurableSet_eq _ hA, trim_measurableSet_eq _ hA,
      changePointLaw_apply_of_obsFiltration hf hg hkν hA]

private lemma infinitePi_apply_eq_setLIntegral_obsFiltration {P Q : ℕ → Measure 𝒳}
    [∀ n, IsProbabilityMeasure (P n)] [∀ n, IsProbabilityMeasure (Q n)] {m : ℕ}
    {r : ℕ → 𝒳 → ℝ} (hr_meas : ∀ i ∈ Finset.Icc 1 m, Measurable (r i))
    (hr_nn : ∀ i ∈ Finset.Icc 1 m, ∀ x, 0 ≤ r i x)
    (hPQ : ∀ i ∈ Finset.Icc 1 m, P i = (Q i).withDensity (fun x ↦ ENNReal.ofReal (r i x)))
    {A : Set (ℕ → 𝒳)} (hA : MeasurableSet[obsFiltration 𝒳 m] A) :
    Measure.infinitePi P A = ∫⁻ ω in A,
      ENNReal.ofReal (∏ i ∈ Finset.Icc 1 m, r i (ω i)) ∂Measure.infinitePi Q := by
  set I := Finset.Icc 1 m
  obtain ⟨B, hB, rfl⟩ := measurableSet_obsFiltration_iff.mp hA
  let lr : I → 𝒳 → ℝ≥0∞ := fun i x ↦ ENNReal.ofReal (r i.1 x)
  have hlr_meas : ∀ i : I, Measurable (lr i) := fun ⟨i, hi⟩ ↦ (hr_meas i hi).ennreal_ofReal
  have hfac : (fun i : I ↦ P i.1) = fun i : I ↦ (Q i.1).withDensity (lr i) :=
    funext fun ⟨i, hi⟩ ↦ hPQ i hi
  let _ : ∀ i : I, SigmaFinite ((Q i.1).withDensity (lr i)) := fun ⟨i, hi⟩ ↦ by
    rw [← hPQ i hi]; infer_instance
  rw [← Measure.map_apply (Finset.measurable_restrict I) hB, Measure.infinitePi_map_restrict, hfac,
    TauCeti.pi_withDensity (fun i : I ↦ Q i.1) hlr_meas, withDensity_apply _ hB,
    ← Measure.infinitePi_map_restrict (μ := Q) (I := I),
    setLIntegral_map (f := fun y : I → 𝒳 ↦ ∏ i : I, lr i (y i)) hB (by fun_prop)
      (Finset.measurable_restrict I)]
  refine lintegral_congr fun ω ↦ ?_
  rw [ENNReal.ofReal_prod_of_nonneg (fun i hi ↦ hr_nn i hi (ω i)), ← Finset.prod_attach I]
  rfl

private lemma densityMeasure_eq_withDensity_div {μ : Measure 𝒳} {g f : 𝒳 → ℝ}
    (hg : IsPosDensity μ g) (hf : IsPosDensity μ f) :
    densityMeasure μ g =
      (densityMeasure μ f).withDensity (fun x ↦ ENNReal.ofReal (g x / f x)) := by
  have hm : Measurable (fun x ↦ ENNReal.ofReal (g x / f x)) := by
    have hg' := hg.measurable; have hf' := hf.measurable; fun_prop
  rw [densityMeasure_def, densityMeasure_def, ← withDensity_mul μ hf.measurable.ennreal_ofReal hm]
  congr 1; ext x; have hfp := hf.pos x
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul hfp.le, mul_div_cancel₀ _ hfp.ne']

/-- Finite-prefix likelihood-ratio change-of-measure formula from `preChangeLaw μ f` to
`changePointLaw μ f g ν` (`1 ≤ ν`) on any `obsFiltration 𝒳 m`-measurable event `A`. -/
theorem changePointLaw_apply_eq_setLIntegral_preChangeLaw {T : ℕ} [NeZero T] {μ : Measure 𝒳}
    {f g : Fin T → 𝒳 → ℝ} (hf : ∀ i, IsPosDensity μ (f i)) (hg : ∀ i, IsPosDensity μ (g i))
    {ν m : ℕ} (hν : 1 ≤ ν) {A : Set (ℕ → 𝒳)} (hA : MeasurableSet[obsFiltration 𝒳 m] A) :
    changePointLaw μ f g ν A = ∫⁻ ω in A,
      ENNReal.ofReal (∏ i ∈ Finset.Icc ν m, (g (slotIdx T i) (ω i) / f (slotIdx T i) (ω i)))
      ∂preChangeLaw μ f := by
  let _ := isProbabilityMeasure_changePointFactor (fun i ↦ (hf i).isDensity)
    (fun i ↦ (hg i).isDensity) ν
  let _ := isProbabilityMeasure_preChangeFactor (fun i ↦ (hf i).isDensity)
  let r : ℕ → 𝒳 → ℝ := fun i x ↦ if i < ν then 1 else g (slotIdx T i) x / f (slotIdx T i) x
  have hr_meas : ∀ i ∈ Finset.Icc 1 m, Measurable (r i) := fun i _ ↦ by
    by_cases hlt : i < ν
    · simp only [r, ite_eq_left hlt]; exact measurable_const
    · simp only [r, ite_eq_right hlt]
      have hg' := (hg (slotIdx T i)).measurable; have hf' := (hf (slotIdx T i)).measurable
      fun_prop
  have hr_nn : ∀ i ∈ Finset.Icc 1 m, ∀ x, 0 ≤ r i x := fun i _ x ↦ by
    dsimp only [r]
    split_ifs
    · exact zero_le_one
    · exact (div_pos ((hg _).pos x) ((hf _).pos x)).le
  have h1 := infinitePi_apply_eq_setLIntegral_obsFiltration (P := changePointFactor μ f g ν)
    (Q := preChangeFactor μ f) hr_meas hr_nn
    (fun i hi ↦ by
      have hi0 : i ≠ 0 := by have := (Finset.mem_Icc.mp hi).1; omega
      dsimp only [changePointFactor, preChangeFactor, r]
      rw [ite_eq_right hi0, ite_eq_right hi0]
      split_ifs
      · simp
      · exact densityMeasure_eq_withDensity_div (hg _) (hf _)) hA
  change Measure.infinitePi (changePointFactor μ f g ν) A = _
  rw [h1]; refine lintegral_congr fun ω ↦ congrArg ENNReal.ofReal ?_
  have hfilter : {i ∈ Finset.Icc 1 m | ¬ i < ν} = Finset.Icc ν m := by
    ext i; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  dsimp only [r]; rw [Finset.prod_ite, Finset.prod_const_one, one_mul, hfilter]

/-- Finite-prefix likelihood-ratio change-of-measure formula between two post-change laws `g₁, g₂`
at `ν = 1` on any `obsFiltration 𝒳 m`-measurable event `A`. -/
theorem changePointLaw_one_apply_eq_setLIntegral {T : ℕ} [NeZero T] {μ : Measure 𝒳}
    {f g₁ g₂ : Fin T → 𝒳 → ℝ} (hf : ∀ i, IsDensity μ (f i))
    (hg₁ : ∀ i, IsPosDensity μ (g₁ i)) (hg₂ : ∀ i, IsPosDensity μ (g₂ i)) {m : ℕ}
    {A : Set (ℕ → 𝒳)} (hA : MeasurableSet[obsFiltration 𝒳 m] A) :
    changePointLaw μ f g₁ 1 A = ∫⁻ ω in A,
      ENNReal.ofReal (∏ i ∈ Finset.Icc 1 m, (g₁ (slotIdx T i) (ω i) / g₂ (slotIdx T i) (ω i)))
      ∂changePointLaw μ f g₂ 1 := by
  let _ := isProbabilityMeasure_changePointFactor hf (fun i ↦ (hg₁ i).isDensity) 1
  let _ := isProbabilityMeasure_changePointFactor hf (fun i ↦ (hg₂ i).isDensity) 1
  exact infinitePi_apply_eq_setLIntegral_obsFiltration
    (P := changePointFactor μ f g₁ 1) (Q := changePointFactor μ f g₂ 1)
    (r := fun i x ↦ g₁ (slotIdx T i) x / g₂ (slotIdx T i) x)
    (fun i _ ↦ by
      have h1 := (hg₁ (slotIdx T i)).measurable; have h2 := (hg₂ (slotIdx T i)).measurable
      fun_prop)
    (fun _ _ x ↦ (div_pos ((hg₁ _).pos x) ((hg₂ _).pos x)).le)
    (fun i hi ↦ by
      have hi1 := (Finset.mem_Icc.mp hi).1
      dsimp only [changePointFactor]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
      exact densityMeasure_eq_withDensity_div (hg₁ _) (hg₂ _)) hA

end TrajectoryAndChangePointLaws

/-! ### Priors, joint Bayesian law, false alarm probability, and average detection delay -/

section BayesianPerformance

/-- Change-point prior probability mass function `π : ℕ → ℝ` supported on `{1, 2, …}`. -/
def IsChangePrior (π : ℕ → ℝ) : Prop :=
  π 0 = 0 ∧ (∀ n ≥ 1, 0 ≤ π n) ∧ HasSum (fun k : ℕ ↦ π (k + 1)) 1
/-- Definitional unfolding of `IsChangePrior`. -/
theorem isChangePrior_def (π : ℕ → ℝ) :
    IsChangePrior π = (π 0 = 0 ∧ (∀ n ≥ 1, 0 ≤ π n) ∧ HasSum (fun k : ℕ ↦ π (k + 1)) 1) := rfl
/-- Characterization of `IsChangePrior`. -/
@[simp, grind =]
theorem isChangePrior_iff {π : ℕ → ℝ} :
    IsChangePrior π ↔ π 0 = 0 ∧ (∀ n ≥ 1, 0 ≤ π n) ∧ HasSum (fun k : ℕ ↦ π (k + 1)) 1 := Iff.rfl
/-- Zero mass at `0` for a change-point prior. -/
theorem IsChangePrior.zero_eq {π : ℕ → ℝ} (hπ : IsChangePrior π) : π 0 = 0 := hπ.1
/-- Nonnegativity of `π n` for `n ≥ 1`. -/
theorem IsChangePrior.nonneg {π : ℕ → ℝ} (hπ : IsChangePrior π) {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ π n := hπ.2.1 n hn
/-- Nonnegativity of `π n` for every `n : ℕ`. -/
theorem IsChangePrior.nonneg_all {π : ℕ → ℝ} (hπ : IsChangePrior π) (n : ℕ) : 0 ≤ π n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hπ.zero_eq]
  · exact hπ.nonneg hn
/-- Unit-sum normalization `HasSum (fun k ↦ π (k + 1)) 1` of a change-point prior. -/
theorem IsChangePrior.hasSum {π : ℕ → ℝ} (hπ : IsChangePrior π) :
    HasSum (fun k : ℕ ↦ π (k + 1)) 1 := hπ.2.2
/-- Summability of `π : ℕ → ℝ` for a change-point prior. -/
theorem IsChangePrior.summable {π : ℕ → ℝ} (hπ : IsChangePrior π) : Summable π :=
  (summable_nat_add_iff 1).mp hπ.hasSum.summable

/-- Upper tail probability `Π_n = ∑_{k = 0}^∞ π (n + 1 + k) = P(ν > n)` of a prior `π`. -/
noncomputable def priorTail (π : ℕ → ℝ) (n : ℕ) : ℝ := ∑' k : ℕ, π (n + 1 + k)
/-- Definitional unfolding of `priorTail`. -/
theorem priorTail_def (π : ℕ → ℝ) (n : ℕ) : priorTail π n = ∑' k : ℕ, π (n + 1 + k) := rfl
/-- At `n = 0`, `priorTail π 0 = 1` for any `IsChangePrior π`. -/
theorem priorTail_zero {π : ℕ → ℝ} (hπ : IsChangePrior π) : priorTail π 0 = 1 := by
  rw [priorTail_def]; simpa only [zero_add, Nat.add_comm 1] using hπ.hasSum.tsum_eq
/-- Nonnegativity of `priorTail π n` for a change-point prior `π`. -/
theorem priorTail_nonneg {π : ℕ → ℝ} (hπ : IsChangePrior π) (n : ℕ) : 0 ≤ priorTail π n :=
  tsum_nonneg fun _ ↦ hπ.nonneg (by omega)

/-- One-step difference `priorTail π n - priorTail π (n + 1) = π (n + 1)` for `IsChangePrior π`. -/
theorem priorTail_sub_succ {π : ℕ → ℝ} (hπ : IsChangePrior π) (n : ℕ) :
    priorTail π n - priorTail π (n + 1) = π (n + 1) := by
  have hsum : Summable (fun k : ℕ ↦ π (n + 1 + k)) :=
    hπ.summable.comp_injective fun _ _ hab ↦ by omega
  have hstep : priorTail π n = π (n + 1) + priorTail π (n + 1) := by
    rw [priorTail_def, priorTail_def, hsum.tsum_eq_zero_add, Nat.add_zero]
    congr 1; exact tsum_congr fun _ ↦ by ring_nf
  linarith

/-- Geometric change-point prior `P(ν = n) = (1 - ρ) ^ (n - 1) * ρ` (`n ≥ 1`), `0` at `n = 0`. -/
def geomPrior (ρ : ℝ) (n : ℕ) : ℝ := if n = 0 then 0 else (1 - ρ) ^ (n - 1) * ρ
/-- Definitional unfolding of `geomPrior`. -/
theorem geomPrior_def (ρ : ℝ) (n : ℕ) :
    geomPrior ρ n = if n = 0 then 0 else (1 - ρ) ^ (n - 1) * ρ := rfl
/-- At `n = 0`, `geomPrior ρ 0 = 0`. -/
@[simp, grind =]
theorem geomPrior_zero (ρ : ℝ) : geomPrior ρ 0 = 0 := rfl
/-- At `n = k + 1`, `geomPrior ρ (k + 1) = (1 - ρ) ^ k * ρ`. -/
@[simp, grind =]
theorem geomPrior_succ (ρ : ℝ) (k : ℕ) : geomPrior ρ (k + 1) = (1 - ρ) ^ k * ρ := rfl

/-- For `0 < ρ < 1`, `geomPrior ρ` is a valid change-point prior. -/
theorem isChangePrior_geomPrior {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    IsChangePrior (geomPrior ρ) := by
  refine ⟨rfl, fun n hn ↦ ?_, ?_⟩
  · rw [geomPrior_def, ite_eq_right (by omega)]
    exact mul_nonneg (pow_nonneg (by linarith) _) hρ₀.le
  · simp only [geomPrior_succ]
    convert (hasSum_geometric_of_lt_one (r := 1 - ρ) (by linarith) (by linarith)).mul_right ρ
      using 1
    field_simp [hρ₀.ne']; ring

/-- Closed-form geometric tail `priorTail (geomPrior ρ) n = (1 - ρ) ^ n` for `0 < ρ < 1`. -/
@[simp]
theorem priorTail_geomPrior {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (n : ℕ) :
    priorTail (geomPrior ρ) n = (1 - ρ) ^ n := by
  have h1 : (fun k : ℕ ↦ geomPrior ρ (n + 1 + k)) =
      fun k : ℕ ↦ (1 - ρ) ^ n * ((1 - ρ) ^ k * ρ) := funext fun k ↦ by
    have hsub : n + 1 + k - 1 = n + k := by omega
    rw [geomPrior_def, ite_eq_right (by omega), hsub, pow_add, mul_assoc]
  have hsum : ∑' k : ℕ, (1 - ρ) ^ k * ρ = 1 := by
    simpa only [geomPrior_succ] using (isChangePrior_geomPrior hρ₀ hρ₁).hasSum.tsum_eq
  rw [priorTail_def, h1, tsum_mul_left, hsum, mul_one]

/-- Pointwise bridge from `geomPrior` to `ProbabilityTheory.geometricMeasure`. -/
theorem geomPrior_succ_eq_geometricMeasure_real (p : unitInterval) (hp : p ≠ 0) (k : ℕ) :
    geomPrior (p : ℝ) (k + 1) = (geometricMeasure p).real {k} :=
  (geometricMeasure_real_singleton hp k).symm

/-- Measure-level bridge from `ProbabilityTheory.geometricMeasure` via pushforward by `(· + 1)`. -/
theorem map_succ_geometricMeasure_eq_sum_geomPrior (p : unitInterval) (hp : p ≠ 0) :
    (geometricMeasure p).map (· + 1) = Measure.sum (fun k : ℕ ↦
      ENNReal.ofReal (geomPrior (p : ℝ) (k + 1)) • Measure.dirac (k + 1)) := by
  rw [geometricMeasure_eq hp, Measure.map_sum (by fun_prop)]
  congr 1; funext k
  rw [Measure.map_smul, Measure.map_dirac' (by fun_prop), geomPrior_succ]; fun_prop

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- Marginal Bayesian trajectory law `∑_{k = 0}^∞ π_{k + 1} P_{k + 1}^G` on `ℕ → 𝒳`. -/
noncomputable def avgChangePointLaw {T : ℕ} [NeZero T] (μ : Measure 𝒳) (f g : Fin T → 𝒳 → ℝ)
    (π : ℕ → ℝ) : Measure (ℕ → 𝒳) :=
  Measure.sum (fun k : ℕ ↦ ENNReal.ofReal (π (k + 1)) • changePointLaw μ f g (k + 1))
/-- Definitional unfolding of `avgChangePointLaw`. -/
theorem avgChangePointLaw_def {T : ℕ} [NeZero T] (μ : Measure 𝒳) (f g : Fin T → 𝒳 → ℝ)
    (π : ℕ → ℝ) :
    avgChangePointLaw μ f g π =
      Measure.sum (fun k : ℕ ↦ ENNReal.ofReal (π (k + 1)) • changePointLaw μ f g (k + 1)) := rfl

/-- Joint Bayesian law on `ℕ × (ℕ → 𝒳)` coupling `ν = k + 1` and `changePointLaw μ f g (k + 1)`. -/
noncomputable def jointChangePointLaw {T : ℕ} [NeZero T] (μ : Measure 𝒳) (f g : Fin T → 𝒳 → ℝ)
    (π : ℕ → ℝ) : Measure (ℕ × (ℕ → 𝒳)) :=
  Measure.sum (fun k : ℕ ↦
    ENNReal.ofReal (π (k + 1)) • (Measure.dirac (k + 1)).prod (changePointLaw μ f g (k + 1)))
/-- Definitional unfolding of `jointChangePointLaw`. -/
theorem jointChangePointLaw_def {T : ℕ} [NeZero T] (μ : Measure 𝒳) (f g : Fin T → 𝒳 → ℝ)
    (π : ℕ → ℝ) :
    jointChangePointLaw μ f g π = Measure.sum (fun k : ℕ ↦ ENNReal.ofReal (π (k + 1)) •
      (Measure.dirac (k + 1)).prod (changePointLaw μ f g (k + 1))) := rfl

/-- The second marginal of `jointChangePointLaw μ f g π` is `avgChangePointLaw μ f g π`. -/
theorem snd_jointChangePointLaw_eq_avgChangePointLaw {T : ℕ} [NeZero T] (μ : Measure 𝒳)
    (f g : Fin T → 𝒳 → ℝ) (π : ℕ → ℝ) :
    (jointChangePointLaw μ f g π).snd = avgChangePointLaw μ f g π := by
  rw [jointChangePointLaw_def, avgChangePointLaw_def, Measure.snd_sum]
  congr 1; funext k
  rw [Measure.snd, Measure.map_smul, ← Measure.snd, Measure.snd_prod]; fun_prop

/-- Under `IsChangePrior π` and densities `f, g`, `jointChangePointLaw` is a probability law. -/
theorem isProbabilityMeasure_jointChangePointLaw {T : ℕ} [NeZero T] {μ : Measure 𝒳}
    {f g : Fin T → 𝒳 → ℝ} {π : ℕ → ℝ} (hπ : IsChangePrior π) (hf : ∀ i, IsDensity μ (f i))
    (hg : ∀ i, IsDensity μ (g i)) :
    IsProbabilityMeasure (jointChangePointLaw μ f g π) := by
  constructor
  rw [jointChangePointLaw_def, Measure.sum_apply_of_countable]
  have hterm : ∀ k : ℕ, (ENNReal.ofReal (π (k + 1)) •
      (Measure.dirac (k + 1)).prod (changePointLaw μ f g (k + 1))) Set.univ =
      ENNReal.ofReal (π (k + 1)) := fun k ↦ by
    let _ := isProbabilityMeasure_changePointLaw hf hg (k + 1); simp
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ hπ.nonneg (by omega)) hπ.hasSum.summable,
    hπ.hasSum.tsum_eq, ENNReal.ofReal_one]

/-- Under `IsChangePrior π` and slot densities `f, g`, `avgChangePointLaw` is a probability law. -/
theorem isProbabilityMeasure_avgChangePointLaw {T : ℕ} [NeZero T] {μ : Measure 𝒳}
    {f g : Fin T → 𝒳 → ℝ} {π : ℕ → ℝ} (hπ : IsChangePrior π) (hf : ∀ i, IsDensity μ (f i))
    (hg : ∀ i, IsDensity μ (g i)) :
    IsProbabilityMeasure (avgChangePointLaw μ f g π) := by
  let _ := isProbabilityMeasure_jointChangePointLaw hπ hf hg
  rw [← snd_jointChangePointLaw_eq_avgChangePointLaw]; infer_instance

/-- Bayesian false alarm probability `P^{π, G}(τ < ν)` under `jointChangePointLaw μ f g π`. -/
noncomputable def falseAlarmProbWith {T : ℕ} [NeZero T] (μ : Measure 𝒳) (f g : Fin T → 𝒳 → ℝ)
    (π : ℕ → ℝ) (τ : (ℕ → 𝒳) → ℕ∞) : ℝ≥0∞ :=
  jointChangePointLaw μ f g π {p | τ p.2 < (p.1 : ℕ∞)}
/-- Definitional unfolding of `falseAlarmProbWith`. -/
theorem falseAlarmProbWith_def {T : ℕ} [NeZero T] (μ : Measure 𝒳) (f g : Fin T → 𝒳 → ℝ)
    (π : ℕ → ℝ) (τ : (ℕ → 𝒳) → ℕ∞) :
    falseAlarmProbWith μ f g π τ = jointChangePointLaw μ f g π {p | τ p.2 < (p.1 : ℕ∞)} := rfl

/-- Post-change-independent Bayesian false alarm probability `P^π(τ < ν)` via `preChangeLaw`. -/
noncomputable def falseAlarmProb {T : ℕ} [NeZero T] (μ : Measure 𝒳) (f : Fin T → 𝒳 → ℝ)
    (π : ℕ → ℝ) (τ : (ℕ → 𝒳) → ℕ∞) : ℝ≥0∞ :=
  ∑' k : ℕ, ENNReal.ofReal (π (k + 1)) * preChangeLaw μ f {ω | τ ω < ((k + 1 : ℕ) : ℕ∞)}
/-- Definitional unfolding of `falseAlarmProb`. -/
theorem falseAlarmProb_def {T : ℕ} [NeZero T] (μ : Measure 𝒳) (f : Fin T → 𝒳 → ℝ)
    (π : ℕ → ℝ) (τ : (ℕ → 𝒳) → ℕ∞) :
    falseAlarmProb μ f π τ =
      ∑' k : ℕ, ENNReal.ofReal (π (k + 1)) * preChangeLaw μ f {ω | τ ω < ((k + 1 : ℕ) : ℕ∞)} := rfl

private lemma lt_natCast_succ_iff_le_natCast {z : ℕ∞} {k : ℕ} :
    z < ((k + 1 : ℕ) : ℕ∞) ↔ z ≤ (k : ℕ∞) := by
  cases z with
  | top => simp
  | coe n => norm_cast; omega

private lemma measurableSet_lt_succ_obsFiltration {τ : (ℕ → 𝒳) → ℕ∞}
    (hτ : IsObsStoppingTime τ) (k : ℕ) :
    MeasurableSet[obsFiltration 𝒳 k] {ω | τ ω < ((k + 1 : ℕ) : ℕ∞)} := by
  have heq : {ω | τ ω < ((k + 1 : ℕ) : ℕ∞)} = {ω | τ ω ≤ (k : ℕ∞)} :=
    Set.ext fun _ ↦ lt_natCast_succ_iff_le_natCast
  rw [heq]; exact hτ.isStoppingTime k

private lemma measurableSet_joint_falseAlarm {τ : (ℕ → 𝒳) → ℕ∞} (hτ : IsObsStoppingTime τ) :
    MeasurableSet {p : ℕ × (ℕ → 𝒳) | τ p.2 < (p.1 : ℕ∞)} := by
  have hunion : {p : ℕ × (ℕ → 𝒳) | τ p.2 < (p.1 : ℕ∞)} =
      ⋃ m : ℕ, ({m} : Set ℕ) ×ˢ {ω : ℕ → 𝒳 | τ ω < (m : ℕ∞)} := by ext ⟨m, ω⟩; simp
  rw [hunion]
  refine MeasurableSet.iUnion fun m ↦ (measurableSet_singleton m).prod ?_
  rcases m with _ | k
  · simp
  · exact ((obsFiltration 𝒳).le k) _ (measurableSet_lt_succ_obsFiltration hτ k)

/-- Independence of the Bayesian false alarm probability from the post-change density family `g`. -/
theorem falseAlarmProbWith_eq_falseAlarmProb {T : ℕ} [NeZero T] {μ : Measure 𝒳}
    {f g : Fin T → 𝒳 → ℝ} {π : ℕ → ℝ} {τ : (ℕ → 𝒳) → ℕ∞} (hτ : IsObsStoppingTime τ)
    (hf : ∀ i, IsDensity μ (f i)) (hg : ∀ i, IsDensity μ (g i)) :
    falseAlarmProbWith μ f g π τ = falseAlarmProb μ f π τ := by
  have hs := measurableSet_joint_falseAlarm hτ
  rw [falseAlarmProbWith_def, falseAlarmProb_def, jointChangePointLaw_def,
    Measure.sum_apply_of_countable]
  congr with k
  rw [smul_apply, smul_eq_mul, Measure.dirac_prod, Measure.map_apply (by fun_prop) hs]
  congr 1
  exact changePointLaw_apply_of_obsFiltration hf hg (Nat.lt_succ_self k)
    (measurableSet_lt_succ_obsFiltration hτ k)

/-- False-alarm constraint class `𝐂_α` of observation stopping times with `P^π(τ < ν) ≤ α`. -/
def falseAlarmClass {T : ℕ} [NeZero T] (μ : Measure 𝒳) (f : Fin T → 𝒳 → ℝ) (π : ℕ → ℝ)
    (α : ℝ) : Set ((ℕ → 𝒳) → ℕ∞) :=
  {τ | IsObsStoppingTime τ ∧ falseAlarmProb μ f π τ ≤ ENNReal.ofReal α}
/-- Definitional unfolding of `falseAlarmClass`. -/
theorem falseAlarmClass_def {T : ℕ} [NeZero T] (μ : Measure 𝒳) (f : Fin T → 𝒳 → ℝ) (π : ℕ → ℝ)
    (α : ℝ) :
    falseAlarmClass μ f π α =
      {τ | IsObsStoppingTime τ ∧ falseAlarmProb μ f π τ ≤ ENNReal.ofReal α} := rfl
/-- Membership characterization for `falseAlarmClass`. -/
@[simp, grind =]
theorem mem_falseAlarmClass_iff {T : ℕ} [NeZero T] {μ : Measure 𝒳} {f : Fin T → 𝒳 → ℝ}
    {π : ℕ → ℝ} {α : ℝ} {τ : (ℕ → 𝒳) → ℕ∞} :
    τ ∈ falseAlarmClass μ f π α ↔
      IsObsStoppingTime τ ∧ falseAlarmProb μ f π τ ≤ ENNReal.ofReal α := Iff.rfl

/-- Unconditional Bayesian average detection delay `E^{π, G}[(τ - ν)⁺]`. -/
noncomputable def avgDetectionDelay {T : ℕ} [NeZero T] (μ : Measure 𝒳) (f g : Fin T → 𝒳 → ℝ)
    (π : ℕ → ℝ) (τ : (ℕ → 𝒳) → ℕ∞) : ℝ≥0∞ :=
  ∫⁻ p, (τ p.2 - (p.1 : ℕ∞)).toENNReal ∂jointChangePointLaw μ f g π
/-- Definitional unfolding of `avgDetectionDelay`. -/
theorem avgDetectionDelay_def {T : ℕ} [NeZero T] (μ : Measure 𝒳) (f g : Fin T → 𝒳 → ℝ)
    (π : ℕ → ℝ) (τ : (ℕ → 𝒳) → ℕ∞) :
    avgDetectionDelay μ f g π τ =
      ∫⁻ p, (τ p.2 - (p.1 : ℕ∞)).toENNReal ∂jointChangePointLaw μ f g π := rfl

/-- Series decomposition of `avgDetectionDelay` across change-point realizations `ν = k + 1`. -/
theorem avgDetectionDelay_eq_tsum {T : ℕ} [NeZero T] (μ : Measure 𝒳) (f g : Fin T → 𝒳 → ℝ)
    (π : ℕ → ℝ) (τ : (ℕ → 𝒳) → ℕ∞) :
    avgDetectionDelay μ f g π τ = ∑' k : ℕ, ENNReal.ofReal (π (k + 1)) *
      ∫⁻ ω, (τ ω - ((k + 1 : ℕ) : ℕ∞)).toENNReal ∂changePointLaw μ f g (k + 1) := by
  rw [avgDetectionDelay_def, jointChangePointLaw_def, lintegral_sum_measure]
  congr with k
  rw [lintegral_smul_measure, smul_eq_mul, Measure.dirac_prod,
    (measurableEmbedding_prodMk_left (k + 1)).lintegral_map]

/-- Conditional Bayesian detection delay `avgDetectionDelay / P^{π, G}(ν ≤ τ)`. -/
noncomputable def condDetectionDelay {T : ℕ} [NeZero T] (μ : Measure 𝒳) (f g : Fin T → 𝒳 → ℝ)
    (π : ℕ → ℝ) (τ : (ℕ → 𝒳) → ℕ∞) : ℝ≥0∞ :=
  avgDetectionDelay μ f g π τ / jointChangePointLaw μ f g π {p | (p.1 : ℕ∞) ≤ τ p.2}
/-- Definitional unfolding of `condDetectionDelay`. -/
theorem condDetectionDelay_def {T : ℕ} [NeZero T] (μ : Measure 𝒳) (f g : Fin T → 𝒳 → ℝ)
    (π : ℕ → ℝ) (τ : (ℕ → 𝒳) → ℕ∞) :
    condDetectionDelay μ f g π τ =
      avgDetectionDelay μ f g π τ / jointChangePointLaw μ f g π {p | (p.1 : ℕ∞) ≤ τ p.2} := rfl

/-- Under `IsChangePrior π`, `IsObsStoppingTime τ`, and densities `f, g`,
`P^{π, G}(ν ≤ τ) = 1 - falseAlarmProb μ f π τ`. -/
theorem jointChangePointLaw_ge_eq_one_sub_falseAlarmProb {T : ℕ} [NeZero T] {μ : Measure 𝒳}
    {f g : Fin T → 𝒳 → ℝ} {π : ℕ → ℝ} {τ : (ℕ → 𝒳) → ℕ∞} (hπ : IsChangePrior π)
    (hτ : IsObsStoppingTime τ) (hf : ∀ i, IsDensity μ (f i)) (hg : ∀ i, IsDensity μ (g i)) :
    jointChangePointLaw μ f g π {p | (p.1 : ℕ∞) ≤ τ p.2} = 1 - falseAlarmProb μ f π τ := by
  let _ := isProbabilityMeasure_jointChangePointLaw hπ hf hg
  have hcompl : {p : ℕ × (ℕ → 𝒳) | (p.1 : ℕ∞) ≤ τ p.2} =
      {p : ℕ × (ℕ → 𝒳) | τ p.2 < (p.1 : ℕ∞)}ᶜ := by ext p; simp
  rw [hcompl, prob_compl_eq_one_sub (measurableSet_joint_falseAlarm hτ),
    ← falseAlarmProbWith_def, falseAlarmProbWith_eq_falseAlarmProb hτ hf hg]

end BayesianPerformance

end Papers.arxiv_2303_02826
