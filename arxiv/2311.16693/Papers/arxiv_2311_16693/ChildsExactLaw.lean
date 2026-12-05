module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashlyn Maria Mathai, Mahesh Kumar, "Optimal
   variable acceptance sampling plan for exponential distribution using Bayesian estimate under
   Type I hybrid censoring", arXiv:2311.16693, https://arxiv.org/abs/2311.16693v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_16693.ChildsExactMoments
public import Papers.arxiv_2311_16693.HybridCensoring

import TauCeti.Probability.Density
import TauCeti.Probability.Independence.InfinitePi

/-!
# Exact Conditional Distribution of the Hybrid-Censored Exponential MLE

First-principles proof of the Childs et al. (2003) exact conditional probability density function,
mean, second raw moment, and variance for the conditional maximum likelihood estimator of an
exponential mean under Type-I hybrid censoring, from Section 3.1 (Eqs. (16)--(18)) of
`main.tex` (`arXiv:2311.16693v1`).

## Main declarations

* `Papers.arxiv_2311_16693.hybridObsEvent` — event `{x | 1 ≤ hybridFailureCount γ T x}` (`D ≥ 1`),
  with
  `_def`, `@[simp, grind =] mem_hybridObsEvent_iff`, measurability, and product-measure
  probability `Papers.arxiv_2311_16693.measure_hybridObsEvent_eq`,
  `Papers.arxiv_2311_16693.measureReal_hybridObsEvent_eq`, and positivity when `0 < T`.
* `Papers.arxiv_2311_16693.charFun_map_restrict_hybridObsEvent` and
  `Papers.arxiv_2311_16693.charFun_map_restrict_hybridObsEvent_add_childsNegMeasure` — exact
  characteristic-function identity derived from the i.i.d. exponential product measure by Fubini's
  theorem, binomial expansion, and order-statistic chamber decomposition.
* `Papers.arxiv_2311_16693.map_restrict_hybridObsEvent_add_childsNegMeasure` — unnormalized
  measure
  identity via `Measure.ext_of_charFun`.
* `Papers.arxiv_2311_16693.childsMleUnnormPDF_nonneg_ae`,
  `Papers.arxiv_2311_16693.childsMleUnnormPDF_nonneg`, and
  `Papers.arxiv_2311_16693.childsMlePDF_nonneg` —
  pointwise nonnegativity everywhere on `ℝ` deduced from the measure identity and left-continuity.
* `Papers.arxiv_2311_16693.cond_map_hybridExpCondMLE_eq_withDensity_pi` and
  `Papers.arxiv_2311_16693.cond_map_hybridExpCondMLE_eq_withDensity` — exact conditional law as
  `volume.withDensity (ENNReal.ofReal ∘ childsMlePDF n γ T θ)` on both the canonical product space
  and arbitrary i.i.d. exponential probability spaces.
* `Papers.arxiv_2311_16693.cond_hasPDF_hybridExpCondMLE` and
  `Papers.arxiv_2311_16693.cond_pdf_hybridExpCondMLE_eq` — `HasPDF` and almost-everywhere density
  equality matching Equation (16).
* `Papers.arxiv_2311_16693.cond_integral_hybridExpCondMLE_eq_childsMleMean`,
  `Papers.arxiv_2311_16693.cond_integral_sq_hybridExpCondMLE_eq_childsMleSecondMoment`,
  `Papers.arxiv_2311_16693.cond_variance_hybridExpCondMLE_eq_childsMleVar`,
  `Papers.arxiv_2311_16693.childsMleVar_nonneg`, and `Papers.arxiv_2311_16693.childsMleVar_pos`
  — exact
  conditional first moment (Eq. (17)), second raw moment (Eq. (18)), and strictly positive
  conditional variance.

## Source correspondence

From `main.tex` (Section 3.1, Eqs. (16)--(18), lines 196--241):
* `\label{eq16}` (lines 199--215): `Papers.arxiv_2311_16693.hybridObsEvent`,
  `Papers.arxiv_2311_16693.measure_hybridObsEvent_eq`,
  `Papers.arxiv_2311_16693.charFun_map_restrict_hybridObsEvent`,
  `Papers.arxiv_2311_16693.childsMlePDF_nonneg`,
  `Papers.arxiv_2311_16693.cond_map_hybridExpCondMLE_eq_withDensity`,
  `Papers.arxiv_2311_16693.cond_hasPDF_hybridExpCondMLE`,
  `Papers.arxiv_2311_16693.cond_pdf_hybridExpCondMLE_eq`.
* `\label{eq17}` (lines 217--227):
  `Papers.arxiv_2311_16693.cond_integral_hybridExpCondMLE_eq_childsMleMean`.
* `\label{eq18}` (lines 229--240):
  `Papers.arxiv_2311_16693.cond_integral_sq_hybridExpCondMLE_eq_childsMleSecondMoment`,
  `Papers.arxiv_2311_16693.cond_variance_hybridExpCondMLE_eq_childsMleVar`,
  `Papers.arxiv_2311_16693.childsMleVar_pos`.

## Formalization Notes

None beyond the Section 3.1 (`lines 200, 212`) typographical discrepancies documented and repaired
in `Papers/arxiv_2311_16693/ChildsExactMoments.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_16693

open MeasureTheory ProbabilityTheory Real Set Finset
open scoped ENNReal Topology

/-! ### Observation Event and Product-Measure Probability -/

section HybridObsEvent

/-- Event that at least one failure is observed under Type-I hybrid censoring (`D ≥ 1`). -/
def hybridObsEvent (n γ : ℕ) (T : ℝ) : Set (Fin n → ℝ) :=
  {x | 1 ≤ hybridFailureCount γ T x}

/-- Definitional expansion of `hybridObsEvent`. -/
theorem hybridObsEvent_def (n γ : ℕ) (T : ℝ) :
    hybridObsEvent n γ T = {x | 1 ≤ hybridFailureCount γ T x} := by rfl

/-- Membership characterization of `hybridObsEvent`. -/
@[simp, grind =]
theorem mem_hybridObsEvent_iff {n γ : ℕ} {T : ℝ} {x : Fin n → ℝ} :
    x ∈ hybridObsEvent n γ T ↔ 1 ≤ hybridFailureCount γ T x := by rfl

/-- `hybridObsEvent n γ T` is a measurable subset of `Fin n → ℝ`. -/
theorem measurableSet_hybridObsEvent (n γ : ℕ) (T : ℝ) :
    MeasurableSet (hybridObsEvent n γ T) :=
  (measurable_hybridFailureCount γ T) measurableSet_Ici

private lemma compl_hybridObsEvent_eq {n γ : ℕ} (hγ₁ : 1 ≤ γ) (T : ℝ) :
    (hybridObsEvent n γ T)ᶜ = Set.univ.pi (fun _ : Fin n ↦ Set.Ioi T) := by
  ext x
  simp only [Set.mem_compl_iff, mem_hybridObsEvent_iff, not_le, Nat.lt_one_iff,
    hybridFailureCount_def, Set.mem_univ_pi, Set.mem_Ioi]
  have hmin : min γ #{i : Fin n | x i ≤ T} = 0 ↔ #{i : Fin n | x i ≤ T} = 0 := by omega
  rw [hmin, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp only [Finset.mem_univ, true_implies, not_le]

/-- Under `n` i.i.d. exponential lifetimes of mean `θ > 0` and `1 ≤ γ`, the observation event
`D ≥ 1` has probability `ENNReal.ofReal (1 - Real.exp (-T / θ) ^ n)` for `0 ≤ T`. -/
theorem measure_hybridObsEvent_eq {n γ : ℕ} (hγ₁ : 1 ≤ γ) {T θ : ℝ} (hT : 0 ≤ T)
    (hθ : 0 < θ) :
    (Measure.pi fun _ : Fin n ↦ expMeasure θ⁻¹) (hybridObsEvent n γ T) =
      ENNReal.ofReal (1 - Real.exp (-T / θ) ^ n) := by
  have hr : 0 < θ⁻¹ := inv_pos.mpr hθ
  have _ := isProbabilityMeasure_expMeasure hr
  have hcompl : (Measure.pi fun _ : Fin n ↦ expMeasure θ⁻¹) (hybridObsEvent n γ T)ᶜ =
      ENNReal.ofReal (Real.exp (-T / θ) ^ n) := by
    rw [compl_hybridObsEvent_eq hγ₁ T, Measure.pi_pi]
    simp only [TauCeti.Probability.measure_Ioi_expMeasure hr T, ite_eq_left hT,
      Finset.prod_const, Finset.card_fin, ← ENNReal.ofReal_pow (Real.exp_pos _).le]
    rw [show -(θ⁻¹ * T) = -T / θ by ring]
  have hc := measure_compl (measurableSet_hybridObsEvent n γ T).compl
    (measure_ne_top (Measure.pi fun _ : Fin n ↦ expMeasure θ⁻¹) _)
  rw [compl_compl, measure_univ, hcompl, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (pow_nonneg (Real.exp_pos _).le n)] at hc
  exact hc

/-- Real-valued probability `1 - Real.exp (-T / θ) ^ n` of `hybridObsEvent n γ T`. -/
theorem measureReal_hybridObsEvent_eq {n γ : ℕ} (hγ₁ : 1 ≤ γ) {T θ : ℝ} (hT : 0 ≤ T)
    (hθ : 0 < θ) :
    (Measure.pi fun _ : Fin n ↦ expMeasure θ⁻¹).real (hybridObsEvent n γ T) =
      1 - Real.exp (-T / θ) ^ n := by
  have hle : Real.exp (-T / θ) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hT) hθ.le)
  have hpow : Real.exp (-T / θ) ^ n ≤ 1 := pow_le_one₀ (Real.exp_pos _).le hle
  rw [measureReal_def, measure_hybridObsEvent_eq hγ₁ hT hθ,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hpow)]

/-- When `1 ≤ γ ≤ n`, `0 < T`, and `0 < θ`, `hybridObsEvent n γ T` has strictly positive real
probability. -/
theorem measureReal_hybridObsEvent_pos {n γ : ℕ} (hγ₁ : 1 ≤ γ) (hγn : γ ≤ n) {T θ : ℝ}
    (hT : 0 < T) (hθ : 0 < θ) :
    0 < (Measure.pi fun _ : Fin n ↦ expMeasure θ⁻¹).real (hybridObsEvent n γ T) := by
  rw [measureReal_hybridObsEvent_eq hγ₁ hT.le hθ]
  have hexp : Real.exp (-T / θ) < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr hT) hθ)
  exact sub_pos.mpr (pow_lt_one₀ (Real.exp_pos _).le hexp (by omega))

/-- When `1 ≤ γ ≤ n`, `0 < T`, and `0 < θ`, `hybridObsEvent n γ T` has nonzero measure. -/
theorem measure_hybridObsEvent_ne_zero {n γ : ℕ} (hγ₁ : 1 ≤ γ) (hγn : γ ≤ n) {T θ : ℝ}
    (hT : 0 < T) (hθ : 0 < θ) :
    (Measure.pi fun _ : Fin n ↦ expMeasure θ⁻¹) (hybridObsEvent n γ T) ≠ 0 := by
  have hpos := measureReal_hybridObsEvent_pos hγ₁ hγn hT hθ
  intro h0
  rw [measureReal_def, h0, ENNReal.toReal_zero] at hpos
  exact lt_irrefl _ hpos

end HybridObsEvent

/-! ### Characteristic Function Calculation via Fubini and Order-Statistic Chambers -/

section CharacteristicFunction

private lemma integrable_cexp_condMLE (n γ : ℕ) (T : ℝ) {θ : ℝ} (hθ : 0 < θ) (t : ℝ) :
    Integrable (fun x : Fin n → ℝ ↦
        Complex.exp (Complex.I * (t : ℂ) * (hybridExpCondMLE γ T x : ℂ)))
      (Measure.pi fun _ : Fin n ↦ expMeasure θ⁻¹) := by
  have _ := isProbabilityMeasure_expMeasure (inv_pos.mpr hθ)
  refine Integrable.of_bound ?_ 1 (ae_of_all _ fun x ↦ ?_)
  · exact (((Complex.continuous_ofReal.measurable.comp
      (measurable_hybridExpCondMLE γ T)).const_mul (Complex.I * (t : ℂ))).cexp).aestronglyMeasurable
  · rw [show Complex.I * (t : ℂ) * (hybridExpCondMLE γ T x : ℂ) =
        (((t * hybridExpCondMLE γ T x : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]

private lemma integral_Ioi_one_expMeasure {θ : ℝ} (hθ : 0 < θ) {a : ℝ} (ha : 0 ≤ a) :
    ∫ _x in Set.Ioi a, (1 : ℂ) ∂expMeasure θ⁻¹ = (Real.exp (-a / θ) : ℂ) := by
  have hr : 0 < θ⁻¹ := inv_pos.mpr hθ
  have _ := isProbabilityMeasure_expMeasure hr
  rw [setIntegral_const, Complex.real_smul, mul_one,
    TauCeti.Probability.measureReal_Ioi_expMeasure hr a, ite_eq_left ha,
    show -(θ⁻¹ * a) = -a / θ by ring]

private lemma integral_Iic_cexp_expMeasure {θ : ℝ} (hθ : 0 < θ) {T : ℝ} (hT : 0 ≤ T)
    (c : ℂ) (hc : c.re = 0) :
    ∫ x in Set.Iic T, Complex.exp (c * (x : ℂ)) ∂expMeasure θ⁻¹ =
      (1 - (Real.exp (-T / θ) : ℂ) * Complex.exp (c * (T : ℂ))) / (1 - c * (θ : ℂ)) := by
  have hr : 0 < θ⁻¹ := inv_pos.mpr hθ
  rw [← integral_indicator measurableSet_Iic,
    TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hr]
  have hcongr : Set.EqOn
      (fun x : ℝ ↦ (θ⁻¹ * Real.exp (-(θ⁻¹ * x))) •
        (Set.Iic T).indicator (fun y ↦ Complex.exp (c * (y : ℂ))) x)
      ((Set.Ioc 0 T).indicator fun x : ℝ ↦
        (θ⁻¹ : ℂ) * Complex.exp ((c - (θ⁻¹ : ℂ)) * (x : ℂ))) (Set.Ioi 0) := by
    intro x hx; dsimp only; simp only [Set.mem_Ioi] at hx
    by_cases hxT : x ≤ T
    · rw [Set.indicator_of_mem (show x ∈ Set.Iic T from hxT),
        Set.indicator_of_mem (show x ∈ Set.Ioc 0 T from ⟨hx, hxT⟩), Complex.real_smul]
      push_cast; rw [mul_assoc, ← Complex.exp_add]; congr 2; ring
    · rw [Set.indicator_of_notMem (show x ∉ Set.Iic T from hxT), smul_zero,
        Set.indicator_of_notMem (fun h ↦ hxT (Set.mem_Ioc.mp h).2)]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, setIntegral_indicator measurableSet_Ioc,
    Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self, ← intervalIntegral.integral_of_le hT,
    intervalIntegral.integral_const_mul]
  have ha_ne : c - (θ⁻¹ : ℂ) ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp [hc] at this; linarith [inv_pos.mpr hθ]
  have h1_ne : (1 : ℂ) - c * (θ : ℂ) ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp [hc] at this
  have hθc : (θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ.ne'
  have hexp : Complex.exp ((c - (θ⁻¹ : ℂ)) * (T : ℂ)) =
      (Real.exp (-T / θ) : ℂ) * Complex.exp (c * (T : ℂ)) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; field_simp [hθc]; ring
  have ha_eq : c - (θ⁻¹ : ℂ) = -(1 - c * (θ : ℂ)) * (θ⁻¹ : ℂ) := by field_simp [hθc]; ring
  rw [_root_.integral_exp_mul_complex ha_ne]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  rw [hexp, ha_eq]
  field_simp [hθc, h1_ne]; ring

private lemma integral_Iio_cexp_expMeasure {θ : ℝ} (hθ : 0 < θ) {T : ℝ} (hT : 0 ≤ T)
    (c : ℂ) (hc : c.re = 0) :
    ∫ x in Set.Iio T, Complex.exp (c * (x : ℂ)) ∂expMeasure θ⁻¹ =
      (1 - (Real.exp (-T / θ) : ℂ) * Complex.exp (c * (T : ℂ))) / (1 - c * (θ : ℂ)) := by
  have hae : Set.Iio T =ᵐ[expMeasure θ⁻¹] Set.Iic T := by
    rw [Filter.eventuallyEqSet_iff]
    filter_upwards [(expMeasure θ⁻¹).ae_ne T] with x hx
    exact ⟨le_of_lt, fun hle ↦ lt_of_le_of_ne hle hx⟩
  rw [setIntegral_congr_set hae]
  exact integral_Iic_cexp_expMeasure hθ hT c hc

private lemma indicator_univ_pi_prod {n : ℕ} (A : Fin n → Set ℝ) (f : Fin n → ℝ → ℂ)
    (x : Fin n → ℝ) :
    (Set.univ.pi A).indicator (fun y ↦ ∏ i, f i (y i)) x =
      ∏ i, (A i).indicator (f i) (x i) := by
  by_cases hx : x ∈ Set.univ.pi A
  · rw [Set.indicator_of_mem hx]
    exact Finset.prod_congr rfl fun i _ ↦ (Set.indicator_of_mem (hx i (Set.mem_univ i)) (f i)).symm
  · rw [Set.indicator_of_notMem hx]
    simp only [Set.mem_univ_pi, not_forall] at hx
    obtain ⟨i₀, hi₀⟩ := hx
    exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)).symm

private lemma setIntegral_failureCount_eq {n γ d : ℕ} (hd₁ : 1 ≤ d) (hdγ : d < γ) (hγn : γ ≤ n)
    {T θ : ℝ} (hT : 0 ≤ T) (hθ : 0 < θ) (t : ℝ) :
    ∫ x in {x : Fin n → ℝ | hybridFailureCount γ T x = d},
        Complex.exp (Complex.I * (t : ℂ) * (hybridExpCondMLE γ T x : ℂ))
        ∂(Measure.pi fun _ : Fin n ↦ expMeasure θ⁻¹) =
      ∑ k ∈ Finset.range (d + 1), (childsCoeff n d T θ k : ℂ) *
        Complex.exp (Complex.I * (t : ℂ) * (childsShift n d k T : ℂ)) *
        (1 - Complex.I * (t : ℂ) * (θ : ℂ) / (d : ℂ)) ^ (-(d : ℂ)) := by
  classical
  have hr : 0 < θ⁻¹ := inv_pos.mpr hθ
  have _ := isProbabilityMeasure_expMeasure hr
  let μ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ expMeasure θ⁻¹
  let f : (Fin n → ℝ) → ℂ := fun x ↦
    Complex.exp (Complex.I * (t : ℂ) * (hybridExpCondMLE γ T x : ℂ))
  let P : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard d
  let A : Finset (Fin n) → Set (Fin n → ℝ) := fun S ↦
    Set.univ.pi fun i : Fin n ↦ if i ∈ S then Set.Iic T else Set.Ioi T
  have hA_meas : ∀ S, MeasurableSet (A S) := fun S ↦ MeasurableSet.univ_pi fun i ↦ by
    split_ifs
    · exact measurableSet_Iic
    · exact measurableSet_Ioi
  have hset : {x : Fin n → ℝ | hybridFailureCount γ T x = d} = ⋃ S ∈ P, A S := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_univ_pi, A, P]
    refine ⟨fun hD ↦ ?_, fun ⟨S, hS, hxS⟩ ↦ ?_⟩
    · have hcard : #{i : Fin n | x i ≤ T} = d := by rw [hybridFailureCount_def] at hD; omega
      refine ⟨Finset.univ.filter fun i ↦ x i ≤ T,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩, fun i ↦ ?_⟩
      by_cases hi : x i ≤ T <;> simp [hi, not_le.mp]
    · have hScard := (Finset.mem_powersetCard.mp hS).2
      have hfilt : (Finset.univ.filter fun i : Fin n ↦ x i ≤ T) = S := by
        ext i; have hi := hxS i; by_cases hmem : i ∈ S <;> simp [hmem] at hi ⊢ <;> linarith
      rw [hybridFailureCount_def, hfilt, hScard, min_eq_right hdγ.le]
  have hdisj : (P : Set (Finset (Fin n))).Pairwise (Function.onFun Disjoint A) := by
    intro S₁ _ S₂ _ hne; rw [Function.onFun, Set.disjoint_left]; intro x hx₁ hx₂; apply hne; ext i
    have h₁ := hx₁ i (Set.mem_univ i); have h₂ := hx₂ i (Set.mem_univ i)
    by_cases h₁m : i ∈ S₁ <;> by_cases h₂m : i ∈ S₂
    · simp [h₁m, h₂m]
    · simp only [h₁m, ↓reduceIte, Set.mem_Iic] at h₁
      simp only [h₂m, ↓reduceIte, Set.mem_Ioi] at h₂; linarith
    · simp only [h₁m, ↓reduceIte, Set.mem_Ioi] at h₁
      simp only [h₂m, ↓reduceIte, Set.mem_Iic] at h₂; linarith
    · simp [h₁m, h₂m]
  have hf_int : Integrable f μ := integrable_cexp_condMLE n γ T hθ t
  rw [hset, integral_biUnion_finset P (fun S _ ↦ hA_meas S) hdisj
    (fun S _ ↦ hf_int.integrableOn)]
  let c : ℂ := Complex.I * (t : ℂ) / (d : ℂ)
  have hc_re : c.re = 0 := by simp [c, Complex.div_natCast_re]
  let v : ℝ := Real.exp (-T / θ)
  let w : ℂ := Complex.exp (Complex.I * (t : ℂ) * (T : ℂ) / (d : ℂ))
  let z : ℂ := 1 - Complex.I * (t : ℂ) * (θ : ℂ) / (d : ℂ)
  have hS_val : ∀ S ∈ P, ∫ x in A S, f x ∂μ =
      ((1 - (v : ℂ) * w) / z) ^ d * ((v : ℂ) * w) ^ (n - d) := by
    intro S hS
    have hScard : S.card = d := (Finset.mem_powersetCard.mp hS).2
    have hcongr : Set.EqOn f (fun x ↦ ∏ i : Fin n,
        Complex.exp (c * (if i ∈ S then (x i : ℂ) else (T : ℂ)))) (A S) := by
      intro x hx
      have hfilt : (Finset.univ.filter fun i : Fin n ↦ x i ≤ T) = S := by
        ext i; have hi := hx i (Set.mem_univ i)
        by_cases hmem : i ∈ S <;> simp [hmem] at hi ⊢ <;> linarith
      have hD : hybridFailureCount γ T x = d := by
        rw [hybridFailureCount_def, hfilt, hScard, min_eq_right hdγ.le]
      have hW : hybridTotalTimeOnTest γ T x = ∑ i : Fin n, if i ∈ S then x i else T := by
        rw [hybridTotalTimeOnTest_def, hybridTerminationTime_eq_of_lt (by omega)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi := hx i (Set.mem_univ i)
        by_cases hmem : i ∈ S
        · simp only [hmem, ↓reduceIte, Set.mem_Iic] at hi; simp [hmem, min_eq_left hi]
        · simp only [hmem, ↓reduceIte, Set.mem_Ioi] at hi; simp [hmem, min_eq_right hi.le]
      have hmle : hybridExpCondMLE γ T x =
          (∑ i : Fin n, if i ∈ S then x i else T) / (d : ℝ) := by
        rw [hybridExpCondMLE_of_count_ne_zero (by omega), hD, hW]
      simp only [f, hmle]; push_cast; simp only [apply_ite Complex.ofReal]
      rw [← Complex.exp_sum]; congr 1
      rw [show Complex.I * (t : ℂ) * ((∑ i : Fin n,
          (if i ∈ S then (x i : ℂ) else (T : ℂ))) / (d : ℂ)) =
          (Complex.I * (t : ℂ) / (d : ℂ)) * ∑ i : Fin n,
            (if i ∈ S then (x i : ℂ) else (T : ℂ)) by ring, Finset.mul_sum]
    rw [setIntegral_congr_fun (hA_meas S) hcongr, ← integral_indicator (hA_meas S)]
    dsimp only [A]
    rw [show (Set.univ.pi fun i : Fin n ↦ if i ∈ S then Set.Iic T else Set.Ioi T).indicator
          (fun x ↦ ∏ i : Fin n, Complex.exp (c * (if i ∈ S then (x i : ℂ) else (T : ℂ)))) =
        fun x ↦ ∏ i : Fin n, (if i ∈ S then Set.Iic T else Set.Ioi T).indicator
          (fun y ↦ Complex.exp (c * (if i ∈ S then (y : ℂ) else (T : ℂ)))) (x i) from
        funext fun x ↦ indicator_univ_pi_prod (fun i ↦ if i ∈ S then Set.Iic T else Set.Ioi T)
          (fun i y ↦ Complex.exp (c * (if i ∈ S then (y : ℂ) else (T : ℂ)))) x,
      integral_fintype_prod_eq_prod]
    have hfac : ∀ i : Fin n,
        ∫ y : ℝ, (if i ∈ S then Set.Iic T else Set.Ioi T).indicator
          (fun u ↦ Complex.exp (c * (if i ∈ S then (u : ℂ) else (T : ℂ)))) y ∂expMeasure θ⁻¹ =
          if i ∈ S then (1 - (v : ℂ) * w) / z else (v : ℂ) * w := fun i ↦ by
      by_cases hi : i ∈ S
      · rw [ite_eq_left hi, ite_eq_left hi, integral_indicator measurableSet_Iic,
          show (fun u : ℝ ↦ Complex.exp (c * (if i ∈ S then (u : ℂ) else (T : ℂ)))) =
            fun u : ℝ ↦ Complex.exp (c * (u : ℂ)) from funext fun _ ↦ by rw [ite_eq_left hi],
          integral_Iic_cexp_expMeasure hθ hT c hc_re,
          show Complex.exp (c * (T : ℂ)) = w by dsimp only [c, w]; congr 1; ring,
          show (1 : ℂ) - c * (θ : ℂ) = z by dsimp only [c, z]; ring]
      · rw [ite_eq_right hi, ite_eq_right hi, integral_indicator measurableSet_Ioi,
          show (fun u : ℝ ↦ Complex.exp (c * (if i ∈ S then (u : ℂ) else (T : ℂ)))) =
            fun _ : ℝ ↦ w from funext fun _ ↦ by
              rw [ite_eq_right hi]; dsimp only [c, w]; congr 1; ring,
          setIntegral_const, Complex.real_smul,
          TauCeti.Probability.measureReal_Ioi_expMeasure hr T, ite_eq_left hT,
          show -(θ⁻¹ * T) = -T / θ by ring]
    have hnotS : (Finset.univ.filter fun i : Fin n ↦ i ∉ S).card = n - d := by
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (p := fun i ↦ i ∈ S)
      rw [Finset.card_fin, Finset.filter_mem_eq_inter, Finset.univ_inter, hScard] at htot; omega
    rw [Finset.prod_congr rfl fun i _ ↦ hfac i, Finset.prod_ite, Finset.filter_mem_eq_inter,
      Finset.univ_inter, Finset.prod_const, Finset.prod_const, hScard, hnotS]
  rw [Finset.sum_congr rfl hS_val, Finset.sum_const, show P.card = n.choose d by simp [P],
    nsmul_eq_mul]
  have hdn : d ≤ n := hdγ.le.trans hγn
  have hbin : (1 - (v : ℂ) * w) ^ d =
      ∑ k ∈ Finset.range (d + 1), (d.choose k : ℂ) * (-((v : ℂ) * w)) ^ k := by
    have h := add_pow (-((v : ℂ) * w)) 1 d
    rw [show -((v : ℂ) * w) + 1 = 1 - (v : ℂ) * w by ring] at h; rw [h]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]
  rw [div_pow, hbin, div_eq_mul_inv, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcpow : z ^ (-(d : ℂ)) = (z ^ d)⁻¹ := by rw [Complex.cpow_neg, Complex.cpow_natCast]
  have hw_pow : w ^ (n - d) * w ^ k =
      Complex.exp (Complex.I * (t : ℂ) * (childsShift n d k T : ℂ)) := by
    dsimp only [w]; rw [← pow_add, ← Complex.exp_nat_mul, childsShift_def]
    congr 1; push_cast; rw [Nat.cast_sub hdn]
    have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hd_ne]
  rw [hcpow, ← hw_pow, childsCoeff_def]
  dsimp only [v]
  push_cast
  rw [neg_eq_neg_one_mul, mul_pow, mul_pow,
    pow_add (Complex.exp (-↑T / ↑θ)) (n - d) k, div_eq_mul_inv]
  ring

private def typeIChamber {n : ℕ} (T : ℝ) (i₀ : Fin n) (S : Finset (Fin n)) :
    Set (Fin n → ℝ) :=
  {x | x i₀ ≤ T ∧ (∀ j ∈ S, x j < x i₀) ∧ (∀ k ∉ insert i₀ S, x i₀ < x k)}

private lemma measurableSet_typeIChamber {n : ℕ} (T : ℝ) (i₀ : Fin n) (S : Finset (Fin n)) :
    MeasurableSet (typeIChamber T i₀ S) := by
  have h : typeIChamber T i₀ S =
      {x : Fin n → ℝ | x i₀ ≤ T} ∩ (⋂ j ∈ S, {x : Fin n → ℝ | x j < x i₀}) ∩
      (⋂ k ∈ (Finset.univ.filter fun k ↦ k ∉ insert i₀ S), {x : Fin n → ℝ | x i₀ < x k}) := by
    ext x; simp [typeIChamber, and_assoc]
  rw [h]
  exact ((measurableSet_le (measurable_pi_apply i₀) measurable_const).inter
    (Finset.measurableSet_biInter S fun j _ ↦
      measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i₀))).inter
    (Finset.measurableSet_biInter _ fun k _ ↦
      measurableSet_lt (measurable_pi_apply i₀) (measurable_pi_apply k))

private lemma orderStatistic_eq_of_mem_typeIChamber {n γ : ℕ} (hγ₁ : 1 ≤ γ) (hγn : γ ≤ n)
    {T : ℝ} {i₀ : Fin n} {S : Finset (Fin n)}
    (hS : S ∈ (Finset.univ.erase i₀).powersetCard (γ - 1))
    {x : Fin n → ℝ} (hx : x ∈ typeIChamber T i₀ S) :
    TauCeti.orderStatistic ⟨γ - 1, by omega⟩ x = x i₀ := by
  have hSsub : S ⊆ Finset.univ.erase i₀ := (Finset.mem_powersetCard.mp hS).1
  have hScard : S.card = γ - 1 := (Finset.mem_powersetCard.mp hS).2
  have hi₀ : i₀ ∉ S := fun h ↦ (Finset.mem_erase.mp (hSsub h)).1 rfl
  have hlt : (Finset.univ.filter fun j : Fin n ↦ x j < x i₀) = S := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hj ↦ ?_, fun hj ↦ hx.2.1 j hj⟩
    by_contra hnot; by_cases hji : j = i₀
    · subst hji; exact lt_irrefl _ hj
    · linarith [hx.2.2 j (by simp [hji, hnot])]
  have hle : (Finset.univ.filter fun j : Fin n ↦ x j ≤ x i₀) = insert i₀ S := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    refine ⟨fun hj ↦ ?_, ?_⟩
    · by_contra hnot; linarith [hx.2.2 j (by simpa [Finset.mem_insert] using hnot)]
    · rintro (rfl | hj)
      · exact le_rfl
      · exact (hx.2.1 j hj).le
  have h1 : TauCeti.orderStatistic ⟨γ - 1, by omega⟩ x ≤ x i₀ := by
    rw [TauCeti.orderStatistic_le_iff, hle, Finset.card_insert_of_notMem hi₀, hScard]
    dsimp only; omega
  have h2 : ¬ (TauCeti.orderStatistic ⟨γ - 1, by omega⟩ x < x i₀) := by
    rw [TauCeti.orderStatistic_lt_iff, hlt, hScard]; dsimp only; omega
  exact le_antisymm h1 (not_lt.mp h2)

private lemma hybridFailureCount_eq_of_mem_typeIChamber {n γ : ℕ} (hγ₁ : 1 ≤ γ) (hγn : γ ≤ n)
    {T : ℝ} {i₀ : Fin n} {S : Finset (Fin n)}
    (hS : S ∈ (Finset.univ.erase i₀).powersetCard (γ - 1))
    {x : Fin n → ℝ} (hx : x ∈ typeIChamber T i₀ S) :
    hybridFailureCount γ T x = γ := by
  rw [hybridFailureCount_eq_gamma_iff hγ₁ hγn, orderStatistic_eq_of_mem_typeIChamber hγ₁ hγn hS hx]
  exact hx.1

private lemma hybridExpCondMLE_eq_of_mem_typeIChamber {n γ : ℕ} (hγ₁ : 1 ≤ γ) (hγn : γ ≤ n)
    {T : ℝ} {i₀ : Fin n} {S : Finset (Fin n)}
    (hS : S ∈ (Finset.univ.erase i₀).powersetCard (γ - 1))
    {x : Fin n → ℝ} (hx : x ∈ typeIChamber T i₀ S) :
    hybridExpCondMLE γ T x =
      ((∑ j ∈ S, x j) + ((n - γ + 1 : ℕ) : ℝ) * x i₀) / (γ : ℝ) := by
  have hScard : S.card = γ - 1 := (Finset.mem_powersetCard.mp hS).2
  have hD := hybridFailureCount_eq_of_mem_typeIChamber hγ₁ hγn hS hx
  have hTstar : hybridTerminationTime γ T x = x i₀ := by
    rw [hybridTerminationTime_eq_orderStatistic_of_le hγ₁ hγn hD,
      orderStatistic_eq_of_mem_typeIChamber hγ₁ hγn hS hx]
  rw [hybridExpCondMLE_of_count_ne_zero (by omega), hD, hybridTotalTimeOnTest_def, hTstar]
  have hsum : (∑ j : Fin n, min (x j) (x i₀)) =
      (∑ j ∈ S, x j) + ∑ _j ∈ Finset.univ.filter (fun j : Fin n ↦ j ∉ S), x i₀ := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ j ∈ S)
      (fun j ↦ min (x j) (x i₀)), Finset.filter_mem_eq_inter, Finset.univ_inter]
    congr 1
    · exact Finset.sum_congr rfl fun j hj ↦ min_eq_left (hx.2.1 j hj).le
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : j ∉ S := (Finset.mem_filter.mp hj).2
      by_cases hji : j = i₀
      · subst hji; simp
      · exact min_eq_right (hx.2.2 j (by simp [hji, hj'])).le
  have hcard : (Finset.univ.filter (fun j : Fin n ↦ j ∉ S)).card = n - γ + 1 := by
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun j ↦ j ∈ S)
    rw [Finset.card_fin, Finset.filter_mem_eq_inter, Finset.univ_inter, hScard] at htot; omega
  rw [hsum, Finset.sum_const, hcard, nsmul_eq_mul]

private lemma pairwise_disjoint_typeIChamber {n γ : ℕ} (hγ₁ : 1 ≤ γ) (hγn : γ ≤ n) (T : ℝ) :
    ((Finset.univ.sigma fun i₀ : Fin n ↦ (Finset.univ.erase i₀).powersetCard (γ - 1) :
      Finset (Σ _ : Fin n, Finset (Fin n))) : Set (Σ _ : Fin n, Finset (Fin n))).Pairwise
      (Function.onFun Disjoint fun p ↦ typeIChamber T p.1 p.2) := by
  intro p₁ hp₁ p₂ hp₂ hne
  rw [Function.onFun, Set.disjoint_left]; intro x hx₁ hx₂; apply hne
  have hxeq : x p₁.1 = x p₂.1 :=
    (orderStatistic_eq_of_mem_typeIChamber hγ₁ hγn (Finset.mem_sigma.mp hp₁).2 hx₁).symm.trans
      (orderStatistic_eq_of_mem_typeIChamber hγ₁ hγn (Finset.mem_sigma.mp hp₂).2 hx₂)
  have hi_eq : p₁.1 = p₂.1 := by
    by_contra hne_i
    by_cases hmem : p₂.1 ∈ p₁.2
    · exact (hx₁.2.1 p₂.1 hmem).ne' hxeq
    · exact (hx₁.2.2 p₂.1 (by simp [Ne.symm hne_i, hmem])).ne hxeq
  have hS_eq : p₁.2 = p₂.2 := by
    ext j
    have hmem_iff : ∀ p : Σ _ : Fin n, Finset (Fin n),
        x ∈ typeIChamber T p.1 p.2 → (j ∈ p.2 ↔ x j < x p.1) := fun p hx ↦ by
      refine ⟨fun h ↦ hx.2.1 j h, fun hj ↦ ?_⟩
      by_contra hnot; by_cases hji : j = p.1
      · subst hji; exact lt_irrefl _ hj
      · exact absurd (hx.2.2 j (by simp [hji, hnot])) (not_lt.mpr hj.le)
    rw [hmem_iff p₁ hx₁, hmem_iff p₂ hx₂, hi_eq]
  cases p₁; cases p₂; simp only at hi_eq hS_eq; subst hi_eq hS_eq; rfl

private lemma mem_iUnion_typeIChamber_of_pairwise_ne {n γ : ℕ} (hγ₁ : 1 ≤ γ) (hγn : γ ≤ n)
    {T : ℝ} {x : Fin n → ℝ} (hxT : hybridFailureCount γ T x = γ)
    (hdist : ∀ i j : Fin n, i ≠ j → x i ≠ x j) :
    ∃ p ∈ Finset.univ.sigma (fun i₀ : Fin n ↦ (Finset.univ.erase i₀).powersetCard (γ - 1)),
      x ∈ typeIChamber T p.1 p.2 := by
  let k₀ : Fin n := ⟨γ - 1, by omega⟩
  let σ := Tuple.sort x
  let i₀ : Fin n := σ k₀
  let idxLt : Finset (Fin n) := Finset.univ.filter fun r : Fin n ↦ (r : ℕ) < γ - 1
  let S : Finset (Fin n) := idxLt.image σ
  have hstrict : StrictMono (x ∘ σ) :=
    (Tuple.monotone_sort x).strictMono_of_injective
      ((Function.injective_iff_pairwise_ne.mpr hdist).comp σ.injective)
  have hidx_card : idxLt.card = γ - 1 := by
    rw [← Finset.card_range (γ - 1)]
    refine Finset.card_bij (fun r _ ↦ (r : ℕ))
      (fun r hr ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hr).2)
      (fun _ _ _ _ h ↦ Fin.ext h) fun m hm ↦ ⟨⟨m, by have := Finset.mem_range.mp hm; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩
  have hS_sub : S ⊆ Finset.univ.erase i₀ := fun j hj ↦ by
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hj
    refine Finset.mem_erase.mpr ⟨fun heq ↦ ?_, Finset.mem_univ _⟩
    have hr_eq : r = k₀ := σ.injective heq
    have := (Finset.mem_filter.mp hr).2; rw [hr_eq] at this; exact lt_irrefl _ this
  refine ⟨⟨i₀, S⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ i₀, Finset.mem_powersetCard.mpr
    ⟨hS_sub, by rw [Finset.card_image_of_injective _ σ.injective, hidx_card]⟩⟩, ?_, ?_, ?_⟩
  · have hos : x i₀ = TauCeti.orderStatistic k₀ x := (TauCeti.orderStatistic_def k₀ x).symm
    rwa [hos, ← hybridFailureCount_eq_gamma_iff hγ₁ hγn]
  · intro j hj; obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hj
    exact hstrict (Fin.lt_def.mpr (Finset.mem_filter.mp hr).2)
  · intro k hk
    have hk_ne : k ≠ i₀ := fun h ↦ hk (Finset.mem_insert.mpr (Or.inl h))
    have hk_not : k ∉ S := fun h ↦ hk (Finset.mem_insert.mpr (Or.inr h))
    let r : Fin n := σ.symm k
    have hkr : σ r = k := σ.apply_symm_apply k
    have hr_ne : r ≠ k₀ := fun h ↦ hk_ne (by rw [← hkr, h])
    have hr_not : ¬ ((r : ℕ) < γ - 1) := fun h ↦ hk_not (Finset.mem_image.mpr
      ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, h⟩, hkr⟩)
    have hk₀_lt : k₀ < r := by
      rw [Fin.lt_def]; have : (r : ℕ) ≠ (k₀ : ℕ) := fun h ↦ hr_ne (Fin.ext h)
      dsimp only [k₀] at this ⊢; omega
    rw [← hkr]; exact hstrict hk₀_lt

private lemma chamber_outer_interval_integral {m γ : ℕ} (hγ₁ : 1 ≤ γ)
    (T : ℝ) {θ : ℝ} (hθ : 0 < θ) (t : ℝ) :
    (∫ s : ℝ in 0..T, (θ⁻¹ : ℂ) * ((1 - Complex.I * (t : ℂ) * (θ : ℂ) / (γ : ℂ)) ^ (γ - 1))⁻¹ *
        ∑ j ∈ Finset.range γ, (-1 : ℂ) ^ j * ((γ - 1).choose j : ℂ) *
          Complex.exp (-((m + 1 - γ + 1 + j : ℕ) : ℂ) *
            ((θ⁻¹ : ℂ) - Complex.I * (t : ℂ) / (γ : ℂ)) * (s : ℂ))) =
      (1 - Complex.I * (t : ℂ) * (θ : ℂ) / (γ : ℂ)) ^ (-(γ : ℂ)) *
        ∑ j ∈ Finset.range γ,
          (-1 : ℂ) ^ j * ((γ - 1).choose j : ℂ) / ((m + 1 - γ + 1 + j : ℕ) : ℂ) *
            (1 - (Real.exp (-T / θ) : ℂ) ^ (m + 1 - γ + 1 + j) *
              Complex.exp (Complex.I * (t : ℂ) *
                (((m + 1 - γ + 1 + j : ℕ) : ℂ) * (T : ℂ) / (γ : ℂ)))) := by
  let c : ℂ := Complex.I * (t : ℂ) / (γ : ℂ)
  have hc_re : c.re = 0 := by simp [c, Complex.div_natCast_re]
  let α : ℂ := (θ⁻¹ : ℂ) - c
  let z : ℂ := 1 - Complex.I * (t : ℂ) * (θ : ℂ) / (γ : ℂ)
  have hα_ne : α ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp [α, hc_re] at this; linarith [inv_pos.mpr hθ]
  have hz_ne : z ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp [z, Complex.div_natCast_re] at this
  have hθc : (θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ.ne'
  have hα_rel : (θ⁻¹ : ℂ) / α = z⁻¹ := by
    have : α = z * (θ⁻¹ : ℂ) := by dsimp only [α, c, z]; field_simp [hθc]
    rw [this]; field_simp [hθc, hz_ne]
  have hcpow : z ^ (-(γ : ℂ)) = (z ^ (γ - 1))⁻¹ * z⁻¹ := by
    rw [Complex.cpow_neg, Complex.cpow_natCast]
    conv_lhs => rw [show γ = (γ - 1) + 1 by omega]
    rw [pow_succ, mul_inv]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul]
    rw [hcpow, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    let mj : ℕ := m + 1 - γ + 1 + j
    have hmj_ne : (mj : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have ha_ne : -((mj : ℂ) * α) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hmj_ne hα_ne)
    have hexp_int : (∫ s : ℝ in 0..T, Complex.exp (-((mj : ℕ) : ℂ) * α * (s : ℂ))) =
        (1 - Complex.exp (-((mj : ℕ) : ℂ) * α * (T : ℂ))) / ((mj : ℂ) * α) := by
      have h := _root_.integral_exp_mul_complex (a := (0 : ℝ)) (b := T) ha_ne
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at h
      simp_rw [neg_mul] at h ⊢
      rw [h, div_neg, ← neg_div]
      ring
    have hexp_T : Complex.exp (-((mj : ℕ) : ℂ) * α * (T : ℂ)) =
        (Real.exp (-T / θ) : ℂ) ^ mj *
          Complex.exp (Complex.I * (t : ℂ) * ((mj : ℂ) * (T : ℂ) / (γ : ℂ))) := by
      rw [Complex.ofReal_exp, Complex.ofReal_div, Complex.ofReal_neg,
        ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1; dsimp only [α, c]
      have hγ_ne : (γ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hθc, hγ_ne]; ring
    rw [hexp_int, hexp_T]
    rw [div_eq_mul_inv (1 - _) ((mj : ℂ) * α), mul_inv,
      div_eq_mul_inv ((-1 : ℂ) ^ j * ((γ - 1).choose j : ℂ)) (mj : ℂ)]
    calc
      (θ⁻¹ : ℂ) * (z ^ (γ - 1))⁻¹ * ((-1 : ℂ) ^ j * ((γ - 1).choose j : ℂ) *
          ((1 - (Real.exp (-T / θ) : ℂ) ^ mj *
            Complex.exp (Complex.I * (t : ℂ) * ((mj : ℂ) * (T : ℂ) / (γ : ℂ)))) *
            ((mj : ℂ)⁻¹ * α⁻¹)))
        = (z ^ (γ - 1))⁻¹ * ((θ⁻¹ : ℂ) / α) *
            ((-1 : ℂ) ^ j * ((γ - 1).choose j : ℂ) * (mj : ℂ)⁻¹ *
              (1 - (Real.exp (-T / θ) : ℂ) ^ mj *
                Complex.exp (Complex.I * (t : ℂ) * ((mj : ℂ) * (T : ℂ) / (γ : ℂ))))) := by
            rw [div_eq_mul_inv (θ⁻¹ : ℂ) α]; ring
      _ = _ := by rw [hα_rel]
  · intro j _; exact Continuous.intervalIntegrable (by fun_prop) 0 T

private lemma preimage_piFinSuccAbove_typeIChamber {m : ℕ} (T : ℝ) (i₀ : Fin (m + 1))
    {S : Finset (Fin (m + 1))} (hSsub : S ⊆ Finset.univ.erase i₀)
    (S' : Finset (Fin m)) (hS' : S' = Finset.univ.filter fun j : Fin m ↦ i₀.succAbove j ∈ S) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i₀).symm ⁻¹'
        typeIChamber T i₀ S =
      {p : ℝ × (Fin m → ℝ) | p.1 ≤ T ∧
        p.2 ∈ Set.univ.pi (fun j : Fin m ↦ if j ∈ S' then Set.Iio p.1 else Set.Ioi p.1)} := by
  subst hS'
  have he_same : ∀ t₀ y,
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i₀).symm (t₀, y)) i₀ = t₀ :=
    fun t₀ y ↦ by simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply]
  have he_succ : ∀ t₀ y (j : Fin m),
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i₀).symm (t₀, y))
        (i₀.succAbove j) = y j :=
    fun t₀ y j ↦ by simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply]
  ext ⟨t₀, y⟩
  simp only [Set.mem_preimage, typeIChamber, Set.mem_ofPred_eq, Set.mem_univ_pi, he_same]
  refine ⟨fun ⟨ht₀, hlt, hgt⟩ ↦ ⟨ht₀, fun j ↦ ?_⟩, fun ⟨ht₀, hy⟩ ↦ ⟨ht₀, ?_, ?_⟩⟩
  · by_cases hj : j ∈ Finset.univ.filter fun j : Fin m ↦ i₀.succAbove j ∈ S
    · simp only [hj, ↓reduceIte, Set.mem_Iio]; rw [← he_succ t₀ y j]
      exact hlt _ (Finset.mem_filter.mp hj).2
    · simp only [hj, ↓reduceIte, Set.mem_Ioi]; rw [← he_succ t₀ y j]
      exact hgt _ (fun h ↦ hj (Finset.mem_filter.mpr
        ⟨Finset.mem_univ j, (Finset.mem_insert.mp h).resolve_left (Fin.succAbove_ne i₀ j)⟩))
  · intro k hk
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp (hSsub hk)).1
    have hj : j ∈ Finset.univ.filter fun j : Fin m ↦ i₀.succAbove j ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hk⟩
    simpa [hj, he_succ t₀ y j] using hy j
  · intro k hk
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (fun h ↦ hk (Finset.mem_insert.mpr (Or.inl h)))
    have hj : j ∉ Finset.univ.filter fun j : Fin m ↦ i₀.succAbove j ∈ S :=
      fun h ↦ hk (Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mp h).2))
    simpa [hj, he_succ t₀ y j] using hy j

private lemma typeIChamber_outer_eq {m γ : ℕ} (hγ₁ : 1 ≤ γ) (hγm : γ ≤ m + 1)
    {T θ : ℝ} (hθ : 0 < θ) (t : ℝ) (S' : Finset (Fin m)) (hS'card : S'.card = γ - 1) :
    Set.EqOn
      (fun t₀ : ℝ ↦ (θ⁻¹ * Real.exp (-(θ⁻¹ * t₀))) • (Set.Iic T).indicator (fun s : ℝ ↦
        Complex.exp (Complex.I * (t : ℂ) * ((m + 1 - γ + 1 : ℕ) : ℂ) * (s : ℂ) / (γ : ℂ)) *
          ∏ j : Fin m, ∫ u : ℝ, (if j ∈ S' then Set.Iio s else Set.Ioi s).indicator
            (fun w ↦ if j ∈ S' then Complex.exp ((Complex.I * (t : ℂ) / (γ : ℂ)) * (w : ℂ))
              else 1) u ∂expMeasure θ⁻¹) t₀)
      ((Set.Ioc 0 T).indicator fun s : ℝ ↦
        (θ⁻¹ : ℂ) * ((1 - Complex.I * (t : ℂ) * (θ : ℂ) / (γ : ℂ)) ^ (γ - 1))⁻¹ *
          ∑ j ∈ Finset.range γ, (-1 : ℂ) ^ j * ((γ - 1).choose j : ℂ) *
            Complex.exp (-((m + 1 - γ + 1 + j : ℕ) : ℂ) *
              ((θ⁻¹ : ℂ) - Complex.I * (t : ℂ) / (γ : ℂ)) * (s : ℂ)))
      (Set.Ioi 0) := by
  let c : ℂ := Complex.I * (t : ℂ) / (γ : ℂ)
  have hc_re : c.re = 0 := by simp [c, Complex.div_natCast_re]
  let α : ℂ := (θ⁻¹ : ℂ) - c
  let z : ℂ := 1 - Complex.I * (t : ℂ) * (θ : ℂ) / (γ : ℂ)
  intro s hs; dsimp only; simp only [Set.mem_Ioi] at hs
  by_cases hsT : s ≤ T
  · rw [Set.indicator_of_mem (show s ∈ Set.Iic T from hsT),
      Set.indicator_of_mem (show s ∈ Set.Ioc 0 T from ⟨hs, hsT⟩)]
    have hfac : ∀ j : Fin m, (∫ u : ℝ,
        (if j ∈ S' then Set.Iio s else Set.Ioi s).indicator
          (fun w ↦ if j ∈ S' then Complex.exp (c * (w : ℂ)) else 1) u ∂expMeasure θ⁻¹) =
        if j ∈ S' then (1 - Complex.exp (-α * (s : ℂ))) / z
        else Complex.exp (-(θ⁻¹ : ℂ) * (s : ℂ)) := fun j ↦ by
      by_cases hj : j ∈ S'
      · rw [ite_eq_left hj, ite_eq_left hj,
          show (fun w : ℝ ↦ if j ∈ S' then Complex.exp (c * (w : ℂ)) else 1) =
            fun w : ℝ ↦ Complex.exp (c * (w : ℂ)) from funext fun _ ↦ ite_eq_left hj,
          integral_indicator measurableSet_Iio, integral_Iio_cexp_expMeasure hθ hs.le c hc_re,
          show (Real.exp (-s / θ) : ℂ) * Complex.exp (c * (s : ℂ)) =
            Complex.exp (-α * (s : ℂ)) by
            rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; dsimp only [α]; ring,
          show (1 : ℂ) - c * (θ : ℂ) = z by dsimp only [c, z]; ring]
      · rw [ite_eq_right hj, ite_eq_right hj,
          show (fun w : ℝ ↦ if j ∈ S' then Complex.exp (c * (w : ℂ)) else 1) =
            fun _ ↦ (1 : ℂ) from funext fun _ ↦ ite_eq_right hj,
          integral_indicator measurableSet_Ioi, integral_Ioi_one_expMeasure hθ hs.le,
          Complex.ofReal_exp]
        congr 1; push_cast; ring
    have hnotS' : (Finset.univ.filter fun j : Fin m ↦ j ∉ S').card = m + 1 - γ := by
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
        (p := fun j ↦ j ∈ S')
      rw [Finset.card_fin, Finset.filter_mem_eq_inter, Finset.univ_inter, hS'card] at htot; omega
    have hprod_s : (∏ j : Fin m, ∫ u : ℝ,
        (if j ∈ S' then Set.Iio s else Set.Ioi s).indicator
          (fun w ↦ if j ∈ S' then Complex.exp (c * (w : ℂ)) else 1) u ∂expMeasure θ⁻¹) =
        ((1 - Complex.exp (-α * (s : ℂ))) / z) ^ (γ - 1) *
          (Complex.exp (-(θ⁻¹ : ℂ) * (s : ℂ))) ^ (m + 1 - γ) := by
      rw [Finset.prod_congr rfl fun j _ ↦ hfac j, Finset.prod_ite, Finset.filter_mem_eq_inter,
        Finset.univ_inter, Finset.prod_const, Finset.prod_const, hS'card, hnotS']
    have hbin : (1 - Complex.exp (-α * (s : ℂ))) ^ (γ - 1) =
        ∑ j ∈ Finset.range γ, (-1 : ℂ) ^ j * ((γ - 1).choose j : ℂ) *
          Complex.exp (-((j : ℕ) : ℂ) * α * (s : ℂ)) := by
      have h := add_pow (-Complex.exp (-α * (s : ℂ))) 1 (γ - 1)
      rw [show -Complex.exp (-α * (s : ℂ)) + 1 = 1 - Complex.exp (-α * (s : ℂ)) by ring,
        show γ - 1 + 1 = γ by omega] at h; rw [h]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [neg_eq_neg_one_mul, mul_pow, one_pow, mul_one, ← Complex.exp_nat_mul,
        show ((j : ℕ) : ℂ) * (-α * (s : ℂ)) = -((j : ℕ) : ℂ) * α * (s : ℂ) by ring]
      ring
    rw [hprod_s, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_exp,
      Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_inv, div_pow, hbin,
      div_eq_mul_inv _ (z ^ (γ - 1)), Finset.sum_mul, Finset.sum_mul, Finset.mul_sum,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hexp_all : Complex.exp (-((θ⁻¹ : ℂ) * (s : ℂ))) *
        Complex.exp (Complex.I * (t : ℂ) * ((m + 1 - γ + 1 : ℕ) : ℂ) * (s : ℂ) / (γ : ℂ)) *
        (Complex.exp (-(θ⁻¹ : ℂ) * (s : ℂ)) ^ (m + 1 - γ) *
          Complex.exp (-((j : ℕ) : ℂ) * α * (s : ℂ))) =
        Complex.exp (-((m + 1 - γ + 1 + j : ℕ) : ℂ) * α * (s : ℂ)) := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; rw [Nat.cast_sub hγm]; dsimp only [α, c]; ring
    calc
      (θ⁻¹ : ℂ) * Complex.exp (-((θ⁻¹ : ℂ) * (s : ℂ))) *
          (Complex.exp (Complex.I * (t : ℂ) * ((m + 1 - γ + 1 : ℕ) : ℂ) * (s : ℂ) /
            (γ : ℂ)) *
            ((-1 : ℂ) ^ j * ((γ - 1).choose j : ℂ) *
              Complex.exp (-((j : ℕ) : ℂ) * α * (s : ℂ)) * (z ^ (γ - 1))⁻¹ *
              Complex.exp (-(θ⁻¹ : ℂ) * (s : ℂ)) ^ (m + 1 - γ)))
        = (θ⁻¹ : ℂ) * (z ^ (γ - 1))⁻¹ * ((-1 : ℂ) ^ j * ((γ - 1).choose j : ℂ) *
            (Complex.exp (-((θ⁻¹ : ℂ) * (s : ℂ))) *
              Complex.exp (Complex.I * (t : ℂ) * ((m + 1 - γ + 1 : ℕ) : ℂ) * (s : ℂ) /
                (γ : ℂ)) *
              (Complex.exp (-(θ⁻¹ : ℂ) * (s : ℂ)) ^ (m + 1 - γ) *
                Complex.exp (-((j : ℕ) : ℂ) * α * (s : ℂ))))) := by ring
      _ = _ := by rw [hexp_all]
  · rw [Set.indicator_of_notMem (show s ∉ Set.Iic T from hsT), smul_zero,
      Set.indicator_of_notMem (fun h ↦ hsT (Set.mem_Ioc.mp h).2)]

private lemma setIntegral_typeIChamber_succ {m γ : ℕ} (hγ₁ : 1 ≤ γ) (hγm : γ ≤ m + 1)
    {T θ : ℝ} (hT : 0 ≤ T) (hθ : 0 < θ) (t : ℝ) (i₀ : Fin (m + 1))
    {S : Finset (Fin (m + 1))} (hS : S ∈ (Finset.univ.erase i₀).powersetCard (γ - 1)) :
    ∫ x in typeIChamber T i₀ S,
        Complex.exp (Complex.I * (t : ℂ) * (hybridExpCondMLE γ T x : ℂ))
        ∂(Measure.pi fun _ : Fin (m + 1) ↦ expMeasure θ⁻¹) =
      (1 - Complex.I * (t : ℂ) * (θ : ℂ) / (γ : ℂ)) ^ (-(γ : ℂ)) *
        ∑ j ∈ Finset.range γ,
          (-1 : ℂ) ^ j * ((γ - 1).choose j : ℂ) / ((m + 1 - γ + 1 + j : ℕ) : ℂ) *
            (1 - (Real.exp (-T / θ) : ℂ) ^ (m + 1 - γ + 1 + j) *
              Complex.exp (Complex.I * (t : ℂ) *
                (((m + 1 - γ + 1 + j : ℕ) : ℂ) * (T : ℂ) / (γ : ℂ)))) := by
  classical
  have hr : 0 < θ⁻¹ := inv_pos.mpr hθ
  have _ := isProbabilityMeasure_expMeasure hr
  let ν₁ : Measure ℝ := expMeasure θ⁻¹
  let νₘ : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ expMeasure θ⁻¹
  let μ : Measure (Fin (m + 1) → ℝ) := Measure.pi fun _ : Fin (m + 1) ↦ expMeasure θ⁻¹
  let e : (Fin (m + 1) → ℝ) ≃ᵐ ℝ × (Fin m → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i₀
  have he_mp : MeasurePreserving e.symm (ν₁.prod νₘ) μ :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ expMeasure θ⁻¹) i₀).symm
  let f : (Fin (m + 1) → ℝ) → ℂ := fun x ↦
    Complex.exp (Complex.I * (t : ℂ) * (hybridExpCondMLE γ T x : ℂ))
  rw [← he_mp.setIntegral_preimage_emb e.symm.measurableEmbedding f (typeIChamber T i₀ S)]
  let S' : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ i₀.succAbove j ∈ S
  have hSsub : S ⊆ Finset.univ.erase i₀ := (Finset.mem_powersetCard.mp hS).1
  have himg : S'.image i₀.succAbove = S := by
    ext k; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, S']
    refine ⟨by rintro ⟨j, hj, rfl⟩; exact hj, fun hk ↦ ?_⟩
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp (hSsub hk)).1
    exact ⟨j, hk, rfl⟩
  have hS'card : S'.card = γ - 1 := by
    rw [← (Finset.mem_powersetCard.mp hS).2, ← himg,
      Finset.card_image_of_injective _ (Fin.succAbove_right_injective)]
  have he_same : ∀ t₀ y, (e.symm (t₀, y)) i₀ = t₀ := fun t₀ y ↦ by
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply]
  have he_succ : ∀ t₀ y (j : Fin m), (e.symm (t₀, y)) (i₀.succAbove j) = y j := fun t₀ y j ↦ by
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply]
  have hpre : e.symm ⁻¹' typeIChamber T i₀ S =
      {p : ℝ × (Fin m → ℝ) | p.1 ≤ T ∧
        p.2 ∈ Set.univ.pi (fun j : Fin m ↦ if j ∈ S' then Set.Iio p.1 else Set.Ioi p.1)} :=
    preimage_piFinSuccAbove_typeIChamber T i₀ hSsub S' rfl
  have hpre_meas : MeasurableSet (e.symm ⁻¹' typeIChamber T i₀ S) :=
    (measurableSet_typeIChamber T i₀ S).preimage e.symm.measurable
  let g : ℝ × (Fin m → ℝ) → ℂ := fun p ↦
    Complex.exp (Complex.I * (t : ℂ) * ((m + 1 - γ + 1 : ℕ) : ℂ) * (p.1 : ℂ) / (γ : ℂ)) *
      ∏ j : Fin m, if j ∈ S' then
        Complex.exp (Complex.I * (t : ℂ) * (p.2 j : ℂ) / (γ : ℂ)) else 1
  have hcongr_val : Set.EqOn (fun p ↦ f (e.symm p)) g (e.symm ⁻¹' typeIChamber T i₀ S) := by
    rintro ⟨t₀, y⟩ hp
    have hmle := hybridExpCondMLE_eq_of_mem_typeIChamber hγ₁ hγm hS hp
    rw [he_same t₀ y, show (∑ k ∈ S, e.symm (t₀, y) k) = ∑ j ∈ S', y j from by
      rw [← himg, Finset.sum_image (fun a _ b _ h ↦ Fin.succAbove_right_injective h)]
      exact Finset.sum_congr rfl fun j _ ↦ he_succ t₀ y j] at hmle
    simp only [f, g, hmle]; push_cast
    have hprod : (∏ j : Fin m, if j ∈ S' then
        Complex.exp (Complex.I * (t : ℂ) * (y j : ℂ) / (γ : ℂ)) else 1) =
        Complex.exp (∑ j ∈ S', Complex.I * (t : ℂ) * (y j : ℂ) / (γ : ℂ)) := by
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.filter_mem_eq_inter,
        Finset.univ_inter, Complex.exp_sum]
    rw [hprod, ← Complex.exp_add]; congr 1; rw [← Finset.sum_div, ← Finset.mul_sum]; ring
  have hint_prod : Integrable ((e.symm ⁻¹' typeIChamber T i₀ S).indicator g) (ν₁.prod νₘ) := by
    refine Integrable.of_bound (Measurable.aestronglyMeasurable (Measurable.indicator
      ((Complex.continuous_exp.comp (by fun_prop)).measurable.mul
        (Finset.measurable_prod _ fun j _ ↦ by
          by_cases hj : j ∈ S'
          · simp only [hj, ↓reduceIte]; fun_prop
          · simp only [hj, ↓reduceIte]; exact measurable_const))
      hpre_meas)) 1 (ae_of_all _ fun ⟨t₀, y⟩ ↦ ?_)
    by_cases hp : (t₀, y) ∈ e.symm ⁻¹' typeIChamber T i₀ S
    · rw [Set.indicator_of_mem hp, norm_mul]
      have h1 : ‖Complex.exp (Complex.I * (t : ℂ) * ((m + 1 - γ + 1 : ℕ) : ℂ) *
          (t₀ : ℂ) / (γ : ℂ))‖ = 1 := by
        rw [show Complex.I * (t : ℂ) * ((m + 1 - γ + 1 : ℕ) : ℂ) * (t₀ : ℂ) / (γ : ℂ) =
            (((t * ((m + 1 - γ + 1 : ℕ) : ℝ) * t₀ / (γ : ℝ)) : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      have h2 : ‖∏ j : Fin m, if j ∈ S' then
          Complex.exp (Complex.I * (t : ℂ) * (y j : ℂ) / (γ : ℂ)) else 1‖ = 1 := by
        rw [Complex.norm_prod]; refine Finset.prod_eq_one fun j _ ↦ ?_; split_ifs
        · rw [show Complex.I * (t : ℂ) * (y j : ℂ) / (γ : ℂ) =
              (((t * y j / (γ : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]
        · simp
      rw [h1, h2, mul_one]
    · rw [Set.indicator_of_notMem hp, norm_zero]; exact zero_le_one
  rw [setIntegral_congr_fun hpre_meas hcongr_val, ← integral_indicator hpre_meas,
    MeasureTheory.integral_prod _ hint_prod]
  let c : ℂ := Complex.I * (t : ℂ) / (γ : ℂ)
  have hinner : ∀ t₀ : ℝ,
      (∫ y : Fin m → ℝ, (e.symm ⁻¹' typeIChamber T i₀ S).indicator g (t₀, y) ∂νₘ) =
        (Set.Iic T).indicator (fun s : ℝ ↦
          Complex.exp (Complex.I * (t : ℂ) * ((m + 1 - γ + 1 : ℕ) : ℂ) * (s : ℂ) / (γ : ℂ)) *
            ∏ j : Fin m, ∫ u : ℝ, (if j ∈ S' then Set.Iio s else Set.Ioi s).indicator
              (fun w ↦ if j ∈ S' then Complex.exp (c * (w : ℂ)) else 1) u ∂ν₁) t₀ := by
    intro t₀; by_cases ht₀ : t₀ ≤ T
    · rw [Set.indicator_of_mem (show t₀ ∈ Set.Iic T from ht₀)]
      have hfun : (fun y : Fin m → ℝ ↦ (e.symm ⁻¹' typeIChamber T i₀ S).indicator g (t₀, y)) =
          fun y : Fin m → ℝ ↦
            Complex.exp (Complex.I * (t : ℂ) * ((m + 1 - γ + 1 : ℕ) : ℂ) * (t₀ : ℂ) /
              (γ : ℂ)) *
              ∏ j : Fin m, (if j ∈ S' then Set.Iio t₀ else Set.Ioi t₀).indicator
                (fun w ↦ if j ∈ S' then Complex.exp (c * (w : ℂ)) else 1) (y j) := by
        ext y; rw [← indicator_univ_pi_prod]
        have hmem_iff : (t₀, y) ∈ e.symm ⁻¹' typeIChamber T i₀ S ↔
            y ∈ Set.univ.pi (fun j : Fin m ↦ if j ∈ S' then Set.Iio t₀ else Set.Ioi t₀) := by
          rw [hpre]; simp [ht₀]
        by_cases hy : y ∈ Set.univ.pi (fun j : Fin m ↦ if j ∈ S' then Set.Iio t₀ else Set.Ioi t₀)
        · rw [Set.indicator_of_mem (hmem_iff.mpr hy), Set.indicator_of_mem hy]
          dsimp only [g]; congr 2; ext j; dsimp only [c]; split_ifs
          · congr 1; ring
          · rfl
        · rw [Set.indicator_of_notMem (mt hmem_iff.mp hy), Set.indicator_of_notMem hy, mul_zero]
      rw [hfun, integral_const_mul, integral_fintype_prod_eq_prod]
    · rw [Set.indicator_of_notMem (show t₀ ∉ Set.Iic T from ht₀),
        show (fun y : Fin m → ℝ ↦ (e.symm ⁻¹' typeIChamber T i₀ S).indicator g (t₀, y)) =
          fun _ ↦ 0 from funext fun y ↦ Set.indicator_of_notMem (fun h ↦ ht₀ (hpre ▸ h).1) _,
        integral_zero]
  simp_rw [hinner]
  rw [integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Iic,
    TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hr,
    setIntegral_congr_fun measurableSet_Ioi
      (typeIChamber_outer_eq hγ₁ hγm hθ t S' hS'card),
    setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self,
    ← intervalIntegral.integral_of_le hT]
  exact chamber_outer_interval_integral hγ₁ T hθ t

private lemma setIntegral_failureCount_eq_gamma {n γ : ℕ} (hγ₁ : 1 ≤ γ) (hγn : γ ≤ n)
    {T θ : ℝ} (hT : 0 ≤ T) (hθ : 0 < θ) (t : ℝ) :
    ∫ x in {x : Fin n → ℝ | hybridFailureCount γ T x = γ},
        Complex.exp (Complex.I * (t : ℂ) * (hybridExpCondMLE γ T x : ℂ))
        ∂(Measure.pi fun _ : Fin n ↦ expMeasure θ⁻¹) =
      (1 - Complex.I * (t : ℂ) * (θ : ℂ) / (γ : ℂ)) ^ (-(γ : ℂ)) +
        ∑ k ∈ Finset.Icc 1 γ, (childsTerm3Coeff n γ T θ k : ℂ) *
          Complex.exp (Complex.I * (t : ℂ) * (childsShift n γ k T : ℂ)) *
          (1 - Complex.I * (t : ℂ) * (θ : ℂ) / (γ : ℂ)) ^ (-(γ : ℂ)) := by
  classical
  cases n with
  | zero => omega
  | succ m =>
    have _ := isProbabilityMeasure_expMeasure (inv_pos.mpr hθ)
    let μ : Measure (Fin (m + 1) → ℝ) := Measure.pi fun _ : Fin (m + 1) ↦ expMeasure θ⁻¹
    let sig : Finset (Σ _ : Fin (m + 1), Finset (Fin (m + 1))) :=
      Finset.univ.sigma fun i₀ ↦ (Finset.univ.erase i₀).powersetCard (γ - 1)
    let U : Set (Fin (m + 1) → ℝ) := ⋃ p ∈ sig, typeIChamber T p.1 p.2
    have hne_ae : ∀ᵐ x ∂μ, ∀ i j : Fin (m + 1), i ≠ j → x i ≠ x j := by
      refine ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ ?_
      by_cases hij : i = j
      · exact Filter.Eventually.of_forall fun _ h ↦ (h hij).elim
      · simpa only [Measure.infinitePi_eq_pi] using
          (TauCeti.Probability.ae_eval_ne_eval_infinitePi
            (fun _ : Fin (m + 1) ↦ expMeasure θ⁻¹) hij).mono fun _ hx _ ↦ hx
    have hset_ae : {x : Fin (m + 1) → ℝ | hybridFailureCount γ T x = γ} =ᵐ[μ] U := by
      filter_upwards [hne_ae] with x hdist
      simp only [Set.mem_iUnion, U, sig]
      exact ⟨fun hD ↦ by obtain ⟨p, hp, hx⟩ :=
          mem_iUnion_typeIChamber_of_pairwise_ne hγ₁ hγn hD hdist; exact ⟨p, hp, hx⟩,
        fun ⟨p, hp, hx⟩ ↦ hybridFailureCount_eq_of_mem_typeIChamber hγ₁ hγn
          (Finset.mem_sigma.mp hp).2 hx⟩
    let f : (Fin (m + 1) → ℝ) → ℂ := fun x ↦
      Complex.exp (Complex.I * (t : ℂ) * (hybridExpCondMLE γ T x : ℂ))
    have hf_int : Integrable f μ := integrable_cexp_condMLE (m + 1) γ T hθ t
    rw [setIntegral_congr_set hset_ae]
    change ∫ x in ⋃ p ∈ sig, typeIChamber T p.1 p.2, f x ∂μ = _
    rw [integral_biUnion_finset sig (fun p _ ↦ measurableSet_typeIChamber T p.1 p.2)
      (pairwise_disjoint_typeIChamber hγ₁ hγn T) (fun p _ ↦ hf_int.integrableOn)]
    let zpow : ℂ := (1 - Complex.I * (t : ℂ) * (θ : ℂ) / (γ : ℂ)) ^ (-(γ : ℂ))
    let val : ℂ := zpow * ∑ j ∈ Finset.range γ, (-1 : ℂ) ^ j * ((γ - 1).choose j : ℂ) /
        ((m + 1 - γ + 1 + j : ℕ) : ℂ) *
        (1 - (Real.exp (-T / θ) : ℂ) ^ (m + 1 - γ + 1 + j) *
          Complex.exp (Complex.I * (t : ℂ) *
            (((m + 1 - γ + 1 + j : ℕ) : ℂ) * (T : ℂ) / (γ : ℂ))))
    have hterm : ∀ p ∈ sig, ∫ x in typeIChamber T p.1 p.2, f x ∂μ = val := fun p hp ↦
      setIntegral_typeIChamber_succ hγ₁ hγn hT hθ t p.1 (Finset.mem_sigma.mp hp).2
    have hcard_sig : sig.card = γ * (m + 1).choose γ := by
      rw [Finset.card_sigma, Finset.sum_congr rfl fun i₀ _ ↦ by
        rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i₀),
          Finset.card_fin, Nat.add_sub_cancel],
        Finset.sum_const, Finset.card_fin, smul_eq_mul]
      have hch := Nat.add_one_mul_choose_eq m (γ - 1)
      rw [show γ - 1 + 1 = γ by omega] at hch; linarith
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard_sig, nsmul_eq_mul]
    have hsplit : ∑ j ∈ Finset.range γ, (-1 : ℂ) ^ j * ((γ - 1).choose j : ℂ) /
          ((m + 1 - γ + 1 + j : ℕ) : ℂ) *
          (1 - (Real.exp (-T / θ) : ℂ) ^ (m + 1 - γ + 1 + j) *
            Complex.exp (Complex.I * (t : ℂ) *
              (((m + 1 - γ + 1 + j : ℕ) : ℂ) * (T : ℂ) / (γ : ℂ)))) =
        (∑ j ∈ Finset.range γ, (-1 : ℂ) ^ j * ((γ - 1).choose j : ℂ) /
            ((m + 1 - γ + 1 + j : ℕ) : ℂ)) -
          ∑ j ∈ Finset.range γ, (-1 : ℂ) ^ j * ((γ - 1).choose j : ℂ) /
            ((m + 1 - γ + 1 + j : ℕ) : ℂ) *
            ((Real.exp (-T / θ) : ℂ) ^ (m + 1 - γ + 1 + j) *
              Complex.exp (Complex.I * (t : ℂ) *
                (((m + 1 - γ + 1 + j : ℕ) : ℂ) * (T : ℂ) / (γ : ℂ)))) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hbeta : (γ : ℂ) * ((m + 1).choose γ : ℂ) *
        ∑ j ∈ Finset.range γ, (-1 : ℂ) ^ j * ((γ - 1).choose j : ℂ) /
          ((m + 1 - γ + 1 + j : ℕ) : ℂ) = 1 := by
      have hc := congrArg Complex.ofReal (gamma_choose_sum_neg_one_pow_div_eq_one hγ₁ hγn)
      simpa only [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_div,
        Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_natCast] using hc
    have htail : -((γ : ℂ) * ((m + 1).choose γ : ℂ) * zpow *
        ∑ j ∈ Finset.range γ, (-1 : ℂ) ^ j * ((γ - 1).choose j : ℂ) /
          ((m + 1 - γ + 1 + j : ℕ) : ℂ) *
          ((Real.exp (-T / θ) : ℂ) ^ (m + 1 - γ + 1 + j) *
            Complex.exp (Complex.I * (t : ℂ) *
              (((m + 1 - γ + 1 + j : ℕ) : ℂ) * (T : ℂ) / (γ : ℂ))))) =
        ∑ k ∈ Finset.Icc 1 γ, (childsTerm3Coeff (m + 1) γ T θ k : ℂ) *
          Complex.exp (Complex.I * (t : ℂ) * (childsShift (m + 1) γ k T : ℂ)) * zpow := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      symm
      refine Finset.sum_bij (fun k _ ↦ k - 1)
        (fun k hk ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega))
        (fun k₁ h₁ k₂ h₂ heq ↦ by rw [Finset.mem_Icc] at h₁ h₂; omega)
        (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hj; omega⟩,
          by omega⟩) fun k hk ↦ ?_
      have hk' := Finset.mem_Icc.mp hk
      set j := k - 1
      have hkj : k = j + 1 := by omega
      have hshift_eq : ((m + 1 : ℕ) : ℝ) - (γ : ℝ) + ((j + 1 : ℕ) : ℝ) =
          ((m + 1 - γ + 1 + j : ℕ) : ℝ) := by
        conv_rhs => rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub hγn]
        push_cast; ring
      rw [childsTerm3Coeff_def, childsShift_def, hkj, show j + 1 - 1 = j by omega,
        show m + 1 - γ + (j + 1) = m + 1 - γ + 1 + j by omega, hshift_eq]
      push_cast
      rw [pow_succ (-1 : ℂ) j]
      ring
    calc
      ((γ * (m + 1).choose γ : ℕ) : ℂ) * val
        = zpow * ((γ : ℂ) * ((m + 1).choose γ : ℂ) *
            ∑ j ∈ Finset.range γ, (-1 : ℂ) ^ j * ((γ - 1).choose j : ℂ) /
              ((m + 1 - γ + 1 + j : ℕ) : ℂ)) +
          -((γ : ℂ) * ((m + 1).choose γ : ℂ) * zpow *
            ∑ j ∈ Finset.range γ, (-1 : ℂ) ^ j * ((γ - 1).choose j : ℂ) /
              ((m + 1 - γ + 1 + j : ℕ) : ℂ) *
              ((Real.exp (-T / θ) : ℂ) ^ (m + 1 - γ + 1 + j) *
                Complex.exp (Complex.I * (t : ℂ) *
                  (((m + 1 - γ + 1 + j : ℕ) : ℂ) * (T : ℂ) / (γ : ℂ))))) := by
          dsimp only [val]; rw [hsplit]; push_cast; ring
      _ = zpow + _ := by rw [hbeta, mul_one, htail]

/-- Exact characteristic function of `(Measure.pi ...).restrict (hybridObsEvent n γ T)`
pushed forward by `hybridExpCondMLE γ T`, matching `childsPosMeasure - childsNegMeasure`. -/
theorem charFun_map_restrict_hybridObsEvent {n γ : ℕ} (hγ₁ : 1 ≤ γ) (hγn : γ ≤ n)
    {T θ : ℝ} (hT : 0 ≤ T) (hθ : 0 < θ) (t : ℝ) :
    charFun (((Measure.pi fun _ : Fin n ↦ expMeasure θ⁻¹).restrict
        (hybridObsEvent n γ T)).map (hybridExpCondMLE γ T)) t =
      charFun (childsPosMeasure n γ T θ) t - charFun (childsNegMeasure n γ T θ) t := by
  have _ := isProbabilityMeasure_expMeasure (inv_pos.mpr hθ)
  let μ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ expMeasure θ⁻¹
  let f : (Fin n → ℝ) → ℂ := fun x ↦
    Complex.exp (Complex.I * (t : ℂ) * (hybridExpCondMLE γ T x : ℂ))
  have hf_int : Integrable f μ := integrable_cexp_condMLE n γ T hθ t
  have hchar : charFun ((μ.restrict (hybridObsEvent n γ T)).map (hybridExpCondMLE γ T)) t =
      ∫ x in hybridObsEvent n γ T, f x ∂μ := by
    rw [charFun_apply, integral_map (measurable_hybridExpCondMLE γ T).aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop))]
    simp only [RCLike.inner_apply, conj_trivial, f]
    exact setIntegral_congr_fun (measurableSet_hybridObsEvent n γ T) fun x _ ↦ by
      push_cast; ring_nf
  have hsplit_set : hybridObsEvent n γ T =
      (⋃ d ∈ Finset.Ico 1 γ, {x : Fin n → ℝ | hybridFailureCount γ T x = d}) ∪
        {x : Fin n → ℝ | hybridFailureCount γ T x = γ} := by
    ext x
    simp only [mem_hybridObsEvent_iff, Set.mem_union, Set.mem_iUnion, Finset.mem_Ico,
      Set.mem_ofPred_eq]
    have hle := hybridFailureCount_le_gamma γ T x
    refine ⟨fun hge ↦ ?_, ?_⟩
    · rcases lt_or_eq_of_le hle with hlt | heq
      · exact Or.inl ⟨hybridFailureCount γ T x, ⟨hge, hlt⟩, rfl⟩
      · exact Or.inr heq
    · rintro (⟨d, ⟨hd₁, _⟩, rfl⟩ | heq) <;> omega
  have hmeas_d : ∀ d : ℕ, MeasurableSet {x : Fin n → ℝ | hybridFailureCount γ T x = d} :=
    fun d ↦ (measurable_hybridFailureCount γ T) (measurableSet_singleton d)
  have hdisj_Ico : (Finset.Ico 1 γ : Set ℕ).Pairwise
      (Function.onFun Disjoint fun d ↦ {x : Fin n → ℝ | hybridFailureCount γ T x = d}) :=
    fun d₁ _ d₂ _ hne ↦ Set.disjoint_left.mpr fun x h₁ h₂ ↦ hne (h₁.symm.trans h₂)
  have hdisj_union : Disjoint (⋃ d ∈ Finset.Ico 1 γ, {x : Fin n → ℝ | hybridFailureCount γ T x = d})
      {x : Fin n → ℝ | hybridFailureCount γ T x = γ} := by
    rw [Set.disjoint_left]; rintro x hx₁ hx₂
    simp only [Set.mem_iUnion, Finset.mem_Ico, Set.mem_ofPred_eq] at hx₁
    obtain ⟨d, ⟨_, hdγ⟩, hxd⟩ := hx₁
    dsimp only [Set.mem_ofPred_eq] at hx₂; rw [hxd] at hx₂; exact hdγ.ne hx₂
  rw [hchar, hsplit_set, setIntegral_union hdisj_union (hmeas_d γ)
    hf_int.integrableOn hf_int.integrableOn,
    integral_biUnion_finset (Finset.Ico 1 γ) (fun d _ ↦ hmeas_d d) hdisj_Ico
      (fun d _ ↦ hf_int.integrableOn),
    charFun_childsPosMeasure_sub_charFun_childsNegMeasure hγ₁ T hθ t]
  have hIco : ∑ d ∈ Finset.Ico 1 γ, ∫ x in {x : Fin n → ℝ | hybridFailureCount γ T x = d}, f x ∂μ =
      ∑ D ∈ Finset.Ico 1 γ, ∑ k ∈ Finset.range (D + 1), (childsCoeff n D T θ k : ℂ) *
        Complex.exp (Complex.I * (t : ℂ) * (childsShift n D k T : ℂ)) *
        (1 - Complex.I * (t : ℂ) * (θ : ℂ) / (D : ℂ)) ^ (-(D : ℂ)) :=
    Finset.sum_congr rfl fun d hd ↦
      setIntegral_failureCount_eq (Finset.mem_Ico.mp hd).1 (Finset.mem_Ico.mp hd).2 hγn hT hθ t
  rw [hIco, setIntegral_failureCount_eq_gamma hγ₁ hγn hT hθ t]; ring

private lemma charFun_add_of_finite {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (t : ℝ) : charFun (μ + ν) t = charFun μ t + charFun ν t := by
  have hint : ∀ (ρ : Measure ℝ) [IsFiniteMeasure ρ],
      Integrable (fun x : ℝ ↦ Complex.exp ((inner ℝ x t : ℂ) * Complex.I)) ρ := fun ρ _ ↦
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x ↦ by
      rw [RCLike.inner_apply, conj_trivial, Complex.norm_exp_ofReal_mul_I])
  simp only [charFun_apply]; exact integral_add_measure (hint μ) (hint ν)

/-- Additive characteristic-function equality for `Measure.ext_of_charFun`. -/
theorem charFun_map_restrict_hybridObsEvent_add_childsNegMeasure {n γ : ℕ} (hγ₁ : 1 ≤ γ)
    (hγn : γ ≤ n) {T θ : ℝ} (hT : 0 ≤ T) (hθ : 0 < θ) (t : ℝ) :
    charFun (((Measure.pi fun _ : Fin n ↦ expMeasure θ⁻¹).restrict
        (hybridObsEvent n γ T)).map (hybridExpCondMLE γ T) + childsNegMeasure n γ T θ) t =
      charFun (childsPosMeasure n γ T θ) t := by
  have _ := isProbabilityMeasure_expMeasure (inv_pos.mpr hθ)
  have _ := isFiniteMeasure_childsNegMeasure n hγ₁ T hθ
  rw [charFun_add_of_finite, charFun_map_restrict_hybridObsEvent hγ₁ hγn hT hθ t, sub_add_cancel]

end CharacteristicFunction

/-! ### Exact Conditional Law, Density, Moments, and Variance -/

section ExactConditionalLaw

/-- Unnormalized measure identity deduced from `Measure.ext_of_charFun`: adding `childsNegMeasure`
to the pushforward of `(Measure.pi ...).restrict (hybridObsEvent n γ T)` yields `childsPosMeasure`.
-/
theorem map_restrict_hybridObsEvent_add_childsNegMeasure {n γ : ℕ} (hγ₁ : 1 ≤ γ)
    (hγn : γ ≤ n) {T θ : ℝ} (hT : 0 ≤ T) (hθ : 0 < θ) :
    ((Measure.pi fun _ : Fin n ↦ expMeasure θ⁻¹).restrict
        (hybridObsEvent n γ T)).map (hybridExpCondMLE γ T) + childsNegMeasure n γ T θ =
      childsPosMeasure n γ T θ := by
  have _ := isProbabilityMeasure_expMeasure (inv_pos.mpr hθ)
  have _ := isFiniteMeasure_childsPosMeasure n hγ₁ T hθ
  have _ := isFiniteMeasure_childsNegMeasure n hγ₁ T hθ
  exact Measure.ext_of_charFun (funext fun t ↦
    charFun_map_restrict_hybridObsEvent_add_childsNegMeasure hγ₁ hγn hT hθ t)

/-- `childsMleUnnormPDF` is Lebesgue-almost everywhere nonnegative whenever `1 ≤ γ ≤ n`,
`0 ≤ T`, and `0 < θ`. -/
theorem childsMleUnnormPDF_nonneg_ae {n γ : ℕ} (hγ₁ : 1 ≤ γ) (hγn : γ ≤ n)
    {T θ : ℝ} (hT : 0 ≤ T) (hθ : 0 < θ) :
    ∀ᵐ x ∂volume, 0 ≤ childsMleUnnormPDF n γ T θ x := by
  have hid := map_restrict_hybridObsEvent_add_childsNegMeasure hγ₁ hγn hT hθ
  have _ := isFiniteMeasure_childsPosMeasure n hγ₁ T hθ
  have hle : childsNegMeasure n γ T θ ≤ childsPosMeasure n γ T θ := fun s ↦ by
    rw [← hid, add_apply]; exact le_add_self
  rw [childsNegMeasure_eq_withDensity n γ T hθ.le,
    childsPosMeasure_eq_withDensity n γ T hθ.le] at hle
  let f := childsMleUnnormPosPDF n γ T θ
  let g := childsMleUnnormNegPDF n γ T θ
  let s : Set ℝ := {x | f x < g x}
  have hm_f : Measurable f := measurable_childsMleUnnormPosPDF n γ T θ
  have hm_g : Measurable g := measurable_childsMleUnnormNegPDF n γ T θ
  have hs_meas : MeasurableSet s := measurableSet_lt hm_f hm_g
  have hfin : ∫⁻ x in s, ENNReal.ofReal (f x) ∂volume ≠ ⊤ := by
    rw [← withDensity_apply _ hs_meas, ← childsPosMeasure_eq_withDensity n γ T hθ.le]
    exact measure_ne_top _ s
  have h_le_s : ∫⁻ x in s, ENNReal.ofReal (g x) ∂volume ≤
      ∫⁻ x in s, ENNReal.ofReal (f x) ∂volume := by
    simpa only [withDensity_apply _ hs_meas] using hle s
  have h_eq_s : ∫⁻ x in s, ENNReal.ofReal (g x) ∂volume =
      ∫⁻ x in s, ENNReal.ofReal (f x) ∂volume +
        ∫⁻ x in s, ENNReal.ofReal (g x - f x) ∂volume := by
    rw [← lintegral_add_left hm_f.ennreal_ofReal]
    refine setLIntegral_congr_fun hs_meas (fun x hx ↦ ?_)
    rw [← ENNReal.ofReal_add (childsMleUnnormPosPDF_nonneg n γ T hθ.le x) (sub_nonneg.mpr hx.le),
      add_sub_cancel]
  have hzero : ∫⁻ x in s, ENNReal.ofReal (g x - f x) ∂volume = 0 := by
    rw [h_eq_s] at h_le_s
    refine le_zero_iff.mp (le_of_not_gt fun hpos ↦ ?_)
    have hlt := ENNReal.add_lt_add_left hfin hpos
    rw [add_zero] at hlt
    exact not_le_of_gt hlt h_le_s
  have hae_s : ∀ᵐ x ∂volume, x ∈ s → ENNReal.ofReal (g x - f x) = 0 :=
    (setLIntegral_eq_zero_iff hs_meas (hm_g.sub hm_f).ennreal_ofReal).mp hzero
  filter_upwards [hae_s] with x hx
  rw [childsMleUnnormPDF_eq_pos_sub_neg]
  by_contra! hlt
  have hx' := hx (sub_neg.mp hlt)
  rw [ENNReal.ofReal_eq_zero] at hx'
  linarith

private lemma continuousWithinAt_Iic_finset_sum_local {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (x : ℝ) (hf : ∀ i ∈ s, ContinuousWithinAt (f i) (Set.Iic x) x) :
    ContinuousWithinAt (fun y ↦ ∑ i ∈ s, f i y) (Set.Iic x) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousWithinAt_const
  | insert a s ha ih =>
    rw [show (fun y ↦ ∑ i ∈ insert a s, f i y) = fun y ↦ f a y + ∑ i ∈ s, f i y from
      funext fun _ ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).fun_add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousWithinAt_Iic_childsMleUnnormPDF (n γ : ℕ) (T θ x : ℝ) :
    ContinuousWithinAt (childsMleUnnormPDF n γ T θ) (Set.Iic x) x := by
  have hsub : ∀ s p t : ℝ,
      ContinuousWithinAt (fun y ↦ childsGammaKernel (y - s) p t) (Set.Iic x) x := fun s p t ↦
    (continuousWithinAt_Iic_childsGammaKernel (x - s) p t).comp (f := fun y ↦ y - s)
      (continuousWithinAt_id.fun_sub continuousWithinAt_const) fun _ hy ↦ sub_le_sub_right hy s
  rw [show childsMleUnnormPDF n γ T θ = fun y ↦
      (∑ D ∈ Finset.Ico 1 γ, ∑ k ∈ Finset.range (D + 1), childsCoeff n D T θ k *
        childsGammaKernel (y - childsShift n D k T) ((D : ℝ) / θ) (D : ℝ)) +
      childsGammaKernel y ((γ : ℝ) / θ) (γ : ℝ) +
      ∑ k ∈ Finset.Icc 1 γ, childsTerm3Coeff n γ T θ k *
        childsGammaKernel (y - childsShift n γ k T) ((γ : ℝ) / θ) (γ : ℝ) from
      funext fun y ↦ childsMleUnnormPDF_def n γ T θ y]
  exact ((continuousWithinAt_Iic_finset_sum_local _ _ x fun _ _ ↦
    continuousWithinAt_Iic_finset_sum_local _ _ x fun _ _ ↦
      continuousWithinAt_const.fun_mul (hsub _ _ _)).fun_add
    (continuousWithinAt_Iic_childsGammaKernel x ((γ : ℝ) / θ) (γ : ℝ))).fun_add
    (continuousWithinAt_Iic_finset_sum_local _ _ x fun _ _ ↦
      continuousWithinAt_const.fun_mul (hsub _ _ _))

/-- `childsMleUnnormPDF` is pointwise nonnegative everywhere on `ℝ` whenever `1 ≤ γ ≤ n`,
`0 ≤ T`, and `0 < θ`. -/
theorem childsMleUnnormPDF_nonneg {n γ : ℕ} (hγ₁ : 1 ≤ γ) (hγn : γ ≤ n)
    {T θ : ℝ} (hT : 0 ≤ T) (hθ : 0 < θ) (x : ℝ) :
    0 ≤ childsMleUnnormPDF n γ T θ x := by
  have hae := childsMleUnnormPDF_nonneg_ae hγ₁ hγn hT hθ
  have hy_ex : ∀ k : ℕ, ∃ y ∈ Set.Ioo (x - 1 / ((k : ℝ) + 1)) x,
      0 ≤ childsMleUnnormPDF n γ T θ y := by
    intro k; by_contra! hneg
    have hnull : volume (Set.Ioo (x - 1 / ((k : ℝ) + 1)) x) = 0 :=
      measure_mono_null (fun y hy ↦ not_le.mpr (hneg y hy)) (ae_iff.mp hae)
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    rw [Real.volume_Ioo, show x - (x - 1 / ((k : ℝ) + 1)) = 1 / ((k : ℝ) + 1) by ring,
      ENNReal.ofReal_eq_zero] at hnull
    linarith
  choose y hy_mem hy_nn using hy_ex
  have hy_tendsto : Filter.Tendsto y Filter.atTop (𝓝[Set.Iic x] x) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Filter.Eventually.of_forall fun k ↦ (hy_mem k).2.le)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
      (fun k ↦ (hy_mem k).1.le) (fun k ↦ (hy_mem k).2.le)
    simpa only [sub_zero] using
      tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact ge_of_tendsto ((continuousWithinAt_Iic_childsMleUnnormPDF n γ T θ x).tendsto.comp
    hy_tendsto) (Filter.Eventually.of_forall hy_nn)

/-- `childsMlePDF` is pointwise nonnegative everywhere on `ℝ` whenever `1 ≤ γ ≤ n`, `0 < T`, and
`0 < θ` (Equation (16)). -/
theorem childsMlePDF_nonneg {n γ : ℕ} (hγ₁ : 1 ≤ γ) (hγn : γ ≤ n)
    {T θ : ℝ} (hT : 0 < T) (hθ : 0 < θ) (x : ℝ) :
    0 ≤ childsMlePDF n γ T θ x := by
  have hv_lt : Real.exp (-T / θ) ^ n < 1 := pow_lt_one₀ (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr hT) hθ)) (by omega)
  rw [childsMlePDF_def]
  exact mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hv_lt.le))
    (childsMleUnnormPDF_nonneg hγ₁ hγn hT.le hθ x)

/-- Unnormalized density presentation of `(Measure.pi ...).restrict (hybridObsEvent n γ T)`
pushed forward along `hybridExpCondMLE γ T`. -/
theorem map_restrict_hybridObsEvent_eq_withDensity {n γ : ℕ} (hγ₁ : 1 ≤ γ) (hγn : γ ≤ n)
    {T θ : ℝ} (hT : 0 ≤ T) (hθ : 0 < θ) :
    ((Measure.pi fun _ : Fin n ↦ expMeasure θ⁻¹).restrict
        (hybridObsEvent n γ T)).map (hybridExpCondMLE γ T) =
      volume.withDensity fun x ↦ ENNReal.ofReal (childsMleUnnormPDF n γ T θ x) := by
  have hadd := map_restrict_hybridObsEvent_add_childsNegMeasure hγ₁ hγn hT hθ
  have hpos_eq : childsPosMeasure n γ T θ =
      (volume.withDensity fun x ↦ ENNReal.ofReal (childsMleUnnormPDF n γ T θ x)) +
        childsNegMeasure n γ T θ := by
    rw [childsPosMeasure_eq_withDensity n γ T hθ.le, childsNegMeasure_eq_withDensity n γ T hθ.le,
      ← withDensity_add_left (measurable_childsMleUnnormPDF n γ T θ).ennreal_ofReal]
    congr 1; ext x; simp only [Pi.add_apply]
    rw [← ENNReal.ofReal_add (childsMleUnnormPDF_nonneg hγ₁ hγn hT hθ x)
      (childsMleUnnormNegPDF_nonneg n γ T hθ.le x), childsMleUnnormPDF_eq_pos_sub_neg,
      sub_add_cancel]
  rw [hpos_eq] at hadd
  have _ := isFiniteMeasure_childsNegMeasure n hγ₁ T hθ
  ext s _
  have hs_add := congrArg (fun ρ : Measure ℝ ↦ ρ s) hadd
  simp only [add_apply] at hs_add
  exact (ENNReal.add_left_inj (measure_ne_top _ s)).mp hs_add

/-- Exact conditional law of `hybridExpCondMLE γ T` under the canonical i.i.d. exponential
product measure conditioned on `hybridObsEvent n γ T`. -/
theorem cond_map_hybridExpCondMLE_eq_withDensity_pi {n γ : ℕ} (hγ₁ : 1 ≤ γ) (hγn : γ ≤ n)
    {T θ : ℝ} (hT : 0 < T) (hθ : 0 < θ) :
    ((Measure.pi fun _ : Fin n ↦ expMeasure θ⁻¹)[| hybridObsEvent n γ T]).map
        (hybridExpCondMLE γ T) =
      volume.withDensity fun x ↦ ENNReal.ofReal (childsMlePDF n γ T θ x) := by
  have hprob : 0 < 1 - Real.exp (-T / θ) ^ n := by
    have hexp : Real.exp (-T / θ) < 1 :=
      Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr hT) hθ)
    exact sub_pos.mpr (pow_lt_one₀ (Real.exp_pos _).le hexp (by omega))
  rw [ProbabilityTheory.cond, Measure.map_smul _ (measurable_hybridExpCondMLE γ T).aemeasurable,
    map_restrict_hybridObsEvent_eq_withDensity hγ₁ hγn hT.le hθ,
    measure_hybridObsEvent_eq hγ₁ hT.le hθ,
    ← ENNReal.ofReal_inv_of_pos hprob,
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1; ext x
  simp only [Pi.smul_apply, smul_eq_mul, childsMlePDF_def,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hprob.le)]

section RandomVariable

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n γ : ℕ}
  {T θ : ℝ} {X : Fin n → Ω → ℝ}

private lemma cond_map_hybridExpCondMLE_eq_pi (hγ₁ : 1 ≤ γ) (hγn : γ ≤ n)
    (hθ : 0 < θ) (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (expMeasure θ⁻¹) P) :
    (P[| {ω | 1 ≤ hybridFailureCount γ T fun i ↦ X i ω}]).map
        (fun ω ↦ hybridExpCondMLE γ T fun i ↦ X i ω) =
      ((Measure.pi fun _ : Fin n ↦ expMeasure θ⁻¹)[| hybridObsEvent n γ T]).map
        (hybridExpCondMLE γ T) := by
  have _ := isProbabilityMeasure_expMeasure (inv_pos.mpr hθ)
  have hpi := hindep.hasLaw_pi hlaw
  have _ : IsProbabilityMeasure P := (hlaw ⟨0, by omega⟩).isProbabilityMeasure
  let Y : Ω → (Fin n → ℝ) := fun ω i ↦ X i ω
  let Y' : Ω → (Fin n → ℝ) := hpi.aemeasurable.mk Y
  have hYY' : Y =ᵐ[P] Y' := hpi.aemeasurable.ae_eq_mk
  have hY'_meas : Measurable Y' := hpi.aemeasurable.measurable_mk
  have hY'_law : P.map Y' = Measure.pi fun _ : Fin n ↦ expMeasure θ⁻¹ :=
    (Measure.map_congr hYY').symm.trans hpi.map_eq
  have hE_ae : (Y ⁻¹' hybridObsEvent n γ T : Set Ω) =ᵐ[P] Y' ⁻¹' hybridObsEvent n γ T := by
    filter_upwards [hYY'] with ω hω; simp only [Set.mem_preimage, hω]
  have hcond_eq : P[| {ω | 1 ≤ hybridFailureCount γ T fun i ↦ X i ω}] =
      P[| Y' ⁻¹' hybridObsEvent n γ T] := by
    change P[| Y ⁻¹' hybridObsEvent n γ T] = P[| Y' ⁻¹' hybridObsEvent n γ T]
    rw [ProbabilityTheory.cond, ProbabilityTheory.cond, measure_congr hE_ae,
      Measure.restrict_congr_set hE_ae]
  have hmap_ae : (fun ω ↦ hybridExpCondMLE γ T (Y ω)) =ᵐ[P[| Y' ⁻¹' hybridObsEvent n γ T]]
      (fun ω ↦ hybridExpCondMLE γ T (Y' ω)) :=
    cond_absolutelyContinuous (μ := P) (s := Y' ⁻¹' hybridObsEvent n γ T)
      (by filter_upwards [hYY'] with ω hω; rw [hω])
  rw [hcond_eq, Measure.map_congr hmap_ae]
  have hS_meas : MeasurableSet (hybridObsEvent n γ T) := measurableSet_hybridObsEvent n γ T
  have hS'_meas : MeasurableSet (Y' ⁻¹' hybridObsEvent n γ T) := hS_meas.preimage hY'_meas
  ext s hs
  change (Measure.map (hybridExpCondMLE γ T ∘ Y') P[| Y' ⁻¹' hybridObsEvent n γ T]) s = _
  rw [Measure.map_apply ((measurable_hybridExpCondMLE γ T).comp hY'_meas) hs,
    Measure.map_apply (measurable_hybridExpCondMLE γ T) hs,
    ProbabilityTheory.cond_apply hS'_meas, ProbabilityTheory.cond_apply hS_meas,
    ← hY'_law, Measure.map_apply hY'_meas hS_meas,
    Measure.map_apply hY'_meas (hS_meas.inter (hs.preimage (measurable_hybridExpCondMLE γ T)))]
  rfl

/-- Exact conditional distribution of the hybrid-censored exponential MLE `hybridExpCondMLE` for
any independent family of exponential random variables with mean `θ > 0` (Equation (16)). -/
theorem cond_map_hybridExpCondMLE_eq_withDensity (hγ₁ : 1 ≤ γ) (hγn : γ ≤ n)
    (hT : 0 < T) (hθ : 0 < θ) (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (expMeasure θ⁻¹) P) :
    (P[| {ω | 1 ≤ hybridFailureCount γ T fun i ↦ X i ω}]).map
        (fun ω ↦ hybridExpCondMLE γ T fun i ↦ X i ω) =
      volume.withDensity fun x ↦ ENNReal.ofReal (childsMlePDF n γ T θ x) := by
  rw [cond_map_hybridExpCondMLE_eq_pi hγ₁ hγn hθ hindep hlaw,
    cond_map_hybridExpCondMLE_eq_withDensity_pi hγ₁ hγn hT hθ]

/-- Conditional `HasLaw` statement for `hybridExpCondMLE`. -/
theorem cond_hasLaw_hybridExpCondMLE (hγ₁ : 1 ≤ γ) (hγn : γ ≤ n)
    (hT : 0 < T) (hθ : 0 < θ) (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (expMeasure θ⁻¹) P) :
    HasLaw (fun ω ↦ hybridExpCondMLE γ T fun i ↦ X i ω)
      (volume.withDensity fun x ↦ ENNReal.ofReal (childsMlePDF n γ T θ x))
      (P[| {ω | 1 ≤ hybridFailureCount γ T fun i ↦ X i ω}]) := by
  have _ := isProbabilityMeasure_expMeasure (inv_pos.mpr hθ)
  have hpi := hindep.hasLaw_pi hlaw
  refine ⟨?_, cond_map_hybridExpCondMLE_eq_withDensity hγ₁ hγn hT hθ hindep hlaw⟩
  exact ((measurable_hybridExpCondMLE γ T).comp_aemeasurable hpi.aemeasurable).mono_ac
    cond_absolutelyContinuous

/-- The conditional distribution of `hybridExpCondMLE` given `D ≥ 1` has a Lebesgue probability
density (`HasPDF`). -/
theorem cond_hasPDF_hybridExpCondMLE (hγ₁ : 1 ≤ γ) (hγn : γ ≤ n)
    (hT : 0 < T) (hθ : 0 < θ) (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (expMeasure θ⁻¹) P) :
    HasPDF (fun ω ↦ hybridExpCondMLE γ T fun i ↦ X i ω)
      (P[| {ω | 1 ≤ hybridFailureCount γ T fun i ↦ X i ω}]) volume :=
  TauCeti.Probability.hasPDF_of_hasLaw_withDensity
    (measurable_childsMlePDF n γ T θ).ennreal_ofReal.aemeasurable
    (cond_hasLaw_hybridExpCondMLE hγ₁ hγn hT hθ hindep hlaw)

/-- The Lebesgue probability density of `hybridExpCondMLE` conditional on `D ≥ 1` agrees almost
everywhere with `ENNReal.ofReal ∘ childsMlePDF` (Equation (16)). -/
theorem cond_pdf_hybridExpCondMLE_eq (hγ₁ : 1 ≤ γ) (hγn : γ ≤ n)
    (hT : 0 < T) (hθ : 0 < θ) (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (expMeasure θ⁻¹) P) :
    pdf (fun ω ↦ hybridExpCondMLE γ T fun i ↦ X i ω)
        (P[| {ω | 1 ≤ hybridFailureCount γ T fun i ↦ X i ω}]) volume =ᵐ[volume]
      fun x ↦ ENNReal.ofReal (childsMlePDF n γ T θ x) :=
  TauCeti.Probability.pdf_eq_of_hasLaw_withDensity
    (measurable_childsMlePDF n γ T θ).ennreal_ofReal.aemeasurable
    (cond_hasLaw_hybridExpCondMLE hγ₁ hγn hT hθ hindep hlaw)

private lemma cond_isProbabilityMeasure_obs (hγ₁ : 1 ≤ γ) (hγn : γ ≤ n)
    (hT : 0 < T) (hθ : 0 < θ) (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (expMeasure θ⁻¹) P) :
    IsProbabilityMeasure (P[| {ω | 1 ≤ hybridFailureCount γ T fun i ↦ X i ω}]) := by
  have _ := isProbabilityMeasure_expMeasure (inv_pos.mpr hθ)
  have hpi := hindep.hasLaw_pi hlaw
  have _ : IsProbabilityMeasure P := (hlaw ⟨0, by omega⟩).isProbabilityMeasure
  refine cond_isProbabilityMeasure ?_
  have hmeas : MeasurableSet (hybridObsEvent n γ T) := measurableSet_hybridObsEvent n γ T
  have hpre : {ω | 1 ≤ hybridFailureCount γ T fun i ↦ X i ω} =
      (fun ω i ↦ X i ω) ⁻¹' hybridObsEvent n γ T := rfl
  rw [hpre, ← Measure.map_apply_of_aemeasurable hpi.aemeasurable hmeas, hpi.map_eq]
  exact measure_hybridObsEvent_ne_zero hγ₁ hγn hT hθ

/-- Exact conditional first moment of `hybridExpCondMLE` given `D ≥ 1` equals `childsMleMean`
(Equation (17)). -/
theorem cond_integral_hybridExpCondMLE_eq_childsMleMean (hγ₁ : 1 ≤ γ) (hγn : γ ≤ n)
    (hT : 0 < T) (hθ : 0 < θ) (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (expMeasure θ⁻¹) P) :
    ∫ ω, hybridExpCondMLE γ T (fun i ↦ X i ω)
        ∂(P[| {ω | 1 ≤ hybridFailureCount γ T fun i ↦ X i ω}]) =
      childsMleMean n γ T θ := by
  have hlaw_mle := cond_hasLaw_hybridExpCondMLE hγ₁ hγn hT hθ hindep hlaw
  have hmap := integral_map hlaw_mle.aemeasurable (aestronglyMeasurable_id (μ :=
    (P[| {ω | 1 ≤ hybridFailureCount γ T fun i ↦ X i ω}]).map
      (fun ω ↦ hybridExpCondMLE γ T fun i ↦ X i ω)))
  dsimp only [id_eq] at hmap
  rw [← hmap, hlaw_mle.map_eq, TauCeti.Probability.integral_withDensity_ofReal
      (measurable_childsMlePDF n γ T θ).aemeasurable
      (ae_of_all _ (childsMlePDF_nonneg hγ₁ hγn hT hθ)) (fun x : ℝ ↦ x)]
  simpa only [smul_eq_mul, mul_comm] using
    integral_mul_childsMlePDF_eq_childsMleMean hγ₁ hθ

/-- Exact conditional second raw moment of `hybridExpCondMLE` given `D ≥ 1` equals
`childsMleSecondMoment` (Equation (18)). -/
theorem cond_integral_sq_hybridExpCondMLE_eq_childsMleSecondMoment (hγ₁ : 1 ≤ γ) (hγn : γ ≤ n)
    (hT : 0 < T) (hθ : 0 < θ) (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (expMeasure θ⁻¹) P) :
    ∫ ω, (hybridExpCondMLE γ T (fun i ↦ X i ω)) ^ 2
        ∂(P[| {ω | 1 ≤ hybridFailureCount γ T fun i ↦ X i ω}]) =
      childsMleSecondMoment n γ T θ := by
  have hlaw_mle := cond_hasLaw_hybridExpCondMLE hγ₁ hγn hT hθ hindep hlaw
  have hmap := integral_map hlaw_mle.aemeasurable
    ((continuous_pow 2).aestronglyMeasurable (μ :=
      (P[| {ω | 1 ≤ hybridFailureCount γ T fun i ↦ X i ω}]).map
        (fun ω ↦ hybridExpCondMLE γ T fun i ↦ X i ω)))
  rw [← hmap, hlaw_mle.map_eq, TauCeti.Probability.integral_withDensity_ofReal
      (measurable_childsMlePDF n γ T θ).aemeasurable
      (ae_of_all _ (childsMlePDF_nonneg hγ₁ hγn hT hθ)) (fun x : ℝ ↦ x ^ 2)]
  simpa only [smul_eq_mul, mul_comm] using
    integral_sq_mul_childsMlePDF_eq_childsMleSecondMoment hγ₁ hθ

/-- Exact conditional variance of `hybridExpCondMLE` given `D ≥ 1` equals `childsMleVar`
(Equations (17)--(18)). -/
theorem cond_variance_hybridExpCondMLE_eq_childsMleVar (hγ₁ : 1 ≤ γ) (hγn : γ ≤ n)
    (hT : 0 < T) (hθ : 0 < θ) (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (expMeasure θ⁻¹) P) :
    Var[fun ω ↦ hybridExpCondMLE γ T (fun i ↦ X i ω);
        P[| {ω | 1 ≤ hybridFailureCount γ T fun i ↦ X i ω}]] =
      childsMleVar n γ T θ := by
  have _ := cond_isProbabilityMeasure_obs hγ₁ hγn hT hθ hindep hlaw
  have hlaw_mle := cond_hasLaw_hybridExpCondMLE hγ₁ hγn hT hθ hindep hlaw
  have hint_sq : Integrable (fun ω ↦ (hybridExpCondMLE γ T (fun i ↦ X i ω)) ^ 2)
      (P[| {ω | 1 ≤ hybridFailureCount γ T fun i ↦ X i ω}]) := by
    refine (integrable_map_measure (continuous_pow 2).aestronglyMeasurable
      hlaw_mle.aemeasurable).mp ?_
    rw [hlaw_mle.map_eq, TauCeti.Probability.integrable_withDensity_ofReal_iff
      (measurable_childsMlePDF n γ T θ).aemeasurable
      (ae_of_all _ (childsMlePDF_nonneg hγ₁ hγn hT hθ))]
    simpa only [smul_eq_mul, mul_comm] using integrable_sq_mul_childsMlePDF n γ hγ₁ T hθ
  have hmemLp : MemLp (fun ω ↦ hybridExpCondMLE γ T (fun i ↦ X i ω)) 2
      (P[| {ω | 1 ≤ hybridFailureCount γ T fun i ↦ X i ω}]) :=
    (memLp_two_iff_integrable_sq hlaw_mle.aemeasurable.aestronglyMeasurable).mpr hint_sq
  rw [variance_eq_sub hmemLp]
  simp only [Pi.pow_apply]
  rw [cond_integral_sq_hybridExpCondMLE_eq_childsMleSecondMoment hγ₁ hγn hT hθ hindep hlaw,
    cond_integral_hybridExpCondMLE_eq_childsMleMean hγ₁ hγn hT hθ hindep hlaw,
    childsMleVar_def]

end RandomVariable

/-- `childsMleVar` is nonnegative whenever `1 ≤ γ ≤ n`, `0 < T`, and `0 < θ`. -/
theorem childsMleVar_nonneg {n γ : ℕ} (hγ₁ : 1 ≤ γ) (hγn : γ ≤ n) {T θ : ℝ}
    (hT : 0 < T) (hθ : 0 < θ) :
    0 ≤ childsMleVar n γ T θ := by
  have _ := isProbabilityMeasure_expMeasure (inv_pos.mpr hθ)
  let μ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ expMeasure θ⁻¹
  have hindep : iIndepFun (fun i (x : Fin n → ℝ) ↦ x i) μ :=
    iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)
  have hlaw : ∀ i : Fin n, HasLaw (fun x : Fin n → ℝ ↦ x i) (expMeasure θ⁻¹) μ := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩
  rw [← cond_variance_hybridExpCondMLE_eq_childsMleVar hγ₁ hγn hT hθ hindep hlaw]
  exact variance_nonneg _ _

/-- `childsMleVar` is strictly positive whenever `1 ≤ γ ≤ n`, `0 < T`, and `0 < θ`. -/
theorem childsMleVar_pos {n γ : ℕ} (hγ₁ : 1 ≤ γ) (hγn : γ ≤ n) {T θ : ℝ}
    (hT : 0 < T) (hθ : 0 < θ) :
    0 < childsMleVar n γ T θ := by
  refine lt_of_le_of_ne (childsMleVar_nonneg hγ₁ hγn hT hθ) (Ne.symm ?_)
  intro hzero
  have _ := isProbabilityMeasure_expMeasure (inv_pos.mpr hθ)
  let μ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ expMeasure θ⁻¹
  have hindep : iIndepFun (fun i (x : Fin n → ℝ) ↦ x i) μ :=
    iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)
  have hlaw : ∀ i : Fin n, HasLaw (fun x : Fin n → ℝ ↦ x i) (expMeasure θ⁻¹) μ := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩
  have hvar0 : Var[hybridExpCondMLE γ T; μ[| hybridObsEvent n γ T]] = 0 := by
    simpa only [hybridObsEvent_def] using
      (cond_variance_hybridExpCondMLE_eq_childsMleVar hγ₁ hγn hT hθ hindep hlaw).trans hzero
  have _ := cond_isProbabilityMeasure (μ := μ) (s := hybridObsEvent n γ T)
    (measure_hybridObsEvent_ne_zero hγ₁ hγn hT hθ)
  let ν : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (childsMlePDF n γ T θ x)
  have hmap_ν : (μ[| hybridObsEvent n γ T]).map (hybridExpCondMLE γ T) = ν :=
    cond_map_hybridExpCondMLE_eq_withDensity_pi hγ₁ hγn hT hθ
  have _ : IsProbabilityMeasure ν := by
    rw [← hmap_ν]
    exact ⟨by rw [Measure.map_apply (measurable_hybridExpCondMLE γ T) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hvar_ν : Var[id; ν] = 0 := by
    rw [← hmap_ν, variance_id_map (measurable_hybridExpCondMLE γ T).aemeasurable, hvar0]
  have hmemLp_ν : MemLp (id : ℝ → ℝ) 2 ν := by
    refine (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr ?_
    rw [TauCeti.Probability.integrable_withDensity_ofReal_iff
      (measurable_childsMlePDF n γ T θ).aemeasurable
      (ae_of_all _ (childsMlePDF_nonneg hγ₁ hγn hT hθ))]
    simpa only [id_eq, smul_eq_mul, mul_comm] using integrable_sq_mul_childsMlePDF n γ hγ₁ T hθ
  have hae_const := ae_eq_integral_of_variance_eq_zero hmemLp_ν hvar_ν
  let c : ℝ := ∫ x : ℝ, x ∂ν
  have hcompl_zero : ν {c}ᶜ = 0 := ae_iff.mp hae_const
  have hsing_zero : ν {c} = 0 :=
    withDensity_absolutelyContinuous _ _ (Real.volume_singleton)
  have huniv_zero : ν Set.univ = 0 := by
    rw [← Set.union_compl_self ({c} : Set ℝ)]
    exact le_zero_iff.mp ((measure_union_le _ _).trans (by rw [hsing_zero, hcompl_zero, add_zero]))
  have h1 : ν Set.univ = 1 := measure_univ
  rw [huniv_zero] at h1
  exact zero_ne_one h1

end ExactConditionalLaw

end Papers.arxiv_2311_16693
