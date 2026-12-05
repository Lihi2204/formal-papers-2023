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

public import Papers.arxiv_2311_12784.NeighborhoodOptimality
public import Papers.arxiv_2311_12784.PairConstruction

import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Counterexample Witnesses for Source Statement Discrepancies

Formalization of genuine-carrier counterexample witnesses on `Measure ℝ` documenting four
statement discrepancies in Dang–Lee–Song–Valiant (`arXiv:2311.12784`) under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

* `dirac_no_distinct_dominated_probMeasure` and `symmetric_twoPoint_no_exact_trimming_mass`:
  necessity of the atomless (`NullSingletonClass`) hypothesis in `def:trimmed` and `thm:main`.
* `exists_caseTwo_mean_shift_lt_one_div_32` and `not_exists_small_const_caseTwo_one_div_32`:
  counterexample witness for the Case 2 constant `1 / 32` in `lem:mean-shift-bound-case-small`
  when `def:q` uses the literal target factor `1 / 8`.
* `exists_q_one_interval_bullet_one_counterexample` and
  `not_exists_small_const_q_one_interval_bullet_one`: counterexample witness for the omitted
  trimmed-mean offset in the first bullet of `lem:q-one-interval-vs-true-interval`.
* `exists_q_one_interval_bullet_two_second_ineq_counterexample` and
  `not_exists_small_const_q_one_interval_bullet_two_second_ineq`: counterexample witness for
  the second inequality in the second bullet of `lem:q-one-interval-vs-true-interval`.
-/

public section

namespace Papers.arxiv_2311_12784

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-! ### Internal finite uniform-mixture helpers -/

private theorem rnDeriv_le_two_of_le_two_smul {p q : Measure ℝ} [IsFiniteMeasure p]
    (hq : q ≤ ENNReal.ofReal 2 • p) : ∀ᵐ x ∂p, q.rnDeriv p x ≤ 2 := by
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv q p)
    fun s _ _ ↦ (Measure.setLIntegral_rnDeriv_le s).trans ((hq s).trans_eq ?_)
  rw [smul_apply, smul_eq_mul, ENNReal.ofReal_ofNat, ← setLIntegral_const]

private theorem uniformMeasure_Icc_eq_one_of_subset {a b c d : ℝ} (hab : a < b) (hca : c ≤ a)
    (hbd : b ≤ d) : TauCeti.Probability.uniformMeasure a b (Icc c d) = 1 := by
  have hsub : Ioc a b ⊆ Icc c d := fun x hx ↦ ⟨hca.trans hx.1.le, hx.2.trans hbd⟩
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [TauCeti.Probability.uniformMeasure_apply, inter_eq_right.mpr hsub, Real.volume_Ioc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hba).ne' ENNReal.ofReal_ne_top]

private theorem uniformMeasure_real_Icc_eq_one_of_subset {a b c d : ℝ} (hab : a < b)
    (hca : c ≤ a) (hbd : b ≤ d) :
    (TauCeti.Probability.uniformMeasure a b).real (Icc c d) = 1 := by
  rw [Measure.real, uniformMeasure_Icc_eq_one_of_subset hab hca hbd, ENNReal.toReal_one]

private theorem uniformMeasure_Icc_le {a b c d : ℝ} :
    TauCeti.Probability.uniformMeasure a b (Icc c d) ≤
      (ENNReal.ofReal (b - a))⁻¹ * ENNReal.ofReal (min d b - max c a) := by
  rw [TauCeti.Probability.uniformMeasure_apply]
  have hsub : Icc c d ∩ Ioc a b ⊆ Icc (max c a) (min d b) := fun x ⟨hx1, hx2⟩ ↦
    ⟨max_le hx1.1 hx2.1.le, le_min hx1.2 hx2.2⟩
  exact mul_le_mul_right ((measure_mono hsub).trans_eq Real.volume_Icc) _

private theorem uniformMeasure_Icc_eq_zero_of_disjoint {a b c d : ℝ} (hd : d ≤ a ∨ b ≤ c) :
    TauCeti.Probability.uniformMeasure a b (Icc c d) = 0 := by
  have hle : min d b - max c a ≤ 0 := by
    rcases hd with hda | hbc
    · linarith [min_le_left d b, le_max_right c a]
    · linarith [min_le_right d b, le_max_left c a]
  exact le_antisymm (uniformMeasure_Icc_le.trans (by simp [ENNReal.ofReal_eq_zero.mpr hle]))
    bot_le

private theorem uniformMeasure_real_Icc_eq_zero_of_disjoint {a b c d : ℝ}
    (hd : d ≤ a ∨ b ≤ c) : (TauCeti.Probability.uniformMeasure a b).real (Icc c d) = 0 := by
  rw [Measure.real, uniformMeasure_Icc_eq_zero_of_disjoint hd, ENNReal.toReal_zero]

private theorem uniformMeasure_real_Icc_le_one {a b c d : ℝ} (hab : a < b) :
    (TauCeti.Probability.uniformMeasure a b).real (Icc c d) ≤ 1 := by
  have := TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  exact measureReal_le_one

private theorem uniformMeasure_real_Icc_lt_one {a b c d : ℝ} (hab : a < b)
    (hlt : a < c ∨ d < b) : (TauCeti.Probability.uniformMeasure a b).real (Icc c d) < 1 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hle := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hba).ne')
      ENNReal.ofReal_ne_top) (uniformMeasure_Icc_le (a := a) (b := b) (c := c) (d := d))
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hba.le, ← Measure.real] at hle
  rcases le_total 0 (min d b - max c a) with h0 | h0
  · rw [ENNReal.toReal_ofReal h0, inv_mul_eq_div] at hle
    have hnum : min d b - max c a < b - a := by
      rcases hlt with hac | hdb
      · linarith [min_le_right d b, le_max_left c a]
      · linarith [min_le_left d b, le_max_right c a]
    exact hle.trans_lt ((div_lt_one hba).mpr hnum)
  · rw [ENNReal.ofReal_eq_zero.mpr h0, ENNReal.toReal_zero, mul_zero] at hle
    exact hle.trans_lt zero_lt_one

private theorem restrict_uniformMeasure_Icc_eq_self {a b c d : ℝ} (hca : c ≤ a) (hbd : b ≤ d) :
    (TauCeti.Probability.uniformMeasure a b).restrict (Icc c d) =
      TauCeti.Probability.uniformMeasure a b := by
  refine Measure.restrict_eq_self_of_ae_mem ?_
  filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure (a := a) (b := b)] with x hx
  exact ⟨hca.trans hx.1.le, hx.2.trans hbd⟩

private theorem restrict_uniformMeasure_Icc_eq_zero {a b c d : ℝ} (hd : d ≤ a ∨ b ≤ c) :
    (TauCeti.Probability.uniformMeasure a b).restrict (Icc c d) = 0 :=
  Measure.restrict_eq_zero.mpr (uniformMeasure_Icc_eq_zero_of_disjoint hd)

private theorem finset_sum_measure_apply {ι : Type*} (s : Finset ι) (μ : ι → Measure ℝ)
    (A : Set ℝ) : (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j t hj ih => rw [Finset.sum_insert hj, add_apply, ih, Finset.sum_insert hj]

private noncomputable def uniformMixture {k : ℕ} (w a b : Fin k → ℝ) : Measure ℝ :=
  ∑ i : Fin k, ENNReal.ofReal (w i) • TauCeti.Probability.uniformMeasure (a i) (b i)

private theorem uniformMixture_apply {k : ℕ} (w a b : Fin k → ℝ) (A : Set ℝ) :
    uniformMixture w a b A =
      ∑ i : Fin k, ENNReal.ofReal (w i) * TauCeti.Probability.uniformMeasure (a i) (b i) A := by
  simp only [uniformMixture, finset_sum_measure_apply, smul_apply, smul_eq_mul]

private theorem integrable_continuous_uniformMeasure (a b : ℝ) {f : ℝ → ℝ}
    (hf : Continuous f) : Integrable f (TauCeti.Probability.uniformMeasure a b) :=
  TauCeti.Probability.integrable_uniformMeasure
    (hf.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)

private theorem integrable_finset_sum_smul {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (μ : ι → Measure ℝ) {f : ℝ → ℝ} (hf : ∀ i ∈ s, Integrable f (μ i)) :
    Integrable f (∑ i ∈ s, ENNReal.ofReal (c i) • μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j t hj ih =>
    rw [Finset.sum_insert hj]
    exact ((hf j (Finset.mem_insert_self j t)).smul_measure ENNReal.ofReal_ne_top).add_measure
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem integral_finset_sum_smul {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (hc : ∀ i ∈ s, 0 ≤ c i) (μ : ι → Measure ℝ) {f : ℝ → ℝ}
    (hf : ∀ i ∈ s, Integrable f (μ i)) :
    (∫ x, f x ∂∑ i ∈ s, ENNReal.ofReal (c i) • μ i) =
      ∑ i ∈ s, c i * ∫ x, f x ∂μ i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j t hj ih =>
    have h1 : Integrable f (ENNReal.ofReal (c j) • μ j) :=
      (hf j (Finset.mem_insert_self j t)).smul_measure ENNReal.ofReal_ne_top
    have h2 : Integrable f (∑ i ∈ t, ENNReal.ofReal (c i) • μ i) :=
      integrable_finset_sum_smul t c μ fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert hj, integral_add_measure h1 h2, integral_smul_measure,
      ENNReal.toReal_ofReal (hc j (Finset.mem_insert_self j t)), smul_eq_mul,
      ih (fun i hi ↦ hc i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert hj]

private theorem restrict_finset_sum_measure {ι : Type*} (s : Finset ι) (μ : ι → Measure ℝ)
    (A : Set ℝ) : (∑ i ∈ s, μ i).restrict A = ∑ i ∈ s, (μ i).restrict A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j t hj ih => rw [Finset.sum_insert hj, Measure.restrict_add, ih, Finset.sum_insert hj]

private theorem isProbabilityMeasure_uniformMixture {k : ℕ} {w a b : Fin k → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) (hab : ∀ i, a i < b i) :
    IsProbabilityMeasure (uniformMixture w a b) := by
  refine ⟨?_⟩
  have huniv : ∀ i : Fin k, TauCeti.Probability.uniformMeasure (a i) (b i) univ = 1 := fun i ↦ by
    have := TauCeti.Probability.isProbabilityMeasure_uniformMeasure (hab i)
    exact measure_univ
  simp only [uniformMixture_apply, huniv, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hw i, hsum, ENNReal.ofReal_one]

private theorem nullSingletonClass_uniformMixture {k : ℕ} (w a b : Fin k → ℝ) :
    NullSingletonClass (uniformMixture w a b) := ⟨fun x ↦ by
  have h0 : ∀ i : Fin k, TauCeti.Probability.uniformMeasure (a i) (b i) {x} = 0 := fun i ↦ by
    have := nullSingletonClass_uniformMeasure (a i) (b i)
    exact measure_singleton x
  simp [uniformMixture_apply, h0]⟩

private theorem isAtomlessFiniteMeanDist_uniformMixture {k : ℕ} {w a b : Fin k → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) (hab : ∀ i, a i < b i) :
    IsAtomlessFiniteMeanDist (uniformMixture w a b) :=
  (isAtomlessFiniteMeanDist_iff _).mpr ⟨isProbabilityMeasure_uniformMixture hw hsum hab,
    nullSingletonClass_uniformMixture w a b,
    integrable_finset_sum_smul Finset.univ w _ fun i _ ↦
      integrable_continuous_uniformMeasure (a i) (b i) continuous_id⟩

private theorem uniformMixture_le_two_smul {k : ℕ} {w₁ w₂ a b : Fin k → ℝ}
    (hle : ∀ i, w₂ i ≤ 2 * w₁ i) :
    uniformMixture w₂ a b ≤ ENNReal.ofReal 2 • uniformMixture w₁ a b := by
  refine Measure.le_iff.mpr fun s _ ↦ ?_
  rw [smul_apply, smul_eq_mul, uniformMixture_apply, uniformMixture_apply, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
  gcongr
  exact hle i

private theorem measureReal_uniformMixture {k : ℕ} {w a b : Fin k → ℝ} (hw : ∀ i, 0 ≤ w i)
    (s : Set ℝ) : (uniformMixture w a b).real s =
      ∑ i : Fin k, w i * (TauCeti.Probability.uniformMeasure (a i) (b i)).real s := by
  simp only [Measure.real, uniformMixture_apply]
  rw [ENNReal.toReal_sum fun i _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw i)]

private theorem integral_uniformMixture_continuous {k : ℕ} {w a b : Fin k → ℝ}
    (hw : ∀ i, 0 ≤ w i) {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ x, f x ∂uniformMixture w a b =
      ∑ i : Fin k, w i * ∫ x, f x ∂TauCeti.Probability.uniformMeasure (a i) (b i) :=
  integral_finset_sum_smul Finset.univ w (fun i _ ↦ hw i) _ fun i _ ↦
    integrable_continuous_uniformMeasure (a i) (b i) hf

private theorem distMean_uniformMixture {k : ℕ} {w a b : Fin k → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hab : ∀ i, a i < b i) :
    distMean (uniformMixture w a b) = ∑ i : Fin k, w i * ((a i + b i) / 2) := by
  rw [distMean_def, integral_uniformMixture_continuous hw continuous_id']
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [TauCeti.Probability.integral_id_uniformMeasure (hab i)]

private theorem restrict_uniformMixture_Icc {k : ℕ} {w a b : Fin k → ℝ} (hab : ∀ i, a i < b i)
    {c d : ℝ} (hsplit : ∀ i, (c ≤ a i ∧ b i ≤ d) ∨ (d ≤ a i ∨ b i ≤ c)) :
    (uniformMixture w a b).restrict (Icc c d) =
      uniformMixture (fun i ↦ if c ≤ a i ∧ b i ≤ d then w i else 0) a b := by
  classical
  simp only [uniformMixture]
  rw [restrict_finset_sum_measure]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Measure.restrict_smul]
  rcases hsplit i with hin | hout
  · simp [hin, restrict_uniformMeasure_Icc_eq_self hin.1 hin.2]
  · have hnot : ¬ (c ≤ a i ∧ b i ≤ d) := by
      rintro ⟨hca, hbd⟩
      rcases hout with hda | hbc <;> linarith [hab i]
    simp [hnot, restrict_uniformMeasure_Icc_eq_zero hout]

private theorem trimmedDist_uniformMixture {k : ℕ} {w a b : Fin k → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i, w i = 1) (hab : ∀ i, a i < b i) {t c d : ℝ} (ht : t ∈ Ioo 0 1)
    (hI : trimmedInterval (uniformMixture w a b) t = Icc c d)
    (hsplit : ∀ i, (c ≤ a i ∧ b i ≤ d) ∨ (d ≤ a i ∨ b i ≤ c)) :
    trimmedDist (uniformMixture w a b) t =
      uniformMixture (fun i ↦ if c ≤ a i ∧ b i ≤ d then w i / (1 - t) else 0) a b := by
  classical
  have hp := isAtomlessFiniteMeanDist_uniformMixture hw hsum hab
  have := hp.isProbabilityMeasure; have := hp.nullSingletonClass
  have h1t : 0 < 1 - t := by linarith [ht.2]
  rw [trimmedDist_eq_smul_restrict ht, hI, restrict_uniformMixture_Icc hab hsplit]
  simp only [uniformMixture, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  split_ifs with h
  · rw [← ENNReal.ofReal_inv_of_pos h1t, ← ENNReal.ofReal_mul (inv_nonneg.mpr h1t.le),
      inv_mul_eq_div]
  · simp

private theorem trimmingRadius_eq_of_bounds {p : Measure ℝ} [IsProbabilityMeasure p]
    [NullSingletonClass p] {t r₀ : ℝ} (ht : t ∈ Ioo 0 1) (hr₀ : 0 ≤ r₀)
    (hge : 1 - t ≤ p.real (Icc (distMean p - r₀) (distMean p + r₀)))
    (hlt : ∀ r, 0 ≤ r → r < r₀ → p.real (Icc (distMean p - r) (distMean p + r)) < 1 - t) :
    trimmingRadius p t = r₀ := by
  have hle := trimmingRadius_le_of_le_measureReal p hr₀ hge
  refine le_antisymm hle ?_
  by_contra hlt'
  push Not at hlt'
  have hbad := hlt (trimmingRadius p t) (trimmingRadius_nonneg p t) hlt'
  linarith [measureReal_Icc_trimmingRadius (p := p) ht]

private theorem forall_fin_four {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2)
    (h3 : P 3) : ∀ i, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3

private theorem ae_of_ae_smul {μ : Measure ℝ} {P : ℝ → Prop} (c : ℝ≥0∞) (h : ∀ᵐ x ∂μ, P x) :
    ∀ᵐ x ∂(c • μ), P x := by
  rw [ae_iff, smul_apply, smul_eq_mul, ae_iff.mp h, mul_zero]

private theorem twoPieceMixture_props {t r₀ b₀ a₁ b₁ : ℝ} (ht : t ∈ Ioo 0 1) (hr₀ : 0 ≤ r₀)
    (hab₀ : -r₀ < b₀) (hb₀ : b₀ ≤ r₀) (ha₁ : r₀ ≤ a₁) (hab₁ : a₁ < b₁)
    (hmean₀ : (1 - t) * ((-r₀ + b₀) / 2) + t * ((a₁ + b₁) / 2) = 0) :
    let p := uniformMixture ![1 - t, t] ![-r₀, a₁] ![b₀, b₁]
    IsAtomlessFiniteMeanDist p ∧ distMean p = 0 ∧ trimmingRadius p t = r₀ ∧
      trimmedDist p t = TauCeti.Probability.uniformMeasure (-r₀) b₀ ∧
      p.restrict (Icc (-r₀) r₀) =
        ENNReal.ofReal (1 - t) • TauCeti.Probability.uniformMeasure (-r₀) b₀ := by
  intro p
  have h1t : 0 < 1 - t := by linarith [ht.2]
  have hw : ∀ i, 0 ≤ (![1 - t, t] : Fin 2 → ℝ) i := Fin.forall_fin_two.mpr ⟨h1t.le, ht.1.le⟩
  have hsum : ∑ i, (![1 - t, t] : Fin 2 → ℝ) i = 1 := by rw [Fin.sum_univ_two]; simp
  have hab : ∀ i, (![-r₀, a₁] : Fin 2 → ℝ) i < (![b₀, b₁] : Fin 2 → ℝ) i :=
    Fin.forall_fin_two.mpr ⟨hab₀, hab₁⟩
  have hp : IsAtomlessFiniteMeanDist p := isAtomlessFiniteMeanDist_uniformMixture hw hsum hab
  have := hp.isProbabilityMeasure; have := hp.nullSingletonClass
  have hmean : distMean p = 0 := by
    rw [distMean_uniformMixture hw hab, Fin.sum_univ_two]; simpa using hmean₀
  have hrad : trimmingRadius p t = r₀ := by
    refine trimmingRadius_eq_of_bounds ht hr₀ ?_ fun r hr hrl ↦ ?_
    · rw [hmean, zero_sub, zero_add, measureReal_uniformMixture hw, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [uniformMeasure_real_Icc_eq_one_of_subset hab₀ le_rfl hb₀,
        uniformMeasure_real_Icc_eq_zero_of_disjoint (Or.inl ha₁)]; linarith
    · rw [hmean, zero_sub, zero_add, measureReal_uniformMixture hw, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hlt0 := uniformMeasure_real_Icc_lt_one hab₀ (c := -r) (d := r) (Or.inl (by linarith))
      rw [uniformMeasure_real_Icc_eq_zero_of_disjoint (Or.inl (by linarith : r ≤ a₁))]
      nlinarith
  have hI : trimmedInterval p t = Icc (-r₀) r₀ := by
    rw [trimmedInterval_def, hmean, hrad, zero_sub, zero_add]
  have hsplit : ∀ i : Fin 2,
      (-r₀ ≤ (![-r₀, a₁] : Fin 2 → ℝ) i ∧ (![b₀, b₁] : Fin 2 → ℝ) i ≤ r₀) ∨
        (r₀ ≤ (![-r₀, a₁] : Fin 2 → ℝ) i ∨ (![b₀, b₁] : Fin 2 → ℝ) i ≤ -r₀) :=
    Fin.forall_fin_two.mpr ⟨Or.inl ⟨le_rfl, hb₀⟩, Or.inr (Or.inl ha₁)⟩
  have hrest : p.restrict (Icc (-r₀) r₀) =
      ENNReal.ofReal (1 - t) • TauCeti.Probability.uniformMeasure (-r₀) b₀ := by
    rw [restrict_uniformMixture_Icc hab hsplit, uniformMixture, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, le_refl, hb₀,
      and_self, ↓reduceIte]
    rw [ite_eq_right_iff.mpr fun ⟨_, h⟩ ↦ absurd h (by linarith)]
    simp
  have htrim : trimmedDist p t = TauCeti.Probability.uniformMeasure (-r₀) b₀ := by
    rw [trimmedDist_eq_smul_restrict ht, hI, hrest, smul_smul,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr h1t).ne' ENNReal.ofReal_ne_top, one_smul]
  exact ⟨hp, hmean, hrad, htrim, hrest⟩

private theorem smallRegime_trim_bounds {n : ℕ} {δ : ℝ} (hn : 0 < n) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hld : Real.log (1 / δ) / (n : ℝ) ≤ 1 / 1000) :
    0 < Real.log (1 / δ) / (n : ℝ) ∧
      stdTrimLevel n δ = (9 / 20 : ℝ) * (Real.log (1 / δ) / (n : ℝ)) ∧
      0 < stdTrimLevel n δ ∧ stdTrimLevel n δ ≤ 9 / 20000 ∧
      stdTrimLevel n δ ∈ Ioo 0 1 ∧
      realTrimLevel ((n : ℝ) / 3) δ = 3 * stdTrimLevel n δ ∧
      realTrimLevel ((n : ℝ) / 3) δ ∈ Ioo 0 1 := by
  have hlog : 0 < Real.log (1 / δ) := Real.log_pos (one_lt_one_div hδ0 hδ1)
  have hu0 : 0 < Real.log (1 / δ) / (n : ℝ) := div_pos hlog (Nat.cast_pos.mpr hn)
  have ht_eq : stdTrimLevel n δ = (9 / 20 : ℝ) * (Real.log (1 / δ) / (n : ℝ)) := by
    rw [stdTrimLevel_def]; ring
  have ht0 : 0 < stdTrimLevel n δ := by linarith
  have ht_ub : stdTrimLevel n δ ≤ 9 / 20000 := by linarith
  have ht3 : realTrimLevel ((n : ℝ) / 3) δ = 3 * stdTrimLevel n δ := by
    rw [realTrimLevel_div_three, stdTrimLevel_def]; ring
  exact ⟨hu0, ht_eq, ht0, ht_ub, ⟨ht0, by linarith⟩, ht3, ⟨by linarith, by linarith⟩⟩

private theorem concreteParams_2000 :
    (0 : ℕ) < 2000 ∧ (0 : ℝ) < Real.exp (-2) ∧ Real.exp (-2) < 1 ∧
      Real.log (1 / Real.exp (-2)) / (2000 : ℝ) ≤ 1 / 1000 ∧
      stdTrimLevel 2000 (Real.exp (-2)) ∈ Ioo 0 (1 / 2) := by
  have hlog : Real.log (1 / Real.exp (-2)) = 2 := by
    rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
  refine ⟨by norm_num, Real.exp_pos _, Real.exp_lt_one_iff.mpr (by norm_num),
    by rw [hlog]; norm_num, by rw [stdTrimLevel_def, hlog]; norm_num⟩

private theorem exists_small_regime_params {c : ℝ} (hc : 0 < c) :
    ∃ (n : ℕ) (δ : ℝ), 0 < n ∧ 0 < δ ∧ δ < 1 ∧ δ ≤ c ∧
      Real.log (1 / δ) / (n : ℝ) ≤ c ∧ Real.log (1 / δ) / (n : ℝ) ≤ 1 / 1000 := by
  set k : ℕ := ⌈1 / c⌉₊ + 1
  have hk_pos : 0 < k := Nat.succ_pos _
  have hk_real : (1 / c : ℝ) < (k : ℝ) := by
    calc (1 / c : ℝ) ≤ (⌈1 / c⌉₊ : ℝ) := Nat.le_ceil _
      _ < (⌈1 / c⌉₊ : ℝ) + 1 := lt_add_one _
      _ = (k : ℝ) := by simp [k]
  set δ : ℝ := Real.exp (-(k : ℝ))
  have hδ0 : 0 < δ := Real.exp_pos _
  have hδ1 : δ < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Nat.cast_pos.mpr hk_pos))
  have hexp_ge : 1 / c < Real.exp (k : ℝ) := by
    linarith [Real.add_one_le_exp (k : ℝ)]
  have hδc : δ ≤ c := by
    have hinv : (Real.exp (k : ℝ))⁻¹ < c := by
      rw [inv_lt_comm₀ (Real.exp_pos _) hc]; exact one_div c ▸ hexp_ge
    simpa [δ, Real.exp_neg] using hinv.le
  have hlog : Real.log (1 / δ) = (k : ℝ) := by
    rw [one_div, show δ⁻¹ = Real.exp (k : ℝ) by simp [δ, Real.exp_neg], Real.log_exp]
  set m : ℝ := min c (1 / 1000)
  have hm : 0 < m := lt_min hc (by norm_num)
  set M : ℕ := ⌈1 / m⌉₊ + 1000
  have hM_pos : 0 < M := by positivity
  set n : ℕ := k * M
  have hn : 0 < n := Nat.mul_pos hk_pos hM_pos
  have hratio : Real.log (1 / δ) / (n : ℝ) = 1 / (M : ℝ) := by
    rw [hlog, show (n : ℝ) = (k : ℝ) * (M : ℝ) by simp [n]]
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
    field_simp [hk0]
  have hM_ge : 1 / m ≤ (M : ℝ) := by
    calc 1 / m ≤ (⌈1 / m⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ (⌈1 / m⌉₊ : ℝ) + 1000 := by linarith
      _ = (M : ℝ) := by simp [M]
  have hle_m : Real.log (1 / δ) / (n : ℝ) ≤ m := by
    rw [hratio, div_le_iff₀ (Nat.cast_pos.mpr hM_pos)]
    exact ((div_le_iff₀ hm).mp hM_ge).trans_eq (mul_comm (M : ℝ) m)
  exact ⟨n, δ, hn, hδ0, hδ1, hδc, hle_m.trans (min_le_left _ _), hle_m.trans (min_le_right _ _)⟩

/-! ### 1. Necessity of the Atomless Hypothesis -/

/-- Counterexample witness on `Measure.dirac 0` showing that point-mass distributions in
`finiteMeanDistSet` have zero `errorFn` and admit no distinct dominated or absolutely continuous
partner probability distribution `q`. -/
theorem dirac_no_distinct_dominated_probMeasure (n : ℕ) (δ : ℝ) :
    Measure.dirac (0 : ℝ) ∈ finiteMeanDistSet ∧
      errorFn n δ (Measure.dirac (0 : ℝ)) = 0 ∧
      ∀ q : Measure ℝ, IsProbabilityMeasure q →
        (q ≤ ENNReal.ofReal 2 • Measure.dirac (0 : ℝ) ∨ q ≪ Measure.dirac (0 : ℝ)) →
          q = Measure.dirac (0 : ℝ) := by
  have hfin : Measure.dirac (0 : ℝ) ∈ finiteMeanDistSet :=
    mem_finiteMeanDistSet.mpr ((isFiniteMeanDist_iff _).mpr ⟨inferInstance,
      integrable_dirac (by simp)⟩)
  have hmean : distMean (Measure.dirac (0 : ℝ)) = 0 := by simp [distMean_def]
  have hmem : (0 : ℝ) ∈ trimmedInterval (Measure.dirac (0 : ℝ)) (stdTrimLevel n δ) := by
    rw [trimmedInterval_def, hmean, zero_sub, zero_add]
    exact ⟨neg_nonpos.mpr (trimmingRadius_nonneg _ _), trimmingRadius_nonneg _ _⟩
  have htrim : stdTrimmed n δ (Measure.dirac (0 : ℝ)) = Measure.dirac (0 : ℝ) := by
    rw [stdTrimmed_def, trimmedDist_def, ProbabilityTheory.cond,
      Measure.dirac_apply' 0 (measurableSet_trimmedInterval _ _), Set.indicator_of_mem hmem,
      Pi.one_apply, inv_one, one_smul, Measure.restrict_eq_self_of_ae_mem]
    exact (ae_dirac_iff (measurableSet_trimmedInterval _ _)).mpr hmem
  have herr : errorFn n δ (Measure.dirac (0 : ℝ)) = 0 := by
    rw [errorFn_def, htrim, hmean, sub_self, abs_zero, zero_add, distStdDev_def,
      variance_dirac (0 : ℝ), Real.sqrt_zero, zero_mul]
  refine ⟨hfin, herr, fun q hq hdom ↦ ?_⟩
  have hac : q ≪ Measure.dirac (0 : ℝ) := by
    rcases hdom with hle | hac
    · exact Measure.AbsolutelyContinuous.mk fun s _ hzero ↦
        le_antisymm ((hle s).trans (by simp [hzero])) bot_le
    · exact hac
  have hcompl : q {0}ᶜ = 0 := hac (by simp)
  have hsingle : q {0} = 1 :=
    (prob_compl_eq_zero_iff (measurableSet_singleton (0 : ℝ))).mp hcompl
  ext s hs
  by_cases h0 : (0 : ℝ) ∈ s
  · rw [Measure.dirac_apply' 0 hs, Set.indicator_of_mem h0, Pi.one_apply]
    exact le_antisymm prob_le_one (hsingle ▸ measure_mono (singleton_subset_iff.mpr h0))
  · rw [Measure.dirac_apply' 0 hs, Set.indicator_of_notMem h0]
    exact measure_mono_null
      (fun x hx ↦ mem_compl_singleton_iff.mpr fun hx0 ↦ h0 (by rwa [← hx0])) hcompl

/-- Symmetric two-point distribution `(1 / 2) • δ_{-1} + (1 / 2) • δ_1` with unit variance. -/
noncomputable def symmetricTwoPointDist : Measure ℝ :=
  ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (-1 : ℝ) +
    ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (1 : ℝ)

/-- Defining equation for `symmetricTwoPointDist`. -/
theorem symmetricTwoPointDist_def : symmetricTwoPointDist =
    ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (-1 : ℝ) +
      ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (1 : ℝ) := by rfl

/-- Counterexample witness showing a non-degenerate distribution in `finiteMeanDistSet` with unit
variance on which no radius `r ≥ 0` captures exact mass `1 - t` for any `t ∈ (0, 1)`. -/
theorem symmetric_twoPoint_no_exact_trimming_mass :
    symmetricTwoPointDist ∈ finiteMeanDistSet ∧
      distMean symmetricTwoPointDist = 0 ∧
      variance id symmetricTwoPointDist = 1 ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, ¬ ∃ r : ℝ, 0 ≤ r ∧
        symmetricTwoPointDist.real
          (Icc (distMean symmetricTwoPointDist - r)
            (distMean symmetricTwoPointDist + r)) = 1 - t := by
  have hprob : IsProbabilityMeasure symmetricTwoPointDist := ⟨by
    rw [symmetricTwoPointDist_def, add_apply, smul_apply, smul_apply, measure_univ, measure_univ,
      smul_eq_mul, mul_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num⟩
  have hmem2 : MemLp id 2 symmetricTwoPointDist := by
    refine MemLp.of_bound measurable_id.aestronglyMeasurable 1 ?_
    rw [ae_iff, symmetricTwoPointDist_def, add_apply, smul_apply, smul_apply]
    simp
  have hint : Integrable id symmetricTwoPointDist := hmem2.integrable one_le_two
  have hmean : distMean symmetricTwoPointDist = 0 := by
    have hd1 : Integrable (fun x : ℝ ↦ x) (ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (-1 : ℝ)) :=
      (integrable_dirac (by norm_num)).smul_measure ENNReal.ofReal_ne_top
    have hd2 : Integrable (fun x : ℝ ↦ x) (ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (1 : ℝ)) :=
      (integrable_dirac (by norm_num)).smul_measure ENNReal.ofReal_ne_top
    rw [distMean_def, symmetricTwoPointDist_def, integral_add_measure hd1 hd2,
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have hvar : variance id symmetricTwoPointDist = 1 := by
    have hd1 : Integrable (fun x : ℝ ↦ x ^ 2)
        (ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (-1 : ℝ)) :=
      (integrable_dirac (by norm_num)).smul_measure ENNReal.ofReal_ne_top
    have hd2 : Integrable (fun x : ℝ ↦ x ^ 2)
        (ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (1 : ℝ)) :=
      (integrable_dirac (by norm_num)).smul_measure ENNReal.ofReal_ne_top
    rw [variance_eq_sub hmem2]
    simp only [Pi.pow_apply, id_eq, ← distMean_def, hmean]
    rw [symmetricTwoPointDist_def, integral_add_measure hd1 hd2, integral_smul_measure,
      integral_smul_measure, integral_dirac, integral_dirac,
      ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  refine ⟨mem_finiteMeanDistSet.mpr ((isFiniteMeanDist_iff _).mpr ⟨hprob, hint⟩),
    hmean, hvar, ?_⟩
  rintro t ⟨ht0, ht1⟩ ⟨r, hr0, hmass⟩
  rw [hmean, zero_sub, zero_add, Measure.real, symmetricTwoPointDist_def, add_apply, smul_apply,
    smul_apply, Measure.dirac_apply' (-1) measurableSet_Icc,
    Measure.dirac_apply' 1 measurableSet_Icc] at hmass
  rcases lt_or_ge r 1 with hr1 | hr1
  · have hn1 : (-1 : ℝ) ∉ Icc (-r) r := fun h ↦ by linarith [h.1]
    have hp1 : (1 : ℝ) ∉ Icc (-r) r := fun h ↦ by linarith [h.2]
    simp only [Set.indicator_of_notMem hn1, Set.indicator_of_notMem hp1, smul_zero, add_zero,
      ENNReal.toReal_zero] at hmass
    linarith
  · have hn1 : (-1 : ℝ) ∈ Icc (-r) r := ⟨by linarith, by linarith⟩
    have hp1 : (1 : ℝ) ∈ Icc (-r) r := ⟨by linarith, by linarith⟩
    simp only [Set.indicator_of_mem hn1, Set.indicator_of_mem hp1, Pi.one_apply, smul_eq_mul,
      mul_one] at hmass
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)] at hmass
    norm_num at hmass
    linarith

/-! ### 2. Case 2 Mean-Shift Constant at Target `1 / 8` -/

private theorem exists_caseTwo_mean_shift_lt_one_div_32_of_le {n : ℕ} {δ : ℝ} (hn : 0 < n)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hld : Real.log (1 / δ) / (n : ℝ) ≤ 1 / 1000) :
    ∃ p : Measure ℝ, IsAtomlessFiniteMeanDist p ∧ ¬ isLargeMeanShiftCase p n δ ∧
      indistinguishablePartner p n δ (1 / 8) = caseTwoPartner p n δ (1 / 8) ∧
      |distMean (caseTwoPartner p n δ (1 / 8)) - distMean p| <
        (1 / 32 : ℝ) * errorFn n δ p := by
  obtain ⟨hu0, ht_eq, ht0, ht_ub, ht, _, _⟩ := smallRegime_trim_bounds hn hδ0 hδ1 hld
  set u : ℝ := Real.log (1 / δ) / (n : ℝ)
  set t : ℝ := stdTrimLevel n δ
  set σ₀ : ℝ := 1 / Real.sqrt 3
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3_lt_two : Real.sqrt 3 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hσ₀_pos : 0 < σ₀ := div_pos zero_lt_one hsqrt3_pos
  have hσ₀_gt : (1 / 2 : ℝ) < σ₀ :=
    (one_div_lt_one_div (by norm_num : (0 : ℝ) < 2) hsqrt3_pos).mpr hsqrt3_lt_two
  set s : ℝ := (98 / 100 : ℝ) * σ₀ * Real.sqrt (4.5 * u) with hs_def
  have hs_pos : 0 < s := by positivity
  have h45u : 4.5 * u = 10 * t := by rw [ht_eq]; ring
  have hsqrt10t : 5 * t < Real.sqrt (10 * t) := by
    rw [Real.lt_sqrt (by linarith)]; nlinarith
  have hs_gt : (49 / 20 : ℝ) * t < s := by
    rw [hs_def, h45u]; nlinarith
  set A : ℝ := (1 - t) * s / t
  have hA_gt : 1 + s ≤ A - 1 := by
    have hlt : (2 + s) * t < (1 - t) * s := by nlinarith
    linarith [(lt_div_iff₀ ht0).mpr hlt]
  have hmean₀ : (1 - t) * ((-(1 + s) + (1 - s)) / 2) + t * (((A - 1) + (A + 1)) / 2) = 0 := by
    dsimp [A]; field_simp [ht0.ne']; ring
  obtain ⟨hp, hmean_p, _, htrim_p, _⟩ :=
    twoPieceMixture_props ht (by linarith) (by linarith) (by linarith) hA_gt (by linarith) hmean₀
  set p := uniformMixture ![1 - t, t] ![-(1 + s), A - 1] ![1 - s, A + 1]
  have hstd : stdTrimmed n δ p = TauCeti.Probability.uniformMeasure (-(1 + s)) (1 - s) := by
    rw [stdTrimmed_def]; exact htrim_p
  have hmean_trim : distMean (stdTrimmed n δ p) = -s := by
    rw [hstd, distMean_def, TauCeti.Probability.integral_id_uniformMeasure (by linarith)]; ring
  have hstd_trim : distStdDev (stdTrimmed n δ p) = σ₀ := by
    rw [hstd, distStdDev_def, TauCeti.Probability.variance_id_uniformMeasure (by linarith),
      show ((1 - s) - -(1 + s)) ^ 2 / 12 = (1 / 3 : ℝ) by ring, one_div, Real.sqrt_inv, ← one_div]
  have hshift : |distMean p - distMean (stdTrimmed n δ p)| = s := by
    rw [hmean_p, hmean_trim, zero_sub, neg_neg, abs_of_pos hs_pos]
  have h45_eq : 4.5 * Real.log (1 / δ) / (n : ℝ) = 4.5 * u := mul_div_assoc _ _ _
  have hnot_case1 : ¬ isLargeMeanShiftCase p n δ := by
    rw [isLargeMeanShiftCase_iff, hstd_trim, hshift, h45_eq, hs_def, not_lt]
    nlinarith [mul_pos hσ₀_pos (Real.sqrt_pos.mpr (by positivity : 0 < 4.5 * u))]
  have hq_le := caseTwoPartner_mean_sub_le hp hn hδ0 hδ1 (by linarith : t ≤ 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num : (1 / 8 : ℝ) ≤ 0.45)
  rw [hstd_trim] at hq_le
  have herr : errorFn n δ p = (198 / 100 : ℝ) * σ₀ * Real.sqrt (4.5 * u) := by
    rw [errorFn_def, hshift, hstd_trim, h45_eq, hs_def]; ring
  have hsqrt45 : (21 / 10 : ℝ) * Real.sqrt u < Real.sqrt (4.5 * u) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 21 / 10), ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  have hstrict : (1 / 8 : ℝ) * σ₀ * Real.sqrt u < (1 / 32 : ℝ) * errorFn n δ p := by
    rw [herr]; nlinarith [mul_pos hσ₀_pos (Real.sqrt_pos.mpr hu0)]
  exact ⟨p, hp, hnot_case1, by simp [indistinguishablePartner_def, hnot_case1],
    hq_le.trans_lt hstrict⟩

/-- Concrete atomless finite-mean counterexample witness in the small-mean-shift regime (`¬`
`isLargeMeanShiftCase`) whose `caseTwoPartner` at target factor `1 / 8` has mean shift strictly
below `(1 / 32) * errorFn n δ p`. -/
theorem exists_caseTwo_mean_shift_lt_one_div_32 :
    ∃ (n : ℕ) (δ : ℝ) (p : Measure ℝ),
      0 < n ∧ 0 < δ ∧ δ < 1 ∧ stdTrimLevel n δ ∈ Ioo 0 (1 / 2) ∧
        IsAtomlessFiniteMeanDist p ∧ ¬ isLargeMeanShiftCase p n δ ∧
        indistinguishablePartner p n δ (1 / 8) = caseTwoPartner p n δ (1 / 8) ∧
        |distMean (caseTwoPartner p n δ (1 / 8)) - distMean p| <
          (1 / 32 : ℝ) * errorFn n δ p := by
  obtain ⟨hn, hδ0, hδ1, hld, ht⟩ := concreteParams_2000
  obtain ⟨p, hp, hcase, hind, hlt⟩ :=
    exists_caseTwo_mean_shift_lt_one_div_32_of_le hn hδ0 hδ1 hld
  exact ⟨2000, Real.exp (-2), p, hn, hδ0, hδ1, ht, hp, hcase, hind, hlt⟩

/-- For every threshold `c > 0`, there exist sample size `n > 0`, failure probability `δ ∈ (0, c]`
with `log (1 / δ) / n ≤ c`, and an atomless finite-mean distribution `p` in the small-mean-shift
regime violating the `(1 / 32) * errorFn n δ p` lower bound at target factor `1 / 8`. -/
theorem not_exists_small_const_caseTwo_one_div_32 :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (δ : ℝ) (p : Measure ℝ),
      0 < n → 0 < δ → δ ≤ c → Real.log (1 / δ) / (n : ℝ) ≤ c →
        IsAtomlessFiniteMeanDist p → ¬ isLargeMeanShiftCase p n δ →
          (1 / 32 : ℝ) * errorFn n δ p ≤
            |distMean (caseTwoPartner p n δ (1 / 8)) - distMean p| := by
  rintro ⟨c, hc, hall⟩
  obtain ⟨n, δ, hn, hδ0, hδ1, hδc, hld_c, hld_1000⟩ := exists_small_regime_params hc
  obtain ⟨p, hp, hcase, _, hlt⟩ :=
    exists_caseTwo_mean_shift_lt_one_div_32_of_le hn hδ0 hδ1 hld_1000
  exact hlt.not_ge (hall n δ p hn hδ0 hδc hld_c hp hcase)

/-! ### 3. Omitted Trimmed-Mean Offset in Interval Comparison
(`\label{lem:q-one-interval-vs-true-interval}`, first bullet) -/

private theorem exists_q_one_interval_bullet_one_of_le {n : ℕ} {δ : ℝ} (hn : 0 < n)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hld : Real.log (1 / δ) / (n : ℝ) ≤ 1 / 1000) :
    ∃ p q : Measure ℝ, IsAtomlessFiniteMeanDist p ∧ IsAtomlessFiniteMeanDist q ∧
      distMean p = 0 ∧ trimmingRadius p (stdTrimLevel n δ) = 1 ∧
      q ≤ ENNReal.ofReal 2 • p ∧ (∀ᵐ x ∂p, q.rnDeriv p x ≤ 2) ∧ |distMean q| ≤ 1 / 4 ∧
      (let rq := trimmingRadius q (realTrimLevel ((n : ℝ) / 3) δ)
       Icc (distMean q - rq) (distMean q + rq) ⊆ Icc (-1) 1 ∧
         |distMean p - distMean q| +
             Real.sqrt (3 / 5) * distStdDev (stdTrimmed n δ p) *
               Real.sqrt (4.5 * Real.log (1 / δ) / (n : ℝ)) <
           |(∫ x in Icc (-1) 1, (x - distMean q) ∂q) -
             (∫ x in Icc (distMean q - rq) (distMean q + rq), (x - distMean q) ∂q)|) := by
  obtain ⟨hu0, ht_eq, ht0, ht_ub, ht, ht₃_eq, ht₃⟩ := smallRegime_trim_bounds hn hδ0 hδ1 hld
  set u : ℝ := Real.log (1 / δ) / (n : ℝ)
  set t : ℝ := stdTrimLevel n δ
  set t₃ : ℝ := realTrimLevel ((n : ℝ) / 3) δ
  set η : ℝ := t / 10 with hη_def
  have hη0 : 0 < η := by positivity
  set M : ℝ := (1 - t) * (1 - η / 2) / t
  have hM_gt : 1 ≤ M - η / 2 := by
    have hlt : (1 + η / 2) * t < (1 - t) * (1 - η / 2) := by nlinarith [hη_def]
    linarith [(lt_div_iff₀ ht0).mpr hlt]
  have hmean₀ :
      (1 - t) * ((-1 + (-1 + η)) / 2) + t * (((M - η / 2) + (M + η / 2)) / 2) = 0 := by
    dsimp [M]; field_simp [ht0.ne']; ring
  obtain ⟨hp, hmean_p, hrad_p, htrim_p, hrest_I1⟩ :=
    twoPieceMixture_props ht zero_le_one (by linarith) (by linarith [hη_def]) hM_gt
      (by linarith) hmean₀
  set p := uniformMixture ![1 - t, t] ![-1, M - η / 2] ![-1 + η, M + η / 2]
  have := hp.isProbabilityMeasure; have := hp.nullSingletonClass
  have hq_le : p ≤ ENNReal.ofReal 2 • p := by
    refine Measure.le_iff.mpr fun s _ ↦ ?_
    rw [smul_apply, smul_eq_mul]
    exact le_mul_of_one_le_left' (by norm_num)
  have hrn : ∀ᵐ x ∂p, p.rnDeriv p x ≤ 2 := rnDeriv_le_two_of_le_two_smul hq_le
  have hmean_q_le : |distMean p| ≤ 1 / 4 := by rw [hmean_p, abs_zero]; norm_num
  set rq : ℝ := trimmingRadius p t₃
  have hp_I1 : p.real (Icc (-1) 1) = 1 - t := by
    have h := measureReal_Icc_trimmingRadius (p := p) ht
    rwa [hmean_p, hrad_p, zero_sub, zero_add] at h
  have hrq_le : rq ≤ 1 := by
    refine trimmingRadius_le_of_le_measureReal p zero_le_one ?_
    rw [hmean_p, zero_sub, zero_add, hp_I1]; linarith
  have hIq_sub : Icc (distMean p - rq) (distMean p + rq) ⊆ Icc (-1) 1 := by
    rw [hmean_p, zero_sub, zero_add]
    exact fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  set I₁ : Set ℝ := Icc (-1) 1
  set I_q : Set ℝ := Icc (distMean p - rq) (distMean p + rq)
  set S : Set ℝ := I₁ \ I_q
  have hm_S : MeasurableSet S := measurableSet_Icc.diff measurableSet_Icc
  have hp_Iq : p.real I_q = 1 - 3 * t := by
    rw [← ht₃_eq]; exact measureReal_Icc_trimmingRadius (p := p) ht₃
  have hp_S : p.real S = 2 * t := by
    rw [measureReal_sdiff hIq_sub measurableSet_Icc, hp_I1, hp_Iq]; ring
  have hp_int : Integrable (fun x : ℝ ↦ x) p := hp.integrable_id
  have hdiff_int :
      (∫ x in I₁, (x - distMean p) ∂p) - (∫ x in I_q, (x - distMean p) ∂p) = ∫ x in S, x ∂p := by
    simp only [hmean_p, sub_zero]
    have hunion := setIntegral_union (s := S) (t := I_q) disjoint_sdiff_self_left
      measurableSet_Icc hp_int.integrableOn hp_int.integrableOn
    rw [sdiff_union_of_subset hIq_sub] at hunion
    linarith
  have hae_S : ∀ᵐ x ∂p.restrict S, x ≤ -1 / 2 := by
    have hrest_S : p.restrict S = (p.restrict I₁).restrict S := by
      rw [Measure.restrict_restrict hm_S, inter_eq_left.mpr sdiff_subset]
    rw [hrest_S, show I₁ = Icc (-1 : ℝ) 1 from rfl, hrest_I1]
    refine ae_restrict_of_ae (ae_of_ae_smul _ ?_)
    filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with x hx
    linarith [hx.2, hη_def]
  have hint_le : ∫ x in S, x ∂p ≤ -t := by
    calc ∫ x in S, x ∂p ≤ ∫ _ in S, (-1 / 2 : ℝ) ∂p :=
          integral_mono_ae hp_int.integrableOn (integrable_const _) hae_S
      _ = -t := by rw [setIntegral_const, hp_S, smul_eq_mul]; ring
  have hlhs_ge :
      t ≤ |(∫ x in I₁, (x - distMean p) ∂p) - (∫ x in I_q, (x - distMean p) ∂p)| := by
    rw [hdiff_int]
    exact (by linarith : t ≤ -∫ x in S, x ∂p).trans (neg_le_abs _)
  have hstd_le : distStdDev (stdTrimmed n δ p) ≤ η := by
    rw [stdTrimmed_def, htrim_p, distStdDev_def,
      TauCeti.Probability.variance_id_uniformMeasure (by linarith)]
    exact Real.sqrt_le_iff.mpr ⟨hη0.le, by nlinarith⟩
  have hsqrt35 : Real.sqrt (3 / 5) ≤ 1 := Real.sqrt_le_one.mpr (by norm_num)
  have hsqrt45 : Real.sqrt (4.5 * u) ≤ 1 :=
    Real.sqrt_le_one.mpr (by rw [ht_eq] at ht_ub; linarith)
  have hrhs_lt :
      |distMean p - distMean p| +
          Real.sqrt (3 / 5) * distStdDev (stdTrimmed n δ p) * Real.sqrt (4.5 * u) < t := by
    rw [sub_self, abs_zero, zero_add]
    have := distStdDev_nonneg (stdTrimmed n δ p)
    have hmul :
        Real.sqrt (3 / 5) * distStdDev (stdTrimmed n δ p) * Real.sqrt (4.5 * u) ≤ 1 * η * 1 := by
      gcongr
    linarith [hη_def]
  refine ⟨p, p, hp, hp, hmean_p, hrad_p, hq_le, hrn, hmean_q_le, hIq_sub, ?_⟩
  rw [show 4.5 * Real.log (1 / δ) / (n : ℝ) = 4.5 * u by dsimp [u]; ring]
  exact hrhs_lt.trans_le hlhs_ge

/-- Concrete counterexample witness on `Measure ℝ` showing that when `[μ_q - r_q, μ_q + r_q] ⊆`
`[-1, 1]`, the integral difference between `[-1, 1]` and `[μ_q - r_q, μ_q + r_q]` can strictly
exceed `|μ_p - μ_q| + √(3 / 5) * σ_{p^*_n} * √(4.5 * log (1 / δ) / n)`. -/
theorem exists_q_one_interval_bullet_one_counterexample :
    ∃ (n : ℕ) (δ : ℝ) (p q : Measure ℝ),
      0 < n ∧ 0 < δ ∧ δ < 1 ∧ IsAtomlessFiniteMeanDist p ∧ IsAtomlessFiniteMeanDist q ∧
        distMean p = 0 ∧ trimmingRadius p (stdTrimLevel n δ) = 1 ∧
        q ≤ ENNReal.ofReal 2 • p ∧ (∀ᵐ x ∂p, q.rnDeriv p x ≤ 2) ∧ |distMean q| ≤ 1 / 4 ∧
        (let rq := trimmingRadius q (realTrimLevel ((n : ℝ) / 3) δ)
         Icc (distMean q - rq) (distMean q + rq) ⊆ Icc (-1) 1 ∧
           |distMean p - distMean q| +
               Real.sqrt (3 / 5) * distStdDev (stdTrimmed n δ p) *
                 Real.sqrt (4.5 * Real.log (1 / δ) / (n : ℝ)) <
             |(∫ x in Icc (-1) 1, (x - distMean q) ∂q) -
               (∫ x in Icc (distMean q - rq) (distMean q + rq), (x - distMean q) ∂q)|) := by
  obtain ⟨hn, hδ0, hδ1, hld, _⟩ := concreteParams_2000
  obtain ⟨p, q, hp, hq, hm, hr, hdom, hrn, hmq, hsub, hlt⟩ :=
    exists_q_one_interval_bullet_one_of_le hn hδ0 hδ1 hld
  exact ⟨2000, Real.exp (-2), p, q, hn, hδ0, hδ1, hp, hq, hm, hr, hdom, hrn, hmq, hsub, hlt⟩

/-- For every threshold `c > 0`, there exist `n > 0`, `δ ∈ (0, c]` with `log (1 / δ) / n ≤ c`, and
atomless finite-mean distributions `p, q` satisfying all centered unit-radius hypotheses with
`[μ_q - r_q, μ_q + r_q] ⊆ [-1, 1]` that violate the unshifted `|μ_p - μ_q| + √(3 / 5) * σ_{p^*_n}`
`* √(4.5 * log (1 / δ) / n)` upper bound. -/
theorem not_exists_small_const_q_one_interval_bullet_one :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (δ : ℝ) (p q : Measure ℝ),
      0 < n → 0 < δ → δ ≤ c → Real.log (1 / δ) / (n : ℝ) ≤ c →
        IsAtomlessFiniteMeanDist p → IsAtomlessFiniteMeanDist q →
        distMean p = 0 → trimmingRadius p (stdTrimLevel n δ) = 1 →
        q ≤ ENNReal.ofReal 2 • p → (∀ᵐ x ∂p, q.rnDeriv p x ≤ 2) → |distMean q| ≤ 1 / 4 →
        (let rq := trimmingRadius q (realTrimLevel ((n : ℝ) / 3) δ)
         Icc (distMean q - rq) (distMean q + rq) ⊆ Icc (-1) 1 →
           |(∫ x in Icc (-1) 1, (x - distMean q) ∂q) -
               (∫ x in Icc (distMean q - rq) (distMean q + rq), (x - distMean q) ∂q)| ≤
             |distMean p - distMean q| +
               Real.sqrt (3 / 5) * distStdDev (stdTrimmed n δ p) *
                 Real.sqrt (4.5 * Real.log (1 / δ) / (n : ℝ))) := by
  rintro ⟨c, hc, hall⟩
  obtain ⟨n, δ, hn, hδ0, hδ1, hδc, hld_c, hld_1000⟩ := exists_small_regime_params hc
  obtain ⟨p, q, hp, hq, hm, hr, hdom, hrn, hmq, hsub, hlt⟩ :=
    exists_q_one_interval_bullet_one_of_le hn hδ0 hδ1 hld_1000
  exact hlt.not_ge (hall n δ p q hn hδ0 hδc hld_c hp hq hm hr hdom hrn hmq hsub)

/-! ### 4. Second Inequality in Exterior Interval Comparison
(`\label{lem:q-one-interval-vs-true-interval}`, second bullet) -/

private theorem integral_sq_uniformMeasure_le {a b B : ℝ} (hab : a < b) (hB0 : 0 ≤ B)
    (hB : ∀ x ∈ Ioc a b, |x| ≤ B) :
    ∫ x, x ^ 2 ∂TauCeti.Probability.uniformMeasure a b ≤ B ^ 2 := by
  have := TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  have h1 : Integrable (fun x : ℝ ↦ x ^ 2) (TauCeti.Probability.uniformMeasure a b) :=
    integrable_continuous_uniformMeasure a b (continuous_pow 2)
  calc ∫ x, x ^ 2 ∂TauCeti.Probability.uniformMeasure a b
      ≤ ∫ _, B ^ 2 ∂TauCeti.Probability.uniformMeasure a b := by
        refine integral_mono_ae h1 (integrable_const _) ?_
        filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with x hx
        exact sq_le_sq.mpr ((hB x hx).trans (abs_of_nonneg hB0).symm.le)
    _ = B ^ 2 := by rw [integral_const, probReal_univ, one_smul]

private noncomputable def extCenter (t : ℝ) : ℝ :=
  (4 / 5 : ℝ) * t * (1 - t / 20) / (1 - (9 / 5 : ℝ) * t)
private noncomputable def extA (t : ℝ) : Fin 4 → ℝ :=
  ![-3 - 3 * (t / 10), 1, -1, extCenter t - t / 20]
private noncomputable def extB (t : ℝ) : Fin 4 → ℝ :=
  ![-3, 1 + t / 10, -1 + t / 10, extCenter t + t / 20]
private noncomputable def extWp (t : ℝ) : Fin 4 → ℝ :=
  ![(1 / 4 : ℝ) * t, (3 / 4 : ℝ) * t, (4 / 5 : ℝ) * t, 1 - (9 / 5 : ℝ) * t]
private noncomputable def extWq (t : ℝ) : Fin 4 → ℝ :=
  ![0, (3 / 2 : ℝ) * t, (8 / 5 : ℝ) * t, 1 - (31 / 10 : ℝ) * t]

private theorem extCenter_bounds {t : ℝ} (ht0 : 0 < t) (ht_ub : t ≤ 9 / 20000) :
    (1 - (9 / 5 : ℝ) * t) * extCenter t = (4 / 5 : ℝ) * t * (1 - t / 20) ∧
      (3 / 4 : ℝ) * t < extCenter t ∧ extCenter t < t := by
  have hden : 0 < 1 - (9 / 5 : ℝ) * t := by linarith
  have heq : (1 - (9 / 5 : ℝ) * t) * extCenter t = (4 / 5 : ℝ) * t * (1 - t / 20) :=
    mul_div_cancel₀ _ hden.ne'
  exact ⟨heq, by nlinarith, by nlinarith⟩

private theorem extEndpoints_lt {t : ℝ} (ht0 : 0 < t) : ∀ i, extA t i < extB t i :=
  forall_fin_four (by dsimp [extA, extB]; linarith) (by dsimp [extA, extB]; linarith)
    (by dsimp [extA, extB]; linarith) (by dsimp [extA, extB]; linarith)
private theorem extWp_nonneg {t : ℝ} (ht0 : 0 < t) (ht_ub : t ≤ 9 / 20000) : ∀ i, 0 ≤ extWp t i :=
  forall_fin_four (by dsimp [extWp]; linarith) (by dsimp [extWp]; linarith)
    (by dsimp [extWp]; linarith) (by dsimp [extWp]; linarith)
private theorem extWp_sum (t : ℝ) : ∑ i, extWp t i = 1 := by
  rw [Fin.sum_univ_four]; dsimp [extWp]; ring
private theorem extWq_nonneg {t : ℝ} (ht0 : 0 < t) (ht_ub : t ≤ 9 / 20000) : ∀ i, 0 ≤ extWq t i :=
  forall_fin_four (by dsimp [extWq]; exact le_rfl) (by dsimp [extWq]; linarith)
    (by dsimp [extWq]; linarith) (by dsimp [extWq]; linarith)
private theorem extWq_sum (t : ℝ) : ∑ i, extWq t i = 1 := by
  rw [Fin.sum_univ_four]; dsimp [extWq]; ring

private theorem extP_props {t : ℝ} (ht0 : 0 < t) (ht_ub : t ≤ 9 / 20000) :
    let p := uniformMixture (extWp t) (extA t) (extB t)
    IsAtomlessFiniteMeanDist p ∧ distMean p = 0 ∧ trimmingRadius p t = 1 ∧
      distMean (trimmedDist p t) = 0 ∧ variance id (trimmedDist p t) ≤ (85 / 100 : ℝ) * t := by
  intro p
  have ht : t ∈ Ioo 0 1 := ⟨ht0, by linarith⟩
  have h1t : 0 < 1 - t := by linarith
  have hden : 0 < 1 - (9 / 5 : ℝ) * t := by linarith
  obtain ⟨hm_eq, hm_gt, hm_lt⟩ := extCenter_bounds ht0 ht_ub
  have hrat_le :
      ((4 / 5 : ℝ) * t + (1 - (9 / 5 : ℝ) * t) * (4 * t ^ 2)) / (1 - t) ≤ (85 / 100 : ℝ) * t := by
    rw [div_le_iff₀ h1t]; nlinarith
  have hab := extEndpoints_lt ht0
  have hw_p := extWp_nonneg ht0 ht_ub
  have hsum_p := extWp_sum t
  have hp : IsAtomlessFiniteMeanDist p := isAtomlessFiniteMeanDist_uniformMixture hw_p hsum_p hab
  have := hp.isProbabilityMeasure; have := hp.nullSingletonClass
  have hmean_p : distMean p = 0 := by
    rw [distMean_uniformMixture hw_p hab, Fin.sum_univ_four]
    dsimp [extWp, extA, extB]; linarith [hm_eq]
  have hrad_p : trimmingRadius p t = 1 := by
    refine trimmingRadius_eq_of_bounds ht zero_le_one ?_ fun r hr hrl ↦ ?_
    · rw [hmean_p, zero_sub, zero_add, measureReal_uniformMixture hw_p, Fin.sum_univ_four]
      rw [uniformMeasure_real_Icc_eq_zero_of_disjoint (Or.inr (by dsimp [extB]; norm_num)),
        uniformMeasure_real_Icc_eq_zero_of_disjoint (Or.inl (by dsimp [extA]; norm_num)),
        uniformMeasure_real_Icc_eq_one_of_subset (hab 2) (by dsimp [extA]; exact le_rfl)
          (by dsimp [extB]; linarith),
        uniformMeasure_real_Icc_eq_one_of_subset (hab 3) (by dsimp [extA]; linarith)
          (by dsimp [extB]; linarith)]
      dsimp [extWp]; linarith
    · rw [hmean_p, zero_sub, zero_add, measureReal_uniformMixture hw_p, Fin.sum_univ_four]
      rw [uniformMeasure_real_Icc_eq_zero_of_disjoint (Or.inr (by dsimp [extB]; linarith)),
        uniformMeasure_real_Icc_eq_zero_of_disjoint (Or.inl (by dsimp [extA]; linarith))]
      have hlt2 := mul_lt_mul_of_pos_left
        (uniformMeasure_real_Icc_lt_one (hab 2) (c := -r) (d := r)
          (Or.inl (by dsimp [extA]; linarith)))
        (by positivity : 0 < (4 / 5 : ℝ) * t)
      have hle3 := mul_le_mul_of_nonneg_left
        (uniformMeasure_real_Icc_le_one (hab 3) (c := -r) (d := r)) hden.le
      dsimp [extWp]; linarith
  have hI : trimmedInterval p t = Icc (-1) 1 := by
    rw [trimmedInterval_def, hmean_p, hrad_p, zero_sub, zero_add]
  have hsplit : ∀ i : Fin 4, (-1 ≤ extA t i ∧ extB t i ≤ 1) ∨ (1 ≤ extA t i ∨ extB t i ≤ -1) :=
    forall_fin_four (Or.inr (Or.inr (by dsimp [extB]; norm_num)))
      (Or.inr (Or.inl (by dsimp [extA]; exact le_rfl)))
      (Or.inl ⟨by dsimp [extA]; exact le_rfl, by dsimp [extB]; linarith⟩)
      (Or.inl ⟨by dsimp [extA]; linarith, by dsimp [extB]; linarith⟩)
  set w_s : Fin 4 → ℝ :=
    fun i ↦ if -1 ≤ extA t i ∧ extB t i ≤ 1 then extWp t i / (1 - t) else 0
  have hw_s : ∀ i, 0 ≤ w_s i := fun i ↦ by
    dsimp [w_s]; split_ifs
    · exact div_nonneg (hw_p i) h1t.le
    · exact le_rfl
  have hws0 : w_s 0 = 0 := by
    dsimp [w_s, extA, extB]; exact ite_eq_right_iff.mpr fun ⟨h, _⟩ ↦ absurd h (by linarith)
  have hws1 : w_s 1 = 0 := by
    dsimp [w_s, extA, extB]; exact ite_eq_right_iff.mpr fun ⟨_, h⟩ ↦ absurd h (by linarith)
  have hws2 : w_s 2 = (4 / 5 : ℝ) * t / (1 - t) := by
    dsimp [w_s, extWp, extA, extB]
    exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨le_rfl, by linarith⟩ h
  have hws3 : w_s 3 = (1 - (9 / 5 : ℝ) * t) / (1 - t) := by
    dsimp [w_s, extWp, extA, extB]
    exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨by linarith, by linarith⟩ h
  have htrim_eq : trimmedDist p t = uniformMixture w_s (extA t) (extB t) :=
    trimmedDist_uniformMixture hw_p hsum_p hab ht hI hsplit
  have hmean_std : distMean (trimmedDist p t) = 0 := by
    rw [htrim_eq, distMean_uniformMixture hw_s hab, Fin.sum_univ_four, hws0, hws1, hws2, hws3]
    dsimp [extA, extB]
    have hnum : (4 / 5 : ℝ) * t * ((-1 + (-1 + t / 10)) / 2) +
        (1 - (9 / 5 : ℝ) * t) *
          ((extCenter t - t / 20 + (extCenter t + t / 20)) / 2) = 0 := by linarith [hm_eq]
    calc _ = ((4 / 5 : ℝ) * t * ((-1 + (-1 + t / 10)) / 2) +
          (1 - (9 / 5 : ℝ) * t) *
            ((extCenter t - t / 20 + (extCenter t + t / 20)) / 2)) / (1 - t) := by ring
      _ = 0 := by rw [hnum, zero_div]
  have hvar_std : variance id (trimmedDist p t) ≤ (85 / 100 : ℝ) * t := by
    have := isProbabilityMeasure_trimmedDist (p := p) ht
    have hv := variance_id_le_integral_sub_sq (memLp_id_trimmedDist p t) 0
    simp only [sub_zero] at hv
    have hrhs_int :
        ∫ x, x ^ 2 ∂trimmedDist p t =
          (4 / 5 : ℝ) * t / (1 - t) *
              ∫ x, x ^ 2 ∂TauCeti.Probability.uniformMeasure (extA t 2) (extB t 2) +
            (1 - (9 / 5 : ℝ) * t) / (1 - t) *
              ∫ x, x ^ 2 ∂TauCeti.Probability.uniformMeasure (extA t 3) (extB t 3) := by
      rw [htrim_eq, integral_uniformMixture_continuous hw_s (continuous_pow 2),
        Fin.sum_univ_four, hws0, hws1, hws2, hws3, zero_mul, zero_mul, zero_add, zero_add]
    rw [hrhs_int] at hv
    have hsq2 : ∫ x, x ^ 2 ∂TauCeti.Probability.uniformMeasure (extA t 2) (extB t 2) ≤ 1 ^ 2 :=
      integral_sq_uniformMeasure_le (hab 2) zero_le_one fun x hx ↦
        abs_le.mpr ⟨by dsimp [extA] at hx; linarith [hx.1],
          by dsimp [extB] at hx; linarith [hx.2]⟩
    have hsq3 :
        ∫ x, x ^ 2 ∂TauCeti.Probability.uniformMeasure (extA t 3) (extB t 3) ≤ (2 * t) ^ 2 :=
      integral_sq_uniformMeasure_le (hab 3) (by positivity) fun x hx ↦
        abs_le.mpr ⟨by dsimp [extA] at hx; linarith [hx.1],
          by dsimp [extB] at hx; linarith [hx.2]⟩
    have hws2_nn : 0 ≤ (4 / 5 : ℝ) * t / (1 - t) := div_nonneg (by positivity) h1t.le
    have hws3_nn : 0 ≤ (1 - (9 / 5 : ℝ) * t) / (1 - t) := div_nonneg hden.le h1t.le
    have hsum_le :
        (4 / 5 : ℝ) * t / (1 - t) *
            ∫ x, x ^ 2 ∂TauCeti.Probability.uniformMeasure (extA t 2) (extB t 2) +
          (1 - (9 / 5 : ℝ) * t) / (1 - t) *
            ∫ x, x ^ 2 ∂TauCeti.Probability.uniformMeasure (extA t 3) (extB t 3) ≤
        ((4 / 5 : ℝ) * t + (1 - (9 / 5 : ℝ) * t) * (4 * t ^ 2)) / (1 - t) := by
      calc _ ≤ (4 / 5 : ℝ) * t / (1 - t) * 1 ^ 2 +
            (1 - (9 / 5 : ℝ) * t) / (1 - t) * (2 * t) ^ 2 := by gcongr
        _ = ((4 / 5 : ℝ) * t + (1 - (9 / 5 : ℝ) * t) * (4 * t ^ 2)) / (1 - t) := by ring
    exact hv.trans (hsum_le.trans hrat_le)
  exact ⟨hp, hmean_p, hrad_p, hmean_std, hvar_std⟩

private theorem extQ_props {t : ℝ} (ht0 : 0 < t) (ht_ub : t ≤ 9 / 20000) :
    let p := uniformMixture (extWp t) (extA t) (extB t)
    let q := uniformMixture (extWq t) (extA t) (extB t)
    IsAtomlessFiniteMeanDist q ∧ q ≤ ENNReal.ofReal 2 • p ∧ (∀ᵐ x ∂p, q.rnDeriv p x ≤ 2) ∧
      |distMean q| ≤ 1 / 4 ∧
      ¬ (Icc (distMean q - trimmingRadius q (3 * t))
          (distMean q + trimmingRadius q (3 * t)) ⊆ Icc (-1) 1) := by
  intro p q
  obtain ⟨_, hm_gt, hm_lt⟩ := extCenter_bounds ht0 ht_ub
  have hmq_simp :
      extWq t 0 * ((extA t 0 + extB t 0) / 2) + extWq t 1 * ((extA t 1 + extB t 1) / 2) +
          extWq t 2 * ((extA t 2 + extB t 2) / 2) + extWq t 3 * ((extA t 3 + extB t 3) / 2) =
        -(1 / 10 : ℝ) * t + (31 / 200 : ℝ) * t ^ 2 + (1 - (31 / 10 : ℝ) * t) * extCenter t := by
    dsimp [extWq, extA, extB]; ring
  have hmq_arith :
      (3 / 5 : ℝ) * t <
          -(1 / 10 : ℝ) * t + (31 / 200 : ℝ) * t ^ 2 + (1 - (31 / 10 : ℝ) * t) * extCenter t ∧
        -(1 / 10 : ℝ) * t + (31 / 200 : ℝ) * t ^ 2 +
            (1 - (31 / 10 : ℝ) * t) * extCenter t < 4 * t :=
    ⟨by nlinarith, by nlinarith⟩
  have hab := extEndpoints_lt ht0
  have hw_p := extWp_nonneg ht0 ht_ub
  have hw_q := extWq_nonneg ht0 ht_ub
  have hp := isAtomlessFiniteMeanDist_uniformMixture hw_p (extWp_sum t) hab
  have hq := isAtomlessFiniteMeanDist_uniformMixture hw_q (extWq_sum t) hab
  have := hp.isProbabilityMeasure; have := hq.isProbabilityMeasure; have := hq.nullSingletonClass
  have hle_wq : ∀ i, extWq t i ≤ 2 * extWp t i :=
    forall_fin_four (by dsimp [extWp, extWq]; linarith) (by dsimp [extWp, extWq]; linarith)
      (by dsimp [extWp, extWq]; linarith) (by dsimp [extWp, extWq]; linarith)
  have hdom : q ≤ ENNReal.ofReal 2 • p := uniformMixture_le_two_smul hle_wq
  have hrn : ∀ᵐ x ∂p, q.rnDeriv p x ≤ 2 := rnDeriv_le_two_of_le_two_smul hdom
  have hmean_q_bounds : (3 / 5 : ℝ) * t < distMean q ∧ distMean q < 4 * t := by
    rw [distMean_uniformMixture hw_q hab, Fin.sum_univ_four, hmq_simp]; exact hmq_arith
  have hmean_q_le : |distMean q| ≤ 1 / 4 :=
    abs_le.mpr ⟨by linarith [hmean_q_bounds.1], by linarith [hmean_q_bounds.2]⟩
  have ht₃ : 3 * t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  set rq := trimmingRadius q (3 * t)
  have hnot_sub : ¬ (Icc (distMean q - rq) (distMean q + rq) ⊆ Icc (-1) 1) := by
    intro hsub
    have hrq0 : 0 ≤ rq := trimmingRadius_nonneg q (3 * t)
    have hright : distMean q + rq ≤ 1 := (hsub ⟨by linarith, le_rfl⟩).2
    have hleft : -1 + t / 10 < distMean q - rq := by linarith [hmean_q_bounds.1]
    have hmass := measureReal_Icc_trimmingRadius (p := q) ht₃
    rw [measureReal_uniformMixture hw_q, Fin.sum_univ_four] at hmass
    have hz1 : (TauCeti.Probability.uniformMeasure (extA t 1) (extB t 1)).real
        (Icc (distMean q - rq) (distMean q + rq)) = 0 :=
      uniformMeasure_real_Icc_eq_zero_of_disjoint (Or.inl (by dsimp [extA]; exact hright))
    have hz2 : (TauCeti.Probability.uniformMeasure (extA t 2) (extB t 2)).real
        (Icc (distMean q - rq) (distMean q + rq)) = 0 :=
      uniformMeasure_real_Icc_eq_zero_of_disjoint (Or.inr (by dsimp [extB]; exact hleft.le))
    have hle3 := mul_le_mul_of_nonneg_left
      (uniformMeasure_real_Icc_le_one (hab 3) (c := distMean q - rq) (d := distMean q + rq))
      (by linarith : 0 ≤ 1 - (31 / 10 : ℝ) * t)
    rw [hz1, hz2] at hmass
    dsimp [extWq] at hmass
    linarith
  exact ⟨hq, hdom, hrn, hmean_q_le, hnot_sub⟩

private theorem exists_q_one_interval_bullet_two_second_ineq_of_le {n : ℕ} {δ : ℝ} (hn : 0 < n)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hld : Real.log (1 / δ) / (n : ℝ) ≤ 1 / 1000) :
    ∃ p q : Measure ℝ, IsAtomlessFiniteMeanDist p ∧ IsAtomlessFiniteMeanDist q ∧
      distMean p = 0 ∧ trimmingRadius p (stdTrimLevel n δ) = 1 ∧
      q ≤ ENNReal.ofReal 2 • p ∧ (∀ᵐ x ∂p, q.rnDeriv p x ≤ 2) ∧ |distMean q| ≤ 1 / 4 ∧
      ¬ (Icc (distMean q - trimmingRadius q (realTrimLevel ((n : ℝ) / 3) δ))
          (distMean q + trimmingRadius q (realTrimLevel ((n : ℝ) / 3) δ)) ⊆ Icc (-1) 1) ∧
      2 * errorFn n δ p < 2.8125 * Real.log (1 / δ) / (n : ℝ) := by
  obtain ⟨_, _, ht0, ht_ub, _, ht₃_eq, _⟩ := smallRegime_trim_bounds hn hδ0 hδ1 hld
  set t : ℝ := stdTrimLevel n δ
  obtain ⟨hp, hmean_p, hrad_p, hmean_std, hvar_std⟩ := extP_props ht0 ht_ub
  obtain ⟨hq, hdom, hrn, hmean_q_le, hnot_sub⟩ := extQ_props ht0 ht_ub
  set p := uniformMixture (extWp t) (extA t) (extB t)
  set q := uniformMixture (extWq t) (extA t) (extB t)
  rw [← ht₃_eq] at hnot_sub
  have herr_lt : 2 * errorFn n δ p < 2.8125 * Real.log (1 / δ) / (n : ℝ) := by
    have h45u : 4.5 * Real.log (1 / δ) / (n : ℝ) = 10 * t := by
      change _ = 10 * stdTrimLevel n δ; rw [stdTrimLevel_def]; ring
    have h28125 : 2.8125 * Real.log (1 / δ) / (n : ℝ) = (25 / 4 : ℝ) * t := by
      change _ = (25 / 4 : ℝ) * stdTrimLevel n δ; rw [stdTrimLevel_def]; ring
    rw [errorFn_def, stdTrimmed_def, hmean_p, hmean_std, sub_self, abs_zero, zero_add,
      distStdDev_def, h45u, h28125]
    have hsd_le : Real.sqrt (variance id (trimmedDist p t)) ≤ Real.sqrt ((85 / 100 : ℝ) * t) :=
      Real.sqrt_le_sqrt hvar_std
    have hprod_le :
        2 * (Real.sqrt (variance id (trimmedDist p t)) * Real.sqrt (10 * t)) ≤
          2 * (Real.sqrt ((85 / 100 : ℝ) * t) * Real.sqrt (10 * t)) := by gcongr
    have hprod_eq :
        Real.sqrt ((85 / 100 : ℝ) * t) * Real.sqrt (10 * t) = Real.sqrt (17 / 2) * t := by
      rw [← Real.sqrt_mul (by positivity),
        show (85 / 100 : ℝ) * t * (10 * t) = (17 / 2 : ℝ) * t ^ 2 by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq ht0.le]
    have hsqrt_lt : Real.sqrt (17 / 2) < 25 / 8 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    linarith [mul_lt_mul_of_pos_right hsqrt_lt ht0]
  exact ⟨p, q, hp, hq, hmean_p, hrad_p, hdom, hrn, hmean_q_le, hnot_sub, herr_lt⟩

/-- Concrete counterexample witness on `Measure ℝ` showing that when `[μ_q - r_q, μ_q + r_q]`
extends outside `[-1, 1]`, `2 * errorFn n δ p` can be strictly smaller than
`2.8125 * log (1 / δ) / n`. -/
theorem exists_q_one_interval_bullet_two_second_ineq_counterexample :
    ∃ (n : ℕ) (δ : ℝ) (p q : Measure ℝ),
      0 < n ∧ 0 < δ ∧ δ < 1 ∧ IsAtomlessFiniteMeanDist p ∧ IsAtomlessFiniteMeanDist q ∧
        distMean p = 0 ∧ trimmingRadius p (stdTrimLevel n δ) = 1 ∧
        q ≤ ENNReal.ofReal 2 • p ∧ (∀ᵐ x ∂p, q.rnDeriv p x ≤ 2) ∧ |distMean q| ≤ 1 / 4 ∧
        ¬ (Icc (distMean q - trimmingRadius q (realTrimLevel ((n : ℝ) / 3) δ))
            (distMean q + trimmingRadius q (realTrimLevel ((n : ℝ) / 3) δ)) ⊆ Icc (-1) 1) ∧
        2 * errorFn n δ p < 2.8125 * Real.log (1 / δ) / (n : ℝ) := by
  obtain ⟨hn, hδ0, hδ1, hld, _⟩ := concreteParams_2000
  obtain ⟨p, q, hp, hq, hm, hr, hdom, hrn, hmq, hnsub, hlt⟩ :=
    exists_q_one_interval_bullet_two_second_ineq_of_le hn hδ0 hδ1 hld
  exact ⟨2000, Real.exp (-2), p, q, hn, hδ0, hδ1, hp, hq, hm, hr, hdom, hrn, hmq, hnsub, hlt⟩

/-- For every threshold `c > 0`, there exist `n > 0`, `δ ∈ (0, c]` with `log (1 / δ) / n ≤ c`, and
atomless finite-mean distributions `p, q` satisfying all centered unit-radius hypotheses with
`[μ_q - r_q, μ_q + r_q] ⊈ [-1, 1]` such that `2 * errorFn n δ p < 2.8125 * log (1 / δ) / n`. -/
theorem not_exists_small_const_q_one_interval_bullet_two_second_ineq :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (δ : ℝ) (p q : Measure ℝ),
      0 < n → 0 < δ → δ ≤ c → Real.log (1 / δ) / (n : ℝ) ≤ c →
        IsAtomlessFiniteMeanDist p → IsAtomlessFiniteMeanDist q →
        distMean p = 0 → trimmingRadius p (stdTrimLevel n δ) = 1 →
        q ≤ ENNReal.ofReal 2 • p → (∀ᵐ x ∂p, q.rnDeriv p x ≤ 2) → |distMean q| ≤ 1 / 4 →
        ¬ (Icc (distMean q - trimmingRadius q (realTrimLevel ((n : ℝ) / 3) δ))
            (distMean q + trimmingRadius q (realTrimLevel ((n : ℝ) / 3) δ)) ⊆ Icc (-1) 1) →
        2.8125 * Real.log (1 / δ) / (n : ℝ) ≤ 2 * errorFn n δ p := by
  rintro ⟨c, hc, hall⟩
  obtain ⟨n, δ, hn, hδ0, hδ1, hδc, hld_c, hld_1000⟩ := exists_small_regime_params hc
  obtain ⟨p, q, hp, hq, hm, hr, hdom, hrn, hmq, hnsub, hlt⟩ :=
    exists_q_one_interval_bullet_two_second_ineq_of_le hn hδ0 hδ1 hld_1000
  exact hlt.not_ge (hall n δ p q hn hδ0 hδc hld_c hp hq hm hr hdom hrn hmq hnsub)

end Papers.arxiv_2311_12784
