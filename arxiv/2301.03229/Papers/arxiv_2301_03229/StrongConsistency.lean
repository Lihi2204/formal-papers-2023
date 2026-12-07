module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saptarshi Roy, Amit Mitra, and N K Archak,
   "On Strong Consistency and Asymptotic Normality of Least Absolute Deviation Estimators for
   2-dimensional Sinusoidal Model", arXiv:2301.03229 (v2), https://arxiv.org/abs/2301.03229.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2301_03229.Model

import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Moments.SubGaussian
import Papers.arxiv_2301_03229.SignalIdentifiability
import TauCeti.Probability.Cdf
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Density

/-!
# Strong Consistency of 2D Sinusoidal LAD Estimators

Formalization in Lean 4 with standard axioms of Theorems 1 and 3 of `arXiv:2301.03229v2`,
establishing strong consistency as $\min\{T, S\} \to \infty$ of Least Absolute Deviation (LAD)
estimators for single-component ($p = 1$) and multi-component ($p \ge 1$) 2-dimensional sinusoidal
models.

## Main declarations

* `signalDiff`, `signalDiff_def`, `ladIncrement`, `ladIncrement_def`, `centeredLADObj`,
  `centeredLADObj_def`, `centeredLADObj_eq_avg`
* `expectation_ladIncrement_eq`, `expectation_ladIncrement_nonneg`,
  `expectation_ladIncrement_ge_sq_sub`, `exists_gap_expectation_centeredLADObj`
* `ae_uniform_tendsto_centeredLADObj`
* `theorem_3_strong_consistency_multi`, `theorem_3_strong_consistency_multi_of_aligned`,
  `theorem_1_strong_consistency_one`

## Source correspondence

* `SC_AN.tex` (`\label{theorem:1}`, `arXiv:2301.03229v2`): `theorem_1_strong_consistency_one`.
* `SC_ANmultiple.tex` (`\label{theorem:3}`, `arXiv:2301.03229v2`):
  `theorem_3_strong_consistency_multi`, `theorem_3_strong_consistency_multi_of_aligned`.
* `appendix.tex` (`\label{Appendix:1}`, `\label{Appendix:3}`, `arXiv:2301.03229v2`):
  `signalDiff`, `ladIncrement`, `centeredLADObj`, `expectation_ladIncrement_eq`,
  `expectation_ladIncrement_nonneg`, `expectation_ladIncrement_ge_sq_sub`,
  `exists_gap_expectation_centeredLADObj`, `ae_uniform_tendsto_centeredLADObj`.

## Regularity notes

* `SC_AN.tex` (`\label{theorem:1}`) and `SC_ANmultiple.tex` (`\label{theorem:3}`) tacitly require
  nonzero component amplitudes $(A_k^0, B_k^0) \neq (0, 0)$ and, for $p > 1$, pairwise distinct
  frequencies $(\lambda_m^0, \mu_m^0) \neq (\lambda_n^0, \mu_n^0)$ (`IsIdentifiableMultiParam`),
  with multi-component convergence holding up to block permutations (`alignPerm`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped NNReal ENNReal

namespace Papers.arxiv_2301_03229

private lemma sinusoidSignal_eq {p : ℕ} (θ : Param p) (t s : ℕ) :
    sinusoidSignal θ t s = ∑ k : Fin p,
      (ampA θ k * Real.cos (freqL θ k * t + freqM θ k * s) +
        ampB θ k * Real.sin (freqL θ k * t + freqM θ k * s)) := rfl
private lemma observedSignal_eq {p : ℕ} {Ω : Type*} (θ₀ : Param p) (ε : ℕ × ℕ → Ω → ℝ)
    (t s : ℕ) (ω : Ω) : observedSignal θ₀ ε t s ω = sinusoidSignal θ₀ t s + ε (t, s) ω := rfl
private lemma ladObjective_eq {p : ℕ} {Ω : Type*} (y : ℕ → ℕ → Ω → ℝ) (T S : ℕ) (ω : Ω)
    (θ : Param p) : ladObjective y T S ω θ =
      ((T * S : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 T, ∑ s ∈ Finset.Icc 1 S,
        |y t s ω - sinusoidSignal θ t s| := rfl

/-! ### 1. Centered LAD objective and increment -/

/-- Deterministic signal difference $h_{t,s}(\theta) = \mu(t, s; \theta_0) - \mu(t, s; \theta)$
between the true parameter $\theta_0$ and candidate parameter $\theta$. -/
def signalDiff {p : ℕ} (θ₀ θ : Param p) (t s : ℕ) : ℝ :=
  sinusoidSignal θ₀ t s - sinusoidSignal θ t s

/-- Definitional expansion of `signalDiff`. -/
theorem signalDiff_def {p : ℕ} (θ₀ θ : Param p) (t s : ℕ) :
    signalDiff θ₀ θ t s = sinusoidSignal θ₀ t s - sinusoidSignal θ t s := rfl
@[simp] lemma signalDiff_self {p : ℕ} (θ₀ : Param p) (t s : ℕ) :
    signalDiff θ₀ θ₀ t s = 0 := by simp [signalDiff_def]
@[simp] lemma signalDiff_permuteParam {p : ℕ} (θ₀ : Param p) (σ : Equiv.Perm (Fin p))
    (θ : Param p) (t s : ℕ) :
    signalDiff θ₀ (permuteParam σ θ) t s = signalDiff θ₀ θ t s := by simp [signalDiff_def]

/-- Individual LAD objective increment
$Z_{t,s}(\theta) = |h_{t,s}(\theta) + \varepsilon(t, s)| - |\varepsilon(t, s)|$. -/
def ladIncrement {p : ℕ} {Ω : Type*} (θ₀ : Param p) (ε : ℕ × ℕ → Ω → ℝ)
    (t s : ℕ) (ω : Ω) (θ : Param p) : ℝ :=
  |signalDiff θ₀ θ t s + ε (t, s) ω| - |ε (t, s) ω|

/-- Definitional expansion of `ladIncrement`. -/
theorem ladIncrement_def {p : ℕ} {Ω : Type*} (θ₀ : Param p) (ε : ℕ × ℕ → Ω → ℝ)
    (t s : ℕ) (ω : Ω) (θ : Param p) :
    ladIncrement θ₀ ε t s ω θ = |signalDiff θ₀ θ t s + ε (t, s) ω| - |ε (t, s) ω| := rfl

@[simp] lemma ladIncrement_self {p : ℕ} {Ω : Type*} (θ₀ : Param p) (ε : ℕ × ℕ → Ω → ℝ)
    (t s : ℕ) (ω : Ω) : ladIncrement θ₀ ε t s ω θ₀ = 0 := by simp [ladIncrement_def]

@[simp] lemma ladIncrement_permuteParam {p : ℕ} {Ω : Type*} (θ₀ : Param p)
    (ε : ℕ × ℕ → Ω → ℝ) (t s : ℕ) (ω : Ω) (σ : Equiv.Perm (Fin p)) (θ : Param p) :
    ladIncrement θ₀ ε t s ω (permuteParam σ θ) = ladIncrement θ₀ ε t s ω θ := by
  simp [ladIncrement_def]

/-- Centered sample LAD objective function
$H_{T,S}(\theta) = Q_{T,S}(\theta) - Q_{T,S}(\theta_0)$. -/
def centeredLADObj {p : ℕ} {Ω : Type*} (θ₀ : Param p) (ε : ℕ × ℕ → Ω → ℝ)
    (T S : ℕ) (ω : Ω) (θ : Param p) : ℝ :=
  ladObjective (observedSignal θ₀ ε) T S ω θ - ladObjective (observedSignal θ₀ ε) T S ω θ₀

/-- Definitional expansion of `centeredLADObj`. -/
theorem centeredLADObj_def {p : ℕ} {Ω : Type*} (θ₀ : Param p) (ε : ℕ × ℕ → Ω → ℝ)
    (T S : ℕ) (ω : Ω) (θ : Param p) :
    centeredLADObj θ₀ ε T S ω θ =
      ladObjective (observedSignal θ₀ ε) T S ω θ -
        ladObjective (observedSignal θ₀ ε) T S ω θ₀ := rfl

@[simp] lemma centeredLADObj_self {p : ℕ} {Ω : Type*} (θ₀ : Param p) (ε : ℕ × ℕ → Ω → ℝ)
    (T S : ℕ) (ω : Ω) : centeredLADObj θ₀ ε T S ω θ₀ = 0 := by simp [centeredLADObj_def]

@[simp] lemma centeredLADObj_permuteParam {p : ℕ} {Ω : Type*} (θ₀ : Param p)
    (ε : ℕ × ℕ → Ω → ℝ) (T S : ℕ) (ω : Ω) (σ : Equiv.Perm (Fin p)) (θ : Param p) :
    centeredLADObj θ₀ ε T S ω (permuteParam σ θ) = centeredLADObj θ₀ ε T S ω θ := by
  simp [centeredLADObj_def]

/-- Average representation $H_{T,S}(\theta) = \frac{1}{TS}\sum_{t=1}^T \sum_{s=1}^S
Z_{t,s}(\theta)$ of the centered LAD objective. -/
theorem centeredLADObj_eq_avg {p : ℕ} {Ω : Type*} (θ₀ : Param p) (ε : ℕ × ℕ → Ω → ℝ)
    (T S : ℕ) (ω : Ω) (θ : Param p) :
    centeredLADObj θ₀ ε T S ω θ =
      ((T * S : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 T, ∑ s ∈ Finset.Icc 1 S,
        ladIncrement θ₀ ε t s ω θ := by
  simp only [centeredLADObj_def, ladObjective_eq, observedSignal_eq,
    ladIncrement_def, signalDiff_def]
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have h1 : |sinusoidSignal θ₀ t s + ε (t, s) ω - sinusoidSignal θ t s| =
      |sinusoidSignal θ₀ t s - sinusoidSignal θ t s + ε (t, s) ω| := congrArg abs (by ring)
  have h2 : |sinusoidSignal θ₀ t s + ε (t, s) ω - sinusoidSignal θ₀ t s| = |ε (t, s) ω| :=
    congrArg abs (by ring)
  rw [h1, h2]

/-! ### 2. Expectation identity and strict median separation -/

private lemma integrable_coord_of_isLADNoise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℕ × ℕ → Ω → ℝ} {g : ℝ → ℝ} (hnoise : IsLADNoise P ε g)
    (t s : ℕ) : Integrable (ε (t, s)) P := by
  have h11 : Integrable (ε (1, 1)) P :=
    memLp_one_iff_integrable.mp (hnoise.memLp.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2))
  exact (hnoise.identDistrib t s).symm.integrable_iff.mp h11

private lemma integral_set_linear_of_withDensity {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} (hXm : Measurable X)
    {g : ℝ → ℝ} (hgm : AEMeasurable g volume) (hgnn : ∀ x, 0 ≤ g x)
    (hmap : P.map X = volume.withDensity (fun x ↦ ENNReal.ofReal (g x)))
    {a b : ℝ} (hab : a ≤ b) (c d : ℝ) :
    ∫ ω in X ⁻¹' Set.Ioc a b, (c + d * X ω) ∂P = ∫ x in a..b, (c + d * x) * g x := by
  have hcont : Continuous (fun x : ℝ ↦ c + d * x) := by fun_prop
  have h1 : ∫ x in Set.Ioc a b, (c + d * x) ∂(P.map X) =
      ∫ ω in X ⁻¹' Set.Ioc a b, (c + d * X ω) ∂P :=
    setIntegral_map measurableSet_Ioc hcont.aestronglyMeasurable hXm.aemeasurable
  rw [← h1, hmap, intervalIntegral.integral_of_le hab]
  have hrestrict : (volume.withDensity (fun x ↦ ENNReal.ofReal (g x))).restrict (Set.Ioc a b) =
      (volume.restrict (Set.Ioc a b)).withDensity (fun x ↦ ENNReal.ofReal (g x)) :=
    restrict_withDensity measurableSet_Ioc (f := fun x ↦ ENNReal.ofReal (g x))
  rw [hrestrict, TauCeti.Probability.integral_withDensity_ofReal hgm.restrict
    (ae_of_all _ hgnn)]
  refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
  rw [smul_eq_mul, mul_comm]

private lemma integral_abs_add_sub_abs_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hXm : Measurable X) (hXi : Integrable X P)
    {g : ℝ → ℝ} (hgc : Continuous g) (hgnn : ∀ x, 0 ≤ g x)
    (hmap : P.map X = volume.withDensity (fun x ↦ ENNReal.ofReal (g x)))
    (hmed : cdf (P.map X) 0 = 1 / 2) (h : ℝ) :
    ∫ ω, (|h + X ω| - |X ω|) ∂P = 2 * ∫ x in (-h)..0, (h + x) * g x := by
  have hint : Integrable (fun ω ↦ |h + X ω| - |X ω|) P :=
    ((integrable_const h).add hXi).abs.sub hXi.abs
  by_cases hh : 0 ≤ h
  · let S₁ : Set Ω := X ⁻¹' Set.Ioi 0
    let S₂ : Set Ω := X ⁻¹' Set.Iic (-h)
    let S₃ : Set Ω := X ⁻¹' Set.Ioc (-h) 0
    have hS₁ : MeasurableSet S₁ := measurableSet_Ioi.preimage hXm
    have hS₂ : MeasurableSet S₂ := measurableSet_Iic.preimage hXm
    have hS₃ : MeasurableSet S₃ := measurableSet_Ioc.preimage hXm
    have hd12 : Disjoint S₁ S₂ :=
      Set.disjoint_left.mpr fun ω h1 h2 ↦ by change 0 < X ω at h1; change X ω ≤ -h at h2; linarith
    have hd13 : Disjoint S₁ S₃ := Set.disjoint_left.mpr fun ω h1 h3 ↦ by
      change 0 < X ω at h1; change -h < X ω ∧ X ω ≤ 0 at h3; linarith
    have hd23 : Disjoint S₂ S₃ := Set.disjoint_left.mpr fun ω h2 h3 ↦ by
      change X ω ≤ -h at h2; change -h < X ω ∧ X ω ≤ 0 at h3; linarith
    have huniv : S₁ ∪ S₂ ∪ S₃ = Set.univ := by
      ext ω; simp only [S₁, S₂, S₃, Set.mem_union, Set.mem_preimage, Set.mem_Ioi,
        Set.mem_Iic, Set.mem_Ioc, Set.mem_univ, iff_true]
      by_cases h1 : 0 < X ω
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : X ω ≤ -h
        · exact Or.inl (Or.inr h2)
        · exact Or.inr ⟨not_le.mp h2, not_lt.mp h1⟩
    have hsplit : ∫ ω, (|h + X ω| - |X ω|) ∂P =
        (∫ ω in S₁, (|h + X ω| - |X ω|) ∂P) + (∫ ω in S₂, (|h + X ω| - |X ω|) ∂P) +
          ∫ ω in S₃, (|h + X ω| - |X ω|) ∂P := by
      rw [← setIntegral_univ, ← huniv, setIntegral_union (hd13.union_left hd23) hS₃
        hint.integrableOn hint.integrableOn,
        setIntegral_union hd12 hS₂ hint.integrableOn hint.integrableOn]
    have hI₁ : ∫ ω in S₁, (|h + X ω| - |X ω|) ∂P = (1 / 2) * h := by
      have hcongr : ∫ ω in S₁, (|h + X ω| - |X ω|) ∂P = ∫ _ in S₁, h ∂P := by
        refine setIntegral_congr_fun hS₁ fun ω hω ↦ ?_
        change 0 < X ω at hω
        rw [abs_of_pos (by linarith), abs_of_pos hω]; ring
      rw [hcongr, setIntegral_const, smul_eq_mul]
      congr 1
      dsimp [S₁]
      rw [Measure.real_def, ← Measure.map_apply hXm measurableSet_Ioi, ← Measure.real_def,
        Measure.measureReal_Ioi_eq_one_sub_cdf, hmed]
      ring
    have hcdf_neg : cdf (P.map X) (-h) = 1 / 2 - ∫ x in (-h)..0, g x := by
      have hsub := TauCeti.Probability.cdf_sub_cdf_eq_integral_of_eq_withDensity hmap
        hgc.aemeasurable (ae_of_all _ hgnn) (-h) 0
      linarith
    have hI₂ : ∫ ω in S₂, (|h + X ω| - |X ω|) ∂P = (1 / 2 - ∫ x in (-h)..0, g x) * (-h) := by
      have hcongr : ∫ ω in S₂, (|h + X ω| - |X ω|) ∂P = ∫ _ in S₂, (-h) ∂P := by
        refine setIntegral_congr_fun hS₂ fun ω hω ↦ ?_
        change X ω ≤ -h at hω
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; ring
      rw [hcongr, setIntegral_const, smul_eq_mul]
      congr 1
      dsimp [S₂]
      rw [Measure.real_def, ← Measure.map_apply hXm measurableSet_Iic, ← Measure.real_def,
        ← cdf_eq_real, hcdf_neg]
    have hI₃ : ∫ ω in S₃, (|h + X ω| - |X ω|) ∂P = ∫ x in (-h)..0, (h + 2 * x) * g x := by
      have hcongr : ∫ ω in S₃, (|h + X ω| - |X ω|) ∂P = ∫ ω in S₃, (h + 2 * X ω) ∂P := by
        refine setIntegral_congr_fun hS₃ fun ω hω ↦ ?_
        change -h < X ω ∧ X ω ≤ 0 at hω
        rw [abs_of_pos (by linarith), abs_of_nonpos hω.2]; ring
      rw [hcongr]
      exact integral_set_linear_of_withDensity hXm hgc.aemeasurable hgnn hmap
        (neg_nonpos.mpr hh) h 2
    rw [hsplit, hI₁, hI₂, hI₃]
    have hint1 : IntervalIntegrable (fun x ↦ h * g x) volume (-h) 0 :=
      (hgc.const_mul h).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun x ↦ (h + 2 * x) * g x) volume (-h) 0 :=
      ((continuous_const.add (continuous_const.mul continuous_id)).mul hgc).intervalIntegrable _ _
    have hlin : (1 / 2) * h + (1 / 2 - ∫ x in (-h)..0, g x) * (-h) =
        ∫ x in (-h)..0, h * g x := by
      rw [intervalIntegral.integral_const_mul]; ring
    rw [hlin, ← intervalIntegral.integral_add hint1 hint2, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ by ring
  · push Not at hh
    let u : ℝ := -h
    have hu : 0 ≤ u := neg_nonneg.mpr hh.le
    let T₁ : Set Ω := X ⁻¹' Set.Iic 0
    let T₂ : Set Ω := X ⁻¹' Set.Ioi u
    let T₃ : Set Ω := X ⁻¹' Set.Ioc 0 u
    have hT₁ : MeasurableSet T₁ := measurableSet_Iic.preimage hXm
    have hT₂ : MeasurableSet T₂ := measurableSet_Ioi.preimage hXm
    have hT₃ : MeasurableSet T₃ := measurableSet_Ioc.preimage hXm
    have hd12 : Disjoint T₁ T₂ :=
      Set.disjoint_left.mpr fun ω h1 h2 ↦ by change X ω ≤ 0 at h1; change u < X ω at h2; linarith
    have hd13 : Disjoint T₁ T₃ := Set.disjoint_left.mpr fun ω h1 h3 ↦ by
      change X ω ≤ 0 at h1; change 0 < X ω ∧ X ω ≤ u at h3; linarith
    have hd23 : Disjoint T₂ T₃ := Set.disjoint_left.mpr fun ω h2 h3 ↦ by
      change u < X ω at h2; change 0 < X ω ∧ X ω ≤ u at h3; linarith
    have huniv : T₁ ∪ T₂ ∪ T₃ = Set.univ := by
      ext ω; simp only [T₁, T₂, T₃, Set.mem_union, Set.mem_preimage, Set.mem_Iic,
        Set.mem_Ioi, Set.mem_Ioc, Set.mem_univ, iff_true]
      by_cases h1 : X ω ≤ 0
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : u < X ω
        · exact Or.inl (Or.inr h2)
        · exact Or.inr ⟨not_le.mp h1, not_lt.mp h2⟩
    have hsplit : ∫ ω, (|h + X ω| - |X ω|) ∂P =
        (∫ ω in T₁, (|h + X ω| - |X ω|) ∂P) + (∫ ω in T₂, (|h + X ω| - |X ω|) ∂P) +
          ∫ ω in T₃, (|h + X ω| - |X ω|) ∂P := by
      rw [← setIntegral_univ, ← huniv, setIntegral_union (hd13.union_left hd23) hT₃
        hint.integrableOn hint.integrableOn,
        setIntegral_union hd12 hT₂ hint.integrableOn hint.integrableOn]
    have hI₁ : ∫ ω in T₁, (|h + X ω| - |X ω|) ∂P = (1 / 2) * (-h) := by
      have hcongr : ∫ ω in T₁, (|h + X ω| - |X ω|) ∂P = ∫ _ in T₁, (-h) ∂P :=
        setIntegral_congr_fun hT₁ fun ω hω ↦ by
          change X ω ≤ 0 at hω; rw [abs_of_nonpos (by linarith), abs_of_nonpos hω]; ring
      rw [hcongr, setIntegral_const, smul_eq_mul]; congr 1; dsimp [T₁]
      rw [Measure.real_def, ← Measure.map_apply hXm measurableSet_Iic, ← Measure.real_def,
        ← cdf_eq_real, hmed]
    have hcdf_u : cdf (P.map X) u = 1 / 2 + ∫ x in 0..u, g x := by
      have hsub := TauCeti.Probability.cdf_sub_cdf_eq_integral_of_eq_withDensity hmap
        hgc.aemeasurable (ae_of_all _ hgnn) 0 u
      linarith
    have hI₂ : ∫ ω in T₂, (|h + X ω| - |X ω|) ∂P = (1 / 2 - ∫ x in 0..u, g x) * h := by
      have hcongr : ∫ ω in T₂, (|h + X ω| - |X ω|) ∂P = ∫ _ in T₂, h ∂P :=
        setIntegral_congr_fun hT₂ fun ω hω ↦ by
          change u < X ω at hω; have hpos : 0 < h + X ω := by dsimp [u] at hω; linarith
          rw [abs_of_pos hpos, abs_of_pos (by linarith)]; ring
      rw [hcongr, setIntegral_const, smul_eq_mul]; congr 1; dsimp [T₂]
      rw [Measure.real_def, ← Measure.map_apply hXm measurableSet_Ioi, ← Measure.real_def,
        Measure.measureReal_Ioi_eq_one_sub_cdf, hcdf_u]; ring
    have hI₃ : ∫ ω in T₃, (|h + X ω| - |X ω|) ∂P = ∫ x in 0..u, (-h + (-2) * x) * g x := by
      have hcongr : ∫ ω in T₃, (|h + X ω| - |X ω|) ∂P = ∫ ω in T₃, (-h + (-2) * X ω) ∂P :=
        setIntegral_congr_fun hT₃ fun ω hω ↦ by
          change 0 < X ω ∧ X ω ≤ u at hω; have hnonpos : h + X ω ≤ 0 := by dsimp [u] at hω; linarith
          rw [abs_of_nonpos hnonpos, abs_of_pos hω.1]; ring
      rw [hcongr]
      exact integral_set_linear_of_withDensity hXm hgc.aemeasurable hgnn hmap hu (-h) (-2)
    rw [hsplit, hI₁, hI₂, hI₃, intervalIntegral.integral_symm 0 (-h)]
    have hint1 : IntervalIntegrable (fun x ↦ (-h) * g x) volume 0 u :=
      (hgc.const_mul (-h)).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun x ↦ (-h + (-2) * x) * g x) volume 0 u :=
      ((continuous_const.add (continuous_const.mul continuous_id)).mul hgc).intervalIntegrable _ _
    have hlin : (1 / 2) * (-h) + (1 / 2 - ∫ x in 0..u, g x) * h =
        ∫ x in 0..u, (-h) * g x := by
      rw [intervalIntegral.integral_const_mul]; ring
    rw [hlin, ← intervalIntegral.integral_add hint1 hint2, mul_neg, ← neg_mul,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ by ring

/-- Exact integral formula for the expectation of the single-site LAD increment under `IsLADNoise`:
$$\mathbb{E}[Z_{t,s}(\theta)] = 2 \int_{-h_{t,s}(\theta)}^0 (h_{t,s}(\theta) + x) g(x)\, dx.$$ -/
theorem expectation_ladIncrement_eq {p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℕ × ℕ → Ω → ℝ} {g : ℝ → ℝ} (hnoise : IsLADNoise P ε g)
    (θ₀ θ : Param p) (t s : ℕ) :
    ∫ ω, ladIncrement θ₀ ε t s ω θ ∂P =
      2 * ∫ x in (-signalDiff θ₀ θ t s)..0, (signalDiff θ₀ θ t s + x) * g x := by
  have hmap : P.map (ε (t, s)) = volume.withDensity (fun x ↦ ENNReal.ofReal (g x)) := by
    rw [(hnoise.identDistrib t s).map_eq]; exact hnoise.map_eq
  have hmed : cdf (P.map (ε (t, s))) 0 = 1 / 2 := by
    rw [(hnoise.identDistrib t s).map_eq]; exact hnoise.cdf_zero
  exact integral_abs_add_sub_abs_eq (hnoise.measurable t s)
    (integrable_coord_of_isLADNoise hnoise t s) hnoise.continuous hnoise.nonneg hmap hmed _

/-- Nonnegativity of the expected LAD increment $\mathbb{E}[Z_{t,s}(\theta)] \ge 0$ under
`IsLADNoise`. -/
theorem expectation_ladIncrement_nonneg {p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℕ × ℕ → Ω → ℝ} {g : ℝ → ℝ} (hnoise : IsLADNoise P ε g)
    (θ₀ θ : Param p) (t s : ℕ) :
    0 ≤ ∫ ω, ladIncrement θ₀ ε t s ω θ ∂P := by
  rw [expectation_ladIncrement_eq hnoise]
  refine mul_nonneg zero_le_two ?_
  set h := signalDiff θ₀ θ t s
  by_cases hh : 0 ≤ h
  · refine intervalIntegral.integral_nonneg (neg_nonpos.mpr hh) fun x hx ↦ ?_
    exact mul_nonneg (by linarith [hx.1]) (hnoise.nonneg x)
  · push Not at hh
    rw [intervalIntegral.integral_symm 0 (-h), ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_nonneg (neg_nonneg.mpr hh.le) fun x hx ↦ ?_
    have hneg : -(h + x) * g x = -((h + x) * g x) := by ring
    rw [← hneg]
    exact mul_nonneg (by linarith [hx.2]) (hnoise.nonneg x)

/-- Strict median separation bound: for any $M > 0$ and $\delta > 0$, there exists $c > 0$ such
that $c (h_{t,s}(\theta)^2 - \delta^2) \le \mathbb{E}[Z_{t,s}(\theta)]$ whenever
$|h_{t,s}(\theta)| \le M$. -/
theorem expectation_ladIncrement_ge_sq_sub {p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℕ × ℕ → Ω → ℝ} {g : ℝ → ℝ} (hnoise : IsLADNoise P ε g)
    {M δ : ℝ} (hM : 0 < M) (hδ : 0 < δ) :
    ∃ c > 0, ∀ (θ₀ θ : Param p) (t s : ℕ),
      |signalDiff θ₀ θ t s| ≤ M →
        c * (signalDiff θ₀ θ t s ^ 2 - δ ^ 2) ≤ ∫ ω, ladIncrement θ₀ ε t s ω θ ∂P := by
  let c₁ : ℝ := δ * (1 / 2 - cdf (P.map (ε (1, 1))) (-δ / 2))
  let c₂ : ℝ := δ * (cdf (P.map (ε (1, 1))) (δ / 2) - 1 / 2)
  have hc₁ : 0 < c₁ := mul_pos hδ (sub_pos.mpr (hnoise.cdf_lt_half (by linarith)))
  have hc₂ : 0 < c₂ := mul_pos hδ (sub_pos.mpr (hnoise.half_lt_cdf (by linarith)))
  let c₀ : ℝ := min c₁ c₂
  have hc₀ : 0 < c₀ := lt_min hc₁ hc₂
  refine ⟨c₀ / M ^ 2, by positivity, fun θ₀ θ t s hleM ↦ ?_⟩
  have hnonneg : 0 ≤ ∫ ω, ladIncrement θ₀ ε t s ω θ ∂P :=
    expectation_ladIncrement_nonneg hnoise θ₀ θ t s
  set h := signalDiff θ₀ θ t s
  by_cases hδ_le : δ ≤ |h|
  · have hlower : c₀ ≤ ∫ ω, ladIncrement θ₀ ε t s ω θ ∂P := by
      rw [expectation_ladIncrement_eq hnoise]
      rcases le_abs.mp hδ_le with hh | hh
      · have hh_pos : 0 ≤ h := hδ.le.trans hh
        have hint_a : IntervalIntegrable (fun x ↦ (h + x) * g x) volume (-h) (-h / 2) :=
          ((continuous_const.add continuous_id).mul hnoise.continuous).intervalIntegrable _ _
        have hint_b : IntervalIntegrable (fun x ↦ (h + x) * g x) volume (-h / 2) 0 :=
          ((continuous_const.add continuous_id).mul hnoise.continuous).intervalIntegrable _ _
        have hint_c : IntervalIntegrable (fun x ↦ (h / 2) * g x) volume (-h / 2) 0 :=
          (hnoise.continuous.const_mul (h / 2)).intervalIntegrable _ _
        have h1 : 0 ≤ ∫ x in (-h)..(-h / 2), (h + x) * g x :=
          intervalIntegral.integral_nonneg (by linarith) fun x hx ↦
            mul_nonneg (by linarith [hx.1]) (hnoise.nonneg x)
        have h2 : ∫ x in (-h / 2)..0, (h / 2) * g x ≤ ∫ x in (-h / 2)..0, (h + x) * g x :=
          intervalIntegral.integral_mono_on (by linarith) hint_c hint_b fun x hx ↦
            mul_le_mul_of_nonneg_right (by linarith [hx.1]) (hnoise.nonneg x)
        have h3 : ∫ x in (-h / 2)..0, (h / 2) * g x =
            (h / 2) * (1 / 2 - cdf (P.map (ε (1, 1))) (-h / 2)) := by
          have hcdf := TauCeti.Probability.cdf_sub_cdf_eq_integral_of_eq_withDensity hnoise.map_eq
            hnoise.continuous.aemeasurable (ae_of_all _ hnoise.nonneg) (-h / 2) 0
          rw [intervalIntegral.integral_const_mul, ← hcdf, hnoise.cdf_zero]
        have hcdf_mono : cdf (P.map (ε (1, 1))) (-h / 2) ≤ cdf (P.map (ε (1, 1))) (-δ / 2) :=
          (monotone_cdf (P.map (ε (1, 1)))) (by linarith)
        have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_a hint_b
        have hge_c₁ : c₁ ≤ 2 * ∫ x in (-h)..0, (h + x) * g x := by
          have hstep1 : c₁ ≤ h * (1 / 2 - cdf (P.map (ε (1, 1))) (-h / 2)) := by
            dsimp [c₁]
            exact mul_le_mul hh (by linarith)
              (sub_nonneg.mpr (((monotone_cdf (P.map (ε (1, 1)))) (by linarith)).trans
                hnoise.cdf_zero.le)) hh_pos
          calc c₁ ≤ h * (1 / 2 - cdf (P.map (ε (1, 1))) (-h / 2)) := hstep1
            _ = 2 * ((h / 2) * (1 / 2 - cdf (P.map (ε (1, 1))) (-h / 2))) := by ring
            _ = 2 * ∫ x in (-h / 2)..0, (h / 2) * g x := by rw [h3]
            _ ≤ 2 * ∫ x in (-h / 2)..0, (h + x) * g x := by linarith
            _ ≤ 2 * ∫ x in (-h)..0, (h + x) * g x := by linarith [hsplit, h1]
        exact (min_le_left c₁ c₂).trans hge_c₁
      · have hu_ge : δ ≤ -h := by linarith
        have hu_pos : 0 ≤ -h := hδ.le.trans hu_ge
        rw [intervalIntegral.integral_symm 0 (-h)]
        have hneg_eq : -(∫ x in 0..(-h), (h + x) * g x) = ∫ x in 0..(-h), (-(h + x)) * g x := by
          rw [← intervalIntegral.integral_neg]
          refine intervalIntegral.integral_congr fun x _ ↦ by ring
        rw [hneg_eq]
        have hint_a : IntervalIntegrable (fun x ↦ (-(h + x)) * g x) volume 0 (-h / 2) :=
          (((continuous_const.add continuous_id).neg).mul hnoise.continuous).intervalIntegrable _ _
        have hint_b : IntervalIntegrable (fun x ↦ (-(h + x)) * g x) volume (-h / 2) (-h) :=
          (((continuous_const.add continuous_id).neg).mul hnoise.continuous).intervalIntegrable _ _
        have hint_c : IntervalIntegrable (fun x ↦ (-h / 2) * g x) volume 0 (-h / 2) :=
          (hnoise.continuous.const_mul (-h / 2)).intervalIntegrable _ _
        have h1 : 0 ≤ ∫ x in (-h / 2)..(-h), (-(h + x)) * g x :=
          intervalIntegral.integral_nonneg (by linarith) fun x hx ↦
            mul_nonneg (by linarith [hx.2]) (hnoise.nonneg x)
        have h2 : ∫ x in 0..(-h / 2), (-h / 2) * g x ≤ ∫ x in 0..(-h / 2), (-(h + x)) * g x :=
          intervalIntegral.integral_mono_on (by linarith) hint_c hint_a fun x hx ↦
            mul_le_mul_of_nonneg_right (by linarith [hx.2]) (hnoise.nonneg x)
        have h3 : ∫ x in 0..(-h / 2), (-h / 2) * g x =
            (-h / 2) * (cdf (P.map (ε (1, 1))) (-h / 2) - 1 / 2) := by
          have hcdf := TauCeti.Probability.cdf_sub_cdf_eq_integral_of_eq_withDensity hnoise.map_eq
            hnoise.continuous.aemeasurable (ae_of_all _ hnoise.nonneg) 0 (-h / 2)
          rw [intervalIntegral.integral_const_mul, ← hcdf, hnoise.cdf_zero]
        have hcdf_mono : cdf (P.map (ε (1, 1))) (δ / 2) ≤ cdf (P.map (ε (1, 1))) (-h / 2) :=
          (monotone_cdf (P.map (ε (1, 1)))) (by linarith)
        have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_a hint_b
        have hge_c₂ : c₂ ≤ 2 * ∫ x in 0..(-h), (-(h + x)) * g x := by
          have hstep1 : c₂ ≤ (-h) * (cdf (P.map (ε (1, 1))) (-h / 2) - 1 / 2) := by
            dsimp [c₂]
            exact mul_le_mul hu_ge (by linarith)
              (sub_nonneg.mpr (hnoise.cdf_zero.symm.le.trans
                ((monotone_cdf (P.map (ε (1, 1)))) (by linarith)))) hu_pos
          calc c₂ ≤ (-h) * (cdf (P.map (ε (1, 1))) (-h / 2) - 1 / 2) := hstep1
            _ = 2 * ((-h / 2) * (cdf (P.map (ε (1, 1))) (-h / 2) - 1 / 2)) := by ring
            _ = 2 * ∫ x in 0..(-h / 2), (-h / 2) * g x := by rw [h3]
            _ ≤ 2 * ∫ x in 0..(-h / 2), (-(h + x)) * g x := by linarith
            _ ≤ 2 * ∫ x in 0..(-h), (-(h + x)) * g x := by linarith [hsplit, h1]
        exact (min_le_right c₁ c₂).trans hge_c₂
    have hsq : h ^ 2 - δ ^ 2 ≤ M ^ 2 := by
      have hsq_le : h ^ 2 ≤ M ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg h) hleM 2
      linarith [sq_nonneg δ]
    calc (c₀ / M ^ 2) * (h ^ 2 - δ ^ 2)
        ≤ (c₀ / M ^ 2) * M ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = c₀ := div_mul_cancel₀ c₀ (sq_pos_of_pos hM).ne'
      _ ≤ ∫ ω, ladIncrement θ₀ ε t s ω θ ∂P := hlower
  · push Not at hδ_le
    have hneg : h ^ 2 - δ ^ 2 < 0 := by
      have : h ^ 2 < δ ^ 2 := by
        rw [← sq_abs]
        exact pow_lt_pow_left₀ hδ_le (abs_nonneg h) two_ne_zero
      linarith
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg.le).trans hnonneg

/-! ### 3. Uniform bounds, Lipschitz continuity, and expectation identifiability gap -/

private lemma exists_ampBound_of_isCompact {K : Set ℝ} (hK : IsCompact K) :
    ∃ R > 0, ∀ x ∈ K, |x| ≤ R := by
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall 0
  refine ⟨max R₀ 1, by positivity, fun x hx ↦ ?_⟩
  have hdist := mem_closedBall_zero_iff.mp (hR₀ hx)
  rw [Real.norm_eq_abs] at hdist
  exact hdist.trans (le_max_left R₀ 1)

private lemma abs_sinusoidSignal_le {p : ℕ} {R : ℝ} (hR : 0 ≤ R) {θ : Param p}
    (hθ : θ ∈ paramBox (Set.Icc (-R) R) p) (t s : ℕ) :
    |sinusoidSignal θ t s| ≤ 2 * (p : ℝ) * R := by
  rw [sinusoidSignal_eq]
  calc |∑ k : Fin p, (ampA θ k * Real.cos (freqL θ k * t + freqM θ k * s) +
          ampB θ k * Real.sin (freqL θ k * t + freqM θ k * s))|
      ≤ ∑ k : Fin p, |ampA θ k * Real.cos (freqL θ k * t + freqM θ k * s) +
          ampB θ k * Real.sin (freqL θ k * t + freqM θ k * s)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin p, (2 * R) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        obtain ⟨hA, hB, _, _⟩ := hθ k
        have hA_le : |ampA θ k| ≤ R := abs_le.mpr hA
        have hB_le : |ampB θ k| ≤ R := abs_le.mpr hB
        calc |ampA θ k * Real.cos _ + ampB θ k * Real.sin _|
            ≤ |ampA θ k * Real.cos _| + |ampB θ k * Real.sin _| := abs_add_le _ _
          _ = |ampA θ k| * |Real.cos _| + |ampB θ k| * |Real.sin _| := by rw [abs_mul, abs_mul]
          _ ≤ R * 1 + R * 1 := add_le_add
              (mul_le_mul hA_le (Real.abs_cos_le_one _) (abs_nonneg _) hR)
              (mul_le_mul hB_le (Real.abs_sin_le_one _) (abs_nonneg _) hR)
          _ = 2 * R := by ring
    _ = 2 * (p : ℝ) * R := by simp [Finset.sum_const, nsmul_eq_mul]; ring

private lemma paramBox_subset_Icc {K : Set ℝ} {R : ℝ} (hKR : ∀ x ∈ K, |x| ≤ R) (p : ℕ) :
    paramBox K p ⊆ paramBox (Set.Icc (-R) R) p := fun _ hθ k ↦
  ⟨abs_le.mp (hKR _ (hθ k).1), abs_le.mp (hKR _ (hθ k).2.1), (hθ k).2.2.1, (hθ k).2.2.2⟩

private lemma abs_signalDiff_le {p : ℕ} {R : ℝ} (hR : 0 ≤ R) {θ₀ θ : Param p}
    (hθ₀ : θ₀ ∈ paramBox (Set.Icc (-R) R) p) (hθ : θ ∈ paramBox (Set.Icc (-R) R) p)
    (t s : ℕ) :
    |signalDiff θ₀ θ t s| ≤ 4 * (p : ℝ) * R + 1 := by
  rw [signalDiff_def]
  calc |sinusoidSignal θ₀ t s - sinusoidSignal θ t s|
      ≤ |sinusoidSignal θ₀ t s| + |sinusoidSignal θ t s| := abs_sub _ _
    _ ≤ 2 * (p : ℝ) * R + 2 * (p : ℝ) * R :=
        add_le_add (abs_sinusoidSignal_le hR hθ₀ t s) (abs_sinusoidSignal_le hR hθ t s)
    _ ≤ 4 * (p : ℝ) * R + 1 := by linarith

private lemma abs_ladIncrement_le_abs_signalDiff {p : ℕ} {Ω : Type*} (θ₀ : Param p)
    (ε : ℕ × ℕ → Ω → ℝ) (t s : ℕ) (ω : Ω) (θ : Param p) :
    |ladIncrement θ₀ ε t s ω θ| ≤ |signalDiff θ₀ θ t s| :=
  (abs_abs_sub_abs_le_abs_sub (signalDiff θ₀ θ t s + ε (t, s) ω) (ε (t, s) ω)).trans_eq
    (by rw [add_sub_cancel_right])

private lemma integrable_ladIncrement {p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℕ × ℕ → Ω → ℝ} {g : ℝ → ℝ} (hnoise : IsLADNoise P ε g)
    (θ₀ θ : Param p) (t s : ℕ) :
    Integrable (fun ω ↦ ladIncrement θ₀ ε t s ω θ) P :=
  Integrable.of_bound ((continuous_abs.measurable.comp ((hnoise.measurable t s).const_add _)).sub
    (continuous_abs.measurable.comp (hnoise.measurable t s))).aestronglyMeasurable
    |signalDiff θ₀ θ t s| (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs]; exact abs_ladIncrement_le_abs_signalDiff θ₀ ε t s ω θ)

private lemma integral_centeredLADObj_eq_avg {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ε : ℕ × ℕ → Ω → ℝ} {g : ℝ → ℝ}
    (hnoise : IsLADNoise P ε g) (θ₀ θ : Param p) (T S : ℕ) :
    ∫ ω, centeredLADObj θ₀ ε T S ω θ ∂P =
      ((T * S : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 T, ∑ s ∈ Finset.Icc 1 S,
        ∫ ω, ladIncrement θ₀ ε t s ω θ ∂P := by
  simp_rw [centeredLADObj_eq_avg, integral_const_mul]
  congr 1
  rw [integral_finsetSum _ fun t _ ↦
    integrable_finsetSum _ fun s _ ↦ integrable_ladIncrement hnoise θ₀ θ t s]
  exact Finset.sum_congr rfl fun t _ ↦
    integral_finsetSum _ fun s _ ↦ integrable_ladIncrement hnoise θ₀ θ t s

/-- Expectation identifiability gap: under `IsInteriorParam K θ₀`, `IsIdentifiableMultiParam θ₀`,
and `IsLADNoise P ε g`, for every $\varepsilon_0 > 0$, there exist $\eta > 0$ and
$N_0 \in \mathbb{N}$ such that $\mathbb{E}[H_{T,S}(\theta)] \ge \eta$ whenever
$T, S \ge N_0$ and $\theta \in \Theta$ has
$\mathrm{dist}(\sigma \cdot \theta, \theta_0) \ge \varepsilon_0$ for all $\sigma \in S_p$. -/
theorem exists_gap_expectation_centeredLADObj {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ε : ℕ × ℕ → Ω → ℝ} {g : ℝ → ℝ}
    (hnoise : IsLADNoise P ε g) {K : Set ℝ} {θ₀ : Param p}
    (hint : IsInteriorParam K θ₀) (hid : IsIdentifiableMultiParam θ₀)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ η > 0, ∃ N₀ : ℕ, ∀ T S : ℕ, N₀ ≤ T → N₀ ≤ S →
      ∀ θ ∈ paramBox K p, (∀ σ : Equiv.Perm (Fin p), ε₀ ≤ dist (permuteParam σ θ) θ₀) →
        η ≤ ∫ ω, centeredLADObj θ₀ ε T S ω θ ∂P := by
  by_cases hp0 : p = 0
  · subst hp0
    refine ⟨1, zero_lt_one, 1, fun _ _ _ _ θ _ hfar ↦ ?_⟩
    have heq : permuteParam (1 : Equiv.Perm (Fin 0)) θ = θ₀ := by
      ext ⟨k, _⟩; exact Fin.elim0 k
    have h0 := hfar 1
    rw [heq, dist_self] at h0
    linarith
  have hp : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr hp0
  obtain ⟨R, hR, hKR⟩ := exists_ampBound_of_isCompact hint.isCompact
  have hbox_sub := paramBox_subset_Icc hKR p
  have hθ₀_box : θ₀ ∈ paramBox (Set.Icc (-R) R) p := hbox_sub hint.mem_paramBox
  set M := 4 * (p : ℝ) * R + 1
  have hM : 0 < M := by positivity
  by_contra hno
  push Not at hno
  have hex : ∀ n : ℕ, ∃ T S : ℕ, (n + 1) ≤ T ∧ (n + 1) ≤ S ∧ ∃ θ ∈ paramBox K p,
      (∀ σ : Equiv.Perm (Fin p), ε₀ ≤ dist (permuteParam σ θ) θ₀) ∧
      ∫ ω, centeredLADObj θ₀ ε T S ω θ ∂P < 1 / ((n : ℝ) + 1) :=
    fun n ↦ hno (1 / ((n : ℝ) + 1)) (by positivity) (n + 1)
  choose T S hT_ge hS_ge θ hθ_mem hθ_far hE_lt using hex
  have hE_nonneg : ∀ n : ℕ, 0 ≤ ∫ ω, centeredLADObj θ₀ ε (T n) (S n) ω (θ n) ∂P := fun n ↦ by
    rw [integral_centeredLADObj_eq_avg hnoise]
    exact mul_nonneg (inv_nonneg.mpr (by positivity))
      (Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun s _ ↦
        expectation_ladIncrement_nonneg hnoise θ₀ (θ n) t s)
  have hE_tendsto :
      Tendsto (fun n ↦ ∫ ω, centeredLADObj θ₀ ε (T n) (S n) ω (θ n) ∂P) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      (Eventually.of_forall hE_nonneg) (Eventually.of_forall fun n ↦ (hE_lt n).le)
  have hsq_tendsto : Tendsto (fun n ↦
      avgSqSinusoidDiff (ampA θ₀) (ampB θ₀) (freqL θ₀) (freqM θ₀)
        (ampA (θ n)) (ampB (θ n)) (freqL (θ n)) (freqM (θ n)) (T n) (S n)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro r hr
    let δ : ℝ := Real.sqrt (r / 2)
    have hδ : 0 < δ := Real.sqrt_pos.mpr (half_pos hr)
    obtain ⟨c, hc, hsep⟩ := expectation_ladIncrement_ge_sq_sub (p := p) hnoise hM hδ
    have hEv : ∀ᶠ n in atTop,
        ∫ ω, centeredLADObj θ₀ ε (T n) (S n) ω (θ n) ∂P < c * (r / 2) :=
      hE_tendsto.eventually (eventually_lt_nhds (mul_pos hc (half_pos hr)))
    filter_upwards [hEv] with n hn
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (avgSqSinusoidDiff_nonneg _ _ _ _ _ _ _ _ _ _)]
    have hTS_pos : (0 : ℝ) < (T n : ℝ) * S n := by
      have hT1 : (1 : ℝ) ≤ T n := by
        exact_mod_cast (Nat.succ_le_succ (Nat.zero_le n)).trans (hT_ge n)
      have hS1 : (1 : ℝ) ≤ S n := by
        exact_mod_cast (Nat.succ_le_succ (Nat.zero_le n)).trans (hS_ge n)
      positivity
    have havg_le : c * (avgSqSinusoidDiff (ampA θ₀) (ampB θ₀) (freqL θ₀) (freqM θ₀)
        (ampA (θ n)) (ampB (θ n)) (freqL (θ n)) (freqM (θ n)) (T n) (S n) - δ ^ 2) ≤
        ∫ ω, centeredLADObj θ₀ ε (T n) (S n) ω (θ n) ∂P := by
      rw [integral_centeredLADObj_eq_avg hnoise, avgSqSinusoidDiff_def]
      have hcard : ∑ _t ∈ Finset.Icc 1 (T n), ∑ _s ∈ Finset.Icc 1 (S n), (1 : ℝ) =
          (T n : ℝ) * S n := by
        simp [Finset.sum_const, Nat.card_Icc]
      have hsum_ge : c * ((∑ t ∈ Finset.Icc 1 (T n), ∑ s ∈ Finset.Icc 1 (S n),
          signalDiff θ₀ (θ n) t s ^ 2) - (T n : ℝ) * S n * δ ^ 2) ≤
          ∑ t ∈ Finset.Icc 1 (T n), ∑ s ∈ Finset.Icc 1 (S n),
            ∫ ω, ladIncrement θ₀ ε t s ω (θ n) ∂P := by
        calc c * ((∑ t ∈ Finset.Icc 1 (T n), ∑ s ∈ Finset.Icc 1 (S n),
              signalDiff θ₀ (θ n) t s ^ 2) - (T n : ℝ) * S n * δ ^ 2)
            = ∑ t ∈ Finset.Icc 1 (T n), ∑ s ∈ Finset.Icc 1 (S n),
                c * (signalDiff θ₀ (θ n) t s ^ 2 - δ ^ 2) := by
              rw [← hcard]; simp only [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib,
                Finset.sum_mul, one_mul]
          _ ≤ ∑ t ∈ Finset.Icc 1 (T n), ∑ s ∈ Finset.Icc 1 (S n),
                ∫ ω, ladIncrement θ₀ ε t s ω (θ n) ∂P :=
              Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun s _ ↦
                hsep θ₀ (θ n) t s (abs_signalDiff_le hR.le hθ₀_box (hbox_sub (hθ_mem n)) t s)
      have hinv_nn : 0 ≤ ((T n : ℝ) * S n)⁻¹ := inv_nonneg.mpr hTS_pos.le
      calc c * (((T n : ℝ) * S n)⁻¹ *
              (∑ t ∈ Finset.Icc 1 (T n), ∑ s ∈ Finset.Icc 1 (S n),
                (sinusoidEval (ampA (θ n)) (ampB (θ n)) (freqL (θ n)) (freqM (θ n)) t s -
                  sinusoidEval (ampA θ₀) (ampB θ₀) (freqL θ₀) (freqM θ₀) t s) ^ 2) - δ ^ 2)
          = ((T n : ℝ) * S n)⁻¹ * (c * ((∑ t ∈ Finset.Icc 1 (T n), ∑ s ∈ Finset.Icc 1 (S n),
              signalDiff θ₀ (θ n) t s ^ 2) - (T n : ℝ) * S n * δ ^ 2)) := by
            have hsq_eq : ∀ t s,
                (sinusoidEval (ampA (θ n)) (ampB (θ n)) (freqL (θ n)) (freqM (θ n)) t s -
                  sinusoidEval (ampA θ₀) (ampB θ₀) (freqL θ₀) (freqM θ₀) t s) ^ 2 =
                signalDiff θ₀ (θ n) t s ^ 2 := fun t s ↦ by
              change (sinusoidSignal (θ n) t s - sinusoidSignal θ₀ t s) ^ 2 =
                (sinusoidSignal θ₀ t s - sinusoidSignal (θ n) t s) ^ 2
              ring
            simp_rw [hsq_eq]
            have hinv_mul : ((T n : ℝ) * S n)⁻¹ * ((T n : ℝ) * S n) = 1 :=
              inv_mul_cancel₀ hTS_pos.ne'
            calc c * (((T n : ℝ) * S n)⁻¹ *
                    (∑ t ∈ Finset.Icc 1 (T n), ∑ s ∈ Finset.Icc 1 (S n),
                      signalDiff θ₀ (θ n) t s ^ 2) - δ ^ 2)
                = c * (((T n : ℝ) * S n)⁻¹ *
                    (∑ t ∈ Finset.Icc 1 (T n), ∑ s ∈ Finset.Icc 1 (S n),
                      signalDiff θ₀ (θ n) t s ^ 2) -
                    (((T n : ℝ) * S n)⁻¹ * ((T n : ℝ) * S n)) * δ ^ 2) := by
                  rw [hinv_mul, one_mul]
              _ = ((T n : ℝ) * S n)⁻¹ * (c * ((∑ t ∈ Finset.Icc 1 (T n), ∑ s ∈ Finset.Icc 1 (S n),
                    signalDiff θ₀ (θ n) t s ^ 2) - (T n : ℝ) * S n * δ ^ 2)) := by ring
        _ ≤ ((T n : ℝ) * S n)⁻¹ * ∑ t ∈ Finset.Icc 1 (T n), ∑ s ∈ Finset.Icc 1 (S n),
              ∫ ω, ladIncrement θ₀ ε t s ω (θ n) ∂P :=
            mul_le_mul_of_nonneg_left hsum_ge hinv_nn
    have hδ_sq : δ ^ 2 = r / 2 := Real.sq_sqrt (half_pos hr).le
    have hlt_r2 : avgSqSinusoidDiff (ampA θ₀) (ampB θ₀) (freqL θ₀) (freqM θ₀)
        (ampA (θ n)) (ampB (θ n)) (freqL (θ n)) (freqM (θ n)) (T n) (S n) - δ ^ 2 < r / 2 := by
      nlinarith
    linarith
  have hT_tendsto : Tendsto T atTop atTop :=
    tendsto_atTop_mono hT_ge (tendsto_add_atTop_nat 1)
  have hS_tendsto : Tendsto S atTop atTop :=
    tendsto_atTop_mono hS_ge (tendsto_add_atTop_nat 1)
  obtain ⟨σ, hσ⟩ := tendsto_params_of_tendsto_avgSqSinusoidDiff hp
    (ampA θ₀) (ampB θ₀) (freqL θ₀) (freqM θ₀) hid.1
    hint.freqL_mem_Ioo hint.freqM_mem_Ioo hid.2 hT_tendsto hS_tendsto
    (fun n ↦ ampA (θ n)) (fun n ↦ ampB (θ n)) (fun n ↦ freqL (θ n)) (fun n ↦ freqM (θ n))
    (fun n k ↦ ⟨hKR _ (hθ_mem n k).1, hKR _ (hθ_mem n k).2.1⟩)
    (fun n k ↦ (hθ_mem n k).2.2.1) (fun n k ↦ (hθ_mem n k).2.2.2) hsq_tendsto
  have hcoord_tendsto : ∀ x : Fin p × Fin 4,
      Tendsto (fun n ↦ permuteParam (σ n)⁻¹ (θ n) x) atTop (𝓝 (θ₀ x)) := by
    intro ⟨k, j⟩
    obtain ⟨hA, hB, hL, hM_rate⟩ := hσ k
    have hT_inv : Tendsto (fun n ↦ (T n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hT_tendsto)
    have hS_inv : Tendsto (fun n ↦ (S n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hS_tendsto)
    have hL_diff : Tendsto (fun n ↦ freqL (θ n) (σ n k) - freqL θ₀ k) atTop (𝓝 0) := by
      have hprod := hT_inv.mul hL
      rw [zero_mul] at hprod
      refine hprod.congr' ?_
      filter_upwards [hT_tendsto.eventually_ge_atTop 1] with n hn
      have hTpos : (T n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hTpos]
    have hM_diff : Tendsto (fun n ↦ freqM (θ n) (σ n k) - freqM θ₀ k) atTop (𝓝 0) := by
      have hprod := hS_inv.mul hM_rate
      rw [zero_mul] at hprod
      refine hprod.congr' ?_
      filter_upwards [hS_tendsto.eventually_ge_atTop 1] with n hn
      have hSpos : (S n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hSpos]
    have hidx : ∀ n, Equiv.symm (σ n)⁻¹ k = σ n k := fun _ ↦ rfl
    fin_cases j
    · simpa [permuteParam_apply, hidx, ampA_eq] using hA
    · simpa [permuteParam_apply, hidx, ampB_eq] using hB
    · simpa [permuteParam_apply, hidx, freqL_eq] using
        hL_diff.add (tendsto_const_nhds (x := freqL θ₀ k))
    · simpa [permuteParam_apply, hidx, freqM_eq] using
        hM_diff.add (tendsto_const_nhds (x := freqM θ₀ k))
  have hparam_tendsto : Tendsto (fun n ↦ permuteParam (σ n)⁻¹ (θ n)) atTop (𝓝 θ₀) := by
    have hpi : Tendsto (fun n (x : Fin p × Fin 4) ↦ permuteParam (σ n)⁻¹ (θ n) x)
        atTop (𝓝 (fun x : Fin p × Fin 4 ↦ θ₀ x)) := tendsto_pi_nhds.mpr hcoord_tendsto
    exact ((EuclideanSpace.equiv (Fin p × Fin 4) ℝ).symm.continuous.tendsto _).comp hpi
  obtain ⟨n, hn⟩ := (hparam_tendsto.eventually (Metric.ball_mem_nhds θ₀ hε₀)).exists
  linarith [hθ_far n (σ n)⁻¹]

/-! ### 4. Sub-Gaussian concentration, Lipschitz net, and almost-sure uniform convergence -/

private lemma abs_sinusoidSignal_sub_le {p : ℕ} {R : ℝ} (hR : 0 ≤ R) {θ₁ θ₂ : Param p}
    (hθ₁ : θ₁ ∈ paramBox (Set.Icc (-R) R) p) (t s T S : ℕ) (ht : t ≤ T) (hs : s ≤ S) :
    |sinusoidSignal θ₂ t s - sinusoidSignal θ₁ t s| ≤
      ((p : ℝ) * (2 + 2 * R) + 1) * ((T : ℝ) + S + 1) * dist θ₁ θ₂ := by
  rw [sinusoidSignal_eq, sinusoidSignal_eq, ← Finset.sum_sub_distrib]
  have hterm : ∀ k : Fin p,
      |(ampA θ₂ k * Real.cos (freqL θ₂ k * t + freqM θ₂ k * s) +
          ampB θ₂ k * Real.sin (freqL θ₂ k * t + freqM θ₂ k * s)) -
        (ampA θ₁ k * Real.cos (freqL θ₁ k * t + freqM θ₁ k * s) +
          ampB θ₁ k * Real.sin (freqL θ₁ k * t + freqM θ₁ k * s))| ≤
      (2 + 2 * R) * ((T : ℝ) + S + 1) * dist θ₁ θ₂ := fun k ↦ by
    set φ₁ := freqL θ₁ k * t + freqM θ₁ k * s
    set φ₂ := freqL θ₂ k * t + freqM θ₂ k * s
    have hd_coord : ∀ j : Fin 4, |θ₂ (k, j) - θ₁ (k, j)| ≤ dist θ₁ θ₂ := fun j ↦ by
      rw [dist_comm, dist_eq_norm]
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (θ₂ - θ₁) (k, j)
    have hφ : |φ₂ - φ₁| ≤ ((T : ℝ) + S) * dist θ₁ θ₂ := by
      have heq : φ₂ - φ₁ = (freqL θ₂ k - freqL θ₁ k) * t + (freqM θ₂ k - freqM θ₁ k) * s := by
        dsimp [φ₁, φ₂]; ring
      rw [heq]
      calc |(freqL θ₂ k - freqL θ₁ k) * t + (freqM θ₂ k - freqM θ₁ k) * s|
          ≤ |(freqL θ₂ k - freqL θ₁ k) * t| + |(freqM θ₂ k - freqM θ₁ k) * s| := abs_add_le _ _
        _ = |θ₂ (k, 2) - θ₁ (k, 2)| * (t : ℝ) + |θ₂ (k, 3) - θ₁ (k, 3)| * (s : ℝ) := by
            rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast]; rfl
        _ ≤ dist θ₁ θ₂ * (T : ℝ) + dist θ₁ θ₂ * (S : ℝ) := add_le_add
            (mul_le_mul (hd_coord 2) (Nat.cast_le.mpr ht) (Nat.cast_nonneg _) dist_nonneg)
            (mul_le_mul (hd_coord 3) (Nat.cast_le.mpr hs) (Nat.cast_nonneg _) dist_nonneg)
        _ = ((T : ℝ) + S) * dist θ₁ θ₂ := by ring
    obtain ⟨hA₁, hB₁, _, _⟩ := hθ₁ k
    have hA₁_le : |ampA θ₁ k| ≤ R := abs_le.mpr hA₁
    have hB₁_le : |ampB θ₁ k| ≤ R := abs_le.mpr hB₁
    have hcos_part : |ampA θ₂ k * Real.cos φ₂ - ampA θ₁ k * Real.cos φ₁| ≤
        |θ₂ (k, 0) - θ₁ (k, 0)| + R * |φ₂ - φ₁| := by
      rw [show ampA θ₂ k * Real.cos φ₂ - ampA θ₁ k * Real.cos φ₁ =
        (ampA θ₂ k - ampA θ₁ k) * Real.cos φ₂ + ampA θ₁ k * (Real.cos φ₂ - Real.cos φ₁) by ring]
      calc |(ampA θ₂ k - ampA θ₁ k) * Real.cos φ₂ + ampA θ₁ k * (Real.cos φ₂ - Real.cos φ₁)|
          ≤ |θ₂ (k, 0) - θ₁ (k, 0)| * |Real.cos φ₂| +
              |ampA θ₁ k| * |Real.cos φ₂ - Real.cos φ₁| :=
            (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul]; rfl)
        _ ≤ |θ₂ (k, 0) - θ₁ (k, 0)| * 1 + R * |φ₂ - φ₁| := add_le_add
            (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _))
            (mul_le_mul hA₁_le (Real.abs_cos_sub_cos_le φ₂ φ₁) (abs_nonneg _) hR)
        _ = |θ₂ (k, 0) - θ₁ (k, 0)| + R * |φ₂ - φ₁| := by ring
    have hsin_part : |ampB θ₂ k * Real.sin φ₂ - ampB θ₁ k * Real.sin φ₁| ≤
        |θ₂ (k, 1) - θ₁ (k, 1)| + R * |φ₂ - φ₁| := by
      rw [show ampB θ₂ k * Real.sin φ₂ - ampB θ₁ k * Real.sin φ₁ =
        (ampB θ₂ k - ampB θ₁ k) * Real.sin φ₂ + ampB θ₁ k * (Real.sin φ₂ - Real.sin φ₁) by ring]
      calc |(ampB θ₂ k - ampB θ₁ k) * Real.sin φ₂ + ampB θ₁ k * (Real.sin φ₂ - Real.sin φ₁)|
          ≤ |θ₂ (k, 1) - θ₁ (k, 1)| * |Real.sin φ₂| +
              |ampB θ₁ k| * |Real.sin φ₂ - Real.sin φ₁| :=
            (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul]; rfl)
        _ ≤ |θ₂ (k, 1) - θ₁ (k, 1)| * 1 + R * |φ₂ - φ₁| := add_le_add
            (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _))
            (mul_le_mul hB₁_le (Real.abs_sin_sub_sin_le φ₂ φ₁) (abs_nonneg _) hR)
        _ = |θ₂ (k, 1) - θ₁ (k, 1)| + R * |φ₂ - φ₁| := by ring
    have hrew : (ampA θ₂ k * Real.cos φ₂ + ampB θ₂ k * Real.sin φ₂) -
        (ampA θ₁ k * Real.cos φ₁ + ampB θ₁ k * Real.sin φ₁) =
        (ampA θ₂ k * Real.cos φ₂ - ampA θ₁ k * Real.cos φ₁) +
          (ampB θ₂ k * Real.sin φ₂ - ampB θ₁ k * Real.sin φ₁) := by ring
    rw [hrew]
    calc |(ampA θ₂ k * Real.cos φ₂ - ampA θ₁ k * Real.cos φ₁) +
            (ampB θ₂ k * Real.sin φ₂ - ampB θ₁ k * Real.sin φ₁)|
        ≤ |ampA θ₂ k * Real.cos φ₂ - ampA θ₁ k * Real.cos φ₁| +
            |ampB θ₂ k * Real.sin φ₂ - ampB θ₁ k * Real.sin φ₁| := abs_add_le _ _
      _ ≤ (|θ₂ (k, 0) - θ₁ (k, 0)| + R * |φ₂ - φ₁|) +
            (|θ₂ (k, 1) - θ₁ (k, 1)| + R * |φ₂ - φ₁|) := add_le_add hcos_part hsin_part
      _ ≤ (dist θ₁ θ₂ + R * (((T : ℝ) + S) * dist θ₁ θ₂)) +
            (dist θ₁ θ₂ + R * (((T : ℝ) + S) * dist θ₁ θ₂)) := by
          gcongr
          · exact hd_coord 0
          · exact hd_coord 1
      _ ≤ (2 + 2 * R) * ((T : ℝ) + S + 1) * dist θ₁ θ₂ := by
          nlinarith [dist_nonneg (x := θ₁) (y := θ₂), (Nat.cast_nonneg T : (0 : ℝ) ≤ T),
            (Nat.cast_nonneg S : (0 : ℝ) ≤ S)]
  calc |∑ k : Fin p, ((ampA θ₂ k * Real.cos (freqL θ₂ k * t + freqM θ₂ k * s) +
          ampB θ₂ k * Real.sin (freqL θ₂ k * t + freqM θ₂ k * s)) -
        (ampA θ₁ k * Real.cos (freqL θ₁ k * t + freqM θ₁ k * s) +
          ampB θ₁ k * Real.sin (freqL θ₁ k * t + freqM θ₁ k * s)))|
      ≤ ∑ k : Fin p, |(ampA θ₂ k * Real.cos (freqL θ₂ k * t + freqM θ₂ k * s) +
          ampB θ₂ k * Real.sin (freqL θ₂ k * t + freqM θ₂ k * s)) -
        (ampA θ₁ k * Real.cos (freqL θ₁ k * t + freqM θ₁ k * s) +
          ampB θ₁ k * Real.sin (freqL θ₁ k * t + freqM θ₁ k * s))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin p, (2 + 2 * R) * ((T : ℝ) + S + 1) * dist θ₁ θ₂ := Finset.sum_le_sum fun k _ ↦
        hterm k
    _ = (p : ℝ) * (2 + 2 * R) * ((T : ℝ) + S + 1) * dist θ₁ θ₂ := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ((p : ℝ) * (2 + 2 * R) + 1) * ((T : ℝ) + S + 1) * dist θ₁ θ₂ := by
        nlinarith [dist_nonneg (x := θ₁) (y := θ₂), (Nat.cast_nonneg T : (0 : ℝ) ≤ T),
          (Nat.cast_nonneg S : (0 : ℝ) ≤ S)]

private lemma abs_centeredLADObj_sub_le {p : ℕ} {Ω : Type*} (θ₀ : Param p)
    (ε : ℕ × ℕ → Ω → ℝ) {R : ℝ} (hR : 0 ≤ R) {θ₁ θ₂ : Param p}
    (hθ₁ : θ₁ ∈ paramBox (Set.Icc (-R) R) p) (T S : ℕ) (ω : Ω) :
    |centeredLADObj θ₀ ε T S ω θ₁ - centeredLADObj θ₀ ε T S ω θ₂| ≤
      ((p : ℝ) * (2 + 2 * R) + 1) * ((T : ℝ) + S + 1) * dist θ₁ θ₂ := by
  by_cases hT0 : T = 0
  · subst hT0
    simp only [centeredLADObj_eq_avg, Nat.cast_zero, zero_mul, inv_zero, sub_self,
      abs_zero, zero_add]
    positivity
  by_cases hS0 : S = 0
  · subst hS0
    simp only [centeredLADObj_eq_avg, Nat.cast_zero, mul_zero, inv_zero, zero_mul, sub_zero,
      abs_zero, add_zero]
    positivity
  have hTS_pos : (0 : ℝ) < (T : ℝ) * S := by
    have : 1 ≤ T := Nat.one_le_iff_ne_zero.mpr hT0
    have : 1 ≤ S := Nat.one_le_iff_ne_zero.mpr hS0
    positivity
  rw [centeredLADObj_eq_avg, centeredLADObj_eq_avg, ← mul_sub, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr hTS_pos.le), ← Finset.sum_sub_distrib]
  set L := ((p : ℝ) * (2 + 2 * R) + 1) * ((T : ℝ) + S + 1) * dist θ₁ θ₂
  have hcard : ∑ _t ∈ Finset.Icc 1 T, ∑ _s ∈ Finset.Icc 1 S, (1 : ℝ) = (T : ℝ) * S := by
    simp [Finset.sum_const, Nat.card_Icc]
  have hsum : |∑ t ∈ Finset.Icc 1 T, ∑ s ∈ Finset.Icc 1 S,
      (ladIncrement θ₀ ε t s ω θ₁ - ladIncrement θ₀ ε t s ω θ₂)| ≤ (T : ℝ) * S * L := by
    calc |∑ t ∈ Finset.Icc 1 T, ∑ s ∈ Finset.Icc 1 S,
          (ladIncrement θ₀ ε t s ω θ₁ - ladIncrement θ₀ ε t s ω θ₂)|
        ≤ ∑ t ∈ Finset.Icc 1 T, |∑ s ∈ Finset.Icc 1 S,
            (ladIncrement θ₀ ε t s ω θ₁ - ladIncrement θ₀ ε t s ω θ₂)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ t ∈ Finset.Icc 1 T, ∑ s ∈ Finset.Icc 1 S,
            |ladIncrement θ₀ ε t s ω θ₁ - ladIncrement θ₀ ε t s ω θ₂| :=
          Finset.sum_le_sum fun t _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t ∈ Finset.Icc 1 T, ∑ _s ∈ Finset.Icc 1 S, L := by
          refine Finset.sum_le_sum fun t ht ↦ Finset.sum_le_sum fun s hs ↦ ?_
          have hinc : |ladIncrement θ₀ ε t s ω θ₁ - ladIncrement θ₀ ε t s ω θ₂| ≤
              |sinusoidSignal θ₂ t s - sinusoidSignal θ₁ t s| := by
            rw [ladIncrement_def, ladIncrement_def, sub_sub_sub_cancel_right]
            exact (abs_abs_sub_abs_le_abs_sub _ _).trans_eq
              (congrArg abs (by rw [signalDiff_def, signalDiff_def]; ring))
          exact hinc.trans (abs_sinusoidSignal_sub_le hR hθ₁ t s T S
            (Finset.mem_Icc.mp ht).2 (Finset.mem_Icc.mp hs).2)
      _ = (T : ℝ) * S * L := by
          rw [← hcard]; simp only [Finset.sum_mul, one_mul]
  have heq_sum : ∑ x ∈ Finset.Icc 1 T,
      (∑ s ∈ Finset.Icc 1 S, ladIncrement θ₀ ε x s ω θ₁ -
        ∑ s ∈ Finset.Icc 1 S, ladIncrement θ₀ ε x s ω θ₂) =
      ∑ t ∈ Finset.Icc 1 T, ∑ s ∈ Finset.Icc 1 S,
        (ladIncrement θ₀ ε t s ω θ₁ - ladIncrement θ₀ ε t s ω θ₂) := by
    simp only [Finset.sum_sub_distrib]
  rw [heq_sum]
  calc ((T : ℝ) * S)⁻¹ * |∑ t ∈ Finset.Icc 1 T, ∑ s ∈ Finset.Icc 1 S,
        (ladIncrement θ₀ ε t s ω θ₁ - ladIncrement θ₀ ε t s ω θ₂)|
      ≤ ((T : ℝ) * S)⁻¹ * ((T : ℝ) * S * L) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hTS_pos.le)
    _ = L := inv_mul_cancel_left₀ hTS_pos.ne' L

private lemma integrable_centeredLADObj {p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℕ × ℕ → Ω → ℝ} {g : ℝ → ℝ} (hnoise : IsLADNoise P ε g)
    (θ₀ θ : Param p) (T S : ℕ) :
    Integrable (fun ω ↦ centeredLADObj θ₀ ε T S ω θ) P := by
  simp_rw [centeredLADObj_eq_avg]
  exact (integrable_finsetSum _ fun t _ ↦
    integrable_finsetSum _ fun s _ ↦ integrable_ladIncrement hnoise θ₀ θ t s).const_mul _

private lemma abs_integral_centeredLADObj_sub_le {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ε : ℕ × ℕ → Ω → ℝ} {g : ℝ → ℝ}
    (hnoise : IsLADNoise P ε g) (θ₀ : Param p) {R : ℝ} (hR : 0 ≤ R) {θ₁ θ₂ : Param p}
    (hθ₁ : θ₁ ∈ paramBox (Set.Icc (-R) R) p) (T S : ℕ) :
    |∫ ω, centeredLADObj θ₀ ε T S ω θ₁ ∂P - ∫ ω, centeredLADObj θ₀ ε T S ω θ₂ ∂P| ≤
      ((p : ℝ) * (2 + 2 * R) + 1) * ((T : ℝ) + S + 1) * dist θ₁ θ₂ := by
  rw [← integral_sub (integrable_centeredLADObj hnoise θ₀ θ₁ T S)
    (integrable_centeredLADObj hnoise θ₀ θ₂ T S)]
  calc |∫ ω, (centeredLADObj θ₀ ε T S ω θ₁ - centeredLADObj θ₀ ε T S ω θ₂) ∂P|
      ≤ ∫ ω, |centeredLADObj θ₀ ε T S ω θ₁ - centeredLADObj θ₀ ε T S ω θ₂| ∂P :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _ : Ω, ((p : ℝ) * (2 + 2 * R) + 1) * ((T : ℝ) + S + 1) * dist θ₁ θ₂ ∂P :=
        integral_mono ((integrable_centeredLADObj hnoise θ₀ θ₁ T S).sub
          (integrable_centeredLADObj hnoise θ₀ θ₂ T S)).abs (integrable_const _)
          (fun ω ↦ abs_centeredLADObj_sub_le θ₀ ε hR hθ₁ T S ω)
    _ = ((p : ℝ) * (2 + 2 * R) + 1) * ((T : ℝ) + S + 1) * dist θ₁ θ₂ := by
        simp [integral_const]

private lemma measureReal_avg_ge_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ × ℕ → Ω → ℝ} (hYm : ∀ ts, Measurable (Y ts))
    {M : ℝ} (hM : 0 < M) (hYbd : ∀ ts ω, Y ts ω ∈ Set.Icc (-2 * M) (2 * M))
    (hYmean : ∀ ts, P[Y ts] = 0) (hYindep : iIndepFun Y P)
    {T S : ℕ} (hT : 1 ≤ T) (hS : 1 ≤ S) {r : ℝ} (hr : 0 ≤ r) :
    P.real {ω | r ≤ ((T : ℝ) * S)⁻¹ * ∑ ts ∈ Finset.Icc 1 T ×ˢ Finset.Icc 1 S, Y ts ω} ≤
      Real.exp (- (T : ℝ) * S * r ^ 2 / (8 * M ^ 2)) := by
  let I : Finset (ℕ × ℕ) := Finset.Icc 1 T ×ˢ Finset.Icc 1 S
  have hI_card : (I.card : ℝ) = (T : ℝ) * S := by simp [I, Finset.card_product, Nat.card_Icc]
  have hTS_pos : (0 : ℝ) < (T : ℝ) * S := by
    have : (1 : ℝ) ≤ T := Nat.one_le_cast.mpr hT
    have : (1 : ℝ) ≤ S := Nat.one_le_cast.mpr hS
    positivity
  have hYsubG : ∀ ts, HasSubgaussianMGF (Y ts) (Real.toNNReal (4 * M ^ 2)) P := fun ts ↦ by
    have hsg := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
      (hYm ts).aemeasurable (ae_of_all _ (hYbd ts)) (hYmean ts)
    have hc_eq : (‖2 * M - -2 * M‖₊ / 2) ^ 2 = Real.toNNReal (4 * M ^ 2) := by
      apply NNReal.coe_inj.mp
      rw [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm, Real.norm_eq_abs,
        Real.coe_toNNReal (4 * M ^ 2) (by positivity),
        show 2 * M - -2 * M = 4 * M by ring, abs_of_pos (by positivity)]
      ring
    exact hc_eq ▸ hsg
  have hset : {ω | r ≤ ((T : ℝ) * S)⁻¹ * ∑ ts ∈ I, Y ts ω} =
      {ω | (T : ℝ) * S * r ≤ ∑ ts ∈ I, Y ts ω} := by
    ext ω; simp only [Set.mem_ofPred_eq]
    exact ⟨fun h ↦ by
      have := mul_le_mul_of_nonneg_left h hTS_pos.le
      rwa [mul_inv_cancel_left₀ hTS_pos.ne'] at this,
      fun h ↦ by
        have := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hTS_pos.le)
        rwa [inv_mul_cancel_left₀ hTS_pos.ne'] at this⟩
  rw [hset]
  refine (HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hYindep
    (fun ts _ ↦ hYsubG ts) (mul_nonneg hTS_pos.le hr)).trans_eq ?_
  congr 1
  have hsum_v : ((∑ _i ∈ I, Real.toNNReal (4 * M ^ 2) : ℝ≥0) : ℝ) =
      (T : ℝ) * S * (4 * M ^ 2) := by
    rw [Finset.sum_const, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast, hI_card,
      Real.coe_toNNReal (4 * M ^ 2) (by positivity)]
  rw [hsum_v]
  field_simp [hTS_pos.ne', hM.ne']
  ring

private lemma measureReal_centeredLADObj_ge_le {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ε : ℕ × ℕ → Ω → ℝ} {g : ℝ → ℝ}
    (hnoise : IsLADNoise P ε g) (θ₀ : Param p) {R : ℝ} (hR : 0 ≤ R)
    (hθ₀ : θ₀ ∈ paramBox (Set.Icc (-R) R) p) {θ : Param p}
    (hθ : θ ∈ paramBox (Set.Icc (-R) R) p) {T S : ℕ} (hT : 1 ≤ T) (hS : 1 ≤ S)
    {r : ℝ} (hr : 0 ≤ r) :
    P.real {ω | r ≤ |centeredLADObj θ₀ ε T S ω θ - ∫ ω', centeredLADObj θ₀ ε T S ω' θ ∂P|} ≤
      2 * Real.exp (- (T : ℝ) * S * r ^ 2 / (8 * (4 * (p : ℝ) * R + 1) ^ 2)) := by
  set M := 4 * (p : ℝ) * R + 1
  have hM : 0 < M := by positivity
  let Z : ℕ × ℕ → Ω → ℝ := fun ts ω ↦
    ladIncrement θ₀ ε ts.1 ts.2 ω θ - ∫ ω', ladIncrement θ₀ ε ts.1 ts.2 ω' θ ∂P
  have hZ_meas : ∀ ts, Measurable (Z ts) := fun ts ↦
    ((continuous_abs.measurable.comp ((hnoise.measurable ts.1 ts.2).const_add _)).sub
      (continuous_abs.measurable.comp (hnoise.measurable ts.1 ts.2))).sub_const _
  have hZ_bd : ∀ ts ω, Z ts ω ∈ Set.Icc (-2 * M) (2 * M) := fun ts ω ↦ by
    have h1 : |ladIncrement θ₀ ε ts.1 ts.2 ω θ| ≤ M :=
      (abs_ladIncrement_le_abs_signalDiff θ₀ ε ts.1 ts.2 ω θ).trans
        (abs_signalDiff_le hR hθ₀ hθ ts.1 ts.2)
    have h2 : |∫ ω', ladIncrement θ₀ ε ts.1 ts.2 ω' θ ∂P| ≤ M := by
      calc |∫ ω', ladIncrement θ₀ ε ts.1 ts.2 ω' θ ∂P|
          ≤ ∫ ω', |ladIncrement θ₀ ε ts.1 ts.2 ω' θ| ∂P := abs_integral_le_integral_abs
        _ ≤ ∫ _ : Ω, M ∂P :=
            integral_mono (integrable_ladIncrement hnoise θ₀ θ ts.1 ts.2).abs
              (integrable_const M) fun ω' ↦
                (abs_ladIncrement_le_abs_signalDiff θ₀ ε ts.1 ts.2 ω' θ).trans
                  (abs_signalDiff_le hR hθ₀ hθ ts.1 ts.2)
        _ = M := by simp [integral_const]
    have habs : |Z ts ω| ≤ 2 * M := by
      dsimp [Z]
      calc |ladIncrement θ₀ ε ts.1 ts.2 ω θ - ∫ ω', ladIncrement θ₀ ε ts.1 ts.2 ω' θ ∂P|
          ≤ |ladIncrement θ₀ ε ts.1 ts.2 ω θ| + |∫ ω', ladIncrement θ₀ ε ts.1 ts.2 ω' θ ∂P| :=
            abs_sub _ _
        _ ≤ M + M := add_le_add h1 h2
        _ = 2 * M := by ring
    exact Set.mem_Icc.mpr ⟨by linarith [abs_le.mp habs], by linarith [abs_le.mp habs]⟩
  have hZ_mean : ∀ ts, P[Z ts] = 0 := fun ts ↦ by
    dsimp [Z]
    rw [integral_sub (integrable_ladIncrement hnoise θ₀ θ ts.1 ts.2) (integrable_const _)]
    simp [integral_const]
  have hZ_indep : iIndepFun Z P :=
    hnoise.iIndepFun.comp
      (fun ts x ↦
        (|signalDiff θ₀ θ ts.1 ts.2 + x| - |x|) - ∫ ω', ladIncrement θ₀ ε ts.1 ts.2 ω' θ ∂P)
      (fun _ ↦ by fun_prop)
  have hdiff_eq : ∀ ω, centeredLADObj θ₀ ε T S ω θ - ∫ ω', centeredLADObj θ₀ ε T S ω' θ ∂P =
      ((T : ℝ) * S)⁻¹ * ∑ ts ∈ Finset.Icc 1 T ×ˢ Finset.Icc 1 S, Z ts ω := fun ω ↦ by
    rw [centeredLADObj_eq_avg, integral_centeredLADObj_eq_avg hnoise, ← mul_sub]
    congr 1; simp only [Finset.sum_product, Z, Finset.sum_sub_distrib]
  have hpos_tail := measureReal_avg_ge_le hZ_meas hM hZ_bd hZ_mean hZ_indep hT hS hr
  have hneg_tail : P.real {ω | r ≤ ((T : ℝ) * S)⁻¹ *
      ∑ ts ∈ Finset.Icc 1 T ×ˢ Finset.Icc 1 S, (-Z ts ω)} ≤
      Real.exp (- (T : ℝ) * S * r ^ 2 / (8 * M ^ 2)) :=
    measureReal_avg_ge_le (fun ts ↦ (hZ_meas ts).neg) hM
      (fun ts ω ↦ by
        dsimp only [Pi.neg_apply]
        exact Set.mem_Icc.mpr ⟨by linarith [(hZ_bd ts ω).2], by linarith [(hZ_bd ts ω).1]⟩)
      (fun ts ↦ by simp [integral_neg, hZ_mean ts])
      (hZ_indep.comp (fun _ x ↦ -x) (fun _ ↦ measurable_neg)) hT hS hr
  have hunion : {ω | r ≤ |centeredLADObj θ₀ ε T S ω θ - ∫ ω', centeredLADObj θ₀ ε T S ω' θ ∂P|} ⊆
      {ω | r ≤ ((T : ℝ) * S)⁻¹ * ∑ ts ∈ Finset.Icc 1 T ×ˢ Finset.Icc 1 S, Z ts ω} ∪
        {ω | r ≤ ((T : ℝ) * S)⁻¹ * ∑ ts ∈ Finset.Icc 1 T ×ˢ Finset.Icc 1 S, (-Z ts ω)} := by
    intro ω hω; simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    rcases le_abs.mp hω with h1 | h2
    · exact Or.inl (hdiff_eq ω ▸ h1)
    · refine Or.inr ?_
      have hneg : -(centeredLADObj θ₀ ε T S ω θ - ∫ ω', centeredLADObj θ₀ ε T S ω' θ ∂P) =
          ((T : ℝ) * S)⁻¹ * ∑ ts ∈ Finset.Icc 1 T ×ˢ Finset.Icc 1 S, (-Z ts ω) := by
        rw [hdiff_eq, Finset.sum_neg_distrib, mul_neg]
      exact hneg ▸ h2
  calc P.real {ω | r ≤ |centeredLADObj θ₀ ε T S ω θ - ∫ ω', centeredLADObj θ₀ ε T S ω' θ ∂P|}
      ≤ P.real ({ω | r ≤ ((T : ℝ) * S)⁻¹ * ∑ ts ∈ Finset.Icc 1 T ×ˢ Finset.Icc 1 S, Z ts ω} ∪
          {ω | r ≤ ((T : ℝ) * S)⁻¹ * ∑ ts ∈ Finset.Icc 1 T ×ˢ Finset.Icc 1 S, (-Z ts ω)}) :=
        measureReal_mono hunion
    _ ≤ P.real {ω | r ≤ ((T : ℝ) * S)⁻¹ * ∑ ts ∈ Finset.Icc 1 T ×ˢ Finset.Icc 1 S, Z ts ω} +
          P.real {ω | r ≤ ((T : ℝ) * S)⁻¹ * ∑ ts ∈ Finset.Icc 1 T ×ˢ Finset.Icc 1 S, (-Z ts ω)} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (- (T : ℝ) * S * r ^ 2 / (8 * M ^ 2)) +
          Real.exp (- (T : ℝ) * S * r ^ 2 / (8 * M ^ 2)) := add_le_add hpos_tail hneg_tail
    _ = 2 * Real.exp (- (T : ℝ) * S * r ^ 2 / (8 * M ^ 2)) := by ring

private noncomputable def boxNetPoint (p : ℕ) (B : ℝ) (m : ℕ)
    (idx : Fin p × Fin 4 → Fin m) : Param p :=
  WithLp.toLp 2 (fun x ↦
    if x.2.val < 2 then -B + (2 * B) * ((idx x).1 + (1 / 2 : ℝ)) / (m : ℝ)
    else Real.pi * ((idx x).1 + (1 / 2 : ℝ)) / (m : ℝ))

private lemma boxNetPoint_mem {p : ℕ} {B : ℝ} (hB : 0 ≤ B) {m : ℕ} (hm : 1 ≤ m)
    (idx : Fin p × Fin 4 → Fin m) :
    boxNetPoint p B m idx ∈ paramBox (Set.Icc (-B) B) p := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hamp : ∀ (k : Fin p) (j : Fin 4), j.val < 2 →
      boxNetPoint p B m idx (k, j) ∈ Set.Icc (-B) B := fun k j hj ↦ by
    simp only [boxNetPoint, hj, ↓reduceIte, Set.mem_Icc]
    have hi0 : (0 : ℝ) ≤ (idx (k, j)).1 := Nat.cast_nonneg _
    have him : ((idx (k, j)).1 : ℝ) + 1 ≤ m := by exact_mod_cast (idx (k, j)).2
    constructor
    · have : 0 ≤ (2 * B) * ((idx (k, j)).1 + (1 / 2 : ℝ)) / (m : ℝ) := by positivity
      linarith
    · have hfrac : ((idx (k, j)).1 + (1 / 2 : ℝ)) / (m : ℝ) ≤ 1 := by
        rw [div_le_one hm_pos]; linarith
      have hmul : (2 * B) * (((idx (k, j)).1 + (1 / 2 : ℝ)) / (m : ℝ)) ≤ (2 * B) * 1 :=
        mul_le_mul_of_nonneg_left hfrac (by positivity)
      rw [← mul_div_assoc] at hmul
      linarith
  have hfreq : ∀ (k : Fin p) (j : Fin 4), ¬ j.val < 2 →
      boxNetPoint p B m idx (k, j) ∈ Set.Icc 0 Real.pi := fun k j hj ↦ by
    simp only [boxNetPoint, hj, ↓reduceIte, Set.mem_Icc]
    have hi0 : (0 : ℝ) ≤ (idx (k, j)).1 := Nat.cast_nonneg _
    have him : ((idx (k, j)).1 : ℝ) + 1 ≤ m := by exact_mod_cast (idx (k, j)).2
    refine ⟨by positivity, ?_⟩
    have hfrac : ((idx (k, j)).1 + (1 / 2 : ℝ)) / (m : ℝ) ≤ 1 := by
      rw [div_le_one hm_pos]; linarith
    have hmul : Real.pi * (((idx (k, j)).1 + (1 / 2 : ℝ)) / (m : ℝ)) ≤ Real.pi * 1 :=
      mul_le_mul_of_nonneg_left hfrac Real.pi_pos.le
    rw [← mul_div_assoc] at hmul
    linarith
  exact fun k ↦ ⟨hamp k 0 (by decide), hamp k 1 (by decide),
    hfreq k 2 (by decide), hfreq k 3 (by decide)⟩

private lemma exists_gridMidpoint_dist_le {a b : ℝ} (hab : a < b) {m : ℕ} (hm : 1 ≤ m)
    {y : ℝ} (hy : y ∈ Set.Icc a b) :
    ∃ i : Fin m, |y - (a + (b - a) * ((i.1 : ℝ) + 1 / 2) / (m : ℝ))| ≤
      (b - a) / (2 * (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hba : 0 < b - a := sub_pos.mpr hab
  let k : ℕ := min (⌊(y - a) * (m : ℝ) / (b - a)⌋₊) (m - 1)
  have hk_lt : k < m := lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt (by omega) zero_lt_one)
  refine ⟨⟨k, hk_lt⟩, abs_le.mpr ⟨?_, ?_⟩⟩
  · have hya : 0 ≤ y - a := sub_nonneg.mpr hy.1
    have hk_le : (k : ℝ) ≤ (y - a) * (m : ℝ) / (b - a) :=
      (Nat.cast_le.mpr (Nat.min_le_left _ _)).trans (Nat.floor_le (by positivity))
    have hdiv : ((b - a) * (k : ℝ)) / (m : ℝ) ≤ y - a := by
      rw [div_le_iff₀ hm_pos]
      have := (le_div_iff₀ hba).mp hk_le
      linarith
    have hsplit : (b - a) * ((k : ℝ) + 1 / 2) / (m : ℝ) =
        ((b - a) * (k : ℝ)) / (m : ℝ) + (b - a) / (2 * (m : ℝ)) := by ring
    dsimp only
    linarith
  · have hk_ge : (y - a) * (m : ℝ) / (b - a) - 1 ≤ (k : ℝ) := by
      dsimp [k]
      rcases le_total (⌊(y - a) * (m : ℝ) / (b - a)⌋₊) (m - 1) with hle | hge
      · rw [Nat.min_eq_left hle]
        linarith [Nat.lt_floor_add_one ((y - a) * (m : ℝ) / (b - a))]
      · rw [Nat.min_eq_right hge]
        have hsub1 : (m : ℝ) - 1 = ((m - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hm, Nat.cast_one]
        rw [← hsub1]
        have htop : (y - a) * (m : ℝ) / (b - a) ≤ (m : ℝ) := by
          rw [div_le_iff₀ hba]
          nlinarith [hy.2]
        linarith
    have hdiv : y - a - (b - a) / (m : ℝ) ≤ ((b - a) * (k : ℝ)) / (m : ℝ) := by
      rw [le_div_iff₀ hm_pos]
      have := (div_sub_one hba.ne') ▸ hk_ge
      have hmul := (div_le_iff₀ hba).mp this
      have hba_m : ((b - a) / (m : ℝ)) * (m : ℝ) = b - a := div_mul_cancel₀ _ hm_pos.ne'
      linarith
    have hsplit : (b - a) * ((k : ℝ) + 1 / 2) / (m : ℝ) =
        ((b - a) * (k : ℝ)) / (m : ℝ) + (b - a) / (2 * (m : ℝ)) := by ring
    have htwo : (b - a) / (m : ℝ) = 2 * ((b - a) / (2 * (m : ℝ))) := by ring
    dsimp only
    linarith

private lemma exists_boxNetPoint_dist_le {p : ℕ} {B : ℝ} (hpiB : Real.pi ≤ B) {m : ℕ} (hm : 1 ≤ m)
    {θ : Param p} (hθ : θ ∈ paramBox (Set.Icc (-B) B) p) :
    ∃ idx : Fin p × Fin 4 → Fin m, dist θ (boxNetPoint p B m idx) ≤
      Real.sqrt (4 * (p : ℝ)) * (B / (m : ℝ)) := by
  have hB : 0 < B := lt_of_lt_of_le Real.pi_pos hpiB
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hex_coord : ∀ x : Fin p × Fin 4, ∃ i : Fin m,
      |θ x - boxNetPoint p B m (fun _ ↦ i) x| ≤ B / (m : ℝ) := fun ⟨k, j⟩ ↦ by
    obtain ⟨hA, hB', hL, hM'⟩ := hθ k
    fin_cases j
    · dsimp only; obtain ⟨i, hi⟩ := exists_gridMidpoint_dist_le (by linarith : -B < B) hm hA
      refine ⟨i, ?_⟩
      change |θ (k, 0) - (-B + (2 * B) * ((i.1 : ℝ) + 1 / 2) / (m : ℝ))| ≤ B / (m : ℝ)
      have hmid : -B + (B - -B) * ((i.1 : ℝ) + 1 / 2) / (m : ℝ) =
          -B + (2 * B) * ((i.1 : ℝ) + 1 / 2) / (m : ℝ) := by ring
      rw [← hmid]; exact hi.trans_eq (by ring)
    · dsimp only; obtain ⟨i, hi⟩ := exists_gridMidpoint_dist_le (by linarith : -B < B) hm hB'
      refine ⟨i, ?_⟩
      change |θ (k, 1) - (-B + (2 * B) * ((i.1 : ℝ) + 1 / 2) / (m : ℝ))| ≤ B / (m : ℝ)
      have hmid : -B + (B - -B) * ((i.1 : ℝ) + 1 / 2) / (m : ℝ) =
          -B + (2 * B) * ((i.1 : ℝ) + 1 / 2) / (m : ℝ) := by ring
      rw [← hmid]; exact hi.trans_eq (by ring)
    · dsimp only; obtain ⟨i, hi⟩ := exists_gridMidpoint_dist_le Real.pi_pos hm hL
      refine ⟨i, ?_⟩
      change |θ (k, 2) - Real.pi * ((i.1 : ℝ) + 1 / 2) / (m : ℝ)| ≤ B / (m : ℝ)
      have hmid : (0 : ℝ) + (Real.pi - 0) * ((i.1 : ℝ) + 1 / 2) / (m : ℝ) =
          Real.pi * ((i.1 : ℝ) + 1 / 2) / (m : ℝ) := by ring
      rw [← hmid]; exact hi.trans (div_le_div₀ hB.le (by linarith) hm_pos (by linarith))
    · dsimp only; obtain ⟨i, hi⟩ := exists_gridMidpoint_dist_le Real.pi_pos hm hM'
      refine ⟨i, ?_⟩
      change |θ (k, 3) - Real.pi * ((i.1 : ℝ) + 1 / 2) / (m : ℝ)| ≤ B / (m : ℝ)
      have hmid : (0 : ℝ) + (Real.pi - 0) * ((i.1 : ℝ) + 1 / 2) / (m : ℝ) =
          Real.pi * ((i.1 : ℝ) + 1 / 2) / (m : ℝ) := by ring
      rw [← hmid]; exact hi.trans (div_le_div₀ hB.le (by linarith) hm_pos (by linarith))
  choose idx hidx using hex_coord
  refine ⟨idx, ?_⟩
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  have hsum : ∑ x : Fin p × Fin 4, ‖θ x - boxNetPoint p B m idx x‖ ^ 2 ≤
      4 * (p : ℝ) * (B / (m : ℝ)) ^ 2 := by
    calc ∑ x : Fin p × Fin 4, ‖θ x - boxNetPoint p B m idx x‖ ^ 2
        ≤ ∑ _x : Fin p × Fin 4, (B / (m : ℝ)) ^ 2 := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hidx x) 2
      _ = 4 * (p : ℝ) * (B / (m : ℝ)) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
          ring
  calc Real.sqrt (∑ x : Fin p × Fin 4, ‖θ x - boxNetPoint p B m idx x‖ ^ 2)
      ≤ Real.sqrt (4 * (p : ℝ) * (B / (m : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt (4 * (p : ℝ)) * Real.sqrt ((B / (m : ℝ)) ^ 2) :=
        Real.sqrt_mul (by positivity) _
    _ = Real.sqrt (4 * (p : ℝ)) * (B / (m : ℝ)) := by
        rw [Real.sqrt_sq (div_nonneg hB.le hm_pos.le)]

private lemma summable_pow_mul_exp_neg (d : ℕ) {a : ℝ} (ha : 0 < a) :
    Summable (fun n : ℕ ↦ (n : ℝ) ^ d * Real.exp (-a * (n : ℝ))) := by
  have he_lt : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)
  have hlim : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ) / (n : ℝ)) ^ d * Real.exp (-a))
      atTop (𝓝 (1 ^ d * Real.exp (-a))) := by
    have h1 : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
      have hadd := tendsto_const_nhds (x := (1 : ℝ)).add
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      rw [add_zero] at hadd
      refine hadd.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp only [Function.comp_apply]
      field_simp [hn0]
    exact (h1.pow d).mul tendsto_const_nhds
  rw [one_pow, one_mul] at hlim
  have hmid : Real.exp (-a) < (Real.exp (-a) + 1) / 2 := by linarith
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hlim.eventually (eventually_lt_nhds hmid))
  refine summable_of_ratio_norm_eventually_le (r := (Real.exp (-a) + 1) / 2)
    (by linarith) ?_
  filter_upwards [eventually_ge_atTop (max N₀ 1)] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h1 := hN₀ n ((le_max_left _ _).trans hn)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), Nat.cast_add_one]
  have hpow_div : ((n + 1 : ℝ) / (n : ℝ)) ^ d * (n : ℝ) ^ d = (n + 1 : ℝ) ^ d := by
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero d hn_pos.ne')]
  have hexp : Real.exp (-a * (n + 1 : ℝ)) = Real.exp (-a) * Real.exp (-a * (n : ℝ)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc (n + 1 : ℝ) ^ d * Real.exp (-a * (n + 1 : ℝ))
      = (((n + 1 : ℝ) / (n : ℝ)) ^ d * Real.exp (-a)) *
          ((n : ℝ) ^ d * Real.exp (-a * (n : ℝ))) := by
        rw [hexp, ← hpow_div]; ring
    _ ≤ ((Real.exp (-a) + 1) / 2) * ((n : ℝ) ^ d * Real.exp (-a * (n : ℝ))) :=
        mul_le_mul_of_nonneg_right h1.le (by positivity)

private lemma summable_prod_poly_exp {c : ℝ} (hc : 0 < c) (d : ℕ) :
    Summable (fun q : ℕ × ℕ ↦
      if 1 ≤ q.1 ∧ 1 ≤ q.2 then
        ((q.1 : ℝ) + q.2 + 1) ^ d * Real.exp (-c * (q.1 : ℝ) * q.2)
      else 0) := by
  let f : ℕ → ℝ := fun n ↦ (n : ℝ) ^ d * Real.exp (-(c / 2) * (n : ℝ))
  have hf : Summable f := summable_pow_mul_exp_neg d (half_pos hc)
  have hf_nn : ∀ n, 0 ≤ f n := fun _ ↦ by positivity
  have hprod : Summable (fun q : ℕ × ℕ ↦ (4 : ℝ) ^ d * (f q.1 * f q.2)) :=
    (hf.mul_of_nonneg hf hf_nn hf_nn).mul_left ((4 : ℝ) ^ d)
  refine hprod.of_nonneg_of_le (fun q ↦ by split_ifs <;> positivity) fun q ↦ ?_
  split_ifs with hq
  · have hT : (1 : ℝ) ≤ q.1 := Nat.one_le_cast.mpr hq.1
    have hS : (1 : ℝ) ≤ q.2 := Nat.one_le_cast.mpr hq.2
    have hbase : (q.1 : ℝ) + q.2 + 1 ≤ 4 * (q.1 : ℝ) * (q.2 : ℝ) := by nlinarith
    have hpow : ((q.1 : ℝ) + q.2 + 1) ^ d ≤ (4 : ℝ) ^ d * ((q.1 : ℝ) ^ d * (q.2 : ℝ) ^ d) := by
      calc ((q.1 : ℝ) + q.2 + 1) ^ d
          ≤ (4 * (q.1 : ℝ) * (q.2 : ℝ)) ^ d := pow_le_pow_left₀ (by positivity) hbase d
        _ = (4 : ℝ) ^ d * ((q.1 : ℝ) ^ d * (q.2 : ℝ) ^ d) := by rw [mul_pow, mul_pow]; ring
    have hexp : Real.exp (-c * (q.1 : ℝ) * q.2) ≤
        Real.exp (-(c / 2) * (q.1 : ℝ)) * Real.exp (-(c / 2) * (q.2 : ℝ)) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have hsum_le : (q.1 : ℝ) + q.2 ≤ 2 * ((q.1 : ℝ) * q.2) := by nlinarith
      have hmul_le : (c / 2) * ((q.1 : ℝ) + q.2) ≤ (c / 2) * (2 * ((q.1 : ℝ) * q.2)) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
      linarith
    calc ((q.1 : ℝ) + q.2 + 1) ^ d * Real.exp (-c * (q.1 : ℝ) * q.2)
        ≤ ((4 : ℝ) ^ d * ((q.1 : ℝ) ^ d * (q.2 : ℝ) ^ d)) *
            (Real.exp (-(c / 2) * (q.1 : ℝ)) * Real.exp (-(c / 2) * (q.2 : ℝ))) :=
          mul_le_mul hpow hexp (Real.exp_pos _).le (by positivity)
      _ = (4 : ℝ) ^ d * (f q.1 * f q.2) := by dsimp [f]; ring
  · exact mul_nonneg (by positivity) (mul_nonneg (hf_nn q.1) (hf_nn q.2))

/-- Almost-sure uniform convergence of the centered sample LAD objective to its expectation over
`paramBox K p` along `atTop ×ˢ atTop`. -/
theorem ae_uniform_tendsto_centeredLADObj {p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℕ × ℕ → Ω → ℝ} {g : ℝ → ℝ} (hnoise : IsLADNoise P ε g)
    {K : Set ℝ} {θ₀ : Param p} (hint : IsInteriorParam K θ₀)
    {η : ℝ} (hη : 0 < η) :
    ∀ᵐ ω ∂P, ∀ᶠ q : ℕ × ℕ in atTop ×ˢ atTop, ∀ θ ∈ paramBox K p,
      |centeredLADObj θ₀ ε q.1 q.2 ω θ - ∫ ω', centeredLADObj θ₀ ε q.1 q.2 ω' θ ∂P| < η := by
  obtain ⟨R, hR, hKR⟩ := exists_ampBound_of_isCompact hint.isCompact
  let B : ℝ := max R Real.pi
  have hB : 0 < B := lt_of_lt_of_le hR (le_max_left R Real.pi)
  have hbox_sub : paramBox K p ⊆ paramBox (Set.Icc (-B) B) p :=
    paramBox_subset_Icc (fun x hx ↦ (hKR x hx).trans (le_max_left R Real.pi)) p
  have hθ₀_box : θ₀ ∈ paramBox (Set.Icc (-B) B) p := hbox_sub hint.mem_paramBox
  let L : ℝ := (p : ℝ) * (2 + 2 * B) + 1
  have hL : 0 < L := by positivity
  let M : ℝ := 4 * (p : ℝ) * B + 1
  have hM : 0 < M := by positivity
  let C_net : ℝ := Real.sqrt (4 * (p : ℝ)) * B * (3 * L) / η + 2
  have hC_net : 0 < C_net := by positivity
  let m : ℕ × ℕ → ℕ := fun q ↦
    ⌈Real.sqrt (4 * (p : ℝ)) * B * (3 * L * ((q.1 : ℝ) + q.2 + 1)) / η⌉₊ + 1
  have hm_ge : ∀ q, 1 ≤ m q := fun _ ↦ Nat.le_add_left 1 _
  have hm_le : ∀ q, (m q : ℝ) ≤ C_net * ((q.1 : ℝ) + q.2 + 1) := fun q ↦ by
    have hq1 : (1 : ℝ) ≤ (q.1 : ℝ) + q.2 + 1 := by
      have := (Nat.cast_nonneg q.1 : (0 : ℝ) ≤ q.1); have := (Nat.cast_nonneg q.2 : (0 : ℝ) ≤ q.2)
      linarith
    have hceil := Nat.ceil_lt_add_one
      (show 0 ≤ Real.sqrt (4 * (p : ℝ)) * B * (3 * L * ((q.1 : ℝ) + q.2 + 1)) / η by positivity)
    have hprod : C_net * ((q.1 : ℝ) + q.2 + 1) =
        Real.sqrt (4 * (p : ℝ)) * B * (3 * L * ((q.1 : ℝ) + q.2 + 1)) / η +
          2 * ((q.1 : ℝ) + q.2 + 1) := by dsimp [C_net]; ring
    dsimp [m]; rw [Nat.cast_add_one]; linarith
  let E : ℕ × ℕ → Set Ω := fun q ↦
    {ω | ∃ θ ∈ paramBox (Set.Icc (-B) B) p,
      η ≤ |centeredLADObj θ₀ ε q.1 q.2 ω θ - ∫ ω', centeredLADObj θ₀ ε q.1 q.2 ω' θ ∂P|}
  have hE_bound : ∀ q : ℕ × ℕ, P (E q) ≤ ENNReal.ofReal
      (if 1 ≤ q.1 ∧ 1 ≤ q.2 then
        (2 * C_net ^ (4 * p)) * ((q.1 : ℝ) + q.2 + 1) ^ (4 * p) *
          Real.exp (-((η / 3) ^ 2 / (8 * M ^ 2)) * (q.1 : ℝ) * q.2)
      else 0) := by
    intro q
    by_cases hq : 1 ≤ q.1 ∧ 1 ≤ q.2
    · simp only [hq, and_self, ↓reduceIte]
      have hsub_union : E q ⊆ ⋃ idx : Fin p × Fin 4 → Fin (m q),
          {ω | η / 3 ≤ |centeredLADObj θ₀ ε q.1 q.2 ω (boxNetPoint p B (m q) idx) -
            ∫ ω', centeredLADObj θ₀ ε q.1 q.2 ω' (boxNetPoint p B (m q) idx) ∂P|} := by
        intro ω ⟨θ, hθ, hge⟩
        obtain ⟨idx, hdist⟩ :=
          exists_boxNetPoint_dist_le (le_max_right R Real.pi) (hm_ge q) hθ
        rw [Set.mem_iUnion]
        refine ⟨idx, ?_⟩
        set θ' := boxNetPoint p B (m q) idx
        have hθ' : θ' ∈ paramBox (Set.Icc (-B) B) p := boxNetPoint_mem hB.le (hm_ge q) idx
        have hrad : L * ((q.1 : ℝ) + q.2 + 1) * dist θ θ' ≤ η / 3 := by
          have hm_pos : (0 : ℝ) < m q := Nat.cast_pos.mpr (by have := hm_ge q; omega)
          have hm_gt : Real.sqrt (4 * (p : ℝ)) * B * (3 * L * ((q.1 : ℝ) + q.2 + 1)) / η <
              (m q : ℝ) := by
            dsimp [m]; rw [Nat.cast_add_one]
            linarith [Nat.le_ceil
              (Real.sqrt (4 * (p : ℝ)) * B * (3 * L * ((q.1 : ℝ) + q.2 + 1)) / η)]
          have hdiv : Real.sqrt (4 * (p : ℝ)) * (B / (m q : ℝ)) ≤
              η / (3 * L * ((q.1 : ℝ) + q.2 + 1)) := by
            rw [← mul_div_assoc, div_le_div_iff₀ hm_pos (by positivity)]
            have := (div_lt_iff₀ hη).mp hm_gt
            nlinarith
          calc L * ((q.1 : ℝ) + q.2 + 1) * dist θ θ'
              ≤ L * ((q.1 : ℝ) + q.2 + 1) * (Real.sqrt (4 * (p : ℝ)) * (B / (m q : ℝ))) :=
                mul_le_mul_of_nonneg_left hdist (by positivity)
            _ ≤ L * ((q.1 : ℝ) + q.2 + 1) * (η / (3 * L * ((q.1 : ℝ) + q.2 + 1))) :=
                mul_le_mul_of_nonneg_left hdiv (by positivity)
            _ = η / 3 := by
                have hpos1 : (q.1 : ℝ) + q.2 + 1 ≠ 0 := by positivity
                field_simp [hL.ne', hpos1]
        have hlip1 := (abs_centeredLADObj_sub_le θ₀ ε hB.le hθ q.1 q.2 ω (θ₂ := θ')).trans hrad
        have hlip2 := (abs_integral_centeredLADObj_sub_le hnoise θ₀ hB.le hθ q.1 q.2
          (θ₂ := θ')).trans hrad
        have htri : |centeredLADObj θ₀ ε q.1 q.2 ω θ - ∫ ω', centeredLADObj θ₀ ε q.1 q.2 ω' θ ∂P| ≤
            |centeredLADObj θ₀ ε q.1 q.2 ω θ - centeredLADObj θ₀ ε q.1 q.2 ω θ'| +
            |centeredLADObj θ₀ ε q.1 q.2 ω θ' - ∫ ω', centeredLADObj θ₀ ε q.1 q.2 ω' θ' ∂P| +
            |∫ ω', centeredLADObj θ₀ ε q.1 q.2 ω' θ' ∂P -
              ∫ ω', centeredLADObj θ₀ ε q.1 q.2 ω' θ ∂P| := by
          have hid : centeredLADObj θ₀ ε q.1 q.2 ω θ - ∫ ω', centeredLADObj θ₀ ε q.1 q.2 ω' θ ∂P =
              (centeredLADObj θ₀ ε q.1 q.2 ω θ - centeredLADObj θ₀ ε q.1 q.2 ω θ') +
              (centeredLADObj θ₀ ε q.1 q.2 ω θ' - ∫ ω', centeredLADObj θ₀ ε q.1 q.2 ω' θ' ∂P) +
              (∫ ω', centeredLADObj θ₀ ε q.1 q.2 ω' θ' ∂P -
                ∫ ω', centeredLADObj θ₀ ε q.1 q.2 ω' θ ∂P) := by ring
          rw [hid]
          exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
        rw [abs_sub_comm] at hlip2
        have hmid_le : η / 3 ≤ |centeredLADObj θ₀ ε q.1 q.2 ω θ' -
            ∫ ω', centeredLADObj θ₀ ε q.1 q.2 ω' θ' ∂P| := by
          linarith [hge, htri, hlip1, hlip2]
        exact hmid_le
      have hcard_idx : (Fintype.card (Fin p × Fin 4 → Fin (m q)) : ℝ) = (m q : ℝ) ^ (4 * p) := by
        simp [Fintype.card_prod, Fintype.card_fin]; ring
      have hreal_bound : P.real (E q) ≤
          (2 * C_net ^ (4 * p)) * ((q.1 : ℝ) + q.2 + 1) ^ (4 * p) *
            Real.exp (-((η / 3) ^ 2 / (8 * M ^ 2)) * (q.1 : ℝ) * q.2) := by
        calc P.real (E q)
            ≤ P.real (⋃ idx : Fin p × Fin 4 → Fin (m q),
                {ω | η / 3 ≤ |centeredLADObj θ₀ ε q.1 q.2 ω (boxNetPoint p B (m q) idx) -
                  ∫ ω', centeredLADObj θ₀ ε q.1 q.2 ω' (boxNetPoint p B (m q) idx) ∂P|}) :=
              measureReal_mono hsub_union
          _ ≤ ∑ _idx : Fin p × Fin 4 → Fin (m q),
                (2 * Real.exp (- (q.1 : ℝ) * q.2 * (η / 3) ^ 2 / (8 * M ^ 2))) :=
              (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun idx _ ↦
                measureReal_centeredLADObj_ge_le hnoise θ₀ hB.le hθ₀_box
                  (boxNetPoint_mem hB.le (hm_ge q) idx) hq.1 hq.2 (by positivity))
          _ = (m q : ℝ) ^ (4 * p) *
                (2 * Real.exp (-((η / 3) ^ 2 / (8 * M ^ 2)) * (q.1 : ℝ) * q.2)) := by
              simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_idx]
              congr 2; ring_nf
          _ ≤ (C_net * ((q.1 : ℝ) + q.2 + 1)) ^ (4 * p) *
                (2 * Real.exp (-((η / 3) ^ 2 / (8 * M ^ 2)) * (q.1 : ℝ) * q.2)) :=
              mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (Nat.cast_nonneg _) (hm_le q) (4 * p)) (by positivity)
          _ = (2 * C_net ^ (4 * p)) * ((q.1 : ℝ) + q.2 + 1) ^ (4 * p) *
                Real.exp (-((η / 3) ^ 2 / (8 * M ^ 2)) * (q.1 : ℝ) * q.2) := by
              rw [mul_pow]; ring
      rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal hreal_bound
    · simp only [hq, ↓reduceIte, ENNReal.ofReal_zero, nonpos_iff_eq_zero]
      have hemp : E q = ∅ := by
        ext ω; simp only [E, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists,
          not_and, not_le]
        intro θ _
        have hzero : q.1 = 0 ∨ q.2 = 0 := by omega
        rcases hzero with h0 | h0 <;> simp [h0, centeredLADObj_eq_avg, hη]
      rw [hemp, measure_empty]
  have hsum_fin : (∑' q : ℕ × ℕ, P (E q)) ≠ ∞ := by
    have hsumm := (summable_prod_poly_exp
      (show 0 < (η / 3) ^ 2 / (8 * M ^ 2) by positivity) (4 * p)).mul_left
      (2 * C_net ^ (4 * p))
    have hnn : ∀ q : ℕ × ℕ, 0 ≤ (2 * C_net ^ (4 * p)) *
        (if 1 ≤ q.1 ∧ 1 ≤ q.2 then
          ((q.1 : ℝ) + q.2 + 1) ^ (4 * p) *
            Real.exp (-((η / 3) ^ 2 / (8 * M ^ 2)) * (q.1 : ℝ) * q.2) else 0) :=
      fun q ↦ by split_ifs <;> positivity
    have htsum_eq : ∑' q : ℕ × ℕ, ENNReal.ofReal
        (if 1 ≤ q.1 ∧ 1 ≤ q.2 then
          2 * C_net ^ (4 * p) * ((q.1 : ℝ) + q.2 + 1) ^ (4 * p) *
            Real.exp (-((η / 3) ^ 2 / (8 * M ^ 2)) * (q.1 : ℝ) * q.2) else 0) ≠ ∞ := by
      have hcongr : ∀ q : ℕ × ℕ,
          (if 1 ≤ q.1 ∧ 1 ≤ q.2 then
            2 * C_net ^ (4 * p) * ((q.1 : ℝ) + q.2 + 1) ^ (4 * p) *
              Real.exp (-((η / 3) ^ 2 / (8 * M ^ 2)) * (q.1 : ℝ) * q.2) else 0) =
          (2 * C_net ^ (4 * p)) * (if 1 ≤ q.1 ∧ 1 ≤ q.2 then
            ((q.1 : ℝ) + q.2 + 1) ^ (4 * p) *
              Real.exp (-((η / 3) ^ 2 / (8 * M ^ 2)) * (q.1 : ℝ) * q.2) else 0) :=
        fun q ↦ by split_ifs <;> ring
      simp_rw [hcongr]
      rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsumm]
      exact ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top htsum_eq (tsum_le_tsum hE_bound)
  have hae : ∀ᵐ ω ∂P, ω ∉ limsup E cofinite :=
    ae_iff.mpr (by simpa using MeasureTheory.measure_limsup_cofinite_eq_zero hsum_fin)
  filter_upwards [hae] with ω hω
  rw [mem_limsup_iff_frequently_mem, Filter.not_frequently] at hω
  have hcof : {q : ℕ × ℕ | ¬ ω ∉ E q}.Finite := Filter.eventually_cofinite.mp hω
  let N₀ : ℕ := hcof.toFinset.sup (fun q ↦ q.1) + 1
  refine Filter.Eventually.mono
    ((Filter.eventually_ge_atTop N₀).prod_mk (Filter.eventually_ge_atTop N₀)) ?_
  intro q ⟨hq1, _⟩ θ hθ
  by_contra hge
  push Not at hge
  have hle := Finset.le_sup (f := fun q : ℕ × ℕ ↦ q.1)
    (hcof.mem_toFinset.mpr (not_not.mpr ⟨θ, hbox_sub hθ, hge⟩))
  omega

/-! ### 5. Main strong consistency theorems (Theorems 1 and 3) -/

/-- **Theorem 3** (`SC_ANmultiple.tex`, `\label{theorem:3}`): Under `IsInteriorParam K θ₀`,
`IsIdentifiableMultiParam θ₀`, and `IsLADNoise P ε g`, any LAD minimizer sequence
$\hat{\theta}_{T,S} \in \Theta$ aligned via `alignPerm` converges almost surely to $\theta_0$ as
$\min\{T, S\} \to \infty$. -/
theorem theorem_3_strong_consistency_multi {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ε : ℕ × ℕ → Ω → ℝ} {g : ℝ → ℝ}
    (hnoise : IsLADNoise P ε g) {K : Set ℝ} {θ₀ : Param p}
    (hint : IsInteriorParam K θ₀) (hid : IsIdentifiableMultiParam θ₀)
    {θ_hat : ℕ → ℕ → Ω → Param p}
    (hmin : ∀ T S ω, θ_hat T S ω ∈ paramBox K p ∧
      IsMinOn (ladObjective (observedSignal θ₀ ε) T S ω) (paramBox K p) (θ_hat T S ω)) :
    ∀ᵐ ω ∂P, Tendsto
      (fun q : ℕ × ℕ ↦ permuteParam (alignPerm θ₀ (θ_hat q.1 q.2 ω)) (θ_hat q.1 q.2 ω))
      (atTop ×ˢ atTop) (𝓝 θ₀) := by
  have hall : ∀ k : ℕ, ∀ᵐ ω ∂P, ∀ᶠ q : ℕ × ℕ in atTop ×ˢ atTop,
      dist (permuteParam (alignPerm θ₀ (θ_hat q.1 q.2 ω)) (θ_hat q.1 q.2 ω)) θ₀ <
        1 / ((k : ℝ) + 1) := by
    intro k
    let ε₀ : ℝ := 1 / ((k : ℝ) + 1)
    have hε₀ : 0 < ε₀ := by positivity
    obtain ⟨η, hη, N₀, hgap⟩ := exists_gap_expectation_centeredLADObj hnoise hint hid hε₀
    filter_upwards [ae_uniform_tendsto_centeredLADObj hnoise hint (half_pos hη)] with ω hunif
    refine Filter.Eventually.mono
      (hunif.and ((Filter.eventually_ge_atTop N₀).prod_mk (Filter.eventually_ge_atTop N₀))) ?_
    intro q ⟨hq_unif, hq1, hq2⟩
    obtain ⟨hmem, hismin⟩ := hmin q.1 q.2 ω
    have hobj_le : centeredLADObj θ₀ ε q.1 q.2 ω (θ_hat q.1 q.2 ω) ≤ 0 := by
      rw [centeredLADObj_def, sub_nonpos]
      exact hismin hint.mem_paramBox
    have hunif_hat := abs_lt.mp (hq_unif (θ_hat q.1 q.2 ω) hmem)
    have hE_lt : ∫ ω', centeredLADObj θ₀ ε q.1 q.2 ω' (θ_hat q.1 q.2 ω) ∂P < η := by linarith
    have hnot_far : ¬ ∀ σ : Equiv.Perm (Fin p), ε₀ ≤ dist (permuteParam σ (θ_hat q.1 q.2 ω)) θ₀ :=
      fun hfar ↦ not_le_of_gt hE_lt (hgap q.1 q.2 hq1 hq2 (θ_hat q.1 q.2 ω) hmem hfar)
    push Not at hnot_far
    obtain ⟨σ₀, hσ₀⟩ := hnot_far
    exact (dist_permuteParam_alignPerm_le θ₀ (θ_hat q.1 q.2 ω) σ₀).trans_lt hσ₀
  filter_upwards [ae_all_iff.mpr hall] with ω hω
  rw [Metric.tendsto_nhds]
  intro ε₀ hε₀
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε₀
  filter_upwards [hω k] with q hq
  exact hq.trans hk

/-- **Theorem 3** (pre-aligned form): if the LAD minimizer sequence $\hat{\theta}_{T,S}$ already
satisfies `alignPerm θ₀ (θ_hat T S ω) = 1` for all $T, S, \omega$, then $\hat{\theta}_{T,S}$
converges almost surely to $\theta_0$ as $\min\{T, S\} \to \infty$. -/
theorem theorem_3_strong_consistency_multi_of_aligned {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ε : ℕ × ℕ → Ω → ℝ} {g : ℝ → ℝ}
    (hnoise : IsLADNoise P ε g) {K : Set ℝ} {θ₀ : Param p}
    (hint : IsInteriorParam K θ₀) (hid : IsIdentifiableMultiParam θ₀)
    {θ_hat : ℕ → ℕ → Ω → Param p}
    (hmin : ∀ T S ω, θ_hat T S ω ∈ paramBox K p ∧
      IsMinOn (ladObjective (observedSignal θ₀ ε) T S ω) (paramBox K p) (θ_hat T S ω))
    (halign : ∀ T S ω, alignPerm θ₀ (θ_hat T S ω) = 1) :
    ∀ᵐ ω ∂P, Tendsto (fun q : ℕ × ℕ ↦ θ_hat q.1 q.2 ω) (atTop ×ˢ atTop) (𝓝 θ₀) := by
  filter_upwards [theorem_3_strong_consistency_multi hnoise hint hid hmin] with ω hω
  refine hω.congr fun q ↦ ?_
  rw [halign q.1 q.2 ω, permuteParam_one_apply]

/-- **Theorem 1** (`SC_AN.tex`, `\label{theorem:1}`): For the single-component ($p = 1$) model,
under `IsInteriorParamOne K θ₀`, nonvanishing amplitude $(A^0, B^0) \neq (0, 0)$, and
`IsLADNoise P ε g`, any LAD minimizer sequence $\hat{\theta}_{T,S} \in K \times K \times
[0, \pi]^2$ converges almost surely to $\theta_0$ as $\min\{T, S\} \to \infty$. -/
theorem theorem_1_strong_consistency_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℕ × ℕ → Ω → ℝ} {g : ℝ → ℝ} (hnoise : IsLADNoise P ε g)
    {K : Set ℝ} {θ₀ : ParamOne} (hint : IsInteriorParamOne K θ₀)
    (hAB : (ampA₁ θ₀, ampB₁ θ₀) ≠ (0, 0))
    {θ_hat : ℕ → ℕ → Ω → ParamOne}
    (hmin : ∀ T S ω, θ_hat T S ω ∈ paramBoxOne K ∧
      IsMinOn (ladObjectiveOne (observedSignal (oneBlockEquiv.symm θ₀) ε) T S ω)
        (paramBoxOne K) (θ_hat T S ω)) :
    ∀ᵐ ω ∂P, Tendsto (fun q : ℕ × ℕ ↦ θ_hat q.1 q.2 ω) (atTop ×ˢ atTop) (𝓝 θ₀) := by
  let θ₀' : Param 1 := oneBlockEquiv.symm θ₀
  let θ_hat' : ℕ → ℕ → Ω → Param 1 := fun T S ω ↦ oneBlockEquiv.symm (θ_hat T S ω)
  have hint' : IsInteriorParam K θ₀' := by
    rw [← isInteriorParamOne_oneBlockEquiv_iff]; simpa [θ₀'] using hint
  have hid' : IsIdentifiableMultiParam θ₀' :=
    ⟨fun k ↦ by simpa [θ₀'] using hAB, fun m n hmn ↦ absurd (Subsingleton.elim m n) hmn⟩
  have hmin' : ∀ T S ω, θ_hat' T S ω ∈ paramBox K 1 ∧
      IsMinOn (ladObjective (observedSignal θ₀' ε) T S ω) (paramBox K 1) (θ_hat' T S ω) :=
    fun T S ω ↦
      ⟨oneBlockEquiv_mem_paramBoxOne_iff.mp (by simpa [θ_hat'] using (hmin T S ω).1),
       fun θ hθ ↦ by
         have hle := (hmin T S ω).2 (oneBlockEquiv_mem_paramBoxOne_iff.mpr hθ)
         simpa [θ_hat', ladObjective_oneBlockEquiv_symm] using hle⟩
  have halign' : ∀ T S ω, alignPerm θ₀' (θ_hat' T S ω) = 1 := fun _ _ _ ↦ Subsingleton.elim _ _
  filter_upwards [theorem_3_strong_consistency_multi_of_aligned hnoise hint' hid' hmin' halign']
    with ω hω
  have hmap := (oneBlockEquiv.continuous.tendsto θ₀').comp hω
  rw [show oneBlockEquiv θ₀' = θ₀ from oneBlockEquiv.apply_symm_apply θ₀] at hmap
  exact hmap.congr fun q ↦ by simp [θ_hat']

end Papers.arxiv_2301_03229

end
