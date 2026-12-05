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

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Probability.Distributions.Poisson.Basic
public import PaperLib.Statistics.Sequential.ChangePoint
public import Papers.arxiv_2303_02826.Defs

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.StrongLaw
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi

/-!
# Periodic-CUSUM Quickest Change Detection, Lorden Minimax Optimality, and Poisson Traffic Model

Lorden's worst-case conditional detection delay and pre-change average run length (ARL), the
Periodic-CUSUM recursion and stopping rule, strong laws and uniform deviation bounds for i.p.i.d.
log-likelihood ratios, first-order Lorden minimax asymptotic optimality of Periodic-CUSUM, and a
concrete `T = 288` periodic-Poisson traffic flow witness under standard Lean axioms.

## Main declarations

* `preChangeARL`, `condLordenDelay`, `essSupCondLordenDelay`, `worstCaseLordenDelay`,
  `essSupCondLordenDelay_le_iff`: pre-change ARL and Lorden's worst-case conditional delay.
* `periodicCusumStat`, `periodicCusumStoppingTime`, `max_periodicCusumStat_zero_eq_cusumProcess`,
  `periodicCusumStoppingTime_eq_cusumStoppingTime`: Periodic-CUSUM statistic and stopping rule.
* `ae_tendsto_sum_llr_div`, `tendsto_iSup_prob_sup_sum_llr_ge`, `tendsto_iSup_prob_sum_llr_div_le`,
  `periodicCusum_arl_ge`, `periodicCusum_asymptotic_optimality`: i.p.i.d. SLLN, uniform tail bounds,
  ARL bound `\mathrm{E}_\infty[\tau_c] \ge \beta`, and optimality `\sim \log \beta / I_{10}`.
* `poissonPMFDensity`, `densityMeasure_count_poissonPMFDensity`, `isPosDensity_poissonPMFDensity`,
  `periodicCusum_poissonTraffic_288_optimality`, `exists_poissonTraffic_288_witness`: periodic
  Poisson count density and `T = 288` traffic flow model instantiation.

## Source correspondence & errata

* `arXiv:2303.02826v1`,  (`main.tex:668-758`, `860-936`) and
   (`main.tex:1532-1604`). Source discrepancies: None.
-/

@[expose] public section

namespace Papers.arxiv_2303_02826

open MeasureTheory ProbabilityTheory InformationTheory Filter Set Topology Asymptotics
open scoped ENNReal NNReal Nat

/-! ### Pre-change ARL and Lorden worst-case conditional detection delay -/

section LordenDelay
variable {T : ℕ} [NeZero T] {𝒳 : Type*} [MeasurableSpace 𝒳]
private lemma coe_withTop_eq_natCast : ∀ m : ℕ, ((m : WithTop ℕ) : ℕ∞) = (m : ℕ∞)
  | 0 => rfl | m + 1 => congrArg (· + 1) (coe_withTop_eq_natCast m)
/-- Every observation stopping time is measurable on `ℕ → 𝒳`. -/
theorem IsObsStoppingTime.measurable {τ : (ℕ → 𝒳) → ℕ∞} (hτ : IsObsStoppingTime τ) :
    Measurable τ := by
  have h1 (k : ℕ) : MeasurableSet {ω | τ ω ≤ ((k : ℕ) : ℕ∞)} :=
    (obsFiltration 𝒳).le k _ (coe_withTop_eq_natCast k ▸ hτ.isStoppingTime k)
  refine measurable_to_countable' fun z ↦ ?_
  induction z using ENat.recTopCoe with
  | top =>
    refine (show τ ⁻¹' {⊤} = (⋃ k : ℕ, {ω | τ ω ≤ ((k : ℕ) : ℕ∞)})ᶜ by
      ext ω; simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_iUnion, mem_ofPred_eq]
      cases τ ω with | top => simp [ENat.natCast_ne_top] | coe m =>
        simp only [ENat.natCast_ne_top, false_iff, not_not]; exact ⟨m, le_rfl⟩) ▸
      (MeasurableSet.iUnion h1).compl
  | coe m =>
    cases m with
    | zero => exact (show τ ⁻¹' {((0 : ℕ) : ℕ∞)} = {ω | τ ω ≤ ((0 : ℕ) : ℕ∞)} by ext; simp) ▸ h1 0
    | succ m =>
      exact (show τ ⁻¹' {((m + 1 : ℕ) : ℕ∞)} =
          {ω | τ ω ≤ ((m + 1 : ℕ) : ℕ∞)} \ {ω | τ ω ≤ ((m : ℕ) : ℕ∞)} by
        ext ω; simp only [mem_preimage, mem_singleton_iff, Set.mem_sdiff, mem_ofPred_eq]
        cases τ ω with | top => simp [Ne.symm] | coe j => norm_cast; omega) ▸
        (h1 (m + 1)).diff (h1 m)
/-- Pre-change average run length `\mathrm{E}_\infty[\tau]` under `preChangeLaw μ g₀`. -/
noncomputable def preChangeARL (μ : Measure 𝒳) (g₀ : Fin T → 𝒳 → ℝ) (τ : (ℕ → 𝒳) → ℕ∞) : ℝ≥0∞ :=
  ∫⁻ ω, (τ ω).toENNReal ∂preChangeLaw μ g₀
/-- Definitional unfolding of `preChangeARL`. -/
theorem preChangeARL_def (μ : Measure 𝒳) (g₀ : Fin T → 𝒳 → ℝ) (τ : (ℕ → 𝒳) → ℕ∞) :
    preChangeARL μ g₀ τ = ∫⁻ ω, (τ ω).toENNReal ∂preChangeLaw μ g₀ := rfl
/-- Conditional post-change delay `\mathrm{E}_\nu[(\tau - \nu + 1)^+ \mid X_1^{\nu - 1}]`. -/
noncomputable def condLordenDelay (P : Measure (ℕ → 𝒳)) (ν : ℕ) (τ : (ℕ → 𝒳) → ℕ∞)
    (ω : ℕ → 𝒳) : ℝ≥0∞ := ∑' n : ℕ, ENNReal.ofReal (P[Set.indicator
      {ω' | (n : ℕ∞) < τ ω' + 1 - (ν : ℕ∞)} (1 : (ℕ → 𝒳) → ℝ) | obsFiltration 𝒳 (ν - 1)] ω)
/-- Definitional unfolding of `condLordenDelay`. -/
theorem condLordenDelay_def (P : Measure (ℕ → 𝒳)) (ν : ℕ) (τ : (ℕ → 𝒳) → ℕ∞) (ω : ℕ → 𝒳) :
    condLordenDelay P ν τ ω = ∑' n : ℕ, ENNReal.ofReal (P[Set.indicator
      {ω' | (n : ℕ∞) < τ ω' + 1 - (ν : ℕ∞)} (1 : (ℕ → 𝒳) → ℝ) | obsFiltration 𝒳 (ν - 1)] ω) := rfl
/-- `condLordenDelay P ν τ` is measurable with respect to `obsFiltration 𝒳 (ν - 1)`. -/
theorem measurable_condLordenDelay (P : Measure (ℕ → 𝒳)) (ν : ℕ) (τ : (ℕ → 𝒳) → ℕ∞) :
    Measurable[obsFiltration 𝒳 (ν - 1)] (condLordenDelay P ν τ) := by
  let _ : MeasurableSpace (ℕ → 𝒳) := obsFiltration 𝒳 (ν - 1)
  exact Measurable.tsum fun _ ↦
    (stronglyMeasurable_condExp (m := obsFiltration 𝒳 (ν - 1))).measurable.ennreal_ofReal
/-- `condLordenDelay P ν τ` is strongly measurable with respect to `obsFiltration 𝒳 (ν - 1)`. -/
theorem stronglyMeasurable_condLordenDelay (P : Measure (ℕ → 𝒳)) (ν : ℕ) (τ : (ℕ → 𝒳) → ℕ∞) :
    StronglyMeasurable[obsFiltration 𝒳 (ν - 1)] (condLordenDelay P ν τ) := by
  have hm := measurable_condLordenDelay P ν τ
  let _ : MeasurableSpace (ℕ → 𝒳) := obsFiltration 𝒳 (ν - 1); exact hm.stronglyMeasurable
private lemma tsum_indicator_lt_eq_toENNReal (z : ℕ∞) :
    (∑' n : ℕ, if (n : ℕ∞) < z then (1 : ℝ≥0∞) else 0) = z.toENNReal := by
  cases z with | top => simp | coe k =>
    rw [tsum_eq_sum (s := Finset.range k) fun n hn ↦ ite_eq_right (by simpa [Nat.cast_lt] using hn),
      Finset.sum_congr rfl fun n hn ↦ ite_eq_left (Nat.cast_lt.mpr (Finset.mem_range.mp hn))]; simp
private lemma isFiniteMeasure_trim_obsFiltration {P : Measure (ℕ → 𝒳)} [IsProbabilityMeasure P]
    (k : ℕ) : IsFiniteMeasure (P.trim ((obsFiltration 𝒳).le k)) :=
  ⟨by rw [trim_measurableSet_eq ((obsFiltration 𝒳).le k) .univ]; exact measure_lt_top P _⟩
private lemma setLIntegral_condLordenDelay_aux {P : Measure (ℕ → 𝒳)} [IsProbabilityMeasure P]
    {ν : ℕ} {τ : (ℕ → 𝒳) → ℕ∞} {E' : ℕ → Set (ℕ → 𝒳)} (hE'_null : ∀ n, NullMeasurableSet (E' n) P)
    (hEE' : ∀ n : ℕ, ({ω' | (n : ℕ∞) < τ ω' + 1 - (ν : ℕ∞)} : Set (ℕ → 𝒳)).indicator
      (1 : (ℕ → 𝒳) → ℝ) =ᵐ[P] (E' n).indicator 1)
    {A : Set (ℕ → 𝒳)} (hA : MeasurableSet[obsFiltration 𝒳 (ν - 1)] A) :
    ∫⁻ ω in A, condLordenDelay P ν τ ω ∂P =
      ∫⁻ ω in A, (∑' n : ℕ, (E' n).indicator (1 : (ℕ → 𝒳) → ℝ≥0∞) ω) ∂P := by
  have hm_le := (obsFiltration 𝒳).le (ν - 1)
  let E (n : ℕ) : Set (ℕ → 𝒳) := {ω' | (n : ℕ∞) < τ ω' + 1 - (ν : ℕ∞)}
  have hf'_int (n : ℕ) : Integrable ((E' n).indicator (1 : (ℕ → 𝒳) → ℝ)) P :=
    ⟨(stronglyMeasurable_const (b := (1 : ℝ))).aestronglyMeasurable.indicator₀ (hE'_null n),
      HasFiniteIntegral.of_bounded (C := 1) (Eventually.of_forall fun ω ↦ by
        by_cases h : ω ∈ E' n <;> simp [h])⟩
  simp_rw [condLordenDelay_def]; rw [lintegral_tsum fun _ ↦
    (stronglyMeasurable_condExp.mono hm_le).measurable.ennreal_ofReal.aemeasurable]
  have hstep (n : ℕ) : ∫⁻ ω in A, ENNReal.ofReal (P[(E n).indicator 1 | obsFiltration 𝒳 (ν - 1)] ω)
      ∂P = ∫⁻ ω in A, (E' n).indicator (1 : (ℕ → 𝒳) → ℝ≥0∞) ω ∂P := by
    have hnn : (0 : (ℕ → 𝒳) → ℝ) ≤ᵐ[P] (E n).indicator 1 :=
      Eventually.of_forall fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω
    rw [← ofReal_integral_eq_lintegral_ofReal integrable_condExp.integrableOn
        (ae_restrict_of_ae (condExp_nonneg hnn)),
      setIntegral_condExp hm_le ((hf'_int n).congr (hEE' n).symm) hA,
      setIntegral_congr_ae (hm_le A hA) ((hEE' n).mono fun _ h _ ↦ h),
      ofReal_integral_eq_lintegral_ofReal (hf'_int n).integrableOn
        (Eventually.of_forall fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)]
    exact lintegral_congr fun ω ↦ by by_cases hω : ω ∈ E' n <;> simp [hω]
  exact (tsum_congr hstep).trans (lintegral_tsum fun n ↦
    measurable_const.aemeasurable.indicator₀ ((hE'_null n).mono Measure.restrict_le_self)).symm
/-- Set-integral identity for `condLordenDelay P ν τ` on `obsFiltration 𝒳 (ν - 1)`-events. -/
theorem setLIntegral_condLordenDelay {P : Measure (ℕ → 𝒳)} [IsProbabilityMeasure P] {ν : ℕ}
    {τ : (ℕ → 𝒳) → ℕ∞} (hτ : Measurable τ) {A : Set (ℕ → 𝒳)}
    (hA : MeasurableSet[obsFiltration 𝒳 (ν - 1)] A) :
    ∫⁻ ω in A, condLordenDelay P ν τ ω ∂P = ∫⁻ ω in A, (τ ω + 1 - (ν : ℕ∞)).toENNReal ∂P := by
  let E (n : ℕ) : Set (ℕ → 𝒳) := {ω' | (n : ℕ∞) < τ ω' + 1 - (ν : ℕ∞)}
  have hE (n : ℕ) : NullMeasurableSet (E n) P :=
    ((@MeasurableSet.of_discrete ℕ∞ _ _ {z : ℕ∞ | (n : ℕ∞) < z + 1 - (ν : ℕ∞)}).preimage
      hτ).nullMeasurableSet
  rw [setLIntegral_condLordenDelay_aux hE (fun _ ↦ EventuallyEq.rfl) hA]
  exact lintegral_congr fun ω ↦ by
    rw [show (fun n : ℕ ↦ (E n).indicator (1 : (ℕ → 𝒳) → ℝ≥0∞) ω) =
        fun n : ℕ ↦ if (n : ℕ∞) < τ ω + 1 - (ν : ℕ∞) then (1 : ℝ≥0∞) else 0 by
      ext n; by_cases h : (n : ℕ∞) < τ ω + 1 - (ν : ℕ∞) <;> simp [E, h],
      tsum_indicator_lt_eq_toENNReal]
/-- Almost-everywhere agreement of `condLordenDelay P ν τ` with Bochner conditional expectation. -/
theorem condLordenDelay_ae_eq_condExp {P : Measure (ℕ → 𝒳)} [IsProbabilityMeasure P] {ν : ℕ}
    {τ : (ℕ → 𝒳) → ℕ∞} (hfin : ∀ᵐ ω ∂P, τ ω ≠ ⊤)
    (hint : Integrable (fun ω ↦ (((τ ω + 1 - (ν : ℕ∞)).untopA : ℕ) : ℝ)) P) :
    condLordenDelay P ν τ =ᵐ[P] fun ω ↦ ENNReal.ofReal
      (P[fun ω' ↦ (((τ ω' + 1 - (ν : ℕ∞)).untopA : ℕ) : ℝ) | obsFiltration 𝒳 (ν - 1)] ω) := by
  let Y : (ℕ → 𝒳) → ℝ := fun ω ↦ (((τ ω + 1 - (ν : ℕ∞)).untopA : ℕ) : ℝ)
  have hm_le := (obsFiltration 𝒳).le (ν - 1); let E' (n : ℕ) : Set (ℕ → 𝒳) := {ω' | (n : ℝ) < Y ω'}
  have hEE' (n : ℕ) : ({ω' | (n : ℕ∞) < τ ω' + 1 - (ν : ℕ∞)} : Set (ℕ → 𝒳)).indicator
      (1 : (ℕ → 𝒳) → ℝ) =ᵐ[P] (E' n).indicator 1 := by
    filter_upwards [hfin] with ω hω; lift τ ω to ℕ using hω with k hk
    have hiff : (n : ℕ∞) < τ ω + 1 - (ν : ℕ∞) ↔ (n : ℝ) < Y ω := by
      have hk_eq : ((k : ℕ) : ℕ∞) + 1 - (ν : ℕ∞) = ((k + 1 - ν : ℕ) : ℕ∞) := by norm_cast
      have hu : (((((k + 1 - ν : ℕ) : ℕ∞)).untopA : ℕ)) = k + 1 - ν := by cases k + 1 - ν <;> rfl
      simp only [Y, ← hk, hk_eq, Nat.cast_lt, hu]
    by_cases h : (n : ℕ∞) < τ ω + 1 - (ν : ℕ∞) <;>
      [simp [E', h, hiff.mp h]; simp [E', h, mt hiff.mpr h]]
  have hE'_null (n : ℕ) : NullMeasurableSet (E' n) P :=
    hint.aestronglyMeasurable.aemeasurable.nullMeasurable measurableSet_Ioi
  have hm_lhs := measurable_condLordenDelay P ν τ
  let _ : MeasurableSpace (ℕ → 𝒳) := obsFiltration 𝒳 (ν - 1)
  have hm_rhs : Measurable (fun ω ↦ ENNReal.ofReal (P[Y | obsFiltration 𝒳 (ν - 1)] ω)) :=
    (stronglyMeasurable_condExp (m := obsFiltration 𝒳 (ν - 1))).measurable.ennreal_ofReal
  have _ := isFiniteMeasure_trim_obsFiltration (P := P) (ν - 1)
  have htrim_eq : condLordenDelay P ν τ =ᵐ[P.trim hm_le]
      fun ω ↦ ENNReal.ofReal (P[Y | obsFiltration 𝒳 (ν - 1)] ω) := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hm_lhs hm_rhs fun s hs _ ↦ ?_
    rw [setLIntegral_trim hm_le hm_lhs hs, setLIntegral_trim hm_le hm_rhs hs,
      setLIntegral_condLordenDelay_aux hE'_null hEE' hs,
      show ∫⁻ ω in s, (∑' n : ℕ, (E' n).indicator (1 : (ℕ → 𝒳) → ℝ≥0∞) ω) ∂P =
          ∫⁻ ω in s, ENNReal.ofReal (Y ω) ∂P from lintegral_congr fun ω ↦ by
        set k : ℕ := (τ ω + 1 - (ν : ℕ∞)).untopA
        rw [show (fun n : ℕ ↦ (E' n).indicator (1 : (ℕ → 𝒳) → ℝ≥0∞) ω) =
            fun n : ℕ ↦ if (n : ℕ∞) < ((k : ℕ) : ℕ∞) then (1 : ℝ≥0∞) else 0 by
          ext n; have hk : (n : ℝ) < (k : ℝ) ↔ (n : ℕ∞) < ((k : ℕ) : ℕ∞) := by simp [Nat.cast_lt]
          by_cases h : (n : ℝ) < Y ω <;> [simp [E', h, hk.mp h]; simp [E', h, mt hk.mpr h]],
          tsum_indicator_lt_eq_toENNReal, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast],
      ← ofReal_integral_eq_lintegral_ofReal hint.integrableOn
        (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _), ← setIntegral_condExp hm_le hint hs,
      ofReal_integral_eq_lintegral_ofReal integrable_condExp.integrableOn
        (ae_restrict_of_ae (condExp_nonneg (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)))]
  rw [EventuallyEq, ae_iff]
  exact (trim_measurableSet_eq hm_le (measurableSet_eq_fun hm_lhs hm_rhs).compl).symm.trans htrim_eq
/-- Essential supremum of `condLordenDelay` under `changePointLaw μ g₀ g₁ ν`. -/
noncomputable def essSupCondLordenDelay (μ : Measure 𝒳) (g₀ g₁ : Fin T → 𝒳 → ℝ) (ν : ℕ)
    (τ : (ℕ → 𝒳) → ℕ∞) : ℝ≥0∞ :=
  essSup (condLordenDelay (changePointLaw μ g₀ g₁ ν) ν τ) (changePointLaw μ g₀ g₁ ν)
/-- Definitional unfolding of `essSupCondLordenDelay`. -/
theorem essSupCondLordenDelay_def (μ : Measure 𝒳) (g₀ g₁ : Fin T → 𝒳 → ℝ) (ν : ℕ)
    (τ : (ℕ → 𝒳) → ℕ∞) : essSupCondLordenDelay μ g₀ g₁ ν τ =
      essSup (condLordenDelay (changePointLaw μ g₀ g₁ ν) ν τ) (changePointLaw μ g₀ g₁ ν) := rfl
/-- Set-integral characterization of `essSupCondLordenDelay μ g₀ g₁ ν τ ≤ c`. -/
theorem essSupCondLordenDelay_le_iff {μ : Measure 𝒳} {g₀ g₁ : Fin T → 𝒳 → ℝ}
    (hf : ∀ i, IsDensity μ (g₀ i)) (hg : ∀ i, IsDensity μ (g₁ i)) {ν : ℕ} {τ : (ℕ → 𝒳) → ℕ∞}
    (hτ : Measurable τ) {c : ℝ≥0∞} :
    essSupCondLordenDelay μ g₀ g₁ ν τ ≤ c ↔ ∀ A, MeasurableSet[obsFiltration 𝒳 (ν - 1)] A →
      ∫⁻ ω in A, (τ ω + 1 - (ν : ℕ∞)).toENNReal ∂changePointLaw μ g₀ g₁ ν ≤
        c * changePointLaw μ g₀ g₁ ν A := by
  let P := changePointLaw μ g₀ g₁ ν; let _ := isProbabilityMeasure_changePointLaw hf hg ν
  have hm_le := (obsFiltration 𝒳).le (ν - 1)
  refine ⟨fun hc A hA ↦ ?_, fun hA_all ↦ essSup_le_of_ae_le c ?_⟩
  · rw [← setLIntegral_condLordenDelay hτ hA]
    exact (lintegral_mono_ae (ae_restrict_of_ae ((ENNReal.ae_le_essSup
      (condLordenDelay P ν τ)).mono fun _ h ↦ h.trans hc))).trans_eq (by simp)
  · have hm_lhs := measurable_condLordenDelay P ν τ
    let _ : MeasurableSpace (ℕ → 𝒳) := obsFiltration 𝒳 (ν - 1)
    have _ := isFiniteMeasure_trim_obsFiltration (P := P) (ν - 1)
    have htrim_le : condLordenDelay P ν τ ≤ᵐ[P.trim hm_le] fun _ ↦ c := by
      refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite hm_lhs fun s hs _ ↦ ?_
      rw [setLIntegral_trim hm_le hm_lhs hs, setLIntegral_const, trim_measurableSet_eq hm_le hs,
        setLIntegral_condLordenDelay hτ hs]; exact hA_all s hs
    rw [Filter.EventuallyLE, ae_iff]
    exact (trim_measurableSet_eq hm_le (measurableSet_le hm_lhs measurable_const).compl).symm.trans
      htrim_le
/-- Lorden's worst-case detection delay across all change points `ν = k + 1`. -/
noncomputable def worstCaseLordenDelay (μ : Measure 𝒳) (g₀ g₁ : Fin T → 𝒳 → ℝ)
    (τ : (ℕ → 𝒳) → ℕ∞) : ℝ≥0∞ := ⨆ k : ℕ, essSupCondLordenDelay μ g₀ g₁ (k + 1) τ
/-- Definitional unfolding of `worstCaseLordenDelay`. -/
theorem worstCaseLordenDelay_def (μ : Measure 𝒳) (g₀ g₁ : Fin T → 𝒳 → ℝ) (τ : (ℕ → 𝒳) → ℕ∞) :
    worstCaseLordenDelay μ g₀ g₁ τ = ⨆ k : ℕ, essSupCondLordenDelay μ g₀ g₁ (k + 1) τ := rfl

end LordenDelay

/-! ### Periodic-CUSUM recursion and stopping time -/

section PeriodicCusum

/-- Periodic-CUSUM test statistic `W_0 = 0`,
`W_{n + 1} = \max(W_n, 0) + \log(g_{n + 1}^{(1)}(X_{n + 1}) / g_{n + 1}^{(0)}(X_{n + 1}))`. -/
noncomputable def periodicCusumStat {T : ℕ} [NeZero T] {𝒳 : Type*} (g₀ g₁ : Fin T → 𝒳 → ℝ) :
    ℕ → (ℕ → 𝒳) → ℝ
  | 0, _ => 0
  | n + 1, ω => max (periodicCusumStat g₀ g₁ n ω) 0 +
      Real.log (g₁ (slotIdx T (n + 1)) (ω (n + 1)) / g₀ (slotIdx T (n + 1)) (ω (n + 1)))

variable {T : ℕ} [NeZero T] {𝒳 : Type*}

/-- Definitional recursion for `periodicCusumStat`. -/
theorem periodicCusumStat_def (g₀ g₁ : Fin T → 𝒳 → ℝ) (n : ℕ) (ω : ℕ → 𝒳) :
    periodicCusumStat g₀ g₁ n ω = match n with
      | 0 => 0
      | k + 1 => max (periodicCusumStat g₀ g₁ k ω) 0 +
          Real.log (g₁ (slotIdx T (k + 1)) (ω (k + 1)) / g₀ (slotIdx T (k + 1)) (ω (k + 1))) := by
  cases n <;> rfl
/-- At time `0`, `periodicCusumStat g₀ g₁ 0 ω` equals `0`. -/
@[simp, grind =] theorem periodicCusumStat_zero (g₀ g₁ : Fin T → 𝒳 → ℝ) (ω : ℕ → 𝒳) :
    periodicCusumStat g₀ g₁ 0 ω = 0 := rfl
/-- One-step recursion for `periodicCusumStat`. -/
@[simp, grind =] theorem periodicCusumStat_succ (g₀ g₁ : Fin T → 𝒳 → ℝ) (n : ℕ) (ω : ℕ → 𝒳) :
    periodicCusumStat g₀ g₁ (n + 1) ω = max (periodicCusumStat g₀ g₁ n ω) 0 +
      Real.log (g₁ (slotIdx T (n + 1)) (ω (n + 1)) / g₀ (slotIdx T (n + 1)) (ω (n + 1))) := rfl
/-- Periodic-CUSUM stopping rule `\tau_c = \inf \{n \ge 1 : W_n \ge A\}` in `ℕ∞`. -/
noncomputable def periodicCusumStoppingTime (g₀ g₁ : Fin T → 𝒳 → ℝ) (A : ℝ) (ω : ℕ → 𝒳) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' {n : ℕ | 1 ≤ n ∧ A ≤ periodicCusumStat g₀ g₁ n ω})
/-- Definitional unfolding of `periodicCusumStoppingTime`. -/
theorem periodicCusumStoppingTime_def (g₀ g₁ : Fin T → 𝒳 → ℝ) (A : ℝ) (ω : ℕ → 𝒳) :
    periodicCusumStoppingTime g₀ g₁ A ω =
      sInf ((Nat.cast : ℕ → ℕ∞) '' {n : ℕ | 1 ≤ n ∧ A ≤ periodicCusumStat g₀ g₁ n ω}) := rfl
/-- Pointwise positive-part bridge between `periodicCusumStat` and Page's `cusumProcess`. -/
theorem max_periodicCusumStat_zero_eq_cusumProcess (g₀ g₁ : Fin T → 𝒳 → ℝ) (n : ℕ) (ω : ℕ → 𝒳) :
    max (periodicCusumStat g₀ g₁ n ω) 0 = ProbabilityTheory.cusumProcess (fun k ω' ↦
      Real.log (g₁ (slotIdx T (k + 1)) (ω' (k + 1)) / g₀ (slotIdx T (k + 1)) (ω' (k + 1))))
      n ω := by
  induction n with | zero => simp | succ k ih =>
    rw [periodicCusumStat_succ, ProbabilityTheory.cusumProcess_succ, ih]
/-- For `1 ≤ k ≤ n`, `periodicCusumStat` dominates the LLR sum over `Finset.Icc k n`. -/
theorem periodicCusumStat_ge_sum_Icc (g₀ g₁ : Fin T → 𝒳 → ℝ) {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (ω : ℕ → 𝒳) : ∑ i ∈ Finset.Icc k n, Real.log (g₁ (slotIdx T i) (ω i) / g₀ (slotIdx T i) (ω i)) ≤
      periodicCusumStat g₀ g₁ n ω := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hkn with rfl | hlt
    · simp only [Finset.Icc_self, Finset.sum_singleton, periodicCusumStat_succ]
      linarith [le_max_right (periodicCusumStat g₀ g₁ m ω) 0]
    · rw [Finset.sum_Icc_succ_top hkn, periodicCusumStat_succ]
      linarith [ih (Nat.lt_succ_iff.mp hlt), le_max_left (periodicCusumStat g₀ g₁ m ω) 0]
/-- When `0 < A`, `periodicCusumStoppingTime g₀ g₁ A` coincides with Page's `cusumStoppingTime`. -/
theorem periodicCusumStoppingTime_eq_cusumStoppingTime (g₀ g₁ : Fin T → 𝒳 → ℝ) {A : ℝ}
    (hA : 0 < A) : periodicCusumStoppingTime g₀ g₁ A =
      ProbabilityTheory.cusumStoppingTime (fun k ω ↦
        Real.log (g₁ (slotIdx T (k + 1)) (ω (k + 1)) / g₀ (slotIdx T (k + 1)) (ω (k + 1)))) A := by
  funext ω; rw [periodicCusumStoppingTime_def, ProbabilityTheory.cusumStoppingTime_def]
  change sInf ((Nat.cast : ℕ → ℕ∞) '' {n : ℕ | 1 ≤ n ∧ A ≤ periodicCusumStat g₀ g₁ n ω}) =
    sInf ((Nat.cast : ℕ → ℕ∞) '' {n : ℕ | A ≤ ProbabilityTheory.cusumProcess (fun k ω' ↦
      Real.log (g₁ (slotIdx T (k + 1)) (ω' (k + 1)) / g₀ (slotIdx T (k + 1)) (ω' (k + 1)))) n ω})
  congr 2; ext (_ | k)
  · simp [← max_periodicCusumStat_zero_eq_cusumProcess, hA.not_ge]
  · simp only [mem_ofPred_eq, ← max_periodicCusumStat_zero_eq_cusumProcess, Nat.le_add_left,
      true_and, le_max_iff]; exact ⟨Or.inl, fun h ↦ h.resolve_right hA.not_ge⟩
private lemma measurable_periodicCusumStat [MeasurableSpace 𝒳] {g₀ g₁ : Fin T → 𝒳 → ℝ}
    (hg₀ : ∀ i, Measurable (g₀ i)) (hg₁ : ∀ i, Measurable (g₁ i)) :
    ∀ n : ℕ, Measurable[obsFiltration 𝒳 n] (periodicCusumStat g₀ g₁ n)
  | 0 => @measurable_const _ _ _ (obsFiltration 𝒳 0) 0
  | n + 1 => by
    have hp := (measurable_periodicCusumStat hg₀ hg₁ n).mono
      ((obsFiltration 𝒳).mono (Nat.le_succ n)) le_rfl
    have hev := measurable_eval_obsFiltration (𝒳 := 𝒳) (i := n + 1) (n := n + 1) (by omega) le_rfl
    let _ : MeasurableSpace (ℕ → 𝒳) := obsFiltration 𝒳 (n + 1)
    exact (hp.max measurable_const).add ((((hg₁ _).comp hev).div ((hg₀ _).comp hev)).log)
/-- Measurable slot densities make `periodicCusumStoppingTime` an observation stopping time. -/
theorem isObsStoppingTime_periodicCusumStoppingTime [MeasurableSpace 𝒳] {g₀ g₁ : Fin T → 𝒳 → ℝ}
    (hg₀ : ∀ i, Measurable (g₀ i)) (hg₁ : ∀ i, Measurable (g₁ i)) (A : ℝ) :
    IsObsStoppingTime (periodicCusumStoppingTime g₀ g₁ A) := by
  refine ⟨fun m ↦ ?_, fun ω ↦ le_sInf fun _ ⟨k, ⟨hk1, _⟩, hk⟩ ↦ hk ▸ Nat.cast_le.mpr hk1⟩
  change MeasurableSet[obsFiltration 𝒳 m]
    {ω | periodicCusumStoppingTime g₀ g₁ A ω ≤ ((m : WithTop ℕ) : ℕ∞)}
  rw [coe_withTop_eq_natCast m]
  have hset : {ω | periodicCusumStoppingTime g₀ g₁ A ω ≤ (m : ℕ∞)} =
      ⋃ k ∈ Finset.Icc 1 m, {ω | A ≤ periodicCusumStat g₀ g₁ k ω} := by
    ext ω; simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_Icc, exists_prop,
      periodicCusumStoppingTime_def]
    refine ⟨fun hle ↦ ?_, fun ⟨k, ⟨hk1, hkm⟩, hkA⟩ ↦
      (sInf_le (mem_image_of_mem (Nat.cast : ℕ → ℕ∞)
        (show k ∈ {n : ℕ | 1 ≤ n ∧ A ≤ periodicCusumStat g₀ g₁ n ω} from ⟨hk1, hkA⟩))).trans
        (Nat.cast_le.mpr hkm)⟩
    by_contra hne; push Not at hne
    have hgt : ((m + 1 : ℕ) : ℕ∞) ≤
        sInf ((Nat.cast : ℕ → ℕ∞) '' {n : ℕ | 1 ≤ n ∧ A ≤ periodicCusumStat g₀ g₁ n ω}) :=
      le_sInf fun _ ⟨k, ⟨hk1, hkA⟩, hk⟩ ↦ hk ▸ Nat.cast_le.mpr
        (by by_contra hkm; exact (hne k ⟨hk1, by omega⟩).not_ge hkA)
    have := Nat.cast_le.mp (hgt.trans hle); omega
  rw [hset]; let _ : MeasurableSpace (ℕ → 𝒳) := obsFiltration 𝒳 m
  exact Finset.measurableSet_biUnion _ fun k hk ↦ measurableSet_le measurable_const
    ((measurable_periodicCusumStat hg₀ hg₁ k).mono
      ((obsFiltration 𝒳).mono (Finset.mem_Icc.mp hk).2) le_rfl)

end PeriodicCusum

/-! ### Strong law and uniform deviation bounds for i.p.i.d. log-likelihood ratios -/

section IPIDStrongLaw
private noncomputable abbrev llr {T : ℕ} [NeZero T] {𝒳 : Type*} (g₀ g₁ : Fin T → 𝒳 → ℝ) (i : ℕ)
    (x : 𝒳) : ℝ := Real.log (g₁ (slotIdx T i) x / g₀ (slotIdx T i) x)
private lemma slotIdx_add_mul_period (T : ℕ) [NeZero T] {k : ℕ} (hk : 1 ≤ k) :
    ∀ m : ℕ, slotIdx T (k + m * T) = slotIdx T k
  | 0 => by simp
  | m + 1 => by rw [show k + (m + 1) * T = (k + m * T) + T by ring,
      slotIdx_add_period T (by omega), slotIdx_add_mul_period T hk m]
private lemma slotIdx_shift_bijective (T : ℕ) [NeZero T] {ν : ℕ} (hν : 1 ≤ ν) :
    Function.Bijective (fun r : Fin T ↦ slotIdx T (ν + r.1)) :=
  Finite.injective_iff_bijective.mp fun r₁ r₂ h ↦ by
    have hval : (ν - 1) + r₁.1 ≡ (ν - 1) + r₂.1 [MOD T] := by
      have hv := congrArg Fin.val h; simp only [slotIdx_val] at hv
      rwa [show ν + r₁.1 - 1 = (ν - 1) + r₁.1 by omega,
        show ν + r₂.1 - 1 = (ν - 1) + r₂.1 by omega] at hv
    ext; rw [← Nat.mod_eq_of_lt r₁.2, ← Nat.mod_eq_of_lt r₂.2, hval.add_left_cancel' (ν - 1)]
private lemma slotIdx_add_eq_slotIdx_mod (T : ℕ) [NeZero T] {k : ℕ} (hk : 1 ≤ k) (j : ℕ) :
    slotIdx T (k + j) = slotIdx T ((slotIdx T k).1 + 1 + j) := by
  have hd := Nat.div_add_mod (k - 1) T; rw [Nat.mul_comm] at hd
  rw [show k + j = ((slotIdx T k).1 + 1 + j) + ((k - 1) / T) * T by rw [slotIdx_val]; omega,
    slotIdx_add_mul_period T (by omega)]
private lemma llr_add_eq_llr_mod {T : ℕ} [NeZero T] {𝒳 : Type*} (g₀ g₁ : Fin T → 𝒳 → ℝ) {k : ℕ}
    (hk : 1 ≤ k) (j : ℕ) (x : 𝒳) :
    llr g₀ g₁ (k + j) x = llr g₀ g₁ ((slotIdx T k).1 + 1 + j) x :=
  congrArg (fun s ↦ Real.log (g₁ s x / g₀ s x)) (slotIdx_add_eq_slotIdx_mod T hk j)
variable {T : ℕ} [NeZero T] {𝒳 : Type*} [MeasurableSpace 𝒳]
private noncomputable def cpFactor (μ : Measure 𝒳) (f g : Fin T → 𝒳 → ℝ) (ν n : ℕ) : Measure 𝒳 :=
  if n = 0 then densityMeasure μ (f 0)
  else if n < ν then densityMeasure μ (f (slotIdx T n)) else densityMeasure μ (g (slotIdx T n))
private lemma isProb_cpFactor {μ : Measure 𝒳} {f g : Fin T → 𝒳 → ℝ} (hf : ∀ i, IsDensity μ (f i))
    (hg : ∀ i, IsDensity μ (g i)) (ν n : ℕ) : IsProbabilityMeasure (cpFactor μ f g ν n) := by
  dsimp [cpFactor]; split_ifs <;> [exact (hf _).isProbabilityMeasure_densityMeasure;
    exact (hf _).isProbabilityMeasure_densityMeasure;
    exact (hg _).isProbabilityMeasure_densityMeasure]
private lemma sum_Icc_add_eq_sum_range {α : Type*} [AddCommMonoid α] (f : ℕ → α) (a t : ℕ) :
    ∑ i ∈ Finset.Icc a (a + t), f i = ∑ j ∈ Finset.range (t + 1), f (a + j) := by
  rw [show Finset.Icc a (a + t) = Finset.Ico a (a + (t + 1)) by
    ext i; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega,
    Finset.sum_Ico_eq_sum_range, add_tsub_cancel_left]
private lemma measurable_sup' {Ω : Type*} [MeasurableSpace Ω] {s : Finset ℕ} (hs : s.Nonempty)
    {f : ℕ → Ω → ℝ} (hf : ∀ t, Measurable (f t)) :
    Measurable (fun ω : Ω ↦ s.sup' hs fun t ↦ f t ω) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a
  | cons a _ _ hs ih => simp only [Finset.sup'_cons hs]; exact (hf a).max ih
private lemma tendsto_sum_finset {ι α β : Type*} [TopologicalSpace β] [AddCommMonoid β]
    [ContinuousAdd β] {l : Filter α} (s : Finset ι) {f : ι → α → β} {g : ι → β}
    (hf : ∀ i ∈ s, Tendsto (f i) l (nhds (g i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (nhds (∑ i ∈ s, g i)) := by
  induction s using Finset.cons_induction with
  | empty => simp [tendsto_const_nhds]
  | cons i s _ ih =>
    simp_rw [Finset.sum_cons]; exact (hf i (Finset.mem_cons_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj))
private lemma infinitePi_inter_eq_mul_of_obsFiltration (Q : ℕ → Measure 𝒳)
    [∀ i, IsProbabilityMeasure (Q i)] (k : ℕ) {F B : Set (ℕ → 𝒳)}
    (hF : MeasurableSet[obsFiltration 𝒳 (k - 1)] F) (hB : MeasurableSet B) :
    Measure.infinitePi Q (F ∩ (fun ω j ↦ ω (k + j)) ⁻¹' B) =
      Measure.infinitePi Q F * Measure.infinitePi Q ((fun ω j ↦ ω (k + j)) ⁻¹' B) := by
  obtain ⟨F₀, hF₀, rfl⟩ := measurableSet_obsFiltration_iff.mp hF
  have hdisj : Disjoint (Set.Iio k) (Set.Ici k) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ (mem_Iio.mp h1).not_ge (mem_Ici.mp h2)
  exact ((TauCeti.Probability.indepFun_domRestrict_infinitePi Q hdisj).comp
    (Measurable.of_eval (f := fun (z : Set.Iio k → 𝒳) (i : Finset.Icc 1 (k - 1)) ↦
      z ⟨i.1, by have := Finset.mem_Icc.mp i.2; simp; omega⟩) fun _ ↦ measurable_pi_apply _)
    (Measurable.of_eval (f := fun (z : Set.Ici k → 𝒳) (j : ℕ) ↦ z ⟨k + j, by simp⟩)
      fun _ ↦ measurable_pi_apply _)).measure_inter_preimage_eq_mul _ _ hF₀ hB
private lemma changePointLaw_inter_preimage_eq_mul {μ : Measure 𝒳} {f g : Fin T → 𝒳 → ℝ}
    (hf : ∀ i, IsDensity μ (f i)) (hg : ∀ i, IsDensity μ (g i)) (ν k : ℕ) {F B : Set (ℕ → 𝒳)}
    (hF : MeasurableSet[obsFiltration 𝒳 (k - 1)] F) (hB : MeasurableSet B) :
    changePointLaw μ f g ν (F ∩ (fun ω j ↦ ω (k + j)) ⁻¹' B) =
      changePointLaw μ f g ν F * changePointLaw μ f g ν ((fun ω j ↦ ω (k + j)) ⁻¹' B) := by
  let _ := isProb_cpFactor hf hg ν
  rw [changePointLaw_def]; exact infinitePi_inter_eq_mul_of_obsFiltration (cpFactor μ f g ν) k hF hB
private lemma changePointLaw_postSeq_preimage_eq {μ : Measure 𝒳} {f g : Fin T → 𝒳 → ℝ}
    (hf : ∀ i, IsDensity μ (f i)) (hg : ∀ i, IsDensity μ (g i)) {ν k : ℕ} (hν : 1 ≤ ν) (hνk : ν ≤ k)
    {B : Set (ℕ → 𝒳)} (hB : MeasurableSet B) :
    changePointLaw μ f g ν ((fun ω j ↦ ω (k + j)) ⁻¹' B) =
      changePointLaw μ f g ((slotIdx T k).1 + 1)
        ((fun ω j ↦ ω ((slotIdx T k).1 + 1 + j)) ⁻¹' B) := by
  have hmap {ν' k' : ℕ} (h1 : 1 ≤ ν') (h2 : ν' ≤ k') :
      (changePointLaw μ f g ν').map (fun ω j ↦ ω (k' + j)) =
        Measure.infinitePi (fun j : ℕ ↦ densityMeasure μ (g (slotIdx T (k' + j)))) := by
    let _ := isProb_cpFactor hf hg ν'; rw [changePointLaw_def]
    change (Measure.infinitePi (cpFactor μ f g ν')).map (fun ω j ↦ ω (k' + j)) = _
    rw [Measure.map_infinitePi_infinitePi_of_inj (fun _ _ h ↦ Nat.add_left_cancel h)]
    congr 1; funext j; dsimp only [cpFactor]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [← Measure.map_apply (Measurable.of_eval fun j ↦ measurable_pi_apply (k + j)) hB,
    ← Measure.map_apply (Measurable.of_eval fun j ↦ measurable_pi_apply
      ((slotIdx T k).1 + 1 + j)) hB, hmap hν hνk, hmap (by omega) le_rfl]
  simp_rw [slotIdx_add_eq_slotIdx_mod T (hν.trans hνk)]
private lemma sum_range_mul_eq_sum_fin {T : ℕ} (z : ℕ → ℝ) :
    ∀ q : ℕ, ∑ i ∈ Finset.range (q * T), z i = ∑ r : Fin T, ∑ j ∈ Finset.range q, z (j * T + r.1)
  | 0 => by simp
  | q + 1 => by
    rw [show (q + 1) * T = q * T + T by ring, Finset.sum_range_add, sum_range_mul_eq_sum_fin z q,
      ← Fin.sum_univ_eq_sum_range (fun r ↦ z (q * T + r)) T, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ (Finset.sum_range_succ _ q).symm
private lemma measurable_sum_llr_range {g₀ g₁ : Fin T → 𝒳 → ℝ} (hg₀ : ∀ i, Measurable (g₀ i))
    (hg₁ : ∀ i, Measurable (g₁ i)) (a n : ℕ) :
    Measurable (fun y : ℕ → 𝒳 ↦ ∑ j ∈ Finset.range n, llr g₀ g₁ (a + j) (y j)) :=
  Finset.measurable_sum _ fun j _ ↦
    (((hg₁ _).comp (measurable_pi_apply j)).div ((hg₀ _).comp (measurable_pi_apply j))).log
private lemma tendsto_sum_range_div_of_mod {z : ℕ → ℝ} {m : Fin T → ℝ}
    (hm : ∀ r : Fin T,
      Tendsto (fun q : ℕ ↦ (∑ j ∈ Finset.range q, z (j * T + r.1)) / (q : ℝ)) atTop (nhds (m r))) :
    Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, z i) / (n : ℝ)) atTop
      (nhds ((∑ r : Fin T, m r) / (T : ℝ))) := by
  have hT_pos : 0 < T := NeZero.pos T; have hT_rpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos
  let c (r : Fin T) (n : ℕ) : ℕ := if r.1 < n % T then n / T + 1 else n / T
  have hsplit (n : ℕ) :
      ∑ i ∈ Finset.range n, z i = ∑ r : Fin T, ∑ j ∈ Finset.range (c r n), z (j * T + r.1) := by
    rw [show Finset.range n = Finset.range (n / T * T + n % T) from congrArg Finset.range
      (by have hd := Nat.div_add_mod n T; linarith [Nat.mul_comm T (n / T)]),
      Finset.sum_range_add, sum_range_mul_eq_sum_fin,
      show ∑ l ∈ Finset.range (n % T), z (n / T * T + l) =
        ∑ r : Fin T, if r.1 < n % T then z (n / T * T + r.1) else 0 by
        rw [Fin.sum_univ_eq_sum_range (fun l ↦ if l < n % T then z (n / T * T + l) else 0) T,
          ← Finset.sum_subset (Finset.range_mono (Nat.mod_lt n hT_pos).le)
            (fun l _ hl ↦ ite_eq_right fun h ↦ hl (Finset.mem_range.mpr h))]
        exact Finset.sum_congr rfl fun l hl ↦ (ite_eq_left (Finset.mem_range.mp hl)).symm,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by
      dsimp only [c]; split_ifs <;> simp [Finset.sum_range_succ]
  have hr_lim (r : Fin T) : Tendsto (fun n : ℕ ↦
      (∑ j ∈ Finset.range (c r n), z (j * T + r.1)) / (n : ℝ)) atTop (nhds (m r / (T : ℝ))) := by
    have hc_top : Tendsto (c r) atTop atTop := tendsto_atTop_atTop.mpr fun b ↦
      ⟨b * T, fun n hn ↦ ((Nat.le_div_iff_mul_le hT_pos).mpr hn).trans
        (by dsimp [c]; split_ifs <;> omega)⟩
    have hinv0 := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    have hlo : Tendsto (fun n : ℕ ↦ (T : ℝ)⁻¹ - (n : ℝ)⁻¹) atTop (nhds ((T : ℝ)⁻¹)) := by
      simpa using tendsto_const_nhds.sub hinv0
    have hhi : Tendsto (fun n : ℕ ↦ (T : ℝ)⁻¹ + (n : ℝ)⁻¹) atTop (nhds ((T : ℝ)⁻¹)) := by
      simpa using tendsto_const_nhds.add hinv0
    have hc_rat : Tendsto (fun n : ℕ ↦ (c r n : ℝ) / (n : ℝ)) atTop (nhds ((T : ℝ)⁻¹)) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_ <;>
        filter_upwards [eventually_ge_atTop 1] with n hn <;>
        (have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
         have hd := Nat.div_add_mod n T; have := Nat.mod_lt n hT_pos; rw [Nat.mul_comm] at hd)
      · have h1 : (n : ℝ) ≤ (c r n : ℝ) * (T : ℝ) + (T : ℝ) := by
          exact_mod_cast (by dsimp [c]; split_ifs <;> [rw [Nat.add_mul, one_mul]; skip] <;> omega :
            n ≤ c r n * T + T)
        rw [le_div_iff₀ hn_pos, show ((T : ℝ)⁻¹ - (n : ℝ)⁻¹) * (n : ℝ) =
          ((n : ℝ) - (T : ℝ)) / (T : ℝ) by field_simp, div_le_iff₀ hT_rpos]; linarith
      · have h2 : (c r n : ℝ) * (T : ℝ) ≤ (n : ℝ) + (T : ℝ) := by
          exact_mod_cast (by dsimp [c]; split_ifs <;> [rw [Nat.add_mul, one_mul]; skip] <;> omega :
            c r n * T ≤ n + T)
        rw [div_le_iff₀ hn_pos, show ((T : ℝ)⁻¹ + (n : ℝ)⁻¹) * (n : ℝ) =
          ((n : ℝ) + (T : ℝ)) / (T : ℝ) by field_simp, le_div_iff₀ hT_rpos]; linarith
    have hprod := ((hm r).comp hc_top).mul hc_rat; rw [← div_eq_mul_inv] at hprod
    refine hprod.congr' ?_; filter_upwards [eventually_ge_atTop T] with n hn
    have : 1 ≤ c r n := ((Nat.le_div_iff_mul_le hT_pos).mpr (by simpa using hn)).trans
      (by dsimp [c]; split_ifs <;> omega)
    dsimp only [Function.comp_def]; exact div_mul_div_cancel₀ (Nat.cast_ne_zero.mpr (by omega))
  rw [Finset.sum_div]; refine (tendsto_sum_finset Finset.univ fun r _ ↦ hr_lim r).congr fun n ↦ ?_
  rw [← Finset.sum_div, hsplit]
private lemma tendsto_sup'_sum_range_div {z : ℕ → ℝ} {μ₀ : ℝ} (hμ₀ : 0 ≤ μ₀)
    (hz : Tendsto (fun m : ℕ ↦ (∑ j ∈ Finset.range m, z j) / (m : ℝ)) atTop (nhds μ₀)) :
    Tendsto (fun n : ℕ ↦ ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      (fun t ↦ ∑ j ∈ Finset.range (t + 1), z j)) / (n : ℝ)) atTop (nhds μ₀) := by
  have hlow : Tendsto (fun n : ℕ ↦ (∑ j ∈ Finset.range (n + 1), z j) / (n : ℝ))
      atTop (nhds μ₀) := by
    have hrat : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (nhds 1) := by
      have hlim := (tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
      rw [add_zero] at hlim; refine hlim.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp only [Function.comp_def]; push_cast; field_simp
    have h1 := hrat.mul (hz.comp (tendsto_add_atTop_nat 1)); rw [one_mul] at h1
    refine h1.congr' ?_; filter_upwards [eventually_ge_atTop 1] with n _
    dsimp only [Function.comp_def]; have : (((n + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    field_simp
  rw [Metric.tendsto_atTop] at hz hlow ⊢; intro ε hε
  obtain ⟨N₁, hN₁⟩ := hlow (ε / 2) (by positivity); obtain ⟨M, hM⟩ := hz (ε / 3) (by positivity)
  let B : ℝ := (Finset.range (M + 1)).sup' Finset.nonempty_range_add_one
    (fun m ↦ |∑ j ∈ Finset.range m, z j|)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (max (B / (ε / 2)) ((μ₀ + ε / 3) / (ε / 3)) : ℝ)
  refine ⟨max (max N₁ (M + 1)) (N₂ + 1), fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_gt_N₂ : (N₂ : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : N₂ + 1 ≤ n)
  set S := (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
    (fun t ↦ ∑ j ∈ Finset.range (t + 1), z j)
  have hS_ge := div_le_div_of_nonneg_right (Finset.le_sup' (fun t ↦ ∑ j ∈ Finset.range (t + 1), z j)
    (Finset.mem_range.mpr (Nat.lt_succ_self n))) hn_pos.le
  have hdist_low : |(∑ j ∈ Finset.range (n + 1), z j) / (n : ℝ) - μ₀| < ε / 2 := by
    simpa [Real.dist_eq] using hN₁ n (by omega)
  have hS_le : S / (n : ℝ) ≤ μ₀ + 2 * (ε / 3) := by
    rw [div_le_iff₀ hn_pos]; refine Finset.sup'_le Finset.nonempty_range_add_one _ fun t ht ↦ ?_
    have htn : t < n + 1 := Finset.mem_range.mp ht
    rcases le_or_gt (t + 1) M with hmM | hmM
    · have hleB : ∑ j ∈ Finset.range (t + 1), z j ≤ B := (le_abs_self _).trans
        (Finset.le_sup' (fun m ↦ |∑ j ∈ Finset.range m, z j|)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hmM)))
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < ε / 2)).mp
        ((le_max_left _ _).trans_lt (hN₂.trans hn_gt_N₂)); nlinarith
    · have hd : |(∑ j ∈ Finset.range (t + 1), z j) / (((t + 1 : ℕ) : ℝ)) - μ₀| < ε / 3 := by
        simpa [Real.dist_eq] using hM (t + 1) (by omega)
      have hsum_lt := (div_lt_iff₀ (by positivity : (0 : ℝ) < (((t + 1 : ℕ) : ℝ)))).mp
        (by linarith [(abs_lt.mp hd).2] :
          (∑ j ∈ Finset.range (t + 1), z j) / (((t + 1 : ℕ) : ℝ)) < μ₀ + ε / 3)
      have h1 := mul_le_mul_of_nonneg_left (by exact_mod_cast htn : (((t + 1 : ℕ) : ℝ)) ≤ n + 1)
        (by linarith : 0 ≤ μ₀ + ε / 3)
      have h2 := (div_lt_iff₀ (by positivity : (0 : ℝ) < ε / 3)).mp
        ((le_max_right _ _).trans_lt (hN₂.trans hn_gt_N₂)); linarith
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith [(abs_lt.mp hdist_low).1]
private lemma tendsto_measure_zero_of_ae_eventually_not {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n))
    (hae : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ E n) : Tendsto (fun n ↦ P (E n)) atTop (nhds 0) := by
  simpa [lintegral_indicator_one, hE] using tendsto_lintegral_of_dominated_convergence
    (F := fun n ↦ (E n).indicator (1 : Ω → ℝ≥0∞)) (f := fun _ ↦ 0) (fun _ : Ω ↦ (1 : ℝ≥0∞))
    (fun n ↦ measurable_const.indicator (hE n))
    (fun n ↦ Eventually.of_forall fun ω ↦ by by_cases h : ω ∈ E n <;> simp [h]) (by simp)
    (hae.mono fun _ hω ↦ tendsto_const_nhds.congr' (hω.mono fun _ hn ↦ by simp [hn]))
/-- Almost-sure strong law of large numbers for post-change log-likelihood ratios under
`changePointLaw μ f g₁ ν` (`1 ≤ ν`). -/
theorem ae_tendsto_sum_llr_div {μ : Measure 𝒳} [SigmaFinite μ] {f g₀ g₁ : Fin T → 𝒳 → ℝ}
    (hf : ∀ i, IsDensity μ (f i)) (hg₀ : ∀ i, IsPosDensity μ (g₀ i))
    (hg₁ : ∀ i, IsPosDensity μ (g₁ i)) (hfin : periodicKLDiv μ g₁ g₀ ≠ ⊤) {ν : ℕ} (hν : 1 ≤ ν) :
    ∀ᵐ ω ∂changePointLaw μ f g₁ ν, Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.Ico ν (ν + n),
      Real.log (g₁ (slotIdx T i) (ω i) / g₀ (slotIdx T i) (ω i))) / (n : ℝ))
      atTop (nhds (periodicKLDiv μ g₁ g₀).toReal) := by
  let Q := cpFactor μ f g₁ ν; let _ := isProb_cpFactor hf (fun i ↦ (hg₁ i).isDensity) ν
  let P := Measure.infinitePi Q; let llrSlot (s : Fin T) (x : 𝒳) : ℝ := Real.log (g₁ s x / g₀ s x)
  have hφ_meas (s : Fin T) : Measurable (llrSlot s) :=
    ((hg₁ s).measurable.div (hg₀ s).measurable).log
  have hφ_int := (periodicKLDiv_ne_top_iff_integrable hg₁ hg₀).mp hfin
  let idx (r : Fin T) (q : ℕ) : ℕ := ν + (q * T + r.1)
  let Y (r : Fin T) (q : ℕ) (ω : ℕ → 𝒳) : ℝ := llrSlot (slotIdx T (ν + r.1)) (ω (idx r q))
  have hmap_idx (r : Fin T) (q : ℕ) :
      P.map (fun ω : ℕ → 𝒳 ↦ ω (idx r q)) = densityMeasure μ (g₁ (slotIdx T (ν + r.1))) := by
    rw [show densityMeasure μ (g₁ (slotIdx T (ν + r.1))) = Q (idx r q) by
      dsimp [Q, cpFactor, idx]; rw [ite_eq_right (by omega), ite_eq_right (by omega),
        show ν + (q * T + r.1) = (ν + r.1) + q * T by ring, slotIdx_add_mul_period T (by omega)]]
    exact (measurePreserving_eval_infinitePi Q (idx r q)).map_eq
  have hslln (r : Fin T) : ∀ᵐ ω ∂P, Tendsto (fun q : ℕ ↦ (∑ j ∈ Finset.range q, Y r j ω) / (q : ℝ))
      atTop (nhds (∫ x, llrSlot (slotIdx T (ν + r.1)) x
        ∂densityMeasure μ (g₁ (slotIdx T (ν + r.1))))) := by
    have hY0_int : Integrable (Y r 0) P := (integrable_map_measure (hφ_meas _).aestronglyMeasurable
      (measurable_pi_apply _).aemeasurable).mp (hmap_idx r 0 ▸ hφ_int _)
    have hY0_mean : ∫ ω, Y r 0 ω ∂P =
        ∫ x, llrSlot (slotIdx T (ν + r.1)) x ∂densityMeasure μ (g₁ (slotIdx T (ν + r.1))) := by
      rw [← hmap_idx r 0, integral_map (measurable_pi_apply _).aemeasurable
        (hφ_meas _).aestronglyMeasurable]
    have hind : Pairwise fun i j ↦ IndepFun (Y r i) (Y r j) P := fun _ _ hij ↦
      (((TauCeti.Probability.iIndepFun_eval_infinitePi Q).precomp
        (fun _ _ h ↦ Nat.mul_right_cancel (NeZero.pos T) (by dsimp [idx] at h; omega))).comp
        (fun _ ↦ llrSlot (slotIdx T (ν + r.1))) (fun _ ↦ hφ_meas _)).indepFun hij
    have hid (q : ℕ) : IdentDistrib (Y r q) (Y r 0) P P :=
      ⟨((hφ_meas _).comp (measurable_pi_apply _)).aemeasurable,
        ((hφ_meas _).comp (measurable_pi_apply _)).aemeasurable, by
        change P.map (llrSlot _ ∘ fun ω ↦ ω (idx r q)) = P.map (llrSlot _ ∘ fun ω ↦ ω (idx r 0))
        rw [← Measure.map_map (hφ_meas _) (measurable_pi_apply _),
          ← Measure.map_map (hφ_meas _) (measurable_pi_apply _), hmap_idx, hmap_idx]⟩
    simpa only [hY0_mean] using ProbabilityTheory.strong_law_ae_real (Y r) hY0_int hind hid
  rw [changePointLaw_def μ f g₁ ν]; filter_upwards [ae_all_iff.mpr hslln] with ω hω
  have hY_eq (r : Fin T) (j : ℕ) :
      Y r j ω = llrSlot (slotIdx T (ν + (j * T + r.1))) (ω (ν + (j * T + r.1))) := by
    dsimp [Y, idx]; rw [show ν + (j * T + r.1) = (ν + r.1) + j * T by ring,
      slotIdx_add_mul_period T (by omega)]
  have hmod := tendsto_sum_range_div_of_mod (z := fun j ↦ llrSlot (slotIdx T (ν + j)) (ω (ν + j)))
    (m := fun r ↦ ∫ x, llrSlot (slotIdx T (ν + r.1)) x ∂densityMeasure μ (g₁ (slotIdx T (ν + r.1))))
    fun r ↦ by simpa only [hY_eq] using hω r
  rw [show (∑ r : Fin T, ∫ x, llrSlot (slotIdx T (ν + r.1)) x
      ∂densityMeasure μ (g₁ (slotIdx T (ν + r.1)))) / (T : ℝ) = (periodicKLDiv μ g₁ g₀).toReal by
    rw [toReal_periodicKLDiv_eq_sum_integral_densityMeasure hg₁ hg₀ hfin]
    exact congrArg (· / (T : ℝ)) (Equiv.sum_comp
      (Equiv.ofBijective _ (slotIdx_shift_bijective T hν))
      (fun s ↦ ∫ x, llrSlot s x ∂densityMeasure μ (g₁ s)))] at hmod
  simpa only [Finset.sum_Ico_eq_sum_range, add_tsub_cancel_left, llrSlot] using hmod
private lemma tendsto_slot_postSeq_zero {μ : Measure 𝒳} [SigmaFinite μ] {f g₀ g₁ : Fin T → 𝒳 → ℝ}
    (hf : ∀ i, IsDensity μ (f i)) (hg₀ : ∀ i, IsPosDensity μ (g₀ i))
    (hg₁ : ∀ i, IsPosDensity μ (g₁ i)) (hfin : periodicKLDiv μ g₁ g₀ ≠ ⊤)
    {S : Fin T → ℕ → Set (ℕ → 𝒳)} (hS : ∀ r n, MeasurableSet (S r n))
    (hev : ∀ r : Fin T, ∀ ω : ℕ → 𝒳,
      Tendsto (fun n : ℕ ↦ (∑ j ∈ Finset.range n, llr g₀ g₁ (r.1 + 1 + j) (ω (r.1 + 1 + j))) /
        (n : ℝ)) atTop (nhds (periodicKLDiv μ g₁ g₀).toReal) →
      ∀ᶠ n in atTop, (fun j ↦ ω (r.1 + 1 + j)) ∉ S r n)
    {F : ℕ → ℝ≥0∞} (hF : ∀ n, F n ≤ ∑ r : Fin T,
      changePointLaw μ f g₁ (r.1 + 1) ((fun ω j ↦ ω (r.1 + 1 + j)) ⁻¹' S r n)) :
    Tendsto F atTop (nhds 0) := by
  have hsum : Tendsto (fun n ↦ ∑ r : Fin T,
      changePointLaw μ f g₁ (r.1 + 1) ((fun ω j ↦ ω (r.1 + 1 + j)) ⁻¹' S r n))
      atTop (nhds (∑ _r : Fin T, (0 : ℝ≥0∞))) :=
    tendsto_sum_finset Finset.univ fun r _ ↦ by
      let _ := isProbabilityMeasure_changePointLaw hf (fun i ↦ (hg₁ i).isDensity) (r.1 + 1)
      refine tendsto_measure_zero_of_ae_eventually_not
        (fun n ↦ (hS r n).preimage (Measurable.of_eval fun _ ↦ measurable_pi_apply _)) ?_
      filter_upwards [ae_tendsto_sum_llr_div hf hg₀ hg₁ hfin (ν := r.1 + 1) (by omega)] with ω hω
      exact hev r ω (by simpa only [Finset.sum_Ico_eq_sum_range, add_tsub_cancel_left] using hω)
  rw [Finset.sum_const_zero] at hsum
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ zero_le) hF
/-- Uniform maximal upper-tail convergence of post-change LLR partial sums across `ν = k + 1`. -/
theorem tendsto_iSup_prob_sup_sum_llr_ge {μ : Measure 𝒳} [SigmaFinite μ] {f g₀ g₁ : Fin T → 𝒳 → ℝ}
    (hf : ∀ i, IsDensity μ (f i)) (hg₀ : ∀ i, IsPosDensity μ (g₀ i))
    (hg₁ : ∀ i, IsPosDensity μ (g₁ i)) (hpos : 0 < periodicKLDiv μ g₁ g₀)
    (hfin : periodicKLDiv μ g₁ g₀ ≠ ⊤) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ ⨆ k : ℕ, changePointLaw μ f g₁ (k + 1)
      {ω | (periodicKLDiv μ g₁ g₀).toReal * (1 + δ) * (n : ℝ) ≤
        (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun t ↦
          ∑ i ∈ Finset.Icc (k + 1) (k + 1 + t),
            Real.log (g₁ (slotIdx T i) (ω i) / g₀ (slotIdx T i) (ω i)))}) atTop (nhds 0) := by
  let I₁₀ := (periodicKLDiv μ g₁ g₀).toReal
  have hI_pos : 0 < I₁₀ := ENNReal.toReal_pos hpos.ne' hfin
  let B (r : Fin T) (n : ℕ) : Set (ℕ → 𝒳) := {y | I₁₀ * (1 + δ) * (n : ℝ) ≤
    (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      (fun t ↦ ∑ j ∈ Finset.range (t + 1), llr g₀ g₁ (r.1 + 1 + j) (y j))}
  have hB_meas (r : Fin T) (n : ℕ) : MeasurableSet (B r n) := measurableSet_le measurable_const
    (measurable_sup' _ fun t ↦ measurable_sum_llr_range (fun i ↦ (hg₀ i).measurable)
      (fun i ↦ (hg₁ i).measurable) (r.1 + 1) (t + 1))
  refine tendsto_slot_postSeq_zero hf hg₀ hg₁ hfin hB_meas (fun r ω hω ↦ ?_)
    fun n ↦ iSup_le fun k ↦ ?_
  · filter_upwards [(tendsto_order.mp (tendsto_sup'_sum_range_div hI_pos.le hω)).2 _
      (by nlinarith : I₁₀ < I₁₀ * (1 + δ)), eventually_ge_atTop 1] with n hn hn1 hmem
    exact hn.not_ge ((le_div_iff₀ (Nat.cast_pos.mpr hn1)).mpr hmem)
  · have hpre : {ω : ℕ → 𝒳 | I₁₀ * (1 + δ) * (n : ℝ) ≤
        (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun t ↦
          ∑ i ∈ Finset.Icc (k + 1) (k + 1 + t), llr g₀ g₁ i (ω i))} =
        (fun ω j ↦ ω (k + 1 + j)) ⁻¹' B (slotIdx T (k + 1)) n :=
      Set.ext fun ω ↦ eq_iff_iff.mp (congrArg (I₁₀ * (1 + δ) * (n : ℝ) ≤ ·)
        (Finset.sup'_congr Finset.nonempty_range_add_one rfl fun t _ ↦
          (sum_Icc_add_eq_sum_range (fun i ↦ llr g₀ g₁ i (ω i)) (k + 1) t).trans
            (Finset.sum_congr rfl fun j _ ↦ llr_add_eq_llr_mod g₀ g₁ (by omega) j _)))
    rw [hpre, changePointLaw_postSeq_preimage_eq hf (fun i ↦ (hg₁ i).isDensity)
      (by omega) le_rfl (hB_meas _ n)]
    exact Finset.single_le_sum (f := fun r : Fin T ↦ changePointLaw μ f g₁ (r.1 + 1)
      ((fun ω j ↦ ω (r.1 + 1 + j)) ⁻¹' B r n)) (fun _ _ ↦ zero_le) (Finset.mem_univ _)
/-- Uniform post-change block lower-tail convergence across all `1 ≤ ν ≤ k`. -/
theorem tendsto_iSup_prob_sum_llr_div_le {μ : Measure 𝒳} [SigmaFinite μ] {f g₀ g₁ : Fin T → 𝒳 → ℝ}
    (hf : ∀ i, IsDensity μ (f i)) (hg₀ : ∀ i, IsPosDensity μ (g₀ i))
    (hg₁ : ∀ i, IsPosDensity μ (g₁ i)) (hfin : periodicKLDiv μ g₁ g₀ ≠ ⊤) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ ⨆ (ν : ℕ) (_ : 1 ≤ ν) (k : ℕ) (_ : ν ≤ k), changePointLaw μ f g₁ ν
      {ω | (∑ i ∈ Finset.Ico k (k + n),
        Real.log (g₁ (slotIdx T i) (ω i) / g₀ (slotIdx T i) (ω i))) / (n : ℝ) ≤
          (periodicKLDiv μ g₁ g₀).toReal - δ}) atTop (nhds 0) := by
  let I₁₀ := (periodicKLDiv μ g₁ g₀).toReal
  let C (r : Fin T) (n : ℕ) : Set (ℕ → 𝒳) :=
    {y | (∑ j ∈ Finset.range n, llr g₀ g₁ (r.1 + 1 + j) (y j)) / (n : ℝ) ≤ I₁₀ - δ}
  have hC_meas (r : Fin T) (n : ℕ) : MeasurableSet (C r n) :=
    measurableSet_le ((measurable_sum_llr_range (fun i ↦ (hg₀ i).measurable)
      (fun i ↦ (hg₁ i).measurable) (r.1 + 1) n).div measurable_const) measurable_const
  refine tendsto_slot_postSeq_zero hf hg₀ hg₁ hfin hC_meas
    (fun _ _ hω ↦ ((tendsto_order.mp hω).1 (I₁₀ - δ) (by linarith)).mono fun _ hn ↦ hn.not_ge)
    fun n ↦ iSup_le fun ν ↦ iSup_le fun hν ↦ iSup_le fun k ↦ iSup_le fun hνk ↦ ?_
  have hpre : {ω : ℕ → 𝒳 | (∑ i ∈ Finset.Ico k (k + n), llr g₀ g₁ i (ω i)) / (n : ℝ) ≤ I₁₀ - δ} =
      (fun ω j ↦ ω (k + j)) ⁻¹' C (slotIdx T k) n :=
    Set.ext fun ω ↦ eq_iff_iff.mp (congrArg (· / (n : ℝ) ≤ I₁₀ - δ)
      ((Finset.sum_Ico_eq_sum_range (fun i ↦ llr g₀ g₁ i (ω i)) k (k + n)).trans
        (by rw [add_tsub_cancel_left]
            exact Finset.sum_congr rfl fun j _ ↦ llr_add_eq_llr_mod g₀ g₁ (hν.trans hνk) j _)))
  rw [hpre, changePointLaw_postSeq_preimage_eq hf (fun i ↦ (hg₁ i).isDensity) hν hνk (hC_meas _ n)]
  exact Finset.single_le_sum (f := fun r : Fin T ↦ changePointLaw μ f g₁ (r.1 + 1)
    ((fun ω j ↦ ω (r.1 + 1 + j)) ⁻¹' C r n)) (fun _ _ ↦ zero_le) (Finset.mem_univ _)

end IPIDStrongLaw

/-! ### Lorden minimax asymptotic optimality of Periodic-CUSUM -/

section PeriodicCusumOptimality

variable {T : ℕ} [NeZero T] {𝒳 : Type*} [MeasurableSpace 𝒳]

private lemma measurableSet_obsFiltration_ge {τ : (ℕ → 𝒳) → ℕ∞} (hτ : IsObsStoppingTime τ) {k : ℕ}
    (hk : 1 ≤ k) : MeasurableSet[obsFiltration 𝒳 (k - 1)] {ω | ((k : ℕ) : ℕ∞) ≤ τ ω} := by
  have hm : MeasurableSet[obsFiltration 𝒳 (k - 1)] {ω | τ ω ≤ ((k - 1 : ℕ) : ℕ∞)} :=
    coe_withTop_eq_natCast (k - 1) ▸ hτ.isStoppingTime (k - 1)
  let _ : MeasurableSpace (ℕ → 𝒳) := obsFiltration 𝒳 (k - 1)
  exact (show {ω | ((k : ℕ) : ℕ∞) ≤ τ ω} = {ω | τ ω ≤ ((k - 1 : ℕ) : ℕ∞)}ᶜ by
    ext ω; simp only [mem_ofPred_eq, mem_compl_iff]
    cases τ ω with | top => simp [ENat.natCast_ne_top] | coe j => norm_cast; omega) ▸ hm.compl
private lemma measurableSet_obsFiltration_eq {τ : (ℕ → 𝒳) → ℕ∞} (hτ : IsObsStoppingTime τ) {m : ℕ}
    (hm : 1 ≤ m) : MeasurableSet[obsFiltration 𝒳 m] {ω | τ ω = ((m : ℕ) : ℕ∞)} := by
  have h1 : MeasurableSet[obsFiltration 𝒳 m] {ω | τ ω ≤ ((m : ℕ) : ℕ∞)} :=
    coe_withTop_eq_natCast m ▸ hτ.isStoppingTime m
  have h2 := ((obsFiltration 𝒳).mono (Nat.sub_le m 1)) _ (measurableSet_obsFiltration_ge hτ hm)
  let _ : MeasurableSpace (ℕ → 𝒳) := obsFiltration 𝒳 m
  exact (show {ω | τ ω = ((m : ℕ) : ℕ∞)} = {ω | τ ω ≤ ((m : ℕ) : ℕ∞)} ∩
    {ω | ((m : ℕ) : ℕ∞) ≤ τ ω} by ext ω; simp [le_antisymm_iff]) ▸ h1.inter h2
private lemma toENNReal_add_one_sub_le_tsum_block {N : ℕ} (hN : 1 ≤ N) (ν : ℕ) (z : ℕ∞) :
    (z + 1 - (ν : ℕ∞)).toENNReal ≤
      ∑' r : ℕ, (N : ℝ≥0∞) * if ((ν + r * N : ℕ) : ℕ∞) ≤ z then 1 else 0 := by
  induction z using ENat.recTopCoe with
  | top =>
    rw [show (fun r : ℕ ↦ (N : ℝ≥0∞) * if ((ν + r * N : ℕ) : ℕ∞) ≤ ⊤ then 1 else 0) =
        fun _ : ℕ ↦ (N : ℝ≥0∞) by ext; simp,
      ENNReal.tsum_const_eq_top_of_ne_zero (Nat.cast_ne_zero.mpr (by omega))]; exact le_top
  | coe m =>
    rw [show ((m : ℕ) : ℕ∞) + 1 - (ν : ℕ∞) = ((m + 1 - ν : ℕ) : ℕ∞) by norm_cast,
      ENat.toENNReal_coe]
    rcases lt_or_ge m ν with hlt | hge; · simp [show m + 1 - ν = 0 by omega]
    let R := (m - ν) / N + 1
    have hle_RN : m + 1 - ν ≤ R * N := by
      have hd := Nat.div_add_mod (m - ν) N; have := Nat.mod_lt (m - ν) (by omega : 0 < N)
      dsimp [R]; rw [Nat.add_mul, one_mul, Nat.mul_comm]; omega
    refine (Nat.cast_le.mpr hle_RN).trans ((by simp [nsmul_eq_mul] :
      ((R * N : ℕ) : ℝ≥0∞) = ∑ _r ∈ Finset.range R, (N : ℝ≥0∞)).trans_le ?_)
    refine (Finset.sum_congr rfl fun r hr ↦ ?_).trans_le (sum_le_tsum (Finset.range R))
    have : r * N ≤ m - ν := (Nat.mul_le_mul_right N
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))).trans (Nat.div_mul_le_self (m - ν) N)
    rw [ite_eq_left (Nat.cast_le.mpr (by omega)), mul_one]
private lemma lintegral_tsum_block_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    (hN : 1 ≤ N) {ν : ℕ} {τ : Ω → ℕ∞} {S : Set Ω} {f : ℕ → Set Ω}
    (hf_eq : ∀ r, f r = {ω | ((ν + r * N : ℕ) : ℕ∞) ≤ τ ω}) (hf_meas : ∀ r, MeasurableSet (f r)) :
    ∫⁻ ω in S, (τ ω + 1 - (ν : ℕ∞)).toENNReal ∂P ≤ ∑' r : ℕ, (N : ℝ≥0∞) * P (S ∩ f r) := by
  have hpt (ω : Ω) : (τ ω + 1 - (ν : ℕ∞)).toENNReal ≤ ∑' r : ℕ, (N : ℝ≥0∞) * (f r).indicator 1 ω :=
    (toENNReal_add_one_sub_le_tsum_block hN ν (τ ω)).trans_eq (tsum_congr fun r ↦ by
      rw [hf_eq r]; by_cases h : ((ν + r * N : ℕ) : ℕ∞) ≤ τ ω <;>
        [rw [ite_eq_left h, Set.indicator_of_mem h, Pi.one_apply];
         rw [ite_eq_right h, Set.indicator_of_notMem h]])
  calc ∫⁻ ω in S, (τ ω + 1 - (ν : ℕ∞)).toENNReal ∂P
      ≤ ∫⁻ ω in S, (∑' r : ℕ, (N : ℝ≥0∞) * (f r).indicator 1 ω) ∂P := lintegral_mono hpt
    _ = ∑' r : ℕ, ∫⁻ ω in S, (N : ℝ≥0∞) * (f r).indicator 1 ω ∂P := lintegral_tsum fun r ↦
        (measurable_const.mul (measurable_const.indicator (hf_meas r))).aemeasurable
    _ = ∑' r : ℕ, (N : ℝ≥0∞) * P (S ∩ f r) := tsum_congr fun r ↦ by
        rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top N),
          lintegral_indicator_one (hf_meas r), Measure.restrict_apply (hf_meas r), inter_comm]
/-- Pre-change ARL lower bound `\mathrm{E}_\infty[\tau_c] \ge \beta` at threshold `\log \beta`. -/
theorem periodicCusum_arl_ge {μ : Measure 𝒳} {g₀ g₁ : Fin T → 𝒳 → ℝ}
    (hg₀ : ∀ i, IsPosDensity μ (g₀ i)) (hg₁ : ∀ i, IsPosDensity μ (g₁ i)) (β : ℝ) :
    ENNReal.ofReal β ≤ preChangeARL μ g₀ (periodicCusumStoppingTime g₀ g₁ (Real.log β)) := by
  let P₀ := preChangeLaw μ g₀; let _ := isProbabilityMeasure_preChangeLaw fun i ↦ (hg₀ i).isDensity
  rcases le_or_gt β 1 with hβ | hβ
  · rw [preChangeARL_def]; exact (ENNReal.ofReal_le_one.mpr hβ).trans
      ((by simp [P₀] : (1 : ℝ≥0∞) = ∫⁻ _, (1 : ℝ≥0∞) ∂P₀).trans_le (lintegral_mono fun ω ↦ by
        simpa using ENat.toENNReal_mono ((isObsStoppingTime_periodicCusumStoppingTime
          (fun i ↦ (hg₀ i).measurable) (fun i ↦ (hg₁ i).measurable) (Real.log β)).one_le ω)))
  · rw [preChangeARL_def, periodicCusumStoppingTime_eq_cusumStoppingTime g₀ g₁ (Real.log_pos hβ)]
    let Z (n : ℕ) (ω : ℕ → 𝒳) : ℝ := llr g₀ g₁ (n + 1) (ω (n + 1))
    let ratio (n : ℕ) (x : 𝒳) : ℝ := g₁ (slotIdx T (n + 1)) x / g₀ (slotIdx T (n + 1)) x
    have hrm (n : ℕ) : Measurable (ratio n) := (hg₁ _).measurable.div (hg₀ _).measurable
    have hexp (n : ℕ) (ω : ℕ → 𝒳) : Real.exp (Z n ω) = ratio n (ω (n + 1)) :=
      Real.exp_log (div_pos ((hg₁ _).pos _) ((hg₀ _).pos _))
    have hmap (n : ℕ) : P₀.map (fun ω : ℕ → 𝒳 ↦ ω (n + 1)) =
        densityMeasure μ (g₀ (slotIdx T (n + 1))) :=
      ((isIPIDWithLaw_preChangeLaw (fun i ↦ (hg₀ i).isDensity)).2 (n + 1) (by omega)).2.map_eq
    have hZ_meas (n : ℕ) : StronglyMeasurable[obsFiltration 𝒳 (n + 1)] (Z n) := by
      have hev := measurable_eval_obsFiltration (𝒳 := 𝒳) (i := n + 1) (n := n + 1) (by omega) le_rfl
      let _ : MeasurableSpace (ℕ → 𝒳) := obsFiltration 𝒳 (n + 1)
      exact (((hg₁ _).measurable.comp hev).div ((hg₀ _).measurable.comp hev)).log.stronglyMeasurable
    have hZ_int (n : ℕ) : Integrable (fun ω ↦ Real.exp (Z n ω)) P₀ := by
      simp_rw [hexp n]; refine (integrable_map_measure (hrm n).aestronglyMeasurable
        (measurable_pi_apply (n + 1)).aemeasurable).mp ?_
      rw [hmap n, integrable_densityMeasure_iff (hg₀ _).isDensity]
      exact (hg₁ _).isDensity.integrable.congr
        (Eventually.of_forall fun x ↦ (mul_div_cancel₀ _ ((hg₀ _).pos x).ne').symm)
    have hZ_mean (n : ℕ) : ∫ ω, Real.exp (Z n ω) ∂P₀ = 1 := by
      simp_rw [hexp n]; rw [← integral_map (measurable_pi_apply (n + 1)).aemeasurable
        (hrm n).aestronglyMeasurable, hmap n, integral_densityMeasure (hg₀ _).isDensity,
        show (fun x ↦ g₀ (slotIdx T (n + 1)) x • ratio n x) = g₁ (slotIdx T (n + 1)) from
          funext fun x ↦ mul_div_cancel₀ _ ((hg₀ _).pos x).ne', (hg₁ _).isDensity.integral_eq_one]
    have hZ_cond (n : ℕ) : P₀[fun ω ↦ Real.exp (Z n ω) | obsFiltration 𝒳 n] ≤ᵐ[P₀] 1 := by
      let m₁ := MeasurableSpace.comap (fun ω : ℕ → 𝒳 ↦ ω (n + 1)) inferInstance
      have hm₁ : m₁ ≤ MeasurableSpace.pi := fun _ ⟨s, hs, h⟩ ↦
        h ▸ hs.preimage (measurable_pi_apply (n + 1))
      have _ := isFiniteMeasure_trim_obsFiltration (P := P₀) n
      have hsm₁ : StronglyMeasurable[m₁] (fun ω : ℕ → 𝒳 ↦ Real.exp (Z n ω)) := by
        simp_rw [hexp n]; exact (hrm n).stronglyMeasurable.comp_measurable (comap_measurable _)
      have hind : Indep m₁ (obsFiltration 𝒳 n) P₀ := by
        rw [ProbabilityTheory.Indep_iff]; rintro _ _ ⟨s, hs, rfl⟩ ht₂
        let Q (k : ℕ) : Measure 𝒳 :=
          if k = 0 then densityMeasure μ (g₀ 0) else densityMeasure μ (g₀ (slotIdx T k))
        let _ (k : ℕ) : IsProbabilityMeasure (Q k) := by
          dsimp [Q]; split_ifs <;> exact (hg₀ _).isDensity.isProbabilityMeasure_densityMeasure
        rw [show P₀ = Measure.infinitePi Q from preChangeLaw_def μ g₀,
          show (fun ω : ℕ → 𝒳 ↦ ω (n + 1)) ⁻¹' s = (fun ω j ↦ ω ((n + 1) + j)) ⁻¹'
            ((fun y : ℕ → 𝒳 ↦ y 0) ⁻¹' s) by ext; simp, Set.inter_comm,
          infinitePi_inter_eq_mul_of_obsFiltration Q (n + 1) ht₂
            (hs.preimage (measurable_pi_apply 0)), mul_comm]
      exact (MeasureTheory.condExp_indep_eq hm₁ ((obsFiltration 𝒳).le n) hsm₁ hind).mono
        fun _ hω ↦ by rw [hω, hZ_mean n]; exact le_rfl
    exact ProbabilityTheory.ofReal_le_lintegral_cusumStoppingTime_log hβ hZ_meas hZ_int hZ_cond
private lemma worstCaseLordenDelay_periodicCusumStoppingTime_le {μ : Measure 𝒳}
    {g₀ g₁ : Fin T → 𝒳 → ℝ} (hg₀ : ∀ i, IsPosDensity μ (g₀ i)) (hg₁ : ∀ i, IsPosDensity μ (g₁ i))
    {N : ℕ} (hN : 1 ≤ N) {A c : ℝ} (hAc : A ≤ c * (N : ℝ)) :
    worstCaseLordenDelay μ g₀ g₁ (periodicCusumStoppingTime g₀ g₁ A) ≤
      (N : ℝ≥0∞) * (1 - ⨆ (ν : ℕ) (_ : 1 ≤ ν) (k : ℕ) (_ : ν ≤ k), changePointLaw μ g₀ g₁ ν
        {ω | (∑ i ∈ Finset.Ico k (k + N), llr g₀ g₁ i (ω i)) / (N : ℝ) ≤ c})⁻¹ := by
  let q : ℝ≥0∞ := ⨆ (ν : ℕ) (_ : 1 ≤ ν) (k : ℕ) (_ : ν ≤ k),
    changePointLaw μ g₀ g₁ ν {ω | (∑ i ∈ Finset.Ico k (k + N), llr g₀ g₁ i (ω i)) / (N : ℝ) ≤ c}
  let τ := periodicCusumStoppingTime g₀ g₁ A
  have hτ := isObsStoppingTime_periodicCusumStoppingTime
    (fun i ↦ (hg₀ i).measurable) (fun i ↦ (hg₁ i).measurable) A
  rw [worstCaseLordenDelay_def]; refine iSup_le fun k₀ ↦ ?_
  let ν := k₀ + 1; have hν : 1 ≤ ν := Nat.le_add_left 1 k₀
  rw [essSupCondLordenDelay_le_iff (fun i ↦ (hg₀ i).isDensity) (fun i ↦ (hg₁ i).isDensity)
    hτ.measurable]; intro A₀ hA₀
  let Pν := changePointLaw μ g₀ g₁ ν; let k (r : ℕ) : ℕ := ν + r * N
  let H (r : ℕ) : Set (ℕ → 𝒳) := {ω | ((k r : ℕ) : ℕ∞) ≤ τ ω}
  have hk_pos (r : ℕ) : 1 ≤ k r := by dsimp [k]; omega
  have hH_meas (r : ℕ) := measurableSet_obsFiltration_ge hτ (hk_pos r)
  have hAH_meas (r : ℕ) : MeasurableSet[obsFiltration 𝒳 (k r - 1)] (A₀ ∩ H r) := by
    have hA₀' := ((obsFiltration 𝒳).mono (by dsimp [k]; omega : ν - 1 ≤ k r - 1)) _ hA₀
    let _ : MeasurableSpace (ℕ → 𝒳) := obsFiltration 𝒳 (k r - 1); exact hA₀'.inter (hH_meas r)
  have hrec (r : ℕ) : Pν (A₀ ∩ H r) ≤ Pν A₀ * q ^ r := by
    induction r with
    | zero => rw [pow_zero, mul_one]; exact measure_mono inter_subset_left
    | succ r ih =>
      let C : Set (ℕ → 𝒳) := {y | (∑ j ∈ Finset.range N, llr g₀ g₁ (k r + j) (y j)) / (N : ℝ) ≤ c}
      have hC_meas : MeasurableSet C := measurableSet_le ((measurable_sum_llr_range
        (fun i ↦ (hg₀ i).measurable) (fun i ↦ (hg₁ i).measurable) (k r) N).div measurable_const)
        measurable_const
      have hsub : A₀ ∩ H (r + 1) ⊆ (A₀ ∩ H r) ∩ (fun ω j ↦ ω (k r + j)) ⁻¹' C := by
        rintro ω ⟨hωA, (hωH1 : ((k (r + 1) : ℕ) : ℕ∞) ≤ τ ω)⟩
        refine ⟨⟨hωA, (Nat.cast_le.mpr (by dsimp [k]; nlinarith)).trans hωH1⟩, ?_⟩
        simp only [mem_preimage, C, mem_ofPred_eq]
        have hlt_A : periodicCusumStat g₀ g₁ (k r + N - 1) ω < A := by
          by_contra hge; push Not at hge
          have hbad := Nat.cast_le.mp (hωH1.trans (sInf_le
            (mem_image_of_mem (Nat.cast : ℕ → ℕ∞) ⟨by have := hk_pos r; omega, hge⟩)))
          have : k (r + 1) = k r + N := by dsimp [k]; ring
          omega
        have hsum_le := (periodicCusumStat_ge_sum_Icc g₀ g₁ (hk := hk_pos r)
          (hkn := (by omega : k r ≤ k r + N - 1)) ω).trans hlt_A.le |>.trans hAc
        rw [show Finset.Icc (k r) (k r + N - 1) = Finset.Ico (k r) (k r + N) by
          ext i; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega,
          Finset.sum_Ico_eq_sum_range, add_tsub_cancel_left] at hsum_le
        exact (div_le_iff₀ (Nat.cast_pos.mpr (by omega : 0 < N))).mpr hsum_le
      have hq_le : Pν ((fun ω j ↦ ω (k r + j)) ⁻¹' C) ≤ q := by
        rw [show (fun ω : ℕ → 𝒳 ↦ fun j ↦ ω (k r + j)) ⁻¹' C =
          {ω | (∑ i ∈ Finset.Ico (k r) (k r + N), llr g₀ g₁ i (ω i)) / (N : ℝ) ≤ c} by
          ext ω; simp [C, Finset.sum_Ico_eq_sum_range, add_tsub_cancel_left]]
        exact le_iSup_of_le ν (le_iSup_of_le hν (le_iSup_of_le (k r)
          (le_iSup_of_le (by dsimp [k]; omega) le_rfl)))
      refine (measure_mono hsub).trans ((changePointLaw_inter_preimage_eq_mul
        (fun i ↦ (hg₀ i).isDensity) (fun i ↦ (hg₁ i).isDensity) ν (k r) (hAH_meas r)
        hC_meas).trans_le ((by gcongr : _ ≤ (Pν A₀ * q ^ r) * q).trans_eq
          (by rw [mul_assoc, pow_succ])))
  calc ∫⁻ ω in A₀, (τ ω + 1 - (ν : ℕ∞)).toENNReal ∂Pν
      ≤ ∑' r : ℕ, (N : ℝ≥0∞) * Pν (A₀ ∩ H r) := lintegral_tsum_block_le hN (fun _ ↦ rfl)
        fun r ↦ (obsFiltration 𝒳).le (k r - 1) _ (hH_meas r)
    _ ≤ ∑' r : ℕ, (N : ℝ≥0∞) * (Pν A₀ * q ^ r) := tsum_le_tsum fun r ↦ by gcongr; exact hrec r
    _ = ((N : ℝ≥0∞) * (1 - q)⁻¹) * Pν A₀ := by
        simp_rw [← mul_assoc]; rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, mul_assoc,
          mul_comm (Pν A₀), ← mul_assoc]
/-- Finite worst-case Lorden delay of Periodic-CUSUM at every threshold `A : ℝ` when `0 < I₁₀`. -/
theorem worstCaseLordenDelay_periodicCusumStoppingTime_lt_top {μ : Measure 𝒳} [SigmaFinite μ]
    {g₀ g₁ : Fin T → 𝒳 → ℝ} (hg₀ : ∀ i, IsPosDensity μ (g₀ i)) (hg₁ : ∀ i, IsPosDensity μ (g₁ i))
    (hpos : 0 < periodicKLDiv μ g₁ g₀) (hfin : periodicKLDiv μ g₁ g₀ ≠ ⊤) (A : ℝ) :
    worstCaseLordenDelay μ g₀ g₁ (periodicCusumStoppingTime g₀ g₁ A) < ⊤ := by
  set I₁₀ := (periodicKLDiv μ g₁ g₀).toReal
  have hI_pos : 0 < I₁₀ := ENNReal.toReal_pos hpos.ne' hfin
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((tendsto_order.mp (tendsto_iSup_prob_sum_llr_div_le
    (fun i ↦ (hg₀ i).isDensity) hg₀ hg₁ hfin (δ := I₁₀ / 2) (by positivity))).2 (1 / 2 : ℝ≥0∞)
    (by norm_num))
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (A / (I₁₀ / 2)); let N := max (max N₁ N₂) 1
  have hAc : A ≤ (I₁₀ - I₁₀ / 2) * (N : ℝ) := by
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < I₁₀ / 2)).mp
      (hN₂.trans_le (Nat.cast_le.mpr ((le_max_right N₁ N₂).trans (le_max_left _ 1)))); linarith
  refine (worstCaseLordenDelay_periodicCusumStoppingTime_le hg₀ hg₁ (le_max_right _ _) hAc).trans_lt
    (ENNReal.mul_lt_top (ENNReal.natCast_lt_top N) ?_)
  rw [ENNReal.inv_lt_top]; exact (by norm_num : (0 : ℝ≥0∞) < 1 - (1 / 2 : ℝ≥0∞)).trans_le
    (tsub_le_tsub_left (hN₁ N ((le_max_left _ _).trans (le_max_left _ _))).le 1)
private lemma eventually_worstCaseLordenDelay_periodicCusum_div_lt {μ : Measure 𝒳} [SigmaFinite μ]
    {g₀ g₁ : Fin T → 𝒳 → ℝ} (hg₀ : ∀ i, IsPosDensity μ (g₀ i)) (hg₁ : ∀ i, IsPosDensity μ (g₁ i))
    (hpos : 0 < periodicKLDiv μ g₁ g₀) (hfin : periodicKLDiv μ g₁ g₀ ≠ ⊤) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ β : ℝ in atTop,
      (worstCaseLordenDelay μ g₀ g₁ (periodicCusumStoppingTime g₀ g₁ (Real.log β))).toReal /
        (Real.log β / (periodicKLDiv μ g₁ g₀).toReal) < 1 + η := by
  set I₁₀ := (periodicKLDiv μ g₁ g₀).toReal
  have hI_pos : 0 < I₁₀ := ENNReal.toReal_pos hpos.ne' hfin
  let ε := min (η / 4) (1 / 4); have hε_le : ε ≤ 1 / 4 := min_le_right _ _
  have hε_pos : 0 < ε := by positivity
  have hε_η : 4 * ε ≤ η := by have := min_le_left (η / 4) (1 / 4); linarith
  have h1ε_pos : 0 < 1 - ε := by linarith
  have h1ε2_pos : 0 < 1 - ε / 2 := by linarith
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((tendsto_order.mp (tendsto_iSup_prob_sum_llr_div_le
    (fun i ↦ (hg₀ i).isDensity) hg₀ hg₁ hfin (δ := ε * I₁₀) (by positivity))).2
    (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.mpr (by positivity)))
  let c₀ := max (((1 - ε) * I₁₀) * ((max N₀ 1 : ℕ) : ℝ)) (((1 - ε) * I₁₀) * (2 / ε))
  filter_upwards [eventually_gt_atTop (max 2 (Real.exp c₀))] with β hβ
  have hβ_gt2 : 2 < β := lt_of_le_of_lt (le_max_left _ _) hβ
  have hlog_pos : 0 < Real.log β := Real.log_pos (by linarith)
  have htar_pos : 0 < Real.log β / I₁₀ := div_pos hlog_pos hI_pos
  have hc₀_lt : c₀ < Real.log β := by
    rw [← Real.exp_lt_exp, Real.exp_log (by linarith : 0 < β)]
    exact lt_of_le_of_lt (le_max_right _ _) hβ
  let x := Real.log β / ((1 - ε) * I₁₀); let N := ⌈x⌉₊
  have hx_pos : 0 < x := div_pos hlog_pos (by positivity)
  have hN_ge : max N₀ 1 ≤ N := Nat.cast_le.mp (((le_div_iff₀' (by positivity)).mpr
    ((le_max_left _ _).trans hc₀_lt.le)).trans (Nat.le_ceil x))
  have hx_ge_inv : 2 / ε ≤ x :=
    (le_div_iff₀' (by positivity)).mpr ((le_max_right _ _).trans hc₀_lt.le)
  have hW_le := worstCaseLordenDelay_periodicCusumStoppingTime_le hg₀ hg₁
    ((le_max_right N₀ 1).trans hN_ge) (show Real.log β ≤ (I₁₀ - ε * I₁₀) * (N : ℝ) by
      rw [show I₁₀ - ε * I₁₀ = (1 - ε) * I₁₀ by ring]
      exact (div_le_iff₀' (by positivity)).mp (Nat.le_ceil x))
  have hinv_le : (1 - ⨆ (ν : ℕ) (_ : 1 ≤ ν) (k : ℕ) (_ : ν ≤ k), changePointLaw μ g₀ g₁ ν
      {ω | (∑ i ∈ Finset.Ico k (k + N), llr g₀ g₁ i (ω i)) / (N : ℝ) ≤ I₁₀ - ε * I₁₀})⁻¹ ≤
      ENNReal.ofReal ((1 - ε / 2)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos h1ε2_pos]
    exact ENNReal.inv_le_inv.mpr ((by
      rw [ENNReal.ofReal_sub 1 (by positivity), ENNReal.ofReal_one] :
      ENNReal.ofReal (1 - ε / 2) ≤ 1 - ENNReal.ofReal (ε / 2)).trans
      (tsub_le_tsub_left (hN₀ N ((le_max_left N₀ 1).trans hN_ge)).le 1))
  have htoReal_le : (worstCaseLordenDelay μ g₀ g₁
      (periodicCusumStoppingTime g₀ g₁ (Real.log β))).toReal ≤ (N : ℝ) * (1 - ε / 2)⁻¹ := by
    have hW_ofReal : worstCaseLordenDelay μ g₀ g₁ (periodicCusumStoppingTime g₀ g₁ (Real.log β)) ≤
        ENNReal.ofReal ((N : ℝ) * (1 - ε / 2)⁻¹) :=
      hW_le.trans ((by gcongr :
          (N : ℝ≥0∞) * _ ≤ (N : ℝ≥0∞) * ENNReal.ofReal ((1 - ε / 2)⁻¹)).trans_eq
        (by rw [ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast]))
    simpa only [ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg N) (inv_nonneg.mpr h1ε2_pos.le))]
      using ENNReal.toReal_mono ENNReal.ofReal_ne_top hW_ofReal
  have hN_lt : (N : ℝ) < (1 + ε / 2) * x := by
    have := Nat.ceil_lt_add_one hx_pos.le; have := (div_le_iff₀' hε_pos).mp hx_ge_inv; linarith
  have hcoef : (1 + ε / 2) / ((1 - ε) * (1 - ε / 2)) < 1 + η := by
    rw [div_lt_iff₀ (mul_pos h1ε_pos h1ε2_pos)]; nlinarith [sq_nonneg ε]
  rw [div_lt_iff₀ htar_pos]
  exact htoReal_le.trans_lt (((mul_lt_mul_of_pos_right hN_lt (inv_pos.mpr h1ε2_pos)).trans_eq
    (by dsimp [x]; field_simp : ((1 + ε / 2) * x) * (1 - ε / 2)⁻¹ =
      ((1 + ε / 2) / ((1 - ε) * (1 - ε / 2))) * (Real.log β / I₁₀))).trans
    (mul_lt_mul_of_pos_right hcoef htar_pos))
private lemma measure_sdiff_add_of_subset {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {A B : Set Ω} (hAB : B ⊆ A) (hB : MeasurableSet B) :
    P (A \ B) + P B = P A := by
  rw [measure_sdiff hAB hB.nullMeasurableSet (measure_ne_top P _),
    tsub_add_cancel_of_le (measure_mono hAB)]
private lemma preChangeARL_le_of_worstCaseLordenDelay_le {μ : Measure 𝒳} {g₀ g₁ : Fin T → 𝒳 → ℝ}
    (hg₀ : ∀ i, IsPosDensity μ (g₀ i)) (hg₁ : ∀ i, IsPosDensity μ (g₁ i))
    {τ : (ℕ → 𝒳) → ℕ∞} (hτ : IsObsStoppingTime τ) {N : ℕ} (hN : 1 ≤ N)
    {ε B : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) (hB : 0 ≤ B)
    (hW : worstCaseLordenDelay μ g₀ g₁ τ ≤ ENNReal.ofReal ((1 - ε) * (N : ℝ)))
    (hsup : ∀ k : ℕ, changePointLaw μ g₀ g₁ (k + 1)
      {ω | B ≤ (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one (fun t ↦
        ∑ i ∈ Finset.Icc (k + 1) (k + 1 + t), llr g₀ g₁ i (ω i))} ≤ ENNReal.ofReal (ε / 2)) :
    preChangeARL μ g₀ τ ≤ ENNReal.ofReal ((N : ℝ) / ((ε / 2) * Real.exp (-B))) := by
  let P₀ := preChangeLaw μ g₀; let ν (r : ℕ) : ℕ := r * N + 1
  let _ : IsProbabilityMeasure P₀ := isProbabilityMeasure_preChangeLaw fun i ↦ (hg₀ i).isDensity
  let F (r : ℕ) : Set (ℕ → 𝒳) := {ω | ((ν r : ℕ) : ℕ∞) ≤ τ ω}
  have hν_pos (r : ℕ) : 1 ≤ ν r := Nat.le_add_left 1 (r * N)
  have hF_meas (r : ℕ) := measurableSet_obsFiltration_ge hτ (hν_pos r)
  have hF_amb (r : ℕ) : MeasurableSet (F r) := (obsFiltration 𝒳).le (ν r - 1) _ (hF_meas r)
  let α : ℝ := (ε / 2) * Real.exp (-B); have hα_pos : 0 < α := by positivity
  have hα_lt1 : α < 1 := by
    have : Real.exp (-B) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith); dsimp [α]; nlinarith
  have hstep (r : ℕ) : P₀ (F (r + 1)) ≤ ENNReal.ofReal (1 - α) * P₀ (F r) := by
    let Pr := changePointLaw μ g₀ g₁ (ν r)
    let _ := isProbabilityMeasure_changePointLaw
      (fun i ↦ (hg₀ i).isDensity) (fun i ↦ (hg₁ i).isDensity) (ν r)
    have hPr_Fr : Pr (F r) = P₀ (F r) := changePointLaw_apply_of_obsFiltration
      (fun i ↦ (hg₀ i).isDensity) (fun i ↦ (hg₁ i).isDensity) (by dsimp [ν]; omega) (hF_meas r)
    have hF_sub : F (r + 1) ⊆ F r := fun ω (hω : ((ν (r + 1) : ℕ) : ℕ∞) ≤ τ ω) ↦
      (Nat.cast_le.mpr (by dsimp [ν]; nlinarith)).trans hω
    have hmarkov : Pr (F (r + 1)) ≤ ENNReal.ofReal (1 - ε) * Pr (F r) := by
      have hint := (essSupCondLordenDelay_le_iff (fun i ↦ (hg₀ i).isDensity)
        (fun i ↦ (hg₁ i).isDensity) hτ.measurable).mp
        ((le_iSup (fun k ↦ essSupCondLordenDelay μ g₀ g₁ (k + 1) τ) (r * N)).trans hW)
        (F r) (hF_meas r)
      have hN_le : ∀ ω ∈ F (r + 1), (N : ℝ≥0∞) ≤ (τ ω + 1 - (ν r : ℕ∞)).toENNReal := by
        intro ω (hω : ((ν (r + 1) : ℕ) : ℕ∞) ≤ τ ω)
        rw [show ν (r + 1) = ν r + N by dsimp [ν]; ring] at hω
        simpa using ENat.toENNReal_mono (show (N : ℕ∞) ≤ τ ω + 1 - (ν r : ℕ∞) by
          cases hτw : τ ω with | top => simp | coe j =>
            rw [hτw] at hω; have : ν r + N ≤ j := Nat.cast_le.mp hω
            exact (show ((j : ℕ) : ℕ∞) + 1 - (ν r : ℕ∞) = ((j + 1 - ν r : ℕ) : ℕ∞) by norm_cast) ▸
              Nat.cast_le.mpr (by omega))
      refine (ENNReal.mul_le_mul_iff_right (Nat.cast_ne_zero.mpr (by omega))
        (ENNReal.natCast_ne_top N)).mp ?_
      calc (N : ℝ≥0∞) * Pr (F (r + 1)) = ∫⁻ _ in F (r + 1), (N : ℝ≥0∞) ∂Pr := by simp
        _ ≤ ENNReal.ofReal ((1 - ε) * (N : ℝ)) * Pr (F r) :=
            (setLIntegral_mono' (hF_amb (r + 1)) hN_le).trans
              ((lintegral_mono_set hF_sub).trans hint)
        _ = (N : ℝ≥0∞) * (ENNReal.ofReal (1 - ε) * Pr (F r)) := by
            rw [ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_natCast, mul_comm _ (N : ℝ≥0∞),
              mul_assoc]
    have hdiff_ge : ENNReal.ofReal ε * P₀ (F r) ≤ Pr (F r \ F (r + 1)) := by
      rw [← hPr_Fr]
      refine (ENNReal.add_le_add_iff_right (a := Pr (F (r + 1))) (measure_ne_top Pr _)).mp
        ((by gcongr : ENNReal.ofReal ε * Pr (F r) + Pr (F (r + 1)) ≤
          ENNReal.ofReal ε * Pr (F r) + ENNReal.ofReal (1 - ε) * Pr (F r)).trans_eq ?_)
      rw [← add_mul, ← ENNReal.ofReal_add hε₀.le (by linarith), add_sub_cancel, ENNReal.ofReal_one,
        one_mul, measure_sdiff_add_of_subset hF_sub (hF_amb (r + 1))]
    let D : Set (ℕ → 𝒳) := {y | B ≤ (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
      (fun t ↦ ∑ j ∈ Finset.range (t + 1), llr g₀ g₁ (ν r + j) (y j))}
    have hD_meas : MeasurableSet D := measurableSet_le measurable_const
      (measurable_sup' _ fun t ↦ measurable_sum_llr_range (fun i ↦ (hg₀ i).measurable)
        (fun i ↦ (hg₁ i).measurable) (ν r) (t + 1))
    let Bad : Set (ℕ → 𝒳) := (fun ω j ↦ ω (ν r + j)) ⁻¹' D
    have hBad_eq : Bad = {ω | B ≤ (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
        (fun t ↦ ∑ i ∈ Finset.Icc (ν r) (ν r + t), llr g₀ g₁ i (ω i))} :=
      Set.ext fun ω ↦ eq_iff_iff.mp (congrArg (B ≤ ·)
        (Finset.sup'_congr Finset.nonempty_range_add_one rfl fun t _ ↦
          (sum_Icc_add_eq_sum_range (fun i ↦ llr g₀ g₁ i (ω i)) (ν r) t).symm))
    have hPr_inter_Bad : Pr (F r ∩ Bad) ≤ ENNReal.ofReal (ε / 2) * P₀ (F r) := by
      rw [changePointLaw_inter_preimage_eq_mul (fun i ↦ (hg₀ i).isDensity)
        (fun i ↦ (hg₁ i).isDensity) (ν r) (ν r) (hF_meas r) hD_meas, hPr_Fr, mul_comm]
      have : Pr Bad ≤ ENNReal.ofReal (ε / 2) := hBad_eq ▸ hsup (r * N); gcongr
    have hgood_ge : ENNReal.ofReal (ε / 2) * P₀ (F r) ≤ Pr ((F r \ F (r + 1)) \ Bad) := by
      have hcov : F r \ F (r + 1) ⊆ ((F r \ F (r + 1)) \ Bad) ∪ (F r ∩ Bad) := fun ω hω ↦ by
        by_cases hb : ω ∈ Bad <;> [exact Or.inr ⟨hω.1, hb⟩; exact Or.inl ⟨hω, hb⟩]
      refine (ENNReal.add_le_add_iff_right (a := ENNReal.ofReal (ε / 2) * P₀ (F r))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P₀ _))).mp ?_
      rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
      exact hdiff_ge.trans ((measure_mono hcov).trans ((measure_union_le _ _).trans (by gcongr)))
    let E (t : ℕ) : Set (ℕ → 𝒳) := {ω | τ ω = ((ν r + t : ℕ) : ℕ∞)} ∩
      {ω | ∑ i ∈ Finset.Icc (ν r) (ν r + t), llr g₀ g₁ i (ω i) ≤ B}
    have hE_meas_obs (t : ℕ) : MeasurableSet[obsFiltration 𝒳 (ν r + t)] (E t) := by
      have hm1 := measurableSet_obsFiltration_eq hτ (by have := hν_pos r; omega : 1 ≤ ν r + t)
      let _ : MeasurableSpace (ℕ → 𝒳) := obsFiltration 𝒳 (ν r + t)
      refine hm1.inter (measurableSet_le (Finset.measurable_sum _ fun i hi ↦ ?_) measurable_const)
      have hev := measurable_eval_obsFiltration (𝒳 := 𝒳)
        ((hν_pos r).trans (Finset.mem_Icc.mp hi).1) (Finset.mem_Icc.mp hi).2
      exact (((hg₁ _).measurable.comp hev).div ((hg₀ _).measurable.comp hev)).log
    have hE_amb (t : ℕ) : MeasurableSet (E t) := (obsFiltration 𝒳).le (ν r + t) _ (hE_meas_obs t)
    have hE_disj : Set.PairwiseDisjoint (↑(Finset.range N) : Set ℕ) E := fun _ _ _ _ hne ↦
      Set.disjoint_left.mpr fun _ h1 h2 ↦
        hne (Nat.add_left_cancel (Nat.cast_injective (h1.1.symm.trans h2.1)))
    have hgood_sub : (F r \ F (r + 1)) \ Bad ⊆ ⋃ t ∈ Finset.range N, E t := by
      rintro ω ⟨⟨(hge : ((ν r : ℕ) : ℕ∞) ≤ τ ω), (hlt : ¬ ((ν (r + 1) : ℕ) : ℕ∞) ≤ τ ω)⟩, hnbad⟩
      rw [show ν (r + 1) = ν r + N by dsimp [ν]; ring] at hlt
      cases hτ_eq : τ ω with
      | top => rw [hτ_eq] at hlt; exact absurd le_top hlt
      | coe m =>
        rw [hτ_eq] at hge hlt; have hm_ge : ν r ≤ m := Nat.cast_le.mp hge
        have hm_lt : m < ν r + N := not_le.mp (mt Nat.cast_le.mpr hlt)
        rw [hBad_eq, mem_ofPred_eq, not_le] at hnbad
        refine mem_biUnion (Finset.mem_range.mpr (by omega : m - ν r < N))
          ⟨?_, (Finset.le_sup' (f := fun s ↦ ∑ i ∈ Finset.Icc (ν r) (ν r + s), llr g₀ g₁ i (ω i))
            (Finset.mem_range.mpr (by omega : m - ν r < N + 1))).trans hnbad.le⟩
        change τ ω = ((ν r + (m - ν r) : ℕ) : ℕ∞); rw [hτ_eq, Nat.add_sub_of_le hm_ge]
    have hbiU_sub : (⋃ t ∈ Finset.range N, E t) ⊆ F r \ F (r + 1) := fun ω hω ↦ by
      obtain ⟨t, ht, (hτt : τ ω = ((ν r + t : ℕ) : ℕ∞)), _⟩ := mem_iUnion₂.mp hω
      have := Finset.mem_range.mp ht
      exact ⟨by change ((ν r : ℕ) : ℕ∞) ≤ τ ω; rw [hτt]; exact Nat.cast_le.mpr (by omega), by
        change ¬ ((ν (r + 1) : ℕ) : ℕ∞) ≤ τ ω
        rw [hτt, show ν (r + 1) = ν r + N by dsimp [ν]; ring, Nat.cast_le]; omega⟩
    have hPr_Et (t : ℕ) : Pr (E t) ≤ ENNReal.ofReal (Real.exp B) * P₀ (E t) := by
      rw [changePointLaw_apply_eq_setLIntegral_preChangeLaw hg₀ hg₁ (hν_pos r) (hE_meas_obs t)]
      refine (setLIntegral_mono' (g := fun _ ↦ ENNReal.ofReal (Real.exp B)) (hE_amb t)
        fun ω hω ↦ ENNReal.ofReal_le_ofReal ?_).trans_eq (by simp [P₀])
      rw [show ∏ i ∈ Finset.Icc (ν r) (ν r + t), (g₁ (slotIdx T i) (ω i) / g₀ (slotIdx T i) (ω i)) =
          Real.exp (∑ i ∈ Finset.Icc (ν r) (ν r + t), llr g₀ g₁ i (ω i)) by
        rw [Real.exp_sum]; exact Finset.prod_congr rfl fun i _ ↦
          (Real.exp_log (div_pos ((hg₁ _).pos _) ((hg₀ _).pos _))).symm]
      exact Real.exp_le_exp.mpr hω.2
    have hPr_good_le : Pr ((F r \ F (r + 1)) \ Bad) ≤
        ENNReal.ofReal (Real.exp B) * P₀ (F r \ F (r + 1)) :=
      ((measure_mono hgood_sub).trans (measure_biUnion_finset_le (Finset.range N) E)).trans
        ((Finset.sum_le_sum fun t _ ↦ hPr_Et t).trans ((by
          rw [← Finset.mul_sum, measure_biUnion_finset hE_disj fun t _ ↦ hE_amb t] :
          _ = ENNReal.ofReal (Real.exp B) * P₀ (⋃ t ∈ Finset.range N, E t)).trans_le (by gcongr)))
    have hP₀_diff_ge : ENNReal.ofReal α * P₀ (F r) ≤ P₀ (F r \ F (r + 1)) := by
      have hm := mul_le_mul_of_nonneg_left (hgood_ge.trans hPr_good_le)
        (zero_le : 0 ≤ ENNReal.ofReal (Real.exp (-B)))
      rwa [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm (Real.exp (-B)),
        ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel,
        Real.exp_zero, ENNReal.ofReal_one, one_mul] at hm
    refine (ENNReal.add_le_add_iff_left (a := ENNReal.ofReal α * P₀ (F r))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P₀ _))).mp
      ((by gcongr : ENNReal.ofReal α * P₀ (F r) + P₀ (F (r + 1)) ≤
        P₀ (F r \ F (r + 1)) + P₀ (F (r + 1))).trans_eq ?_)
    rw [measure_sdiff_add_of_subset hF_sub (hF_amb (r + 1)), ← add_mul,
      ← ENNReal.ofReal_add hα_pos.le (by linarith), add_sub_cancel, ENNReal.ofReal_one, one_mul]
  have hpow (r : ℕ) : P₀ (F r) ≤ (ENNReal.ofReal (1 - α)) ^ r := by
    induction r with | zero => simp [prob_le_one] | succ r ih =>
      rw [pow_succ']; exact (hstep r).trans (by gcongr)
  rw [preChangeARL_def, ← setLIntegral_univ]
  calc ∫⁻ ω in univ, (τ ω).toENNReal ∂P₀
      = ∫⁻ ω in univ, (τ ω + 1 - ((1 : ℕ) : ℕ∞)).toENNReal ∂P₀ :=
        lintegral_congr fun ω ↦ by cases τ ω <;> [rfl; norm_cast]
    _ ≤ ∑' r : ℕ, (N : ℝ≥0∞) * P₀ (univ ∩ F r) :=
        lintegral_tsum_block_le hN (fun r ↦ by dsimp [F, ν]; rw [Nat.add_comm 1]) hF_amb
    _ ≤ ∑' r : ℕ, (N : ℝ≥0∞) * (ENNReal.ofReal (1 - α)) ^ r :=
        tsum_le_tsum fun r ↦ by rw [univ_inter]; gcongr; exact hpow r
    _ = ENNReal.ofReal ((N : ℝ) / α) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
          show 1 - ENNReal.ofReal (1 - α) = ENNReal.ofReal α by
            rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by linarith)]; ring_nf,
          ← ENNReal.ofReal_inv_of_pos hα_pos, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg N), div_eq_mul_inv]
private lemma eventually_le_iInf_worstCaseLordenDelay {μ : Measure 𝒳} [SigmaFinite μ]
    {g₀ g₁ : Fin T → 𝒳 → ℝ} (hg₀ : ∀ i, IsPosDensity μ (g₀ i)) (hg₁ : ∀ i, IsPosDensity μ (g₁ i))
    (hpos : 0 < periodicKLDiv μ g₁ g₀) (hfin : periodicKLDiv μ g₁ g₀ ≠ ⊤) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ β : ℝ in atTop, ENNReal.ofReal ((1 - η) * (Real.log β / (periodicKLDiv μ g₁ g₀).toReal)) ≤
      ⨅ τ ∈ {τ | IsObsStoppingTime τ ∧ ENNReal.ofReal β ≤ preChangeARL μ g₀ τ},
        worstCaseLordenDelay μ g₀ g₁ τ := by
  set I₁₀ := (periodicKLDiv μ g₁ g₀).toReal
  have hI_pos : 0 < I₁₀ := ENNReal.toReal_pos hpos.ne' hfin
  rcases le_or_gt 1 η with hη1 | hη1
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with β hβ
    rw [ENNReal.ofReal_eq_zero.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith)
      (div_nonneg (Real.log_nonneg hβ) hI_pos.le))]; exact zero_le
  · let ε := min (η / 4) (1 / 8); have hε_le : ε ≤ 1 / 8 := min_le_right _ _
    have hε_pos : 0 < ε := by positivity
    have hε_η : 4 * ε ≤ η := by have := min_le_left (η / 4) (1 / 8); linarith
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((tendsto_order.mp (tendsto_iSup_prob_sup_sum_llr_ge
      (fun i ↦ (hg₀ i).isDensity) hg₀ hg₁ hpos hfin (δ := ε) hε_pos)).2
      (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.mpr (by positivity)))
    let x₀ := max (max (I₁₀ * (((max N₀ 1 + 1 : ℕ) : ℝ) / (1 - 3 * ε)))
      (I₁₀ / (3 * ε ^ 2))) (2 / (ε ^ 3 * I₁₀))
    filter_upwards [eventually_gt_atTop (max 2 (Real.exp x₀))] with β hβ
    have hβ_gt2 : 2 < β := lt_of_le_of_lt (le_max_left _ _) hβ; have hβ_pos : 0 < β := by linarith
    let x := Real.log β; let L := x / I₁₀; let N := ⌊(1 - 3 * ε) * L⌋₊
    have hexpx : Real.exp x = β := Real.exp_log hβ_pos
    have hx_gt : x₀ < x := by
      rw [← Real.exp_lt_exp, hexpx]; exact lt_of_le_of_lt (le_max_right _ _) hβ
    have hx_pos : 0 < x := Real.log_pos (by linarith); have hL_pos : 0 < L := div_pos hx_pos hI_pos
    have hN_ge : max N₀ 1 ≤ N := Nat.le_floor (by
      have := (div_lt_iff₀ (by linarith : 0 < 1 - 3 * ε)).mp ((lt_div_iff₀' hI_pos).mpr
        (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hx_gt))
      dsimp [L]; push_cast at this ⊢; linarith)
    refine le_iInf₂ fun τ ⟨hτ, hARL⟩ ↦ (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (by linarith : 1 - η ≤ 1 - 4 * ε) hL_pos.le)).trans ?_
    by_contra hlt; push Not at hlt
    have hN_lower : (1 - 4 * ε) * L ≤ (1 - ε) * (N : ℝ) := by
      have := Nat.lt_floor_add_one ((1 - 3 * ε) * L)
      have hL2 : 1 < 3 * ε ^ 2 * L := by
        dsimp [L]
        rw [show 3 * ε ^ 2 * (x / I₁₀) = (3 * ε ^ 2 * x) / I₁₀ by ring, lt_div_iff₀ hI_pos]
        linarith [(div_lt_iff₀ (by positivity : 0 < 3 * ε ^ 2)).mp
          (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hx_gt)]
      nlinarith
    let B := I₁₀ * (1 + ε) * (N : ℝ)
    have hARL_ub := preChangeARL_le_of_worstCaseLordenDelay_le hg₀ hg₁ hτ
      ((le_max_right N₀ 1).trans hN_ge) hε_pos (by linarith) (by positivity)
      (hlt.le.trans (ENNReal.ofReal_le_ofReal hN_lower)) fun k ↦
      (le_iSup (fun j : ℕ ↦ changePointLaw μ g₀ g₁ (j + 1)
        {ω | B ≤ (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one (fun t ↦
          ∑ i ∈ Finset.Icc (j + 1) (j + 1 + t), llr g₀ g₁ i (ω i))}) k).trans
        (hN₀ N ((le_max_left N₀ 1).trans hN_ge)).le
    have hN_le_L : (N : ℝ) ≤ (1 - 3 * ε) * L := Nat.floor_le (mul_nonneg (by linarith) hL_pos.le)
    have hB_le : B ≤ (1 - 2 * ε) * x := by
      have h1 := mul_le_mul_of_nonneg_left hN_le_L (by positivity : 0 ≤ I₁₀ * (1 + ε))
      rw [show I₁₀ * (1 + ε) * ((1 - 3 * ε) * L) = (1 - 2 * ε - 3 * ε ^ 2) * x by
        dsimp [L]; have := hI_pos.ne'; field_simp; ring] at h1; nlinarith [sq_nonneg ε]
    have hlt_β : (N : ℝ) / ((ε / 2) * Real.exp (-B)) < β := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 : (N : ℝ) ≤ x / I₁₀ := hN_le_L.trans (mul_le_of_le_one_left hL_pos.le (by linarith))
      have h2 := mul_lt_mul_of_pos_right ((div_lt_iff₀ (by positivity : 0 < ε ^ 3 * I₁₀)).mp
        (lt_of_le_of_lt (le_max_right _ _) hx_gt)) hx_pos
      have h3 : x / I₁₀ < (ε / 2) * (ε ^ 2 * x ^ 2) := (div_lt_iff₀ hI_pos).mpr
        (by linarith [show x * (ε ^ 3 * I₁₀) * x = 2 * ((ε / 2) * (ε ^ 2 * x ^ 2) * I₁₀) by ring])
      have hexp1 : ε ^ 2 * x ^ 2 ≤ Real.exp (2 * ε * x) := by
        have hsq := pow_le_pow_left₀ (by positivity)
          (by linarith [Real.add_one_le_exp (ε * x)] : ε * x ≤ Real.exp (ε * x)) 2
        rwa [mul_pow, show (Real.exp (ε * x)) ^ 2 = Real.exp (2 * ε * x) by
          rw [sq, ← Real.exp_add]; ring_nf] at hsq
      have hexp2 : Real.exp (2 * ε * x) ≤ Real.exp (-B) * β := by
        rw [← hexpx, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
      have hmul := mul_le_mul_of_nonneg_left (hexp1.trans hexp2) (by positivity : 0 ≤ ε / 2)
      linarith [show (ε / 2) * (Real.exp (-B) * β) = β * ((ε / 2) * Real.exp (-B)) by ring]
    exact hlt_β.not_ge ((ENNReal.ofReal_le_ofReal_iff
      (div_nonneg (Nat.cast_nonneg N) (by positivity))).mp (hARL.trans hARL_ub))
private lemma iInf_worstCaseLordenDelay_le_periodicCusum {μ : Measure 𝒳} {g₀ g₁ : Fin T → 𝒳 → ℝ}
    (hg₀ : ∀ i, IsPosDensity μ (g₀ i)) (hg₁ : ∀ i, IsPosDensity μ (g₁ i)) (β : ℝ) :
    (⨅ τ ∈ {τ | IsObsStoppingTime τ ∧ ENNReal.ofReal β ≤ preChangeARL μ g₀ τ},
      worstCaseLordenDelay μ g₀ g₁ τ) ≤
      worstCaseLordenDelay μ g₀ g₁ (periodicCusumStoppingTime g₀ g₁ (Real.log β)) :=
  iInf₂_le _ ⟨isObsStoppingTime_periodicCusumStoppingTime (fun i ↦ (hg₀ i).measurable)
    (fun i ↦ (hg₁ i).measurable) (Real.log β), periodicCusum_arl_ge hg₀ hg₁ β⟩
private lemma eventually_gt_iInf_worstCaseLordenDelay_div {μ : Measure 𝒳} [SigmaFinite μ]
    {g₀ g₁ : Fin T → 𝒳 → ℝ} (hg₀ : ∀ i, IsPosDensity μ (g₀ i)) (hg₁ : ∀ i, IsPosDensity μ (g₁ i))
    (hpos : 0 < periodicKLDiv μ g₁ g₀) (hfin : periodicKLDiv μ g₁ g₀ ≠ ⊤) {c : ℝ} (hc : c < 1) :
    ∀ᶠ β : ℝ in atTop, c <
      (⨅ τ ∈ {τ | IsObsStoppingTime τ ∧ ENNReal.ofReal β ≤ preChangeARL μ g₀ τ},
        worstCaseLordenDelay μ g₀ g₁ τ).toReal / (Real.log β / (periodicKLDiv μ g₁ g₀).toReal) := by
  set I₁₀ := (periodicKLDiv μ g₁ g₀).toReal with hI_eq
  have hI_pos : 0 < I₁₀ := ENNReal.toReal_pos hpos.ne' hfin; let η := min ((1 - c) / 2) (1 / 2)
  have hη_le1 : η ≤ (1 - c) / 2 := min_le_left _ _; have hη_le2 : η ≤ 1 / 2 := min_le_right _ _
  filter_upwards [eventually_le_iInf_worstCaseLordenDelay hg₀ hg₁ hpos hfin (by positivity : 0 < η),
    eventually_gt_atTop (1 : ℝ)] with β hlb hβ1
  rw [← hI_eq] at hlb; have htar_pos : 0 < Real.log β / I₁₀ := div_pos (Real.log_pos hβ1) hI_pos
  have htoReal_ge := ENNReal.toReal_mono ((iInf_worstCaseLordenDelay_le_periodicCusum hg₀ hg₁
    β).trans_lt (worstCaseLordenDelay_periodicCusumStoppingTime_lt_top hg₀ hg₁ hpos hfin
      (Real.log β))).ne hlb
  rw [ENNReal.toReal_ofReal (mul_nonneg (by linarith) htar_pos.le)] at htoReal_ge
  exact (by linarith : c < 1 - η).trans_le ((le_div_iff₀ htar_pos).mpr htoReal_ge)
/-- Ratio convergence of the Periodic-CUSUM Lorden delay to `\log \beta / I_{10}`. -/
theorem tendsto_worstCaseLordenDelay_periodicCusum_div {μ : Measure 𝒳} [SigmaFinite μ]
    {g₀ g₁ : Fin T → 𝒳 → ℝ} (hg₀ : ∀ i, IsPosDensity μ (g₀ i)) (hg₁ : ∀ i, IsPosDensity μ (g₁ i))
    (hpos : 0 < periodicKLDiv μ g₁ g₀) (hfin : periodicKLDiv μ g₁ g₀ ≠ ⊤) :
    Tendsto (fun β : ℝ ↦
      (worstCaseLordenDelay μ g₀ g₁ (periodicCusumStoppingTime g₀ g₁ (Real.log β))).toReal /
        (Real.log β / (periodicKLDiv μ g₁ g₀).toReal)) atTop (nhds 1) := by
  rw [tendsto_order]; refine ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · filter_upwards [eventually_gt_iInf_worstCaseLordenDelay_div hg₀ hg₁ hpos hfin hc,
      eventually_gt_atTop (1 : ℝ)] with β hlb hβ1
    exact hlb.trans_le (div_le_div_of_nonneg_right (ENNReal.toReal_mono
      (worstCaseLordenDelay_periodicCusumStoppingTime_lt_top hg₀ hg₁ hpos hfin (Real.log β)).ne
      (iInf_worstCaseLordenDelay_le_periodicCusum hg₀ hg₁ β))
      (div_pos (Real.log_pos hβ1) (ENNReal.toReal_pos hpos.ne' hfin)).le)
  · filter_upwards [eventually_worstCaseLordenDelay_periodicCusum_div_lt hg₀ hg₁ hpos hfin
      (show 0 < (c - 1) / 2 by linarith)] with β hub; linarith
/-- Ratio convergence of the minimax optimal Lorden delay to `\log \beta / I_{10}`. -/
theorem tendsto_iInf_worstCaseLordenDelay_div {μ : Measure 𝒳} [SigmaFinite μ]
    {g₀ g₁ : Fin T → 𝒳 → ℝ} (hg₀ : ∀ i, IsPosDensity μ (g₀ i)) (hg₁ : ∀ i, IsPosDensity μ (g₁ i))
    (hpos : 0 < periodicKLDiv μ g₁ g₀) (hfin : periodicKLDiv μ g₁ g₀ ≠ ⊤) :
    Tendsto (fun β : ℝ ↦
      (⨅ τ ∈ {τ | IsObsStoppingTime τ ∧ ENNReal.ofReal β ≤ preChangeARL μ g₀ τ},
        worstCaseLordenDelay μ g₀ g₁ τ).toReal /
        (Real.log β / (periodicKLDiv μ g₁ g₀).toReal)) atTop (nhds 1) := by
  rw [tendsto_order]; refine ⟨fun c hc ↦
    eventually_gt_iInf_worstCaseLordenDelay_div hg₀ hg₁ hpos hfin hc, fun c hc ↦ ?_⟩
  filter_upwards [eventually_worstCaseLordenDelay_periodicCusum_div_lt hg₀ hg₁ hpos hfin
      (show 0 < (c - 1) / 2 by linarith), eventually_gt_atTop (1 : ℝ)] with β hub hβ1
  exact (div_le_div_of_nonneg_right (ENNReal.toReal_mono
    (worstCaseLordenDelay_periodicCusumStoppingTime_lt_top hg₀ hg₁ hpos hfin (Real.log β)).ne
    (iInf_worstCaseLordenDelay_le_periodicCusum hg₀ hg₁ β))
    (div_pos (Real.log_pos hβ1) (ENNReal.toReal_pos hpos.ne' hfin)).le).trans_lt
    (hub.trans (by linarith))
/-- First-order Lorden minimax asymptotic optimality of Periodic-CUSUM at threshold `\log \beta`
when `0 < I_{10} < \infty`: ARL `\ge \beta`, finite delay, and `\sim \log \beta / I_{10}`. -/
theorem periodicCusum_asymptotic_optimality {μ : Measure 𝒳} [SigmaFinite μ]
    {g₀ g₁ : Fin T → 𝒳 → ℝ} (hg₀ : ∀ i, IsPosDensity μ (g₀ i)) (hg₁ : ∀ i, IsPosDensity μ (g₁ i))
    (hpos : 0 < periodicKLDiv μ g₁ g₀) (hfin : periodicKLDiv μ g₁ g₀ ≠ ⊤) :
    (∀ β : ℝ, ENNReal.ofReal β ≤
      preChangeARL μ g₀ (periodicCusumStoppingTime g₀ g₁ (Real.log β))) ∧
    (∀ β : ℝ, worstCaseLordenDelay μ g₀ g₁ (periodicCusumStoppingTime g₀ g₁ (Real.log β)) < ⊤) ∧
    ((fun β : ℝ ↦ (worstCaseLordenDelay μ g₀ g₁
        (periodicCusumStoppingTime g₀ g₁ (Real.log β))).toReal) ~[atTop]
      fun β : ℝ ↦ Real.log β / (periodicKLDiv μ g₁ g₀).toReal) ∧
    ((fun β : ℝ ↦ (⨅ τ ∈ {τ | IsObsStoppingTime τ ∧ ENNReal.ofReal β ≤ preChangeARL μ g₀ τ},
        worstCaseLordenDelay μ g₀ g₁ τ).toReal) ~[atTop]
      fun β : ℝ ↦ Real.log β / (periodicKLDiv μ g₁ g₀).toReal) ∧
    Tendsto (fun β : ℝ ↦ worstCaseLordenDelay μ g₀ g₁
        (periodicCusumStoppingTime g₀ g₁ (Real.log β)) /
      ENNReal.ofReal (Real.log β / (periodicKLDiv μ g₁ g₀).toReal)) atTop (nhds 1) := by
  have h1 := tendsto_worstCaseLordenDelay_periodicCusum_div hg₀ hg₁ hpos hfin
  refine ⟨periodicCusum_arl_ge hg₀ hg₁,
    fun β ↦ worstCaseLordenDelay_periodicCusumStoppingTime_lt_top hg₀ hg₁ hpos hfin (Real.log β),
    Asymptotics.isEquivalent_of_tendsto_one h1, Asymptotics.isEquivalent_of_tendsto_one
      (tendsto_iInf_worstCaseLordenDelay_div hg₀ hg₁ hpos hfin), ?_⟩
  have hofReal : Tendsto (fun β : ℝ ↦ ENNReal.ofReal
      ((worstCaseLordenDelay μ g₀ g₁ (periodicCusumStoppingTime g₀ g₁ (Real.log β))).toReal /
        (Real.log β / (periodicKLDiv μ g₁ g₀).toReal))) atTop (nhds 1) := by
    simpa only [ENNReal.ofReal_one, Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp h1
  refine hofReal.congr' ?_; filter_upwards [eventually_gt_atTop (1 : ℝ)] with β hβ
  rw [ENNReal.ofReal_div_of_pos (div_pos (Real.log_pos hβ) (ENNReal.toReal_pos hpos.ne' hfin)),
    ENNReal.ofReal_toReal
      (worstCaseLordenDelay_periodicCusumStoppingTime_lt_top hg₀ hg₁ hpos hfin (Real.log β)).ne]

end PeriodicCusumOptimality

/-! ### Periodic Poisson count density and `T = 288` traffic flow model -/

section PeriodicPoissonTraffic

/-- Probability mass density `k ↦ (Po(r)).real {k}` of `poissonMeasure r` w.r.t. `Measure.count`. -/
noncomputable def poissonPMFDensity (r : ℝ≥0) (k : ℕ) : ℝ :=
  (ProbabilityTheory.poissonMeasure r).real {k}
/-- Definitional unfolding of `poissonPMFDensity`. -/
theorem poissonPMFDensity_def (r : ℝ≥0) (k : ℕ) :
    poissonPMFDensity r k = (ProbabilityTheory.poissonMeasure r).real {k} := rfl
/-- Explicit factorial formula `e^{-r} r^k / k!` for `poissonPMFDensity r k`. -/
@[simp, grind =] theorem poissonPMFDensity_eq (r : ℝ≥0) (k : ℕ) :
    poissonPMFDensity r k = Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (k ! : ℝ) :=
  ProbabilityTheory.poissonMeasure_real_singleton r k
/-- Weighting `Measure.count` by `poissonPMFDensity r` recovers `poissonMeasure r`. -/
@[simp, grind =] theorem densityMeasure_count_poissonPMFDensity (r : ℝ≥0) :
    densityMeasure Measure.count (poissonPMFDensity r) = ProbabilityTheory.poissonMeasure r := by
  refine Measure.ext_of_singleton fun k ↦ ?_
  rw [densityMeasure_apply _ _ (measurableSet_singleton k), Measure.restrict_singleton,
    Measure.count_singleton, one_smul, lintegral_dirac' _ (measurable_of_countable _),
    poissonPMFDensity_eq, ProbabilityTheory.poissonMeasure_singleton]
/-- For `0 < r`, `poissonPMFDensity r` is a strictly positive density w.r.t. `Measure.count`. -/
theorem isPosDensity_poissonPMFDensity {r : ℝ≥0} (hr : 0 < r) :
    IsPosDensity Measure.count (poissonPMFDensity r) := by
  refine ⟨measurable_of_countable _, fun k ↦
    ProbabilityTheory.poissonMeasure_real_singleton_pos k hr, ?_⟩
  rw [← setLIntegral_univ, ← densityMeasure_apply _ _ .univ, densityMeasure_count_poissonPMFDensity,
    measure_univ]
/-- Finiteness of `periodicKLDiv` for positive `T`-periodic Poisson rate families. -/
theorem periodicKLDiv_poissonPMFDensity_ne_top {T : ℕ} [NeZero T] {r₁ r₀ : Fin T → ℝ≥0}
    (hr₁ : ∀ i, 0 < r₁ i) (hr₀ : ∀ i, 0 < r₀ i) :
    periodicKLDiv Measure.count (fun i ↦ poissonPMFDensity (r₁ i))
      (fun i ↦ poissonPMFDensity (r₀ i)) ≠ ⊤ := by
  rw [periodicKLDiv_ne_top_iff_integrable (fun i ↦ isPosDensity_poissonPMFDensity (hr₁ i))
    (fun i ↦ isPosDensity_poissonPMFDensity (hr₀ i))]
  intro i; rw [densityMeasure_count_poissonPMFDensity]
  have ha : (0 : ℝ) < (r₁ i : ℝ) := NNReal.coe_pos.mpr (hr₁ i)
  have hb : (0 : ℝ) < (r₀ i : ℝ) := NNReal.coe_pos.mpr (hr₀ i)
  have hlog (k : ℕ) : Real.log (poissonPMFDensity (r₁ i) k / poissonPMFDensity (r₀ i) k) =
      ((r₀ i : ℝ) - (r₁ i : ℝ)) + (k : ℝ) * Real.log ((r₁ i : ℝ) / (r₀ i : ℝ)) := by
    have hfac : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [show poissonPMFDensity (r₁ i) k / poissonPMFDensity (r₀ i) k =
        Real.exp ((r₀ i : ℝ) - (r₁ i : ℝ)) * ((r₁ i : ℝ) / (r₀ i : ℝ)) ^ k by
      rw [poissonPMFDensity_eq, poissonPMFDensity_eq, div_div_div_cancel_right₀ hfac,
        div_pow, Real.exp_sub, Real.exp_neg, Real.exp_neg]; field_simp,
      Real.log_mul (Real.exp_pos _).ne' (pow_pos (div_pos ha hb) k).ne', Real.log_exp, Real.log_pow]
  simp_rw [hlog]; exact (integrable_const _).add ((by simpa using
    TauCeti.Probability.integrable_natCast_rpow_poissonMeasure (r₁ i) zero_le_one :
      Integrable (fun k : ℕ ↦ (k : ℝ)) (ProbabilityTheory.poissonMeasure (r₁ i))).mul_const _)
/-- Positivity of `periodicKLDiv` for distinct positive `T`-periodic Poisson rate families. -/
theorem periodicKLDiv_poissonPMFDensity_pos {T : ℕ} {r₁ r₀ : Fin T → ℝ≥0}
    (hne : ∃ i, r₀ i ≠ r₁ i) :
    0 < periodicKLDiv Measure.count (fun i ↦ poissonPMFDensity (r₁ i))
      (fun i ↦ poissonPMFDensity (r₀ i)) := by
  obtain ⟨i₀, hi₀⟩ := hne; rw [pos_iff_ne_zero]; intro h0
  rw [periodicKLDiv_def, ENNReal.div_eq_zero_iff] at h0; rcases h0 with hsum | htop
  · have hkl := (Finset.sum_eq_zero_iff.mp hsum) i₀ (Finset.mem_univ i₀)
    rw [densityMeasure_count_poissonPMFDensity, densityMeasure_count_poissonPMFDensity,
      InformationTheory.klDiv_eq_zero_iff] at hkl
    have h0_eq := congrArg (fun ν : Measure ℕ ↦ ν.real {0}) hkl
    simp only [TauCeti.Probability.poissonMeasure_real_singleton_zero] at h0_eq
    exact hi₀ (NNReal.coe_injective (neg_injective (Real.exp_injective h0_eq)).symm)
  · exact ENNReal.natCast_ne_top T htop
/-- Asymptotic Lorden minimax optimality of Periodic-CUSUM on `T = 288` periodic-Poisson counts. -/
theorem periodicCusum_poissonTraffic_288_optimality {r₀ r₁ : Fin 288 → ℝ≥0}
    (hr₀ : ∀ i, 0 < r₀ i) (hr₁ : ∀ i, 0 < r₁ i) (hne : ∃ i, r₀ i ≠ r₁ i) :
    let g₀ : Fin 288 → ℕ → ℝ := fun i ↦ poissonPMFDensity (r₀ i)
    let g₁ : Fin 288 → ℕ → ℝ := fun i ↦ poissonPMFDensity (r₁ i)
    0 < periodicKLDiv Measure.count g₁ g₀ ∧ periodicKLDiv Measure.count g₁ g₀ ≠ ⊤ ∧
    (∀ β : ℝ, ENNReal.ofReal β ≤
      preChangeARL Measure.count g₀ (periodicCusumStoppingTime g₀ g₁ (Real.log β))) ∧
    ((fun β : ℝ ↦ (worstCaseLordenDelay Measure.count g₀ g₁
        (periodicCusumStoppingTime g₀ g₁ (Real.log β))).toReal) ~[atTop]
      fun β : ℝ ↦ Real.log β / (periodicKLDiv Measure.count g₁ g₀).toReal) ∧
    ((fun β : ℝ ↦ (⨅ τ ∈ {τ | IsObsStoppingTime τ ∧ ENNReal.ofReal β ≤
        preChangeARL Measure.count g₀ τ},
        worstCaseLordenDelay Measure.count g₀ g₁ τ).toReal) ~[atTop]
      fun β : ℝ ↦ Real.log β / (periodicKLDiv Measure.count g₁ g₀).toReal) := by
  intro g₀ g₁; have hpos := periodicKLDiv_poissonPMFDensity_pos hne
  have hfin := periodicKLDiv_poissonPMFDensity_ne_top hr₁ hr₀
  obtain ⟨harl, _, hc1, hc2, _⟩ := periodicCusum_asymptotic_optimality
    (fun i ↦ isPosDensity_poissonPMFDensity (hr₀ i))
    (fun i ↦ isPosDensity_poissonPMFDensity (hr₁ i)) hpos hfin
  exact ⟨hpos, hfin, harl, hc1, hc2⟩
/-- Concrete non-stationary `T = 288` periodic-Poisson traffic count witness jointly inhabiting all
hypotheses and asymptotic optimality conclusions of Periodic-CUSUM. -/
theorem exists_poissonTraffic_288_witness :
    ∃ r₀ r₁ : Fin 288 → ℝ≥0, (∀ i, 0 < r₀ i) ∧ (∀ i, 0 < r₁ i) ∧
      r₀ ⟨0, by omega⟩ ≠ r₀ ⟨144, by omega⟩ ∧ r₀ ⟨0, by omega⟩ ≠ r₁ ⟨0, by omega⟩ ∧
      let g₀ : Fin 288 → ℕ → ℝ := fun i ↦ poissonPMFDensity (r₀ i)
      let g₁ : Fin 288 → ℕ → ℝ := fun i ↦ poissonPMFDensity (r₁ i)
      0 < periodicKLDiv Measure.count g₁ g₀ ∧ periodicKLDiv Measure.count g₁ g₀ ≠ ⊤ ∧
      (∀ β : ℝ, ENNReal.ofReal β ≤
        preChangeARL Measure.count g₀ (periodicCusumStoppingTime g₀ g₁ (Real.log β))) ∧
      ((fun β : ℝ ↦ (worstCaseLordenDelay Measure.count g₀ g₁
          (periodicCusumStoppingTime g₀ g₁ (Real.log β))).toReal) ~[atTop]
        fun β : ℝ ↦ Real.log β / (periodicKLDiv Measure.count g₁ g₀).toReal) := by
  let r₀ : Fin 288 → ℝ≥0 := fun i ↦ if i.1 < 144 then 20 else 45
  let r₁ : Fin 288 → ℝ≥0 := fun i ↦ if i.1 < 144 then 15 else 30
  have hr₀ : ∀ i, 0 < r₀ i := fun i ↦ by dsimp [r₀]; split_ifs <;> norm_num
  have hr₁ : ∀ i, 0 < r₁ i := fun i ↦ by dsimp [r₁]; split_ifs <;> norm_num
  have hvar : r₀ ⟨0, by omega⟩ ≠ r₀ ⟨144, by omega⟩ := by dsimp [r₀]; norm_num
  have hdiff : r₀ ⟨0, by omega⟩ ≠ r₁ ⟨0, by omega⟩ := by dsimp [r₀, r₁]; norm_num
  obtain ⟨hpos, hfin, harl, hc1, _⟩ := periodicCusum_poissonTraffic_288_optimality hr₀ hr₁
    ⟨⟨0, by omega⟩, hdiff⟩
  exact ⟨r₀, r₁, hr₀, hr₁, hvar, hdiff, hpos, hfin, harl, hc1⟩

end PeriodicPoissonTraffic

end Papers.arxiv_2303_02826
