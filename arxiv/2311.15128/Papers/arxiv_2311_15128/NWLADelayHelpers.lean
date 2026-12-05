module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Liang, Venugopal V. Veeravalli,
   "Quickest Change Detection With Post-Change Density Estimation", arXiv:2311.15128,
   https://arxiv.org/abs/2311.15128, DOI: https://doi.org/10.1109/tit.2024.3418379. Original
   paper copyright (c) 2024 Yuchen Liang, Venugopal V. Veeravalli, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_15128.NWLAWald

import PaperLib.Statistics.Sequential.WaldIdentity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2311_15128.SequentialHelpers
import TauCeti.Analysis.SpecialFunctions.Sqrt

/-!
# Shared Sequential Delay Helpers and Stopped Exponential Log-Ratio Bounds

Shared stopping-time, square-moment, shift-Wald, and stopped exponential log-ratio lemmas reused by
`NWLAOvershoot` and `NWLAOptimality`.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2311_15128

local notation "ObsSpace " d:arg => EuclideanSpace ℝ (Fin d)
local notation "TrajSpace " d:arg => ℕ → EuclideanSpace ℝ (Fin d)
variable {d : ℕ} {μ : Measure (ObsSpace d)}

/-! ### 1. Shared Sequential Stopping-Time and Moment Helpers -/

/-- Measurability of a stopping-index-evaluated real process `ω ↦ g (τ ω).untopA ω`. -/
theorem measurable_nat_stopped {g : ℕ → TrajSpace d → ℝ} (hg : ∀ n, Measurable (g n))
    {τ : TrajSpace d → WithTop ℕ} (hτ : Measurable τ) :
    Measurable (fun ω ↦ g (τ ω).untopA ω) := fun s hs ↦ by
  rw [show (fun ω ↦ g (τ ω).untopA ω) ⁻¹' s = ⋃ n : ℕ, {ω | (τ ω).untopA = n} ∩ g n ⁻¹' s
    by ext ω; simp]
  exact MeasurableSet.iUnion fun n ↦ (((measurable_of_countable
    (fun t : WithTop ℕ ↦ t.untopA)).comp hτ) (measurableSet_singleton n)).inter (hg n hs)

/-- Borel measurability of the post-change self-log-ratio increment `nwlaIncrement p₁ T w n`. -/
theorem measurable_nwlaIncrement_self {p₁ : ObsSpace d → ℝ} (hp₁ : Measurable p₁)
    {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ} (hT : IsLOODensityEstimator μ T)
    {w n : ℕ} (hw : 1 ≤ w) : Measurable (nwlaIncrement p₁ T w n) :=
  Real.measurable_log.comp (((hT.measurable_uncurry hw).comp ((Measurable.of_eval fun j : Fin w ↦
    measurable_seqObs d (n - w + j.1)).prodMk (measurable_seqObs d n))).div
    (hp₁.comp (measurable_seqObs d n)))

/-- Whenever `nwlaUnreflectedStoppingTime p₀ T w b ω ≠ ⊤`, its `.untopA` is at least `w + 1`. -/
theorem nwlaUnreflectedStoppingTime_untopA_ge {p₀ : ObsSpace d → ℝ}
    {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ} {w : ℕ} {b : ℝ} {ω : TrajSpace d}
    (hω : nwlaUnreflectedStoppingTime p₀ T w b ω ≠ ⊤) :
    w + 1 ≤ (nwlaUnreflectedStoppingTime p₀ T w b ω).untopA := by
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hω
  obtain ⟨j, _, hwj, _⟩ := nwlaUnreflectedStoppingTime_le_iff.mp hm.symm.le
  rw [show (nwlaUnreflectedStoppingTime p₀ T w b ω).untopA = m by rw [← hm]; rfl]; omega

/-- Partitioned `HasSum` decomposition of a Bochner integral across stopping-time level sets. -/
theorem hasSum_integral_stoppingTime {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {τ : Ω → WithTop ℕ} (hτ : Measurable τ) (hae : ∀ᵐ ω ∂P, τ ω ≠ ⊤) {f : Ω → ℝ}
    (hf : Integrable f P) :
    HasSum (fun m : ℕ ↦ ∫ ω in {ω | τ ω = (m : WithTop ℕ)}, f ω ∂P) (∫ ω, f ω ∂P) := by
  have hS (m : ℕ) : MeasurableSet {ω | τ ω = (m : WithTop ℕ)} := hτ (measurableSet_singleton _)
  have hsum := hasSum_integral_iUnion hS (fun i j hij ↦ Set.disjoint_left.mpr fun ω hi hj ↦
    hij (Nat.cast_injective ((hi : τ ω = i).symm.trans hj))) hf.integrableOn
  rwa [← integral_indicator (MeasurableSet.iUnion hS), integral_congr_ae (hae.mono fun ω hω ↦
    Set.indicator_of_mem (Exists.elim (WithTop.ne_top_iff_exists.mp hω) fun m hm ↦
      Set.mem_iUnion.mpr ⟨m, hm.symm⟩) _)] at hsum

/-- An `ENNReal.ofReal` square-integral bound gives both `L²` and `L¹` integrability. -/
theorem integrable_sq_and_self_of_lintegral_ofReal_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Measurable f) {c : ℝ} (hc : 0 ≤ c)
    (hle : ∫⁻ ω, ENNReal.ofReal ((f ω) ^ 2) ∂P ≤ ENNReal.ofReal c) :
    Integrable (fun ω ↦ (f ω) ^ 2) P ∧ ∫ ω, (f ω) ^ 2 ∂P ≤ c ∧ Integrable f P := by
  have hsq : Integrable (fun ω ↦ (f ω) ^ 2) P := ⟨(hf.pow_const 2).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ sq_nonneg _)).mpr
      (hle.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hsq, (ENNReal.ofReal_le_ofReal_iff hc).mp (by
      rwa [ofReal_integral_eq_lintegral_ofReal hsq (Eventually.of_forall fun _ ↦ sq_nonneg _)]),
    ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr hsq).integrable one_le_two⟩

/-- Moment-2 domination bound `∫ f ≤ √B` when `f² ≤ dom` a.e. and `∫ dom ≤ B`. -/
theorem integral_le_sqrt_of_sq_le_dom {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f dom : Ω → ℝ} (hf : Measurable f) (hdom_int : Integrable dom P)
    (hle : ∀ᵐ ω ∂P, (f ω) ^ 2 ≤ dom ω) {B : ℝ} (hB : ∫ ω, dom ω ∂P ≤ B) :
    Integrable f P ∧ ∫ ω, f ω ∂P ≤ Real.sqrt B := by
  have hsq := hdom_int.mono' (hf.pow_const 2).aestronglyMeasurable
    (hle.mono fun _ h ↦ by rwa [Real.norm_of_nonneg (sq_nonneg _)])
  have hf_int := ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr hsq).integrable
    one_le_two
  refine ⟨hf_int, ?_⟩; set m : ℝ := ∫ ω, f ω ∂P
  have h0 : 0 ≤ ∫ ω, ((f ω) ^ 2 - 2 * m * f ω + m ^ 2) ∂P := integral_nonneg fun ω ↦ by
    change (0 : ℝ) ≤ (f ω) ^ 2 - 2 * m * f ω + m ^ 2; nlinarith [sq_nonneg (f ω - m)]
  rw [integral_add (f := fun ω ↦ (f ω) ^ 2 - 2 * m * f ω) (g := fun _ ↦ m ^ 2)
      (hsq.sub (hf_int.const_mul (2 * m))) (integrable_const _),
    integral_sub (f := fun ω ↦ (f ω) ^ 2) (g := fun ω ↦ 2 * m * f ω) hsq (hf_int.const_mul _),
    integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul] at h0
  exact Real.le_sqrt_of_sq_le (by nlinarith [(integral_mono_ae hsq hdom_int hle).trans hB])

/-- Coordinate `L²` and `L¹` integrability of the true LLR under `iidSeqMeasure`. -/
theorem log_div_seq_props {p₀ p₁ : ObsSpace d → ℝ} (hp₀ : Measurable p₀)
    (hp₁ : IsProbDensity μ p₁)
    (hM2_int : Integrable (fun x ↦ (Real.log (p₁ x / p₀ x)) ^ 2) (densityMeasure μ p₁)) :
    Integrable (fun ω : TrajSpace d ↦ (Real.log (p₁ (ω 0) / p₀ (ω 0))) ^ 2)
      (iidSeqMeasure μ p₁) ∧ (∫ ω : TrajSpace d, (Real.log (p₁ (ω 0) / p₀ (ω 0))) ^ 2
      ∂iidSeqMeasure μ p₁ = ∫ x, (Real.log (p₁ x / p₀ x)) ^ 2 ∂densityMeasure μ p₁) ∧
    ∀ n, Integrable (fun ω ↦ Real.log (p₁ (seqObs d n ω) / p₀ (seqObs d n ω)))
      (iidSeqMeasure μ p₁) := by
  let P₁ := iidSeqMeasure μ p₁; let _ := hp₁.isProbabilityMeasure_iidSeqMeasure
  have hm := Real.measurable_log.comp (hp₁.measurable.div hp₀)
  have hsq (k : ℕ) : Integrable (fun ω : TrajSpace d ↦ (Real.log (p₁ (ω k) / p₀ (ω k))) ^ 2)
      P₁ := (integrable_map_measure (hm.pow_const 2).aestronglyMeasurable
    (measurable_pi_apply k).aemeasurable).mp (by rw [map_eval_iidSeqMeasure hp₁ k]; exact hM2_int)
  exact ⟨hsq 0, by rw [← map_eval_iidSeqMeasure hp₁ 0, integral_map
    (measurable_pi_apply 0).aemeasurable (hm.pow_const 2).aestronglyMeasurable], fun n ↦
    ((memLp_two_iff_integrable_sq (hm.comp
      (measurable_pi_apply (n - 1))).aestronglyMeasurable).mpr (hsq (n - 1))).integrable one_le_two⟩

/-- Wald's identity for stopped partial sums of an i.i.d. observable along `obsFiltration d`. -/
theorem partialSum_seqShift_props {p₁ : ObsSpace d → ℝ} (hp₁ : IsProbDensity μ p₁)
    {φ : ObsSpace d → ℝ} (hφ : Measurable φ)
    (hφ_int : Integrable (fun ω : TrajSpace d ↦ φ (ω 0)) (iidSeqMeasure μ p₁))
    {τ : TrajSpace d → WithTop ℕ} (hτ_st : IsStoppingTime (obsFiltration d) τ)
    (hτ_int : ∫⁻ ω, ENat.toENNReal (τ ω) ∂iidSeqMeasure μ p₁ ≠ ⊤) :
    Integrable (fun ω ↦ stoppedValue (partialSumProcess (fun k ω' ↦ φ (ω' k))) τ ω)
      (iidSeqMeasure μ p₁) ∧
    ∫ ω, stoppedValue (partialSumProcess (fun k ω' ↦ φ (ω' k))) τ ω ∂iidSeqMeasure μ p₁ =
      (∫ ω, φ (ω 0) ∂iidSeqMeasure μ p₁) *
        (∫⁻ ω, ENat.toENNReal (τ ω) ∂iidSeqMeasure μ p₁).toReal := by
  let P₁ := iidSeqMeasure μ p₁; let _ := hp₁.isProbabilityMeasure_iidSeqMeasure
  let X : ℕ → TrajSpace d → ℝ := fun k ω ↦ φ (ω k)
  have hsm (k : ℕ) := (hφ.comp (measurable_eval_obsFiltration
    (Nat.lt_succ_self k))).stronglyMeasurable
  have hind (k : ℕ) :
      Indep (obsFiltration d k) (MeasurableSpace.comap (X k) inferInstance) P₁ := by
    rw [show X k = (fun ω : TrajSpace d ↦ φ (ω 0)) ∘ seqShift k from rfl,
      ← MeasurableSpace.comap_comp]
    exact indep_of_indep_of_le_right (indep_obsFiltration_seqShift_iidSeqMeasure hp₁ k)
      (MeasurableSpace.comap_mono (hφ.comp (measurable_pi_apply 0)).comap_le)
  have hid (k : ℕ) : IdentDistrib (X k) (X 0) P₁ P₁ := IdentDistrib.comp
    ⟨(measurable_pi_apply k).aemeasurable, (measurable_pi_apply 0).aemeasurable,
      by rw [map_eval_iidSeqMeasure hp₁ k, map_eval_iidSeqMeasure hp₁ 0]⟩ hφ
  exact ⟨integrable_stoppedValue_partialSumProcess_of_indep hsm hind hid hφ_int hτ_st hτ_int,
    integral_stoppedValue_partialSumProcess_of_indep hsm hind hid hφ_int hτ_st hτ_int⟩

/-- Shift identity for `windowEstimate T w n ω (seqObs d n ω)` when `w < n`. -/
theorem windowEstimate_seqShift_of_gt (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ)
    {w n : ℕ} (hwn : w < n) (ω : TrajSpace d) : windowEstimate T w n ω (seqObs d n ω) =
      windowEstimate T w (w + 1) (seqShift (n - w - 1) ω)
        (seqObs d (w + 1) (seqShift (n - w - 1) ω)) := by
  simp only [windowEstimate_apply, seqObs_def, seqShift_apply]
  congr 1
  · exact funext fun j ↦ congrArg ω (by omega)
  · exact congrArg ω (by omega)

/-- Lifting base positivity of `windowEstimate` at `w + 1` to every `n > w` under `P₁`. -/
theorem ae_pos_windowEstimate_of_base {p₁ : ObsSpace d → ℝ} (hp₁ : IsProbDensity μ p₁)
    {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ} (hT : IsLOODensityEstimator μ T)
    {w : ℕ} (hw : 1 ≤ w) (hpos_w : ∀ᵐ ω ∂iidSeqMeasure μ p₁,
      0 < windowEstimate T w (w + 1) ω (seqObs d (w + 1) ω)) :
    ∀ n, w < n → ∀ᵐ ω ∂iidSeqMeasure μ p₁, 0 < windowEstimate T w n ω (seqObs d n ω) := by
  intro n hwn
  have hm : Measurable fun ω ↦ windowEstimate T w (w + 1) ω (seqObs d (w + 1) ω) :=
    (hT.measurable_windowEstimate hw (w + 1)).comp (measurable_id.prodMk (measurable_seqObs d _))
  rw [← map_seqShift_iidSeqMeasure hp₁ (n - w - 1), ae_map_iff
    (measurable_seqShift _).aemeasurable (measurableSet_lt measurable_const hm)] at hpos_w
  exact hpos_w.mono fun ω hω ↦ by rw [windowEstimate_seqShift_of_gt T hwn ω]; exact hω

/-- Decomposition of `nwlaIncrement p₀ T w n` into true LLR plus estimator log-ratio error. -/
theorem ae_nwlaIncrement_eq_add {p₀ p₁ : ObsSpace d → ℝ} (hp₀ : IsProbDensity μ p₀)
    (hp₁ : IsProbDensity μ p₁) (hI_fin : densityKLDiv μ p₁ p₀ ≠ ⊤)
    {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ} (hT : IsLOODensityEstimator μ T)
    {w : ℕ} (hw : 1 ≤ w) (hpos_w : ∀ᵐ ω ∂iidSeqMeasure μ p₁,
      0 < windowEstimate T w (w + 1) ω (seqObs d (w + 1) ω)) {n : ℕ} (hwn : w < n) :
    nwlaIncrement p₀ T w n =ᵐ[iidSeqMeasure μ p₁] fun ω ↦
      Real.log (p₁ (seqObs d n ω) / p₀ (seqObs d n ω)) + nwlaIncrement p₁ T w n ω := by
  filter_upwards [ae_pos_seqObs_iid hp₁ hp₁.measurable (ae_pos_of_isProbDensity hp₁) n,
    ae_pos_seqObs_iid hp₁ hp₀.measurable (ae_pos_right_of_densityKLDiv_ne_top hp₀ hI_fin) n,
    ae_pos_windowEstimate_of_base hp₁ hT hw hpos_w n hwn] with ω h1 h0 hwin
  rw [nwlaIncrement_apply, nwlaIncrement_apply,
    ← Real.log_mul (div_pos h1 h0).ne' (div_pos hwin h1).ne']; congr 1; field_simp [h1.ne', h0.ne']

/-- Stopped sum of squared estimator log-ratios up to `τ_u - 1` has expectation `E[L²] * E[τ_u]`. -/
theorem integrable_sum_sq_logRatio_lt {p₀ p₁ : ObsSpace d → ℝ} (hp₀ : Measurable p₀)
    (hp₁ : IsProbDensity μ p₁) {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ}
    (hT : IsLOODensityEstimator μ T) {w : ℕ} (hw : 1 ≤ w) (hdrift : 0 < nwlaMeanDrift μ p₀ p₁ T w)
    (hint : Integrable (nwlaIncrement p₀ T w (w + 1)) (iidSeqMeasure μ p₁))
    (hint_sq : Integrable (fun ω ↦ (nwlaIncrement p₁ T w (w + 1) ω) ^ 2) (iidSeqMeasure μ p₁))
    (b : ℝ) :
    Integrable (fun ω ↦ ∑ i ∈ Finset.range ((nwlaUnreflectedStoppingTime p₀ T w b ω).untopA),
      (nwlaIncrement p₁ T w (w + 1 + i) ω) ^ 2) (iidSeqMeasure μ p₁) ∧
    ∫ ω, (∑ i ∈ Finset.range ((nwlaUnreflectedStoppingTime p₀ T w b ω).untopA),
      (nwlaIncrement p₁ T w (w + 1 + i) ω) ^ 2) ∂iidSeqMeasure μ p₁ =
      (∫ ω, (nwlaIncrement p₁ T w (w + 1) ω) ^ 2 ∂iidSeqMeasure μ p₁) *
        (∫⁻ ω, ENat.toENNReal (nwlaUnreflectedStoppingTime p₀ T w b ω)
          ∂iidSeqMeasure μ p₁).toReal := by
  let P₁ := iidSeqMeasure μ p₁; let _ := hp₁.isProbabilityMeasure_iidSeqMeasure
  let τ_u := nwlaUnreflectedStoppingTime p₀ T w b; let σ := fun ω ↦ (τ_u ω).untopA
  let L := nwlaIncrement p₁ T w; let S : ℕ → Set (TrajSpace d) := fun m ↦ {ω | τ_u ω = m}
  have hτ_st := isStoppingTime_nwlaUnreflectedStoppingTime hp₀ hT hw b
  have hae_fin := hτ_st.ae_ne_top_of_lintegral_toENNReal_ne_top
    (lintegral_nwlaUnreflectedStoppingTime_ne_top hp₀ hp₁ hT hw hdrift hint b)
  obtain ⟨hfull_int, hfull_eq⟩ :=
    integral_nwla_logRatio_sq_add_succ_eq hp₀ hp₁ hT hw hdrift hint hint_sq b
  have hL_m (n : ℕ) := measurable_nwlaIncrement_self hp₁.measurable hT (n := n) hw
  have hlast_int := hfull_int.mono' ((measurable_nat_stopped (fun m ↦ hL_m (m + w + 1))
    hτ_st.measurable').pow_const 2).aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), show σ ω + w + 1 = w + 1 + σ ω by omega]
      exact Finset.single_le_sum (f := fun i ↦ (L (w + 1 + i) ω) ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_range.mpr (Nat.lt_succ_self _)))
  have hpiece (m : ℕ) : ∫ ω in S m, (L (σ ω + w + 1) ω) ^ 2 ∂P₁ =
      P₁.real (S m) * ∫ ω, (L (w + 1) ω) ^ 2 ∂P₁ := by
    have hSm : MeasurableSet (S m) := (obsFiltration d).le m _ (hτ_st.measurableSet_eq m)
    have hcongr : ∫ ω in S m, (L (σ ω + w + 1) ω) ^ 2 ∂P₁ =
        ∫ ω in S m, (L (w + 1) (seqShift m ω)) ^ 2 ∂P₁ :=
      setIntegral_congr_fun hSm fun ω (hω : τ_u ω = (m : WithTop ℕ)) ↦ by
        have hσ : σ ω = m := by dsimp only [σ]; rw [hω]; rfl
        rw [hσ]; dsimp only [L]
        rw [nwlaIncrement_apply, nwlaIncrement_apply, windowEstimate_seqShift_of_gt T
          (by omega : w < m + w + 1), show m + w + 1 - w - 1 = m by omega,
          show seqObs d (m + w + 1) ω = seqObs d (w + 1) (seqShift m ω) by
            change ω (m + w + 1 - 1) = ω (m + (w + 1 - 1))
            rw [show m + w + 1 - 1 = m + (w + 1 - 1) by omega]]
    have hind : ∫ ω in S m, (L (w + 1) (seqShift m ω)) ^ 2 ∂P₁ =
        P₁.real (S m) * ∫ ω, (L (w + 1) (seqShift m ω)) ^ 2 ∂P₁ :=
      (indep_obsFiltration_seqShift_iidSeqMeasure hp₁ m).setIntegral_eq_mul ((obsFiltration d).le m)
        (measurable_seqShift m).aemeasurable (hτ_st.measurableSet_eq m)
        ((hL_m (w + 1)).pow_const 2).aestronglyMeasurable
    have hmap : ∫ ω, (L (w + 1) (seqShift m ω)) ^ 2 ∂P₁ = ∫ ω, (L (w + 1) ω) ^ 2 ∂P₁ := by
      rw [← integral_map (measurable_seqShift m).aemeasurable
        ((hL_m (w + 1)).pow_const 2).aestronglyMeasurable, map_seqShift_iidSeqMeasure hp₁ m]
    exact hcongr.trans (hind.trans (congrArg (P₁.real (S m) * ·) hmap))
  have hlast_eq : ∫ ω, (L (σ ω + w + 1) ω) ^ 2 ∂P₁ = ∫ ω, (L (w + 1) ω) ^ 2 ∂P₁ := by
    have hsum0 := hasSum_integral_stoppingTime hτ_st.measurable' hae_fin hlast_int
    change HasSum (fun m : ℕ ↦ ∫ ω in S m, (L (σ ω + w + 1) ω) ^ 2 ∂P₁)
      (∫ ω, (L (σ ω + w + 1) ω) ^ 2 ∂P₁) at hsum0
    have hsum : HasSum (fun m : ℕ ↦ P₁.real (S m) * ∫ ω, (L (w + 1) ω) ^ 2 ∂P₁)
        (∫ ω, (L (σ ω + w + 1) ω) ^ 2 ∂P₁) := by
      simpa only [hpiece] using hsum0
    have h1_0 := (hasSum_integral_stoppingTime hτ_st.measurable' hae_fin
      (integrable_const (1 : ℝ) (μ := P₁))).mul_right (∫ ω, (L (w + 1) ω) ^ 2 ∂P₁)
    change HasSum (fun m : ℕ ↦ (∫ ω in S m, (1 : ℝ) ∂P₁) * ∫ ω, (L (w + 1) ω) ^ 2 ∂P₁)
      ((∫ _ : TrajSpace d, (1 : ℝ) ∂P₁) * ∫ ω, (L (w + 1) ω) ^ 2 ∂P₁) at h1_0
    have h1 : HasSum (fun m : ℕ ↦ P₁.real (S m) * ∫ ω, (L (w + 1) ω) ^ 2 ∂P₁)
        (∫ ω, (L (w + 1) ω) ^ 2 ∂P₁) := by
      simpa only [integral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter,
        smul_eq_mul, mul_one, one_mul, Measure.real_def, measure_univ, ENNReal.toReal_one]
        using h1_0
    exact hsum.unique h1
  rw [show (fun ω ↦ ∑ i ∈ Finset.range (σ ω), (L (w + 1 + i) ω) ^ 2) = fun ω ↦
    (∑ i ∈ Finset.range (σ ω + 1), (L (w + 1 + i) ω) ^ 2) - (L (σ ω + w + 1) ω) ^ 2 from
    funext fun ω ↦ by rw [show σ ω + w + 1 = w + 1 + σ ω by omega, Finset.sum_range_succ,
      add_sub_cancel_right]]
  exact ⟨hfull_int.sub hlast_int, by
    rw [integral_sub hfull_int hlast_int, hfull_eq, hlast_eq]; ring⟩

/-- For `1 ≤ k ≤ w + 1`, the post-stopping estimator log-ratio error `L (τ_u + k)` has
non-positive expectation under `P₁`. -/
theorem integral_stopped_logRatio_shift_le_zero {p₀ p₁ : ObsSpace d → ℝ}
    (hp₀ : Measurable p₀) (hp₁ : IsProbDensity μ p₁)
    {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ} (hT : IsLOODensityEstimator μ T)
    {w : ℕ} (hw : 1 ≤ w) (hdrift : 0 < nwlaMeanDrift μ p₀ p₁ T w)
    (hint : Integrable (nwlaIncrement p₀ T w (w + 1)) (iidSeqMeasure μ p₁))
    (hint_sq : Integrable (fun ω ↦ (nwlaIncrement p₁ T w (w + 1) ω) ^ 2) (iidSeqMeasure μ p₁))
    (hpos_w : ∀ᵐ ω ∂iidSeqMeasure μ p₁, 0 < windowEstimate T w (w + 1) ω (seqObs d (w + 1) ω))
    (b : ℝ) {k : ℕ} (hk1 : 1 ≤ k) (hkw : k ≤ w + 1) :
    Integrable (fun ω ↦ nwlaIncrement p₁ T w ((nwlaUnreflectedStoppingTime p₀ T w b ω).untopA + k)
      ω) (iidSeqMeasure μ p₁) ∧ ∫ ω, nwlaIncrement p₁ T w
      ((nwlaUnreflectedStoppingTime p₀ T w b ω).untopA + k) ω ∂iidSeqMeasure μ p₁ ≤ 0 := by
  let P₁ := iidSeqMeasure μ p₁; let ν₁ := densityMeasure μ p₁
  let _ := hp₁.isProbabilityMeasure_iidSeqMeasure; let _ := hp₁.isProbabilityMeasure_densityMeasure
  let τ_u := nwlaUnreflectedStoppingTime p₀ T w b; let σ := fun ω ↦ (τ_u ω).untopA
  let L := nwlaIncrement p₁ T w; let S : ℕ → Set (TrajSpace d) := fun m ↦ {ω | τ_u ω = m}
  have hτ_st := isStoppingTime_nwlaUnreflectedStoppingTime hp₀ hT hw b
  have hS_m (m : ℕ) := hτ_st.measurableSet_eq m
  have hae_fin := hτ_st.ae_ne_top_of_lintegral_toENNReal_ne_top
    (lintegral_nwlaUnreflectedStoppingTime_ne_top hp₀ hp₁ hT hw hdrift hint b)
  obtain ⟨hfull_int, _⟩ :=
    integral_nwla_logRatio_sq_add_succ_eq hp₀ hp₁ hT hw hdrift hint hint_sq b
  have hL_m (n : ℕ) := measurable_nwlaIncrement_self hp₁.measurable hT (n := n) hw
  have hL_int := ((memLp_two_iff_integrable_sq (hL_m (w + 1)).aestronglyMeasurable).mpr
    hint_sq).integrable one_le_two
  have hk_m := measurable_nat_stopped (fun m ↦ hL_m (m + k)) hτ_st.measurable'
  have hk_int : Integrable (fun ω ↦ L (σ ω + k) ω) P₁ :=
    ((memLp_two_iff_integrable_sq hk_m.aestronglyMeasurable).mpr <|
      hfull_int.mono' (hk_m.pow_const 2).aestronglyMeasurable (hae_fin.mono fun ω hω ↦ by
        have hwm : w + 1 ≤ σ ω := nwlaUnreflectedStoppingTime_untopA_ge hω
        rw [Real.norm_of_nonneg (sq_nonneg _), show σ ω + k = w + 1 + (σ ω + k - (w + 1)) by omega]
        exact Finset.single_le_sum (f := fun i ↦ (L (w + 1 + i) ω) ^ 2) (fun _ _ ↦ sq_nonneg _)
          (Finset.mem_range.mpr (by change σ ω + k - (w + 1) < σ ω + 1; omega)))).integrable
      one_le_two
  refine ⟨hk_int, hasSum_le (fun m : ℕ ↦ ?_)
    (hasSum_integral_stoppingTime hτ_st.measurable' hae_fin hk_int) hasSum_zero⟩
  by_cases hmw : m ≤ w
  · have hemp : S m = ∅ := Set.eq_empty_of_forall_notMem fun ω (hω : τ_u ω = m) ↦ by
      obtain ⟨j, _, hwj, _⟩ := nwlaUnreflectedStoppingTime_le_iff.mp hω.le; omega
    change ∫ ω in S m, _ ∂P₁ ≤ 0; rw [hemp]; simp
  · have hwm : w < m := not_le.mp hmw
    let g : TrajSpace d → ℝ × (Fin w → ObsSpace d) := fun ω ↦
      (if ω ∈ S m then 1 else 0, fun j ↦ seqObs d (m + k - w + j.1) ω)
    have hg_filt : Measurable[obsFiltration d (m + k - 1)] g := Measurable.prodMk (Measurable.ite
      (((obsFiltration d).mono (by omega)) _ (hS_m m)) measurable_const measurable_const)
      (@Measurable.of_eval _ _ _ (obsFiltration d (m + k - 1)) _ _ fun j ↦
        measurable_seqObs_obsFiltration (by omega) (by omega))
    have hg_m := hg_filt.mono ((obsFiltration d).le (m + k - 1)) le_rfl
    have hX_shift : Measurable[MeasurableSpace.comap (seqShift (m + k - 1)) inferInstance]
        (seqObs d (m + k)) := by
      rw [show seqObs d (m + k) = (fun u : TrajSpace d ↦ u 0) ∘ seqShift (m + k - 1) from by
        ext ω; simp [seqObs_def]]
      exact (measurable_pi_apply 0).comp (comap_measurable _)
    have hmap : P₁.map (fun ω ↦ (g ω, seqObs d (m + k) ω)) = (P₁.map g).prod ν₁ := by
      rw [IndepFun.map_prod_eq_prod_map_map hg_m.aemeasurable
        (measurable_seqObs d (m + k)).aemeasurable (indep_of_indep_of_le
          (indep_obsFiltration_seqShift_iidSeqMeasure hp₁ (m + k - 1)) hg_filt.comap_le
          hX_shift.comap_le),
        map_seqObs_iidSeqMeasure hp₁ (m + k)]
    let F : (ℝ × (Fin w → ObsSpace d)) × ObsSpace d → ℝ := fun z ↦
      if 0 < z.1.1 then Real.log (T w z.1.2 z.2 / p₁ z.2) else 0
    have hF_m : Measurable F := Measurable.ite (measurableSet_lt measurable_const
      (measurable_fst.comp measurable_fst)) (Real.measurable_log.comp (((hT.measurable_uncurry
        hw).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).div
        (hp₁.measurable.comp measurable_snd))) measurable_const
    have hF_comp : (S m).indicator (L (m + k)) = fun ω ↦ F (g ω, seqObs d (m + k) ω) := by
      ext ω; dsimp only [F, g]; simp only [Set.indicator_apply, L, nwlaIncrement_apply,
        windowEstimate_apply]; by_cases hω : ω ∈ S m <;> simp [hω]
    have hS_meas : MeasurableSet (S m) := (obsFiltration d).le m _ (hS_m m)
    have hF_int : Integrable F ((P₁.map g).prod ν₁) := by
      rw [← hmap, integrable_map_measure hF_m.aestronglyMeasurable
        (hg_m.prodMk (measurable_seqObs d (m + k))).aemeasurable]
      exact (((integrable_nwlaIncrement_iff hp₁.measurable hp₁ hT hw (by omega : w < m + k)).mpr
        hL_int).indicator hS_meas).congr (Eventually.of_forall (congrFun hF_comp))
    have hz_m : Measurable (fun z : (ℝ × (Fin w → ObsSpace d)) × ObsSpace d ↦ T w z.1.2 z.2) :=
      (hT.measurable_uncurry hw).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    have hpos_prod : ∀ᵐ z ∂((P₁.map g).prod ν₁), 0 < T w z.1.2 z.2 := by
      rw [← hmap, ae_map_iff (hg_m.prodMk (measurable_seqObs d (m + k))).aemeasurable
        (measurableSet_lt measurable_const hz_m)]
      exact ae_pos_windowEstimate_of_base hp₁ hT hw hpos_w (m + k) (by omega)
    rw [show ∫ ω in S m, L (σ ω + k) ω ∂P₁ = ∫ ω, F (g ω, seqObs d (m + k) ω) ∂P₁ by
        rw [← integral_indicator hS_meas, ← hF_comp]
        refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
        by_cases hω : ω ∈ S m
        · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω,
            show σ ω = m by dsimp only [σ]; rw [(hω : τ_u ω = (m : WithTop ℕ))]; rfl]
        · simp [hω],
      ← integral_map (hg_m.prodMk (measurable_seqObs d (m + k))).aemeasurable
        hF_m.aestronglyMeasurable, hmap, integral_prod F hF_int]
    refine integral_nonpos_of_ae ?_
    filter_upwards [hF_int.prod_right_ae, Measure.ae_ae_of_ae_prod hpos_prod] with u hu_int hupos
    change ∫ y, F (u, y) ∂ν₁ ≤ (0 : ℝ)
    by_cases hu : 0 < u.1
    · have hq := hT.isProbDensity hw u.2
      have hpt (x) : 0 ≤ p₁ x * (T w u.2 x / p₁ x) ∧ p₁ x * (T w u.2 x / p₁ x) ≤ T w u.2 x := by
        by_cases h0 : p₁ x = 0 <;> [simp [h0, hq.nonneg x];
          simp [mul_div_cancel₀ _ h0, hq.nonneg x]]
      have hq_div : Integrable (fun x ↦ T w u.2 x / p₁ x) ν₁ := (integrable_densityMeasure_iff
        hp₁).mpr (hq.integrable.mono' (hp₁.measurable.smul
          (hq.measurable.div hp₁.measurable)).aestronglyMeasurable (Eventually.of_forall fun x ↦ by
          rw [smul_eq_mul, Real.norm_of_nonneg (hpt x).1]; exact (hpt x).2))
      have hsub_eq : ∫ x, (T w u.2 x / p₁ x - 1) ∂ν₁ = (∫ x, T w u.2 x / p₁ x ∂ν₁) - 1 := by
        rw [integral_sub hq_div (integrable_const 1), integral_const, probReal_univ, smul_eq_mul,
          mul_one]
      exact (integral_mono_ae hu_int (hq_div.sub (integrable_const 1)) (by
        filter_upwards [hupos, ae_pos_of_isProbDensity hp₁] with x hqx hp1x
        simpa [F, hu] using Real.log_le_sub_one_of_pos (div_pos hqx hp1x))).trans (by
        change ∫ x, (T w u.2 x / p₁ x - 1) ∂ν₁ ≤ 0
        rw [hsub_eq, integral_densityMeasure hp₁]
        linarith [integral_mono ((integrable_densityMeasure_iff hp₁).mp hq_div) hq.integrable
          fun x ↦ (hpt x).2, hq.integral_eq_one])
    · simp [F, hu]

/-- Quadratic-square-root inequality solver: `Ihat * y ≤ A + B * √y` gives
`y ≤ A / Ihat + B * √(A / Ihat^3) + B^2 / Ihat^2`. -/
theorem solve_quadratic_sqrt_bound {Ihat A B y : ℝ} (hI : 0 < Ihat) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hy : 0 ≤ y) (hineq : Ihat * y ≤ A + B * Real.sqrt y) :
    y ≤ A / Ihat + B * Real.sqrt (A / Ihat ^ 3) + B ^ 2 / Ihat ^ 2 := by
  let t : ℝ := Real.sqrt y
  have hsq : (2 * Ihat * t - B) ^ 2 ≤ B ^ 2 + 4 * Ihat * A := (by rw [← Real.sq_sqrt hy]; ring :
    (2 * Ihat * t - B) ^ 2 = B ^ 2 + 4 * Ihat * (Ihat * y - B * t)).trans_le (by gcongr; linarith)
  have hsub : Real.sqrt (B ^ 2 + 4 * Ihat * A) ≤ B + 2 * Ihat * Real.sqrt (A / Ihat) :=
    (Real.sqrt_add_le_add_sqrt _ _).trans_eq (by
      rw [Real.sqrt_sq hB, show (4 : ℝ) * Ihat * A = (2 * Ihat) ^ 2 * (A / Ihat) by
        field_simp [hI.ne']; ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)])
  have ht_le : t ≤ B / Ihat + Real.sqrt (A / Ihat) := le_of_mul_le_mul_left ((by
    linarith [Real.le_sqrt_of_sq_le hsq] : Ihat * t ≤ B + Ihat * Real.sqrt (A / Ihat)).trans_eq
    (by field_simp [hI.ne'])) hI
  have hsqrt_eq : Real.sqrt (A / Ihat) / Ihat = Real.sqrt (A / Ihat ^ 3) := by
    rw [div_eq_mul_inv, ← Real.sqrt_sq (inv_nonneg.mpr hI.le),
      ← Real.sqrt_mul (div_nonneg hA hI.le) _]; congr 1; field_simp [hI.ne']
  have h1 : Ihat * y ≤ A + B ^ 2 / Ihat + B * Real.sqrt (A / Ihat) := by
    nlinarith [mul_le_mul_of_nonneg_left ht_le hB, show B * (B / Ihat + Real.sqrt (A / Ihat)) =
      B ^ 2 / Ihat + B * Real.sqrt (A / Ihat) by rw [mul_add, mul_div_assoc', sq]]
  rw [← hsqrt_eq]
  exact le_of_mul_le_mul_left (h1.trans_eq (by field_simp [hI.ne']; ring)) hI

/-! ### 2. Exponential Stopped Overshoot and KL-Standardization Lemmas -/

/-- Standard KL divergence generator `klFunStd x = exp x - 1 - x ≥ 0`. -/
@[expose] noncomputable def klFunStd (x : ℝ) : ℝ := Real.exp x - 1 - x

theorem klFunStd_def (x : ℝ) : klFunStd x = Real.exp x - 1 - x := rfl

theorem klFunStd_nonneg (x : ℝ) : 0 ≤ klFunStd x := by
  rw [klFunStd_def]; linarith [Real.add_one_le_exp x]

theorem measurable_klFunStd : Measurable klFunStd :=
  (Real.continuous_exp.measurable.sub measurable_const).sub measurable_id

/-- Convexity lower bound bounding `max (-u) 0` linearly plus `klFunStd u`. -/
theorem max_neg_le_add_mul_klFunStd {s : ℝ} (hs : 0 < s) (u : ℝ) :
    max (-u) 0 ≤ s + (1 / s + 1) * klFunStd u := by
  refine max_le ?_ (add_nonneg hs.le (mul_nonneg (by positivity) (klFunStd_nonneg u)))
  have h1 : Real.exp (-s) * (1 + u + s) ≤ Real.exp u := by
    have h := Real.add_one_le_exp (u + s)
    rw [show u = -s + (u + s) by ring, Real.exp_add]
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_nonneg _)
  have h2 : 1 - s ≤ Real.exp (-s) := by linarith [Real.add_one_le_exp (-s)]
  have h3 : (1 - Real.exp (-s)) * (-u) ≤ s * (1 - Real.exp (-s)) + klFunStd u := by
    rw [klFunStd_def]; nlinarith
  have h4 : s / (1 + s) ≤ 1 - Real.exp (-s) := by
    have h5 : 1 + s ≤ Real.exp s := by linarith [Real.add_one_le_exp s]
    have h6 : Real.exp (-s) ≤ (1 + s)⁻¹ := by rw [Real.exp_neg]; exact inv_anti₀ (by linarith) h5
    have h7 : s / (1 + s) = 1 - (1 + s)⁻¹ := by
      field_simp [(by linarith : 0 < 1 + s).ne']; ring
    linarith
  have hden : 0 < s / (1 + s) := div_pos hs (by linarith)
  have hpos_d : 0 < 1 - Real.exp (-s) := hden.trans_le h4
  have hdiv1 : -u ≤ s + klFunStd u / (1 - Real.exp (-s)) := by
    nth_rw 1 [← mul_div_cancel_left₀ s hpos_d.ne']
    rw [mul_comm _ s, ← add_div, le_div_iff₀' hpos_d]; linarith
  have hdiv2 : klFunStd u / (1 - Real.exp (-s)) ≤ (1 / s + 1) * klFunStd u := by
    have heq : (1 / s + 1) * klFunStd u = klFunStd u / (s / (1 + s)) := by
      field_simp [hs.ne', (by linarith : 0 < 1 + s).ne']
    rw [heq]; exact div_le_div_of_nonneg_left (klFunStd_nonneg u) hden h4
  linarith

/-- Prefix filtration `obsFiltration d m` equals the comap of the `Fin m`-prefix projection. -/
theorem obsFiltration_eq_comap_finPi' (d m : ℕ) :
    obsFiltration d m =
      MeasurableSpace.comap (fun (ω : TrajSpace d) (i : Fin m) ↦ ω i.1) inferInstance := by
  let π : TrajSpace d → (Fin m → ObsSpace d) := fun ω i ↦ ω i.1
  refine le_antisymm ?_ ?_
  · rw [obsFiltration_def, prefixFiltration_def]; refine iSup₂_le fun k hk ↦ ?_
    have heq : (fun ω : TrajSpace d ↦ ω k) = (fun u : Fin m → ObsSpace d ↦ u ⟨k, hk⟩) ∘ π := rfl
    rw [heq, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le
  · exact (@Measurable.of_eval _ _ _ (obsFiltration d m) _ π fun i ↦
      measurable_eval_obsFiltration i.2).comap_le

/-- Joint independence of the `Fin m` prefix and coordinate `m` under `iidSeqMeasure μ p`. -/
theorem map_prefix_prod_eval_iidSeqMeasure' {p : ObsSpace d → ℝ}
    (hp : IsProbDensity μ p) (m : ℕ) :
    (iidSeqMeasure μ p).map (fun ω : TrajSpace d ↦ (fun i : Fin m ↦ ω i.1, ω m)) =
      ((iidSeqMeasure μ p).map (fun ω : TrajSpace d ↦ fun i : Fin m ↦ ω i.1)).prod
        (densityMeasure μ p) := by
  let _ := hp.isProbabilityMeasure_iidSeqMeasure
  let π : TrajSpace d → (Fin m → ObsSpace d) := fun ω i ↦ ω i.1
  have hπ_meas : Measurable π := Measurable.of_eval fun i ↦ measurable_pi_apply i.1
  have hind : IndepFun π (fun ω : TrajSpace d ↦ ω m) (iidSeqMeasure μ p) :=
    ((iIndepFun_iidSeqMeasure hp).indepFun_finset (Finset.range m) {m}
      (Finset.disjoint_singleton_right.mpr Finset.notMem_range_self) measurable_pi_apply).comp
      (Measurable.of_eval fun i : Fin m ↦
        measurable_pi_apply (⟨i.1, Finset.mem_range.mpr i.2⟩ : Finset.range m))
      (measurable_pi_apply (⟨m, Finset.mem_singleton_self m⟩ : ({m} : Finset ℕ)))
  rw [IndepFun.map_prod_eq_prod_map_map hπ_meas.aemeasurable
      (measurable_pi_apply m).aemeasurable hind, map_eval_iidSeqMeasure hp m]

/-- `obsFiltration d n`-measurability of `nwlaUnreflectedWalk p₀ T w n`. -/
theorem measurable_nwlaUnreflectedWalk_obsFiltration' {p₀ : ObsSpace d → ℝ}
    (hp₀ : Measurable p₀) {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ}
    (hT : IsLOODensityEstimator μ T) {w : ℕ} (hw : 1 ≤ w) (n : ℕ) :
    Measurable[obsFiltration d n] (nwlaUnreflectedWalk p₀ T w n) := by
  induction n with
  | zero => exact @measurable_const ℝ (TrajSpace d) _ (obsFiltration d 0) 0
  | succ k ih =>
    by_cases hkw : k + 1 ≤ w
    · rw [show nwlaUnreflectedWalk p₀ T w (k + 1) = fun _ ↦ 0 from
        funext fun ω ↦ nwlaUnreflectedWalk_of_le p₀ T hkw ω]
      exact @measurable_const ℝ (TrajSpace d) _ (obsFiltration d (k + 1)) 0
    · rw [show nwlaUnreflectedWalk p₀ T w (k + 1) =
          fun ω ↦ nwlaUnreflectedWalk p₀ T w k ω + nwlaIncrement p₀ T w (k + 1) ω from
        funext fun ω ↦ nwlaUnreflectedWalk_succ_of_gt p₀ T (not_le.mp hkw) ω]
      have hobs : Measurable[obsFiltration d (k + 1)] (seqObs d (k + 1)) :=
        measurable_seqObs_obsFiltration (by omega) le_rfl
      have htup : Measurable[obsFiltration d (k + 1)]
          (fun ω : TrajSpace d ↦ fun j : Fin w ↦ seqObs d (k + 1 - w + j.1) ω) :=
        @Measurable.of_eval _ _ _ (obsFiltration d (k + 1)) _ _ fun j ↦
          measurable_seqObs_obsFiltration (by omega) (by omega)
      exact (ih.mono ((obsFiltration d).mono (Nat.le_succ k)) le_rfl).add
        (Real.measurable_log.comp (((hT.measurable_uncurry hw).comp (htup.prodMk hobs)).div
          (hp₀.comp hobs)))

/-- Measurability of `s ↦ densityKLDiv μ p₁ (T w s)` on `Fin w → ObsSpace d`. -/
theorem measurable_densityKLDiv_sample [SigmaFinite μ] {p₁ : ObsSpace d → ℝ}
    (hp₁ : IsProbDensity μ p₁) {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ}
    (hT : IsLOODensityEstimator μ T) {w : ℕ} (hw : 1 ≤ w) :
    Measurable (fun s : Fin w → ObsSpace d ↦ densityKLDiv μ p₁ (T w s)) := by
  let _ := hp₁.isProbabilityMeasure_densityMeasure
  let ν₁ := densityMeasure μ p₁
  have hq_meas : Measurable (fun z : (Fin w → ObsSpace d) × ObsSpace d ↦ T w z.1 z.2) :=
    hT.measurable_uncurry hw
  let nullInd : (Fin w → ObsSpace d) × ObsSpace d → ℝ≥0∞ :=
    fun z ↦ if T w z.1 z.2 ≤ 0 then 1 else 0
  have hnull_meas : Measurable nullInd :=
    Measurable.ite (measurableSet_Iic.preimage hq_meas) measurable_const measurable_const
  let A : Set (Fin w → ObsSpace d) := {s | ∫⁻ x, nullInd (s, x) ∂ν₁ = 0}
  have hA_meas : MeasurableSet A :=
    measurableSet_eq_fun hnull_meas.lintegral_prod_right' measurable_const
  have hA_iff (s : Fin w → ObsSpace d) : s ∈ A ↔ ν₁ ≪ densityMeasure μ (T w s) := by
    let Q := densityMeasure μ (T w s)
    let _ := (hT.isProbDensity hw s).isProbabilityMeasure_densityMeasure
    have hsupp : (∫⁻ x, nullInd (s, x) ∂ν₁ = 0) ↔ ν₁ {x : ObsSpace d | T w s x ≤ 0} = 0 := by
      have hset : (fun x ↦ nullInd (s, x)) =
          {x : ObsSpace d | T w s x ≤ 0}.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        ext x; dsimp only [nullInd]; split_ifs with h <;> simp [h]
      have hset_meas : MeasurableSet {x : ObsSpace d | T w s x ≤ 0} :=
        (hT.isProbDensity hw s).1 measurableSet_Iic
      rw [hset, lintegral_indicator_const (μ := ν₁) hset_meas 1, one_mul]
    rw [show s ∈ A ↔ ∫⁻ x, nullInd (s, x) ∂ν₁ = 0 from Iff.rfl, hsupp]
    refine ⟨fun hnull ↦ Measure.AbsolutelyContinuous.mk fun E hE hQE ↦ ?_, fun hac ↦ ?_⟩
    · rw [densityMeasure_def, withDensity_apply _ hE, setLIntegral_eq_zero_iff' hE
        (hT.isProbDensity hw s).1.ennreal_ofReal.aemeasurable] at hQE
      have hpos_null : μ (E ∩ {x : ObsSpace d | 0 < T w s x}) = 0 := by
        have hsub0 : E ∩ {x : ObsSpace d | 0 < T w s x} ⊆
            {x | ¬(x ∈ E → ENNReal.ofReal (T w s x) = 0)} :=
          fun x ⟨hxE, hpos⟩ h ↦ (ENNReal.ofReal_pos.mpr hpos).ne' (h hxE)
        exact measure_mono_null hsub0 (ae_iff.mp hQE)
      have hsub : E ⊆ {x : ObsSpace d | T w s x ≤ 0} ∪
          (E ∩ {x : ObsSpace d | 0 < T w s x}) := fun x hxE ↦
        (le_or_gt (T w s x) 0).imp id fun hgt ↦ ⟨hxE, hgt⟩
      exact measure_mono_null hsub
        (measure_union_null hnull ((densityMeasure_absolutelyContinuous μ p₁) hpos_null))
    · have hae : ∀ᵐ x ∂ν₁, 0 < T w s x :=
        hac.ae_le (ae_pos_of_isProbDensity (hT.isProbDensity hw s))
      simpa [not_lt] using ae_iff.mp hae
  let klInt : (Fin w → ObsSpace d) → ℝ≥0∞ := fun s ↦
    ∫⁻ x, ENNReal.ofReal (T w s x) *
      ENNReal.ofReal (InformationTheory.klFun (p₁ x / T w s x)) ∂μ
  have hklInt_meas : Measurable klInt :=
    ((hq_meas.ennreal_ofReal).mul ((InformationTheory.measurable_klFun.comp
      ((hp₁.measurable.comp measurable_snd).div hq_meas)).ennreal_ofReal)).lintegral_prod_right'
  have heq_ite : (fun s ↦ densityKLDiv μ p₁ (T w s)) = A.piecewise klInt (fun _ ↦ ⊤) := by
    ext s; dsimp only [Set.piecewise]; split_ifs with hs
    · have hac := (hA_iff s).mp hs
      let Q := densityMeasure μ (T w s)
      let _ := (hT.isProbDensity hw s).isProbabilityMeasure_densityMeasure
      have hQμ : Q ≪ μ := densityMeasure_absolutelyContinuous μ (T w s)
      have hrn : ∀ᵐ x ∂Q, (ν₁.rnDeriv Q x).toReal = p₁ x / T w s x := by
        filter_upwards [hQμ.ae_le (Measure.rnDeriv_mul_rnDeriv (κ := μ) hac),
          hQμ.ae_le (Measure.rnDeriv_withDensity μ hp₁.1.ennreal_ofReal),
          hQμ.ae_le (Measure.rnDeriv_withDensity μ (hT.isProbDensity hw s).1.ennreal_ofReal),
          ae_pos_of_isProbDensity (hT.isProbDensity hw s)] with x hmul hpx hqx hpos
        change ν₁.rnDeriv Q x * Q.rnDeriv μ x = ν₁.rnDeriv μ x at hmul
        rw [show Q.rnDeriv μ x = ENNReal.ofReal (T w s x) from hqx,
          show ν₁.rnDeriv μ x = ENNReal.ofReal (p₁ x) from hpx] at hmul
        have hto := congrArg ENNReal.toReal hmul
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hpos.le,
          ENNReal.toReal_ofReal (hp₁.nonneg x)] at hto
        exact eq_div_of_mul_eq hpos.ne' hto
      have hfun_meas : Measurable (fun x : ObsSpace d ↦
          ENNReal.ofReal (InformationTheory.klFun (p₁ x / T w s x))) :=
        (InformationTheory.measurable_klFun.comp
          (hp₁.1.div (hT.isProbDensity hw s).1)).ennreal_ofReal
      change InformationTheory.klDiv ν₁ Q = klInt s
      rw [InformationTheory.klDiv_eq_lintegral_klFun_of_ac hac,
        lintegral_congr_ae (hrn.mono fun x hx ↦ by rw [hx]),
        lintegral_densityMeasure (hT.isProbDensity hw s).1 hfun_meas]
    · exact InformationTheory.klDiv_of_not_ac fun hac ↦ hs ((hA_iff s).mpr hac)
  rw [heq_ite]; exact hklInt_meas.piecewise hA_meas measurable_const

/-- Integrability and `c_kl` expectation bound on `klFunStd (nwlaIncrement p₁ T w (w + 1))`. -/
theorem klFunStd_nwlaIncrement_integrable_and_le [SigmaFinite μ] {p₁ : ObsSpace d → ℝ}
    (hp₁ : IsProbDensity μ p₁) {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ}
    (hT : IsLOODensityEstimator μ T) {w : ℕ} (hw : 1 ≤ w) {c_kl : ℝ} (hc_kl : 0 ≤ c_kl)
    (hkl_le : klLoss μ p₁ T w (w + 1) ≤ ENNReal.ofReal c_kl) :
    Integrable (fun ω ↦ klFunStd (nwlaIncrement p₁ T w (w + 1) ω)) (iidSeqMeasure μ p₁) ∧
    ∫ ω, klFunStd (nwlaIncrement p₁ T w (w + 1) ω) ∂iidSeqMeasure μ p₁ ≤ c_kl := by
  let P₁ := iidSeqMeasure μ p₁; let ν₁ := densityMeasure μ p₁
  let _ := hp₁.isProbabilityMeasure_iidSeqMeasure; let _ := hp₁.isProbabilityMeasure_densityMeasure
  let W : TrajSpace d → (Fin w → ObsSpace d) := fun ω j ↦ seqObs d (w + 1 - w + j.1) ω
  have hW_meas : Measurable W := Measurable.of_eval fun j ↦ measurable_seqObs d (w + 1 - w + j.1)
  have hmap : P₁.map (fun ω ↦ (W ω, seqObs d (w + 1) ω)) = (P₁.map W).prod ν₁ := by
    rw [IndepFun.map_prod_eq_prod_map_map hW_meas.aemeasurable
        (measurable_seqObs d (w + 1)).aemeasurable
        (indepFun_windowTuple_seqObs_iidSeqMeasure hp₁ (Nat.lt_succ_self w)),
      map_seqObs_iidSeqMeasure hp₁ (w + 1)]
  let F_g : (Fin w → ObsSpace d) × ObsSpace d → ℝ≥0∞ := fun z ↦
    ENNReal.ofReal (klFunStd (Real.log (T w z.1 z.2 / p₁ z.2)))
  have hFg_meas : Measurable F_g :=
    (measurable_klFunStd.comp (Real.measurable_log.comp
      ((hT.measurable_uncurry hw).div (hp₁.measurable.comp measurable_snd)))).ennreal_ofReal
  have hinner_le (s : Fin w → ObsSpace d) :
      ∫⁻ x, F_g (s, x) ∂ν₁ ≤ densityKLDiv μ p₁ (T w s) := by
    by_cases hfin : densityKLDiv μ p₁ (T w s) = ⊤
    · rw [hfin]; exact le_top
    · let q := T w s; have hq := hT.isProbDensity hw s
      have hac := absolutelyContinuous_of_densityKLDiv_ne_top hfin
      have hpt (x) : 0 ≤ p₁ x * (q x / p₁ x) ∧ p₁ x * (q x / p₁ x) ≤ q x := by
        by_cases h0 : p₁ x = 0
        · rw [h0, zero_mul]; exact ⟨le_rfl, hq.nonneg x⟩
        · rw [mul_div_cancel₀ _ h0]; exact ⟨hq.nonneg x, le_rfl⟩
      have hq_div : Integrable (fun x ↦ q x / p₁ x) ν₁ := (integrable_densityMeasure_iff
        hp₁).mpr (hq.integrable.mono' (hp₁.measurable.smul
          (hq.measurable.div hp₁.measurable)).aestronglyMeasurable (Eventually.of_forall fun x ↦ by
          rw [smul_eq_mul, Real.norm_of_nonneg (hpt x).1]; exact (hpt x).2))
      have hsub1_int : Integrable (fun x ↦ q x / p₁ x - 1) ν₁ := hq_div.sub (integrable_const 1)
      have hsub1_le : ∫ x, (q x / p₁ x - 1) ∂ν₁ ≤ 0 := by
        rw [integral_sub hq_div (integrable_const 1), integral_const, probReal_univ, smul_eq_mul,
          mul_one, integral_densityMeasure hp₁]
        linarith [integral_mono ((integrable_densityMeasure_iff hp₁).mp hq_div) hq.integrable
          fun x ↦ (hpt x).2, hq.integral_eq_one]
      obtain ⟨hlog_int, hlog_eq⟩ := toReal_densityKLDiv_eq_integral hp₁ hq hfin
      have hae_eq : (fun x ↦ (q x / p₁ x - 1) + Real.log (p₁ x / q x)) =ᵐ[ν₁]
          fun x ↦ klFunStd (Real.log (q x / p₁ x)) := by
        filter_upwards [ae_pos_of_isProbDensity hp₁, hac.ae_le (ae_pos_of_isProbDensity hq)] with
          x hp1 hqx
        rw [klFunStd_def, Real.exp_log (div_pos hqx hp1), ← inv_div (q x) (p₁ x), Real.log_inv]
        ring
      have hg_int : Integrable (fun x ↦ klFunStd (Real.log (q x / p₁ x))) ν₁ :=
        (hsub1_int.add hlog_int).congr hae_eq
      have hg_exp : ∫ x, klFunStd (Real.log (q x / p₁ x)) ∂ν₁ ≤ (densityKLDiv μ p₁ q).toReal := by
        rw [← integral_congr_ae hae_eq, integral_add hsub1_int hlog_int, ← hlog_eq]; linarith
      calc ∫⁻ x, F_g (s, x) ∂ν₁
          = ENNReal.ofReal (∫ x, klFunStd (Real.log (q x / p₁ x)) ∂ν₁) :=
            (ofReal_integral_eq_lintegral_ofReal hg_int (Eventually.of_forall fun _ ↦
              klFunStd_nonneg _)).symm
        _ ≤ ENNReal.ofReal (densityKLDiv μ p₁ q).toReal := ENNReal.ofReal_le_ofReal hg_exp
        _ = densityKLDiv μ p₁ q := ENNReal.ofReal_toReal hfin
  have hlin_le : ∫⁻ ω, ENNReal.ofReal (klFunStd (nwlaIncrement p₁ T w (w + 1) ω)) ∂P₁ ≤
      ENNReal.ofReal c_kl := by
    have hkl_eq : ∫⁻ ω, densityKLDiv μ p₁ (T w (W ω)) ∂P₁ = klLoss μ p₁ T w (w + 1) := by
      rw [klLoss_def]
      refine lintegral_congr fun ω ↦ congrArg (densityKLDiv μ p₁) ?_
      ext x; rw [windowEstimate_apply]
    calc ∫⁻ ω, ENNReal.ofReal (klFunStd (nwlaIncrement p₁ T w (w + 1) ω)) ∂P₁
        = ∫⁻ z, F_g z ∂((P₁.map W).prod ν₁) := by
          rw [← hmap, lintegral_map hFg_meas (hW_meas.prodMk (measurable_seqObs d (w + 1)))]
          rfl
      _ = ∫⁻ s, (∫⁻ x, F_g (s, x) ∂ν₁) ∂(P₁.map W) := lintegral_prod F_g hFg_meas.aemeasurable
      _ ≤ ∫⁻ s, densityKLDiv μ p₁ (T w s) ∂(P₁.map W) := lintegral_mono hinner_le
      _ = klLoss μ p₁ T w (w + 1) := by
          rw [lintegral_map (measurable_densityKLDiv_sample hp₁ hT hw) hW_meas, hkl_eq]
      _ ≤ ENNReal.ofReal c_kl := hkl_le
  have hg_m := measurable_klFunStd.comp (measurable_nwlaIncrement_self hp₁.measurable hT
    (n := w + 1) hw)
  have hg_int : Integrable (fun ω ↦ klFunStd (nwlaIncrement p₁ T w (w + 1) ω)) P₁ :=
    ⟨hg_m.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦
      klFunStd_nonneg _)).mpr (hlin_le.trans_lt ENNReal.ofReal_lt_top)⟩
  exact ⟨hg_int, (ENNReal.ofReal_le_ofReal_iff hc_kl).mp (by
    rwa [ofReal_integral_eq_lintegral_ofReal hg_int (Eventually.of_forall fun _ ↦
      klFunStd_nonneg _)])⟩

/-- Exponential moment `E[exp (L τ_u)] ≤ E[τ_u]` and logarithmic truncation bound
`E[max (L τ_u) 0] ≤ 2 log (E[τ_u] + 2) + 1` for the stopped estimator log-ratio. -/
theorem exp_stopped_logRatio_lintegral_le [SigmaFinite μ] {p₀ p₁ : ObsSpace d → ℝ}
    (hp₀ : Measurable p₀) (hp₁ : IsProbDensity μ p₁)
    {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ} (hT : IsLOODensityEstimator μ T)
    {w : ℕ} (hw : 1 ≤ w) (hdrift : 0 < nwlaMeanDrift μ p₀ p₁ T w)
    (hint : Integrable (nwlaIncrement p₀ T w (w + 1)) (iidSeqMeasure μ p₁))
    {c_kl : ℝ} (_hc_kl : 0 ≤ c_kl)
    (hkl_le : klLoss μ p₁ T w (w + 1) ≤ ENNReal.ofReal c_kl) (b : ℝ) :
    let P₁ := iidSeqMeasure μ p₁
    let τ_u := nwlaUnreflectedStoppingTime p₀ T w b
    let y := (∫⁻ ω, ENat.toENNReal (τ_u ω) ∂P₁).toReal
    Integrable (fun ω ↦ Real.exp (nwlaIncrement p₁ T w (τ_u ω).untopA ω)) P₁ ∧
    ∫ ω, Real.exp (nwlaIncrement p₁ T w (τ_u ω).untopA ω) ∂P₁ ≤ y ∧
    ∫ ω, max (nwlaIncrement p₁ T w (τ_u ω).untopA ω) 0 ∂P₁ ≤ 2 * Real.log (y + 2) + 1 := by
  let P₁ := iidSeqMeasure μ p₁; let ν₁ := densityMeasure μ p₁
  let _ := hp₁.isProbabilityMeasure_iidSeqMeasure; let _ := hp₁.isProbabilityMeasure_densityMeasure
  let τ_u := nwlaUnreflectedStoppingTime p₀ T w b; let σ := fun ω ↦ (τ_u ω).untopA
  let L := nwlaIncrement p₁ T w; let y := (∫⁻ ω, ENat.toENNReal (τ_u ω) ∂P₁).toReal
  have hτ_st := isStoppingTime_nwlaUnreflectedStoppingTime hp₀ hT hw b
  have hτ_int := lintegral_nwlaUnreflectedStoppingTime_ne_top hp₀ hp₁ hT hw hdrift hint b
  have hae_fin := hτ_st.ae_ne_top_of_lintegral_toENNReal_ne_top hτ_int
  have hL_m (n : ℕ) := measurable_nwlaIncrement_self hp₁.measurable hT (n := n) hw
  have hkl_sample_ae : ∀ᵐ s ∂(P₁.map (fun ω (j : Fin w) ↦ seqObs d (w + 1 - w + j.1) ω)),
      densityKLDiv μ p₁ (T w s) < ⊤ := by
    let W : TrajSpace d → (Fin w → ObsSpace d) := fun ω j ↦ seqObs d (w + 1 - w + j.1) ω
    have hW_m : Measurable W := Measurable.of_eval fun j ↦ measurable_seqObs d (w + 1 - w + j.1)
    have hkl_eq : ∫⁻ ω, densityKLDiv μ p₁ (T w (W ω)) ∂P₁ = klLoss μ p₁ T w (w + 1) := by
      rw [klLoss_def]
      refine lintegral_congr fun ω ↦ congrArg (densityKLDiv μ p₁) ?_
      ext x; rw [windowEstimate_apply]
    have hlin : ∫⁻ s, densityKLDiv μ p₁ (T w s) ∂(P₁.map W) < ⊤ := by
      rw [lintegral_map (measurable_densityKLDiv_sample hp₁ hT hw) hW_m, hkl_eq]
      exact hkl_le.trans_lt ENNReal.ofReal_lt_top
    exact ae_lt_top (measurable_densityKLDiv_sample hp₁ hT hw) hlin.ne
  have hm_bound (m : ℕ) :
      ∫⁻ ω in {ω | τ_u ω = (m : WithTop ℕ)}, ENNReal.ofReal (Real.exp (L m ω)) ∂P₁ ≤
        if w < m then P₁ {ω | ((m : ℕ) : WithTop ℕ) ≤ τ_u ω} else 0 := by
    by_cases hmw : m ≤ w
    · have hemp : {ω : TrajSpace d | τ_u ω = (m : WithTop ℕ)} = ∅ :=
        Set.eq_empty_of_forall_notMem fun ω (hω : τ_u ω = m) ↦ by
          obtain ⟨j, _, hwj, _⟩ := nwlaUnreflectedStoppingTime_le_iff.mp hω.le; omega
      rw [hemp, setLIntegral_empty, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hmw)]
    · have hwm : w < m := not_le.mp hmw
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hwm h]
      let A_m : Set (TrajSpace d) := {ω | ((m : ℕ) : WithTop ℕ) ≤ τ_u ω}
      have hA_filt : MeasurableSet[obsFiltration d (m - 1)] A_m := by
        have heq : A_m = {ω | τ_u ω ≤ ((m - 1 : ℕ) : WithTop ℕ)}ᶜ := by
          ext ω; simp only [A_m, mem_compl_iff, mem_ofPred_eq, not_le]
          cases τ_u ω with
          | top => simp
          | coe k =>
            change WithTop.some m ≤ WithTop.some k ↔ WithTop.some (m - 1) < WithTop.some k
            simp only [WithTop.coe_le_coe, WithTop.coe_lt_coe]; omega
        rw [heq]; exact (hτ_st (m - 1)).compl
      have hsub : {ω : TrajSpace d | τ_u ω = (m : WithTop ℕ)} ⊆ A_m := fun ω hω ↦ hω.symm.le
      let π : TrajSpace d → (Fin (m - 1) → ObsSpace d) := fun ω i ↦ ω i.1
      have hπ_m : Measurable π := Measurable.of_eval fun i ↦ measurable_pi_apply i.1
      obtain ⟨S, hS_m, hA_eq⟩ := (obsFiltration_eq_comap_finPi' d (m - 1) ▸ hA_filt :
        MeasurableSet[MeasurableSpace.comap π inferInstance] A_m)
      let W_m : (Fin (m - 1) → ObsSpace d) → (Fin w → ObsSpace d) :=
        fun u j ↦ u ⟨m - 1 - w + j.1, by omega⟩
      have hWm_m : Measurable W_m := Measurable.of_eval fun j ↦ measurable_pi_apply _
      let ψ : (Fin (m - 1) → ObsSpace d) × ObsSpace d → ℝ≥0∞ := fun z ↦
        ENNReal.ofReal (Real.exp (Real.log (T w (W_m z.1) z.2 / p₁ z.2)))
      have hψ_m : Measurable ψ :=
        (Real.continuous_exp.measurable.comp (Real.measurable_log.comp
          (((hT.measurable_uncurry hw).comp
            ((hWm_m.comp measurable_fst).prodMk measurable_snd)).div
            (hp₁.measurable.comp measurable_snd)))).ennreal_ofReal
      have hL_eq (ω : TrajSpace d) :
          ENNReal.ofReal (Real.exp (L m ω)) = ψ (π ω, ω (m - 1)) := by
        have hobs : seqObs d m ω = ω (m - 1) := rfl
        have hwin : (fun j : Fin w ↦ seqObs d (m - w + j.1) ω) = W_m (π ω) :=
          funext fun j ↦ by dsimp only [W_m, π]; rw [seqObs_def]; congr 1; omega
        dsimp only [ψ, L]; rw [nwlaIncrement_apply, windowEstimate_apply, hobs, hwin]
      have hmap_W : (P₁.map π).map W_m =
          P₁.map (fun ω (j : Fin w) ↦ seqObs d (w + 1 - w + j.1) ω) := by
        have hcomp : W_m ∘ π =
            (fun ω (j : Fin w) ↦ seqObs d (w + 1 - w + j.1) ω) ∘ seqShift (m - w - 1) :=
          funext fun ω ↦ funext fun j ↦ by
            have hj : j.1 < w := j.2
            have hm1 : w < m := hwm
            dsimp only [W_m, π, Function.comp_apply, seqObs_def, seqShift_apply]
            congr 1; omega
        rw [Measure.map_map hWm_m hπ_m, hcomp,
          ← Measure.map_map (Measurable.of_eval fun j : Fin w ↦
            measurable_seqObs d (w + 1 - w + j.1)) (measurable_seqShift (m - w - 1)),
          map_seqShift_iidSeqMeasure hp₁ (m - w - 1)]
      have hfin_u : ∀ᵐ u ∂(P₁.map π), densityKLDiv μ p₁ (T w (W_m u)) < ⊤ := by
        rw [← ae_map_iff hWm_m.aemeasurable (measurableSet_lt (measurable_densityKLDiv_sample
          hp₁ hT hw) measurable_const), hmap_W]
        exact hkl_sample_ae
      have hinner (u : Fin (m - 1) → ObsSpace d)
          (hu : densityKLDiv μ p₁ (T w (W_m u)) < ⊤) : ∫⁻ x, ψ (u, x) ∂ν₁ ≤ 1 := by
        let q := T w (W_m u); have hq := hT.isProbDensity hw (W_m u)
        have hac := absolutelyContinuous_of_densityKLDiv_ne_top hu.ne
        have hae : (fun x ↦ ψ (u, x)) =ᵐ[ν₁] fun x ↦ ENNReal.ofReal (q x / p₁ x) := by
          filter_upwards [ae_pos_of_isProbDensity hp₁, hac.ae_le (ae_pos_of_isProbDensity hq)]
            with x hp1 hqx
          dsimp only [ψ, q]; rw [Real.exp_log (div_pos hqx hp1)]
        have hm_q : Measurable (fun x : ObsSpace d ↦ ENNReal.ofReal (q x / p₁ x)) :=
          (hq.measurable.div hp₁.measurable).ennreal_ofReal
        rw [lintegral_congr_ae hae, lintegral_densityMeasure hp₁.measurable hm_q]
        calc ∫⁻ x, ENNReal.ofReal (p₁ x) * ENNReal.ofReal (q x / p₁ x) ∂μ
            ≤ ∫⁻ x, ENNReal.ofReal (q x) ∂μ := lintegral_mono fun x ↦ by
              rcases le_or_gt (p₁ x) 0 with hp | hp
              · simp [ENNReal.ofReal_eq_zero.mpr hp]
              · rw [← ENNReal.ofReal_mul hp.le]
                exact (congrArg ENNReal.ofReal (mul_div_cancel₀ _ hp.ne')).le
          _ = 1 := by rw [← ofReal_integral_eq_lintegral_ofReal hq.integrable
              (Eventually.of_forall hq.nonneg), hq.integral_eq_one, ENNReal.ofReal_one]
      have hpre : (fun ω : TrajSpace d ↦ (π ω, ω (m - 1))) ⁻¹' (S ×ˢ Set.univ) = A_m := by
        rw [← hA_eq]; ext ω; simp [π]
      calc ∫⁻ ω in {ω | τ_u ω = (m : WithTop ℕ)}, ENNReal.ofReal (Real.exp (L m ω)) ∂P₁
          ≤ ∫⁻ ω in A_m, ENNReal.ofReal (Real.exp (L m ω)) ∂P₁ := lintegral_mono_set hsub
        _ = ∫⁻ ω in A_m, ψ (π ω, ω (m - 1)) ∂P₁ :=
            setLIntegral_congr_fun ((obsFiltration d).le (m - 1) _ hA_filt) fun ω _ ↦ hL_eq ω
        _ = ∫⁻ z in S ×ˢ Set.univ, ψ z ∂((P₁.map π).prod ν₁) := by
            rw [← map_prefix_prod_eval_iidSeqMeasure' hp₁ (m - 1), ← hpre,
              ← setLIntegral_map (hS_m.prod MeasurableSet.univ) hψ_m
                (hπ_m.prodMk (measurable_pi_apply (m - 1)))]
        _ = ∫⁻ u in S, (∫⁻ x, ψ (u, x) ∂ν₁) ∂(P₁.map π) := by
            rw [← Measure.prod_restrict, Measure.restrict_univ, lintegral_prod _ hψ_m.aemeasurable]
        _ ≤ ∫⁻ _ in S, (1 : ℝ≥0∞) ∂(P₁.map π) :=
            setLIntegral_mono_ae' hS_m (hfin_u.mono fun u hu _ ↦ hinner u hu)
        _ = P₁ A_m := by
            rw [setLIntegral_const, one_mul, Measure.map_apply hπ_m hS_m, ← hA_eq]
  have hpart : (fun ω ↦ ENNReal.ofReal (Real.exp (L (σ ω) ω))) =ᵐ[P₁]
      fun ω ↦ ∑' m : ℕ, ({ω' | τ_u ω' = (m : WithTop ℕ)}).indicator
        (fun ω' ↦ ENNReal.ofReal (Real.exp (L m ω'))) ω :=
    hae_fin.mono fun ω hω ↦ by
      obtain ⟨m₀, hm₀⟩ := WithTop.ne_top_iff_exists.mp hω
      have hσ : σ ω = m₀ := by dsimp only [σ, τ_u]; rw [← hm₀]; rfl
      have hterm (m : ℕ) : ({ω' | τ_u ω' = (m : WithTop ℕ)}).indicator
          (fun ω' ↦ ENNReal.ofReal (Real.exp (L m ω'))) ω =
          if m = m₀ then ENNReal.ofReal (Real.exp (L m₀ ω)) else 0 := by
        by_cases hm : m = m₀
        · subst hm
          rw [Set.indicator_of_mem (hm₀.symm : τ_u ω = (m : WithTop ℕ)),
            ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        · rw [Set.indicator_of_notMem (fun (h : τ_u ω = (m : WithTop ℕ)) ↦
            hm (Nat.cast_injective (h.symm.trans hm₀.symm))),
            ite_eq_right_iff.mpr fun h ↦ absurd h hm]
      simp_rw [hterm, tsum_ite_eq, hσ]
  have hind_m (m : ℕ) : Measurable (({ω' : TrajSpace d | τ_u ω' = (m : WithTop ℕ)}).indicator
      (fun ω' ↦ ENNReal.ofReal (Real.exp (L m ω')))) :=
    ((Real.continuous_exp.measurable.comp (hL_m m)).ennreal_ofReal).indicator
      (hτ_st.measurable' (measurableSet_singleton _))
  have htsum_τ := lintegral_toENNReal_eq_tsum (P := P₁) hτ_st.measurable'
  have htail_le :
      (∑' m : ℕ, if w < m then P₁ {ω | ((m : ℕ) : WithTop ℕ) ≤ τ_u ω} else 0) ≤
        ∑' j : ℕ, P₁ {ω | ((j + 1 : ℕ) : WithTop ℕ) ≤ τ_u ω} := by
    let f : ℕ → ℝ≥0∞ := fun m ↦ if w < m then P₁ {ω | ((m : ℕ) : WithTop ℕ) ≤ τ_u ω} else 0
    have hsplit : ∑' m : ℕ, f m = f 0 + ∑' j : ℕ, f (j + 1) :=
      tsum_eq_zero_add' CompleteLattice.summable
    have hf0 : f 0 = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_lt_zero w)
    rw [show (∑' m : ℕ, if w < m then P₁ {ω | ((m : ℕ) : WithTop ℕ) ≤ τ_u ω} else 0) =
        ∑' m : ℕ, f m from rfl, hsplit, hf0, zero_add]
    refine tsum_le_tsum fun j ↦ ?_
    dsimp only [f]; split_ifs
    · exact le_rfl
    · exact zero_le
  have hlin_le : ∫⁻ ω, ENNReal.ofReal (Real.exp (L (σ ω) ω)) ∂P₁ ≤ ENNReal.ofReal y := by
    calc ∫⁻ ω, ENNReal.ofReal (Real.exp (L (σ ω) ω)) ∂P₁
        = ∑' m : ℕ, ∫⁻ ω in {ω | τ_u ω = (m : WithTop ℕ)},
            ENNReal.ofReal (Real.exp (L m ω)) ∂P₁ := by
          rw [lintegral_congr_ae hpart, lintegral_tsum fun m ↦ (hind_m m).aemeasurable]
          exact tsum_congr fun m ↦
            lintegral_indicator (hτ_st.measurable' (measurableSet_singleton _)) _
      _ ≤ ∑' m : ℕ, (if w < m then P₁ {ω | ((m : ℕ) : WithTop ℕ) ≤ τ_u ω} else 0) :=
          tsum_le_tsum hm_bound
      _ ≤ ∑' j : ℕ, P₁ {ω | ((j + 1 : ℕ) : WithTop ℕ) ≤ τ_u ω} := htail_le
      _ = ENNReal.ofReal y := by rw [← htsum_τ, ENNReal.ofReal_toReal hτ_int]
  have hexp_m : Measurable (fun ω ↦ Real.exp (L (σ ω) ω)) :=
    Real.continuous_exp.measurable.comp (measurable_nat_stopped hL_m hτ_st.measurable')
  have hexp_int : Integrable (fun ω ↦ Real.exp (L (σ ω) ω)) P₁ :=
    ⟨hexp_m.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦
      Real.exp_nonneg _)).mpr (hlin_le.trans_lt ENNReal.ofReal_lt_top)⟩
  have hexp_le : ∫ ω, Real.exp (L (σ ω) ω) ∂P₁ ≤ y := (ENNReal.ofReal_le_ofReal_iff
    ENNReal.toReal_nonneg).mp (by rwa [ofReal_integral_eq_lintegral_ofReal hexp_int
      (Eventually.of_forall fun _ ↦ Real.exp_nonneg _)])
  have hpos_m : Measurable (fun ω ↦ max (L (σ ω) ω) 0) :=
    (measurable_nat_stopped hL_m hτ_st.measurable').max measurable_const
  let K₀ : ℝ := 2 * Real.log (y + 2)
  have hy2 :
      2 ≤ y + 2 := by
    linarith [ENNReal.toReal_nonneg (a := ∫⁻ ω, ENat.toENNReal (τ_u ω) ∂P₁)]
  have hK₀_nn : 0 ≤ K₀ := mul_nonneg zero_le_two (Real.log_nonneg (by linarith))
  have hpt_max (ω : TrajSpace d) : max (L (σ ω) ω) 0 ≤ K₀ + Real.exp (-K₀) * Real.exp (L (σ ω) ω) :=
    max_le (by have h := Real.add_one_le_exp (L (σ ω) ω - K₀)
               rw [Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg, mul_comm] at h; linarith)
      (add_nonneg hK₀_nn (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)))
  have hpos_int : Integrable (fun ω ↦ max (L (σ ω) ω) 0) P₁ :=
    ((integrable_const K₀).add (hexp_int.const_mul (Real.exp (-K₀)))).mono'
      hpos_m.aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (le_max_right _ _)]; exact hpt_max ω)
  have hK₀_exp : Real.exp (-K₀) * y ≤ 1 := by
    have hlog : Real.exp (-K₀) = ((y + 2) ^ 2)⁻¹ := by
      rw [show -K₀ = -(2 * Real.log (y + 2)) from rfl, Real.exp_neg,
        show (2 : ℝ) * Real.log (y + 2) = ((2 : ℕ) : ℝ) * Real.log (y + 2) by norm_num,
        ← Real.log_pow (y + 2) 2, Real.exp_log (by positivity)]
    rw [hlog, inv_mul_le_one₀ (by positivity)]
    nlinarith [ENNReal.toReal_nonneg (a := ∫⁻ ω, ENat.toENNReal (τ_u ω) ∂P₁)]
  refine ⟨hexp_int, hexp_le, ?_⟩
  calc ∫ ω, max (L (σ ω) ω) 0 ∂P₁
      ≤ ∫ ω, (K₀ + Real.exp (-K₀) * Real.exp (L (σ ω) ω)) ∂P₁ :=
        integral_mono hpos_int ((integrable_const K₀).add (hexp_int.const_mul _)) hpt_max
    _ = K₀ + Real.exp (-K₀) * ∫ ω, Real.exp (L (σ ω) ω) ∂P₁ := by
        rw [integral_add (integrable_const K₀) (hexp_int.const_mul _), integral_const,
          probReal_univ, smul_eq_mul, one_mul, integral_const_mul]
    _ ≤ K₀ + Real.exp (-K₀) * y := add_le_add_right (mul_le_mul_of_nonneg_left hexp_le
        (Real.exp_nonneg _)) K₀
    _ ≤ K₀ + 1 := add_le_add_right hK₀_exp K₀

end Papers.arxiv_2311_15128

end
