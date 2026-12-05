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

public import Papers.arxiv_2311_15128.NWLAOvershoot
public import Papers.arxiv_2311_15128.NWLADelayHelpers
public import Papers.arxiv_2311_15128.NWLARateCounterexample
public import Papers.arxiv_2311_15128.KDEWindowRate
public import Papers.arxiv_2311_15128.MISERisks
public import Papers.arxiv_2311_15128.ClassicalBenchmarks

import PaperLib.Statistics.Sequential.WaldIdentity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.SpecialFunctions.Sqrt

/-!
# NWLA-CuSum Delay Upper Bound, Asymptotic Optimality, and Optimal Window Rates

Formalization under standard Lean axioms of repaired Lemma IV.5 (`nwla_delay_upper_bound`),
sharp `O(1)` renewal overshoot bound (`NWLAOvershoot.nwla_delay_o1_overshoot_bound`), Theorem IV.1
(`nwla_asymptotic_optimality_and_rate`) for arbitrary `β₁ > 0` without `hpos₀`, joint non-vacuity
witness (`exists_nwla_asymptotic_optimality_witness`), Remark IV.1 (`nwlaRate`, `nwlaRate_lt_half`,
`isGreatest_nwlaRate_Ioo`, `nwlaRate_eq_optimal_iff`), and Example IV.1 / Corollary II.1.1
(`kde_nwlaRate_optimal_eq`, `nwla_kde_polySupportBounds_optimality`) from Liang and Veeravalli
(2024). Source: `main.tex` (lines 806–869, 1497–1572). Errata:
see `README.md#formalization-notes`, `NWLACounterexamples.lean`, and
`NWLARateCounterexample.lean`.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2311_15128

local notation "ObsSpace " d:arg => EuclideanSpace ℝ (Fin d)
local notation "TrajSpace " d:arg => ℕ → EuclideanSpace ℝ (Fin d)
variable {d : ℕ} {μ : Measure (ObsSpace d)}

/-! ### 1. Repaired Lemma IV.5 (`nwla_delay_upper_bound`) -/

/-- **Repaired Lemma IV.5**: finite-sample upper bound on `WADD(τ̄(b))`
via `E₁[τ_u(b)]`, with `A = max b 0 + (w + 1) * I` and `B = √M₂ + √c_w`, under positive mean drift
`Î > 0`, window log-ratio second moment `c_w`, and true LLR second moment `M₂`. -/
theorem nwla_delay_upper_bound [SigmaFinite μ] {p₀ p₁ : ObsSpace d → ℝ}
    (hp₀ : IsProbDensity μ p₀) (hp₁ : IsProbDensity μ p₁) (hI_fin : densityKLDiv μ p₁ p₀ ≠ ⊤)
    {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ} (hT : IsLOODensityEstimator μ T)
    {w : ℕ} (hw : 1 ≤ w) (hdrift : 0 < nwlaMeanDrift μ p₀ p₁ T w)
    (hpos_w : ∀ᵐ ω ∂iidSeqMeasure μ p₁, 0 < windowEstimate T w (w + 1) ω (seqObs d (w + 1) ω))
    {c_w : ℝ} (hcw_nn : 0 ≤ c_w)
    (hmom_L2 : ∫⁻ ω, ENNReal.ofReal ((Real.log (p₁ (seqObs d (w + 1) ω) /
      windowEstimate T w (w + 1) ω (seqObs d (w + 1) ω))) ^ 2) ∂iidSeqMeasure μ p₁ ≤
      ENNReal.ofReal c_w) {M₂ : ℝ} (hM2_nn : 0 ≤ M₂)
    (hM2_int : Integrable (fun x ↦ (Real.log (p₁ x / p₀ x)) ^ 2) (densityMeasure μ p₁))
    (hM2_le : ∫ x, (Real.log (p₁ x / p₀ x)) ^ 2 ∂densityMeasure μ p₁ ≤ M₂) (b : ℝ) :
    let I := (densityKLDiv μ p₁ p₀).toReal; let Ihat := nwlaMeanDrift μ p₀ p₁ T w
    let A := max b 0 + ((w + 1 : ℕ) : ℝ) * I; let B := Real.sqrt M₂ + Real.sqrt c_w
    ∫⁻ ω, ENat.toENNReal (nwlaStoppingTime p₀ T w b ω) ∂iidSeqMeasure μ p₁ ≤
      ∫⁻ ω, ENat.toENNReal (nwlaUnreflectedStoppingTime p₀ T w b ω) ∂iidSeqMeasure μ p₁ ∧
    ∫⁻ ω, ENat.toENNReal (nwlaUnreflectedStoppingTime p₀ T w b ω) ∂iidSeqMeasure μ p₁ ≤
      ENNReal.ofReal (A / Ihat + B * Real.sqrt (A / Ihat ^ 3) + B ^ 2 / Ihat ^ 2) ∧
    wadd μ p₀ p₁ (nwlaStoppingTime p₀ T w b) ≤
      ENNReal.ofReal (A / Ihat + B * Real.sqrt (A / Ihat ^ 3) + B ^ 2 / Ihat ^ 2) := by
  let P₁ := iidSeqMeasure μ p₁; let _ := hp₁.isProbabilityMeasure_iidSeqMeasure
  let τ := nwlaStoppingTime p₀ T w b; let τ_u := nwlaUnreflectedStoppingTime p₀ T w b
  let σ : TrajSpace d → ℕ := fun ω ↦ (τ_u ω).untopA
  let I := (densityKLDiv μ p₁ p₀).toReal; let Ihat := nwlaMeanDrift μ p₀ p₁ T w
  let A := max b 0 + ((w + 1 : ℕ) : ℝ) * I; let B := Real.sqrt M₂ + Real.sqrt c_w
  let L := nwlaIncrement p₁ T w; let φ₁ : ObsSpace d → ℝ := fun x ↦ Real.log (p₁ x / p₀ x)
  let Z : ℕ → TrajSpace d → ℝ := fun n ω ↦ φ₁ (seqObs d n ω)
  let ZS : TrajSpace d → ℝ := fun ω ↦ ∑ k ∈ Finset.range (w + 1), Z (σ ω + (k + 1)) ω
  let LS : TrajSpace d → ℝ := fun ω ↦ ∑ k ∈ Finset.range (w + 1), L (σ ω + (k + 1)) ω
  have hφ₁_m := Real.measurable_log.comp (hp₁.measurable.div hp₀.measurable)
  have hZ_m (n : ℕ) := hφ₁_m.comp (measurable_seqObs d n)
  have hL_m (n : ℕ) := measurable_nwlaIncrement_self hp₁.measurable hT (n := n) hw
  obtain ⟨hL_sq_int, hL_sq_le, hL_int⟩ := integrable_sq_and_self_of_lintegral_ofReal_le (P := P₁)
    (hL_m (w + 1)) hcw_nn (by simp_rw [nwlaIncrement_self_sq_eq]; exact hmom_L2)
  obtain ⟨hZ₂_int_0, hZ₂_exp_0, hZ_seq_int⟩ := log_div_seq_props hp₀.measurable hp₁ hM2_int
  have hZ₁_exp_0 : ∫ ω : TrajSpace d, φ₁ (ω 0) ∂P₁ = I := by
    dsimp [I, φ₁]; rw [(toReal_densityKLDiv_eq_integral hp₁ hp₀ hI_fin).2,
      ← map_eval_iidSeqMeasure hp₁ 0,
      integral_map (measurable_pi_apply 0).aemeasurable hφ₁_m.aestronglyMeasurable]
  have hint_Zhat := ((hZ_seq_int (w + 1)).add hL_int).congr
    (ae_nwlaIncrement_eq_add hp₀ hp₁ hI_fin hT hw hpos_w (Nat.lt_succ_self w)).symm
  have hτ_st := isStoppingTime_nwlaUnreflectedStoppingTime hp₀.measurable hT hw b
  have hτ_int := lintegral_nwlaUnreflectedStoppingTime_ne_top hp₀.measurable hp₁ hT hw hdrift
    hint_Zhat b
  have hae_fin := hτ_st.ae_ne_top_of_lintegral_toENNReal_ne_top hτ_int
  let y : ℝ := (∫⁻ ω, ENat.toENNReal (τ_u ω) ∂P₁).toReal
  have hy_nn : 0 ≤ y := ENNReal.toReal_nonneg
  obtain ⟨hU_int, hU_wald⟩ := integral_nwlaUnreflectedWalk_add_succ_eq hp₀.measurable hp₁ hT hw
    hdrift hint_Zhat b
  obtain ⟨hL_lt_int, hL_lt_eq⟩ := integrable_sum_sq_logRatio_lt hp₀.measurable hp₁ hT hw hdrift
    hint_Zhat hL_sq_int b
  obtain ⟨hL_tau_int, hL_tau_exp⟩ := integral_le_sqrt_of_sq_le_dom (B := c_w * y)
    (measurable_nat_stopped hL_m hτ_st.measurable') hL_lt_int (hae_fin.mono fun ω hω ↦ by
      have hwm : w + 1 ≤ σ ω := nwlaUnreflectedStoppingTime_untopA_ge hω
      change (L (σ ω) ω) ^ 2 ≤ ∑ i ∈ Finset.range (σ ω), (L (w + 1 + i) ω) ^ 2
      rw [show σ ω = w + 1 + (σ ω - (w + 1)) by omega]
      exact Finset.single_le_sum (f := fun i ↦ (L (w + 1 + i) ω) ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_range.mpr (by omega)))
    (by rw [hL_lt_eq]; exact mul_le_mul_of_nonneg_right hL_sq_le hy_nn)
  obtain ⟨hZ₂_tau_int, hZ₂_tau_eq⟩ :=
    partialSum_seqShift_props hp₁ (hφ₁_m.pow_const 2) hZ₂_int_0 hτ_st hτ_int
  obtain ⟨hZ_tau_int, hZ_tau_exp⟩ := integral_le_sqrt_of_sq_le_dom (B := M₂ * y)
    (measurable_nat_stopped hZ_m hτ_st.measurable') hZ₂_tau_int (hae_fin.mono fun ω hω ↦ by
      have hwm : w + 1 ≤ σ ω := nwlaUnreflectedStoppingTime_untopA_ge hω
      change (Z (σ ω) ω) ^ 2 ≤ ∑ k ∈ Finset.range (σ ω), (φ₁ (ω k)) ^ 2
      rw [show (Z (σ ω) ω) ^ 2 = (φ₁ (ω (σ ω - 1))) ^ 2 by simp [Z, seqObs_def]]
      exact Finset.single_le_sum (f := fun k ↦ (φ₁ (ω k)) ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_range.mpr (by omega)))
    (by rw [hZ₂_tau_eq]; exact mul_le_mul_of_nonneg_right (hZ₂_exp_0 ▸ hM2_le) hy_nn)
  let τ_plus : TrajSpace d → WithTop ℕ := fun ω ↦ τ_u ω + ((w + 1 : ℕ) : WithTop ℕ)
  have hτ_plus_ae : (fun ω ↦ ENat.toENNReal (τ_plus ω)) =ᵐ[P₁]
      fun ω ↦ ENat.toENNReal (τ_u ω) + ((w + 1 : ℕ) : ℝ≥0∞) :=
    hae_fin.mono fun ω hω ↦ by
      obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hω
      have hm' : τ_u ω = (m : WithTop ℕ) := hm.symm
      dsimp only [τ_plus]; rw [hm']
      change ENat.toENNReal ((m + (w + 1) : ℕ) : ENat) = ENat.toENNReal (m : ENat) + _
      rw [ENat.toENNReal_coe, ENat.toENNReal_coe]; push_cast; rfl
  have hτ_plus_lint : ∫⁻ ω, ENat.toENNReal (τ_plus ω) ∂P₁ =
      (∫⁻ ω, ENat.toENNReal (τ_u ω) ∂P₁) + ((w + 1 : ℕ) : ℝ≥0∞) := by
    rw [lintegral_congr_ae hτ_plus_ae, lintegral_add_right _ measurable_const]; simp
  obtain ⟨hZ₁_tau_int, hZ₁_tau_eq⟩ :=
    partialSum_seqShift_props hp₁ hφ₁_m (hZ_seq_int 1) hτ_st hτ_int
  obtain ⟨hZ₁_plus_int, hZ₁_plus_eq⟩ := partialSum_seqShift_props hp₁ hφ₁_m (hZ_seq_int 1)
    (hτ_st.add_const' (w + 1)) (hτ_plus_lint ▸ ENNReal.add_ne_top.mpr ⟨hτ_int,
      ENNReal.natCast_ne_top _⟩)
  have hZ_shift_ae : ZS =ᵐ[P₁] fun ω ↦ stoppedValue (partialSumProcess (fun k ω' ↦ φ₁ (ω' k)))
      τ_plus ω - stoppedValue (partialSumProcess (fun k ω' ↦ φ₁ (ω' k))) τ_u ω :=
    hae_fin.mono fun ω hω ↦ by
      obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hω
      have hm' : τ_u ω = (m : WithTop ℕ) := hm.symm
      have hut_p : (τ_plus ω).untopA = m + (w + 1) := by
        rw [show τ_plus ω = ((m + (w + 1) : ℕ) : WithTop ℕ) from by
          dsimp only [τ_plus]; rw [hm']; rfl]; rfl
      change _ = ∑ k ∈ Finset.range (τ_plus ω).untopA, φ₁ (ω k) -
        ∑ k ∈ Finset.range (σ ω), φ₁ (ω k)
      dsimp only [ZS]; rw [show σ ω = m by dsimp only [σ]; rw [hm']; rfl, hut_p,
        Finset.sum_range_add (f := fun k ↦ φ₁ (ω k)) m (w + 1), add_sub_cancel_left]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [Z, seqObs_def]
  have hZ_shift_int := (hZ₁_plus_int.sub hZ₁_tau_int).congr hZ_shift_ae.symm
  have hZ_shift_exp : ∫ ω, ZS ω ∂P₁ = ((w + 1 : ℕ) : ℝ) * I := by
    have hcomp_eq : (fun k (ω' : TrajSpace d) ↦ φ₁ (ω' k)) =
        fun k ω' ↦ (Real.log ∘ (p₁ / p₀)) (ω' k) := rfl
    have h1 : ∫ ω, ZS ω ∂P₁ = ∫ ω,
        (stoppedValue (partialSumProcess (fun k ω' ↦ (Real.log ∘ (p₁ / p₀)) (ω' k))) τ_plus ω -
         stoppedValue (partialSumProcess (fun k ω' ↦ (Real.log ∘ (p₁ / p₀)) (ω' k))) τ_u ω)
        ∂P₁ := integral_congr_ae (by simpa only [hcomp_eq] using hZ_shift_ae)
    have hZ₁_plus_eq' : ∫ ω, stoppedValue (partialSumProcess (fun k ω' ↦ φ₁ (ω' k)))
        τ_plus ω ∂P₁ = I * (y + ((w + 1 : ℕ) : ℝ)) := by
      refine hZ₁_plus_eq.trans ?_
      rw [show ∫ ω : TrajSpace d, (Real.log ∘ (p₁ / p₀)) (ω 0) ∂iidSeqMeasure μ p₁ = I
          from hZ₁_exp_0]
      congr 1
      change (∫⁻ ω, ENat.toENNReal (τ_plus ω) ∂P₁).toReal = y + ((w + 1 : ℕ) : ℝ)
      rw [hτ_plus_lint, ENNReal.toReal_add hτ_int (ENNReal.natCast_ne_top _),
        ENNReal.toReal_natCast]
    have hZ₁_tau_eq' : ∫ ω, stoppedValue (partialSumProcess (fun k ω' ↦ φ₁ (ω' k)))
        τ_u ω ∂P₁ = I * y := by
      refine hZ₁_tau_eq.trans ?_
      rw [show ∫ ω : TrajSpace d, (Real.log ∘ (p₁ / p₀)) (ω 0) ∂iidSeqMeasure μ p₁ = I
          from hZ₁_exp_0]
    exact h1.trans ((integral_sub hZ₁_plus_int hZ₁_tau_int).trans (by
      change ∫ ω, stoppedValue (partialSumProcess (fun k ω' ↦ φ₁ (ω' k))) τ_plus ω ∂P₁ -
        ∫ ω, stoppedValue (partialSumProcess (fun k ω' ↦ φ₁ (ω' k))) τ_u ω ∂P₁ = _
      rw [hZ₁_plus_eq', hZ₁_tau_eq']; ring))
  have hL_sp (k : ℕ) (hk : k ∈ Finset.range (w + 1)) :=
    integral_stopped_logRatio_shift_le_zero hp₀.measurable hp₁ hT hw hdrift hint_Zhat
      hL_sq_int hpos_w b (Nat.succ_pos k) (Nat.succ_le_of_lt (Finset.mem_range.mp hk))
  have hL_shift_int : Integrable LS P₁ := integrable_finsetSum _ fun k hk ↦ (hL_sp k hk).1
  have hL_shift_exp : ∫ ω, LS ω ∂P₁ ≤ 0 := by
    rw [integral_finsetSum _ fun k hk ↦ (hL_sp k hk).1]
    exact Finset.sum_nonpos fun k hk ↦ (hL_sp k hk).2
  have hae_incr : ∀ᵐ ω ∂P₁, ∀ n, w < n → nwlaIncrement p₀ T w n ω = Z n ω + L n ω :=
    ae_all_iff.mpr fun n ↦ if hwn : w < n then (ae_nwlaIncrement_eq_add hp₀ hp₁ hI_fin hT hw
      hpos_w hwn).mono fun _ h _ ↦ h else Eventually.of_forall fun _ h ↦ absurd h hwn
  let rem : TrajSpace d → ℝ := fun ω ↦ Z (σ ω) ω + L (σ ω) ω + (ZS ω + LS ω)
  have hZ_tau_int' : Integrable (fun ω ↦ Z (σ ω) ω) P₁ := hZ_tau_int
  have hL_tau_int' : Integrable (fun ω ↦ L (σ ω) ω) P₁ := hL_tau_int
  have hrem_int : Integrable rem P₁ :=
    (hZ_tau_int'.add hL_tau_int').add (hZ_shift_int.add hL_shift_int)
  have hU_decomp_ae : (fun ω ↦ nwlaUnreflectedWalk p₀ T w (σ ω + w + 1) ω) =ᵐ[P₁]
      fun ω ↦ nwlaUnreflectedWalk p₀ T w (σ ω - 1) ω + rem ω := by
    filter_upwards [hae_fin, hae_incr] with ω hω hinc
    have hwm : w + 1 ≤ σ ω := nwlaUnreflectedStoppingTime_untopA_ge hω
    have hsplit : nwlaUnreflectedWalk p₀ T w (σ ω + w + 1) ω = nwlaUnreflectedWalk p₀ T w
        (σ ω - 1) ω + ∑ k ∈ Finset.range (w + 2), nwlaIncrement p₀ T w (σ ω + k) ω := by
      rw [show σ ω + w + 1 = w + (σ ω + 1) by omega, show σ ω - 1 = w + (σ ω - 1 - w) by omega,
        nwlaUnreflectedWalk_add_eq_partialSumProcess, nwlaUnreflectedWalk_add_eq_partialSumProcess,
        partialSumProcess_def, partialSumProcess_def]; dsimp only
      rw [← Finset.sum_range_add_sum_Ico _ (by omega : σ ω - 1 - w ≤ σ ω + 1),
        Finset.sum_Ico_eq_sum_range, show σ ω + 1 - (σ ω - 1 - w) = w + 2 by omega]
      congr 1; exact Finset.sum_congr rfl fun k _ ↦ by congr 1; omega
    rw [hsplit, Finset.sum_range_succ' (fun k ↦ nwlaIncrement p₀ T w (σ ω + k) ω), add_zero,
      hinc (σ ω) (by omega), Finset.sum_congr rfl fun k _ ↦ hinc _ (by omega),
      Finset.sum_add_distrib]; dsimp [rem, ZS, LS]; ring
  have hU_prev_int : Integrable (fun ω ↦ nwlaUnreflectedWalk p₀ T w (σ ω - 1) ω) P₁ :=
    (hU_int.sub hrem_int).congr (hU_decomp_ae.mono fun _ hω ↦ by
      dsimp only [Pi.sub_apply]; linarith)
  have hU_prev_le : ∫ ω, nwlaUnreflectedWalk p₀ T w (σ ω - 1) ω ∂P₁ ≤ max b 0 := by
    rw [← show ∫ _ : TrajSpace d, max b 0 ∂P₁ = max b 0 by simp]
    refine integral_mono_ae hU_prev_int (integrable_const (max b 0)) ?_
    filter_upwards [hae_fin] with ω hω
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hω
    have hm' : τ_u ω = (m : WithTop ℕ) := hm.symm
    rw [show σ ω = m by dsimp only [σ]; rw [hm']; rfl]; by_cases hmw : m - 1 ≤ w
    · rw [nwlaUnreflectedWalk_of_le p₀ T hmw]; exact le_max_right _ _
    · have hlt : ((m - 1 : ℕ) : WithTop ℕ) < τ_u ω := by
        rw [hm']; exact Nat.cast_lt.mpr (Nat.sub_lt (by omega) zero_lt_one)
      exact (not_le.mp fun hle ↦ not_le_of_gt hlt
        (sInf_le ⟨m - 1, ⟨not_le.mp hmw, hle⟩, rfl⟩)).le.trans (le_max_left _ _)
  have hIhat_y : Ihat * y ≤ A + B * Real.sqrt y := by
    have hrem_eq : ∫ ω, rem ω ∂P₁ = (∫ ω, Z (σ ω) ω ∂P₁ + ∫ ω, L (σ ω) ω ∂P₁) +
        (∫ ω, ZS ω ∂P₁ + ∫ ω, LS ω ∂P₁) := by
      have h1 : ∫ ω, rem ω ∂P₁ = ∫ ω, (Z (σ ω) ω + L (σ ω) ω) ∂P₁ + ∫ ω, (ZS ω + LS ω) ∂P₁ :=
        integral_add (hZ_tau_int'.add hL_tau_int') (hZ_shift_int.add hL_shift_int)
      have h2 : ∫ ω, (Z (σ ω) ω + L (σ ω) ω) ∂P₁ = ∫ ω, Z (σ ω) ω ∂P₁ + ∫ ω, L (σ ω) ω ∂P₁ :=
        integral_add hZ_tau_int' hL_tau_int'
      have h3 : ∫ ω, (ZS ω + LS ω) ∂P₁ = ∫ ω, ZS ω ∂P₁ + ∫ ω, LS ω ∂P₁ :=
        integral_add hZ_shift_int hL_shift_int
      exact h1.trans (by rw [h2, h3])
    have heq_int : Ihat * (y + 1) = ∫ ω, nwlaUnreflectedWalk p₀ T w (σ ω - 1) ω ∂P₁ +
        (∫ ω, Z (σ ω) ω ∂P₁ + ∫ ω, L (σ ω) ω ∂P₁) + (∫ ω, ZS ω ∂P₁ + ∫ ω, LS ω ∂P₁) := by
      rw [← hU_wald, integral_congr_ae hU_decomp_ae, integral_add hU_prev_int hrem_int, hrem_eq]
      ring
    have hZ_tau_exp' : ∫ ω, Z (σ ω) ω ∂P₁ ≤ Real.sqrt (M₂ * y) := hZ_tau_exp
    have hL_tau_exp' : ∫ ω, L (σ ω) ω ∂P₁ ≤ Real.sqrt (c_w * y) := hL_tau_exp
    have hsqrt_M : ∫ ω, Z (σ ω) ω ∂P₁ ≤ Real.sqrt M₂ * Real.sqrt y :=
      hZ_tau_exp'.trans_eq (Real.sqrt_mul hM2_nn y)
    have hsqrt_c : ∫ ω, L (σ ω) ω ∂P₁ ≤ Real.sqrt c_w * Real.sqrt y :=
      hL_tau_exp'.trans_eq (Real.sqrt_mul hcw_nn y)
    have hsum_le : Ihat * (y + 1) ≤ A + B * Real.sqrt y := by
      dsimp only [A, B]; linarith
    linarith [hdrift, hsum_le]
  have hae_pos_all : ∀ᵐ ω ∂P₁, ∀ n, w < n → 0 < windowEstimate T w n ω (seqObs d n ω) := by
    rw [ae_all_iff]; intro n
    by_cases hwn : w < n
    · exact (ae_pos_windowEstimate_of_base hp₁ hT hw hpos_w n hwn).mono fun _ h _ ↦ h
    · exact Eventually.of_forall fun _ h ↦ absurd h hwn
  have hdom : ∫⁻ ω, ENat.toENNReal (nwlaStoppingTime p₀ T w b ω) ∂P₁ ≤
      ∫⁻ ω, ENat.toENNReal (τ_u ω) ∂P₁ :=
    lintegral_mono_ae (hae_pos_all.mono fun ω hpos ↦ ENat.toENNReal_mono
      (nwlaStoppingTime_le_nwlaUnreflectedStoppingTime_of_pos p₀ T b hpos))
  have htau_u_le := le_of_eq_of_le (ENNReal.ofReal_toReal hτ_int).symm
    (ENNReal.ofReal_le_ofReal (solve_quadratic_sqrt_bound hdrift (add_nonneg (le_max_right b 0)
      (mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg))
      (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hy_nn hIhat_y))
  exact ⟨hdom, htau_u_le, (wadd_nwlaStoppingTime_le hp₀ hp₁ hT hw b).trans (hdom.trans htau_u_le)⟩

/-! ### 2. Theorem IV.1 (`nwla_asymptotic_optimality_and_rate`) -/

private lemma nwla_rate_algebra_bound {I C₁ β₁ κ C₀ L wR c_kl I_eff A' B' y : ℝ}
    (hI : 0 < I) (hC₁ : 0 ≤ C₁) (hβ₁ : 0 < β₁) (hκ : κ ∈ Ioo (0 : ℝ) 1) (hC₀ : 0 ≤ C₀)
    (hL1 : 1 ≤ L) (hwhalf : (1 / 2 : ℝ) * L ^ κ ≤ wR) (_ : wR ≤ L ^ κ)
    (hc_kl_eq : c_kl = C₁ / wR ^ β₁)
    (hIeff_sub : I - 3 / 2 * c_kl - I / (4 * L) ≤ I_eff) (hIeff_ge : I / 2 ≤ I_eff)
    (hA'_eq : A' = L + (wR + 1) * I + C₀ + I / (4 * L) + 4 * Real.log (max (16 * L / I) 1))
    (hB'_eq : B' = Real.sqrt ((wR + 1) * c_kl))
    (hy_ub : y ≤ A' / I_eff + B' * Real.sqrt (A' / I_eff ^ 3) + B' ^ 2 / I_eff ^ 2) :
    let M_I := max (16 / I) 1
    let K₁ := 3 * C₁ * (2 : ℝ) ^ β₁ / I + 1 / 2
    let K_A := 2 * I + C₀ + I / 4 + 4 * M_I ^ κ / κ
    let K_B := Real.sqrt (2 * C₁ * (2 : ℝ) ^ β₁)
    let K₂ := I * K_B * Real.sqrt (8 * (1 + K_A) / I ^ 3)
    let K₃ := 4 * (2 * C₁ * (2 : ℝ) ^ β₁) / I
    let C := K₁ + K_A + K_A * K₁ + K₂ + K₃ + 1
    y ≤ (L / I) * (1 + C * L ^ (-min (κ * β₁) (1 - κ))) := by
  let ρ := min (κ * β₁) (1 - κ)
  have hρ_pos : 0 < ρ := lt_min (mul_pos hκ.1 hβ₁) (sub_pos.mpr hκ.2)
  have hρ_le1 : ρ ≤ 1 := (min_le_right _ _).trans (by linarith [hκ.1])
  have hρ_mid : ρ ≤ (1 - κ + κ * β₁) / 2 := by
    linarith [min_le_left (κ * β₁) (1 - κ), min_le_right (κ * β₁) (1 - κ)]
  have hρ_sum : ρ ≤ 1 - κ + κ * β₁ := by
    linarith [min_le_right (κ * β₁) (1 - κ), mul_nonneg hκ.1.le hβ₁.le]
  have hL_pos : 0 < L := zero_lt_one.trans_le hL1
  have hIeff_pos : 0 < I_eff := (half_pos hI).trans_le hIeff_ge
  have hw_pos : 0 < wR := lt_of_lt_of_le (by positivity) hwhalf
  have hc_nn : 0 ≤ c_kl := by rw [hc_kl_eq]; positivity
  have hA'_nn : 0 ≤ A' := by
    have : 0 ≤ Real.log (max (16 * L / I) 1) := Real.log_nonneg (le_max_right _ _)
    rw [hA'_eq]; positivity
  let M_I := max (16 / I) 1
  let K₁ := 3 * C₁ * (2 : ℝ) ^ β₁ / I + 1 / 2
  let K_A := 2 * I + C₀ + I / 4 + 4 * M_I ^ κ / κ
  let K_B := Real.sqrt (2 * C₁ * (2 : ℝ) ^ β₁)
  let K₂ := I * K_B * Real.sqrt (8 * (1 + K_A) / I ^ 3)
  let K₃ := 4 * (2 * C₁ * (2 : ℝ) ^ β₁) / I
  let C := K₁ + K_A + K_A * K₁ + K₂ + K₃ + 1
  have hrpow {r s : ℝ} (hrs : r ≤ s) := Real.rpow_le_rpow_of_exponent_le hL1 (neg_le_neg hrs)
  have hL_rpow1 : L ^ (-ρ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hL1 (neg_nonpos.mpr hρ_pos.le)
  have hc_ub : c_kl ≤ C₁ * (2 : ℝ) ^ β₁ * L ^ (-(κ * β₁)) := by
    have hw_rp : (1 / 2 : ℝ) ^ β₁ * L ^ (κ * β₁) ≤ wR ^ β₁ := by
      rw [Real.rpow_mul hL_pos.le,
        ← Real.mul_rpow (by norm_num) (Real.rpow_nonneg hL_pos.le _)]
      exact Real.rpow_le_rpow (by positivity) hwhalf hβ₁.le
    have hrp_eq : C₁ / ((1 / 2 : ℝ) ^ β₁ * L ^ (κ * β₁)) =
        C₁ * (2 : ℝ) ^ β₁ * L ^ (-(κ * β₁)) := by
      rw [div_eq_mul_inv, mul_inv, one_div, Real.inv_rpow zero_le_two, inv_inv,
        ← Real.rpow_neg hL_pos.le, mul_assoc]
    rw [hc_kl_eq]
    exact (div_le_div_of_nonneg_left hC₁ (by positivity) hw_rp).trans_eq hrp_eq
  have hI_div_le : I / I_eff ≤ 1 + K₁ * L ^ (-ρ) := by
    have hstep : I / I_eff = 1 + (I - I_eff) / I_eff := by field_simp [hIeff_pos.ne']; ring
    have hc_rho : c_kl ≤ C₁ * (2 : ℝ) ^ β₁ * L ^ (-ρ) :=
      hc_ub.trans (mul_le_mul_of_nonneg_left (hrpow (min_le_left _ _)) (by positivity))
    have hL_inv : L⁻¹ ≤ L ^ (-ρ) := by
      rw [← Real.rpow_neg_one L]; exact hrpow hρ_le1
    have hrem : I - I_eff ≤ 3 / 2 * (C₁ * (2 : ℝ) ^ β₁ * L ^ (-ρ)) + (I / 4) * L ^ (-ρ) := by
      have hsub : I - I_eff ≤ 3 / 2 * c_kl + I / (4 * L) := by linarith
      have h4L : I / (4 * L) ≤ (I / 4) * L ^ (-ρ) := by
        rw [show I / (4 * L) = (I / 4) * L⁻¹ by ring]
        exact mul_le_mul_of_nonneg_left hL_inv (by positivity)
      linarith
    have hdiv : (I - I_eff) / I_eff ≤ K₁ * L ^ (-ρ) :=
      (div_le_div₀ (by positivity) hrem (half_pos hI) hIeff_ge).trans_eq
        (by dsimp [K₁]; field_simp [hI.ne']; ring)
    linarith
  have hA_div_le : A' / L ≤ 1 + K_A * L ^ (-ρ) := by
    have hpow : L ^ κ / L = L ^ (-(1 - κ)) := by
      nth_rw 2 [← Real.rpow_one L]; rw [← Real.rpow_sub hL_pos]; congr 1; ring
    have hw_term : (wR + 1) * I / L ≤ 2 * I * L ^ (-ρ) := by
      have hρ_le : ρ ≤ 1 - κ := min_le_right (κ * β₁) (1 - κ)
      have hw1_le : wR + 1 ≤ 2 * L ^ κ := by linarith [Real.one_le_rpow hL1 hκ.1.le]
      have h1 : (wR + 1) / L ≤ 2 * L ^ (-ρ) :=
        ((div_le_div_of_nonneg_right hw1_le hL_pos.le).trans_eq (by rw [mul_div_assoc, hpow])).trans
          (mul_le_mul_of_nonneg_left (hrpow hρ_le) zero_le_two)
      rw [mul_div_right_comm]; exact (mul_le_mul_of_nonneg_right h1 hI.le).trans_eq (by ring)
    have hL_inv : L⁻¹ ≤ L ^ (-ρ) := by
      rw [← Real.rpow_neg_one L]; exact hrpow hρ_le1
    have hC₀_term : (C₀ + I / (4 * L)) / L ≤ (C₀ + I / 4) * L ^ (-ρ) := by
      have h4L : I / (4 * L) ≤ I / 4 :=
        div_le_div_of_nonneg_left (by positivity) zero_lt_four (by linarith)
      have hnum : C₀ + I / (4 * L) ≤ C₀ + I / 4 := by linarith
      exact ((div_le_div_of_nonneg_right hnum hL_pos.le).trans_eq (div_eq_mul_inv _ _)).trans
        (mul_le_mul_of_nonneg_left hL_inv (by positivity))
    have hlog_term : 4 * Real.log (max (16 * L / I) 1) / L ≤ (4 * M_I ^ κ / κ) * L ^ (-ρ) := by
      have hMI1 : 1 ≤ M_I := le_max_right _ _
      have hMI_L_pos : 0 < M_I * L := mul_pos (zero_lt_one.trans_le hMI1) hL_pos
      have hmax_le : max (16 * L / I) 1 ≤ M_I * L := max_le
        ((mul_le_mul_of_nonneg_right (le_max_left (16 / I) 1) hL_pos.le).trans_eq' (by ring))
        (by nlinarith)
      have hlog_le : Real.log (max (16 * L / I) 1) ≤ (M_I * L) ^ κ / κ := by
        have h1 : Real.log (max (16 * L / I) 1) ≤ Real.log (M_I * L) :=
          Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hmax_le
        have h2 : κ * Real.log (M_I * L) ≤ (M_I * L) ^ κ := by
          rw [← Real.log_rpow hMI_L_pos]
          linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hMI_L_pos κ)]
        exact h1.trans ((le_div_iff₀ hκ.1).mpr (mul_comm κ _ ▸ h2))
      have h3 : 4 * Real.log (max (16 * L / I) 1) / L ≤ (4 * M_I ^ κ / κ) * (L ^ κ / L) := by
        have h4 := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlog_le (by norm_num : (0 : ℝ) ≤ 4)) hL_pos.le
        rw [Real.mul_rpow (zero_lt_one.trans_le hMI1).le hL_pos.le] at h4
        exact h4.trans_eq (by ring)
      have hcoef_nn : 0 ≤ 4 * M_I ^ κ / κ :=
        div_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (zero_lt_one.trans_le hMI1).le _))
          hκ.1.le
      exact h3.trans (mul_le_mul_of_nonneg_left (hpow.symm ▸ hrpow (min_le_right _ _)) hcoef_nn)
    rw [hA'_eq, add_div, add_div, add_div, add_div, div_self hL_pos.ne']
    have hsplit : (C₀ + I / (4 * L)) / L = C₀ / L + I / (4 * L) / L := add_div _ _ _
    dsimp only [K_A]; linarith
  have hKA_nn : 0 ≤ K_A := by
    have hMI_pos : 0 < M_I := zero_lt_one.trans_le (le_max_right _ _)
    have hκ0 := hκ.1
    dsimp only [K_A]; positivity
  have hterm_main : (I / L) * (A' / I_eff) ≤ 1 + (K₁ + K_A + K_A * K₁) * L ^ (-ρ) := by
    have hmul := mul_le_mul hI_div_le hA_div_le (div_nonneg hA'_nn hL_pos.le) (by positivity)
    have : 0 ≤ K_A * K₁ * L ^ (-ρ) := by positivity
    nlinarith [hL_rpow1, show (I / L) * (A' / I_eff) = (I / I_eff) * (A' / L) by ring]
  have hw1_c_ub : (wR + 1) * c_kl ≤ 2 * C₁ * (2 : ℝ) ^ β₁ * L ^ (κ - κ * β₁) := by
    have hw1 : wR + 1 ≤ 2 * L ^ κ := by linarith [Real.one_le_rpow hL1 hκ.1.le]
    calc (wR + 1) * c_kl
        ≤ (2 * L ^ κ) * (C₁ * (2 : ℝ) ^ β₁ * L ^ (-(κ * β₁))) := mul_le_mul hw1 hc_ub hc_nn
          (by positivity)
      _ = 2 * C₁ * (2 : ℝ) ^ β₁ * (L ^ κ * L ^ (-(κ * β₁))) := by ring
      _ = 2 * C₁ * (2 : ℝ) ^ β₁ * L ^ (κ - κ * β₁) := by
          rw [← Real.rpow_add hL_pos, sub_eq_add_neg]
  have hterm_sqrt : (I / L) * (B' * Real.sqrt (A' / I_eff ^ 3)) ≤ K₂ * L ^ (-ρ) := by
    have hA'_cap : A' / L ≤ 1 + K_A := by nlinarith [hA_div_le, hL_rpow1]
    have hdiv : A' / I_eff ^ 3 ≤ (8 * (1 + K_A) / I ^ 3) * L :=
      (div_le_div₀ (by positivity) ((div_le_iff₀ hL_pos).mp hA'_cap)
        (pow_pos (half_pos hI) 3) (pow_le_pow_left₀ (half_pos hI).le hIeff_ge 3)).trans_eq
        (by ring)
    have hB'_ub : B' ≤ K_B * L ^ ((κ - κ * β₁) / 2) := by
      have hsq := (Real.sqrt_le_sqrt hw1_c_ub).trans_eq
        (Real.sqrt_mul (by positivity) (L ^ (κ - κ * β₁)))
      rw [Real.sqrt_eq_rpow (L ^ (κ - κ * β₁)), ← Real.rpow_mul hL_pos.le,
        show (κ - κ * β₁) * (1 / 2 : ℝ) = (κ - κ * β₁) / 2 by ring] at hsq
      exact hB'_eq.symm ▸ hsq
    have hsqrt_div : Real.sqrt (A' / I_eff ^ 3) ≤
        Real.sqrt (8 * (1 + K_A) / I ^ 3) * L ^ (1 / 2 : ℝ) := by
      have h := (Real.sqrt_le_sqrt hdiv).trans_eq (Real.sqrt_mul (by positivity) L)
      rwa [Real.sqrt_eq_rpow L] at h
    have hexp_L : (L ^ (-1 : ℝ) * L ^ ((κ - κ * β₁) / 2)) * L ^ (1 / 2 : ℝ) =
        L ^ (-((1 - κ + κ * β₁) / 2)) := by
      rw [← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos]
      congr 1; ring
    calc (I / L) * (B' * Real.sqrt (A' / I_eff ^ 3))
        = I * L ^ (-1 : ℝ) * (B' * Real.sqrt (A' / I_eff ^ 3)) := by
          rw [Real.rpow_neg_one, ← div_eq_mul_inv]
      _ ≤ I * L ^ (-1 : ℝ) *
            (K_B * L ^ ((κ - κ * β₁) / 2) *
              (Real.sqrt (8 * (1 + K_A) / I ^ 3) * L ^ (1 / 2 : ℝ))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul hB'_ub hsqrt_div (Real.sqrt_nonneg _)
            (by positivity)) (by positivity)
      _ = K₂ * ((L ^ (-1 : ℝ) * L ^ ((κ - κ * β₁) / 2)) * L ^ (1 / 2 : ℝ)) := by
          dsimp only [K₂]; ring
      _ = K₂ * L ^ (-((1 - κ + κ * β₁) / 2)) := by rw [hexp_L]
      _ ≤ K₂ * L ^ (-ρ) := mul_le_mul_of_nonneg_left (hrpow hρ_mid) (by positivity)
  have hterm_quad : (I / L) * (B' ^ 2 / I_eff ^ 2) ≤ K₃ * L ^ (-ρ) := by
    have hB'_sq : B' ^ 2 = (wR + 1) * c_kl := by
      rw [hB'_eq, Real.sq_sqrt (by positivity)]
    have hdiv_eff : B' ^ 2 / I_eff ^ 2 ≤
        (4 * (2 * C₁ * (2 : ℝ) ^ β₁) / I ^ 2) * L ^ (κ - κ * β₁) := by
      have hnum : B' ^ 2 ≤ 2 * C₁ * (2 : ℝ) ^ β₁ * L ^ (κ - κ * β₁) := hB'_sq.symm ▸ hw1_c_ub
      have hden : (I / 2) ^ 2 ≤ I_eff ^ 2 := pow_le_pow_left₀ (half_pos hI).le hIeff_ge 2
      have hdiv0 : B' ^ 2 / I_eff ^ 2 ≤
          (2 * C₁ * (2 : ℝ) ^ β₁ * L ^ (κ - κ * β₁)) / (I / 2) ^ 2 :=
        div_le_div₀ (by positivity) hnum (pow_pos (half_pos hI) 2) hden
      exact hdiv0.trans_eq (by field_simp [hI.ne']; ring)
    calc (I / L) * (B' ^ 2 / I_eff ^ 2)
        ≤ (I * L ^ (-1 : ℝ)) * ((4 * (2 * C₁ * (2 : ℝ) ^ β₁) / I ^ 2) * L ^ (κ - κ * β₁)) := by
          rw [Real.rpow_neg_one, ← div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left hdiv_eff (by positivity)
      _ = K₃ * (L ^ (-1 : ℝ) * L ^ (κ - κ * β₁)) := by
          dsimp only [K₃]; field_simp [hI.ne']
      _ = K₃ * L ^ (-(1 - κ + κ * β₁)) := by
          rw [← Real.rpow_add hL_pos]; congr 2; ring
      _ ≤ K₃ * L ^ (-ρ) := mul_le_mul_of_nonneg_left (hrpow hρ_sum) (by positivity)
  have hdiv_all : y / (L / I) ≤ 1 + C * L ^ (-ρ) := by
    have hL_rp : 0 ≤ L ^ (-ρ) := Real.rpow_nonneg hL_pos.le _
    calc y / (L / I) = (I / L) * y := by field_simp [hI.ne', hL_pos.ne']
      _ ≤ (I / L) * (A' / I_eff + B' * Real.sqrt (A' / I_eff ^ 3) + B' ^ 2 / I_eff ^ 2) :=
          mul_le_mul_of_nonneg_left hy_ub (div_nonneg hI.le hL_pos.le)
      _ ≤ 1 + C * L ^ (-ρ) := by
          rw [mul_add, mul_add]; linarith [hterm_main, hterm_sqrt, hterm_quad,
            show C = K₁ + K_A + K_A * K₁ + K₂ + K₃ + 1 from rfl]
  exact (div_le_iff₀ (div_pos hL_pos hI)).mp hdiv_all |>.trans_eq (mul_comm _ _)

/-- **Theorem IV.1**: with threshold `b_α = |log α|` and window size
`w_α = ⌊|log α| ^ κ⌋` (`κ ∈ (0, 1)`), NWLA-CuSum eventually satisfies the false-alarm constraint
unconditionally (no pre-change positivity binder), achieves Lorden's minimax first-order optimum
`~ |log α| / I`, and satisfies the second-order rate bound
`(|log α| / I) * (1 + C * |log α| ^ (-min (κ * β₁) (1 - κ)))` for every `β₁ > 0`. -/
theorem nwla_asymptotic_optimality_and_rate [SigmaFinite μ] {p₀ p₁ : ObsSpace d → ℝ}
    (hp₀ : IsProbDensity μ p₀) (hp₁ : IsProbDensity μ p₁)
    (hI_pos : 0 < (densityKLDiv μ p₁ p₀).toReal) (hI_fin : densityKLDiv μ p₁ p₀ ≠ ⊤)
    {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ} (hT : IsLOODensityEstimator μ T)
    {κ C₁ β₁ C₂ β₂ M₂ : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) 1) (hC₁ : 0 ≤ C₁) (hβ₁ : 0 < β₁)
    (_hβ₂ : 0 < β₂) (hkl : SatisfiesWindowKLBound μ p₁ T C₁ β₁)
    (hm2 : SatisfiesWindowMomentTwoBound μ p₁ T C₂ β₂) (hM2_nn : 0 ≤ M₂)
    (hM2_int : Integrable (fun x ↦ (Real.log (p₁ x / p₀ x)) ^ 2) (densityMeasure μ p₁))
    (hM2_le : ∫ x, (Real.log (p₁ x / p₀ x)) ^ 2 ∂densityMeasure μ p₁ ≤ M₂) :
    let w : ℝ → ℕ := fun α ↦ Nat.floor (|Real.log α| ^ κ)
    let I := (densityKLDiv μ p₁ p₀).toReal
    (∀ᶠ α in 𝓝[>] (0 : ℝ), 1 ≤ w α ∧
      nwlaStoppingTime p₀ T (w α) |Real.log α| ∈ falseAlarmClass μ p₀ α) ∧
    Asymptotics.IsEquivalent (𝓝[>] 0) (fun α ↦ (minimaxWADD μ p₀ p₁ α).toReal)
      (fun α ↦ |Real.log α| / I) ∧
    Asymptotics.IsEquivalent (𝓝[>] 0) (fun α ↦ (wadd μ p₀ p₁
      (nwlaStoppingTime p₀ T (w α) |Real.log α|)).toReal) (fun α ↦ |Real.log α| / I) ∧
    ∃ C > 0, ∀ᶠ α in 𝓝[>] (0 : ℝ),
      wadd μ p₀ p₁ (nwlaStoppingTime p₀ T (w α) |Real.log α|) ≠ ⊤ ∧
      (wadd μ p₀ p₁ (nwlaStoppingTime p₀ T (w α) |Real.log α|)).toReal ≤
        (|Real.log α| / I) * (1 + C * |Real.log α| ^ (-min (κ * β₁) (1 - κ))) := by
  let P₁ := iidSeqMeasure μ p₁; let _ := hp₁.isProbabilityMeasure_iidSeqMeasure
  let I := (densityKLDiv μ p₁ p₀).toReal; let w : ℝ → ℕ := fun α ↦ Nat.floor (|Real.log α| ^ κ)
  let ρ := min (κ * β₁) (1 - κ); have hρ_pos := lt_min (mul_pos hκ.1 hβ₁) (sub_pos.mpr hκ.2)
  have ht_log := tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have ht_pow := (tendsto_rpow_atTop hκ.1).comp ht_log
  have ht_w : Tendsto w (𝓝[>] 0) atTop := tendsto_nat_floor_atTop.comp ht_pow
  have hfa : ∀ᶠ α in 𝓝[>] (0 : ℝ), 1 ≤ w α ∧
      nwlaStoppingTime p₀ T (w α) |Real.log α| ∈ falseAlarmClass μ p₀ α := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ), ht_w.eventually_ge_atTop 1] with α hα hw1
    exact ⟨hw1, nwlaStoppingTime_mem_falseAlarmClass hp₀ hT hw1 hα.1 hα.2.le⟩
  let C₂' := max C₂ 0
  let M_cut := max (4 * M₂ / I) 1
  let C_Z := 3 / 4 * (1 + M₂) + 3 / 2 * M_cut + 3 / 8 * I + 2 / I * M₂ + 1 / 2
  let C₀ := C_Z + 3 / 2
  have hC₀_nn : 0 ≤ C₀ := by dsimp only [C₀, C_Z, M_cut]; positivity
  let M_I := max (16 / I) 1
  let K₁ := 3 * C₁ * (2 : ℝ) ^ β₁ / I + 1 / 2
  let K_A := 2 * I + C₀ + I / 4 + 4 * M_I ^ κ / κ
  let K_B := Real.sqrt (2 * C₁ * (2 : ℝ) ^ β₁)
  let K₂ := I * K_B * Real.sqrt (8 * (1 + K_A) / I ^ 3)
  let K₃ := 4 * (2 * C₁ * (2 : ℝ) ^ β₁) / I
  let C := K₁ + K_A + K_A * K₁ + K₂ + K₃ + 1
  have hC_pos : 0 < C := by
    have hMI_pos : 0 < M_I := zero_lt_one.trans_le (le_max_right _ _)
    have hκ0 := hκ.1
    dsimp only [C, K₁, K_A, K_B, K₂, K₃]; positivity
  have hw_half : ∀ᶠ α in 𝓝[>] (0 : ℝ), (1 / 2 : ℝ) * |Real.log α| ^ κ ≤ (w α : ℝ) :=
    (ht_pow.eventually_ge_atTop 2).mono fun α h2 ↦ by
      dsimp only [Function.comp_def] at h2; linarith [Nat.sub_one_lt_floor (|Real.log α| ^ κ)]
  have hrate : ∀ᶠ α in 𝓝[>] (0 : ℝ),
      wadd μ p₀ p₁ (nwlaStoppingTime p₀ T (w α) |Real.log α|) ≠ ⊤ ∧
      (wadd μ p₀ p₁ (nwlaStoppingTime p₀ T (w α) |Real.log α|)).toReal ≤
        (|Real.log α| / I) * (1 + C * |Real.log α| ^ (-ρ)) := by
    filter_upwards [ht_log.eventually_ge_atTop 1, hw_half, ht_w.eventually_ge_atTop 1,
      ht_w.eventually (satisfiesWindowKLBound_iff.mp hkl), ht_w.eventually
      (satisfiesWindowMomentTwoBound_iff.mp hm2),
      ht_w.eventually (eventually_ge_atTop (Nat.ceil ((8 * C₁ / I) ^ (1 / β₁)) + 1))] with
      α hL1 hwhalf hw1 hkl_α hm2_α hceil
    have hw_pos : 0 < (w α : ℝ) := by exact_mod_cast hw1
    obtain ⟨hpos_w, hmom_w⟩ := hm2_α (w α + 1) (Nat.lt_succ_self _)
    let c_kl : ℝ := C₁ / (w α : ℝ) ^ β₁
    have hc_kl_nn : 0 ≤ c_kl := div_nonneg hC₁ (Real.rpow_nonneg hw_pos.le _)
    have hc_kl_le : c_kl ≤ I / 8 := by
      have hrp := Real.rpow_le_rpow (by positivity) ((Nat.le_ceil _).trans (Nat.cast_le.mpr
        (Nat.le_trans (Nat.le_succ _) hceil))) hβ₁.le
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ₁.ne', Real.rpow_one] at hrp
      rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hw_pos _) (by norm_num)]
      linarith [(div_le_iff₀ hI_pos).mp hrp]
    let c_m2 : ℝ := C₂' / (w α : ℝ) ^ β₂
    have hc_m2_nn : 0 ≤ c_m2 := div_nonneg (le_max_right _ _) (Real.rpow_nonneg hw_pos.le _)
    have hmom_L2 : ∫⁻ ω, ENNReal.ofReal ((Real.log (p₁ (seqObs d (w α + 1) ω) /
        windowEstimate T (w α) (w α + 1) ω (seqObs d (w α + 1) ω))) ^ 2) ∂P₁ ≤
        ENNReal.ofReal c_m2 := hmom_w.trans (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hw_pos.le _)))
    obtain ⟨hIeff_ge, hIeff_sub, hwadd_le⟩ := nwla_delay_o1_overshoot_bound hp₀ hp₁ hI_fin hI_pos
      hT hw1 hpos_w hc_kl_nn hc_kl_le (hkl_α _ (Nat.lt_succ_self _)) hc_m2_nn hmom_L2 hM2_nn
      hM2_int hM2_le hL1
    have hIeff_pos : 0 < nwlaMeanDrift μ p₀ p₁ T (w α) - c_kl / 2 - I / (4 * |Real.log α|) :=
      (half_pos hI_pos).trans_le hIeff_ge
    have hlog_m : 0 ≤ Real.log (max (16 * |Real.log α| / I) 1) :=
      Real.log_nonneg (le_max_right _ _)
    have hL1' : 1 ≤ |Real.log α| := hL1
    refine ⟨(hwadd_le.trans_lt ENNReal.ofReal_lt_top).ne, ?_⟩
    exact nwla_rate_algebra_bound hI_pos hC₁ hβ₁ hκ hC₀_nn hL1 hwhalf
      (Nat.floor_le (Real.rpow_nonneg (zero_le_one.trans hL1) _)) rfl hIeff_sub hIeff_ge
      (by dsimp only [C₀, C_Z, M_cut, Function.comp_apply, I]; push_cast; ring)
      (by push_cast; rfl) ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hwadd_le).trans_eq
        (ENNReal.toReal_ofReal (by
          refine add_nonneg (add_nonneg (div_nonneg ?_ hIeff_pos.le)
            (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
            (div_nonneg (sq_nonneg _) (pow_nonneg hIeff_pos.le 2))
          dsimp only [Function.comp_apply]; positivity)))
  let den : ℝ → ℝ := fun α ↦ |Real.log α| / I
  have hden_pos : ∀ᶠ α in 𝓝[>] (0 : ℝ), 0 < den α := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with α hα
    exact div_pos (abs_pos.mpr (Real.log_neg hα.1 hα.2).ne) hI_pos
  have hden_ne : ∀ᶠ α in 𝓝[>] (0 : ℝ), den α ≠ 0 := hden_pos.mono fun _ h ↦ h.ne'
  have hrem_lim : Tendsto (fun α : ℝ ↦ C * |Real.log α| ^ (-ρ)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      (tendsto_const_nhds (x := C)).mul ((tendsto_rpow_neg_atTop hρ_pos).comp ht_log)
  have hboth_eps : ∀ ε > (0 : ℝ), ∀ᶠ α in 𝓝[>] (0 : ℝ),
      |(minimaxWADD μ p₀ p₁ α).toReal / den α - 1| < ε ∧
      |(wadd μ p₀ p₁ (nwlaStoppingTime p₀ T (w α) |Real.log α|)).toReal / den α - 1| < ε := by
    intro ε hε; let δ := min (ε / 2) (1 / 2)
    have hδ : δ ∈ Ioo (0 : ℝ) 1 := ⟨lt_min (half_pos hε) (by norm_num),
      (min_le_right _ _).trans_lt (by norm_num)⟩
    filter_upwards [hden_pos, hfa, hrate, liminf_minimaxWADD_div_ge_of_kl_pos hp₀ hp₁ hI_pos
      hI_fin hδ, hrem_lim.eventually (Iio_mem_nhds hε)] with α hden hfa_α ⟨hne_top, hup_α⟩
      hmin_lb _
    have hmid := div_le_div_of_nonneg_right
      (ENNReal.toReal_mono hne_top (minimaxWADD_le_of_mem hfa_α.2)) hden.le
    have hlow : 1 - δ ≤ (minimaxWADD μ p₀ p₁ α).toReal / den α := by
      rw [le_div_iff₀ hden]; simpa [den, mul_div_assoc'] using hmin_lb
    have hup : (wadd μ p₀ p₁ (nwlaStoppingTime p₀ T (w α) |Real.log α|)).toReal / den α ≤
        1 + C * |Real.log α| ^ (-ρ) := by
      rw [div_le_iff₀ hden]
      simpa only [mul_comm (1 + C * |Real.log α| ^ (-ρ)) (den α)] using hup_α
    have hδ_lt : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  refine ⟨hfa,
    (Asymptotics.isEquivalent_iff_tendsto_one hden_ne).mpr (Metric.tendsto_nhds.mpr fun ε hε ↦
      (hboth_eps ε hε).mono fun _ h ↦ h.1),
    (Asymptotics.isEquivalent_iff_tendsto_one hden_ne).mpr (Metric.tendsto_nhds.mpr fun ε hε ↦
      (hboth_eps ε hε).mono fun _ h ↦ h.2),
    ⟨C, hC_pos, hrate⟩⟩

/-- Joint non-vacuity witness showing all hypotheses of `nwla_asymptotic_optimality_and_rate` are
simultaneously satisfiable on a non-degenerate two-point model with `β₁ = 2 > 1` and `κ = 1/3`. -/
theorem exists_nwla_asymptotic_optimality_witness :
    ∃ (μ : Measure (ObsSpace 1)) (_ : SigmaFinite μ) (p₀ p₁ : ObsSpace 1 → ℝ)
      (T : (w : ℕ) → (Fin w → ObsSpace 1) → ObsSpace 1 → ℝ)
      (κ C₁ β₁ C₂ β₂ M₂ : ℝ),
      IsProbDensity μ p₀ ∧ IsProbDensity μ p₁ ∧
      0 < (densityKLDiv μ p₁ p₀).toReal ∧ densityKLDiv μ p₁ p₀ ≠ ⊤ ∧
      IsLOODensityEstimator μ T ∧
      κ ∈ Ioo (0 : ℝ) 1 ∧ 0 ≤ C₁ ∧ 0 < β₁ ∧ 0 < β₂ ∧ 1 < β₁ ∧
      SatisfiesWindowKLBound μ p₁ T C₁ β₁ ∧ SatisfiesWindowMomentTwoBound μ p₁ T C₂ β₂ ∧
      0 ≤ M₂ ∧
      Integrable (fun x ↦ (Real.log (p₁ x / p₀ x)) ^ 2) (densityMeasure μ p₁) ∧
      ∫ x, (Real.log (p₁ x / p₀ x)) ^ 2 ∂densityMeasure μ p₁ ≤ M₂ := by
  let x₁ : ObsSpace 1 := (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ 1)
  have hx1_ne : x₁ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun x : ObsSpace 1 ↦ x 0) h; simp [x₁] at h0
  let μ : Measure (ObsSpace 1) := Measure.dirac 0 + Measure.dirac x₁
  have hμ_fin : IsFiniteMeasure μ := inferInstance
  have hμ_sf : SigmaFinite μ := inferInstance
  let p₀ : ObsSpace 1 → ℝ := fun x ↦ if x = 0 then 3 / 4 else if x = x₁ then 1 / 4 else 0
  let p₁ : ObsSpace 1 → ℝ := fun x ↦ if x = 0 then 1 / 4 else if x = x₁ then 3 / 4 else 0
  have mkDens (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hsum : a + b = 1) :
      IsProbDensity μ (fun x ↦ if x = 0 then a else if x = x₁ then b else 0) := by
    let p : ObsSpace 1 → ℝ := fun x ↦ if x = 0 then a else if x = x₁ then b else 0
    have hm : Measurable p := Measurable.ite (measurableSet_singleton 0) measurable_const
      (Measurable.ite (measurableSet_singleton x₁) measurable_const measurable_const)
    have hnn : ∀ x, 0 ≤ p x := fun x ↦ by dsimp only [p]; split_ifs <;> linarith
    have hbd : ∀ x, ‖p x‖ ≤ max a b := fun x ↦ by
      dsimp only [p]; split_ifs
      · rw [Real.norm_of_nonneg ha]; exact le_max_left _ _
      · rw [Real.norm_of_nonneg hb]; exact le_max_right _ _
      · rw [norm_zero]; exact le_max_of_le_left ha
    have hi0 : Integrable p (Measure.dirac 0) :=
      (integrable_const (max a b)).mono' hm.aestronglyMeasurable (Eventually.of_forall hbd)
    have hi1 : Integrable p (Measure.dirac x₁) :=
      (integrable_const (max a b)).mono' hm.aestronglyMeasurable (Eventually.of_forall hbd)
    refine ⟨hm, hnn, hi0.add_measure hi1, ?_⟩
    rw [integral_add_measure hi0 hi1, integral_dirac, integral_dirac]; simp [p, hx1_ne, hsum]
  have hp₀ : IsProbDensity μ p₀ := mkDens (3 / 4) (1 / 4) (by norm_num) (by norm_num) (by norm_num)
  have hp₁ : IsProbDensity μ p₁ := mkDens (1 / 4) (3 / 4) (by norm_num) (by norm_num) (by norm_num)
  let _ := hp₀.isProbabilityMeasure_densityMeasure
  let _ := hp₁.isProbabilityMeasure_densityMeasure
  have hsupp_ae : ∀ᵐ x ∂densityMeasure μ p₁, x = 0 ∨ x = x₁ := by
    have hs : MeasurableSet ({(0 : ObsSpace 1), x₁}ᶜ) :=
      ((measurableSet_singleton _).union (measurableSet_singleton _)).compl
    have hμ_null : μ ({(0 : ObsSpace 1), x₁}ᶜ) = 0 := by
      dsimp only [μ]; rw [add_apply, Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs]; simp
    have hμ_null' : μ {x | ¬(x = 0 ∨ x = x₁)} = 0 := by
      convert hμ_null using 2; ext x; simp [Set.mem_compl_iff]
    exact ae_iff.mpr (densityMeasure_absolutelyContinuous μ p₁ hμ_null')
  have hac : densityMeasure μ p₁ ≪ densityMeasure μ p₀ := by
    refine Measure.AbsolutelyContinuous.mk fun E hE hQ ↦ ?_
    rw [densityMeasure_def, withDensity_apply _ hE, ← lintegral_indicator hE] at hQ ⊢
    change ∫⁻ x, E.indicator (fun y ↦ ENNReal.ofReal (p₀ y)) x
        ∂(Measure.dirac 0 + Measure.dirac x₁) = 0 at hQ
    rw [lintegral_add_measure, lintegral_dirac' _ (hp₀.measurable.ennreal_ofReal.indicator hE),
      lintegral_dirac' _ (hp₀.measurable.ennreal_ofReal.indicator hE), add_eq_zero] at hQ
    have h0_nm : (0 : ObsSpace 1) ∉ E := fun h0E ↦ by
      have h := hQ.1; rw [Set.indicator_of_mem h0E] at h; norm_num [p₀] at h
    have h1_nm : x₁ ∉ E := fun h1E ↦ by
      have h := hQ.2; rw [Set.indicator_of_mem h1E] at h; norm_num [p₀, hx1_ne] at h
    change ∫⁻ x, E.indicator (fun y ↦ ENNReal.ofReal (p₁ y)) x
      ∂(Measure.dirac 0 + Measure.dirac x₁) = 0
    rw [lintegral_add_measure, lintegral_dirac' _ (hp₁.measurable.ennreal_ofReal.indicator hE),
      lintegral_dirac' _ (hp₁.measurable.ennreal_ofReal.indicator hE),
      Set.indicator_of_notMem h0_nm, Set.indicator_of_notMem h1_nm, add_zero]
  have hI_fin : densityKLDiv μ p₁ p₀ ≠ ⊤ := by
    refine InformationTheory.klDiv_ne_top_iff.mpr ⟨hac, ?_⟩
    let f := llr (densityMeasure μ p₁) (densityMeasure μ p₀)
    exact (integrable_const (max ‖f 0‖ ‖f x₁‖)).mono' (measurable_llr _ _).aestronglyMeasurable
      (hsupp_ae.mono fun x hx ↦ by
        rcases hx with rfl | rfl <;> [exact le_max_left _ _; exact le_max_right _ _])
  have hI_ne0 : densityKLDiv μ p₁ p₀ ≠ 0 := fun h0 ↦ by
    have heq := congrArg (· {(0 : ObsSpace 1)}) (InformationTheory.klDiv_eq_zero_iff.mp h0)
    have hval (p : ObsSpace 1 → ℝ) (hp : IsProbDensity μ p) :
        (densityMeasure μ p) {(0 : ObsSpace 1)} = ENNReal.ofReal (p 0) := by
      rw [densityMeasure_def, withDensity_apply _ (measurableSet_singleton 0),
        ← lintegral_indicator (measurableSet_singleton 0)]
      change ∫⁻ x, Set.indicator {(0 : ObsSpace 1)} (fun y ↦ ENNReal.ofReal (p y)) x
        ∂(Measure.dirac 0 + Measure.dirac x₁) = _
      rw [lintegral_add_measure,
        lintegral_dirac' _ (hp.measurable.ennreal_ofReal.indicator (measurableSet_singleton 0)),
        lintegral_dirac' _ (hp.measurable.ennreal_ofReal.indicator (measurableSet_singleton 0))]
      simp [hx1_ne.symm]
    rw [hval p₁ hp₁, hval p₀ hp₀,
      ENNReal.ofReal_eq_ofReal_iff (hp₁.nonneg 0) (hp₀.nonneg 0)] at heq
    norm_num [p₁, p₀] at heq
  have hI_pos : 0 < (densityKLDiv μ p₁ p₀).toReal := ENNReal.toReal_pos hI_ne0 hI_fin
  let T : (w : ℕ) → (Fin w → ObsSpace 1) → ObsSpace 1 → ℝ := fun _ _ ↦ p₁
  have hT : IsLOODensityEstimator μ T := fun _ _ ↦ ⟨hp₁.measurable.comp measurable_snd, fun _ ↦ hp₁⟩
  have hkl : SatisfiesWindowKLBound μ p₁ T 1 2 := by
    rw [satisfiesWindowKLBound_iff]
    refine Eventually.of_forall fun w n _ ↦ ?_
    rw [klLoss_def]
    have h0 : ∀ ω, densityKLDiv μ p₁ (windowEstimate T w n ω) = 0 := fun _ ↦ hp₁.densityKLDiv_self
    simp [h0]
  have hm2 : SatisfiesWindowMomentTwoBound μ p₁ T 1 1 := by
    rw [satisfiesWindowMomentTwoBound_iff]
    refine Eventually.of_forall fun w n _ ↦ ⟨?_, ?_⟩
    · exact ae_pos_seqObs_iid hp₁ hp₁.measurable (ae_pos_of_isProbDensity hp₁) n
    · have hz : (fun ω : TrajSpace 1 ↦ ENNReal.ofReal ((Real.log (p₁ (seqObs 1 n ω) /
          windowEstimate T w n ω (seqObs 1 n ω))) ^ 2)) = fun _ ↦ 0 := funext fun ω ↦ by
        change ENNReal.ofReal ((Real.log (p₁ (seqObs 1 n ω) / p₁ (seqObs 1 n ω))) ^ 2) = 0
        rcases eq_or_ne (p₁ (seqObs 1 n ω)) 0 with h0 | hne
        · simp [h0]
        · simp [hne]
      rw [hz, lintegral_zero]; exact zero_le
  let g : ObsSpace 1 → ℝ := fun x ↦ (Real.log (p₁ x / p₀ x)) ^ 2
  let M₂ : ℝ := max (g 0) (g x₁)
  have hM2_nn : 0 ≤ M₂ := le_max_of_le_left (sq_nonneg _)
  have hg_m : Measurable g :=
    (Real.measurable_log.comp (hp₁.measurable.div hp₀.measurable)).pow_const 2
  have hg_le : ∀ᵐ x ∂densityMeasure μ p₁, g x ≤ M₂ := hsupp_ae.mono fun x hx ↦ by
    rcases hx with rfl | rfl <;> [exact le_max_left _ _; exact le_max_right _ _]
  have hg_int : Integrable g (densityMeasure μ p₁) :=
    (integrable_const M₂).mono' hg_m.aestronglyMeasurable (hg_le.mono fun x hx ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hx)
  have hM2_le : ∫ x, g x ∂densityMeasure μ p₁ ≤ M₂ := by
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono_ae hg_int (integrable_const M₂) hg_le
  exact ⟨μ, hμ_sf, p₀, p₁, T, 1 / 3, 1, 2, 1, 1, M₂, hp₀, hp₁, hI_pos, hI_fin, hT,
    ⟨by norm_num, by norm_num⟩, zero_le_one, by norm_num, zero_lt_one, one_lt_two,
    hkl, hm2, hM2_nn, hg_int, hM2_le⟩

/-! ### 3. Remark IV.1, Example IV.1, and Poly-Support KDE Optimality -/

/-- Second-order NWLA-CuSum delay convergence rate exponent
`nwlaRate β₁ κ = min (κ * β₁) (1 - κ)`. -/
@[expose] def nwlaRate (β₁ κ : ℝ) : ℝ := min (κ * β₁) (1 - κ)

theorem nwlaRate_def (β₁ κ : ℝ) : nwlaRate β₁ κ = min (κ * β₁) (1 - κ) := rfl

@[simp, grind =] theorem nwlaRate_apply (β₁ κ : ℝ) : nwlaRate β₁ κ = min (κ * β₁) (1 - κ) := rfl

/-- **Remark IV.1**: when `0 < β₁ < 1` and `κ ∈ (0, 1)`, `nwlaRate β₁ κ < 1 / 2`. -/
theorem nwlaRate_lt_half {β₁ κ : ℝ} (hβ₁₀ : 0 < β₁) (hβ₁₁ : β₁ < 1) (hκ : κ ∈ Ioo (0 : ℝ) 1) :
    nwlaRate β₁ κ < 1 / 2 := by
  have _ := hβ₁₀; have _ := hκ; rw [nwlaRate_apply]
  rcases le_or_gt κ (1 / 2) with h | h
  · exact (min_le_left _ _).trans_lt (by nlinarith)
  · exact (min_le_right _ _).trans_lt (by linarith)

/-- Uniqueness of the optimal window exponent `κ^* = 1 / (1 + β₁)` achieving
`nwlaRate β₁ κ = β₁ / (1 + β₁)` when `0 < β₁`. -/
theorem nwlaRate_eq_optimal_iff {β₁ : ℝ} (hβ₁ : 0 < β₁) (κ : ℝ) :
    nwlaRate β₁ κ = β₁ / (1 + β₁) ↔ κ = 1 / (1 + β₁) := by
  have hden : 0 < 1 + β₁ := by linarith
  have h1 : 1 / (1 + β₁) * β₁ = β₁ / (1 + β₁) := by ring
  have h2 : 1 - 1 / (1 + β₁) = β₁ / (1 + β₁) := by field_simp [hden.ne']; ring
  refine ⟨fun heq ↦ le_antisymm ?_ ?_, fun h ↦ by rw [h, nwlaRate_apply, h1, h2, min_self]⟩
  · rw [nwlaRate_apply] at heq; linarith [h2 ▸ heq ▸ min_le_right (κ * β₁) (1 - κ)]
  · rw [nwlaRate_apply] at heq
    exact le_of_mul_le_mul_right (by rw [h1]; exact heq ▸ min_le_left _ _) hβ₁

/-- **Remark IV.1 (optimal window exponent)**: for `0 < β₁`, `κ^* = 1 / (1 + β₁) ∈ (0, 1)`
maximizes `nwlaRate β₁ κ` over `κ ∈ (0, 1)`, achieving `ρ^* = β₁ / (1 + β₁)`. -/
theorem isGreatest_nwlaRate_Ioo {β₁ : ℝ} (hβ₁ : 0 < β₁) :
    1 / (1 + β₁) ∈ Ioo (0 : ℝ) 1 ∧ IsGreatest (nwlaRate β₁ '' Ioo (0 : ℝ) 1) (β₁ / (1 + β₁)) := by
  have hden : 0 < 1 + β₁ := by linarith
  have hmem : 1 / (1 + β₁) ∈ Ioo (0 : ℝ) 1 := ⟨div_pos one_pos hden, (div_lt_one hden).mpr (by
    linarith)⟩
  refine ⟨hmem, ⟨⟨_, hmem, (nwlaRate_eq_optimal_iff hβ₁ _).mpr rfl⟩, ?_⟩⟩
  rintro _ ⟨κ, _, rfl⟩; rw [nwlaRate_apply]; rcases le_total κ (1 / (1 + β₁)) with hle | hge
  · exact (min_le_left _ _).trans ((mul_le_mul_of_nonneg_right hle hβ₁.le).trans_eq (by ring))
  · exact (min_le_right _ _).trans ((sub_le_sub_left hge 1).trans_eq (by
      field_simp [hden.ne']; ring))

/-- **Example IV.1**: for `1 ≤ d` and `0 < γ`, specializing `β₁ = 2γ / (2γ + d)` equates
`nwlaRate (2γ / (2γ + d))` with `kdeWindowRate γ d` and matches `isGreatest_kdeWindowRate_Ioo`. -/
theorem kde_nwlaRate_optimal_eq {d : ℕ} (hd : 1 ≤ d) {γ : ℝ} (hγ : 0 < γ) :
    nwlaRate (2 * γ / (2 * γ + (d : ℝ))) = kdeWindowRate γ d ∧
      1 / (1 + 2 * γ / (2 * γ + (d : ℝ))) = (2 * γ + (d : ℝ)) / (4 * γ + (d : ℝ)) ∧
      (2 * γ / (2 * γ + (d : ℝ))) / (1 + 2 * γ / (2 * γ + (d : ℝ))) = 2 * γ / (4 * γ + (d : ℝ)) ∧
      IsGreatest (nwlaRate (2 * γ / (2 * γ + (d : ℝ))) '' Ioo (0 : ℝ) 1)
        (2 * γ / (4 * γ + (d : ℝ))) := by
  have hd_pos : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hden2 : 0 < 2 * γ + (d : ℝ) := by linarith
  have hden4 : 0 < 4 * γ + (d : ℝ) := by linarith
  have hfn : nwlaRate (2 * γ / (2 * γ + (d : ℝ))) = kdeWindowRate γ d := by
    ext κ; rw [nwlaRate_apply, kdeWindowRate_apply, mul_comm]
  refine ⟨hfn, by field_simp [hden2.ne', hden4.ne']; ring,
    by field_simp [hden2.ne', hden4.ne']; ring, hfn ▸ (isGreatest_kdeWindowRate_Ioo hd hγ).2⟩

/-- **Specialization to polynomial-support MISE bounds**: combining Corollary II.1.1
(`MISERisks.satisfiesWindowBounds_of_polySupportBounds`) with `nwla_asymptotic_optimality_and_rate`
yields asymptotic optimality with second-order rate `nwlaRate (β₃ - β_low) κ` without `hpos₀` or
`β₃ - β_low ≤ 1`. -/
theorem nwla_kde_polySupportBounds_optimality [SigmaFinite μ] {p₀ p₁ : ObsSpace d → ℝ}
    (hp₀ : IsProbDensity μ p₀) (hp₁ : IsProbDensity μ p₁)
    (hI_pos : 0 < (densityKLDiv μ p₁ p₀).toReal) (hI_fin : densityKLDiv μ p₁ p₀ ≠ ⊤)
    {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ} (hT : IsLOODensityEstimator μ T)
    {ζ_low ζ_high : ℕ → ℝ} {κ a A β_low β_high C₃ β₃ M₂ : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) 1)
    (ha : 0 < a) (hA : 0 < A) (hβ_low_nn : 0 ≤ β_low) (hβ_high_nn : 0 ≤ β_high)
    (hβ_low : β_low < β₃ / 2) (hβ_high : β_high < β₃ - 2 * β_low)
    (hC₃ : 0 < C₃) (h_pos : ∀ᶠ w in atTop, 0 < ζ_low w ∧ ζ_low w < ζ_high w)
    (h_low_poly : ∀ᶠ w : ℕ in atTop, a * (w : ℝ) ^ (-β_low) ≤ ζ_low w)
    (h_high_poly : ∀ᶠ w : ℕ in atTop, ζ_high w ≤ A * (w : ℝ) ^ β_high)
    (h_supp : ∀ᶠ w in atTop, ∀ n, w < n → ∀ᵐ ω ∂iidSeqMeasure μ p₁,
      (∀ x ∈ Function.support p₁, ζ_low w ≤ p₁ x ∧ p₁ x ≤ ζ_high w ∧
        ζ_low w ≤ windowEstimate T w n ω x ∧ windowEstimate T w n ω x ≤ ζ_high w) ∧
      Function.support (windowEstimate T w n ω) ⊆ Function.support p₁)
    (h_mise : ∀ᶠ w in atTop, ∀ n, w < n →
      mise μ p₁ T w n ≤ ENNReal.ofReal (C₃ / (w : ℝ) ^ β₃)) (hM2_nn : 0 ≤ M₂)
    (hM2_int : Integrable (fun x ↦ (Real.log (p₁ x / p₀ x)) ^ 2) (densityMeasure μ p₁))
    (hM2_le : ∫ x, (Real.log (p₁ x / p₀ x)) ^ 2 ∂densityMeasure μ p₁ ≤ M₂) :
    let w : ℝ → ℕ := fun α ↦ Nat.floor (|Real.log α| ^ κ)
    let I := (densityKLDiv μ p₁ p₀).toReal
    (∀ᶠ α in 𝓝[>] (0 : ℝ), 1 ≤ w α ∧
      nwlaStoppingTime p₀ T (w α) |Real.log α| ∈ falseAlarmClass μ p₀ α) ∧
    Asymptotics.IsEquivalent (𝓝[>] 0) (fun α ↦ (minimaxWADD μ p₀ p₁ α).toReal)
      (fun α ↦ |Real.log α| / I) ∧
    Asymptotics.IsEquivalent (𝓝[>] 0) (fun α ↦ (wadd μ p₀ p₁
      (nwlaStoppingTime p₀ T (w α) |Real.log α|)).toReal) (fun α ↦ |Real.log α| / I) ∧
    ∃ C > 0, ∀ᶠ α in 𝓝[>] (0 : ℝ),
      wadd μ p₀ p₁ (nwlaStoppingTime p₀ T (w α) |Real.log α|) ≠ ⊤ ∧
      (wadd μ p₀ p₁ (nwlaStoppingTime p₀ T (w α) |Real.log α|)).toReal ≤
        (|Real.log α| / I) * (1 + C * |Real.log α| ^ (-nwlaRate (β₃ - β_low) κ)) := by
  let ϱ : ℝ := (β₃ - 2 * β_low - β_high) / 2
  obtain ⟨hkl, _, C₂, _, hm2, _⟩ := satisfiesWindowBounds_of_polySupportBounds hp₁ hT ha hA
    hβ_low_nn hβ_high_nn hβ_low hβ_high hC₃ (show 0 < ϱ by dsimp [ϱ]; linarith)
    h_pos h_low_poly h_high_poly h_supp h_mise
  simpa only [nwlaRate_apply] using nwla_asymptotic_optimality_and_rate hp₀ hp₁ hI_pos hI_fin
    hT hκ (div_nonneg hC₃.le ha.le) (by linarith : 0 < β₃ - β_low)
    (by dsimp [ϱ]; linarith : 0 < β₃ - 2 * β_low - β_high - ϱ) hkl hm2 hM2_nn hM2_int hM2_le

end Papers.arxiv_2311_15128

end
