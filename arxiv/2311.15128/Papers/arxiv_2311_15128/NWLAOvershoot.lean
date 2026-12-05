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

public import Papers.arxiv_2311_15128.NWLAOvershootHelpers

import PaperLib.Statistics.Sequential.WaldIdentity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2311_15128.SequentialHelpers

/-!
# Sharp O(1) Renewal Overshoot Delay Bound for NWLA-CuSum

Proves the sharp O(1) renewal overshoot tail bound (`nwla_overshoot_tail_le`) and the main delay
bound (`nwla_delay_o1_overshoot_bound`) for the unreflected NWLA-CuSum stopping time under arbitrary
KL convergence exponent `β₁ > 0` (`main.tex`, Theorem IV.1).
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2311_15128

local notation "ObsSpace " d:arg => EuclideanSpace ℝ (Fin d)
local notation "TrajSpace " d:arg => ℕ → EuclideanSpace ℝ (Fin d)
variable {d : ℕ} {μ : Measure (ObsSpace d)}

/-- Large-overshoot tail bound `E[Z_pos · 1_{L ≤ K₀, Z > M_cut}]` by Fubini conditioning on the
last observation `X_{m - 1}` and renewal counting over `(b - K₀ - φ₁ x, b]`. -/
theorem nwla_overshoot_tail_le {p₀ p₁ : ObsSpace d → ℝ}
    (hp₀ : IsProbDensity μ p₀) (hp₁ : IsProbDensity μ p₁) (hI_fin : densityKLDiv μ p₁ p₀ ≠ ⊤)
    (hI_pos : 0 < (densityKLDiv μ p₁ p₀).toReal)
    {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ} (hT : IsLOODensityEstimator μ T)
    {w : ℕ} (hw : 1 ≤ w)
    (hpos_w : ∀ᵐ ω ∂iidSeqMeasure μ p₁, 0 < windowEstimate T w (w + 1) ω (seqObs d (w + 1) ω))
    {c_kl M₂ : ℝ} (hc_kl_nn : 0 ≤ c_kl)
    (hIhat_34 : 3 / 4 * (densityKLDiv μ p₁ p₀).toReal ≤ nwlaMeanDrift μ p₀ p₁ T w)
    (hint_Zhat : Integrable (nwlaIncrement p₀ T w (w + 1)) (iidSeqMeasure μ p₁))
    (hZ_seq_int : ∀ n, Integrable (fun ω ↦ Real.log (p₁ (seqObs d n ω) / p₀ (seqObs d n ω)))
      (iidSeqMeasure μ p₁))
    (hM2_nn : 0 ≤ M₂)
    (hM2_int : Integrable (fun x ↦ (Real.log (p₁ x / p₀ x)) ^ 2) (densityMeasure μ p₁))
    (hM2_le : ∫ x, (Real.log (p₁ x / p₀ x)) ^ 2 ∂densityMeasure μ p₁ ≤ M₂)
    (b : ℝ) :
    let P₁ := iidSeqMeasure μ p₁
    let I := (densityKLDiv μ p₁ p₀).toReal
    let Ihat := nwlaMeanDrift μ p₀ p₁ T w
    let M_cut := max (4 * M₂ / I) 1
    let τ_u := nwlaUnreflectedStoppingTime p₀ T w
    let σ (ω : TrajSpace d) : ℕ := (τ_u b ω).untopA
    let y (a : ℝ) : ℝ := (∫⁻ ω, ENat.toENNReal (τ_u a ω) ∂P₁).toReal
    let K₀ : ℝ := 2 * Real.log (y b + 2)
    let Z (n : ℕ) (ω : TrajSpace d) : ℝ := Real.log (p₁ (seqObs d n ω) / p₀ (seqObs d n ω))
    let L := nwlaIncrement p₁ T w
    let Z_pos (ω : TrajSpace d) : ℝ := max (Z (σ ω) ω) 0
    let EZ : ℝ := ∫ ω, Z_pos ω ∂P₁
    let EL : ℝ := ∫ ω, max (L (σ ω) ω) 0 ∂P₁
    let R_neg : ℝ := 1 + 2 * Real.sqrt (((w + 1 : ℕ) : ℝ) * c_kl * (y b + 1)) + c_kl * (y b + 1)
    (hZ_sig_int : Integrable (fun ω ↦ Z (σ ω) ω) P₁) →
    (hy_diff_le : ∀ a : ℝ, a ≤ b → y b - y a ≤ (b - a + EZ + EL + R_neg) / Ihat) →
    ∫ ω in {ω | L (σ ω) ω ≤ K₀ ∧ M_cut < Z (σ ω) ω}, Z_pos ω ∂P₁ ≤
      I / 4 + 1 / 3 * (K₀ + EZ + EL + R_neg) + 4 / (3 * I) * M₂ := by
  intro P₁ I Ihat M_cut τ_u σ y K₀ Z L Z_pos EZ EL R_neg hZ_sig_int hy_diff_le
  let ν₁ := densityMeasure μ p₁
  let _ := hp₁.isProbabilityMeasure_iidSeqMeasure; let _ := hp₁.isProbabilityMeasure_densityMeasure
  have hIhat_pos : 0 < Ihat := (mul_pos (by norm_num) hI_pos).trans_le hIhat_34
  let φ₁ : ObsSpace d → ℝ := fun x ↦ Real.log (p₁ x / p₀ x)
  have hφ₁_m : Measurable φ₁ := Real.measurable_log.comp (hp₁.measurable.div hp₀.measurable)
  have hZ_m (n : ℕ) : Measurable (Z n) := hφ₁_m.comp (measurable_seqObs d n)
  have hL_m (n : ℕ) := measurable_nwlaIncrement_self hp₁.measurable hT (n := n) hw
  have hτ_st (a : ℝ) := isStoppingTime_nwlaUnreflectedStoppingTime hp₀.measurable hT hw a
  have hτ_int (a : ℝ) := lintegral_nwlaUnreflectedStoppingTime_ne_top hp₀.measurable hp₁ hT hw
    hIhat_pos hint_Zhat a
  have hae_fin (a : ℝ) := (hτ_st a).ae_ne_top_of_lintegral_toENNReal_ne_top (hτ_int a)
  have hy_nn (a : ℝ) : 0 ≤ y a := ENNReal.toReal_nonneg
  have hK₀_nn : 0 ≤ K₀ := mul_nonneg zero_le_two (Real.log_nonneg (by linarith [hy_nn b]))
  have hEZ0 : 0 ≤ EZ := integral_nonneg fun _ ↦ le_max_right _ _
  have hEL0 : 0 ≤ EL := integral_nonneg fun _ ↦ le_max_right _ _
  have hR0 : 0 ≤ R_neg := by dsimp only [R_neg]; positivity
  have hM0 : 0 < M_cut := by positivity
  let E_tail : Set (TrajSpace d) := {ω | L (σ ω) ω ≤ K₀ ∧ M_cut < Z (σ ω) ω}
  have hE_m : MeasurableSet E_tail := (measurableSet_le (measurable_nat_stopped hL_m
    (hτ_st b).measurable') measurable_const).inter (measurableSet_lt measurable_const
    (measurable_nat_stopped hZ_m (hτ_st b).measurable'))
  let T_φ : Set (ObsSpace d) := {x | M_cut < φ₁ x}
  have hT_m : MeasurableSet T_φ := measurableSet_lt measurable_const hφ₁_m
  have hφ_tail_int : Integrable (T_φ.indicator φ₁) ν₁ := by
    have h2 : Integrable φ₁ ν₁ := by
      dsimp only [ν₁]; rw [← map_seqObs_iidSeqMeasure hp₁ 1]
      exact (integrable_map_measure hφ₁_m.aestronglyMeasurable
        (measurable_seqObs d 1).aemeasurable).mpr (hZ_seq_int 1)
    exact h2.indicator hT_m
  have hφ_tail_le : ∫ x in T_φ, φ₁ x ∂ν₁ ≤ I / 4 := by
    have hpt : T_φ.indicator φ₁ ≤ fun x ↦ (1 / M_cut) * (φ₁ x) ^ 2 := fun x ↦ by
      dsimp only
      by_cases hx : x ∈ T_φ
      · rw [Set.indicator_of_mem hx]
        have hxM : M_cut < φ₁ x := hx
        rw [one_div_mul_eq_div, le_div_iff₀ hM0, sq]
        exact mul_le_mul_of_nonneg_left hxM.le (by linarith)
      · rw [Set.indicator_of_notMem hx]; positivity
    rw [← integral_indicator hT_m]
    refine (integral_mono hφ_tail_int (hM2_int.const_mul _) hpt).trans ?_
    rw [integral_const_mul]
    rcases eq_or_lt_of_le hM2_nn with h0 | hpos
    · have h0' : ∫ x, (φ₁ x) ^ 2 ∂ν₁ ≤ 0 := hM2_le.trans_eq h0.symm
      have : (1 / M_cut) * ∫ x, (φ₁ x) ^ 2 ∂ν₁ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) h0'
      linarith
    · calc (1 / M_cut) * ∫ x, (φ₁ x) ^ 2 ∂ν₁
          ≤ (1 / (4 * M₂ / I)) * M₂ :=
            mul_le_mul (one_div_le_one_div_of_le (by positivity) (le_max_left _ _)) hM2_le
              (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
        _ = I / 4 := by field_simp [hpos.ne', hI_pos.ne']
  have hM2_tail_le : ∫ x in T_φ, (φ₁ x) ^ 2 ∂ν₁ ≤ M₂ :=
    (setIntegral_le_integral hM2_int (Eventually.of_forall fun _ ↦ sq_nonneg _)).trans hM2_le
  have hae_incr : ∀ᵐ ω ∂P₁, ∀ n, w < n → nwlaIncrement p₀ T w n ω = Z n ω + L n ω :=
    ae_all_iff.mpr fun n ↦ if hwn : w < n then (ae_nwlaIncrement_eq_add hp₀ hp₁ hI_fin hT hw
      hpos_w hwn).mono fun _ h _ ↦ h else Eventually.of_forall fun _ h ↦ absurd h hwn
  have hpart_tail : E_tail.indicator (fun ω ↦ ENNReal.ofReal (Z (σ ω) ω)) =ᵐ[P₁]
      fun ω ↦ ∑' m : ℕ, (E_tail ∩ {ω' | τ_u b ω' = (m : WithTop ℕ)}).indicator
        (fun ω' ↦ ENNReal.ofReal (Z m ω')) ω :=
    (hae_fin b).mono fun ω hω ↦ by
      obtain ⟨m₀, hm₀⟩ := WithTop.ne_top_iff_exists.mp hω
      have hσ : σ ω = m₀ := by dsimp only [σ, τ_u]; rw [← hm₀]; rfl
      have hterm (m : ℕ) : (E_tail ∩ {ω' | τ_u b ω' = (m : WithTop ℕ)}).indicator
          (fun ω' ↦ ENNReal.ofReal (Z m ω')) ω =
          if m = m₀ then E_tail.indicator (fun ω' ↦ ENNReal.ofReal (Z m₀ ω')) ω else 0 := by
        by_cases hm : m = m₀
        · subst hm
          have heq_t : τ_u b ω = (m : WithTop ℕ) := hm₀.symm
          by_cases hE : ω ∈ E_tail
          · have hmem : ω ∈ E_tail ∩ {ω' | τ_u b ω' = (m : WithTop ℕ)} := ⟨hE, heq_t⟩
            rw [Set.indicator_of_mem hmem, ite_eq_left rfl, Set.indicator_of_mem hE]
          · have hnm : ω ∉ E_tail ∩ {ω' | τ_u b ω' = (m : WithTop ℕ)} := fun h ↦ hE h.1
            rw [Set.indicator_of_notMem hnm, ite_eq_left rfl, Set.indicator_of_notMem hE]
        · have hnm : ω ∉ E_tail ∩ {ω' | τ_u b ω' = (m : WithTop ℕ)} := fun h ↦
            hm (Nat.cast_injective (h.2.symm.trans hm₀.symm))
          rw [Set.indicator_of_notMem hnm, ite_eq_right hm]
      simp_rw [hterm, tsum_ite_eq]; by_cases hE : ω ∈ E_tail <;> simp [hE, hσ]
  have hm_part (m : ℕ) : Measurable ((E_tail ∩ {ω' | τ_u b ω' = (m : WithTop ℕ)}).indicator
      (fun ω' ↦ ENNReal.ofReal (Z m ω'))) :=
    ((hZ_m m).ennreal_ofReal).indicator (hE_m.inter ((hτ_st b).measurable'
      (measurableSet_singleton _)))
  have htsum_part : ∫⁻ ω in E_tail, ENNReal.ofReal (Z (σ ω) ω) ∂P₁ =
      ∑' m : ℕ, ∫⁻ ω in E_tail ∩ {ω' | τ_u b ω' = (m : WithTop ℕ)}, ENNReal.ofReal (Z m ω) ∂P₁ := by
    rw [← lintegral_indicator hE_m, lintegral_congr_ae hpart_tail,
      lintegral_tsum fun m ↦ (hm_part m).aemeasurable]
    exact tsum_congr fun m ↦ lintegral_indicator (hE_m.inter ((hτ_st b).measurable'
      (measurableSet_singleton _))) _
  let M_pre (m : ℕ) (ω : TrajSpace d) : ℝ :=
    if h : w + 1 < m then (Finset.Ioc w (m - 1)).sup'
      ⟨m - 1, Finset.mem_Ioc.mpr ⟨by omega, le_rfl⟩⟩ (fun k ↦ nwlaUnreflectedWalk p₀ T w k ω)
    else 0
  have hM_pre_filt (m : ℕ) : Measurable[obsFiltration d (m - 1)] (M_pre m) := by
    dsimp only [M_pre]; split_ifs with h
    · let hs : (Finset.Ioc w (m - 1)).Nonempty := ⟨m - 1, Finset.mem_Ioc.mpr ⟨by omega, le_rfl⟩⟩
      rw [show (fun ω : TrajSpace d ↦ (Finset.Ioc w (m - 1)).sup' hs
          (fun k ↦ nwlaUnreflectedWalk p₀ T w k ω)) =
          (Finset.Ioc w (m - 1)).sup' hs (fun k ω ↦ nwlaUnreflectedWalk p₀ T w k ω) from
        funext fun ω ↦ (Finset.sup'_apply (C := fun _ : TrajSpace d ↦ ℝ) hs _ ω).symm]
      exact Finset.sup'_induction hs _
        (p := fun f : TrajSpace d → ℝ ↦ Measurable[obsFiltration d (m - 1)] f)
        (fun _ hf _ hg ↦ Measurable.sup hf hg) fun k hk ↦
        (measurable_nwlaUnreflectedWalk_obsFiltration' hp₀.measurable hT hw k).mono
          ((obsFiltration d).mono (Finset.mem_Ioc.mp hk).2) le_rfl
    · exact @measurable_const ℝ (TrajSpace d) _ (obsFiltration d (m - 1)) 0
  have hM_pre_iff (m : ℕ) (hm : w + 1 < m) (a : ℝ) (ω : TrajSpace d) :
      τ_u a ω ≤ ((m - 1 : ℕ) : WithTop ℕ) ↔ a ≤ M_pre m ω := by
    rw [nwlaUnreflectedStoppingTime_le_iff]; dsimp only [M_pre]; rw [dite_eq_left hm]
    refine ⟨fun ⟨k, hkm, hwk, hak⟩ ↦ hak.trans (Finset.le_sup'
        (fun k ↦ nwlaUnreflectedWalk p₀ T w k ω) (Finset.mem_Ioc.mpr ⟨hwk, hkm⟩)), fun ha ↦ ?_⟩
    obtain ⟨k, hk, hak⟩ := (Finset.le_sup'_iff _).mp ha
    exact ⟨k, (Finset.mem_Ioc.mp hk).2, (Finset.mem_Ioc.mp hk).1, hak⟩
  let J_m (m : ℕ) (x : ObsSpace d) : ℝ≥0∞ :=
    if w + 1 < m then P₁ {ω | ((m : ℕ) : WithTop ℕ) ≤ τ_u b ω ∧ b - K₀ - φ₁ x ≤ M_pre m ω}
    else if m = w + 1 then 1 else 0
  have hJ_meas (m : ℕ) : Measurable (J_m m) := by
    by_cases hm : w + 1 < m
    · let A_m : Set (TrajSpace d) := {ω | ((m : ℕ) : WithTop ℕ) ≤ τ_u b ω}
      have hA_filt : MeasurableSet[obsFiltration d (m - 1)] A_m := by
        have heq : A_m = {ω | τ_u b ω ≤ ((m - 1 : ℕ) : WithTop ℕ)}ᶜ := by
          ext ω; simp only [A_m, mem_compl_iff, mem_ofPred_eq, not_le]
          cases τ_u b ω with
          | top => simp
          | coe k =>
            change ((m : ℕ) : WithTop ℕ) ≤ (k : WithTop ℕ) ↔
              ((m - 1 : ℕ) : WithTop ℕ) < (k : WithTop ℕ)
            rw [Nat.cast_le, Nat.cast_lt]; omega
        rw [heq]; exact ((hτ_st b) (m - 1)).compl
      let π : TrajSpace d → (Fin (m - 1) → ObsSpace d) := fun ω i ↦ ω i.1
      have hπ_m : Measurable π := Measurable.of_eval fun i ↦ measurable_pi_apply i.1
      obtain ⟨S, hS_m, hA_eq⟩ := (obsFiltration_eq_comap_finPi' d (m - 1) ▸ hA_filt :
        MeasurableSet[MeasurableSpace.comap π inferInstance] A_m)
      obtain ⟨g_m, hg_m, hM_eq⟩ := ((hM_pre_filt m).mono
        (obsFiltration_eq_comap_finPi' d (m - 1)).le le_rfl).exists_eq_measurable_comp
      let S_ind : Set ((Fin (m - 1) → ObsSpace d) × ObsSpace d) :=
        Prod.fst ⁻¹' S ∩ {z | b - K₀ - φ₁ z.2 ≤ g_m z.1}
      let ind : (Fin (m - 1) → ObsSpace d) × ObsSpace d → ℝ≥0∞ := S_ind.indicator (fun _ ↦ 1)
      have hS_ind_m : MeasurableSet S_ind := (hS_m.preimage measurable_fst).inter
        (measurableSet_le ((measurable_const.sub measurable_const).sub
          (hφ₁_m.comp measurable_snd)) (hg_m.comp measurable_fst))
      have hind_m : Measurable ind := measurable_const.indicator hS_ind_m
      have hJ_eq (x : ObsSpace d) : J_m m x = ∫⁻ u, ind (u, x) ∂(P₁.map π) := by
        dsimp only [J_m]; rw [ite_eq_left hm]
        have hset_pre : {ω : TrajSpace d | ((m : ℕ) : WithTop ℕ) ≤ τ_u b ω ∧
            b - K₀ - φ₁ x ≤ M_pre m ω} = π ⁻¹' {u | u ∈ S ∧ b - K₀ - φ₁ x ≤ g_m u} := by
          have hA_mem : ∀ ω, (((m : ℕ) : WithTop ℕ) ≤ τ_u b ω) ↔ π ω ∈ S := fun ω ↦ by
            change ω ∈ A_m ↔ _; rw [← hA_eq]; rfl
          ext ω; simp only [mem_preimage, mem_ofPred_eq, hA_mem, hM_eq]; rfl
        have hs_m : MeasurableSet {u : Fin (m - 1) → ObsSpace d |
            u ∈ S ∧ b - K₀ - φ₁ x ≤ g_m u} :=
          hS_m.inter (measurableSet_le measurable_const hg_m)
        rw [hset_pre, ← Measure.map_apply hπ_m hs_m, ← lintegral_indicator_one hs_m]
        refine lintegral_congr fun u ↦ ?_
        dsimp only [ind]; by_cases hu : u ∈ S ∧ b - K₀ - φ₁ x ≤ g_m u
        · have hu' : (u, x) ∈ S_ind := ⟨hu.1, hu.2⟩
          rw [Set.indicator_of_mem hu', Set.indicator_of_mem hu, Pi.one_apply]
        · have hu' : (u, x) ∉ S_ind := fun h ↦ hu ⟨h.1, h.2⟩
          rw [Set.indicator_of_notMem hu', Set.indicator_of_notMem hu]
      have hJ_fun : J_m m = fun x ↦ ∫⁻ u, ind (u, x) ∂(P₁.map π) := funext hJ_eq
      rw [hJ_fun]; exact hind_m.lintegral_prod_left'
    · have hJ_fun : J_m m = fun _ ↦ if m = w + 1 then 1 else 0 := funext fun _ ↦ by
        dsimp only [J_m]; rw [ite_eq_right hm]
      rw [hJ_fun]; exact measurable_const
  have hm_le (m : ℕ) :
      ∫⁻ ω in E_tail ∩ {ω' | τ_u b ω' = (m : WithTop ℕ)}, ENNReal.ofReal (Z m ω) ∂P₁ ≤
        ∫⁻ x, T_φ.indicator (fun x' ↦ ENNReal.ofReal (φ₁ x') * J_m m x') x ∂ν₁ := by
    by_cases hmw : m ≤ w
    · have hemp : {ω' : TrajSpace d | τ_u b ω' = (m : WithTop ℕ)} = ∅ :=
        Set.eq_empty_of_forall_notMem fun ω (hω : τ_u b ω = m) ↦ by
          obtain ⟨j, _, hwj, _⟩ := nwlaUnreflectedStoppingTime_le_iff.mp hω.le; omega
      rw [hemp, Set.inter_empty, setLIntegral_empty]; exact zero_le
    · have hwm : w < m := not_le.mp hmw
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hwm) with rfl | hm_gt
      · have hsub : E_tail ∩ {ω' | τ_u b ω' = ((w + 1 : ℕ) : WithTop ℕ)} ⊆
            {ω' | seqObs d (w + 1) ω' ∈ T_φ} := fun ω ⟨hE, hω⟩ ↦ by
          have hσ : σ ω = w + 1 := by dsimp only [σ]; rw [hω]; rfl
          simpa [E_tail, hσ, Z, T_φ] using hE.2
        have hJ_eq (x : ObsSpace d) : J_m (w + 1) x = 1 := by
          dsimp only [J_m]; rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl]
        calc ∫⁻ ω in E_tail ∩ {ω' | τ_u b ω' = ((w + 1 : ℕ) : WithTop ℕ)},
              ENNReal.ofReal (Z (w + 1) ω) ∂P₁
            ≤ ∫⁻ ω in {ω' | seqObs d (w + 1) ω' ∈ T_φ},
                ENNReal.ofReal (φ₁ (seqObs d (w + 1) ω)) ∂P₁ := lintegral_mono_set hsub
          _ = ∫⁻ x in T_φ, ENNReal.ofReal (φ₁ x) ∂ν₁ := by
              dsimp only [ν₁]
              rw [← map_seqObs_iidSeqMeasure hp₁ (w + 1)]
              exact (setLIntegral_map hT_m hφ₁_m.ennreal_ofReal (measurable_seqObs d (w + 1))).symm
          _ = ∫⁻ x, T_φ.indicator (fun x' ↦ ENNReal.ofReal (φ₁ x') * J_m (w + 1) x') x ∂ν₁ := by
              rw [← lintegral_indicator hT_m]; refine lintegral_congr fun x ↦ ?_
              by_cases hx : x ∈ T_φ
              · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, hJ_eq x, mul_one]
              · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
      · let A_m : Set (TrajSpace d) := {ω | ((m : ℕ) : WithTop ℕ) ≤ τ_u b ω}
        have hA_filt : MeasurableSet[obsFiltration d (m - 1)] A_m := by
          have heq : A_m = {ω | τ_u b ω ≤ ((m - 1 : ℕ) : WithTop ℕ)}ᶜ := by
            ext ω; simp only [A_m, mem_compl_iff, mem_ofPred_eq, not_le]
            cases τ_u b ω with
            | top => simp
            | coe k =>
              change ((m : ℕ) : WithTop ℕ) ≤ (k : WithTop ℕ) ↔
                ((m - 1 : ℕ) : WithTop ℕ) < (k : WithTop ℕ)
              rw [Nat.cast_le, Nat.cast_lt]; omega
          rw [heq]; exact ((hτ_st b) (m - 1)).compl
        let π : TrajSpace d → (Fin (m - 1) → ObsSpace d) := fun ω i ↦ ω i.1
        have hπ_m : Measurable π := Measurable.of_eval fun i ↦ measurable_pi_apply i.1
        obtain ⟨S, hS_m, hA_eq⟩ := (obsFiltration_eq_comap_finPi' d (m - 1) ▸ hA_filt :
          MeasurableSet[MeasurableSpace.comap π inferInstance] A_m)
        obtain ⟨g_m, hg_m, hM_eq⟩ := ((hM_pre_filt m).mono
          (obsFiltration_eq_comap_finPi' d (m - 1)).le le_rfl).exists_eq_measurable_comp
        let S_H : Set ((Fin (m - 1) → ObsSpace d) × ObsSpace d) :=
          Prod.fst ⁻¹' S ∩ ({z | b - K₀ - φ₁ z.2 ≤ g_m z.1} ∩ {z | M_cut < φ₁ z.2})
        let H_m : (Fin (m - 1) → ObsSpace d) × ObsSpace d → ℝ≥0∞ :=
          S_H.indicator (fun z ↦ ENNReal.ofReal (φ₁ z.2))
        have hS_H_m : MeasurableSet S_H := (hS_m.preimage measurable_fst).inter
          ((measurableSet_le ((measurable_const.sub measurable_const).sub
            (hφ₁_m.comp measurable_snd)) (hg_m.comp measurable_fst)).inter
            (measurableSet_lt measurable_const (hφ₁_m.comp measurable_snd)))
        have hH_m : Measurable H_m := (hφ₁_m.comp measurable_snd).ennreal_ofReal.indicator hS_H_m
        have hae_dom : (E_tail ∩ {ω' | τ_u b ω' = (m : WithTop ℕ)}).indicator
            (fun ω' ↦ ENNReal.ofReal (Z m ω')) ≤ᵐ[P₁] fun ω ↦ H_m (π ω, ω (m - 1)) := by
          filter_upwards [hae_incr] with ω hinc
          by_cases hω : ω ∈ E_tail ∩ {ω' | τ_u b ω' = (m : WithTop ℕ)}
          · rw [Set.indicator_of_mem hω]
            have hσ : σ ω = m := by dsimp only [σ]; rw [hω.2]; rfl
            have hL_le : L m ω ≤ K₀ := by simpa [E_tail, hσ] using hω.1.1
            have hM_lt : M_cut < φ₁ (ω (m - 1)) := by
              simpa [E_tail, hσ, Z, seqObs_def] using hω.1.2
            have hb_le : b ≤ nwlaUnreflectedWalk p₀ T w m ω := by
              obtain ⟨j, hjm, hwj, hbj⟩ := nwlaUnreflectedStoppingTime_le_iff.mp hω.2.le
              have hτ_le_j : τ_u b ω ≤ (j : WithTop ℕ) := sInf_le ⟨j, ⟨hwj, hbj⟩, rfl⟩
              obtain rfl : m = j := le_antisymm (Nat.cast_le.mp (hω.2 ▸ hτ_le_j)) hjm
              exact hbj
            have hwalk_eq : nwlaUnreflectedWalk p₀ T w m ω =
                nwlaUnreflectedWalk p₀ T w (m - 1) ω + Z m ω + L m ω := by
              have := nwlaUnreflectedWalk_succ_of_gt p₀ T (by omega : w < m - 1 + 1) ω
              rw [show m - 1 + 1 = m by omega] at this; rw [this, hinc m hwm]; ring
            have ha_le : b - K₀ - φ₁ (ω (m - 1)) ≤ M_pre m ω := by
              have hU1 : b - K₀ - φ₁ (ω (m - 1)) ≤ nwlaUnreflectedWalk p₀ T w (m - 1) ω := by
                simp only [Z, seqObs_def] at hwalk_eq; linarith
              refine hU1.trans ?_
              dsimp only [M_pre]; rw [dite_eq_left hm_gt]
              exact Finset.le_sup' (fun k ↦ nwlaUnreflectedWalk p₀ T w k ω)
                (Finset.mem_Ioc.mpr ⟨by omega, le_rfl⟩)
            have hS_mem : π ω ∈ S := by
              have hA : ω ∈ A_m := hω.2.symm.le; rw [← hA_eq] at hA; exact hA
            have hg_eq : b - K₀ - φ₁ (ω (m - 1)) ≤ g_m (π ω) := by
              simpa [hM_eq] using ha_le
            have hH_mem : (π ω, ω (m - 1)) ∈ S_H := ⟨hS_mem, hg_eq, hM_lt⟩
            dsimp only [H_m]; rw [Set.indicator_of_mem hH_mem]; rfl
          · rw [Set.indicator_of_notMem hω]; exact zero_le
        have hA_mem : ∀ ω, (((m : ℕ) : WithTop ℕ) ≤ τ_u b ω) ↔ π ω ∈ S := fun ω ↦ by
          change ω ∈ A_m ↔ _; rw [← hA_eq]; rfl
        have hinner_eq (x : ObsSpace d) : ∫⁻ u, H_m (u, x) ∂(P₁.map π) =
            T_φ.indicator (fun x' ↦ ENNReal.ofReal (φ₁ x') * J_m m x') x := by
          by_cases hx : x ∈ T_φ
          · have hxM : M_cut < φ₁ x := hx
            rw [Set.indicator_of_mem hx]
            have hset_eq : (fun u ↦ H_m (u, x)) = {u | u ∈ S ∧ b - K₀ - φ₁ x ≤ g_m u}.indicator
                (fun _ ↦ ENNReal.ofReal (φ₁ x)) := by
              ext u; dsimp only [H_m]
              by_cases hu : u ∈ S ∧ b - K₀ - φ₁ x ≤ g_m u
              · have hu' : (u, x) ∈ S_H := ⟨hu.1, hu.2, hxM⟩
                rw [Set.indicator_of_mem hu', Set.indicator_of_mem hu]
              · have hu' : (u, x) ∉ S_H := fun h ↦ hu ⟨h.1, h.2.1⟩
                rw [Set.indicator_of_notMem hu', Set.indicator_of_notMem hu]
            have hs_m : MeasurableSet {u : Fin (m - 1) → ObsSpace d |
                u ∈ S ∧ b - K₀ - φ₁ x ≤ g_m u} :=
              hS_m.inter (measurableSet_le measurable_const hg_m)
            rw [hset_eq, lintegral_indicator_const hs_m]
            dsimp only [J_m]; rw [ite_eq_left hm_gt]; congr 1
            have hpre : π ⁻¹' {u | u ∈ S ∧ b - K₀ - φ₁ x ≤ g_m u} =
                {ω | ((m : ℕ) : WithTop ℕ) ≤ τ_u b ω ∧ b - K₀ - φ₁ x ≤ M_pre m ω} := by
              ext ω; simp only [mem_preimage, mem_ofPred_eq, hA_mem, hM_eq]; rfl
            rw [Measure.map_apply hπ_m hs_m, hpre]
          · have hxM : ¬ M_cut < φ₁ x := hx
            rw [Set.indicator_of_notMem hx]
            have h0 : (fun u ↦ H_m (u, x)) = fun _ ↦ 0 := funext fun u ↦ by
              have hnm : (u, x) ∉ S_H := fun h ↦ hxM h.2.2
              dsimp only [H_m]; rw [Set.indicator_of_notMem hnm]
            rw [h0, lintegral_zero]
        calc ∫⁻ ω in E_tail ∩ {ω' | τ_u b ω' = (m : WithTop ℕ)}, ENNReal.ofReal (Z m ω) ∂P₁
            = ∫⁻ ω, (E_tail ∩ {ω' | τ_u b ω' = (m : WithTop ℕ)}).indicator
                (fun ω' ↦ ENNReal.ofReal (Z m ω')) ω ∂P₁ :=
              (lintegral_indicator (hE_m.inter ((hτ_st b).measurable'
                (measurableSet_singleton _))) _).symm
          _ ≤ ∫⁻ ω, H_m (π ω, ω (m - 1)) ∂P₁ := lintegral_mono_ae hae_dom
          _ = ∫⁻ z, H_m z ∂((P₁.map π).prod ν₁) := by
              rw [← map_prefix_prod_eval_iidSeqMeasure' hp₁ (m - 1),
                lintegral_map hH_m (hπ_m.prodMk (measurable_pi_apply (m - 1)))]
          _ = ∫⁻ x, (∫⁻ u, H_m (u, x) ∂(P₁.map π)) ∂ν₁ :=
              lintegral_prod_symm H_m hH_m.aemeasurable
          _ = ∫⁻ x, T_φ.indicator (fun x' ↦ ENNReal.ofReal (φ₁ x') * J_m m x') x ∂ν₁ :=
              lintegral_congr hinner_eq
  have hsum_J_le (x : ObsSpace d) (hx : x ∈ T_φ) :
      (∑' m : ℕ, J_m m x) ≤ ENNReal.ofReal (1 + (K₀ + φ₁ x + EZ + EL + R_neg) / Ihat) := by
    let a : ℝ := b - K₀ - φ₁ x
    have hxM : M_cut < φ₁ x := hx
    have hab : a ≤ b := by dsimp only [a]; linarith
    have hcount_le : (∑' m : ℕ, if w + 1 < m then P₁ {ω | ((m : ℕ) : WithTop ℕ) ≤ τ_u b ω ∧
          b - K₀ - φ₁ x ≤ M_pre m ω} else 0) ≤ ENNReal.ofReal (y b - y a) := by
      have hmeas_ind (m : ℕ) : Measurable (fun ω : TrajSpace d ↦
          if w + 1 < m then ({ω' | ((m : ℕ) : WithTop ℕ) ≤ τ_u b ω' ∧
            b - K₀ - φ₁ x ≤ M_pre m ω'}).indicator (1 : TrajSpace d → ℝ≥0∞) ω else 0) := by
        by_cases hm : w + 1 < m
        · simp_rw [ite_eq_left hm]
          exact measurable_const.indicator ((measurableSet_le measurable_const
            (hτ_st b).measurable').inter (measurableSet_le measurable_const
            ((hM_pre_filt m).mono ((obsFiltration d).le (m - 1)) le_rfl)))
        · simp_rw [ite_eq_right hm]; exact measurable_const
      have hsum_eq : (∑' m : ℕ, if w + 1 < m then P₁ {ω | ((m : ℕ) : WithTop ℕ) ≤ τ_u b ω ∧
            b - K₀ - φ₁ x ≤ M_pre m ω} else 0) =
          ∫⁻ ω, (∑' m : ℕ, if w + 1 < m then ({ω' | ((m : ℕ) : WithTop ℕ) ≤ τ_u b ω' ∧
            b - K₀ - φ₁ x ≤ M_pre m ω'}).indicator (1 : TrajSpace d → ℝ≥0∞) ω else 0) ∂P₁ := by
        rw [lintegral_tsum fun m ↦ (hmeas_ind m).aemeasurable]
        refine tsum_congr fun m ↦ ?_
        by_cases hm : w + 1 < m
        · simp_rw [ite_eq_left hm]
          have hm_set : MeasurableSet {ω' : TrajSpace d |
              ((m : ℕ) : WithTop ℕ) ≤ τ_u b ω' ∧ b - K₀ - φ₁ x ≤ M_pre m ω'} :=
            (measurableSet_le measurable_const (hτ_st b).measurable').inter
              (measurableSet_le measurable_const
                ((hM_pre_filt m).mono ((obsFiltration d).le (m - 1)) le_rfl))
          exact (lintegral_indicator_one hm_set).symm
        · simp_rw [ite_eq_right hm]; simp
      have hpt_count : (fun ω ↦ ∑' m : ℕ, if w + 1 < m then
            ({ω' | ((m : ℕ) : WithTop ℕ) ≤ τ_u b ω' ∧ b - K₀ - φ₁ x ≤ M_pre m ω'}).indicator
              (1 : TrajSpace d → ℝ≥0∞) ω else 0) ≤ᵐ[P₁]
          fun ω ↦ (((τ_u b ω).untopA - (τ_u a ω).untopA : ℕ) : ℝ≥0∞) := by
        filter_upwards [hae_fin a, hae_fin b] with ω ha_f hb_f
        obtain ⟨ma, hma⟩ := WithTop.ne_top_iff_exists.mp ha_f
        obtain ⟨mb, hmb⟩ := WithTop.ne_top_iff_exists.mp hb_f
        have hua : (τ_u a ω).untopA = ma := by dsimp only [τ_u]; rw [← hma]; rfl
        have hub : (τ_u b ω).untopA = mb := by dsimp only [τ_u]; rw [← hmb]; rfl
        rw [hua, hub]
        have hterm (m : ℕ) : (if w + 1 < m then ({ω' | ((m : ℕ) : WithTop ℕ) ≤ τ_u b ω' ∧
              b - K₀ - φ₁ x ≤ M_pre m ω'}).indicator (1 : TrajSpace d → ℝ≥0∞) ω else 0) ≤
            if m ∈ Finset.Ioc ma mb then (1 : ℝ≥0∞) else 0 := by
          by_cases hm : w + 1 < m
          · rw [ite_eq_left hm]
            by_cases hω : ω ∈ {ω' | ((m : ℕ) : WithTop ℕ) ≤ τ_u b ω' ∧
                b - K₀ - φ₁ x ≤ M_pre m ω'}
            · rw [Set.indicator_of_mem hω, Pi.one_apply]
              have h1 : m ≤ mb := Nat.cast_le.mp
                (show (m : WithTop ℕ) ≤ (mb : WithTop ℕ) from hω.1.trans hmb.symm.le)
              have h2 : ma ≤ m - 1 := by
                have hle := (hM_pre_iff m hm a ω).mpr hω.2
                dsimp only [τ_u] at hle; rw [← hma] at hle; exact Nat.cast_le.mp hle
              rw [ite_eq_left (Finset.mem_Ioc.mpr ⟨by omega, h1⟩)]
            · rw [Set.indicator_of_notMem hω]; exact zero_le
          · rw [ite_eq_right hm]; exact zero_le
        calc (∑' m : ℕ, if w + 1 < m then ({ω' | ((m : ℕ) : WithTop ℕ) ≤ τ_u b ω' ∧
                b - K₀ - φ₁ x ≤ M_pre m ω'}).indicator (1 : TrajSpace d → ℝ≥0∞) ω else 0)
            ≤ ∑' m : ℕ, (if m ∈ Finset.Ioc ma mb then (1 : ℝ≥0∞) else 0) :=
              tsum_le_tsum hterm
          _ = ∑ m ∈ Finset.Ioc ma mb, (1 : ℝ≥0∞) := by
              rw [tsum_eq_sum fun m hm ↦ ite_eq_right hm]
              exact Finset.sum_congr rfl fun m hm ↦ ite_eq_left hm
          _ = ((mb - ma : ℕ) : ℝ≥0∞) := by
              rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one]
      have hσ_diff_eq :
          (∫⁻ ω, (((τ_u b ω).untopA - (τ_u a ω).untopA : ℕ) : ℝ≥0∞) ∂P₁) =
            ENNReal.ofReal (y b - y a) := by
        have h1 : (∫⁻ ω, (((τ_u b ω).untopA - (τ_u a ω).untopA : ℕ) : ℝ≥0∞) ∂P₁) +
            ENNReal.ofReal (y a) = ENNReal.ofReal (y b) := by
          have hae_add : (fun ω ↦ (((τ_u b ω).untopA - (τ_u a ω).untopA : ℕ) : ℝ≥0∞) +
                ENat.toENNReal (τ_u a ω)) =ᵐ[P₁] fun ω ↦ ENat.toENNReal (τ_u b ω) := by
            filter_upwards [hae_fin a, hae_fin b] with ω ha_f hb_f
            obtain ⟨ma, hma⟩ := WithTop.ne_top_iff_exists.mp ha_f
            obtain ⟨mb, hmb⟩ := WithTop.ne_top_iff_exists.mp hb_f
            have hle : ma ≤ mb := by
              have h : τ_u a ω ≤ τ_u b ω := by
                refine le_sInf ?_; rintro _ ⟨n, ⟨hwn, hbn⟩, rfl⟩
                exact sInf_le ⟨n, ⟨hwn, hab.trans hbn⟩, rfl⟩
              dsimp only [τ_u] at h; rw [← hma, ← hmb] at h; exact Nat.cast_le.mp h
            have hua : (τ_u a ω).untopA = ma := by dsimp only [τ_u]; rw [← hma]; rfl
            have hub : (τ_u b ω).untopA = mb := by dsimp only [τ_u]; rw [← hmb]; rfl
            rw [hua, hub]; dsimp only [τ_u]; rw [← hma, ← hmb]
            change ((mb - ma : ℕ) : ℝ≥0∞) + ENat.toENNReal (ma : ENat) = ENat.toENNReal (mb : ENat)
            rw [ENat.toENNReal_coe, ENat.toENNReal_coe]; norm_cast; omega
          have hm_d : Measurable (fun ω ↦ (((τ_u b ω).untopA - (τ_u a ω).untopA : ℕ) : ℝ≥0∞)) :=
            measurable_from_nat.comp
              (((measurable_of_countable (fun t : WithTop ℕ ↦ t.untopA)).comp
                (hτ_st b).measurable').sub
              ((measurable_of_countable (fun t : WithTop ℕ ↦ t.untopA)).comp
                (hτ_st a).measurable'))
          rw [ENNReal.ofReal_toReal (hτ_int a), ENNReal.ofReal_toReal (hτ_int b),
            ← lintegral_add_left hm_d, lintegral_congr_ae hae_add]
        have hsub := ENNReal.eq_sub_of_add_eq (ENNReal.ofReal_ne_top (r := y a)) h1
        rw [hsub, ← ENNReal.ofReal_sub (y b) (hy_nn a)]
      exact (hsum_eq.trans_le (lintegral_mono_ae hpt_count)).trans_eq hσ_diff_eq
    have hJ_split : (∑' m : ℕ, J_m m x) ≤ 1 + ∑' m : ℕ, if w + 1 < m then
        P₁ {ω | ((m : ℕ) : WithTop ℕ) ≤ τ_u b ω ∧ b - K₀ - φ₁ x ≤ M_pre m ω} else 0 := by
      have hpt_m (m : ℕ) : J_m m x = (if w + 1 < m then
          P₁ {ω | ((m : ℕ) : WithTop ℕ) ≤ τ_u b ω ∧ b - K₀ - φ₁ x ≤ M_pre m ω} else 0) +
          (if m = w + 1 then (1 : ℝ≥0∞) else 0) := by
        dsimp only [J_m]; by_cases hm1 : w + 1 < m
        · rw [ite_eq_left hm1, ite_eq_left hm1, ite_eq_right (by omega : m ≠ w + 1), add_zero]
        · rw [ite_eq_right hm1, ite_eq_right hm1, zero_add]
      simp_rw [hpt_m]
      rw [Summable.tsum_add CompleteLattice.summable CompleteLattice.summable, tsum_ite_eq,
        add_comm]
    have hy_diff := hy_diff_le a hab
    have hya_le : y a ≤ y b := ENNReal.toReal_mono (hτ_int b) (lintegral_mono fun ω ↦
      ENat.toENNReal_mono (by
        refine le_sInf ?_; rintro _ ⟨n, ⟨hwn, hbn⟩, rfl⟩
        exact sInf_le ⟨n, ⟨hwn, hab.trans hbn⟩, rfl⟩))
    refine hJ_split.trans ((add_le_add le_rfl hcount_le).trans ?_)
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (sub_nonneg.mpr hya_le)]
    exact ENNReal.ofReal_le_ofReal (by
      have hnum : (b - a + EZ + EL + R_neg) / Ihat = (K₀ + φ₁ x + EZ + EL + R_neg) / Ihat := by
        dsimp only [a]; ring_nf
      linarith [hy_diff, hnum])
  have hsum_main : ∫⁻ ω in E_tail, ENNReal.ofReal (Z (σ ω) ω) ∂P₁ ≤
      ∫⁻ x, T_φ.indicator (fun x' ↦ ENNReal.ofReal (φ₁ x') *
        ENNReal.ofReal (1 + (K₀ + φ₁ x' + EZ + EL + R_neg) / Ihat)) x ∂ν₁ := by
    calc ∫⁻ ω in E_tail, ENNReal.ofReal (Z (σ ω) ω) ∂P₁
        = ∑' m : ℕ, ∫⁻ ω in E_tail ∩ {ω' | τ_u b ω' = (m : WithTop ℕ)},
            ENNReal.ofReal (Z m ω) ∂P₁ := htsum_part
      _ ≤ ∑' m : ℕ, ∫⁻ x, T_φ.indicator (fun x' ↦ ENNReal.ofReal (φ₁ x') * J_m m x') x ∂ν₁ :=
          tsum_le_tsum hm_le
      _ = ∫⁻ x, ∑' m : ℕ, T_φ.indicator (fun x' ↦ ENNReal.ofReal (φ₁ x') * J_m m x') x ∂ν₁ :=
          (lintegral_tsum fun m ↦ ((hφ₁_m.ennreal_ofReal.mul (hJ_meas m)).indicator
            hT_m).aemeasurable).symm
      _ = ∫⁻ x, T_φ.indicator (fun x' ↦ ENNReal.ofReal (φ₁ x') * ∑' m : ℕ, J_m m x') x ∂ν₁ := by
          refine lintegral_congr fun x ↦ ?_
          by_cases hx : x ∈ T_φ
          · simp_rw [Set.indicator_of_mem hx, ENNReal.tsum_mul_left]
          · simp [Set.indicator_of_notMem hx]
      _ ≤ ∫⁻ x, T_φ.indicator (fun x' ↦ ENNReal.ofReal (φ₁ x') *
            ENNReal.ofReal (1 + (K₀ + φ₁ x' + EZ + EL + R_neg) / Ihat)) x ∂ν₁ := by
          refine lintegral_mono fun x ↦ ?_
          by_cases hx : x ∈ T_φ
          · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
            exact mul_le_mul_of_nonneg_left (hsum_J_le x hx) zero_le
          · simp [hx]
  have hC_nn : 0 ≤ 1 + (K₀ + EZ + EL + R_neg) / Ihat := by positivity
  have hlin_tail : ∫⁻ ω in E_tail, ENNReal.ofReal (Z (σ ω) ω) ∂P₁ ≤
      ENNReal.ofReal (I / 4 + 1 / 3 * (K₀ + EZ + EL + R_neg) + 4 / (3 * I) * M₂) := by
    have hpt_x (x : ObsSpace d) : T_φ.indicator (fun x' ↦ ENNReal.ofReal (φ₁ x') *
          ENNReal.ofReal (1 + (K₀ + φ₁ x' + EZ + EL + R_neg) / Ihat)) x ≤
        ENNReal.ofReal (1 + (K₀ + EZ + EL + R_neg) / Ihat) *
          T_φ.indicator (fun x' ↦ ENNReal.ofReal (φ₁ x')) x +
        ENNReal.ofReal (1 / Ihat) *
          T_φ.indicator (fun x' ↦ ENNReal.ofReal ((φ₁ x') ^ 2)) x := by
      by_cases hx : x ∈ T_φ
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Set.indicator_of_mem hx]
        have hMx : M_cut < φ₁ x := hx
        have hx0 : 0 ≤ φ₁ x := by linarith
        rw [← ENNReal.ofReal_mul hx0,
          show φ₁ x * (1 + (K₀ + φ₁ x + EZ + EL + R_neg) / Ihat) =
            (1 + (K₀ + EZ + EL + R_neg) / Ihat) * φ₁ x + (1 / Ihat) * (φ₁ x) ^ 2 by ring,
          ENNReal.ofReal_add (mul_nonneg hC_nn hx0) (by positivity),
          ENNReal.ofReal_mul hC_nn, ENNReal.ofReal_mul (one_div_nonneg.mpr hIhat_pos.le)]
      · simp [hx]
    have hterm1 : ∫⁻ x in T_φ, ENNReal.ofReal (φ₁ x) ∂ν₁ ≤ ENNReal.ofReal (I / 4) := by
      have heq : ∫⁻ x in T_φ, ENNReal.ofReal (φ₁ x) ∂ν₁ =
          ENNReal.ofReal (∫ x in T_φ, φ₁ x ∂ν₁) := by
        rw [← integral_indicator hT_m, ofReal_integral_eq_lintegral_ofReal hφ_tail_int
          (Eventually.of_forall fun x ↦ by
            change (0 : ℝ) ≤ T_φ.indicator φ₁ x
            by_cases hx : x ∈ T_φ
            · rw [Set.indicator_of_mem hx]; have hMx : M_cut < φ₁ x := hx; linarith
            · rw [Set.indicator_of_notMem hx]), ← lintegral_indicator hT_m]
        refine lintegral_congr fun x ↦ ?_
        by_cases hx : x ∈ T_φ <;> simp [hx]
      rw [heq]; exact ENNReal.ofReal_le_ofReal hφ_tail_le
    have hterm2 : ∫⁻ x in T_φ, ENNReal.ofReal ((φ₁ x) ^ 2) ∂ν₁ ≤ ENNReal.ofReal M₂ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hM2_int.integrableOn
        (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal hM2_tail_le
    calc ∫⁻ ω in E_tail, ENNReal.ofReal (Z (σ ω) ω) ∂P₁
        ≤ ∫⁻ x, T_φ.indicator (fun x' ↦ ENNReal.ofReal (φ₁ x') *
            ENNReal.ofReal (1 + (K₀ + φ₁ x' + EZ + EL + R_neg) / Ihat)) x ∂ν₁ := hsum_main
      _ ≤ ∫⁻ x, (ENNReal.ofReal (1 + (K₀ + EZ + EL + R_neg) / Ihat) *
            T_φ.indicator (fun x' ↦ ENNReal.ofReal (φ₁ x')) x +
            ENNReal.ofReal (1 / Ihat) *
            T_φ.indicator (fun x' ↦ ENNReal.ofReal ((φ₁ x') ^ 2)) x) ∂ν₁ :=
          lintegral_mono hpt_x
      _ = ENNReal.ofReal (1 + (K₀ + EZ + EL + R_neg) / Ihat) *
            (∫⁻ x in T_φ, ENNReal.ofReal (φ₁ x) ∂ν₁) +
          ENNReal.ofReal (1 / Ihat) *
            (∫⁻ x in T_φ, ENNReal.ofReal ((φ₁ x) ^ 2) ∂ν₁) := by
          rw [lintegral_add_left (((hφ₁_m.ennreal_ofReal).indicator hT_m).const_mul _),
            lintegral_const_mul _ ((hφ₁_m.ennreal_ofReal).indicator hT_m),
            lintegral_const_mul _ (((hφ₁_m.pow_const 2).ennreal_ofReal).indicator hT_m),
            lintegral_indicator hT_m, lintegral_indicator hT_m]
      _ ≤ ENNReal.ofReal (1 + (K₀ + EZ + EL + R_neg) / Ihat) * ENNReal.ofReal (I / 4) +
          ENNReal.ofReal (1 / Ihat) * ENNReal.ofReal M₂ :=
          add_le_add (mul_le_mul_of_nonneg_left hterm1 zero_le)
            (mul_le_mul_of_nonneg_left hterm2 zero_le)
      _ = ENNReal.ofReal ((1 + (K₀ + EZ + EL + R_neg) / Ihat) * (I / 4) + (1 / Ihat) * M₂) := by
          rw [← ENNReal.ofReal_mul hC_nn, ← ENNReal.ofReal_mul (one_div_nonneg.mpr hIhat_pos.le),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ ENNReal.ofReal (I / 4 + 1 / 3 * (K₀ + EZ + EL + R_neg) + 4 / (3 * I) * M₂) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hdiv_3 : (I / 4) / Ihat ≤ 1 / 3 := by rw [div_le_iff₀ hIhat_pos]; linarith
          have hdiv_43 : 1 / Ihat ≤ 4 / (3 * I) := by
            rw [div_le_div_iff₀ hIhat_pos (by positivity)]; linarith
          have hS_nn : 0 ≤ K₀ + EZ + EL + R_neg := by positivity
          have h1 : (K₀ + EZ + EL + R_neg) / Ihat * (I / 4) =
              ((I / 4) / Ihat) * (K₀ + EZ + EL + R_neg) := by ring
          have h2 : ((I / 4) / Ihat) * (K₀ + EZ + EL + R_neg) ≤
              1 / 3 * (K₀ + EZ + EL + R_neg) := mul_le_mul_of_nonneg_right hdiv_3 hS_nn
          have h3 : (1 / Ihat) * M₂ ≤ 4 / (3 * I) * M₂ := mul_le_mul_of_nonneg_right hdiv_43 hM2_nn
          linarith
  have hset_int : ∫ ω in E_tail, Z_pos ω ∂P₁ =
      (∫⁻ ω in E_tail, ENNReal.ofReal (Z (σ ω) ω) ∂P₁).toReal := by
    have heq_pos : ∫ ω in E_tail, Z_pos ω ∂P₁ = ∫ ω in E_tail, Z (σ ω) ω ∂P₁ :=
      setIntegral_congr_fun hE_m fun ω hω ↦ by
        dsimp only [Z_pos]; have hMx : M_cut < Z (σ ω) ω := hω.2; exact max_eq_left (by linarith)
    have hint_on := hZ_sig_int.integrableOn (s := E_tail)
    have hae_nn : ∀ᵐ ω ∂(P₁.restrict E_tail), 0 ≤ Z (σ ω) ω :=
      (ae_restrict_mem hE_m).mono fun ω hω ↦ by have hMx : M_cut < Z (σ ω) ω := hω.2; linarith
    rw [heq_pos, ← ENNReal.toReal_ofReal (setIntegral_nonneg hE_m fun ω hω ↦ by
      have hMx : M_cut < Z (σ ω) ω := hω.2; linarith),
      ofReal_integral_eq_lintegral_ofReal hint_on hae_nn]
  rw [hset_int]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin_tail).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- **Sharp `O(1)` renewal overshoot delay bound for NWLA-CuSum**: when `c_kl ≤ I / 8` and
`1 ≤ b`, `WADD(τ̄(b))` admits an upper bound whose overshoot beyond `b / I_eff` has square-root
leading coefficient `√((w + 1) * c_kl)` and only `O(log b)` + `O(1)` remainder from `M₂`. -/
theorem nwla_delay_o1_overshoot_bound [SigmaFinite μ] {p₀ p₁ : ObsSpace d → ℝ}
    (hp₀ : IsProbDensity μ p₀) (hp₁ : IsProbDensity μ p₁) (hI_fin : densityKLDiv μ p₁ p₀ ≠ ⊤)
    (hI_pos : 0 < (densityKLDiv μ p₁ p₀).toReal)
    {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ} (hT : IsLOODensityEstimator μ T)
    {w : ℕ} (hw : 1 ≤ w)
    (hpos_w : ∀ᵐ ω ∂iidSeqMeasure μ p₁, 0 < windowEstimate T w (w + 1) ω (seqObs d (w + 1) ω))
    {c_kl c_m2 M₂ : ℝ} (hc_kl_nn : 0 ≤ c_kl) (hc_kl_le : c_kl ≤ (densityKLDiv μ p₁ p₀).toReal / 8)
    (hkl_le : klLoss μ p₁ T w (w + 1) ≤ ENNReal.ofReal c_kl) (hc_m2_nn : 0 ≤ c_m2)
    (hmom_L2 : ∫⁻ ω, ENNReal.ofReal ((Real.log (p₁ (seqObs d (w + 1) ω) /
      windowEstimate T w (w + 1) ω (seqObs d (w + 1) ω))) ^ 2) ∂iidSeqMeasure μ p₁ ≤
      ENNReal.ofReal c_m2)
    (hM2_nn : 0 ≤ M₂)
    (hM2_int : Integrable (fun x ↦ (Real.log (p₁ x / p₀ x)) ^ 2) (densityMeasure μ p₁))
    (hM2_le : ∫ x, (Real.log (p₁ x / p₀ x)) ^ 2 ∂densityMeasure μ p₁ ≤ M₂)
    {b : ℝ} (hb1 : 1 ≤ b) :
    let I := (densityKLDiv μ p₁ p₀).toReal
    let Ihat := nwlaMeanDrift μ p₀ p₁ T w
    let I_eff := Ihat - c_kl / 2 - I / (4 * b)
    let M_cut := max (4 * M₂ / I) 1
    let C_Z := 3 / 4 * (1 + M₂) + 3 / 2 * M_cut + 3 / 8 * I + 2 / I * M₂ + 1 / 2
    let A' := b + ((w + 1 : ℕ) : ℝ) * I + C_Z + 3 / 2 + I / (4 * b) +
      4 * Real.log (max (16 * b / I) 1)
    let B' := Real.sqrt (((w + 1 : ℕ) : ℝ) * c_kl)
    I / 2 ≤ I_eff ∧ I - 3 / 2 * c_kl - I / (4 * b) ≤ I_eff ∧
      wadd μ p₀ p₁ (nwlaStoppingTime p₀ T w b) ≤
        ENNReal.ofReal (A' / I_eff + B' * Real.sqrt (A' / I_eff ^ 3) + B' ^ 2 / I_eff ^ 2) := by
  let P₁ := iidSeqMeasure μ p₁
  let _ := hp₁.isProbabilityMeasure_iidSeqMeasure; let _ := hp₁.isProbabilityMeasure_densityMeasure
  let I := (densityKLDiv μ p₁ p₀).toReal; let Ihat := nwlaMeanDrift μ p₀ p₁ T w
  let I_eff := Ihat - c_kl / 2 - I / (4 * b); let M_cut := max (4 * M₂ / I) 1
  let C_Z := 3 / 4 * (1 + M₂) + 3 / 2 * M_cut + 3 / 8 * I + 2 / I * M₂ + 1 / 2
  let A' := b + ((w + 1 : ℕ) : ℝ) * I + C_Z + 3 / 2 + I / (4 * b) +
    4 * Real.log (max (16 * b / I) 1)
  let B' := Real.sqrt (((w + 1 : ℕ) : ℝ) * c_kl)
  let L := nwlaIncrement p₁ T w; let φ₁ : ObsSpace d → ℝ := fun x ↦ Real.log (p₁ x / p₀ x)
  let Z : ℕ → TrajSpace d → ℝ := fun n ω ↦ φ₁ (seqObs d n ω)
  have hφ₁_m : Measurable φ₁ := Real.measurable_log.comp (hp₁.measurable.div hp₀.measurable)
  have hZ_m (n : ℕ) : Measurable (Z n) := hφ₁_m.comp (measurable_seqObs d n)
  have hL_m (n : ℕ) := measurable_nwlaIncrement_self hp₁.measurable hT (n := n) hw
  obtain ⟨hL_sq_int, _, hL_int⟩ := integrable_sq_and_self_of_lintegral_ofReal_le (P := P₁)
    (hL_m (w + 1)) hc_m2_nn (by simp_rw [nwlaIncrement_self_sq_eq]; exact hmom_L2)
  obtain ⟨hZ₂_int_0, hZ₂_exp_0, hZ_seq_int⟩ := log_div_seq_props hp₀.measurable hp₁ hM2_int
  have hint_Zhat := ((hZ_seq_int (w + 1)).add hL_int).congr
    (ae_nwlaIncrement_eq_add hp₀ hp₁ hI_fin hT hw hpos_w (Nat.lt_succ_self w)).symm
  have hdrift_sub : I - c_kl ≤ Ihat := by
    have h0 := nwlaMeanDrift_ge_sub hp₀ hp₁ hT hw hI_fin (β₁ := 0)
      (by simpa [Real.rpow_zero] using hc_kl_nn)
      (by simpa [Real.rpow_zero] using hkl_le) hint_Zhat
    simpa [Real.rpow_zero, div_one] using h0
  have hIhat_34 : 3 / 4 * I ≤ Ihat := by linarith
  have hIhat_pos : 0 < Ihat := by linarith
  have hIeff_lb1 : I / 2 ≤ I_eff := by
    have h4b : I / (4 * b) ≤ I / 4 := div_le_div_of_nonneg_left hI_pos.le zero_lt_four (by linarith)
    dsimp only [I_eff]; linarith
  have hIeff_lb2 : I - 3 / 2 * c_kl - I / (4 * b) ≤ I_eff := by dsimp only [I_eff]; linarith
  have hIeff_pos : 0 < I_eff := (half_pos hI_pos).trans_le hIeff_lb1
  let τ_u := nwlaUnreflectedStoppingTime p₀ T w
  let σ (a : ℝ) (ω : TrajSpace d) : ℕ := (τ_u a ω).untopA
  let y (a : ℝ) : ℝ := (∫⁻ ω, ENat.toENNReal (τ_u a ω) ∂P₁).toReal
  have hτ_st (a : ℝ) := isStoppingTime_nwlaUnreflectedStoppingTime hp₀.measurable hT hw a
  have hτ_int (a : ℝ) := lintegral_nwlaUnreflectedStoppingTime_ne_top hp₀.measurable hp₁ hT hw
    hIhat_pos hint_Zhat a
  have hae_fin (a : ℝ) := (hτ_st a).ae_ne_top_of_lintegral_toENNReal_ne_top (hτ_int a)
  have hy_nn (a : ℝ) : 0 ≤ y a := ENNReal.toReal_nonneg
  obtain ⟨hexp_int, hexp_le, hL_pos_le⟩ :=
    exp_stopped_logRatio_lintegral_le hp₀.measurable hp₁ hT hw hIhat_pos hint_Zhat hc_kl_nn hkl_le b
  let K₀ : ℝ := 2 * Real.log (y b + 2)
  let Z_pos : TrajSpace d → ℝ := fun ω ↦ max (Z (σ b ω) ω) 0
  let L_pos : TrajSpace d → ℝ := fun ω ↦ max (L (σ b ω) ω) 0
  have hZ_sig_int : Integrable (fun ω ↦ Z (σ b ω) ω) P₁ := by
    obtain ⟨hZ₂_tau_int, hZ₂_tau_eq⟩ := partialSum_seqShift_props hp₁ (hφ₁_m.pow_const 2)
      hZ₂_int_0 (hτ_st b) (hτ_int b)
    exact (integral_le_sqrt_of_sq_le_dom (measurable_nat_stopped hZ_m (hτ_st b).measurable')
      hZ₂_tau_int (by
        filter_upwards [hae_fin b] with ω hω
        have hwm : w + 1 ≤ (τ_u b ω).untopA := nwlaUnreflectedStoppingTime_untopA_ge hω
        change (Z (σ b ω) ω) ^ 2 ≤
          ∑ k ∈ Finset.range (τ_u b ω).untopA, (φ₁ (ω k)) ^ 2
        have heq : (Z (σ b ω) ω) ^ 2 = (φ₁ (ω ((τ_u b ω).untopA - 1))) ^ 2 := by
          simp [Z, σ, τ_u, seqObs_def]
        rw [heq]; exact Finset.single_le_sum (f := fun k ↦ (φ₁ (ω k)) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.mpr (by omega)))
      (B := M₂ * y b) (by
        rw [hZ₂_tau_eq]; exact mul_le_mul_of_nonneg_right (hZ₂_exp_0 ▸ hM2_le) (hy_nn b))).1
  have hZ_sq_int : Integrable (fun ω ↦ (Z (σ b ω) ω) ^ 2) P₁ ∧
      ∫ ω, (Z (σ b ω) ω) ^ 2 ∂P₁ ≤ M₂ * y b := by
    obtain ⟨hZ₂_tau_int, hZ₂_tau_eq⟩ := partialSum_seqShift_props hp₁ (hφ₁_m.pow_const 2)
      hZ₂_int_0 (hτ_st b) (hτ_int b)
    have hdom_le : (fun ω ↦ (Z (σ b ω) ω) ^ 2) ≤ᵐ[P₁]
        fun ω ↦ stoppedValue (partialSumProcess fun k ω' ↦ (φ₁ (ω' k)) ^ 2) (τ_u b) ω := by
      filter_upwards [hae_fin b] with ω hω
      have hwm : w + 1 ≤ (τ_u b ω).untopA := nwlaUnreflectedStoppingTime_untopA_ge hω
      change (Z (σ b ω) ω) ^ 2 ≤ ∑ k ∈ Finset.range (τ_u b ω).untopA, (φ₁ (ω k)) ^ 2
      have heq : (Z (σ b ω) ω) ^ 2 = (φ₁ (ω ((τ_u b ω).untopA - 1))) ^ 2 := by
        simp [Z, σ, τ_u, seqObs_def]
      rw [heq]; exact Finset.single_le_sum (f := fun k ↦ (φ₁ (ω k)) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.mpr (by omega))
    have hm_sq := (measurable_nat_stopped hZ_m (hτ_st b).measurable').pow_const 2
    have hint_sq := hZ₂_tau_int.mono' hm_sq.aestronglyMeasurable (hdom_le.mono fun ω h ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact h)
    refine ⟨hint_sq, (integral_mono_ae hint_sq hZ₂_tau_int hdom_le).trans ?_⟩
    rw [hZ₂_tau_eq]; exact mul_le_mul_of_nonneg_right (hZ₂_exp_0 ▸ hM2_le) (hy_nn b)
  have hZ_pos_int : Integrable Z_pos P₁ := hZ_sig_int.sup (integrable_const 0)
  have hL_sig_int : Integrable (fun ω ↦ L (σ b ω) ω) P₁ := by
    obtain ⟨hfull_int, _⟩ := integral_nwla_logRatio_sq_add_succ_eq hp₀.measurable hp₁ hT hw
      hIhat_pos hint_Zhat hL_sq_int b
    have hsig_sq := hfull_int.mono' ((measurable_nat_stopped hL_m
      (hτ_st b).measurable').pow_const 2).aestronglyMeasurable (hae_fin b |>.mono fun ω hω ↦ by
      have hwm : w + 1 ≤ σ b ω := nwlaUnreflectedStoppingTime_untopA_ge hω
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      change (L (σ b ω) ω) ^ 2 ≤ ∑ i ∈ Finset.range (σ b ω + 1), (L (w + 1 + i) ω) ^ 2
      have heq : σ b ω = w + 1 + (σ b ω - (w + 1)) := by omega
      nth_rw 1 [heq]; exact Finset.single_le_sum (f := fun i ↦ (L (w + 1 + i) ω) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.mpr (by omega)))
    exact ((memLp_two_iff_integrable_sq (measurable_nat_stopped hL_m
      (hτ_st b).measurable').aestronglyMeasurable).mpr hsig_sq).integrable one_le_two
  let R_neg : ℝ := 1 + 2 * Real.sqrt (((w + 1 : ℕ) : ℝ) * c_kl * (y b + 1)) +
    c_kl * (y b + 1)
  let EZ : ℝ := ∫ ω, Z_pos ω ∂P₁; let EL : ℝ := ∫ ω, L_pos ω ∂P₁
  have hEL_le : EL ≤ K₀ + 1 := hL_pos_le
  have hy_diff_le := nwla_expected_stop_diff_le hp₀ hp₁ hI_fin hT hw hIhat_pos hpos_w hint_Zhat
    hZ_seq_int hL_sq_int hc_kl_nn hkl_le b hZ_sig_int hL_sig_int
  obtain ⟨hEZ_high, hEZ_low⟩ := nwla_overshoot_high_low_le hp₀.measurable hp₁ hT hw (M_cut := M_cut)
    b hZ_m hL_m hZ_pos_int hexp_int hexp_le hZ_sq_int.1 hZ_sq_int.2 hM2_nn (by positivity)
  have hEZ_tail := nwla_overshoot_tail_le hp₀ hp₁ hI_fin hI_pos hT hw hpos_w hc_kl_nn hIhat_34
    hint_Zhat hZ_seq_int hM2_nn hM2_int hM2_le b hZ_sig_int hy_diff_le
  have hEZ_split : EZ = ∫ ω in {ω | K₀ < L (σ b ω) ω}, Z_pos ω ∂P₁ +
      ∫ ω in {ω | L (σ b ω) ω ≤ K₀ ∧ Z (σ b ω) ω ≤ M_cut}, Z_pos ω ∂P₁ +
      ∫ ω in {ω | L (σ b ω) ω ≤ K₀ ∧ M_cut < Z (σ b ω) ω}, Z_pos ω ∂P₁ := by
    let E1 : Set (TrajSpace d) := {ω | K₀ < L (σ b ω) ω}
    let E2 : Set (TrajSpace d) := {ω | L (σ b ω) ω ≤ K₀ ∧ Z (σ b ω) ω ≤ M_cut}
    let E3 : Set (TrajSpace d) := {ω | L (σ b ω) ω ≤ K₀ ∧ M_cut < Z (σ b ω) ω}
    have hE1 : MeasurableSet E1 :=
      measurableSet_lt measurable_const (measurable_nat_stopped hL_m (hτ_st b).measurable')
    have hE2 : MeasurableSet E2 :=
      (measurableSet_le (measurable_nat_stopped hL_m (hτ_st b).measurable') measurable_const).inter
        (measurableSet_le (measurable_nat_stopped hZ_m (hτ_st b).measurable') measurable_const)
    have hE3 : MeasurableSet E3 :=
      (measurableSet_le (measurable_nat_stopped hL_m (hτ_st b).measurable') measurable_const).inter
        (measurableSet_lt measurable_const (measurable_nat_stopped hZ_m (hτ_st b).measurable'))
    have hdisj23 : Disjoint E2 E3 := Set.disjoint_left.mpr fun ω h2 h3 ↦ not_lt.mpr h2.2 h3.2
    have h23 : E2 ∪ E3 = E1ᶜ := by
      ext ω; simp only [E1, E2, E3, mem_union, mem_compl_iff, mem_ofPred_eq, not_lt]
      exact ⟨fun h ↦ h.elim And.left And.left, fun h ↦ (le_or_gt (Z (σ b ω) ω) M_cut).imp
        (fun hz ↦ ⟨h, hz⟩) (fun hz ↦ ⟨h, hz⟩)⟩
    have hadd23 := setIntegral_union hdisj23 hE3 hZ_pos_int.integrableOn hZ_pos_int.integrableOn
    rw [h23] at hadd23; linarith [integral_add_compl hE1 hZ_pos_int]
  have hEZ_le : EZ ≤ C_Z + K₀ + 1 / 2 * R_neg := by
    have h1 : ∫ ω in {ω | K₀ < L (σ b ω) ω}, Z_pos ω ∂P₁ ≤ (1 + M₂) / 2 := hEZ_high
    have h2 : ∫ ω in {ω | L (σ b ω) ω ≤ K₀ ∧ Z (σ b ω) ω ≤ M_cut}, Z_pos ω ∂P₁ ≤ M_cut :=
      hEZ_low
    have h3 : ∫ ω in {ω | L (σ b ω) ω ≤ K₀ ∧ M_cut < Z (σ b ω) ω}, Z_pos ω ∂P₁ ≤
        I / 4 + 1 / 3 * (K₀ + EZ + EL + R_neg) + 4 / (3 * I) * M₂ := hEZ_tail
    have h4 : EL ≤ K₀ + 1 := hEL_le
    have hM2_div : 4 / (3 * I) * M₂ = (2 / 3) * (2 / I * M₂) := by
      field_simp [hI_pos.ne']; ring
    dsimp only [C_Z]; linarith [hEZ_split, h1, h2, h3, h4, hM2_div]
  have hstep1 := nwla_expected_stop_step1_le hp₀ hp₁ hI_fin hT hw hIhat_pos hpos_w hint_Zhat
    hZ_seq_int hL_sq_int hb1 hZ_sig_int hL_sig_int
  have hlog_y : 4 * Real.log (y b + 2) ≤
      (I / (4 * b)) * (y b + 1) + I / (4 * b) + 4 * Real.log (max (16 * b / I) 1) := by
    let s : ℝ := min (I / (16 * b)) 1
    have hs_pos : 0 < s := lt_min (by positivity) zero_lt_one
    have hy2_pos : 0 < y b + 2 := by linarith [hy_nn b]
    have hlog_id : Real.log (y b + 2) = Real.log (s * (y b + 2)) + Real.log s⁻¹ := by
      rw [← Real.log_mul (mul_pos hs_pos hy2_pos).ne' (inv_pos.mpr hs_pos).ne',
        mul_comm s (y b + 2), mul_assoc, mul_inv_cancel₀ hs_pos.ne', mul_one]
    have h1 : Real.log (s * (y b + 2)) ≤ s * (y b + 2) - 1 :=
      Real.log_le_sub_one_of_pos (mul_pos hs_pos hy2_pos)
    have hs_inv : s⁻¹ = max (16 * b / I) 1 := by
      dsimp only [s]; rw [min_def]; split_ifs with h
      · rw [inv_div, max_eq_left ((one_le_div hI_pos).mpr ((div_le_one (by positivity)).mp h))]
      · rw [inv_one, max_eq_right]; push Not at h
        have hlt : 16 * b < I := by linarith [(lt_div_iff₀ (by positivity)).mp h]
        exact (div_le_one hI_pos).mpr hlt.le
    have h2 : 4 * (s * (y b + 2)) ≤ (I / (4 * b)) * (y b + 1) + I / (4 * b) := by
      have hs_le : 4 * s ≤ I / (4 * b) := by
        calc 4 * s ≤ 4 * (I / (16 * b)) := mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
          _ = I / (4 * b) := by ring
      calc 4 * (s * (y b + 2)) = (4 * s) * (y b + 2) := by ring
        _ ≤ (I / (4 * b)) * (y b + 2) := mul_le_mul_of_nonneg_right hs_le hy2_pos.le
        _ = (I / (4 * b)) * (y b + 1) + I / (4 * b) := by ring
    calc 4 * Real.log (y b + 2)
        = 4 * Real.log (s * (y b + 2)) + 4 * Real.log s⁻¹ := by rw [hlog_id]; ring
      _ ≤ 4 * (s * (y b + 2) - 1) + 4 * Real.log (max (16 * b / I) 1) := by rw [hs_inv]; gcongr
      _ ≤ (I / (4 * b)) * (y b + 1) + I / (4 * b) + 4 * Real.log (max (16 * b / I) 1) := by
          linarith [h2]
  have hIeff_quad : I_eff * (y b + 1) ≤ A' + B' * Real.sqrt (y b + 1) := by
    have hK2 : 2 * K₀ = 4 * Real.log (y b + 2) := by dsimp only [K₀]; ring
    have hB' : Real.sqrt (((w + 1 : ℕ) : ℝ) * c_kl * (y b + 1)) = B' * Real.sqrt (y b + 1) := by
      dsimp only [B']; exact Real.sqrt_mul (by positivity) (y b + 1)
    have hELZ : EL + EZ ≤ C_Z + 3 / 2 + 4 * Real.log (y b + 2) + B' * Real.sqrt (y b + 1) +
        (c_kl / 2) * (y b + 1) := by
      have hR_eq : 1 / 2 * R_neg = 1 / 2 + B' * Real.sqrt (y b + 1) + (c_kl / 2) * (y b + 1) := by
        dsimp only [R_neg]; rw [hB']; ring
      linarith [hEL_le, hEZ_le, hK2, hR_eq]
    have hIhat_le : Ihat * (y b + 1) ≤ A' + B' * Real.sqrt (y b + 1) +
        (I / (4 * b) + c_kl / 2) * (y b + 1) := by
      calc Ihat * (y b + 1)
          ≤ b + ((w + 1 : ℕ) : ℝ) * I + EL + EZ := hstep1
        _ ≤ A' + B' * Real.sqrt (y b + 1) + (I / (4 * b) + c_kl / 2) * (y b + 1) := by
            dsimp only [A']; linarith [hELZ, hlog_y]
    have hIeff_eq : I_eff * (y b + 1) =
        Ihat * (y b + 1) - (I / (4 * b) + c_kl / 2) * (y b + 1) := by dsimp only [I_eff]; ring
    linarith [hIhat_le, hIeff_eq]
  have hA'_nn : 0 ≤ A' := by
    have : 0 ≤ C_Z := by dsimp only [C_Z]; positivity
    have : 0 ≤ Real.log (max (16 * b / I) 1) := Real.log_nonneg (le_max_right _ _)
    dsimp only [A']; positivity
  have hy_bound : y b ≤ A' / I_eff + B' * Real.sqrt (A' / I_eff ^ 3) + B' ^ 2 / I_eff ^ 2 :=
    (le_add_of_nonneg_right zero_le_one).trans (solve_quadratic_sqrt_bound hIeff_pos hA'_nn
      (Real.sqrt_nonneg _) (by linarith [hy_nn b]) hIeff_quad)
  have hae_pos_all : ∀ᵐ ω ∂P₁, ∀ n, w < n → 0 < windowEstimate T w n ω (seqObs d n ω) := by
    rw [ae_all_iff]; intro n
    by_cases hwn : w < n
    · exact (ae_pos_windowEstimate_of_base hp₁ hT hw hpos_w n hwn).mono fun _ h _ ↦ h
    · exact Eventually.of_forall fun _ h ↦ absurd h hwn
  have hdom : ∫⁻ ω, ENat.toENNReal (nwlaStoppingTime p₀ T w b ω) ∂P₁ ≤
      ∫⁻ ω, ENat.toENNReal (τ_u b ω) ∂P₁ :=
    lintegral_mono_ae (hae_pos_all.mono fun ω hpos ↦ ENat.toENNReal_mono
      (nwlaStoppingTime_le_nwlaUnreflectedStoppingTime_of_pos p₀ T b hpos))
  have htau_u_le : ∫⁻ ω, ENat.toENNReal (τ_u b ω) ∂P₁ ≤
      ENNReal.ofReal (A' / I_eff + B' * Real.sqrt (A' / I_eff ^ 3) + B' ^ 2 / I_eff ^ 2) :=
    (ENNReal.ofReal_toReal (hτ_int b)).symm.le.trans (ENNReal.ofReal_le_ofReal hy_bound)
  exact ⟨hIeff_lb1, hIeff_lb2,
    (wadd_nwlaStoppingTime_le hp₀ hp₁ hT hw b).trans (hdom.trans htau_u_le)⟩

end Papers.arxiv_2311_15128

end
