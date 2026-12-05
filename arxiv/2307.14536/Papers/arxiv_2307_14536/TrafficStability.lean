module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoumeh Dashti, Duc-Lam Duong, "Stability
   of particle trajectories of scalar conservation laws and applications in Bayesian inverse
   problems", arXiv:2307.14536 (v1), https://arxiv.org/abs/2307.14536. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2307_14536.TrafficTracesMass
import PaperLib.Analysis.BoundedVariation.EssentialVariation.Distributional
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.BoundedVariation.OneDimensional.Basic

/-!
# Section 3 (Part III): Traffic Trajectory Stability and Existence/Uniqueness on `Λ`

Formalizes the main stability theorems of Section 3 (`\label{thm:rate_traffic}` and
`\label{thm:rate_flux}`) together with existence and uniqueness of Filippov traffic trajectories
for arbitrary strictly decreasing Lipschitz velocity profiles `w ∈ TrafficLambdaSet` (`\Lambda`),
from Masoumeh Dashti and Duc-Lam Duong, *Stability of particle trajectories of scalar conservation
laws and applications in Bayesian inverse problems* (`arXiv:2307.14536v1`, lines 667–1024),
strictly under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2307.14536».traffic_trajectory_l1_lipschitz_stability`,
  `Papers.«arxiv-2307.14536».traffic_trajectory_holder_stability` (`\label{thm:rate_traffic}`).
* `Papers.«arxiv-2307.14536».traffic_trajectory_flux_lipschitz_stability`,
  `Papers.«arxiv-2307.14536».traffic_trajectory_flux_holder_stability_of_le_one`,
  `Papers.«arxiv-2307.14536».traffic_trajectory_flux_holder_stability` (`\label{thm:rate_flux}`).
* `Papers.«arxiv-2307.14536».exists_unique_trafficFilippovTrajectoryOn`: existence and uniqueness
  of `IsFilippovTrajectoryOn w.extFn ρ t₀ T x₀ z` for arbitrary `w ∈ TrafficLambdaSet` without
  assuming $C^2$ regularity or flux concavity.

## Statement notes

* `\label{thm:rate_flux}` in `arXiv:2307.14536v1` states a bound `C_w √ε` with `C_w` independent
  of the absolute time horizon `T` (depending only on `T - t₀`). As formalized in
  `Errata.lean` (`erratum_rate_flux_literal_constant_fails`), Lucier's $L^1$ bound scales with
  `T` rather than `T - t₀`, so the true flux stability coefficient depends on `T * V` and `T - t₀`.
-/

public section

namespace Papers.arxiv_2307_14536

open Bornology ConservationLaw Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal NNReal

/-! ### Section 1: Initial-Datum and Flux Stability of Traffic Trajectories -/

section TrafficStability

private lemma contDiff_continuous_deriv {φ : ℝ → ℝ} (h : ContDiff ℝ ∞ φ) : Continuous (deriv φ) :=
  (h.of_le (by simp)).continuous_deriv le_rfl

private lemma integrableOn_mul_bdd {g φ : ℝ → ℝ} {K : Set ℝ} (hK : IsCompact K)
    (hg : LocallyIntegrable g volume) (hφ_c : Continuous φ) (hφ_bd : ∀ x, |φ x| ≤ 1) :
    IntegrableOn (fun x ↦ g x * φ x) K volume :=
  ((hg.integrableOn_isCompact hK).bdd_mul (hφ_c.aestronglyMeasurable.mono_measure
    Measure.restrict_le_self) (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hφ_bd x)
    ).congr (ae_of_all _ fun _ ↦ mul_comm _ _)

private lemma deriv_eq_zero_of_tsupport_Ioo_abs {ψ : ℝ → ℝ} {a b R : ℝ}
    (hsub : tsupport (deriv ψ) ⊆ Ioo a b) (ha : -R ≤ a) (hb : b ≤ R) :
    ∀ x, R < |x| → deriv ψ x = 0 := fun x hx ↦
  image_eq_zero_of_notMem_tsupport fun hm ↦ by
    rcases lt_or_ge x 0 with hn | hp
    · rw [abs_of_neg hn] at hx; linarith [(hsub hm).1]
    · rw [abs_of_nonneg hp] at hx; linarith [(hsub hm).2]

private lemma continuous_comp_clampUnit {w : ℝ → ℝ} {Lw : ℝ≥0}
    (hw_lip : LipschitzOnWith Lw w (Icc 0 1)) : Continuous (w ∘ clampUnit) :=
  (LipschitzWith.of_dist_le_mul fun x y ↦
    (hw_lip.dist_le_mul _ (clampUnit_mem_Icc x) _ (clampUnit_mem_Icc y)).trans
      (mul_le_mul_of_nonneg_left (by simpa only [NNReal.coe_one, one_mul] using
        lipschitzWith_clampUnit.dist_le_mul x y) Lw.coe_nonneg)).continuous

private lemma memLp_of_locallyIntegrable_ae_mem_Icc {u : ℝ → ℝ}
    (hu_loc : LocallyIntegrable u volume) {m M : ℝ} (hu_mem : ∀ᵐ x ∂volume, u x ∈ Icc m M) :
    MemLp u ∞ volume :=
  memLp_top_of_bound hu_loc.aestronglyMeasurable (max |m| |M|) (hu_mem.mono fun _ hx ↦
    (Real.norm_eq_abs _).symm ▸ abs_le.mpr ⟨by linarith [neg_abs_le m, le_max_left |m| |M|, hx.1],
      by linarith [le_abs_self M, le_max_right |m| |M|, hx.2]⟩)

private lemma totalVariationOn_cutoff_lt_top {ρ₀ : ℝ → ℝ} (hρ₀_loc : LocallyIntegrable ρ₀ volume)
    {m_ρ a b : ℝ} (hm_ρ : 0 < m_ρ) (hρ₀_mem : ∀ᵐ x ∂volume, ρ₀ x ∈ Icc m_ρ 1)
    (htv : TauCeti.totalVariationOn volume ⊤ ρ₀ < ⊤) (hab : a < b) :
    TauCeti.totalVariationOn volume ⊤ (fun x ↦ if x ∈ Icc a b then ρ₀ x else m_ρ) < ⊤ := by
  have hm_le : m_ρ ≤ 1 := let ⟨_, hx⟩ := hρ₀_mem.exists; hx.1.trans hx.2
  have hfin_Ioo : TauCeti.totalVariationOn volume ⟨Ioo (a - 1) (b + 1), isOpen_Ioo⟩ ρ₀ < ⊤ :=
    (TauCeti.totalVariationOn_mono le_top).trans_lt htv
  obtain ⟨g, hg_ae, -, hg_ev⟩ := TauCeti.exists_ae_eq_rightContinuous_eVariationOn_Ioo
    (by linarith : a - 1 < b + 1) (hρ₀_loc.locallyIntegrableOn _) hfin_Ioo
  let clampIcc : ℝ → ℝ := fun r ↦ max m_ρ (min 1 r)
  let v : ℝ → ℝ := fun x ↦ if x ∈ Ioo a b then clampIcc (g x) else m_ρ
  have hv_edist : ∀ x y, edist (v x) (v y) ≤ ENNReal.ofReal 1 := fun x y ↦ by
    have hv_mem : ∀ z, v z ∈ Icc 0 1 := fun z ↦ by
      dsimp [v, clampIcc]; split_ifs
      exacts [⟨hm_ρ.le.trans (le_max_left _ _), max_le hm_le (min_le_left _ _)⟩, ⟨hm_ρ.le, hm_le⟩]
    rw [edist_dist, Real.dist_eq]; exact ENNReal.ofReal_le_ofReal (abs_le.mpr
      ⟨by linarith [(hv_mem x).1, (hv_mem y).2], by linarith [(hv_mem x).2, (hv_mem y).1]⟩)
  have hcl_lip : LipschitzWith 1 clampIcc := by
    simpa using (LipschitzWith.const m_ρ).max ((LipschitzWith.const (1 : ℝ)).min LipschitzWith.id)
  have hv_Ioo : eVariationOn v (Ioo a b) ≤ eVariationOn g (Ioo (a - 1) (b + 1)) := by
    rw [eVariationOn.eVariationOn_eq_strictMonoOn]; refine iSup_le fun ⟨n, u, hu_m, hu_mem⟩ ↦ ?_
    refine (Finset.sum_le_sum fun i hi ↦ ?_).trans (eVariationOn.sum_le_of_monotoneOn_Iic
      hu_m.monotoneOn fun i hi ↦ Ioo_subset_Ioo (by linarith) (by linarith) (hu_mem i hi))
    have h1 := hu_mem i (mem_Iic.mpr (Finset.mem_range.mp hi).le)
    have h2 := hu_mem (i + 1) (mem_Iic.mpr (Finset.mem_range.mp hi))
    simp only [v, ite_eq_left_iff.mpr fun h ↦ (h h1).elim, ite_eq_left_iff.mpr fun h ↦ (h h2).elim]
    simpa using hcl_lip.edist_le_mul (g (u (i + 1))) (g (u i))
  have hv_Icc : eVariationOn v (Icc a b) ≤ ENNReal.ofReal 2 + eVariationOn v (Ioo a b) := by
    rw [eVariationOn.eVariationOn_eq_strictMonoOn]; refine iSup_le fun ⟨n, u, hu_m, hu_mem⟩ ↦ ?_
    rcases n with _ | _ | k
    · simp
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      exact (hv_edist _ _).trans (le_add_of_le_of_nonneg (ENNReal.ofReal_le_ofReal (by norm_num))
        bot_le)
    · rw [Finset.sum_range_succ', Finset.sum_range_succ]
      have hmid : ∑ j ∈ Finset.range k, edist (v (u (j + 1 + 1))) (v (u (j + 1))) ≤
          eVariationOn v (Ioo a b) := eVariationOn.sum_le_of_monotoneOn_Iic (f := v)
        (fun i hi j hj hij ↦ hu_m.monotoneOn (mem_Iic.mpr (by have := mem_Iic.mp hi; omega))
          (mem_Iic.mpr (by have := mem_Iic.mp hj; omega)) (by omega))
        fun j hj ↦ ⟨(hu_mem 0 (mem_Iic.mpr (Nat.zero_le _))).1.trans_lt
            (hu_m (mem_Iic.mpr (Nat.zero_le _)) (mem_Iic.mpr (by omega)) (by omega)),
          (hu_m (mem_Iic.mpr (by omega)) (mem_Iic.mpr le_rfl) (by omega)).trans_le
            (hu_mem (k + 2) (mem_Iic.mpr le_rfl)).2⟩
      exact (add_le_add (add_le_add hmid (hv_edist _ _)) (hv_edist _ _)).trans_eq (by
        rw [add_assoc, ← ENNReal.ofReal_add zero_le_one zero_le_one, one_add_one_eq_two, add_comm])
  have hv_zero : ∀ S : Set ℝ, (∀ x ∈ S, x ∉ Ioo a b) → eVariationOn v S = 0 := fun S hS ↦
    le_antisymm (iSup_le fun p ↦ le_of_eq (Finset.sum_eq_zero fun i _ ↦ by
      dsimp [v]; rw [ite_eq_right_iff.mpr fun h ↦ (hS _ (p.2.2.2 (i + 1)) h).elim,
        ite_eq_right_iff.mpr fun h ↦ (hS _ (p.2.2.2 i) h).elim, edist_self])) bot_le
  have huniv : (univ : Set ℝ) = Iic a ∪ (Icc a b ∪ Ici b) := by
    ext x; simp only [mem_univ, mem_union, mem_Iic, mem_Icc, mem_Ici, true_iff]
    rcases le_or_gt x a with h | h; exacts [Or.inl h,
      (le_or_gt x b).elim (fun h' ↦ Or.inr (Or.inl ⟨h.le, h'⟩)) (fun h' ↦ Or.inr (Or.inr h'.le))]
  have hev_univ : eVariationOn v univ < ⊤ := by
    rw [huniv, eVariationOn.union v isGreatest_Iic (show IsLeast (Icc a b ∪ Ici b) a from
        ⟨Or.inl ⟨le_rfl, hab.le⟩, fun _ hy ↦ hy.elim (fun h ↦ h.1) (fun h ↦ hab.le.trans h)⟩),
      eVariationOn.union v (show IsGreatest (Icc a b) b from ⟨⟨hab.le, le_rfl⟩, fun _ h ↦ h.2⟩)
        isLeast_Ici, hv_zero (Iic a) fun _ hx h ↦ h.1.not_ge hx,
      hv_zero (Ici b) fun _ hx h ↦ h.2.not_ge hx, zero_add, add_zero]
    exact hv_Icc.trans_lt (ENNReal.add_lt_top.mpr
      ⟨ENNReal.ofReal_lt_top, hv_Ioo.trans_lt (hg_ev.symm ▸ hfin_Ioo)⟩)
  have hae : v =ᵐ[volume] fun x ↦ if x ∈ Icc a b then ρ₀ x else m_ρ := by
    have h1 := (ae_restrict_iff' measurableSet_Ioo).mp (ae_restrict_of_ae_restrict_of_subset
      (Ioo_subset_Ioo (by linarith) (by linarith) : Ioo a b ⊆ Ioo (a - 1) (b + 1)) hg_ae)
    filter_upwards [h1, hρ₀_mem, compl_mem_ae_iff.mpr (measure_singleton a),
      compl_mem_ae_iff.mpr (measure_singleton b)] with x hx1 hx2 hxa hxb
    dsimp [v, clampIcc]; by_cases hx_oo : x ∈ Ioo a b
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hx_oo).elim, ite_eq_left_iff.mpr fun h ↦
        (h (Ioo_subset_Icc_self hx_oo)).elim, hx1 hx_oo, min_eq_right hx2.2, max_eq_right hx2.1]
    · have hnc : x ∉ Icc a b := fun h ↦
        hx_oo ⟨lt_of_le_of_ne h.1 (Ne.symm (mem_compl_singleton_iff.mp hxa)),
          lt_of_le_of_ne h.2 (mem_compl_singleton_iff.mp hxb)⟩
      rw [ite_eq_right_iff.mpr fun h ↦ (hx_oo h).elim, ite_eq_right_iff.mpr fun h ↦ (hnc h).elim]
  rw [TauCeti.totalVariationOn_congr_ae (ae_restrict_of_ae hae.symm)]
  exact BoundedVariationOn.totalVariationOn_lt_top hev_univ.ne ⊤

private lemma traffic_filippovTrajectory_bounds {w : ℝ → ℝ} {L : ℝ≥0}
    (hw_anti : AntitoneOn w (Icc 0 1)) (hw1 : w 1 = 0) (hw_lip : LipschitzOnWith L w (Icc 0 1))
    {ρ : ℝ → ℝ → ℝ} {t₀ T x₀ : ℝ} (ht₀T : t₀ ≤ T) {z : ℝ → ℝ}
    (hz : IsFilippovTrajectoryOn (w ∘ clampUnit) ρ t₀ T x₀ z) :
    ∀ s ∈ Icc t₀ T, x₀ ≤ z s ∧ z s ≤ x₀ + (L : ℝ) * (s - t₀) := by
  obtain ⟨hz0, hv⟩ := isFilippovTrajectoryOn_iff.mp hz
  obtain ⟨v, hv_int, hv_rep, hv_mem⟩ := ODE.isNonautDiffInclusionSolOn_iff.mp hv
  have hv_bd : ∀ᵐ s ∂volume.restrict (Icc t₀ T), 0 ≤ v s ∧ v s ≤ (L : ℝ) := by
    filter_upwards [hv_mem] with s hs
    rw [filippovVelSet_apply, ODE.mem_filippovInterval_iff] at hs
    have hR := nonneg_and_le_of_antitoneOn_lipschitzOnWith hw_anti hw1 hw_lip
      (clampUnit_mem_Icc (essRightTrace (ρ s) (z s)))
    have hL := nonneg_and_le_of_antitoneOn_lipschitzOnWith hw_anti hw1 hw_lip
      (clampUnit_mem_Icc (essLeftTrace (ρ s) (z s)))
    exact ⟨(le_min hR.1 hL.1).trans hs.1, hs.2.trans (max_le hR.2 hL.2)⟩
  intro s hs
  have hv_is := hv_int.mono_set
    (by rw [uIcc_of_le hs.1, uIcc_of_le ht₀T]; exact Icc_subset_Icc_right hs.2)
  have hv_s := ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hs.2) hv_bd
  have hlo := intervalIntegral.integral_mono_ae_restrict hs.1 intervalIntegrable_const hv_is
    (hv_s.mono fun _ h ↦ h.1)
  have hhi := intervalIntegral.integral_mono_ae_restrict hs.1 hv_is intervalIntegrable_const
    (hv_s.mono fun _ h ↦ h.2)
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_zero] at hlo hhi
  have hzs := hv_rep s hs; rw [hz0] at hzs; exact ⟨by linarith, by linarith⟩

private lemma isFilippovTrajectoryOn_congr_ae_Ioo {w : ℝ → ℝ} {ρ ρ' : ℝ → ℝ → ℝ}
    {t₀ T x₀ a b : ℝ} {z : ℝ → ℝ}
    (hρ_ae : ∀ t ∈ Icc t₀ T, ρ t =ᵐ[volume.restrict (Ioo a b)] ρ' t)
    (hz_mem : ∀ t ∈ Icc t₀ T, z t ∈ Ioo a b) (hz : IsFilippovTrajectoryOn w ρ t₀ T x₀ z) :
    IsFilippovTrajectoryOn w ρ' t₀ T x₀ z := by
  obtain ⟨hz0, hv⟩ := isFilippovTrajectoryOn_iff.mp hz
  obtain ⟨v, hv_int, hv_rep, hv_mem⟩ := ODE.isNonautDiffInclusionSolOn_iff.mp hv
  refine isFilippovTrajectoryOn_iff.mpr ⟨hz0, ODE.isNonautDiffInclusionSolOn_iff.mpr
    ⟨v, hv_int, hv_rep, ?_⟩⟩
  filter_upwards [hv_mem, ae_restrict_mem measurableSet_Icc] with t hvt ht
  have hz_t := hz_mem t ht
  have hint_eq : ∀ {c d : ℝ}, c ≤ d → uIoc c d ⊆ Ioo a b →
      ∫ y in c..d, ρ t y = ∫ y in c..d, ρ' t y := fun _ hsub ↦
    intervalIntegral.integral_congr_ae
      (ae_imp_of_ae_restrict (ae_restrict_of_ae_restrict_of_subset hsub (hρ_ae t ht)))
  have hR_eq : essRightTrace (ρ t) (z t) = essRightTrace (ρ' t) (z t) := by
    rw [essRightTrace_apply, essRightTrace_apply]; refine congrArg Filter.lim (Filter.map_congr ?_)
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hz_t.2)] with h hh
    rw [hint_eq (by linarith [hh.1]) (by rw [uIoc_of_le (by linarith [hh.1])]; exact
      fun y hy ↦ ⟨hz_t.1.trans hy.1, hy.2.trans_lt (by linarith [hh.2])⟩)]
  have hL_eq : essLeftTrace (ρ t) (z t) = essLeftTrace (ρ' t) (z t) := by
    rw [essLeftTrace_apply, essLeftTrace_apply]; refine congrArg Filter.lim (Filter.map_congr ?_)
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hz_t.1)] with h hh
    rw [hint_eq (by linarith [hh.1]) (by rw [uIoc_of_le (by linarith [hh.1])]; exact
      fun y hy ↦ ⟨(by linarith [hh.2] : a < z t - h).trans hy.1, hy.2.trans_lt hz_t.2⟩)]
  rwa [filippovVelSet_apply, ← hR_eq, ← hL_eq, ← filippovVelSet_apply]

private lemma traffic_trajectory_lagrangian_diff_le {w₁ w₂ : ℝ → ℝ}
    (hw₁_c : Continuous w₁) (hw₁_anti : StrictAntiOn w₁ (Icc 0 1))
    (hf₁_loc : LocallyLipschitz (trafficFlux w₁))
    (hw₂_c : Continuous w₂) (hw₂_anti : StrictAntiOn w₂ (Icc 0 1))
    (hf₂_loc : LocallyLipschitz (trafficFlux w₂)) {m_ρ : ℝ} (hm_ρ : 0 < m_ρ)
    {ρ₁₀ ρ₂₀ : ℝ → ℝ} (hρ₁₀_mem : ∀ᵐ x ∂volume, ρ₁₀ x ∈ Icc m_ρ 1)
    (hρ₂₀_mem : ∀ᵐ x ∂volume, ρ₂₀ x ∈ Icc m_ρ 1)
    (htv₁ : TauCeti.totalVariationOn volume ⊤ ρ₁₀ < ⊤)
    (htv₂ : TauCeti.totalVariationOn volume ⊤ ρ₂₀ < ⊤)
    {ρ₁ ρ₂ : ℝ → ℝ → ℝ}
    (hρ₁_sol : TauCeti.PDE.IsKruzkovEntropySolution1D (trafficFlux w₁) ρ₁₀ ρ₁)
    (hρ₂_sol : TauCeti.PDE.IsKruzkovEntropySolution1D (trafficFlux w₂) ρ₂₀ ρ₂)
    {t₀ T x₀ : ℝ} (ht₀ : 0 < t₀) (ht₀T : t₀ < T)
    {z₁ z₂ : ℝ → ℝ} (hz₁ : IsFilippovTrajectoryOn w₁ ρ₁ t₀ T x₀ z₁)
    (hz₂ : IsFilippovTrajectoryOn w₂ ρ₂ t₀ T x₀ z₂)
    {A : ℝ} (hAz₁ : ∀ s ∈ Icc t₀ T, A ≤ z₁ s) (hAz₂ : ∀ s ∈ Icc t₀ T, A ≤ z₂ s)
    {ψA : ℝ → ℝ} (hψA_cd : ContDiff ℝ ∞ ψA) (hψA_rg : ∀ x, 0 ≤ ψA x ∧ ψA x ≤ 1)
    (hψA_lo : ∀ x ≤ A - 1, ψA x = 0) (hψA_hi : ∀ x ≥ A, ψA x = 1)
    (hdψA_ts : tsupport (deriv ψA) ⊆ Ioo (A - 1) A) :
    ∀ t ∈ Icc t₀ T, m_ρ * |z₁ t - z₂ t| ≤
      (∫ x in Icc (A - 1) x₀, |ρ₁ t₀ x - ρ₂ t₀ x|) +
      (∫ x in Icc (A - 1) (max (z₁ t) (z₂ t)), |ρ₁ t x - ρ₂ t x|) +
      ∫ s in t₀..t, |(∫ x : ℝ, trafficFlux w₁ (ρ₁ s x) * deriv ψA x) -
        (∫ x : ℝ, trafficFlux w₂ (ρ₂ s x) * deriv ψA x)| := by
  have hm_le : m_ρ ≤ 1 := let ⟨_, hx⟩ := hρ₁₀_mem.exists; hx.1.trans hx.2
  have hψA_bd : ∀ x, |ψA x| ≤ 1 := fun x ↦ abs_le.mpr ⟨by linarith [(hψA_rg x).1], (hψA_rg x).2⟩
  let M (ρ : ℝ → ℝ → ℝ) (b t : ℝ) : ℝ :=
    (∫ x in Icc (A - 1) A, ρ t x * ψA x) + ∫ x in Icc A b, ρ t x
  let G (w : ℝ → ℝ) (ρ : ℝ → ℝ → ℝ) (s : ℝ) : ℝ := ∫ x : ℝ, trafficFlux w (ρ s x) * deriv ψA x
  have hρ_pre : ∀ {w : ℝ → ℝ} (hw_c : Continuous w) (hw_anti : StrictAntiOn w (Icc 0 1))
      (hf_loc : LocallyLipschitz (trafficFlux w)) {ρ₀ : ℝ → ℝ} {ρ : ℝ → ℝ → ℝ}
      (hρ₀_mem : ∀ᵐ x ∂volume, ρ₀ x ∈ Icc m_ρ 1) (htv : TauCeti.totalVariationOn volume ⊤ ρ₀ < ⊤)
      (hρ_sol : TauCeti.PDE.IsKruzkovEntropySolution1D (trafficFlux w) ρ₀ ρ)
      {z : ℝ → ℝ} (hz : IsFilippovTrajectoryOn w ρ t₀ T x₀ z) (hAz : ∀ s ∈ Icc t₀ T, A ≤ z s),
      (∀ t ≥ 0, ∀ᵐ x ∂volume, ρ t x ∈ Icc m_ρ 1) ∧
      (∀ t ∈ Icc t₀ T, M ρ (z t) t = M ρ x₀ t₀ + ∫ s in t₀..t, G w ρ s) ∧
      IntegrableOn (G w ρ) (Icc t₀ T) volume := by
    intro w hw_c hw_anti hf_loc ρ₀ ρ hρ₀_mem htv hρ_sol z hz hAz
    have hρ₀_loc := (locallyIntegrable_congr hρ_sol.ae_eq_zero).mp (hρ_sol.locallyIntegrable le_rfl)
    have hprod := ae_mem_Icc_prod_of_kruzkov hf_loc hρ_sol hm_le hρ₀_mem
    have htv_ae : ∀ᵐ s ∂volume.restrict (Ioi 0), TauCeti.totalVariationOn volume ⊤ (ρ s) < ⊤ :=
      (ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦ (kruzkov1D_totalVariationOn_le_locLip
        hf_loc (memLp_of_locallyIntegrable_ae_mem_Icc hρ₀_loc hρ₀_mem) hρ_sol
        (mem_Ioi.mp hs).le).trans_lt htv
    have hf_c : Continuous (trafficFlux w) := by rw [trafficFlux_def]; exact continuous_id.mul hw_c
    obtain ⟨_, Cf, _, hCf, hpt_bd, _⟩ := ae_bounds_of_mem_Icc hf_c hprod
    have hR₀ := deriv_eq_zero_of_tsupport_Ioo_abs (R := |A| + 2) hdψA_ts
      (by linarith [neg_abs_le A]) (by linarith [le_abs_self A])
    have hmass := lagrangian_mass_conservation_avg hw_c hw_anti hρ_sol hm_ρ hprod htv_ae ht₀ ht₀T
      hz hAz hψA_cd hψA_rg hψA_lo hψA_hi hdψA_ts
    have hG_i := integrableOn_flux_deriv_cutoff hf_c hρ_sol.memLp_top hprod hCf
      (fun y hy ↦ (hpt_bd y hy).2) ht₀ (b := T) (χ := fun _ ↦ 1) contDiff_const hψA_cd hR₀
    exact ⟨fun t ht ↦ kruzkov1D_ae_mem_Icc_locLip hf_loc hρ_sol hm_le hρ₀_mem ht,
      fun t ht ↦ by simpa only [(isFilippovTrajectoryOn_iff.mp hz).1] using hmass t ht,
      by simpa only [one_mul] using hG_i⟩
  obtain ⟨hρ₁_all, hmass₁, hG₁_int⟩ := hρ_pre hw₁_c hw₁_anti hf₁_loc hρ₁₀_mem htv₁ hρ₁_sol hz₁ hAz₁
  obtain ⟨hρ₂_all, hmass₂, hG₂_int⟩ := hρ_pre hw₂_c hw₂_anti hf₂_loc hρ₂₀_mem htv₂ hρ₂_sol hz₂ hAz₂
  have hdisj : ∀ p q r : ℝ, Disjoint (Ico p q) (Ico q r) := fun _ _ _ ↦
    Set.disjoint_left.mpr fun _ h1 h2 ↦ (h1.2.trans_le h2.1).false
  have hbd_mul : ∀ {f₁ f₂ : ℝ → ℝ} {c : ℝ}, LocallyIntegrable f₁ volume →
      LocallyIntegrable f₂ volume → A ≤ c →
      |((∫ x in Icc (A - 1) A, f₁ x * ψA x) - ∫ x in Icc (A - 1) A, f₂ x * ψA x) +
        ((∫ x in Icc A c, f₁ x) - ∫ x in Icc A c, f₂ x)| ≤ ∫ x in Icc (A - 1) c, |f₁ x - f₂ x| :=
    fun {f₁ f₂ c} hf₁ hf₂ hAc ↦ by
      have ha : IntegrableOn (fun x ↦ |f₁ x - f₂ x|) (Icc (A - 1) c) volume :=
        ((hf₁.sub hf₂).integrableOn_isCompact isCompact_Icc).abs
      rw [← integral_sub (integrableOn_mul_bdd isCompact_Icc hf₁ hψA_cd.continuous hψA_bd)
          (integrableOn_mul_bdd isCompact_Icc hf₂ hψA_cd.continuous hψA_bd),
        show (∫ x in Icc (A - 1) A, f₁ x * ψA x - f₂ x * ψA x) =
          ∫ x in Icc (A - 1) A, (f₁ x - f₂ x) * ψA x from
            setIntegral_congr_fun measurableSet_Icc fun _ _ ↦ by ring,
        ← integral_sub (hf₁.integrableOn_isCompact isCompact_Icc)
          (hf₂.integrableOn_isCompact isCompact_Icc)]
      have hbd1 : |∫ x in Icc (A - 1) A, (f₁ x - f₂ x) * ψA x| ≤
          ∫ x in Icc (A - 1) A, |f₁ x - f₂ x| :=
        (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans (setIntegral_mono_on
          (integrableOn_mul_bdd (K := Icc (A - 1) A) isCompact_Icc (hf₁.sub hf₂)
            hψA_cd.continuous hψA_bd).norm (ha.mono_set (Icc_subset_Icc_right hAc))
          measurableSet_Icc fun x _ ↦ by
            rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hψA_bd x))
      have hbd2 : |∫ x in Icc A c, f₁ x - f₂ x| ≤ ∫ x in Icc A c, |f₁ x - f₂ x| := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (μ := volume.restrict (Icc A c)) fun x ↦ f₁ x - f₂ x
      refine (abs_add_le _ _).trans ((add_le_add hbd1 hbd2).trans_eq ?_)
      rw [← setIntegral_congr_set Ico_ae_eq_Icc, ← setIntegral_congr_set Ico_ae_eq_Icc,
        ← setIntegral_congr_set Ico_ae_eq_Icc,
        ← setIntegral_union (hdisj _ _ _) measurableSet_Ico
          (ha.mono_set (Ico_subset_Icc_self.trans (Icc_subset_Icc_right hAc)))
          (ha.mono_set (Ico_subset_Icc_self.trans (Icc_subset_Icc_left (by linarith)))),
        Ico_union_Ico_eq_Ico (by linarith) hAc]
  have oneSide : ∀ {w₁ w₂ : ℝ → ℝ} {ρ₁ ρ₂ : ℝ → ℝ → ℝ},
      (∀ t ≥ 0, LocallyIntegrable (ρ₁ t) volume) → (∀ t ≥ 0, LocallyIntegrable (ρ₂ t) volume) →
      (∀ t ≥ 0, ∀ᵐ x ∂volume, ρ₁ t x ∈ Icc m_ρ 1) → ∀ {z₁ z₂ : ℝ → ℝ},
      (∀ s ∈ Icc t₀ T, A ≤ z₂ s) →
      (∀ t ∈ Icc t₀ T, M ρ₁ (z₁ t) t = M ρ₁ x₀ t₀ + ∫ s in t₀..t, G w₁ ρ₁ s) →
      (∀ t ∈ Icc t₀ T, M ρ₂ (z₂ t) t = M ρ₂ x₀ t₀ + ∫ s in t₀..t, G w₂ ρ₂ s) →
      IntegrableOn (G w₁ ρ₁) (Icc t₀ T) volume → IntegrableOn (G w₂ ρ₂) (Icc t₀ T) volume →
      A ≤ x₀ → ∀ {t : ℝ}, t ∈ Icc t₀ T → z₂ t ≤ z₁ t →
      m_ρ * (z₁ t - z₂ t) ≤ (∫ x in Icc (A - 1) x₀, |ρ₁ t₀ x - ρ₂ t₀ x|) +
        (∫ x in Icc (A - 1) (z₁ t), |ρ₁ t x - ρ₂ t x|) + ∫ s in t₀..t, |G w₁ ρ₁ s - G w₂ ρ₂ s| := by
    intro w₁ w₂ ρ₁ ρ₂ h1l h2l h1a z₁ z₂ hAz₂ hm1 hm2 hG1 hG2 hAx₀ t ht hle
    have ht_nn := ht₀.le.trans ht.1
    have hsp_z : ∫ x in Icc A (z₁ t), ρ₁ t x =
        (∫ x in Icc A (z₂ t), ρ₁ t x) + ∫ x in Icc (z₂ t) (z₁ t), ρ₁ t x := by
      rw [← setIntegral_congr_set Ico_ae_eq_Icc, ← setIntegral_congr_set Ico_ae_eq_Icc,
        ← setIntegral_congr_set Ico_ae_eq_Icc, ← Ico_union_Ico_eq_Ico (hAz₂ t ht) hle,
        setIntegral_union (hdisj _ _ _) measurableSet_Ico
          (((h1l t ht_nn).integrableOn_isCompact isCompact_Icc).mono_set Ico_subset_Icc_self)
          (((h1l t ht_nn).integrableOn_isCompact isCompact_Icc).mono_set Ico_subset_Icc_self)]
    have hm_low : m_ρ * (z₁ t - z₂ t) ≤ ∫ x in Icc (z₂ t) (z₁ t), ρ₁ t x :=
      (by rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hle)]; ring :
        m_ρ * (z₁ t - z₂ t) = ∫ _ in Icc (z₂ t) (z₁ t), m_ρ) ▸
      setIntegral_mono_ae_restrict (integrableOn_const isCompact_Icc.measure_lt_top.ne)
        ((h1l t ht_nn).integrableOn_isCompact isCompact_Icc)
        (ae_restrict_of_ae ((h1a t ht_nn).mono fun _ h ↦ h.1))
    have hI0 := hbd_mul (h1l t₀ ht₀.le) (h2l t₀ ht₀.le) hAx₀
    have hIt := (hbd_mul (h1l t ht_nn) (h2l t ht_nn) (hAz₂ t ht)).trans (setIntegral_mono_set
      (((h1l t ht_nn).sub (h2l t ht_nn)).integrableOn_isCompact isCompact_Icc).abs
      (ae_of_all _ fun _ ↦ abs_nonneg _) (Eventually.of_forall (Icc_subset_Icc_right hle)))
    have hIG : |(∫ s in t₀..t, G w₁ ρ₁ s) - ∫ s in t₀..t, G w₂ ρ₂ s| ≤
        ∫ s in t₀..t, |G w₁ ρ₁ s - G w₂ ρ₂ s| := by
      rw [← intervalIntegral.integral_sub
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (hG1.mono_set (Icc_subset_Icc_right ht.2)))
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (hG2.mono_set (Icc_subset_Icc_right ht.2)))]
      exact intervalIntegral.abs_integral_le_integral_abs ht.1
    have h1m := hm1 t ht; have h2m := hm2 t ht; dsimp only [M] at h1m h2m; rw [hsp_z] at h1m
    linarith [hm_low, (abs_le.mp hI0).2, (abs_le.mp hIt).1, (abs_le.mp hIG).2, h1m, h2m]
  intro t ht
  have hAx₀ : A ≤ x₀ := (isFilippovTrajectoryOn_iff.mp hz₁).1 ▸ hAz₁ t₀ ⟨le_rfl, ht₀T.le⟩
  rcases le_total (z₂ t) (z₁ t) with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.mpr hle), max_eq_left hle]
    exact oneSide (fun s hs ↦ hρ₁_sol.locallyIntegrable hs)
      (fun s hs ↦ hρ₂_sol.locallyIntegrable hs)
      hρ₁_all hAz₂ hmass₁ hmass₂ hG₁_int hG₂_int hAx₀ ht hle
  · rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub, max_eq_right hle]
    have hsym := oneSide (fun s hs ↦ hρ₂_sol.locallyIntegrable hs)
      (fun s hs ↦ hρ₁_sol.locallyIntegrable hs) hρ₂_all hAz₁ hmass₂ hmass₁ hG₂_int hG₁_int
      hAx₀ ht hle
    rwa [setIntegral_congr_fun measurableSet_Icc fun _ (_ : _ ∈ Icc (A - 1) x₀) ↦ abs_sub_comm _ _,
      setIntegral_congr_fun measurableSet_Icc fun _ (_ : _ ∈ Icc (A - 1) (z₂ t)) ↦
        abs_sub_comm _ _, intervalIntegral.integral_congr fun _ _ ↦ abs_sub_comm _ _] at hsym

private lemma kruzkov_ae_eq_Icc_of_cone {f : ℝ → ℝ} {L : ℝ≥0} (hf_lip : LipschitzWith L f)
    {u₀ v₀ : ℝ → ℝ} (hu₀ : MemLp u₀ ∞ volume) (hv₀ : MemLp v₀ ∞ volume) {u v : ℝ → ℝ → ℝ}
    (hu : TauCeti.PDE.IsKruzkovEntropySolution1D f u₀ u)
    (hv : TauCeti.PDE.IsKruzkovEntropySolution1D f v₀ v) {s a b : ℝ} (hs : 0 ≤ s) (hab : a ≤ b)
    (hagree : ∀ x ∈ Icc (a - (L : ℝ) * s) (b + (L : ℝ) * s), u₀ x = v₀ x) :
    u s =ᵐ[volume.restrict (Icc a b)] v s := by
  have hcone := kruzkov1D_cone_l1_contraction_locLip hf_lip.locallyLipschitz hu₀ hv₀ hu hv
    hf_lip.lipschitzOnWith hs hab
  rw [setIntegral_eq_zero_of_forall_eq_zero (t := Icc (a - (L : ℝ) * s) (b + (L : ℝ) * s))
    fun x hx ↦ by simp [hagree x hx]] at hcone
  exact ((integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _)
      (((hu.locallyIntegrable hs).sub (hv.locallyIntegrable hs)).integrableOn_isCompact
        isCompact_Icc).abs).mp
      (le_antisymm hcone (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _))).mono
    fun _ hx ↦ sub_eq_zero.mp (abs_eq_zero.mp hx)

/-- **$L^1$ initial-datum Lipschitz stability of traffic trajectories
(`\label{thm:rate_traffic}`)**: on the centered characteristic cone
`Icc (x₀ - 2 * Lw * T) (x₀ + 3 * Lw * T)`, two Filippov trajectories `z`, `zBar` from `(t₀, x₀)`
satisfy `|z t - zBar t| ≤ (2 / m_ρ) * ε` for all `t ∈ [t₀, T]`. -/
theorem traffic_trajectory_l1_lipschitz_stability {w : ℝ → ℝ} {Lw : ℝ≥0}
    (hw_anti : StrictAntiOn w (Icc 0 1)) (hw1 : w 1 = 0)
    (hw_lip : LipschitzOnWith Lw w (Icc 0 1)) {m_ρ : ℝ} (hm_ρ : 0 < m_ρ)
    {ρ₀ ρBar₀ : ℝ → ℝ} (hρ₀_mem : ∀ᵐ x ∂volume, ρ₀ x ∈ Icc m_ρ 1)
    (hρBar₀_mem : ∀ᵐ x ∂volume, ρBar₀ x ∈ Icc m_ρ 1)
    (htv₁ : TauCeti.totalVariationOn volume ⊤ ρ₀ < ⊤)
    (htv₂ : TauCeti.totalVariationOn volume ⊤ ρBar₀ < ⊤)
    {ρ ρBar : ℝ → ℝ → ℝ}
    (hρ_sol : TauCeti.PDE.IsKruzkovEntropySolution1D (trafficFlux (w ∘ clampUnit)) ρ₀ ρ)
    (hρBar_sol : TauCeti.PDE.IsKruzkovEntropySolution1D (trafficFlux (w ∘ clampUnit)) ρBar₀ ρBar)
    {t₀ T x₀ : ℝ} (ht₀ : 0 < t₀) (ht₀T : t₀ ≤ T)
    {z zBar : ℝ → ℝ} (hz : IsFilippovTrajectoryOn (w ∘ clampUnit) ρ t₀ T x₀ z)
    (hzBar : IsFilippovTrajectoryOn (w ∘ clampUnit) ρBar t₀ T x₀ zBar)
    {ε : ℝ}
    (hL1 : ∫ x in Icc (x₀ - 2 * (Lw : ℝ) * T) (x₀ + 3 * (Lw : ℝ) * T), |ρ₀ x - ρBar₀ x| ≤ ε) :
    ∀ t ∈ Icc t₀ T, |z t - zBar t| ≤ (2 / m_ρ) * ε := by
  have hε0 : 0 ≤ ε := (integral_nonneg fun _ ↦ abs_nonneg _).trans hL1
  have hcoef0 : 0 ≤ (2 / m_ρ) * ε := mul_nonneg (div_nonneg zero_le_two hm_ρ.le) hε0
  rcases eq_or_lt_of_le ht₀T with rfl | ht₀T_lt
  · intro t ht; rw [le_antisymm ht.2 ht.1, (isFilippovTrajectoryOn_iff.mp hz).1,
      (isFilippovTrajectoryOn_iff.mp hzBar).1, sub_self, abs_zero]; exact hcoef0
  rcases eq_or_lt_of_le (Lw.coe_nonneg : 0 ≤ (Lw : ℝ)) with hLw0 | hLw_pos
  · intro t ht
    have hz1 := traffic_filippovTrajectory_bounds hw_anti.antitoneOn hw1 hw_lip ht₀T hz t ht
    have hz2 := traffic_filippovTrajectory_bounds hw_anti.antitoneOn hw1 hw_lip ht₀T hzBar t ht
    rw [← hLw0, zero_mul, add_zero] at hz1 hz2
    rw [le_antisymm hz1.2 hz1.1, le_antisymm hz2.2 hz2.1, sub_self, abs_zero]; exact hcoef0
  have hm_le : m_ρ ≤ 1 := let ⟨_, hx⟩ := hρ₀_mem.exists; hx.1.trans hx.2
  let a : ℝ := x₀ - 2 * (Lw : ℝ) * T; let b : ℝ := x₀ + 3 * (Lw : ℝ) * T
  let A : ℝ := x₀ - 3 * (Lw : ℝ) * T - 2; have hT_pos : 0 < T := ht₀.trans ht₀T_lt
  have hab : a < b := by dsimp [a, b]; linarith [mul_pos hLw_pos hT_pos]
  let ρStar₀ : ℝ → ℝ := fun x ↦ if x ∈ Icc a b then ρ₀ x else m_ρ
  let ρBarStar₀ : ℝ → ℝ := fun x ↦ if x ∈ Icc a b then ρBar₀ x else m_ρ
  have hρ₀_loc := (locallyIntegrable_congr hρ_sol.ae_eq_zero).mp (hρ_sol.locallyIntegrable le_rfl)
  have hρBar₀_loc :=
    (locallyIntegrable_congr hρBar_sol.ae_eq_zero).mp (hρBar_sol.locallyIntegrable le_rfl)
  have hcut : ∀ {u₀ : ℝ → ℝ}, LocallyIntegrable u₀ volume → (∀ᵐ x ∂volume, u₀ x ∈ Icc m_ρ 1) →
      (∀ᵐ x ∂volume, (fun x ↦ if x ∈ Icc a b then u₀ x else m_ρ) x ∈ Icc m_ρ 1) ∧
      MemLp (fun x ↦ if x ∈ Icc a b then u₀ x else m_ρ) ∞ volume := fun {u₀} hu_loc hu_mem ↦ by
    have hm : ∀ᵐ x ∂volume, (fun x ↦ if x ∈ Icc a b then u₀ x else m_ρ) x ∈ Icc m_ρ 1 :=
      hu_mem.mono fun _ hx ↦ by dsimp only; split_ifs; exacts [hx, ⟨le_rfl, hm_le⟩]
    refine ⟨hm, memLp_of_locallyIntegrable_ae_mem_Icc ?_ hm⟩
    rw [show (fun x ↦ if x ∈ Icc a b then u₀ x else m_ρ) =
        fun x ↦ (Icc a b).indicator (fun y ↦ u₀ y - m_ρ) x + m_ρ from
      funext fun x ↦ by by_cases hx : x ∈ Icc a b <;> simp [hx]]
    exact (((hu_loc.sub continuous_const.locallyIntegrable).integrableOn_isCompact
      isCompact_Icc).integrable_indicator measurableSet_Icc).locallyIntegrable.add
        continuous_const.locallyIntegrable
  obtain ⟨hStar₁_mem, hStar₁_mlp⟩ := hcut hρ₀_loc hρ₀_mem
  obtain ⟨hStar₂_mem, hStar₂_mlp⟩ := hcut hρBar₀_loc hρBar₀_mem
  let f : ℝ → ℝ := trafficFlux (w ∘ clampUnit)
  have hf_lip := lipschitzWith_trafficFlux_comp_clampUnit hw_anti.antitoneOn hw1 hw_lip
  obtain ⟨ρStar, hρStar_sol⟩ := kruzkov1D_exists_locLip hf_lip.locallyLipschitz hStar₁_mlp
  obtain ⟨ρBarStar, hρBarStar_sol⟩ := kruzkov1D_exists_locLip hf_lip.locallyLipschitz hStar₂_mlp
  let c₁ : ℝ := x₀ - (Lw : ℝ) * T; let c₂ : ℝ := x₀ + 2 * (Lw : ℝ) * T
  have hAz : ∀ {ρ_s : ℝ → ℝ → ℝ} {ζ : ℝ → ℝ},
      IsFilippovTrajectoryOn (w ∘ clampUnit) ρ_s t₀ T x₀ ζ → ∀ s ∈ Icc t₀ T, A ≤ ζ s :=
    fun hζ s hs ↦ by
      have h1 := (traffic_filippovTrajectory_bounds hw_anti.antitoneOn hw1 hw_lip ht₀T hζ s hs).1
      dsimp [A]; linarith [mul_pos hLw_pos hT_pos]
  have hfil_star : ∀ {u₀ : ℝ → ℝ}, LocallyIntegrable u₀ volume →
      (∀ᵐ x ∂volume, u₀ x ∈ Icc m_ρ 1) →
      MemLp (fun x ↦ if x ∈ Icc a b then u₀ x else m_ρ) ∞ volume →
      ∀ {u uStar : ℝ → ℝ → ℝ}, TauCeti.PDE.IsKruzkovEntropySolution1D f u₀ u →
      TauCeti.PDE.IsKruzkovEntropySolution1D f (fun x ↦ if x ∈ Icc a b then u₀ x else m_ρ) uStar →
      ∀ {ζ : ℝ → ℝ}, IsFilippovTrajectoryOn (w ∘ clampUnit) u t₀ T x₀ ζ →
      IsFilippovTrajectoryOn (w ∘ clampUnit) uStar t₀ T x₀ ζ :=
    fun {u₀} hu₀_loc hu₀_mem hStar_mlp {u uStar} hu huStar {ζ} hζ ↦
      isFilippovTrajectoryOn_congr_ae_Ioo (a := c₁) (b := c₂) (fun s hs ↦
        ae_restrict_of_ae_restrict_of_subset
          Ioo_subset_Icc_self (kruzkov_ae_eq_Icc_of_cone hf_lip
            (memLp_of_locallyIntegrable_ae_mem_Icc hu₀_loc hu₀_mem) hStar_mlp hu huStar
            (ht₀.le.trans hs.1) (by dsimp [c₁, c₂]; nlinarith [mul_pos hLw_pos hT_pos])
            fun x hx ↦ by
              have := mul_le_mul_of_nonneg_left hs.2 Lw.coe_nonneg
              exact (ite_eq_left_iff.mpr fun h ↦ (h ⟨by dsimp [a, c₁] at *; linarith [hx.1],
                by dsimp [b, c₂] at *; linarith [hx.2]⟩).elim).symm)) (fun s hs ↦ by
            have hbd := traffic_filippovTrajectory_bounds hw_anti.antitoneOn hw1 hw_lip ht₀T hζ s hs
            have := mul_le_mul_of_nonneg_left (by linarith [hs.2] : s - t₀ ≤ T) Lw.coe_nonneg
            exact ⟨by dsimp [c₁]; linarith [hbd.1, mul_pos hLw_pos hT_pos],
              by dsimp [c₂]; linarith [hbd.2]⟩) hζ
  obtain ⟨_, _, hψ_of⟩ := exists_uniform_shifted_ramps
  obtain ⟨ψA, hψA_cd, hψA_rg, hψA_lo, hψA_hi, hdψA_ts, _, _⟩ := hψ_of A
  have hw_c_anti : StrictAntiOn (w ∘ clampUnit) (Icc 0 1) := fun x hx y hy hxy ↦ by
    simpa only [Function.comp_apply, clampUnit_eq_self hx, clampUnit_eq_self hy] using
      hw_anti hx hy hxy
  have hlag := traffic_trajectory_lagrangian_diff_le (continuous_comp_clampUnit hw_lip) hw_c_anti
    hf_lip.locallyLipschitz (continuous_comp_clampUnit hw_lip) hw_c_anti hf_lip.locallyLipschitz
    hm_ρ hStar₁_mem hStar₂_mem (totalVariationOn_cutoff_lt_top hρ₀_loc hm_ρ hρ₀_mem htv₁ hab)
    (totalVariationOn_cutoff_lt_top hρBar₀_loc hm_ρ hρBar₀_mem htv₂ hab)
    hρStar_sol hρBarStar_sol ht₀ ht₀T_lt
    (hfil_star hρ₀_loc hρ₀_mem hStar₁_mlp hρ_sol hρStar_sol hz)
    (hfil_star hρBar₀_loc hρBar₀_mem hStar₂_mlp hρBar_sol hρBarStar_sol hzBar)
    (hAz hz) (hAz hzBar) (ψA := ψA) hψA_cd hψA_rg hψA_lo hψA_hi hdψA_ts
  have hinit_all : Integrable (fun x ↦ |ρStar₀ x - ρBarStar₀ x|) volume := by
    rw [show (fun x ↦ |ρStar₀ x - ρBarStar₀ x|) = (Icc a b).indicator (fun x ↦ |ρ₀ x - ρBar₀ x|)
      from funext fun x ↦ by dsimp [ρStar₀, ρBarStar₀]; by_cases hx : x ∈ Icc a b <;> simp [hx]]
    exact IntegrableOn.integrable_indicator (((hρ₀_loc.sub hρBar₀_loc).integrableOn_isCompact
      (isCompact_Icc (a := a) (b := b))).abs) measurableSet_Icc
  have hdiff_star : ∀ {s p q : ℝ}, 0 ≤ s → s ≤ T →
      ∫ x in Icc p q, |ρStar s x - ρBarStar s x| ≤ ε := fun {s p q} hs0 _ ↦
    (lt_or_ge q p).elim (fun h ↦ by rw [Icc_eq_empty_of_lt h, setIntegral_empty]; exact hε0)
      fun hpq ↦ (kruzkov1D_cone_l1_contraction_locLip hf_lip.locallyLipschitz hStar₁_mlp
        hStar₂_mlp hρStar_sol hρBarStar_sol hf_lip.lipschitzOnWith hs0 hpq).trans
        ((setIntegral_le_integral hinit_all (ae_of_all _ fun _ ↦ abs_nonneg _)).trans
          (by rw [← integral_indicator measurableSet_Icc] at hL1
              rwa [show ∫ x : ℝ, |ρStar₀ x - ρBarStar₀ x| =
                  ∫ x : ℝ, (Icc a b).indicator (fun x ↦ |ρ₀ x - ρBar₀ x|) x from
                integral_congr_ae (ae_of_all _ fun x ↦ by
                  dsimp [ρStar₀, ρBarStar₀]; by_cases hx : x ∈ Icc a b <;> simp [hx])]))
  have hconst_flux : ∀ {u₀ : ℝ → ℝ} (hu₀_mlp : MemLp u₀ ∞ volume) {u : ℝ → ℝ → ℝ}
      (hu : TauCeti.PDE.IsKruzkovEntropySolution1D f u₀ u), (∀ x < a, u₀ x = m_ρ) →
      ∀ s ∈ Icc t₀ T, ∫ x : ℝ, f (u s x) * deriv ψA x = ∫ x in Icc (A - 1) A, f m_ρ * deriv ψA x :=
    fun {u₀} hu₀_mlp {u} hu hleft s hs ↦ by
      have hae := kruzkov_ae_eq_Icc_of_cone hf_lip hu₀_mlp (memLp_top_const m_ρ) hu
        (TauCeti.PDE.isKruzkovEntropySolution1D_const f m_ρ) (a := A - 1) (b := A)
        (ht₀.le.trans hs.1) (by linarith) fun x hx ↦ hleft x (by
          have := mul_le_mul_of_nonneg_left hs.2 Lw.coe_nonneg; dsimp [A, a] at *; linarith [hx.2])
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (A - 1) A) fun x hx ↦ by
        simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (Ioo_subset_Icc_self (hdψA_ts hm))]]
      exact integral_congr_ae (hae.mono fun x hx ↦ by change f _ * _ = _; rw [hx])
  have hG_s : ∀ s ∈ Icc t₀ T, (∫ x : ℝ, f (ρStar s x) * deriv ψA x) -
      (∫ x : ℝ, f (ρBarStar s x) * deriv ψA x) = 0 := fun s hs ↦ by
    rw [hconst_flux hStar₁_mlp hρStar_sol (fun x hx ↦ ite_eq_right_iff.mpr fun h ↦
        (hx.not_ge h.1).elim) s hs,
      hconst_flux hStar₂_mlp hρBarStar_sol (fun x hx ↦ ite_eq_right_iff.mpr fun h ↦
        (hx.not_ge h.1).elim) s hs, sub_self]
  intro t ht
  have hG0 : ∫ s in t₀..t, |(∫ x : ℝ, f (ρStar s x) * deriv ψA x) -
      ∫ x : ℝ, f (ρBarStar s x) * deriv ψA x| = 0 :=
    (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ by
      rw [uIcc_of_le ht.1] at hs; dsimp only; rw [hG_s s ⟨hs.1, hs.2.trans ht.2⟩, abs_zero]).trans
      intervalIntegral.integral_zero
  have hm_bd : m_ρ * |z t - zBar t| ≤ 2 * ε := by
    linarith [hlag t ht, hdiff_star ht₀.le ht₀T_lt.le (p := A - 1) (q := x₀),
      hdiff_star (ht₀.le.trans ht.1) ht.2 (p := A - 1) (q := max (z t) (zBar t)), hG0]
  rw [div_mul_eq_mul_div, le_div_iff₀ hm_ρ]; linarith

/-- **Hölder initial-datum stability of traffic trajectories (`\label{thm:rate_traffic}`)**:
under the hypotheses of `traffic_trajectory_l1_lipschitz_stability` together with total variation
bounds `TV(ρ₀) ≤ V₁` and `TV(ρBar₀) ≤ V₂`,
`|z t - zBar t| ≤ (1 + (T - t₀) * (1 + 2 / m_ρ) * Lw + (V₁ + V₂) / m_ρ) * √ε` for all
`t ∈ [t₀, T]`. -/
theorem traffic_trajectory_holder_stability {w : ℝ → ℝ} {Lw : ℝ≥0}
    (hw_anti : StrictAntiOn w (Icc 0 1)) (hw1 : w 1 = 0)
    (hw_lip : LipschitzOnWith Lw w (Icc 0 1)) {m_ρ : ℝ} (hm_ρ : 0 < m_ρ)
    {ρ₀ ρBar₀ : ℝ → ℝ} (hρ₀_mem : ∀ᵐ x ∂volume, ρ₀ x ∈ Icc m_ρ 1)
    (hρBar₀_mem : ∀ᵐ x ∂volume, ρBar₀ x ∈ Icc m_ρ 1)
    {V₁ V₂ : ℝ} (hV₁ : 0 ≤ V₁) (hV₂ : 0 ≤ V₂)
    (htv₁ : TauCeti.totalVariationOn volume ⊤ ρ₀ ≤ ENNReal.ofReal V₁)
    (htv₂ : TauCeti.totalVariationOn volume ⊤ ρBar₀ ≤ ENNReal.ofReal V₂)
    {ρ ρBar : ℝ → ℝ → ℝ}
    (hρ_sol : TauCeti.PDE.IsKruzkovEntropySolution1D (trafficFlux (w ∘ clampUnit)) ρ₀ ρ)
    (hρBar_sol : TauCeti.PDE.IsKruzkovEntropySolution1D (trafficFlux (w ∘ clampUnit)) ρBar₀ ρBar)
    {t₀ T x₀ : ℝ} (ht₀ : 0 < t₀) (ht₀T : t₀ ≤ T)
    {z zBar : ℝ → ℝ} (hz : IsFilippovTrajectoryOn (w ∘ clampUnit) ρ t₀ T x₀ z)
    (hzBar : IsFilippovTrajectoryOn (w ∘ clampUnit) ρBar t₀ T x₀ zBar)
    {ε : ℝ}
    (hL1 : ∫ x in Icc (x₀ - 2 * (Lw : ℝ) * T) (x₀ + 3 * (Lw : ℝ) * T), |ρ₀ x - ρBar₀ x| ≤ ε) :
    ∀ t ∈ Icc t₀ T,
      |z t - zBar t| ≤ (1 + (T - t₀) * (1 + 2 / m_ρ) * (Lw : ℝ) + (V₁ + V₂) / m_ρ) * √ε := by
  intro t ht; have hT_nn := sub_nonneg.mpr ht₀T
  have hε0 : 0 ≤ ε := (integral_nonneg fun _ ↦ abs_nonneg _).trans hL1
  have hV_nn : 0 ≤ (V₁ + V₂) / m_ρ := div_nonneg (add_nonneg hV₁ hV₂) hm_ρ.le
  rcases le_or_gt (√ε) (m_ρ / 2) with hle | hlt
  · have hterm_nn : 0 ≤ (T - t₀) * (1 + 2 / m_ρ) * (Lw : ℝ) :=
      mul_nonneg (mul_nonneg hT_nn (add_nonneg zero_le_one (div_nonneg zero_le_two hm_ρ.le)))
        Lw.coe_nonneg
    have h1 : (2 / m_ρ) * ε ≤ √ε :=
      (mul_le_mul_of_nonneg_left ((Real.mul_self_sqrt hε0).symm.trans_le
        (mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg ε)))
        (div_nonneg zero_le_two hm_ρ.le)).trans_eq (by field_simp [hm_ρ.ne'])
    exact (traffic_trajectory_l1_lipschitz_stability hw_anti hw1 hw_lip hm_ρ hρ₀_mem hρBar₀_mem
      (htv₁.trans_lt ENNReal.ofReal_lt_top) (htv₂.trans_lt ENNReal.ofReal_lt_top)
      hρ_sol hρBar_sol ht₀ ht₀T hz hzBar hL1 t ht).trans
      (h1.trans (by nlinarith [Real.sqrt_nonneg ε, hterm_nn, hV_nn]))
  · have hz1 := traffic_filippovTrajectory_bounds hw_anti.antitoneOn hw1 hw_lip ht₀T hz t ht
    have hz2 := traffic_filippovTrajectory_bounds hw_anti.antitoneOn hw1 hw_lip ht₀T hzBar t ht
    have hLw_t := mul_le_mul_of_nonneg_left (by linarith [ht.2] : t - t₀ ≤ T - t₀) Lw.coe_nonneg
    have hdiff : |z t - zBar t| ≤ (T - t₀) * (Lw : ℝ) :=
      abs_le.mpr ⟨by linarith [hz1.1, hz2.2, hLw_t], by linarith [hz1.2, hz2.1, hLw_t]⟩
    have h1_lt : 1 < (2 / m_ρ) * √ε := (by field_simp [hm_ρ.ne'] : (1 : ℝ) = (2 / m_ρ) * (m_ρ / 2)
      ).trans_lt (mul_lt_mul_of_pos_left hlt (div_pos zero_lt_two hm_ρ))
    exact hdiff.trans ((by nlinarith [mul_nonneg hT_nn Lw.coe_nonneg, h1_lt] :
        (T - t₀) * (Lw : ℝ) ≤ ((T - t₀) * (2 / m_ρ) * (Lw : ℝ)) * √ε).trans
      (by nlinarith [mul_nonneg hT_nn Lw.coe_nonneg, Real.sqrt_nonneg ε, hV_nn]))

private lemma extFn_comp_clampUnit (w : AnchoredLipUnit) : w.extFn ∘ clampUnit = w.extFn :=
  funext fun r ↦ by
    simp only [Function.comp_apply, AnchoredLipUnit.extFn_apply,
      clampUnit_eq_self (clampUnit_mem_Icc r)]

private lemma totalVariationOn_disjoint_opens_tendsto_zero {ρ₀ : ℝ → ℝ}
    (hρ₀_loc : LocallyIntegrable ρ₀ volume) {V : ℝ} (hV : 0 ≤ V)
    (htv₀ : TauCeti.totalVariationOn volume ⊤ ρ₀ ≤ ENNReal.ofReal V)
    {Ω : ℕ → TopologicalSpace.Opens ℝ} (hdisj : ∀ i j : ℕ, i < j → Disjoint (Ω i) (Ω j)) :
    Tendsto (fun k ↦ (TauCeti.totalVariationOn volume (Ω k) ρ₀).toReal) atTop (𝓝 0) := by
  let S : ℕ → TopologicalSpace.Opens ℝ := fun n ↦ Finset.sup (Finset.range n) Ω
  have hsum : ∀ n, ∑ k ∈ Finset.range n, TauCeti.totalVariationOn volume (Ω k) ρ₀ =
      TauCeti.totalVariationOn volume (S n) ρ₀ := fun n ↦ by
    induction n with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, S, Finset.sup_empty]
      symm; rw [TauCeti.totalVariationOn_def]
      refine le_antisymm (iSup_le fun φ ↦ iSup_le fun _ ↦ ?_) bot_le
      simp [show (φ : ℝ → ℝ) = 0 from funext fun x ↦ image_eq_zero_of_notMem_tsupport
        fun hx ↦ by simpa using φ.tsupport_subset hx]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, show S (n + 1) = S n ⊔ Ω n by
          simp [S, Finset.range_add_one, sup_comm],
        TauCeti.totalVariationOn_sup_of_disjoint (hρ₀_loc.locallyIntegrableOn _)
          (Finset.disjoint_sup_left.mpr fun k hk ↦ hdisj k n (Finset.mem_range.mp hk))]
  exact (summable_of_sum_range_le (fun _ ↦ ENNReal.toReal_nonneg) fun n ↦ by
    rw [← ENNReal.toReal_sum fun k _ ↦
      ((TauCeti.totalVariationOn_mono le_top).trans htv₀ |>.trans_lt ENNReal.ofReal_lt_top).ne]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      ((hsum n).symm ▸ (TauCeti.totalVariationOn_mono le_top).trans htv₀)).trans_eq
      (ENNReal.toReal_ofReal hV)).tendsto_atTop_zero

/-- **Flux-perturbation Lipschitz stability of traffic trajectories (`\label{thm:rate_flux}`)**:
for `w, wBar ∈ TrafficLambdaSet` with `‖w - wBar‖ ≤ ε`, common initial density `ρ₀ ∈ [m_ρ, 1]`
with `TV(ρ₀) ≤ V`, and `0 < t₀ ≤ T`, `|z t - zBar t| ≤ ((4 * T * V + (T - t₀)) / m_ρ) * ε` for
all `t ∈ [t₀, T]`. -/
theorem traffic_trajectory_flux_lipschitz_stability
    {w wBar : AnchoredLipUnit} (hw : w ∈ TrafficLambdaSet) (hwBar : wBar ∈ TrafficLambdaSet)
    {ε : ℝ} (hε : ‖w - wBar‖ ≤ ε) {m_ρ : ℝ} (hm_ρ : 0 < m_ρ)
    {ρ₀ : ℝ → ℝ} (hρ₀_mem : ∀ᵐ x ∂volume, ρ₀ x ∈ Icc m_ρ 1)
    {V : ℝ} (hV : 0 ≤ V) (htv₀ : TauCeti.totalVariationOn volume ⊤ ρ₀ ≤ ENNReal.ofReal V)
    {ρ ρBar : ℝ → ℝ → ℝ}
    (hρ_sol : TauCeti.PDE.IsKruzkovEntropySolution1D (trafficFlux w.extFn) ρ₀ ρ)
    (hρBar_sol : TauCeti.PDE.IsKruzkovEntropySolution1D (trafficFlux wBar.extFn) ρ₀ ρBar)
    {t₀ T x₀ : ℝ} (ht₀ : 0 < t₀) (ht₀T : t₀ ≤ T)
    {z zBar : ℝ → ℝ} (hz : IsFilippovTrajectoryOn w.extFn ρ t₀ T x₀ z)
    (hzBar : IsFilippovTrajectoryOn wBar.extFn ρBar t₀ T x₀ zBar) :
    ∀ t ∈ Icc t₀ T, |z t - zBar t| ≤ ((4 * T * V + (T - t₀)) / m_ρ) * ε := by
  have hε0 : 0 ≤ ε := (norm_nonneg (w - wBar)).trans hε
  have hT_nn := sub_nonneg.mpr ht₀T; have hT_pos : 0 < T := ht₀.trans_le ht₀T
  have hcoef0 : 0 ≤ ((4 * T * V + (T - t₀)) / m_ρ) * ε :=
    mul_nonneg (div_nonneg (by positivity) hm_ρ.le) hε0
  rcases eq_or_lt_of_le ht₀T with rfl | ht₀T_lt
  · intro t ht; rw [le_antisymm ht.2 ht.1, (isFilippovTrajectoryOn_iff.mp hz).1,
      (isFilippovTrajectoryOn_iff.mp hzBar).1, sub_self, abs_zero]; exact hcoef0
  obtain ⟨hw_anti, hw1, -⟩ :=
    isTrafficSpeed_iff.mp (isTrafficSpeed_extFn_of_mem_trafficLambdaSet hw)
  obtain ⟨hwBar_anti, hwBar1, -⟩ :=
    isTrafficSpeed_iff.mp (isTrafficSpeed_extFn_of_mem_trafficLambdaSet hwBar)
  have hw_clamp := extFn_comp_clampUnit w; have hwBar_clamp := extFn_comp_clampUnit wBar
  let f₁ := trafficFlux w.extFn; let f₂ := trafficFlux wBar.extFn
  have hf₁_lip : LipschitzWith ‖w‖₊ f₁ := by
    simpa only [f₁, hw_clamp] using lipschitzWith_trafficFlux_comp_clampUnit
      hw_anti.antitoneOn hw1 w.lipschitzWith_extFn.lipschitzOnWith
  have hf₂_lip : LipschitzWith ‖wBar‖₊ f₂ := by
    simpa only [f₂, hwBar_clamp] using lipschitzWith_trafficFlux_comp_clampUnit
      hwBar_anti.antitoneOn hwBar1 wBar.lipschitzWith_extFn.lipschitzOnWith
  have hdiff_lip : LipschitzWith (2 * ‖w - wBar‖₊) (fun s ↦ f₁ s - f₂ s) := by
    simpa only [f₁, f₂, hw_clamp, hwBar_clamp, Pi.sub_def] using
      lipschitzWith_trafficFlux_comp_clampUnit_sub w.extFn_one wBar.extFn_one
        (w.lipschitzWith_extFn_sub wBar).lipschitzOnWith
  let LmaxNN : ℝ≥0 := max ‖w‖₊ ‖wBar‖₊; let Lmax : ℝ := (LmaxNN : ℝ)
  have hf₁_Lmax := hf₁_lip.weaken (le_max_left ‖w‖₊ ‖wBar‖₊)
  have hf₂_Lmax := hf₂_lip.weaken (le_max_right ‖w‖₊ ‖wBar‖₊)
  have hLmax_nn : 0 ≤ Lmax := LmaxNN.coe_nonneg
  have hm_le : m_ρ ≤ 1 := let ⟨_, hx⟩ := hρ₀_mem.exists; hx.1.trans hx.2
  have hρ₀_loc := (locallyIntegrable_congr hρ_sol.ae_eq_zero).mp (hρ_sol.locallyIntegrable le_rfl)
  have hρ₀_mlp := memLp_of_locallyIntegrable_ae_mem_Icc hρ₀_loc hρ₀_mem
  have htv_lt : TauCeti.totalVariationOn volume ⊤ ρ₀ < ⊤ := htv₀.trans_lt ENNReal.ofReal_lt_top
  have hρ_abs : ∀ᵐ p ∂volume.restrict (Ioi 0 ×ˢ univ), |ρ p.1 p.2| ≤ 1 :=
    (ae_mem_Icc_prod_of_kruzkov hf₁_lip.locallyLipschitz hρ_sol hm_le hρ₀_mem).mono fun _ h ↦
      abs_le.mpr ⟨by linarith [hm_ρ, h.1], h.2⟩
  have hρBar_abs : ∀ᵐ p ∂volume.restrict (Ioi 0 ×ˢ univ), |ρBar p.1 p.2| ≤ 1 :=
    (ae_mem_Icc_prod_of_kruzkov hf₂_lip.locallyLipschitz hρBar_sol hm_le hρ₀_mem).mono fun _ h ↦
      abs_le.mpr ⟨by linarith [hm_ρ, h.1], h.2⟩
  have htwo_flux : ∀ s ∈ Icc t₀ T, ∀ a b : ℝ, a ≤ b →
      ∫ x in Icc a b, |ρ s x - ρBar s x| ≤ 2 * ε * V * T := fun s hs a b hab ↦ by
    have hs_nn := ht₀.le.trans hs.1
    have hcone := kruzkov1D_twoFlux_cone_l1_bound hρ_sol hρBar_sol zero_le_one hρ_abs hρBar_abs
      hf₁_lip.lipschitzOnWith hdiff_lip.lipschitzOnWith hV hs_nn
      (Or.inr fun r hr ↦ (kruzkov1D_totalVariationOn_le_locLip hf₂_lip.locallyLipschitz hρ₀_mlp
        hρBar_sol hr.1.le).trans htv₀) hab
    rw [show ∫ x in Icc (a - (‖w‖₊ : ℝ) * s) (b + (‖w‖₊ : ℝ) * s), |ρ₀ x - ρ₀ x| = 0 by simp,
      zero_add] at hcone
    exact hcone.trans (mul_le_mul (mul_le_mul_of_nonneg_right
      (by simp only [NNReal.coe_mul, NNReal.coe_ofNat, coe_nnNorm]; linarith) hV)
      hs.2 hs_nn (by positivity))
  let step : ℝ := 4 + 2 * Lmax * T; let A : ℕ → ℝ := fun k ↦ x₀ - (k + 1 : ℝ) * step - 2
  let Ω : ℕ → TopologicalSpace.Opens ℝ :=
    fun k ↦ ⟨Ioo (A k - 1 - Lmax * T - 1) (A k + Lmax * T + 1), isOpen_Ioo⟩
  let v : ℕ → ℝ := fun k ↦ (TauCeti.totalVariationOn volume (Ω k) ρ₀).toReal
  have hv_lim := totalVariationOn_disjoint_opens_tendsto_zero (Ω := Ω) hρ₀_loc hV htv₀
    fun i j hij ↦ disjoint_iff.mpr (TopologicalSpace.Opens.ext (Set.eq_empty_of_forall_notMem
      fun x hx ↦ by
        have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
        have : 0 ≤ step := by dsimp [step]; positivity
        dsimp [Ω, A] at hx; nlinarith [hx.1.1, hx.2.2]))
  obtain ⟨Cd, hCd0, hψ_of⟩ := exists_uniform_shifted_ramps
  let K : ℝ := 1 + 2 * Lmax * T; let C_err : ℝ := (T - t₀) * (2 * Cd * Lmax * K)
  have hk_bd : ∀ k : ℕ, ∀ t ∈ Icc t₀ T,
      m_ρ * |z t - zBar t| ≤ (4 * T * V + (T - t₀)) * ε + C_err * v k := fun k t ht ↦ by
    obtain ⟨ψA, hψA_cd, hψA_rg, hψA_lo, hψA_hi, hdψA_ts, hdψA_bd, hdψA_int⟩ := hψ_of (A k)
    have hstep_ge : 4 ≤ step := by dsimp [step]; linarith [mul_nonneg hLmax_nn hT_pos.le]
    have hAk_le : A k ≤ x₀ := by
      dsimp [A]; nlinarith [show (1 : ℝ) ≤ (k : ℝ) + 1 by linarith [Nat.cast_nonneg (α := ℝ) k]]
    have hAz : ∀ s ∈ Icc t₀ T, A k ≤ z s := fun s hs ↦ hAk_le.trans
      (traffic_filippovTrajectory_bounds hw_anti.antitoneOn hw1
        w.lipschitzWith_extFn.lipschitzOnWith ht₀T (by rwa [hw_clamp]) s hs).1
    have hAzBar : ∀ s ∈ Icc t₀ T, A k ≤ zBar s := fun s hs ↦ hAk_le.trans
      (traffic_filippovTrajectory_bounds hwBar_anti.antitoneOn hwBar1
        wBar.lipschitzWith_extFn.lipschitzOnWith ht₀T (by rwa [hwBar_clamp]) s hs).1
    have hlag := traffic_trajectory_lagrangian_diff_le w.lipschitzWith_extFn.continuous
      hw_anti hf₁_lip.locallyLipschitz wBar.lipschitzWith_extFn.continuous hwBar_anti
      hf₂_lip.locallyLipschitz hm_ρ hρ₀_mem hρ₀_mem htv_lt htv_lt hρ_sol hρBar_sol ht₀ ht₀T_lt
      hz hzBar hAz hAzBar hψA_cd hψA_rg hψA_lo hψA_hi hdψA_ts t ht
    have hfin_k : TauCeti.totalVariationOn volume (Ω k) ρ₀ < ⊤ :=
      (TauCeti.totalVariationOn_mono le_top).trans htv₀ |>.trans_lt ENNReal.ofReal_lt_top
    obtain ⟨g_k, hg_ae, -, hg_ev⟩ := TauCeti.exists_ae_eq_rightContinuous_eVariationOn_Ioo
      (by linarith [mul_nonneg hLmax_nn hT_pos.le] : A k - 1 - Lmax * T - 1 < A k + Lmax * T + 1)
      (hρ₀_loc.locallyIntegrableOn _) hfin_k
    let c_k : ℝ := max m_ρ (min 1 (g_k (A k)))
    have hc_01 : c_k ∈ Icc (0 : ℝ) 1 := ⟨hm_ρ.le.trans (le_max_left _ _),
      max_le hm_le (min_le_left _ _)⟩
    let Jk : Set ℝ := Icc (A k - 1 - Lmax * T) (A k + Lmax * T)
    have hJk_sub : Jk ⊆ (Ω k : Set ℝ) := fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hρ₀_ck : ∀ᵐ x ∂volume.restrict Jk, |ρ₀ x - c_k| ≤ v k := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hJk_sub hg_ae,
        ae_restrict_of_ae hρ₀_mem, ae_restrict_mem measurableSet_Icc] with x hxg hx_mem hx_Jk
      have hcl_lip : LipschitzWith 1 (fun r : ℝ ↦ max m_ρ (min 1 r)) := by
        simpa using
          (LipschitzWith.const m_ρ).max ((LipschitzWith.const (1 : ℝ)).min LipschitzWith.id)
      have hdist1 : |ρ₀ x - c_k| ≤ |g_k x - g_k (A k)| := by
        rw [← show max m_ρ (min 1 (g_k x)) = ρ₀ x by
          rw [hxg, min_eq_right hx_mem.2, max_eq_right hx_mem.1]]
        simpa [Real.dist_eq, c_k] using hcl_lip.dist_le_mul (g_k x) (g_k (A k))
      have hed := (eVariationOn.edist_le g_k (hJk_sub hx_Jk) (show A k ∈ (Ω k : Set ℝ) from
        ⟨by linarith [mul_nonneg hLmax_nn hT_pos.le],
          by linarith [mul_nonneg hLmax_nn hT_pos.le]⟩)).trans_eq hg_ev
      exact hdist1.trans (by
        rw [← Real.dist_eq, ← ENNReal.toReal_ofReal dist_nonneg, ← edist_dist]
        exact ENNReal.toReal_mono hfin_k.ne hed)
    have hcone_c : ∀ {f : ℝ → ℝ} (hf_lip : LipschitzWith LmaxNN f) {u : ℝ → ℝ → ℝ}
        (hu : TauCeti.PDE.IsKruzkovEntropySolution1D f ρ₀ u) {s : ℝ}, s ∈ Icc t₀ T →
        ∫ x in Icc (A k - 1) (A k), |u s x - c_k| ≤ K * v k := fun {f} hf_lip {u} hu {s} hs ↦ by
      have hi_Jk : IntegrableOn (fun x ↦ |ρ₀ x - c_k|) Jk volume :=
        ((hρ₀_loc.sub continuous_const.locallyIntegrable).integrableOn_isCompact isCompact_Icc).abs
      have hsub_Jk : Icc (A k - 1 - Lmax * s) (A k + Lmax * s) ⊆ Jk := fun x hx ↦ by
        have := mul_le_mul_of_nonneg_left hs.2 hLmax_nn
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      exact (kruzkov1D_cone_l1_contraction_locLip hf_lip.locallyLipschitz hρ₀_mlp
        (memLp_top_const c_k) hu (TauCeti.PDE.isKruzkovEntropySolution1D_const f c_k)
        hf_lip.lipschitzOnWith (ht₀.le.trans hs.1) (a := A k - 1) (b := A k) (by linarith)).trans
        ((setIntegral_mono_set hi_Jk (ae_of_all _ fun _ ↦ abs_nonneg _)
          (Eventually.of_forall hsub_Jk)).trans ((setIntegral_mono_ae_restrict hi_Jk
            (integrableOn_const isCompact_Icc.measure_lt_top.ne) hρ₀_ck).trans_eq (by
              rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
                ENNReal.toReal_ofReal (by linarith [mul_nonneg hLmax_nn hT_pos.le])]
              dsimp [K]; ring)))
    have hdψ_0 : ∀ x ∉ Icc (A k - 1) (A k), deriv ψA x = 0 := fun x hx ↦
      image_eq_zero_of_notMem_tsupport fun hm ↦ hx (Ioo_subset_Icc_self (hdψA_ts hm))
    let G₁ (s : ℝ) := ∫ x : ℝ, f₁ (ρ s x) * deriv ψA x
    let G₂ (s : ℝ) := ∫ x : ℝ, f₂ (ρBar s x) * deriv ψA x
    have hG_bd : ∀ s ∈ Icc t₀ T, |G₁ s - G₂ s| ≤ ε + (2 * Cd * Lmax * K) * v k := fun s hs ↦ by
      have hs_nn := ht₀.le.trans hs.1
      have hmid_bd : |f₁ c_k - f₂ c_k| ≤ ε := by
        dsimp [f₁, f₂]; rw [trafficFlux_apply, trafficFlux_apply, ← mul_sub, abs_mul,
          w.extFn_of_mem_Icc hc_01, wBar.extFn_of_mem_Icc hc_01, abs_of_nonneg hc_01.1]
        have hdiff := (w - wBar).abs_apply_le_norm ⟨c_k, hc_01⟩
        rw [AnchoredLipUnit.sub_apply] at hdiff
        exact (mul_le_mul hc_01.2 hdiff (abs_nonneg _) zero_le_one).trans (by linarith)
      have hi_lip : ∀ {f : ℝ → ℝ} (hf_lip : LipschitzWith LmaxNN f) {u : ℝ → ℝ}
          (hu_loc : LocallyIntegrable u volume),
          Integrable (fun x : ℝ ↦ (f (u x) - f c_k) * deriv ψA x) volume ∧
          |∫ x : ℝ, (f (u x) - f c_k) * deriv ψA x| ≤
            Cd * Lmax * ∫ x in Icc (A k - 1) (A k), |u x - c_k| := fun {f} hf_lip {u} hu_loc ↦ by
        have hdom : IntegrableOn (fun x ↦ Cd * Lmax * |u x - c_k|) (Icc (A k - 1) (A k)) volume :=
          (((hu_loc.sub continuous_const.locallyIntegrable).integrableOn_isCompact
            isCompact_Icc).abs).const_mul (Cd * Lmax)
        have hpt : ∀ x, ‖(f (u x) - f c_k) * deriv ψA x‖ ≤ Cd * Lmax * |u x - c_k| := fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact (mul_le_mul (by simpa [Real.dist_eq] using hf_lip.dist_le_mul (u x) c_k)
            (hdψA_bd x) (abs_nonneg _) (mul_nonneg hLmax_nn (abs_nonneg _))).trans_eq (by ring)
        have hint := Integrable.mono' hdom (((hf_lip.continuous.comp_aestronglyMeasurable
          ((hu_loc.integrableOn_isCompact isCompact_Icc).aestronglyMeasurable)).sub
          aestronglyMeasurable_const).mul (contDiff_continuous_deriv hψA_cd).aestronglyMeasurable)
          (ae_of_all _ hpt)
        refine ⟨(integrableOn_iff_integrable_of_support_subset fun x hx ↦ by
          by_contra hm; exact hx (by simp [hdψ_0 x hm])).mp hint, ?_⟩
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (A k - 1) (A k)) fun x hx ↦
          by simp [hdψ_0 x hx], ← Real.norm_eq_abs]
        exact (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on hint.norm hdom
          measurableSet_Icc fun x _ ↦ by simpa [Real.norm_eq_abs] using hpt x).trans_eq
          (integral_const_mul _ _))
      obtain ⟨hi1, hb1⟩ := hi_lip hf₁_Lmax (hρ_sol.locallyIntegrable hs_nn)
      obtain ⟨hi2, hb2⟩ := hi_lip hf₂_Lmax (hρBar_sol.locallyIntegrable hs_nn)
      have hi_dψ : Integrable (deriv ψA) volume :=
        (contDiff_continuous_deriv hψA_cd).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun x hx ↦
            Ioo_subset_Icc_self (hdψA_ts (subset_tsupport _ hx)))
      have heq_f : ∀ {f : ℝ → ℝ} (hf_lip : LipschitzWith LmaxNN f) {u : ℝ → ℝ},
          LocallyIntegrable u volume → Integrable (fun x ↦ f (u x) * deriv ψA x) volume :=
        fun {f} hf_lip {u} hu_loc ↦ ((hi_lip hf_lip hu_loc).1.add (hi_dψ.const_mul (f c_k))).congr
          (ae_of_all _ fun _ ↦ by simp only [Pi.add_apply]; ring)
      have heq_sub : G₁ s - G₂ s = (∫ x : ℝ, (f₁ (ρ s x) - f₁ c_k) * deriv ψA x) +
          (f₁ c_k - f₂ c_k) - ∫ x : ℝ, (f₂ (ρBar s x) - f₂ c_k) * deriv ψA x := by
        have h1 := integral_add hi1 (hi_dψ.const_mul (f₁ c_k - f₂ c_k))
        have h2 := integral_sub (hi1.add (hi_dψ.const_mul (f₁ c_k - f₂ c_k))) hi2
        have h3 := integral_sub (heq_f hf₁_Lmax (hρ_sol.locallyIntegrable hs_nn))
          (heq_f hf₂_Lmax (hρBar_sol.locallyIntegrable hs_nn))
        have h4 : ∫ x : ℝ, (f₁ (ρ s x) * deriv ψA x - f₂ (ρBar s x) * deriv ψA x) =
            ∫ x : ℝ, ((f₁ (ρ s x) - f₁ c_k) * deriv ψA x + (f₁ c_k - f₂ c_k) * deriv ψA x -
              (f₂ (ρBar s x) - f₂ c_k) * deriv ψA x) :=
          integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
        have h5 : ∫ x : ℝ, (f₁ c_k - f₂ c_k) * deriv ψA x = f₁ c_k - f₂ c_k := by
          rw [integral_const_mul, hdψA_int, mul_one]
        dsimp only [Pi.add_apply, Pi.sub_apply] at h1 h2 h3; dsimp only [G₁, G₂]; linarith
      rw [heq_sub]
      linarith [abs_sub ((∫ x, (f₁ (ρ s x) - f₁ c_k) * deriv ψA x) + (f₁ c_k - f₂ c_k))
          (∫ x, (f₂ (ρBar s x) - f₂ c_k) * deriv ψA x),
        abs_add_le (∫ x, (f₁ (ρ s x) - f₁ c_k) * deriv ψA x) (f₁ c_k - f₂ c_k),
        hb1.trans (mul_le_mul_of_nonneg_left (hcone_c hf₁_Lmax hρ_sol hs)
          (mul_nonneg hCd0 hLmax_nn)),
        hb2.trans (mul_le_mul_of_nonneg_left (hcone_c hf₂_Lmax hρBar_sol hs)
          (mul_nonneg hCd0 hLmax_nn))]
    have hGi : ∀ {f : ℝ → ℝ} (hf_c : Continuous f) (hf_loc : LocallyLipschitz f) {u : ℝ → ℝ → ℝ},
        TauCeti.PDE.IsKruzkovEntropySolution1D f ρ₀ u →
        IntegrableOn (fun s ↦ ∫ x : ℝ, f (u s x) * deriv ψA x) (Icc t₀ T) volume :=
      fun {f} hf_c hf_loc {u} hu_sol ↦ by
        have hprod := ae_mem_Icc_prod_of_kruzkov hf_loc hu_sol hm_le hρ₀_mem
        obtain ⟨_, Cf, _, hCf, hpt, _⟩ := ae_bounds_of_mem_Icc hf_c hprod
        simpa only [one_mul] using integrableOn_flux_deriv_cutoff hf_c hu_sol.memLp_top hprod hCf
          (fun y hy ↦ (hpt y hy).2) ht₀ (b := T) (χ := fun _ ↦ 1) contDiff_const hψA_cd
          (deriv_eq_zero_of_tsupport_Ioo_abs (R := |A k| + 2) hdψA_ts
            (by linarith [neg_abs_le (A k)]) (by linarith [le_abs_self (A k)]))
    have hi_diff : IntervalIntegrable (fun s ↦ |G₁ s - G₂ s|) volume t₀ t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (IntegrableOn.mono_set
        ((hGi hf₁_lip.continuous hf₁_lip.locallyLipschitz hρ_sol).sub
          (hGi hf₂_lip.continuous hf₂_lip.locallyLipschitz hρBar_sol)).abs
        (Icc_subset_Icc_right ht.2))
    have hle_t := (intervalIntegral.integral_mono_on ht.1 hi_diff intervalIntegrable_const
      fun s hs ↦ hG_bd s ⟨hs.1, hs.2.trans ht.2⟩).trans_eq
        (by rw [intervalIntegral.integral_const, smul_eq_mul])
    have hTt : (t - t₀) * (ε + (2 * Cd * Lmax * K) * v k) ≤ (T - t₀) * ε + C_err * v k :=
      (mul_le_mul_of_nonneg_right (by linarith [ht.2] : t - t₀ ≤ T - t₀)
        (add_nonneg hε0 (mul_nonneg (by positivity) ENNReal.toReal_nonneg))).trans_eq
        (by dsimp [C_err]; ring)
    linarith [hlag, hle_t, hTt, htwo_flux t₀ ⟨le_rfl, ht₀T_lt.le⟩ (A k - 1) x₀ (by linarith),
      htwo_flux t ht (A k - 1) (max (z t) (zBar t))
        (by linarith [hAz t ht, le_max_left (z t) (zBar t)])]
  intro t ht
  have hm_bd := ge_of_tendsto (show Tendsto (fun k ↦ (4 * T * V + (T - t₀)) * ε + C_err * v k)
      atTop (𝓝 ((4 * T * V + (T - t₀)) * ε)) by
    simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (tendsto_const_nhds.mul hv_lim))
    (Eventually.of_forall fun k ↦ hk_bd k t ht)
  rw [div_mul_eq_mul_div, le_div_iff₀ hm_ρ]; linarith

/-- **Flux-perturbation Hölder stability for `ε ≤ 1` (`\label{thm:rate_flux}`)**:
under the hypotheses of `traffic_trajectory_flux_lipschitz_stability` and `ε ≤ 1`,
`|z t - zBar t| ≤ ((4 * T * V + (T - t₀)) / m_ρ) * √ε` for all `t ∈ [t₀, T]`. -/
theorem traffic_trajectory_flux_holder_stability_of_le_one
    {w wBar : AnchoredLipUnit} (hw : w ∈ TrafficLambdaSet) (hwBar : wBar ∈ TrafficLambdaSet)
    {ε : ℝ} (hε : ‖w - wBar‖ ≤ ε) (hε1 : ε ≤ 1) {m_ρ : ℝ} (hm_ρ : 0 < m_ρ)
    {ρ₀ : ℝ → ℝ} (hρ₀_mem : ∀ᵐ x ∂volume, ρ₀ x ∈ Icc m_ρ 1)
    {V : ℝ} (hV : 0 ≤ V) (htv₀ : TauCeti.totalVariationOn volume ⊤ ρ₀ ≤ ENNReal.ofReal V)
    {ρ ρBar : ℝ → ℝ → ℝ}
    (hρ_sol : TauCeti.PDE.IsKruzkovEntropySolution1D (trafficFlux w.extFn) ρ₀ ρ)
    (hρBar_sol : TauCeti.PDE.IsKruzkovEntropySolution1D (trafficFlux wBar.extFn) ρ₀ ρBar)
    {t₀ T x₀ : ℝ} (ht₀ : 0 < t₀) (ht₀T : t₀ ≤ T)
    {z zBar : ℝ → ℝ} (hz : IsFilippovTrajectoryOn w.extFn ρ t₀ T x₀ z)
    (hzBar : IsFilippovTrajectoryOn wBar.extFn ρBar t₀ T x₀ zBar) :
    ∀ t ∈ Icc t₀ T, |z t - zBar t| ≤ ((4 * T * V + (T - t₀)) / m_ρ) * √ε := fun t ht ↦ by
  have hε0 : 0 ≤ ε := (norm_nonneg (w - wBar)).trans hε
  exact (traffic_trajectory_flux_lipschitz_stability hw hwBar hε hm_ρ hρ₀_mem hV htv₀
    hρ_sol hρBar_sol ht₀ ht₀T hz hzBar t ht).trans (mul_le_mul_of_nonneg_left
      (Real.le_sqrt_of_sq_le (by nlinarith))
      (div_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (ht₀.le.trans ht₀T)) hV)
        (sub_nonneg.mpr ht₀T)) hm_ρ.le))

/-- **Unconditional flux-perturbation Hölder stability of traffic trajectories
(`\label{thm:rate_flux}`)**:
for all `ε ≥ ‖w - wBar‖`,
`|z t - zBar t| ≤ ((4 * T * V + (T - t₀)) / m_ρ + (T - t₀) * (‖w‖ + ‖wBar‖)) * √ε` for all
`t ∈ [t₀, T]`. -/
theorem traffic_trajectory_flux_holder_stability
    {w wBar : AnchoredLipUnit} (hw : w ∈ TrafficLambdaSet) (hwBar : wBar ∈ TrafficLambdaSet)
    {ε : ℝ} (hε : ‖w - wBar‖ ≤ ε) {m_ρ : ℝ} (hm_ρ : 0 < m_ρ)
    {ρ₀ : ℝ → ℝ} (hρ₀_mem : ∀ᵐ x ∂volume, ρ₀ x ∈ Icc m_ρ 1)
    {V : ℝ} (hV : 0 ≤ V) (htv₀ : TauCeti.totalVariationOn volume ⊤ ρ₀ ≤ ENNReal.ofReal V)
    {ρ ρBar : ℝ → ℝ → ℝ}
    (hρ_sol : TauCeti.PDE.IsKruzkovEntropySolution1D (trafficFlux w.extFn) ρ₀ ρ)
    (hρBar_sol : TauCeti.PDE.IsKruzkovEntropySolution1D (trafficFlux wBar.extFn) ρ₀ ρBar)
    {t₀ T x₀ : ℝ} (ht₀ : 0 < t₀) (ht₀T : t₀ ≤ T)
    {z zBar : ℝ → ℝ} (hz : IsFilippovTrajectoryOn w.extFn ρ t₀ T x₀ z)
    (hzBar : IsFilippovTrajectoryOn wBar.extFn ρBar t₀ T x₀ zBar) :
    ∀ t ∈ Icc t₀ T,
      |z t - zBar t| ≤ ((4 * T * V + (T - t₀)) / m_ρ + (T - t₀) * (‖w‖ + ‖wBar‖)) * √ε := by
  intro t ht; have hT_nn := sub_nonneg.mpr ht₀T
  have hcoef : 0 ≤ (4 * T * V + (T - t₀)) / m_ρ := div_nonneg (add_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) (ht₀.le.trans ht₀T)) hV) hT_nn) hm_ρ.le
  have hvel_nn : 0 ≤ (T - t₀) * (‖w‖ + ‖wBar‖) :=
    mul_nonneg hT_nn (add_nonneg (norm_nonneg w) (norm_nonneg wBar))
  rcases le_or_gt ε 1 with hle | hgt
  · exact (traffic_trajectory_flux_holder_stability_of_le_one hw hwBar hε hle hm_ρ hρ₀_mem hV
      htv₀ hρ_sol hρBar_sol ht₀ ht₀T hz hzBar t ht).trans
      (by nlinarith [Real.sqrt_nonneg ε, hvel_nn])
  · obtain ⟨hw_anti, hw1, -⟩ :=
      isTrafficSpeed_iff.mp (isTrafficSpeed_extFn_of_mem_trafficLambdaSet hw)
    obtain ⟨hwBar_anti, hwBar1, -⟩ :=
      isTrafficSpeed_iff.mp (isTrafficSpeed_extFn_of_mem_trafficLambdaSet hwBar)
    have hz1 := traffic_filippovTrajectory_bounds hw_anti.antitoneOn hw1
      w.lipschitzWith_extFn.lipschitzOnWith ht₀T (by rwa [extFn_comp_clampUnit]) t ht
    have hz2 := traffic_filippovTrajectory_bounds hwBar_anti.antitoneOn hwBar1
      wBar.lipschitzWith_extFn.lipschitzOnWith ht₀T (by rwa [extFn_comp_clampUnit]) t ht
    rw [coe_nnNorm] at hz1 hz2
    have h1 := mul_le_mul_of_nonneg_left (by linarith [ht.2] : t - t₀ ≤ T - t₀) (norm_nonneg w)
    have h2 := mul_le_mul_of_nonneg_left (by linarith [ht.2] : t - t₀ ≤ T - t₀) (norm_nonneg wBar)
    have hdiff : |z t - zBar t| ≤ (T - t₀) * (‖w‖ + ‖wBar‖) :=
      abs_le.mpr ⟨by linarith [hz1.1, hz2.2, h2, mul_nonneg hT_nn (norm_nonneg w)],
        by linarith [hz1.2, hz2.1, h1, mul_nonneg hT_nn (norm_nonneg wBar)]⟩
    exact hdiff.trans (by
      nlinarith [hvel_nn, Real.one_le_sqrt.mpr hgt.le, Real.sqrt_nonneg ε, hcoef])

private lemma isKruzkovEntropySolution1D_sub_const {f : ℝ → ℝ} (c : ℝ)
    {ρ₀ : ℝ → ℝ} {ρ : ℝ → ℝ → ℝ} (hρ : TauCeti.PDE.IsKruzkovEntropySolution1D f ρ₀ ρ) :
    TauCeti.PDE.IsKruzkovEntropySolution1D (fun u ↦ f (u + c)) (fun x ↦ ρ₀ x - c)
      (fun t x ↦ ρ t x - c) := by
  let D : Set (ℝ × ℝ) := Ioi 0 ×ˢ univ
  have hkr := hρ.satisfiesKruzkovEntropy1DOn
  have hmem_c : MemLp (fun _ : ℝ × ℝ ↦ c) ∞ (volume.restrict D) := memLp_top_const c
  refine ⟨hρ.memLp_top.sub hmem_c,
    fun t ht ↦ (hρ.locallyIntegrable ht).sub (locallyIntegrable_const c),
    hρ.ae_eq_zero.sub (EventuallyEq.refl _ _), fun K hK t₀ ht₀ ↦ ?_, ?_⟩
  · refine (hρ.tendsto_l1 hK ht₀).congr fun t ↦ eLpNorm_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp; ring
  · refine ⟨hkr.locallyIntegrableOn.sub ((locallyIntegrable_const c).locallyIntegrableOn D),
      (hkr.locallyIntegrableOn_flux).congr (EventuallyEq.of_eq (funext fun p ↦ by
        simp [Function.comp_apply, uncurry, sub_add_cancel])),
      fun k φ hφ ↦ ?_⟩
    refine (hkr.entropy_ineq (k + c) hφ).trans_eq (integral_congr_ae (ae_of_all _ fun p ↦ ?_))
    dsimp [uncurry]
    have h1 : |ρ p.1 p.2 - (k + c)| = |ρ p.1 p.2 - c - k| := by congr 1; ring
    have h2 : TauCeti.PDE.kruzkovFlux f (k + c) (ρ p.1 p.2) =
        TauCeti.PDE.kruzkovFlux (fun u ↦ f (u + c)) k (ρ p.1 p.2 - c) := by
      rw [TauCeti.PDE.kruzkovFlux_apply, TauCeti.PDE.kruzkovFlux_apply]
      split_ifs with ha hb
      · simp [sub_add_cancel]
      · linarith
      · linarith
      · simp [sub_add_cancel]
    rw [h1, h2]

private lemma totalVariationOn_sub_const {g : ℝ → ℝ} (hg : LocallyIntegrable g volume) (c : ℝ) :
    TauCeti.totalVariationOn volume ⊤ (fun x ↦ g x - c) = TauCeti.totalVariationOn volume ⊤ g := by
  have hsub : LocallyIntegrable (fun x ↦ g x - c) volume := hg.sub (locallyIntegrable_const c)
  rw [← distributionalTV_euclid1_eq_totalVariationOn hsub,
    ← distributionalTV_euclid1_eq_totalVariationOn hg]
  have hloc1 : LocallyIntegrable (fun x ↦ euclid1Equiv (g x - c)) volume := fun x ↦
    let ⟨U, hU, hi⟩ := (hg.sub (locallyIntegrable_const c)) x
    ⟨U, hU, euclid1Equiv.toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp hi⟩
  have hloc2 : LocallyIntegrable (fun x ↦ euclid1Equiv (g x)) volume := fun x ↦
    let ⟨U, hU, hi⟩ := hg x
    ⟨U, hU, euclid1Equiv.toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp hi⟩
  rw [distributionalTV_eq_iSup hloc1, distributionalTV_eq_iSup hloc2]
  refine congrArg iSup (funext fun h ↦ congrArg ((ENNReal.ofReal (h : ℝ))⁻¹ * ·)
    (eLpNorm_congr_ae (ae_of_all _ fun x ↦ ?_)))
  simp only [spatialShift_apply, map_sub]; abel

/-- **Existence and uniqueness of Filippov traffic trajectories on `TrafficLambdaSet`**:
for any strictly decreasing anchored Lipschitz speed profile `w ∈ TrafficLambdaSet`, any initial
density `ρ₀` valued a.e. in `[m_ρ, 1]` (`m_ρ > 0`) with finite total variation on `ℝ`, any Kružkov
entropy solution `ρ` of `∂ₜ ρ + ∂ₓ(ρ w(ρ)) = 0`, and any `0 < t₀ ≤ T`, `x₀ : ℝ`, there exists a
unique Filippov trajectory `z` on `[t₀, T]` starting at `z t₀ = x₀`. -/
theorem exists_unique_trafficFilippovTrajectoryOn
    {w : AnchoredLipUnit} (hw : w ∈ TrafficLambdaSet) {m_ρ : ℝ} (hm_ρ : 0 < m_ρ)
    {ρ₀ : ℝ → ℝ} (hρ₀_mem : ∀ᵐ x ∂volume, ρ₀ x ∈ Icc m_ρ 1)
    (htv₀ : TauCeti.totalVariationOn volume ⊤ ρ₀ < ⊤)
    {ρ : ℝ → ℝ → ℝ}
    (hρ_sol : TauCeti.PDE.IsKruzkovEntropySolution1D (trafficFlux w.extFn) ρ₀ ρ)
    {t₀ T : ℝ} (ht₀ : 0 < t₀) (ht₀T : t₀ ≤ T) (x₀ : ℝ) :
    ∃ z : ℝ → ℝ, IsFilippovTrajectoryOn w.extFn ρ t₀ T x₀ z ∧
      ∀ z' : ℝ → ℝ, IsFilippovTrajectoryOn w.extFn ρ t₀ T x₀ z' → EqOn z' z (Icc t₀ T) := by
  have huniq : ∀ z₁ z₂ : ℝ → ℝ, IsFilippovTrajectoryOn w.extFn ρ t₀ T x₀ z₁ →
      IsFilippovTrajectoryOn w.extFn ρ t₀ T x₀ z₂ → EqOn z₁ z₂ (Icc t₀ T) :=
    fun z₁ z₂ hz₁ hz₂ t ht ↦ by
      let V₀ := (TauCeti.totalVariationOn volume ⊤ ρ₀).toReal
      have hbd := traffic_trajectory_flux_lipschitz_stability hw hw
        (by rw [sub_self, norm_zero] : ‖w - w‖ ≤ 0) hm_ρ hρ₀_mem ENNReal.toReal_nonneg
        (ENNReal.ofReal_toReal htv₀.ne).ge hρ_sol hρ_sol ht₀ ht₀T hz₁ hz₂ t ht
      rw [mul_zero] at hbd; exact sub_eq_zero.mp (abs_nonpos_iff.mp hbd)
  suffices hex : ∃ z : ℝ → ℝ, IsFilippovTrajectoryOn w.extFn ρ t₀ T x₀ z by
    obtain ⟨z, hz⟩ := hex; exact ⟨z, hz, fun z' hz' ↦ huniq z' z hz' hz⟩
  rcases eq_or_lt_of_le ht₀T with rfl | ht₀T_lt
  · refine ⟨fun _ ↦ x₀, isFilippovTrajectoryOn_iff.mpr ⟨rfl, ⟨fun _ ↦ 0, intervalIntegrable_const,
      fun t _ ↦ by simp, ?_⟩⟩⟩
    have h0 : (volume.restrict (Icc t₀ t₀)) {t | (0 : ℝ) ∉ filippovVelSet w.extFn ρ t x₀} = 0 :=
      measure_mono_null (fun _ _ ↦ trivial)
        (by rw [Measure.restrict_apply_univ, Icc_self, Real.volume_singleton])
    exact ae_iff.mpr h0
  obtain ⟨hw_anti, hw1, -⟩ :=
    isTrafficSpeed_iff.mp (isTrafficSpeed_extFn_of_mem_trafficLambdaSet hw)
  have hw_clamp := extFn_comp_clampUnit w
  let f : ℝ → ℝ := trafficFlux w.extFn
  have hf_lip : LipschitzWith ‖w‖₊ f := by
    simpa only [f, hw_clamp] using lipschitzWith_trafficFlux_comp_clampUnit
      hw_anti.antitoneOn hw1 w.lipschitzWith_extFn.lipschitzOnWith
  let Lw : ℝ := ‖w‖
  have hLw_nn : 0 ≤ Lw := norm_nonneg w
  have hT_pos : 0 < T := ht₀.trans ht₀T_lt
  have hm_le : m_ρ ≤ 1 := let ⟨_, hx⟩ := hρ₀_mem.exists; hx.1.trans hx.2
  have hfm_nn : 0 ≤ f m_ρ := by
    rw [show f m_ρ = m_ρ * w.extFn m_ρ from trafficFlux_apply _ _]
    exact mul_nonneg hm_ρ.le
      (nonneg_and_le_of_antitoneOn_lipschitzOnWith hw_anti.antitoneOn hw1
        w.lipschitzWith_extFn.lipschitzOnWith ⟨hm_ρ.le, hm_le⟩).1
  let a : ℝ := x₀ - 2 * Lw * T - 2
  let b : ℝ := x₀ + 3 * Lw * T + 2
  have hab : a < b := by dsimp [a, b]; nlinarith [mul_nonneg hLw_nn hT_pos.le]
  let ρStar₀ : ℝ → ℝ := fun x ↦ if x ∈ Icc a b then ρ₀ x else m_ρ
  have hρ₀_loc := (locallyIntegrable_congr hρ_sol.ae_eq_zero).mp (hρ_sol.locallyIntegrable le_rfl)
  have hStar₀_mem : ∀ᵐ x ∂volume, ρStar₀ x ∈ Icc m_ρ 1 :=
    hρ₀_mem.mono fun _ hx ↦ by dsimp [ρStar₀]; split_ifs; exacts [hx, ⟨le_rfl, hm_le⟩]
  have hStar₀_loc : LocallyIntegrable ρStar₀ volume := by
    rw [show ρStar₀ = fun x ↦ (Icc a b).indicator (fun y ↦ ρ₀ y - m_ρ) x + m_ρ from
      funext fun x ↦ by dsimp [ρStar₀]; by_cases hx : x ∈ Icc a b <;> simp [hx]]
    exact (((hρ₀_loc.sub continuous_const.locallyIntegrable).integrableOn_isCompact
      isCompact_Icc).integrable_indicator measurableSet_Icc).locallyIntegrable.add
        continuous_const.locallyIntegrable
  have hStar₀_mlp := memLp_of_locallyIntegrable_ae_mem_Icc hStar₀_loc hStar₀_mem
  have htvStar : TauCeti.totalVariationOn volume ⊤ ρStar₀ < ⊤ :=
    totalVariationOn_cutoff_lt_top hρ₀_loc hm_ρ hρ₀_mem htv₀ hab
  obtain ⟨ρStar, hρStar_sol⟩ := kruzkov1D_exists_locLip hf_lip.locallyLipschitz hStar₀_mlp
  let VStar : ℝ := (TauCeti.totalVariationOn volume ⊤ ρStar₀).toReal
  have hVStar_nn : 0 ≤ VStar := ENNReal.toReal_nonneg
  have htime_lip : ∀ t₁ ≥ 0, ∀ t₂ ≥ 0,
      Integrable (fun x ↦ ρStar t₁ x - ρStar t₂ x) volume ∧
        ∫ x : ℝ, |ρStar t₁ x - ρStar t₂ x| ≤ Lw * VStar * |t₁ - t₂| := by
    let g : ℝ → ℝ := fun u ↦ f (u + m_ρ)
    have hg_lip : LipschitzWith ‖w‖₊ g :=
      LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ by
        simpa only [g, dist_add_right] using hf_lip.dist_le_mul (u₁ + m_ρ) (u₂ + m_ρ)
    have hu_sol := isKruzkovEntropySolution1D_sub_const m_ρ hρStar_sol
    have hu₀_mlp : MemLp (fun x ↦ ρStar₀ x - m_ρ) ∞ volume := hStar₀_mlp.sub (memLp_top_const m_ρ)
    have hu₀_int : Integrable (fun x ↦ ρStar₀ x - m_ρ) volume := by
      have h1 : (fun x ↦ ρStar₀ x - m_ρ) = (Icc a b).indicator (fun x ↦ ρ₀ x - m_ρ) :=
        funext fun x ↦ by dsimp [ρStar₀]; by_cases hx : x ∈ Icc a b <;> simp [hx]
      rw [h1]; exact ((hρ₀_loc.sub continuous_const.locallyIntegrable).integrableOn_isCompact
        isCompact_Icc).integrable_indicator measurableSet_Icc
    have htv_u₀ : TauCeti.totalVariationOn volume ⊤ (fun x ↦ ρStar₀ x - m_ρ) ≤
        ENNReal.ofReal VStar := by
      rw [totalVariationOn_sub_const hStar₀_loc m_ρ]; exact (ENNReal.ofReal_toReal htvStar.ne).ge
    intro t₁ ht₁ t₂ ht₂
    have hi1 := (kruzkov1D_l1_contraction_locLip hg_lip.locallyLipschitz hu₀_mlp
      (memLp_top_const 0) hu_sol (TauCeti.PDE.isKruzkovEntropySolution1D_const g 0)
      (by simpa using hu₀_int) ht₁).1
    have hi2 := (kruzkov1D_l1_contraction_locLip hg_lip.locallyLipschitz hu₀_mlp
      (memLp_top_const 0) hu_sol (TauCeti.PDE.isKruzkovEntropySolution1D_const g 0)
      (by simpa using hu₀_int) ht₂).1
    have hint : Integrable (fun x ↦ ρStar t₁ x - ρStar t₂ x) volume :=
      (hi1.sub hi2).congr (ae_of_all _ fun x ↦ by dsimp; ring)
    have hbd := kruzkov1D_time_l1_lipschitz_of_totalVariationOn hg_lip hVStar_nn hu₀_mlp hu₀_int
      htv_u₀ hu_sol ht₁ ht₂
    refine ⟨hint, (le_of_eq (integral_congr_ae (ae_of_all _ fun x ↦ by congr 1; ring))).trans
      (hbd.trans_eq (by simp [Lw]))⟩
  let A : ℝ := min (a - Lw * T - 2) (x₀ - 2)
  have hAx₀ : A < x₀ := (min_le_right _ _).trans_lt (by linarith)
  have hρStar_t_mem : ∀ t ≥ 0, ∀ᵐ x ∂volume, ρStar t x ∈ Icc m_ρ 1 := fun t ht ↦
    kruzkov1D_ae_mem_Icc_locLip hf_lip.locallyLipschitz hρStar_sol hm_le hStar₀_mem ht
  let R : ℝ → ℝ := fun t ↦ (∫ x in Icc A x₀, ρStar t₀ x) + f m_ρ * (t - t₀)
  let P : ℝ → ℝ → ℝ := fun t y ↦ ∫ x in A..y, ρStar t x
  have hP_diff_lb : ∀ {t : ℝ}, 0 ≤ t → ∀ {y₁ y₂ : ℝ}, y₁ ≤ y₂ →
      m_ρ * (y₂ - y₁) ≤ P t y₂ - P t y₁ := fun {t} ht {y₁ y₂} hy ↦ by
    have hloc := hρStar_sol.locallyIntegrable ht
    rw [show P t y₂ - P t y₁ = ∫ x in y₁..y₂, ρStar t x by
      dsimp [P]; rw [← intervalIntegral.integral_add_adjacent_intervals
        (hloc.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
        (hloc.integrableOn_isCompact isCompact_uIcc).intervalIntegrable, add_sub_cancel_left]]
    have hlo := intervalIntegral.integral_mono_ae_restrict hy intervalIntegrable_const
      (hloc.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
      (ae_restrict_of_ae ((hρStar_t_mem t ht).mono fun _ h ↦ h.1))
    simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hlo
  have hivt : ∀ t ∈ Icc t₀ T, ∃ y ∈ Icc A (A + R t / m_ρ), P t y = R t := fun t ht ↦ by
    have ht_nn := ht₀.le.trans ht.1
    have hRt_nn : 0 ≤ R t := add_nonneg
      (integral_nonneg_of_ae (ae_restrict_of_ae
        ((hρStar_t_mem t₀ ht₀.le).mono fun _ h ↦ hm_ρ.le.trans h.1)))
      (mul_nonneg hfm_nn (sub_nonneg.mpr ht.1))
    have hBt_ge : A ≤ A + R t / m_ρ := le_add_of_nonneg_right (div_nonneg hRt_nn hm_ρ.le)
    have hP_cont : Continuous (P t) := intervalIntegral.continuous_primitive
      (fun _ _ ↦ ((hρStar_sol.locallyIntegrable ht_nn).integrableOn_isCompact
        isCompact_uIcc).intervalIntegrable) A
    have hPA : P t A = 0 := intervalIntegral.integral_same
    have hPB : R t ≤ P t (A + R t / m_ρ) := by
      have hlb := hP_diff_lb ht_nn hBt_ge
      rw [hPA, sub_zero, add_sub_cancel_left, mul_div_cancel₀ _ hm_ρ.ne'] at hlb; exact hlb
    exact intermediate_value_Icc hBt_ge hP_cont.continuousOn ⟨hPA.symm ▸ hRt_nn, hPB⟩
  classical
  let z : ℝ → ℝ := fun t ↦ if ht : t ∈ Icc t₀ T then Classical.choose (hivt t ht) else x₀
  have hz_spec : ∀ t ∈ Icc t₀ T, A ≤ z t ∧ P t (z t) = R t := fun t ht ↦ by
    have h := Classical.choose_spec (hivt t ht)
    have heq : z t = Classical.choose (hivt t ht) := by simp only [z, ht, ↓reduceDIte]
    exact ⟨heq ▸ h.1.1, heq ▸ h.2⟩
  have hz_init : z t₀ = x₀ := by
    have hPt0 : P t₀ (z t₀) = P t₀ x₀ := by
      rw [(hz_spec t₀ ⟨le_rfl, ht₀T⟩).2]; dsimp [R, P]
      rw [sub_self, mul_zero, add_zero, intervalIntegral.integral_of_le hAx₀.le,
        setIntegral_congr_set Ioc_ae_eq_Icc]
    rcases le_total (z t₀) x₀ with hle | hle
    · have hlb := hP_diff_lb ht₀.le hle; rw [hPt0, sub_self] at hlb
      nlinarith [hm_ρ, sub_nonneg.mpr hle]
    · have hlb := hP_diff_lb ht₀.le hle; rw [hPt0, sub_self] at hlb
      nlinarith [hm_ρ, sub_nonneg.mpr hle]
  let Lz_real : ℝ := (f m_ρ + Lw * VStar) / m_ρ
  have hLz_nn : 0 ≤ Lz_real := div_nonneg (add_nonneg hfm_nn (mul_nonneg hLw_nn hVStar_nn)) hm_ρ.le
  have hz_lip : LipschitzOnWith Lz_real.toNNReal z (Icc t₀ T) := by
    refine LipschitzOnWith.of_dist_le_mul fun t₁ ht₁ t₂ ht₂ ↦ ?_
    rw [Real.coe_toNNReal _ hLz_nn, Real.dist_eq, Real.dist_eq]
    have oneSide : ∀ {s₁ s₂ : ℝ}, s₁ ∈ Icc t₀ T → s₂ ∈ Icc t₀ T → z s₁ ≤ z s₂ →
        m_ρ * (z s₂ - z s₁) ≤ (f m_ρ + Lw * VStar) * |s₂ - s₁| := fun {s₁ s₂} hs₁ hs₂ hle ↦ by
      have hs₁_nn := ht₀.le.trans hs₁.1; have hs₂_nn := ht₀.le.trans hs₂.1
      have hlb := hP_diff_lb hs₂_nn hle
      have hP_eq : P s₂ (z s₂) - P s₂ (z s₁) =
          (R s₂ - R s₁) + (P s₁ (z s₁) - P s₂ (z s₁)) := by
        rw [(hz_spec s₂ hs₂).2, (hz_spec s₁ hs₁).2]; ring
      have hR_sub : R s₂ - R s₁ ≤ f m_ρ * |s₂ - s₁| := by
        have h1 : R s₂ - R s₁ = f m_ρ * (s₂ - s₁) := by dsimp [R]; ring
        rw [h1]; exact mul_le_mul_of_nonneg_left (le_abs_self _) hfm_nn
      have hP_sub : P s₁ (z s₁) - P s₂ (z s₁) ≤ Lw * VStar * |s₂ - s₁| := by
        obtain ⟨hint, hbd⟩ := htime_lip s₁ hs₁_nn s₂ hs₂_nn
        have hAz₁ := (hz_spec s₁ hs₁).1
        rw [show P s₁ (z s₁) - P s₂ (z s₁) = ∫ x in Ioc A (z s₁), (ρStar s₁ x - ρStar s₂ x) by
          dsimp [P]; rw [← intervalIntegral.integral_sub
            ((hρStar_sol.locallyIntegrable hs₁_nn).integrableOn_isCompact
              isCompact_uIcc).intervalIntegrable
            ((hρStar_sol.locallyIntegrable hs₂_nn).integrableOn_isCompact
              isCompact_uIcc).intervalIntegrable, intervalIntegral.integral_of_le hAz₁]]
        have h1 : ∫ x in Ioc A (z s₁), (ρStar s₁ x - ρStar s₂ x) ≤
            ∫ x : ℝ, |ρStar s₁ x - ρStar s₂ x| :=
          (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans
            (setIntegral_le_integral hint.abs (ae_of_all _ fun _ ↦ abs_nonneg _)))
        rw [abs_sub_comm s₁ s₂] at hbd; exact h1.trans hbd
      linarith
    rcases le_total (z t₁) (z t₂) with hle | hle
    · rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub, abs_sub_comm t₁ t₂,
        div_mul_eq_mul_div, le_div_iff₀ hm_ρ]
      linarith [oneSide ht₁ ht₂ hle]
    · rw [abs_of_nonneg (sub_nonneg.mpr hle), div_mul_eq_mul_div, le_div_iff₀ hm_ρ]
      linarith [oneSide ht₂ ht₁ hle]
  obtain ⟨vel, hvel_int, hz_rep, _⟩ := ODE.lipschitzOnWith_isAbsolutelyContinuousOn ht₀T hz_lip
  have hz_ac : ODE.IsAbsolutelyContinuousOn z t₀ T := ⟨vel, hvel_int, hz_rep⟩
  obtain ⟨_, _, hψ_of⟩ := exists_uniform_shifted_ramps
  obtain ⟨ψA, hψA_cd, hψA_rg, hψA_lo, hψA_hi, hdψA_ts, _, hdψA_int⟩ := hψ_of A
  have hae_A : ∀ s ∈ Icc t₀ T, ρStar s =ᵐ[volume.restrict (Icc (A - 1) A)] fun _ ↦ m_ρ :=
    fun s hs ↦ kruzkov_ae_eq_Icc_of_cone hf_lip hStar₀_mlp (memLp_top_const m_ρ) hρStar_sol
      (TauCeti.PDE.isKruzkovEntropySolution1D_const f m_ρ) (ht₀.le.trans hs.1) (by linarith)
      fun x hx ↦ ite_eq_right_iff.mpr fun h ↦ by
        have h1 : A ≤ a - Lw * T - 2 := min_le_left _ _
        have h2 : (‖w‖₊ : ℝ) * s ≤ Lw * T :=
          mul_le_mul_of_nonneg_left hs.2 (norm_nonneg w)
        dsimp [A, a, Lw] at h1 h2 hx h; exact False.elim (by linarith [hx.2, h.1])
  have hG_const : ∀ s ∈ Icc t₀ T, ∫ x : ℝ, f (ρStar s x) * deriv ψA x = f m_ρ := fun s hs ↦ by
    have h1 : ∫ x : ℝ, f (ρStar s x) * deriv ψA x = ∫ x in Icc (A - 1) A, f m_ρ * deriv ψA x := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (A - 1) A) fun x hx ↦ by
        simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (Ioo_subset_Icc_self (hdψA_ts hm))]]
      exact integral_congr_ae ((hae_A s hs).mono fun x hx ↦ by change f _ * _ = _; rw [hx])
    rw [h1, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (Ioo_subset_Icc_self (hdψA_ts hm))],
      integral_const_mul, hdψA_int, mul_one]
  let cA : ℝ := ∫ x in Icc (A - 1) A, m_ρ * ψA x
  have hmass_eq : ∀ s ∈ Icc t₀ T,
      (∫ x in Icc (A - 1) A, ρStar s x * ψA x) + (∫ x in Icc A (z s), ρStar s x) =
        (cA + ∫ x in Icc A x₀, ρStar t₀ x) + ∫ u in t₀..s, ∫ x : ℝ, f (ρStar u x) * deriv ψA x :=
    fun s hs ↦ by
      have hcA_s : ∫ x in Icc (A - 1) A, ρStar s x * ψA x = cA :=
        integral_congr_ae ((hae_A s hs).mono fun x hx ↦ by change _ * _ = _; rw [hx])
      have hPs : ∫ x in Icc A (z s), ρStar s x = R s := by
        rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le
          (hz_spec s hs).1]
        exact (hz_spec s hs).2
      have hGs : ∫ u in t₀..s, (∫ x : ℝ, f (ρStar u x) * deriv ψA x) = f m_ρ * (s - t₀) := by
        rw [intervalIntegral.integral_congr (g := fun _ ↦ f m_ρ) fun u hu ↦ by
          rw [uIcc_of_le hs.1] at hu; exact hG_const u ⟨hu.1, hu.2.trans hs.2⟩,
          intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      rw [hcA_s, hPs, hGs]; dsimp [R]; ring
  have hprod_Star := ae_mem_Icc_prod_of_kruzkov hf_lip.locallyLipschitz hρStar_sol hm_le hStar₀_mem
  have htv_Star_ae : ∀ᵐ s ∂volume.restrict (Ioi 0),
      TauCeti.totalVariationOn volume ⊤ (ρStar s) < ⊤ :=
    (ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦
      (kruzkov1D_totalVariationOn_le_locLip hf_lip.locallyLipschitz hStar₀_mlp hρStar_sol
        (mem_Ioi.mp hs).le).trans_lt htvStar
  have hflux_ae := ae_flux_eq_deriv_mul_essRightTrace_of_mass_conservation hf_lip.continuous
    hρStar_sol hprod_Star htv_Star_ae ht₀ ht₀T_lt hz_ac (fun s hs ↦ (hz_spec s hs).1)
    hψA_cd hψA_rg hψA_lo hψA_hi hdψA_ts hmass_eq
  have hflux_Icc : ∀ᵐ s ∂volume.restrict (Icc t₀ T),
      essRightTrace (ρStar s) (z s) ∈ Icc m_ρ 1 ∧
        f (essRightTrace (ρStar s) (z s)) = deriv z s * essRightTrace (ρStar s) (z s) := by
    rwa [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  have hz_Star : IsFilippovTrajectoryOn w.extFn ρStar t₀ T x₀ z := by
    refine isFilippovTrajectoryOn_iff.mpr ⟨hz_init, ⟨vel, hvel_int, hz_rep, ?_⟩⟩
    filter_upwards [ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt ht₀T hvel_int hz_rep, hflux_Icc]
      with s hds ⟨hmem_r, hfeq⟩
    dsimp [f] at hfeq; rw [trafficFlux_apply] at hfeq
    have hr_pos : 0 < essRightTrace (ρStar s) (z s) := hm_ρ.trans_le hmem_r.1
    have hvel_eq : vel s = w.extFn (essRightTrace (ρStar s) (z s)) := by
      rw [← hds.deriv]; exact mul_left_cancel₀ hr_pos.ne' (by linarith)
    rw [hvel_eq, filippovVelSet_apply]
    exact ODE.left_mem_filippovInterval _ _
  let c₁ : ℝ := x₀ - Lw * T - 1
  let c₂ : ℝ := x₀ + 2 * Lw * T + 1
  refine ⟨z, isFilippovTrajectoryOn_congr_ae_Ioo (a := c₁) (b := c₂) (fun s hs ↦ ?_)
    (fun s hs ↦ ?_) hz_Star⟩
  · exact ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
      (kruzkov_ae_eq_Icc_of_cone hf_lip hStar₀_mlp
        (memLp_of_locallyIntegrable_ae_mem_Icc hρ₀_loc hρ₀_mem) hρStar_sol hρ_sol
        (ht₀.le.trans hs.1) (by dsimp [c₁, c₂]; nlinarith [mul_nonneg hLw_nn hT_pos.le])
        fun x hx ↦ ite_eq_left_iff.mpr fun h ↦ (h ⟨by
          have := mul_le_mul_of_nonneg_left hs.2 (norm_nonneg w)
          dsimp [a, c₁, Lw] at *; linarith [hx.1], by
          have := mul_le_mul_of_nonneg_left hs.2 (norm_nonneg w)
          dsimp [b, c₂, Lw] at *; linarith [hx.2]⟩).elim)
  · have hbd := traffic_filippovTrajectory_bounds hw_anti.antitoneOn hw1
      w.lipschitzWith_extFn.lipschitzOnWith ht₀T (by rwa [hw_clamp]) s hs
    have h1 : (‖w‖₊ : ℝ) * (s - t₀) ≤ Lw * T := by
      rw [coe_nnNorm]; exact mul_le_mul_of_nonneg_left (by linarith [hs.2]) hLw_nn
    exact ⟨by dsimp [c₁]; nlinarith [hbd.1, mul_nonneg hLw_nn hT_pos.le],
      by dsimp [c₂]; nlinarith [hbd.2, h1, mul_nonneg hLw_nn hT_pos.le]⟩

end TrafficStability

end Papers.arxiv_2307_14536
