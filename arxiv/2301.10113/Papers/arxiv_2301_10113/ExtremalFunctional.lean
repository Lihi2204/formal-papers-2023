module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mads Stehr, Anders Rønn-Nielsen, "Extremes
   of regularly varying stochastic volatility fields", arXiv:2301.10113v1,
   https://arxiv.org/abs/2301.10113v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_10113.ExtremalFunctionalAux

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Extremal Functional Limit Theorem and Corollaries (Sections 3 and 5)

Formalizes Section 5 Lemmas 3–5, Theorem 1, Eq. `\label{eq:tailofY0Z0}`, and
Corollaries 1–4 of Mads Stehr and Anders Rønn-Nielsen, *Extremes of regularly varying
stochastic volatility fields* (`arXiv:2301.10113v1`).
-/

public section

open Filter Function MeasureTheory PaperLib.MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2301_10113

/-! ### 3. Section 5, Lemmas 3–5 (`lem_condAntiCluster`, `lem_HsingConsequence`, `lem_maxTailZt`) -/

section Section5Lemmas
variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d] {P : Measure Ω}
  [IsProbabilityMeasure P] {D : ℕ → Finset (Fin d → ℤ)} {t_seq : ℕ → Fin d → ℕ}
  {x_seq : ℕ → Fin d → ℝ} {lo : LinearOrder (Fin d → ℤ)} {Y Z : (Fin d → ℤ) → Ω → ℝ}
  {Zt : ℕ → (Fin d → ℤ) → Ω → ℝ} {α p : ℝ} {Θt : ℕ → ∀ m : ℕ, Measure (CubeSphere d m)}
  {Cplus Cminus a : ℕ → ℝ}
  (h : SatisfiesSVFieldAssumptions P D t_seq lo Y Z Zt α p Θt Cplus Cminus)
  (hgeom : IsBoxApproxGeometry D t_seq x_seq)
  (hlo : IsTranslationInvariantLinearOrder lo)
  (ha : Tendsto (fun n ↦ ((D n).card : ℝ) * P.real {ω | a n < Z 0 ω}) atTop (𝓝 1))
include h hgeom hlo ha

private lemma tendsto_sum_futureLocalBox_Zt (t m : ℕ) :
    ∀ᵐ y ∂(fieldLaw P Y), ∀ x > 0,
      Tendsto (fun n : ℕ ↦ ∑ v ∈ D n,
        P.real {ω | (∀ u ∈ futureLocalBox lo m v, y u * Zt t u ω ≤ a n * x) ∧
          a n * x < y v * Zt t v ω})
        atTop (𝓝 (x ^ (-α) * Cplus t * etaField P Y lo m α (Θt t m) y)) := by
  have hCp := h.pos_Cplus t; have hα := h.pos_alpha
  let c : ℝ := (Cplus t) ^ (1 / α); have hc : 0 < c := Real.rpow_pos_of_pos hCp _
  have hca : c ^ (-α) = (Cplus t)⁻¹ := by
    dsimp [c]; rw [← Real.rpow_mul hCp.le, show 1 / α * -α = -1 by field_simp, Real.rpow_neg_one]
  have hca' : c ^ α = Cplus t := by
    dsimp [c]; rw [← Real.rpow_mul hCp.le, show 1 / α * α = 1 by field_simp, Real.rpow_one]
  have hat : Tendsto (fun n ↦ ((D n).card : ℝ) * P.real {ω | a n * c < Zt t 0 ω}) atTop (𝓝 1) := by
    simpa [hca, mul_inv_cancel₀ hCp.ne'] using h.tendsto_norming_rightTail_Zt hgeom ha t hc
  refine (lem_extremalIndexGivenYFixedM hgeom lo hlo (h.stationary_Zt t) (h.regularlyVarying_Zt t)
    h.stationary_Y h.exists_moment_Y ((h.tendsto_normingSeq hgeom ha).1.atTop_mul_const hc) hat m
    (h.spectral_zero_pos t m)).mono fun y hy x hx ↦ ?_
  have hmul (n : ℕ) : a n * c * (x / c) = a n * x := by rw [mul_assoc, mul_div_cancel₀ x hc.ne']
  have hpow : (x / c) ^ (-α) = x ^ (-α) * Cplus t := by
    rw [Real.div_rpow hx.le hc.le, div_eq_mul_inv, ← Real.rpow_neg hc.le, neg_neg, hca']
  simpa only [hmul, hpow, measureReal_fieldMaxGt_insert_sub_eq (h.stationary_Zt t) y] using
    hy (x / c) (div_pos hx hc)

private lemma tendsto_sum_futureLocalBox_trunc_Zt (t K m : ℕ) :
    ∀ᵐ y ∂(fieldLaw P Y), ∀ x > 0,
      Tendsto (fun n : ℕ ↦ ∑ v ∈ D n,
        P.real {ω | (∀ u ∈ futureLocalBox lo m v, truncFun (K : ℝ) (y u) * Zt t u ω ≤ a n * x) ∧
          a n * x < truncFun (K : ℝ) (y v) * Zt t v ω})
        atTop (𝓝 (x ^ (-α) * Cplus t * etaTruncField P Y lo K m α (Θt t m) y)) := by
  obtain ⟨γ, hαγ, hYγ⟩ := h.exists_moment_Y
  let _ := (isRegularlyVaryingField_iff.mp (h.regularlyVarying_Zt t) m).isProbabilityMeasure
  have h1 := tendsto_sum_futureLocalBox_Zt (h.trunc_Y (K : ℝ)) hgeom hlo ha t m
  rw [fieldLaw_trunc_eq h.stationary_Y (K : ℝ)] at h1
  filter_upwards [ae_of_ae_map (measurable_truncMap (K : ℝ)).aemeasurable h1,
    etaTruncField_ae_eq_etaField_trunc hgeom h.stationary_Y lo K m h.pos_alpha hαγ hYγ
      (Θm := Θt t m)] with y hy heq x hx
  simpa only [heq] using hy x hx

/-- Section 5, Lemma 3 in `ε`-`M`-`N` form. -/
theorem lem_condAntiCluster_forall_eps (t : ℕ) {K : ℝ} (hK : 0 ≤ K) (y : (Fin d → ℤ) → ℝ)
    {x : ℝ} (hx : 0 < x) :
    ∀ ε > 0, ∃ M : ℕ, ∀ m ≥ M, ∀ᶠ n in atTop,
      ∑ v ∈ D n, P.real (fieldMaxGt (fun u ω ↦ |truncFun K (y u) * Zt t u ω|)
        (futureBox lo (t_seq n) v \ futureLocalBox lo m v) (a n * x) ∩
        {ω | a n * x < |truncFun K (y v) * Zt t v ω|}) ≤ ε := by
  intro ε hε
  rcases hK.eq_or_lt with rfl | hK_pos
  · refine ⟨0, fun m _ ↦ (((h.tendsto_normingSeq hgeom ha).1.atTop_mul_const hx).eventually_gt_atTop
      0).mono fun n hanx ↦ (Finset.sum_eq_zero fun v _ ↦ ?_).trans_le hε.le⟩
    have htr : truncFun 0 (y v) = 0 := by
      rw [truncFun_def]; split_ifs with h0; exacts [abs_nonpos_iff.mp h0, rfl]
    exact le_antisymm ((measureReal_mono (s₂ := ∅) (fun _ hω ↦ by
      have := hω.2; simp [htr] at this; linarith) (measure_ne_top P _)).trans_eq
        measureReal_empty) measureReal_nonneg
  · let s : ℝ := x / K; have hs : 0 < s := div_pos hx hK_pos
    set L : ℝ := (Cplus t + if p < 1 then Cminus t * ((1 - p) / p) else 0) * s ^ (-α)
    have hL_nn : 0 ≤ L := mul_nonneg (add_nonneg (h.pos_Cplus t).le (by
      split_ifs with hp
      · exact mul_nonneg (h.pos_Cminus t).le
          (div_nonneg (sub_nonneg.mpr hp.le) h.tailBalance_Z.pos.le)
      · exact le_rfl)) (Real.rpow_nonneg hs.le _)
    let B : ℝ := L + 1; have hB_pos : 0 < B := by dsimp [B]; linarith
    obtain ⟨M, hM⟩ := satisfiesAntiClustering_iff_forall_eps.mp
      (h.antiClustering_transfer hgeom ha t) s hs (ε / B) (div_pos hε hB_pos)
    refine ⟨M, fun m hm ↦ ?_⟩; obtain ⟨N, hN⟩ := hM m hm
    filter_upwards [eventually_ge_atTop N,
      (h.tendsto_norming_abs_Zt hgeom ha t hs).eventually (Iio_mem_nhds (lt_add_one L))]
      with n hn htail_lt
    let A0 := futureBox lo (t_seq n) 0 \ futureLocalBox lo m 0
    set num := P.real {ω | (∃ u ∈ A0, s * a n < |Zt t u ω|) ∧ s * a n < |Zt t 0 ω|}
    set den := P.real {ω | s * a n < |Zt t 0 ω|}
    have hterm_le (v : Fin d → ℤ) :
        P.real (fieldMaxGt (fun u ω ↦ |truncFun K (y u) * Zt t u ω|)
            (futureBox lo (t_seq n) v \ futureLocalBox lo m v) (a n * x) ∩
          {ω | a n * x < |truncFun K (y v) * Zt t v ω|}) ≤ num := by
      have hsub : fieldMaxGt (fun u ω ↦ |truncFun K (y u) * Zt t u ω|)
            (futureBox lo (t_seq n) v \ futureLocalBox lo m v) (a n * x) ∩
          {ω | a n * x < |truncFun K (y v) * Zt t v ω|} ⊆
          {ω | (∃ u ∈ futureBox lo (t_seq n) v \ futureLocalBox lo m v,
            s * a n < |Zt t u ω|) ∧ s * a n < |Zt t v ω|} := fun ω ⟨h1, hgtv⟩ ↦ by
        obtain ⟨u, hu, hgtu⟩ := mem_fieldMaxGt_iff.mp h1
        have hstep {w : Fin d → ℤ} (hgt : a n * x < |truncFun K (y w) * Zt t w ω|) :
            s * a n < |Zt t w ω| := by
          rw [abs_mul] at hgt
          have hle := hgt.trans_le (mul_le_mul_of_nonneg_right (abs_truncFun_le hK (y w))
            (abs_nonneg _))
          dsimp [s]; rw [div_mul_eq_mul_div, div_lt_iff₀ hK_pos]; linarith
        exact ⟨⟨u, hu, hstep hgtu⟩, hstep hgtv⟩
      refine (measureReal_mono hsub (measure_ne_top P _)).trans_eq ?_
      have hsdiff : futureBox lo (t_seq n) v \ futureLocalBox lo m v = A0.image (· + v) := by
        rw [futureBox_eq_image_zero hlo, futureLocalBox_eq_image_zero hlo,
          Finset.image_sdiff _ _ (add_left_injective v)]
      let E : Set ((Fin d → ℤ) → ℝ) := (⋃ u ∈ A0, {z | s * a n < |z u|}) ∩ {z | s * a n < |z 0|}
      have hE_meas : MeasurableSet E :=
        (Finset.measurableSet_biUnion A0 fun u _ ↦
          (measurableSet_Ioi.preimage continuous_abs.measurable).preimage (measurable_pi_apply u))
        |>.inter ((measurableSet_Ioi.preimage continuous_abs.measurable).preimage
          (measurable_pi_apply 0))
      have hpre1 : {ω | (∃ u ∈ futureBox lo (t_seq n) v \ futureLocalBox lo m v,
            s * a n < |Zt t u ω|) ∧ s * a n < |Zt t v ω|} = (fun ω u ↦ Zt t (u + v) ω) ⁻¹' E := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, E, Set.mem_inter_iff, Set.mem_iUnion,
          hsdiff, Finset.mem_image, zero_add]
        exact and_congr ⟨fun ⟨_, ⟨u, hu, rfl⟩, hgt⟩ ↦ ⟨u, hu, hgt⟩,
          fun ⟨u, hu, hgt⟩ ↦ ⟨u + v, ⟨u, hu, rfl⟩, hgt⟩⟩ Iff.rfl
      dsimp only [num]
      rw [hpre1, show {ω | (∃ u ∈ A0, s * a n < |Zt t u ω|) ∧ s * a n < |Zt t 0 ω|} =
        fieldMap (Zt t) ⁻¹' E by ext ω; simp [E]]
      exact congrArg ENNReal.toReal
        (((h.stationary_Zt t).identDistrib_fieldMap_shift v).measure_mem_eq hE_meas)
    refine ((Finset.sum_le_sum fun v _ ↦ hterm_le v).trans_eq (by
      rw [Finset.sum_const, nsmul_eq_mul])).trans ?_
    by_cases hden : den = 0
    · have hnum0 : num = 0 := le_antisymm ((measureReal_mono (s₁ := {ω |
          (∃ u ∈ A0, s * a n < |Zt t u ω|) ∧ s * a n < |Zt t 0 ω|}) (fun _ hω ↦ hω.2)
        (measure_ne_top P _)).trans_eq hden) measureReal_nonneg
      rw [hnum0, mul_zero]; exact hε.le
    · have htail_eq : ((D n).card : ℝ) * den ≤ B := by
        simpa only [den, mul_comm (a n) s] using htail_lt.le
      rw [show ((D n).card : ℝ) * num = (num / den) * (((D n).card : ℝ) * den) by
        rw [mul_left_comm, div_mul_cancel₀ _ hden]]
      exact (mul_le_mul (hN n hn).le htail_eq (by positivity) (div_nonneg hε.le hB_pos.le)).trans_eq
        (div_mul_cancel₀ ε hB_pos.ne')

/-- Section 5, Lemma 3: conditional anti-clustering for truncated
weights `f^K(y) Z^t` in `limsup` form. -/
theorem lem_condAntiCluster (t : ℕ) {K : ℝ} (hK : 0 ≤ K) (y : (Fin d → ℤ) → ℝ)
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun m : ℕ ↦ limsup (fun n : ℕ ↦
      ∑ v ∈ D n, P.real (fieldMaxGt (fun u ω ↦ |truncFun K (y u) * Zt t u ω|)
        (futureBox lo (t_seq n) v \ futureLocalBox lo m v) (a n * x) ∩
        {ω | a n * x < |truncFun K (y v) * Zt t v ω|})) atTop) atTop (𝓝 0) := by
  let S m n := ∑ v ∈ D n, P.real (fieldMaxGt (fun u ω ↦ |truncFun K (y u) * Zt t u ω|)
    (futureBox lo (t_seq n) v \ futureLocalBox lo m v) (a n * x) ∩
    {ω | a n * x < |truncFun K (y v) * Zt t v ω|})
  have hS_nn m n : 0 ≤ S m n := Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨M, hM⟩ := lem_condAntiCluster_forall_eps h hgeom hlo ha t hK y hx (ε / 2) (half_pos hε)
  refine eventually_atTop.mpr ⟨M, fun m hm ↦ ?_⟩
  have hle := limsup_le_of_le (Filter.isCoboundedUnder_le_of_le atTop (hS_nn m)) (hM m hm)
  have h0 : 0 ≤ limsup (S m) atTop := le_limsup_of_frequently_le
    (Frequently.of_forall (hS_nn m)) ⟨ε / 2, eventually_map.mpr (hM m hm)⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]; linarith

/-- Section 5, Lemma 4: for fixed `t` and `K`, for `fieldLaw P Y`-
a.e. `y`, `m ↦ \eta^{t,K,m}(y)` is antitone and nonnegative so `etaTruncMLimit` exists, and for
all `x > 0` both `A_v^{(m)}` and `A_v^n` cluster-exceedance sums converge to the matching limits. -/
theorem lem_HsingConsequence (t K : ℕ) :
    ∀ᵐ y ∂(fieldLaw P Y),
      Antitone (fun m : ℕ ↦ etaTruncField P Y lo K m α (Θt t m) y) ∧
      (∀ m : ℕ, 0 ≤ etaTruncField P Y lo K m α (Θt t m) y) ∧
      Tendsto (fun m : ℕ ↦ etaTruncField P Y lo K m α (Θt t m) y) atTop
        (𝓝 (etaTruncMLimit P Y lo K α (Θt t) y)) ∧
      0 ≤ etaTruncMLimit P Y lo K α (Θt t) y ∧
      (∀ x > 0,
        (∀ m : ℕ, Tendsto (fun n : ℕ ↦ ∑ v ∈ D n,
          P.real {ω | (∀ u ∈ futureLocalBox lo m v,
              truncFun (K : ℝ) (y u) * Zt t u ω ≤ a n * x) ∧
            a n * x < truncFun (K : ℝ) (y v) * Zt t v ω})
          atTop (𝓝 (x ^ (-α) * Cplus t * etaTruncField P Y lo K m α (Θt t m) y))) ∧
        Tendsto (fun n : ℕ ↦ ∑ v ∈ D n,
          P.real {ω | (∀ u ∈ futureBox lo (t_seq n) v,
              truncFun (K : ℝ) (y u) * Zt t u ω ≤ a n * x) ∧
            a n * x < truncFun (K : ℝ) (y v) * Zt t v ω})
          atTop (𝓝 (x ^ (-α) * Cplus t * etaTruncMLimit P Y lo K α (Θt t) y))) := by
  have hCp := h.pos_Cplus t; have ht_top := (isBoxApproxGeometry_iff.mp hgeom).2.2.2.1
  filter_upwards [ae_all_iff.mpr fun m ↦ tendsto_sum_futureLocalBox_trunc_Zt h hgeom hlo ha t K m,
    ae_all_iff.mpr fun m ↦ etaTruncField_nonneg_ae h.stationary_Y lo K m (h.spectral_zero_pos t m)]
    with y hy_lim hy_nn
  have hanti : Antitone (fun m : ℕ ↦ etaTruncField P Y lo K m α (Θt t m) y) :=
    antitone_of_tendsto_futureLocalBox hCp fun m ↦ by
      simpa only [Real.one_rpow, one_mul] using hy_lim m 1 one_pos
  have hm_iInf := tendsto_atTop_ciInf hanti ⟨0, by rintro _ ⟨m, rfl⟩; exact hy_nn m⟩
  have hm_lim : Tendsto (fun m : ℕ ↦ etaTruncField P Y lo K m α (Θt t m) y) atTop
      (𝓝 (etaTruncMLimit P Y lo K α (Θt t) y)) := by
    rw [etaTruncMLimit_def, hm_iInf.limUnder_eq]; exact hm_iInf
  refine ⟨hanti, hy_nn, hm_lim, ge_of_tendsto' hm_lim hy_nn, fun x hx ↦ ⟨fun m ↦ hy_lim m x hx, ?_⟩⟩
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp ((hm_lim.const_mul (x ^ (-α) * Cplus t)).eventually
    (Metric.ball_mem_nhds _ (by linarith : 0 < ε / 3)))
  obtain ⟨M₂, hM₂⟩ := lem_condAntiCluster_forall_eps h hgeom hlo ha t (Nat.cast_nonneg K) y hx
    (ε / 3) (by linarith)
  let m : ℕ := max M₁ M₂
  have hm_ball := hM₁ m (le_max_left M₁ M₂); rw [Real.dist_eq, abs_lt] at hm_ball
  filter_upwards [eventually_futureLocalBox_subset_futureBox ht_top lo m,
    (hy_lim m x hx).eventually (Metric.ball_mem_nhds _ (by linarith : 0 < ε / 3)),
    hM₂ m (le_max_right M₁ M₂)] with n hsub_n hball_n herr_n
  rw [Real.dist_eq, abs_lt] at hball_n
  have hdiff := sum_futureLocal_sub_future_bounds (P := P)
    (R := fun u ω ↦ truncFun (K : ℝ) (y u) * Zt t u ω) lo (t_seq n) m (D n) hsub_n (a n * x)
  have hbound : ∑ v ∈ D n, P.real (fieldMaxGt (fun u ω ↦ truncFun (K : ℝ) (y u) * Zt t u ω)
        (futureBox lo (t_seq n) v \ futureLocalBox lo m v) (a n * x) ∩
        {ω | a n * x < truncFun (K : ℝ) (y v) * Zt t v ω}) ≤ ε / 3 := by
    refine le_trans (Finset.sum_le_sum fun v _ ↦ measureReal_mono (fun ω hω ↦ ?_)
      (measure_ne_top P _)) herr_n
    obtain ⟨u, hu, hgtu⟩ := mem_fieldMaxGt_iff.mp hω.1
    exact ⟨mem_fieldMaxGt_iff.mpr ⟨u, hu, hgtu.trans_le (le_abs_self _)⟩,
      Set.mem_ofPred.mpr ((Set.mem_ofPred.mp hω.2).trans_le (le_abs_self _))⟩
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hdiff.1, hdiff.2], by linarith [hdiff.1, hdiff.2]⟩

omit hlo in
private lemma ae_tailMom_sum_bound_Zt (t : ℕ) {B : ℕ → Finset (Fin d → ℤ)} {C : ℝ}
    (hB_avg : IsPointwiseAveragingSetSeq.{0, 0} Measure.count (fun n ↦ (B n : Set (Fin d → ℤ))))
    (hB_card : ∀ n, ((B n).card : ℝ) ≤ C * (D n).card) :
    ∀ᵐ y ∂(fieldLaw P Y), ∀ x > 0, ∀ ε > 0, ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ᶠ n in atTop,
      ∑ v ∈ B n, (if (K : ℝ) < |y v| then P.real {ω | a n * x < y v * Zt t v ω} else 0) < ε := by
  let _ := h.stationary_Y.isProbabilityMeasure_fieldLaw
  obtain ⟨γ, hαγ, hYγ⟩ := h.exists_moment_Y
  obtain ⟨c_t, hc_t, x₀, _, hbd⟩ := lem_ratioBound_Zt_at h hαγ t
  obtain ⟨ha_top, ha_x⟩ := h.tendsto_normingSeq hgeom ha
  filter_upwards [ae_all_iff.mpr fun K ↦
      hB_avg.ae_tendsto_fieldShift_avg_condExp h.stationary_Y.isMeasurePreservingAddAction
        (integrable_tailMom_law h.stationary_Y hYγ K),
    ae_condExp_tailMom_zero h.stationary_Y hYγ] with y hy_erg hy_ce0 x hx ε hε
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp
    ((by simpa using hy_ce0.const_mul (c_t * max C 0 * x ^ (-α)) : Tendsto (fun K ↦ c_t * max C 0 *
      x ^ (-α) * (fieldLaw P Y)[tailMom γ K | strictFieldInvariantSigma d] y) atTop
      (𝓝 0)).eventually (Iio_mem_nhds hε))
  refine ⟨max K₁ 1, fun K hK ↦ ?_⟩; have hK1 : 1 ≤ K := (le_max_right K₁ 1).trans hK
  have hlim : Tendsto (fun n ↦ c_t * max C 0 * (((D n).card : ℝ) * P.real {ω | a n * x < Z 0 ω}) *
      (((B n).card : ℝ)⁻¹ * ∑ v ∈ B n, tailMom γ K (fieldShift d v y))) atTop
      (𝓝 (c_t * max C 0 * x ^ (-α) *
        (fieldLaw P Y)[tailMom γ K | strictFieldInvariantSigma d] y)) :=
    (tendsto_const_nhds.mul (ha_x x hx)).mul (hy_erg K)
  filter_upwards [(ha_top.atTop_mul_const hx).eventually_ge_atTop x₀,
    eventually_pos_tail_of_tendsto (Real.rpow_pos_of_pos hx (-α)) (ha_x x hx),
    hlim.eventually (Iio_mem_nhds (hK₁ K ((le_max_left K₁ 1).trans hK)))] with n hge_x0 hZpos hlt
  by_cases hB0 : (B n).card = 0
  · rw [Finset.card_eq_zero.mp hB0, Finset.sum_empty]; exact hε
  · have hBp : (0 : ℝ) < (B n).card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hB0)
    have hsum_le : (∑ v ∈ B n, if (K : ℝ) < |y v| then
        P.real {ω | a n * x < y v * Zt t v ω} else 0) ≤
        c_t * P.real {ω | a n * x < Z 0 ω} * ∑ v ∈ B n, tailMom γ K (fieldShift d v y) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun v _ ↦ ?_
      rw [tailMom_def]; simp only [fieldShift_apply, zero_add]; split_ifs with hKv
      · rw [(h.stationary_Zt t).measureReal_mul_gt_eq v (y v) (a n * x)]
        have h1 := (div_le_iff₀ hZpos).mp (hbd (a n * x) hge_x0 (y v))
        simp only [not_le.mpr ((Nat.one_le_cast.mpr hK1).trans_lt hKv), ↓reduceIte, add_zero] at h1
        linarith
      · simp
    have hS_nn : 0 ≤ ((B n).card : ℝ)⁻¹ * ∑ v ∈ B n, tailMom γ K (fieldShift d v y) :=
      mul_nonneg (inv_nonneg.mpr hBp.le) (Finset.sum_nonneg fun _ _ ↦ tailMom_nonneg γ K _)
    refine (hsum_le.trans ?_).trans_lt hlt
    rw [show c_t * P.real {ω | a n * x < Z 0 ω} * ∑ v ∈ B n, tailMom γ K (fieldShift d v y) =
      c_t * (((B n).card : ℝ) * P.real {ω | a n * x < Z 0 ω}) *
        (((B n).card : ℝ)⁻¹ * ∑ v ∈ B n, tailMom γ K (fieldShift d v y)) by field_simp [hBp.ne']]
    have hC : ((B n).card : ℝ) ≤ max C 0 * (D n).card :=
      (hB_card n).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (Nat.cast_nonneg _))
    calc _ ≤ c_t * (max C 0 * (D n).card * P.real {ω | a n * x < Z 0 ω}) * _ := by gcongr
      _ = _ := by ring

omit hlo in
private lemma ae_tailTrunc_sum_bound_Zt (t : ℕ) :
    ∀ᵐ y ∂(fieldLaw P Y), ∀ x > 0, ∀ ε > 0, ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ᶠ n in atTop,
      ∑ v ∈ D n, P.real {ω | a n * x < tailTruncFun (K : ℝ) (y v) * Zt t v ω} < ε := by
  have ha_top := (h.tendsto_normingSeq hgeom ha).1
  refine (ae_tailMom_sum_bound_Zt h hgeom ha t (C := 1) hgeom.isPointwiseAveragingSetSeq
    (fun _ ↦ by rw [one_mul])).mono fun y hy x hx ε hε ↦ ?_
  obtain ⟨K₀, hK₀⟩ := hy x hx ε hε; refine ⟨K₀, fun K hK ↦ ?_⟩
  filter_upwards [hK₀ K hK, (ha_top.atTop_mul_const hx).eventually_gt_atTop 0] with n hlt hanx
  refine (Finset.sum_congr rfl fun v _ ↦ ?_).trans_lt hlt
  rw [tailTruncFun_def]; split_ifs with hKv
  · rfl
  · rw [show {ω | a n * x < 0 * Zt t v ω} = ∅ from Set.eq_empty_of_forall_notMem fun _ h0 ↦ by
      simp at h0; linarith, measureReal_empty]

/-- Section 5, Lemma 5: conditional maximum tail limit for each
approximating field `(Z_v^t)`. -/
theorem lem_maxTailZt (t : ℕ) :
    ∀ᵐ y ∂(fieldLaw P Y),
      (∀ K : ℕ, Tendsto (fun m : ℕ ↦ etaTruncField P Y lo K m α (Θt t m) y) atTop
        (𝓝 (etaTruncMLimit P Y lo K α (Θt t) y))) ∧
      Monotone (fun K : ℕ ↦ etaTruncMLimit P Y lo K α (Θt t) y) ∧
      Tendsto (fun K : ℕ ↦ etaTruncMLimit P Y lo K α (Θt t) y) atTop
        (𝓝 (etaZtLimit P Y lo α (Θt t) y)) ∧
      0 ≤ etaZtLimit P Y lo α (Θt t) y ∧
      ∀ x > 0, Tendsto (fun n : ℕ ↦
        P.real (fieldMaxLe (fun v ω ↦ y v * Zt t v ω) (D n) (a n * x))) atTop
        (𝓝 (Real.exp (-(x ^ (-α)) * Cplus t * etaZtLimit P Y lo α (Θt t) y))) := by
  have hCp := h.pos_Cplus t; obtain ⟨γ, hαγ, hYγ⟩ := h.exists_moment_Y
  obtain ⟨ha_top, ha_x⟩ := h.tendsto_normingSeq hgeom ha
  have hjset_trunc (K : ℕ) : ∀ᵐ y ∂(fieldLaw P Y), ∀ x > 0,
      Tendsto (fun n ↦ P.real (fieldMaxLe (fun v ω ↦ truncFun (K : ℝ) (y v) * Zt t v ω) (D n)
          (a n * x)) -
        Real.exp (-∑ v ∈ D n, P.real {ω | (∀ u ∈ futureBox lo (t_seq n) v,
            truncFun (K : ℝ) (y u) * Zt t u ω ≤ a n * x) ∧
          a n * x < truncFun (K : ℝ) (y v) * Zt t v ω})) atTop (𝓝 0) := by
    have h1 := lem_JsetAndAset_exp_Zt (h.trunc_Y (K : ℝ)) hgeom ha t
    rw [fieldLaw_trunc_eq h.stationary_Y (K : ℝ)] at h1
    exact ae_of_ae_map (measurable_truncMap (K : ℝ)).aemeasurable h1
  have hsum_bdd := lem_enclosingBox_sum_bounded (C := 1) zero_lt_one
    hgeom.isPointwiseAveragingSetSeq (fun n ↦ by rw [one_mul]) h.stationary_Y hYγ
    (h.stationary_Zt t) (lem_ratioBound_Zt_at h hαγ t) ha_top ha_x
  filter_upwards [ae_all_iff.mpr fun K ↦ lem_HsingConsequence h hgeom hlo ha t K,
    ae_all_iff.mpr hjset_trunc, hsum_bdd, ae_tailTrunc_sum_bound_Zt h hgeom ha t]
    with y hy_hsing hy_jset hy_bdd hy_tail
  have htrunc_lim (K : ℕ) {x : ℝ} (hx : 0 < x) :
      Tendsto (fun n ↦ P.real (fieldMaxLe (fun v ω ↦ truncFun (K : ℝ) (y v) * Zt t v ω) (D n)
        (a n * x))) atTop
        (𝓝 (Real.exp (-(x ^ (-α)) * Cplus t * etaTruncMLimit P Y lo K α (Θt t) y))) := by
    have hexp := Real.continuous_exp.continuousAt.tendsto.comp ((hy_hsing K).2.2.2.2 x hx).2.neg
    simpa only [Function.comp_def, neg_mul, zero_add, sub_add_cancel] using
      (hy_jset K x hx).add hexp
  have hmono_K : Monotone (fun K : ℕ ↦ etaTruncMLimit P Y lo K α (Θt t) y) := fun K₁ K₂ hK ↦ by
    have h1 := htrunc_lim K₁ one_pos; have h2 := htrunc_lim K₂ one_pos
    rw [Real.one_rpow, neg_one_mul] at h1 h2
    have hle := Real.exp_le_exp.mp (le_of_tendsto_of_tendsto h2 h1
      ((ha_top.atTop_mul_const one_pos).eventually_ge_atTop 0 |>.mono fun n hn ↦
        measureReal_mono (fieldMaxLe_truncFun_anti y (D n) (Nat.cast_le.mpr hK) hn)
          (measure_ne_top P _)))
    exact le_of_mul_le_mul_left (by linarith) hCp
  obtain ⟨B, hB⟩ := hy_bdd 1 one_pos
  have hbdd_K : BddAbove (Set.range fun K : ℕ ↦ etaTruncMLimit P Y lo K α (Θt t) y) := by
    refine ⟨B / Cplus t, ?_⟩; rintro _ ⟨K, rfl⟩; rw [le_div_iff₀ hCp, mul_comm]
    refine le_of_tendsto (by simpa only [Real.one_rpow, one_mul] using
      ((hy_hsing K).2.2.2.2 1 one_pos).2) ?_
    filter_upwards [eventually_map.mp hB, (ha_top.atTop_mul_const one_pos).eventually_gt_atTop 0]
      with n hBn ha_pos
    refine (Finset.sum_le_sum fun v _ ↦ measureReal_mono (fun ω hω ↦ ?_)
      (measure_ne_top P _)).trans hBn
    have hgt := hω.2; rw [truncFun_def] at hgt
    split_ifs at hgt; exacts [hgt, by rw [zero_mul] at hgt; linarith]
  have hK_iSup := tendsto_atTop_ciSup hmono_K hbdd_K
  have hK_lim : Tendsto (fun K : ℕ ↦ etaTruncMLimit P Y lo K α (Θt t) y) atTop
      (𝓝 (etaZtLimit P Y lo α (Θt t) y)) := by
    rw [etaZtLimit_def, hK_iSup.limUnder_eq]; exact hK_iSup
  have hK_le (K : ℕ) : etaTruncMLimit P Y lo K α (Θt t) y ≤ etaZtLimit P Y lo α (Θt t) y :=
    ge_of_tendsto hK_lim (eventually_atTop.mpr ⟨K, fun _ hKK' ↦ hmono_K hKK'⟩)
  refine ⟨fun K ↦ (hy_hsing K).2.2.1, hmono_K, hK_lim,
    ge_of_tendsto' hK_lim fun K ↦ (hy_hsing K).2.2.2.1, fun x hx ↦ ?_⟩
  rw [Metric.tendsto_nhds]; intro ε hε
  let L := Real.exp (-(x ^ (-α)) * Cplus t * etaZtLimit P Y lo α (Θt t) y)
  have hexp_K : Tendsto (fun K ↦ Real.exp (-(x ^ (-α)) * Cplus t *
      etaTruncMLimit P Y lo K α (Θt t) y)) atTop (𝓝 L) :=
    Real.continuous_exp.continuousAt.tendsto.comp (hK_lim.const_mul (-(x ^ (-α)) * Cplus t))
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (hexp_K.eventually (Metric.ball_mem_nhds L (half_pos hε)))
  obtain ⟨K₂, hK₂⟩ := hy_tail x hx (ε / 2) (half_pos hε); let K : ℕ := max K₁ K₂
  have hK_ball := hK₁ K (le_max_left K₁ K₂); rw [Real.dist_eq, abs_lt] at hK_ball
  let LK := Real.exp (-(x ^ (-α)) * Cplus t * etaTruncMLimit P Y lo K α (Θt t) y)
  have hL_le_LK : L ≤ LK := Real.exp_le_exp.mpr <| by
    have := mul_le_mul_of_nonneg_left (hK_le K) (mul_nonneg (Real.rpow_nonneg hx.le (-α)) hCp.le)
    linarith
  filter_upwards [(ha_top.atTop_mul_const hx).eventually_ge_atTop 0,
    (htrunc_lim K hx).eventually (Metric.ball_mem_nhds LK (half_pos hε)),
    hK₂ K (le_max_right K₁ K₂)] with n hanx hball_n htail_n
  rw [Real.dist_eq, abs_lt] at hball_n
  have hupper := measureReal_mono (μ := P)
    (fieldMaxLe_subset_truncFun (R := Zt t) y (D n) (K : ℝ) hanx) (measure_ne_top P _)
  have hlower : P.real (fieldMaxLe (fun v ω ↦ truncFun (K : ℝ) (y v) * Zt t v ω) (D n) (a n * x)) -
      P.real (fieldMaxGt (fun v ω ↦ tailTruncFun (K : ℝ) (y v) * Zt t v ω) (D n) (a n * x)) ≤
      P.real (fieldMaxLe (fun v ω ↦ y v * Zt t v ω) (D n) (a n * x)) := by
    have hsub : fieldMaxLe (fun v ω ↦ truncFun (K : ℝ) (y v) * Zt t v ω) (D n) (a n * x) ⊆
        fieldMaxLe (fun v ω ↦ y v * Zt t v ω) (D n) (a n * x) ∪
        fieldMaxGt (fun v ω ↦ tailTruncFun (K : ℝ) (y v) * Zt t v ω) (D n) (a n * x) := by
      rw [fieldMaxLe_eq_inter_truncFun_tailTruncFun y (D n) (K : ℝ) hanx, ← compl_fieldMaxLe]
      exact fun _ hω ↦ (Classical.em _).elim (fun h2 ↦ Or.inl ⟨hω, h2⟩) Or.inr
    linarith [measureReal_mono hsub (measure_ne_top P _), measureReal_union_le (μ := P)
      (s₁ := fieldMaxLe (fun v ω ↦ y v * Zt t v ω) (D n) (a n * x))
      (s₂ := fieldMaxGt (fun v ω ↦ tailTruncFun (K : ℝ) (y v) * Zt t v ω) (D n) (a n * x))]
  have hgt_le := (measureReal_fieldMaxGt_le P (fun v ω ↦ tailTruncFun (K : ℝ) (y v) * Zt t v ω)
    (D n) (a n * x)).trans_lt htail_n
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

lemma aestronglyMeasurable_etaTruncMLimit (t K : ℕ) :
    AEStronglyMeasurable (etaTruncMLimit P Y lo K α (Θt t)) (fieldLaw P Y) :=
  aestronglyMeasurable_of_tendsto_ae atTop
    (fun m ↦ (stronglyMeasurable_etaTruncField P Y lo K m α (Θt t m)).aestronglyMeasurable)
    ((lem_HsingConsequence h hgeom hlo ha t K).mono fun _ hy ↦ hy.2.2.1)
lemma aestronglyMeasurable_etaZtLimit (t : ℕ) :
    AEStronglyMeasurable (etaZtLimit P Y lo α (Θt t)) (fieldLaw P Y) :=
  aestronglyMeasurable_of_tendsto_ae atTop
    (fun K ↦ aestronglyMeasurable_etaTruncMLimit h hgeom hlo ha t K)
    ((lem_maxTailZt h hgeom hlo ha t).mono fun _ hy ↦ hy.2.2.1)

/-! ### 4. Theorem 1 (`thm_maxTail`) and Unconditional Fubini Limit -/

/-- Section 3, Theorem 1: for `fieldLaw P Y`-a.e. realization `y`, the
iterated limit `\eta(y) = \lim_t \lim_K \lim_m \eta^{t,K,m}(y)` is well-defined and nonnegative,
and `P(max_{v ∈ D_n} y_v Z_v ≤ a_n x) → exp(-x^(-α) η(y))` for all `x > 0`. -/
theorem thm_maxTail :
    ∀ᵐ y ∂(fieldLaw P Y),
      (∀ t K : ℕ, Tendsto (fun m : ℕ ↦ etaTruncField P Y lo K m α (Θt t m) y) atTop
        (𝓝 (etaTruncMLimit P Y lo K α (Θt t) y))) ∧
      (∀ t : ℕ, Tendsto (fun K : ℕ ↦ etaTruncMLimit P Y lo K α (Θt t) y) atTop
        (𝓝 (etaZtLimit P Y lo α (Θt t) y))) ∧
      Tendsto (fun t : ℕ ↦ etaZtLimit P Y lo α (Θt t) y) atTop
        (𝓝 (etaLimit P Y lo α Θt y)) ∧
      0 ≤ etaLimit P Y lo α Θt y ∧
      ∀ x > 0, Tendsto (fun n : ℕ ↦
        P.real (fieldMaxLe (fun v ω ↦ y v * Z v ω) (D n) (a n * x))) atTop
        (𝓝 (Real.exp (-(x ^ (-α)) * etaLimit P Y lo α Θt y))) := by
  obtain ⟨γ, hαγ, hYγ⟩ := h.exists_moment_Y; obtain ⟨ha_top, ha_x⟩ := h.tendsto_normingSeq hgeom ha
  have hsum_bdd := lem_enclosingBox_sum_bounded (C := 1) zero_lt_one
    hgeom.isPointwiseAveragingSetSeq (fun n ↦ by rw [one_mul]) h.stationary_Y hYγ
    h.stationary_Z (lem_ratioBound_Z h hαγ) ha_top ha_x
  filter_upwards [ae_all_iff.mpr fun t ↦ lem_maxTailZt h hgeom hlo ha t,
    lem_extremalApprox1 h hgeom ha, lem_maxVsJkasse_ineq_eventually_Z h hgeom ha, hsum_bdd]
    with y hy_t hy_app hy_ineq hy_bdd
  have hconv (x : ℝ) (hx : 0 < x) :
      ∃ L : ℝ, Tendsto (fun t : ℕ ↦
          Real.exp (-(x ^ (-α)) * Cplus t * etaZtLimit P Y lo α (Θt t) y)) atTop (𝓝 L) ∧
        Tendsto (fun n : ℕ ↦ P.real (fieldMaxLe (fun v ω ↦ y v * Z v ω) (D n) (a n * x)))
          atTop (𝓝 L) := by
    let p_n n := P.real (fieldMaxLe (fun v ω ↦ y v * Z v ω) (D n) (a n * x))
    let q t n := P.real (fieldMaxLe (fun v ω ↦ y v * Zt t v ω) (D n) (a n * x))
    let L_t t := Real.exp (-(x ^ (-α)) * Cplus t * etaZtLimit P Y lo α (Θt t) y)
    have hq_lim (t : ℕ) : Tendsto (q t) atTop (𝓝 (L_t t)) := (hy_t t).2.2.2.2 x hx
    have hbdd_abs (t : ℕ) : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ |p_n n - q t n|) :=
      ⟨2, eventually_map.mpr (Eventually.of_forall fun n ↦ abs_le.mpr
        ⟨by linarith [measureReal_nonneg (μ := P) (s := fieldMaxLe (fun v ω ↦ y v * Z v ω)
              (D n) (a n * x)), measureReal_le_one (P := P) (fieldMaxLe (fun v ω ↦ y v * Zt t v ω)
              (D n) (a n * x))],
          by linarith [measureReal_le_one (P := P) (fieldMaxLe (fun v ω ↦ y v * Z v ω) (D n)
              (a n * x)), measureReal_nonneg (μ := P) (s := fieldMaxLe (fun v ω ↦ y v * Zt t v ω)
              (D n) (a n * x))]⟩)⟩
    have hcauchy : CauchySeq L_t := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨T, hT⟩ := eventually_atTop.mp
        ((hy_app x hx).eventually (Metric.ball_mem_nhds (0 : ℝ) (by linarith : 0 < ε / 4)))
      refine ⟨T, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
      have hls (t : ℕ) (ht : T ≤ t) : ∀ᶠ n in atTop, |p_n n - q t n| < ε / 4 := by
        have hball := hT t ht; rw [Real.dist_eq, sub_zero] at hball
        exact eventually_lt_of_limsup_lt (lt_of_le_of_lt (le_abs_self _) hball) (hbdd_abs t)
      obtain ⟨n, h1, h2, h3, h4⟩ := ((hls t₁ ht₁).and ((hls t₂ ht₂).and <|
        ((hq_lim t₁).eventually (Metric.ball_mem_nhds _ (by linarith : 0 < ε / 4))).and
        ((hq_lim t₂).eventually (Metric.ball_mem_nhds _ (by linarith : 0 < ε / 4))))).exists
      rw [Real.dist_eq] at h3 h4 ⊢
      have ha1 := abs_sub_le (L_t t₁) (q t₁ n) (p_n n)
      have ha2 := abs_sub_le (L_t t₁) (p_n n) (L_t t₂)
      have ha3 := abs_sub_le (p_n n) (q t₂ n) (L_t t₂)
      rw [abs_sub_comm (q t₁ n) (L_t t₁)] at h3; rw [abs_sub_comm (q t₁ n) (p_n n)] at ha1; linarith
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
    refine ⟨L, hL, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
    obtain ⟨t, ht_L, ht_ls⟩ := ((hL.eventually (Metric.ball_mem_nhds L (by linarith : 0 < ε / 3)))
      |>.and ((hy_app x hx).eventually (Metric.ball_mem_nhds (0 : ℝ)
        (by linarith : 0 < ε / 3)))).exists
    rw [Real.dist_eq] at ht_L ht_ls; rw [sub_zero] at ht_ls
    filter_upwards [eventually_lt_of_limsup_lt (lt_of_le_of_lt (le_abs_self _) ht_ls) (hbdd_abs t),
      (hq_lim t).eventually (Metric.ball_mem_nhds (L_t t) (by linarith : 0 < ε / 3))]
      with n hn1 hn2
    rw [Real.dist_eq] at hn2 ⊢
    linarith [abs_sub_le (p_n n) (q t n) L, abs_sub_le (q t n) (L_t t) L]
  obtain ⟨L1, hL1_t, hL1_n⟩ := hconv 1 one_pos
  have hL1_pos : 0 < L1 := by
    obtain ⟨M, hM⟩ := hy_bdd 1 one_pos
    refine (half_pos (Real.exp_pos (-M))).trans_le (ge_of_tendsto hL1_n ?_)
    filter_upwards [hy_ineq 1 one_pos (Real.exp (-M) / 2) (half_pos (Real.exp_pos (-M))),
      eventually_map.mp hM] with n hineq hMn
    linarith [Real.exp_le_exp.mpr (neg_le_neg hMn)]
  have hprod_lim : Tendsto (fun t : ℕ ↦ Cplus t * etaZtLimit P Y lo α (Θt t) y) atTop
      (𝓝 (-Real.log L1)) := by
    simpa only [Function.comp_def, Real.one_rpow, neg_one_mul, Real.log_exp, neg_mul, neg_neg,
      one_mul] using ((Real.continuousAt_log hL1_pos.ne').tendsto.comp hL1_t).neg
  have heta_t_lim : Tendsto (fun t : ℕ ↦ etaZtLimit P Y lo α (Θt t) y) atTop
      (𝓝 (-Real.log L1)) := by
    have hdiv := hprod_lim.div h.tendsto_Cplus one_ne_zero; rw [div_one] at hdiv
    exact hdiv.congr fun t ↦ mul_div_cancel_left₀ _ (h.pos_Cplus t).ne'
  have heta_lim : Tendsto (fun t : ℕ ↦ etaZtLimit P Y lo α (Θt t) y) atTop
      (𝓝 (etaLimit P Y lo α Θt y)) := by
    rw [etaLimit_def, heta_t_lim.limUnder_eq]; exact heta_t_lim
  refine ⟨fun t K ↦ (hy_t t).1 K, fun t ↦ (hy_t t).2.2.1, heta_lim,
    ge_of_tendsto' heta_lim fun t ↦ (hy_t t).2.2.2.1, fun x hx ↦ ?_⟩
  obtain ⟨Lx, hLx_t, hLx_n⟩ := hconv x hx
  have h2 : Tendsto (fun t : ℕ ↦ Real.exp (-(x ^ (-α)) * Cplus t *
      etaZtLimit P Y lo α (Θt t) y)) atTop
      (𝓝 (Real.exp (-(x ^ (-α)) * etaLimit P Y lo α Θt y))) := by
    simpa only [Function.comp_def, mul_one] using Real.continuous_exp.continuousAt.tendsto.comp
      ((h.tendsto_Cplus.const_mul (-(x ^ (-α)))).mul heta_lim)
  rwa [tendsto_nhds_unique hLx_t h2] at hLx_n

lemma etaLimit_nonneg_ae : ∀ᵐ y ∂(fieldLaw P Y), 0 ≤ etaLimit P Y lo α Θt y :=
  (thm_maxTail h hgeom hlo ha).mono fun _ hy ↦ hy.2.2.2.1
lemma aestronglyMeasurable_etaLimit :
    AEStronglyMeasurable (etaLimit P Y lo α Θt) (fieldLaw P Y) :=
  aestronglyMeasurable_of_tendsto_ae atTop
    (fun t ↦ aestronglyMeasurable_etaZtLimit h hgeom hlo ha t)
    ((thm_maxTail h hgeom hlo ha).mono fun _ hy ↦ hy.2.2.1)

/-- Logarithmic form of Theorem 1: `-(x ^ α) * log P(M_{yZ}(D_n) ≤ a_n x) → η(y)`. -/
theorem thm_maxTail_neg_log :
    ∀ᵐ y ∂(fieldLaw P Y), ∀ x > 0,
      Tendsto (fun n : ℕ ↦ -(x ^ α) *
        Real.log (P.real (fieldMaxLe (fun v ω ↦ y v * Z v ω) (D n) (a n * x))))
        atTop (𝓝 (etaLimit P Y lo α Θt y)) :=
  (thm_maxTail h hgeom hlo ha).mono fun y hy x hx ↦ by
    have hlim := ((Real.continuousAt_log (Real.exp_pos _).ne').tendsto.comp
      (hy.2.2.2.2 x hx)).const_mul (-(x ^ α))
    rw [Real.log_exp] at hlim
    have heq : -(x ^ α) * (-(x ^ (-α)) * etaLimit P Y lo α Θt y) = etaLimit P Y lo α Θt y := by
      rw [show -(x ^ α) * (-(x ^ (-α)) * etaLimit P Y lo α Θt y) =
        (x ^ α * x ^ (-α)) * etaLimit P Y lo α Θt y by ring,
        ← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero, one_mul]
    simpa only [Function.comp_def, heq] using hlim
/-- Unconditional limit of `P(max_{v ∈ D_n} Y_v Z_v ≤ a_n x)` obtained by dominated convergence
from Theorem 1 and the Fubini representation. -/
theorem thm_maxTail_unconditional {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ ↦ P.real (fieldMaxLe (fun v ω ↦ Y v ω * Z v ω) (D n) (a n * x))) atTop
      (𝓝 (∫ y, Real.exp (-(x ^ (-α)) * etaLimit P Y lo α Θt y) ∂(fieldLaw P Y))) :=
  let _ := h.stationary_Y.isProbabilityMeasure_fieldLaw
  (tendsto_integral_of_dominated_convergence (μ := fieldLaw P Y) (fun _ ↦ (1 : ℝ))
    (fun n ↦ (measurable_measureReal_fieldMaxLe h.stationary_Z (D n)
      (a n * x)).aestronglyMeasurable) (integrable_const 1)
    (fun _ ↦ Eventually.of_forall fun _ ↦
      (Real.norm_of_nonneg measureReal_nonneg).trans_le (measureReal_le_one _))
    ((thm_maxTail h hgeom hlo ha).mono fun _ hy ↦ hy.2.2.2.2 x hx)).congr fun n ↦
    (measureReal_fieldMaxLe_eq_integral h.stationary_Y h.stationary_Z h.indepFun_Y_Z
      (D n) (a n * x)).symm

/-! ### 5. Corollaries 1–4 (`cor_maxTail2`, `cor_maxTailErgodic`, `cor_mDependence`,
`cor_ZisStrongMixing`) -/

/-- Scaled form of Section 3, Corollary 1 for all `x > 0`. -/
theorem cor_maxTail2_scaled :
    ∀ᵐ y ∂(fieldLaw P Y), ∀ x > 0,
      Tendsto (fun n : ℕ ↦ ∑ z ∈ innerBoxIndices (t_seq n) (x_seq n) (D n),
        P.real (fieldMaxGt (fun v ω ↦ y v * Z v ω) (gridBox (t_seq n) (x_seq n) z) (a n * x)))
        atTop (𝓝 (x ^ (-α) * etaLimit P Y lo α Θt y)) ∧
      Tendsto (fun n : ℕ ↦ ∑ z ∈ outerBoxIndices (t_seq n) (x_seq n) (D n),
        P.real (fieldMaxGt (fun v ω ↦ y v * Z v ω) (gridBox (t_seq n) (x_seq n) z) (a n * x)))
        atTop (𝓝 (x ^ (-α) * etaLimit P Y lo α Θt y)) ∧
      Tendsto (fun n : ℕ ↦ ∑ v ∈ D n,
        P.real {ω | (∀ u ∈ futureBox lo (t_seq n) v, y u * Z u ω ≤ a n * x) ∧
          a n * x < y v * Z v ω})
        atTop (𝓝 (x ^ (-α) * etaLimit P Y lo α Θt y)) := by
  filter_upwards [thm_maxTail h hgeom hlo ha, lem_maxVsJkasse_eq_Z h hgeom ha,
    lem_maxVsJkasse_eq_outer_Z h hgeom ha, lem_JsetAndAset_exp_Z h hgeom ha]
    with y hy hinner houter hA x hx
  have hp : Tendsto (fun n ↦ P.real (fieldMaxLe (fun v ω ↦ y v * Z v ω) (D n) (a n * x))) atTop
      (𝓝 (Real.exp (-(x ^ (-α)) * etaLimit P Y lo α Θt y))) := hy.2.2.2.2 x hx
  have hp' : Tendsto (fun n ↦ P.real (fieldMaxLe (fun v ω ↦ y v * Z v ω) (D n) (a n * x))) atTop
      (𝓝 (Real.exp (-(x ^ (-α) * etaLimit P Y lo α Θt y)))) := by simpa only [neg_mul] using hp
  exact ⟨neg_log_tendsto_of_exp_sub hp' (hinner x hx),
    neg_log_tendsto_of_exp_sub hp' (houter x hx), neg_log_tendsto_of_exp_sub hp' (hA x hx)⟩
/-- Section 3, Corollary 1: the three equivalent limit characterizations
of `\eta((y_v))`. -/
theorem cor_maxTail2 :
    ∀ᵐ y ∂(fieldLaw P Y),
      Tendsto (fun n : ℕ ↦ ∑ z ∈ innerBoxIndices (t_seq n) (x_seq n) (D n),
        P.real (fieldMaxGt (fun v ω ↦ y v * Z v ω) (gridBox (t_seq n) (x_seq n) z) (a n)))
        atTop (𝓝 (etaLimit P Y lo α Θt y)) ∧
      Tendsto (fun n : ℕ ↦ ∑ z ∈ outerBoxIndices (t_seq n) (x_seq n) (D n),
        P.real (fieldMaxGt (fun v ω ↦ y v * Z v ω) (gridBox (t_seq n) (x_seq n) z) (a n)))
        atTop (𝓝 (etaLimit P Y lo α Θt y)) ∧
      Tendsto (fun n : ℕ ↦ ∑ v ∈ D n,
        P.real {ω | (∀ u ∈ futureBox lo (t_seq n) v, y u * Z u ω ≤ a n) ∧
          a n < y v * Z v ω})
        atTop (𝓝 (etaLimit P Y lo α Θt y)) :=
  (cor_maxTail2_scaled h hgeom hlo ha).mono fun _ hy ↦ by
    simpa only [mul_one, Real.one_rpow, one_mul] using hy 1 one_pos

omit hlo in
/-- Section 3, Eq. `\label{eq:tailofY0Z0}`: marginal Breiman tail asymptotics
`|D_n| P(Y_0 Z_0 > a_n x) → x ^ (-α) * breimanMomentScale P Y α p`. -/
theorem lem_tailOfY0Z0 {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ ↦ ((D n).card : ℝ) * P.real {ω | a n * x < Y 0 ω * Z 0 ω}) atTop
      (𝓝 (x ^ (-α) * breimanMomentScale P Y α p)) :=
  let ⟨_, hαγ, hYγ⟩ := h.exists_moment_Y
  tendsto_norming_mul_tail_of_breiman h.indepFun_Y0_Z0 (h.stationary_Y.aemeasurable 0)
    (h.stationary_Z.aemeasurable 0) h.pos_alpha hαγ hYγ h.isRegularlyVarying_rightTail_Z
    h.tailBalance_Z.mem_Ioc h.tailBalance_Z.tendsto hgeom.tendsto_card_atTop ha hx

omit [NeZero d] hgeom hlo ha in
private lemma measureReal_mul_YZ_eq_zero (v : Fin d → ℤ) (r : ℝ) :
    P.real {ω | r < Y v ω * Z v ω} = P.real {ω | r < Y 0 ω * Z 0 ω} := by
  have hYv := h.stationary_Y.aemeasurable v; have hZv := h.stationary_Z.aemeasurable v
  have hY0 := h.stationary_Y.aemeasurable 0; have hZ0 := h.stationary_Z.aemeasurable 0
  have hind : IndepFun (Y v) (Z v) P := by
    have h0 := h.indepFun_Y_Z.comp (measurable_pi_apply v) (measurable_pi_apply v)
    rwa [show (fun f : (Fin d → ℤ) → ℝ ↦ f v) ∘ fieldMap Y = Y v from
        funext fun ω ↦ fieldMap_apply Y ω v,
      show (fun f : (Fin d → ℤ) → ℝ ↦ f v) ∘ fieldMap Z = Z v from
        funext fun ω ↦ fieldMap_apply Z ω v] at h0
  have hid : IdentDistrib (fun ω ↦ (Y v ω, Z v ω)) (fun ω ↦ (Y 0 ω, Z 0 ω)) P P :=
    ⟨hYv.prodMk hZv, hY0.prodMk hZ0, by
      rw [hind.map_prod_eq_prod_map_map hYv hZv, h.indepFun_Y0_Z0.map_prod_eq_prod_map_map hY0 hZ0,
        (h.stationary_Y.identDistrib_zero v).map_eq, (h.stationary_Z.identDistrib_zero v).map_eq]⟩
  exact congrArg ENNReal.toReal (hid.measure_mem_eq
    (measurableSet_Ioi.preimage (measurable_fst.mul measurable_snd)))

/-- Section 3, Corollary 2: when `Y` is ergodic, `\eta^{t,K,m}` and
`\eta` reduce a.e. to constants, `0 ≤ \eta ≤ breimanMomentScale`, `0 ≤ \theta ≤ 1`, and the
unconditional maximum converges to `exp(-x^(-α) · breimanMomentScale · θ)`. -/
theorem cor_maxTailErgodic (herg : IsErgodicField P Y) :
    (∀ t K m : ℕ, etaTruncField P Y lo K m α (Θt t m) =ᵐ[fieldLaw P Y]
      fun _ ↦ etaTruncErgodicConst P Y lo K m α (Θt t m)) ∧
    (∀ t K : ℕ, Tendsto (fun m : ℕ ↦ etaTruncErgodicConst P Y lo K m α (Θt t m)) atTop
      (𝓝 (etaTruncMErgodicConst P Y lo K α (Θt t)))) ∧
    (∀ t : ℕ, Tendsto (fun K : ℕ ↦ etaTruncMErgodicConst P Y lo K α (Θt t)) atTop
      (𝓝 (etaZtErgodicConst P Y lo α (Θt t)))) ∧
    Tendsto (fun t : ℕ ↦ etaZtErgodicConst P Y lo α (Θt t)) atTop
      (𝓝 (etaErgodicConst P Y lo α Θt)) ∧
    (etaLimit P Y lo α Θt =ᵐ[fieldLaw P Y] fun _ ↦ etaErgodicConst P Y lo α Θt) ∧
    0 ≤ etaErgodicConst P Y lo α Θt ∧
    etaErgodicConst P Y lo α Θt ≤ breimanMomentScale P Y α p ∧
    extremalIndex P Y lo α p Θt ∈ Set.Icc (0 : ℝ) 1 ∧
    (∀ x > 0, Tendsto (fun n : ℕ ↦
      P.real (fieldMaxLe (fun v ω ↦ Y v ω * Z v ω) (D n) (a n * x))) atTop
      (𝓝 (Real.exp (-(x ^ (-α)) * etaErgodicConst P Y lo α Θt)))) ∧
    (∀ x > 0, Tendsto (fun n : ℕ ↦
      P.real (fieldMaxLe (fun v ω ↦ Y v ω * Z v ω) (D n) (a n * x))) atTop
      (𝓝 (Real.exp (-(x ^ (-α)) * breimanMomentScale P Y α p *
        extremalIndex P Y lo α p Θt)))) := by
  let _ := h.stationary_Y.isProbabilityMeasure_fieldLaw; obtain ⟨γ, hαγ, hYγ⟩ := h.exists_moment_Y
  have h1 (t K m : ℕ) : etaTruncField P Y lo K m α (Θt t m) =ᵐ[fieldLaw P Y]
      fun _ ↦ etaTruncErgodicConst P Y lo K m α (Θt t m) := by
    let _ := (isRegularlyVaryingField_iff.mp (h.regularlyVarying_Zt t) m).isProbabilityMeasure
    exact etaTruncField_ergodic_ae_eq h.stationary_Y herg lo K m h.pos_alpha hαγ hYγ (Θm := Θt t m)
  have h2 : ∀ᵐ y ∂(fieldLaw P Y),
      (∀ t K : ℕ, etaTruncMLimit P Y lo K α (Θt t) y = etaTruncMErgodicConst P Y lo K α (Θt t) ∧
        Tendsto (fun m : ℕ ↦ etaTruncErgodicConst P Y lo K m α (Θt t m)) atTop
          (𝓝 (etaTruncMErgodicConst P Y lo K α (Θt t)))) ∧
      (∀ t : ℕ, etaZtLimit P Y lo α (Θt t) y = etaZtErgodicConst P Y lo α (Θt t) ∧
        Tendsto (fun K : ℕ ↦ etaTruncMErgodicConst P Y lo K α (Θt t)) atTop
          (𝓝 (etaZtErgodicConst P Y lo α (Θt t)))) ∧
      etaLimit P Y lo α Θt y = etaErgodicConst P Y lo α Θt ∧
      Tendsto (fun t : ℕ ↦ etaZtErgodicConst P Y lo α (Θt t)) atTop
        (𝓝 (etaErgodicConst P Y lo α Θt)) ∧ 0 ≤ etaErgodicConst P Y lo α Θt := by
    filter_upwards [thm_maxTail h hgeom hlo ha,
      ae_all_iff.mpr fun t ↦ ae_all_iff.mpr fun K ↦ ae_all_iff.mpr fun m ↦ h1 t K m] with y hy heq
    have hm_eq (t K : ℕ) :=
      let hlim := (hy.1 t K).congr fun m ↦ heq t K m
      have hval : etaTruncMErgodicConst P Y lo K α (Θt t) = etaTruncMLimit P Y lo K α (Θt t) y :=
        by rw [etaTruncMErgodicConst_def]; exact hlim.limUnder_eq
      And.intro hval.symm (hval ▸ hlim)
    have hK_eq (t : ℕ) :=
      let hlim := (hy.2.1 t).congr fun K ↦ (hm_eq t K).1
      have hval : etaZtErgodicConst P Y lo α (Θt t) = etaZtLimit P Y lo α (Θt t) y :=
        by rw [etaZtErgodicConst_def]; exact hlim.limUnder_eq
      And.intro hval.symm (hval ▸ hlim)
    have ht_lim := hy.2.2.1.congr fun t ↦ (hK_eq t).1
    have ht_val : etaErgodicConst P Y lo α Θt = etaLimit P Y lo α Θt y := by
      rw [etaErgodicConst_def]; exact ht_lim.limUnder_eq
    exact ⟨hm_eq, hK_eq, ht_val.symm, ht_val ▸ ht_lim, ht_val ▸ hy.2.2.2.1⟩
  obtain ⟨y₀, hy₀⟩ := h2.exists
  have heta_ae : etaLimit P Y lo α Θt =ᵐ[fieldLaw P Y] fun _ ↦ etaErgodicConst P Y lo α Θt :=
    h2.mono fun _ hy ↦ hy.2.2.1
  have huncond (x : ℝ) (hx : 0 < x) :
      Tendsto (fun n : ℕ ↦ P.real (fieldMaxLe (fun v ω ↦ Y v ω * Z v ω) (D n) (a n * x))) atTop
        (𝓝 (Real.exp (-(x ^ (-α)) * etaErgodicConst P Y lo α Θt))) := by
    have hlim := thm_maxTail_unconditional h hgeom hlo ha hx
    rw [integral_congr_ae (heta_ae.mono fun _ hy ↦ by rw [hy]), integral_const] at hlim
    simpa using hlim
  have heta_le_B : etaErgodicConst P Y lo α Θt ≤ breimanMomentScale P Y α p := by
    set c := etaErgodicConst P Y lo α Θt
    have hineq (x : ℝ) (hx : 0 < x) :
        1 - Real.exp (-(x ^ (-α)) * c) ≤ x ^ (-α) * breimanMomentScale P Y α p := by
      refine le_of_tendsto_of_tendsto ((tendsto_const_nhds (x := (1 : ℝ))).sub (huncond x hx))
        (lem_tailOfY0Z0 h hgeom ha hx) (Eventually.of_forall fun n ↦ ?_)
      dsimp only
      have hcompl : 1 - P.real (fieldMaxLe (fun v ω ↦ Y v ω * Z v ω) (D n) (a n * x)) =
          P.real (fieldMaxGt (fun v ω ↦ Y v ω * Z v ω) (D n) (a n * x)) := by
        rw [← compl_fieldMaxGt, measureReal_compl₀]
        · simp
        · rw [show fieldMaxGt (fun v ω ↦ Y v ω * Z v ω) (D n) (a n * x) =
              ⋃ v ∈ D n, {ω | a n * x < Y v ω * Z v ω} by ext; simp [fieldMaxGt_def]]
          exact Finset.nullMeasurableSet_biUnion (D n) fun v _ ↦ nullMeasurableSet_lt
            aemeasurable_const ((h.stationary_Y.aemeasurable v).mul (h.stationary_Z.aemeasurable v))
      rw [hcompl]; refine (measureReal_fieldMaxGt_le P _ _ _).trans_eq ?_
      simp_rw [measureReal_mul_YZ_eq_zero h _ (a n * x), Finset.sum_const, nsmul_eq_mul]
    have hα := h.pos_alpha
    have hu_seq (k : ℕ) :
        1 - Real.exp (-c * ((k : ℝ) + 1)⁻¹) ≤ ((k : ℝ) + 1)⁻¹ * breimanMomentScale P Y α p := by
      have hpow : (((k : ℝ) + 1) ^ (1 / α)) ^ (-α) = ((k : ℝ) + 1)⁻¹ := by
        rw [← Real.rpow_mul (by positivity), show 1 / α * -α = -1 by field_simp, Real.rpow_neg_one]
      have := hineq (((k : ℝ) + 1) ^ (1 / α)) (Real.rpow_pos_of_pos (by positivity) _)
      rwa [hpow, show -(((k : ℝ) + 1)⁻¹) * c = -c * ((k : ℝ) + 1)⁻¹ by ring] at this
    have hderiv : Tendsto (fun k : ℕ ↦ (1 - Real.exp (-c * ((k : ℝ) + 1)⁻¹)) / ((k : ℝ) + 1)⁻¹)
        atTop (𝓝 c) := by
      have h1 : HasDerivAt (fun u : ℝ ↦ (-c) * u) (-c) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-c)
      have hd : HasDerivAt (fun u : ℝ ↦ Real.exp ((-c) * u)) (-c) 0 := by
        simpa only [Function.comp_def, mul_zero, Real.exp_zero, one_mul] using
          (Real.hasDerivAt_exp _).comp 0 h1
      have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
          (Eventually.of_forall fun _ ↦ Set.mem_Ioi.mpr (by positivity))
      simpa only [neg_neg] using (hd.tendsto_slope_zero_right.comp hinv).neg.congr fun k ↦ by
        simp only [Function.comp_def, smul_eq_mul, zero_add, mul_zero, Real.exp_zero,
          div_eq_inv_mul]
        ring
    exact le_of_tendsto hderiv (Eventually.of_forall fun k ↦
      (div_le_iff₀ (by positivity : (0 : ℝ) < ((k : ℝ) + 1)⁻¹)).mpr (by linarith [hu_seq k]))
  have hB_nn : 0 ≤ breimanMomentScale P Y α p := hy₀.2.2.2.2.trans heta_le_B
  have hθ_mem : extremalIndex P Y lo α p Θt ∈ Set.Icc (0 : ℝ) 1 := by
    rw [extremalIndex_def]; refine ⟨div_nonneg hy₀.2.2.2.2 hB_nn, ?_⟩
    rcases hB_nn.eq_or_lt with hB0 | hB_pos
    exacts [by rw [← hB0, div_zero]; exact zero_le_one, (div_le_one hB_pos).mpr heta_le_B]
  have hmul_θ : breimanMomentScale P Y α p * extremalIndex P Y lo α p Θt =
      etaErgodicConst P Y lo α Θt := by
    rw [extremalIndex_def]; rcases hB_nn.eq_or_lt with hB0 | hB_pos
    exacts [by rw [← hB0, le_antisymm (heta_le_B.trans_eq hB0.symm) hy₀.2.2.2.2, zero_mul],
      mul_div_cancel₀ _ hB_pos.ne']
  exact ⟨h1, fun t K ↦ (hy₀.1 t K).2, fun t ↦ (hy₀.2.1 t).2, hy₀.2.2.2.1, heta_ae, hy₀.2.2.2.2,
    heta_le_B, hθ_mem, huncond, fun x hx ↦ by simpa only [mul_assoc, hmul_θ] using huncond x hx⟩

omit hlo in
private lemma lem_futureBox_sum_uniform_tendsto_zero_Zt (t : ℕ) :
    ∀ᵐ y ∂(fieldLaw P Y), ∀ x > 0, ∀ ε > 0, ∀ᶠ n in atTop, ∀ v ∈ D n,
      ∑ u ∈ futureBox lo (t_seq n) v, P.real {ω | a n * x < y u * Zt t u ω} < ε := by
  obtain ⟨Benc, Cenc, _, hBenc_avg, hBenc_card, hBenc_sub⟩ := exists_enclosing_averagingBox hgeom
  have ht_pos := (isBoxApproxGeometry_iff.mp hgeom).2.1
  have htD0 := (isBoxApproxGeometry_iff.mp hgeom).2.2.2.2.1
  refine (ae_tailMom_sum_bound_Zt h hgeom ha t hBenc_avg hBenc_card).mono fun y hy x hx ε hε ↦ ?_
  obtain ⟨b₀, hb₀⟩ := hy x hx (ε / 2) (half_pos hε)
  let b : ℕ := max b₀ 1; have hb_pos : (0 : ℝ) < b := by positivity
  obtain ⟨M, hM⟩ := (h.tendsto_norming_abs_Zt hgeom ha t (div_pos hx hb_pos)).isBoundedUnder_le
  have hA_lim : Tendsto (fun n ↦ (3 : ℝ) ^ d *
      ((coordProdNat (t_seq n) : ℝ) / ((D n).card : ℝ)) * max M 0) atTop (𝓝 0) := by
    simpa using (htD0.const_mul ((3 : ℝ) ^ d)).mul_const (max M 0)
  filter_upwards [hgeom.tendsto_card_atTop.eventually_gt_atTop 0, eventually_map.mp hM,
    hA_lim.eventually (Iio_mem_nhds (half_pos hε)), hBenc_sub, hb₀ b (le_max_left _ _)]
    with n hD_pos hMn hA hsubB hB v hvD
  let z := gridBoxIndex (t_seq n) (x_seq n) v
  have hvz : v ∈ gridBox (t_seq n) (x_seq n) z :=
    (mem_gridBox_iff_eq_gridBoxIndex (ht_pos n)).mpr rfl
  have hzQ : z ∈ outerBoxIndices (t_seq n) (x_seq n) (D n) :=
    mem_outerBoxIndices_iff.mpr ⟨v, Finset.mem_inter.mpr ⟨hvz, hvD⟩⟩
  have hfut_sub : futureBox lo (t_seq n) v ⊆ Benc n := fun _ hu ↦
    (Finset.mem_union.mp (mem_gridBox_or_neighborBoxUnion_of_norm_le (ht_pos n) hvz
      (mem_futureBox_iff.mp hu).1)).elim (fun h1 ↦ (hsubB z hzQ).1 h1) (fun h2 ↦ (hsubB z hzQ).2 h2)
  have hcard_fut : ((futureBox lo (t_seq n) v).card : ℝ) ≤
      (3 : ℝ) ^ d * coordProdNat (t_seq n) := by
    exact_mod_cast (futureBox_def .. ▸ (Finset.card_filter_le _ _).trans <| by
      rw [Pi.card_Icc, coordProdNat_def, show (3 : ℕ) ^ d = ∏ _ : Fin d, 3 by simp,
        ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod fun l _ ↦ by rw [Int.card_Icc]; have := ht_pos n l; omega)
  have hsplit : ∑ u ∈ futureBox lo (t_seq n) v, P.real {ω | a n * x < y u * Zt t u ω} =
      (∑ u ∈ futureBox lo (t_seq n) v, if |y u| ≤ (b : ℝ) then
        P.real {ω | a n * x < y u * Zt t u ω} else 0) +
      (∑ u ∈ futureBox lo (t_seq n) v, if (b : ℝ) < |y u| then
        P.real {ω | a n * x < y u * Zt t u ω} else 0) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun u _ ↦ by
      by_cases hle : |y u| ≤ (b : ℝ) <;> simp [hle, not_lt.mpr, not_le.mp]
  have hp1 : (∑ u ∈ futureBox lo (t_seq n) v, if |y u| ≤ (b : ℝ) then
      P.real {ω | a n * x < y u * Zt t u ω} else 0) < ε / 2 := by
    have hle1 : (∑ u ∈ futureBox lo (t_seq n) v, if |y u| ≤ (b : ℝ) then
        P.real {ω | a n * x < y u * Zt t u ω} else 0) ≤
        ((futureBox lo (t_seq n) v).card : ℝ) * P.real {ω | a n * (x / b) < |Zt t 0 ω|} := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]; refine Finset.sum_le_sum fun u _ ↦ ?_
      split_ifs with hub
      · rw [← (h.stationary_Zt t).measureReal_abs_gt_eq u (a n * (x / b))]
        refine measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _)
        rw [Set.mem_ofPred_eq] at hω ⊢; rw [← mul_div_assoc, div_lt_iff₀ hb_pos]
        have h1 : a n * x < |y u| * |Zt t u ω| := by
          rw [← abs_mul]; exact lt_of_lt_of_le hω (le_abs_self _)
        linarith [mul_le_mul_of_nonneg_right hub (abs_nonneg (Zt t u ω))]
      · exact measureReal_nonneg
    have hle2 : ((futureBox lo (t_seq n) v).card : ℝ) * P.real {ω | a n * (x / b) < |Zt t 0 ω|} ≤
        (3 : ℝ) ^ d * ((coordProdNat (t_seq n) : ℝ) / ((D n).card : ℝ)) * max M 0 := by
      refine (mul_le_mul_of_nonneg_right hcard_fut measureReal_nonneg).trans ?_
      rw [show ((3 : ℝ) ^ d * coordProdNat (t_seq n)) * P.real {ω | a n * (x / b) < |Zt t 0 ω|} =
        (3 : ℝ) ^ d * ((coordProdNat (t_seq n) : ℝ) / ((D n).card : ℝ)) *
          (((D n).card : ℝ) * P.real {ω | a n * (x / b) < |Zt t 0 ω|}) by field_simp [hD_pos.ne']]
      gcongr; exact hMn.trans (le_max_left M 0)
    exact (hle1.trans hle2).trans_lt hA
  have hp2 : (∑ u ∈ futureBox lo (t_seq n) v, if (b : ℝ) < |y u| then
      P.real {ω | a n * x < y u * Zt t u ω} else 0) < ε / 2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hfut_sub
      (f := fun u ↦ if (b : ℝ) < |y u| then P.real {ω | a n * x < y u * Zt t u ω} else 0)
      fun _ _ _ ↦ by split_ifs <;> [exact measureReal_nonneg; exact le_rfl]).trans_lt hB
  linarith

/-- Section 3, Corollary 3: when each approximating field `Z^t` is
`m_t`-dependent, the `K`-truncation can be dropped and `\eta(y) = \lim_t \lim_m \eta^{t,m}(y)`. -/
theorem cor_mDependence (hmdep : ∀ t : ℕ, ∃ m_t : ℕ, IsMDependentField P (Zt t) m_t) :
    ∀ᵐ y ∂(fieldLaw P Y),
      (∀ t : ℕ, Tendsto (fun m : ℕ ↦ etaField P Y lo m α (Θt t m) y) atTop
        (𝓝 (etaMDepMLimit P Y lo α (Θt t) y))) ∧
      Tendsto (fun t : ℕ ↦ etaMDepMLimit P Y lo α (Θt t) y) atTop
        (𝓝 (etaMDepLimit P Y lo α Θt y)) ∧
      etaMDepLimit P Y lo α Θt y = etaLimit P Y lo α Θt y ∧
      0 ≤ etaMDepLimit P Y lo α Θt y ∧
      ∀ x > 0,
        Tendsto (fun n : ℕ ↦ P.real (fieldMaxLe (fun v ω ↦ y v * Z v ω) (D n) (a n * x))) atTop
          (𝓝 (Real.exp (-(x ^ (-α)) * etaMDepLimit P Y lo α Θt y))) := by
  obtain ⟨γ, hαγ, hYγ⟩ := h.exists_moment_Y; obtain ⟨ha_top, ha_x⟩ := h.tendsto_normingSeq hgeom ha
  have ht_top := (isBoxApproxGeometry_iff.mp hgeom).2.2.2.1; choose m_t hm_t using hmdep
  have hsingle_t (t : ℕ) : ∀ᵐ y ∂(fieldLaw P Y),
      Tendsto (fun m : ℕ ↦ etaField P Y lo m α (Θt t m) y) atTop
        (𝓝 (etaMDepMLimit P Y lo α (Θt t) y)) ∧
      etaMDepMLimit P Y lo α (Θt t) y = etaZtLimit P Y lo α (Θt t) y := by
    have hCp := h.pos_Cplus t
    have hsum_bdd := lem_enclosingBox_sum_bounded (C := 1) zero_lt_one
      hgeom.isPointwiseAveragingSetSeq (fun n ↦ by rw [one_mul]) h.stationary_Y hYγ
      (h.stationary_Zt t) (lem_ratioBound_Zt_at h hαγ t) ha_top ha_x
    filter_upwards [ae_all_iff.mpr fun m ↦ tendsto_sum_futureLocalBox_Zt h hgeom hlo ha t m,
      ae_all_iff.mpr fun m ↦ etaField_nonneg_ae h.stationary_Y lo m (h.spectral_zero_pos t m),
      lem_futureBox_sum_uniform_tendsto_zero_Zt h hgeom ha t, hsum_bdd,
      lem_JsetAndAset_exp_Zt h hgeom ha t, lem_maxTailZt h hgeom hlo ha t]
      with y hy_lim hy_nn hy_unif hy_bdd hy_jset hy_max
    have hanti : Antitone (fun m : ℕ ↦ etaField P Y lo m α (Θt t m) y) :=
      antitone_of_tendsto_futureLocalBox hCp fun m ↦ by
        simpa only [Real.one_rpow, one_mul] using hy_lim m 1 one_pos
    have hm_iInf := tendsto_atTop_ciInf hanti ⟨0, by rintro _ ⟨m, rfl⟩; exact hy_nn m⟩
    have hm_lim : Tendsto (fun m : ℕ ↦ etaField P Y lo m α (Θt t m) y) atTop
        (𝓝 (etaMDepMLimit P Y lo α (Θt t) y)) := by
      rw [etaMDepMLimit_def, hm_iInf.limUnder_eq]; exact hm_iInf
    have herr_zero (m : ℕ) (hm : m_t t ≤ m) :
        Tendsto (fun n : ℕ ↦ ∑ v ∈ D n, P.real (fieldMaxGt (fun u ω ↦ y u * Zt t u ω)
            (futureBox lo (t_seq n) v \ futureLocalBox lo m v) (a n * 1) ∩
            {ω | a n * 1 < y v * Zt t v ω})) atTop (𝓝 0) := by
      obtain ⟨M, hM⟩ := hy_bdd 1 one_pos; let B : ℝ := max M 0 + 1
      have hB_pos : 0 < B := by dsimp [B]; linarith [le_max_right M 0]
      rw [Metric.tendsto_nhds]; intro ε hε
      filter_upwards [hy_unif 1 one_pos (ε / B) (div_pos hε hB_pos), eventually_map.mp hM]
        with n hunif_n hMn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)]
      have hterm_indep (v : Fin d → ℤ) :
          P.real (fieldMaxGt (fun u ω ↦ y u * Zt t u ω)
              (futureBox lo (t_seq n) v \ futureLocalBox lo m v) (a n * 1) ∩
              {ω | a n * 1 < y v * Zt t v ω}) =
          P.real (fieldMaxGt (fun u ω ↦ y u * Zt t u ω)
              (futureBox lo (t_seq n) v \ futureLocalBox lo m v) (a n * 1)) *
            P.real {ω | a n * 1 < y v * Zt t v ω} := by
        let A := futureBox lo (t_seq n) v \ futureLocalBox lo m v
        have hsep : AreCoordSeparated (fun _ ↦ (m_t t : ℝ)) (A : Set (Fin d → ℤ)) {v} := by
          rw [areCoordSeparated_iff]; intro u hu w hw; rw [Set.mem_singleton_iff.mp hw]
          rcases Finset.mem_sdiff.mp hu with ⟨huF, huL⟩
          have huC : ¬∀ l, |u l - v l| ≤ (m : ℤ) := fun hC ↦ huL
            (mem_futureLocalBox_iff.mpr ⟨mem_latticeCube_iff.mpr hC, (mem_futureBox_iff.mp huF).2⟩)
          push Not at huC; obtain ⟨l, hl⟩ := huC
          refine ⟨l, (Nat.cast_le.mpr hm).trans_lt ?_⟩; rw [abs_sub_comm]; exact_mod_cast hl
        have hind := (isMDependentField_iff.mp (hm_t t)) (A : Set (Fin d → ℤ)) {v} hsep
        have h1m : MeasurableSet[fieldSigma (Zt t) (A : Set (Fin d → ℤ))]
            (fieldMaxGt (fun u ω ↦ y u * Zt t u ω) A (a n * 1)) :=
          measurableSet_fieldSigma_fieldMaxGt (Zt t) y Subset.rfl (a n * 1)
        have h2m : MeasurableSet[fieldSigma (Zt t) {v}] {ω | a n * 1 < y v * Zt t v ω} :=
          measurableSet_Ioi.preimage ((measurable_const_mul (y v)).comp
            (measurable_coord_fieldSigma (Set.mem_singleton v)))
        rw [Measure.real, (Indep_iff _ _ P).mp hind _ _ h1m h2m, ENNReal.toReal_mul]; rfl
      calc _ = ∑ v ∈ D n, P.real (fieldMaxGt (fun u ω ↦ y u * Zt t u ω)
                (futureBox lo (t_seq n) v \ futureLocalBox lo m v) (a n * 1)) *
              P.real {ω | a n * 1 < y v * Zt t v ω} := Finset.sum_congr rfl fun v _ ↦ hterm_indep v
        _ ≤ ∑ v ∈ D n, (ε / B) * P.real {ω | a n * 1 < y v * Zt t v ω} :=
            Finset.sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_right
              (((measureReal_mono (fieldMaxGt_mono Finset.sdiff_subset _)
                  (measure_ne_top P _)).trans (measureReal_fieldMaxGt_le P _ _ _)).trans
                (hunif_n v hv).le) measureReal_nonneg
        _ = (ε / B) * ∑ v ∈ D n, P.real {ω | a n * 1 < y v * Zt t v ω} := by rw [← Finset.mul_sum]
        _ ≤ (ε / B) * max M 0 := mul_le_mul_of_nonneg_left (hMn.trans (le_max_left M 0))
            (div_nonneg hε.le hB_pos.le)
        _ < (ε / B) * B := mul_lt_mul_of_pos_left (by dsimp [B]; linarith) (div_pos hε hB_pos)
        _ = ε := div_mul_cancel₀ ε hB_pos.ne'
    have hA_lim : Tendsto (fun n : ℕ ↦ ∑ v ∈ D n,
        P.real {ω | (∀ u ∈ futureBox lo (t_seq n) v, y u * Zt t u ω ≤ a n * 1) ∧
          a n * 1 < y v * Zt t v ω}) atTop
        (𝓝 (Cplus t * etaMDepMLimit P Y lo α (Θt t) y)) := Metric.tendsto_nhds.mpr fun ε hε ↦ by
      obtain ⟨m, hm_ge, hm_ball⟩ := ((eventually_ge_atTop (m_t t)).and <|
        (hm_lim.const_mul (Cplus t)).eventually (Metric.ball_mem_nhds _ (by linarith : 0 < ε / 3)))
        |>.exists
      rw [Real.dist_eq, abs_lt] at hm_ball
      have hloc_lim := hy_lim m 1 one_pos; rw [Real.one_rpow, one_mul] at hloc_lim
      filter_upwards [eventually_futureLocalBox_subset_futureBox ht_top lo m,
        hloc_lim.eventually (Metric.ball_mem_nhds _ (by linarith : 0 < ε / 3)),
        (herr_zero m hm_ge).eventually (Iio_mem_nhds (by linarith : 0 < ε / 3))]
        with n hsub_n hball_n herr_n
      rw [Real.dist_eq, abs_lt] at hball_n
      have hdiff := sum_futureLocal_sub_future_bounds (P := P)
        (R := fun u ω ↦ y u * Zt t u ω) lo (t_seq n) m (D n) hsub_n (a n * 1)
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hdiff.1, hdiff.2], by linarith [hdiff.1, hdiff.2]⟩
    have hexp_lim : Tendsto (fun n ↦ P.real (fieldMaxLe (fun v ω ↦ y v * Zt t v ω) (D n) (a n * 1)))
        atTop (𝓝 (Real.exp (-(Cplus t * etaMDepMLimit P Y lo α (Θt t) y)))) := by
      simpa only [Function.comp_def, zero_add, sub_add_cancel] using
        (hy_jset 1 one_pos).add (Real.continuous_exp.continuousAt.tendsto.comp hA_lim.neg)
    have hval := Real.exp_injective (tendsto_nhds_unique hexp_lim (by
      simpa only [Real.one_rpow, neg_one_mul, neg_mul] using hy_max.2.2.2.2 1 one_pos))
    exact ⟨hm_lim, mul_left_cancel₀ hCp.ne' (by linarith)⟩
  filter_upwards [ae_all_iff.mpr hsingle_t, thm_maxTail h hgeom hlo ha] with y hy_t hy_main
  have hlim_t := hy_main.2.2.1.congr fun t ↦ (hy_t t).2.symm
  have heq : etaMDepLimit P Y lo α Θt y = etaLimit P Y lo α Θt y := by
    rw [etaMDepLimit_def]; exact hlim_t.limUnder_eq
  exact ⟨fun t ↦ (hy_t t).1, heq ▸ hlim_t, heq, heq ▸ hy_main.2.2.2.1,
    fun x hx ↦ heq ▸ hy_main.2.2.2.2 x hx⟩

/-- Ergodic specialization of Corollary 3. -/
theorem cor_mDependence_ergodic (hmdep : ∀ t : ℕ, ∃ m_t : ℕ, IsMDependentField P (Zt t) m_t)
    (herg : IsErgodicField P Y) :
    (∀ t m : ℕ, etaField P Y lo m α (Θt t m) =ᵐ[fieldLaw P Y]
      fun _ ↦ etaMDepErgodicConst P Y lo m α (Θt t m)) ∧
    Tendsto (fun t : ℕ ↦ limUnder atTop fun m : ℕ ↦ etaMDepErgodicConst P Y lo m α (Θt t m))
      atTop (𝓝 (etaErgodicConst P Y lo α Θt)) := by
  let _ := h.stationary_Y.isProbabilityMeasure_fieldLaw; obtain ⟨γ, hαγ, hYγ⟩ := h.exists_moment_Y
  have h1 (t m : ℕ) : etaField P Y lo m α (Θt t m) =ᵐ[fieldLaw P Y]
      fun _ ↦ etaMDepErgodicConst P Y lo m α (Θt t m) := by
    let _ := (isRegularlyVaryingField_iff.mp (h.regularlyVarying_Zt t) m).isProbabilityMeasure
    exact etaField_ergodic_ae_eq h.stationary_Y herg lo m h.pos_alpha hαγ hYγ (Θm := Θt t m)
  have h2 : ∀ᵐ y ∂(fieldLaw P Y),
      Tendsto (fun t : ℕ ↦ limUnder atTop fun m : ℕ ↦ etaMDepErgodicConst P Y lo m α (Θt t m))
        atTop (𝓝 (etaErgodicConst P Y lo α Θt)) := by
    filter_upwards [cor_mDependence h hgeom hlo ha hmdep,
      (cor_maxTailErgodic h hgeom hlo ha herg).2.2.2.2.1,
      ae_all_iff.mpr fun t ↦ ae_all_iff.mpr fun m ↦ h1 t m] with y hy heta heq
    have hm_eq (t : ℕ) : (limUnder atTop fun m : ℕ ↦ etaMDepErgodicConst P Y lo m α (Θt t m)) =
        etaMDepMLimit P Y lo α (Θt t) y := ((hy.1 t).congr fun m ↦ heq t m).limUnder_eq
    simpa only [hm_eq, hy.2.2.1, heta] using hy.2.1
  exact ⟨h1, h2.exists.choose_spec⟩

end Section5Lemmas

section StrongMixingCorollary
variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d] {P : Measure Ω}
  [IsProbabilityMeasure P] {D : ℕ → Finset (Fin d → ℤ)} {t_seq : ℕ → Fin d → ℕ}
  {x_seq : ℕ → Fin d → ℝ} {lo : LinearOrder (Fin d → ℤ)} {Y Z : (Fin d → ℤ) → Ω → ℝ}
  {α p : ℝ} {Θ : ∀ m : ℕ, Measure (CubeSphere d m)} {a : ℕ → ℝ}
  (hgeom : IsBoxApproxGeometry D t_seq x_seq)
  (hlo : IsTranslationInvariantLinearOrder lo) (hZ_stat : IsStationaryField P Z)
  (hZ_bal : HasTailBalance P (Z 0) p) (hZ_pos : ∀ᶠ x : ℝ in atTop, 0 < P.real {ω | x < Z 0 ω})
  (hZ_rv : IsRegularlyVaryingField P Z α Θ)
  (hZ_mix : ∃ (αMix : (Fin d → ℝ) → ℝ) (γ_mix : ℕ → Fin d → ℝ),
    IsBoxSeparatedStrongMixing P Z αMix ∧ TendstoCoordAtTop γ_mix ∧
    IsLittleOCoord γ_mix (fun n l ↦ (t_seq n l : ℝ)) ∧
    Tendsto (fun n ↦ αMix (γ_mix n) * ((D n).card : ℝ) / (coordProdNat (t_seq n) : ℝ))
      atTop (𝓝 0))
  (hZ_anti : ∃ a₀ : ℕ → ℝ,
    Tendsto (fun n ↦ ((D n).card : ℝ) * P.real {ω | a₀ n < Z 0 ω}) atTop (𝓝 1) ∧
    SatisfiesAntiClustering P Z lo t_seq a₀)
  (hY_stat : IsStationaryField P Y) (hYZ_indep : IndepFun (fieldMap Y) (fieldMap Z) P)
  (hY_mom : ∃ γ > α, Integrable (fun ω ↦ |Y 0 ω| ^ γ) P)
  (ha : Tendsto (fun n ↦ ((D n).card : ℝ) * P.real {ω | a n < Z 0 ω}) atTop (𝓝 1))
include hgeom hlo hZ_stat hZ_bal hZ_pos hZ_rv hZ_mix hZ_anti hY_stat hYZ_indep hY_mom ha

/-- Section 3, Corollary 4: when `(Z_v)` itself is regularly
varying, box-separated strongly mixing, and satisfies anti-clustering, Theorem 1 and Corollary 1
hold with the two-step limit `\eta((y_v)) = \lim_K \lim_m \eta^{K,m}((y_v))`. -/
theorem cor_ZisStrongMixing :
    ∀ᵐ y ∂(fieldLaw P Y),
      (∀ K : ℕ, Tendsto (fun m : ℕ ↦ etaTruncField P Y lo K m α (Θ m) y) atTop
        (𝓝 (etaTruncMLimit P Y lo K α Θ y))) ∧
      Tendsto (fun K : ℕ ↦ etaTruncMLimit P Y lo K α Θ y) atTop
        (𝓝 (etaZtLimit P Y lo α Θ y)) ∧
      0 ≤ etaZtLimit P Y lo α Θ y ∧
      (∀ x > 0, Tendsto (fun n : ℕ ↦
        P.real (fieldMaxLe (fun v ω ↦ y v * Z v ω) (D n) (a n * x))) atTop
        (𝓝 (Real.exp (-(x ^ (-α)) * etaZtLimit P Y lo α Θ y)))) ∧
      Tendsto (fun n : ℕ ↦ ∑ z ∈ innerBoxIndices (t_seq n) (x_seq n) (D n),
        P.real (fieldMaxGt (fun v ω ↦ y v * Z v ω) (gridBox (t_seq n) (x_seq n) z) (a n)))
        atTop (𝓝 (etaZtLimit P Y lo α Θ y)) ∧
      Tendsto (fun n : ℕ ↦ ∑ z ∈ outerBoxIndices (t_seq n) (x_seq n) (D n),
        P.real (fieldMaxGt (fun v ω ↦ y v * Z v ω) (gridBox (t_seq n) (x_seq n) z) (a n)))
        atTop (𝓝 (etaZtLimit P Y lo α Θ y)) ∧
      Tendsto (fun n : ℕ ↦ ∑ v ∈ D n,
        P.real {ω | (∀ u ∈ futureBox lo (t_seq n) v, y u * Z u ω ≤ a n) ∧
          a n < y v * Z v ω})
        atTop (𝓝 (etaZtLimit P Y lo α Θ y)) := by
  have hself := SatisfiesSVFieldAssumptions.of_self hZ_stat hZ_bal hZ_pos hZ_rv hZ_mix hZ_anti
    hY_stat hYZ_indep hY_mom
  have hconst (y : (Fin d → ℤ) → ℝ) :
      etaLimit P Y lo α (fun _ ↦ Θ) y = etaZtLimit P Y lo α Θ y := by
    rw [etaLimit_def]; exact tendsto_const_nhds.limUnder_eq
  filter_upwards [thm_maxTail hself hgeom hlo ha, cor_maxTail2 hself hgeom hlo ha] with y hy hcor
  rw [hconst y] at hy hcor
  exact ⟨hy.1 0, hy.2.1 0, hy.2.2.2.1, hy.2.2.2.2, hcor.1, hcor.2.1, hcor.2.2⟩

/-- Ergodic specialization of Section 3, Corollary 4. -/
theorem cor_ZisStrongMixing_ergodic (herg : IsErgodicField P Y) :
    (∀ K : ℕ, Tendsto (fun m : ℕ ↦ etaTruncErgodicConst P Y lo K m α (Θ m)) atTop
      (𝓝 (etaTruncMErgodicConst P Y lo K α Θ))) ∧
    Tendsto (fun K : ℕ ↦ etaTruncMErgodicConst P Y lo K α Θ) atTop
      (𝓝 (etaZtErgodicConst P Y lo α Θ)) ∧
    0 ≤ etaZtErgodicConst P Y lo α Θ ∧
    ∀ x > 0, Tendsto (fun n : ℕ ↦ P.real (fieldMaxLe (fun v ω ↦ Y v ω * Z v ω) (D n) (a n * x)))
      atTop (𝓝 (Real.exp (-(x ^ (-α)) * etaZtErgodicConst P Y lo α Θ))) := by
  have hself := SatisfiesSVFieldAssumptions.of_self hZ_stat hZ_bal hZ_pos hZ_rv hZ_mix hZ_anti
    hY_stat hYZ_indep hY_mom
  have hconst : etaErgodicConst P Y lo α (fun _ ↦ Θ) = etaZtErgodicConst P Y lo α Θ := by
    rw [etaErgodicConst_def]; exact tendsto_const_nhds.limUnder_eq
  have hcor := cor_maxTailErgodic hself hgeom hlo ha herg
  rw [hconst] at hcor
  exact ⟨hcor.2.1 0, hcor.2.2.1 0, hcor.2.2.2.2.2.1, hcor.2.2.2.2.2.2.2.2.1⟩

end StrongMixingCorollary
end Papers.arxiv_2301_10113
