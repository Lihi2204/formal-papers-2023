module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Pesme, Nicolas Flammarion,
   "Saddle-to-Saddle Dynamics in Diagonal Linear Networks", arXiv:2304.00488 (v1),
   https://arxiv.org/abs/2304.00488. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_00488.Algorithm
public import Papers.arxiv_2304_00488.RescaledConvergence
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Basic.Real.Basic
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Main Convergence Theorems: Uniform Compact Convergence and Hausdorff Graph Convergence

This module completes the formalization of Scott Pesme and Nicolas Flammarion,
*Saddle-to-Saddle Dynamics in Diagonal Linear Networks* (`arXiv:2304.00488v1`) under standard Lean
axioms by deriving the two main convergence results from Theorem 2 (`RescaledConvergence.lean`):

1. **Theorem 1 (`tendstoUniformlyOn_accelBeta`)**: under `GeneralPosition X`, the time-accelerated
   prediction iterates `accelBeta X y α` converge uniformly to the Algorithm 1 piecewise-constant
   limiting process `s2sProcess X y` as `α → 0⁺` on any compact subset `K ⊆ [0, ∞)` disjoint from
   the positive jump times `{t₁, …, t_p}` (with `0 = t₀` allowed in `K`).
2. **Accelerated weight convergence (`accelFlow`, `tendstoUniformlyOn_accelFlow`)**: the
   accelerated gradient-flow weights `w̃_t^α = w_{ln(1/α) * t}^α` converge uniformly on any compact
   subset `K ⊆ [0, ∞) \ {t₁, …, t_p}` to `t ↦ dlnInverseReparam 0 (s2sProcess X y t)`, i.e.,
   `(√|β̃°_t|, sign(β̃°_t) ⊙ √|β̃°_t|)`.
3. **Proposition/Corollary 1 (`hausdorffDist_accelBeta_image`,
   `exists_hausdorffDist_accelBeta_image`)**: for any `T > t_p`, along every extracted rescaled
   subsequence limit `(α ∘ φ, tHat, betaHat)`, the Hausdorff distance between the trajectory graph
   `accelBeta X y (α (φ k)) '' Set.Icc 0 T` and `betaHat '' Set.Ici 0` tends to `0`.
4. **Joint non-vacuity (`example2d_main_theorems_witness`)**: instantiates all hypotheses and
   conclusions jointly on the repaired 2D example `(example2dMatrix, example2dY)` across a
   multi-plateau compact set `K = [0, 5] ∪ [11, 13]` and horizon `T = 50 > 140/3`.

## Source correspondence

- `Sections/main_result_v3.tex`, Theorem 1 (`thm:main_theorem`, lines 11–20) &
  `Appendix/appendix.tex` §E.1 (lines 722–741).
- `Sections/rescaled.tex`, Proposition 1 / Corollary 1 (`cor:graph_convergence`, lines 47–52) &
  `Appendix/appendix.tex` §E.2 (lines 743–765). Note that `Sections/rescaled.tex` writes `α → 0`
  in `cor:graph_convergence` without indexing the subsequence `α_k` along which `betaHat` exists.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset Function Matrix MeasureTheory Metric Set Topology Real
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2304_00488

/-! ### 1. Accelerated Weight Trajectory and Zero-Initialization Inverse Reparameterization -/

/-- Time-accelerated diagonal linear network weights `w̃_t^α = w_{ln(1/α) * t}^α` in
`WeightSpace d` (`Sections/main_result_v3.tex` line 20). -/
@[expose] def accelFlow {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (α t : ℝ) : WeightSpace d :=
  dlnFlow X y α (Real.log (1 / α) * t)

/-- Definitional equality for `accelFlow`. -/
theorem accelFlow_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (α t : ℝ) :
    accelFlow X y α t = dlnFlow X y α (Real.log (1 / α) * t) := rfl

@[simp] theorem accelFlow_zero {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    accelFlow X y α 0 = initWeight d α := by
  rw [accelFlow_def, mul_zero, dlnFlow_zero]

@[simp] theorem betaOfWeight_accelFlow {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (α t : ℝ) :
    betaOfWeight (accelFlow X y α t) = accelBeta X y α t := by
  rw [accelFlow_def, ← dlnBeta_def, ← accelBeta_def]

@[simp] theorem dlnInverseReparam_zero_fst_apply {d : ℕ}
    (β : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    WithLp.fst (dlnInverseReparam (0 : EuclideanSpace ℝ (Fin d)) β) i = √|β i| := by
  change √((0 : ℝ) ^ 2 + √(β i ^ 2 + (0 : ℝ) ^ 4)) = √|β i|
  simp [Real.sqrt_sq_eq_abs]

@[simp] theorem dlnInverseReparam_zero_snd_apply {d : ℕ}
    (β : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    WithLp.snd (dlnInverseReparam (0 : EuclideanSpace ℝ (Fin d)) β) i =
      Real.sign (β i) * √|β i| := by
  change Real.sign (β i) * √(-(0 : ℝ) ^ 2 + √(β i ^ 2 + (0 : ℝ) ^ 4)) =
    Real.sign (β i) * √|β i|
  simp [Real.sqrt_sq_eq_abs]

/-! ### 2. Theorem 1: Uniform Convergence of `accelBeta` and `accelFlow` on Compact Subsets -/

private lemma exists_bad_seq_of_not_tendstoUniformlyOn {E : Type*} [PseudoMetricSpace E]
    {f : ℝ → ℝ → E} {g : ℝ → E} {K : Set ℝ}
    (hnot : ¬ TendstoUniformlyOn f g (𝓝[>] 0) K) :
    ∃ ε > (0 : ℝ), ∃ (α : ℕ → ℝ) (t : ℕ → ℝ),
      (∀ m : ℕ, α m ∈ Set.Ioo 0 (((m : ℝ) + 2)⁻¹)) ∧
      (∀ m : ℕ, t m ∈ K) ∧
      (∀ m : ℕ, ε ≤ dist (f (α m) (t m)) (g (t m))) := by
  rw [Metric.tendstoUniformlyOn_iff] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hbad⟩ := hnot
  have hstep : ∀ m : ℕ, ∃ a t, a ∈ Set.Ioo 0 (((m : ℝ) + 2)⁻¹) ∧ t ∈ K ∧
      ε ≤ dist (f a t) (g t) := by
    intro m
    have hm_mem : Set.Ioo (0 : ℝ) (((m : ℝ) + 2)⁻¹) ∈ 𝓝[>] (0 : ℝ) :=
      Ioo_mem_nhdsGT (by positivity)
    by_contra hnone
    push Not at hnone
    apply hbad
    refine Filter.mem_of_superset hm_mem fun a ha h_ex ↦ ?_
    rcases h_ex with ⟨t, ht, hdist⟩
    exact absurd hdist (not_le.2 (by rw [dist_comm]; exact hnone a t ha ht))
  choose α t hα ht hdist using hstep
  exact ⟨ε, hε, α, t, hα, ht, hdist⟩

private lemma tendsto_inv_add_two :
    Tendsto (fun m : ℕ ↦ ((m : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)

private lemma tendsto_alpha_nhdsGT_of_Ioo {α : ℕ → ℝ}
    (hα : ∀ m : ℕ, α m ∈ Set.Ioo 0 (((m : ℝ) + 2)⁻¹)) :
    Tendsto α atTop (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, Eventually.of_forall fun m ↦ (hα m).1⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_inv_add_two
    (fun m ↦ (hα m).1.le) (fun m ↦ (hα m).2.le)

/-- **Theorem 1 (`thm:main_theorem`)**: under `GeneralPosition X`, the time-accelerated prediction
iterates `accelBeta X y α` converge uniformly to the piecewise-constant Algorithm 1 process
`s2sProcess X y` as `α → 0⁺` on every compact subset `K ⊆ [0, ∞)` disjoint from the positive
jump times `{t₁, …, t_p}` (with `0 = t₀` allowed in `K`). -/
theorem tendstoUniformlyOn_accelBeta {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hgp : GeneralPosition X) (y : EuclideanSpace ℝ (Fin n)) {K : Set ℝ}
    (hK_sub : K ⊆ Set.Ici 0) (hK_comp : IsCompact K)
    (hK_disj : ∀ k : Fin (s2sNumSteps X y), (s2sState X y (k.1 + 1)).t ∉ K) :
    TendstoUniformlyOn (accelBeta X y) (s2sProcess X y) (𝓝[>] 0) K := by
  classical
  by_contra hnot
  obtain ⟨ε, hε, α, tseq, hα_ioo, ht_mem, hdist_ge⟩ :=
    exists_bad_seq_of_not_tendstoUniformlyOn hnot
  have hα : Tendsto α atTop (𝓝[>] 0) := tendsto_alpha_nhdsGT_of_Ioo hα_ioo
  obtain ⟨φ, tHat, betaHat, τArrive, τLeave, hlim, hdec, _⟩ :=
    exists_rescaled_time_convergence hgp y hα
  obtain ⟨t_lim, ht_lim_K, ψ, hψ_mono, ht_lim_conv⟩ :=
    hK_comp.isSeqCompact (fun k ↦ ht_mem (φ k))
  let α' : ℕ → ℝ := fun j ↦ α (φ (ψ j))
  let t' : ℕ → ℝ := fun j ↦ tseq (φ (ψ j))
  have hα'_sub : Tendsto α' atTop (𝓝[>] 0) :=
    hlim.tendsto_alpha_subseq.comp hψ_mono.tendsto_atTop
  have hev_α'_ioo : ∀ᶠ j in atTop, α' j ∈ Set.Ioo 0 1 :=
    hα'_sub.eventually (Ioo_mem_nhdsGT zero_lt_one)
  obtain ⟨C, hC_pos, hbd⟩ := exists_bound_arcTime_and_slowTime hgp y
  have hev_α'_ab : ∀ᶠ j in atTop, α' j ∈ Set.Ioo 0 (alphaBound X y) :=
    hα'_sub.eventually (Ioo_mem_nhdsGT (alphaBound_pos X y))
  have ht'_nn : ∀ j : ℕ, 0 ≤ t' j := fun j ↦ hK_sub (ht_mem (φ (ψ j)))
  have hbad_j : ∀ j : ℕ, ε ≤ dist (accelBeta X y (α' j) (t' j)) (s2sProcess X y (t' j)) :=
    fun j ↦ hdist_ge (φ (ψ j))
  let p := s2sNumSteps X y
  have hfinish : ∀ {T : ℝ}, 0 ≤ T →
      (∀ᶠ j in atTop, arcTime X y (α' j) (t' j) ≤ T) →
      (∀ᶠ j in atTop, betaHat (arcTime X y (α' j) (t' j)) = s2sProcess X y (t' j)) →
      False := by
    intro T hT hle_T heq_β
    have hunif_ψ : ∀ᶠ j in atTop,
        ∀ τ ∈ Set.Icc 0 T, dist (slowBeta X y (α' j) τ) (betaHat τ) < ε :=
      (hψ_mono.tendsto_atTop.eventually
        ((Metric.tendstoUniformlyOn_iff.1 (hlim.tendstoUniformlyOn_betaHat T hT)) ε hε)).mono
        fun _ hj τ hτ ↦ by rw [dist_comm]; exact hj τ hτ
    obtain ⟨j, hj_α, hj_T, hj_β, hj_unif⟩ :=
      (hev_α'_ioo.and (hle_T.and (heq_β.and hunif_ψ))).exists
    have hτ_nn : 0 ≤ arcTime X y (α' j) (t' j) :=
      (ht'_nn j).trans (le_arcTime X y hj_α (ht'_nn j))
    have hlt := hj_unif (arcTime X y (α' j) (t' j)) ⟨hτ_nn, hj_T⟩
    rw [slowBeta_arcTime X y hj_α (ht'_nn j), hj_β] at hlt
    exact (hbad_j j).not_gt hlt
  by_cases hp_gt : (s2sState X y p).t < t_lim
  · let δ : ℝ := (t_lim - (s2sState X y p).t) / 2
    have hδ_pos : 0 < δ := half_pos (sub_pos.2 hp_gt)
    let τp := τArrive (Fin.last (s2sNumSteps X y))
    have hτp_nn : 0 ≤ τp := by
      rw [← hdec.arrive_zero]
      exact hdec.monotone_arrive.monotone (Fin.zero_le _)
    have htHat_p : tHat τp = (s2sState X y p).t := by
      simpa [τp, p] using (hdec.terminal_plateau τp le_rfl).2.1
    have ht_slow_p : Tendsto (fun j ↦ slowTime X y (α' j) τp) atTop (𝓝 (s2sState X y p).t) := by
      rw [← htHat_p]
      exact (hlim.tendsto_tHat_at τp).comp hψ_mono.tendsto_atTop
    have hev_slow : ∀ᶠ j in atTop, slowTime X y (α' j) τp < (s2sState X y p).t + δ :=
      ht_slow_p.eventually (Iio_mem_nhds (by linarith))
    have hev_t_ge : ∀ᶠ j in atTop, (s2sState X y p).t + δ < t' j :=
      ht_lim_conv.eventually (Ioi_mem_nhds (by dsimp [δ]; linarith))
    have hev_t_le : ∀ᶠ j in atTop, t' j ≤ t_lim + 1 :=
      (ht_lim_conv.eventually (Iio_mem_nhds (lt_add_one t_lim))).mono fun _ h ↦ h.le
    let T : ℝ := t_lim + 1 + C
    have hT_nn : 0 ≤ T := by
      have : 0 ≤ t_lim := hK_sub ht_lim_K
      linarith [hC_pos]
    have hle_T : ∀ᶠ j in atTop, arcTime X y (α' j) (t' j) ≤ T := by
      filter_upwards [hev_α'_ab, hev_t_le] with j hj_ab hj_le
      have h1 := (hbd (α' j) hj_ab).1 (t' j) (ht'_nn j)
      linarith
    have heq_β : ∀ᶠ j in atTop,
        betaHat (arcTime X y (α' j) (t' j)) = s2sProcess X y (t' j) := by
      filter_upwards [hev_α'_ioo, hev_slow, hev_t_ge] with j hj_α hj_sl hj_ge
      have hst_lt : slowTime X y (α' j) τp < t' j := hj_sl.trans hj_ge
      have harc_gt : τp < arcTime X y (α' j) (t' j) := by
        have hm := strictMonoOn_arcTime X y hj_α (slowTime_nonneg X y _ τp) (ht'_nn j) hst_lt
        rwa [arcTime_slowTime X y hj_α hτp_nn] at hm
      have hterm_β : betaHat (arcTime X y (α' j) (t' j)) = betaStarL1 X y :=
        (hdec.terminal_plateau (arcTime X y (α' j) (t' j)) harc_gt.le).1
      have hs2s_β : s2sProcess X y (t' j) = betaStarL1 X y := by
        rw [s2sProcess_apply_ge hgp y (t := t' j) (by linarith : (s2sState X y p).t ≤ t' j),
          betaStarL1_def]
      exact hterm_β.trans hs2s_β.symm
    exact hfinish hT_nn hle_T heq_β
  · have ht_lim_nn : 0 ≤ t_lim := hK_sub ht_lim_K
    have hp_le : t_lim ≤ (s2sState X y p).t := not_lt.1 hp_gt
    by_cases hp0 : p = 0
    · have ht0_eq : (s2sState X y p).t = 0 := by rw [hp0]; rfl
      have hτp_eq : τArrive (Fin.last (s2sNumSteps X y)) = 0 := by
        have hfl : Fin.last (s2sNumSteps X y) = 0 :=
          Fin.ext (by simp [show s2sNumSteps X y = 0 from hp0])
        rw [hfl, hdec.arrive_zero]
      have hev_t_le : ∀ᶠ j in atTop, t' j ≤ t_lim + 1 :=
        (ht_lim_conv.eventually (Iio_mem_nhds (lt_add_one t_lim))).mono fun _ h ↦ h.le
      let T : ℝ := t_lim + 1 + C
      have hT_nn : 0 ≤ T := by linarith [hC_pos]
      have hle_T : ∀ᶠ j in atTop, arcTime X y (α' j) (t' j) ≤ T := by
        filter_upwards [hev_α'_ab, hev_t_le] with j hj_ab hj_le
        linarith [(hbd (α' j) hj_ab).1 (t' j) (ht'_nn j)]
      have heq_β : ∀ᶠ j in atTop,
          betaHat (arcTime X y (α' j) (t' j)) = s2sProcess X y (t' j) := by
        filter_upwards [hev_α'_ioo] with j hj_α
        have hτ_ge : τArrive (Fin.last (s2sNumSteps X y)) ≤ arcTime X y (α' j) (t' j) := by
          rw [hτp_eq]
          exact (ht'_nn j).trans (le_arcTime X y hj_α (ht'_nn j))
        have hterm := (hdec.terminal_plateau (arcTime X y (α' j) (t' j)) hτ_ge).1
        have hs2s := s2sProcess_apply_ge hgp y (t := t' j) (by rw [ht0_eq]; exact ht'_nn j)
        rw [betaStarL1_def] at hterm
        exact hterm.trans hs2s.symm
      exact hfinish hT_nn hle_T heq_β
    · have hp_pos : 0 < p := Nat.pos_of_ne_zero hp0
      have ht_lim_lt_p : t_lim < (s2sState X y p).t := by
        refine lt_of_le_of_ne hp_le fun heq ↦ ?_
        let k_last : Fin (s2sNumSteps X y) := ⟨p - 1, Nat.sub_lt hp_pos zero_lt_one⟩
        have hhk : k_last.1 + 1 = p := Nat.sub_add_cancel hp_pos
        exact hK_disj k_last (by rwa [hhk, ← heq])
      have hex_k : ∃ k < p, t_lim < (s2sState X y (k + 1)).t := by
        refine ⟨p - 1, Nat.sub_lt hp_pos zero_lt_one, ?_⟩
        have hsub_add : p - 1 + 1 = p := Nat.sub_add_cancel hp_pos
        exact hsub_add ▸ ht_lim_lt_p
      let k₀ : ℕ := Nat.find hex_k
      have hk₀_spec := Nat.find_spec hex_k
      have hk₀_lt : k₀ < p := hk₀_spec.1
      have hk₀_upper : t_lim < (s2sState X y (k₀ + 1)).t := hk₀_spec.2
      let kFin : Fin (s2sNumSteps X y) := ⟨k₀, hk₀_lt⟩
      have hτ_leave_nn : 0 ≤ τLeave kFin := by
        have h0 : 0 ≤ τArrive kFin.castSucc := by
          rw [← hdec.arrive_zero]
          exact hdec.monotone_arrive.monotone (Fin.zero_le _)
        exact h0.trans (hdec.interleaved kFin).1.le
      have htHat_leave : tHat (τLeave kFin) = (s2sState X y (k₀ + 1)).t :=
        hdec.orbit_tHat_eq kFin (τLeave kFin) ⟨le_rfl, (hdec.interleaved kFin).2.le⟩
      have ht_slow_leave :
          Tendsto (fun j ↦ slowTime X y (α' j) (τLeave kFin)) atTop
            (𝓝 (s2sState X y (k₀ + 1)).t) := by
        rw [← htHat_leave]
        exact (hlim.tendsto_tHat_at (τLeave kFin)).comp hψ_mono.tendsto_atTop
      by_cases hk₀0 : k₀ = 0
      · let δ : ℝ := ((s2sState X y (k₀ + 1)).t - t_lim) / 2
        have hδ_pos : 0 < δ := half_pos (sub_pos.2 hk₀_upper)
        have hev_upper_t : ∀ᶠ j in atTop, t' j < (s2sState X y (k₀ + 1)).t - δ :=
          ht_lim_conv.eventually (Iio_mem_nhds (by dsimp [δ]; linarith))
        have hev_upper_s : ∀ᶠ j in atTop,
            (s2sState X y (k₀ + 1)).t - δ < slowTime X y (α' j) (τLeave kFin) :=
          ht_slow_leave.eventually (Ioi_mem_nhds (by linarith))
        have hle_T : ∀ᶠ j in atTop, arcTime X y (α' j) (t' j) ≤ τLeave kFin := by
          filter_upwards [hev_α'_ioo, hev_upper_t, hev_upper_s] with j hj_α hj_ut hj_us
          have hm := strictMonoOn_arcTime X y hj_α (ht'_nn j)
            (slowTime_nonneg X y _ (τLeave kFin)) (hj_ut.trans hj_us)
          rw [arcTime_slowTime X y hj_α hτ_leave_nn] at hm
          exact hm.le
        have heq_β : ∀ᶠ j in atTop,
            betaHat (arcTime X y (α' j) (t' j)) = s2sProcess X y (t' j) := by
          filter_upwards [hev_α'_ioo, hle_T, hev_upper_t] with j hj_α hj_le hj_ut
          have hτ_arr0 : τArrive kFin.castSucc = 0 := by
            have hcast : kFin.castSucc = 0 := Fin.ext hk₀0
            rw [hcast, hdec.arrive_zero]
          have hτ_ge : τArrive kFin.castSucc ≤ arcTime X y (α' j) (t' j) := by
            rw [hτ_arr0]
            exact (ht'_nn j).trans (le_arcTime X y hj_α (ht'_nn j))
          have hplat := (hdec.saddle_plateau kFin (arcTime X y (α' j) (t' j)) ⟨hτ_ge, hj_le⟩).1
          have ht0_val : (s2sState X y k₀).t = 0 := by rw [hk₀0]; rfl
          have hs2s := s2sProcess_apply_Ico hgp y hk₀_lt (t := t' j)
            ⟨by rw [ht0_val]; exact ht'_nn j, by linarith⟩
          rw [hplat]
          change (s2sState X y k₀).β = s2sProcess X y (t' j)
          exact hs2s.symm
        exact hfinish hτ_leave_nn hle_T heq_β
      · have hk₀_pos : 0 < k₀ := Nat.pos_of_ne_zero hk₀0
        have hk₀_le_t : (s2sState X y k₀).t ≤ t_lim := by
          have hmin := Nat.find_min hex_k (Nat.sub_lt hk₀_pos zero_lt_one)
          push Not at hmin
          have hge := hmin (by omega)
          change (s2sState X y (k₀ - 1 + 1)).t ≤ t_lim at hge
          rwa [Nat.sub_add_cancel hk₀_pos] at hge
        have hk₀_lower : (s2sState X y k₀).t < t_lim := by
          refine lt_of_le_of_ne hk₀_le_t fun heq ↦ ?_
          let k_prev : Fin (s2sNumSteps X y) := ⟨k₀ - 1, by omega⟩
          have hkp : k_prev.1 + 1 = k₀ := Nat.sub_add_cancel hk₀_pos
          exact hK_disj k_prev (by rwa [hkp, heq])
        let δ : ℝ := min (t_lim - (s2sState X y k₀).t) ((s2sState X y (k₀ + 1)).t - t_lim) / 2
        have hδ_pos : 0 < δ :=
          half_pos (lt_min (sub_pos.2 hk₀_lower) (sub_pos.2 hk₀_upper))
        have hδ_le1 : δ ≤ (t_lim - (s2sState X y k₀).t) / 2 :=
          div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
        have hδ_le2 : δ ≤ ((s2sState X y (k₀ + 1)).t - t_lim) / 2 :=
          div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
        have hτ_arr_nn : 0 ≤ τArrive kFin.castSucc := by
          rw [← hdec.arrive_zero]
          exact hdec.monotone_arrive.monotone (Fin.zero_le _)
        have htHat_arr : tHat (τArrive kFin.castSucc) = (s2sState X y k₀).t := by
          have hp1 := (hdec.saddle_plateau kFin (τArrive kFin.castSucc)
            ⟨le_rfl, (hdec.interleaved kFin).1.le⟩).2.1
          simpa using hp1
        have ht_slow_arr :
            Tendsto (fun j ↦ slowTime X y (α' j) (τArrive kFin.castSucc)) atTop
              (𝓝 (s2sState X y k₀).t) := by
          rw [← htHat_arr]
          exact (hlim.tendsto_tHat_at (τArrive kFin.castSucc)).comp hψ_mono.tendsto_atTop
        have hev_lt_arr :
            ∀ᶠ j in atTop, slowTime X y (α' j) (τArrive kFin.castSucc) < (s2sState X y k₀).t + δ :=
          ht_slow_arr.eventually (Iio_mem_nhds (by linarith))
        have hev_gt_t : ∀ᶠ j in atTop, (s2sState X y k₀).t + δ < t' j :=
          ht_lim_conv.eventually (Ioi_mem_nhds (by linarith))
        have hev_lt_t : ∀ᶠ j in atTop, t' j < (s2sState X y (k₀ + 1)).t - δ :=
          ht_lim_conv.eventually (Iio_mem_nhds (by linarith))
        have hev_gt_leave : ∀ᶠ j in atTop,
            (s2sState X y (k₀ + 1)).t - δ < slowTime X y (α' j) (τLeave kFin) :=
          ht_slow_leave.eventually (Ioi_mem_nhds (by linarith))
        have hle_T : ∀ᶠ j in atTop, arcTime X y (α' j) (t' j) ≤ τLeave kFin := by
          filter_upwards [hev_α'_ioo, hev_lt_t, hev_gt_leave] with j hj_α hj_lt hj_gt
          have hm := strictMonoOn_arcTime X y hj_α (ht'_nn j)
            (slowTime_nonneg X y _ (τLeave kFin)) (hj_lt.trans hj_gt)
          rw [arcTime_slowTime X y hj_α hτ_leave_nn] at hm
          exact hm.le
        have heq_β : ∀ᶠ j in atTop,
            betaHat (arcTime X y (α' j) (t' j)) = s2sProcess X y (t' j) := by
          filter_upwards [hev_α'_ioo, hev_lt_arr, hev_gt_t, hev_lt_t, hle_T]
            with j hj_α hj_la hj_gt hj_lt hj_le
          have hτ_ge : τArrive kFin.castSucc ≤ arcTime X y (α' j) (t' j) := by
            have hm := strictMonoOn_arcTime X y hj_α
              (slowTime_nonneg X y _ (τArrive kFin.castSucc)) (ht'_nn j) (hj_la.trans hj_gt)
            rw [arcTime_slowTime X y hj_α hτ_arr_nn] at hm
            exact hm.le
          have hplat := (hdec.saddle_plateau kFin (arcTime X y (α' j) (t' j)) ⟨hτ_ge, hj_le⟩).1
          have hs2s := s2sProcess_apply_Ico hgp y hk₀_lt (t := t' j)
            ⟨by linarith, by linarith⟩
          rw [hplat]
          change (s2sState X y k₀).β = s2sProcess X y (t' j)
          exact hs2s.symm
        exact hfinish hτ_leave_nn hle_T heq_β

/-- **Uniform convergence of accelerated weights (`Sections/main_result_v3.tex` line 20)**:
under `GeneralPosition X`, `accelFlow X y α` converges uniformly as `α → 0⁺` on any compact
`K ⊆ [0, ∞)` disjoint from `{t₁, …, t_p}` to
`t ↦ dlnInverseReparam 0 (s2sProcess X y t)`, whose `u`- and `v`-components equal
`√|β̃°_t[i]|` and `Real.sign (β̃°_t[i]) * √|β̃°_t[i]|`. -/
theorem tendstoUniformlyOn_accelFlow {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hgp : GeneralPosition X) (y : EuclideanSpace ℝ (Fin n)) {K : Set ℝ}
    (hK_sub : K ⊆ Set.Ici 0) (hK_comp : IsCompact K)
    (hK_disj : ∀ k : Fin (s2sNumSteps X y), (s2sState X y (k.1 + 1)).t ∉ K) :
    TendstoUniformlyOn (accelFlow X y)
      (fun t ↦ dlnInverseReparam 0 (s2sProcess X y t)) (𝓝[>] 0) K := by
  let R : ℝ :=
    (3 * EuclideanSpace.l1Norm (betaStarL1 X y) + 1) +
      ∑ k : Fin (s2sNumSteps X y + 1), ‖(s2sState X y k.1).β‖
  have hR_accel : ∀ α ∈ Set.Ioo 0 (alphaBound X y), ∀ t ∈ K,
      accelBeta X y α t ∈ Metric.closedBall 0 R := by
    intro α hα t ht
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnb := norm_accelBeta_le hgp y hα.1 hα.2 (hK_sub ht)
    have hsum_nn : 0 ≤ ∑ k : Fin (s2sNumSteps X y + 1), ‖(s2sState X y k.1).β‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    dsimp [R]
    linarith
  have hR_proc : ∀ t : ℝ, s2sProcess X y t ∈ Metric.closedBall 0 R := by
    intro t
    rw [Metric.mem_closedBall, dist_zero_right, s2sProcess_def]
    have hle : s2sStepAt X y t ≤ s2sNumSteps X y := by
      classical
      rw [s2sStepAt_def]
      split_ifs with h
      · exact (Nat.find_spec h).1.le
      · exact le_rfl
    let kFin : Fin (s2sNumSteps X y + 1) := ⟨s2sStepAt X y t, Nat.lt_succ_of_le hle⟩
    have hsingle : ‖(s2sState X y kFin.1).β‖ ≤
        ∑ k : Fin (s2sNumSteps X y + 1), ‖(s2sState X y k.1).β‖ :=
      Finset.single_le_sum (fun k _ ↦ norm_nonneg (s2sState X y k.1).β) (Finset.mem_univ kFin)
    have h1_nn : 0 ≤ 3 * EuclideanSpace.l1Norm (betaStarL1 X y) + 1 := by
      have : 0 ≤ EuclideanSpace.l1Norm (betaStarL1 X y) := by
        rw [EuclideanSpace.l1Norm_def]
        exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      linarith
    dsimp [R]
    exact hsingle.trans (le_add_of_nonneg_left h1_nn)
  have huc : UniformContinuousOn (dlnInverseReparam (0 : EuclideanSpace ℝ (Fin d)))
      (Metric.closedBall 0 R) :=
    (isCompact_closedBall 0 R).uniformContinuousOn_of_continuous
      continuous_dlnInverseReparam_zero.continuousOn
  have hunif_β := tendstoUniformlyOn_accelBeta hgp y hK_sub hK_comp hK_disj
  rw [Metric.tendstoUniformlyOn_iff] at hunif_β ⊢
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.1 huc (ε / 2) (half_pos hε)
  have hev_ab : ∀ᶠ α in 𝓝[>] (0 : ℝ), α ∈ Set.Ioo 0 (alphaBound X y) :=
    Ioo_mem_nhdsGT (alphaBound_pos X y)
  have hev_norm : ∀ᶠ α in 𝓝[>] (0 : ℝ), 2 * ‖α • onesVec d‖ < ε / 2 := by
    have htend : Tendsto (fun α : ℝ ↦ 2 * ‖α • onesVec d‖) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun α : ℝ ↦ 2 * ‖α • onesVec d‖) (𝓝 (0 : ℝ)) (𝓝 0) := by
        simpa using ((continuous_id.smul continuous_const :
          Continuous fun α : ℝ ↦ α • onesVec d).norm.const_mul 2).tendsto 0
      exact h0.mono_left nhdsWithin_le_nhds
    exact htend.eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [hev_ab, hev_norm, hunif_β δ hδ_pos] with α hα_ab hα_norm hβ_close t htK
  have hα_ioo : α ∈ Set.Ioo 0 1 := ⟨hα_ab.1, hα_ab.2.trans_le (alphaBound_le_one X y)⟩
  have hs_nn : 0 ≤ Real.log (1 / α) * t :=
    mul_nonneg (Real.log_pos (one_lt_one_div hα_ioo.1 hα_ioo.2)).le (hK_sub htK)
  have hflow_eq : accelFlow X y α t =
      dlnInverseReparam (α • onesVec d) (accelBeta X y α t) := by
    rw [accelFlow_def, accelBeta_def]
    exact dlnFlow_eq_dlnInverseReparam X y hα_ab.1 hs_nn
  rw [hflow_eq, dist_comm]
  have hpart1 : dist (dlnInverseReparam (α • onesVec d) (accelBeta X y α t))
      (dlnInverseReparam 0 (accelBeta X y α t)) < ε / 2 := by
    rw [dist_eq_norm]
    exact (norm_dlnInverseReparam_sub_zero_le _ _).trans_lt hα_norm
  have hpart2 : dist (dlnInverseReparam 0 (accelBeta X y α t))
      (dlnInverseReparam 0 (s2sProcess X y t)) < ε / 2 :=
    hδ (accelBeta X y α t) (hR_accel α hα_ab t htK) (s2sProcess X y t) (hR_proc t)
      (by rw [dist_comm]; exact hβ_close t htK)
  exact (dist_triangle _ (dlnInverseReparam 0 (accelBeta X y α t)) _).trans_lt (by linarith)

/-! ### 3. Corollary 1 (`cor:graph_convergence`): Hausdorff Graph Convergence -/

/-- **Corollary 1 (`cor:graph_convergence`, subsequential form)**: under `GeneralPosition X`,
along any `RescaledSubseqLimit X y α φ tHat betaHat`, for every `T > t_p = (s2sState X y p).t`,
the Hausdorff distance (`Metric.hausdorffDist`) between the trajectory image
`accelBeta X y (α (φ k)) '' Set.Icc 0 T` and `betaHat '' Set.Ici 0` converges to `0` as
`k → ∞`. (Note that `Sections/rescaled.tex` omits the subsequence index `α_k` when writing
`cor:graph_convergence`.) -/
theorem hausdorffDist_accelBeta_image {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hgp : GeneralPosition X) {y : EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ} {φ : ℕ → ℕ}
    {tHat : ℝ → ℝ} {betaHat : ℝ → EuclideanSpace ℝ (Fin d)}
    (hlim : RescaledSubseqLimit X y α φ tHat betaHat)
    {T : ℝ} (hT : (s2sState X y (s2sNumSteps X y)).t < T) :
    Tendsto
      (fun k ↦ Metric.hausdorffDist
        (accelBeta X y (α (φ k)) '' Set.Icc 0 T) (betaHat '' Set.Ici 0))
      atTop (𝓝 0) := by
  obtain ⟨τArrive, τLeave, hdec, _⟩ := rescaled_time_convergence hgp hlim
  obtain ⟨C, hC_pos, hbd⟩ := exists_bound_arcTime_and_slowTime hgp y
  let p := s2sNumSteps X y
  let τp' : ℝ := τArrive (Fin.last (s2sNumSteps X y))
  have hτp'_nn : 0 ≤ τp' := by
    rw [← hdec.arrive_zero]
    exact hdec.monotone_arrive.monotone (Fin.zero_le _)
  have htHat_p : tHat τp' = (s2sState X y p).t := by
    simpa [τp', p] using (hdec.terminal_plateau τp' le_rfl).2.1
  let M : ℝ := max τp' (T + C)
  have hM_nn : 0 ≤ M := hτp'_nn.trans (le_max_left _ _)
  rw [Metric.tendsto_atTop]
  intro ε hε
  let r : ℝ := ε / 2
  have hr_pos : 0 < r := half_pos hε
  have hunif := (Metric.tendstoUniformlyOn_iff.1 (hlim.tendstoUniformlyOn_betaHat M hM_nn))
    r hr_pos
  have hev_t : ∀ᶠ k in atTop, slowTime X y (α (φ k)) τp' ≤ T := by
    have ht_lim := hlim.tendsto_tHat_at τp'
    rw [htHat_p] at ht_lim
    exact (ht_lim.eventually (Iio_mem_nhds hT)).mono fun _ h ↦ h.le
  have hev_ab : ∀ᶠ k in atTop, α (φ k) ∈ Set.Ioo 0 (alphaBound X y) :=
    hlim.tendsto_alpha_subseq.eventually (Ioo_mem_nhdsGT (alphaBound_pos X y))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hev_ab.and (hev_t.and hunif))
  refine ⟨N, fun k hk ↦ ?_⟩
  obtain ⟨hk_ab, hk_t, hk_unif⟩ := hN k hk
  have hk_ioo : α (φ k) ∈ Set.Ioo 0 1 := ⟨hk_ab.1, hk_ab.2.trans_le (alphaBound_le_one X y)⟩
  have hdist_le : Metric.hausdorffDist
      (accelBeta X y (α (φ k)) '' Set.Icc 0 T) (betaHat '' Set.Ici 0) ≤ r := by
    refine Metric.hausdorffDist_le_of_mem_dist hr_pos.le ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩
      let τ := arcTime X y (α (φ k)) t
      have hτ_nn : 0 ≤ τ := ht.1.trans (le_arcTime X y hk_ioo ht.1)
      have hτ_le : τ ≤ M := by
        have h1 := (hbd (α (φ k)) hk_ab).1 t ht.1
        have h2 : t + C ≤ T + C := by linarith [ht.2]
        exact (h1.trans h2).trans (le_max_right _ _)
      refine ⟨betaHat τ, ⟨τ, hτ_nn, rfl⟩, ?_⟩
      rw [dist_comm]
      change dist (betaHat τ) (accelBeta X y (α (φ k)) t) ≤ r
      rw [← slowBeta_arcTime X y hk_ioo ht.1]
      exact (hk_unif τ ⟨hτ_nn, hτ_le⟩).le
    · rintro _ ⟨τ, hτ_nn, rfl⟩
      rcases le_total τ τp' with hle | hge
      · have hτ_le_M : τ ≤ M := hle.trans (le_max_left _ _)
        let t := slowTime X y (α (φ k)) τ
        have ht_nn : 0 ≤ t := slowTime_nonneg X y _ τ
        have ht_le_T : t ≤ T :=
          ((strictMonoOn_slowTime X y hk_ioo).monotoneOn hτ_nn hτp'_nn hle).trans hk_t
        refine ⟨accelBeta X y (α (φ k)) t, ⟨t, ⟨ht_nn, ht_le_T⟩, rfl⟩, ?_⟩
        change dist (betaHat τ) (slowBeta X y (α (φ k)) τ) ≤ r
        exact (hk_unif τ ⟨hτ_nn, hτ_le_M⟩).le
      · have hβ_eq : betaHat τ = betaHat τp' :=
          (hdec.terminal_plateau τ hge).1.trans (hdec.terminal_plateau τp' le_rfl).1.symm
        let t := slowTime X y (α (φ k)) τp'
        have ht_nn : 0 ≤ t := slowTime_nonneg X y _ τp'
        refine ⟨accelBeta X y (α (φ k)) t, ⟨t, ⟨ht_nn, hk_t⟩, rfl⟩, ?_⟩
        rw [hβ_eq]
        change dist (betaHat τp') (slowBeta X y (α (φ k)) τp') ≤ r
        exact (hk_unif τp' ⟨hτp'_nn, le_max_left _ _⟩).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.hausdorffDist_nonneg]
  exact hdist_le.trans_lt (half_lt_self hε)

/-- **Corollary 1 (`cor:graph_convergence`, existential form)**: for any `α : ℕ → ℝ` converging to
`0⁺` under `GeneralPosition X`, there exist a subsequence `φ` and rescaled limit `(tHat, betaHat)`
satisfying `RescaledSubseqLimit`, `RescaledTrajectoryDecomposition`, and Hausdorff graph convergence
for every `T > t_p`. -/
theorem exists_hausdorffDist_accelBeta_image {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hgp : GeneralPosition X) (y : EuclideanSpace ℝ (Fin n))
    {α : ℕ → ℝ} (hα : Tendsto α atTop (𝓝[>] 0)) :
    ∃ (φ : ℕ → ℕ) (tHat : ℝ → ℝ) (betaHat : ℝ → EuclideanSpace ℝ (Fin d))
      (τArrive : Fin (s2sNumSteps X y + 1) → ℝ) (τLeave : Fin (s2sNumSteps X y) → ℝ),
      RescaledSubseqLimit X y α φ tHat betaHat ∧
      RescaledTrajectoryDecomposition X y tHat betaHat τArrive τLeave ∧
      ∀ T : ℝ, (s2sState X y (s2sNumSteps X y)).t < T →
        Tendsto
          (fun k ↦ Metric.hausdorffDist
            (accelBeta X y (α (φ k)) '' Set.Icc 0 T) (betaHat '' Set.Ici 0))
          atTop (𝓝 0) := by
  obtain ⟨φ, tHat, betaHat, τArrive, τLeave, hlim, hdec, _⟩ :=
    exists_rescaled_time_convergence hgp y hα
  exact ⟨φ, tHat, betaHat, τArrive, τLeave, hlim, hdec,
    fun T hT ↦ hausdorffDist_accelBeta_image hgp hlim hT⟩

/-! ### 4. Joint Non-Vacuity Witness on the Repaired 2D System -/

/-- Joint non-vacuity check instantiating `GeneralPosition`, `tendstoUniformlyOn_accelBeta`,
`tendstoUniformlyOn_accelFlow`, `exists_rescaled_time_convergence`, and
`exists_hausdorffDist_accelBeta_image` on the repaired non-diagonal 2D problem
`(example2dMatrix, example2dY)` (`Xᵀ X = ((1, 0.2), (0.2, 0.1))`, `3` saddles, jump times
`10, 40/3, 140/3`), on the non-trivial two-plateau compact set `K = [0, 5] ∪ [11, 13]` and horizon
`T = 50 > 140/3`. -/
theorem example2d_main_theorems_witness :
    let K : Set ℝ := Set.Icc 0 5 ∪ Set.Icc 11 13
    GeneralPosition example2dMatrix ∧
      K ⊆ Set.Ici 0 ∧
      IsCompact K ∧
      (∀ k : Fin (s2sNumSteps example2dMatrix example2dY),
        (s2sState example2dMatrix example2dY (k.1 + 1)).t ∉ K) ∧
      s2sProcess example2dMatrix example2dY 0 = 0 ∧
      s2sProcess example2dMatrix example2dY 12 = WithLp.toLp 2 ![(1 / 5 : ℝ), 0] ∧
      TendstoUniformlyOn (accelBeta example2dMatrix example2dY)
        (s2sProcess example2dMatrix example2dY) (𝓝[>] 0) K ∧
      TendstoUniformlyOn (accelFlow example2dMatrix example2dY)
        (fun t ↦ dlnInverseReparam 0 (s2sProcess example2dMatrix example2dY t)) (𝓝[>] 0) K ∧
      ∃ (φ : ℕ → ℕ) (tHat : ℝ → ℝ) (betaHat : ℝ → EuclideanSpace ℝ (Fin 2))
        (τArrive : Fin (s2sNumSteps example2dMatrix example2dY + 1) → ℝ)
        (τLeave : Fin (s2sNumSteps example2dMatrix example2dY) → ℝ),
        RescaledSubseqLimit example2dMatrix example2dY (fun m : ℕ ↦ ((m : ℝ) + 2)⁻¹) φ
          tHat betaHat ∧
        RescaledTrajectoryDecomposition example2dMatrix example2dY tHat betaHat τArrive τLeave ∧
        Tendsto
          (fun k ↦ Metric.hausdorffDist
            (accelBeta example2dMatrix example2dY ((φ k : ℝ) + 2)⁻¹ '' Set.Icc 0 50)
            (betaHat '' Set.Ici 0))
          atTop (𝓝 0) := by
  intro K
  have hgp := generalPosition_example2dMatrix
  have hex := s2sState_example2d
  have hp3 : s2sNumSteps example2dMatrix example2dY = 3 := hex.2.2.2.2.2.2.2.2.2.2
  have hsub : K ⊆ Set.Ici 0 := fun t ht ↦ by
    rcases ht with ⟨ht0, _⟩ | ⟨ht11, _⟩
    · exact ht0
    · exact (by norm_num : (0 : ℝ) ≤ 11).trans ht11
  have hcomp : IsCompact K := isCompact_Icc.union isCompact_Icc
  have hdisj : ∀ k : Fin (s2sNumSteps example2dMatrix example2dY),
      (s2sState example2dMatrix example2dY (k.1 + 1)).t ∉ K := by
    intro k hk
    have hk_cases : k.1 = 0 ∨ k.1 = 1 ∨ k.1 = 2 := by omega
    rcases hk_cases with h0 | h1 | h2
    · rw [h0, hex.2.1] at hk
      dsimp [K] at hk
      simp only [Set.mem_union, Set.mem_Icc] at hk
      rcases hk with ⟨_, h5⟩ | ⟨h11, _⟩ <;> norm_num at *
    · rw [h1, hex.2.2.2.2.1] at hk
      dsimp [K] at hk
      simp only [Set.mem_union, Set.mem_Icc] at hk
      rcases hk with ⟨_, h5⟩ | ⟨h11, _⟩ <;> norm_num at *
    · rw [h2, hex.2.2.2.2.2.2.2.1] at hk
      dsimp [K] at hk
      simp only [Set.mem_union, Set.mem_Icc] at hk
      rcases hk with ⟨_, h5⟩ | ⟨h11, _⟩ <;> norm_num at *
  have h0 : s2sProcess example2dMatrix example2dY 0 = 0 := by
    have ht0 : (0 : ℝ) ∈ Set.Ico (s2sState example2dMatrix example2dY 0).t
        (s2sState example2dMatrix example2dY 1).t := by
      rw [hex.2.1]; exact ⟨by simp, by norm_num⟩
    rw [s2sProcess_apply_Ico hgp example2dY (by omega) ht0, hex.1]
  have h12 : s2sProcess example2dMatrix example2dY 12 = WithLp.toLp 2 ![(1 / 5 : ℝ), 0] := by
    have ht12 : (12 : ℝ) ∈ Set.Ico (s2sState example2dMatrix example2dY 1).t
        (s2sState example2dMatrix example2dY 2).t := by
      rw [hex.2.1, hex.2.2.2.2.1]; constructor <;> norm_num
    rw [s2sProcess_apply_Ico hgp example2dY (by omega) ht12, hex.2.2.1]
  have hα : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 2)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2
      ⟨tendsto_inv_add_two, Eventually.of_forall fun _ ↦ show (0 : ℝ) < _ by positivity⟩
  have hT50 :
      (s2sState example2dMatrix example2dY (s2sNumSteps example2dMatrix example2dY)).t < 50 := by
    rw [hp3, hex.2.2.2.2.2.2.2.1]; norm_num
  obtain ⟨φ, tHat, betaHat, τArrive, τLeave, hlim, hdec, hhd⟩ :=
    exists_hausdorffDist_accelBeta_image hgp example2dY hα
  refine ⟨hgp, hsub, hcomp, hdisj, h0, h12,
    tendstoUniformlyOn_accelBeta hgp example2dY hsub hcomp hdisj,
    tendstoUniformlyOn_accelFlow hgp example2dY hsub hcomp hdisj,
    φ, tHat, betaHat, τArrive, τLeave, hlim, hdec, ?_⟩
  simpa using hhd 50 hT50

end Papers.arxiv_2304_00488
