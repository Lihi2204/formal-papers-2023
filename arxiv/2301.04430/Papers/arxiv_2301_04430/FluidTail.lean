module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parikshit Hegde, Gustavo de Veciana, Aryan
   Mokhtari, "Network Adaptive Federated Learning: Congestion and Lossy Compression",
   arXiv:2301.04430 (v1), https://arxiv.org/abs/2301.04430. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_04430.FluidLimit

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Compact

/-!
# Unbounded-Tail Asymptotic Optimality of NAC-FL and Joint Non-Vacuity

Full unbounded-tail asymptotic optimality in probability of fixed-step-size NAC-FL iterates
(`th:asympt_opt`, `main.tex` L633–653) and a joint non-vacuous instance simultaneously satisfying
`ErrorSuffStatAssump`, `StrictCommDelayAssump`, `MarkovNetworkAssump`, and
`StrictPseudoconvexStationaryAssump` together with unbounded-tail convergence for
`arXiv:2301.04430v1` under standard Lean axioms.

## Main declarations

- **Unbounded-tail NAC-FL optimality (`th:asympt_opt`)**: `nacfl_asymptotic_optimality`.
- **Joint non-vacuity instance**: `exists_nacfl_nonvacuous_instance`.

## Source correspondence

- `th:asympt_opt` (`main.tex` L633–653): `nacfl_asymptotic_optimality`.

## Formalization notes

In `arXiv:2301.04430v1` Appendix B (`main.tex` L1194–1205), the proof of `th:asympt_opt`
invokes Billingsley's Continuous Mapping Theorem on compact-horizon convergence (`prop:fluid_limit`)
for the unbounded-tail supremum `sup_{s > n_th(ρ)} ‖x_β(s) - x*‖`, which fails continuity in the
compact-horizon topology (`erratum_asympt_opt_unbounded_tail_cmt` in `Errata.lean`).
`nacfl_asymptotic_optimality` proves the full unbounded-tail `th:asympt_opt` guarantee directly
using uniform-box FFW arrival (`exists_time_isFFWTrajectory_ball_on_box`), Markov shift invariance
(`measurePreserving_shift_iterate`), and block-typicality concentration.
-/

public section
noncomputable section
namespace Papers.arxiv_2301_04430

open Finset Filter MeasureTheory Matrix ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Unbounded-Tail Asymptotic Optimality of Fixed-Step-Size NAC-FL (`th:asympt_opt`) -/

private lemma nacflIterFixed_add {C : Type*} {m : ℕ} (N : (Fin m → ℝ) → ℝ) (h : ℝ → ℝ)
    (d_dur : (Fin m → ℝ) → C → ℝ) (sel : (ℝ × ℝ) → C → Fin m → ℝ) (β : ℝ) (x₀ : ℝ × ℝ)
    (ω : ℕ → C) (n₀ k : ℕ) :
    nacflIterFixed N h d_dur sel β x₀ ω (n₀ + k) =
      nacflIterFixed N h d_dur sel β (nacflIterFixed N h d_dur sel β x₀ ω n₀)
        ((TauCeti.Probability.shift C)^[n₀] ω) k := by
  rw [nacflIterFixed_def, nacflIterFixed_def]
  induction k with
  | zero => simp [nacflIter_zero]
  | succ k ih =>
    rw [← Nat.add_assoc, nacflIter_succ, nacflIter_succ, ih,
      TauCeti.Probability.shift_iterate_apply, Nat.add_comm k n₀]

section UnboundedTail
variable {C : Type*} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
  {m : ℕ} {q_max : ℝ} {N : (Fin m → ℝ) → ℝ} {h : ℝ → ℝ} {d_dur : (Fin m → ℝ) → C → ℝ}
  {M : Matrix C C ℝ} {μ : C → ℝ}

omit [MeasurableSpace C] [MeasurableSingletonClass C] in
private lemma glue_isFFWTrajectory_of_integral_on_Icc (hass : ErrorSuffStatAssump m q_max N h)
    (hd : StrictCommDelayAssump m q_max h d_dur) (hM : MarkovNetworkAssump C M μ)
    {T : ℝ} (hT : 0 < T) {x : ℝ → ℝ × ℝ} (hx_cont : Continuous x)
    (hx_pos : ∀ s ∈ Set.Icc 0 T, 0 < (x s).1 ∧ 0 < (x s).2)
    (hx_int : ∀ s ∈ Set.Icc 0 T,
      x s = x 0 + ∫ u in (0 : ℝ)..s, (ffwTarget q_max N h d_dur μ (x u) - x u)) :
    ∃ x_ext : ℝ → ℝ × ℝ,
      IsFFWTrajectory q_max N h d_dur μ (x 0) x_ext
        (fun s ↦ ffwTarget q_max N h d_dur μ (x_ext s)) ∧
      ∀ s ∈ Set.Icc 0 T, x_ext s = x s := by
  have hxT_pos : 0 < (x T).1 ∧ 0 < (x T).2 := hx_pos T ⟨hT.le, le_rfl⟩
  obtain ⟨x_tail, hx_tail⟩ := exists_isFFWTrajectory hass hd hM hxT_pos
  have hx_tail' := isFFWTrajectory_iff.mp hx_tail
  have hx_tail_cont : ContinuousOn x_tail (Set.Ici 0) := fun t ht ↦
    ((hx_tail'.2 t ht).1).continuousAt.continuousWithinAt
  let x_tail_ext : ℝ → ℝ × ℝ := fun u ↦ x_tail (max 0 (u - T))
  have hx_tail_ext_cont : Continuous x_tail_ext :=
    hx_tail_cont.comp_continuous (continuous_const.max (continuous_id.sub continuous_const))
      fun _ ↦ le_max_left 0 _
  let tail_fn : ℝ → ℝ × ℝ := fun u ↦ if u ≤ T then x u else x_tail_ext u
  have htail_fn_cont : Continuous tail_fn :=
    hx_cont.if_le hx_tail_ext_cont continuous_id continuous_const fun u hu ↦ by
      simp [x_tail_ext, hu, hx_tail'.1]
  let x_clamp : ℝ → ℝ × ℝ := fun u ↦ if u ≤ 0 then x 0 else tail_fn u
  have hx_clamp_cont : Continuous x_clamp :=
    continuous_const.if_le htail_fn_cont continuous_id continuous_const fun u hu ↦ by
      simp [tail_fn, hu, hT.le]
  have hx_clamp_pos (u : ℝ) : 0 < (x_clamp u).1 ∧ 0 ≤ (x_clamp u).2 := by
    dsimp only [x_clamp, tail_fn, x_tail_ext]
    split_ifs with h0 hT_le
    · have hp := hx_pos 0 ⟨le_rfl, hT.le⟩; exact ⟨hp.1, hp.2.le⟩
    · have hp := hx_pos u ⟨(lt_of_not_ge h0).le, hT_le⟩; exact ⟨hp.1, hp.2.le⟩
    · have hp := isFFWTrajectory_target_eq_ffwTarget hass hd hM hxT_pos hx_tail
        (le_max_left 0 (u - T))
      exact ⟨hp.1, hp.2.1.le⟩
  let g_ext : ℝ → ℝ × ℝ := fun u ↦ ffwTarget q_max N h d_dur μ (x_clamp u) - x_clamp u
  have hg_ext_cont : Continuous g_ext :=
    ((continuousOn_ffwTarget hass hd μ).comp_continuous hx_clamp_cont hx_clamp_pos).sub
      hx_clamp_cont
  let x_ext : ℝ → ℝ × ℝ := fun s ↦ x 0 + ∫ u in (0 : ℝ)..s, g_ext u
  have hx_ext_Icc {s : ℝ} (hs : s ∈ Set.Icc 0 T) : x_ext s = x s := by
    dsimp only [x_ext]
    rw [hx_int s hs]
    congr 1
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le hs.1] at hu
    have hu_T : u ≤ T := hu.2.trans hs.2
    have hcl : x_clamp u = x u := by
      dsimp only [x_clamp, tail_fn]
      split_ifs with h0
      · have heq0 : u = 0 := le_antisymm h0 hu.1
        rw [heq0]
      · rfl
    dsimp only [g_ext]; rw [hcl]
  have hx_ext_ge {s : ℝ} (hs : T ≤ s) : x_ext s = x_tail (s - T) := by
    have hsplit : x_ext s = x_ext T + ∫ u in T..s, g_ext u := by
      dsimp only [x_ext]
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hg_ext_cont.intervalIntegrable 0 T) (hg_ext_cont.intervalIntegrable T s)]
      abel
    have hderiv_tail : ∀ u ∈ Set.uIcc T s,
        HasDerivAt (fun t ↦ x_tail (t - T)) (g_ext u) u := fun u hu ↦ by
      rw [Set.uIcc_of_le hs] at hu
      have hd_t := (hx_tail'.2 (u - T) (sub_nonneg.mpr hu.1)).1
      have hv_t := (isFFWTrajectory_target_eq_ffwTarget hass hd hM hxT_pos hx_tail
        (sub_nonneg.mpr hu.1)).2.2
      have hcomp := (hd_t.scomp u ((hasDerivAt_id' u).sub_const T)).congr_deriv (one_smul ℝ _)
      have hcl : x_clamp u = x_tail (u - T) := by
        dsimp only [x_clamp, tail_fn, x_tail_ext]
        have hu_pos : ¬ u ≤ 0 := not_le_of_gt (hT.trans_le hu.1)
        simp only [hu_pos, ↓reduceIte]
        split_ifs with hT_le
        · have heqT : u = T := le_antisymm hT_le hu.1
          rw [heqT, sub_self, hx_tail'.1]
        · rw [max_eq_right (sub_nonneg.mpr hu.1)]
      refine hcomp.congr_deriv ?_
      dsimp only [g_ext]
      rw [hcl, hv_t]
    have hftc_tail : ∫ u in T..s, g_ext u = x_tail (s - T) - x_tail (T - T) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_tail
        (hg_ext_cont.intervalIntegrable T s)
    rw [hsplit, hx_ext_Icc ⟨hT.le, le_rfl⟩, hftc_tail, sub_self, hx_tail'.1]
    abel
  refine ⟨x_ext, ?_, fun _ hs ↦ hx_ext_Icc hs⟩
  rw [isFFWTrajectory_iff]
  refine ⟨by simp [x_ext], fun s hs ↦ ?_⟩
  have hderiv : HasDerivAt x_ext (g_ext s) s := by
    simpa [x_ext] using (intervalIntegral.integral_hasStrictDerivAt_right
      (hg_ext_cont.intervalIntegrable 0 s)
      (hg_ext_cont.stronglyMeasurableAtFilter volume (𝓝 s))
      hg_ext_cont.continuousAt).hasDerivAt.const_add (x 0)
  have hxs_eq : x_ext s = x_clamp s := by
    dsimp only [x_clamp, tail_fn, x_tail_ext]
    rcases le_or_gt s T with hsT | hTs
    · rw [hx_ext_Icc ⟨hs, hsT⟩]
      split_ifs with h0
      · have : s = 0 := le_antisymm h0 hs; rw [this]
      · rfl
    · rw [hx_ext_ge hTs.le]
      have hs_n0 : ¬ s ≤ 0 := not_le_of_gt (hT.trans hTs)
      have hs_nT : ¬ s ≤ T := not_le_of_gt hTs
      simp [hs_n0, hs_nT, max_eq_right (sub_nonneg.mpr hTs.le)]
  have hg_eq : g_ext s = ffwTarget q_max N h d_dur μ (x_ext s) - x_ext s := by
    dsimp only [g_ext]; rw [hxs_eq]
  exact ⟨hg_eq ▸ hderiv, ffwTarget_mem_convFeasibleSet hass hd.commDelay μ (x_ext s),
    isMinOn_convFeasibleSet_ffwTarget hass hd.commDelay hM (x_ext s)⟩

private lemma measureReal_not_isBlockTypical_le (hM : MarkovNetworkAssump C M μ) :
    ∃ κ_c > 0, ∀ {T Δ ν β : ℝ}, 0 < T → 0 < Δ → ν ∈ Set.Icc (0 : ℝ) 1 → 0 < β →
      1 ≤ ⌊Δ / β⌋₊ →
      hM.networkChainLaw.real {ω : ℕ → C | ¬ IsBlockTypical μ T Δ ν β ω} ≤
        (⌈T / Δ⌉₊ : ℝ) * ((Fintype.card C : ℝ) * κ_c *
          Real.exp (-ν ^ 2 *
            Finset.univ.inf' (by have := hM.nonempty; exact Finset.univ_nonempty) μ *
            (⌊Δ / β⌋₊ : ℝ) /
            (72 * ((max 1 (ProbabilityTheory.mixingTime M μ (1 / 8)) : ℕ) : ℝ)))) := by
  obtain ⟨κ_c, hκ_c_pos, hchern⟩ := markovChain_chernoff_network hM
  refine ⟨κ_c, hκ_c_pos, fun {T Δ ν β} _ _ hν _ hL ↦ ?_⟩
  have hne : (Finset.univ : Finset C).Nonempty := by
    have := hM.nonempty; exact Finset.univ_nonempty
  set μ_min := Finset.univ.inf' hne μ
  set r_mix := max 1 (ProbabilityTheory.mixingTime M μ (1 / 8))
  let P := hM.networkChainLaw
  have hP_prob : IsProbabilityMeasure P := inferInstance
  set L : ℕ := ⌊Δ / β⌋₊
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  let E_all : Set (ℕ → C) :=
    {ω : ℕ → C | ¬ ProbabilityTheory.IsTypicalSeq μ ν (fun i : Fin L ↦ ω i.1)}
  have hproj : Measurable (fun ω : ℕ → C ↦ fun i : Fin L ↦ ω i.1) :=
    Measurable.of_eval fun i : Fin L ↦ measurable_pi_apply i.1
  have hE_all_meas : MeasurableSet E_all :=
    hproj (Set.to_countable {w : Fin L → C | ¬ ProbabilityTheory.IsTypicalSeq μ ν w}).measurableSet
  have hsub_blocks : {ω : ℕ → C | ¬ IsBlockTypical μ T Δ ν β ω} ⊆
      ⋃ j ∈ Finset.range ⌈T / Δ⌉₊, ((TauCeti.Probability.shift C)^[j * L])⁻¹' E_all := by
    intro ω hnot
    simp only [Set.mem_ofPred_eq, isBlockTypical_iff, not_forall] at hnot
    obtain ⟨j, hj, hj_not⟩ := hnot
    rw [mem_typicalSet_iff] at hj_not
    refine Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj, ?_⟩
    simp only [Set.mem_preimage, E_all, Set.mem_ofPred_eq]
    convert hj_not using 2
    ext i
    rw [TauCeti.Probability.shift_iterate_apply, add_comm]
  have hblocks_le : P.real {ω : ℕ → C | ¬ IsBlockTypical μ T Δ ν β ω} ≤
      (⌈T / Δ⌉₊ : ℝ) * P.real E_all := by
    calc P.real {ω : ℕ → C | ¬ IsBlockTypical μ T Δ ν β ω}
        ≤ P.real (⋃ j ∈ Finset.range ⌈T / Δ⌉₊,
            ((TauCeti.Probability.shift C)^[j * L])⁻¹' E_all) :=
          measureReal_mono hsub_blocks (measure_ne_top P _)
      _ ≤ ∑ j ∈ Finset.range ⌈T / Δ⌉₊,
            P.real (((TauCeti.Probability.shift C)^[j * L])⁻¹' E_all) :=
          measureReal_biUnion_finset_le _ _
      _ = ∑ _j ∈ Finset.range ⌈T / Δ⌉₊, P.real E_all := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Measure.real, Measure.real]
          exact congrArg ENNReal.toReal
            ((hM.measurePreserving_shift_iterate (j * L)).measure_preimage
              hE_all_meas.nullMeasurableSet)
      _ = (⌈T / Δ⌉₊ : ℝ) * P.real E_all := by simp [nsmul_eq_mul]
  let E_c : C → Set (ℕ → C) := fun c ↦
    {ω : ℕ → C | ν * μ c ≤ |(∑ k ∈ Finset.range L, (if ω k = c then (1 : ℝ) else 0)) / (L : ℝ) -
      μ c|}
  have hE_all_sub : E_all ⊆ ⋃ c ∈ (Finset.univ : Finset C), E_c c := by
    intro ω hnot
    simp only [E_all, Set.mem_ofPred_eq, ProbabilityTheory.isTypicalSeq_iff, not_forall,
      not_le] at hnot
    obtain ⟨c, hc⟩ := hnot
    refine Set.mem_iUnion₂.mpr ⟨c, Finset.mem_univ c, ?_⟩
    have hfreq : ProbabilityTheory.empiricalType (fun i : Fin L ↦ ω i.1) c =
        (∑ k ∈ Finset.range L, (if ω k = c then (1 : ℝ) else 0)) / (L : ℝ) := by
      rw [ProbabilityTheory.empiricalType_apply]
      congr 1
      rw [show ((Finset.univ.filter fun i : Fin L ↦ ω i.1 = c).card : ℝ) =
          ∑ i : Fin L, (if ω i.1 = c then (1 : ℝ) else 0) by simp,
        Fin.sum_univ_eq_sum_range (fun k ↦ if ω k = c then (1 : ℝ) else 0) L]
    change ν * μ c ≤ _
    rw [← hfreq]
    exact hc.le
  have hE_all_le : P.real E_all ≤ (Fintype.card C : ℝ) * κ_c *
      Real.exp (-ν ^ 2 * μ_min * (L : ℝ) / (72 * (r_mix : ℝ))) := by
    have hbound_c (c : C) : P.real (E_c c) ≤ κ_c *
        Real.exp (-ν ^ 2 * μ_min * (L : ℝ) / (72 * (r_mix : ℝ))) := by
      let f : C → ℝ := fun x ↦ if x = c then 1 else 0
      have hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦ by dsimp [f]; split_ifs <;> norm_num
      have hμ_f : (∑ x : C, μ x * f x) = μ c := by simp [f, mul_ite, mul_one, mul_zero]
      have hc_spec := hchern f hf hν L
      dsimp only at hc_spec
      rw [hμ_f] at hc_spec
      have hdirect : P.real (E_c c) ≤
          κ_c * Real.exp (-ν ^ 2 * μ c * (L : ℝ) / (72 * (r_mix : ℝ))) := by
        simpa [E_c, f] using hc_spec
      have hexp_le : Real.exp (-ν ^ 2 * μ c * (L : ℝ) / (72 * (r_mix : ℝ))) ≤
          Real.exp (-ν ^ 2 * μ_min * (L : ℝ) / (72 * (r_mix : ℝ))) := by
        refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ (by positivity))
        have hμc : μ_min ≤ μ c := Finset.inf'_le μ (Finset.mem_univ c)
        have h1 : ν ^ 2 * μ_min * (L : ℝ) ≤ ν ^ 2 * μ c * (L : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hμc (sq_nonneg ν)) hL_pos.le
        linarith
      exact hdirect.trans (mul_le_mul_of_nonneg_left hexp_le hκ_c_pos.le)
    calc P.real E_all
        ≤ P.real (⋃ c ∈ (Finset.univ : Finset C), E_c c) :=
          measureReal_mono hE_all_sub (measure_ne_top P _)
      _ ≤ ∑ c ∈ (Finset.univ : Finset C), P.real (E_c c) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _c ∈ (Finset.univ : Finset C), κ_c *
            Real.exp (-ν ^ 2 * μ_min * (L : ℝ) / (72 * (r_mix : ℝ))) :=
          Finset.sum_le_sum fun c _ ↦ hbound_c c
      _ = (Fintype.card C : ℝ) * κ_c *
            Real.exp (-ν ^ 2 * μ_min * (L : ℝ) / (72 * (r_mix : ℝ))) := by
          simp [nsmul_eq_mul, mul_assoc]
  exact hblocks_le.trans (mul_le_mul_of_nonneg_left hE_all_le (Nat.cast_nonneg _))

private lemma tendsto_measureReal_not_isBlockTypical (hM : MarkovNetworkAssump C M μ)
    {T : ℝ} (hT : 0 < T) {β : ℕ → ℝ} (hβ_mem : ∀ k, β k ∈ Set.Ioo (0 : ℝ) 1)
    (hβ_lim : Tendsto β atTop (𝓝 0)) :
    let s : ℕ → ℝ := fun k ↦ Real.sqrt (Real.sqrt (Real.sqrt (β k)))
    let Δ : ℕ → ℝ := fun k ↦ (s k) ^ 2
    let ν : ℕ → ℝ := s
    (∀ k, 0 < Δ k) ∧ (∀ k, 0 < ν k) ∧
      Tendsto Δ atTop (𝓝 0) ∧ Tendsto ν atTop (𝓝 0) ∧
      Tendsto (fun k ↦ β k / Δ k) atTop (𝓝 0) ∧
      Tendsto (fun k ↦
        hM.networkChainLaw.real {ω : ℕ → C | ¬ IsBlockTypical μ T (Δ k) (ν k) (β k) ω})
        atTop (𝓝 0) := by
  intro s Δ ν
  have hs_pos (k : ℕ) : 0 < s k :=
    Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (hβ_mem k).1))
  have hs_lt_one (k : ℕ) : s k < 1 := by
    have h1 : Real.sqrt (β k) < 1 :=
      (Real.sqrt_lt_sqrt (hβ_mem k).1.le (hβ_mem k).2).trans_eq Real.sqrt_one
    have h2 : Real.sqrt (Real.sqrt (β k)) < 1 :=
      (Real.sqrt_lt_sqrt (Real.sqrt_nonneg _) h1).trans_eq Real.sqrt_one
    exact (Real.sqrt_lt_sqrt (Real.sqrt_nonneg _) h2).trans_eq Real.sqrt_one
  have hs_pow8 (k : ℕ) : (s k) ^ 8 = β k := by
    have h1 : (s k) ^ 2 = Real.sqrt (Real.sqrt (β k)) :=
      Real.sq_sqrt (Real.sqrt_nonneg _)
    have h2 : (s k) ^ 4 = Real.sqrt (β k) := by
      calc (s k) ^ 4 = ((s k) ^ 2) ^ 2 := by ring
        _ = (Real.sqrt (Real.sqrt (β k))) ^ 2 := by rw [h1]
        _ = Real.sqrt (β k) := Real.sq_sqrt (Real.sqrt_nonneg _)
    calc (s k) ^ 8 = ((s k) ^ 4) ^ 2 := by ring
      _ = (Real.sqrt (β k)) ^ 2 := by rw [h2]
      _ = β k := Real.sq_sqrt (hβ_mem k).1.le
  have hs_lim : Tendsto s atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ Real.sqrt (β k)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hβ_lim
    have h2 : Tendsto (fun k ↦ Real.sqrt (Real.sqrt (β k))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp h1
    simpa only [s, Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp h2
  have hΔ_pos (k : ℕ) : 0 < Δ k := sq_pos_of_pos (hs_pos k)
  have hΔ_lim : Tendsto Δ atTop (𝓝 0) := by simpa [Δ] using hs_lim.pow 2
  have hrat_eq (k : ℕ) : β k / Δ k = (s k) ^ 6 := by
    rw [← hs_pow8 k]; dsimp only [Δ]; field_simp [(hs_pos k).ne']
  have hrat_lim : Tendsto (fun k ↦ β k / Δ k) atTop (𝓝 0) := by
    simp_rw [hrat_eq]; simpa using hs_lim.pow 6
  refine ⟨hΔ_pos, hs_pos, hΔ_lim, hs_lim, hrat_lim, ?_⟩
  obtain ⟨κ_c, hκ_c_pos, hblk⟩ := measureReal_not_isBlockTypical_le hM
  have hne : (Finset.univ : Finset C).Nonempty := by
    have := hM.nonempty; exact Finset.univ_nonempty
  set μ_min := Finset.univ.inf' hne μ
  set r_mix := max 1 (ProbabilityTheory.mixingTime M μ (1 / 8))
  have hμ_min_pos : 0 < μ_min := (Finset.lt_inf'_iff hne).mpr fun c _ ↦ hM.mu_pos c
  have hr_mix_pos : (0 : ℝ) < (r_mix : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _))
  set c_rate : ℝ := μ_min / (72 * (r_mix : ℝ))
  have hc_rate_pos : 0 < c_rate := div_pos hμ_min_pos (by positivity)
  set C_pre : ℝ := (Fintype.card C : ℝ) * κ_c
  have hC_pre_nn : 0 ≤ C_pre := mul_nonneg (Nat.cast_nonneg _) hκ_c_pos.le
  set upper : ℕ → ℝ := fun k ↦ (2 * C_pre / c_rate) * (T * (s k) ^ 2 + (s k) ^ 4)
  have hupper_lim : Tendsto upper atTop (𝓝 0) := by
    have hsq : Tendsto (fun k ↦ T * (s k) ^ 2 + (s k) ^ 4) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul (hs_lim.pow 2)).add (hs_lim.pow 4)
    simpa [upper] using tendsto_const_nhds.mul hsq
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim
    (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  have hev_rat : ∀ᶠ k in atTop, (s k) ^ 6 < 1 / 2 := by
    have h6 : Tendsto (fun k ↦ (s k) ^ 6) atTop (𝓝 0) := by simpa using hs_lim.pow 6
    exact h6.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [hev_rat] with k hk_rat
  have hΔβ_ge2 : 2 ≤ Δ k / β k := by
    have heq : Δ k / β k = ((s k) ^ 6)⁻¹ := by
      rw [← hs_pow8 k]; dsimp only [Δ]; field_simp [(hs_pos k).ne']
    rw [heq]
    have hs6_pos : 0 < (s k) ^ 6 := pow_pos (hs_pos k) 6
    rw [← inv_inv (2 : ℝ)]
    exact inv_anti₀ hs6_pos (by simpa [one_div] using hk_rat.le)
  have hL_ge : (1 / 2 : ℝ) * (Δ k / β k) ≤ (⌊Δ k / β k⌋₊ : ℝ) := by
    have h1 := Nat.sub_one_lt_floor (Δ k / β k)
    linarith
  have hL1 : 1 ≤ ⌊Δ k / β k⌋₊ := Nat.le_floor (by linarith)
  have hν_mem : ν k ∈ Set.Icc (0 : ℝ) 1 := ⟨(hs_pos k).le, (hs_lt_one k).le⟩
  have hmeas_le := hblk hT (hΔ_pos k) hν_mem (hβ_mem k).1 hL1
  set u : ℝ := (ν k) ^ 2 * μ_min * (⌊Δ k / β k⌋₊ : ℝ) / (72 * (r_mix : ℝ))
  have hs4_pos : 0 < 2 * (s k) ^ 4 := mul_pos two_pos (pow_pos (hs_pos k) 4)
  have hcs4_pos : 0 < c_rate / (2 * (s k) ^ 4) := div_pos hc_rate_pos hs4_pos
  have hu_ge : c_rate / (2 * (s k) ^ 4) ≤ u := by
    have h1 : (ν k) ^ 2 * (⌊Δ k / β k⌋₊ : ℝ) ≥ 1 / (2 * (s k) ^ 4) := by
      have hΔβ_eq : (ν k) ^ 2 * (Δ k / β k) = 1 / (s k) ^ 4 := by
        dsimp only [ν, Δ]; rw [← hs_pow8 k]; field_simp [(hs_pos k).ne']
      calc (ν k) ^ 2 * (⌊Δ k / β k⌋₊ : ℝ)
          ≥ (ν k) ^ 2 * ((1 / 2 : ℝ) * (Δ k / β k)) :=
            mul_le_mul_of_nonneg_left hL_ge (sq_nonneg _)
        _ = (1 / 2 : ℝ) * ((ν k) ^ 2 * (Δ k / β k)) := by ring
        _ = 1 / (2 * (s k) ^ 4) := by rw [hΔβ_eq]; ring
    have hu_eq : u = c_rate * ((ν k) ^ 2 * (⌊Δ k / β k⌋₊ : ℝ)) := by
      dsimp only [u, c_rate]; ring
    rw [hu_eq]
    exact (mul_le_mul_of_nonneg_left h1 hc_rate_pos.le).trans_eq' (by ring)
  have hu_pos : 0 < u := lt_of_lt_of_le hcs4_pos hu_ge
  have hexp_le : Real.exp (-u) ≤ (2 / c_rate) * (s k) ^ 4 := by
    have hadd : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
    rw [Real.exp_neg]
    have hinv : (Real.exp u)⁻¹ ≤ u⁻¹ := inv_anti₀ hu_pos hadd
    have hinv2 : u⁻¹ ≤ (c_rate / (2 * (s k) ^ 4))⁻¹ := inv_anti₀ hcs4_pos hu_ge
    exact (hinv.trans hinv2).trans_eq (by field_simp [hc_rate_pos.ne'])
  have hceil_le : (⌈T / Δ k⌉₊ : ℝ) ≤ T / (s k) ^ 2 + 1 := by
    have h1 : (⌈T / Δ k⌉₊ : ℝ) < T / Δ k + 1 :=
      Nat.ceil_lt_add_one (div_nonneg hT.le (hΔ_pos k).le)
    dsimp only [Δ]; exact h1.le
  have hneg_u : -u = -(ν k) ^ 2 * μ_min * (⌊Δ k / β k⌋₊ : ℝ) / (72 * (r_mix : ℝ)) := by
    dsimp only [u]; ring
  rw [← hneg_u] at hmeas_le
  calc hM.networkChainLaw.real {ω : ℕ → C | ¬ IsBlockTypical μ T (Δ k) (ν k) (β k) ω}
      ≤ (⌈T / Δ k⌉₊ : ℝ) * (C_pre * Real.exp (-u)) := hmeas_le
    _ ≤ (T / (s k) ^ 2 + 1) * (C_pre * ((2 / c_rate) * (s k) ^ 4)) := by
        refine mul_le_mul hceil_le (mul_le_mul_of_nonneg_left hexp_le hC_pre_nn)
          (by positivity) (by positivity)
    _ = upper k := by
        dsimp only [upper]
        field_simp [(hs_pos k).ne', hc_rate_pos.ne']

/-- Unbounded-tail asymptotic optimality in probability of fixed-step-size NAC-FL (`th:asympt_opt`,
`main.tex` L633–653): under `ErrorSuffStatAssump`, `StrictCommDelayAssump`, `MarkovNetworkAssump`,
`StrictPseudoconvexStationaryAssump`, positive initialization `0 < x₀.1 ∧ 0 < x₀.2`, and greedy
selection `IsGreedyNACFLSelector`:
1. `ffwStationaryPoint` is attained by a deterministic stationary policy `π_star` minimizing
   `wctProxy`;
2. for every `ρ > 0`, there is a scale-invariant threshold `s_th > 0` such that
   `sup_{n ≥ s_th / β} P(pairNorm (X_β^n - x_star) > ρ) → 0` as `β → 0⁺`;
3. equivalently, for every positive sequence `β_i → 0`,
   `lim_{i → ∞} sup_{n ≥ s_th / β_i} P(pairNorm (X_{β_i}^n - x_star) > ρ) = 0`. -/
theorem nacfl_asymptotic_optimality (hass : ErrorSuffStatAssump m q_max N h)
    (hd : StrictCommDelayAssump m q_max h d_dur) (hM : MarkovNetworkAssump C M μ)
    (hstat : StrictPseudoconvexStationaryAssump C m q_max N h d_dur μ)
    {x₀ : ℝ × ℝ} (hx₀ : 0 < x₀.1 ∧ 0 < x₀.2)
    {sel : (ℝ × ℝ) → C → Fin m → ℝ} (hsel : IsGreedyNACFLSelector m q_max N h d_dur sel) :
    (∃ π_star : C → Fin m → ℝ, IsStationaryPolicy q_max π_star ∧
      ffwStationaryPoint q_max N h d_dur μ = (tildeR N h μ π_star, tildeD d_dur μ π_star) ∧
      IsMinOn (wctProxy N h d_dur μ) {π | IsStationaryPolicy q_max π} π_star) ∧
    (∀ {ρ : ℝ}, 0 < ρ → ∃ s_th > 0,
      (∀ {ε_prob : ℝ}, 0 < ε_prob →
        ∀ᶠ β : ℝ in 𝓝[>] (0 : ℝ), ∀ n : ℕ, s_th / β ≤ (n : ℝ) →
          hM.networkChainLaw.real {ω : ℕ → C |
            ρ < pairNorm (nacflIterFixed N h d_dur sel β x₀ ω n -
              ffwStationaryPoint q_max N h d_dur μ)} ≤ ε_prob) ∧
      (∀ (β : ℕ → ℝ), (∀ i, 0 < β i) → Tendsto β atTop (𝓝 0) →
        Tendsto (fun i : ℕ ↦ ⨆ n : {n : ℕ // s_th / β i ≤ (n : ℝ)},
          hM.networkChainLaw.real {ω : ℕ → C |
            ρ < pairNorm (nacflIterFixed N h d_dur sel (β i) x₀ ω n.1 -
              ffwStationaryPoint q_max N h d_dur μ)})
          atTop (𝓝 0))) := by
  obtain ⟨_, _, _, _, _, hpi⟩ :=
    existsUnique_isFFWFixedPoint_and_isMinOn hass hd.commDelay hM hstat
  refine ⟨hpi, fun {ρ} hρ ↦ ?_⟩
  obtain ⟨d_min, d_max, hd_min_pos, _, hdb⟩ := hd.commDelay.bounded_pos
  set r_lo := min x₀.1 (rMin N h)
  set r_hi := max x₀.1 (rMax N h q_max)
  set d_lo := min x₀.2 d_min
  set d_hi := max x₀.2 d_max
  have hr_pos : 0 < r_lo := lt_min hx₀.1 hass.rMin_pos
  have hr_lo : r_lo ≤ rMin N h := min_le_right _ _
  have hr_hi : rMax N h q_max ≤ r_hi := le_max_right _ _
  have hd_pos : 0 < d_lo := lt_min hx₀.2 hd_min_pos
  have hd_bds : ∀ q ∈ CompVecSet m q_max, ∀ c, d_dur q c ∈ Set.Icc d_lo d_hi :=
    fun q hq c ↦ ⟨(min_le_right _ _).trans (hdb q hq c).1, (hdb q hq c).2.trans (le_max_right _ _)⟩
  have hx₀_box : x₀ ∈ Set.Icc r_lo r_hi ×ˢ Set.Icc d_lo d_hi :=
    ⟨⟨min_le_left _ _, le_max_left _ _⟩, ⟨min_le_left _ _, le_max_left _ _⟩⟩
  obtain ⟨T, hT_pos, hball_box⟩ := exists_time_isFFWTrajectory_ball_on_box hass hd hM hstat
    hr_pos hr_lo hr_hi hd_pos hd_bds (half_pos hρ)
  set x_star := ffwStationaryPoint q_max N h d_dur μ
  let P := hM.networkChainLaw
  have hP_prob : IsProbabilityMeasure P := inferInstance
  have hmain_nhds : ∀ {ε_prob : ℝ}, 0 < ε_prob →
      ∀ᶠ β : ℝ in 𝓝[>] (0 : ℝ), ∀ n : ℕ, T / β ≤ (n : ℝ) →
        P.real {ω : ℕ → C | ρ < pairNorm (nacflIterFixed N h d_dur sel β x₀ ω n - x_star)} ≤
          ε_prob := by
    intro ε_prob hε_prob
    by_contra! hfreq
    have hfreq_seq : ∀ k : ℕ, ∃ β_k ∈ Set.Ioo (0 : ℝ) (1 / ((k : ℝ) + 2)),
        ∃ n_k : ℕ, T / β_k ≤ (n_k : ℝ) ∧
          ε_prob < P.real {ω : ℕ → C |
            ρ < pairNorm (nacflIterFixed N h d_dur sel β_k x₀ ω n_k - x_star)} := fun k ↦ by
      have hnot := Filter.not_eventually.mp hfreq
      have hex := (hnot.and_eventually
        (Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 2)))).exists
      obtain ⟨β_k, ⟨hbad, hmem⟩⟩ := hex
      push Not at hbad
      exact ⟨β_k, hmem, hbad⟩
    choose β hβ_Ioo n_seq hn_ge hbad_prob using hfreq_seq
    have hβ_mem (k : ℕ) : β k ∈ Set.Ioo (0 : ℝ) 1 := by
      have h1 : 1 / ((k : ℝ) + 2) ≤ 1 :=
        div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
      exact ⟨(hβ_Ioo k).1, (hβ_Ioo k).2.trans_le h1⟩
    have hβ_lim : Tendsto β atTop (𝓝 0) := by
      refine squeeze_zero (fun k ↦ (hβ_mem k).1.le) (fun k ↦ (hβ_Ioo k).2.le) ?_
      have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      exact h1.congr fun k ↦ by dsimp only [Function.comp_def]; push_cast; ring
    obtain ⟨hΔ_pos, hν_pos, hΔ_lim, hν_lim, hrat_lim, htyp_lim⟩ :=
      tendsto_measureReal_not_isBlockTypical hM hT_pos hβ_mem hβ_lim
    let s_sc : ℕ → ℝ := fun k ↦ Real.sqrt (Real.sqrt (Real.sqrt (β k)))
    let Δ : ℕ → ℝ := fun k ↦ (s_sc k) ^ 2
    let ν : ℕ → ℝ := s_sc
    obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp htyp_lim ε_prob hε_prob
    have hshift_exists (k : ℕ) (hk : K₁ ≤ k) :
        ∃ ω : ℕ → C,
          ρ < pairNorm (nacflIterFixed N h d_dur sel (β k) x₀ ω (n_seq k) - x_star) ∧
          IsBlockTypical μ T (Δ k) (ν k) (β k)
            ((TauCeti.Probability.shift C)^[n_seq k - ⌊T / β k⌋₊] ω) := by
      let m₀ : ℕ := ⌊T / β k⌋₊
      let n₀ : ℕ := n_seq k - m₀
      let A : Set (ℕ → C) := {ω |
        ρ < pairNorm (nacflIterFixed N h d_dur sel (β k) x₀ ω (n_seq k) - x_star)}
      let E : Set (ℕ → C) := {ω' | ¬ IsBlockTypical μ T (Δ k) (ν k) (β k) ω'}
      let B : Set (ℕ → C) := ((TauCeti.Probability.shift C)^[n₀])⁻¹' E
      have hE_meas : MeasurableSet E := by
        let L : ℕ := ⌊Δ k / β k⌋₊
        let B_cnt : ℕ := ⌈T / Δ k⌉₊
        let proj : (ℕ → C) → Fin (B_cnt * L) → C := fun ω' i ↦ ω' i.1
        have hproj : Measurable proj := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
        let extW : (Fin (B_cnt * L) → C) → ℕ → C := fun w t ↦
          if ht : t < B_cnt * L then w ⟨t, ht⟩ else hM.nonempty.some
        have heq : E = proj ⁻¹' {w : Fin (B_cnt * L) → C |
            ¬ IsBlockTypical μ T (Δ k) (ν k) (β k) (extW w)} := by
          ext ω'
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, E, isBlockTypical_iff, not_forall,
            L, B_cnt]
          constructor <;> rintro ⟨j, hj, hnot⟩ <;> refine ⟨j, hj, ?_⟩
          · refine fun hmem ↦ hnot ?_
            refine (Eq.mpr (congrArg (· ∈ TypicalSet μ L (ν k)) (funext fun i ↦ ?_)) hmem)
            have hlt : j * ⌊Δ k / β k⌋₊ + i.1 < B_cnt * L := by
              calc j * ⌊Δ k / β k⌋₊ + i.1
                  < j * L + L := Nat.add_lt_add_left i.2 _
                _ = (j + 1) * L := by ring
                _ ≤ B_cnt * L := Nat.mul_le_mul_right L hj
            dsimp only [extW, proj]
            split_ifs
            rfl
          · refine fun hmem ↦ hnot ?_
            refine (Eq.mpr (congrArg (· ∈ TypicalSet μ L (ν k)) (funext fun i ↦ ?_)) hmem)
            have hlt : j * ⌊Δ k / β k⌋₊ + i.1 < B_cnt * L := by
              calc j * ⌊Δ k / β k⌋₊ + i.1
                  < j * L + L := Nat.add_lt_add_left i.2 _
                _ = (j + 1) * L := by ring
                _ ≤ B_cnt * L := Nat.mul_le_mul_right L hj
            dsimp only [extW, proj]
            split_ifs
            rfl
        rw [heq]
        exact hproj (Set.to_countable _).measurableSet
      have hB_lt : P.real B < ε_prob := by
        have hB_eq : P.real B = P.real E := by
          rw [Measure.real, Measure.real]
          exact congrArg ENNReal.toReal
            ((hM.measurePreserving_shift_iterate n₀).measure_preimage hE_meas.nullMeasurableSet)
        have hk_dist := hK₁ k hk
        rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hk_dist
        exact hB_eq.symm ▸ hk_dist
      by_contra! hall
      have hsub : A ⊆ B := fun ω hωA ↦ by
        simp only [B, E, Set.mem_preimage, Set.mem_ofPred_eq]
        exact hall ω hωA
      have hA_le := measureReal_mono hsub (measure_ne_top P _)
      linarith [hbad_prob k, hA_le, hB_lt]
    choose ω_sh hω_sh_bad hω_sh_typ using fun k ↦ hshift_exists (k + K₁) (Nat.le_add_left K₁ k)
    let β' : ℕ → ℝ := fun k ↦ β (k + K₁)
    let m₀' : ℕ → ℕ := fun k ↦ ⌊T / β' k⌋₊
    let n₀' : ℕ → ℕ := fun k ↦ n_seq (k + K₁) - m₀' k
    let y' : ℕ → ℝ × ℝ := fun k ↦ nacflIterFixed N h d_dur sel (β' k) x₀ (ω_sh k) (n₀' k)
    let ω' : ℕ → ℕ → C := fun k ↦ (TauCeti.Probability.shift C)^[n₀' k] (ω_sh k)
    have hy'_mem (k : ℕ) : y' k ∈ Set.Icc r_lo r_hi ×ˢ Set.Icc d_lo d_hi :=
      nacflIterFixed_mem_box hass (fun e c ↦ (isGreedyNACFLSelector_iff.mp hsel e c).1)
        hr_lo hr_hi hd_bds ⟨(hβ_mem _).1.le, (hβ_mem _).2.le⟩ hx₀_box (ω_sh k) (n₀' k)
    obtain ⟨φ, _, x_lim, hx_cont, hx0_mem, _, hx_eq, hunif⟩ :=
      exists_subseq_isFFWTrajectory_of_blockTypical hass hd hM hT_pos hsel hr_pos hr_lo hr_hi
        hd_pos hd_bds (fun k ↦ hβ_mem (k + K₁)) (fun k ↦ hΔ_pos (k + K₁))
        (fun k ↦ hν_pos (k + K₁)) (hβ_lim.comp (tendsto_add_atTop_nat K₁))
        (hΔ_lim.comp (tendsto_add_atTop_nat K₁)) (hν_lim.comp (tendsto_add_atTop_nat K₁))
        (hrat_lim.comp (tendsto_add_atTop_nat K₁)) hy'_mem hω_sh_typ
    have hx_pos : ∀ s ∈ Set.Icc 0 T, 0 < (x_lim s).1 ∧ 0 < (x_lim s).2 := fun s hs ↦
      let hm := (hx_eq s hs).1
      ⟨hr_pos.trans_le hm.1.1, hd_pos.trans_le hm.2.1⟩
    obtain ⟨x_ext, hx_ext_traj, hx_ext_eq⟩ :=
      glue_isFFWTrajectory_of_integral_on_Icc hass hd hM hT_pos hx_cont hx_pos
        fun s hs ↦ (hx_eq s hs).2
    have hball_T : pairNorm (x_lim T - x_star) ≤ ρ / 2 := by
      have h1 := hball_box hx0_mem hx_ext_traj T le_rfl
      rwa [hx_ext_eq T ⟨hT_pos.le, le_rfl⟩] at h1
    obtain ⟨R₀, hR₀⟩ := Metric.tendsto_atTop.mp hunif (ρ / 2) (half_pos hρ)
    have hsup_lt : ⨆ s ∈ Set.Icc 0 T,
        pairNorm (nacflScaledProcess N h d_dur sel (β' (φ R₀)) (y' (φ R₀)) (ω' (φ R₀)) s -
          x_lim s) < ρ / 2 := by
      have h1 := hR₀ R₀ le_rfl
      rw [Real.dist_eq, sub_zero] at h1
      exact lt_of_le_of_lt (le_abs_self _) h1
    set r₀ := φ R₀
    have hpt_le : pairNorm (nacflScaledProcess N h d_dur sel (β' r₀) (y' r₀) (ω' r₀) T -
        x_lim T) ≤ ⨆ s ∈ Set.Icc 0 T,
          pairNorm (nacflScaledProcess N h d_dur sel (β' r₀) (y' r₀) (ω' r₀) s - x_lim s) := by
      refine (le_ciSup ?_ T).trans' (by rw [ciSup_pos ⟨hT_pos.le, le_rfl⟩])
      set B_sup := 2 * Real.sqrt (r_hi ^ 2 + d_hi ^ 2)
      refine ⟨B_sup, Set.forall_mem_range.mpr fun s ↦ ?_⟩
      by_cases hs0 : s ∈ Set.Icc 0 T
      · rw [ciSup_pos hs0]
        have hbox_norm (z : ℝ × ℝ) (hz : z ∈ Set.Icc r_lo r_hi ×ˢ Set.Icc d_lo d_hi) :
            pairNorm z ≤ Real.sqrt (r_hi ^ 2 + d_hi ^ 2) := by
          rw [pairNorm_def]
          exact Real.sqrt_le_sqrt (add_le_add
            (sq_le_sq' (by linarith [hr_pos.le, hz.1.1, hz.1.2]) hz.1.2)
            (sq_le_sq' (by linarith [hd_pos.le, hz.2.1, hz.2.2]) hz.2.2))
        have h1 : nacflScaledProcess N h d_dur sel (β' r₀) (y' r₀) (ω' r₀) s ∈
            Set.Icc r_lo r_hi ×ˢ Set.Icc d_lo d_hi := by
          rw [nacflScaledProcess_apply]
          exact nacflIterFixed_mem_box hass (fun e c ↦ (isGreedyNACFLSelector_iff.mp hsel e c).1)
            hr_lo hr_hi hd_bds ⟨(hβ_mem _).1.le, (hβ_mem _).2.le⟩ (hy'_mem r₀) (ω' r₀) _
        have h2 : x_lim s ∈ Set.Icc r_lo r_hi ×ˢ Set.Icc d_lo d_hi := (hx_eq s hs0).1
        have h1b := hbox_norm _ h1
        have h2b := hbox_norm _ h2
        have hsub : nacflScaledProcess N h d_dur sel (β' r₀) (y' r₀) (ω' r₀) s - x_lim s =
            nacflScaledProcess N h d_dur sel (β' r₀) (y' r₀) (ω' r₀) s + (-1 : ℝ) • x_lim s := by
          ext <;> simp [sub_eq_add_neg]
        rw [hsub]
        have htri : pairNorm (nacflScaledProcess N h d_dur sel (β' r₀) (y' r₀) (ω' r₀) s +
              (-1 : ℝ) • x_lim s) ≤
            pairNorm (nacflScaledProcess N h d_dur sel (β' r₀) (y' r₀) (ω' r₀) s) +
              pairNorm (x_lim s) :=
          (pairNorm_add_le _ _).trans_eq (by rw [pairNorm_smul, abs_neg, abs_one, one_mul])
        dsimp only [B_sup]; linarith
      · have : IsEmpty (s ∈ Set.Icc 0 T) := ⟨hs0⟩
        rw [Real.iSup_of_isEmpty]; positivity
    have hshift_eq : nacflScaledProcess N h d_dur sel (β' r₀) (y' r₀) (ω' r₀) T =
        nacflIterFixed N h d_dur sel (β' r₀) x₀ (ω_sh r₀) (n_seq (r₀ + K₁)) := by
      have hm_le : m₀' r₀ ≤ n_seq (r₀ + K₁) := by
        exact_mod_cast (Nat.floor_le (div_nonneg hT_pos.le (hβ_mem _).1.le)).trans
          (hn_ge (r₀ + K₁))
      rw [nacflScaledProcess_apply]
      change nacflIterFixed N h d_dur sel (β' r₀) (y' r₀) (ω' r₀) (m₀' r₀) = _
      rw [← nacflIterFixed_add N h d_dur sel (β' r₀) x₀ (ω_sh r₀) (n₀' r₀) (m₀' r₀),
        Nat.sub_add_cancel hm_le]
    have htri : pairNorm (nacflIterFixed N h d_dur sel (β' r₀) x₀ (ω_sh r₀) (n_seq (r₀ + K₁)) -
          x_star) ≤
        pairNorm (nacflScaledProcess N h d_dur sel (β' r₀) (y' r₀) (ω' r₀) T - x_lim T) +
          pairNorm (x_lim T - x_star) := by
      rw [← hshift_eq]
      have heq : nacflScaledProcess N h d_dur sel (β' r₀) (y' r₀) (ω' r₀) T - x_star =
          (nacflScaledProcess N h d_dur sel (β' r₀) (y' r₀) (ω' r₀) T - x_lim T) +
            (x_lim T - x_star) := by abel
      rw [heq]; exact pairNorm_add_le _ _
    linarith [hω_sh_bad r₀, hpt_le, hsup_lt, hball_T]
  refine ⟨T, hT_pos, hmain_nhds, fun β hβ_pos hβ_lim ↦ ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ_spec⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hmain_nhds (half_pos hε))
  obtain ⟨I₀, hI₀⟩ := Metric.tendsto_atTop.mp hβ_lim δ hδ_pos
  refine ⟨I₀, fun i hi ↦ ?_⟩
  have hβ_lt : β i < δ := by
    have h1 := hI₀ i hi
    rw [Real.dist_eq, sub_zero, abs_of_pos (hβ_pos i)] at h1
    exact h1
  have hbound : ∀ n : {n : ℕ // T / β i ≤ (n : ℝ)},
      P.real {ω : ℕ → C | ρ < pairNorm (nacflIterFixed N h d_dur sel (β i) x₀ ω n.1 - x_star)} ≤
        ε / 2 := fun n ↦ hδ_spec ⟨hβ_pos i, hβ_lt⟩ n.1 n.2
  have hne_sub : Nonempty {n : ℕ // T / β i ≤ (n : ℝ)} :=
    ⟨⟨⌈T / β i⌉₊, Nat.le_ceil _⟩⟩
  have hsup_ge : 0 ≤ ⨆ n : {n : ℕ // T / β i ≤ (n : ℝ)},
      P.real {ω : ℕ → C | ρ < pairNorm (nacflIterFixed N h d_dur sel (β i) x₀ ω n.1 - x_star)} :=
    Real.iSup_nonneg fun _ ↦ measureReal_nonneg
  have hsup_le : (⨆ n : {n : ℕ // T / β i ≤ (n : ℝ)},
      P.real {ω : ℕ → C | ρ < pairNorm (nacflIterFixed N h d_dur sel (β i) x₀ ω n.1 - x_star)}) ≤
      ε / 2 := ciSup_le hbound
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsup_ge]
  linarith

end UnboundedTail

/-! ### 2. Joint Non-Vacuity Witness Across All NAC-FL Hypotheses -/

/-- Joint non-vacuous instance simultaneously satisfying `ErrorSuffStatAssump`,
`StrictCommDelayAssump`, `MarkovNetworkAssump`, and `StrictPseudoconvexStationaryAssump` (with
explicit strictly positive 2-state Markov chain `C = Fin 2`, 1 client `m = 1`, linear map
`h(q) = q + 10`, strictly convex strictly decreasing communication delay `d_dur q c`, and
state-dependent durations) together with unbounded-tail NAC-FL asymptotic optimality. -/
theorem exists_nacfl_nonvacuous_instance :
    ∃ (q_max : ℝ) (N : (Fin 1 → ℝ) → ℝ) (h : ℝ → ℝ) (d_dur : (Fin 1 → ℝ) → Fin 2 → ℝ)
      (M : Matrix (Fin 2) (Fin 2) ℝ) (μ : Fin 2 → ℝ) (x₀ : ℝ × ℝ),
      ErrorSuffStatAssump 1 q_max N h ∧
      StrictCommDelayAssump 1 q_max h d_dur ∧
      (∃ hM : MarkovNetworkAssump (Fin 2) M μ,
        StrictPseudoconvexStationaryAssump (Fin 2) 1 q_max N h d_dur μ ∧
        0 < x₀.1 ∧ 0 < x₀.2 ∧
        (∃ π_star : Fin 2 → Fin 1 → ℝ, IsStationaryPolicy q_max π_star ∧
          ffwStationaryPoint q_max N h d_dur μ = (tildeR N h μ π_star, tildeD d_dur μ π_star) ∧
          IsMinOn (wctProxy N h d_dur μ) {π | IsStationaryPolicy q_max π} π_star) ∧
        (∀ {ρ : ℝ}, 0 < ρ → ∃ s_th > 0,
          (∀ {ε_prob : ℝ}, 0 < ε_prob →
            ∀ᶠ β : ℝ in 𝓝[>] (0 : ℝ), ∀ n : ℕ, s_th / β ≤ (n : ℝ) →
              hM.networkChainLaw.real {ω : ℕ → Fin 2 |
                ρ < pairNorm (nacflIterFixed N h d_dur (nacflGreedySel q_max N h d_dur) β x₀ ω n -
                  ffwStationaryPoint q_max N h d_dur μ)} ≤ ε_prob) ∧
          (∀ (β : ℕ → ℝ), (∀ i, 0 < β i) → Tendsto β atTop (𝓝 0) →
            Tendsto (fun i : ℕ ↦ ⨆ n : {n : ℕ // s_th / β i ≤ (n : ℝ)},
              hM.networkChainLaw.real {ω : ℕ → Fin 2 |
                ρ < pairNorm (nacflIterFixed N h d_dur (nacflGreedySel q_max N h d_dur)
                  (β i) x₀ ω n.1 - ffwStationaryPoint q_max N h d_dur μ)})
              atTop (𝓝 0)))) := by
  let q_max : ℝ := 1
  let N : (Fin 1 → ℝ) → ℝ := euclideanClientNorm 1
  let h : ℝ → ℝ := fun q ↦ q + 10
  let d_dur : (Fin 1 → ℝ) → Fin 2 → ℝ := fun q c ↦
    if c = 0 then (q 0 - 4) ^ 2 + 25 else (q 0 - 4) ^ 2 + 26
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.flipChainFinTwo
  let μ : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let x₀ : ℝ × ℝ := (21 / 2, 38)
  have hass : ErrorSuffStatAssump 1 q_max N h :=
    ⟨Nat.zero_lt_one, zero_lt_one, monotoneNorm_euclideanClientNorm 1,
      by norm_num [h], continuousOn_id.add continuousOn_const,
      fun x _ y _ hxy ↦ by dsimp [h]; linarith⟩
  have hM_sto := Matrix.isStochasticMatrix_flipChainFinTwo
  have hM_prim : M.IsPrimitive := ⟨hM_sto.nonneg, 1, Nat.zero_lt_one, fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [M, Matrix.flipChainFinTwo_apply]⟩
  obtain ⟨hM_irred, hM_aper⟩ := (Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic M).mp hM_prim
  have hM : MarkovNetworkAssump (Fin 2) M μ :=
    ⟨inferInstance, hM_sto, hM_irred, hM_aper,
      ⟨fun _ ↦ by norm_num [μ], by norm_num [Fin.sum_univ_two, μ]⟩,
      by rw [isStationaryMeasure_iff]; ext v
         fin_cases v <;> norm_num [Matrix.vecMul, dotProduct, Fin.sum_univ_two, M, μ,
           Matrix.flipChainFinTwo_apply]⟩
  have hinv_Icc {y : ℝ} (hy : y ∈ Set.Icc (h 0) (h q_max)) :
      scalarInv q_max h y = y - 10 := by
    have h1 : y - 10 ∈ Set.Icc 0 q_max := by
      dsimp only [h, q_max] at hy ⊢; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have := scalarInv_apply_self (q_max := q_max) zero_le_one hass.h_mono h1
    simpa [h] using this
  have hhd_form (c : Fin 2) {r : Fin 1 → ℝ} (hr : r ∈ RVecSet 1 h q_max) :
      d_dur (vecInv q_max h r) c =
        (if c = 0 then (25 : ℝ) else 26) + (r 0 - 14) ^ 2 := by
    have h0 := hinv_Icc (hr 0)
    dsimp only [d_dur]
    rw [vecInv_apply, h0]
    split_ifs <;> ring
  have hd_strict : StrictCommDelayAssump 1 q_max h d_dur := by
    refine StrictCommDelayAssump.mk' ⟨34, 42, by norm_num, by norm_num, fun q hq c ↦ ?_⟩ ?_ ?_ ?_
    · have h0 := (mem_compVecSet_iff.mp hq) 0
      dsimp only [d_dur]
      split_ifs <;> exact ⟨by nlinarith [h0.1, h0.2], by nlinarith [h0.1, h0.2]⟩
    · intro c
      dsimp only [d_dur]
      split_ifs <;> fun_prop
    · intro c
      refine ⟨convex_rVecSet 1 h q_max, fun r₁ hr₁ r₂ hr₂ hne a b ha hb hab ↦ ?_⟩
      have hr₁₂ : a • r₁ + b • r₂ ∈ RVecSet 1 h q_max :=
        (convex_rVecSet 1 h q_max) hr₁ hr₂ ha.le hb.le hab
      dsimp only
      rw [hhd_form c hr₁, hhd_form c hr₂, hhd_form c hr₁₂]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hne0 : r₁ 0 ≠ r₂ 0 :=
        fun h0 ↦ hne (funext fun j ↦ by rw [Fin.eq_zero j]; exact h0)
      have hsq_pos : 0 < a * b * (r₁ 0 - r₂ 0) ^ 2 :=
        mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne0))
      have hid : a * (25 + (r₁ 0 - 14) ^ 2) + b * (25 + (r₂ 0 - 14) ^ 2) -
          (25 + (a * r₁ 0 + b * r₂ 0 - 14) ^ 2) = a * b * (r₁ 0 - r₂ 0) ^ 2 := by
        rw [show b = 1 - a by linarith]; ring
      have hid2 : a * (26 + (r₁ 0 - 14) ^ 2) + b * (26 + (r₂ 0 - 14) ^ 2) -
          (26 + (a * r₁ 0 + b * r₂ 0 - 14) ^ 2) = a * b * (r₁ 0 - r₂ 0) ^ 2 := by
        rw [show b = 1 - a by linarith]; ring
      split_ifs <;> linarith
    · intro c r₁ hr₁ r₂ hr₂ hle hne
      rw [hhd_form c hr₁, hhd_form c hr₂]
      have hne0 : r₁ 0 ≠ r₂ 0 :=
        fun h0 ↦ hne (funext fun j ↦ by rw [Fin.eq_zero j]; exact h0)
      have hlt0 : r₁ 0 < r₂ 0 := lt_of_le_of_ne (hle 0) hne0
      have hr₁_Icc : r₁ 0 ∈ Set.Icc (10 : ℝ) 11 := by
        have h1 := hr₁ 0; dsimp only [h, q_max] at h1
        exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
      have hr₂_Icc : r₂ 0 ∈ Set.Icc (10 : ℝ) 11 := by
        have h1 := hr₂ 0; dsimp only [h, q_max] at h1
        exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
      split_ifs <;> nlinarith [hr₁_Icc.1, hr₁_Icc.2, hr₂_Icc.1, hr₂_Icc.2, hlt0]
  have hT_eq {r : Fin 2 → Fin 1 → ℝ} (hr : r ∈ RPolicyBox (Fin 2) 1 h q_max) :
      tildeT N h q_max d_dur μ r =
        (1 / 4 : ℝ) * ((r 0 0 + r 1 0) * (51 + (r 0 0 - 14) ^ 2 + (r 1 0 - 14) ^ 2)) := by
    rw [tildeT_eq_on_rPolicyBox hass d_dur μ hr, Fin.sum_univ_two, Fin.sum_univ_two]
    have hN0 : N (r 0) = r 0 0 := by
      dsimp only [N]
      rw [euclideanClientNorm_eq_sqrt_sum, Fin.sum_univ_one, Real.sqrt_sq]
      dsimp only [h] at hr
      linarith [(hr 0 0).1]
    have hN1 : N (r 1) = r 1 0 := by
      dsimp only [N]
      rw [euclideanClientNorm_eq_sqrt_sum, Fin.sum_univ_one, Real.sqrt_sq]
      dsimp only [h] at hr
      linarith [(hr 1 0).1]
    have hd0 := hhd_form 0 (hr 0)
    have hd1 := hhd_form 1 (hr 1)
    have h10 : ((1 : Fin 2) = 0) ↔ False := by decide
    simp only [h10, ↓reduceIte] at hd0 hd1
    rw [hN0, hN1, hd0, hd1]
    dsimp only [μ]
    ring
  have hstat : StrictPseudoconvexStationaryAssump (Fin 2) 1 q_max N h d_dur μ := by
    refine StrictPseudoconvexStationaryAssump.of_strictConvexOn ⟨convex_rPolicyBox _ _ _ _, ?_⟩
    intro x hx y hy hxy a b ha hb hab
    have hmid : a • x + b • y ∈ RPolicyBox (Fin 2) 1 h q_max :=
      (convex_rPolicyBox _ _ _ _) hx hy ha.le hb.le hab
    rw [hT_eq hx, hT_eq hy, hT_eq hmid]
    set x₀ := x 0 0; set x₁ := x 1 0
    set y₀ := y 0 0; set y₁ := y 1 0
    have hx₀_Icc : x₀ ∈ Set.Icc (10 : ℝ) 11 := by
      have h1 := hx 0 0; dsimp only [h, q_max] at h1; exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
    have hx₁_Icc : x₁ ∈ Set.Icc (10 : ℝ) 11 := by
      have h1 := hx 1 0; dsimp only [h, q_max] at h1; exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
    have hy₀_Icc : y₀ ∈ Set.Icc (10 : ℝ) 11 := by
      have h1 := hy 0 0; dsimp only [h, q_max] at h1; exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
    have hy₁_Icc : y₁ ∈ Set.Icc (10 : ℝ) 11 := by
      have h1 := hy 1 0; dsimp only [h, q_max] at h1; exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
    have hne_xy : (x₀ - y₀) ^ 2 + (x₁ - y₁) ^ 2 > 0 := by
      by_contra! hle
      have hsq0 : x₀ - y₀ = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x₁ - y₁)])
      have hsq1 : x₁ - y₁ = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x₀ - y₀)])
      have heq₀ : x 0 0 = y 0 0 := sub_eq_zero.mp hsq0
      have heq₁ : x 1 0 = y 1 0 := sub_eq_zero.mp hsq1
      exact hxy (funext fun c ↦ funext fun j ↦ by
        fin_cases c <;> rw [Fin.eq_zero j]
        · exact heq₀
        · exact heq₁)
    have ha_lt : a < 1 := by linarith
    set t : ℝ := (1 + a) / 3
    have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by dsimp only [t]; linarith, by dsimp only [t]; linarith⟩
    set m₀ : ℝ := (1 - t) * y₀ + t * x₀
    set m₁ : ℝ := (1 - t) * y₁ + t * x₁
    have hm₀_Icc : m₀ ∈ Set.Icc (10 : ℝ) 11 :=
      ⟨by nlinarith [hy₀_Icc.1, hx₀_Icc.1, ht_mem.1, ht_mem.2],
        by nlinarith [hy₀_Icc.2, hx₀_Icc.2, ht_mem.1, ht_mem.2]⟩
    have hm₁_Icc : m₁ ∈ Set.Icc (10 : ℝ) 11 :=
      ⟨by nlinarith [hy₁_Icc.1, hx₁_Icc.1, ht_mem.1, ht_mem.2],
        by nlinarith [hy₁_Icc.2, hx₁_Icc.2, ht_mem.1, ht_mem.2]⟩
    set d₀ : ℝ := x₀ - y₀
    set d₁ : ℝ := x₁ - y₁
    set A00 : ℝ := 6 * m₀ + 2 * m₁ - 56
    set A11 : ℝ := 2 * m₀ + 6 * m₁ - 56
    set B01 : ℝ := 2 * (m₀ + m₁ - 28)
    have hA00_pos : 24 ≤ A00 := by dsimp only [A00]; linarith [hm₀_Icc.1, hm₁_Icc.1]
    have hA11_pos : 24 ≤ A11 := by dsimp only [A11]; linarith [hm₀_Icc.1, hm₁_Icc.1]
    have hB_lo : -16 ≤ B01 := by dsimp only [B01]; linarith [hm₀_Icc.1, hm₁_Icc.1]
    have hB_hi : B01 ≤ -12 := by dsimp only [B01]; linarith [hm₀_Icc.2, hm₁_Icc.2]
    have hQ_pos : 0 < A00 * d₀ ^ 2 + 2 * B01 * d₀ * d₁ + A11 * d₁ ^ 2 := by
      have hsq_sum : 24 * (d₀ ^ 2 + d₁ ^ 2) + 2 * B01 * d₀ * d₁ ≤
          A00 * d₀ ^ 2 + 2 * B01 * d₀ * d₁ + A11 * d₁ ^ 2 := by
        nlinarith [sq_nonneg d₀, sq_nonneg d₁]
      have hB_sq : |2 * B01| ≤ 32 := by
        rw [abs_le]; constructor <;> linarith
      have hcross : -16 * (d₀ ^ 2 + d₁ ^ 2) ≤ 2 * B01 * d₀ * d₁ := by
        have h1 : |2 * B01 * d₀ * d₁| ≤ 32 * |d₀ * d₁| := by
          rw [mul_assoc (2 * B01), abs_mul]
          exact mul_le_mul_of_nonneg_right hB_sq (abs_nonneg _)
        have h2 : 2 * |d₀ * d₁| ≤ d₀ ^ 2 + d₁ ^ 2 := by
          rw [abs_mul]; nlinarith [sq_nonneg (|d₀| - |d₁|), sq_abs d₀, sq_abs d₁]
        have h3 : -(2 * B01 * d₀ * d₁) ≤ |2 * B01 * d₀ * d₁| := neg_le_abs _
        linarith
      linarith
    have hcubic : a * ((x₀ + x₁) * (51 + (x₀ - 14) ^ 2 + (x₁ - 14) ^ 2)) +
        b * ((y₀ + y₁) * (51 + (y₀ - 14) ^ 2 + (y₁ - 14) ^ 2)) -
        ((a * x₀ + b * y₀ + (a * x₁ + b * y₁)) *
          (51 + (a * x₀ + b * y₀ - 14) ^ 2 + (a * x₁ + b * y₁ - 14) ^ 2)) =
        (a * b / 2) * (A00 * d₀ ^ 2 + 2 * B01 * d₀ * d₁ + A11 * d₁ ^ 2) := by
      have hb_eq : b = 1 - a := by linarith
      rw [hb_eq]
      dsimp only [A00, A11, B01, d₀, d₁, m₀, m₁, t]
      ring
    have habQ_pos : 0 < (a * b / 2) * (A00 * d₀ ^ 2 + 2 * B01 * d₀ * d₁ + A11 * d₁ ^ 2) :=
      mul_pos (div_pos (mul_pos ha hb) two_pos) hQ_pos
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    change _ < a * ((1 / 4 : ℝ) * _) + b * ((1 / 4 : ℝ) * _)
    linarith
  have hmain := nacfl_asymptotic_optimality hass hd_strict hM hstat
    (x₀ := x₀) (by norm_num [x₀]) (isGreedyNACFLSelector_nacflGreedySel hass hd_strict.commDelay)
  exact ⟨q_max, N, h, d_dur, M, μ, x₀, hass, hd_strict, hM, hstat, by norm_num [x₀],
    by norm_num [x₀], hmain.1, hmain.2⟩

end Papers.arxiv_2301_04430
