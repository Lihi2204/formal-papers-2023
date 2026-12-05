module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicole Bäuerle, Tamara Göll, "Nash
   equilibria for relative investors with (non)linear price impact", arXiv:2303.18161v2,
   https://arxiv.org/abs/2303.18161, DOI: https://doi.org/10.1007/s11579-024-00356-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticCalculus.Girsanov

import PaperLib.Probability.StochasticIntegration.Elementary
import TauCeti.Probability.BrownianMotion.Integral.Elementary

/-!
# Dyadic Doubling-Strategy Separation Tools

This module constructs dyadic hitting-time doubling strategies for any continuous filtered Brownian
motion `(ℱ, W, P)` over a positive finite horizon `T > 0`. These strategies lie in
`LocallyBrownianIntegrable ℱ P` (hence in `IsAdmissibleStrategy`), maintain a fixed sign
`0 ≤ sgn * φ s ω`, have sample-pathwise bounded trajectories `P`-almost surely, and attain
`K ≤ hW.localItoIntegral φ T ω` `P`-almost surely for any prescribed threshold `K > 0`.

## Main declarations

* `Papers.«arxiv-2303.18161».doublingStrategyProc`
* `Papers.«arxiv-2303.18161».doublingStrategyProc_nonneg_mul`
* `Papers.«arxiv-2303.18161».doublingStrategyProc_locallyBrownianIntegrable_and_ito_ge`

## Source correspondence

* Supporting infrastructure for `revision.tex`
  (`arXiv:2303.18161v2`), Sections 3–5 (`\label{lemma:loesung_hilfsproblem}`,
  `\label{thm:solution}`, `\label{prop:sublinear}`, `\label{thm:price impact power constant}`).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_18161

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Finance
  TauCeti.Probability
open scoped ENNReal NNReal Topology


private def dyadicHorizonGrid (T : ℝ≥0) : ℕ → ℝ≥0
  | 0 => 0
  | m + 1 => (dyadicHorizonGrid T m + T) / 2

private lemma dyadicHorizonGrid_lt {T : ℝ≥0} (hT : 0 < T) (m : ℕ) : dyadicHorizonGrid T m < T := by
  induction m with
  | zero => simpa [dyadicHorizonGrid] using hT
  | succ m ih =>
    exact NNReal.coe_lt_coe.mp (by
      dsimp only [dyadicHorizonGrid]; rw [NNReal.coe_div, NNReal.coe_add, NNReal.coe_ofNat]
      linarith [NNReal.coe_lt_coe.mpr ih])

private lemma dyadicHorizonGrid_strictMono {T : ℝ≥0} (hT : 0 < T) :
    StrictMono (dyadicHorizonGrid T) :=
  strictMono_nat_of_lt_succ fun m ↦ NNReal.coe_lt_coe.mp (by
    dsimp only [dyadicHorizonGrid]; rw [NNReal.coe_div, NNReal.coe_add, NNReal.coe_ofNat]
    linarith [NNReal.coe_lt_coe.mpr (dyadicHorizonGrid_lt hT m)])

private def doublingState {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (K sgn : ℝ) : ℕ → Ω → ℝ
  | 0, _ => 0
  | m + 1, ω =>
      let prev := doublingState W T K sgn m ω
      let c := if prev < K then sgn * (K - prev) /
        Real.sqrt ((dyadicHorizonGrid T (m + 1) : ℝ) - dyadicHorizonGrid T m) else 0
      prev + c * (W (dyadicHorizonGrid T (m + 1)) ω - W (dyadicHorizonGrid T m) ω)

private def doublingCoeff {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (K sgn : ℝ)
    (m : ℕ) (ω : Ω) : ℝ :=
  if doublingState W T K sgn m ω < K then sgn * (K - doublingState W T K sgn m ω) /
    Real.sqrt ((dyadicHorizonGrid T (m + 1) : ℝ) - dyadicHorizonGrid T m) else 0

private lemma doublingState_succ_eq {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (K sgn : ℝ)
    (m : ℕ) (ω : Ω) :
    doublingState W T K sgn (m + 1) ω = doublingState W T K sgn m ω +
      doublingCoeff W T K sgn m ω *
        (W (dyadicHorizonGrid T (m + 1)) ω - W (dyadicHorizonGrid T m) ω) := rfl

private lemma doublingCoeff_zero_of_ge {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (K sgn : ℝ)
    {m k : ℕ} {ω : Ω} (h : K ≤ doublingState W T K sgn m ω) (hmk : m ≤ k) :
    doublingCoeff W T K sgn k ω = 0 := by
  have hk : K ≤ doublingState W T K sgn k ω := by
    induction k, hmk using Nat.le_induction with
    | base => exact h
    | succ k _ ih =>
      have hc0 : doublingCoeff W T K sgn k ω = 0 := by
        dsimp only [doublingCoeff]
        exact ite_eq_right_iff.mpr fun hlt ↦ absurd ih (not_le_of_gt hlt)
      rw [doublingState_succ_eq, hc0, zero_mul, add_zero]; exact ih
  dsimp only [doublingCoeff]; exact ite_eq_right_iff.mpr fun hlt ↦ absurd hk (not_le_of_gt hlt)

private lemma doublingCoeff_props {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 ‹_›} {W : ℝ≥0 → Ω → ℝ} [IsProbabilityMeasure P]
    (T : ℝ≥0) (K sgn : ℝ) (m : ℕ)
    (hS : StronglyMeasurable[ℱ (dyadicHorizonGrid T m)] (doublingState W T K sgn m) ∧
      MemLp (doublingState W T K sgn m) 2 P) :
    StronglyMeasurable[ℱ (dyadicHorizonGrid T m)] (doublingCoeff W T K sgn m) ∧
      MemLp (doublingCoeff W T K sgn m) 2 P := by
  let t := dyadicHorizonGrid T
  have hsm : StronglyMeasurable[ℱ (t m)] (doublingCoeff W T K sgn m) := by
    change StronglyMeasurable[ℱ (t m)] (fun ω ↦
      if doublingState W T K sgn m ω < K then sgn * (K - doublingState W T K sgn m ω) *
        (Real.sqrt ((t (m + 1) : ℝ) - t m))⁻¹ else 0)
    exact StronglyMeasurable.ite (measurableSet_lt hS.1.measurable measurable_const)
      (((stronglyMeasurable_const.sub hS.1).const_mul sgn).mul_const _) stronglyMeasurable_const
  refine ⟨hsm, (((memLp_const |K|).add hS.2.abs).mul_const
    (|sgn| / Real.sqrt ((t (m + 1) : ℝ) - t m))).mono'
    (hsm.mono (ℱ.le (t m))).aestronglyMeasurable (.of_forall fun ω ↦ ?_)⟩
  simp only [Real.norm_eq_abs, Pi.add_apply, Pi.abs_apply]; dsimp only [doublingCoeff]
  split_ifs
  · rw [abs_div, abs_mul, _root_.abs_of_nonneg (Real.sqrt_nonneg _)]
    calc |sgn| * |K - doublingState W T K sgn m ω| / Real.sqrt ((t (m + 1) : ℝ) - t m)
        ≤ |sgn| * (|K| + |doublingState W T K sgn m ω|) / Real.sqrt ((t (m + 1) : ℝ) - t m) := by
          gcongr; exact abs_sub K _
      _ = _ := by ring
  · rw [abs_zero]; exact mul_nonneg (add_nonneg (abs_nonneg K) (abs_nonneg _))
      (div_nonneg (abs_nonneg sgn) (Real.sqrt_nonneg _))

private lemma doublingState_props {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 ‹_›} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) {T : ℝ≥0} (hT : 0 < T) (K sgn : ℝ) (m : ℕ) :
    StronglyMeasurable[ℱ (dyadicHorizonGrid T m)] (doublingState W T K sgn m) ∧
      MemLp (doublingState W T K sgn m) 2 P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  induction m with
  | zero => exact ⟨stronglyMeasurable_const, MemLp.zero⟩
  | succ m ih =>
    let t := dyadicHorizonGrid T
    have htm := (dyadicHorizonGrid_strictMono hT (Nat.lt_succ_self m)).le
    obtain ⟨hc_sm_m, hc_memLp⟩ := doublingCoeff_props T K sgn m ih
    let c := doublingCoeff W T K sgn m
    have hW_sm : StronglyMeasurable[ℱ (t (m + 1))] (fun ω ↦ W (t (m + 1)) ω - W (t m) ω) :=
      (hW.adapted (t (m + 1))).stronglyMeasurable.sub
        ((hW.adapted (t m)).stronglyMeasurable.mono (ℱ.mono htm))
    rw [show doublingState W T K sgn (m + 1) = fun ω ↦ doublingState W T K sgn m ω +
        c ω * (W (t (m + 1)) ω - W (t m) ω) from
      funext fun ω ↦ doublingState_succ_eq W T K sgn m ω]
    exact ⟨(ih.1.mono (ℱ.mono htm)).add ((hc_sm_m.mono (ℱ.mono htm)).mul hW_sm),
      ih.2.add (hW.memLp_mul_sub htm hc_sm_m hc_memLp)⟩

private lemma doubling_ae_hit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 ‹_›} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) {T : ℝ≥0} (hT : 0 < T)
    {K sgn : ℝ} (hK : 0 < K) (hsgn : sgn ^ 2 = 1) :
    ∀ᵐ ω ∂P, ∃ m : ℕ, K ≤ doublingState W T K sgn m ω := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let t := dyadicHorizonGrid T
  let q : ℝ≥0∞ := gaussianReal 0 1 (Set.Iio 1)
  have hpos_ge : 0 < gaussianReal 0 1 (Set.Ici 1) := by
    by_contra h0
    have hvol := (gaussianReal_absolutelyContinuous' 0 one_ne_zero)
      (nonpos_iff_eq_zero.mp (not_lt.mp h0))
    rw [Real.volume_Ici] at hvol; exact absurd hvol (by simp)
  have hq_lt_one : q < 1 := (ENNReal.lt_add_right (measure_ne_top _ _) hpos_ge.ne').trans_eq (by
    rw [← measure_union (Set.Iio_disjoint_Ici le_rfl) measurableSet_Ici,
      Set.Iio_union_Ici, measure_univ])
  have hprob_lt (m : ℕ) : P {ω | doublingState W T K sgn m ω < K} = q ^ m := by
    induction m with
    | zero =>
      simp only [doublingState, pow_zero]
      rw [show {ω : Ω | (0 : ℝ) < K} = Set.univ from by ext; simp [hK], measure_univ]
    | succ m ih =>
      have hlt_m := dyadicHorizonGrid_strictMono hT (Nat.lt_succ_self m)
      let Δ : ℝ := (t (m + 1) : ℝ) - t m
      have hΔ_pos : 0 < Δ := sub_pos.mpr (NNReal.coe_lt_coe.mpr hlt_m)
      let U : Ω → ℝ := fun ω ↦ (sgn / Real.sqrt Δ) * (W (t (m + 1)) ω - W (t m) ω)
      have hU_law : HasLaw U (gaussianReal 0 1) P := by
        have hvar : NNReal.mk ((sgn / Real.sqrt Δ) ^ 2) (sq_nonneg _) * (t (m + 1) - t m) = 1 := by
          ext; rw [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_sub hlt_m.le]
          change (sgn / Real.sqrt Δ) ^ 2 * Δ = 1
          rw [div_pow, Real.sq_sqrt hΔ_pos.le, hsgn, one_div, inv_mul_cancel₀ hΔ_pos.ne']
        exact (⟨by fun_prop, by
          rw [gaussianReal_map_const_mul, mul_zero]; exact congrArg (gaussianReal 0) hvar⟩ :
          HasLaw (fun x : ℝ ↦ (sgn / Real.sqrt Δ) * x) (gaussianReal 0 1)
            (gaussianReal 0 (t (m + 1) - t m))).comp (hW.hasLaw_sub_of_le hlt_m.le)
      have hset_eq : {ω | doublingState W T K sgn (m + 1) ω < K} =
          {ω | doublingState W T K sgn m ω < K} ∩ {ω | U ω < 1} := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]; rw [doublingState_succ_eq]
        by_cases hprev : doublingState W T K sgn m ω < K
        · have heq : doublingState W T K sgn m ω +
              doublingCoeff W T K sgn m ω * (W (t (m + 1)) ω - W (t m) ω) =
              doublingState W T K sgn m ω + (K - doublingState W T K sgn m ω) * U ω := by
            dsimp only [doublingCoeff, U]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hprev h]; ring
          rw [heq]; exact ⟨fun hlt ↦ ⟨hprev, by nlinarith⟩, fun ⟨_, hU1⟩ ↦ by nlinarith⟩
        · have hge : K ≤ doublingState W T K sgn m ω := not_lt.mp hprev
          rw [show doublingCoeff W T K sgn m ω = 0 from
            ite_eq_right_iff.mpr fun h ↦ absurd h hprev, zero_mul, add_zero]
          exact ⟨fun hlt ↦ absurd hlt (not_lt.mpr hge), fun h ↦ absurd h.1 hprev⟩
      have hind := (Indep_iff _ _ _).1 (hW.indep_sub hlt_m.le)
        {ω | U ω < 1} {ω | doublingState W T K sgn m ω < K}
        ⟨(fun x : ℝ ↦ (sgn / Real.sqrt Δ) * x) ⁻¹' Set.Iio 1,
          measurableSet_Iio.preimage (measurable_const.mul measurable_id), rfl⟩
        (measurableSet_lt (doublingState_props hW hT K sgn m).1.measurable measurable_const)
      have hU_meas : P {ω | U ω < 1} = q := by
        rw [show {ω | U ω < 1} = U ⁻¹' Set.Iio 1 from rfl,
          ← Measure.map_apply_of_aemeasurable hU_law.aemeasurable measurableSet_Iio, hU_law.map_eq]
      rw [hset_eq, Set.inter_comm, hind, ih, hU_meas, pow_succ, mul_comm]
  exact ae_iff.mpr (by
    simpa only [not_exists, not_le, Set.ofPred_forall] using le_antisymm
      (le_of_tendsto_of_tendsto' tendsto_const_nhds
        (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq_lt_one) fun m ↦
        (measure_mono (Set.iInter_subset _ m)).trans_eq (hprob_lt m)) bot_le)

private def doublingStrategyTrunc {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (K sgn : ℝ)
    (N : ℕ) (s : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ m ∈ Finset.range N,
    if s ∈ Set.Ioc (dyadicHorizonGrid T m) (dyadicHorizonGrid T (m + 1)) then
      doublingCoeff W T K sgn m ω else 0

/-- Dyadic hitting-time doubling strategy process targeting `K ≤ (φ • W)_T` with fixed sign
`0 ≤ sgn * φ_s`. -/
def doublingStrategyProc {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (K sgn : ℝ)
    (s : ℝ≥0) (ω : Ω) : ℝ :=
  limUnder atTop (fun N ↦ doublingStrategyTrunc W T K sgn N s ω)

private lemma doublingStrategyProc_eq_trunc_of_ge {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    {K sgn : ℝ} {N : ℕ} {ω : Ω} (hN : K ≤ doublingState W T K sgn N ω) (s : ℝ≥0) :
    doublingStrategyProc W T K sgn s ω = doublingStrategyTrunc W T K sgn N s ω := by
  refine (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun M hNM ↦ ?_⟩)).limUnder_eq
  exact Finset.sum_subset (Finset.range_mono hNM) fun m _ hm ↦ by
    rw [doublingCoeff_zero_of_ge W T K sgn hN (not_lt.mp (Finset.mem_range.not.mp hm)), ite_self]

/-- Pointwise sign property `0 ≤ sgn * doublingStrategyProc W T K sgn s ω` whenever `sgn ^ 2 = 1`
and `0 < T`. -/
theorem doublingStrategyProc_nonneg_mul {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) {T : ℝ≥0} (hT : 0 < T)
    {K sgn : ℝ} (hsgn : sgn ^ 2 = 1) (s : ℝ≥0) (ω : Ω) :
    0 ≤ sgn * doublingStrategyProc W T K sgn s ω := by
  by_cases hs : ∃ m, s ∈ Set.Ioc (dyadicHorizonGrid T m) (dyadicHorizonGrid T (m + 1))
  · obtain ⟨m, hm⟩ := hs
    have heq : doublingStrategyProc W T K sgn s ω = doublingCoeff W T K sgn m ω := by
      refine (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨m + 1, fun N hN ↦ ?_⟩)).limUnder_eq
      dsimp only [doublingStrategyTrunc]; symm
      rw [Finset.sum_eq_single m (fun k _ hkm ↦ ite_eq_right_iff.mpr fun hk ↦ by
          rcases lt_or_gt_of_ne hkm with hlt | hgt
          · exact absurd hm.1 (not_lt_of_ge (hk.2.trans ((dyadicHorizonGrid_strictMono hT).monotone
              (Nat.succ_le_of_lt hlt))))
          · exact absurd hk.1 (not_lt_of_ge (hm.2.trans ((dyadicHorizonGrid_strictMono hT).monotone
              (Nat.succ_le_of_lt hgt)))))
        (fun hmem ↦ absurd (Finset.mem_range.mpr (Nat.lt_of_succ_le hN)) hmem)]
      exact ite_eq_left_iff.mpr fun h ↦ absurd hm h
    rw [heq]; dsimp only [doublingCoeff]; split_ifs with hlt
    · rw [← mul_div_assoc, ← mul_assoc, ← sq, hsgn, one_mul]
      exact div_nonneg (sub_pos.mpr hlt).le (Real.sqrt_nonneg _)
    · rw [mul_zero]
  · push Not at hs
    have h0 (N : ℕ) : doublingStrategyTrunc W T K sgn N s ω = 0 :=
      Finset.sum_eq_zero fun m _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hs m)
    simp only [doublingStrategyProc, h0, tendsto_const_nhds.limUnder_eq, mul_zero, le_refl]

/-- For any continuous filtered Brownian motion `(ℱ, W, P)`, positive horizon `T > 0`, target
`K > 0`, and `sgn ^ 2 = 1`, `φ = doublingStrategyProc W T K sgn` is locally Brownian-integrable,
satisfies `K ≤ hW.localItoIntegral φ T` `P`-a.s., and has pathwise bounded trajectories `P`-a.s. -/
theorem doublingStrategyProc_locallyBrownianIntegrable_and_ito_ge {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 ‹_›} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {T : ℝ≥0} (hT : 0 < T) {K sgn : ℝ} (hK : 0 < K) (hsgn : sgn ^ 2 = 1) :
    let φ := doublingStrategyProc W T K sgn
    LocallyBrownianIntegrable ℱ P φ ∧
      (∀ᵐ ω ∂P, K ≤ hW.localItoIntegral φ T ω) ∧
      (∀ᵐ ω ∂P, ∃ B : ℝ, 0 ≤ B ∧ ∀ s, |φ s ω| ≤ B) := by
  intro φ; have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hhit := doubling_ae_hit hW hT hK hsgn
  have htrunc_simp (N : ℕ) : doublingStrategyTrunc W T K sgn N =
      simpleHolding (dyadicHorizonGrid T) N (doublingCoeff W T K sgn) :=
    funext fun s ↦ funext fun ω ↦ by
      simp only [doublingStrategyTrunc, simpleHolding_def, Set.indicator_apply]
  have htrunc_bi (N : ℕ) : BrownianIntegrable ℱ P (doublingStrategyTrunc W T K sgn N) :=
    htrunc_simp N ▸ brownianIntegrable_simpleHolding
      (fun j _ ↦ (doublingCoeff_props T K sgn j (doublingState_props hW hT K sgn j)).1)
      (fun j _ ↦ (doublingCoeff_props T K sgn j (doublingState_props hW hT K sgn j)).2)
  have hbound_of_hit {N : ℕ} {ω : Ω} (hN : K ≤ doublingState W T K sgn N ω) (s : ℝ≥0) :
      |φ s ω| ≤ ∑ m ∈ Finset.range N, |doublingCoeff W T K sgn m ω| := by
    rw [show φ s ω = doublingStrategyTrunc W T K sgn N s ω from
      doublingStrategyProc_eq_trunc_of_ge W T hN s]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦ by
      split_ifs; exacts [le_rfl, by simp])
  have hadm : LocallyBrownianIntegrable ℱ P φ := by
    refine ⟨let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
        StronglyMeasurable.limUnder fun N ↦ (htrunc_bi N).isStronglyPredictable, ?_⟩
    filter_upwards [hhit] with ω ⟨N, hN⟩ U
    rw [show (fun s ↦ φ s ω) = fun s ↦ doublingStrategyTrunc W T K sgn N s ω from
      funext fun s ↦ doublingStrategyProc_eq_trunc_of_ge W T hN s]
    rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
    refine MemLp.of_bound (Finset.measurable_fun_sum _ fun _ _ ↦
        Measurable.ite measurableSet_Ioc measurable_const measurable_const).aestronglyMeasurable
      (∑ m ∈ Finset.range N, |doublingCoeff W T K sgn m ω|) (.of_forall fun s ↦
        (Real.norm_eq_abs _).trans_le (by
          simpa only [show φ s ω = doublingStrategyTrunc W T K sgn N s ω from
            doublingStrategyProc_eq_trunc_of_ge W T hN s] using hbound_of_hit hN s))
  have hsg (N : ℕ) (ω : Ω) : simpleGains (dyadicHorizonGrid T) N (doublingCoeff W T K sgn) W T ω =
      doublingState W T K sgn N ω := by
    rw [simpleGains_def]
    induction N with
    | zero => simp [doublingState]
    | succ N ih =>
      rw [Finset.sum_range_succ, doublingState_succ_eq, ih,
        min_eq_left (dyadicHorizonGrid_lt hT (N + 1)).le,
        min_eq_left (dyadicHorizonGrid_lt hT N).le]
  have hito_eq (N : ℕ) : hW.itoIntegral (doublingStrategyTrunc W T K sgn N) T =ᵐ[P]
      doublingState W T K sgn N := by
    filter_upwards [(hW.itoIntegral_simpleHolding_indist hc (τ := dyadicHorizonGrid T) (n := N)
      (a := doublingCoeff W T K sgn)
      ((dyadicHorizonGrid_strictMono hT).monotone.monotoneOn (Set.Iic N))
      (fun j _ ↦ (doublingCoeff_props T K sgn j (doublingState_props hW hT K sgn j)).1)
      (fun j _ ↦ (doublingCoeff_props T K sgn j (doublingState_props hW hT K sgn j)).2)).ae_eq_eval
        T] with ω hω
    rw [← htrunc_simp] at hω; rw [hω, hsg N ω]
  refine ⟨hadm, ?_, hhit.mono fun ω ⟨N, hN⟩ ↦
      ⟨∑ m ∈ Finset.range N, |doublingCoeff W T K sgn m ω|,
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, hbound_of_hit hN⟩⟩
  filter_upwards [hhit, ae_all_iff.mpr fun N ↦
      hW.localItoIntegral_eq_itoIntegral_on_event_ae hc hadm (htrunc_bi N) T,
      ae_all_iff.mpr hito_eq] with ω ⟨N, hN⟩ hloc hsgN
  rw [hloc N fun s _ ↦ doublingStrategyProc_eq_trunc_of_ge W T hN s, hsgN N]; exact hN

end Papers.arxiv_2303_18161

end
