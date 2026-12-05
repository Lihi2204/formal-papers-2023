module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Remco van der Hofstad, Bas Lodewijks,
   "Long-range first-passage percolation on the torus", arXiv:2311.16088,
   https://arxiv.org/abs/2311.16088. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_16088.ExplorationStep

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Long-Range First-Passage Percolation on the Torus: Growth Rate and Gumbel Fluctuations

This module builds on `Papers.«arxiv-2311.16088».ExplorationStep` to formalize in Lean with
standard Lean axioms the harmonic exponential distribution, the Yule expected ball-size upper
bound, and the Gumbel distributional fluctuations and convergence in probability of intermediate
discovery times from Remco van der Hofstad and Bas Lodewijks, *Long-range first-passage
percolation on the torus*, `arXiv:2311.16088`:

1. **Harmonic exponential cumulative distribution and Gumbel limit**: exact cumulative distribution
   `measureReal_harmonic_exp_sum_le` for `∑ j : Fin k, Z_j / (j + 1)` under i.i.d. unit-rate
   exponential variables and pointwise convergence `tendsto_harmonic_exp_cdf_gumbel` to
   `TauCeti.Probability.gumbelMeasure 0 1`.
2. **Discovery-time increment decomposition and Yule ball expectation bound**: almost-sure
   increment representation `ae_discoveryTime_eq_sum_explorationIncrement_div`, stochastic upper
   cumulative distribution bound `measureReal_discoveryTime_le_le`, and expected ball-size bound
   `expected_card_fppBall_le`.
3. **Distributional Gumbel fluctuations and convergence in probability of discovery times**:
   `tendstoInDistribution_discoveryTime_gumbel`, `tendstoInDistribution_discoveryTime_pow`, and
   `tendstoInProbability_discoveryTime_pow`.

## Main declarations

* `Papers.«arxiv-2311.16088».measureReal_harmonic_exp_sum_le`,
  `Papers.«arxiv-2311.16088».tendsto_harmonic_exp_cdf_gumbel`
* `Papers.«arxiv-2311.16088».ae_discoveryTime_eq_sum_explorationIncrement_div`,
  `Papers.«arxiv-2311.16088».measureReal_discoveryTime_le_le`,
  `Papers.«arxiv-2311.16088».expected_card_fppBall_le`
* `Papers.«arxiv-2311.16088».tendstoInDistribution_discoveryTime_gumbel`,
  `Papers.«arxiv-2311.16088».tendstoInDistribution_discoveryTime_pow`,
  `Papers.«arxiv-2311.16088».tendstoInProbability_discoveryTime_pow`

## Source correspondence

* Section 2.1 (`sec:birth`, eq. `stochastic-bounds`): `measureReal_harmonic_exp_sum_le`,
  `measureReal_discoveryTime_le_le`.
* Section 2.2 (`sec-growth-rate-CTBP`, `lemma:tauk`, eq. `eq:tauinp`):
  `tendstoInDistribution_discoveryTime_gumbel`, `tendstoInDistribution_discoveryTime_pow`,
  `tendstoInProbability_discoveryTime_pow`.
* Section 3.1 (`sec-typical`, eq. `eq:expballsize`): `expected_card_fppBall_le`.
-/

public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology Papers.arxiv_2311_16088

namespace Papers.arxiv_2311_16088

/-! ### 1. Exact Harmonic Exponential CDF and Gumbel Convergence -/

private theorem measurable_harmonic_sum (k : ℕ) :
    Measurable fun z : Fin k → ℝ ↦ ∑ j : Fin k, z j / ((j.1 : ℝ) + 1) :=
  Finset.measurable_sum _ fun j _ ↦
    (measurable_pi_apply (X := fun _ : Fin k ↦ ℝ) j).div_const ((j.1 : ℝ) + 1)

private theorem hasLaw_measureReal_preimage {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {P : Measure Ω} {μ : Measure α} {X : Ω → α}
    (hX : HasLaw X μ P) {s : Set α} (hs : MeasurableSet s) :
    P.real (X ⁻¹' s) = μ.real s := by
  rw [← hX.map_eq, measureReal_def, measureReal_def,
    Measure.map_apply_of_aemeasurable hX.aemeasurable hs]

private theorem harmonic_integrand_algebra (k : ℕ) (t y : ℝ) :
    Real.exp (-y) * (1 - Real.exp (-(t - y / ((k : ℝ) + 1)))) ^ k =
      Real.exp (-y / ((k : ℝ) + 1)) * (Real.exp (-y / ((k : ℝ) + 1)) - Real.exp (-t)) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h1 : Real.exp (-y / ((k : ℝ) + 1)) *
      (1 - Real.exp (-(t - y / ((k : ℝ) + 1)))) =
      Real.exp (-y / ((k : ℝ) + 1)) - Real.exp (-t) := by
    rw [mul_sub, mul_one, ← Real.exp_add]
    congr 2; ring
  have hpow : (Real.exp (-y / ((k : ℝ) + 1))) ^ k *
      (1 - Real.exp (-(t - y / ((k : ℝ) + 1)))) ^ k =
      (Real.exp (-y / ((k : ℝ) + 1)) - Real.exp (-t)) ^ k := by
    rw [← mul_pow, h1]
  have hexp_y : Real.exp (-y) =
      Real.exp (-y / ((k : ℝ) + 1)) * (Real.exp (-y / ((k : ℝ) + 1))) ^ k := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; field_simp
    ring
  rw [hexp_y, mul_assoc, hpow]

private theorem hasDerivAt_harmonic_primitive (k : ℕ) (t y : ℝ) :
    HasDerivAt
      (fun w : ℝ ↦ -(Real.exp (-w / ((k : ℝ) + 1)) - Real.exp (-t)) ^ (k + 1))
      (Real.exp (-y / ((k : ℝ) + 1)) * (Real.exp (-y / ((k : ℝ) + 1)) - Real.exp (-t)) ^ k)
      y := by
  have hk_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hlin : HasDerivAt (fun w : ℝ ↦ -w / ((k : ℝ) + 1)) (-1 / ((k : ℝ) + 1)) y := by
    simpa [neg_div] using (hasDerivAt_id y).neg.div_const ((k : ℝ) + 1)
  have hexp : HasDerivAt (fun w : ℝ ↦ Real.exp (-w / ((k : ℝ) + 1)) - Real.exp (-t))
      (Real.exp (-y / ((k : ℝ) + 1)) * (-1 / ((k : ℝ) + 1))) y := by
    simpa using (Real.hasDerivAt_exp _).comp y hlin |>.sub_const (Real.exp (-t))
  have hpow := (hexp.pow (k + 1)).neg
  refine hpow.congr_deriv ?_
  push_cast
  field_simp

/-- Exact cumulative distribution function of the harmonic exponential sum
`∑ j : Fin k, Z_j / (j + 1)` under i.i.d. unit-rate exponential coordinates: for every `k : ℕ`
and `t ≥ 0`, its `Measure.pi`-probability of lying in `(-∞, t]` equals `(1 - exp (-t)) ^ k`. -/
theorem measureReal_harmonic_exp_sum_le (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin k ↦ expMeasure 1).real
      {z : Fin k → ℝ | ∑ j : Fin k, z j / ((j.1 : ℝ) + 1) ≤ t} =
      (1 - Real.exp (-t)) ^ k := by
  induction k generalizing t with
  | zero =>
    have hset : {z : Fin 0 → ℝ | ∑ j : Fin 0, z j / ((j.1 : ℝ) + 1) ≤ t} = Set.univ := by
      ext z; simp [ht]
    rw [hset, probReal_univ, pow_zero]
  | succ k ih =>
    let μ_k : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k ↦ expMeasure 1
    let eqv := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) (Fin.last k)
    have hmp : MeasurePreserving eqv
        (Measure.pi fun _ : Fin (k + 1) ↦ expMeasure 1)
        ((expMeasure 1).prod μ_k) := by
      simpa [eqv, μ_k] using
        measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ expMeasure 1) (Fin.last k)
    let S_set : Set (Fin (k + 1) → ℝ) :=
      {z | ∑ j : Fin (k + 1), z j / ((j.1 : ℝ) + 1) ≤ t}
    have hS_meas : MeasurableSet S_set :=
      measurableSet_le (measurable_harmonic_sum (k + 1)) measurable_const
    let P_set : Set (ℝ × (Fin k → ℝ)) :=
      {yz | (∑ j : Fin k, yz.2 j / ((j.1 : ℝ) + 1)) + yz.1 / ((k : ℝ) + 1) ≤ t}
    have hP_meas : MeasurableSet P_set := by
      refine measurableSet_le ?_ measurable_const
      exact ((measurable_harmonic_sum k).comp measurable_snd).add
        (measurable_fst.div_const (((k : ℝ) + 1)))
    have hpre : eqv.symm ⁻¹' S_set = P_set := by
      ext ⟨y, z'⟩
      simp only [Set.mem_preimage, S_set, P_set, Set.mem_ofPred_eq]
      have hpair : eqv (eqv.symm (y, z')) = (y, z') := eqv.apply_symm_apply (y, z')
      have hlast : (eqv.symm (y, z')) (Fin.last k) = y := congrArg Prod.fst hpair
      have hcast : ∀ j : Fin k, (eqv.symm (y, z')) j.castSucc = z' j := fun j ↦ by
        rw [← Fin.succAbove_last]; exact congr_fun (congrArg Prod.snd hpair) j
      have hsum : (∑ j : Fin (k + 1), (eqv.symm (y, z')) j / ((j.1 : ℝ) + 1)) =
          (∑ j : Fin k, z' j / ((j.1 : ℝ) + 1)) + y / ((k : ℝ) + 1) := by
        rw [Fin.sum_univ_castSucc]
        simp_rw [hcast, Fin.val_castSucc, hlast, Fin.val_last]
      rw [hsum]
    rw [← hmp.symm.measureReal_preimage hS_meas.nullMeasurableSet, hpre,
      measureReal_def, Measure.prod_apply hP_meas,
      toReal_lintegral_measure_prodMk (expMeasure 1) μ_k hP_meas,
      TauCeti.Probability.integral_expMeasure_eq_integral_Ioi one_pos]
    simp only [one_mul, smul_eq_mul]
    let B : ℝ := ((k : ℝ) + 1) * t
    have hB_nn : 0 ≤ B := by positivity
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hslice : ∀ y : ℝ, (μ_k (Prod.mk y ⁻¹' P_set)).toReal =
        if y ≤ B then (1 - Real.exp (-(t - y / ((k : ℝ) + 1)))) ^ k else 0 := fun y ↦ by
      have hpre_y : Prod.mk y ⁻¹' P_set =
          {z' : Fin k → ℝ | ∑ j : Fin k, z' j / ((j.1 : ℝ) + 1) ≤ t - y / ((k : ℝ) + 1)} := by
        ext z'; simp only [Set.mem_preimage, P_set, Set.mem_ofPred_eq]; constructor <;> intro h <;>
          linarith
      rw [hpre_y, ← measureReal_def]
      split_ifs with hyB
      · have h_nonneg : 0 ≤ t - y / ((k : ℝ) + 1) := by
          rw [sub_nonneg, div_le_iff₀ hk1_pos]; linarith
        exact ih h_nonneg
      · have h_neg : t - y / ((k : ℝ) + 1) < 0 := by
          rw [sub_lt_zero, lt_div_iff₀ hk1_pos]; linarith
        have hnull : μ_k {z' : Fin k → ℝ |
            ∑ j : Fin k, z' j / ((j.1 : ℝ) + 1) ≤ t - y / ((k : ℝ) + 1)} = 0 := by
          refine measure_mono_null (fun z' hz' ↦ ?_) (ae_iff.mp expMeasure_one_ae_pos_all)
          intro hpos
          have hsum_nn : 0 ≤ ∑ j : Fin k, z' j / ((j.1 : ℝ) + 1) :=
            Finset.sum_nonneg fun j _ ↦ div_nonneg (hpos j).le (by positivity)
          linarith [Set.mem_ofPred.mp hz']
        simp [measureReal_def, hnull]
    simp_rw [hslice]
    have hsplit_Ioi : Ioi (0 : ℝ) = Ioc 0 B ∪ Ioi B := (Ioc_union_Ioi_eq_Ioi hB_nn).symm
    have hdisj : Disjoint (Ioc (0 : ℝ) B) (Ioi B) := Ioc_disjoint_Ioi le_rfl
    let g : ℝ → ℝ := fun y ↦
      Real.exp (-y) * if y ≤ B then (1 - Real.exp (-(t - y / ((k : ℝ) + 1)))) ^ k else 0
    have hg_Ioc : IntegrableOn g (Ioc 0 B) volume := by
      have hcont : ContinuousOn
          (fun y : ℝ ↦ Real.exp (-y) * (1 - Real.exp (-(t - y / ((k : ℝ) + 1)))) ^ k)
          (Icc 0 B) := by fun_prop
      refine (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun
        (fun y hy ↦ ?_) measurableSet_Ioc
      simp [g, hy.2]
    have hg_Ioi : IntegrableOn g (Ioi B) volume := by
      have h0 : IntegrableOn (fun _ : ℝ ↦ (0 : ℝ)) (Ioi B) volume := integrableOn_zero
      exact h0.congr_fun (fun y hy ↦ by simp [g, not_le.mpr (mem_Ioi.mp hy)]) measurableSet_Ioi
    change ∫ y in Ioi 0, g y = (1 - Real.exp (-t)) ^ (k + 1)
    rw [hsplit_Ioi, setIntegral_union hdisj measurableSet_Ioi hg_Ioc hg_Ioi]
    have hzero_tail : ∫ y in Ioi B, g y = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by simp [g, not_le.mpr (mem_Ioi.mp hy)]
    have hbody : ∫ y in Ioc 0 B, g y =
        ∫ y in (0 : ℝ)..B,
          Real.exp (-y / ((k : ℝ) + 1)) *
            (Real.exp (-y / ((k : ℝ) + 1)) - Real.exp (-t)) ^ k := by
      rw [intervalIntegral.integral_of_le hB_nn]
      refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
      dsimp [g]
      rw [ite_eq_left hy.2, harmonic_integrand_algebra]
    rw [hzero_tail, add_zero, hbody]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun w : ℝ ↦ -(Real.exp (-w / ((k : ℝ) + 1)) - Real.exp (-t)) ^ (k + 1))
      (f' := fun y : ℝ ↦ Real.exp (-y / ((k : ℝ) + 1)) *
        (Real.exp (-y / ((k : ℝ) + 1)) - Real.exp (-t)) ^ k)
      (fun y _ ↦ hasDerivAt_harmonic_primitive k t y)
      ((by fun_prop : Continuous fun y : ℝ ↦
        Real.exp (-y / ((k : ℝ) + 1)) *
          (Real.exp (-y / ((k : ℝ) + 1)) - Real.exp (-t)) ^ k).intervalIntegrable 0 B)
    rw [hftc]
    have htop : -B / ((k : ℝ) + 1) = -t := by
      dsimp [B]; field_simp
    rw [htop, sub_self, zero_pow (Nat.succ_ne_zero k), neg_zero, zero_sub, neg_neg]
    simp

private theorem tendsto_one_add_div_pow_exp (a : ℝ) :
    Tendsto (fun k : ℕ ↦ (1 + a / (k : ℝ)) ^ k) atTop (𝓝 (Real.exp a)) := by
  by_cases ha : a = 0
  · subst ha; simp
  · have hinv : Tendsto (fun k : ℕ ↦ a / (k : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hderiv := (hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_log one_ne_zero))
    have hmap : Tendsto (fun k : ℕ ↦ 1 + a / (k : ℝ)) atTop (𝓝[≠] 1) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨by simpa using tendsto_const_nhds.add hinv, ?_⟩
      filter_upwards [eventually_gt_atTop 0] with k hk
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, add_eq_left, div_eq_zero_iff, ha,
        Nat.cast_eq_zero, hk.ne', or_self, not_false_eq_true]
    have hslope := hderiv.comp hmap
    have hprod : Tendsto (fun k : ℕ ↦ (k : ℝ) * Real.log (1 + a / (k : ℝ))) atTop (𝓝 a) := by
      have hmul := hslope.const_mul a
      rw [inv_one, mul_one] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with k hk
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
      change a * slope Real.log 1 (1 + a / (k : ℝ)) = _
      rw [slope_def_field, Real.log_one, sub_zero, add_sub_cancel_left]
      field_simp [ha]
    have hexp := (Real.continuous_exp.tendsto a).comp hprod
    refine hexp.congr' ?_
    have hpos : ∀ᶠ k : ℕ in atTop, 0 < 1 + a / (k : ℝ) :=
      (tendsto_const_nhds.add hinv).eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1 + 0))
    filter_upwards [hpos] with k hk
    dsimp only [Function.comp_apply]
    rw [Real.exp_nat_mul, Real.exp_log hk]

/-- Pointwise Gumbel convergence of the shifted harmonic exponential cumulative distribution:
`(1 - exp (-(x + log k))) ^ k → cdf (gumbelMeasure 0 1) x` as `k → ∞` for every `x : ℝ`. -/
theorem tendsto_harmonic_exp_cdf_gumbel (x : ℝ) :
    Tendsto (fun k : ℕ ↦ (1 - Real.exp (-(x + Real.log (k : ℝ)))) ^ k) atTop
      (𝓝 (cdf (TauCeti.Probability.gumbelMeasure 0 1) x)) := by
  have hcdf : cdf (TauCeti.Probability.gumbelMeasure 0 1) x = Real.exp (-Real.exp (-x)) := by
    rw [TauCeti.Probability.cdf_gumbelMeasure_eq zero_lt_one 0 x]
    simp
  rw [hcdf]
  refine (tendsto_one_add_div_pow_exp (-Real.exp (-x))).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  congr 1
  rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log hk_pos]
  ring

/-! ### 2. Discovery-Time Increment Identity, Upper CDF Bound, and Yule Ball Expectation Bound -/

/-- Deterministic telescoping representation of `discoveryTime p α E v k` in terms of
`explorationIncrement` and `explorationRate` when edge weights are nonnegative and transmission
times from `v` are injective. -/
theorem discoveryTime_eq_sum_explorationIncrement_div_of_injective {d m : ℕ} [NeZero m]
    {p : ℝ≥0∞} (hp : 1 ≤ p) (α : ℝ) {E : TorusEdge d m → ℝ} (hE : ∀ e, 0 ≤ E e)
    {v : DiscreteTorus d m} (hinj : Function.Injective (transmissionTime p α E v))
    {k : ℕ} (hk : k < m ^ d) :
    discoveryTime p α E v k =
      ∑ j : Fin k,
        explorationIncrement p α E v j.1 /
          explorationRate p α (fppBall p α E v (discoveryTime p α E v j.1)) := by
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
  have htele : discoveryTime p α E v k - discoveryTime p α E v 0 =
      ∑ j ∈ Finset.range k, (discoveryTime p α E v (j + 1) - discoveryTime p α E v j) :=
    (Finset.sum_range_sub (fun j ↦ discoveryTime p α E v j) k).symm
  rw [discoveryTime_zero hm1 hE v, sub_zero, ← Fin.sum_univ_eq_sum_range] at htele
  rw [htele]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj_lt : j.1 < m ^ d := j.2.trans hk
  have hcard := card_fppBall_eq_of_injective_discoveryTime hE hinj hj_lt
  have hne : (fppBall p α E v (discoveryTime p α E v j.1)).Nonempty :=
    Finset.card_pos.mp (by omega)
  have hrate_pos : 0 < explorationRate p α (fppBall p α E v (discoveryTime p α E v j.1)) :=
    explorationRate_pos hp α hne (by omega)
  rw [explorationIncrement_def, mul_div_cancel_left₀ _ hrate_pos.ne']

/-- Almost-sure telescoping identity expressing `discoveryTime` as the sum of unit-rate exponential
increments divided by the random exploration rates `Λ_j`. -/
theorem ae_discoveryTime_eq_sum_explorationIncrement_div {d m : ℕ} [NeZero m]
    {p : ℝ≥0∞} (hp : 1 ≤ p) (α : ℝ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : TorusEdge d m → Ω → ℝ} (hE : IsIidRateOneExp P E)
    (v : DiscreteTorus d m) {k : ℕ} (hk : k < m ^ d) :
    ∀ᵐ ω ∂P,
      discoveryTime p α (fun e ↦ E e ω) v k =
        ∑ j : Fin k,
          explorationIncrement p α (fun e ↦ E e ω) v j.1 /
            explorationRate p α
              (fppBall p α (fun e ↦ E e ω) v (discoveryTime p α (fun e ↦ E e ω) v j.1)) := by
  filter_upwards [hE.ae_nonneg, ae_injective_transmissionTime hp α hE] with ω hnn hinj
  exact discoveryTime_eq_sum_explorationIncrement_div_of_injective hp α hnn (hinj v) hk

private theorem torusRateSum_nonneg {d m : ℕ} [NeZero m] {p : ℝ≥0∞} (hp : 1 ≤ p) (α : ℝ) :
    0 ≤ torusRateSum d m p α := by
  rw [torusRateSum_def]
  exact Finset.sum_nonneg fun u _ ↦ Real.rpow_nonneg (torusNorm_nonneg hp u) (-α)

/-- Stochastic domination upper bound on the cumulative distribution of `discoveryTime`:
for `k < m ^ d` and `t ≥ 0`, `P(τ_k ≤ t) ≤ (1 - exp (-R_n * t)) ^ k`. -/
theorem measureReal_discoveryTime_le_le {d m : ℕ} [NeZero m] {p : ℝ≥0∞} (hp : 1 ≤ p) (α : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E : TorusEdge d m → Ω → ℝ} (hE : IsIidRateOneExp P E)
    (v : DiscreteTorus d m) {k : ℕ} (hk : k < m ^ d) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | discoveryTime p α (fun e ↦ E e ω) v k ≤ t} ≤
      (1 - Real.exp (-torusRateSum d m p α * t)) ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · rw [pow_zero, measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  · have hmd : 1 < m ^ d := lt_of_le_of_lt hk_pos hk
    have hd : 1 ≤ d := Nat.pos_of_ne_zero fun hd0 ↦ by subst hd0; simp at hmd
    have hm : 2 ≤ m := by
      by_contra! hm1
      have hm_eq : m = 1 := le_antisymm (by omega) (Nat.pos_of_ne_zero (NeZero.ne m))
      subst hm_eq; simp at hmd
    have hR_pos : 0 < torusRateSum d m p α := torusRateSum_pos hd hm hp α
    have hlaw := hasLaw_explorationIncrement_pi hE hp α v hk
    have hae_le : {ω | discoveryTime p α (fun e ↦ E e ω) v k ≤ t} ≤ᵐ[P]
        {ω | ∑ j : Fin k,
          explorationIncrement p α (fun e ↦ E e ω) v j.1 / ((j.1 : ℝ) + 1) ≤
            torusRateSum d m p α * t} := by
      filter_upwards [hE.ae_nonneg, ae_injective_transmissionTime hp α hE] with ω hnn hinj hτ
      have hdecomp :=
        discoveryTime_eq_sum_explorationIncrement_div_of_injective hp α hnn (hinj v) hk
      have hterm : ∀ j : Fin k,
          explorationIncrement p α (fun e ↦ E e ω) v j.1 / ((j.1 : ℝ) + 1) ≤
            torusRateSum d m p α *
              (explorationIncrement p α (fun e ↦ E e ω) v j.1 /
                explorationRate p α
                  (fppBall p α (fun e ↦ E e ω) v (discoveryTime p α (fun e ↦ E e ω) v j.1))) :=
        fun j ↦ by
          have hj_lt : j.1 < m ^ d := j.2.trans hk
          let B_j := fppBall p α (fun e ↦ E e ω) v (discoveryTime p α (fun e ↦ E e ω) v j.1)
          have hcard : B_j.card = j.1 + 1 :=
            card_fppBall_eq_of_injective_discoveryTime hnn (hinj v) hj_lt
          have hrate_pos : 0 < explorationRate p α B_j :=
            explorationRate_pos hp α (Finset.card_pos.mp (by omega)) (by omega)
          have hrate_le : explorationRate p α B_j ≤ ((j.1 : ℝ) + 1) * torusRateSum d m p α := by
            simpa [hcard, Nat.cast_add, Nat.cast_one] using explorationRate_le hp α B_j
          have hinc_nn : 0 ≤ explorationIncrement p α (fun e ↦ E e ω) v j.1 := by
            rw [explorationIncrement_def]
            exact mul_nonneg hrate_pos.le (sub_nonneg.mpr
              (discoveryTime_mono hnn v (Nat.le_succ j.1) (by omega)))
          have hdiv : explorationIncrement p α (fun e ↦ E e ω) v j.1 /
              (((j.1 : ℝ) + 1) * torusRateSum d m p α) ≤
              explorationIncrement p α (fun e ↦ E e ω) v j.1 / explorationRate p α B_j :=
            div_le_div_of_nonneg_left hinc_nn hrate_pos hrate_le
          have hmul := mul_le_mul_of_nonneg_left hdiv hR_pos.le
          have hlhs : torusRateSum d m p α *
              (explorationIncrement p α (fun e ↦ E e ω) v j.1 /
                (((j.1 : ℝ) + 1) * torusRateSum d m p α)) =
              explorationIncrement p α (fun e ↦ E e ω) v j.1 / ((j.1 : ℝ) + 1) := by
            field_simp [hR_pos.ne']
          rwa [hlhs] at hmul
      calc ∑ j : Fin k, explorationIncrement p α (fun e ↦ E e ω) v j.1 / ((j.1 : ℝ) + 1)
          ≤ ∑ j : Fin k, torusRateSum d m p α *
              (explorationIncrement p α (fun e ↦ E e ω) v j.1 /
                explorationRate p α
                  (fppBall p α (fun e ↦ E e ω) v (discoveryTime p α (fun e ↦ E e ω) v j.1))) :=
            Finset.sum_le_sum fun j _ ↦ hterm j
        _ = torusRateSum d m p α * discoveryTime p α (fun e ↦ E e ω) v k := by
            rw [← Finset.mul_sum, ← hdecomp]
        _ ≤ torusRateSum d m p α * t :=
            mul_le_mul_of_nonneg_left hτ hR_pos.le
    have hmono : P.real {ω | discoveryTime p α (fun e ↦ E e ω) v k ≤ t} ≤
        P.real {ω | ∑ j : Fin k,
          explorationIncrement p α (fun e ↦ E e ω) v j.1 / ((j.1 : ℝ) + 1) ≤
            torusRateSum d m p α * t} :=
      ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hae_le)
    refine hmono.trans_eq ?_
    let S_box : Set (Fin k → ℝ) :=
      {z | ∑ j : Fin k, z j / ((j.1 : ℝ) + 1) ≤ torusRateSum d m p α * t}
    have hS_meas : MeasurableSet S_box :=
      measurableSet_le (measurable_harmonic_sum k) measurable_const
    change P.real ((fun ω (j : Fin k) ↦
      explorationIncrement p α (fun e ↦ E e ω) v j.1) ⁻¹' S_box) = _
    rw [hasLaw_measureReal_preimage hlaw hS_meas,
      measureReal_harmonic_exp_sum_le k (mul_nonneg hR_pos.le ht), neg_mul]

private theorem integrable_and_integral_sum_finset {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P ∧
      ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h_head : Integrable (f a) P := hf a (Finset.mem_insert_self a s)
    obtain ⟨h_tail, heq_tail⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    exact ⟨h_head.add h_tail, by rw [integral_add h_head h_tail, heq_tail]⟩

/-- Yule birth-process upper bound on the expected size of the first-passage ball:
for every `t ≥ 0` and source vertex `v`, `𝔼[|B_v(t)|] ≤ exp (torusRateSum d m p α * t)`. -/
theorem expected_card_fppBall_le {d m : ℕ} [NeZero m] {p : ℝ≥0∞} (hp : 1 ≤ p) (α : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E : TorusEdge d m → Ω → ℝ} (hE : IsIidRateOneExp P E)
    (v : DiscreteTorus d m) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, ((fppBall p α (fun e ↦ E e ω) v t).card : ℝ) ∂P ≤
      Real.exp (torusRateSum d m p α * t) := by
  let ind : ℕ → Ω → ℝ := fun k ω ↦
    if discoveryTime p α (fun e ↦ E e ω) v k ≤ t then 1 else 0
  have hae_eq : (fun ω ↦ ((fppBall p α (fun e ↦ E e ω) v t).card : ℝ)) =ᵐ[P]
      fun ω ↦ ∑ k ∈ Finset.range (m ^ d), ind k ω := by
    filter_upwards [hE.ae_nonneg] with ω hnn
    dsimp [ind]
    have hcard_le : (fppBall p α (fun e ↦ E e ω) v t).card ≤ m ^ d :=
      card_discreteTorus d m ▸ Finset.card_le_univ _
    have hcongr : ∑ k ∈ Finset.range (m ^ d),
          (if discoveryTime p α (fun e ↦ E e ω) v k ≤ t then (1 : ℝ) else 0) =
        ∑ k ∈ Finset.range (m ^ d),
          (if k < (fppBall p α (fun e ↦ E e ω) v t).card then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_lt : k < m ^ d := Finset.mem_range.mp hk
      have hiff : (discoveryTime p α (fun e ↦ E e ω) v k ≤ t) ↔
          k < (fppBall p α (fun e ↦ E e ω) v t).card := by
        rw [discoveryTime_le_iff_card_fppBall hnn v hk_lt ht, Nat.add_one_le_iff]
      simp [hiff]
    rw [hcongr, ← Finset.sum_filter]
    have hfilt : (Finset.range (m ^ d)).filter
          (fun k ↦ k < (fppBall p α (fun e ↦ E e ω) v t).card) =
        Finset.range (fppBall p α (fun e ↦ E e ω) v t).card := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
      exact fun hlt ↦ lt_of_lt_of_le hlt hcard_le
    rw [hfilt, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hlaw_edge := hE.hasLaw_edgeSpaceMeasure
  have hind_int : ∀ k ∈ Finset.range (m ^ d), Integrable (ind k) P := fun k _ ↦ by
    let g_k : (TorusEdge d m → ℝ) → ℝ := fun E₀ ↦
      if discoveryTime p α E₀ v k ≤ t then 1 else 0
    have hg_meas : Measurable g_k :=
      Measurable.ite (measurableSet_le (measurable_discoveryTime p α v k) measurable_const)
        measurable_const measurable_const
    exact Integrable.of_bound
      (hg_meas.comp_aemeasurable hlaw_edge.aemeasurable).aestronglyMeasurable
      1 (ae_of_all _ fun ω ↦ by dsimp [ind]; split_ifs <;> norm_num)
  have hind_eq : ∀ k ∈ Finset.range (m ^ d),
      ∫ ω, ind k ω ∂P = P.real {ω | discoveryTime p α (fun e ↦ E e ω) v k ≤ t} := fun k _ ↦ by
    let S_k : Set (TorusEdge d m → ℝ) := {E₀ | discoveryTime p α E₀ v k ≤ t}
    have hSk_meas : MeasurableSet S_k :=
      measurableSet_le (measurable_discoveryTime p α v k) measurable_const
    have hg_eq : ∀ ω, ind k ω = (S_k.indicator fun _ ↦ (1 : ℝ)) (fun e ↦ E e ω) := fun ω ↦ by
      simp [ind, S_k, Set.indicator_apply]
    simp_rw [hg_eq]
    rw [← integral_map hlaw_edge.aemeasurable
      ((measurable_const.indicator hSk_meas).aestronglyMeasurable),
      hlaw_edge.map_eq, integral_indicator_const 1 hSk_meas, smul_eq_mul, mul_one,
      ← hasLaw_measureReal_preimage hlaw_edge hSk_meas]
    rfl
  rw [integral_congr_ae hae_eq, (integrable_and_integral_sum_finset P _ _ hind_int).2,
    Finset.sum_congr rfl hind_eq]
  have hsum_le : ∑ k ∈ Finset.range (m ^ d),
        P.real {ω | discoveryTime p α (fun e ↦ E e ω) v k ≤ t} ≤
      ∑ k ∈ Finset.range (m ^ d), (1 - Real.exp (-torusRateSum d m p α * t)) ^ k :=
    Finset.sum_le_sum fun k hk ↦
      measureReal_discoveryTime_le_le hp α hE v (Finset.mem_range.mp hk) ht
  refine hsum_le.trans ?_
  let r := torusRateSum d m p α * t
  have hr_nn : 0 ≤ r := mul_nonneg (torusRateSum_nonneg hp α) ht
  let q := 1 - Real.exp (-r)
  have hq_nn : 0 ≤ q := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr_nn))
  have h1q_pos : 0 < 1 - q := by dsimp [q]; rw [sub_sub_cancel]; exact Real.exp_pos (-r)
  have hq_ne : q ≠ 1 := fun h ↦ by linarith
  have hgeom : ∑ k ∈ Finset.range (m ^ d), q ^ k = (1 - q ^ (m ^ d)) / (1 - q) := by
    rw [geom_sum_eq hq_ne]; ring
  simp_rw [neg_mul]
  change ∑ k ∈ Finset.range (m ^ d), q ^ k ≤ Real.exp r
  rw [hgeom, div_le_iff₀ h1q_pos]
  have h1q : 1 - q = Real.exp (-r) := by dsimp [q]; ring
  rw [h1q, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  linarith [pow_nonneg hq_nn (m ^ d)]

/-! ### 3. Gumbel Fluctuations and Convergence in Probability of Discovery Times -/

/-- Standard Gumbel law `gumbelMeasure 0 1` is a probability measure. -/
scoped instance instIsProbabilityMeasureGumbelZeroOne :
    IsProbabilityMeasure (TauCeti.Probability.gumbelMeasure 0 1) :=
  TauCeti.Probability.isProbabilityMeasure_gumbelMeasure zero_lt_one 0

private theorem continuous_cdf_gumbelZeroOne :
    Continuous (cdf (TauCeti.Probability.gumbelMeasure 0 1)) := by
  have heq : (cdf (TauCeti.Probability.gumbelMeasure 0 1) : ℝ → ℝ) =
      fun x ↦ Real.exp (-Real.exp (-((x - 0) / 1))) := by
    ext x; exact TauCeti.Probability.cdf_gumbelMeasure_eq zero_lt_one 0 x
  rw [heq]; fun_prop

private theorem sum_range_succ_rpow_sub_one_le {q : ℝ} (hq_pos : 0 < q) (hq_le : q ≤ 1)
    (k : ℕ) :
    ∑ j ∈ Finset.range k, ((j : ℝ) + 1) ^ (q - 1) ≤ (k : ℝ) ^ q / q := by
  have hstep : ∀ j : ℕ, ((j : ℝ) + 1) ^ (q - 1) ≤
      (((j : ℝ) + 1) ^ q - (j : ℝ) ^ q) / q := fun j ↦ by
    rcases Nat.eq_zero_or_pos j with rfl | hj_pos
    · rw [Nat.cast_zero, zero_add, Real.one_rpow, Real.one_rpow, Real.zero_rpow hq_pos.ne',
        sub_zero]
      exact (le_div_iff₀ hq_pos).mpr (by linarith)
    · have hj_pos_r : (0 : ℝ) < j := Nat.cast_pos.mpr hj_pos
      let f : ℝ → ℝ := fun x ↦ x ^ q / q
      have hderiv : ∀ x ∈ Icc (j : ℝ) ((j : ℝ) + 1), HasDerivAt f (x ^ (q - 1)) x :=
        fun x hx ↦ by
          have hx_ne : x ≠ 0 := (lt_of_lt_of_le hj_pos_r hx.1).ne'
          refine ((Real.hasDerivAt_rpow_const (Or.inl hx_ne)).div_const q).congr_deriv ?_
          field_simp [hq_pos.ne']
      have hcont : ContinuousOn f (Icc (j : ℝ) ((j : ℝ) + 1)) :=
        fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope f (fun x ↦ x ^ (q - 1))
        (by linarith : (j : ℝ) < (j : ℝ) + 1) hcont
        (fun x hx ↦ hderiv x (Ioo_subset_Icc_self hx))
      have hc_pos : 0 < c := lt_trans hj_pos_r hc_mem.1
      have hle : ((j : ℝ) + 1) ^ (q - 1) ≤ c ^ (q - 1) :=
        Real.rpow_le_rpow_of_nonpos hc_pos hc_mem.2.le (by linarith)
      have hslope : (f ((j : ℝ) + 1) - f (j : ℝ)) / (((j : ℝ) + 1) - (j : ℝ)) =
          (((j : ℝ) + 1) ^ q - (j : ℝ) ^ q) / q := by
        dsimp [f]; ring
      rw [hslope] at hc_eq
      exact hle.trans_eq hc_eq
  calc ∑ j ∈ Finset.range k, ((j : ℝ) + 1) ^ (q - 1)
      ≤ ∑ j ∈ Finset.range k, ((((j : ℝ) + 1) ^ q - (j : ℝ) ^ q) / q) :=
        Finset.sum_le_sum fun j _ ↦ hstep j
    _ = (∑ j ∈ Finset.range k, (((j : ℝ) + 1) ^ q - (j : ℝ) ^ q)) / q := by
        rw [Finset.sum_div]
    _ = (∑ j ∈ Finset.range k, ((((j + 1 : ℕ) : ℝ) ^ q) - (j : ℝ) ^ q)) / q := by
        congr 1; refine Finset.sum_congr rfl fun j _ ↦ by push_cast; rfl
    _ = ((k : ℝ) ^ q - (0 : ℝ) ^ q) / q := by
        rw [Finset.sum_range_sub (fun j : ℕ ↦ (j : ℝ) ^ q) k, Nat.cast_zero]
    _ = (k : ℝ) ^ q / q := by rw [Real.zero_rpow hq_pos.ne', sub_zero]

private theorem tendsto_rpow_zero_of_nonneg {ι : Type*} {l : Filter ι} {a : ι → ℝ}
    (ha_nn : ∀ᶠ i in l, 0 ≤ a i) (ha_lim : Tendsto a l (𝓝 0)) {q : ℝ} (hq : 0 < q) :
    Tendsto (fun i ↦ (a i) ^ q) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hδ_pos : 0 < ε ^ (1 / q) := Real.rpow_pos_of_pos hε (1 / q)
  have hev := (Metric.tendsto_nhds.mp ha_lim) (ε ^ (1 / q)) hδ_pos
  filter_upwards [ha_nn, hev] with i hi_nn hi_lt
  rw [Real.dist_eq, sub_zero] at hi_lt ⊢
  rw [abs_of_nonneg hi_nn] at hi_lt
  rw [abs_of_nonneg (Real.rpow_nonneg hi_nn q)]
  rcases eq_or_lt_of_le hi_nn with h0 | hpos
  · rwa [← h0, Real.zero_rpow hq.ne']
  · calc (a i) ^ q < (ε ^ (1 / q)) ^ q := Real.rpow_lt_rpow hi_nn hi_lt hq
      _ = ε := by rw [← Real.rpow_mul hε.le, one_div_mul_cancel hq.ne', Real.rpow_one]

private theorem measureReal_ge_le_integral_div {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {U : Ω → ℝ}
    (hU_nn : 0 ≤ᵐ[P] U) (hU_int : Integrable U P) {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ε ≤ U ω} ≤ (∫ ω, U ω ∂P) / ε := by
  let U' : Ω → ℝ := hU_int.1.mk U
  have hU'_meas : Measurable U' := hU_int.1.measurable_mk
  have hUU' : U =ᵐ[P] U' := hU_int.1.ae_eq_mk
  have hU'_nn : 0 ≤ᵐ[P] U' := hU_nn.trans_eq hUU'
  have hU'_int : Integrable U' P := hU_int.congr hUU'
  let S : Set Ω := {ω | ε ≤ U' ω}
  have hS_meas : MeasurableSet S := measurableSet_le measurable_const hU'_meas
  have hset_ae : {ω | ε ≤ U ω} =ᵐ[P] S :=
    hUU'.mono fun ω hω ↦ by simp [S, hω]
  rw [measureReal_congr hset_ae, le_div_iff₀ hε, mul_comm]
  have hconst_le : ∫ _ in S, ε ∂P ≤ ∫ ω in S, U' ω ∂P :=
    setIntegral_mono_on (integrableOn_const (hs := measure_ne_top P S)) hU'_int.integrableOn
      hS_meas fun ω hω ↦ hω
  have hconst_eq : ∫ _ in S, ε ∂P = P.real S * ε := by
    rw [setIntegral_const, smul_eq_mul]
  have hset_le : ∫ ω in S, U' ω ∂P ≤ ∫ ω, U' ω ∂P :=
    setIntegral_le_integral hU'_int hU'_nn
  rw [← integral_congr_ae hUU'] at hset_le
  linarith

private theorem aemeasurable_edges_pnat (d : ℕ) (m : ℕ+) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {E : TorusEdge d m → Ω → ℝ}
    (hE : 2 ≤ (m : ℕ) → IsIidRateOneExp P E) :
    AEMeasurable (fun ω e ↦ E e ω) P := by
  by_cases hm2 : 2 ≤ (m : ℕ)
  · exact (hE hm2).hasLaw_edgeSpaceMeasure.aemeasurable
  · have hm1 : (m : ℕ) = 1 := le_antisymm (by omega) m.2
    refine (measurable_pi_iff.mpr fun e ↦ ?_).aemeasurable
    exfalso
    rcases e with ⟨s, hs⟩
    induction s using Sym2.ind with | _ a b =>
    apply Sym2.mk_isDiag_iff.not.mp hs
    ext i
    have : Subsingleton (ZMod (m : ℕ)) := by rw [hm1]; infer_instance
    exact Subsingleton.elim (a i) (b i)

private lemma one_le_dim_of_lt {d : ℕ} {α : ℝ} (hα₀ : 0 ≤ α) (hαd : α < (d : ℝ)) : 1 ≤ d := by
  have hd_pos : (0 : ℝ) < d := lt_of_le_of_lt hα₀ hαd
  exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (by intro h; simp [h] at hd_pos))

/-- Distributional Gumbel fluctuations of `discoveryTime`: for `0 ≤ α < d`, `p ≥ 1`, and any
index sequence `k(m) → ∞` with `k(m) / m ^ d → 0`, the centered and scaled discovery time
`R_n * τ_{k(m)} - log k(m)` converges in distribution to `gumbelMeasure 0 1`. -/
theorem tendstoInDistribution_discoveryTime_gumbel {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {α : ℝ} (hα₀ : 0 ≤ α) (hαd : α < (d : ℝ))
    {k : ℕ+ → ℕ} (hk_top : Tendsto k atTop atTop)
    (hk_sub : Tendsto (fun m : ℕ+ ↦ (k m : ℝ) / (((m : ℕ) ^ d : ℕ) : ℝ)) atTop (𝓝 0))
    {Ω : ℕ+ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : ∀ m, Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    {E : ∀ m : ℕ+, TorusEdge d m → Ω m → ℝ}
    (hE : ∀ m : ℕ+, 2 ≤ (m : ℕ) → IsIidRateOneExp (P m) (E m))
    (v : ∀ m : ℕ+, DiscreteTorus d m) :
    TendstoInDistribution
      (fun (m : ℕ+) ω ↦
        torusRateSum d (m : ℕ) p α * discoveryTime p α (fun e ↦ E m e ω) (v m) (k m) -
          Real.log (k m : ℝ))
      atTop (id : ℝ → ℝ) P (TauCeti.Probability.gumbelMeasure 0 1) := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.gumbelMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_gumbelMeasure zero_lt_one 0
  have hd : 1 ≤ d := one_le_dim_of_lt hα₀ hαd
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  let q : ℝ := 1 - α / (d : ℝ)
  have hq_pos : 0 < q := sub_pos.mpr ((div_lt_one hd_pos).mpr hαd)
  have hq_le : q ≤ 1 := by dsimp [q]; linarith [div_nonneg hα₀ hd_pos.le]
  let X : ∀ m : ℕ+, Ω m → ℝ := fun m ω ↦
    (∑ j : Fin (k m),
      explorationIncrement p α (fun e ↦ E m e ω) (v m) j.1 / ((j.1 : ℝ) + 1)) -
        Real.log (k m : ℝ)
  let Y : ∀ m : ℕ+, Ω m → ℝ := fun m ω ↦
    torusRateSum d m p α * discoveryTime p α (fun e ↦ E m e ω) (v m) (k m) -
      Real.log (k m : ℝ)
  have hX_meas : ∀ m : ℕ+, AEMeasurable (X m) (P m) := fun m ↦ by
    let g : (TorusEdge d m → ℝ) → ℝ := fun E₀ ↦
      (∑ j : Fin (k m), explorationIncrement p α E₀ (v m) j.1 / ((j.1 : ℝ) + 1)) -
        Real.log (k m : ℝ)
    have hg : Measurable g :=
      (Finset.measurable_sum _ fun j _ ↦
        (measurable_explorationIncrement p α (v m) j.1).div_const _).sub measurable_const
    exact hg.comp_aemeasurable (aemeasurable_edges_pnat d m (hE m))
  have hY_meas : ∀ m : ℕ+, AEMeasurable (Y m) (P m) := fun m ↦ by
    let g : (TorusEdge d m → ℝ) → ℝ := fun E₀ ↦
      torusRateSum d m p α * discoveryTime p α E₀ (v m) (k m) - Real.log (k m : ℝ)
    have hg : Measurable g :=
      (measurable_const.mul (measurable_discoveryTime p α (v m) (k m))).sub measurable_const
    exact hg.comp_aemeasurable (aemeasurable_edges_pnat d m (hE m))
  have hev_valid : ∀ᶠ m : ℕ+ in atTop, 2 ≤ (m : ℕ) ∧ 1 ≤ k m ∧ k m < (m : ℕ) ^ d := by
    have hk1 : ∀ᶠ m : ℕ+ in atTop, 1 ≤ k m := hk_top.eventually (eventually_ge_atTop 1)
    have hlt1 : ∀ᶠ m : ℕ+ in atTop, (k m : ℝ) / (((m : ℕ) ^ d : ℕ) : ℝ) < 1 :=
      hk_sub.eventually (gt_mem_nhds zero_lt_one)
    filter_upwards [hk1, hlt1] with m hkm1 hratio
    have hpow_pos : (0 : ℝ) < (((m : ℕ) ^ d : ℕ) : ℝ) := by positivity
    have hkm_lt : k m < (m : ℕ) ^ d := by
      have hr : (k m : ℝ) < (((m : ℕ) ^ d : ℕ) : ℝ) := (div_lt_one hpow_pos).mp hratio
      exact_mod_cast hr
    have hm2 : 2 ≤ (m : ℕ) := by
      by_contra! hm_lt
      have hm_eq : (m : ℕ) = 1 := le_antisymm (by omega) m.2
      rw [hm_eq, one_pow] at hkm_lt
      omega
    exact ⟨hm2, hkm1, hkm_lt⟩
  have hX_dist : TendstoInDistribution X atTop (id : ℝ → ℝ) P
      (TauCeti.Probability.gumbelMeasure 0 1) := by
    refine tendstoInDistribution_real_of_tendsto_cdf P hX_meas _ fun t ↦ ?_
    have hlim_t := (tendsto_harmonic_exp_cdf_gumbel t).comp hk_top
    refine hlim_t.congr' ?_
    have hk_large : ∀ᶠ m : ℕ+ in atTop, Real.exp (-t) < (k m : ℝ) :=
      (tendsto_natCast_atTop_atTop.comp hk_top).eventually (eventually_gt_atTop (Real.exp (-t)))
    filter_upwards [hev_valid, hk_large] with m ⟨hm2, _, hkm_lt⟩ hk_exp
    have hk_pos : (0 : ℝ) < k m := lt_trans (Real.exp_pos (-t)) hk_exp
    have ht_log_nn : 0 ≤ t + Real.log (k m : ℝ) := by
      have hlt_log : -t < Real.log (k m : ℝ) := (Real.lt_log_iff_exp_lt hk_pos).mpr hk_exp
      linarith
    have hlaw := hasLaw_explorationIncrement_pi (hE m hm2) hp α (v m) hkm_lt
    let S_box : Set (Fin (k m) → ℝ) :=
      {z | ∑ j : Fin (k m), z j / ((j.1 : ℝ) + 1) ≤ t + Real.log (k m : ℝ)}
    have hS_meas : MeasurableSet S_box :=
      measurableSet_le (measurable_harmonic_sum (k m)) measurable_const
    have hset_eq : {ω | X m ω ≤ t} =
        (fun ω (j : Fin (k m)) ↦
          explorationIncrement p α (fun e ↦ E m e ω) (v m) j.1) ⁻¹' S_box := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, X, S_box]
      constructor <;> intro h <;> linarith
    dsimp only [Function.comp_apply]
    rw [hset_eq, hasLaw_measureReal_preimage hlaw hS_meas,
      measureReal_harmonic_exp_sum_le (k m) ht_log_nn]
  refine tendstoInDistribution_of_tendstoInProbability_sub_zero P hY_meas
    continuous_cdf_gumbelZeroOne hX_dist fun ε hε ↦ ?_
  obtain ⟨C_sub, hC_sub_pos, h_lower⟩ := exists_explorationRate_lower_bound hd hp hα₀ hαd
  obtain ⟨c_lo, _, hc_lo_pos, _, hR_bounds⟩ := exists_torusRateSum_bounds hd hp hα₀ hαd
  have hratio_q : Tendsto (fun m : ℕ+ ↦ ((k m : ℝ) / (((m : ℕ) ^ d : ℕ) : ℝ)) ^ q)
      atTop (𝓝 0) :=
    tendsto_rpow_zero_of_nonneg (Eventually.of_forall fun _ ↦ by positivity) hk_sub hq_pos
  have hratio_R : Tendsto
      (fun m : ℕ+ ↦ (k m : ℝ) ^ q / torusRateSum d m p α) atTop (𝓝 0) := by
    have hbd_lim : Tendsto
        (fun m : ℕ+ ↦ (1 / c_lo) * ((k m : ℝ) / (((m : ℕ) ^ d : ℕ) : ℝ)) ^ q) atTop (𝓝 0) := by
      simpa using hratio_q.const_mul (1 / c_lo)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbd_lim ?_ ?_
    · filter_upwards [hev_valid] with m ⟨hm2, _, _⟩
      exact div_nonneg (by positivity) (torusRateSum_pos hd hm2 hp α).le
    · filter_upwards [hev_valid] with m ⟨hm2, _, _⟩
      have hR_lo := (hR_bounds m hm2).1
      have hm_pos : (0 : ℝ) < m := by positivity
      have hpow_eq : ((((m : ℕ) ^ d : ℕ) : ℝ)) ^ q = (m : ℝ) ^ ((d : ℝ) - α) := by
        rw [Nat.cast_pow, ← Real.rpow_natCast (m : ℝ) d, ← Real.rpow_mul hm_pos.le]
        congr 1; dsimp [q]; field_simp
      have hdiv_q : ((k m : ℝ) / (((m : ℕ) ^ d : ℕ) : ℝ)) ^ q =
          (k m : ℝ) ^ q / (m : ℝ) ^ ((d : ℝ) - α) := by
        rw [Real.div_rpow (by positivity) (by positivity), hpow_eq]
      rw [hdiv_q, one_div_mul_eq_div, div_div]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have hev_half : ∀ᶠ m : ℕ+ in atTop, C_sub * (k m : ℝ) ^ q ≤ torusRateSum d m p α / 2 := by
    have hlim_half : Tendsto
        (fun m : ℕ+ ↦ C_sub * ((k m : ℝ) ^ q / torusRateSum d m p α)) atTop (𝓝 0) := by
      simpa using hratio_R.const_mul C_sub
    filter_upwards [hev_valid, hlim_half.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
      with m ⟨hm2, _, _⟩ hle
    have hR_pos := torusRateSum_pos hd hm2 hp α
    have h1 : C_sub * (k m : ℝ) ^ q / torusRateSum d m p α ≤ 1 / 2 := by
      simpa [mul_div_assoc] using hle
    exact (div_le_iff₀ hR_pos).mp h1 |>.trans_eq (by ring)
  have hfinal_lim : Tendsto
      (fun m : ℕ+ ↦ (2 * C_sub / (q * ε)) * ((k m : ℝ) ^ q / torusRateSum d m p α))
      atTop (𝓝 0) := by
    have h := hratio_R.const_mul (2 * C_sub / (q * ε))
    rwa [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hfinal_lim
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hev_valid, hev_half] with m ⟨hm2, _, hkm_lt⟩ hhalf
  have hR_pos := torusRateSum_pos hd hm2 hp α
  let c_j : Fin (k m) → ℝ := fun j ↦
    2 * C_sub / torusRateSum d m p α * ((j.1 : ℝ) + 1) ^ (q - 1)
  let U_m : Ω m → ℝ := fun ω ↦
    ∑ j : Fin (k m), c_j j * explorationIncrement p α (fun e ↦ E m e ω) (v m) j.1
  have hlaw := hasLaw_explorationIncrement_pi (hE m hm2) hp α (v m) hkm_lt
  have hZ_law : ∀ j : Fin (k m),
      HasLaw (fun ω ↦ explorationIncrement p α (fun e ↦ E m e ω) (v m) j.1)
        (expMeasure 1) (P m) := fun j ↦
    ((measurePreserving_eval (fun _ : Fin (k m) ↦ expMeasure 1) j).hasLaw).comp hlaw
  have hZ_int : ∀ j : Fin (k m),
      Integrable (fun ω ↦ c_j j * explorationIncrement p α (fun e ↦ E m e ω) (v m) j.1) (P m) :=
    fun j ↦ by
      have hid : Integrable (fun x : ℝ ↦ x) (expMeasure 1) := by
        simpa using TauCeti.Probability.integrable_pow_expMeasure one_pos 1
      exact ((hZ_law j).integrable_comp hid).const_mul (c_j j)
  obtain ⟨hUm_int, hUm_eq⟩ :=
    integrable_and_integral_sum_finset (P m) Finset.univ
      (fun j ω ↦ c_j j * explorationIncrement p α (fun e ↦ E m e ω) (v m) j.1)
      (fun j _ ↦ hZ_int j)
  have hUm_nn : 0 ≤ᵐ[P m] U_m := by
    filter_upwards [(hE m hm2).ae_nonneg] with ω hnn
    refine Finset.sum_nonneg fun j _ ↦ mul_nonneg (by dsimp [c_j]; positivity) ?_
    rw [explorationIncrement_def, explorationRate_def]
    exact mul_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Real.rpow_nonneg (torusNorm_nonneg hp _) _)
      (sub_nonneg.mpr (discoveryTime_mono hnn (v m) (Nat.le_succ j.1) (by omega)))
  have hae_diff_le : ∀ᵐ ω ∂(P m), |Y m ω - X m ω| ≤ U_m ω := by
    filter_upwards [(hE m hm2).ae_nonneg, ae_injective_transmissionTime hp α (hE m hm2)] with
      ω hnn hinj
    have hdecomp :=
      discoveryTime_eq_sum_explorationIncrement_div_of_injective hp α hnn (hinj (v m)) hkm_lt
    have hYX : Y m ω - X m ω = ∑ j : Fin (k m),
        explorationIncrement p α (fun e ↦ E m e ω) (v m) j.1 *
          (torusRateSum d m p α /
            explorationRate p α
              (fppBall p α (fun e ↦ E m e ω) (v m)
                (discoveryTime p α (fun e ↦ E m e ω) (v m) j.1)) -
            1 / ((j.1 : ℝ) + 1)) := by
      dsimp [Y, X]
      rw [hdecomp, Finset.mul_sum, sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hterm : ∀ j : Fin (k m),
        0 ≤ explorationIncrement p α (fun e ↦ E m e ω) (v m) j.1 *
              (torusRateSum d m p α /
                explorationRate p α
                  (fppBall p α (fun e ↦ E m e ω) (v m)
                    (discoveryTime p α (fun e ↦ E m e ω) (v m) j.1)) -
                1 / ((j.1 : ℝ) + 1)) ∧
          explorationIncrement p α (fun e ↦ E m e ω) (v m) j.1 *
              (torusRateSum d m p α /
                explorationRate p α
                  (fppBall p α (fun e ↦ E m e ω) (v m)
                    (discoveryTime p α (fun e ↦ E m e ω) (v m) j.1)) -
                1 / ((j.1 : ℝ) + 1)) ≤
            c_j j * explorationIncrement p α (fun e ↦ E m e ω) (v m) j.1 := fun j ↦ by
      let B_j := fppBall p α (fun e ↦ E m e ω) (v m)
        (discoveryTime p α (fun e ↦ E m e ω) (v m) j.1)
      have hj_lt : j.1 < (m : ℕ) ^ d := j.2.trans hkm_lt
      have hcard : B_j.card = j.1 + 1 :=
        card_fppBall_eq_of_injective_discoveryTime hnn (hinj (v m)) hj_lt
      have hrate_pos : 0 < explorationRate p α B_j :=
        explorationRate_pos hp α (Finset.card_pos.mp (by omega)) (by omega)
      have hrate_le : explorationRate p α B_j ≤ ((j.1 : ℝ) + 1) * torusRateSum d m p α := by
        simpa [hcard, Nat.cast_add, Nat.cast_one] using explorationRate_le hp α B_j
      have hinc_nn : 0 ≤ explorationIncrement p α (fun e ↦ E m e ω) (v m) j.1 := by
        rw [explorationIncrement_def]
        exact mul_nonneg hrate_pos.le (sub_nonneg.mpr
          (discoveryTime_mono hnn (v m) (Nat.le_succ j.1) (by omega)))
      have hdiff_nn : 0 ≤ torusRateSum d m p α / explorationRate p α B_j -
          1 / ((j.1 : ℝ) + 1) := by
        rw [sub_nonneg, div_le_div_iff₀ (by positivity) hrate_pos]
        linarith
      have hj_le_k : ((j.1 : ℝ) + 1) ≤ (k m : ℝ) := by exact_mod_cast j.2
      have hj_rpow_le : (j.1 : ℝ) ^ q ≤ ((j.1 : ℝ) + 1) ^ q :=
        Real.rpow_le_rpow (by positivity) (by linarith) hq_pos.le
      have hk_rpow_le : ((j.1 : ℝ) + 1) ^ q ≤ (k m : ℝ) ^ q :=
        Real.rpow_le_rpow (by positivity) hj_le_k hq_pos.le
      have h_lb_raw := h_lower m B_j
      rw [hcard, Nat.add_sub_cancel] at h_lb_raw
      have hrate_ge_sub : ((j.1 : ℝ) + 1) *
          (torusRateSum d m p α - C_sub * ((j.1 : ℝ) + 1) ^ q) ≤ explorationRate p α B_j := by
        have h1 : ((j.1 : ℝ) + 1) *
            (torusRateSum d m p α - C_sub * ((j.1 : ℝ) + 1) ^ q) ≤
            ((j.1 : ℝ) + 1) * (torusRateSum d m p α - C_sub * (j.1 : ℝ) ^ q) :=
          mul_le_mul_of_nonneg_left
            (sub_le_sub_left (mul_le_mul_of_nonneg_left hj_rpow_le hC_sub_pos.le) _)
            (by positivity)
        exact h1.trans (by simpa [Nat.cast_add, Nat.cast_one] using h_lb_raw)
      have hrate_ge_half : ((j.1 : ℝ) + 1) * (torusRateSum d m p α / 2) ≤
          explorationRate p α B_j := by
        have hCk : C_sub * ((j.1 : ℝ) + 1) ^ q ≤ torusRateSum d m p α / 2 :=
          (mul_le_mul_of_nonneg_left hk_rpow_le hC_sub_pos.le).trans hhalf
        exact (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans hrate_ge_sub
      have hcoef_le : torusRateSum d m p α / explorationRate p α B_j - 1 / ((j.1 : ℝ) + 1) ≤
          c_j j := by
        have hnum : ((j.1 : ℝ) + 1) * torusRateSum d m p α - explorationRate p α B_j ≤
            ((j.1 : ℝ) + 1) * (C_sub * ((j.1 : ℝ) + 1) ^ q) := by linarith
        have hfrac_eq : torusRateSum d m p α / explorationRate p α B_j - 1 / ((j.1 : ℝ) + 1) =
            (((j.1 : ℝ) + 1) * torusRateSum d m p α - explorationRate p α B_j) /
              (explorationRate p α B_j * ((j.1 : ℝ) + 1)) := by
          field_simp [hrate_pos.ne']
        rw [hfrac_eq]
        have hden_ge : (((j.1 : ℝ) + 1) * (torusRateSum d m p α / 2)) * ((j.1 : ℝ) + 1) ≤
            explorationRate p α B_j * ((j.1 : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right hrate_ge_half (by positivity)
        have hstep1 : (((j.1 : ℝ) + 1) * torusRateSum d m p α - explorationRate p α B_j) /
              (explorationRate p α B_j * ((j.1 : ℝ) + 1)) ≤
            (((j.1 : ℝ) + 1) * (C_sub * ((j.1 : ℝ) + 1) ^ q)) /
              ((((j.1 : ℝ) + 1) * (torusRateSum d m p α / 2)) * ((j.1 : ℝ) + 1)) := by
          refine (div_le_div_of_nonneg_right hnum (by positivity)).trans ?_
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
        refine hstep1.trans_eq ?_
        dsimp [c_j]
        have hj1_pos : (0 : ℝ) < (j.1 : ℝ) + 1 := by positivity
        have hrpow_div : ((j.1 : ℝ) + 1) ^ q / ((j.1 : ℝ) + 1) = ((j.1 : ℝ) + 1) ^ (q - 1) := by
          rw [← Real.rpow_sub_one hj1_pos.ne']
        calc (((j.1 : ℝ) + 1) * (C_sub * ((j.1 : ℝ) + 1) ^ q)) /
              ((((j.1 : ℝ) + 1) * (torusRateSum d m p α / 2)) * ((j.1 : ℝ) + 1))
            = (2 * C_sub / torusRateSum d m p α) *
                (((j.1 : ℝ) + 1) ^ q / ((j.1 : ℝ) + 1)) := by
              field_simp [hR_pos.ne']
          _ = 2 * C_sub / torusRateSum d m p α * ((j.1 : ℝ) + 1) ^ (q - 1) := by rw [hrpow_div]
      exact ⟨mul_nonneg hinc_nn hdiff_nn, by
        simpa [mul_comm] using mul_le_mul_of_nonneg_left hcoef_le hinc_nn⟩
    rw [hYX, abs_of_nonneg (Finset.sum_nonneg fun j _ ↦ (hterm j).1)]
    exact Finset.sum_le_sum fun j _ ↦ (hterm j).2
  have hsub_ae : {ω | ε ≤ |Y m ω - X m ω|} ≤ᵐ[P m] {ω | ε ≤ U_m ω} :=
    hae_diff_le.mono fun ω hle hω ↦ hω.trans hle
  have hprob_le : (P m).real {ω | ε ≤ |Y m ω - X m ω|} ≤ (P m).real {ω | ε ≤ U_m ω} :=
    ENNReal.toReal_mono (measure_ne_top (P m) _) (measure_mono_ae hsub_ae)
  refine hprob_le.trans ((measureReal_ge_le_integral_div hUm_nn hUm_int hε).trans ?_)
  have hZ_mean : ∀ j : Fin (k m),
      ∫ ω, c_j j * explorationIncrement p α (fun e ↦ E m e ω) (v m) j.1 ∂(P m) = c_j j :=
    fun j ↦ by
      rw [integral_const_mul]
      have hid_int : ∫ ω, explorationIncrement p α (fun e ↦ E m e ω) (v m) j.1 ∂(P m) =
          ∫ x, x ∂(expMeasure 1) :=
        (hZ_law j).integral_comp (f := fun x : ℝ ↦ x) aemeasurable_id.aestronglyMeasurable
      rw [hid_int, TauCeti.Probability.integral_id_expMeasure one_pos, inv_one, mul_one]
  rw [hUm_eq, Finset.sum_congr rfl fun j _ ↦ hZ_mean j]
  have hsum_cj : ∑ j : Fin (k m), c_j j ≤
      (2 * C_sub / torusRateSum d m p α) * ((k m : ℝ) ^ q / q) := by
    dsimp [c_j]
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range
      (fun j : ℕ ↦ ((j : ℝ) + 1) ^ (q - 1)) (k m)]
    exact mul_le_mul_of_nonneg_left (sum_range_succ_rpow_sub_one_le hq_pos hq_le (k m))
      (by positivity)
  refine (div_le_div_of_nonneg_right hsum_cj hε.le).trans_eq ?_
  field_simp

/-- Distributional Gumbel fluctuations along power-law intermediate scales `k(m) / (m ^ d) ^ β → 1`
(`0 < β < 1`): `R_n * τ_{k(m)} - β * log (m ^ d)` converges in distribution to
`gumbelMeasure 0 1`. -/
theorem tendstoInDistribution_discoveryTime_pow {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {α : ℝ} (hα₀ : 0 ≤ α) (hαd : α < (d : ℝ))
    {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    {k : ℕ+ → ℕ}
    (hk : Tendsto (fun m : ℕ+ ↦ (k m : ℝ) / ((((m : ℕ) ^ d : ℕ) : ℝ) ^ β)) atTop (𝓝 1))
    {Ω : ℕ+ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : ∀ m, Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    {E : ∀ m : ℕ+, TorusEdge d m → Ω m → ℝ}
    (hE : ∀ m : ℕ+, 2 ≤ (m : ℕ) → IsIidRateOneExp (P m) (E m))
    (v : ∀ m : ℕ+, DiscreteTorus d m) :
    TendstoInDistribution
      (fun (m : ℕ+) ω ↦
        torusRateSum d (m : ℕ) p α * discoveryTime p α (fun e ↦ E m e ω) (v m) (k m) -
          β * Real.log (((m : ℕ) ^ d : ℕ) : ℝ))
      atTop (id : ℝ → ℝ) P (TauCeti.Probability.gumbelMeasure 0 1) := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.gumbelMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_gumbelMeasure zero_lt_one 0
  have hd : 1 ≤ d := one_le_dim_of_lt hα₀ hαd
  have hm_val_top : Tendsto (fun m : ℕ+ ↦ (m : ℕ)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨⟨max b 1, by positivity⟩, fun m hm ↦
      (le_max_left b 1).trans hm⟩
  have hnd_top : Tendsto (fun m : ℕ+ ↦ (((m : ℕ) ^ d : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ((tendsto_pow_atTop (by omega : d ≠ 0)).comp hm_val_top)
  have hlog_nd_top : Tendsto (fun m : ℕ+ ↦ Real.log (((m : ℕ) ^ d : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hnd_top
  have hnd_beta_top : Tendsto (fun m : ℕ+ ↦ ((((m : ℕ) ^ d : ℕ) : ℝ)) ^ β) atTop atTop := by
    refine (Real.tendsto_exp_atTop.comp (hlog_nd_top.const_mul_atTop' hβ₀)).congr'
      (Eventually.of_forall fun m ↦ ?_)
    have hpos : (0 : ℝ) < (((m : ℕ) ^ d : ℕ) : ℝ) := by positivity
    dsimp only [Function.comp_apply]
    rw [Real.rpow_def_of_pos hpos, mul_comm]
  have hk_real_top : Tendsto (fun m : ℕ+ ↦ (k m : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      (hnd_beta_top.const_mul_atTop' (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [hk.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with m hm
    have hpos : 0 < ((((m : ℕ) ^ d : ℕ) : ℝ)) ^ β := by positivity
    linarith [(lt_div_iff₀ hpos).mp hm]
  have hk_top : Tendsto k atTop atTop :=
    tendsto_natCast_atTop_iff.mp hk_real_top
  have hk_sub : Tendsto (fun m : ℕ+ ↦ (k m : ℝ) / (((m : ℕ) ^ d : ℕ) : ℝ)) atTop (𝓝 0) := by
    have hneg : Tendsto (fun m : ℕ+ ↦ ((((m : ℕ) ^ d : ℕ) : ℝ)) ^ (β - 1)) atTop (𝓝 0) := by
      have hbot : Tendsto (fun m : ℕ+ ↦ (1 - β) * Real.log (((m : ℕ) ^ d : ℕ) : ℝ))
          atTop atTop := hlog_nd_top.const_mul_atTop' (by linarith)
      refine (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hbot)).congr'
        (Eventually.of_forall fun m ↦ ?_)
      have hpos : (0 : ℝ) < (((m : ℕ) ^ d : ℕ) : ℝ) := by positivity
      dsimp only [Function.comp_apply]
      rw [Real.rpow_def_of_pos hpos]; congr 1; ring
    have hmul := hk.mul hneg
    rw [mul_zero] at hmul
    refine hmul.congr' (Eventually.of_forall fun m ↦ ?_)
    have hpos : (0 : ℝ) < (((m : ℕ) ^ d : ℕ) : ℝ) := by positivity
    dsimp only
    rw [div_mul_eq_mul_div, mul_comm _ ((((m : ℕ) ^ d : ℕ) : ℝ) ^ (β - 1)),
      mul_comm ((((m : ℕ) ^ d : ℕ) : ℝ) ^ (β - 1)) (k m : ℝ), mul_div_assoc,
      ← Real.rpow_sub hpos, show β - 1 - β = -1 by ring, Real.rpow_neg_one, div_eq_mul_inv]
  have hgumbel := tendstoInDistribution_discoveryTime_gumbel hp hα₀ hαd hk_top hk_sub hE v
  let Y' : ∀ m : ℕ+, Ω m → ℝ := fun m ω ↦
    torusRateSum d m p α * discoveryTime p α (fun e ↦ E m e ω) (v m) (k m) -
      β * Real.log (((m : ℕ) ^ d : ℕ) : ℝ)
  have hY'_meas : ∀ m : ℕ+, AEMeasurable (Y' m) (P m) := fun m ↦ by
    let g : (TorusEdge d m → ℝ) → ℝ := fun E₀ ↦
      torusRateSum d m p α * discoveryTime p α E₀ (v m) (k m) -
        β * Real.log (((m : ℕ) ^ d : ℕ) : ℝ)
    have hg : Measurable g :=
      (measurable_const.mul (measurable_discoveryTime p α (v m) (k m))).sub measurable_const
    exact hg.comp_aemeasurable (aemeasurable_edges_pnat d m (hE m))
  refine tendstoInDistribution_of_tendstoInProbability_sub_zero P hY'_meas
    continuous_cdf_gumbelZeroOne hgumbel fun ε hε ↦ ?_
  have hlog_shift : Tendsto
      (fun m : ℕ+ ↦ Real.log (k m : ℝ) - β * Real.log (((m : ℕ) ^ d : ℕ) : ℝ))
      atTop (𝓝 0) := by
    have hlog_comp := (Real.continuousAt_log one_ne_zero).tendsto.comp hk
    rw [Real.log_one] at hlog_comp
    refine hlog_comp.congr' ?_
    filter_upwards [hk_top.eventually (eventually_gt_atTop 0)] with m hkm_pos
    have hk_pos_r : (0 : ℝ) < k m := Nat.cast_pos.mpr hkm_pos
    have hnd_pos : (0 : ℝ) < (((m : ℕ) ^ d : ℕ) : ℝ) := by positivity
    dsimp only [Function.comp_apply]
    rw [Real.log_div hk_pos_r.ne' (Real.rpow_pos_of_pos hnd_pos β).ne',
      Real.log_rpow hnd_pos]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(Metric.tendsto_nhds.mp hlog_shift) ε hε] with m hm_lt
  rw [Real.dist_eq, sub_zero] at hm_lt
  have hempty : {ω : Ω m | ε ≤ |Y' m ω -
      (torusRateSum d m p α * discoveryTime p α (fun e ↦ E m e ω) (v m) (k m) -
        Real.log (k m : ℝ))|} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, Y']
    have heq : torusRateSum d m p α * discoveryTime p α (fun e ↦ E m e ω) (v m) (k m) -
          β * Real.log (((m : ℕ) ^ d : ℕ) : ℝ) -
        (torusRateSum d m p α * discoveryTime p α (fun e ↦ E m e ω) (v m) (k m) -
          Real.log (k m : ℝ)) =
        Real.log (k m : ℝ) - β * Real.log (((m : ℕ) ^ d : ℕ) : ℝ) := by ring
    rwa [heq]
  simp [hempty]

/-- First-order law of large numbers in probability for intermediate discovery times: when
`0 ≤ α < d`, `0 < β < 1`, and `k(m) / (m ^ d) ^ β → 1`, the normalized discovery time
`τ_{k(m)} * (R_n / log (m ^ d))` converges in probability to `β`. -/
theorem tendstoInProbability_discoveryTime_pow {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {α : ℝ} (hα₀ : 0 ≤ α) (hαd : α < (d : ℝ))
    {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    {k : ℕ → ℕ}
    (hk : Tendsto (fun m : ℕ ↦ (k m : ℝ) / (((m ^ d : ℕ) : ℝ) ^ β)) atTop (𝓝 1))
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : ∀ m, Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    {E : ∀ m, TorusEdge d m → Ω m → ℝ}
    (hE : ∀ m : ℕ, 2 ≤ m → IsIidRateOneExp (P m) (E m))
    (v : ∀ m : ℕ, DiscreteTorus d m) :
    TendstoInProbabilityConst atTop P
      (fun m ω ↦
        discoveryTime p α (fun e ↦ E m e ω) (v m) (k m) *
          (torusRateSum d m p α / Real.log ((m ^ d : ℕ) : ℝ)))
      β := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.gumbelMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_gumbelMeasure zero_lt_one 0
  have hd : 1 ≤ d := one_le_dim_of_lt hα₀ hαd
  have hm_val_top : Tendsto (fun m : ℕ+ ↦ (m : ℕ)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨⟨max b 1, by positivity⟩, fun m hm ↦
      (le_max_left b 1).trans hm⟩
  have hk_pnat : Tendsto
      (fun m : ℕ+ ↦ (k m : ℝ) / ((((m : ℕ) ^ d : ℕ) : ℝ) ^ β)) atTop (𝓝 1) :=
    hk.comp hm_val_top
  have hdist := tendstoInDistribution_discoveryTime_pow hp hα₀ hαd hβ₀ hβ₁ hk_pnat
    (Ω := fun m : ℕ+ ↦ Ω m) (P := fun m : ℕ+ ↦ P m)
    (E := fun m : ℕ+ ↦ E m) (fun m hm2 ↦ hE m hm2) (fun m : ℕ+ ↦ v m)
  let Z : ∀ m : ℕ, Ω m → ℝ := fun m ω ↦
    discoveryTime p α (fun e ↦ E m e ω) (v m) (k m) *
      (torusRateSum d m p α / Real.log ((m ^ d : ℕ) : ℝ))
  have hZ_meas : ∀ᶠ m : ℕ in atTop, AEMeasurable (Z m) (P m) := by
    filter_upwards [eventually_ge_atTop 2] with m hm2
    have : NeZero m := ⟨by omega⟩
    let g : (TorusEdge d m → ℝ) → ℝ := fun E₀ ↦
      discoveryTime p α E₀ (v m) (k m) * (torusRateSum d m p α / Real.log ((m ^ d : ℕ) : ℝ))
    have hg : Measurable g := (measurable_discoveryTime p α (v m) (k m)).mul measurable_const
    exact hg.comp_aemeasurable (hE m hm2).hasLaw_edgeSpaceMeasure.aemeasurable
  have hlog_top : Tendsto (fun m : ℕ ↦ Real.log ((m ^ d : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop (by omega : d ≠ 0)))
  have hpnat_to_nat : ∀ {f : ℕ → ℝ},
      Tendsto (fun m : ℕ+ ↦ f m) atTop (𝓝 0) → Tendsto f atTop (𝓝 0) := by
    intro f hf
    rw [Metric.tendsto_nhds] at hf ⊢
    intro η hη
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hf η hη)
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have hn_pos : 0 < n := lt_of_lt_of_le N.2 hn
    exact hN ⟨n, hn_pos⟩ hn
  refine tendstoInProbabilityConst_of_upper_lower hZ_meas
    (fun ε hε ↦ hpnat_to_nat ?_) (fun ε hε ↦ hpnat_to_nat ?_)
  · rw [Metric.tendsto_nhds]
    intro η hη
    have htail_lim : Tendsto
        (fun M : ℝ ↦ 1 - cdf (TauCeti.Probability.gumbelMeasure 0 1) M) atTop (𝓝 0) := by
      have heq : (fun M : ℝ ↦ 1 - cdf (TauCeti.Probability.gumbelMeasure 0 1) M) =
          fun M : ℝ ↦ 1 - Real.exp (-Real.exp (-M)) := by
        ext M; rw [TauCeti.Probability.cdf_gumbelMeasure_eq zero_lt_one 0 M]; simp
      rw [heq]
      have h1 : Tendsto (fun M : ℝ ↦ -Real.exp (-M)) atTop (𝓝 0) := by
        simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).neg
      have h2 : Tendsto (fun M : ℝ ↦ 1 - Real.exp (-Real.exp (-M))) atTop (𝓝 (1 - Real.exp 0)) :=
        tendsto_const_nhds.sub ((Real.continuous_exp.tendsto 0).comp h1)
      simpa using h2
    obtain ⟨M, hM⟩ := eventually_atTop.mp
      ((htail_lim.eventually (gt_mem_nhds (half_pos hη))).and (eventually_gt_atTop 0))
    obtain ⟨hM_eta, hM_pos⟩ := hM (max M 1) (le_max_left M 1)
    let M₀ := max M 1
    have hcdf_M₀ := tendsto_cdf_of_tendstoInDistribution_real
      (fun m : ℕ+ ↦ P m) hdist continuous_cdf_gumbelZeroOne.continuousAt (t := M₀)
    have hcomp_lim : Tendsto
        (fun m : ℕ+ ↦ 1 - (P m).real {ω |
          torusRateSum d m p α * discoveryTime p α (fun e ↦ E m e ω) (v m) (k m) -
            β * Real.log (((m : ℕ) ^ d : ℕ) : ℝ) ≤ M₀})
        atTop (𝓝 (1 - cdf (TauCeti.Probability.gumbelMeasure 0 1) M₀)) :=
      tendsto_const_nhds.sub hcdf_M₀
    have hev_close := (Metric.tendsto_nhds.mp hcomp_lim) (η / 2) (half_pos hη)
    have hev_L : ∀ᶠ m : ℕ+ in atTop,
        0 < Real.log (((m : ℕ) ^ d : ℕ) : ℝ) ∧
          M₀ + 1 ≤ ε * Real.log (((m : ℕ) ^ d : ℕ) : ℝ) := by
      have hL_pnat := hlog_top.comp hm_val_top
      exact (hL_pnat.eventually (eventually_gt_atTop 0)).and
        ((hL_pnat.const_mul_atTop' hε).eventually (eventually_ge_atTop (M₀ + 1)))
    filter_upwards [hev_close, hev_L] with m hm_close ⟨hL_pos, hL_ge⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    have hsub : {ω : Ω m | β + ε ≤ Z m ω} ⊆
        {ω : Ω m |
          torusRateSum d m p α * discoveryTime p α (fun e ↦ E m e ω) (v m) (k m) -
            β * Real.log (((m : ℕ) ^ d : ℕ) : ℝ) ≤ M₀}ᶜ := fun ω hω ↦ by
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
      change β + ε ≤ _ at hω
      have hmul_L := mul_le_mul_of_nonneg_right hω hL_pos.le
      have hrhs : Z m ω * Real.log (((m : ℕ) ^ d : ℕ) : ℝ) =
          torusRateSum d m p α * discoveryTime p α (fun e ↦ E m e ω) (v m) (k m) := by
        dsimp [Z]; field_simp [hL_pos.ne']
      linarith
    have hnull_meas : NullMeasurableSet
        {ω : Ω m |
          torusRateSum d m p α * discoveryTime p α (fun e ↦ E m e ω) (v m) (k m) -
            β * Real.log (((m : ℕ) ^ d : ℕ) : ℝ) ≤ M₀} (P m) :=
      (hdist.forall_aemeasurable m).nullMeasurable measurableSet_Iic
    have hcompl_prob : (P m).real
        {ω : Ω m |
          torusRateSum d m p α * discoveryTime p α (fun e ↦ E m e ω) (v m) (k m) -
            β * Real.log (((m : ℕ) ^ d : ℕ) : ℝ) ≤ M₀}ᶜ =
        1 - (P m).real {ω : Ω m |
          torusRateSum d m p α * discoveryTime p α (fun e ↦ E m e ω) (v m) (k m) -
            β * Real.log (((m : ℕ) ^ d : ℕ) : ℝ) ≤ M₀} := by
      rw [measureReal_def, prob_compl_eq_one_sub₀ hnull_meas,
        ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one,
        measureReal_def]
    rw [Real.dist_eq] at hm_close
    have h1 := (measureReal_mono hsub).trans_eq hcompl_prob
    linarith [abs_lt.mp hm_close]
  · rw [Metric.tendsto_nhds]
    intro η hη
    have htail_lim : Tendsto
        (fun M : ℝ ↦ cdf (TauCeti.Probability.gumbelMeasure 0 1) (-M)) atTop (𝓝 0) := by
      have heq : (fun M : ℝ ↦ cdf (TauCeti.Probability.gumbelMeasure 0 1) (-M)) =
          fun M : ℝ ↦ Real.exp (-Real.exp M) := by
        ext M; rw [TauCeti.Probability.cdf_gumbelMeasure_eq zero_lt_one 0 (-M)]; simp
      rw [heq]
      exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp Real.tendsto_exp_atTop)
    obtain ⟨M, hM⟩ := eventually_atTop.mp (htail_lim.eventually (gt_mem_nhds (half_pos hη)))
    let M₀ := max M 1
    have hM_eta : cdf (TauCeti.Probability.gumbelMeasure 0 1) (-M₀) < η / 2 :=
      hM M₀ (le_max_left M 1)
    have hcdf_M₀ := tendsto_cdf_of_tendstoInDistribution_real
      (fun m : ℕ+ ↦ P m) hdist continuous_cdf_gumbelZeroOne.continuousAt (t := -M₀)
    have hev_close := (Metric.tendsto_nhds.mp hcdf_M₀) (η / 2) (half_pos hη)
    have hev_L : ∀ᶠ m : ℕ+ in atTop,
        0 < Real.log (((m : ℕ) ^ d : ℕ) : ℝ) ∧
          M₀ ≤ ε * Real.log (((m : ℕ) ^ d : ℕ) : ℝ) := by
      have hL_pnat := hlog_top.comp hm_val_top
      exact (hL_pnat.eventually (eventually_gt_atTop 0)).and
        ((hL_pnat.const_mul_atTop' hε).eventually (eventually_ge_atTop M₀))
    filter_upwards [hev_close, hev_L] with m hm_close ⟨hL_pos, hL_ge⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    have hsub : {ω : Ω m | Z m ω ≤ β - ε} ⊆
        {ω : Ω m |
          torusRateSum d m p α * discoveryTime p α (fun e ↦ E m e ω) (v m) (k m) -
            β * Real.log (((m : ℕ) ^ d : ℕ) : ℝ) ≤ -M₀} := fun ω hω ↦ by
      change _ ≤ β - ε at hω
      change _ ≤ -M₀
      have hmul_L := mul_le_mul_of_nonneg_right hω hL_pos.le
      have hlhs : Z m ω * Real.log (((m : ℕ) ^ d : ℕ) : ℝ) =
          torusRateSum d m p α * discoveryTime p α (fun e ↦ E m e ω) (v m) (k m) := by
        dsimp [Z]; field_simp [hL_pos.ne']
      linarith
    rw [Real.dist_eq] at hm_close
    have h1 : (P m).real {ω | Z m ω ≤ β - ε} ≤
        (P m).real {ω |
          torusRateSum d m p α * discoveryTime p α (fun e ↦ E m e ω) (v m) (k m) -
            β * Real.log (((m : ℕ) ^ d : ℕ) : ℝ) ≤ -M₀} :=
      measureReal_mono hsub
    linarith [abs_lt.mp hm_close]

end Papers.arxiv_2311_16088
