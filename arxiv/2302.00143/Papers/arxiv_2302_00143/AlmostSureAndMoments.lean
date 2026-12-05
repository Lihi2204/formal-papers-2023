module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucy Martinez, Doron Zeilberger, "How many
   Dice Rolls Would It Take to Reach Your Favorite Kind of Number?", arXiv:2302.00143
   (arXiv:2302.00143v1), https://arxiv.org/abs/2302.00143v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2302_00143.Defs
public import Papers.arxiv_2302_00143.TargetSets

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.Chebyshev
import TauCeti.Probability.MarkovChain.MarkovProperty
import TauCeti.Probability.MarkovChain.StrongMarkov.Basic
import TauCeti.Probability.Renewal.Lattice.Blackwell

/-!
# Renewal Lower Bounds and Almost-Sure Hitting for Dice Random Walks (`arXiv:2302.00143v1`)

Probabilistic analysis of dice-rolling hitting games on `ℕ` from Lucy Martinez and Doron
Zeilberger, *"How many Dice Rolls Would It Take to Reach Your Favorite Kind of Number?"*
(`arXiv:2302.00143v1`), proved under standard Lean axioms without invoking the Prime Number
Theorem:

- **Lattice Blackwell renewal hitting lower bound**: `tendsto_prob_exists_eq_inv_mean` and
  `exists_pos_hit_singleton_ge` show that every aperiodic bounded-step die hits sufficiently
  distant targets with uniformly positive probability `δ > 0`.
- **Strong Markov decay and almost-sure hitting**: `overshootTime`,
  `overshoot_miss_prob_le_pow`, `ae_hittingRound_ne_top_iff_tendsto_roundSurviveProb`,
  `roundSurviveProb_le_pow_of_spaced`, and `ae_hittingRound_ne_top_of_infinite` establish
  geometric survival bounds across `(n + L)`-spaced target sequences and almost-sure hitting for
  every infinite target set.

## Source correspondence

- `main.tex` (`arXiv:2302.00143v1`), lines 148–152: almost-sure
  termination of hitting games on infinite target sets.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_00143

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### Part 1: Lattice Blackwell Renewal Hitting Lower Bound -/

section RenewalHitting

private def nnrealStepMeasure (w : PMF ℕ) : Measure ℝ≥0 :=
  w.toMeasure.map ((↑) : ℕ → ℝ≥0)

private instance instIsProbabilityMeasure_nnrealStepMeasure (w : PMF ℕ) :
    IsProbabilityMeasure (nnrealStepMeasure w) :=
  ⟨by
    dsimp only [nnrealStepMeasure]
    rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩

private lemma nnrealStepMeasure_apply_singleton (w : PMF ℕ) (k : ℕ) :
    nnrealStepMeasure w {(k : ℝ≥0)} = w k := by
  dsimp only [nnrealStepMeasure]
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  have hpre : ((↑) : ℕ → ℝ≥0) ⁻¹' {(k : ℝ≥0)} = {k} := by
    ext m
    simp
  rw [hpre, PMF.toMeasure_apply_singleton w k (measurableSet_singleton k)]

private lemma isLatticeSpan_one_nnrealStepMeasure (w : PMF ℕ) :
    (nnrealStepMeasure w).IsLatticeSpan 1 := by
  rw [Measure.isLatticeSpan_iff]
  refine ⟨one_pos, ?_⟩
  dsimp only [nnrealStepMeasure]
  have hmeas : MeasurableSet (range fun k : ℕ ↦ (k : ℝ≥0) * 1) :=
    (countable_range _).measurableSet
  exact (ae_map_iff (measurable_of_countable _).aemeasurable hmeas).mpr
    (Eventually.of_forall fun k ↦ ⟨k, mul_one (k : ℝ≥0)⟩)

private lemma isGreatest_isLatticeSpan_one_nnrealStepMeasure (w : PMF ℕ)
    (hw0 : w 0 = 0) (hgcd : Nat.setGcd w.support = 1) :
    IsGreatest {b | (nnrealStepMeasure w).IsLatticeSpan b} 1 := by
  rw [Measure.isGreatest_setOf_isLatticeSpan_iff]
  refine ⟨isLatticeSpan_one_nnrealStepMeasure w, ?_⟩
  have hset : {k : ℕ | 0 < k ∧ 0 < nnrealStepMeasure w {(k : ℝ≥0) * 1}} = w.support := by
    ext k
    simp only [Set.mem_ofPred_eq, mul_one, nnrealStepMeasure_apply_singleton,
      PMF.mem_support_iff, pos_iff_ne_zero]
    exact ⟨fun h ↦ h.2, fun hk ↦ ⟨fun h0 ↦ hk (h0 ▸ hw0), hk⟩⟩
  rw [hset, hgcd]

private lemma lintegral_nnrealStepMeasure_eq_sum (w : PMF ℕ) {n : ℕ}
    (hw_le : ∀ i, w i ≠ 0 → i ≤ n) :
    ∫⁻ t : ℝ≥0, (t : ℝ≥0∞) ∂nnrealStepMeasure w =
      ∑ i ∈ Finset.Iic n, w i * (i : ℝ≥0∞) := by
  have hmap : ∫⁻ t : ℝ≥0, (t : ℝ≥0∞) ∂nnrealStepMeasure w =
      ∫⁻ k : ℕ, (k : ℝ≥0∞) ∂w.toMeasure := by
    dsimp only [nnrealStepMeasure]
    rw [lintegral_map (by fun_prop) (measurable_of_countable _)]
    simp
  rw [hmap]
  have hae : (fun k : ℕ ↦ (k : ℝ≥0∞)) =ᵐ[w.toMeasure]
      fun k ↦ ∑ i ∈ Finset.Iic n, ({i} : Set ℕ).indicator (fun _ ↦ (i : ℝ≥0∞)) k := by
    have hle : ∀ᵐ k ∂w.toMeasure, k ≤ n := by
      rw [ae_iff, PMF.toMeasure_apply_eq_zero_iff w (Set.to_countable _).measurableSet,
        Set.disjoint_left]
      intro k hk
      rw [PMF.mem_support_iff] at hk
      simp only [Set.mem_ofPred_eq, not_not]
      exact hw_le k hk
    filter_upwards [hle] with k hk
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hik
      simp [Ne.symm hik]
    · intro hnot
      exact absurd (Finset.mem_Iic.mpr hk) hnot
  rw [lintegral_congr_ae hae,
    lintegral_finsetSum _ (fun i _ ↦ measurable_const.indicator (measurableSet_singleton i))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lintegral_indicator_const (measurableSet_singleton i),
    PMF.toMeasure_apply_singleton w i (measurableSet_singleton i), mul_comm]

private lemma lintegral_nnrealStepMeasure_bounds (w : PMF ℕ) {n : ℕ}
    (hw0 : w 0 = 0) (hw_le : ∀ i, w i ≠ 0 → i ≤ n) :
    1 ≤ ∫⁻ t : ℝ≥0, (t : ℝ≥0∞) ∂nnrealStepMeasure w ∧
      ∫⁻ t : ℝ≥0, (t : ℝ≥0∞) ∂nnrealStepMeasure w ≤ n := by
  rw [lintegral_nnrealStepMeasure_eq_sum w hw_le]
  have hsum_one : ∑ i ∈ Finset.Iic n, w i = 1 := by
    have hts : ∑' i, w i = ∑ i ∈ Finset.Iic n, w i :=
      tsum_eq_sum fun i hi ↦ by
        rw [Finset.mem_Iic] at hi
        by_contra hne
        exact hi (hw_le i hne)
    exact hts.symm.trans w.tsum_coe
  constructor
  · rw [← hsum_one]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hw : w i = 0
    · simp [hw]
    · have hi1 : (1 : ℝ≥0∞) ≤ i := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr fun (h0 : i = 0) ↦ hw (h0 ▸ hw0)
      simpa using mul_le_mul_of_nonneg_left hi1 zero_le
  · calc
      ∑ i ∈ Finset.Iic n, w i * (i : ℝ≥0∞)
          ≤ ∑ i ∈ Finset.Iic n, w i * (n : ℝ≥0∞) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hin : (i : ℝ≥0∞) ≤ n := by exact_mod_cast Finset.mem_Iic.mp hi
            exact mul_le_mul_of_nonneg_left hin zero_le
      _ = (∑ i ∈ Finset.Iic n, w i) * (n : ℝ≥0∞) := (Finset.sum_mul _ _ _).symm
      _ = n := by rw [hsum_one, one_mul]

private lemma lintegral_nnrealStepMeasure_eq_ofReal_mean (w : PMF ℕ) {n : ℕ}
    (hw_le : ∀ i, w i ≠ 0 → i ≤ n) :
    ∫⁻ t : ℝ≥0, (t : ℝ≥0∞) ∂nnrealStepMeasure w =
      ENNReal.ofReal (∑' i, (w i).toReal * (i : ℝ)) := by
  rw [lintegral_nnrealStepMeasure_eq_sum w hw_le]
  have hsupp_real : ∀ i ∉ Finset.Iic n, (w i).toReal * (i : ℝ) = 0 := by
    intro i hi
    rw [Finset.mem_Iic] at hi
    have hw : w i = 0 := by
      by_contra hne
      exact hi (hw_le i hne)
    simp [hw]
  rw [tsum_eq_sum hsupp_real, ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ by positivity)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (w.apply_ne_top i),
    ENNReal.ofReal_natCast]

private lemma diceWalkLaw_apply_eval_add (w : PMF ℕ) (x d k : ℕ) :
    diceWalkLaw w x {ω | ω k = x + d} = w.toMeasure.convolutionPower k {d} := by
  rw [diceWalkLaw_def, Measure.markovChainLaw_setOf_apply_eq_comp,
    Measure.dirac_bind (ProbabilityTheory.Kernel.measurable _),
    Measure.additiveWalk_pow, Measure.additiveWalk_apply_singleton,
    ite_eq_left (Nat.le_add_right x d), Nat.add_sub_cancel_left]

private lemma renewalMeasure_nnrealStepMeasure_singleton_eq (w : PMF ℕ) (hw0 : w 0 = 0)
    (x d : ℕ) :
    (nnrealStepMeasure w).renewalMeasure {(d : ℝ≥0)} =
      diceWalkLaw w x {ω | ∃ k, ω k = x + d} := by
  let f : ℕ →+ ℝ≥0 := Nat.castAddMonoidHom ℝ≥0
  have hf_eq : nnrealStepMeasure w = w.toMeasure.map f := rfl
  rw [hf_eq, ← Measure.map_renewalMeasure w.toMeasure f (measurable_of_countable _),
    Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  have hpre : (f : ℕ → ℝ≥0) ⁻¹' {(d : ℝ≥0)} = {d} := by
    ext m
    simp [f]
  rw [hpre, Measure.renewalMeasure_apply]
  simp_rw [← diceWalkLaw_apply_eval_add w x d]
  let S : Set (ℕ → ℕ) := {ω | ∀ k, ω k < ω (k + 1)}
  have hS_meas : MeasurableSet S := by
    have heq : S = ⋂ k : ℕ, (fun ω : ℕ → ℕ ↦ (ω k, ω (k + 1))) ⁻¹' {p : ℕ × ℕ | p.1 < p.2} := by
      ext ω
      simp [S]
    rw [heq]
    exact MeasurableSet.iInter fun k ↦
      ((Set.to_countable _).measurableSet).preimage (by fun_prop)
  have hS_ae : ∀ᵐ ω ∂diceWalkLaw w x, ω ∈ S := by
    filter_upwards [diceWalkLaw_ae_strictMono w x hw0] with ω hω
    exact fun k ↦ hω (Nat.lt_succ_self k)
  have hinter_eq : ∀ (A : Set (ℕ → ℕ)), diceWalkLaw w x (A ∩ S) = diceWalkLaw w x A := by
    intro A
    apply measure_congr
    filter_upwards [hS_ae] with ω hω
    simp [hω]
  simp_rw [← hinter_eq {ω | ω _ = x + d}]
  have hdisj : Pairwise (Function.onFun Disjoint fun k : ℕ ↦ {ω : ℕ → ℕ | ω k = x + d} ∩ S) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro ω hi hj
    have hmono : StrictMono ω := strictMono_nat_of_lt_succ hi.2
    exact hij (hmono.injective (hi.1.trans hj.1.symm))
  have hm : ∀ k : ℕ, MeasurableSet ({ω : ℕ → ℕ | ω k = x + d} ∩ S) := fun k ↦
    ((measurableSet_singleton (x + d)).preimage (measurable_pi_apply k)).inter hS_meas
  rw [← measure_iUnion hdisj hm]
  have hu : (⋃ k : ℕ, {ω : ℕ → ℕ | ω k = x + d} ∩ S) = {ω | ∃ k, ω k = x + d} ∩ S := by
    ext ω
    simp [S]
  rw [hu, hinter_eq]

/-- **Stationary hitting limit for an aperiodic bounded-step die.** Under `w 0 = 0`, bounded
support in `{1, ..., n}`, and `Nat.setGcd w.support = 1`, the probability that the walk started
at `x` ever visits `x + d` converges as `d → ∞` to the reciprocal of the mean roll
`(∑' i, (w i).toReal * (i : ℝ))⁻¹`. -/
theorem tendsto_prob_exists_eq_inv_mean {w : PMF ℕ} {n : ℕ}
    (hw0 : w 0 = 0) (hw_le : ∀ i, w i ≠ 0 → i ≤ n) (hgcd : Nat.setGcd w.support = 1) (x : ℕ) :
    Tendsto (fun d : ℕ ↦ (diceWalkLaw w x).real {ω | ∃ k, ω k = x + d}) atTop
      (𝓝 (∑' i, (w i).toReal * (i : ℝ))⁻¹) := by
  have hspan := isLatticeSpan_one_nnrealStepMeasure w
  have hmax := isGreatest_isLatticeSpan_one_nnrealStepMeasure w hw0 hgcd
  have hlim := hspan.tendsto_renewalMeasure_real_mul hmax
  have hbounds := lintegral_nnrealStepMeasure_bounds w hw0 hw_le
  have hmean_eq := lintegral_nnrealStepMeasure_eq_ofReal_mean w hw_le
  have hpos_real : 0 < ∑' i, (w i).toReal * (i : ℝ) := by
    by_contra hle
    push Not at hle
    rw [ENNReal.ofReal_eq_zero.mpr hle] at hmean_eq
    rw [hmean_eq] at hbounds
    exact absurd hbounds.1 (by simp)
  have hlim_val : ((1 : ℝ≥0) : ℝ) *
      ((∫⁻ t : ℝ≥0, (t : ℝ≥0∞) ∂nnrealStepMeasure w)⁻¹).toReal =
      (∑' i, (w i).toReal * (i : ℝ))⁻¹ := by
    rw [NNReal.coe_one, one_mul, hmean_eq, ← ENNReal.ofReal_inv_of_pos hpos_real,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hpos_real.le)]
  rw [hlim_val] at hlim
  refine hlim.congr fun d ↦ ?_
  rw [mul_one, measureReal_def, renewalMeasure_nnrealStepMeasure_singleton_eq w hw0 x d,
    measureReal_def]

/-- **Uniform singleton hitting lower bound.** For any die `w` with `w 0 = 0`, support in
`{1, ..., n}`, and `Nat.setGcd w.support = 1`, there exist a threshold `L ≥ 1` and `0 < δ < 1`
such that from every starting point `x`, every target `m ≥ x + L` is visited by the walk with
probability at least `δ`. -/
theorem exists_pos_hit_singleton_ge {w : PMF ℕ} {n : ℕ}
    (hw0 : w 0 = 0) (hw_le : ∀ i, w i ≠ 0 → i ≤ n)
    (hgcd : Nat.setGcd w.support = 1) :
    ∃ L : ℕ, ∃ δ : ℝ, 1 ≤ L ∧ 0 < δ ∧ δ < 1 ∧
      ∀ (x m : ℕ), x + L ≤ m → δ ≤ (diceWalkLaw w x).real {ω | ∃ k, ω k = m} := by
  have hlim0 := tendsto_prob_exists_eq_inv_mean hw0 hw_le hgcd 0
  have hbounds := lintegral_nnrealStepMeasure_bounds w hw0 hw_le
  have hmean_eq := lintegral_nnrealStepMeasure_eq_ofReal_mean w hw_le
  set μ := ∑' i, (w i).toReal * (i : ℝ)
  have hμ_ge_one : 1 ≤ μ := by
    by_contra hlt
    push Not at hlt
    have hof : ENNReal.ofReal μ < 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr hlt
    exact (hbounds.1.trans_eq hmean_eq).not_gt hof
  have hinv_pos : 0 < μ⁻¹ := inv_pos.mpr (zero_lt_one.trans_le hμ_ge_one)
  have hinv_le_one : μ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hμ_ge_one
  let δ : ℝ := μ⁻¹ / 2
  have hδ_pos : 0 < δ := half_pos hinv_pos
  have hδ_lt_one : δ < 1 := by
    dsimp only [δ]
    linarith
  have hδ_lt_inv : δ < μ⁻¹ := half_lt_self hinv_pos
  have hev := (tendsto_order.mp hlim0).1 δ hδ_lt_inv
  rw [eventually_atTop] at hev
  obtain ⟨L₀, hL₀⟩ := hev
  refine ⟨max 1 L₀, δ, le_max_left 1 L₀, hδ_pos, hδ_lt_one, fun x m hxm ↦ ?_⟩
  have hd_ge : L₀ ≤ m - x := by
    have hmax_le : max 1 L₀ ≤ m - x := Nat.le_sub_of_add_le' hxm
    exact (le_max_right 1 L₀).trans hmax_le
  have h0d : (diceWalkLaw w 0).real {ω | ∃ k, ω k = 0 + (m - x)} =
      (diceWalkLaw w x).real {ω | ∃ k, ω k = m} := by
    have heq0 := renewalMeasure_nnrealStepMeasure_singleton_eq w hw0 0 (m - x)
    have heqx := renewalMeasure_nnrealStepMeasure_singleton_eq w hw0 x (m - x)
    have hmx : x + (m - x) = m := Nat.add_sub_of_le (by omega)
    rw [measureReal_def, ← heq0, heqx, hmx, measureReal_def]
  rw [← h0d]
  exact (hL₀ (m - x) hd_ge).le

end RenewalHitting

/-! ### Part 2: Strong Markov Geometric Decay and Infinite-Set Hitting -/

section StrongMarkovDecay

/-- First time `k ≥ 0` at which the walk enters `{y | m ≤ y}` (or `⊤` if it never reaches `m`). -/
def overshootTime (m : ℕ) : (ℕ → ℕ) → WithTop ℕ :=
  MeasureTheory.hittingAfter (fun k (ω : ℕ → ℕ) ↦ ω k) {y | m ≤ y} 0

/-- Defining equation of `overshootTime`. -/
theorem overshootTime_def (m : ℕ) :
    overshootTime m = MeasureTheory.hittingAfter (fun k (ω : ℕ → ℕ) ↦ ω k) {y | m ≤ y} 0 := rfl

/-- `overshootTime m` is a stopping time of the natural coordinate filtration `piLE`. -/
theorem isStoppingTime_overshootTime (m : ℕ) :
    MeasureTheory.IsStoppingTime (MeasureTheory.Filtration.piLE (X := fun _ : ℕ ↦ ℕ))
      (overshootTime m) :=
  MeasureTheory.Filtration.adapted_piLE.isStoppingTime_hittingAfter
    (Set.to_countable _).measurableSet

/-- `overshootTime m` is measurable on path space. -/
theorem measurable_overshootTime (m : ℕ) : Measurable (overshootTime m) :=
  (isStoppingTime_overshootTime m).measurable'

private lemma coe_untopD_zero {z : WithTop ℕ} (hz : z ≠ ⊤) :
    ((z.untopD 0 : ℕ) : WithTop ℕ) = z := by
  induction z using WithTop.recTopCoe with
  | top => exact (hz rfl).elim
  | coe a => rfl

private lemma stoppedValue_eq_untopD_zero {β : Type*} (u : ℕ → (ℕ → ℕ) → β)
    {τ : (ℕ → ℕ) → WithTop ℕ} {ω : ℕ → ℕ} (h : τ ω ≠ ⊤) :
    MeasureTheory.stoppedValue u τ ω = u ((τ ω).untopD 0) ω :=
  MeasureTheory.stoppedValue_of_eq (coe_untopD_zero h).symm

private lemma measureReal_mono_ae_of_prob {μ : Measure (ℕ → ℕ)} [IsFiniteMeasure μ]
    {A B : Set (ℕ → ℕ)} (h : A ≤ᵐ[μ] B) : μ.real A ≤ μ.real B :=
  ENNReal.toReal_mono (measure_ne_top μ B) (measure_mono_ae h)

private lemma measureReal_le_one_of_prob (μ : Measure (ℕ → ℕ)) [IsProbabilityMeasure μ]
    (A : Set (ℕ → ℕ)) : μ.real A ≤ 1 := by
  calc
    μ.real A ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ A)
    _ = 1 := probReal_univ

private lemma ae_good_step_walk (w : PMF ℕ) (init n : ℕ)
    (hw0 : w 0 = 0) (hw_le : ∀ i, w i ≠ 0 → i ≤ n) :
    ∀ᵐ ω ∂diceWalkLaw w init,
      ω 0 = init ∧ ∀ k, ω k + 1 ≤ ω (k + 1) ∧ ω (k + 1) ≤ ω k + n := by
  have hinc : ∀ᵐ b ∂w.toMeasure, 1 ≤ b ∧ b ≤ n := by
    rw [ae_iff, PMF.toMeasure_apply_eq_zero_iff w (Set.to_countable _).measurableSet,
      Set.disjoint_left]
    intro b hb
    rw [PMF.mem_support_iff] at hb
    simp only [Set.mem_ofPred_eq, not_not]
    exact ⟨Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hb (h0 ▸ hw0), hw_le b hb⟩
  have hstep : ∀ᵐ ω ∂diceWalkLaw w init,
      ∀ k, ω k + 1 ≤ ω (k + 1) ∧ ω (k + 1) ≤ ω k + n := by
    refine ae_all_iff.2 fun k ↦ ?_
    let S : Set (ℕ × ℕ) := {p | p.1 + 1 ≤ p.2 ∧ p.2 ≤ p.1 + n}
    have hS : MeasurableSet S := (Set.to_countable _).measurableSet
    refine (ae_map_iff (μ := diceWalkLaw w init) (f := fun ω : ℕ → ℕ ↦ (ω k, ω (k + 1)))
      (by fun_prop) hS).1 ?_
    rw [diceWalkLaw_def, TauCeti.Probability.markovChainLaw_map_pair_succ,
      Measure.ae_compProd_iff hS]
    refine ae_of_all _ fun y ↦ ?_
    rw [Measure.additiveWalk_apply]
    have hSy : MeasurableSet {b : ℕ | y + 1 ≤ b ∧ b ≤ y + n} := (Set.to_countable _).measurableSet
    exact (ae_map_iff (f := fun b ↦ y + b) Measurable.of_discrete.aemeasurable hSy).2
      (hinc.mono fun b hb ↦ ⟨by omega, by omega⟩)
  filter_upwards [diceWalkLaw_ae_zero w init, hstep] with ω h0 hs
  exact ⟨h0, hs⟩

private lemma overshootTime_mem_of_ne_top {m : ℕ} {ω : ℕ → ℕ} (hne : overshootTime m ω ≠ ⊤) :
    m ≤ ω ((overshootTime m ω).untopD 0) := by
  let t := (overshootTime m ω).untopD 0
  have ht_eq : overshootTime m ω = (t : WithTop ℕ) := (coe_untopD_zero hne).symm
  have hle : overshootTime m ω ≤ (t : WithTop ℕ) := ht_eq.le
  rw [overshootTime_def, ← WithTop.coe_natCast t, MeasureTheory.hittingAfter_le_iff] at hle
  obtain ⟨j, ⟨_, hjt⟩, hmj⟩ := hle
  rcases eq_or_lt_of_le hjt with rfl | hjlt
  · exact hmj
  · exfalso
    have hj_lt : (j : WithTop ℕ) < overshootTime m ω := by
      rw [ht_eq, ← WithTop.coe_natCast j, ← WithTop.coe_natCast t, WithTop.coe_lt_coe]
      exact hjlt
    exact MeasureTheory.notMem_of_lt_hittingAfter hj_lt (Nat.zero_le j) hmj

private lemma overshootTime_good_props {ω : ℕ → ℕ} {init n m : ℕ}
    (h0 : ω 0 = init) (hstep : ∀ k, ω k + 1 ≤ ω (k + 1) ∧ ω (k + 1) ≤ ω k + n)
    (hm : init ≤ m) :
    overshootTime m ω ≠ ⊤ ∧
      m ≤ ω ((overshootTime m ω).untopD 0) ∧
      ω ((overshootTime m ω).untopD 0) ≤ m + n := by
  have hgrow : ∀ k, init + k ≤ ω k := by
    intro k
    induction k with
    | zero => simp [h0]
    | succ k ih =>
      have hk := (hstep k).1
      omega
  have hle_m : overshootTime m ω ≤ (m : WithTop ℕ) := by
    rw [overshootTime_def]
    have hgm := hgrow m
    exact MeasureTheory.hittingAfter_le_of_mem (Nat.zero_le m) (show m ≤ ω m by omega)
  have hne_top : overshootTime m ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hle_m
  have hmem : m ≤ ω ((overshootTime m ω).untopD 0) := overshootTime_mem_of_ne_top hne_top
  refine ⟨hne_top, hmem, ?_⟩
  have ht_eq : overshootTime m ω = (((overshootTime m ω).untopD 0 : ℕ) : WithTop ℕ) :=
    (coe_untopD_zero hne_top).symm
  rcases eq_zero_or_pos ((overshootTime m ω).untopD 0) with ht0 | htpos
  · rw [ht0, h0]
    omega
  · obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero htpos.ne'
    have slt : (s : WithTop ℕ) < overshootTime m ω := by
      rw [ht_eq, hs]
      exact WithTop.coe_lt_coe.mpr (Nat.lt_succ_self s)
    have hnot : ¬ m ≤ ω s :=
      MeasureTheory.notMem_of_lt_hittingAfter slt (Nat.zero_le s)
    have hs_up := (hstep s).2
    rw [hs, Nat.succ_eq_add_one]
    omega

private lemma overshootTime_shift_of_le {ω : ℕ → ℕ} {m₀ M : ℕ}
    (hm : m₀ ≤ M) (hne : overshootTime m₀ ω ≠ ⊤) :
    (overshootTime M ω ≠ ⊤ ↔
      overshootTime M (MeasureTheory.stoppedValue
        (fun k ↦ (TauCeti.Probability.shift ℕ)^[k]) (overshootTime m₀) ω) ≠ ⊤) ∧
    (overshootTime M ω ≠ ⊤ →
      ω ((overshootTime M ω).untopD 0) =
        MeasureTheory.stoppedValue (fun k ↦ (TauCeti.Probability.shift ℕ)^[k])
          (overshootTime m₀) ω
          ((overshootTime M (MeasureTheory.stoppedValue
            (fun k ↦ (TauCeti.Probability.shift ℕ)^[k]) (overshootTime m₀) ω)).untopD 0)) := by
  set t := (overshootTime m₀ ω).untopD 0
  set η := MeasureTheory.stoppedValue
    (fun k ↦ (TauCeti.Probability.shift ℕ)^[k]) (overshootTime m₀) ω
  have ht_eq : overshootTime m₀ ω = (t : WithTop ℕ) := (coe_untopD_zero hne).symm
  have hη_eq : η = (TauCeti.Probability.shift ℕ)^[t] ω :=
    stoppedValue_eq_untopD_zero (fun k w ↦ (TauCeti.Probability.shift ℕ)^[k] w) hne
  have hη_apply : ∀ k, η k = ω (t + k) := by
    intro k
    rw [hη_eq, TauCeti.Probability.shift_iterate_apply, Nat.add_comm]
  have hbefore : ∀ r < t, ¬ M ≤ ω r := by
    intro r hr hMr
    have hr_lt : (r : WithTop ℕ) < overshootTime m₀ ω := ht_eq ▸ WithTop.coe_lt_coe.mpr hr
    have hnmem := MeasureTheory.notMem_of_lt_hittingAfter hr_lt (Nat.zero_le r)
    exact hnmem (hm.trans hMr)
  have hiff_top : overshootTime M ω = ⊤ ↔ overshootTime M η = ⊤ := by
    simp only [overshootTime_def, MeasureTheory.hittingAfter_eq_top_iff, Nat.zero_le,
      forall_true_left, Set.mem_ofPred_eq, hη_apply]
    constructor
    · intro hall k
      exact hall (t + k)
    · intro hall r
      by_cases hrt : r < t
      · exact hbefore r hrt
      · have hex : r = t + (r - t) := (Nat.add_sub_of_le (not_lt.mp hrt)).symm
        rw [hex]
        exact hall (r - t)
  refine ⟨not_congr hiff_top, fun hM_ne ↦ ?_⟩
  have hη_ne : overshootTime M η ≠ ⊤ := (not_congr hiff_top).mp hM_ne
  set s₁ := (overshootTime M ω).untopD 0
  set s₂ := (overshootTime M η).untopD 0
  have hs₁_eq : overshootTime M ω = (s₁ : WithTop ℕ) := (coe_untopD_zero hM_ne).symm
  have hs₂_eq : overshootTime M η = (s₂ : WithTop ℕ) := (coe_untopD_zero hη_ne).symm
  have hs₁_mem : M ≤ ω s₁ := overshootTime_mem_of_ne_top hM_ne
  have hs₂_mem : M ≤ ω (t + s₂) := by
    have hm' : M ≤ η s₂ := overshootTime_mem_of_ne_top hη_ne
    rwa [hη_apply] at hm'
  have ht_le_s₁ : t ≤ s₁ := by
    by_contra hlt
    exact hbefore s₁ (not_le.mp hlt) hs₁_mem
  have hs₁_le : s₁ ≤ t + s₂ := by
    have hle : overshootTime M ω ≤ ((t + s₂ : ℕ) : WithTop ℕ) :=
      MeasureTheory.hittingAfter_le_of_mem (Nat.zero_le _) hs₂_mem
    rw [hs₁_eq, ← WithTop.coe_natCast s₁, ← WithTop.coe_natCast (t + s₂),
      WithTop.coe_le_coe] at hle
    exact_mod_cast hle
  have hs₂_le : s₂ ≤ s₁ - t := by
    have hmem_sub : M ≤ η (s₁ - t) := by
      rw [hη_apply, Nat.add_sub_of_le ht_le_s₁]
      exact hs₁_mem
    have hle : overshootTime M η ≤ ((s₁ - t : ℕ) : WithTop ℕ) :=
      MeasureTheory.hittingAfter_le_of_mem (Nat.zero_le _) hmem_sub
    rw [hs₂_eq, ← WithTop.coe_natCast s₂, ← WithTop.coe_natCast (s₁ - t),
      WithTop.coe_le_coe] at hle
    exact_mod_cast hle
  have hs_eq : s₁ = t + s₂ := by omega
  rw [hη_apply, hs_eq]

private lemma measurable_eval_overshootTime (m : ℕ) :
    Measurable (fun ω : ℕ → ℕ ↦ ω ((overshootTime m ω).untopD 0)) := by
  intro s _
  rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
  refine MeasurableSet.biUnion (Set.to_countable s) fun y _ ↦ ?_
  have heq : (fun ω : ℕ → ℕ ↦ ω ((overshootTime m ω).untopD 0)) ⁻¹' {y} =
      (overshootTime m ⁻¹' {⊤} ∩ (fun ω : ℕ → ℕ ↦ ω 0) ⁻¹' {y}) ∪
        ⋃ k : ℕ, (overshootTime m ⁻¹' {(k : WithTop ℕ)} ∩ (fun ω : ℕ → ℕ ↦ ω k) ⁻¹' {y}) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_inter_iff,
      Set.mem_iUnion]
    induction h : overshootTime m ω using WithTop.recTopCoe with
    | top => simp
    | coe k =>
      simp only [WithTop.coe_ne_top, false_and, WithTop.untopD_coe, false_or]
      exact ⟨fun hy ↦ ⟨k, rfl, hy⟩, fun ⟨j, hj, hy⟩ ↦ (Nat.cast_injective hj) ▸ hy⟩
  rw [heq]
  refine MeasurableSet.union ?_ (MeasurableSet.iUnion fun k ↦ ?_)
  · exact ((measurableSet_singleton ⊤).preimage (measurable_overshootTime m)).inter
      ((measurableSet_singleton y).preimage (measurable_pi_apply 0))
  · exact ((measurableSet_singleton (k : WithTop ℕ)).preimage (measurable_overshootTime m)).inter
      ((measurableSet_singleton y).preimage (measurable_pi_apply k))

private lemma measurableSet_overshoot_miss_family (m : ℕ → ℕ) (J : ℕ) :
    MeasurableSet {ω : ℕ → ℕ | ∀ j < J, overshootTime (m j) ω ≠ ⊤ ∧
      ω ((overshootTime (m j) ω).untopD 0) ≠ m j} := by
  have heq : {ω : ℕ → ℕ | ∀ j < J, overshootTime (m j) ω ≠ ⊤ ∧
      ω ((overshootTime (m j) ω).untopD 0) ≠ m j} =
      ⋂ j ∈ Finset.range J,
        ((overshootTime (m j) ⁻¹' {⊤}ᶜ) ∩
          {ω | ω ((overshootTime (m j) ω).untopD 0) ≠ m j}) := by
    ext ω
    simp
  rw [heq]
  refine MeasurableSet.biInter (Finset.range J).countable_toSet fun j _ ↦ ?_
  have h1 : MeasurableSet (overshootTime (m j) ⁻¹' {(⊤ : WithTop ℕ)}ᶜ) :=
    (measurableSet_singleton ⊤).compl.preimage (measurable_overshootTime (m j))
  exact h1.inter
    ((measurableSet_singleton (m j)).compl.preimage (measurable_eval_overshootTime (m j)))

/-- **Strong Markov geometric miss bound across `(n + L)`-spaced targets.** If every single target
at distance `≥ L` is hit with probability at least `δ`, then for any sequence `m : ℕ → ℕ` with
`init + L ≤ m 0` and `m j + n + L ≤ m (j + 1)`, the probability of missing all of
`m 0, ..., m (J - 1)` at their respective overshoot times is at most `(1 - δ) ^ J`. -/
theorem overshoot_miss_prob_le_pow {w : PMF ℕ} {n L : ℕ} {δ : ℝ}
    (hw0 : w 0 = 0) (hw_le : ∀ i, w i ≠ 0 → i ≤ n) (hδ_lt : δ < 1)
    (hhit : ∀ (x y : ℕ), x + L ≤ y → δ ≤ (diceWalkLaw w x).real {ω | ∃ k, ω k = y})
    (J : ℕ) (init : ℕ) (m : ℕ → ℕ)
    (hm0 : init + L ≤ m 0) (hm_step : ∀ j, m j + n + L ≤ m (j + 1)) :
    (diceWalkLaw w init).real
      {ω | ∀ j < J, overshootTime (m j) ω ≠ ⊤ ∧
        ω ((overshootTime (m j) ω).untopD 0) ≠ m j} ≤ (1 - δ) ^ J := by
  induction J generalizing init m with
  | zero =>
    rw [pow_zero]
    exact measureReal_le_one_of_prob _ _
  | succ J ih =>
    let τ := overshootTime (m 0)
    have hτ : MeasureTheory.IsStoppingTime
        (MeasureTheory.Filtration.piLE (X := fun _ : ℕ ↦ ℕ)) τ :=
      isStoppingTime_overshootTime (m 0)
    let Y : (ℕ → ℕ) → ℕ := MeasureTheory.stoppedValue (fun k (ω : ℕ → ℕ) ↦ ω k) τ
    have hY_τ : Measurable[hτ.measurableSpace] Y :=
      MeasureTheory.Filtration.adapted_piLE.measurable_stoppedValue hτ
    have hY_meas : Measurable Y := hY_τ.mono hτ.measurableSpace_le le_rfl
    let A₀ : Set (ℕ → ℕ) := Y ⁻¹' {y : ℕ | y ≠ m 0 ∧ y ≤ m 0 + n}
    have hA₀ : MeasurableSet[hτ.measurableSpace] A₀ :=
      hY_τ (Set.to_countable _).measurableSet
    let m' : ℕ → ℕ := fun j ↦ m (j + 1)
    have hm'_ge : ∀ j, m 0 ≤ m' j := by
      intro j
      dsimp only [m']
      induction j with
      | zero =>
        have h01 := hm_step 0
        omega
      | succ j ihj =>
        have hj1 := hm_step (j + 1)
        omega
    let B : Set (ℕ → ℕ) :=
      {η | ∀ j < J, overshootTime (m' j) η ≠ ⊤ ∧
        η ((overshootTime (m' j) η).untopD 0) ≠ m' j}
    have hB : MeasurableSet B := measurableSet_overshoot_miss_family m' J
    let θ := MeasureTheory.stoppedValue (fun k ↦ (TauCeti.Probability.shift ℕ)^[k]) τ
    let E : Set (ℕ → ℕ) :=
      {ω | ∀ j < J + 1, overshootTime (m j) ω ≠ ⊤ ∧
        ω ((overshootTime (m j) ω).untopD 0) ≠ m j}
    have hsub_ae : E ≤ᵐ[diceWalkLaw w init] (A₀ ∩ {ω | τ ω ≠ ⊤} ∩ θ ⁻¹' B) := by
      filter_upwards [ae_good_step_walk w init n hw0 hw_le] with ω ⟨h0, hstep⟩ hωE
      have h0E := hωE 0 (Nat.zero_lt_succ J)
      have hprops := overshootTime_good_props h0 hstep (by omega : init ≤ m 0)
      have hYω : Y ω = ω ((τ ω).untopD 0) :=
        stoppedValue_eq_untopD_zero (fun k w ↦ w k) h0E.1
      refine ⟨⟨⟨hYω.symm ▸ h0E.2, hYω.symm ▸ hprops.2.2⟩, h0E.1⟩, ?_⟩
      intro j hj
      have hj1 := hωE (j + 1) (Nat.succ_lt_succ hj)
      have hsh := overshootTime_shift_of_le (ω := ω) (hm'_ge j) h0E.1
      refine ⟨hsh.1.mp hj1.1, ?_⟩
      have heq_val : ω ((overshootTime (m' j) ω).untopD 0) =
          θ ω ((overshootTime (m' j) (θ ω)).untopD 0) := hsh.2 hj1.1
      rw [← heq_val]
      exact hj1.2
    have hsm := Measure.markovChainLaw_inter_preimage_stoppedValue_shift_iterate
      (Measure.dirac init) w.toMeasure.additiveWalk hτ hA₀ hB
    rw [← diceWalkLaw_def] at hsm
    have h1mδ_nonneg : 0 ≤ 1 - δ := by linarith
    have hbound_ker : ∀ ω ∈ A₀ ∩ {ω | τ ω ≠ ⊤},
        diceWalkLaw w (Y ω) B ≤ ENNReal.ofReal ((1 - δ) ^ J) := by
      intro ω hω
      have hy_le : Y ω ≤ m 0 + n := hω.1.2
      have hinit' : Y ω + L ≤ m' 0 := by
        have h01 := hm_step 0
        dsimp only [m']
        omega
      have hstep' : ∀ j, m' j + n + L ≤ m' (j + 1) := fun j ↦ hm_step (j + 1)
      have hreal := ih (Y ω) m' hinit' hstep'
      rw [measureReal_def] at hreal
      rw [← ENNReal.ofReal_toReal (measure_ne_top (diceWalkLaw w (Y ω)) B)]
      exact ENNReal.ofReal_le_ofReal hreal
    have hlint : diceWalkLaw w init (A₀ ∩ {ω | τ ω ≠ ⊤} ∩ θ ⁻¹' B) ≤
        ENNReal.ofReal ((1 - δ) ^ J) * diceWalkLaw w init (A₀ ∩ {ω | τ ω ≠ ⊤}) := by
      rw [hsm]
      simp_rw [← diceWalkLaw_def]
      calc
        ∫⁻ ω in A₀ ∩ {ω | τ ω ≠ ⊤}, diceWalkLaw w (Y ω) B ∂diceWalkLaw w init
            ≤ ∫⁻ _ in A₀ ∩ {ω | τ ω ≠ ⊤},
                ENNReal.ofReal ((1 - δ) ^ J) ∂diceWalkLaw w init :=
              setLIntegral_mono measurable_const hbound_ker
        _ = ENNReal.ofReal ((1 - δ) ^ J) * diceWalkLaw w init (A₀ ∩ {ω | τ ω ≠ ⊤}) :=
              setLIntegral_const _ _
    have hA₀_prob : (diceWalkLaw w init).real (A₀ ∩ {ω | τ ω ≠ ⊤}) ≤ 1 - δ := by
      let H : Set (ℕ → ℕ) := {ω | ∃ k, ω k = m 0}
      have hH_meas : MeasurableSet H := by
        have heq : H = ⋃ k : ℕ, (fun ω : ℕ → ℕ ↦ ω k) ⁻¹' {m 0} := by
          ext ω
          simp [H]
        rw [heq]
        exact MeasurableSet.iUnion fun k ↦
          (measurableSet_singleton (m 0)).preimage (measurable_pi_apply k)
      have hsub_compl : (A₀ ∩ {ω | τ ω ≠ ⊤}) ≤ᵐ[diceWalkLaw w init] Hᶜ := by
        filter_upwards [diceWalkLaw_ae_strictMono w init hw0] with ω hmono hωA hωH
        obtain ⟨k, hk⟩ := hωH
        have hle_k : τ ω ≤ (k : WithTop ℕ) :=
          MeasureTheory.hittingAfter_le_of_mem (Nat.zero_le k) hk.symm.le
        let t := (τ ω).untopD 0
        have ht_eq : τ ω = (t : WithTop ℕ) := (coe_untopD_zero hωA.2).symm
        have htk : t ≤ k := by
          rw [ht_eq, ← WithTop.coe_natCast t, ← WithTop.coe_natCast k, WithTop.coe_le_coe] at hle_k
          exact_mod_cast hle_k
        have hm_le : m 0 ≤ ω t := overshootTime_mem_of_ne_top hωA.2
        have hwt_le : ω t ≤ m 0 := hk ▸ hmono.monotone htk
        have hYω : Y ω = ω t := stoppedValue_eq_untopD_zero (fun k w ↦ w k) hωA.2
        exact hωA.1.1 (hYω.trans (le_antisymm hwt_le hm_le))
      have hle_compl : (diceWalkLaw w init).real (A₀ ∩ {ω | τ ω ≠ ⊤}) ≤
          (diceWalkLaw w init).real Hᶜ := measureReal_mono_ae_of_prob hsub_compl
      rw [probReal_compl_eq_one_sub hH_meas] at hle_compl
      have hhit0 : δ ≤ (diceWalkLaw w init).real H := hhit init (m 0) hm0
      linarith
    have hE_le : diceWalkLaw w init E ≤
        ENNReal.ofReal ((1 - δ) ^ J) * diceWalkLaw w init (A₀ ∩ {ω | τ ω ≠ ⊤}) :=
      (measure_mono_ae hsub_ae).trans hlint
    have hfin_rhs : ENNReal.ofReal ((1 - δ) ^ J) *
        diceWalkLaw w init (A₀ ∩ {ω | τ ω ≠ ⊤}) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    have hreal_le := (ENNReal.toReal_le_toReal (measure_ne_top _ _) hfin_rhs).mpr hE_le
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg h1mδ_nonneg J),
      ← measureReal_def, ← measureReal_def] at hreal_le
    calc
      (diceWalkLaw w init).real E
          ≤ (1 - δ) ^ J * (diceWalkLaw w init).real (A₀ ∩ {ω | τ ω ≠ ⊤}) := hreal_le
      _ ≤ (1 - δ) ^ J * (1 - δ) :=
            mul_le_mul_of_nonneg_left hA₀_prob (pow_nonneg h1mδ_nonneg J)
      _ = (1 - δ) ^ (J + 1) := (pow_succ (1 - δ) J).symm

/-- `hittingRound P` is almost surely finite under `diceWalkLaw w init` if and only if the horizon
survival probabilities `roundSurviveProb w init P k` tend to `0` as `k → ∞`. -/
theorem ae_hittingRound_ne_top_iff_tendsto_roundSurviveProb (w : PMF ℕ) (init : ℕ)
    (P : ℕ → Prop) :
    (∀ᵐ ω ∂diceWalkLaw w init, hittingRound P ω ≠ ⊤) ↔
      Tendsto (roundSurviveProb w init P) atTop (𝓝 0) := by
  let ℱ := MeasureTheory.Filtration.piLE (X := fun _ : ℕ ↦ ℕ)
  let S : ℕ → Set (ℕ → ℕ) := fun k ↦ {ω | (k : WithTop ℕ) ≤ hittingRound P ω}
  have hS_meas : ∀ k, MeasurableSet (S k) := by
    intro k
    cases k with
    | zero =>
      have hu : S 0 = Set.univ := by ext ω; simp [S]
      rw [hu]
      exact MeasurableSet.univ
    | succ k =>
      have hc : S (k + 1) = {ω | hittingRound P ω ≤ (k : WithTop ℕ)}ᶜ := by
        ext ω
        simp only [S, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
        induction h : hittingRound P ω using WithTop.recTopCoe with
        | top => simp
        | coe a =>
          rw [← WithTop.coe_natCast (k + 1), ← WithTop.coe_natCast k,
            WithTop.coe_le_coe, WithTop.coe_lt_coe, Nat.cast_id, Nat.cast_id]
          omega
      rw [hc]
      exact (ℱ.le k _ (isStoppingTime_hittingRound P k)).compl
  have hanti : Antitone S := fun i j hij ω hω ↦ (WithTop.coe_le_coe.mpr hij).trans hω
  have hinter : (⋂ k : ℕ, S k) = {ω | hittingRound P ω = ⊤} := by
    ext ω
    simp only [S, Set.mem_iInter, Set.mem_ofPred_eq]
    induction h : hittingRound P ω using WithTop.recTopCoe with
    | top => simp
    | coe a =>
      simp only [WithTop.coe_ne_top, iff_false, not_forall]
      refine ⟨a + 1, ?_⟩
      rw [← WithTop.coe_natCast (a + 1), WithTop.coe_le_coe, Nat.cast_id]
      omega
  have htend_enn : Tendsto (fun k ↦ diceWalkLaw w init (S k)) atTop
      (𝓝 (diceWalkLaw w init {ω | hittingRound P ω = ⊤})) := by
    rw [← hinter]
    exact tendsto_measure_iInter_atTop (fun k ↦ (hS_meas k).nullMeasurableSet) hanti
      ⟨0, measure_ne_top _ _⟩
  have htend_real : Tendsto (roundSurviveProb w init P) atTop
      (𝓝 ((diceWalkLaw w init).real {ω | hittingRound P ω = ⊤})) := by
    have htr := (ENNReal.tendsto_toReal (measure_ne_top (diceWalkLaw w init) _)).comp htend_enn
    exact htr.congr fun _ ↦ rfl
  constructor
  · intro hae
    have hm0 : diceWalkLaw w init {ω | hittingRound P ω = ⊤} = 0 := by
      have hc := ae_iff.mp hae
      simpa only [Set.compl_def, Set.mem_ofPred_eq, not_not] using hc
    have hz : (diceWalkLaw w init).real {ω | hittingRound P ω = ⊤} = 0 := by
      rw [measureReal_def, hm0, ENNReal.toReal_zero]
    rwa [hz] at htend_real
  · intro h0
    have heq := tendsto_nhds_unique htend_real h0
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at heq
    have hm0 : diceWalkLaw w init {ω | hittingRound P ω = ⊤} = 0 :=
      heq.resolve_right (measure_ne_top _ _)
    rw [ae_iff]
    simpa only [Set.compl_def, Set.mem_ofPred_eq, not_not] using hm0

private lemma roundSurviveProb_le_pow_of_spaced_nat {w : PMF ℕ} {n L : ℕ} {δ : ℝ}
    (hw0 : w 0 = 0) (hw_le : ∀ i, w i ≠ 0 → i ≤ n)
    (hL : 1 ≤ L) (hδ_lt : δ < 1)
    (hhit : ∀ (x y : ℕ), x + L ≤ y → δ ≤ (diceWalkLaw w x).real {ω | ∃ k, ω k = y})
    {init K J : ℕ} {P : ℕ → Prop} (m : ℕ → ℕ)
    (hm_init : 0 < J → init + L ≤ m 0)
    (hm_step : ∀ j, j + 1 < J → m j + n + L ≤ m (j + 1))
    (hm_P : ∀ j < J, P (m j))
    (hm_le : ∀ j < J, m j ≤ init + K) :
    roundSurviveProb w init P (K + 1) ≤ (1 - δ) ^ J := by
  cases J with
  | zero =>
    rw [pow_zero, roundSurviveProb_def]
    exact measureReal_le_one_of_prob _ _
  | succ J' =>
    have hJpos : 0 < J' + 1 := Nat.succ_pos J'
    let m_ext : ℕ → ℕ := fun j ↦
      if j ≤ J' then m j else m J' + (j - J') * (n + L)
    have hm_ext0 : init + L ≤ m_ext 0 := by
      simp [m_ext, hm_init hJpos]
    have hm_ext_step : ∀ j, m_ext j + n + L ≤ m_ext (j + 1) := by
      intro j
      dsimp only [m_ext]
      by_cases hj : j < J'
      · rw [ite_eq_left hj.le, ite_eq_left (Nat.succ_le_of_lt hj)]
        exact hm_step j (Nat.succ_lt_succ hj)
      · by_cases heq : j = J'
        · subst heq
          rw [ite_eq_left le_rfl, ite_eq_right (by omega : ¬ j + 1 ≤ j),
            Nat.add_sub_self_left, one_mul]
          omega
        · have hgt : ¬ j ≤ J' := by omega
          have hgt1 : ¬ j + 1 ≤ J' := by omega
          rw [ite_eq_right hgt, ite_eq_right hgt1]
          have hsub : j + 1 - J' = (j - J') + 1 := by omega
          rw [hsub, Nat.add_mul, one_mul]
          omega
    have hm_ext_ge : ∀ j ≤ J', init + L ≤ m_ext j := by
      intro j _
      induction j with
      | zero => exact hm_ext0
      | succ j ih =>
        have hst := hm_ext_step j
        have hprev := ih (by omega)
        omega
    have hsub_ae : {ω : ℕ → ℕ | (K : WithTop ℕ) < hittingRound P ω} ≤ᵐ[diceWalkLaw w init]
        {ω | ∀ j < J' + 1, overshootTime (m_ext j) ω ≠ ⊤ ∧
          ω ((overshootTime (m_ext j) ω).untopD 0) ≠ m_ext j} := by
      filter_upwards [ae_good_step_walk w init n hw0 hw_le,
        diceWalkLaw_ae_le_add_mul w init n hw0 hw_le] with ω ⟨h0, hstep⟩ hlin hsurv j hj
      have hj_le : j ≤ J' := Nat.lt_succ_iff.mp hj
      have hm_eq : m_ext j = m j := ite_eq_left hj_le
      have hge_init : init + L ≤ m_ext j := hm_ext_ge j hj_le
      have hprops := overshootTime_good_props h0 hstep (by omega : init ≤ m_ext j)
      refine ⟨hprops.1, fun hhit_mj ↦ ?_⟩
      let t := (overshootTime (m_ext j) ω).untopD 0
      have ht_pos : 1 ≤ t := by
        by_contra ht0
        have ht_eq0 : t = 0 := by omega
        have hw0_val : ω t = init := by rw [ht_eq0, h0]
        change ω t = m_ext j at hhit_mj
        omega
      have ht_le_K : t ≤ K := by
        have hlow := (hlin t).1
        have hmK : m_ext j ≤ init + K := hm_eq ▸ hm_le j hj
        change ω t = m_ext j at hhit_mj
        omega
      rw [coe_lt_hittingRound_iff] at hsurv
      apply hsurv t ⟨ht_pos, ht_le_K⟩
      rw [hhit_mj, hm_eq]
      exact hm_P j hj
    rw [roundSurviveProb_succ_eq_real_lt]
    exact (measureReal_mono_ae_of_prob hsub_ae).trans
      (overshoot_miss_prob_le_pow hw0 hw_le hδ_lt hhit (J' + 1) init m_ext hm_ext0 hm_ext_step)

/-- **Sub-geometric survival bound from `(n + L)`-spaced targets in `[init + L, init + K]`.** -/
theorem roundSurviveProb_le_pow_of_spaced {w : PMF ℕ} {n L : ℕ} {δ : ℝ}
    (hw0 : w 0 = 0) (hw_le : ∀ i, w i ≠ 0 → i ≤ n)
    (hL : 1 ≤ L) (hδ_lt : δ < 1)
    (hhit : ∀ (x y : ℕ), x + L ≤ y → δ ≤ (diceWalkLaw w x).real {ω | ∃ k, ω k = y})
    {init K J : ℕ} [NeZero J] {P : ℕ → Prop} (m : Fin J → ℕ)
    (hm_P : ∀ j, P (m j))
    (hm0 : init + L ≤ m 0)
    (hm_step : ∀ (j : Fin J) (h : j.1 + 1 < J), m j + n + L ≤ m ⟨j.1 + 1, h⟩)
    (hm_le : ∀ j, m j ≤ init + K) :
    roundSurviveProb w init P (K + 1) ≤ (1 - δ) ^ J := by
  have hJ : 0 < J := NeZero.pos J
  let m_nat : ℕ → ℕ := fun j ↦ if hj : j < J then m ⟨j, hj⟩ else 0
  refine roundSurviveProb_le_pow_of_spaced_nat hw0 hw_le hL hδ_lt hhit m_nat
    (fun _ ↦ ?_) (fun j hj ↦ ?_) (fun j hj ↦ ?_) (fun j hj ↦ ?_)
  · simp only [m_nat, hJ, ↓reduceDIte]
    exact hm0
  · have hj0 : j < J := by omega
    simp only [m_nat, hj0, hj, ↓reduceDIte]
    exact hm_step ⟨j, hj0⟩ hj
  · simp only [m_nat, hj, ↓reduceDIte]
    exact hm_P ⟨j, hj⟩
  · simp only [m_nat, hj, ↓reduceDIte]
    exact hm_le ⟨j, hj⟩

/-- **Almost-sure hitting for every infinite target set.** For any die `w` with `w 0 = 0`,
support in `{1, ..., n}`, and `Nat.setGcd w.support = 1`, and any predicate `P : ℕ → Prop` whose
target set `{m | P m}` is infinite, the random walk started at any `init : ℕ` hits `{m | P m}` in
finitely many rounds almost surely. -/
theorem ae_hittingRound_ne_top_of_infinite {w : PMF ℕ} {n : ℕ}
    (hw0 : w 0 = 0) (hw_le : ∀ i, w i ≠ 0 → i ≤ n)
    (hgcd : Nat.setGcd w.support = 1) (init : ℕ) {P : ℕ → Prop}
    (hP : Set.Infinite {m | P m}) :
    ∀ᵐ ω ∂diceWalkLaw w init, hittingRound P ω ≠ ⊤ := by
  classical
  obtain ⟨L, δ, hL, hδ_pos, hδ_lt, hhit⟩ := exists_pos_hit_singleton_ge hw0 hw_le hgcd
  have hex : ∀ B : ℕ, ∃ y, B ≤ y ∧ P y := by
    intro B
    obtain ⟨y, hyP, hygt⟩ := hP.exists_gt B
    exact ⟨y, hygt.le, hyP⟩
  let m : ℕ → ℕ := fun j ↦
    Nat.recOn j (Nat.find (hex (init + L))) fun _ prev ↦ Nat.find (hex (prev + n + L))
  have hm0 : init + L ≤ m 0 := (Nat.find_spec (hex (init + L))).1
  have hm_step : ∀ j, m j + n + L ≤ m (j + 1) :=
    fun j ↦ (Nat.find_spec (hex (m j + n + L))).1
  have hm_P : ∀ j, P (m j) := by
    intro j
    cases j with
    | zero => exact (Nat.find_spec (hex (init + L))).2
    | succ j => exact (Nat.find_spec (hex (m j + n + L))).2
  have hm_mono : Monotone m := monotone_nat_of_le_succ fun j ↦ by
    have h := hm_step j
    omega
  have htop_le : ∀ J : ℕ,
      (diceWalkLaw w init).real {ω | hittingRound P ω = ⊤} ≤ (1 - δ) ^ J := by
    intro J
    let K := m J - init
    have hsub : {ω : ℕ → ℕ | hittingRound P ω = ⊤} ⊆
        {ω | (K : WithTop ℕ) < hittingRound P ω} := by
      intro ω hω
      rw [Set.mem_ofPred_eq] at hω ⊢
      rw [hω]
      exact WithTop.coe_lt_top K
    calc
      (diceWalkLaw w init).real {ω | hittingRound P ω = ⊤}
          ≤ (diceWalkLaw w init).real {ω | (K : WithTop ℕ) < hittingRound P ω} :=
            measureReal_mono hsub
      _ = roundSurviveProb w init P (K + 1) :=
            (roundSurviveProb_succ_eq_real_lt w init P K).symm
      _ ≤ (1 - δ) ^ J := by
            refine roundSurviveProb_le_pow_of_spaced_nat hw0 hw_le hL hδ_lt hhit m
              (fun _ ↦ hm0) (fun j _ ↦ hm_step j) (fun j _ ↦ hm_P j) (fun j hj ↦ ?_)
            have hleJ : m j ≤ m J := hm_mono hj.le
            have hinit_le : init ≤ m J := by
              have h0J : m 0 ≤ m J := hm_mono (Nat.zero_le J)
              omega
            dsimp only [K]
            omega
  have hlim_pow : Tendsto (fun J : ℕ ↦ (1 - δ) ^ J) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
  have hle_zero : (diceWalkLaw w init).real {ω | hittingRound P ω = ⊤} ≤ 0 :=
    ge_of_tendsto' hlim_pow htop_le
  have heq_zero : (diceWalkLaw w init).real {ω | hittingRound P ω = ⊤} = 0 :=
    le_antisymm hle_zero measureReal_nonneg
  rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at heq_zero
  have hm_zero : diceWalkLaw w init {ω | hittingRound P ω = ⊤} = 0 :=
    heq_zero.resolve_right (measure_ne_top _ _)
  rw [ae_iff]
  simpa only [Set.compl_def, Set.mem_ofPred_eq, not_not] using hm_zero

end StrongMarkovDecay

end

end Papers.arxiv_2302_00143
