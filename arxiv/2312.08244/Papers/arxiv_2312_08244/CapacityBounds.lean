module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "Capacity of the treelike
   sign perceptrons neural networks with one hidden layer – RDT based upper bounds",
   arXiv:2312.08244, https://arxiv.org/abs/2312.08244, DOI:
   https://doi.org/10.1109/tit.2026.3732615. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_08244.Defs
public import Papers.arxiv_2312_08244.DualExpectationLimit

import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Papers.arxiv_2312_08244.OrderStatistics
import Papers.arxiv_2312_08244.RandomDual
import Papers.arxiv_2312_08244.RandomDualComparison
import Papers.arxiv_2312_08244.SingleNeuronLowerBound

/-!
# RDT Memory Capacity Upper Bounds, Sharpness Counterexample, and Non-Vacuity Witness

Supercritical memorization failure, Borel–Cantelli almost-sure asymptotic scaled capacity upper
bounds (**Lemma 2** and **Theorem 2**), exact `d = 1` asymptotic capacity identity refuting the
strict `<` inequality in `\label{eq:ta37}`, and a concrete intended-domain non-vacuity witness for
`d = 3`, all proved under standard Lean axioms.

## Main declarations

* `tendsto_memorizesAllOnes_compl_of_gt`, `tendsto_memorizesData_compl_of_gt`,
  `tendsto_memorizesAllOnes_compl_three_of_gt`, `tendsto_memorizesData_compl_three_of_gt`.
* `ae_asymptoticScaledCapacity_le`, `ae_asymptoticScaledCapacity_three_le`,
  `measureReal_asymptoticScaledCapacity_le_eq_one`,
  `measureReal_asymptoticScaledCapacity_three_le_eq_one`.
* `ae_asymptoticScaledCapacity_one_eq_two`, `not_ae_asymptoticScaledCapacity_lt_one`,
  `measureReal_asymptoticScaledCapacity_lt_one_eq_zero`.
* `capacityBounds_three_nonvacuity_witness`.

## Source correspondence

* `nncapsph2lay.tex` (`arXiv:2312.08244v1`):
  `\label{eq:ta30}`, `\label{eq:ta30a}`, `\label{lemma:lemma2}`,
  `\label{eq:ta36}`, `\label{eq:ta37}`, `\label{theorem:thm2}`.
-/

public section

namespace Papers.arxiv_2312_08244

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix Topology

private lemma probReal_eq_one_of_ae {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {s : Set α} (hs : ∀ᵐ x ∂μ, x ∈ s) : μ.real s = 1 := by
  have hcompl : μ sᶜ = 0 := ae_iff.mp hs
  have hge : (1 : ℝ≥0∞) ≤ μ s := by
    calc (1 : ℝ≥0∞) = μ Set.univ := measure_univ.symm
      _ = μ (s ∪ sᶜ) := by rw [Set.union_compl_self]
      _ ≤ μ s + μ sᶜ := measure_union_le s sᶜ
      _ = μ s := by rw [hcompl, add_zero]
  have hone : μ s = 1 := le_antisymm prob_le_one hge
  rw [Measure.real, hone, ENNReal.toReal_one]

/-! ### 1. Supercritical memorization failure (`\label{eq:ta36}` and `\label{eq:ta30}`) -/

/-- Supercritical memorization failure for all-ones labels (`\label{eq:ta36}`): for any odd `d`
and sample-size sequence `m δ` with `m δ / (d * δ) → α > rdtCapacityUpperBound d`, the Gaussian
memorization failure probability converges to `1`. -/
theorem tendsto_memorizesAllOnes_compl_of_gt {d : ℕ} (hd : Odd d) {m : ℕ → ℕ} {α : ℝ}
    (hα : rdtCapacityUpperBound d < α)
    (hlim : Tendsto (fun δ : ℕ ↦ (m δ : ℝ) / (d * δ : ℝ)) atTop (𝓝 α)) :
    Tendsto (fun δ : ℕ ↦ (TauCeti.Probability.stdGaussianMatrix (m δ) (d * δ)).real
      {X | ¬ MemorizesAllOnes d δ (m δ) X}) atTop (𝓝 1) := by
  have hα_pos : 0 < α := (rdtCapacityUpperBound_pos hd).trans hα
  exact (theorem_one_random_dual hd (tendsto_integral_randomDual_of_pos hd hα_pos hlim)
    ((asymptoticDualLimit_pos_iff hd α).mpr hα)).2.2

/-- Supercritical memorization failure for binary labels `y δ k ∈ {1, -1}` (`\label{eq:ta36}`). -/
theorem tendsto_memorizesData_compl_of_gt {d : ℕ} (hd : Odd d) {m : ℕ → ℕ}
    (y : (δ : ℕ) → Fin (m δ) → ℝ) (hy : ∀ δ k, y δ k = 1 ∨ y δ k = -1) {α : ℝ}
    (hα : rdtCapacityUpperBound d < α)
    (hlim : Tendsto (fun δ : ℕ ↦ (m δ : ℝ) / (d * δ : ℝ)) atTop (𝓝 α)) :
    Tendsto (fun δ : ℕ ↦ (TauCeti.Probability.stdGaussianMatrix (m δ) (d * δ)).real
      {X | ¬ MemorizesData d δ (m δ) X (y δ)}) atTop (𝓝 1) :=
  (tendsto_memorizesAllOnes_compl_of_gt hd hα hlim).congr fun δ ↦
    (measureReal_memorizesData_eq_memorizesAllOnes (hy δ)).2.symm

/-- Three-neuron specialization (`d = 3`) of supercritical all-ones memorization failure
(`\label{eq:ta30}`, Lemma 2). -/
theorem tendsto_memorizesAllOnes_compl_three_of_gt {m : ℕ → ℕ} {α : ℝ}
    (hα : rdtCapacityUpperBoundThree < α)
    (hlim : Tendsto (fun δ : ℕ ↦ (m δ : ℝ) / (3 * δ : ℝ)) atTop (𝓝 α)) :
    Tendsto (fun δ : ℕ ↦ (TauCeti.Probability.stdGaussianMatrix (m δ) (3 * δ)).real
      {X | ¬ MemorizesAllOnes 3 δ (m δ) X}) atTop (𝓝 1) := by
  rw [← rdtCapacityUpperBound_three_eq] at hα
  exact tendsto_memorizesAllOnes_compl_of_gt (by decide : Odd 3) hα
    (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hlim)

/-- Three-neuron specialization (`d = 3`) of supercritical binary-label memorization failure. -/
theorem tendsto_memorizesData_compl_three_of_gt {m : ℕ → ℕ}
    (y : (δ : ℕ) → Fin (m δ) → ℝ) (hy : ∀ δ k, y δ k = 1 ∨ y δ k = -1) {α : ℝ}
    (hα : rdtCapacityUpperBoundThree < α)
    (hlim : Tendsto (fun δ : ℕ ↦ (m δ : ℝ) / (3 * δ : ℝ)) atTop (𝓝 α)) :
    Tendsto (fun δ : ℕ ↦ (TauCeti.Probability.stdGaussianMatrix (m δ) (3 * δ)).real
      {X | ¬ MemorizesData 3 δ (m δ) X (y δ)}) atTop (𝓝 1) :=
  (tendsto_memorizesAllOnes_compl_three_of_gt hα hlim).congr fun δ ↦
    (measureReal_memorizesData_eq_memorizesAllOnes (hy δ)).2.symm

/-! ### 2. Almost-sure asymptotic capacity upper bounds (`\label{eq:ta37}`, `\label{eq:ta30a}`) -/

private lemma ae_asymptoticScaledCapacity_le_of_gt {d : ℕ} (hd : Odd d) {α : ℝ}
    (hα : rdtCapacityUpperBound d < α) :
    ∀ᵐ ω ∂stdGaussianScaleArray d, asymptoticScaledCapacity d ω ≤ ENNReal.ofReal α := by
  have hd1 : 1 ≤ d := hd.pos
  have hα_pos : 0 < α := (rdtCapacityUpperBound_pos hd).trans hα
  let m : ℕ → ℕ := fun δ ↦ ⌊α * (d * δ : ℝ)⌋₊
  have hm_le : ∀ δ : ℕ, 1 ≤ δ → (m δ : ℝ) / (d * δ : ℝ) ≤ α := fun δ hδ1 ↦ by
    have hdd_pos : (0 : ℝ) < (d * δ : ℝ) := by exact_mod_cast Nat.mul_pos hd1 hδ1
    exact (div_le_iff₀ hdd_pos).mpr (Nat.floor_le (mul_nonneg hα_pos.le hdd_pos.le))
  have hm_lim : Tendsto (fun δ : ℕ ↦ (m δ : ℝ) / (d * δ : ℝ)) atTop (𝓝 α) := by
    have hlow : ∀ᶠ δ : ℕ in atTop, α - 1 / (d * δ : ℝ) ≤ (m δ : ℝ) / (d * δ : ℝ) := by
      filter_upwards [eventually_ge_atTop 1] with δ hδ1
      have hdd_pos : (0 : ℝ) < (d * δ : ℝ) := by exact_mod_cast Nat.mul_pos hd1 hδ1
      have hlt : α * (d * δ : ℝ) < (m δ : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [le_div_iff₀ hdd_pos, sub_mul, one_div_mul_cancel hdd_pos.ne']
      linarith
    have hhigh : ∀ᶠ δ : ℕ in atTop, (m δ : ℝ) / (d * δ : ℝ) ≤ α :=
      (eventually_ge_atTop 1).mono hm_le
    have hinv : Tendsto (fun δ : ℕ ↦ 1 / (d * δ : ℝ)) atTop (𝓝 0) := by
      have hmul : Tendsto (fun δ : ℕ ↦ (1 / (d : ℝ)) * ((1 : ℝ) / (δ : ℝ))) atTop
          (𝓝 ((1 / (d : ℝ)) * 0)) :=
        tendsto_const_nhds.mul (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
      rw [mul_zero] at hmul
      exact hmul.congr fun δ ↦ by ring
    have htend_lo : Tendsto (fun δ : ℕ ↦ α - 1 / (d * δ : ℝ)) atTop (𝓝 α) := by
      simpa using tendsto_const_nhds.sub hinv
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_lo tendsto_const_nhds hlow hhigh
  have hdual_lim := tendsto_integral_randomDual_of_pos hd hα_pos hm_lim
  have hdual_pos : 0 < asymptoticDualLimit d α := (asymptoticDualLimit_pos_iff hd α).mpr hα
  let η : ℝ := asymptoticDualLimit d α / 2
  have hη : 0 < η := half_pos hdual_pos
  have hev_mean : ∀ᶠ δ : ℕ in atTop, η ≤ ∫ p, randomDual d δ (m δ) p.1 p.2
      ∂((TauCeti.Probability.stdGaussianMatrix (m δ) d).prod
        (TauCeti.Probability.stdGaussianMatrix δ d)) :=
    ((tendsto_order.mp hdual_lim).1 η (half_lt_self hdual_pos)).mono fun _ ↦ le_of_lt
  have hev_m1 : ∀ᶠ δ : ℕ in atTop, 1 ≤ m δ := by
    filter_upwards [hev_mean] with δ hδ_mean
    by_contra! hm0
    rw [Nat.lt_one_iff.mp hm0] at hδ_mean
    simp_rw [randomDual_eq_zero_of_degenerate (Or.inr (Or.inr rfl)), integral_zero] at hδ_mean
    linarith
  obtain ⟨N, hN⟩ := exists_nat_ge (16 / η ^ 2)
  have hev_all : ∀ᶠ δ : ℕ in atTop, 1 ≤ δ ∧ 1 ≤ m δ ∧
      (η ≤ ∫ p, randomDual d δ (m δ) p.1 p.2
        ∂((TauCeti.Probability.stdGaussianMatrix (m δ) d).prod
          (TauCeti.Probability.stdGaussianMatrix δ d))) ∧
      16 / η ^ 2 ≤ (δ : ℝ) := by
    filter_upwards [eventually_ge_atTop 1, hev_m1, hev_mean, eventually_ge_atTop N]
      with δ hδ1 hm1 hmean hδN
    exact ⟨hδ1, hm1, hmean, hN.trans (by exact_mod_cast hδN)⟩
  obtain ⟨δ₀, hδ₀⟩ := eventually_atTop.mp hev_all
  let bad : ℕ → Set ((δ' : ℕ) → ℕ → Fin (d * δ') → ℝ) := fun δ ↦
    {ω | MemorizesAllOnes d δ (m δ) (prefixMatrix (d * δ) (m δ) (ω δ))}
  have hbad_le (δ : ℕ) (hδ : δ₀ ≤ δ) :
      stdGaussianScaleArray d (bad δ) ≤
        ENNReal.ofReal (3 * Real.exp (-η ^ 2 * (d * δ : ℝ) / 32)) := by
    rcases hδ₀ δ hδ with ⟨hδ1, hm1, hmean, hδN⟩
    have hmp_eval : MeasurePreserving
        (Function.eval δ : ((δ' : ℕ) → ℕ → Fin (d * δ') → ℝ) → ℕ → Fin (d * δ) → ℝ)
        (stdGaussianScaleArray d) (stdGaussianStream (d * δ)) := by
      rw [stdGaussianScaleArray_def]
      exact measurePreserving_eval_infinitePi (fun δ' ↦ stdGaussianStream (d * δ')) δ
    have hmp_δ : MeasurePreserving
        (fun ω : (δ' : ℕ) → ℕ → Fin (d * δ') → ℝ ↦ prefixMatrix (d * δ) (m δ) (ω δ))
        (stdGaussianScaleArray d) (TauCeti.Probability.stdGaussianMatrix (m δ) (d * δ)) :=
      (measurePreserving_prefixMatrix (d * δ) (m δ)).comp hmp_eval
    have hpre : bad δ = (fun ω ↦ prefixMatrix (d * δ) (m δ) (ω δ)) ⁻¹'
        {X | MemorizesAllOnes d δ (m δ) X} := rfl
    have hm_eq : stdGaussianScaleArray d (bad δ) =
        (TauCeti.Probability.stdGaussianMatrix (m δ) (d * δ))
          {X | MemorizesAllOnes d δ (m δ) X} := by
      rw [hpre, hmp_δ.measure_preimage
        (measurableSet_memorizesAllOnes d δ (m δ)).nullMeasurableSet]
    have htoReal : ENNReal.ofReal
        ((TauCeti.Probability.stdGaussianMatrix (m δ) (d * δ)).real
          {X | MemorizesAllOnes d δ (m δ) X}) =
        (TauCeti.Probability.stdGaussianMatrix (m δ) (d * δ))
          {X | MemorizesAllOnes d δ (m δ) X} :=
      ENNReal.ofReal_toReal (measure_ne_top _ _)
    rw [hm_eq, ← htoReal]
    exact ENNReal.ofReal_le_ofReal
      (measureReal_memorizesAllOnes_le_exp_of_integral_randomDual_ge
        hd1 hδ1 hm1 hη hmean hδN)
  have hsum_ne_top : (∑' δ : ℕ, stdGaussianScaleArray d (bad δ)) ≠ ⊤ := by
    let c : ℝ := η ^ 2 * (d : ℝ) / 32
    have hc : 0 < c := by positivity
    let boundFun : ℕ → ℝ := fun δ ↦
      (if δ < δ₀ then (1 : ℝ) else 0) + 3 * Real.exp (-c * (δ : ℝ))
    have hsumm_fin : Summable (fun δ : ℕ ↦ if δ < δ₀ then (1 : ℝ) else 0) :=
      summable_of_ne_finset_zero (s := Finset.range δ₀) fun δ hδ ↦
        ite_eq_right_iff.mpr fun hlt ↦ False.elim (hδ (Finset.mem_range.mpr hlt))
    have hsumm_exp : Summable (fun δ : ℕ ↦ 3 * Real.exp (-c * (δ : ℝ))) := by
      have hlt1 : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc)
      have hg := (summable_geometric_of_lt_one (Real.exp_nonneg _) hlt1).mul_left 3
      refine hg.congr fun δ ↦ ?_
      rw [← Real.exp_nat_mul]; congr 2; ring
    have hsumm : Summable boundFun := hsumm_fin.add hsumm_exp
    have hle (δ : ℕ) : stdGaussianScaleArray d (bad δ) ≤ ENNReal.ofReal (boundFun δ) := by
      by_cases hδ : δ < δ₀
      · have h1 : stdGaussianScaleArray d (bad δ) ≤ 1 := prob_le_one
        refine h1.trans (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal ?_)
        dsimp [boundFun]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hδ h]
        linarith [Real.exp_pos (-c * (δ : ℝ))]
      · refine (hbad_le δ (not_lt.mp hδ)).trans (ENNReal.ofReal_le_ofReal ?_)
        dsimp [boundFun]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hδ, zero_add]
        have hexp : -η ^ 2 * (d * δ : ℝ) / 32 = -c * (δ : ℝ) := by dsimp [c]; ring
        rw [hexp]
    exact ne_top_of_le_ne_top hsumm.tsum_ofReal_ne_top (tsum_le_tsum hle)
  have hae_not : ∀ᵐ ω ∂stdGaussianScaleArray d, ∀ᶠ δ in atTop, ω ∉ bad δ :=
    MeasureTheory.ae_eventually_notMem hsum_ne_top
  filter_upwards [hae_not] with ω hω
  have hev_le : ∀ᶠ δ in atTop,
      (memoryCapacity d δ (ω δ) : ℝ≥0∞) / ((d * δ : ℕ) : ℝ≥0∞) ≤ ENNReal.ofReal α := by
    filter_upwards [hω, eventually_ge_atTop 1] with δ hnot hδ1
    have hcap : memoryCapacity d δ (ω δ) < (m δ : ℕ∞) :=
      memoryCapacity_lt_of_not_memorizesAllOnes hδ1 hnot
    have hdd_pos : (0 : ℝ) < (d * δ : ℝ) := by exact_mod_cast Nat.mul_pos hd1 hδ1
    calc (memoryCapacity d δ (ω δ) : ℝ≥0∞) / ((d * δ : ℕ) : ℝ≥0∞)
        ≤ (((m δ : ℕ) : ℕ∞) : ℝ≥0∞) / ((d * δ : ℕ) : ℝ≥0∞) :=
          ENNReal.div_le_div_right (ENat.toENNReal_mono hcap.le) _
      _ = ENNReal.ofReal (m δ : ℝ) / ENNReal.ofReal (d * δ : ℝ) := by
          simp [ENat.toENNReal_coe]
      _ = ENNReal.ofReal ((m δ : ℝ) / (d * δ : ℝ)) :=
          (ENNReal.ofReal_div_of_pos hdd_pos).symm
      _ ≤ ENNReal.ofReal α := ENNReal.ofReal_le_ofReal (hm_le δ hδ1)
  rw [asymptoticScaledCapacity_def]
  exact Filter.limsup_le_of_le (by isBoundedDefault) hev_le

/-- Almost-sure asymptotic scaled capacity upper bound (`\label{eq:ta37}`, Theorem 2): for every
odd `d`, `asymptoticScaledCapacity d ω ≤ ENNReal.ofReal (rdtCapacityUpperBound d)` almost surely
under `stdGaussianScaleArray d`. -/
theorem ae_asymptoticScaledCapacity_le {d : ℕ} (hd : Odd d) :
    ∀ᵐ ω ∂stdGaussianScaleArray d,
      asymptoticScaledCapacity d ω ≤ ENNReal.ofReal (rdtCapacityUpperBound d) := by
  have h_all : ∀ᵐ ω ∂stdGaussianScaleArray d, ∀ k : ℕ,
      asymptoticScaledCapacity d ω ≤
        ENNReal.ofReal (rdtCapacityUpperBound d + 1 / ((k : ℝ) + 1)) :=
    ae_all_iff.mpr fun k ↦ by
      have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      exact ae_asymptoticScaledCapacity_le_of_gt hd (by linarith)
  have hlim_seq : Tendsto
      (fun k : ℕ ↦ ENNReal.ofReal (rdtCapacityUpperBound d + 1 / ((k : ℝ) + 1)))
      atTop (𝓝 (ENNReal.ofReal (rdtCapacityUpperBound d))) := by
    have hreal : Tendsto (fun k : ℕ ↦ rdtCapacityUpperBound d + (1 : ℝ) / ((k : ℝ) + 1))
        atTop (𝓝 (rdtCapacityUpperBound d)) := by
      simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
  filter_upwards [h_all] with ω hω
  exact ge_of_tendsto hlim_seq (Eventually.of_forall hω)

/-- Three-neuron specialization (`d = 3`) of the almost-sure asymptotic scaled capacity upper
bound (`\label{eq:ta30a}`, Lemma 2). -/
theorem ae_asymptoticScaledCapacity_three_le :
    ∀ᵐ ω ∂stdGaussianScaleArray 3,
      asymptoticScaledCapacity 3 ω ≤ ENNReal.ofReal rdtCapacityUpperBoundThree := by
  simpa only [rdtCapacityUpperBound_three_eq] using
    ae_asymptoticScaledCapacity_le (by decide : Odd 3)

/-- Probability-one form of `ae_asymptoticScaledCapacity_le` (`\label{eq:ta37}`). -/
theorem measureReal_asymptoticScaledCapacity_le_eq_one {d : ℕ} (hd : Odd d) :
    (stdGaussianScaleArray d).real
      {ω | asymptoticScaledCapacity d ω ≤ ENNReal.ofReal (rdtCapacityUpperBound d)} = 1 :=
  probReal_eq_one_of_ae (stdGaussianScaleArray d) (ae_asymptoticScaledCapacity_le hd)

/-- Probability-one form of `ae_asymptoticScaledCapacity_three_le` (`\label{eq:ta30a}`). -/
theorem measureReal_asymptoticScaledCapacity_three_le_eq_one :
    (stdGaussianScaleArray 3).real
      {ω | asymptoticScaledCapacity 3 ω ≤ ENNReal.ofReal rdtCapacityUpperBoundThree} = 1 :=
  probReal_eq_one_of_ae (stdGaussianScaleArray 3) ae_asymptoticScaledCapacity_three_le

/-! ### 3. Exact `d = 1` asymptotic capacity identity and strict-inequality counterexample -/

/-- For `d = 1`, the asymptotic scaled memory capacity equals `2` almost surely under
`stdGaussianScaleArray 1`. -/
theorem ae_asymptoticScaledCapacity_one_eq_two :
    ∀ᵐ ω ∂stdGaussianScaleArray 1, asymptoticScaledCapacity 1 ω = 2 := by
  filter_upwards [ae_two_le_asymptoticScaledCapacity_one,
    ae_asymptoticScaledCapacity_le (by decide : Odd 1)] with ω hlow hup
  rw [rdtCapacityUpperBound_one, show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num] at hup
  exact le_antisymm hup hlow

/-- Counterexample refuting strict `<` in `\label{eq:ta37}`: for `d = 1`, it is false that
`asymptoticScaledCapacity 1 ω < ENNReal.ofReal (rdtCapacityUpperBound 1)` almost surely. -/
theorem not_ae_asymptoticScaledCapacity_lt_one :
    ¬ (∀ᵐ ω ∂stdGaussianScaleArray 1,
      asymptoticScaledCapacity 1 ω < ENNReal.ofReal (rdtCapacityUpperBound 1)) := by
  intro hlt
  have hfalse : ∀ᵐ ω ∂stdGaussianScaleArray 1, False := by
    filter_upwards [ae_asymptoticScaledCapacity_one_eq_two, hlt] with ω heq hωlt
    rw [heq, rdtCapacityUpperBound_one, show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num] at hωlt
    exact lt_irrefl (2 : ℝ≥0∞) hωlt
  exact hfalse.exists.elim fun _ h ↦ h

/-- The event `{ω | asymptoticScaledCapacity 1 ω < ENNReal.ofReal (rdtCapacityUpperBound 1)}`
has measure zero under `stdGaussianScaleArray 1`. -/
theorem measureReal_asymptoticScaledCapacity_lt_one_eq_zero :
    (stdGaussianScaleArray 1).real
      {ω | asymptoticScaledCapacity 1 ω < ENNReal.ofReal (rdtCapacityUpperBound 1)} = 0 := by
  have hae : ∀ᵐ ω ∂stdGaussianScaleArray 1,
      ¬ (asymptoticScaledCapacity 1 ω < ENNReal.ofReal (rdtCapacityUpperBound 1)) := by
    filter_upwards [ae_asymptoticScaledCapacity_one_eq_two] with ω heq
    rw [heq, rdtCapacityUpperBound_one, show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num]
    exact lt_irrefl (2 : ℝ≥0∞)
  have hsub : {ω | asymptoticScaledCapacity 1 ω < ENNReal.ofReal (rdtCapacityUpperBound 1)} ⊆
      {ω | ¬ ¬ (asymptoticScaledCapacity 1 ω < ENNReal.ofReal (rdtCapacityUpperBound 1))} :=
    fun _ h hnot ↦ hnot h
  have h0 : stdGaussianScaleArray 1
      {ω | asymptoticScaledCapacity 1 ω < ENNReal.ofReal (rdtCapacityUpperBound 1)} = 0 :=
    measure_mono_null hsub (ae_iff.mp hae)
  rw [Measure.real, h0, ENNReal.toReal_zero]

/-! ### 4. Concrete non-vacuity witness on intended domain (`d = 3`, `m δ = 150 * δ`) -/

/-- Intended-domain non-vacuity witness for `d = 3` and `m δ = 150 * δ` (`α = 50`): all standing
hypotheses and conclusions of Lemma 2 hold simultaneously without vacuity. -/
theorem capacityBounds_three_nonvacuity_witness :
    Odd 3 ∧
    Tendsto (fun δ : ℕ ↦ ((150 * δ : ℕ) : ℝ) / (3 * δ : ℝ)) atTop (𝓝 (50 : ℝ)) ∧
    rdtCapacityUpperBoundThree < 50 ∧
    Tendsto (fun δ : ℕ ↦ (TauCeti.Probability.stdGaussianMatrix (150 * δ) (3 * δ)).real
      {X | ¬ MemorizesAllOnes 3 δ (150 * δ) X}) atTop (𝓝 1) ∧
    (stdGaussianScaleArray 3).real
      {ω | asymptoticScaledCapacity 3 ω ≤ ENNReal.ofReal rdtCapacityUpperBoundThree} = 1 := by
  have hlim : Tendsto (fun δ : ℕ ↦ ((150 * δ : ℕ) : ℝ) / (3 * δ : ℝ)) atTop (𝓝 (50 : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with δ hδ
    have hδ_ne : (δ : ℝ) ≠ 0 := by positivity
    push_cast; field_simp; norm_num
  exact ⟨by decide, hlim, rdtCapacityUpperBoundThree_lt_fifty,
    tendsto_memorizesAllOnes_compl_three_of_gt rdtCapacityUpperBoundThree_lt_fifty hlim,
    measureReal_asymptoticScaledCapacity_three_le_eq_one⟩

end Papers.arxiv_2312_08244
