module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Young Myoung Ko, Jamol Pender, Jin Xu, "The
   Number of Overlapping Customers in Erlang-A Queues: An Asymptotic Approach",
   arXiv:2308.04684 (v1), https://arxiv.org/abs/2308.04684v1, DOI:
   https://doi.org/10.1017/S0269964824000251. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_04684.PathwiseQueue

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Topology.Algebra.Order.Floor
import TauCeti.MeasureTheory.Measure.Interval
import TauCeti.MeasureTheory.Measure.Typeclasses.Finite

/-!
# Pathwise Erlang-A Measurability, Causal Restriction, and Virtual Waiting Time

Establishes, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), joint
measurability of the pathwise Erlang-A trajectory on locally finite point measures, causal
invariance under restricting $\Pi_1$ to $[0, r_1 t]$ (`erlangAPath_restrict_Iic`), and the
pure-death cohort characterization of the virtual waiting time (`cohortProcess`,
`virtualWaitPath`, `cohortProcess_lt_iff_virtualWaitPath_le`) for `arXiv:2308.04684v1`.

## Main declarations

- `Papers.arxiv_2308_04684.measurable_erlangAPath_of_isLocallyFinite`
- `Papers.arxiv_2308_04684.erlangAPath_restrict_Iic`
- `Papers.arxiv_2308_04684.cohortProcess`, `virtualWaitPath`
- `Papers.arxiv_2308_04684.cohortProcess_lt_iff_virtualWaitPath_le`
- `Papers.arxiv_2308_04684.measurable_virtualWaitPath_of_isLocallyFinite`
- `Papers.arxiv_2308_04684.cleanLocallyFinite`, `measurable_cleanLocallyFinite`

## Source correspondence

- Time-changed Poisson queue-length equation and pre/post-$t$ arrival splitting
  (`mainArxiv0809.tex:155-173`, `mainArxiv0809.tex:457-465`)
- Virtual waiting time pathwise cohort representation (`mainArxiv0809.tex:474-490`,
  `mainArxiv0809.tex:560-565`)

## Formalization Notes

None.
-/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Papers.arxiv_2308_04684

private def classicalFindWait (P : ℕ → Prop) : ℕ := by
  classical exact if h : ∃ n, P n then Nat.find h else 0
private theorem classicalFindWait_spec {P : ℕ → Prop} (h : ∃ n, P n) :
    P (classicalFindWait P) := by
  classical
  rw [classicalFindWait]; split_ifs; exact Nat.find_spec h
private theorem classicalFindWait_le {P : ℕ → Prop} {m : ℕ} (hm : P m) :
    classicalFindWait P ≤ m := by
  classical
  have h : ∃ n, P n := ⟨m, hm⟩; rw [classicalFindWait]; split_ifs; exact Nat.find_le hm
private theorem classicalFindWait_lt {P : ℕ → Prop} {m : ℕ} (hm : m < classicalFindWait P) :
    ¬ P m := by
  classical
  rw [classicalFindWait] at hm; split_ifs at hm with h
  · exact Nat.find_min h hm
  · exact False.elim (Nat.not_lt_zero m hm)
private theorem classicalFindWait_eq_iff (P : ℕ → Prop) (k : ℕ) :
    classicalFindWait P = k ↔ (P k ∧ ∀ j < k, ¬ P j) ∨ (k = 0 ∧ ¬ ∃ n, P n) := by
  classical
  rw [classicalFindWait]; split_ifs with h
  · simp [Nat.find_eq_iff h, h]
  · constructor
    · rintro rfl; exact Or.inr ⟨rfl, h⟩
    · rintro (⟨hk, _⟩ | ⟨rfl, _⟩); exacts [False.elim (h ⟨k, hk⟩), rfl]

/-! ### 1. Joint measurability and causal restriction -/

private theorem measurable_apply_nat {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {f : ℕ → Ω → α} (hf : ∀ k, Measurable (f k)) {K : Ω → ℕ} (hK : Measurable K) :
    Measurable fun ω ↦ f (K ω) ω := fun s hs ↦ by
  rw [show (fun ω ↦ f (K ω) ω) ⁻¹' s = ⋃ k : ℕ, (K ⁻¹' {k}) ∩ (f k ⁻¹' s) from by ext ω; simp]
  exact MeasurableSet.iUnion fun k ↦ (hK (measurableSet_singleton k)).inter (hf k hs)

private theorem measurable_of_eq_nat_iff {Ω : Type*} [MeasurableSpace Ω] {F : Ω → ℕ}
    {P : ℕ → Ω → Prop}
    (hiff : ∀ ω k, F ω = k ↔ (P k ω ∧ ∀ j < k, ¬ P j ω) ∨ (k = 0 ∧ ¬ ∃ n, P n ω))
    (hP : ∀ k, MeasurableSet {ω | P k ω}) : Measurable F := by
  intro s _
  have hsing (k : ℕ) : MeasurableSet {ω | F ω = k} := by
    rw [show {ω | F ω = k} =
        ({ω | P k ω} ∩ ⋂ j < k, {ω | P j ω}ᶜ) ∪ ({ω | k = 0} ∩ (⋃ n : ℕ, {ω | P n ω})ᶜ) from
      by ext ω; simp [hiff]]
    refine ((hP k).inter (MeasurableSet.iInter fun j ↦
      MeasurableSet.iInter fun _ ↦ (hP j).compl)).union ?_
    by_cases hk : k = 0
    · rw [show {ω | k = 0} ∩ (⋃ n : ℕ, {ω | P n ω})ᶜ = (⋃ n : ℕ, {ω | P n ω})ᶜ from by
        ext ω; simp [hk]]
      exact (MeasurableSet.iUnion hP).compl
    · simp [hk]
  rw [show F ⁻¹' s = ⋃ k ∈ s, {ω | F ω = k} from by ext ω; simp]
  exact MeasurableSet.biUnion s.to_countable fun k _ ↦ hsing k

private theorem measurable_classicalFindWait {Ω : Type*} [MeasurableSpace Ω] {P : ℕ → Ω → Prop}
    (hP : ∀ k, MeasurableSet {ω | P k ω}) :
    Measurable fun ω ↦ classicalFindWait (fun k ↦ P k ω) :=
  measurable_of_eq_nat_iff (fun ω k ↦ classicalFindWait_eq_iff (fun j ↦ P j ω) k) hP

/-- Joint measurability of `(μ ω) (Iic (a ω))` when every `μ ω` is locally finite. -/
theorem measurable_measure_Iic_of_isLocallyFinite {Ω : Type*} [MeasurableSpace Ω]
    {μ : Ω → Measure ℝ≥0} (hμ : Measurable μ) (hlf : ∀ ω, IsLocallyFiniteMeasure (μ ω))
    {a : Ω → ℝ≥0} (ha : Measurable a) : Measurable fun ω ↦ μ ω (Iic (a ω)) := by
  let q : ℕ → ℕ → ℝ≥0 := fun m k ↦ ((k + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ m
  let r : ℕ → ℝ≥0 → ℝ≥0 := fun m x ↦ q m ⌊(2 : ℝ) ^ m * (x : ℝ)⌋₊
  have hr_gt (m : ℕ) (x : ℝ≥0) : x < r m x := by
    rw [← NNReal.coe_lt_coe]; dsimp only [r, q]; push_cast
    exact (lt_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)).mpr
      (by linarith [Nat.lt_floor_add_one ((2 : ℝ) ^ m * (x : ℝ))])
  have hr_anti (x : ℝ≥0) : Antitone (fun m ↦ r m x) := antitone_nat_of_succ_le fun m ↦ by
    rw [← NNReal.coe_le_coe]; dsimp only [r, q]; push_cast
    rw [pow_succ, div_le_div_iff₀ (by positivity) (by positivity)]
    have hfl : ⌊(2 : ℝ) ^ (m + 1) * (x : ℝ)⌋₊ < 2 * ⌊(2 : ℝ) ^ m * (x : ℝ)⌋₊ + 2 := by
      rw [pow_succ]; exact (Nat.floor_lt (by positivity)).mpr
        (by push_cast; linarith [Nat.lt_floor_add_one ((2 : ℝ) ^ m * (x : ℝ))])
    have hle1 : (⌊(2 : ℝ) ^ (m + 1) * (x : ℝ)⌋₊ : ℝ) + 1 ≤
        2 * ((⌊(2 : ℝ) ^ m * (x : ℝ)⌋₊ : ℝ) + 1) := by
      exact_mod_cast (by omega :
        ⌊(2 : ℝ) ^ (m + 1) * (x : ℝ)⌋₊ + 1 ≤ 2 * (⌊(2 : ℝ) ^ m * (x : ℝ)⌋₊ + 1))
    calc ((⌊(2 : ℝ) ^ m * 2 * (x : ℝ)⌋₊ : ℝ) + 1) * (2 : ℝ) ^ m
        = ((⌊(2 : ℝ) ^ (m + 1) * (x : ℝ)⌋₊ : ℝ) + 1) * (2 : ℝ) ^ m := by rw [pow_succ]
      _ ≤ (2 * ((⌊(2 : ℝ) ^ m * (x : ℝ)⌋₊ : ℝ) + 1)) * (2 : ℝ) ^ m := by gcongr
      _ = ((⌊(2 : ℝ) ^ m * (x : ℝ)⌋₊ : ℝ) + 1) * ((2 : ℝ) ^ m * 2) := by ring
  have hr_lim (x : ℝ≥0) : Tendsto (fun m ↦ r m x) atTop (𝓝[>] x) := by
    rw [tendsto_nhdsWithin_iff]; refine ⟨?_, Eventually.of_forall fun m ↦ hr_gt m x⟩
    rw [← NNReal.tendsto_coe]
    have hle (m : ℕ) : ((r m x : ℝ≥0) : ℝ) ≤ (x : ℝ) + (1 / 2 : ℝ) ^ m := by
      dsimp only [r, q]; push_cast
      have h1 : (⌊(2 : ℝ) ^ m * (x : ℝ)⌋₊ : ℝ) + 1 ≤ (2 : ℝ) ^ m * (x : ℝ) + 1 := by
        linarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ m * (x : ℝ))]
      calc ((⌊(2 : ℝ) ^ m * (x : ℝ)⌋₊ : ℝ) + 1) / (2 : ℝ) ^ m
          ≤ ((2 : ℝ) ^ m * (x : ℝ) + 1) / (2 : ℝ) ^ m := by gcongr
        _ = (x : ℝ) + (1 / 2 : ℝ) ^ m := by
          rw [add_div, mul_div_cancel_left₀ _ (by positivity), one_div, one_div, inv_pow]
    have hlim_rhs : Tendsto (fun m : ℕ ↦ (x : ℝ) + (1 / 2 : ℝ) ^ m) atTop (𝓝 (x : ℝ)) := by
      simpa using tendsto_const_nhds.add
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_rhs
      (fun m ↦ (hr_gt m x).le) hle
  rw [show (fun ω ↦ μ ω (Iic (a ω))) = fun ω ↦ ⨅ m : ℕ, μ ω (Iic (r m (a ω))) from by
    ext ω; have := hlf ω
    exact tendsto_nhds_unique ((tendsto_measure_Iic_nhdsGT (μ := μ ω) ⟨a ω + 1, lt_add_one _,
      (MeasureTheory.measure_Iic_lt_top).ne⟩).comp (hr_lim (a ω)))
      (tendsto_atTop_iInf fun _ _ hmn ↦ measure_mono (Iic_subset_Iic.mpr (hr_anti (a ω) hmn)))]
  exact Measurable.iInf fun m ↦ measurable_apply_nat (f := fun k ω ↦ μ ω (Iic (q m k)))
    (fun k ↦ (Measure.measurable_coe measurableSet_Iic).comp hμ)
    ((measurable_const.mul (measurable_coe_nnreal_real.comp ha)).nat_floor)

/-- Joint measurability of `nextHitDelay` when each `μ ω` is locally finite. -/
theorem measurable_nextHitDelay_of_isLocallyFinite {Ω : Type*} [MeasurableSpace Ω]
    {μ : Ω → Measure ℝ≥0} (hμ : Measurable μ) (hlf : ∀ ω, IsLocallyFiniteMeasure (μ ω))
    {a rate : Ω → ℝ≥0} (ha : Measurable a) (hr : Measurable rate) :
    Measurable fun ω ↦ nextHitDelay (μ ω) (a ω) (rate ω) := by
  classical
  have hK : Measurable fun ω ↦ ⌊(μ ω (Iic (a ω))).toNNReal⌋₊ :=
    (ENNReal.measurable_toNNReal.comp
      (measurable_measure_Iic_of_isLocallyFinite hμ hlf ha)).nat_floor
  have hτ : Measurable fun ω ↦ (μ ω).occurrenceTime ⌊(μ ω (Iic (a ω))).toNNReal⌋₊ :=
    measurable_apply_nat (fun k ↦ (Measure.measurable_occurrenceTime k).comp hμ) hK
  have hinner : Measurable fun ω ↦
      if (μ ω).occurrenceTime ⌊(μ ω (Iic (a ω))).toNNReal⌋₊ = ⊤ then (⊤ : ℝ≥0∞)
      else ((((μ ω).occurrenceTime ⌊(μ ω (Iic (a ω))).toNNReal⌋₊).toNNReal - a ω) /
        rate ω : ℝ≥0) := by
    refine Measurable.ite (measurableSet_eq_fun hτ measurable_const) measurable_const ?_
    exact measurable_coe_nnreal_ennreal.comp (((ENNReal.measurable_toNNReal.comp hτ).sub ha).div hr)
  have hite : Measurable fun ω ↦ if rate ω = 0 then (⊤ : ℝ≥0∞) else
      if (μ ω).occurrenceTime ⌊(μ ω (Iic (a ω))).toNNReal⌋₊ = ⊤ then (⊤ : ℝ≥0∞)
      else ((((μ ω).occurrenceTime ⌊(μ ω (Iic (a ω))).toNNReal⌋₊).toNNReal - a ω) /
        rate ω : ℝ≥0) :=
    Measurable.ite (measurableSet_eq_fun hr (measurable_const : Measurable fun _ ↦ (0 : ℝ≥0)))
      measurable_const hinner
  simpa only [nextHitDelay_apply] using hite

private theorem measurable_depRate {Ω : Type*} [MeasurableSpace Ω] {mu C : Ω → ℝ≥0} {q : Ω → ℕ}
    (hmu : Measurable mu) (hC : Measurable C) (hq : Measurable q) :
    Measurable fun ω ↦ depRate (mu ω) (C ω) (q ω) := by
  simp_rw [depRate_apply]; exact hmu.mul ((measurable_from_top.comp hq).min hC)

private theorem measurable_abRate {Ω : Type*} [MeasurableSpace Ω] {theta C : Ω → ℝ≥0} {q : Ω → ℕ}
    (htheta : Measurable theta) (hC : Measurable C) (hq : Measurable q) :
    Measurable fun ω ↦ abRate (theta ω) (C ω) (q ω) := by
  simp_rw [abRate_apply]; exact htheta.mul ((measurable_from_top.comp hq).sub hC)

private theorem measurable_ite_one_zero {Ω : Type*} [MeasurableSpace Ω] {f g : Ω → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable fun ω ↦ if f ω = g ω then (1 : ℕ) else 0 := by
  classical exact Measurable.ite (measurableSet_eq_fun hf hg) measurable_const measurable_const

/-- Joint measurability of `stepDelay` when all three point measures are locally finite. -/
theorem measurable_stepDelay_of_isLocallyFinite {Ω : Type*} [MeasurableSpace Ω]
    {μ₁ μ₂ μ₃ : Ω → Measure ℝ≥0} (hμ₁ : Measurable μ₁) (hμ₂ : Measurable μ₂)
    (hμ₃ : Measurable μ₃) (hlf₁ : ∀ ω, IsLocallyFiniteMeasure (μ₁ ω))
    (hlf₂ : ∀ ω, IsLocallyFiniteMeasure (μ₂ ω)) (hlf₃ : ∀ ω, IsLocallyFiniteMeasure (μ₃ ω))
    {r₁ mu theta C : Ω → ℝ≥0} (hr₁ : Measurable r₁) (hmu : Measurable mu)
    (htheta : Measurable theta) (hC : Measurable C)
    {s : Ω → ℕ × ℝ≥0 × ℝ≥0 × ℝ≥0 × ℝ≥0} (hs : Measurable s) :
    Measurable fun ω ↦ stepDelay (μ₁ ω) (μ₂ ω) (μ₃ ω) (r₁ ω) (mu ω) (theta ω) (C ω) (s ω) := by
  have heq : (fun ω ↦ stepDelay (μ₁ ω) (μ₂ ω) (μ₃ ω) (r₁ ω) (mu ω) (theta ω) (C ω) (s ω)) =
      fun ω ↦ min (nextHitDelay (μ₁ ω) (s ω).2.2.1 (r₁ ω))
        (min (nextHitDelay (μ₂ ω) (s ω).2.2.2.1 (depRate (mu ω) (C ω) (s ω).1))
          (nextHitDelay (μ₃ ω) (s ω).2.2.2.2 (abRate (theta ω) (C ω) (s ω).1))) := by
    funext ω; rcases s ω with ⟨q, t, a₁, a₂, a₃⟩; simp [stepDelay_apply]
  rw [heq]
  exact (measurable_nextHitDelay_of_isLocallyFinite hμ₁ hlf₁
      (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp hs))) hr₁).min
    ((measurable_nextHitDelay_of_isLocallyFinite hμ₂ hlf₂
        (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hs))))
        (measurable_depRate hmu hC (measurable_fst.comp hs))).min
      (measurable_nextHitDelay_of_isLocallyFinite hμ₃ hlf₃
        (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hs))))
        (measurable_abRate htheta hC (measurable_fst.comp hs))))

/-- Joint measurability of `erlangAJumpStep` when all three measures are locally finite. -/
theorem measurable_erlangAJumpStep_of_isLocallyFinite {Ω : Type*} [MeasurableSpace Ω]
    {μ₁ μ₂ μ₃ : Ω → Measure ℝ≥0} (hμ₁ : Measurable μ₁) (hμ₂ : Measurable μ₂)
    (hμ₃ : Measurable μ₃) (hlf₁ : ∀ ω, IsLocallyFiniteMeasure (μ₁ ω))
    (hlf₂ : ∀ ω, IsLocallyFiniteMeasure (μ₂ ω)) (hlf₃ : ∀ ω, IsLocallyFiniteMeasure (μ₃ ω))
    {r₁ mu theta C : Ω → ℝ≥0} (hr₁ : Measurable r₁) (hmu : Measurable mu)
    (htheta : Measurable theta) (hC : Measurable C)
    {s : Ω → ℕ × ℝ≥0 × ℝ≥0 × ℝ≥0 × ℝ≥0} (hs : Measurable s) :
    Measurable fun ω ↦
      erlangAJumpStep (μ₁ ω) (μ₂ ω) (μ₃ ω) (r₁ ω) (mu ω) (theta ω) (C ω) (s ω) := by
  classical
  have hq : Measurable fun ω ↦ (s ω).1 := measurable_fst.comp hs
  have ht : Measurable fun ω ↦ (s ω).2.1 := measurable_fst.comp (measurable_snd.comp hs)
  have ha₁ : Measurable fun ω ↦ (s ω).2.2.1 :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp hs))
  have ha₂ : Measurable fun ω ↦ (s ω).2.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hs)))
  have ha₃ : Measurable fun ω ↦ (s ω).2.2.2.2 :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hs)))
  have hdep := measurable_depRate hmu hC hq; have hab := measurable_abRate htheta hC hq
  have hd₁ := measurable_nextHitDelay_of_isLocallyFinite hμ₁ hlf₁ ha₁ hr₁
  have hd₂ := measurable_nextHitDelay_of_isLocallyFinite hμ₂ hlf₂ ha₂ hdep
  have hd₃ := measurable_nextHitDelay_of_isLocallyFinite hμ₃ hlf₃ ha₃ hab
  have hd := hd₁.min (hd₂.min hd₃)
  have hδ : Measurable fun ω ↦ (min (nextHitDelay (μ₁ ω) (s ω).2.2.1 (r₁ ω))
      (min (nextHitDelay (μ₂ ω) (s ω).2.2.2.1 (depRate (mu ω) (C ω) (s ω).1))
        (nextHitDelay (μ₃ ω) (s ω).2.2.2.2 (abRate (theta ω) (C ω) (s ω).1)))).toNNReal :=
    ENNReal.measurable_toNNReal.comp hd
  have hbody : Measurable fun ω ↦
      let d₁ := nextHitDelay (μ₁ ω) (s ω).2.2.1 (r₁ ω)
      let d₂ := nextHitDelay (μ₂ ω) (s ω).2.2.2.1 (depRate (mu ω) (C ω) (s ω).1)
      let d₃ := nextHitDelay (μ₃ ω) (s ω).2.2.2.2 (abRate (theta ω) (C ω) (s ω).1)
      let d := min d₁ (min d₂ d₃)
      ((s ω).1 + (if d₁ = d then 1 else 0) - (if d₂ = d then 1 else 0) - (if d₃ = d then 1 else 0),
        (s ω).2.1 + d.toNNReal, (s ω).2.2.1 + r₁ ω * d.toNNReal,
        (s ω).2.2.2.1 + depRate (mu ω) (C ω) (s ω).1 * d.toNNReal,
        (s ω).2.2.2.2 + abRate (theta ω) (C ω) (s ω).1 * d.toNNReal) :=
    ((((hq.add (measurable_ite_one_zero hd₁ hd)).sub (measurable_ite_one_zero hd₂ hd)).sub
      (measurable_ite_one_zero hd₃ hd)).prodMk ((ht.add hδ).prodMk ((ha₁.add (hr₁.mul hδ)).prodMk
      ((ha₂.add (hdep.mul hδ)).prodMk (ha₃.add (hab.mul hδ))))))
  have heq : (fun ω ↦ erlangAJumpStep (μ₁ ω) (μ₂ ω) (μ₃ ω) (r₁ ω) (mu ω) (theta ω) (C ω) (s ω)) =
      fun ω ↦ if min (nextHitDelay (μ₁ ω) (s ω).2.2.1 (r₁ ω))
          (min (nextHitDelay (μ₂ ω) (s ω).2.2.2.1 (depRate (mu ω) (C ω) (s ω).1))
            (nextHitDelay (μ₃ ω) (s ω).2.2.2.2 (abRate (theta ω) (C ω) (s ω).1))) = ⊤
        then s ω
        else
          let d₁ := nextHitDelay (μ₁ ω) (s ω).2.2.1 (r₁ ω)
          let d₂ := nextHitDelay (μ₂ ω) (s ω).2.2.2.1 (depRate (mu ω) (C ω) (s ω).1)
          let d₃ := nextHitDelay (μ₃ ω) (s ω).2.2.2.2 (abRate (theta ω) (C ω) (s ω).1)
          let d := min d₁ (min d₂ d₃)
          ((s ω).1 + (if d₁ = d then 1 else 0) - (if d₂ = d then 1 else 0) -
              (if d₃ = d then 1 else 0),
            (s ω).2.1 + d.toNNReal, (s ω).2.2.1 + r₁ ω * d.toNNReal,
            (s ω).2.2.2.1 + depRate (mu ω) (C ω) (s ω).1 * d.toNNReal,
            (s ω).2.2.2.2 + abRate (theta ω) (C ω) (s ω).1 * d.toNNReal) := by
    funext ω; rcases s ω with ⟨q, t, a₁, a₂, a₃⟩; simp [erlangAJumpStep_apply]
  rw [heq]
  exact Measurable.ite
    (measurableSet_eq_fun hd (measurable_const : Measurable fun _ ↦ (⊤ : ℝ≥0∞))) hs hbody

/-- Joint measurability of `erlangAJumpTuple` at every jump step `n`. -/
theorem measurable_erlangAJumpTuple_of_isLocallyFinite {Ω : Type*} [MeasurableSpace Ω]
    {μ₁ μ₂ μ₃ : Ω → Measure ℝ≥0} (hμ₁ : Measurable μ₁) (hμ₂ : Measurable μ₂)
    (hμ₃ : Measurable μ₃) (hlf₁ : ∀ ω, IsLocallyFiniteMeasure (μ₁ ω))
    (hlf₂ : ∀ ω, IsLocallyFiniteMeasure (μ₂ ω)) (hlf₃ : ∀ ω, IsLocallyFiniteMeasure (μ₃ ω))
    {q₀ : Ω → ℕ} {r₁ mu theta C a₁₀ a₂₀ a₃₀ : Ω → ℝ≥0}
    (hq₀ : Measurable q₀) (hr₁ : Measurable r₁) (hmu : Measurable mu) (htheta : Measurable theta)
    (hC : Measurable C) (ha₁₀ : Measurable a₁₀) (ha₂₀ : Measurable a₂₀) (ha₃₀ : Measurable a₃₀)
    (n : ℕ) :
    Measurable fun ω ↦ erlangAJumpTuple (μ₁ ω) (μ₂ ω) (μ₃ ω) (q₀ ω) (r₁ ω) (mu ω)
      (theta ω) (C ω) (a₁₀ ω) (a₂₀ ω) (a₃₀ ω) n := by
  induction n with
  | zero =>
    have heq : (fun ω ↦ erlangAJumpTuple (μ₁ ω) (μ₂ ω) (μ₃ ω) (q₀ ω) (r₁ ω) (mu ω)
        (theta ω) (C ω) (a₁₀ ω) (a₂₀ ω) (a₃₀ ω) 0) =
        fun ω ↦ (q₀ ω, (0 : ℝ≥0), a₁₀ ω, a₂₀ ω, a₃₀ ω) := by funext ω; simp
    rw [heq]; exact hq₀.prodMk (measurable_const.prodMk (ha₁₀.prodMk (ha₂₀.prodMk ha₃₀)))
  | succ n ih =>
    simp_rw [erlangAJumpTuple_succ]
    exact measurable_erlangAJumpStep_of_isLocallyFinite hμ₁ hμ₂ hμ₃ hlf₁ hlf₂ hlf₃
      hr₁ hmu htheta hC ih

/-- Joint measurability of `erlangAPathIndex` when all three measures are locally finite. -/
theorem measurable_erlangAPathIndex_of_isLocallyFinite {Ω : Type*} [MeasurableSpace Ω]
    {μ₁ μ₂ μ₃ : Ω → Measure ℝ≥0} (hμ₁ : Measurable μ₁) (hμ₂ : Measurable μ₂)
    (hμ₃ : Measurable μ₃) (hlf₁ : ∀ ω, IsLocallyFiniteMeasure (μ₁ ω))
    (hlf₂ : ∀ ω, IsLocallyFiniteMeasure (μ₂ ω)) (hlf₃ : ∀ ω, IsLocallyFiniteMeasure (μ₃ ω))
    {q₀ : Ω → ℕ} {r₁ mu theta C a₁₀ a₂₀ a₃₀ t : Ω → ℝ≥0}
    (hq₀ : Measurable q₀) (hr₁ : Measurable r₁) (hmu : Measurable mu) (htheta : Measurable theta)
    (hC : Measurable C) (ha₁₀ : Measurable a₁₀) (ha₂₀ : Measurable a₂₀) (ha₃₀ : Measurable a₃₀)
    (ht : Measurable t) :
    Measurable fun ω ↦ erlangAPathIndex (μ₁ ω) (μ₂ ω) (μ₃ ω) (q₀ ω) (r₁ ω) (mu ω)
      (theta ω) (C ω) (a₁₀ ω) (a₂₀ ω) (a₃₀ ω) (t ω) := by
  refine measurable_of_eq_nat_iff
    (fun ω k ↦ erlangAPathIndex_eq_iff (μ₁ ω) (μ₂ ω) (μ₃ ω) (q₀ ω) (r₁ ω) (mu ω)
      (theta ω) (C ω) (a₁₀ ω) (a₂₀ ω) (a₃₀ ω) (t ω) k) fun k ↦ ?_
  have hs := measurable_erlangAJumpTuple_of_isLocallyFinite hμ₁ hμ₂ hμ₃ hlf₁ hlf₂ hlf₃
    hq₀ hr₁ hmu htheta hC ha₁₀ ha₂₀ ha₃₀
  simp_rw [coversJumpStep_iff]
  exact (measurableSet_le (measurable_fst.comp (measurable_snd.comp (hs k))) ht).inter
    ((measurableSet_lt ht (measurable_fst.comp (measurable_snd.comp (hs (k + 1))))).union
      ((measurable_stepDelay_of_isLocallyFinite hμ₁ hμ₂ hμ₃ hlf₁ hlf₂ hlf₃
        hr₁ hmu htheta hC (hs k)) (measurableSet_singleton ⊤)))

/-- Joint measurability of `erlangAPath` when all three measures are locally finite. -/
theorem measurable_erlangAPath_of_isLocallyFinite {Ω : Type*} [MeasurableSpace Ω]
    {μ₁ μ₂ μ₃ : Ω → Measure ℝ≥0} (hμ₁ : Measurable μ₁) (hμ₂ : Measurable μ₂)
    (hμ₃ : Measurable μ₃) (hlf₁ : ∀ ω, IsLocallyFiniteMeasure (μ₁ ω))
    (hlf₂ : ∀ ω, IsLocallyFiniteMeasure (μ₂ ω)) (hlf₃ : ∀ ω, IsLocallyFiniteMeasure (μ₃ ω))
    {q₀ : Ω → ℕ} {r₁ mu theta C a₁₀ a₂₀ a₃₀ t : Ω → ℝ≥0}
    (hq₀ : Measurable q₀) (hr₁ : Measurable r₁) (hmu : Measurable mu) (htheta : Measurable theta)
    (hC : Measurable C) (ha₁₀ : Measurable a₁₀) (ha₂₀ : Measurable a₂₀) (ha₃₀ : Measurable a₃₀)
    (ht : Measurable t) :
    Measurable fun ω ↦ erlangAPath (μ₁ ω) (μ₂ ω) (μ₃ ω) (q₀ ω) (r₁ ω) (mu ω)
      (theta ω) (C ω) (a₁₀ ω) (a₂₀ ω) (a₃₀ ω) (t ω) := by
  have hidx := measurable_erlangAPathIndex_of_isLocallyFinite hμ₁ hμ₂ hμ₃ hlf₁ hlf₂ hlf₃
    hq₀ hr₁ hmu htheta hC ha₁₀ ha₂₀ ha₃₀ ht
  have heq : (fun ω ↦ erlangAPath (μ₁ ω) (μ₂ ω) (μ₃ ω) (q₀ ω) (r₁ ω) (mu ω)
      (theta ω) (C ω) (a₁₀ ω) (a₂₀ ω) (a₃₀ ω) (t ω)) = fun ω ↦
        let s := erlangAJumpTuple (μ₁ ω) (μ₂ ω) (μ₃ ω) (q₀ ω) (r₁ ω) (mu ω) (theta ω) (C ω)
          (a₁₀ ω) (a₂₀ ω) (a₃₀ ω) (erlangAPathIndex (μ₁ ω) (μ₂ ω) (μ₃ ω) (q₀ ω) (r₁ ω) (mu ω)
            (theta ω) (C ω) (a₁₀ ω) (a₂₀ ω) (a₃₀ ω) (t ω))
        (s.1, s.2.2.1 + r₁ ω * (t ω - s.2.1), s.2.2.2.1 + depRate (mu ω) (C ω) s.1 * (t ω - s.2.1),
          s.2.2.2.2 + abRate (theta ω) (C ω) s.1 * (t ω - s.2.1)) := by
    funext ω; exact erlangAPath_apply _ _ _ _ _ _ _ _ _ _ _ _
  rw [heq]
  refine measurable_apply_nat (f := fun k ω ↦
    let s := erlangAJumpTuple (μ₁ ω) (μ₂ ω) (μ₃ ω) (q₀ ω) (r₁ ω) (mu ω) (theta ω) (C ω)
      (a₁₀ ω) (a₂₀ ω) (a₃₀ ω) k
    (s.1, s.2.2.1 + r₁ ω * (t ω - s.2.1), s.2.2.2.1 + depRate (mu ω) (C ω) s.1 * (t ω - s.2.1),
      s.2.2.2.2 + abRate (theta ω) (C ω) s.1 * (t ω - s.2.1))) (fun k ↦ ?_) hidx
  have hs := measurable_erlangAJumpTuple_of_isLocallyFinite hμ₁ hμ₂ hμ₃ hlf₁ hlf₂ hlf₃
    hq₀ hr₁ hmu htheta hC ha₁₀ ha₂₀ ha₃₀ k
  have hq := measurable_fst.comp hs
  have hdt := ht.sub (measurable_fst.comp (measurable_snd.comp hs))
  have ha₁ := measurable_fst.comp (measurable_snd.comp (measurable_snd.comp hs))
  have ha₂ := measurable_fst.comp
    (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hs)))
  have ha₃ := measurable_snd.comp
    (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hs)))
  exact hq.prodMk ((ha₁.add (hr₁.mul hdt)).prodMk
    ((ha₂.add ((measurable_depRate hmu hC hq).mul hdt)).prodMk
      (ha₃.add ((measurable_abRate htheta hC hq).mul hdt))))

private theorem nextHitDelay_restrict_Iic_case {π₁ : Measure ℝ≥0}
    (hπ₁ : IsSimpleCountingMeasure π₁) {r₁ tm a₁ B u t : ℝ≥0}
    (htm : tm ≤ u) (hut : u ≤ t) (ha₁ : a₁ = r₁ * tm) (hB : B = r₁ * t) :
    nextHitDelay (π₁.restrict (Iic B)) a₁ r₁ = nextHitDelay π₁ a₁ r₁ ∨
      (nextHitDelay (π₁.restrict (Iic B)) a₁ r₁ = ⊤ ∧
        ((u - tm : ℝ≥0) : ℝ≥0∞) < nextHitDelay π₁ a₁ r₁) := by
  by_cases hr : r₁ = 0
  · left; simp [nextHitDelay_apply, hr]
  · have := hπ₁.isLocallyFiniteMeasure
    have ha₁_le : a₁ ≤ B := by
      rw [ha₁, hB]; exact mul_le_mul_of_nonneg_left (htm.trans hut) bot_le
    have hIic : (π₁.restrict (Iic B)) (Iic a₁) = π₁ (Iic a₁) := by
      rw [Measure.restrict_apply measurableSet_Iic, inter_eq_left.mpr (Iic_subset_Iic.mpr ha₁_le)]
    have hτ_ne : π₁.occurrenceTime ⌊(π₁ (Iic a₁)).toNNReal⌋₊ ≠ ⊤ :=
      (hπ₁.occurrenceTime_lt_top _).ne
    by_cases hτ : π₁.occurrenceTime ⌊(π₁ (Iic a₁)).toNNReal⌋₊ ≤ B
    · left; rw [nextHitDelay_apply, nextHitDelay_apply, hIic, Measure.occurrenceTime_restrict_Iic]
      simp only [hr, ↓reduceIte]; rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hτ)]
    · right
      have hτ_gt : B < (π₁.occurrenceTime ⌊(π₁ (Iic a₁)).toNNReal⌋₊).toNNReal := by
        rw [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal hτ_ne]; exact lt_of_not_ge hτ
      have hd₁' : nextHitDelay (π₁.restrict (Iic B)) a₁ r₁ = ⊤ := by
        rw [nextHitDelay_apply, hIic, Measure.occurrenceTime_restrict_Iic]
        simp only [hr, ↓reduceIte]; rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hτ h)]
        simp only [↓reduceIte]
      have hlt_nn :
          u - tm < ((π₁.occurrenceTime ⌊(π₁ (Iic a₁)).toNNReal⌋₊).toNNReal - a₁) / r₁ := by
        rw [lt_div_iff₀ (pos_iff_ne_zero.mpr hr)]
        calc (u - tm) * r₁ = r₁ * u - r₁ * tm := by rw [mul_comm, mul_tsub]
          _ ≤ B - a₁ := tsub_le_tsub (hB ▸ mul_le_mul_of_nonneg_left hut bot_le) (by rw [ha₁])
          _ < (π₁.occurrenceTime ⌊(π₁ (Iic a₁)).toNNReal⌋₊).toNNReal - a₁ :=
            tsub_lt_tsub_right_of_le ha₁_le hτ_gt
      refine ⟨hd₁', ?_⟩
      rw [nextHitDelay_apply]; simp only [hr, ↓reduceIte]
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hτ_ne h)]; exact_mod_cast hlt_nn

/-- **Causal restriction invariance**: for $u \le t$, restricting the arrival measure $\Pi_1$
to $[0, r_1 t]$ leaves `erlangAPath` at time $u$ unchanged. -/
theorem erlangAPath_restrict_Iic {π₁ π₂ π₃ : Measure ℝ≥0}
    (hπ₁ : IsSimpleCountingMeasure π₁) (hπ₂ : IsSimpleCountingMeasure π₂)
    (hπ₃ : IsSimpleCountingMeasure π₃) (q₀ : ℕ) (r₁ mu theta C a₂₀ a₃₀ : ℝ≥0)
    (hC : 1 ≤ C) {u t : ℝ≥0} (hut : u ≤ t) :
    erlangAPath π₁ π₂ π₃ q₀ r₁ mu theta C 0 a₂₀ a₃₀ u =
      erlangAPath (π₁.restrict (Iic (r₁ * t))) π₂ π₃ q₀ r₁ mu theta C 0 a₂₀ a₃₀ u := by
  have hstep_eq : ∀ n ≤ erlangAPathIndex π₁ π₂ π₃ q₀ r₁ mu theta C 0 a₂₀ a₃₀ u,
      erlangAJumpTuple (π₁.restrict (Iic (r₁ * t))) π₂ π₃ q₀ r₁ mu theta C 0 a₂₀ a₃₀ n =
        erlangAJumpTuple π₁ π₂ π₃ q₀ r₁ mu theta C 0 a₂₀ a₃₀ n := by
    intro n hn; induction n with
    | zero => simp
    | succ m ih =>
      obtain ⟨htm_succ, hsd⟩ := erlangAPathIndex_strict_lt_of_lt (Nat.lt_of_succ_le hn)
      rw [erlangAJumpTuple_succ, ih (Nat.le_of_succ_le hn), erlangAJumpTuple_succ]
      rcases hsm : erlangAJumpTuple π₁ π₂ π₃ q₀ r₁ mu theta C 0 a₂₀ a₃₀ m with ⟨q, tm, a₁, a₂, a₃⟩
      have ha₁ : a₁ = r₁ * tm := by
        simpa [hsm] using erlangAJumpTuple_clock₁_eq π₁ π₂ π₃ q₀ r₁ mu theta C 0 a₂₀ a₃₀ m
      have htm_le : tm ≤ u := by
        have hmo := (erlangAJumpTuple_time_mono π₁ π₂ π₃ q₀ r₁ mu theta C 0 a₂₀ a₃₀
          (Nat.le_succ m)).trans htm_succ
        dsimp only at hmo; rw [hsm] at hmo; exact hmo
      rcases nextHitDelay_restrict_Iic_case hπ₁ htm_le hut ha₁ rfl with hd₁ | ⟨hd₁', hlt⟩
      · simp only [erlangAJumpStep_apply, hd₁]
      · have hsd' : stepDelay π₁ π₂ π₃ r₁ mu theta C (q, tm, a₁, a₂, a₃) ≠ ⊤ := by
          simpa [hsm] using hsd
        have hnext : tm + (stepDelay π₁ π₂ π₃ r₁ mu theta C (q, tm, a₁, a₂, a₃)).toNNReal ≤ u := by
          rw [erlangAJumpTuple_succ, hsm, erlangAJumpStep_eq_of_stepDelay_ne_top hsd'] at htm_succ
          simpa only [stepDelay_apply] using htm_succ
        have hd_lt : stepDelay π₁ π₂ π₃ r₁ mu theta C (q, tm, a₁, a₂, a₃) <
            nextHitDelay π₁ a₁ r₁ := lt_of_le_of_lt
          ((ENNReal.coe_toNNReal hsd').symm ▸ ENNReal.coe_le_coe.mpr (le_tsub_of_add_le_left hnext))
          hlt
        set d₂₃ := min (nextHitDelay π₂ a₂ (depRate mu C q)) (nextHitDelay π₃ a₃ (abRate theta C q))
        have hmin : min (nextHitDelay π₁ a₁ r₁) d₂₃ = d₂₃ := by
          rcases min_choice (nextHitDelay π₁ a₁ r₁) d₂₃ with h | h
          · exact absurd (by rw [stepDelay_apply]; exact h) hd_lt.ne
          · exact h
        have hmin' : min (nextHitDelay (π₁.restrict (Iic (r₁ * t))) a₁ r₁) d₂₃ = d₂₃ := by
          rw [hd₁', min_top_left]
        have hne₁ : nextHitDelay π₁ a₁ r₁ ≠ d₂₃ := by
          rw [← hmin, ← stepDelay_apply]; exact hd_lt.ne'
        have hne₁' : nextHitDelay (π₁.restrict (Iic (r₁ * t))) a₁ r₁ ≠ d₂₃ := by
          rw [hd₁', ← hmin, ← stepDelay_apply]; exact hsd'.symm
        rw [erlangAJumpStep_apply, erlangAJumpStep_apply]; dsimp only
        rw [hmin', hmin]; simp only [hne₁, hne₁', ↓reduceIte]
  have hN_eq := hstep_eq _ le_rfl
  have hcov := erlangAPathIndex_covers
    (exists_coversJumpStep hπ₁ hπ₂ hπ₃ q₀ r₁ mu theta C 0 a₂₀ a₃₀ hC u)
  set N := erlangAPathIndex π₁ π₂ π₃ q₀ r₁ mu theta C 0 a₂₀ a₃₀ u
  have hcov' :
      coversJumpStep (π₁.restrict (Iic (r₁ * t))) π₂ π₃ q₀ r₁ mu theta C 0 a₂₀ a₃₀ u N := by
    rw [coversJumpStep_iff] at hcov ⊢
    rcases hsN : erlangAJumpTuple π₁ π₂ π₃ q₀ r₁ mu theta C 0 a₂₀ a₃₀ N with ⟨q, tN, a₁, a₂, a₃⟩
    have htN_le : tN ≤ u := by have := hcov.1; rw [hsN] at this; exact this
    refine ⟨by rw [hN_eq, hsN]; exact htN_le, ?_⟩
    have ha₁ : a₁ = r₁ * tN := by
      simpa [hsN] using erlangAJumpTuple_clock₁_eq π₁ π₂ π₃ q₀ r₁ mu theta C 0 a₂₀ a₃₀ N
    rcases nextHitDelay_restrict_Iic_case hπ₁ htN_le hut ha₁ rfl with hd₁ | ⟨hd₁', hlt⟩
    · have hs_succ : erlangAJumpTuple (π₁.restrict (Iic (r₁ * t))) π₂ π₃ q₀ r₁ mu theta C 0 a₂₀ a₃₀
          (N + 1) = erlangAJumpTuple π₁ π₂ π₃ q₀ r₁ mu theta C 0 a₂₀ a₃₀ (N + 1) := by
        rw [erlangAJumpTuple_succ, hN_eq, hsN, erlangAJumpTuple_succ, hsN]
        simp only [erlangAJumpStep_apply, hd₁]
      have hsd_eq : stepDelay (π₁.restrict (Iic (r₁ * t))) π₂ π₃ r₁ mu theta C
          (erlangAJumpTuple (π₁.restrict (Iic (r₁ * t))) π₂ π₃ q₀ r₁ mu theta C 0 a₂₀ a₃₀ N) =
          stepDelay π₁ π₂ π₃ r₁ mu theta C
            (erlangAJumpTuple π₁ π₂ π₃ q₀ r₁ mu theta C 0 a₂₀ a₃₀ N) := by
        rw [hN_eq, hsN]; simp only [stepDelay_apply, hd₁]
      simpa only [hs_succ, hsd_eq] using hcov.2
    · by_cases hsd_top : stepDelay π₁ π₂ π₃ r₁ mu theta C (q, tN, a₁, a₂, a₃) = ⊤
      · right; rw [hN_eq, hsN, stepDelay_apply, hd₁', min_top_left]
        rw [stepDelay_apply] at hsd_top; exact top_unique (hsd_top ▸ min_le_right _ _)
      · have hlt_u : u < (erlangAJumpTuple π₁ π₂ π₃ q₀ r₁ mu theta C 0 a₂₀ a₃₀ (N + 1)).2.1 :=
          hcov.2.resolve_right (by simpa [hsN] using hsd_top)
        rw [erlangAJumpTuple_succ, hsN, erlangAJumpStep_eq_of_stepDelay_ne_top hsd_top] at hlt_u
        have hd_gt : ((u - tN : ℝ≥0) : ℝ≥0∞) <
            stepDelay π₁ π₂ π₃ r₁ mu theta C (q, tN, a₁, a₂, a₃) := by
          rw [← ENNReal.coe_toNNReal hsd_top, ENNReal.coe_lt_coe]
          exact tsub_lt_iff_left htN_le |>.mpr (by simpa [add_comm] using hlt_u)
        have hd23_gt : ((u - tN : ℝ≥0) : ℝ≥0∞) <
            min (nextHitDelay π₂ a₂ (depRate mu C q)) (nextHitDelay π₃ a₃ (abRate theta C q)) :=
          hd_gt.trans_le (by rw [stepDelay_apply]; exact min_le_right _ _)
        have hsd' : stepDelay (π₁.restrict (Iic (r₁ * t))) π₂ π₃ r₁ mu theta C
            (q, tN, a₁, a₂, a₃) =
            min (nextHitDelay π₂ a₂ (depRate mu C q)) (nextHitDelay π₃ a₃ (abRate theta C q)) := by
          rw [stepDelay_apply, hd₁', min_top_left]
        by_cases htop' : stepDelay (π₁.restrict (Iic (r₁ * t))) π₂ π₃ r₁ mu theta C
            (q, tN, a₁, a₂, a₃) = ⊤
        · exact Or.inr (by rw [hN_eq, hsN]; exact htop')
        · left; rw [erlangAJumpTuple_succ, hN_eq, hsN, erlangAJumpStep_eq_of_stepDelay_ne_top htop']
          dsimp only; rw [← hsd'] at hd23_gt
          have hsub : u - tN < (stepDelay (π₁.restrict (Iic (r₁ * t))) π₂ π₃ r₁ mu theta C
              (q, tN, a₁, a₂, a₃)).toNNReal := by
            rw [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal htop']; exact hd23_gt
          rw [← stepDelay_apply]; exact (tsub_lt_iff_left htN_le).mp hsub
  rw [erlangAPath_eq_of_covers hcov', erlangAPath_apply]; dsimp only; rw [hN_eq]

/-! ### 2. Pure-death cohort process and virtual waiting time -/

/-- Pure-death cohort queue length starting from `q` with arrival rate `0`. -/
def cohortProcess (π₂ π₃ : Measure ℝ≥0) (q : ℕ) (mu theta C a₂ a₃ u : ℝ≥0) : ℕ :=
  erlangAPathCount 0 π₂ π₃ q 0 mu theta C 0 a₂ a₃ u
/-- Defining equation for `cohortProcess`. -/
theorem cohortProcess_def (π₂ π₃ : Measure ℝ≥0) (q : ℕ) (mu theta C a₂ a₃ : ℝ≥0) :
    cohortProcess π₂ π₃ q mu theta C a₂ a₃ =
      fun u ↦ erlangAPathCount 0 π₂ π₃ q 0 mu theta C 0 a₂ a₃ u := (rfl)
/-- Evaluation formula for `cohortProcess`. -/
@[simp, grind =]
theorem cohortProcess_apply (π₂ π₃ : Measure ℝ≥0) (q : ℕ) (mu theta C a₂ a₃ u : ℝ≥0) :
    cohortProcess π₂ π₃ q mu theta C a₂ a₃ u =
      erlangAPathCount 0 π₂ π₃ q 0 mu theta C 0 a₂ a₃ u := (rfl)
/-- When $r_1 = 0$, `erlangAPathCount` is independent of $\pi_1$ and $a_1$. -/
theorem cohortProcess_eq_erlangAPathCount (π₁ π₂ π₃ : Measure ℝ≥0) (q : ℕ)
    (mu theta C a₁ a₂ a₃ u : ℝ≥0) :
    cohortProcess π₂ π₃ q mu theta C a₂ a₃ u =
      erlangAPathCount π₁ π₂ π₃ q 0 mu theta C a₁ a₂ a₃ u := by
  have hind (n : ℕ) :
      let s₁ := erlangAJumpTuple π₁ π₂ π₃ q 0 mu theta C a₁ a₂ a₃ n
      let s₀ := erlangAJumpTuple 0 π₂ π₃ q 0 mu theta C 0 a₂ a₃ n
      s₁.1 = s₀.1 ∧ s₁.2.1 = s₀.2.1 ∧ s₁.2.2.2 = s₀.2.2.2 ∧
        stepDelay π₁ π₂ π₃ 0 mu theta C s₁ = stepDelay 0 π₂ π₃ 0 mu theta C s₀ := by
    induction n with
    | zero => simp [stepDelay_apply]
    | succ n ih =>
      rcases h₁ : erlangAJumpTuple π₁ π₂ π₃ q 0 mu theta C a₁ a₂ a₃ n with ⟨q₁, t₁, x₁, y₁, z₁⟩
      rcases h₀ : erlangAJumpTuple 0 π₂ π₃ q 0 mu theta C 0 a₂ a₃ n with ⟨q₀, t₀, x₀, y₀, z₀⟩
      rw [h₁, h₀] at ih; obtain ⟨rfl, rfl, h22, -⟩ := ih
      rcases Prod.mk.inj h22 with ⟨rfl, rfl⟩
      rw [erlangAJumpTuple_succ, h₁, erlangAJumpTuple_succ, h₀,
        erlangAJumpStep_apply, erlangAJumpStep_apply]
      dsimp only; rw [nextHitDelay_zero_rate π₁ x₁, nextHitDelay_zero_rate 0 x₀]
      split_ifs <;> simp [stepDelay_apply]
  have hcov : coversJumpStep π₁ π₂ π₃ q 0 mu theta C a₁ a₂ a₃ u =
      coversJumpStep 0 π₂ π₃ q 0 mu theta C 0 a₂ a₃ u := funext fun n ↦ propext (by
    have hn := hind n; have hn1 := hind (n + 1)
    simp only [coversJumpStep_iff]; rw [hn.2.1, hn1.2.1, hn.2.2.2])
  have hidx := erlangAPathIndex_congr_covers hcov
  rw [cohortProcess_apply, erlangAPathCount_apply, erlangAPathCount_apply,
    erlangAPath_apply, erlangAPath_apply, ← hidx]
  exact (hind _).1.symm

/-- Minimal jump index at which the pure-death cohort drops strictly below `cFloor`. -/
def virtualWaitPathIndex (π₂ π₃ : Measure ℝ≥0) (q cFloor : ℕ) (mu theta C a₂ a₃ : ℝ≥0) : ℕ :=
  classicalFindWait fun k ↦ (erlangAJumpTuple 0 π₂ π₃ q 0 mu theta C 0 a₂ a₃ k).1 < cFloor
/-- Pathwise virtual waiting time until the pure-death cohort drops strictly below `cFloor`. -/
def virtualWaitPath (π₂ π₃ : Measure ℝ≥0) (q cFloor : ℕ) (mu theta C a₂ a₃ : ℝ≥0) : ℝ≥0 :=
  (erlangAJumpTuple 0 π₂ π₃ q 0 mu theta C 0 a₂ a₃
    (virtualWaitPathIndex π₂ π₃ q cFloor mu theta C a₂ a₃)).2.1
/-- Defining equation for `virtualWaitPath`. -/
theorem virtualWaitPath_def (π₂ π₃ : Measure ℝ≥0) (q cFloor : ℕ) (mu theta C a₂ a₃ : ℝ≥0) :
    virtualWaitPath π₂ π₃ q cFloor mu theta C a₂ a₃ =
      (erlangAJumpTuple 0 π₂ π₃ q 0 mu theta C 0 a₂ a₃
        (virtualWaitPathIndex π₂ π₃ q cFloor mu theta C a₂ a₃)).2.1 := (rfl)
/-- Evaluation formula for `virtualWaitPath`. -/
@[simp, grind =]
theorem virtualWaitPath_apply (π₂ π₃ : Measure ℝ≥0) (q cFloor : ℕ) (mu theta C a₂ a₃ : ℝ≥0) :
    virtualWaitPath π₂ π₃ q cFloor mu theta C a₂ a₃ =
      (erlangAJumpTuple 0 π₂ π₃ q 0 mu theta C 0 a₂ a₃
        (virtualWaitPathIndex π₂ π₃ q cFloor mu theta C a₂ a₃)).2.1 := (rfl)
/-- If initially $q < c_{\mathrm{floor}}$, the virtual waiting time is $0$. -/
theorem virtualWaitPath_of_lt {π₂ π₃ : Measure ℝ≥0} {q cFloor : ℕ}
    (hq : q < cFloor) (mu theta C a₂ a₃ : ℝ≥0) :
    virtualWaitPath π₂ π₃ q cFloor mu theta C a₂ a₃ = 0 := by
  have h0 := Nat.eq_zero_of_le_zero (classicalFindWait_le
    (P := fun k ↦ (erlangAJumpTuple 0 π₂ π₃ q 0 mu theta C 0 a₂ a₃ k).1 < cFloor)
    (m := 0) (by simpa using hq))
  change virtualWaitPathIndex π₂ π₃ q cFloor mu theta C a₂ a₃ = 0 at h0
  rw [virtualWaitPath_apply, h0, erlangAJumpTuple_zero]

/-- Characterization of the pure-death clearing time: `cohortProcess u < cFloor ↔ W ≤ u`. -/
theorem cohortProcess_lt_iff_virtualWaitPath_le {π₂ : Measure ℝ≥0} (π₃ : Measure ℝ≥0)
    (hπ₂ : IsSimpleCountingMeasure π₂) {q cFloor : ℕ} (hcFloor : 1 ≤ cFloor)
    {mu theta C : ℝ≥0} (hmu : 0 < mu) (hC : 1 ≤ C) (a₂ a₃ u : ℝ≥0) :
    cohortProcess π₂ π₃ q mu theta C a₂ a₃ u < cFloor ↔
      virtualWaitPath π₂ π₃ q cFloor mu theta C a₂ a₃ ≤ u := by
  let s := erlangAJumpTuple 0 π₂ π₃ q 0 mu theta C 0 a₂ a₃
  have hstep_dec (m : ℕ) (hm : 1 ≤ (s m).1) :
      stepDelay 0 π₂ π₃ 0 mu theta C (s m) ≠ ⊤ ∧ (s (m + 1)).1 < (s m).1 := by
    rcases hsm : s m with ⟨qm, tm, a₁m, a₂m, a₃m⟩; rw [hsm] at hm
    have hd₂ : nextHitDelay π₂ a₂m (depRate mu C qm) ≠ ⊤ :=
      (hπ₂.nextHitDelay_eq_top_iff a₂m _).not.mpr (depRate_pos hmu hC hm).ne'
    have hsd : stepDelay 0 π₂ π₃ 0 mu theta C (qm, tm, a₁m, a₂m, a₃m) ≠ ⊤ := by
      rw [stepDelay_apply]
      exact fun htop ↦ hd₂ (top_unique (htop ▸ ((min_le_right _ _).trans (min_le_left _ _))))
    refine ⟨hsd, ?_⟩
    rw [show s (m + 1) = erlangAJumpStep 0 π₂ π₃ 0 mu theta C (s m) from
      erlangAJumpTuple_succ _ _ _ _ _ _ _ _ _ _ _ m, hsm,
      erlangAJumpStep_eq_of_stepDelay_ne_top hsd]; dsimp only
    set d₂ := nextHitDelay π₂ a₂m (depRate mu C qm)
    set d₃ := nextHitDelay π₃ a₃m (abRate theta C qm)
    set d := min (nextHitDelay 0 a₁m 0) (min d₂ d₃)
    have h1 : nextHitDelay 0 a₁m 0 ≠ d := fun hEq ↦ hsd (by
      rw [stepDelay_apply]; exact hEq.symm.trans (nextHitDelay_zero_rate 0 a₁m))
    have hd_eq : d = min d₂ d₃ := by dsimp [d]; rw [nextHitDelay_zero_rate, min_top_left]
    rw [ite_eq_right_iff.mpr fun heq ↦ False.elim (h1 heq)]
    rcases min_choice d₂ d₃ with h2 | h3
    · have hd2 : d₂ = d := (hd_eq.trans h2).symm; simp only [hd2, ↓reduceIte]; omega
    · have hd3 : d₃ = d := (hd_eq.trans h3).symm; simp only [hd3, ↓reduceIte]; omega
  have hbound_dec (B : ℕ) (hge : ∀ k, B ≤ (s k).1) (hB : 1 ≤ B) : False := by
    have hdec (k : ℕ) : (s k).1 ≤ q - k := by
      induction k with
      | zero => simp [s]
      | succ k ih => have := (hstep_dec k (hB.trans (hge k))).2; omega
    have := hge q; have := hdec q; omega
  have hex_lt : ∃ k, (s k).1 < cFloor := by
    by_contra! hge; exact hbound_dec cFloor hge hcFloor
  have hex_stop : ∃ k, stepDelay 0 π₂ π₃ 0 mu theta C (s k) = ⊤ := by
    have hex0 : ∃ k, (s k).1 = 0 := by
      by_contra! hne; exact hbound_dec 1 (fun k ↦ Nat.pos_of_ne_zero (hne k)) le_rfl
    obtain ⟨k, hk⟩ := hex0; refine ⟨k, ?_⟩
    rcases hsk : s k with ⟨qk, tk, a₁k, a₂k, a₃k⟩
    rw [hsk] at hk; dsimp only at hk; subst hk; simp [stepDelay_apply]
  have hcov_ex := exists_coversJumpStep_of_stopped_or_gt (Or.inl hex_stop)
    (π₁ := 0) (π₂ := π₂) (π₃ := π₃) (q₀ := q) (r₁ := 0) (mu := mu) (theta := theta)
    (C := C) (a₁₀ := 0) (a₂₀ := a₂) (a₃₀ := a₃) (t := u)
  set K := virtualWaitPathIndex π₂ π₃ q cFloor mu theta C a₂ a₃
  set N := erlangAPathIndex 0 π₂ π₃ q 0 mu theta C 0 a₂ a₃ u
  have hK_lt : (s K).1 < cFloor := classicalFindWait_spec hex_lt
  have hN_cov := (coversJumpStep_iff 0 π₂ π₃ q 0 mu theta C 0 a₂ a₃ u N).mp
    (erlangAPathIndex_covers hcov_ex)
  have hq_anti := erlangAJumpTuple_queue_antitone_of_rate_zero 0 π₂ π₃ q mu theta C 0 a₂ a₃
  have ht_mono := erlangAJumpTuple_time_mono 0 π₂ π₃ q 0 mu theta C 0 a₂ a₃
  rw [cohortProcess_apply, erlangAPathCount_apply, erlangAPath_apply, virtualWaitPath_apply]
  dsimp only; change (s N).1 < cFloor ↔ (s K).2.1 ≤ u; constructor
  · intro hNu; by_contra! huK
    have hNK : N < K := by by_contra! hKN; exact huK.not_ge ((ht_mono hKN).trans hN_cov.1)
    exact (classicalFindWait_lt (P := fun k ↦ (s k).1 < cFloor) hNK) hNu
  · intro hKu
    have hKN : K ≤ N := by
      by_contra! hNK
      have hge_K : cFloor ≤ (s N).1 :=
        Nat.not_lt.mp (classicalFindWait_lt (P := fun k ↦ (s k).1 < cFloor) hNK)
      exact (hstep_dec N (hcFloor.trans hge_K)).1
        (hN_cov.2.resolve_left (not_lt_of_ge ((ht_mono hNK).trans hKu)))
    exact (hq_anti hKN).trans_lt hK_lt

/-- Joint measurability of `virtualWaitPath` when all arguments vary measurably and each
point measure is locally finite. -/
theorem measurable_virtualWaitPath_of_isLocallyFinite {Ω : Type*} [MeasurableSpace Ω]
    {μ₂ μ₃ : Ω → Measure ℝ≥0} (hμ₂ : Measurable μ₂) (hμ₃ : Measurable μ₃)
    (hlf₂ : ∀ ω, IsLocallyFiniteMeasure (μ₂ ω)) (hlf₃ : ∀ ω, IsLocallyFiniteMeasure (μ₃ ω))
    {q cFloor : Ω → ℕ} {mu theta C a₂ a₃ : Ω → ℝ≥0}
    (hq : Measurable q) (hcFloor : Measurable cFloor) (hmu : Measurable mu)
    (htheta : Measurable theta) (hC : Measurable C) (ha₂ : Measurable a₂) (ha₃ : Measurable a₃) :
    Measurable fun ω ↦ virtualWaitPath (μ₂ ω) (μ₃ ω) (q ω) (cFloor ω) (mu ω)
      (theta ω) (C ω) (a₂ ω) (a₃ ω) := by
  have hs (k : ℕ) := measurable_erlangAJumpTuple_of_isLocallyFinite (μ₁ := fun _ ↦ 0)
    (r₁ := fun _ ↦ 0) (a₁₀ := fun _ ↦ 0) measurable_const hμ₂ hμ₃ (fun _ ↦ by infer_instance)
    hlf₂ hlf₃ hq measurable_const hmu htheta hC measurable_const ha₂ ha₃ k
  have heq : (fun ω ↦ virtualWaitPath (μ₂ ω) (μ₃ ω) (q ω) (cFloor ω) (mu ω)
      (theta ω) (C ω) (a₂ ω) (a₃ ω)) = fun ω ↦
        (erlangAJumpTuple 0 (μ₂ ω) (μ₃ ω) (q ω) 0 (mu ω) (theta ω) (C ω) 0 (a₂ ω) (a₃ ω)
          (classicalFindWait fun k ↦
            (erlangAJumpTuple 0 (μ₂ ω) (μ₃ ω) (q ω) 0 (mu ω) (theta ω) (C ω) 0
              (a₂ ω) (a₃ ω) k).1 < cFloor ω)).2.1 := by funext ω; rfl
  rw [heq]
  exact measurable_apply_nat (fun k ↦ measurable_fst.comp (measurable_snd.comp (hs k)))
    (measurable_classicalFindWait fun k ↦ measurableSet_lt (measurable_fst.comp (hs k)) hcFloor)

/-- Measurable locally-finite projection of a measure on $\mathbb{R}_{\ge 0}$, returning $\pi$
when $\forall n \in \mathbb{N},\, \pi([0, n]) < \infty$ and $0$ otherwise. -/
def cleanLocallyFinite (π : Measure ℝ≥0) : Measure ℝ≥0 := by
  classical exact if ∀ n : ℕ, π (Iic (n : ℝ≥0)) < ∞ then π else 0

/-- Defining equation for `cleanLocallyFinite`. -/
theorem cleanLocallyFinite_def : cleanLocallyFinite = fun π : Measure ℝ≥0 ↦
    @ite _ (∀ n : ℕ, π (Iic (n : ℝ≥0)) < ∞) (Classical.propDecidable _) π 0 := (rfl)

/-- Every locally finite measure on $\mathbb{R}_{\ge 0}$ is fixed by `cleanLocallyFinite`. -/
@[simp]
theorem cleanLocallyFinite_eq_self (π : Measure ℝ≥0) [IsLocallyFiniteMeasure π] :
    cleanLocallyFinite π = π := by
  classical
  rw [cleanLocallyFinite]
  exact ite_eq_left_iff.mpr fun h ↦ absurd (fun _ ↦ MeasureTheory.measure_Iic_lt_top) h

/-- Every `IsSimpleCountingMeasure` is fixed by `cleanLocallyFinite`. -/
theorem IsSimpleCountingMeasure.cleanLocallyFinite_eq {π : Measure ℝ≥0}
    (hπ : IsSimpleCountingMeasure π) : cleanLocallyFinite π = π := by
  have := hπ.isLocallyFiniteMeasure; exact cleanLocallyFinite_eq_self π

/-- `cleanLocallyFinite π` is unconditionally locally finite for every measure `π`. -/
instance isLocallyFiniteMeasure_cleanLocallyFinite (π : Measure ℝ≥0) :
    IsLocallyFiniteMeasure (cleanLocallyFinite π) := by
  rw [cleanLocallyFinite]; split_ifs with h
  · exact ⟨fun x ↦ ⟨Iic ((⌊x⌋₊ + 1 : ℕ) : ℝ≥0),
      Iic_mem_nhds (by exact_mod_cast Nat.lt_floor_add_one x), h (⌊x⌋₊ + 1)⟩⟩
  · infer_instance

/-- `cleanLocallyFinite` is measurable on `Measure ℝ≥0`. -/
theorem measurable_cleanLocallyFinite : Measurable cleanLocallyFinite := by
  classical
  have hset : MeasurableSet {π : Measure ℝ≥0 | ∀ n : ℕ, π (Iic (n : ℝ≥0)) < ∞} := by
    rw [show {π : Measure ℝ≥0 | ∀ n : ℕ, π (Iic (n : ℝ≥0)) < ∞} =
        ⋂ n : ℕ, (fun π : Measure ℝ≥0 ↦ π (Iic (n : ℝ≥0))) ⁻¹' Iio ⊤ from by ext π; simp]
    exact MeasurableSet.iInter fun _ ↦ (Measure.measurable_coe measurableSet_Iic) measurableSet_Iio
  exact Measurable.ite hset measurable_id measurable_const

end Papers.arxiv_2308_04684
