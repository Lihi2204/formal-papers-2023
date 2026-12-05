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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Basic
public import TauCeti.MeasureTheory.Measure.IntegerValued.Basic
public import TauCeti.Probability.PointProcess.OccurrenceTime.Gap
public import TauCeti.Probability.PointProcess.OccurrenceTime.Stopping

import Mathlib.Topology.Algebra.Order.Floor
import TauCeti.MeasureTheory.Measure.Interval
import TauCeti.MeasureTheory.Measure.Typeclasses.Finite

/-!
# Pathwise Erlang-A Jump-by-Jump Trajectory and Operational Clocks

Constructs, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), the pathwise
jump-by-jump solution to the Mandelbaum–Massey–Reiman time-changed Poisson integral equation
`\eqref{queue_length}` for `arXiv:2308.04684v1` ($M(t)/M/c+M$ queue), establishing non-explosion,
conservation with arbitrary clock offsets, and the operational-clock integral equations.

## Main declarations

- `Papers.arxiv_2308_04684.depRate`, `abRate`, `IsSimpleCountingMeasure`
- `Papers.arxiv_2308_04684.erlangAJumpStep`, `erlangAJumpTuple`, `erlangAPath`, `erlangAPathCount`
- `Papers.arxiv_2308_04684.erlangAPath_poisson_eq_nat_offset`, `erlangAPath_poisson_eq`
- `Papers.arxiv_2308_04684.erlangAPathClock₂_eq_add_integral`,
  `Papers.arxiv_2308_04684.erlangAPathClock₃_eq_add_integral`

## Source correspondence

- Time-changed Poisson queue-length equation (`mainArxiv0809.tex:155-173`)

## Formalization Notes

None.
-/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Papers.arxiv_2308_04684

/-! ### 1. Service and abandonment rate functions -/

/-- Total service departure rate $\mu (q \wedge C)$ when $q$ customers are in the system. -/
def depRate (mu C : ℝ≥0) (q : ℕ) : ℝ≥0 := mu * min (q : ℝ≥0) C
/-- Defining equation for `depRate`. -/
theorem depRate_def (mu C : ℝ≥0) : depRate mu C = fun q : ℕ ↦ mu * min (q : ℝ≥0) C := (rfl)
/-- Evaluation formula for `depRate`. -/
@[simp, grind =]
theorem depRate_apply (mu C : ℝ≥0) (q : ℕ) : depRate mu C q = mu * min (q : ℝ≥0) C := (rfl)
/-- Service departure rate vanishes when the queue is empty. -/
theorem depRate_zero (mu C : ℝ≥0) : depRate mu C 0 = 0 := by simp
/-- Service departure rate is monotone in the queue size. -/
theorem depRate_mono (mu C : ℝ≥0) : Monotone (depRate mu C) := fun _ _ h ↦ by
  rw [depRate_apply, depRate_apply]; gcongr
/-- Service departure rate is positive when $\mu > 0$, $C \ge 1$, and $q \ge 1$. -/
theorem depRate_pos {mu C : ℝ≥0} (hmu : 0 < mu) (hC : 1 ≤ C) {q : ℕ} (hq : 1 ≤ q) :
    0 < depRate mu C q :=
  mul_pos hmu (lt_min (by exact_mod_cast hq) (zero_lt_one.trans_le hC))

/-- Total abandonment rate $\theta (q - C)^+$ when $q$ customers are in the system. -/
def abRate (theta C : ℝ≥0) (q : ℕ) : ℝ≥0 := theta * ((q : ℝ≥0) - C)
/-- Defining equation for `abRate`. -/
theorem abRate_def (theta C : ℝ≥0) : abRate theta C = fun q : ℕ ↦ theta * ((q : ℝ≥0) - C) := (rfl)
/-- Evaluation formula for `abRate`. -/
@[simp, grind =]
theorem abRate_apply (theta C : ℝ≥0) (q : ℕ) :
    abRate theta C q = theta * ((q : ℝ≥0) - C) := (rfl)
/-- Abandonment rate vanishes when the queue is empty. -/
theorem abRate_zero (theta C : ℝ≥0) : abRate theta C 0 = 0 := by simp
/-- Abandonment rate vanishes whenever $(q : \mathbb{R}_{\ge 0}) \le C$. -/
theorem abRate_eq_zero_of_le (theta : ℝ≥0) {C : ℝ≥0} {q : ℕ} (hq : (q : ℝ≥0) ≤ C) :
    abRate theta C q = 0 := by simp [tsub_eq_zero_of_le hq]
/-- Abandonment rate is monotone in the queue size. -/
theorem abRate_mono (theta C : ℝ≥0) : Monotone (abRate theta C) := fun _ _ h ↦ by
  rw [abRate_apply, abRate_apply]; gcongr

/-! ### 2. Simple locally finite counting measures on `ℝ≥0` -/

/-- A counting measure on $\mathbb{R}_{\ge 0}$ that is locally finite, integer-valued, has no
atom at $0$, has unit-bounded atoms, and has infinitely many finite occurrence times. -/
def IsSimpleCountingMeasure (π : Measure ℝ≥0) : Prop :=
  IsLocallyFiniteMeasure π ∧ π.IsIntegerValued ∧ π {0} = 0 ∧
    (∀ x : ℝ≥0, π {x} ≤ 1) ∧ (∀ n : ℕ, π.occurrenceTime n < ∞)
/-- Defining equivalence for `IsSimpleCountingMeasure`. -/
theorem isSimpleCountingMeasure_iff (π : Measure ℝ≥0) :
    IsSimpleCountingMeasure π ↔ IsLocallyFiniteMeasure π ∧ π.IsIntegerValued ∧ π {0} = 0 ∧
      (∀ x : ℝ≥0, π {x} ≤ 1) ∧ (∀ n : ℕ, π.occurrenceTime n < ∞) := Iff.rfl
/-- A simple counting measure is locally finite. -/
theorem IsSimpleCountingMeasure.isLocallyFiniteMeasure {π : Measure ℝ≥0}
    (hπ : IsSimpleCountingMeasure π) : IsLocallyFiniteMeasure π := hπ.1
/-- A simple counting measure is integer-valued. -/
theorem IsSimpleCountingMeasure.isIntegerValued {π : Measure ℝ≥0}
    (hπ : IsSimpleCountingMeasure π) : π.IsIntegerValued := hπ.2.1
/-- A simple counting measure assigns zero mass to $\{0\}$. -/
theorem IsSimpleCountingMeasure.apply_singleton_zero {π : Measure ℝ≥0}
    (hπ : IsSimpleCountingMeasure π) : π {0} = 0 := hπ.2.2.1
/-- Every atom of a simple counting measure has mass at most $1$. -/
theorem IsSimpleCountingMeasure.apply_singleton_le_one {π : Measure ℝ≥0}
    (hπ : IsSimpleCountingMeasure π) (x : ℝ≥0) : π {x} ≤ 1 := hπ.2.2.2.1 x
/-- Every occurrence time of a simple counting measure is finite. -/
theorem IsSimpleCountingMeasure.occurrenceTime_lt_top {π : Measure ℝ≥0}
    (hπ : IsSimpleCountingMeasure π) (n : ℕ) : π.occurrenceTime n < ∞ := hπ.2.2.2.2 n
/-- Cumulative mass of a simple counting measure on $[0, x]$ is finite. -/
theorem IsSimpleCountingMeasure.measure_Iic_lt_top {π : Measure ℝ≥0}
    (hπ : IsSimpleCountingMeasure π) (x : ℝ≥0) : π (Iic x) < ∞ :=
  have := hπ.isLocallyFiniteMeasure; MeasureTheory.measure_Iic_lt_top
/-- Casting the floored cumulative count on $[0, x]$ recovers $\pi([0, x])$. -/
theorem IsSimpleCountingMeasure.natCast_floor_toNNReal_Iic {π : Measure ℝ≥0}
    (hπ : IsSimpleCountingMeasure π) (x : ℝ≥0) : (⌊(π (Iic x)).toNNReal⌋₊ : ℝ≥0∞) = π (Iic x) := by
  obtain ⟨m, hm⟩ := hπ.isIntegerValued.exists_eq_natCast measurableSet_Iic
    (hπ.measure_Iic_lt_top x)
  rw [hm]; simp
/-- For a simple counting measure, $\pi((0, x]) = \pi([0, x])$. -/
theorem IsSimpleCountingMeasure.measure_Ioc_zero_eq_Iic {π : Measure ℝ≥0}
    (hπ : IsSimpleCountingMeasure π) (x : ℝ≥0) : π (Ioc 0 x) = π (Iic x) := by
  rw [show Ioc (0 : ℝ≥0) x = Iic x \ {0} from by ext y; simp [pos_iff_ne_zero, and_comm],
    measure_sdiff_null hπ.apply_singleton_zero]
/-- **Occurrence-counting step lemma** for a simple counting measure. -/
theorem IsSimpleCountingMeasure.count_Iic_step {π : Measure ℝ≥0}
    (hπ : IsSimpleCountingMeasure π) {a b : ℝ≥0} (hab : a ≤ b) :
    let k := ⌊(π (Iic a)).toNNReal⌋₊; let τ := π.occurrenceTime k
    a < τ.toNNReal ∧ (b < τ.toNNReal → π (Iic b) = π (Iic a) ∧
      (π (Iic b)).toNNReal = (π (Iic a)).toNNReal) ∧
      (b = τ.toNNReal → ⌊(π (Iic b)).toNNReal⌋₊ = k + 1) := by
  have := hπ.isLocallyFiniteMeasure; intro k τ
  have hτ_coe : (τ.toNNReal : ℝ≥0∞) = τ := ENNReal.coe_toNNReal (hπ.occurrenceTime_lt_top k).ne
  have hlt_c : ∀ x : ℝ≥0, x < τ.toNNReal → π (Iic x) ≤ (k : ℝ≥0∞) := fun x hx ↦ by
    have h1 : π (Iic x) < (k + 1 : ℝ≥0∞) := by
      rw [← not_le, ← Measure.occurrenceTime_le_iff]
      exact not_le_of_gt (show (x : ℝ≥0∞) < τ by rw [← hτ_coe, ENNReal.coe_lt_coe]; exact hx)
    rw [← hπ.natCast_floor_toNNReal_Iic x] at h1 ⊢
    exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast h1 : ⌊(π (Iic x)).toNNReal⌋₊ < k + 1)
  have ha_lt : a < τ.toNNReal := by
    rw [← ENNReal.coe_lt_coe, hτ_coe, ← not_le, Measure.occurrenceTime_le_iff,
      ← hπ.natCast_floor_toNNReal_Iic a]
    exact_mod_cast Nat.not_succ_le_self k
  refine ⟨ha_lt, fun hb ↦ ?_, ?_⟩
  · have heq := le_antisymm ((hlt_c b hb).trans (hπ.natCast_floor_toNNReal_Iic a).le)
      (measure_mono (Iic_subset_Iic.mpr hab))
    exact ⟨heq, congrArg ENNReal.toNNReal heq⟩
  · rintro rfl; set t := τ.toNNReal
    have hge : (k + 1 : ℝ≥0∞) ≤ π (Iic t) := by
      rw [← Measure.occurrenceTime_le_iff]; exact hτ_coe.symm.le
    obtain ⟨s, hs_mono, hs_mem, hs_lim⟩ :=
      exists_seq_strictMono_tendsto' (lt_of_le_of_lt bot_le ha_lt)
    have hU : (⋃ n : ℕ, Iic (s n)) = Iio t := by
      ext x; simp only [mem_iUnion, mem_Iic, mem_Iio]
      exact ⟨fun ⟨n, hn⟩ ↦ hn.trans_lt (hs_mem n).2,
        fun hx ↦ let ⟨n, hn⟩ := (hs_lim.eventually (eventually_gt_nhds hx)).exists; ⟨n, hn.le⟩⟩
    have hlim := tendsto_measure_iUnion_atTop (μ := π)
      (fun _ _ hmn ↦ Iic_subset_Iic.mpr (hs_mono.monotone hmn))
    have hIio : π (Iio t) ≤ k := le_of_tendsto (hU ▸ hlim)
      (Eventually.of_forall fun n ↦ hlt_c (s n) (hs_mem n).2)
    have hle : π (Iic t) ≤ (k : ℝ≥0∞) + 1 :=
      (measure_mono fun x (hx : x ∈ Iic t) ↦ (mem_Iic.mp hx).lt_or_eq).trans
        ((measure_union_le _ _).trans (add_le_add hIio (hπ.apply_singleton_le_one t)))
    have hEq_Iic : π (Iic t) = ((k + 1 : ℕ) : ℝ≥0∞) :=
      le_antisymm (by simpa using hle) (by simpa using hge)
    rw [hEq_Iic, ENNReal.toNNReal_natCast, Nat.floor_natCast]

/-! ### 3. Jump-by-jump recursion, conservation, and non-explosion -/

/-- Remaining time until the next point of $\pi$ after clock $a$, running at rate `rate`. -/
def nextHitDelay (π : Measure ℝ≥0) (a rate : ℝ≥0) : ℝ≥0∞ :=
  if rate = 0 then ⊤ else let τ := π.occurrenceTime ⌊(π (Iic a)).toNNReal⌋₊
    if τ = ⊤ then ⊤ else (((τ.toNNReal - a) / rate : ℝ≥0) : ℝ≥0∞)
/-- Defining equation for `nextHitDelay`. -/
theorem nextHitDelay_def : nextHitDelay = fun (π : Measure ℝ≥0) (a rate : ℝ≥0) ↦
    if rate = 0 then ⊤ else let τ := π.occurrenceTime ⌊(π (Iic a)).toNNReal⌋₊
      if τ = ⊤ then ⊤ else (((τ.toNNReal - a) / rate : ℝ≥0) : ℝ≥0∞) := (rfl)
/-- Evaluation formula for `nextHitDelay`. -/
@[simp, grind =]
theorem nextHitDelay_apply (π : Measure ℝ≥0) (a rate : ℝ≥0) : nextHitDelay π a rate =
    if rate = 0 then ⊤ else let τ := π.occurrenceTime ⌊(π (Iic a)).toNNReal⌋₊
      if τ = ⊤ then ⊤ else (((τ.toNNReal - a) / rate : ℝ≥0) : ℝ≥0∞) := (rfl)
/-- When a clock runs at rate $0$, its next hit delay is $\infty$. -/
theorem nextHitDelay_zero_rate (π : Measure ℝ≥0) (a : ℝ≥0) : nextHitDelay π a 0 = ⊤ := by simp
/-- For a simple counting measure, the next hit delay is $\infty$ iff the rate is $0$. -/
theorem IsSimpleCountingMeasure.nextHitDelay_eq_top_iff {π : Measure ℝ≥0}
    (hπ : IsSimpleCountingMeasure π) (a rate : ℝ≥0) : nextHitDelay π a rate = ⊤ ↔ rate = 0 := by
  rw [nextHitDelay_apply]; by_cases hr : rate = 0
  · simp [hr]
  · simp only [hr, (hπ.occurrenceTime_lt_top _).ne, ↓reduceIte, iff_false]; exact ENNReal.coe_ne_top
/-- For a simple counting measure, the next hit delay is strictly positive. -/
theorem IsSimpleCountingMeasure.nextHitDelay_pos {π : Measure ℝ≥0}
    (hπ : IsSimpleCountingMeasure π) (a rate : ℝ≥0) : 0 < nextHitDelay π a rate := by
  rw [nextHitDelay_apply]; by_cases hr : rate = 0
  · simp [hr]
  · simp only [hr, (hπ.occurrenceTime_lt_top _).ne, ↓reduceIte]
    exact ENNReal.coe_pos.mpr
      (div_pos (tsub_pos_of_lt (hπ.count_Iic_step le_rfl).1) (pos_iff_ne_zero.mpr hr))
/-- Advancing a clock by $\delta \le \mathrm{nextHitDelay}(\pi, a, r)$ updates the floored
cumulative count by $1$ iff $\delta = \mathrm{nextHitDelay}(\pi, a, r)$. -/
theorem IsSimpleCountingMeasure.floor_count_advance {π : Measure ℝ≥0}
    (hπ : IsSimpleCountingMeasure π) (a rate δ : ℝ≥0) (hδ : (δ : ℝ≥0∞) ≤ nextHitDelay π a rate) :
    ⌊(π (Iic (a + rate * δ))).toNNReal⌋₊ =
      ⌊(π (Iic a)).toNNReal⌋₊ + (if (δ : ℝ≥0∞) = nextHitDelay π a rate then 1 else 0) := by
  by_cases hr : rate = 0
  · simp [hr]
  · have hτ_ne : π.occurrenceTime ⌊(π (Iic a)).toNNReal⌋₊ ≠ ⊤ := (hπ.occurrenceTime_lt_top _).ne
    have hdelay : nextHitDelay π a rate =
        ((((π.occurrenceTime ⌊(π (Iic a)).toNNReal⌋₊).toNNReal - a) / rate : ℝ≥0) : ℝ≥0∞) := by
      simp [hr, hτ_ne]
    rw [hdelay] at hδ ⊢; rw [ENNReal.coe_le_coe] at hδ
    have hstep := hπ.count_Iic_step (a := a) (b := a + rate * δ) le_self_add
    rcases eq_or_lt_of_le hδ with hEq | hLt
    · rw [ite_eq_left_iff.mpr fun hne ↦ absurd (by exact_mod_cast hEq) hne,
        hstep.2.2 (by rw [hEq, mul_div_cancel₀ _ hr, add_tsub_cancel_of_le hstep.1.le])]
    · have hlt_b := (add_lt_add_right (mul_comm rate δ ▸
          (lt_div_iff₀ (pos_iff_ne_zero.mpr hr)).mp hLt) a).trans_eq
        (add_tsub_cancel_of_le hstep.1.le)
      have hne : ¬ ((δ : ℝ≥0∞) =
          ((((π.occurrenceTime ⌊(π (Iic a)).toNNReal⌋₊).toNNReal - a) / rate : ℝ≥0) : ℝ≥0∞)) :=
        fun heq ↦ hLt.ne (by exact_mod_cast heq)
      simp only [hne, ↓reduceIte, add_zero]; rw [(hstep.2.1 hlt_b).2]

/-- Minimum delay to the next jump among arrival, departure, and abandonment clocks. -/
def stepDelay (π₁ π₂ π₃ : Measure ℝ≥0) (r₁ mu theta C : ℝ≥0)
    (s : ℕ × ℝ≥0 × ℝ≥0 × ℝ≥0 × ℝ≥0) : ℝ≥0∞ :=
  let (q, _, a₁, a₂, a₃) := s; min (nextHitDelay π₁ a₁ r₁)
    (min (nextHitDelay π₂ a₂ (depRate mu C q)) (nextHitDelay π₃ a₃ (abRate theta C q)))
/-- Defining equation for `stepDelay`. -/
theorem stepDelay_def (π₁ π₂ π₃ : Measure ℝ≥0) (r₁ mu theta C : ℝ≥0) :
    stepDelay π₁ π₂ π₃ r₁ mu theta C = fun (q, _, a₁, a₂, a₃) ↦ min (nextHitDelay π₁ a₁ r₁)
      (min (nextHitDelay π₂ a₂ (depRate mu C q)) (nextHitDelay π₃ a₃ (abRate theta C q))) := (rfl)
/-- Evaluation formula for `stepDelay`. -/
@[simp, grind =]
theorem stepDelay_apply (π₁ π₂ π₃ : Measure ℝ≥0) (r₁ mu theta C : ℝ≥0)
    (q : ℕ) (t a₁ a₂ a₃ : ℝ≥0) :
    stepDelay π₁ π₂ π₃ r₁ mu theta C (q, t, a₁, a₂, a₃) = min (nextHitDelay π₁ a₁ r₁)
      (min (nextHitDelay π₂ a₂ (depRate mu C q)) (nextHitDelay π₃ a₃ (abRate theta C q))) := (rfl)

/-- Single jump-step transition on `(q, t, a₁, a₂, a₃)`. -/
def erlangAJumpStep (π₁ π₂ π₃ : Measure ℝ≥0) (r₁ mu theta C : ℝ≥0)
    (s : ℕ × ℝ≥0 × ℝ≥0 × ℝ≥0 × ℝ≥0) : ℕ × ℝ≥0 × ℝ≥0 × ℝ≥0 × ℝ≥0 :=
  let (q, t, a₁, a₂, a₃) := s; let d₁ := nextHitDelay π₁ a₁ r₁
  let d₂ := nextHitDelay π₂ a₂ (depRate mu C q); let d₃ := nextHitDelay π₃ a₃ (abRate theta C q)
  let d := min d₁ (min d₂ d₃)
  if d = ⊤ then s else
    (q + (if d₁ = d then 1 else 0) - (if d₂ = d then 1 else 0) - (if d₃ = d then 1 else 0),
      t + d.toNNReal, a₁ + r₁ * d.toNNReal,
      a₂ + depRate mu C q * d.toNNReal, a₃ + abRate theta C q * d.toNNReal)
/-- Defining equation for `erlangAJumpStep`. -/
theorem erlangAJumpStep_def (π₁ π₂ π₃ : Measure ℝ≥0) (r₁ mu theta C : ℝ≥0) :
    erlangAJumpStep π₁ π₂ π₃ r₁ mu theta C = fun (q, t, a₁, a₂, a₃) ↦
      let d₁ := nextHitDelay π₁ a₁ r₁; let d₂ := nextHitDelay π₂ a₂ (depRate mu C q)
      let d₃ := nextHitDelay π₃ a₃ (abRate theta C q); let d := min d₁ (min d₂ d₃)
      if d = ⊤ then (q, t, a₁, a₂, a₃) else
        (q + (if d₁ = d then 1 else 0) - (if d₂ = d then 1 else 0) - (if d₃ = d then 1 else 0),
          t + d.toNNReal, a₁ + r₁ * d.toNNReal,
          a₂ + depRate mu C q * d.toNNReal, a₃ + abRate theta C q * d.toNNReal) := (rfl)
/-- Evaluation formula for `erlangAJumpStep`. -/
theorem erlangAJumpStep_apply (π₁ π₂ π₃ : Measure ℝ≥0) (r₁ mu theta C : ℝ≥0)
    (q : ℕ) (t a₁ a₂ a₃ : ℝ≥0) :
    erlangAJumpStep π₁ π₂ π₃ r₁ mu theta C (q, t, a₁, a₂, a₃) =
      let d₁ := nextHitDelay π₁ a₁ r₁; let d₂ := nextHitDelay π₂ a₂ (depRate mu C q)
      let d₃ := nextHitDelay π₃ a₃ (abRate theta C q); let d := min d₁ (min d₂ d₃)
      if d = ⊤ then (q, t, a₁, a₂, a₃) else
        (q + (if d₁ = d then 1 else 0) - (if d₂ = d then 1 else 0) - (if d₃ = d then 1 else 0),
          t + d.toNNReal, a₁ + r₁ * d.toNNReal,
          a₂ + depRate mu C q * d.toNNReal, a₃ + abRate theta C q * d.toNNReal) := (rfl)

/-- The `n`-th jump tuple `(q_n, t_n, a₁_n, a₂_n, a₃_n)` from `(q₀, 0, a₁₀, a₂₀, a₃₀)`. -/
def erlangAJumpTuple (π₁ π₂ π₃ : Measure ℝ≥0) (q₀ : ℕ) (r₁ mu theta C a₁₀ a₂₀ a₃₀ : ℝ≥0)
    (n : ℕ) : ℕ × ℝ≥0 × ℝ≥0 × ℝ≥0 × ℝ≥0 :=
  (erlangAJumpStep π₁ π₂ π₃ r₁ mu theta C)^[n] (q₀, 0, a₁₀, a₂₀, a₃₀)
/-- Defining equation for `erlangAJumpTuple`. -/
theorem erlangAJumpTuple_def (π₁ π₂ π₃ : Measure ℝ≥0) (q₀ : ℕ) (r₁ mu theta C a₁₀ a₂₀ a₃₀ : ℝ≥0) :
    erlangAJumpTuple π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ =
      fun n ↦ (erlangAJumpStep π₁ π₂ π₃ r₁ mu theta C)^[n] (q₀, 0, a₁₀, a₂₀, a₃₀) := (rfl)
/-- Initial jump tuple at step $n = 0$. -/
@[simp, grind =]
theorem erlangAJumpTuple_zero (π₁ π₂ π₃ : Measure ℝ≥0) (q₀ : ℕ) (r₁ mu theta C a₁₀ a₂₀ a₃₀ : ℝ≥0) :
    erlangAJumpTuple π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ 0 = (q₀, 0, a₁₀, a₂₀, a₃₀) := (rfl)
/-- Successor jump tuple at step $n + 1$. -/
theorem erlangAJumpTuple_succ (π₁ π₂ π₃ : Measure ℝ≥0) (q₀ : ℕ)
    (r₁ mu theta C a₁₀ a₂₀ a₃₀ : ℝ≥0) (n : ℕ) :
    erlangAJumpTuple π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ (n + 1) = erlangAJumpStep π₁ π₂ π₃ r₁
      mu theta C (erlangAJumpTuple π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ n) :=
  Function.iterate_succ_apply' _ _ _

/-- If `stepDelay s = ⊤`, then `erlangAJumpStep` fixes `s`. -/
theorem erlangAJumpStep_eq_self_of_stepDelay_eq_top {π₁ π₂ π₃ : Measure ℝ≥0}
    {r₁ mu theta C : ℝ≥0} {s : ℕ × ℝ≥0 × ℝ≥0 × ℝ≥0 × ℝ≥0}
    (hs : stepDelay π₁ π₂ π₃ r₁ mu theta C s = ⊤) :
    erlangAJumpStep π₁ π₂ π₃ r₁ mu theta C s = s := by
  rcases s with ⟨q, t, a₁, a₂, a₃⟩; rw [stepDelay_apply] at hs
  rw [erlangAJumpStep_apply]; dsimp only; simp only [hs, ↓reduceIte]
/-- Expanded formula for `erlangAJumpStep` when `stepDelay s ≠ ⊤`. -/
theorem erlangAJumpStep_eq_of_stepDelay_ne_top {π₁ π₂ π₃ : Measure ℝ≥0}
    {r₁ mu theta C : ℝ≥0} {q : ℕ} {t a₁ a₂ a₃ : ℝ≥0}
    (hd : stepDelay π₁ π₂ π₃ r₁ mu theta C (q, t, a₁, a₂, a₃) ≠ ⊤) :
    let d₁ := nextHitDelay π₁ a₁ r₁; let d₂ := nextHitDelay π₂ a₂ (depRate mu C q)
    let d₃ := nextHitDelay π₃ a₃ (abRate theta C q); let d := min d₁ (min d₂ d₃)
    erlangAJumpStep π₁ π₂ π₃ r₁ mu theta C (q, t, a₁, a₂, a₃) =
      (q + (if d₁ = d then 1 else 0) - (if d₂ = d then 1 else 0) - (if d₃ = d then 1 else 0),
        t + d.toNNReal, a₁ + r₁ * d.toNNReal,
        a₂ + depRate mu C q * d.toNNReal, a₃ + abRate theta C q * d.toNNReal) := by
  rw [stepDelay_apply] at hd; rw [erlangAJumpStep_apply]; dsimp only; simp only [hd, ↓reduceIte]
/-- Once stopped at step $n$, the jump tuple stays constant for all $m \ge n$. -/
theorem erlangAJumpTuple_eq_of_stepDelay_eq_top {π₁ π₂ π₃ : Measure ℝ≥0}
    {q₀ : ℕ} {r₁ mu theta C a₁₀ a₂₀ a₃₀ : ℝ≥0} {n m : ℕ}
    (hn : stepDelay π₁ π₂ π₃ r₁ mu theta C
      (erlangAJumpTuple π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ n) = ⊤) (hnm : n ≤ m) :
    erlangAJumpTuple π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ m =
      erlangAJumpTuple π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm; induction k with
  | zero => rfl
  | succ k ih =>
    rw [← add_assoc, erlangAJumpTuple_succ, ih (Nat.le_add_right n k),
      erlangAJumpStep_eq_self_of_stepDelay_eq_top hn]

/-- Jump times are monotone in the step index for arbitrary measures. -/
theorem erlangAJumpTuple_time_mono (π₁ π₂ π₃ : Measure ℝ≥0) (q₀ : ℕ)
    (r₁ mu theta C a₁₀ a₂₀ a₃₀ : ℝ≥0) :
    Monotone (fun n ↦ (erlangAJumpTuple π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ n).2.1) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_; rw [erlangAJumpTuple_succ]
  rcases h : erlangAJumpTuple π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ n with ⟨q, t, a₁, a₂, a₃⟩
  by_cases hd : stepDelay π₁ π₂ π₃ r₁ mu theta C (q, t, a₁, a₂, a₃) = ⊤
  · rw [erlangAJumpStep_eq_self_of_stepDelay_eq_top hd]
  · rw [erlangAJumpStep_eq_of_stepDelay_ne_top hd]; exact le_self_add
/-- All three operational clocks are monotone in the step index for arbitrary measures. -/
theorem erlangAJumpTuple_clocks_mono (π₁ π₂ π₃ : Measure ℝ≥0) (q₀ : ℕ)
    (r₁ mu theta C a₁₀ a₂₀ a₃₀ : ℝ≥0) {m n : ℕ} (hmn : m ≤ n) :
    (erlangAJumpTuple π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ m).2.2.1 ≤
      (erlangAJumpTuple π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ n).2.2.1 ∧
    (erlangAJumpTuple π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ m).2.2.2.1 ≤
      (erlangAJumpTuple π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ n).2.2.2.1 ∧
    (erlangAJumpTuple π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ m).2.2.2.2 ≤
      (erlangAJumpTuple π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ n).2.2.2.2 := by
  induction hmn with
  | refl => exact ⟨le_rfl, le_rfl, le_rfl⟩
  | @step k _ ih =>
    rw [erlangAJumpTuple_succ]
    rcases h : erlangAJumpTuple π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ k with ⟨q, t, a₁, a₂, a₃⟩
    rw [h] at ih; by_cases hd : stepDelay π₁ π₂ π₃ r₁ mu theta C (q, t, a₁, a₂, a₃) = ⊤
    · rw [erlangAJumpStep_eq_self_of_stepDelay_eq_top hd]; exact ih
    · rw [erlangAJumpStep_eq_of_stepDelay_ne_top hd]
      exact ⟨ih.1.trans le_self_add, ih.2.1.trans le_self_add, ih.2.2.trans le_self_add⟩
/-- Exact formula for the arrival clock $a_{1,n} = a_{1,0} + r_1 t_n$. -/
theorem erlangAJumpTuple_clock₁_eq (π₁ π₂ π₃ : Measure ℝ≥0) (q₀ : ℕ)
    (r₁ mu theta C a₁₀ a₂₀ a₃₀ : ℝ≥0) (n : ℕ) :
    (erlangAJumpTuple π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ n).2.2.1 =
      a₁₀ + r₁ * (erlangAJumpTuple π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ n).2.1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [erlangAJumpTuple_succ]
    rcases h : erlangAJumpTuple π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ n with ⟨q, t, a₁, a₂, a₃⟩
    rw [h] at ih; dsimp only at ih
    by_cases hd : stepDelay π₁ π₂ π₃ r₁ mu theta C (q, t, a₁, a₂, a₃) = ⊤
    · rw [erlangAJumpStep_eq_self_of_stepDelay_eq_top hd]; exact ih
    · rw [erlangAJumpStep_eq_of_stepDelay_ne_top hd]; dsimp only; rw [ih]; ring
/-- When $r_1 = 0$, the queue size is antitone in the step index. -/
theorem erlangAJumpTuple_queue_antitone_of_rate_zero (π₁ π₂ π₃ : Measure ℝ≥0) (q₀ : ℕ)
    (mu theta C a₁₀ a₂₀ a₃₀ : ℝ≥0) :
    Antitone (fun n ↦ (erlangAJumpTuple π₁ π₂ π₃ q₀ 0 mu theta C a₁₀ a₂₀ a₃₀ n).1) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_; rw [erlangAJumpTuple_succ]
  rcases h : erlangAJumpTuple π₁ π₂ π₃ q₀ 0 mu theta C a₁₀ a₂₀ a₃₀ n with ⟨q, t, a₁, a₂, a₃⟩
  by_cases hd : stepDelay π₁ π₂ π₃ 0 mu theta C (q, t, a₁, a₂, a₃) = ⊤
  · rw [erlangAJumpStep_eq_self_of_stepDelay_eq_top hd]
  · rw [erlangAJumpStep_eq_of_stepDelay_ne_top hd]; dsimp only
    have h1 : nextHitDelay π₁ a₁ 0 ≠ min (nextHitDelay π₁ a₁ 0)
        (min (nextHitDelay π₂ a₂ (depRate mu C q)) (nextHitDelay π₃ a₃ (abRate theta C q))) :=
      fun hEq ↦ hd (by rw [stepDelay_apply]; exact hEq.symm.trans (nextHitDelay_zero_rate π₁ a₁))
    simp only [h1, ↓reduceIte]; exact (Nat.sub_le _ _).trans (Nat.sub_le _ _)

/-- **Single-step queue conservation & non-underflow** when $1 \le C$ and the three point
measures are simple counting measures. -/
theorem erlangAJumpStep_conservation {π₁ π₂ π₃ : Measure ℝ≥0}
    (hπ₁ : IsSimpleCountingMeasure π₁) (hπ₂ : IsSimpleCountingMeasure π₂)
    (hπ₃ : IsSimpleCountingMeasure π₃) {r₁ mu theta C : ℝ≥0} (hC : 1 ≤ C)
    {q : ℕ} {t a₁ a₂ a₃ : ℝ≥0} (hd : stepDelay π₁ π₂ π₃ r₁ mu theta C (q, t, a₁, a₂, a₃) ≠ ⊤) :
    let s' := erlangAJumpStep π₁ π₂ π₃ r₁ mu theta C (q, t, a₁, a₂, a₃)
    let k₁ := ⌊(π₁ (Iic a₁)).toNNReal⌋₊; let k₂ := ⌊(π₂ (Iic a₂)).toNNReal⌋₊
    let k₃ := ⌊(π₃ (Iic a₃)).toNNReal⌋₊; let k₁' := ⌊(π₁ (Iic s'.2.2.1)).toNNReal⌋₊
    let k₂' := ⌊(π₂ (Iic s'.2.2.2.1)).toNNReal⌋₊; let k₃' := ⌊(π₃ (Iic s'.2.2.2.2)).toNNReal⌋₊
    t < s'.2.1 ∧ k₁ ≤ k₁' ∧ k₂ ≤ k₂' ∧ k₃ ≤ k₃' ∧ k₁ + k₂ + k₃ + 1 ≤ k₁' + k₂' + k₃' ∧
      s'.1 + (k₂' - k₂) + (k₃' - k₃) = q + (k₁' - k₁) := by
  have hsd := hd; rw [stepDelay_apply] at hd
  set d₁ := nextHitDelay π₁ a₁ r₁; set d₂ := nextHitDelay π₂ a₂ (depRate mu C q)
  set d₃ := nextHitDelay π₃ a₃ (abRate theta C q); set d := min d₁ (min d₂ d₃)
  have hd_pos := lt_min (hπ₁.nextHitDelay_pos a₁ r₁)
    (lt_min (hπ₂.nextHitDelay_pos a₂ (depRate mu C q)) (hπ₃.nextHitDelay_pos a₃ (abRate theta C q)))
  have hd_coe : (d.toNNReal : ℝ≥0∞) = d := ENNReal.coe_toNNReal hd
  have hk₁ := hπ₁.floor_count_advance a₁ r₁ d.toNNReal (hd_coe.le.trans (min_le_left _ _))
  have hk₂ := hπ₂.floor_count_advance a₂ (depRate mu C q) d.toNNReal
    (hd_coe.le.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hk₃ := hπ₃.floor_count_advance a₃ (abRate theta C q) d.toNNReal
    (hd_coe.le.trans ((min_le_right _ _).trans (min_le_right _ _)))
  simp only [show ∀ x : ℝ≥0∞, ((d.toNNReal : ℝ≥0∞) = x) ↔ x = d from
    fun x ↦ by rw [hd_coe, eq_comm]] at hk₁ hk₂ hk₃
  dsimp only; rw [erlangAJumpStep_eq_of_stepDelay_ne_top hsd]; dsimp only; rw [hk₁, hk₂, hk₃]
  refine ⟨lt_add_of_pos_right t (by rw [← ENNReal.coe_pos, hd_coe]; exact hd_pos),
    Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _, ?_, ?_⟩
  · change _ ≤ (_ + if d₁ = d then 1 else 0) + (_ + if d₂ = d then 1 else 0) +
        (_ + if d₃ = d then 1 else 0)
    rcases min_choice d₁ (min d₂ d₃) with h | h
    · rw [ite_eq_left_iff.mpr fun hne ↦ absurd h.symm hne]; omega
    · rcases min_choice d₂ d₃ with h' | h'
      · rw [ite_eq_left_iff.mpr fun hne ↦ absurd (h.trans h').symm hne]; omega
      · rw [ite_eq_left_iff.mpr fun hne ↦ absurd (h.trans h').symm hne]; omega
  · set i₁ := if d₁ = d then (1 : ℕ) else 0
    set i₂ := if d₂ = d then (1 : ℕ) else 0; set i₃ := if d₃ = d then (1 : ℕ) else 0
    have hi1 : i₁ ≤ 1 := by dsimp [i₁]; split_ifs <;> omega
    have hi2 : i₂ ≤ 1 := by dsimp [i₂]; split_ifs <;> omega
    have hi3 : i₃ ≤ 1 := by dsimp [i₃]; split_ifs <;> omega
    have hno : i₂ + i₃ ≤ q + i₁ := by
      rcases le_or_gt 2 q with _ | hq1
      · omega
      · have hi3' : i₃ = 0 := by
          simp [i₃, show d₃ = ⊤ from by dsimp [d₃]; rw [abRate_eq_zero_of_le theta
            ((Nat.cast_le.mpr (Nat.lt_succ_iff.mp hq1)).trans (by simpa using hC)),
            nextHitDelay_zero_rate], hd.symm]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hq1 with hq0 | rfl
        · have hi2' : i₂ = 0 := by
            simp [i₂, show d₂ = ⊤ from by simp [d₂, Nat.lt_one_iff.mp hq0], hd.symm]
          omega
        · omega
    omega

/-- **Multi-step conservation, strict time progress, and non-explosion bound** for
`erlangAJumpTuple` under simple counting measures and $1 \le C$. -/
theorem erlangAJumpTuple_invariant {π₁ π₂ π₃ : Measure ℝ≥0}
    (hπ₁ : IsSimpleCountingMeasure π₁) (hπ₂ : IsSimpleCountingMeasure π₂)
    (hπ₃ : IsSimpleCountingMeasure π₃) (q₀ : ℕ) (r₁ mu theta C a₁₀ a₂₀ a₃₀ : ℝ≥0)
    (hC : 1 ≤ C) (n : ℕ) :
    let s := erlangAJumpTuple π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ n
    let k₁₀ := ⌊(π₁ (Iic a₁₀)).toNNReal⌋₊; let k₂₀ := ⌊(π₂ (Iic a₂₀)).toNNReal⌋₊
    let k₃₀ := ⌊(π₃ (Iic a₃₀)).toNNReal⌋₊; let k₁ := ⌊(π₁ (Iic s.2.2.1)).toNNReal⌋₊
    let k₂ := ⌊(π₂ (Iic s.2.2.2.1)).toNNReal⌋₊; let k₃ := ⌊(π₃ (Iic s.2.2.2.2)).toNNReal⌋₊
    k₁₀ ≤ k₁ ∧ k₂₀ ≤ k₂ ∧ k₃₀ ≤ k₃ ∧ s.1 + (k₂ - k₂₀) + (k₃ - k₃₀) = q₀ + (k₁ - k₁₀) ∧
      ((∀ j < n, stepDelay π₁ π₂ π₃ r₁ mu theta C
          (erlangAJumpTuple π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ j) ≠ ⊤) →
        k₁₀ + k₂₀ + k₃₀ + n ≤ k₁ + k₂ + k₃) := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro s k₁₀ k₂₀ k₃₀ k₁ k₂ k₃
    rcases hsn : erlangAJumpTuple π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ n with ⟨q, t, a₁, a₂, a₃⟩
    have ih' := ih; dsimp only at ih'; rw [hsn] at ih'; dsimp only at ih'
    have hs_succ : s = erlangAJumpStep π₁ π₂ π₃ r₁ mu theta C (q, t, a₁, a₂, a₃) := by
      dsimp only [s]; rw [erlangAJumpTuple_succ, hsn]
    dsimp only [k₁₀, k₂₀, k₃₀, k₁, k₂, k₃]; rw [hs_succ]
    by_cases hd : stepDelay π₁ π₂ π₃ r₁ mu theta C (q, t, a₁, a₂, a₃) = ⊤
    · rw [erlangAJumpStep_eq_self_of_stepDelay_eq_top hd]
      exact ⟨ih'.1, ih'.2.1, ih'.2.2.1, ih'.2.2.2.1,
        fun hnot ↦ False.elim (hnot n (Nat.lt_succ_self n) (hsn ▸ hd))⟩
    · have hs := erlangAJumpStep_conservation hπ₁ hπ₂ hπ₃ hC hd; dsimp only at hs
      refine ⟨ih'.1.trans hs.2.1, ih'.2.1.trans hs.2.2.1, ih'.2.2.1.trans hs.2.2.2.1, by omega,
        fun hnot ↦ ?_⟩
      have := ih'.2.2.2.2 fun j hj ↦ hnot j (Nat.lt_succ_of_lt hj); omega

/-- **Non-explosion dichotomy**: for simple counting measures and $1 \le C$, either the
process hits a stopped state (`stepDelay = ⊤`) or jump times exceed every finite horizon $T$. -/
theorem erlangAJumpTuple_time_unbounded_or_stopped {π₁ π₂ π₃ : Measure ℝ≥0}
    (hπ₁ : IsSimpleCountingMeasure π₁) (hπ₂ : IsSimpleCountingMeasure π₂)
    (hπ₃ : IsSimpleCountingMeasure π₃) (q₀ : ℕ) {r₁ mu theta C a₁₀ a₂₀ a₃₀ : ℝ≥0} (hC : 1 ≤ C) :
    (∃ n : ℕ, stepDelay π₁ π₂ π₃ r₁ mu theta C
      (erlangAJumpTuple π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ n) = ⊤) ∨
    (∀ T : ℝ≥0, ∃ n : ℕ, T < (erlangAJumpTuple π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ n).2.1) := by
  by_cases hstop : ∃ n, stepDelay π₁ π₂ π₃ r₁ mu theta C
      (erlangAJumpTuple π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ n) = ⊤
  · exact Or.inl hstop
  · right; push Not at hstop; intro T; by_contra! hle
    have hfl {π : Measure ℝ≥0} (hπ : IsSimpleCountingMeasure π) {a b : ℝ≥0} (hab : a ≤ b) :
        ⌊(π (Iic a)).toNNReal⌋₊ ≤ ⌊(π (Iic b)).toNNReal⌋₊ := Nat.floor_mono
      (ENNReal.toNNReal_mono (hπ.measure_Iic_lt_top _).ne (measure_mono (Iic_subset_Iic.mpr hab)))
    let Qmax := q₀ + ⌊(π₁ (Iic (a₁₀ + r₁ * T))).toNNReal⌋₊
    have hq_le (n : ℕ) : (erlangAJumpTuple π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ n).1 ≤ Qmax := by
      have := erlangAJumpTuple_invariant hπ₁ hπ₂ hπ₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ hC n
      have := hfl hπ₁ ((erlangAJumpTuple_clock₁_eq _ _ _ _ _ _ _ _ _ _ _ n).symm ▸
        add_le_add_right (mul_le_mul_of_nonneg_left (hle n) bot_le) a₁₀); omega
    have hcl_le (n : ℕ) : (erlangAJumpTuple π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ n).2.2.2.1 ≤
          a₂₀ + depRate mu C Qmax * (erlangAJumpTuple π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ n).2.1 ∧
        (erlangAJumpTuple π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ n).2.2.2.2 ≤
          a₃₀ + abRate theta C Qmax *
            (erlangAJumpTuple π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ n).2.1 := by
      induction n with
      | zero => simp
      | succ n ih =>
        have hqn := hq_le n; rw [erlangAJumpTuple_succ]
        rcases h : erlangAJumpTuple π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ n with ⟨q, t, a₁, a₂, a₃⟩
        rw [h] at ih hqn; dsimp only at ih hqn
        by_cases hd : stepDelay π₁ π₂ π₃ r₁ mu theta C (q, t, a₁, a₂, a₃) = ⊤
        · rw [erlangAJumpStep_eq_self_of_stepDelay_eq_top hd]; exact ih
        · rw [erlangAJumpStep_eq_of_stepDelay_ne_top hd]; dsimp only
          exact ⟨(add_le_add ih.1
              (mul_le_mul_of_nonneg_right (depRate_mono mu C hqn) bot_le)).trans_eq (by ring),
            (add_le_add ih.2
              (mul_le_mul_of_nonneg_right (abRate_mono theta C hqn) bot_le)).trans_eq (by ring)⟩
    let Nmax := ⌊(π₁ (Iic (a₁₀ + r₁ * T))).toNNReal⌋₊ +
      ⌊(π₂ (Iic (a₂₀ + depRate mu C Qmax * T))).toNNReal⌋₊ +
      ⌊(π₃ (Iic (a₃₀ + abRate theta C Qmax * T))).toNNReal⌋₊
    have hb := (erlangAJumpTuple_invariant hπ₁ hπ₂ hπ₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ hC
      (Nmax + 1)).2.2.2.2 (fun j _ ↦ hstop j)
    have hk1 := hfl hπ₁ ((erlangAJumpTuple_clock₁_eq _ _ _ _ _ _ _ _ _ _ _ _).symm ▸
      add_le_add_right (mul_le_mul_of_nonneg_left (hle (Nmax + 1)) bot_le) a₁₀)
    have hk2 := hfl hπ₂ ((hcl_le (Nmax + 1)).1.trans
      (add_le_add_right (mul_le_mul_of_nonneg_left (hle _) bot_le) a₂₀))
    have hk3 := hfl hπ₃ ((hcl_le (Nmax + 1)).2.trans
      (add_le_add_right (mul_le_mul_of_nonneg_left (hle _) bot_le) a₃₀))
    omega

/-! ### 4. Trajectory evaluation and time-changed Poisson integral equations -/

private def classicalFind (P : ℕ → Prop) : ℕ := by
  classical exact if h : ∃ n, P n then Nat.find h else 0
private theorem classicalFind_spec {P : ℕ → Prop} (h : ∃ n, P n) : P (classicalFind P) := by
  classical
  rw [classicalFind]; split_ifs; exact Nat.find_spec h
private theorem classicalFind_le {P : ℕ → Prop} {m : ℕ} (hm : P m) : classicalFind P ≤ m := by
  classical
  have h : ∃ n, P n := ⟨m, hm⟩; rw [classicalFind]; split_ifs; exact Nat.find_le hm
private theorem classicalFind_lt {P : ℕ → Prop} {m : ℕ} (hm : m < classicalFind P) : ¬ P m := by
  classical
  rw [classicalFind] at hm; split_ifs at hm with h
  · exact Nat.find_min h hm
  · exact False.elim (Nat.not_lt_zero m hm)
private theorem classicalFind_eq_iff (P : ℕ → Prop) (k : ℕ) :
    classicalFind P = k ↔ (P k ∧ ∀ j < k, ¬ P j) ∨ (k = 0 ∧ ¬ ∃ n, P n) := by
  classical
  rw [classicalFind]; split_ifs with h
  · simp [Nat.find_eq_iff h, h]
  · constructor
    · rintro rfl; exact Or.inr ⟨rfl, h⟩
    · rintro (⟨hk, _⟩ | ⟨rfl, _⟩); exacts [False.elim (h ⟨k, hk⟩), rfl]

/-- Jump step `n` covers evaluation time `t` when `t_n ≤ t` and either `t < t_{n+1}` or the
jump process has stopped at step `n`. -/
def coversJumpStep (π₁ π₂ π₃ : Measure ℝ≥0) (q₀ : ℕ) (r₁ mu theta C a₁₀ a₂₀ a₃₀ t : ℝ≥0)
    (n : ℕ) : Prop :=
  let s := erlangAJumpTuple π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀
  (s n).2.1 ≤ t ∧ (t < (s (n + 1)).2.1 ∨ stepDelay π₁ π₂ π₃ r₁ mu theta C (s n) = ⊤)
/-- Equivalence defining `coversJumpStep`. -/
theorem coversJumpStep_iff (π₁ π₂ π₃ : Measure ℝ≥0) (q₀ : ℕ)
    (r₁ mu theta C a₁₀ a₂₀ a₃₀ t : ℝ≥0) (n : ℕ) :
    coversJumpStep π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ t n ↔
      (erlangAJumpTuple π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ n).2.1 ≤ t ∧
        (t < (erlangAJumpTuple π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ (n + 1)).2.1 ∨
          stepDelay π₁ π₂ π₃ r₁ mu theta C
            (erlangAJumpTuple π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ n) = ⊤) := Iff.rfl
/-- Any trajectory that either stops or exceeds `t` admits a covering jump step. -/
theorem exists_coversJumpStep_of_stopped_or_gt {π₁ π₂ π₃ : Measure ℝ≥0} {q₀ : ℕ}
    {r₁ mu theta C a₁₀ a₂₀ a₃₀ t : ℝ≥0}
    (h : (∃ n, stepDelay π₁ π₂ π₃ r₁ mu theta C
        (erlangAJumpTuple π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ n) = ⊤) ∨
      (∃ n, t < (erlangAJumpTuple π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ n).2.1)) :
    ∃ n, coversJumpStep π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ t n := by
  classical
  set s := erlangAJumpTuple π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀
  have hP : ∃ k : ℕ, t < (s (k + 1)).2.1 ∨ stepDelay π₁ π₂ π₃ r₁ mu theta C (s k) = ⊤ := by
    rcases h with ⟨n, hn⟩ | ⟨n, hn⟩
    · exact ⟨n, Or.inr hn⟩
    · cases n with
      | zero => exact False.elim ((bot_le : (0 : ℝ≥0) ≤ t).not_gt (by simp [s] at hn))
      | succ m => exact ⟨m, Or.inl hn⟩
  refine ⟨Nat.find hP, ?_, Nat.find_spec hP⟩
  cases hn : Nat.find hP with
  | zero => simp
  | succ m =>
    have hm := Nat.find_min hP (show m < Nat.find hP by omega)
    push Not at hm; exact hm.1
/-- Every evaluation time `t` is covered by some jump step under simple counting measures. -/
theorem exists_coversJumpStep {π₁ π₂ π₃ : Measure ℝ≥0}
    (hπ₁ : IsSimpleCountingMeasure π₁) (hπ₂ : IsSimpleCountingMeasure π₂)
    (hπ₃ : IsSimpleCountingMeasure π₃) (q₀ : ℕ) (r₁ mu theta C a₁₀ a₂₀ a₃₀ : ℝ≥0)
    (hC : 1 ≤ C) (t : ℝ≥0) :
    ∃ n, coversJumpStep π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ t n :=
  exists_coversJumpStep_of_stopped_or_gt
    ((erlangAJumpTuple_time_unbounded_or_stopped hπ₁ hπ₂ hπ₃ q₀ hC).imp id fun h ↦ h t)

/-- Minimal jump index covering evaluation time `t` (defaulting to `0` if none exists). -/
def erlangAPathIndex (π₁ π₂ π₃ : Measure ℝ≥0) (q₀ : ℕ) (r₁ mu theta C a₁₀ a₂₀ a₃₀ t : ℝ≥0) : ℕ :=
  classicalFind (coversJumpStep π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ t)
/-- Defining equation for `erlangAPathIndex`. -/
theorem erlangAPathIndex_def (π₁ π₂ π₃ : Measure ℝ≥0) (q₀ : ℕ) (r₁ mu theta C a₁₀ a₂₀ a₃₀ : ℝ≥0) :
    erlangAPathIndex π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ = fun t ↦
      @dite _ (∃ n, coversJumpStep π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ t n)
        (Classical.propDecidable _) (fun h ↦ @Nat.find _ (Classical.decPred _) h) (fun _ ↦ 0) :=
  (rfl)
/-- Characterization of `erlangAPathIndex` as the least covering jump step (or `0` if none). -/
theorem erlangAPathIndex_eq_iff (π₁ π₂ π₃ : Measure ℝ≥0) (q₀ : ℕ)
    (r₁ mu theta C a₁₀ a₂₀ a₃₀ t : ℝ≥0) (k : ℕ) :
    erlangAPathIndex π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ t = k ↔
      (coversJumpStep π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ t k ∧
        ∀ j < k, ¬ coversJumpStep π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ t j) ∨
      (k = 0 ∧ ¬ ∃ n, coversJumpStep π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ t n) :=
  classicalFind_eq_iff _ k
/-- Congruence of `erlangAPathIndex` under equality of covering-step predicates. -/
theorem erlangAPathIndex_congr_covers {π₁ π₂ π₃ π₁' π₂' π₃' : Measure ℝ≥0} {q₀ q₀' : ℕ}
    {r₁ mu theta C a₁₀ a₂₀ a₃₀ t r₁' mu' theta' C' a₁₀' a₂₀' a₃₀' t' : ℝ≥0}
    (h : coversJumpStep π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ t =
      coversJumpStep π₁' π₂' π₃' q₀' r₁' mu' theta' C' a₁₀' a₂₀' a₃₀' t') :
    erlangAPathIndex π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ t =
      erlangAPathIndex π₁' π₂' π₃' q₀' r₁' mu' theta' C' a₁₀' a₂₀' a₃₀' t' :=
  congrArg classicalFind h
/-- When a covering step exists, `erlangAPathIndex` itself covers `t`. -/
theorem erlangAPathIndex_covers {π₁ π₂ π₃ : Measure ℝ≥0} {q₀ : ℕ}
    {r₁ mu theta C a₁₀ a₂₀ a₃₀ t : ℝ≥0}
    (h : ∃ n, coversJumpStep π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ t n) :
    coversJumpStep π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ t
      (erlangAPathIndex π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ t) := classicalFind_spec h
/-- Any covering step bounds `erlangAPathIndex` from above. -/
theorem erlangAPathIndex_le_of_covers {π₁ π₂ π₃ : Measure ℝ≥0} {q₀ : ℕ}
    {r₁ mu theta C a₁₀ a₂₀ a₃₀ t : ℝ≥0} {m : ℕ}
    (hm : coversJumpStep π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ t m) :
    erlangAPathIndex π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ t ≤ m := classicalFind_le hm
/-- Every step strictly before `erlangAPathIndex` finishes by `t` with a finite delay. -/
theorem erlangAPathIndex_strict_lt_of_lt {π₁ π₂ π₃ : Measure ℝ≥0} {q₀ : ℕ}
    {r₁ mu theta C a₁₀ a₂₀ a₃₀ t : ℝ≥0} {m : ℕ}
    (hm : m < erlangAPathIndex π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ t) :
    (erlangAJumpTuple π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ (m + 1)).2.1 ≤ t ∧
      stepDelay π₁ π₂ π₃ r₁ mu theta C
        (erlangAJumpTuple π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ m) ≠ ⊤ := by
  have hnot := classicalFind_lt hm
  have hex : ∃ n, coversJumpStep π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ t n := by
    by_contra hnone
    have h0 := (classicalFind_eq_iff (coversJumpStep π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ t)
      0).mpr (Or.inr ⟨rfl, hnone⟩)
    change erlangAPathIndex π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ t = 0 at h0; omega
  have hle := (erlangAJumpTuple_time_mono _ _ _ _ _ _ _ _ _ _ _ hm.le).trans
    (erlangAPathIndex_covers hex).1
  rw [coversJumpStep_iff] at hnot; push Not at hnot; exact hnot hle

/-- Piecewise-linear trajectory `(Q(t), A₁(t), A₂(t), A₃(t))` evaluated at time `t`. -/
def erlangAPath (π₁ π₂ π₃ : Measure ℝ≥0) (q₀ : ℕ) (r₁ mu theta C a₁₀ a₂₀ a₃₀ t : ℝ≥0) :
    ℕ × ℝ≥0 × ℝ≥0 × ℝ≥0 :=
  let s := erlangAJumpTuple π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀
    (erlangAPathIndex π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ t)
  (s.1, s.2.2.1 + r₁ * (t - s.2.1), s.2.2.2.1 + depRate mu C s.1 * (t - s.2.1),
    s.2.2.2.2 + abRate theta C s.1 * (t - s.2.1))
/-- Defining equation for `erlangAPath`. -/
theorem erlangAPath_def (π₁ π₂ π₃ : Measure ℝ≥0) (q₀ : ℕ) (r₁ mu theta C a₁₀ a₂₀ a₃₀ : ℝ≥0) :
    erlangAPath π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ = fun t ↦
      let s := erlangAJumpTuple π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀
        (erlangAPathIndex π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ t)
      (s.1, s.2.2.1 + r₁ * (t - s.2.1), s.2.2.2.1 + depRate mu C s.1 * (t - s.2.1),
        s.2.2.2.2 + abRate theta C s.1 * (t - s.2.1)) := (rfl)
/-- Evaluation formula for `erlangAPath`. -/
theorem erlangAPath_apply (π₁ π₂ π₃ : Measure ℝ≥0) (q₀ : ℕ)
    (r₁ mu theta C a₁₀ a₂₀ a₃₀ t : ℝ≥0) :
    erlangAPath π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ t =
      let s := erlangAJumpTuple π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀
        (erlangAPathIndex π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ t)
      (s.1, s.2.2.1 + r₁ * (t - s.2.1), s.2.2.2.1 + depRate mu C s.1 * (t - s.2.1),
        s.2.2.2.2 + abRate theta C s.1 * (t - s.2.1)) := (rfl)
/-- Pathwise queue length $Q(t)$ extracted from `erlangAPath`. -/
def erlangAPathCount (π₁ π₂ π₃ : Measure ℝ≥0) (q₀ : ℕ)
    (r₁ mu theta C a₁₀ a₂₀ a₃₀ t : ℝ≥0) : ℕ :=
  (erlangAPath π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ t).1
/-- Defining equation for `erlangAPathCount`. -/
theorem erlangAPathCount_def (π₁ π₂ π₃ : Measure ℝ≥0) (q₀ : ℕ)
    (r₁ mu theta C a₁₀ a₂₀ a₃₀ : ℝ≥0) : erlangAPathCount π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ =
    fun t ↦ (erlangAPath π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ t).1 := (rfl)
/-- Evaluation formula for `erlangAPathCount`. -/
@[simp, grind =]
theorem erlangAPathCount_apply (π₁ π₂ π₃ : Measure ℝ≥0) (q₀ : ℕ)
    (r₁ mu theta C a₁₀ a₂₀ a₃₀ t : ℝ≥0) : erlangAPathCount π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ t =
    (erlangAPath π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ t).1 := (rfl)
/-- Cumulative departure operational clock $A_2(t)$ extracted from `erlangAPath`. -/
def erlangAPathClock₂ (π₁ π₂ π₃ : Measure ℝ≥0) (q₀ : ℕ)
    (r₁ mu theta C a₁₀ a₂₀ a₃₀ t : ℝ≥0) : ℝ≥0 :=
  (erlangAPath π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ t).2.2.1
/-- Defining equation for `erlangAPathClock₂`. -/
theorem erlangAPathClock₂_def (π₁ π₂ π₃ : Measure ℝ≥0) (q₀ : ℕ)
    (r₁ mu theta C a₁₀ a₂₀ a₃₀ : ℝ≥0) : erlangAPathClock₂ π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ =
    fun t ↦ (erlangAPath π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ t).2.2.1 := (rfl)
/-- Evaluation formula for `erlangAPathClock₂`. -/
@[simp, grind =]
theorem erlangAPathClock₂_apply (π₁ π₂ π₃ : Measure ℝ≥0) (q₀ : ℕ)
    (r₁ mu theta C a₁₀ a₂₀ a₃₀ t : ℝ≥0) :
    erlangAPathClock₂ π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ t =
      (erlangAPath π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ t).2.2.1 := (rfl)
/-- Cumulative abandonment operational clock $A_3(t)$ extracted from `erlangAPath`. -/
def erlangAPathClock₃ (π₁ π₂ π₃ : Measure ℝ≥0) (q₀ : ℕ)
    (r₁ mu theta C a₁₀ a₂₀ a₃₀ t : ℝ≥0) : ℝ≥0 :=
  (erlangAPath π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ t).2.2.2
/-- Defining equation for `erlangAPathClock₃`. -/
theorem erlangAPathClock₃_def (π₁ π₂ π₃ : Measure ℝ≥0) (q₀ : ℕ)
    (r₁ mu theta C a₁₀ a₂₀ a₃₀ : ℝ≥0) : erlangAPathClock₃ π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ =
    fun t ↦ (erlangAPath π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ t).2.2.2 := (rfl)
/-- Evaluation formula for `erlangAPathClock₃`. -/
@[simp, grind =]
theorem erlangAPathClock₃_apply (π₁ π₂ π₃ : Measure ℝ≥0) (q₀ : ℕ)
    (r₁ mu theta C a₁₀ a₂₀ a₃₀ t : ℝ≥0) :
    erlangAPathClock₃ π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ t =
      (erlangAPath π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ t).2.2.2 := (rfl)

/-- Any covering step `m` yields the exact same path value `erlangAPath`. -/
theorem erlangAPath_eq_of_covers {π₁ π₂ π₃ : Measure ℝ≥0} {q₀ : ℕ}
    {r₁ mu theta C a₁₀ a₂₀ a₃₀ t : ℝ≥0} {m : ℕ}
    (hm : coversJumpStep π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ t m) :
    erlangAPath π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ t =
      let s := erlangAJumpTuple π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ m
      (s.1, s.2.2.1 + r₁ * (t - s.2.1), s.2.2.2.1 + depRate mu C s.1 * (t - s.2.1),
        s.2.2.2.2 + abRate theta C s.1 * (t - s.2.1)) := by
  set n := erlangAPathIndex π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ t
  have hle := erlangAPathIndex_le_of_covers hm
  have hsm : erlangAJumpTuple π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ m =
      erlangAJumpTuple π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ n := by
    rcases eq_or_lt_of_le hle with rfl | hlt
    · rfl
    · have hnt : ¬ t < (erlangAJumpTuple π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ (n + 1)).2.1 :=
        not_lt_of_ge ((erlangAJumpTuple_time_mono _ _ _ _ _ _ _ _ _ _ _ hlt).trans hm.1)
      exact erlangAJumpTuple_eq_of_stepDelay_eq_top
        ((erlangAPathIndex_covers ⟨m, hm⟩).2.resolve_left hnt) hle
  rw [erlangAPath_apply, hsm]

private theorem floor_advance_within_step {π : Measure ℝ≥0} (hπ : IsSimpleCountingMeasure π)
    {a rate δ : ℝ≥0} {d : ℝ≥0∞} (hd : d ≤ nextHitDelay π a rate)
    (hlt : (δ : ℝ≥0∞) < d ∨ nextHitDelay π a rate = ⊤) :
    ⌊(π (Iic (a + rate * δ))).toNNReal⌋₊ = ⌊(π (Iic a)).toNNReal⌋₊ := by
  rcases hlt with hδ | htop
  · rw [hπ.floor_count_advance a rate δ (hδ.trans_le hd).le,
      ite_eq_right_iff.mpr fun heq ↦ False.elim ((hδ.trans_le hd).ne heq), add_zero]
  · rw [(hπ.nextHitDelay_eq_top_iff a rate).mp htop, zero_mul, add_zero]

/-- **Mandelbaum–Massey–Reiman time-changed Poisson equation** in $\mathbb{N}$ with general
initial clock offsets $(a_{1,0}, a_{2,0}, a_{3,0})$. -/
theorem erlangAPath_poisson_eq_nat_offset {π₁ π₂ π₃ : Measure ℝ≥0}
    (hπ₁ : IsSimpleCountingMeasure π₁) (hπ₂ : IsSimpleCountingMeasure π₂)
    (hπ₃ : IsSimpleCountingMeasure π₃) (q₀ : ℕ) (r₁ mu theta C a₁₀ a₂₀ a₃₀ : ℝ≥0)
    (hC : 1 ≤ C) (t : ℝ≥0) :
    let c₂ := erlangAPathClock₂ π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ t
    let c₃ := erlangAPathClock₃ π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ t
    (⌊(π₁ (Iic a₁₀)).toNNReal⌋₊ ≤ ⌊(π₁ (Iic (a₁₀ + r₁ * t))).toNNReal⌋₊ ∧
      ⌊(π₂ (Iic a₂₀)).toNNReal⌋₊ ≤ ⌊(π₂ (Iic c₂)).toNNReal⌋₊ ∧
      ⌊(π₃ (Iic a₃₀)).toNNReal⌋₊ ≤ ⌊(π₃ (Iic c₃)).toNNReal⌋₊) ∧
      erlangAPathCount π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ t +
          (⌊(π₂ (Iic c₂)).toNNReal⌋₊ - ⌊(π₂ (Iic a₂₀)).toNNReal⌋₊) +
          (⌊(π₃ (Iic c₃)).toNNReal⌋₊ - ⌊(π₃ (Iic a₃₀)).toNNReal⌋₊) =
        q₀ + (⌊(π₁ (Iic (a₁₀ + r₁ * t))).toNNReal⌋₊ - ⌊(π₁ (Iic a₁₀)).toNNReal⌋₊) := by
  set n := erlangAPathIndex π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ t
  have hcov := erlangAPathIndex_covers
    (exists_coversJumpStep hπ₁ hπ₂ hπ₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ hC t)
  rcases hs : erlangAJumpTuple π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ n with ⟨q, tn, a₁, a₂, a₃⟩
  have hinv := erlangAJumpTuple_invariant hπ₁ hπ₂ hπ₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ hC n
  dsimp only at hinv; rw [hs] at hinv; dsimp only at hinv
  have ha₁ : a₁ = a₁₀ + r₁ * tn := by
    simpa [hs] using erlangAJumpTuple_clock₁_eq π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ n
  have htn_le : tn ≤ t := by have := hcov.1; change _ ≤ t at this; rw [hs] at this; exact this
  set d := stepDelay π₁ π₂ π₃ r₁ mu theta C (q, tn, a₁, a₂, a₃)
  have hlt : ((t - tn : ℝ≥0) : ℝ≥0∞) < d ∨ d = ⊤ := by
    rcases hcov.2 with hlt_succ | htop
    · left; by_cases htop : d = ⊤
      · rw [htop]; exact ENNReal.coe_lt_top
      · have hstep_t : (erlangAJumpTuple π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ (n + 1)).2.1 =
            tn + d.toNNReal := by
          rw [erlangAJumpTuple_succ, hs, erlangAJumpStep_eq_of_stepDelay_ne_top htop]; rfl
        rw [hstep_t] at hlt_succ; rw [← ENNReal.coe_toNNReal htop, ENNReal.coe_lt_coe]
        exact tsub_lt_iff_left htn_le |>.mpr (by simpa [add_comm] using hlt_succ)
    · right; change _ = ⊤ at htop; rw [hs] at htop; exact htop
  have hd₁ : d ≤ nextHitDelay π₁ a₁ r₁ := by dsimp [d]; rw [stepDelay_apply]; exact min_le_left _ _
  have hd₂ : d ≤ nextHitDelay π₂ a₂ (depRate mu C q) := by
    dsimp [d]; rw [stepDelay_apply]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hd₃ : d ≤ nextHitDelay π₃ a₃ (abRate theta C q) := by
    dsimp [d]; rw [stepDelay_apply]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hf₁ := floor_advance_within_step hπ₁ (δ := t - tn) hd₁
    (hlt.imp id fun htop ↦ top_unique (by rwa [htop] at hd₁))
  have hf₂ := floor_advance_within_step hπ₂ (δ := t - tn) hd₂
    (hlt.imp id fun htop ↦ top_unique (by rwa [htop] at hd₂))
  have hf₃ := floor_advance_within_step hπ₃ (δ := t - tn) hd₃
    (hlt.imp id fun htop ↦ top_unique (by rwa [htop] at hd₃))
  dsimp only
  rw [erlangAPathCount_apply, erlangAPathClock₂_apply, erlangAPathClock₃_apply, erlangAPath_apply]
  change _ = _ at hs; dsimp only; rw [hs]; dsimp only
  rw [show a₁₀ + r₁ * t = a₁ + r₁ * (t - tn) from by
      rw [ha₁, add_assoc, ← mul_add, add_tsub_cancel_of_le htn_le],
    hf₁, hf₂, hf₃]
  exact ⟨⟨hinv.1, hinv.2.1, hinv.2.2.1⟩, hinv.2.2.2.1⟩

/-- **Mandelbaum–Massey–Reiman time-changed Poisson equation** in $\mathbb{N}$. -/
theorem erlangAPath_poisson_eq_nat {π₁ π₂ π₃ : Measure ℝ≥0}
    (hπ₁ : IsSimpleCountingMeasure π₁) (hπ₂ : IsSimpleCountingMeasure π₂)
    (hπ₃ : IsSimpleCountingMeasure π₃) (q₀ : ℕ) (r₁ mu theta C : ℝ≥0) (hC : 1 ≤ C) (t : ℝ≥0) :
    erlangAPathCount π₁ π₂ π₃ q₀ r₁ mu theta C 0 0 0 t +
        ⌊(π₂ (Ioc 0 (erlangAPathClock₂ π₁ π₂ π₃ q₀ r₁ mu theta C 0 0 0 t))).toNNReal⌋₊ +
        ⌊(π₃ (Ioc 0 (erlangAPathClock₃ π₁ π₂ π₃ q₀ r₁ mu theta C 0 0 0 t))).toNNReal⌋₊ =
      q₀ + ⌊(π₁ (Ioc 0 (r₁ * t))).toNNReal⌋₊ := by
  have hk0 : ∀ {π : Measure ℝ≥0}, IsSimpleCountingMeasure π → ⌊(π (Iic 0)).toNNReal⌋₊ = 0 :=
    fun hπ ↦ by rw [show Iic (0 : ℝ≥0) = {0} from by ext x; simp, hπ.apply_singleton_zero]; simp
  have hoff := (erlangAPath_poisson_eq_nat_offset hπ₁ hπ₂ hπ₃ q₀ r₁ mu theta C 0 0 0 hC t).2
  simpa only [hk0 hπ₁, hk0 hπ₂, hk0 hπ₃, Nat.sub_zero, zero_add, hπ₁.measure_Ioc_zero_eq_Iic,
    hπ₂.measure_Ioc_zero_eq_Iic, hπ₃.measure_Ioc_zero_eq_Iic] using hoff

/-- **Mandelbaum–Massey–Reiman time-changed Poisson equation** in $\mathbb{R}_{\ge 0}^\infty$. -/
theorem erlangAPath_poisson_eq {π₁ π₂ π₃ : Measure ℝ≥0}
    (hπ₁ : IsSimpleCountingMeasure π₁) (hπ₂ : IsSimpleCountingMeasure π₂)
    (hπ₃ : IsSimpleCountingMeasure π₃) (q₀ : ℕ) (r₁ mu theta C : ℝ≥0) (hC : 1 ≤ C) (t : ℝ≥0) :
    (erlangAPathCount π₁ π₂ π₃ q₀ r₁ mu theta C 0 0 0 t : ℝ≥0∞) +
        π₂ (Ioc 0 (erlangAPathClock₂ π₁ π₂ π₃ q₀ r₁ mu theta C 0 0 0 t)) +
        π₃ (Ioc 0 (erlangAPathClock₃ π₁ π₂ π₃ q₀ r₁ mu theta C 0 0 0 t)) =
      (q₀ : ℝ≥0∞) + π₁ (Ioc 0 (r₁ * t)) := by
  have hnat := congr_arg (Nat.cast : ℕ → ℝ≥0∞)
    (erlangAPath_poisson_eq_nat hπ₁ hπ₂ hπ₃ q₀ r₁ mu theta C hC t)
  push_cast at hnat
  rwa [hπ₁.measure_Ioc_zero_eq_Iic, hπ₂.measure_Ioc_zero_eq_Iic, hπ₃.measure_Ioc_zero_eq_Iic,
    hπ₁.natCast_floor_toNNReal_Iic, hπ₂.natCast_floor_toNNReal_Iic,
    hπ₃.natCast_floor_toNNReal_Iic, ← hπ₁.measure_Ioc_zero_eq_Iic,
    ← hπ₂.measure_Ioc_zero_eq_Iic, ← hπ₃.measure_Ioc_zero_eq_Iic] at hnat

/-- Pathwise queue length upper bound by initial queue plus arrivals. -/
theorem erlangAPathCount_le {π₁ π₂ π₃ : Measure ℝ≥0}
    (hπ₁ : IsSimpleCountingMeasure π₁) (hπ₂ : IsSimpleCountingMeasure π₂)
    (hπ₃ : IsSimpleCountingMeasure π₃) (q₀ : ℕ) (r₁ mu theta C : ℝ≥0) (hC : 1 ≤ C) (t : ℝ≥0) :
    erlangAPathCount π₁ π₂ π₃ q₀ r₁ mu theta C 0 0 0 t ≤
      q₀ + ⌊(π₁ (Ioc 0 (r₁ * t))).toNNReal⌋₊ := by
  have := erlangAPath_poisson_eq_nat hπ₁ hπ₂ hπ₃ q₀ r₁ mu theta C hC t; omega

/-- Interval integrability of any function composed with the piecewise-constant trajectory
`erlangAPathCount` on $[0, t]$. -/
theorem intervalIntegrable_comp_erlangAPathCount {π₁ π₂ π₃ : Measure ℝ≥0}
    (hπ₁ : IsSimpleCountingMeasure π₁) (hπ₂ : IsSimpleCountingMeasure π₂)
    (hπ₃ : IsSimpleCountingMeasure π₃) (q₀ : ℕ) (r₁ mu theta C a₁₀ a₂₀ a₃₀ : ℝ≥0)
    (hC : 1 ≤ C) (g : ℕ → ℝ) (t : ℝ≥0) :
    IntervalIntegrable (fun u : ℝ ↦
      g (erlangAPathCount π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ u.toNNReal))
      volume (0 : ℝ) (t : ℝ) := by
  set s := erlangAJumpTuple π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀
  set k := erlangAPathIndex π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ t
  set φ : ℝ → ℝ := fun u ↦
    g (erlangAPathCount π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ u.toNNReal)
  have hpiece (a b : ℝ≥0) (hab : a ≤ b) (c : ℝ)
      (hφ : ∀ u : ℝ, u ∈ Ioo (a : ℝ) (b : ℝ) → φ u = c) :
      IntervalIntegrable φ volume (a : ℝ) (b : ℝ) := by
    have hne : ∀ᵐ u ∂(volume : Measure ℝ), u ≠ (b : ℝ) := ae_iff.mpr (by simp)
    refine (intervalIntegrable_const :
      IntervalIntegrable (fun _ ↦ c) volume (a : ℝ) (b : ℝ)).congr_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hne] with u hub hu
    rw [uIoc_of_le (by exact_mod_cast hab)] at hu
    exact (hφ u ⟨hu.1, lt_of_le_of_ne hu.2 hub⟩).symm
  have hind (m : ℕ) (hm : m ≤ k) : IntervalIntegrable φ volume (0 : ℝ) ((s m).2.1 : ℝ) := by
    induction m with
    | zero => simp [s]
    | succ m ih =>
      have hmono : (s m).2.1 ≤ (s (m + 1)).2.1 :=
        erlangAJumpTuple_time_mono π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ (Nat.le_succ m)
      exact (ih (Nat.le_of_succ_le hm)).trans (hpiece (s m).2.1 (s (m + 1)).2.1 hmono (g (s m).1)
        fun u hu ↦ by
          have h0 : 0 ≤ u := ((s m).2.1.coe_nonneg).trans hu.1.le
          have hlt : u.toNNReal < (s (m + 1)).2.1 := by
            rw [← NNReal.coe_lt_coe, Real.coe_toNNReal u h0]; exact hu.2
          dsimp [s]; simp only [φ, erlangAPathCount_apply, erlangAPath_eq_of_covers (m := m)
            ⟨(Real.le_toNNReal_iff_coe_le h0).mpr hu.1.le, Or.inl hlt⟩])
  have hcov := erlangAPathIndex_covers
    (exists_coversJumpStep hπ₁ hπ₂ hπ₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ hC t)
  exact (hind k le_rfl).trans (hpiece (s k).2.1 t hcov.1 (g (s k).1) fun u hu ↦ by
    have h0 : 0 ≤ u := ((s k).2.1.coe_nonneg).trans hu.1.le
    have hlt : u.toNNReal < t := by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal u h0]; exact hu.2
    dsimp [s]; simp only [φ, erlangAPathCount_apply, erlangAPath_eq_of_covers (m := k)
      ⟨(Real.le_toNNReal_iff_coe_le h0).mpr hu.1.le, hcov.2.imp (fun h ↦ hlt.trans h) id⟩])

private theorem erlangAPath_clock_eq_add_integral {π₁ π₂ π₃ : Measure ℝ≥0}
    (hπ₁ : IsSimpleCountingMeasure π₁) (hπ₂ : IsSimpleCountingMeasure π₂)
    (hπ₃ : IsSimpleCountingMeasure π₃) (q₀ : ℕ) (r₁ mu theta C a₁₀ a₂₀ a₃₀ : ℝ≥0)
    (hC : 1 ≤ C) (rate : ℕ → ℝ≥0) (proj : ℕ × ℝ≥0 × ℝ≥0 × ℝ≥0 × ℝ≥0 → ℝ≥0)
    (hstep : ∀ q t a₁ a₂ a₃, stepDelay π₁ π₂ π₃ r₁ mu theta C (q, t, a₁, a₂, a₃) ≠ ⊤ →
      proj (erlangAJumpStep π₁ π₂ π₃ r₁ mu theta C (q, t, a₁, a₂, a₃)) =
        proj (q, t, a₁, a₂, a₃) + rate q *
          ((erlangAJumpStep π₁ π₂ π₃ r₁ mu theta C (q, t, a₁, a₂, a₃)).2.1 - t)) (t : ℝ≥0) :
    let s := erlangAJumpTuple π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀
      (erlangAPathIndex π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ t)
    ((proj s + rate s.1 * (t - s.2.1) : ℝ≥0) : ℝ) = (proj (q₀, 0, a₁₀, a₂₀, a₃₀) : ℝ) +
      ∫ u in (0 : ℝ)..(t : ℝ),
        (rate (erlangAPathCount π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ u.toNNReal) : ℝ) := by
  set s := erlangAJumpTuple π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀
  set k := erlangAPathIndex π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ t
  set φ : ℝ → ℝ := fun u ↦
    (rate (erlangAPathCount π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ u.toNNReal) : ℝ)
  have hpiece (a b : ℝ≥0) (hab : a ≤ b) (c : ℝ)
      (hφ : ∀ u : ℝ, u ∈ Ioo (a : ℝ) (b : ℝ) → φ u = c) :
      IntervalIntegrable φ volume (a : ℝ) (b : ℝ) ∧
        ∫ u in (a : ℝ)..(b : ℝ), φ u = ((b : ℝ) - (a : ℝ)) * c := by
    have hne : ∀ᵐ u ∂(volume : Measure ℝ), u ≠ (b : ℝ) := ae_iff.mpr (by simp)
    have hae : ∀ᵐ u ∂(volume : Measure ℝ), u ∈ uIoc (a : ℝ) (b : ℝ) → φ u = c := by
      filter_upwards [hne] with u hub hu
      rw [uIoc_of_le (by exact_mod_cast hab)] at hu
      exact hφ u ⟨hu.1, lt_of_le_of_ne hu.2 hub⟩
    refine ⟨(intervalIntegrable_const :
      IntervalIntegrable (fun _ ↦ c) volume (a : ℝ) (b : ℝ)).congr_ae ?_, ?_⟩
    · rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [hae] with u hu hub using (hu hub).symm
    · rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul]
  have hind (m : ℕ) (hm : m ≤ k) : IntervalIntegrable φ volume (0 : ℝ) ((s m).2.1 : ℝ) ∧
      ∫ u in (0 : ℝ)..((s m).2.1 : ℝ), φ u = (proj (s m) : ℝ) - (proj (s 0) : ℝ) := by
    induction m with
    | zero => simp [s]
    | succ m ih =>
      obtain ⟨ih_int, ih_eq⟩ := ih (Nat.le_of_succ_le hm)
      obtain ⟨_, hsd⟩ := erlangAPathIndex_strict_lt_of_lt (Nat.lt_of_succ_le hm)
      have hmono : (s m).2.1 ≤ (s (m + 1)).2.1 :=
        erlangAJumpTuple_time_mono π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ (Nat.le_succ m)
      obtain ⟨hp_int, hp_eq⟩ := hpiece (s m).2.1 (s (m + 1)).2.1 hmono (rate (s m).1 : ℝ)
        fun u hu ↦ by
          have h0 : 0 ≤ u := ((s m).2.1.coe_nonneg).trans hu.1.le
          have hlt : u.toNNReal < (s (m + 1)).2.1 := by
            rw [← NNReal.coe_lt_coe, Real.coe_toNNReal u h0]; exact hu.2
          dsimp [s]; simp only [φ, erlangAPathCount_apply, erlangAPath_eq_of_covers (m := m)
            ⟨(Real.le_toNNReal_iff_coe_le h0).mpr hu.1.le, Or.inl hlt⟩]
      refine ⟨ih_int.trans hp_int, ?_⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals ih_int hp_int, ih_eq, hp_eq]
      rcases hsm : s m with ⟨q, t', a₁, a₂, a₃⟩
      have hst := hstep q t' a₁ a₂ a₃ (by simpa [s, hsm] using hsd)
      rw [← show s (m + 1) = erlangAJumpStep π₁ π₂ π₃ r₁ mu theta C (q, t', a₁, a₂, a₃) from
        by dsimp [s]; rw [erlangAJumpTuple_succ, ← hsm]] at hst
      have hst' := congr_arg (NNReal.toReal : ℝ≥0 → ℝ) hst; push_cast at hst'
      rw [NNReal.coe_sub (by simpa [hsm] using hmono)] at hst'; dsimp only; linarith
  obtain ⟨hk_int, hk_eq⟩ := hind k le_rfl
  have hcov := erlangAPathIndex_covers
    (exists_coversJumpStep hπ₁ hπ₂ hπ₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ hC t)
  obtain ⟨hlast_int, hlast_eq⟩ := hpiece (s k).2.1 t hcov.1 (rate (s k).1 : ℝ) fun u hu ↦ by
    have h0 : 0 ≤ u := ((s k).2.1.coe_nonneg).trans hu.1.le
    have hlt : u.toNNReal < t := by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal u h0]; exact hu.2
    dsimp [s]; simp only [φ, erlangAPathCount_apply, erlangAPath_eq_of_covers (m := k)
      ⟨(Real.le_toNNReal_iff_coe_le h0).mpr hu.1.le, hcov.2.imp (fun h ↦ hlt.trans h) id⟩]
  change ((proj (s k) + rate (s k).1 * (t - (s k).2.1) : ℝ≥0) : ℝ) =
    (proj (q₀, 0, a₁₀, a₂₀, a₃₀) : ℝ) + ∫ u in (0 : ℝ)..(t : ℝ), φ u
  rw [← intervalIntegral.integral_add_adjacent_intervals hk_int hlast_int, hk_eq, hlast_eq,
    NNReal.coe_add, NNReal.coe_mul, NNReal.coe_sub hcov.1,
    show s 0 = (q₀, 0, a₁₀, a₂₀, a₃₀) from rfl]
  linarith

/-- Integral equation for the cumulative departure clock $A_2(t)$ with offset $a_{2,0}$. -/
theorem erlangAPathClock₂_eq_add_integral {π₁ π₂ π₃ : Measure ℝ≥0}
    (hπ₁ : IsSimpleCountingMeasure π₁) (hπ₂ : IsSimpleCountingMeasure π₂)
    (hπ₃ : IsSimpleCountingMeasure π₃) (q₀ : ℕ) (r₁ mu theta C a₁₀ a₂₀ a₃₀ : ℝ≥0)
    (hC : 1 ≤ C) (t : ℝ≥0) :
    (erlangAPathClock₂ π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ t : ℝ) = (a₂₀ : ℝ) +
      ∫ s in (0 : ℝ)..(t : ℝ), (depRate mu C
        (erlangAPathCount π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ s.toNNReal) : ℝ) := by
  simpa only [erlangAPathClock₂_apply, erlangAPath_apply] using
    erlangAPath_clock_eq_add_integral hπ₁ hπ₂ hπ₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ hC
      (depRate mu C) (fun s ↦ s.2.2.2.1) (fun q t' a₁ a₂ a₃ hd ↦ by
        rw [erlangAJumpStep_eq_of_stepDelay_ne_top hd]; simp [add_tsub_cancel_left]) t

/-- Integral equation for the cumulative abandonment clock $A_3(t)$ with offset $a_{3,0}$. -/
theorem erlangAPathClock₃_eq_add_integral {π₁ π₂ π₃ : Measure ℝ≥0}
    (hπ₁ : IsSimpleCountingMeasure π₁) (hπ₂ : IsSimpleCountingMeasure π₂)
    (hπ₃ : IsSimpleCountingMeasure π₃) (q₀ : ℕ) (r₁ mu theta C a₁₀ a₂₀ a₃₀ : ℝ≥0)
    (hC : 1 ≤ C) (t : ℝ≥0) :
    (erlangAPathClock₃ π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ t : ℝ) = (a₃₀ : ℝ) +
      ∫ s in (0 : ℝ)..(t : ℝ), (abRate theta C
        (erlangAPathCount π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ s.toNNReal) : ℝ) := by
  simpa only [erlangAPathClock₃_apply, erlangAPath_apply] using
    erlangAPath_clock_eq_add_integral hπ₁ hπ₂ hπ₃ q₀ r₁ mu theta C a₁₀ a₂₀ a₃₀ hC
      (abRate theta C) (fun s ↦ s.2.2.2.2) (fun q t' a₁ a₂ a₃ hd ↦ by
        rw [erlangAJumpStep_eq_of_stepDelay_ne_top hd]; simp [add_tsub_cancel_left]) t

/-- Integral equation for the cumulative departure clock $A_2(t)$ when $a_{2,0} = 0$. -/
theorem erlangAPathClock₂_eq_integral {π₁ π₂ π₃ : Measure ℝ≥0}
    (hπ₁ : IsSimpleCountingMeasure π₁) (hπ₂ : IsSimpleCountingMeasure π₂)
    (hπ₃ : IsSimpleCountingMeasure π₃) (q₀ : ℕ) (r₁ mu theta C a₁₀ a₃₀ : ℝ≥0)
    (hC : 1 ≤ C) (t : ℝ≥0) :
    (erlangAPathClock₂ π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ 0 a₃₀ t : ℝ) = ∫ s in (0 : ℝ)..(t : ℝ),
      (depRate mu C (erlangAPathCount π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ 0 a₃₀ s.toNNReal) : ℝ) := by
  simpa using erlangAPathClock₂_eq_add_integral hπ₁ hπ₂ hπ₃ q₀ r₁ mu theta C a₁₀ 0 a₃₀ hC t

/-- Integral equation for the cumulative abandonment clock $A_3(t)$ when $a_{3,0} = 0$. -/
theorem erlangAPathClock₃_eq_integral {π₁ π₂ π₃ : Measure ℝ≥0}
    (hπ₁ : IsSimpleCountingMeasure π₁) (hπ₂ : IsSimpleCountingMeasure π₂)
    (hπ₃ : IsSimpleCountingMeasure π₃) (q₀ : ℕ) (r₁ mu theta C a₁₀ a₂₀ : ℝ≥0)
    (hC : 1 ≤ C) (t : ℝ≥0) :
    (erlangAPathClock₃ π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ 0 t : ℝ) = ∫ s in (0 : ℝ)..(t : ℝ),
      (abRate theta C (erlangAPathCount π₁ π₂ π₃ q₀ r₁ mu theta C a₁₀ a₂₀ 0 s.toNNReal) : ℝ) := by
  simpa using erlangAPathClock₃_eq_add_integral hπ₁ hπ₂ hπ₃ q₀ r₁ mu theta C a₁₀ a₂₀ 0 hC t

end Papers.arxiv_2308_04684
