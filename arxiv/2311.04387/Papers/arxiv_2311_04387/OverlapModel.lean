module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sergio Palomo and Jamol Pender,
"The Maximum Overlap Time in the M/M/1 Queue", arXiv:2311.04387 (v2),
https://arxiv.org/abs/2311.04387v1. Original paper copyright (c) 2023 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Probability.Queueing.LindleyRecursion
public import TauCeti.Probability.Distributions.AsymmetricLaplace.Basic
public import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Single-Server FIFO Overlap Model and Waiting-Time Indicator Representations

Lean 4 formalization under standard Lean axioms of the single-server first-in-first-out (FIFO)
sample-path overlap model, all-customer supremum reduction, waiting-time indicator
representations, and exponential service-minus-interarrival density from Sergio Palomo and Jamol
Pender, *The Maximum Overlap Time in the M/M/1 Queue* (`arXiv:2311.04387v2`,
<https://arxiv.org/abs/2311.04387v2>).

## Mathematical scope

1. **FIFO arrival, departure, and pairwise sojourn-interval overlap (`\label{Overlap_Model}`)**:
   cumulative arrival times `fifoArrivalTime`, FIFO departure times `fifoDepartureTime` driven by
   `lindleyWait`, pairwise sojourn-interval overlap `customerOverlap`, the ordered overlap formula
   `customerOverlap_of_le` (`\label{overlap_recursion}`), and back-to-back Lindley waiting-time
   identities (`customerOverlap_succ`, `customerOverlap_pred`).
2. **All-customer maximum overlap, adjacent overlaps, and $G/G/1$ indicator representations
   (`\label{Max_overlap}`, `\label{Min_overlap}`)**: all-customer supremum `maxOverlap`, adjacent
   overlap sequences `maxAdjOverlap` and `minAdjOverlap`, one-step overlap functions
   `maxOverlapFunc` and `minOverlapFunc`, FIFO reduction of the all-customer supremum to adjacent
   neighbors (`maxOverlap_eq_max_adj`, `maxOverlap_eq_maxAdjOverlap`), and indicator
   representations in terms of the Lindley waiting time (`maxOverlap_eq_indicator`,
   `minAdjOverlap_eq_indicator`).
3. **Exponential service-minus-interarrival density (`\label{Max_overlap}`)**: piecewise
   two-sided exponential density `expDiffPDFReal`, bridge to `asymmetricLaplacePDFReal`, and
   measure/density identification (`hasLaw_sub_expMeasure`, `hasPDF_sub_expMeasure`,
   `pdf_sub_expMeasure_ae_eq`) for independent exponential random variables.
4. **Concrete three-customer sample-path benchmark**: explicit verification when three consecutive
   customers simultaneously overlap in the queue.

## Main declarations

- `Papers.arxiv_2311_04387.fifoArrivalTime`, `Papers.arxiv_2311_04387.fifoDepartureTime`,
  `customerOverlap`: FIFO arrival/departure times and sojourn-interval overlap.
- `Papers.arxiv_2311_04387.customerOverlap_of_le`, `Papers.arxiv_2311_04387.customerOverlap_succ`,
  `Papers.arxiv_2311_04387.customerOverlap_pred`: ordered overlap formula and back-to-back Lindley
  waiting-time identities.
- `Papers.arxiv_2311_04387.maxOverlap`, `Papers.arxiv_2311_04387.maxAdjOverlap`,
  `Papers.arxiv_2311_04387.minAdjOverlap`, `Papers.arxiv_2311_04387.maxOverlapFunc`,
  `Papers.arxiv_2311_04387.minOverlapFunc`: all-customer and adjacent overlap functionals.
- `maxOverlap_eq_max_adj`, `maxOverlap_eq_maxAdjOverlap`,
  `maxOverlap_eq_maxOverlapFunc`, `maxOverlap_eq_indicator`,
  `Papers.arxiv_2311_04387.minAdjOverlap_eq_minOverlapFunc`,
  `minAdjOverlap_eq_indicator`: FIFO supremum reduction and indicator formulas.
- `Papers.arxiv_2311_04387.expDiffPDFReal`, `Papers.arxiv_2311_04387.hasLaw_sub_expMeasure`,
  `hasPDF_sub_expMeasure`, `pdf_sub_expMeasure_ae_eq`:
  law and Lebesgue density of an exponential difference.

## Source correspondence

All line references below refer to `Maximum_Overlap.tex` (`arXiv:2311.04387v2`):
- Section 2 (`\label{Overlap_Model}`, lines 142–170) and `\label{overlap_recursion}` (line 146):
  `fifoArrivalTime`, `fifoDepartureTime`, `customerOverlap`, `customerOverlap_of_le`,
  `max_fifoDepartureTime_sub_fifoArrivalTime_succ`,
  `max_fifoDepartureTime_pred_sub_fifoArrivalTime`, `customerOverlap_succ`,
  `customerOverlap_pred`.
- Section 3 (`\label{Max_overlap}`, Proposition at lines 176–192, displayed equation at line 179):
  `maxOverlap`, `maxAdjOverlap`, `maxOverlapFunc`, `maxOverlapFunc_eq_max_add_sub`,
  `maxOverlapFunc_eq_indicator`, `maxOverlapFunc_rv_eq_indicator`,
  `customerOverlap_le_max_adj`, `maxOverlap_eq_max_adj`, `maxOverlap_eq_maxAdjOverlap`,
  `maxOverlap_eq_maxOverlapFunc`, `maxOverlap_eq_indicator`, `maxAdjOverlap_eq_maxOverlapFunc`,
  `maxAdjOverlap_eq_indicator`.
- Section 3 (`\label{Max_overlap}`, Lemma at lines 196–208, displayed density at lines 199–203):
  `expDiffPDFReal`, `expDiffPDFReal_eq_asymmetricLaplacePDFReal`, `hasLaw_sub_expMeasure`,
  `hasPDF_sub_expMeasure`, `pdf_sub_expMeasure_ae_eq`.
- Section 4 (`\label{Min_overlap}`, Proposition at lines 296–312, displayed equation at line 299):
  `minAdjOverlap`, `minOverlapFunc`, `minOverlapFunc_eq_indicator`,
  `minOverlapFunc_rv_eq_indicator`, `minAdjOverlap_eq_minOverlapFunc`,
  `minAdjOverlap_eq_indicator`, `min_customerOverlap_adj_eq_indicator`.

## Implementation notes

Customers are $0$-indexed (`n : ℕ`) with `fifoArrivalTime A n = ∑ i < n, A i`, matching
`lindleyWait w₀ S A n` where $W_{n+1} = \max(0, W_n + S_n - A_n)$. For `1 ≤ n`, customer `n` has
both predecessor `n - 1` and successor `n + 1`, so `maxOverlap_eq_max_adj` reduces the all-customer
supremum `maxOverlap` to adjacent overlaps; `maxAdjOverlap` and `minAdjOverlap` include the initial
boundary $\max(0, w_0)$ at `n = 0` so the waiting-time indicator identities hold for all `n : ℕ`.

-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Papers.arxiv_2311_04387

/-! ### 1. FIFO Queue Arrival, Departure, and Pairwise Sojourn-Interval Overlap -/

section FifoQueueAndOverlap

/-- Cumulative arrival time $\tau_n = \sum_{i=0}^{n-1} A_i$ of customer `n` in a single-server
queue with inter-arrival sequence `A : ℕ → ℝ` (with $\tau_0 = 0$). -/
noncomputable def fifoArrivalTime (A : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, A i

/-- Definitional formula for `ProbabilityTheory.fifoArrivalTime`. -/
theorem fifoArrivalTime_def (A : ℕ → ℝ) (n : ℕ) :
    fifoArrivalTime A n = ∑ i ∈ Finset.range n, A i := rfl

@[simp, grind =]
theorem fifoArrivalTime_zero (A : ℕ → ℝ) : fifoArrivalTime A 0 = 0 := by
  simp [fifoArrivalTime_def]

@[simp, grind =]
theorem fifoArrivalTime_succ (A : ℕ → ℝ) (n : ℕ) :
    fifoArrivalTime A (n + 1) = fifoArrivalTime A n + A n :=
  Finset.sum_range_succ A n

/-- If all inter-arrival times are nonnegative, `fifoArrivalTime A` is monotone. -/
theorem monotone_fifoArrivalTime {A : ℕ → ℝ} (hA : ∀ i, 0 ≤ A i) :
    Monotone (fifoArrivalTime A) :=
  monotone_nat_of_le_succ fun n ↦ by
    rw [fifoArrivalTime_succ]
    linarith [hA n]

/-- Measurability of `fifoArrivalTime` driven by measurable inter-arrival variables
`(A k)_{k < n}`. -/
theorem measurable_fifoArrivalTime {Ω : Type*} [MeasurableSpace Ω] {A : ℕ → Ω → ℝ} {n : ℕ}
    (hA : ∀ k < n, Measurable (A k)) :
    Measurable (fun ω ↦ fifoArrivalTime (fun i ↦ A i ω) n) := by
  induction n with
  | zero => simp [fifoArrivalTime_zero]
  | succ n ih =>
    simp only [fifoArrivalTime_succ]
    exact (ih fun k hk ↦ hA k (Nat.lt_succ_of_lt hk)).add (hA n (Nat.lt_succ_self n))

/-- Departure time $D_n = \tau_n + W_n + S_n$ of customer `n` in a single-server FIFO queue with
initial wait `w₀`, service sequence `S`, and inter-arrival sequence `A`. -/
noncomputable def fifoDepartureTime (w₀ : ℝ) (S A : ℕ → ℝ) (n : ℕ) : ℝ :=
  fifoArrivalTime A n + lindleyWait w₀ S A n + S n

/-- Definitional formula for `ProbabilityTheory.fifoDepartureTime`. -/
theorem fifoDepartureTime_def (w₀ : ℝ) (S A : ℕ → ℝ) (n : ℕ) :
    fifoDepartureTime w₀ S A n = fifoArrivalTime A n + lindleyWait w₀ S A n + S n := rfl

@[simp, grind =]
theorem fifoDepartureTime_zero (w₀ : ℝ) (S A : ℕ → ℝ) :
    fifoDepartureTime w₀ S A 0 = w₀ + S 0 := by
  simp [fifoDepartureTime_def]

/-- Exact FIFO departure recursion: customer `n + 1` enters service at
`max (fifoDepartureTime w₀ S A n) (fifoArrivalTime A (n + 1))` and departs `S (n + 1)` time units
later. -/
theorem fifoDepartureTime_succ_eq_max (w₀ : ℝ) (S A : ℕ → ℝ) (n : ℕ) :
    fifoDepartureTime w₀ S A (n + 1) =
      max (fifoDepartureTime w₀ S A n) (fifoArrivalTime A (n + 1)) + S (n + 1) := by
  simp only [fifoDepartureTime_def, fifoArrivalTime_succ, lindleyWait_succ]
  rcases le_total 0 (lindleyWait w₀ S A n + S n - A n) with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]
    ring
  · rw [max_eq_left h, max_eq_right (by linarith)]
    ring

/-- If customer `n + 1` has nonnegative service time `0 ≤ S (n + 1)`, then customer `n` departs no
later than customer `n + 1`. -/
theorem fifoDepartureTime_le_succ (w₀ : ℝ) (S A : ℕ → ℝ) {n : ℕ} (hS : 0 ≤ S (n + 1)) :
    fifoDepartureTime w₀ S A n ≤ fifoDepartureTime w₀ S A (n + 1) := by
  rw [fifoDepartureTime_succ_eq_max]
  linarith [le_max_left (fifoDepartureTime w₀ S A n) (fifoArrivalTime A (n + 1))]

/-- If all service times are nonnegative, `fifoDepartureTime w₀ S A` is monotone in the customer
index (FIFO departure ordering). -/
theorem monotone_fifoDepartureTime (w₀ : ℝ) {S : ℕ → ℝ} (hS : ∀ i, 0 ≤ S i) (A : ℕ → ℝ) :
    Monotone (fifoDepartureTime w₀ S A) :=
  monotone_nat_of_le_succ fun n ↦ fifoDepartureTime_le_succ w₀ S A (hS (n + 1))

/-- If the initial wait `w₀` and all service times are nonnegative, every customer departs at or
after their arrival time. -/
theorem fifoArrivalTime_le_fifoDepartureTime {w₀ : ℝ} (hw₀ : 0 ≤ w₀) {S : ℕ → ℝ}
    (hS : ∀ i, 0 ≤ S i) (A : ℕ → ℝ) (n : ℕ) :
    fifoArrivalTime A n ≤ fifoDepartureTime w₀ S A n := by
  rw [fifoDepartureTime_def]
  linarith [lindleyWait_nonneg hw₀ S A n, hS n]

/-- Measurability of `fifoDepartureTime` driven by measurable `w₀`, `(S k)_{k ≤ n}`, and
`(A k)_{k < n}`. -/
theorem measurable_fifoDepartureTime {Ω : Type*} [MeasurableSpace Ω]
    {w₀ : Ω → ℝ} {S A : ℕ → Ω → ℝ} {n : ℕ}
    (hw₀ : Measurable w₀) (hS : ∀ k ≤ n, Measurable (S k)) (hA : ∀ k < n, Measurable (A k)) :
    Measurable (fun ω ↦ fifoDepartureTime (w₀ ω) (fun i ↦ S i ω) (fun i ↦ A i ω) n) := by
  simp only [fifoDepartureTime_def]
  exact ((measurable_fifoArrivalTime hA).add
    (measurable_lindleyWait hw₀ (fun k hk ↦ hS k (Nat.le_of_lt hk)) hA)).add (hS n le_rfl)

/-- Pairwise sojourn-interval overlap $O_{m,k} = \max(0, \min(D_m, D_k) - \max(\tau_m, \tau_k))$
measuring the exact intersection length of customer `m`'s sojourn interval $[\tau_m, D_m]$ and
customer `k`'s sojourn interval $[\tau_k, D_k]$. -/
noncomputable def customerOverlap (w₀ : ℝ) (S A : ℕ → ℝ) (m k : ℕ) : ℝ :=
  max 0 (min (fifoDepartureTime w₀ S A m) (fifoDepartureTime w₀ S A k) -
    max (fifoArrivalTime A m) (fifoArrivalTime A k))

/-- Definitional formula for `ProbabilityTheory.customerOverlap`. -/
theorem customerOverlap_def (w₀ : ℝ) (S A : ℕ → ℝ) (m k : ℕ) :
    customerOverlap w₀ S A m k =
      max 0 (min (fifoDepartureTime w₀ S A m) (fifoDepartureTime w₀ S A k) -
        max (fifoArrivalTime A m) (fifoArrivalTime A k)) := rfl

/-- Pairwise overlap time is symmetric in the two customer indices. -/
theorem customerOverlap_comm (w₀ : ℝ) (S A : ℕ → ℝ) (m k : ℕ) :
    customerOverlap w₀ S A m k = customerOverlap w₀ S A k m := by
  simp only [customerOverlap_def, min_comm (fifoDepartureTime w₀ S A m),
    max_comm (fifoArrivalTime A m)]

/-- Pairwise overlap time is unconditionally nonnegative. -/
theorem customerOverlap_nonneg (w₀ : ℝ) (S A : ℕ → ℝ) (m k : ℕ) :
    0 ≤ customerOverlap w₀ S A m k :=
  le_max_left 0 _

/-- Pairwise overlap of customer `n` with any customer `k` never exceeds customer `n`'s own
nonnegative sojourn duration `max 0 (D_n - τ_n)`. -/
theorem customerOverlap_le_self_sojourn (w₀ : ℝ) (S A : ℕ → ℝ) (n k : ℕ) :
    customerOverlap w₀ S A n k ≤ max 0 (fifoDepartureTime w₀ S A n - fifoArrivalTime A n) := by
  rw [customerOverlap_def]
  refine max_le_max_left 0 ?_
  linarith [min_le_left (fifoDepartureTime w₀ S A n) (fifoDepartureTime w₀ S A k),
    le_max_left (fifoArrivalTime A n) (fifoArrivalTime A k)]

/-- The set of overlaps of customer `n` with all other customers `k ≠ n` is unconditionally bounded
above. -/
theorem bddAbove_image_customerOverlap_ne (w₀ : ℝ) (S A : ℕ → ℝ) (n : ℕ) :
    BddAbove (customerOverlap w₀ S A n '' {k : ℕ | k ≠ n}) := by
  refine ⟨max 0 (fifoDepartureTime w₀ S A n - fifoArrivalTime A n), ?_⟩
  rintro _ ⟨k, -, rfl⟩
  exact customerOverlap_le_self_sojourn w₀ S A n k

/-- The set of overlaps of customer `n` with all other customers `k ≠ n` is unconditionally
nonempty. -/
theorem nonempty_image_customerOverlap_ne (w₀ : ℝ) (S A : ℕ → ℝ) (n : ℕ) :
    (customerOverlap w₀ S A n '' {k : ℕ | k ≠ n}).Nonempty :=
  ⟨customerOverlap w₀ S A n (n + 1), ⟨n + 1, Nat.succ_ne_self n, rfl⟩⟩

/-- Ordered FIFO overlap formula: when all service and inter-arrival times are nonnegative and
`m ≤ k`, the overlap of customers `m` and `k` reduces to
`max (fifoDepartureTime w₀ S A m - fifoArrivalTime A k) 0`. -/
theorem customerOverlap_of_le (w₀ : ℝ) {S A : ℕ → ℝ} (hS : ∀ i, 0 ≤ S i) (hA : ∀ i, 0 ≤ A i)
    {m k : ℕ} (hmk : m ≤ k) :
    customerOverlap w₀ S A m k = max (fifoDepartureTime w₀ S A m - fifoArrivalTime A k) 0 := by
  rw [customerOverlap_def, min_eq_left (monotone_fifoDepartureTime w₀ hS A hmk),
    max_eq_right (monotone_fifoArrivalTime hA hmk), max_comm]

/-- Unconditional algebraic identity linking the excess of customer `n`'s departure over customer
`n + 1`'s arrival to the Lindley waiting time `lindleyWait w₀ S A (n + 1)`. -/
theorem max_fifoDepartureTime_sub_fifoArrivalTime_succ (w₀ : ℝ) (S A : ℕ → ℝ) (n : ℕ) :
    max (fifoDepartureTime w₀ S A n - fifoArrivalTime A (n + 1)) 0 =
      lindleyWait w₀ S A (n + 1) := by
  rw [fifoDepartureTime_def, fifoArrivalTime_succ, lindleyWait_succ, max_comm]
  congr 1
  ring

/-- Unconditional algebraic identity for `1 ≤ n` linking the excess of customer `n - 1`'s
departure over customer `n`'s arrival to `lindleyWait w₀ S A n`. -/
theorem max_fifoDepartureTime_pred_sub_fifoArrivalTime (w₀ : ℝ) (S A : ℕ → ℝ) {n : ℕ}
    (hn : 1 ≤ n) :
    max (fifoDepartureTime w₀ S A (n - 1) - fifoArrivalTime A n) 0 =
      lindleyWait w₀ S A n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa using max_fifoDepartureTime_sub_fifoArrivalTime_succ w₀ S A m

/-- Back-to-back geometric overlap identity: under `0 ≤ A n` and `0 ≤ S (n + 1)`, the overlap time
between customers `n` and `n + 1` equals the Lindley waiting time `lindleyWait w₀ S A (n + 1)`. -/
theorem customerOverlap_succ (w₀ : ℝ) {S A : ℕ → ℝ} {n : ℕ} (hAn : 0 ≤ A n)
    (hSn1 : 0 ≤ S (n + 1)) :
    customerOverlap w₀ S A n (n + 1) = lindleyWait w₀ S A (n + 1) := by
  have htau : fifoArrivalTime A n ≤ fifoArrivalTime A (n + 1) := by
    rw [fifoArrivalTime_succ]; linarith
  rw [customerOverlap_def, min_eq_left (fifoDepartureTime_le_succ w₀ S A hSn1),
    max_eq_right htau, max_comm, max_fifoDepartureTime_sub_fifoArrivalTime_succ]

/-- Back-to-back geometric overlap identity with the preceding customer: for `1 ≤ n`, under
`0 ≤ A (n - 1)` and `0 ≤ S n`, the overlap time between customers `n - 1` and `n` equals
`lindleyWait w₀ S A n`. -/
theorem customerOverlap_pred (w₀ : ℝ) {S A : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hAn : 0 ≤ A (n - 1)) (hSn : 0 ≤ S n) :
    customerOverlap w₀ S A (n - 1) n = lindleyWait w₀ S A n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa using customerOverlap_succ w₀ hAn hSn

end FifoQueueAndOverlap

/-! ### 2. All-Customer Maximum Overlap, Adjacent Overlaps, and Indicator Representations -/

section MaxAndMinOverlap

/-- Maximum overlap time $M_n = \sup_{k \neq n} O_{n,k}$ of customer `n` across all other customers
in the single-server FIFO queue. -/
noncomputable def maxOverlap (w₀ : ℝ) (S A : ℕ → ℝ) (n : ℕ) : ℝ :=
  sSup (customerOverlap w₀ S A n '' {k : ℕ | k ≠ n})

/-- Definitional formula for `ProbabilityTheory.maxOverlap`. -/
theorem maxOverlap_def (w₀ : ℝ) (S A : ℕ → ℝ) (n : ℕ) :
    maxOverlap w₀ S A n = sSup (customerOverlap w₀ S A n '' {k : ℕ | k ≠ n}) := rfl

/-- Adjacent maximum overlap sequence: `max (max 0 w₀) O_{0,1}` at `n = 0`, and
`max O_{n,n+1} O_{n+1,n+2}` for customer `n + 1`. -/
noncomputable def maxAdjOverlap (w₀ : ℝ) (S A : ℕ → ℝ) : ℕ → ℝ
  | 0 => max (max 0 w₀) (customerOverlap w₀ S A 0 1)
  | n + 1 => max (customerOverlap w₀ S A n (n + 1)) (customerOverlap w₀ S A (n + 1) (n + 2))

/-- Definitional case split for `ProbabilityTheory.maxAdjOverlap`. -/
theorem maxAdjOverlap_def (w₀ : ℝ) (S A : ℕ → ℝ) (n : ℕ) :
    maxAdjOverlap w₀ S A n = match n with
      | 0 => max (max 0 w₀) (customerOverlap w₀ S A 0 1)
      | k + 1 => max (customerOverlap w₀ S A k (k + 1))
          (customerOverlap w₀ S A (k + 1) (k + 2)) := by
  cases n <;> rfl

@[simp, grind =]
theorem maxAdjOverlap_zero (w₀ : ℝ) (S A : ℕ → ℝ) :
    maxAdjOverlap w₀ S A 0 = max (max 0 w₀) (customerOverlap w₀ S A 0 1) := rfl

@[simp, grind =]
theorem maxAdjOverlap_succ (w₀ : ℝ) (S A : ℕ → ℝ) (n : ℕ) :
    maxAdjOverlap w₀ S A (n + 1) =
      max (customerOverlap w₀ S A n (n + 1)) (customerOverlap w₀ S A (n + 1) (n + 2)) := rfl

/-- Adjacent minimum overlap sequence: `min (max 0 w₀) O_{0,1}` at `n = 0`, and
`min O_{n,n+1} O_{n+1,n+2}` for customer `n + 1`. -/
noncomputable def minAdjOverlap (w₀ : ℝ) (S A : ℕ → ℝ) : ℕ → ℝ
  | 0 => min (max 0 w₀) (customerOverlap w₀ S A 0 1)
  | n + 1 => min (customerOverlap w₀ S A n (n + 1)) (customerOverlap w₀ S A (n + 1) (n + 2))

/-- Definitional case split for `ProbabilityTheory.minAdjOverlap`. -/
theorem minAdjOverlap_def (w₀ : ℝ) (S A : ℕ → ℝ) (n : ℕ) :
    minAdjOverlap w₀ S A n = match n with
      | 0 => min (max 0 w₀) (customerOverlap w₀ S A 0 1)
      | k + 1 => min (customerOverlap w₀ S A k (k + 1))
          (customerOverlap w₀ S A (k + 1) (k + 2)) := by
  cases n <;> rfl

@[simp, grind =]
theorem minAdjOverlap_zero (w₀ : ℝ) (S A : ℕ → ℝ) :
    minAdjOverlap w₀ S A 0 = min (max 0 w₀) (customerOverlap w₀ S A 0 1) := rfl

@[simp, grind =]
theorem minAdjOverlap_succ (w₀ : ℝ) (S A : ℕ → ℝ) (n : ℕ) :
    minAdjOverlap w₀ S A (n + 1) =
      min (customerOverlap w₀ S A n (n + 1)) (customerOverlap w₀ S A (n + 1) (n + 2)) := rfl

/-- One-step maximum overlap functional `(w, s, a) ↦ max w (max (w + s - a) 0)` mapping a
customer's waiting time `w`, service time `s`, and next inter-arrival time `a` to the maximum
overlap with adjacent customers. -/
noncomputable def maxOverlapFunc (w s a : ℝ) : ℝ :=
  max w (max (w + s - a) 0)

/-- Definitional formula for `ProbabilityTheory.maxOverlapFunc`. -/
theorem maxOverlapFunc_def (w s a : ℝ) :
    maxOverlapFunc w s a = max w (max (w + s - a) 0) := rfl

@[simp, grind =]
theorem maxOverlapFunc_apply (w s a : ℝ) :
    maxOverlapFunc w s a = max w (max (w + s - a) 0) := rfl

/-- One-step minimum adjacent overlap functional `(w, s, a) ↦ min w (max (w + s - a) 0)` mapping a
customer's waiting time `w`, service time `s`, and next inter-arrival time `a` to the minimum
overlap with adjacent customers. -/
noncomputable def minOverlapFunc (w s a : ℝ) : ℝ :=
  min w (max (w + s - a) 0)

/-- Definitional formula for `ProbabilityTheory.minOverlapFunc`. -/
theorem minOverlapFunc_def (w s a : ℝ) :
    minOverlapFunc w s a = min w (max (w + s - a) 0) := rfl

@[simp, grind =]
theorem minOverlapFunc_apply (w s a : ℝ) :
    minOverlapFunc w s a = min w (max (w + s - a) 0) := rfl

/-- Joint measurability of `maxOverlapFunc` on `ℝ × ℝ × ℝ`. -/
@[fun_prop]
theorem measurable_uncurry_maxOverlapFunc :
    Measurable (fun p : ℝ × ℝ × ℝ ↦ maxOverlapFunc p.1 p.2.1 p.2.2) := by
  simp only [maxOverlapFunc_def]
  fun_prop

/-- Measurability of `maxOverlapFunc` applied to three measurable real functions. -/
@[fun_prop]
theorem measurable_maxOverlapFunc {Ω : Type*} [MeasurableSpace Ω] {W S A : Ω → ℝ}
    (hW : Measurable W) (hS : Measurable S) (hA : Measurable A) :
    Measurable (fun ω ↦ maxOverlapFunc (W ω) (S ω) (A ω)) :=
  measurable_uncurry_maxOverlapFunc.comp (hW.prodMk (hS.prodMk hA))

/-- Joint measurability of `minOverlapFunc` on `ℝ × ℝ × ℝ`. -/
@[fun_prop]
theorem measurable_uncurry_minOverlapFunc :
    Measurable (fun p : ℝ × ℝ × ℝ ↦ minOverlapFunc p.1 p.2.1 p.2.2) := by
  simp only [minOverlapFunc_def]
  fun_prop

/-- Measurability of `minOverlapFunc` applied to three measurable real functions. -/
@[fun_prop]
theorem measurable_minOverlapFunc {Ω : Type*} [MeasurableSpace Ω] {W S A : Ω → ℝ}
    (hW : Measurable W) (hS : Measurable S) (hA : Measurable A) :
    Measurable (fun ω ↦ minOverlapFunc (W ω) (S ω) (A ω)) :=
  measurable_uncurry_minOverlapFunc.comp (hW.prodMk (hS.prodMk hA))

/-- When `0 ≤ w`, the inner positive part in `maxOverlapFunc w s a` is absorbed by `max w ·`,
giving `max w (w + s - a)`. -/
theorem maxOverlapFunc_eq_max_add_sub {w : ℝ} (hw : 0 ≤ w) (s a : ℝ) :
    maxOverlapFunc w s a = max w (w + s - a) := by
  rw [maxOverlapFunc_def, ← max_assoc, max_comm w (w + s - a), max_assoc, max_eq_left hw,
    max_comm]

/-- Conditional (`if ... then ... else`) decomposition of `maxOverlapFunc w s a` for `0 ≤ w`. -/
theorem maxOverlapFunc_eq_ite {w : ℝ} (hw : 0 ≤ w) (s a : ℝ) :
    maxOverlapFunc w s a = if s < a then w else w + s - a := by
  rw [maxOverlapFunc_eq_max_add_sub hw]
  split_ifs with h
  · exact max_eq_left (by linarith)
  · exact max_eq_right (by linarith)

/-- Indicator decomposition of `maxOverlapFunc w s a` for `0 ≤ w` on `ℝ × ℝ`:
`w * 1_{s < a} + (w + s - a) * 1_{a ≤ s}`. -/
theorem maxOverlapFunc_eq_indicator {w : ℝ} (hw : 0 ≤ w) (s a : ℝ) :
    maxOverlapFunc w s a =
      w * ({p : ℝ × ℝ | p.1 < p.2}.indicator 1 (s, a)) +
        (w + s - a) * ({p : ℝ × ℝ | p.2 ≤ p.1}.indicator 1 (s, a)) := by
  rw [maxOverlapFunc_eq_ite hw]
  by_cases h : s < a
  · have hnot : ¬ a ≤ s := not_le_of_gt h
    simp [Set.indicator, h, hnot]
  · have hle : a ≤ s := le_of_not_gt h
    simp [Set.indicator, h, hle]

/-- Sample-path random-variable indicator representation of `maxOverlapFunc (W ω) (S ω) (A ω)`
whenever `0 ≤ W ω`:
`W ω * 1_{S < A}(ω) + (W ω + S ω - A ω) * 1_{A ≤ S}(ω)`. -/
theorem maxOverlapFunc_rv_eq_indicator {Ω : Type*} (W S A : Ω → ℝ) {ω : Ω} (hW : 0 ≤ W ω) :
    maxOverlapFunc (W ω) (S ω) (A ω) =
      W ω * ({ω' : Ω | S ω' < A ω'}.indicator 1 ω) +
        (W ω + S ω - A ω) * ({ω' : Ω | A ω' ≤ S ω'}.indicator 1 ω) := by
  rw [maxOverlapFunc_eq_ite hW]
  by_cases h : S ω < A ω
  · have hnot : ¬ A ω ≤ S ω := not_le_of_gt h
    simp [Set.indicator, h, hnot]
  · have hle : A ω ≤ S ω := le_of_not_gt h
    simp [Set.indicator, h, hle]

/-- Conditional (`if ... then ... else`) decomposition of `minOverlapFunc w s a` for `0 ≤ w`. -/
theorem minOverlapFunc_eq_ite {w : ℝ} (hw : 0 ≤ w) (s a : ℝ) :
    minOverlapFunc w s a = if a ≤ s then w else max (w + s - a) 0 := by
  rw [minOverlapFunc_def]
  split_ifs with h
  · exact min_eq_left ((le_add_of_nonneg_right (sub_nonneg.mpr h)).trans
      (by rw [add_sub_assoc]; exact le_max_left _ 0))
  · exact min_eq_right (max_le (by linarith) hw)

/-- Indicator decomposition of `minOverlapFunc w s a` for `0 ≤ w` on `ℝ × ℝ`:
`w * 1_{a ≤ s} + max (w + s - a) 0 * 1_{s < a}`. -/
theorem minOverlapFunc_eq_indicator {w : ℝ} (hw : 0 ≤ w) (s a : ℝ) :
    minOverlapFunc w s a =
      w * ({p : ℝ × ℝ | p.2 ≤ p.1}.indicator 1 (s, a)) +
        max (w + s - a) 0 * ({p : ℝ × ℝ | p.1 < p.2}.indicator 1 (s, a)) := by
  rw [minOverlapFunc_eq_ite hw]
  by_cases h : a ≤ s
  · have hnot : ¬ s < a := not_lt_of_ge h
    simp [Set.indicator, h, hnot]
  · have hlt : s < a := lt_of_not_ge h
    simp [Set.indicator, h, hlt]

/-- Sample-path random-variable indicator representation of `minOverlapFunc (W ω) (S ω) (A ω)`
whenever `0 ≤ W ω`:
`W ω * 1_{A ≤ S}(ω) + max (W ω + S ω - A ω) 0 * 1_{S < A}(ω)`. -/
theorem minOverlapFunc_rv_eq_indicator {Ω : Type*} (W S A : Ω → ℝ) {ω : Ω} (hW : 0 ≤ W ω) :
    minOverlapFunc (W ω) (S ω) (A ω) =
      W ω * ({ω' : Ω | A ω' ≤ S ω'}.indicator 1 ω) +
        max (W ω + S ω - A ω) 0 * ({ω' : Ω | S ω' < A ω'}.indicator 1 ω) := by
  rw [minOverlapFunc_eq_ite hW]
  by_cases h : A ω ≤ S ω
  · have hnot : ¬ S ω < A ω := not_lt_of_ge h
    simp [Set.indicator, h, hnot]
  · have hlt : S ω < A ω := lt_of_not_ge h
    simp [Set.indicator, h, hlt]

/-- FIFO neighbor domination: when service and inter-arrival times are nonnegative, for any
customer `1 ≤ n` and any other customer `k ≠ n`, the pairwise overlap `customerOverlap w₀ S A n k`
is bounded above by the maximum of the two adjacent overlaps `O_{n-1,n}` and `O_{n,n+1}`. -/
theorem customerOverlap_le_max_adj (w₀ : ℝ) {S A : ℕ → ℝ} (hS : ∀ i, 0 ≤ S i)
    (hA : ∀ i, 0 ≤ A i) {n k : ℕ} (hn : 1 ≤ n) (hk : k ≠ n) :
    customerOverlap w₀ S A n k ≤
      max (customerOverlap w₀ S A (n - 1) n) (customerOverlap w₀ S A n (n + 1)) := by
  rcases lt_trichotomy k n with hlt | rfl | hgt
  · have hkn1 : k ≤ n - 1 := Nat.le_sub_one_of_lt hlt
    have hle : customerOverlap w₀ S A n k ≤ customerOverlap w₀ S A (n - 1) n := by
      rw [customerOverlap_comm, customerOverlap_of_le w₀ hS hA hlt.le,
        customerOverlap_of_le w₀ hS hA (Nat.sub_le n 1)]
      exact max_le_max_right 0 (sub_le_sub_right (monotone_fifoDepartureTime w₀ hS A hkn1) _)
    exact hle.trans (le_max_left _ _)
  · exact absurd rfl hk
  · have hn1k : n + 1 ≤ k := Nat.succ_le_of_lt hgt
    have hle : customerOverlap w₀ S A n k ≤ customerOverlap w₀ S A n (n + 1) := by
      rw [customerOverlap_of_le w₀ hS hA hgt.le,
        customerOverlap_of_le w₀ hS hA (Nat.le_succ n)]
      exact max_le_max_right 0 (sub_le_sub_left (monotone_fifoArrivalTime hA hn1k) _)
    exact hle.trans (le_max_right _ _)

/-- FIFO all-customer supremum reduction: for `1 ≤ n` under nonnegative service and inter-arrival
times, customer `n`'s maximum overlap over all `k ≠ n` equals the maximum of the two adjacent
overlaps `max O_{n-1,n} O_{n,n+1}`. -/
theorem maxOverlap_eq_max_adj (w₀ : ℝ) {S A : ℕ → ℝ} (hS : ∀ i, 0 ≤ S i) (hA : ∀ i, 0 ≤ A i)
    {n : ℕ} (hn : 1 ≤ n) :
    maxOverlap w₀ S A n =
      max (customerOverlap w₀ S A (n - 1) n) (customerOverlap w₀ S A n (n + 1)) := by
  rw [maxOverlap_def]
  refine le_antisymm ?_ (max_le ?_ ?_)
  · refine csSup_le (nonempty_image_customerOverlap_ne w₀ S A n) ?_
    rintro _ ⟨k, hkn, rfl⟩
    exact customerOverlap_le_max_adj w₀ hS hA hn hkn
  · rw [customerOverlap_comm w₀ S A (n - 1) n]
    have hne : n - 1 ≠ n := Nat.sub_one_lt_of_lt hn |>.ne
    exact le_csSup (bddAbove_image_customerOverlap_ne w₀ S A n) ⟨n - 1, hne, rfl⟩
  · exact le_csSup (bddAbove_image_customerOverlap_ne w₀ S A n)
      ⟨n + 1, Nat.succ_ne_self n, rfl⟩

/-- For `1 ≤ n` under nonnegative service and inter-arrival times, the all-customer supremum
`maxOverlap w₀ S A n` agrees with `maxAdjOverlap w₀ S A n`. -/
theorem maxOverlap_eq_maxAdjOverlap (w₀ : ℝ) {S A : ℕ → ℝ} (hS : ∀ i, 0 ≤ S i)
    (hA : ∀ i, 0 ≤ A i) {n : ℕ} (hn : 1 ≤ n) :
    maxOverlap w₀ S A n = maxAdjOverlap w₀ S A n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa using maxOverlap_eq_max_adj w₀ hS hA (Nat.le_add_left 1 m)

/-- Waiting-time functional representation of `maxAdjOverlap w₀ S A n` for all `n : ℕ` when
`0 ≤ w₀`, `∀ i, 0 ≤ S i`, and `∀ i, 0 ≤ A i`. -/
theorem maxAdjOverlap_eq_maxOverlapFunc {w₀ : ℝ} (hw₀ : 0 ≤ w₀) {S A : ℕ → ℝ}
    (hS : ∀ i, 0 ≤ S i) (hA : ∀ i, 0 ≤ A i) (n : ℕ) :
    maxAdjOverlap w₀ S A n = maxOverlapFunc (lindleyWait w₀ S A n) (S n) (A n) := by
  cases n with
  | zero =>
    rw [maxAdjOverlap_zero, max_eq_right hw₀, customerOverlap_succ w₀ (hA 0) (hS 1),
      lindleyWait_succ, lindleyWait_zero, max_comm 0, maxOverlapFunc_def]
  | succ m =>
    rw [maxAdjOverlap_succ, customerOverlap_succ w₀ (hA m) (hS (m + 1)),
      customerOverlap_succ w₀ (hA (m + 1)) (hS (m + 2)), lindleyWait_succ w₀ S A (m + 1),
      max_comm 0, maxOverlapFunc_def]

/-- Waiting-time indicator representation of `maxAdjOverlap w₀ S A n` for all `n : ℕ` when
`0 ≤ w₀`, `∀ i, 0 ≤ S i`, and `∀ i, 0 ≤ A i`. -/
theorem maxAdjOverlap_eq_indicator {w₀ : ℝ} (hw₀ : 0 ≤ w₀) {S A : ℕ → ℝ}
    (hS : ∀ i, 0 ≤ S i) (hA : ∀ i, 0 ≤ A i) (n : ℕ) :
    maxAdjOverlap w₀ S A n =
      lindleyWait w₀ S A n * ({p : ℝ × ℝ | p.1 < p.2}.indicator 1 (S n, A n)) +
        (lindleyWait w₀ S A n + S n - A n) *
          ({p : ℝ × ℝ | p.2 ≤ p.1}.indicator 1 (S n, A n)) := by
  rw [maxAdjOverlap_eq_maxOverlapFunc hw₀ hS hA n,
    maxOverlapFunc_eq_indicator (lindleyWait_nonneg hw₀ S A n)]

/-- Waiting-time functional representation of the all-customer maximum overlap `maxOverlap w₀ S A n`
in a $G/G/1$ FIFO queue (`1 ≤ n`, `0 ≤ w₀`, `∀ i, 0 ≤ S i`, `∀ i, 0 ≤ A i`). -/
theorem maxOverlap_eq_maxOverlapFunc {w₀ : ℝ} (hw₀ : 0 ≤ w₀) {S A : ℕ → ℝ}
    (hS : ∀ i, 0 ≤ S i) (hA : ∀ i, 0 ≤ A i) {n : ℕ} (hn : 1 ≤ n) :
    maxOverlap w₀ S A n = maxOverlapFunc (lindleyWait w₀ S A n) (S n) (A n) := by
  rw [maxOverlap_eq_maxAdjOverlap w₀ hS hA hn, maxAdjOverlap_eq_maxOverlapFunc hw₀ hS hA n]

/-- Waiting-time indicator representation of the all-customer maximum overlap `maxOverlap w₀ S A n`
in a $G/G/1$ FIFO queue (`1 ≤ n`, `0 ≤ w₀`, `∀ i, 0 ≤ S i`, `∀ i, 0 ≤ A i`):
$M_n = W_n \mathbf{1}_{S_n < A_n} + (W_n + S_n - A_n) \mathbf{1}_{A_n \le S_n}$. -/
theorem maxOverlap_eq_indicator {w₀ : ℝ} (hw₀ : 0 ≤ w₀) {S A : ℕ → ℝ}
    (hS : ∀ i, 0 ≤ S i) (hA : ∀ i, 0 ≤ A i) {n : ℕ} (hn : 1 ≤ n) :
    maxOverlap w₀ S A n =
      lindleyWait w₀ S A n * ({p : ℝ × ℝ | p.1 < p.2}.indicator 1 (S n, A n)) +
        (lindleyWait w₀ S A n + S n - A n) *
          ({p : ℝ × ℝ | p.2 ≤ p.1}.indicator 1 (S n, A n)) := by
  rw [maxOverlap_eq_maxOverlapFunc hw₀ hS hA hn,
    maxOverlapFunc_eq_indicator (lindleyWait_nonneg hw₀ S A n)]

/-- Waiting-time functional representation of `minAdjOverlap w₀ S A n` for all `n : ℕ` when
`0 ≤ w₀`, `∀ i, 0 ≤ S i`, and `∀ i, 0 ≤ A i`. -/
theorem minAdjOverlap_eq_minOverlapFunc {w₀ : ℝ} (hw₀ : 0 ≤ w₀) {S A : ℕ → ℝ}
    (hS : ∀ i, 0 ≤ S i) (hA : ∀ i, 0 ≤ A i) (n : ℕ) :
    minAdjOverlap w₀ S A n = minOverlapFunc (lindleyWait w₀ S A n) (S n) (A n) := by
  cases n with
  | zero =>
    rw [minAdjOverlap_zero, max_eq_right hw₀, customerOverlap_succ w₀ (hA 0) (hS 1),
      lindleyWait_succ, lindleyWait_zero, max_comm 0, minOverlapFunc_def]
  | succ m =>
    rw [minAdjOverlap_succ, customerOverlap_succ w₀ (hA m) (hS (m + 1)),
      customerOverlap_succ w₀ (hA (m + 1)) (hS (m + 2)), lindleyWait_succ w₀ S A (m + 1),
      max_comm 0, minOverlapFunc_def]

/-- Waiting-time indicator representation of `minAdjOverlap w₀ S A n` for all `n : ℕ` when
`0 ≤ w₀`, `∀ i, 0 ≤ S i`, and `∀ i, 0 ≤ A i`:
$M_n^* = W_n \mathbf{1}_{A_n \le S_n} + \max(W_n + S_n - A_n, 0) \mathbf{1}_{S_n < A_n}$. -/
theorem minAdjOverlap_eq_indicator {w₀ : ℝ} (hw₀ : 0 ≤ w₀) {S A : ℕ → ℝ}
    (hS : ∀ i, 0 ≤ S i) (hA : ∀ i, 0 ≤ A i) (n : ℕ) :
    minAdjOverlap w₀ S A n =
      lindleyWait w₀ S A n * ({p : ℝ × ℝ | p.2 ≤ p.1}.indicator 1 (S n, A n)) +
        max (lindleyWait w₀ S A n + S n - A n) 0 *
          ({p : ℝ × ℝ | p.1 < p.2}.indicator 1 (S n, A n)) := by
  rw [minAdjOverlap_eq_minOverlapFunc hw₀ hS hA n,
    minOverlapFunc_eq_indicator (lindleyWait_nonneg hw₀ S A n)]

/-- Explicit adjacent-pair minimum indicator representation for customer `1 ≤ n`:
`min O_{n-1,n} O_{n,n+1} = W_n * 1_{A_n ≤ S_n} + max (W_n + S_n - A_n) 0 * 1_{S_n < A_n}`. -/
theorem min_customerOverlap_adj_eq_indicator {w₀ : ℝ} (hw₀ : 0 ≤ w₀) {S A : ℕ → ℝ}
    (hS : ∀ i, 0 ≤ S i) (hA : ∀ i, 0 ≤ A i) {n : ℕ} (hn : 1 ≤ n) :
    min (customerOverlap w₀ S A (n - 1) n) (customerOverlap w₀ S A n (n + 1)) =
      lindleyWait w₀ S A n * ({p : ℝ × ℝ | p.2 ≤ p.1}.indicator 1 (S n, A n)) +
        max (lindleyWait w₀ S A n + S n - A n) 0 *
          ({p : ℝ × ℝ | p.1 < p.2}.indicator 1 (S n, A n)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa using minAdjOverlap_eq_indicator hw₀ hS hA (m + 1)

end MaxAndMinOverlap

/-! ### 3. Density of Exponential Service Minus Exponential Inter-Arrival -/

section ExponentialDifferenceDensity

/-- Piecewise real density of $X - Y$ for independent exponential random variables
$X \sim \mathrm{Exp}(\mu)$ and $Y \sim \mathrm{Exp}(\lambda)$:
$(\lambda \mu / (\lambda + \mu)) e^{\lambda z}$ for $z < 0$, and
$(\lambda \mu / (\lambda + \mu)) e^{-\mu z}$ for $z \ge 0$. -/
noncomputable def expDiffPDFReal (mu lam z : ℝ) : ℝ :=
  if z < 0 then (lam * mu / (lam + mu)) * Real.exp (lam * z)
  else (lam * mu / (lam + mu)) * Real.exp (-mu * z)

/-- Definitional formula for `ProbabilityTheory.expDiffPDFReal`. -/
theorem expDiffPDFReal_def (mu lam z : ℝ) :
    expDiffPDFReal mu lam z =
      if z < 0 then (lam * mu / (lam + mu)) * Real.exp (lam * z)
      else (lam * mu / (lam + mu)) * Real.exp (-mu * z) := rfl

@[simp]
theorem expDiffPDFReal_of_lt {mu lam z : ℝ} (hz : z < 0) :
    expDiffPDFReal mu lam z = (lam * mu / (lam + mu)) * Real.exp (lam * z) := by
  rw [expDiffPDFReal_def, ite_eq_left hz]

@[simp]
theorem expDiffPDFReal_of_nonneg {mu lam z : ℝ} (hz : 0 ≤ z) :
    expDiffPDFReal mu lam z = (lam * mu / (lam + mu)) * Real.exp (-mu * z) := by
  rw [expDiffPDFReal_def, ite_eq_right (not_lt_of_ge hz)]

/-- For positive rates `0 < lam` and `0 < mu`, `expDiffPDFReal mu lam z` coincides everywhere on
`ℝ` with the centered asymmetric Laplace density `asymmetricLaplacePDFReal 0 lam mu z`. -/
theorem expDiffPDFReal_eq_asymmetricLaplacePDFReal {mu lam : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (z : ℝ) :
    expDiffPDFReal mu lam z = TauCeti.Probability.asymmetricLaplacePDFReal 0 lam mu z := by
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · rw [expDiffPDFReal_of_lt hz,
      TauCeti.Probability.asymmetricLaplacePDFReal_of_le hlam hmu hz.le, sub_zero]
  · rw [expDiffPDFReal_of_nonneg le_rfl,
      TauCeti.Probability.asymmetricLaplacePDFReal_of_le hlam hmu le_rfl]
    simp
  · rw [expDiffPDFReal_of_nonneg hz.le,
      TauCeti.Probability.asymmetricLaplacePDFReal_of_lt hlam hmu hz]
    congr 2
    ring

/-- If `X` has exponential law of rate `mu`, `Y` has exponential law of rate `lam`, and `X` and `Y`
are independent, then `X - Y` has the centered asymmetric Laplace law
`asymmetricLaplaceMeasure 0 lam mu`. -/
theorem hasLaw_sub_expMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {mu lam : ℝ}
    (hXY : IndepFun X Y P) (hX : HasLaw X (expMeasure mu) P)
    (hY : HasLaw Y (expMeasure lam) P) :
    HasLaw (fun ω ↦ X ω - Y ω) (TauCeti.Probability.asymmetricLaplaceMeasure 0 lam mu) P := by
  simpa [zero_add] using hXY.hasLaw_asymmetricLaplaceMeasure hX hY 0

/-- If `X` and `Y` are independent exponential random variables of rates `mu` and `lam`, then
`X - Y` admits a Lebesgue density function. -/
theorem hasPDF_sub_expMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {mu lam : ℝ}
    (hXY : IndepFun X Y P) (hX : HasLaw X (expMeasure mu) P)
    (hY : HasLaw Y (expMeasure lam) P) :
    HasPDF (fun ω ↦ X ω - Y ω) P volume :=
  TauCeti.Probability.hasPDF_of_hasLaw_asymmetricLaplaceMeasure (hasLaw_sub_expMeasure hXY hX hY)

/-- Lebesgue density formula for the difference `X - Y` of independent exponential random variables
`X` (rate `mu`) and `Y` (rate `lam`) on a probability space: `pdf (X - Y) P volume` agrees almost
everywhere with `fun z ↦ ENNReal.ofReal (expDiffPDFReal mu lam z)`. -/
theorem pdf_sub_expMeasure_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {mu lam : ℝ}
    (hXY : IndepFun X Y P) (hX : HasLaw X (expMeasure mu) P)
    (hY : HasLaw Y (expMeasure lam) P) :
    pdf (fun ω ↦ X ω - Y ω) P volume =ᵐ[volume]
      fun z ↦ ENNReal.ofReal (expDiffPDFReal mu lam z) := by
  have hmu : 0 < mu := TauCeti.Probability.pos_of_hasLaw_expMeasure hX
  have hlam : 0 < lam := TauCeti.Probability.pos_of_hasLaw_expMeasure hY
  filter_upwards [TauCeti.Probability.pdf_eq_asymmetricLaplacePDF_of_hasLaw_asymmetricLaplaceMeasure
    (hasLaw_sub_expMeasure hXY hX hY)] with z hz
  rw [hz, TauCeti.Probability.asymmetricLaplacePDF_eq_ofReal,
    expDiffPDFReal_eq_asymmetricLaplacePDFReal hlam hmu z]

end ExponentialDifferenceDensity

/-! ### 4. Concrete Three-Customer Simultaneous-Overlap Benchmark -/

section ThreeCustomerBenchmark

/-- Concrete three-customer sample path with zero initial wait `w₀ = 0`, constant service times
`S_i = 4`, and constant inter-arrival times `A_i = 1`:
- Customer `0` arrives at `0` and departs at `4` (sojourn `[0, 4]`),
- Customer `1` arrives at `1`, waits `3`, and departs at `8` (sojourn `[1, 8]`),
- Customer `2` arrives at `2`, waits `6`, and departs at `12` (sojourn `[2, 12]`),
so customers `0, 1, 2` simultaneously overlap on `[2, 4]`, with `O_{0,1} = 3`, `O_{0,2} = 2`,
`O_{1,2} = 6`, `maxOverlap = 6` for customer `1`, and `minAdjOverlap = 3` for customer `1`. -/
theorem three_customer_simultaneous_overlap_example :
    let S : ℕ → ℝ := fun _ ↦ 4
    let A : ℕ → ℝ := fun _ ↦ 1
    fifoArrivalTime A 0 = 0 ∧
      fifoArrivalTime A 1 = 1 ∧
      fifoArrivalTime A 2 = 2 ∧
      fifoDepartureTime 0 S A 0 = 4 ∧
      fifoDepartureTime 0 S A 1 = 8 ∧
      fifoDepartureTime 0 S A 2 = 12 ∧
      customerOverlap 0 S A 0 1 = 3 ∧
      customerOverlap 0 S A 0 2 = 2 ∧
      customerOverlap 0 S A 1 2 = 6 ∧
      maxOverlap 0 S A 1 = 6 ∧
      minAdjOverlap 0 S A 1 = 3 := by
  have hS : ∀ i : ℕ, 0 ≤ (fun _ : ℕ ↦ (4 : ℝ)) i := fun _ ↦ by norm_num
  have hA : ∀ i : ℕ, 0 ≤ (fun _ : ℕ ↦ (1 : ℝ)) i := fun _ ↦ by norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [fifoArrivalTime_zero]
  · simp [fifoArrivalTime_succ, fifoArrivalTime_zero]
  · norm_num [fifoArrivalTime_succ, fifoArrivalTime_zero]
  · norm_num [fifoDepartureTime_zero]
  · norm_num [fifoDepartureTime_def, fifoArrivalTime_succ, fifoArrivalTime_zero, lindleyWait_succ,
      lindleyWait_zero]
  · norm_num [fifoDepartureTime_def, fifoArrivalTime_succ, fifoArrivalTime_zero, lindleyWait_succ,
      lindleyWait_zero]
  · rw [customerOverlap_of_le 0 hS hA (by decide : 0 ≤ 1)]
    norm_num [fifoDepartureTime_zero, fifoArrivalTime_succ, fifoArrivalTime_zero]
  · rw [customerOverlap_of_le 0 hS hA (by decide : 0 ≤ 2)]
    norm_num [fifoDepartureTime_zero, fifoArrivalTime_succ, fifoArrivalTime_zero]
  · rw [customerOverlap_succ 0 (hA 1) (hS 2)]
    norm_num [lindleyWait_succ, lindleyWait_zero]
  · rw [maxOverlap_eq_maxOverlapFunc (le_refl 0) hS hA (le_refl 1)]
    norm_num [maxOverlapFunc_def, lindleyWait_succ, lindleyWait_zero]
  · rw [minAdjOverlap_eq_minOverlapFunc (le_refl 0) hS hA 1]
    norm_num [minOverlapFunc_def, lindleyWait_succ, lindleyWait_zero]

end ThreeCustomerBenchmark

end Papers.arxiv_2311_04387
