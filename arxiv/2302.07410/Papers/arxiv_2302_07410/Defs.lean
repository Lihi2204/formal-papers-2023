module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio D Palomo, Jamol Pender, "Overlap
   Times in the $GI^B/GI/\infty$ Queue", arXiv:2302.07410, https://arxiv.org/abs/2302.07410v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_07410/README.md.
-/

public import PaperLib.Statistics.Survival.Defs
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

/-!
# Core Definitions for Overlap Times in the $GI^B/GI/\infty$ Queue

This module defines the stochastic queueing primitives, batch order statistics, overlap-time
random variables, and canonical probabilistic queue specifications for the infinite-server
batch-arrival queue $GI^B/GI/\infty$, its single-arrival specialization $GI/GI/\infty$, and the
shared-random-batch variant, using `ProbabilityTheory.survivalFun` from
`PaperLib.Statistics.Survival.Defs`.

## Main declarations

- `Papers.arxiv_2302_07410.arrivalTime`, `Papers.arxiv_2302_07410.departureTime`,
  `Papers.arxiv_2302_07410.pairOverlap`: batch arrival times $A_n = \sum_{i < n} \xi_i$,
  departure times $D_{(j,n)} = S_{(j,n)} + A_n$, and pairwise overlap times
  $O_{(j,n),(\ell,n+k)} = (\min(D_{(j,n)}, D_{(\ell,n+k)}) - A_{n+k})^+$.
- `Papers.arxiv_2302_07410.batchMin`, `Papers.arxiv_2302_07410.batchMax`: minimum and maximum
  service times across a random batch of size $B \ge 1$.
- `Papers.arxiv_2302_07410.batchLastOverlap`, `Papers.arxiv_2302_07410.batchFirstOverlap`:
  pairwise batch overlap times under the last-of-each-batch-to-leave and
  first-of-each-batch-to-leave definitions.
- `Papers.arxiv_2302_07410.tupleOverlap`, `Papers.arxiv_2302_07410.batchFirstTupleOverlap`,
  `Papers.arxiv_2302_07410.batchLastTupleOverlap`: multi-customer and multi-batch overlap times
  for $k = m + 1$ ordered arrivals.
- `Papers.arxiv_2302_07410.IsGIBInfQueue`, `Papers.arxiv_2302_07410.IsGIInfQueue`,
  `Papers.arxiv_2302_07410.IsSharedBatchGIInfQueue`: canonical probabilistic queue
  specifications.

## Source correspondence

Corresponds to Section  (`main.tex:138-153`, equations (1)–(6)),
Section  (`main.tex:175-218`, equations (9)–(10); `main.tex:300-308`,
equations (14)–(15)), and Section  (`main.tex:375-388`, `main.tex:452`,
`main.tex:510`) of `main.tex` (`arXiv:2302.07410`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators

namespace Papers.arxiv_2302_07410

/-! ### 0. Shared Measurability Helpers -/

section Helpers

lemma measurable_finset_inf' {Ω ι : Type*} [MeasurableSpace Ω]
    {s : Finset ι} (hs : s.Nonempty) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable fun ω ↦ s.inf' hs fun i ↦ f i ω := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs'
    · simpa using hf a (Finset.mem_singleton_self a)
    · have hfun : (fun ω ↦ (insert a s).inf' hs fun i ↦ f i ω) =
          fun ω ↦ min (f a ω) (s.inf' hs' fun i ↦ f i ω) := by
        ext ω
        exact Finset.inf'_insert hs' (f := fun i ↦ f i ω)
      rw [hfun]
      exact (hf a (Finset.mem_insert_self a s)).min
        (ih hs' fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

lemma measurable_finset_sup' {Ω ι : Type*} [MeasurableSpace Ω]
    {s : Finset ι} (hs : s.Nonempty) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable fun ω ↦ s.sup' hs fun i ↦ f i ω := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs'
    · simpa using hf a (Finset.mem_singleton_self a)
    · have hfun : (fun ω ↦ (insert a s).sup' hs fun i ↦ f i ω) =
          fun ω ↦ max (f a ω) (s.sup' hs' fun i ↦ f i ω) := by
        ext ω
        exact Finset.sup'_insert hs' (f := fun i ↦ f i ω)
      rw [hfun]
      exact (hf a (Finset.mem_insert_self a s)).max
        (ih hs' fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma measurable_nat_index {Ω : Type*} [MeasurableSpace Ω]
    {g : ℕ → Ω → ℝ} (hg : ∀ n, Measurable (g n)) {B : Ω → ℕ} (hB : Measurable B) :
    Measurable fun ω ↦ g (B ω) ω := by
  intro s hs
  have hset : (fun ω ↦ g (B ω) ω) ⁻¹' s = ⋃ n : ℕ, ({ω | B ω = n} ∩ g n ⁻¹' s) := by
    ext ω
    simp
  rw [hset]
  exact MeasurableSet.iUnion fun n ↦
    (hB (measurableSet_singleton n)).inter (hg n hs)

end Helpers

/-! ### 1. Arrival, Departure, and Pairwise Overlap Times -/

section PairOverlap

variable {Ω : Type*}

/-- Cumulative arrival time $A_n(\omega) = \sum_{i < n} \xi_i(\omega)$ of the $n$-th batch
built from inter-arrival times $\xi_i$. -/
def arrivalTime (ξ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ range n, ξ i ω

/-- Definitional formula for `arrivalTime`. -/
lemma arrivalTime_def (ξ : ℕ → Ω → ℝ) (n : ℕ) :
    arrivalTime ξ n = fun ω ↦ ∑ i ∈ range n, ξ i ω := by rfl

@[simp]
lemma arrivalTime_zero (ξ : ℕ → Ω → ℝ) (ω : Ω) : arrivalTime ξ 0 ω = 0 := by
  simp [arrivalTime_def]

@[simp]
lemma arrivalTime_succ (ξ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    arrivalTime ξ (n + 1) ω = arrivalTime ξ n ω + ξ n ω := by
  simp [arrivalTime_def, Finset.sum_range_succ]

lemma arrivalTime_sub_eq_sum (ξ : ℕ → Ω → ℝ) {m n : ℕ} (hmn : m ≤ n) (ω : Ω) :
    arrivalTime ξ n ω - arrivalTime ξ m ω = ∑ i ∈ Ico m n, ξ i ω := by
  simp only [arrivalTime_def]
  rw [← Finset.sum_range_add_sum_Ico _ hmn, add_sub_cancel_left]

lemma arrivalTime_add_sub_eq_sum (ξ : ℕ → Ω → ℝ) (n k : ℕ) (ω : Ω) :
    arrivalTime ξ (n + k) ω - arrivalTime ξ n ω = ∑ i ∈ Ico n (n + k), ξ i ω :=
  arrivalTime_sub_eq_sum ξ (Nat.le_add_right n k) ω

lemma arrivalTime_sub_nonneg_of_le {ξ : ℕ → Ω → ℝ}
    (hξ_nn : ∀ n ω, 0 ≤ ξ n ω) {a b : ℕ} (hab : a ≤ b) (ω : Ω) :
    0 ≤ arrivalTime ξ b ω - arrivalTime ξ a ω := by
  rw [arrivalTime_sub_eq_sum ξ hab ω]
  exact Finset.sum_nonneg fun r _ ↦ hξ_nn r ω

lemma measurable_arrivalTime [MeasurableSpace Ω] {ξ : ℕ → Ω → ℝ}
    (hξ : ∀ n, Measurable (ξ n)) (n : ℕ) :
    Measurable (arrivalTime ξ n) := by
  rw [arrivalTime_def]
  exact Finset.measurable_sum (range n) fun i _ ↦ hξ i

/-- Departure time $D(\omega) = S(\omega) + A(\omega)$ of a customer arriving at $A(\omega)$ with
service time $S(\omega)$. -/
def departureTime (A S : Ω → ℝ) (ω : Ω) : ℝ :=
  S ω + A ω

/-- Definitional formula for `departureTime`. -/
lemma departureTime_def (A S : Ω → ℝ) :
    departureTime A S = fun ω ↦ S ω + A ω := by rfl

@[simp]
lemma departureTime_apply (A S : Ω → ℝ) (ω : Ω) :
    departureTime A S ω = S ω + A ω := by rfl

lemma measurable_departureTime [MeasurableSpace Ω] {A S : Ω → ℝ}
    (hA : Measurable A) (hS : Measurable S) :
    Measurable (departureTime A S) := by
  rw [departureTime_def]
  exact hS.add hA

/-- Overlap time $(\min(D_1(\omega), D_2(\omega)) - A_2(\omega))^+$ between an earlier customer
with arrival $A_1$ and service $S_1$, and a later customer with arrival $A_2$ and service $S_2$. -/
def pairOverlap (A₁ S₁ A₂ S₂ : Ω → ℝ) (ω : Ω) : ℝ :=
  max (min (departureTime A₁ S₁ ω) (departureTime A₂ S₂ ω) - A₂ ω) 0

/-- Definitional formula for `pairOverlap`. -/
lemma pairOverlap_def (A₁ S₁ A₂ S₂ : Ω → ℝ) :
    pairOverlap A₁ S₁ A₂ S₂ =
      fun ω ↦ max (min (departureTime A₁ S₁ ω) (departureTime A₂ S₂ ω) - A₂ ω) 0 := by rfl

@[simp]
lemma pairOverlap_apply (A₁ S₁ A₂ S₂ : Ω → ℝ) (ω : Ω) :
    pairOverlap A₁ S₁ A₂ S₂ ω =
      max (min (departureTime A₁ S₁ ω) (departureTime A₂ S₂ ω) - A₂ ω) 0 := by rfl

lemma pairOverlap_nonneg (A₁ S₁ A₂ S₂ : Ω → ℝ) (ω : Ω) :
    0 ≤ pairOverlap A₁ S₁ A₂ S₂ ω := by
  rw [pairOverlap_apply]
  exact le_max_right _ _

lemma measurable_pairOverlap [MeasurableSpace Ω] {A₁ S₁ A₂ S₂ : Ω → ℝ}
    (hA₁ : Measurable A₁) (hS₁ : Measurable S₁) (hA₂ : Measurable A₂) (hS₂ : Measurable S₂) :
    Measurable (pairOverlap A₁ S₁ A₂ S₂) := by
  rw [pairOverlap_def]
  exact (((measurable_departureTime hA₁ hS₁).min (measurable_departureTime hA₂ hS₂)).sub hA₂).max
    measurable_const

/-- Self-overlap of a customer with nonnegative service time equals the service time. -/
lemma pairOverlap_self_of_nonneg {A S : Ω → ℝ} {ω : Ω} (hS : 0 ≤ S ω) :
    pairOverlap A S A S ω = S ω := by
  simp only [pairOverlap_apply, departureTime_apply, min_self, add_sub_cancel_right]
  exact max_eq_left hS

/-- Algebraic reformulation `(S₁ - (A₂ - A₁))⁺ ∧ S₂` for `0 ≤ S₂ ω`. -/
lemma pairOverlap_eq_min_posPart {A₁ S₁ A₂ S₂ : Ω → ℝ} {ω : Ω} (hS₂ : 0 ≤ S₂ ω) :
    pairOverlap A₁ S₁ A₂ S₂ ω = min (max (S₁ ω - (A₂ ω - A₁ ω)) 0) (S₂ ω) := by
  simp only [pairOverlap_apply, departureTime_apply, min_def, max_def]
  split_ifs <;> linarith

/-- Upper-tail threshold equivalence for `pairOverlap` when `0 ≤ t` and `0 ≤ S₂ ω`. -/
lemma pairOverlap_gt_iff {A₁ S₁ A₂ S₂ : Ω → ℝ} {t : ℝ} (ht : 0 ≤ t) {ω : Ω} (hS₂ : 0 ≤ S₂ ω) :
    t < pairOverlap A₁ S₁ A₂ S₂ ω ↔ t + (A₂ ω - A₁ ω) < S₁ ω ∧ t < S₂ ω := by
  rw [pairOverlap_eq_min_posPart hS₂, lt_min_iff, lt_max_iff]
  constructor
  · rintro ⟨h1 | h1, h2⟩
    · exact ⟨by linarith, h2⟩
    · linarith
  · rintro ⟨h1, h2⟩
    exact ⟨Or.inl (by linarith), h2⟩

end PairOverlap

/-! ### 2. Batch Order Statistics and Batch Overlap Times -/

section BatchOrders

variable {Ω : Type*}

/-- Minimum service time across a random batch of size `B ω` (defaulting to `0` when `B ω = 0`). -/
def batchMin (X : ℕ → Ω → ℝ) (B : Ω → ℕ) (ω : Ω) : ℝ :=
  if h : 0 < B ω then
    (range (B ω)).inf' (nonempty_range_iff.mpr h.ne') fun i ↦ X i ω
  else 0

/-- Definitional formula for `batchMin`. -/
lemma batchMin_def (X : ℕ → Ω → ℝ) (B : Ω → ℕ) :
    batchMin X B = fun ω ↦
      if h : 0 < B ω then
        (range (B ω)).inf' (nonempty_range_iff.mpr h.ne') fun i ↦ X i ω
      else 0 := by rfl

@[simp]
lemma batchMin_of_pos (X : ℕ → Ω → ℝ) {B : Ω → ℕ} {ω : Ω} (hB : 0 < B ω) :
    batchMin X B ω = (range (B ω)).inf' (nonempty_range_iff.mpr hB.ne') fun i ↦ X i ω := by
  simp [batchMin_def, hB]

lemma batchMin_gt_iff (X : ℕ → Ω → ℝ) {B : Ω → ℕ} {ω : Ω} (hB : 0 < B ω) (t : ℝ) :
    t < batchMin X B ω ↔ ∀ i ∈ range (B ω), t < X i ω := by
  rw [batchMin_of_pos X hB, Finset.lt_inf'_iff]

lemma batchMin_nonneg {X : ℕ → Ω → ℝ} {B : Ω → ℕ} {ω : Ω}
    (hX : ∀ i, 0 ≤ X i ω) : 0 ≤ batchMin X B ω := by
  by_cases hB : 0 < B ω
  · rw [batchMin_of_pos X hB, Finset.le_inf'_iff]
    exact fun i _ ↦ hX i
  · simp [batchMin_def, hB]

lemma measurable_batchMin [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {B : Ω → ℕ}
    (hX : ∀ i, Measurable (X i)) (hB : Measurable B) :
    Measurable (batchMin X B) := by
  have hstep : ∀ n : ℕ, Measurable fun ω ↦
      if h : 0 < n then (range n).inf' (nonempty_range_iff.mpr h.ne') (fun i ↦ X i ω) else 0 := by
    intro n
    by_cases hn : 0 < n
    · simp only [hn, ↓reduceDIte]
      exact measurable_finset_inf' (nonempty_range_iff.mpr hn.ne') fun i _ ↦ hX i
    · simp only [hn, ↓reduceDIte]
      exact measurable_const
  rw [batchMin_def]
  exact measurable_nat_index hstep hB

/-- Maximum service time across a random batch of size `B ω` (defaulting to `0` when `B ω = 0`). -/
def batchMax (X : ℕ → Ω → ℝ) (B : Ω → ℕ) (ω : Ω) : ℝ :=
  if h : 0 < B ω then
    (range (B ω)).sup' (nonempty_range_iff.mpr h.ne') fun i ↦ X i ω
  else 0

/-- Definitional formula for `batchMax`. -/
lemma batchMax_def (X : ℕ → Ω → ℝ) (B : Ω → ℕ) :
    batchMax X B = fun ω ↦
      if h : 0 < B ω then
        (range (B ω)).sup' (nonempty_range_iff.mpr h.ne') fun i ↦ X i ω
      else 0 := by rfl

@[simp]
lemma batchMax_of_pos (X : ℕ → Ω → ℝ) {B : Ω → ℕ} {ω : Ω} (hB : 0 < B ω) :
    batchMax X B ω = (range (B ω)).sup' (nonempty_range_iff.mpr hB.ne') fun i ↦ X i ω := by
  simp [batchMax_def, hB]

lemma batchMax_le_iff (X : ℕ → Ω → ℝ) {B : Ω → ℕ} {ω : Ω} (hB : 0 < B ω) (t : ℝ) :
    batchMax X B ω ≤ t ↔ ∀ i ∈ range (B ω), X i ω ≤ t := by
  rw [batchMax_of_pos X hB, Finset.sup'_le_iff]

lemma batchMax_gt_iff (X : ℕ → Ω → ℝ) {B : Ω → ℕ} {ω : Ω} (hB : 0 < B ω) (t : ℝ) :
    t < batchMax X B ω ↔ ¬ ∀ i ∈ range (B ω), X i ω ≤ t := by
  rw [← not_le, batchMax_le_iff X hB t]

lemma batchMax_nonneg {X : ℕ → Ω → ℝ} {B : Ω → ℕ} {ω : Ω}
    (hX : ∀ i, 0 ≤ X i ω) : 0 ≤ batchMax X B ω := by
  by_cases hB : 0 < B ω
  · rw [batchMax_of_pos X hB]
    have h0 : 0 ∈ range (B ω) := Finset.mem_range.mpr hB
    exact le_trans (hX 0) (Finset.le_sup' (fun i ↦ X i ω) h0)
  · simp [batchMax_def, hB]

lemma measurable_batchMax [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {B : Ω → ℕ}
    (hX : ∀ i, Measurable (X i)) (hB : Measurable B) :
    Measurable (batchMax X B) := by
  have hstep : ∀ n : ℕ, Measurable fun ω ↦
      if h : 0 < n then (range n).sup' (nonempty_range_iff.mpr h.ne') (fun i ↦ X i ω) else 0 := by
    intro n
    by_cases hn : 0 < n
    · simp only [hn, ↓reduceDIte]
      exact measurable_finset_sup' (nonempty_range_iff.mpr hn.ne') fun i _ ↦ hX i
    · simp only [hn, ↓reduceDIte]
      exact measurable_const
  rw [batchMax_def]
  exact measurable_nat_index hstep hB

/-- Last-of-each-batch-to-leave overlap time between two batches. -/
def batchLastOverlap (A₁ : Ω → ℝ) (S₁ : ℕ → Ω → ℝ) (B₁ : Ω → ℕ)
    (A₂ : Ω → ℝ) (S₂ : ℕ → Ω → ℝ) (B₂ : Ω → ℕ) (ω : Ω) : ℝ :=
  pairOverlap A₁ (batchMax S₁ B₁) A₂ (batchMax S₂ B₂) ω

/-- Definitional formula for `batchLastOverlap`. -/
lemma batchLastOverlap_def (A₁ : Ω → ℝ) (S₁ : ℕ → Ω → ℝ) (B₁ : Ω → ℕ)
    (A₂ : Ω → ℝ) (S₂ : ℕ → Ω → ℝ) (B₂ : Ω → ℕ) :
    batchLastOverlap A₁ S₁ B₁ A₂ S₂ B₂ =
      pairOverlap A₁ (batchMax S₁ B₁) A₂ (batchMax S₂ B₂) := by rfl

@[simp]
lemma batchLastOverlap_apply (A₁ : Ω → ℝ) (S₁ : ℕ → Ω → ℝ) (B₁ : Ω → ℕ)
    (A₂ : Ω → ℝ) (S₂ : ℕ → Ω → ℝ) (B₂ : Ω → ℕ) (ω : Ω) :
    batchLastOverlap A₁ S₁ B₁ A₂ S₂ B₂ ω =
      pairOverlap A₁ (batchMax S₁ B₁) A₂ (batchMax S₂ B₂) ω := by rfl

/-- First-of-each-batch-to-leave overlap time between two batches. -/
def batchFirstOverlap (A₁ : Ω → ℝ) (S₁ : ℕ → Ω → ℝ) (B₁ : Ω → ℕ)
    (A₂ : Ω → ℝ) (S₂ : ℕ → Ω → ℝ) (B₂ : Ω → ℕ) (ω : Ω) : ℝ :=
  pairOverlap A₁ (batchMin S₁ B₁) A₂ (batchMin S₂ B₂) ω

/-- Definitional formula for `batchFirstOverlap`. -/
lemma batchFirstOverlap_def (A₁ : Ω → ℝ) (S₁ : ℕ → Ω → ℝ) (B₁ : Ω → ℕ)
    (A₂ : Ω → ℝ) (S₂ : ℕ → Ω → ℝ) (B₂ : Ω → ℕ) :
    batchFirstOverlap A₁ S₁ B₁ A₂ S₂ B₂ =
      pairOverlap A₁ (batchMin S₁ B₁) A₂ (batchMin S₂ B₂) := by rfl

@[simp]
lemma batchFirstOverlap_apply (A₁ : Ω → ℝ) (S₁ : ℕ → Ω → ℝ) (B₁ : Ω → ℕ)
    (A₂ : Ω → ℝ) (S₂ : ℕ → Ω → ℝ) (B₂ : Ω → ℕ) (ω : Ω) :
    batchFirstOverlap A₁ S₁ B₁ A₂ S₂ B₂ ω =
      pairOverlap A₁ (batchMin S₁ B₁) A₂ (batchMin S₂ B₂) ω := by rfl

end BatchOrders

/-! ### 3. Multi-Customer and Multi-Batch Tuple Overlap Times -/

section TupleOverlap

variable {Ω : Type*}

/-- Overlap time $(\min_{i \le m} D_i(\omega) - A_m(\omega))^+$ of $k = m + 1$ ordered
customers or batch representatives. -/
def tupleOverlap {m : ℕ} (A S : Fin (m + 1) → Ω → ℝ) (ω : Ω) : ℝ :=
  max ((univ.inf' univ_nonempty fun i : Fin (m + 1) ↦ departureTime (A i) (S i) ω) -
    A (Fin.last m) ω) 0

/-- Definitional formula for `tupleOverlap`. -/
lemma tupleOverlap_def {m : ℕ} (A S : Fin (m + 1) → Ω → ℝ) :
    tupleOverlap A S = fun ω ↦
      max ((univ.inf' univ_nonempty fun i : Fin (m + 1) ↦ departureTime (A i) (S i) ω) -
        A (Fin.last m) ω) 0 := by rfl

@[simp]
lemma tupleOverlap_apply {m : ℕ} (A S : Fin (m + 1) → Ω → ℝ) (ω : Ω) :
    tupleOverlap A S ω =
      max ((univ.inf' univ_nonempty fun i : Fin (m + 1) ↦ departureTime (A i) (S i) ω) -
        A (Fin.last m) ω) 0 := by rfl

lemma tupleOverlap_nonneg {m : ℕ} (A S : Fin (m + 1) → Ω → ℝ) (ω : Ω) :
    0 ≤ tupleOverlap A S ω := by
  rw [tupleOverlap_apply]
  exact le_max_right _ _

lemma measurable_tupleOverlap [MeasurableSpace Ω] {m : ℕ} {A S : Fin (m + 1) → Ω → ℝ}
    (hA : ∀ i, Measurable (A i)) (hS : ∀ i, Measurable (S i)) :
    Measurable (tupleOverlap A S) := by
  rw [tupleOverlap_def]
  exact ((measurable_finset_inf' univ_nonempty fun i _ ↦
    measurable_departureTime (hA i) (hS i)).sub (hA (Fin.last m))).max measurable_const

/-- Upper-tail threshold characterization for `tupleOverlap` when `0 ≤ t`. -/
lemma tupleOverlap_gt_iff {m : ℕ} {A S : Fin (m + 1) → Ω → ℝ} {t : ℝ} (ht : 0 ≤ t) (ω : Ω) :
    t < tupleOverlap A S ω ↔
      ∀ i : Fin (m + 1), t + (A (Fin.last m) ω - A i ω) < S i ω := by
  rw [tupleOverlap_apply, lt_max_iff]
  constructor
  · rintro (h1 | h1)
    · rw [lt_sub_iff_add_lt, Finset.lt_inf'_iff] at h1
      intro i
      have hi := h1 i (mem_univ i)
      simp only [departureTime_apply] at hi
      linarith
    · linarith
  · intro hall
    left
    rw [lt_sub_iff_add_lt, Finset.lt_inf'_iff]
    intro i _
    have hi := hall i
    simp only [departureTime_apply]
    linarith

/-- First-of-each-batch-to-leave overlap time for $k = m + 1$ batches. -/
def batchFirstTupleOverlap {m : ℕ} (A : Fin (m + 1) → Ω → ℝ)
    (S : Fin (m + 1) → ℕ → Ω → ℝ) (B : Fin (m + 1) → Ω → ℕ) (ω : Ω) : ℝ :=
  tupleOverlap A (fun i ↦ batchMin (S i) (B i)) ω

/-- Definitional formula for `batchFirstTupleOverlap`. -/
lemma batchFirstTupleOverlap_def {m : ℕ} (A : Fin (m + 1) → Ω → ℝ)
    (S : Fin (m + 1) → ℕ → Ω → ℝ) (B : Fin (m + 1) → Ω → ℕ) :
    batchFirstTupleOverlap A S B = tupleOverlap A (fun i ↦ batchMin (S i) (B i)) := by rfl

@[simp]
lemma batchFirstTupleOverlap_apply {m : ℕ} (A : Fin (m + 1) → Ω → ℝ)
    (S : Fin (m + 1) → ℕ → Ω → ℝ) (B : Fin (m + 1) → Ω → ℕ) (ω : Ω) :
    batchFirstTupleOverlap A S B ω = tupleOverlap A (fun i ↦ batchMin (S i) (B i)) ω := by rfl

/-- Last-of-each-batch-to-leave overlap time for $k = m + 1$ batches. -/
def batchLastTupleOverlap {m : ℕ} (A : Fin (m + 1) → Ω → ℝ)
    (S : Fin (m + 1) → ℕ → Ω → ℝ) (B : Fin (m + 1) → Ω → ℕ) (ω : Ω) : ℝ :=
  tupleOverlap A (fun i ↦ batchMax (S i) (B i)) ω

/-- Definitional formula for `batchLastTupleOverlap`. -/
lemma batchLastTupleOverlap_def {m : ℕ} (A : Fin (m + 1) → Ω → ℝ)
    (S : Fin (m + 1) → ℕ → Ω → ℝ) (B : Fin (m + 1) → Ω → ℕ) :
    batchLastTupleOverlap A S B = tupleOverlap A (fun i ↦ batchMax (S i) (B i)) := by rfl

@[simp]
lemma batchLastTupleOverlap_apply {m : ℕ} (A : Fin (m + 1) → Ω → ℝ)
    (S : Fin (m + 1) → ℕ → Ω → ℝ) (B : Fin (m + 1) → Ω → ℕ) (ω : Ω) :
    batchLastTupleOverlap A S B ω = tupleOverlap A (fun i ↦ batchMax (S i) (B i)) ω := by rfl

end TupleOverlap

/-! ### 4. Queue Specifications -/

section QueueSpec

/-- Canonical probabilistic specification of a $GI^B/GI/\infty$ infinite-server batch-arrival
queue on `(Ω, P)` with inter-arrival law `μA`, service-time law `μS`, and i.i.d. batch-size law
`μB`. -/
structure IsGIBInfQueue {Ω : Type*} [MeasurableSpace Ω] (μA μS : Measure ℝ)
    (μB : Measure ℕ) (ξ : ℕ → Ω → ℝ) (S : ℕ → ℕ → Ω → ℝ) (B : ℕ → Ω → ℕ) (P : Measure Ω) :
    Prop where
  /-- Each inter-arrival time `ξ n` is measurable. -/
  measurable_interarrival : ∀ n, Measurable (ξ n)
  /-- Each customer service time `S n j` is measurable. -/
  measurable_service : ∀ n j, Measurable (S n j)
  /-- Each batch size `B n` is measurable. -/
  measurable_batch : ∀ n, Measurable (B n)
  /-- Inter-arrival times have common law `μA`. -/
  hasLaw_interarrival : ∀ n, HasLaw (ξ n) μA P
  /-- Service times have common law `μS`. -/
  hasLaw_service : ∀ n j, HasLaw (S n j) μS P
  /-- Batch sizes have common law `μB`. -/
  hasLaw_batch : ∀ n, HasLaw (B n) μB P
  /-- Inter-arrival times are mutually independent across batches. -/
  iIndepFun_interarrival : iIndepFun ξ P
  /-- Service times are mutually independent across `(batch, customer)` pairs. -/
  iIndepFun_service : iIndepFun (fun p : ℕ × ℕ ↦ S p.1 p.2) P
  /-- Batch sizes are mutually independent across batches. -/
  iIndepFun_batch : iIndepFun B P
  /-- The inter-arrival sequence, service-time array, and batch-size sequence are jointly
  independent. -/
  indepFun_processes :
    IndepFun (fun ω ↦ (fun n ↦ ξ n ω, fun n ↦ B n ω)) (fun ω (p : ℕ × ℕ) ↦ S p.1 p.2 ω) P
  /-- The inter-arrival sequence and batch-size sequence are independent. -/
  indepFun_interarrival_batch : IndepFun (fun ω n ↦ ξ n ω) (fun ω n ↦ B n ω) P
  /-- Inter-arrival times are nonnegative everywhere. -/
  interarrival_nonneg : ∀ n ω, 0 ≤ ξ n ω
  /-- Service times are nonnegative everywhere. -/
  service_nonneg : ∀ n j ω, 0 ≤ S n j ω
  /-- Every batch has at least one customer. -/
  batch_pos : ∀ n ω, 1 ≤ B n ω

/-- Unfolding characterization of `IsGIBInfQueue`. -/
@[simp]
theorem isGIBInfQueue_iff {Ω : Type*} [MeasurableSpace Ω] {μA μS : Measure ℝ} {μB : Measure ℕ}
    {ξ : ℕ → Ω → ℝ} {S : ℕ → ℕ → Ω → ℝ} {B : ℕ → Ω → ℕ} {P : Measure Ω} :
    IsGIBInfQueue μA μS μB ξ S B P ↔
      (∀ n, Measurable (ξ n)) ∧
      (∀ n j, Measurable (S n j)) ∧
      (∀ n, Measurable (B n)) ∧
      (∀ n, HasLaw (ξ n) μA P) ∧
      (∀ n j, HasLaw (S n j) μS P) ∧
      (∀ n, HasLaw (B n) μB P) ∧
      iIndepFun ξ P ∧
      iIndepFun (fun p : ℕ × ℕ ↦ S p.1 p.2) P ∧
      iIndepFun B P ∧
      IndepFun (fun ω ↦ (fun n ↦ ξ n ω, fun n ↦ B n ω)) (fun ω (p : ℕ × ℕ) ↦ S p.1 p.2 ω) P ∧
      IndepFun (fun ω n ↦ ξ n ω) (fun ω n ↦ B n ω) P ∧
      (∀ n ω, 0 ≤ ξ n ω) ∧
      (∀ n j ω, 0 ≤ S n j ω) ∧
      (∀ n ω, 1 ≤ B n ω) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10, h.11, h.12, h.13, h.14⟩,
   fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
     h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1,
     h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1,
     h.2.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩

/-- Canonical probabilistic specification of a single-arrival $GI/GI/\infty$ infinite-server
queue on `(Ω, P)` with inter-arrival law `μA` and service-time law `μS`. -/
structure IsGIInfQueue {Ω : Type*} [MeasurableSpace Ω] (μA μS : Measure ℝ)
    (ξ S : ℕ → Ω → ℝ) (P : Measure Ω) : Prop where
  /-- Each inter-arrival time `ξ n` is measurable. -/
  measurable_interarrival : ∀ n, Measurable (ξ n)
  /-- Each customer service time `S n` is measurable. -/
  measurable_service : ∀ n, Measurable (S n)
  /-- Inter-arrival times have common law `μA`. -/
  hasLaw_interarrival : ∀ n, HasLaw (ξ n) μA P
  /-- Service times have common law `μS`. -/
  hasLaw_service : ∀ n, HasLaw (S n) μS P
  /-- Inter-arrival times are mutually independent across customers. -/
  iIndepFun_interarrival : iIndepFun ξ P
  /-- Service times are mutually independent across customers. -/
  iIndepFun_service : iIndepFun S P
  /-- The inter-arrival sequence and service-time sequence are independent. -/
  indepFun_processes : IndepFun (fun ω n ↦ ξ n ω) (fun ω n ↦ S n ω) P
  /-- Inter-arrival times are nonnegative everywhere. -/
  interarrival_nonneg : ∀ n ω, 0 ≤ ξ n ω
  /-- Service times are nonnegative everywhere. -/
  service_nonneg : ∀ n ω, 0 ≤ S n ω

/-- Unfolding characterization of `IsGIInfQueue`. -/
@[simp]
theorem isGIInfQueue_iff {Ω : Type*} [MeasurableSpace Ω] {μA μS : Measure ℝ}
    {ξ S : ℕ → Ω → ℝ} {P : Measure Ω} :
    IsGIInfQueue μA μS ξ S P ↔
      (∀ n, Measurable (ξ n)) ∧
      (∀ n, Measurable (S n)) ∧
      (∀ n, HasLaw (ξ n) μA P) ∧
      (∀ n, HasLaw (S n) μS P) ∧
      iIndepFun ξ P ∧
      iIndepFun S P ∧
      IndepFun (fun ω n ↦ ξ n ω) (fun ω n ↦ S n ω) P ∧
      (∀ n ω, 0 ≤ ξ n ω) ∧
      (∀ n ω, 0 ≤ S n ω) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9⟩,
   fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
     h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩⟩

/-- Canonical probabilistic specification of an infinite-server batch-arrival queue in which all
batches share a single (possibly random) batch size `B : Ω → ℕ` with law `μB`, independent of the
inter-arrival sequence `ξ` and service-time array `S`. Unlike `IsGIBInfQueue`, this model does not
assume independence of batch sizes across batches, so the single-`𝓑` multi-batch formulas of
Section  hold for non-deterministic batch-size distributions `μB`. -/
structure IsSharedBatchGIInfQueue {Ω : Type*} [MeasurableSpace Ω] (μA μS : Measure ℝ)
    (μB : Measure ℕ) (ξ : ℕ → Ω → ℝ) (S : ℕ → ℕ → Ω → ℝ) (B : Ω → ℕ) (P : Measure Ω) :
    Prop where
  /-- Each inter-arrival time `ξ n` is measurable. -/
  measurable_interarrival : ∀ n, Measurable (ξ n)
  /-- Each customer service time `S n j` is measurable. -/
  measurable_service : ∀ n j, Measurable (S n j)
  /-- The shared batch size `B` is measurable. -/
  measurable_batch : Measurable B
  /-- Inter-arrival times have common law `μA`. -/
  hasLaw_interarrival : ∀ n, HasLaw (ξ n) μA P
  /-- Service times have common law `μS`. -/
  hasLaw_service : ∀ n j, HasLaw (S n j) μS P
  /-- The shared batch size has law `μB`. -/
  hasLaw_batch : HasLaw B μB P
  /-- Inter-arrival times are mutually independent across batches. -/
  iIndepFun_interarrival : iIndepFun ξ P
  /-- Service times are mutually independent across `(batch, customer)` pairs. -/
  iIndepFun_service : iIndepFun (fun p : ℕ × ℕ ↦ S p.1 p.2) P
  /-- The inter-arrival sequence and shared batch size are jointly independent of services. -/
  indepFun_processes :
    IndepFun (fun ω ↦ (fun n ↦ ξ n ω, B ω)) (fun ω (p : ℕ × ℕ) ↦ S p.1 p.2 ω) P
  /-- The inter-arrival sequence and shared batch size are independent. -/
  indepFun_interarrival_batch : IndepFun (fun ω n ↦ ξ n ω) B P
  /-- Inter-arrival times are nonnegative everywhere. -/
  interarrival_nonneg : ∀ n ω, 0 ≤ ξ n ω
  /-- Service times are nonnegative everywhere. -/
  service_nonneg : ∀ n j ω, 0 ≤ S n j ω
  /-- The shared batch size is at least one everywhere. -/
  batch_pos : ∀ ω, 1 ≤ B ω

/-- Unfolding characterization of `IsSharedBatchGIInfQueue`. -/
@[simp]
theorem isSharedBatchGIInfQueue_iff {Ω : Type*} [MeasurableSpace Ω] {μA μS : Measure ℝ}
    {μB : Measure ℕ} {ξ : ℕ → Ω → ℝ} {S : ℕ → ℕ → Ω → ℝ} {B : Ω → ℕ} {P : Measure Ω} :
    IsSharedBatchGIInfQueue μA μS μB ξ S B P ↔
      (∀ n, Measurable (ξ n)) ∧
      (∀ n j, Measurable (S n j)) ∧
      Measurable B ∧
      (∀ n, HasLaw (ξ n) μA P) ∧
      (∀ n j, HasLaw (S n j) μS P) ∧
      HasLaw B μB P ∧
      iIndepFun ξ P ∧
      iIndepFun (fun p : ℕ × ℕ ↦ S p.1 p.2) P ∧
      IndepFun (fun ω ↦ (fun n ↦ ξ n ω, B ω)) (fun ω (p : ℕ × ℕ) ↦ S p.1 p.2 ω) P ∧
      IndepFun (fun ω n ↦ ξ n ω) B P ∧
      (∀ n ω, 0 ≤ ξ n ω) ∧
      (∀ n j ω, 0 ≤ S n j ω) ∧
      (∀ ω, 1 ≤ B ω) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10, h.11, h.12, h.13⟩,
   fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
     h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1,
     h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩

end QueueSpec

end Papers.arxiv_2302_07410
