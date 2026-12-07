module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulio Masetti, "A new conjecture
   equivalent to Collatz conjecture", arXiv:2305.10117 (v1), https://arxiv.org/abs/2305.10117.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Collatz.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.ENat.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Departure Sequences, Collatz-Invariant Measures, and Arrival Sequences

Foundational definitions and basic properties for the arrival-sequence reformulations of the
Collatz conjecture:

1. **Departure sequences & Collatz conjecture**: the $i$-th iterate $d_{k,i} = \mathrm{Col}^i(k)$ of
   the Collatz map `PaperLib.PNat.collatzStep`, the equivalence between the positive-integer
   Collatz formulation and `PaperLib.Nat.CollatzConjecture`, and the generalized map $T_{h,\pm}$.
2. **Preimage decomposition & $\mathrm{Col}$-invariant sequences**: exact partition of
   $\mathrm{Col}^{-1}(\{n\})$ into $\{2n\}$ and (when $3 \mid (n - 1)$ and $(n - 1) / 3$ is odd)
   $\{(n - 1) / 3\}$, the invariance recurrence $a_n = a_{2n} + \mathbbm{1}_{\dots} a_{(n-1)/3}$,
   and `ArrivalMeasureConjecture`.
3. **Unweighted and weighted arrival sequences**: the extended-real trajectory-hitting count
   $a_{k,n}^{\infty} = \mathrm{encard}\{i \ge 0 : d_{k,i} = n\}$ (`ArrivalConjecture`) and the
   weighted orbit sum $a_{k,n}(w_b, w_f) = \sum_{i : d_{k,i} = n} W_{k,i}(w_b, w_f)$ for
   $\max(\|w_b\|, \|w_f\|) < 1$, including summability, recurrence, and support equivalence.

## Main declarations

- `Papers.arxiv_2305_10117.departureSeq`, `Papers.arxiv_2305_10117.collatzConjecture_iff_nat`,
  `Papers.arxiv_2305_10117.genCollatzStep`.
- `Papers.arxiv_2305_10117.HasOddThirdPred`, `Papers.arxiv_2305_10117.oddThirdPred`,
  `Papers.arxiv_2305_10117.collatzStep_eq_iff`.
- `Papers.arxiv_2305_10117.IsColInvariantSeq`,
  `Papers.arxiv_2305_10117.ArrivalMeasureConjecture`.
- `Papers.arxiv_2305_10117.unweightedArrival`, `Papers.arxiv_2305_10117.ArrivalConjecture`.
- `Papers.arxiv_2305_10117.orbitWeight`, `Papers.arxiv_2305_10117.weightedArrival`,
  `Papers.arxiv_2305_10117.weightedArrival_eq_recurrence`,
  `Papers.arxiv_2305_10117.weightedArrival_ne_zero_iff`.

## Source correspondence

In `main.tex` (`arXiv:2305.10117v1`):

- Eq. (1): `PaperLib.PNat.collatzStep` (`PaperLib.NumberTheory.Collatz.Basic`).
- Eq. (2): `departureSeq`.
- Conjecture 1: `PaperLib.Nat.CollatzConjecture`, `collatzConjecture_iff_nat`.
- Eq. (3): `weightedArrival_ne_zero_iff`.
- Eq. (4): `genCollatzStep`.
- Fig. 1 and Eq. (5): `collatzStep_eq_iff`, `IsColInvariantSeq`.
- Conjecture 2: `ArrivalMeasureConjecture`.
- Eq. (6) and Conjecture 3:
  `unweightedArrival`, `ArrivalConjecture`, `weightedArrival_eq_recurrence`.

## Formalization Notes

- In Eq. (6), the unweighted recurrence $w_b = w_f = 1$ admits no finite
  nonnegative solution because $1 \to 4 \to 2 \to 1$ is a cycle; `unweightedArrival` takes values
  in `ℝ≥0∞` where $\infty = 1 + \infty$, while `weightedArrival` takes finite complex values
  whenever `max ‖wb‖ ‖wf‖ < 1` (i.e., `‖wb‖ < 1` and `‖wf‖ < 1`).
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2305_10117

/-! ### 1. Departure Sequences and the Collatz Conjecture -/

/-- The departure sequence $d_{k,i} := \mathrm{Col}^i(k)$ starting from $k \in \mathbb{N}^+$
under the Collatz map `PaperLib.PNat.collatzStep`. -/
@[expose] def departureSeq (k : ℕ+) (i : ℕ) : ℕ+ :=
  (PaperLib.PNat.collatzStep^[i]) k

/-- Definitional unfolding of `departureSeq`. -/
lemma departureSeq_def (k : ℕ+) (i : ℕ) :
    departureSeq k i = (PaperLib.PNat.collatzStep^[i]) k := rfl

@[simp]
theorem departureSeq_zero (k : ℕ+) : departureSeq k 0 = k := rfl

@[simp]
theorem departureSeq_succ (k : ℕ+) (i : ℕ) :
    departureSeq k (i + 1) = PaperLib.PNat.collatzStep (departureSeq k i) :=
  Function.iterate_succ_apply' PaperLib.PNat.collatzStep i k

theorem departureSeq_add (k : ℕ+) (i j : ℕ) :
    departureSeq k (i + j) = departureSeq (departureSeq k j) i :=
  Function.iterate_add_apply PaperLib.PNat.collatzStep i j k

/-- Trajectory verification for $k = 1$: $d_{1,3} = 1$. -/
theorem departureSeq_one_three : departureSeq 1 3 = 1 :=
  PaperLib.PNat.collatzStep_iterate_three_one

/-- Trajectory verification for $k = 2$: $d_{2,1} = 1$. -/
theorem departureSeq_two_one : departureSeq 2 1 = 1 :=
  PaperLib.PNat.collatzStep_two

/-- Trajectory verification for $k = 3$: $d_{3,7} = 1$. -/
theorem departureSeq_three_seven : departureSeq 3 7 = 1 := by
  decide

/-- Trajectory verification for $k = 4$: $d_{4,2} = 1$. -/
theorem departureSeq_four_two : departureSeq 4 2 = 1 := by
  decide

/-- Trajectory verification for $k = 5$: $d_{5,5} = 1$. -/
theorem departureSeq_five_five : departureSeq 5 5 = 1 := by
  decide

/-- Equivalence between the positive-integer Collatz formulation (for `departureSeq` under
`PaperLib.PNat.collatzStep` on `ℕ+`) and `PaperLib.Nat.CollatzConjecture` (for the compressed map
`PaperLib.Nat.collatzStep` on `ℕ`). -/
theorem collatzConjecture_iff_nat :
    (∀ k : ℕ+, ∃ m : ℕ, departureSeq k m = 1) ↔ PaperLib.Nat.CollatzConjecture :=
  PaperLib.Nat.collatzConjecture_iff_pnat.symm

/-- The generalized Collatz map $T_{h,\pm}(n) = h \cdot n \pm 1$ for odd $n$ and $n / 2$ for even
$n$, where $h \ge 1$ is odd (`plus = true` gives $h \cdot n + 1$, `plus = false` gives
$h \cdot n - 1$). -/
@[expose] def genCollatzStep (h : ℕ) (plus : Bool) (n : ℕ+) : ℕ+ :=
  if h_ev : Even (n : ℕ) then
    ⟨(n : ℕ) / 2, Nat.div_pos (Nat.le_of_dvd n.pos (even_iff_two_dvd.mp h_ev)) two_pos⟩
  else if plus then
    ⟨h * (n : ℕ) + 1, Nat.succ_pos _⟩
  else
    ⟨max 1 (h * (n : ℕ) - 1), by omega⟩

/-- Definitional unfolding of `genCollatzStep`. -/
lemma genCollatzStep_def (h : ℕ) (plus : Bool) (n : ℕ+) :
    genCollatzStep h plus n =
      if h_ev : Even (n : ℕ) then
        ⟨(n : ℕ) / 2, Nat.div_pos (Nat.le_of_dvd n.pos (even_iff_two_dvd.mp h_ev)) two_pos⟩
      else if plus then
        ⟨h * (n : ℕ) + 1, Nat.succ_pos _⟩
      else
        ⟨max 1 (h * (n : ℕ) - 1), by omega⟩ := rfl

@[simp]
theorem genCollatzStep_three_true : genCollatzStep 3 true = PaperLib.PNat.collatzStep := by
  ext n
  apply PNat.eq
  by_cases he : Even (n : ℕ)
  · simp [genCollatzStep_def, PaperLib.PNat.collatzStep_of_even he, he]
  · simp [genCollatzStep_def, PaperLib.PNat.collatzStep_of_odd he, he]

/-! ### 2. Preimage Decomposition and Collatz-Invariant Sequences -/

/-- Condition that `n : ℕ+` has an odd forward-preimage `(n - 1) / 3` under
`PaperLib.PNat.collatzStep`, i.e., `3 ∣ (n - 1)` and `(n - 1) / 3` is odd (note
`(n - 1) / 3 ≥ 1` automatically since `0` is even). -/
@[expose] def HasOddThirdPred (n : ℕ+) : Prop :=
  3 ∣ ((n : ℕ) - 1) ∧ Odd (((n : ℕ) - 1) / 3)

/-- Definitional unfolding of `HasOddThirdPred`. -/
lemma hasOddThirdPred_def (n : ℕ+) :
    HasOddThirdPred n ↔ 3 ∣ ((n : ℕ) - 1) ∧ Odd (((n : ℕ) - 1) / 3) := Iff.rfl

instance (n : ℕ+) : Decidable (HasOddThirdPred n) :=
  inferInstanceAs (Decidable (3 ∣ ((n : ℕ) - 1) ∧ Odd (((n : ℕ) - 1) / 3)))

/-- The positive integer `(n - 1) / 3` when `HasOddThirdPred n` holds (and `1` otherwise). -/
@[expose] def oddThirdPred (n : ℕ+) : ℕ+ :=
  if h : HasOddThirdPred n then
    ⟨((n : ℕ) - 1) / 3, by obtain ⟨m, hm⟩ := h.2; omega⟩
  else 1

/-- Definitional unfolding of `oddThirdPred`. -/
lemma oddThirdPred_def (n : ℕ+) :
    oddThirdPred n =
      if h : HasOddThirdPred n then
        ⟨((n : ℕ) - 1) / 3, by obtain ⟨m, hm⟩ := h.2; omega⟩
      else 1 := rfl

@[simp]
theorem val_oddThirdPred_of_hasOddThirdPred {n : ℕ+} (h : HasOddThirdPred n) :
    ((oddThirdPred n : ℕ+) : ℕ) = ((n : ℕ) - 1) / 3 := by
  simp [oddThirdPred_def, h]

theorem oddThirdPred_odd {n : ℕ+} (h : HasOddThirdPred n) :
    Odd ((oddThirdPred n : ℕ+) : ℕ) := by
  rw [val_oddThirdPred_of_hasOddThirdPred h]
  exact h.2

theorem collatzStep_oddThirdPred {n : ℕ+} (h : HasOddThirdPred n) :
    PaperLib.PNat.collatzStep (oddThirdPred n) = n := by
  have hodd : ¬ Even ((oddThirdPred n : ℕ+) : ℕ) :=
    Nat.not_even_iff_odd.mpr (oddThirdPred_odd h)
  apply PNat.eq
  rw [PaperLib.PNat.collatzStep_of_odd hodd, val_oddThirdPred_of_hasOddThirdPred h]
  obtain ⟨q, hq⟩ := h.1
  have hn1 : 1 ≤ (n : ℕ) := n.pos
  omega

@[simp]
theorem collatzStep_two_mul (n : ℕ+) : PaperLib.PNat.collatzStep (2 * n) = n := by
  have hev : Even ((2 * n : ℕ+) : ℕ) := ⟨(n : ℕ), by simp [two_mul]⟩
  apply PNat.eq
  rw [PaperLib.PNat.collatzStep_of_even hev]
  simp

theorem hasOddThirdPred_three_mul_add_one {m : ℕ+} (hm : Odd (m : ℕ)) :
    HasOddThirdPred (3 * m + 1) := by
  refine ⟨⟨(m : ℕ), by simp⟩, ?_⟩
  have hsub : (((3 * m + 1 : ℕ+) : ℕ) - 1) / 3 = (m : ℕ) := by simp
  rw [hsub]
  exact hm

@[simp]
theorem oddThirdPred_three_mul_add_one {m : ℕ+} (hm : Odd (m : ℕ)) :
    oddThirdPred (3 * m + 1) = m := by
  have h := hasOddThirdPred_three_mul_add_one hm
  apply PNat.eq
  rw [val_oddThirdPred_of_hasOddThirdPred h]
  simp

/-- Exact preimage characterization of `PaperLib.PNat.collatzStep`: `Col(m) = n` if and only if
either `m = 2 * n` or `HasOddThirdPred n` holds and `m = oddThirdPred n`. -/
theorem collatzStep_eq_iff (m n : ℕ+) :
    PaperLib.PNat.collatzStep m = n ↔
      m = 2 * n ∨ (HasOddThirdPred n ∧ m = oddThirdPred n) := by
  constructor
  · intro h
    by_cases hev : Even (m : ℕ)
    · left
      have hval : ((PaperLib.PNat.collatzStep m : ℕ+) : ℕ) = (n : ℕ) := congrArg PNat.val h
      rw [PaperLib.PNat.collatzStep_of_even hev] at hval
      obtain ⟨q, hq⟩ := hev
      apply PNat.eq
      simp only [PNat.mul_coe, PNat.val_ofNat]
      omega
    · right
      have hodd : Odd (m : ℕ) := Nat.not_even_iff_odd.mp hev
      have hval : ((PaperLib.PNat.collatzStep m : ℕ+) : ℕ) = (n : ℕ) := congrArg PNat.val h
      rw [PaperLib.PNat.collatzStep_of_odd hev] at hval
      have hn : n = 3 * m + 1 := PNat.eq hval.symm
      subst hn
      exact ⟨hasOddThirdPred_three_mul_add_one hodd, (oddThirdPred_three_mul_add_one hodd).symm⟩
  · rintro (rfl | ⟨h, rfl⟩)
    · exact collatzStep_two_mul n
    · exact collatzStep_oddThirdPred h

theorem two_mul_ne_oddThirdPred {n : ℕ+} (h : HasOddThirdPred n) :
    2 * n ≠ oddThirdPred n := by
  intro heq
  have hval : ((2 * n : ℕ+) : ℕ) = ((oddThirdPred n : ℕ+) : ℕ) := congrArg PNat.val heq
  rw [val_oddThirdPred_of_hasOddThirdPred h] at hval
  obtain ⟨q, hq⟩ := h.2
  simp only [PNat.mul_coe, PNat.val_ofNat] at hval
  omega

/-- A sequence $a : \mathbb{N}^+ \to \mathbb{R}$ satisfies the $\mathrm{Col}$-invariance
recurrence $a_n = a_{2n} + \mathbbm{1}_{3 \mid (n-1) \wedge \mathrm{Odd}((n-1)/3)} a_{(n-1)/3}$. -/
def IsColInvariantSeq (a : ℕ+ → ℝ) : Prop :=
  ∀ n : ℕ+, a n = a (2 * n) + if HasOddThirdPred n then a (oddThirdPred n) else 0

/-- Definitional unfolding of `IsColInvariantSeq`. -/
lemma isColInvariantSeq_def (a : ℕ+ → ℝ) :
    IsColInvariantSeq a ↔
      ∀ n : ℕ+, a n = a (2 * n) + if HasOddThirdPred n then a (oddThirdPred n) else 0 := Iff.rfl

/-- **Conjecture 2 (Arrival measure conjecture)**: for every nonnegative sequence
$a : \mathbb{N}^+ \to \mathbb{R}_{\ge 0}$ satisfying the $\mathrm{Col}$-invariance recurrence and
every $k \in \mathbb{N}^+$, if $a_k > 0$ then $a_1 > 0$. -/
def ArrivalMeasureConjecture : Prop :=
  ∀ a : ℕ+ → ℝ, (∀ n : ℕ+, 0 ≤ a n) → IsColInvariantSeq a →
    ∀ k : ℕ+, 0 < a k → 0 < a 1

/-- Definitional unfolding of `ArrivalMeasureConjecture`. -/
lemma arrivalMeasureConjecture_def :
    ArrivalMeasureConjecture ↔
      ∀ a : ℕ+ → ℝ, (∀ n : ℕ+, 0 ≤ a n) → IsColInvariantSeq a →
        ∀ k : ℕ+, 0 < a k → 0 < a 1 := Iff.rfl

/-! ### 3. Unweighted and Weighted Arrival Sequences -/

/-- The unweighted arrival sequence $a_{k,n}^{\infty} := \mathrm{encard}\{i \ge 0 : d_{k,i} = n\}$
in `ℝ≥0∞`, counting how many times the trajectory from $k$ visits $n$. -/
noncomputable def unweightedArrival (k n : ℕ+) : ℝ≥0∞ :=
  {i : ℕ | departureSeq k i = n}.encard

/-- Definitional unfolding of `unweightedArrival`. -/
lemma unweightedArrival_def (k n : ℕ+) :
    unweightedArrival k n = {i : ℕ | departureSeq k i = n}.encard := by
  unfold unweightedArrival; rfl

/-- **Conjecture 3 (Arrival conjecture)**: for every $k \in \mathbb{N}^+$,
$a_{k,1}^{\infty} \ne 0$. -/
def ArrivalConjecture : Prop :=
  ∀ k : ℕ+, unweightedArrival k 1 ≠ 0

/-- Definitional unfolding of `ArrivalConjecture`. -/
lemma arrivalConjecture_def :
    ArrivalConjecture ↔ ∀ k : ℕ+, unweightedArrival k 1 ≠ 0 := by
  unfold ArrivalConjecture; rfl

/-- Trajectory step weight $W_{k,i}(w_b, w_f)$: starts at $W_{k,0} = 1$, multiplies by $w_b$ at
even states $d_{k,i}$ and by $w_f$ at odd states $d_{k,i}$. -/
def orbitWeight (wb wf : ℂ) (k : ℕ+) : ℕ → ℂ
  | 0 => 1
  | i + 1 => (if Even ((departureSeq k i : ℕ+) : ℕ) then wb else wf) * orbitWeight wb wf k i

/-- Definitional unfolding of `orbitWeight`. -/
lemma orbitWeight_def (wb wf : ℂ) (k : ℕ+) :
    orbitWeight wb wf k = fun
      | 0 => 1
      | i + 1 =>
          (if Even ((departureSeq k i : ℕ+) : ℕ) then wb else wf) *
            orbitWeight wb wf k i := by
  funext i
  cases i <;> rfl

@[simp]
theorem orbitWeight_zero (wb wf : ℂ) (k : ℕ+) : orbitWeight wb wf k 0 = 1 := by
  unfold orbitWeight; rfl

@[simp]
theorem orbitWeight_succ (wb wf : ℂ) (k : ℕ+) (i : ℕ) :
    orbitWeight wb wf k (i + 1) =
      (if Even ((departureSeq k i : ℕ+) : ℕ) then wb else wf) * orbitWeight wb wf k i := by
  conv_lhs => unfold orbitWeight

theorem norm_orbitWeight_le (wb wf : ℂ) (k : ℕ+) (i : ℕ) :
    ‖orbitWeight wb wf k i‖ ≤ (max ‖wb‖ ‖wf‖) ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [orbitWeight_succ, norm_mul, pow_succ']
    have hstep : ‖if Even ((departureSeq k i : ℕ+) : ℕ) then wb else wf‖ ≤ max ‖wb‖ ‖wf‖ := by
      split_ifs
      · exact le_max_left _ _
      · exact le_max_right _ _
    exact mul_le_mul hstep ih (norm_nonneg _) (le_max_of_le_left (norm_nonneg wb))

theorem summable_orbitWeight {wb wf : ℂ} (hw : max ‖wb‖ ‖wf‖ < 1) (k : ℕ+) :
    Summable (orbitWeight wb wf k) := by
  refine Summable.of_norm_bounded (g := fun i : ℕ ↦ (max ‖wb‖ ‖wf‖) ^ i) ?_ ?_
  · exact summable_geometric_of_lt_one (le_max_of_le_left (norm_nonneg wb)) hw
  · exact norm_orbitWeight_le wb wf k

/-- The weighted arrival sequence
$$a_{k,n}(w_b, w_f) := \sum_{\substack{i \ge 0 \\ d_{k,i} = n}} W_{k,i}(w_b, w_f)$$
for $\max(\|w_b\|, \|w_f\|) < 1$. -/
noncomputable def weightedArrival (wb wf : ℂ) (k n : ℕ+) : ℂ :=
  ∑' i : ℕ, if departureSeq k i = n then orbitWeight wb wf k i else 0

/-- Definitional unfolding of `weightedArrival`. -/
lemma weightedArrival_def (wb wf : ℂ) (k n : ℕ+) :
    weightedArrival wb wf k n =
      ∑' i : ℕ, if departureSeq k i = n then orbitWeight wb wf k i else 0 := by
  unfold weightedArrival; rfl

theorem summable_weightedArrival_term {wb wf : ℂ} (hw : max ‖wb‖ ‖wf‖ < 1) (k n : ℕ+) :
    Summable (fun i : ℕ ↦ if departureSeq k i = n then orbitWeight wb wf k i else 0) := by
  refine Summable.of_norm_bounded (g := fun i : ℕ ↦ (max ‖wb‖ ‖wf‖) ^ i) ?_ ?_
  · exact summable_geometric_of_lt_one (le_max_of_le_left (norm_nonneg wb)) hw
  · intro i
    split_ifs
    · exact norm_orbitWeight_le wb wf k i
    · rw [norm_zero]
      exact pow_nonneg (le_max_of_le_left (norm_nonneg wb)) i

theorem summable_norm_weightedArrival_term {wb wf : ℂ} (hw : max ‖wb‖ ‖wf‖ < 1) (k n : ℕ+) :
    Summable
      (fun i : ℕ ↦ ‖if departureSeq k i = n then orbitWeight wb wf k i else 0‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ ?_)
    (summable_geometric_of_lt_one (le_max_of_le_left (norm_nonneg wb)) hw)
  split_ifs
  · exact norm_orbitWeight_le wb wf k i
  · rw [norm_zero]
    exact pow_nonneg (le_max_of_le_left (norm_nonneg wb)) i

theorem norm_weightedArrival_le {wb wf : ℂ} (hw : max ‖wb‖ ‖wf‖ < 1) (k n : ℕ+) :
    ‖weightedArrival wb wf k n‖ ≤ (1 - max ‖wb‖ ‖wf‖)⁻¹ := by
  rw [weightedArrival_def]
  have hgeom :
      HasSum (fun i : ℕ ↦ (max ‖wb‖ ‖wf‖) ^ i) (1 - max ‖wb‖ ‖wf‖)⁻¹ :=
    hasSum_geometric_of_lt_one (le_max_of_le_left (norm_nonneg wb)) hw
  calc ‖∑' i : ℕ, if departureSeq k i = n then orbitWeight wb wf k i else 0‖
      ≤ ∑' i : ℕ, ‖if departureSeq k i = n then orbitWeight wb wf k i else 0‖ :=
        norm_tsum_le_tsum_norm (summable_norm_weightedArrival_term hw k n)
    _ ≤ ∑' i : ℕ, (max ‖wb‖ ‖wf‖) ^ i := by
        refine Summable.tsum_le_tsum (fun i ↦ ?_)
          (summable_norm_weightedArrival_term hw k n) hgeom.summable
        split_ifs
        · exact norm_orbitWeight_le wb wf k i
        · rw [norm_zero]
          exact pow_nonneg (le_max_of_le_left (norm_nonneg wb)) i
    _ = (1 - max ‖wb‖ ‖wf‖)⁻¹ := hgeom.tsum_eq

/-- The weighted arrival sequence satisfies the weighted recurrence relation
$$a_{k,n} = \delta_{n,k} + w_b a_{k,2n} +
  w_f \mathbbm{1}_{3 \mid (n-1) \wedge \mathrm{Odd}((n-1)/3)} a_{k,(n-1)/3}.$$ -/
theorem weightedArrival_eq_recurrence {wb wf : ℂ} (hw : max ‖wb‖ ‖wf‖ < 1) (k n : ℕ+) :
    weightedArrival wb wf k n =
      (if n = k then 1 else 0) + wb * weightedArrival wb wf k (2 * n) +
        if HasOddThirdPred n then wf * weightedArrival wb wf k (oddThirdPred n) else 0 := by
  rw [weightedArrival_def, (summable_weightedArrival_term hw k n).tsum_eq_zero_add]
  have hzero : (if departureSeq k 0 = n then orbitWeight wb wf k 0 else 0) =
      if n = k then 1 else 0 := by
    by_cases hnk : n = k
    · subst hnk; simp
    · have hkn : k ≠ n := Ne.symm hnk
      simp [hkn, hnk]
  rw [hzero]
  have hsplit :
      (fun j : ℕ ↦ if departureSeq k (j + 1) = n then orbitWeight wb wf k (j + 1) else 0) =
        fun j : ℕ ↦
          wb * (if departureSeq k j = 2 * n then orbitWeight wb wf k j else 0) +
          if HasOddThirdPred n then
            wf * (if departureSeq k j = oddThirdPred n then orbitWeight wb wf k j else 0)
          else 0 := by
    ext j
    have hsucc : (departureSeq k (j + 1) = n) ↔
        (departureSeq k j = 2 * n ∨ (HasOddThirdPred n ∧ departureSeq k j = oddThirdPred n)) := by
      rw [departureSeq_succ, collatzStep_eq_iff]
    by_cases h2 : departureSeq k j = 2 * n
    · have heq_succ : departureSeq k (j + 1) = n := hsucc.mpr (Or.inl h2)
      have hev : Even ((departureSeq k j : ℕ+) : ℕ) := by
        rw [h2]; exact ⟨(n : ℕ), by simp [two_mul]⟩
      have hne_pred : ¬ (HasOddThirdPred n ∧ departureSeq k j = oddThirdPred n) := by
        rintro ⟨hodd, heq⟩
        exact two_mul_ne_oddThirdPred hodd (h2.symm.trans heq)
      rw [ite_eq_left heq_succ, orbitWeight_succ, ite_eq_left hev, ite_eq_left h2]
      by_cases hpred : HasOddThirdPred n
      · have hne_o : departureSeq k j ≠ oddThirdPred n := fun h ↦ hne_pred ⟨hpred, h⟩
        rw [ite_eq_left hpred, ite_eq_right hne_o, mul_zero, add_zero]
      · rw [ite_eq_right hpred, add_zero]
    · by_cases hodd : HasOddThirdPred n ∧ departureSeq k j = oddThirdPred n
      · have heq_succ : departureSeq k (j + 1) = n := hsucc.mpr (Or.inr hodd)
        have hnot : ¬ Even ((departureSeq k j : ℕ+) : ℕ) := by
          rw [hodd.2]; exact Nat.not_even_iff_odd.mpr (oddThirdPred_odd hodd.1)
        rw [ite_eq_left heq_succ, orbitWeight_succ, ite_eq_right hnot, ite_eq_right h2,
          mul_zero, zero_add, ite_eq_left hodd.1, ite_eq_left hodd.2]
      · have hnot_succ : ¬ departureSeq k (j + 1) = n := by
          rw [hsucc]; tauto
        rw [ite_eq_right hnot_succ, ite_eq_right h2, mul_zero, zero_add]
        by_cases hpred : HasOddThirdPred n
        · have hne_o : departureSeq k j ≠ oddThirdPred n := fun h ↦ hodd ⟨hpred, h⟩
          rw [ite_eq_left hpred, ite_eq_right hne_o, mul_zero]
        · rw [ite_eq_right hpred]
  have hs2 : Summable (fun j : ℕ ↦
      wb * (if departureSeq k j = 2 * n then orbitWeight wb wf k j else 0)) :=
    (summable_weightedArrival_term hw k (2 * n)).mul_left wb
  have hs3 : Summable (fun j : ℕ ↦
      if HasOddThirdPred n then
        wf * (if departureSeq k j = oddThirdPred n then orbitWeight wb wf k j else 0)
      else 0) := by
    by_cases hpred : HasOddThirdPred n
    · simp only [hpred, ↓reduceIte]
      exact (summable_weightedArrival_term hw k (oddThirdPred n)).mul_left wf
    · simp only [hpred, ↓reduceIte]
      exact summable_zero
  rw [hsplit, hs2.tsum_add hs3, tsum_mul_left, weightedArrival_def]
  by_cases hpred : HasOddThirdPred n
  · simp only [hpred, ↓reduceIte, tsum_mul_left, weightedArrival_def, add_assoc]
  · simp only [hpred, ↓reduceIte, tsum_zero, add_assoc]

/-- Support implication (Eq. 3): if `weightedArrival wb wf k n ≠ 0` (for
`max ‖wb‖ ‖wf‖ < 1`), then there exists `i : ℕ` such that `departureSeq k i = n`. -/
theorem exists_departureSeq_eq_of_weightedArrival_ne_zero {wb wf : ℂ}
    (_hw : max ‖wb‖ ‖wf‖ < 1) {k n : ℕ+} (hne : weightedArrival wb wf k n ≠ 0) :
    ∃ i : ℕ, departureSeq k i = n := by
  by_contra hnone
  push Not at hnone
  apply hne
  rw [weightedArrival_def]
  have hzero :
      (fun i : ℕ ↦ if departureSeq k i = n then orbitWeight wb wf k i else 0) = fun _ ↦ 0 := by
    ext i
    simp [hnone i]
  rw [hzero, tsum_zero]

/-- For strictly positive real weights `wb, wf : ℝ` with `max wb wf < 1` (i.e. `wb < 1` and
`wf < 1`), `weightedArrival` is nonnegative real-valued and strictly positive if and only if `n`
lies in the departure orbit of `k`. -/
theorem weightedArrival_ne_zero_iff {wb wf : ℝ} (hwb : 0 < wb) (hwf : 0 < wf)
    (hw : max wb wf < 1) (k n : ℕ+) :
    weightedArrival (wb : ℂ) (wf : ℂ) k n ≠ 0 ↔ ∃ i : ℕ, departureSeq k i = n := by
  have hnorm : max ‖(wb : ℂ)‖ ‖(wf : ℂ)‖ < 1 := by
    simpa [Complex.norm_real, Real.norm_of_nonneg hwb.le, Real.norm_of_nonneg hwf.le] using hw
  constructor
  · exact exists_departureSeq_eq_of_weightedArrival_ne_zero hnorm
  · rintro ⟨i₀, hi₀⟩
    have hweight_real : ∀ i : ℕ,
        ∃ r : ℝ, 0 < r ∧ orbitWeight (wb : ℂ) (wf : ℂ) k i = (r : ℂ) := by
      intro i
      induction i with
      | zero => exact ⟨1, zero_lt_one, by simp⟩
      | succ i ih =>
        obtain ⟨r, hr, hri⟩ := ih
        rw [orbitWeight_succ, hri]
        split_ifs
        · exact ⟨wb * r, mul_pos hwb hr, by push_cast; rfl⟩
        · exact ⟨wf * r, mul_pos hwf hr, by push_cast; rfl⟩
    let g : ℕ → ℝ := fun i ↦
      if departureSeq k i = n then (hweight_real i).choose else 0
    have hg_cast : ∀ i : ℕ,
        (if departureSeq k i = n then orbitWeight (wb : ℂ) (wf : ℂ) k i else 0) = (g i : ℂ) := by
      intro i
      dsimp only [g]
      split_ifs
      · exact (hweight_real i).choose_spec.2
      · simp
    have hg_nonneg : ∀ i : ℕ, 0 ≤ g i := by
      intro i
      dsimp only [g]
      split_ifs
      · exact (hweight_real i).choose_spec.1.le
      · exact le_rfl
    have hg_summable : Summable g := by
      have hs := summable_norm_weightedArrival_term hnorm k n
      refine Summable.of_nonneg_of_le hg_nonneg (fun i ↦ ?_) hs
      rw [hg_cast i, Complex.norm_real, Real.norm_of_nonneg (hg_nonneg i)]
    have hg_pos : 0 < g i₀ := by
      dsimp only [g]
      rw [ite_eq_left hi₀]
      exact (hweight_real i₀).choose_spec.1
    have htsum_pos : 0 < ∑' i : ℕ, g i :=
      hg_summable.tsum_pos hg_nonneg i₀ hg_pos
    rw [weightedArrival_def]
    simp_rw [hg_cast]
    rw [← Complex.ofReal_tsum]
    exact Complex.ofReal_ne_zero.mpr htsum_pos.ne'

namespace Nat

/-- Local alias for `PaperLib.Nat.collatzStep`. -/
abbrev collatzStep : ℕ → ℕ := PaperLib.Nat.collatzStep

/-- Characterization of `PaperLib.Nat.CollatzConjecture` in terms of `collatzStep`. -/
theorem collatzConjecture_iff :
    PaperLib.Nat.CollatzConjecture ↔
      ∀ n₀ : ℕ, 1 ≤ n₀ → ∃ k : ℕ, 1 ≤ k ∧ collatzStep^[k] n₀ = 1 :=
  PaperLib.Nat.collatzConjecture_iff

/-- Evaluation of `collatzStep` on an even natural number. -/
theorem collatzStep_of_even {n : ℕ} (hn : Even n) : collatzStep n = n / 2 :=
  PaperLib.Nat.collatzStep_of_even hn

/-- Evaluation of `collatzStep` on an odd natural number. -/
theorem collatzStep_of_odd {n : ℕ} (hn : Odd n) : collatzStep n = (3 * n + 1) / 2 :=
  PaperLib.Nat.collatzStep_of_odd hn

/-- Even iterates of `collatzStep` starting at `1` return to `1`. -/
theorem collatzStep_iterate_two_mul_one (k : ℕ) : collatzStep^[2 * k] 1 = 1 :=
  PaperLib.Nat.collatzStep_iterate_two_mul_one k

/-- Iterates of `collatzStep` preserve strict positivity. -/
theorem collatzStep_iterate_pos {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < collatzStep^[k] n :=
  PaperLib.Nat.collatzStep_iterate_pos hn k

end Nat

namespace PNat

/-- Local alias for `PaperLib.PNat.collatzStep`. -/
abbrev collatzStep : ℕ+ → ℕ+ := PaperLib.PNat.collatzStep

/-- Evaluation of `PNat.collatzStep` on an even positive integer. -/
theorem collatzStep_of_even {n : ℕ+} (hn : Even (n : ℕ)) :
    ((collatzStep n : ℕ+) : ℕ) = (n : ℕ) / 2 :=
  PaperLib.PNat.collatzStep_of_even hn

/-- Evaluation of `PNat.collatzStep` on an odd positive integer. -/
theorem collatzStep_of_odd {n : ℕ+} (hn : ¬ Even (n : ℕ)) :
    ((collatzStep n : ℕ+) : ℕ) = 3 * (n : ℕ) + 1 :=
  PaperLib.PNat.collatzStep_of_odd hn

/-- Value of `PNat.collatzStep` at `1`. -/
theorem collatzStep_one : collatzStep 1 = 4 :=
  PaperLib.PNat.collatzStep_one

/-- Value of `PNat.collatzStep` at `2`. -/
theorem collatzStep_two : collatzStep 2 = 1 :=
  PaperLib.PNat.collatzStep_two

/-- Three-step cycle `1 ↦ 4 ↦ 2 ↦ 1` under `PNat.collatzStep`. -/
theorem collatzStep_iterate_three_one : (collatzStep^[3]) 1 = 1 :=
  PaperLib.PNat.collatzStep_iterate_three_one

end PNat

namespace NumberTheory

/-- Equivalence between `PaperLib.Nat.CollatzConjecture` and the uncompressed `ℕ+` formulation. -/
theorem collatzConjecture_iff :
    PaperLib.Nat.CollatzConjecture ↔ ∀ k : ℕ+, ∃ m : ℕ, (PNat.collatzStep^[m]) k = 1 :=
  PaperLib.Nat.collatzConjecture_iff_pnat

end NumberTheory

end Papers.arxiv_2305_10117
