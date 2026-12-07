module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Banghua Zhu, Ziao Wang, Nadim Ghaddar,
   Jiantao Jiao, Lele Wang, "Noisy Computing of the $\mathsf{OR}$ and $\mathsf{MAX}$ Functions",
   arXiv:2309.03986 (v1), https://arxiv.org/abs/2309.03986. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2309_03986.Basic
public import Papers.arxiv_2309_03986.Defs
public import Papers.arxiv_2309_03986.SequentialPolicy

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Information-Theoretic Lower Bound for Noisy $\mathsf{MAX}$ and Theorem 2.3

This module formalizes Section 4.1 and Theorem 2.3 (the shifted-permutation hard instances
$\mathbf{z}_1, \ldots, \mathbf{z}_{n-1}$, divergence decomposition over pairwise comparisons,
the minimax error lower bound with sharp denominator $n - 1$, the sample complexity lower bound,
the asymptotic $(1 - o(1))$ ratio to $n \log(1/\delta)/D_{\mathsf{KL}}(p \| 1-p)$, and the
explicit $n = 2, m = 1, p = 1/16$ counterexample to the unshifted denominator $n$ in line 255)
from Banghua Zhu, Ziao Wang, Nadim Ghaddar, Jiantao Jiao, and Lele Wang, *"Noisy Computing of the
$\mathsf{OR}$ and $\mathsf{MAX}$ Functions"* (`arXiv:2309.03986v1`), under standard Lean axioms.

## Main declarations

- **Shifted Permutations & Comparison Disagreement**:
  - `lastIndex`, `maxBaseSeq`, `strictMono_maxBaseSeq`, `strictMaxIndex_lastIndex_of_strictMono`,
    `maxIndex_eq_lastIndex_of_strictMono`.
  - `maxShiftedIdx`, `maxShiftedSeq`, `strictMaxIndex_maxShiftedSeq`, `maxIndex_maxShiftedSeq`,
    `maxIndex_ne_maxIndex_maxShiftedSeq`.
  - `decide_maxShiftedSeq_lt_ne_iff`, `binaryKLDiv_maxQueryEnv_maxShiftedSeq`.
- **Pairwise Comparison Counts & Theorem 2.3**:
  - `pairComparisonCount`, `QueryTree.pairComparisonCount`,
    `RandSeqPolicy.pairComparisonCount`,
    `transcriptKL_maxQueryEnv_maxShiftedSeq`, `sum_pairComparisonCount_le_expectedTotalQueries`,
    `exists_lt_lastIndex_sum_pairComparisonCount_le`.
  - `RandQueryPolicy.exists_max_lower_bound_of_strictMono`,
    `RandQueryPolicy.thm_max_lower_errorProb`, `RandQueryPolicy.thm_max_lower_errorProb_of_all`,
    `QueryTree.thm_max_lower_errorProb`, `RandSeqPolicy.exists_max_lower_bound_of_strictMono`,
    `RandSeqPolicy.exists_max_lower_bound_of_injective`, `RandSeqPolicy.thm_max_lower_errorProb`,
    `RandSeqPolicy.thm_max_lower_errorProb_of_injective`,
    `RandSeqPolicy.thm_max_lower_errorProb_of_all`,
    `RandSeqPolicy.thm_max_lower_errorProb_of_ennreal_le`,
    `RandQueryPolicy.thm_max_lower_queries`, `RandQueryPolicy.thm_max_lower_queries_of_all`,
    `QueryTree.thm_max_lower_queries`, `RandSeqPolicy.thm_max_lower_queries`,
    `RandSeqPolicy.thm_max_lower_queries_of_injective`,
    `RandSeqPolicy.thm_max_lower_queries_of_all`, `RandSeqPolicy.thm_max_lower_ennrealQueries`,
    `RandSeqPolicy.thm_max_lower_ennrealQueries_of_injective`,
    `RandSeqPolicy.thm_max_lower_ennrealQueries_iSup`, `thm_max_lower_asymptotic_ratio`,
    `noisyMax_minimax_lower_bound_tree`, `noisyMax_minimax_lower_bound_seq`.
- **Counterexample to Unshifted Denominator $n$ (Theorem 2.3 summary display, line 255) &
  `RandSeqPolicy` Non-Vacuity Witness**:
  - `singleComparisonTree`, `singleComparisonTree_expectedTotalQueries`,
    `singleComparisonTree_errorProb_tieBreak`, `singleComparisonTree_errorProb_of_ne`,
    `thm_max_lower_unshifted_denominator_counterexample`, `singleComparisonSeq`,
    `singleComparisonSeq_expectedTotalQueries`, `singleComparisonSeq_errorProb_of_ne`,
    `exists_randSeqPolicy_thm_max_lower_witness`.

## Source correspondence

- `journal_paper.tex`:
  - Section 2.3 (lines 252–258).
  - Section 4.1 (lines 486–511).

## Formalization Notes

- **Theorem 2.3 summary display vs. Section 4.1 proof (`arXiv:2309.03986v1`, Section 2.3,
  Theorem 2.3, line 255 vs. Section 4.1, lines 505 and 509)**:
  In Section 4.1 (lines 503–509), the $n - 1$ shifted alternative sequences
  $\mathbf{z}_1, \ldots, \mathbf{z}_{n-1}$ yield an average comparison count of at most
  $\frac{m}{n - 1}$, proving the sharp minimax lower bound
  $\frac{1}{4}\exp(-\frac{m \cdot D_{\mathsf{KL}}(p \| 1-p)}{n - 1})$ (line 505) and sample
  complexity bound $m \ge \frac{(n - 1)\log(1/(4\delta))}{D_{\mathsf{KL}}(p \| 1-p)}$ (line 509).
  The summary display in Theorem 2.3 (line 255) writes $n$ in place of $n - 1$; at
  $n = 2, m = 1, p = \frac{1}{16}$, a single noisy comparison achieves error probability
  $\frac{1}{16} < \frac{1}{4}\exp(-\frac{1}{2} D_{\mathsf{KL}}(\frac{1}{16} \| \frac{15}{16}))$
  (`thm_max_lower_unshifted_denominator_counterexample`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2309_03986

/-! ### Section 4.1: Lower Bound for Noisy $\mathsf{MAX}$ and Theorem 2.3 -/

/-- The last index $\langle n - 1, \ldots \rangle \in \mathrm{Fin}\ n$ for $n \ge 1$. -/
def lastIndex (n : ℕ) [NeZero n] : Fin n :=
  ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩

/-- Underlying natural number value of `lastIndex n`. -/
@[simp, grind =]
theorem val_lastIndex (n : ℕ) [NeZero n] : (lastIndex n).val = n - 1 := by
  unfold lastIndex; rfl

/-- Every index $k \in \mathrm{Fin}\ n$ satisfies $k \le \mathrm{lastIndex}\ n$. -/
theorem le_lastIndex {n : ℕ} [NeZero n] (k : Fin n) : k ≤ lastIndex n :=
  Nat.le_sub_one_of_lt k.isLt

/-- An index $k \in \mathrm{Fin}\ n$ satisfies $k.val < n - 1$ if and only if
$k \neq \mathrm{lastIndex}\ n$. -/
theorem val_lt_sub_one_iff_ne_lastIndex {n : ℕ} [NeZero n] (k : Fin n) :
    k.val < n - 1 ↔ k ≠ lastIndex n := by
  have hk : k.val ≤ n - 1 := Nat.le_sub_one_of_lt k.isLt
  rw [ne_eq, Fin.ext_iff, val_lastIndex]; omega

/-- Canonical strictly increasing reference sequence $y_k = k$ on $\mathrm{Fin}\ n$ for the
proof of Theorem 2.3 (Section 4.1, line 490). -/
def maxBaseSeq (n : ℕ) (k : Fin n) : ℝ := (k.val : ℝ)

/-- Definitional evaluation of `maxBaseSeq`. -/
@[simp, grind =]
theorem maxBaseSeq_apply (n : ℕ) (k : Fin n) : maxBaseSeq n k = (k.val : ℝ) := by
  unfold maxBaseSeq; rfl

/-- `maxBaseSeq n` is strictly increasing. -/
theorem strictMono_maxBaseSeq (n : ℕ) : StrictMono (maxBaseSeq n) := fun _ _ h ↦
  Nat.cast_lt.mpr h

/-- Any strictly increasing sequence $y : \mathrm{Fin}\ n \to \mathbb{R}$ ($n \ge 1$) has unique
strict maximum at `lastIndex n`. -/
theorem strictMaxIndex_lastIndex_of_strictMono {n : ℕ} [NeZero n] {y : Fin n → ℝ}
    (hy : StrictMono y) : StrictMaxIndex y (lastIndex n) :=
  (strictMaxIndex_def _ _).mpr fun j hj ↦ hy (lt_of_le_of_ne (le_lastIndex j) hj)

/-- For any strictly increasing sequence $y : \mathrm{Fin}\ n \to \mathbb{R}$ ($n \ge 1$),
`maxIndex y = lastIndex n` (Section 4.1, line 490). -/
theorem maxIndex_eq_lastIndex_of_strictMono {n : ℕ} [NeZero n] {y : Fin n → ℝ}
    (hy : StrictMono y) : maxIndex y = lastIndex n :=
  maxIndex_eq_of_strictMaxIndex (strictMaxIndex_lastIndex_of_strictMono hy)

/-- Index permutation mapping $k \in \mathrm{Fin}\ n$ to its source index in $\mathbf{y}$ under the
shifted sequence $\mathbf{z}_i = (y_0, \ldots, y_{i-1}, y_{n-1}, y_i, \ldots, y_{n-2})$
(Section 4.1, line 490). -/
def maxShiftedIdx {n : ℕ} [NeZero n] (i k : Fin n) : Fin n :=
  if k.val < i.val then k
  else if k.val = i.val then lastIndex n
  else ⟨k.val - 1, by omega⟩

/-- Shifted sequence $\mathbf{z}_i = (y_0, \ldots, y_{i-1}, y_{n-1}, y_i, \ldots, y_{n-2})$
obtained by moving the last element $y_{n-1}$ of $\mathbf{y}$ to position $i$ and shifting
$y_i, \ldots, y_{n-2}$ by one position (Section 4.1, line 490). -/
def maxShiftedSeq {n : ℕ} [NeZero n] (y : Fin n → ℝ) (i k : Fin n) : ℝ :=
  if k.val < i.val then y k
  else if k.val = i.val then y (lastIndex n)
  else y ⟨k.val - 1, by omega⟩

/-- Definitional unfolding of `maxShiftedSeq`. -/
theorem maxShiftedSeq_def {n : ℕ} [NeZero n] (y : Fin n → ℝ) (i k : Fin n) :
    maxShiftedSeq y i k =
      if k.val < i.val then y k
      else if k.val = i.val then y (lastIndex n)
      else y ⟨k.val - 1, by omega⟩ := by
  unfold maxShiftedSeq; rfl

/-- Representation of `maxShiftedSeq` as composition with `maxShiftedIdx`. -/
theorem maxShiftedSeq_eq_apply_maxShiftedIdx {n : ℕ} [NeZero n] (y : Fin n → ℝ) (i k : Fin n) :
    maxShiftedSeq y i k = y (maxShiftedIdx i k) := by
  unfold maxShiftedSeq maxShiftedIdx; split_ifs <;> rfl

/-- At index $i$, `maxShiftedSeq y i i = y (lastIndex n)`. -/
@[simp, grind =]
theorem maxShiftedSeq_self {n : ℕ} [NeZero n] (y : Fin n → ℝ) (i : Fin n) :
    maxShiftedSeq y i i = y (lastIndex n) := by simp [maxShiftedSeq]

/-- `maxShiftedIdx i` is injective on $\mathrm{Fin}\ n$. -/
theorem injective_maxShiftedIdx {n : ℕ} [NeZero n] (i : Fin n) :
    Function.Injective (maxShiftedIdx i) := by
  intro a b hab
  have hval : (maxShiftedIdx i a).val = (maxShiftedIdx i b).val := congrArg Fin.val hab
  unfold maxShiftedIdx at hval
  have ha := a.isLt; have hb := b.isLt; have hi := i.isLt
  ext; split_ifs at hval <;> simp_all <;> omega

/-- If `y` is injective, then `maxShiftedSeq y i` is injective. -/
theorem injective_maxShiftedSeq {n : ℕ} [NeZero n] {y : Fin n → ℝ}
    (hy : Function.Injective y) (i : Fin n) :
    Function.Injective (maxShiftedSeq y i) := fun a b hab ↦ by
  rw [maxShiftedSeq_eq_apply_maxShiftedIdx, maxShiftedSeq_eq_apply_maxShiftedIdx] at hab
  exact injective_maxShiftedIdx i (hy hab)

/-- For any strictly increasing $y : \mathrm{Fin}\ n \to \mathbb{R}$, the shifted sequence
$\mathbf{z}_i = \mathrm{maxShiftedSeq}\ y\ i$ has unique strict maximum at index $i$
(Section 4.1, line 490). -/
theorem strictMaxIndex_maxShiftedSeq {n : ℕ} [NeZero n] {y : Fin n → ℝ}
    (hy : StrictMono y) (i : Fin n) :
    StrictMaxIndex (maxShiftedSeq y i) i := by
  rw [strictMaxIndex_def]
  intro j hj
  rw [maxShiftedSeq_eq_apply_maxShiftedIdx, maxShiftedSeq_self]
  apply hy
  change (maxShiftedIdx i j).val < n - 1
  unfold maxShiftedIdx
  have hj_lt := j.isLt; have hi_lt := i.isLt; have hne : j.val ≠ i.val := Fin.val_ne_of_ne hj
  split_ifs <;> simp_all <;> omega

/-- For any strictly increasing $y : \mathrm{Fin}\ n \to \mathbb{R}$,
$\mathsf{MAX}(\mathbf{z}_i) = i$ (Section 4.1, line 490). -/
@[simp, grind =]
theorem maxIndex_maxShiftedSeq {n : ℕ} [NeZero n] {y : Fin n → ℝ}
    (hy : StrictMono y) (i : Fin n) :
    maxIndex (maxShiftedSeq y i) = i :=
  maxIndex_eq_of_strictMaxIndex (strictMaxIndex_maxShiftedSeq hy i)

/-- Whenever $i.val < n - 1$ and `StrictMono y`, $\mathsf{MAX}(\mathbf{y}) \neq
\mathsf{MAX}(\mathbf{z}_i)$ (Section 4.1, line 494). -/
theorem maxIndex_ne_maxIndex_maxShiftedSeq {n : ℕ} [NeZero n] {y : Fin n → ℝ}
    (hy : StrictMono y) {i : Fin n} (hi : i.val < n - 1) :
    maxIndex y ≠ maxIndex (maxShiftedSeq y i) := by
  rw [maxIndex_eq_lastIndex_of_strictMono hy, maxIndex_maxShiftedSeq hy]
  exact ((val_lt_sub_one_iff_ne_lastIndex i).mp hi).symm

/-- Exact characterization of pairwise comparisons on which $\mathbf{y}$ and $\mathbf{z}_i$
disagree (Section 4.1, line 503): for `StrictMono y` and any pair
$(u, v) \in \mathrm{Fin}\ n \times \mathrm{Fin}\ n$,
`decide (maxShiftedSeq y i u < maxShiftedSeq y i v) ≠ decide (y u < y v)` if and only if
`(u = i ∧ i < v) ∨ (v = i ∧ i < u)`. -/
theorem decide_maxShiftedSeq_lt_ne_iff {n : ℕ} [NeZero n] {y : Fin n → ℝ}
    (hy : StrictMono y) (i u v : Fin n) :
    (decide (maxShiftedSeq y i u < maxShiftedSeq y i v) ≠ decide (y u < y v)) ↔
      ((u = i ∧ i < v) ∨ (v = i ∧ i < u)) := by
  rw [maxShiftedSeq_eq_apply_maxShiftedIdx, maxShiftedSeq_eq_apply_maxShiftedIdx]
  simp only [ne_eq, decide_eq_decide, hy.lt_iff_lt, Fin.ext_iff, Fin.lt_def]
  unfold maxShiftedIdx
  have hu := u.isLt; have hv := v.isLt; have hi := i.isLt
  split_ifs <;> simp_all <;> omega

/-- Per-query binary KL divergence between the query environments of $\mathbf{y}$ and
$\mathbf{z}_i$: equal to `bscKL p` when query $q = (u, v)$ compares $i$ with some $j > i$ (in
either order), and `0` otherwise. -/
theorem binaryKLDiv_maxQueryEnv_maxShiftedSeq {n : ℕ} [NeZero n] {y : Fin n → ℝ}
    (hy : StrictMono y) (p : ℝ) (i : Fin n) (q : Fin n × Fin n) :
    InformationTheory.binaryKLDiv (maxQueryEnv p y q)
        (maxQueryEnv p (maxShiftedSeq y i) q) =
      if (q.fst = i ∧ i < q.snd) ∨ (q.snd = i ∧ i < q.fst) then bscKL p else 0 := by
  rw [maxQueryEnv_def, maxQueryEnv_def, binaryKLDiv_bscBitParam]
  have hiff := decide_maxShiftedSeq_lt_ne_iff hy i q.fst q.snd
  by_cases h : (q.fst = i ∧ i < q.snd) ∨ (q.snd = i ∧ i < q.fst)
  · have hne := (hiff.mpr h).symm; simp [h, hne]
  · have heq := not_ne_iff.mp fun hne ↦ h (hiff.mp hne.symm); simp [h, heq]

/-- Expected unordered pairwise comparison count $\mathbb{E}_{\mathbf{y}}[M_{i, j}] =
\mathbb{E}_{\mathbf{y}}[M_{(i, j)}] + \mathbb{E}_{\mathbf{y}}[M_{(j, i)}]$ between elements $i$
and $j$ under a randomized policy `pol` and input $\mathbf{y}$ (Section 4.1, line 492). -/
noncomputable def pairComparisonCount {ι : Type*} [Fintype ι] {n : ℕ}
    (pol : RandQueryPolicy ι (Fin n × Fin n) (Fin n)) (p : ℝ) (y : Fin n → ℝ)
    (i j : Fin n) : ℝ :=
  pol.expectedQueryCount (maxQueryEnv p y) (i, j) +
    pol.expectedQueryCount (maxQueryEnv p y) (j, i)

/-- Expected unordered pairwise comparison count $\mathbb{E}_{\mathbf{y}}[M_{i, j}]$ for a
deterministic `QueryTree`. -/
noncomputable def QueryTree.pairComparisonCount {n : ℕ}
    (T : QueryTree (Fin n × Fin n) (Fin n)) (p : ℝ) (y : Fin n → ℝ) (i j : Fin n) : ℝ :=
  T.expectedQueryCount (maxQueryEnv p y) (i, j) +
    T.expectedQueryCount (maxQueryEnv p y) (j, i)

theorem QueryTree.pairComparisonCount_nonneg {n : ℕ}
    (T : QueryTree (Fin n × Fin n) (Fin n)) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (y : Fin n → ℝ) (i j : Fin n) :
    0 ≤ T.pairComparisonCount p y i j := by
  have hν : ∀ q : Fin n × Fin n, maxQueryEnv p y q ∈ Set.Icc 0 1 := fun _ ↦ by
    rw [maxQueryEnv_def]; exact bscBitParam_mem_Icc hp0 hp1 _
  exact add_nonneg (T.expectedQueryCount_nonneg hν (i, j))
    (T.expectedQueryCount_nonneg hν (j, i))

/-- Nonnegativity of `pairComparisonCount` for $p \in [0, 1]$. -/
theorem pairComparisonCount_nonneg {ι : Type*} [Fintype ι] {n : ℕ}
    (pol : RandQueryPolicy ι (Fin n × Fin n) (Fin n)) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (y : Fin n → ℝ) (i j : Fin n) :
    0 ≤ pairComparisonCount pol p y i j := by
  have hν : ∀ q : Fin n × Fin n, maxQueryEnv p y q ∈ Set.Icc 0 1 := fun _ ↦ by
    rw [maxQueryEnv_def]; exact bscBitParam_mem_Icc hp0 hp1 _
  exact add_nonneg (pol.expectedQueryCount_nonneg hν (i, j))
    (pol.expectedQueryCount_nonneg hν (j, i))

private lemma sum_mul_binaryKLDiv_maxShiftedSeq {n : ℕ} [NeZero n]
    (cnt : Fin n × Fin n → ℝ) (p : ℝ) {y : Fin n → ℝ} (hy : StrictMono y) (i : Fin n) :
    (∑ q : Fin n × Fin n,
        cnt q * InformationTheory.binaryKLDiv (maxQueryEnv p y q)
          (maxQueryEnv p (maxShiftedSeq y i) q)) =
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), (cnt (i, j) + cnt (j, i))) * bscKL p := by
  simp_rw [binaryKLDiv_maxQueryEnv_maxShiftedSeq hy p i, mul_ite, mul_zero]
  rw [← Finset.sum_filter, ← Finset.sum_mul]
  congr 1
  let s₁ : Finset (Fin n × Fin n) :=
    Finset.univ.filter (fun q : Fin n × Fin n ↦ q.fst = i ∧ i < q.snd)
  let s₂ : Finset (Fin n × Fin n) :=
    Finset.univ.filter (fun q : Fin n × Fin n ↦ q.snd = i ∧ i < q.fst)
  have hunion :
      Finset.univ.filter (fun q : Fin n × Fin n ↦
          (q.fst = i ∧ i < q.snd) ∨ (q.snd = i ∧ i < q.fst)) =
        s₁ ∪ s₂ := Finset.filter_or _ _ _
  have hdisj : Disjoint s₁ s₂ := by
    rw [Finset.disjoint_filter]
    rintro ⟨u, v⟩ _ ⟨hu, huv⟩ ⟨hv, _⟩
    simp only at hu hv huv
    subst hu hv
    exact lt_irrefl _ huv
  rw [hunion, Finset.sum_union hdisj, Finset.sum_add_distrib]
  congr 1
  · dsimp only [s₁]
    rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [ite_and, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp [Finset.sum_filter]
  · dsimp only [s₂]
    rw [Finset.sum_filter, Fintype.sum_prod_type_right, Finset.sum_comm]
    simp_rw [ite_and, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp [Finset.sum_filter]

/-- **Section 4.1 Divergence Decomposition Identity (line 501)**:
for any strictly increasing sequence $y : \mathrm{Fin}\ n \to \mathbb{R}$, $p \in (0, 1)$, and
$i \in \mathrm{Fin}\ n$,
$$D_{\mathsf{KL}}(\mathbb{P}_{\mathbf{y}} \| \mathbb{P}_{\mathbf{z}_i}) =
  \left(\sum_{j > i} \mathbb{E}_{\mathbf{y}}[M_{i, j}]\right) D_{\mathsf{KL}}(p \| 1-p).$$ -/
theorem transcriptKL_maxQueryEnv_maxShiftedSeq {ι : Type*} [Fintype ι] {n : ℕ} [NeZero n]
    (pol : RandQueryPolicy ι (Fin n × Fin n) (Fin n)) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {y : Fin n → ℝ} (hy : StrictMono y) (i : Fin n) :
    pol.transcriptKL (maxQueryEnv p y) (maxQueryEnv p (maxShiftedSeq y i)) =
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
        pairComparisonCount pol p y i j) * bscKL p := by
  have hν : ∀ q, maxQueryEnv p y q ∈ Set.Ioo 0 1 := fun _ ↦ by
    rw [maxQueryEnv_def]; exact bscBitParam_mem_Ioo hp0 hp1 _
  have hμ : ∀ q, maxQueryEnv p (maxShiftedSeq y i) q ∈ Set.Ioo 0 1 := fun _ ↦ by
    rw [maxQueryEnv_def]; exact bscBitParam_mem_Ioo hp0 hp1 _
  rw [pol.transcriptKL_eq_sum_expectedQueryCount_mul hν hμ]
  exact sum_mul_binaryKLDiv_maxShiftedSeq _ p hy i

/-- **Section 4.1 Divergence Decomposition Identity for `QueryTree` (line 501)**. -/
theorem QueryTree.transcriptKL_maxQueryEnv_maxShiftedSeq {n : ℕ} [NeZero n]
    (T : QueryTree (Fin n × Fin n) (Fin n)) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {y : Fin n → ℝ} (hy : StrictMono y) (i : Fin n) :
    T.transcriptKL (maxQueryEnv p y) (maxQueryEnv p (maxShiftedSeq y i)) =
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
        T.pairComparisonCount p y i j) * bscKL p := by
  have hν : ∀ q, maxQueryEnv p y q ∈ Set.Ioo 0 1 := fun _ ↦ by
    rw [maxQueryEnv_def]; exact bscBitParam_mem_Ioo hp0 hp1 _
  have hμ : ∀ q, maxQueryEnv p (maxShiftedSeq y i) q ∈ Set.Ioo 0 1 := fun _ ↦ by
    rw [maxQueryEnv_def]; exact bscBitParam_mem_Ioo hp0 hp1 _
  rw [T.transcriptKL_eq_sum_expectedQueryCount_mul hν hμ]
  exact sum_mul_binaryKLDiv_maxShiftedSeq _ p hy i

private lemma sum_pairComparisonCount_le_sum_queryCount {n : ℕ} [NeZero n]
    (cnt : Fin n × Fin n → ℝ) (hnn : ∀ q, 0 ≤ cnt q) :
    (∑ i ∈ Finset.univ.erase (lastIndex n),
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), (cnt (i, j) + cnt (j, i))) ≤
      ∑ q : Fin n × Fin n, cnt q := by
  have hle_univ :
      (∑ i ∈ Finset.univ.erase (lastIndex n),
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), (cnt (i, j) + cnt (j, i))) ≤
      ∑ i : Fin n,
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), (cnt (i, j) + cnt (j, i)) :=
    Finset.sum_le_univ_sum_of_nonneg fun i ↦
      Finset.sum_nonneg fun j _ ↦ add_nonneg (hnn (i, j)) (hnn (j, i))
  refine hle_univ.trans ?_
  simp_rw [Finset.sum_add_distrib, Finset.sum_filter]
  have hL := (Fintype.sum_prod_type fun q : Fin n × Fin n ↦
    if q.fst < q.snd then cnt q else 0).symm
  have hR := (Fintype.sum_prod_type_right fun q : Fin n × Fin n ↦
    if q.snd < q.fst then cnt q else 0).symm
  dsimp only at hL hR
  rw [hL, hR, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun q _ ↦ ?_
  have hq_nn := hnn q
  by_cases h12 : q.fst < q.snd
  · have h21 : ¬(q.snd < q.fst) := lt_asymm h12; simp [h12, h21]
  · by_cases h21 : q.snd < q.fst <;> simp [h12, h21, hq_nn]

private lemma exists_lt_lastIndex_of_sum_le {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (g : Fin n → ℝ) {m : ℝ} (hg : (∑ i ∈ Finset.univ.erase (lastIndex n), g i) ≤ m) :
    ∃ i : Fin n, i.val < n - 1 ∧ g i ≤ m / ((n : ℝ) - 1) := by
  let s : Finset (Fin n) := Finset.univ.erase (lastIndex n)
  have hcard : s.card = n - 1 := by
    dsimp only [s]
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hs_ne : s.Nonempty := Finset.card_pos.mp (by omega)
  have hcard_cast : (s.card : ℝ) = (n : ℝ) - 1 := by
    rw [hcard, Nat.cast_sub (by omega), Nat.cast_one]
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hsum_le : ∑ i ∈ s, g i ≤ ∑ _i ∈ s, (m / ((n : ℝ) - 1)) := by
    rw [Finset.sum_const, nsmul_eq_mul, hcard_cast, mul_div_cancel₀ _ hn1_pos.ne']
    exact hg
  obtain ⟨i, hi_mem, hi_le⟩ := Finset.exists_le_of_sum_le hs_ne hsum_le
  have hi_ne : i ≠ lastIndex n := (Finset.mem_erase.mp hi_mem).left
  exact ⟨i, (val_lt_sub_one_iff_ne_lastIndex i).mpr hi_ne, hi_le⟩

/-- Summing $\mathbb{E}_{\mathbf{y}}[M_{i, j}]$ over all pairs $i < j$ (with $i \neq n - 1$) is
at most the total expected number of queries $\mathbb{E}_{\mathbf{y}}[M]$
(Section 4.1, line 503). -/
theorem sum_pairComparisonCount_le_expectedTotalQueries {ι : Type*} [Fintype ι]
    {n : ℕ} [NeZero n] (pol : RandQueryPolicy ι (Fin n × Fin n) (Fin n))
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (y : Fin n → ℝ) :
    (∑ i ∈ Finset.univ.erase (lastIndex n),
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
        pairComparisonCount pol p y i j) ≤
      pol.expectedTotalQueries (maxQueryEnv p y) := by
  have hν : ∀ q : Fin n × Fin n, maxQueryEnv p y q ∈ Set.Icc 0 1 := fun _ ↦ by
    rw [maxQueryEnv_def]; exact bscBitParam_mem_Icc hp0 hp1 _
  rw [← pol.sum_expectedQueryCount_eq_expectedTotalQueries (maxQueryEnv p y)]
  exact sum_pairComparisonCount_le_sum_queryCount _ fun q ↦ pol.expectedQueryCount_nonneg hν q

/-- Summing $\mathbb{E}_{\mathbf{y}}^T[M_{i, j}]$ over all pairs $i < j$ is at most
`T.expectedTotalQueries (maxQueryEnv p y)` for a deterministic `QueryTree`. -/
theorem QueryTree.sum_pairComparisonCount_le_expectedTotalQueries {n : ℕ} [NeZero n]
    (T : QueryTree (Fin n × Fin n) (Fin n)) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (y : Fin n → ℝ) :
    (∑ i ∈ Finset.univ.erase (lastIndex n),
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
        T.pairComparisonCount p y i j) ≤
      T.expectedTotalQueries (maxQueryEnv p y) := by
  have hν : ∀ q : Fin n × Fin n, maxQueryEnv p y q ∈ Set.Icc 0 1 := fun _ ↦ by
    rw [maxQueryEnv_def]; exact bscBitParam_mem_Icc hp0 hp1 _
  rw [← T.sum_expectedQueryCount_eq_expectedTotalQueries (maxQueryEnv p y)]
  exact sum_pairComparisonCount_le_sum_queryCount _ fun q ↦ T.expectedQueryCount_nonneg hν q

/-- **Pigeonhole Averaging Bound (Section 4.1, line 503)**:
for $n \ge 2$, $p \in [0, 1]$, and any randomized query policy `pol` making at most $m$ queries in
expectation on $\mathbf{y}$, there exists an index $i \in \mathrm{Fin}\ n$ with $i.val < n - 1$ such
that
$$\sum_{j > i} \mathbb{E}_{\mathbf{y}}[M_{i, j}] \le \frac{m}{(n : \mathbb{R}) - 1}.$$ -/
theorem exists_lt_lastIndex_sum_pairComparisonCount_le {ι : Type*} [Fintype ι]
    {n : ℕ} [NeZero n] (hn : 2 ≤ n) (pol : RandQueryPolicy ι (Fin n × Fin n) (Fin n))
    {p m : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (y : Fin n → ℝ)
    (hm : pol.expectedTotalQueries (maxQueryEnv p y) ≤ m) :
    ∃ i : Fin n, i.val < n - 1 ∧
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
        pairComparisonCount pol p y i j) ≤ m / ((n : ℝ) - 1) :=
  exists_lt_lastIndex_of_sum_le hn _
    ((sum_pairComparisonCount_le_expectedTotalQueries pol hp0 hp1 y).trans hm)

/-- **Pigeonhole Averaging Bound for `QueryTree` (Section 4.1, line 503)**. -/
theorem QueryTree.exists_lt_lastIndex_sum_pairComparisonCount_le {n : ℕ} [NeZero n]
    (hn : 2 ≤ n) (T : QueryTree (Fin n × Fin n) (Fin n)) {p m : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (y : Fin n → ℝ) (hm : T.expectedTotalQueries (maxQueryEnv p y) ≤ m) :
    ∃ i : Fin n, i.val < n - 1 ∧
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
        T.pairComparisonCount p y i j) ≤ m / ((n : ℝ) - 1) :=
  exists_lt_lastIndex_of_sum_le hn _
    ((T.sum_pairComparisonCount_le_expectedTotalQueries hp0 hp1 y).trans hm)

private lemma maxQueryEnv_mem_Ioo {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (y : Fin n → ℝ) (q : Fin n × Fin n) : maxQueryEnv p y q ∈ Set.Ioo 0 1 := by
  rw [maxQueryEnv_def]; exact bscBitParam_mem_Ioo hp0 hp1 _

private lemma max_lower_exp_le_of_leCam {p m kl s errMax : ℝ} {n : ℕ}
    (hp0 : 0 < p) (hp12 : p < 1 / 2) (hs : s ≤ m / ((n : ℝ) - 1))
    (hkl_eq : kl = s * bscKL p) (hlecam : (1 / 4) * Real.exp (-kl) ≤ errMax) :
    (1 / 4) * Real.exp (-(m * bscKL p / ((n : ℝ) - 1))) ≤ errMax := by
  have hkl_le : kl ≤ m * bscKL p / ((n : ℝ) - 1) := by
    rw [hkl_eq, div_eq_mul_inv, mul_right_comm m, ← div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hs (bscKL_pos hp0 hp12).le
  exact (show (1 / 4) * Real.exp (-(m * bscKL p / ((n : ℝ) - 1))) ≤
    (1 / 4) * Real.exp (-kl) by gcongr).trans hlecam

/-- **Section 4.1 Two-Point Lower Bound on $\{\mathbf{y}, \mathbf{z}_i\}$ (lines 498–505)**:
for $n \ge 2$, $p \in (0, 1/2)$, any strictly increasing $\mathbf{y} : \mathrm{Fin}\ n \to
\mathbb{R}$, and any randomized adaptive policy `pol` with $\mathbb{E}_{\mathbf{y}}[M] \le m$,
there exists $i \in \mathrm{Fin}\ n$ with $i.val < n - 1$ such that
$$\frac{1}{4}\exp\left(-\frac{m \cdot D_{\mathsf{KL}}(p \| 1-p)}{(n : \mathbb{R}) - 1}\right)
  \le \max\left(\mathbb{P}_{\mathbf{y}}(\hat\mu \neq \mathsf{MAX}(\mathbf{y})),
    \mathbb{P}_{\mathbf{z}_i}(\hat\mu \neq \mathsf{MAX}(\mathbf{z}_i))\right).$$ -/
theorem RandQueryPolicy.exists_max_lower_bound_of_strictMono {ι : Type*} [Fintype ι]
    {n : ℕ} [NeZero n] (hn : 2 ≤ n) (pol : RandQueryPolicy ι (Fin n × Fin n) (Fin n))
    {p m : ℝ} (hp0 : 0 < p) (hp12 : p < 1 / 2) {y : Fin n → ℝ} (hy : StrictMono y)
    (hm : pol.expectedTotalQueries (maxQueryEnv p y) ≤ m) :
    ∃ i : Fin n, i.val < n - 1 ∧
      (1 / 4) * Real.exp (-(m * bscKL p / ((n : ℝ) - 1))) ≤
        max (pol.errorProb (maxQueryEnv p y) (maxIndex y))
          (pol.errorProb (maxQueryEnv p (maxShiftedSeq y i))
            (maxIndex (maxShiftedSeq y i))) := by
  have hp1 : p < 1 := by linarith
  obtain ⟨i, hi_lt, hi_sum⟩ :=
    exists_lt_lastIndex_sum_pairComparisonCount_le hn pol hp0.le hp1.le y hm
  have hlecam := pol.leCam_two_point_errorProb (maxQueryEnv_mem_Ioo hp0 hp1 y)
    (maxQueryEnv_mem_Ioo hp0 hp1 (maxShiftedSeq y i))
    (maxIndex_ne_maxIndex_maxShiftedSeq hy hi_lt)
  exact ⟨i, hi_lt, max_lower_exp_le_of_leCam hp0 hp12 hi_sum
    (transcriptKL_maxQueryEnv_maxShiftedSeq pol hp0 hp1 hy i) (hlecam.left.trans hlecam.right)⟩

/-- **Section 4.1 Two-Point Lower Bound on $\{\mathbf{y}, \mathbf{z}_i\}$ for `QueryTree`**
(lines 498–505). -/
theorem QueryTree.exists_max_lower_bound_of_strictMono {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (T : QueryTree (Fin n × Fin n) (Fin n)) {p m : ℝ} (hp0 : 0 < p) (hp12 : p < 1 / 2)
    {y : Fin n → ℝ} (hy : StrictMono y)
    (hm : T.expectedTotalQueries (maxQueryEnv p y) ≤ m) :
    ∃ i : Fin n, i.val < n - 1 ∧
      (1 / 4) * Real.exp (-(m * bscKL p / ((n : ℝ) - 1))) ≤
        max (T.errorProb (maxQueryEnv p y) (maxIndex y))
          (T.errorProb (maxQueryEnv p (maxShiftedSeq y i))
            (maxIndex (maxShiftedSeq y i))) := by
  have hp1 : p < 1 := by linarith
  obtain ⟨i, hi_lt, hi_sum⟩ :=
    T.exists_lt_lastIndex_sum_pairComparisonCount_le hn hp0.le hp1.le y hm
  have hlecam := T.leCam_bretagnolle_huber_errorProb (maxQueryEnv_mem_Ioo hp0 hp1 y)
    (maxQueryEnv_mem_Ioo hp0 hp1 (maxShiftedSeq y i))
    (maxIndex_ne_maxIndex_maxShiftedSeq hy hi_lt)
  exact ⟨i, hi_lt, max_lower_exp_le_of_leCam hp0 hp12 hi_sum
    (T.transcriptKL_maxQueryEnv_maxShiftedSeq hp0 hp1 hy i) (hlecam.left.trans hlecam.right)⟩

/-- **Theorem 2.3 / Section 4.1 Minimax Error Probability Lower Bound for Randomized Policies
(line 505)**:
for $n \ge 2$, $p \in (0, 1/2)$, and any randomized adaptive comparison policy `pol` whose
expected query count on $\mathrm{maxBaseSeq}\ n$ is at most $m$, there exists an input sequence
$\mathbf{x} : \mathrm{Fin}\ n \to \mathbb{R}$ with distinct entries (`Function.Injective x`) such
that
$$\frac{1}{4}\exp\left(-\frac{m \cdot D_{\mathsf{KL}}(p \| 1-p)}{(n : \mathbb{R}) - 1}\right)
  \le \mathrm{pol}.\mathrm{errorProb}\ (\mathrm{maxQueryEnv}\ p\ \mathbf{x})\
    (\mathrm{maxIndex}\ \mathbf{x}).$$ -/
theorem RandQueryPolicy.thm_max_lower_errorProb {ι : Type*} [Fintype ι]
    {n : ℕ} [NeZero n] (hn : 2 ≤ n) (pol : RandQueryPolicy ι (Fin n × Fin n) (Fin n))
    {p m : ℝ} (hp0 : 0 < p) (hp12 : p < 1 / 2)
    (hm : pol.expectedTotalQueries (maxQueryEnv p (maxBaseSeq n)) ≤ m) :
    ∃ x : Fin n → ℝ, Function.Injective x ∧
      (1 / 4) * Real.exp (-(m * bscKL p / ((n : ℝ) - 1))) ≤
        pol.errorProb (maxQueryEnv p x) (maxIndex x) := by
  have hy := strictMono_maxBaseSeq n
  obtain ⟨i, _, hmax⟩ := pol.exists_max_lower_bound_of_strictMono hn hp0 hp12 hy hm
  rcases le_max_iff.mp hmax with hy_err | hz_err
  · exact ⟨maxBaseSeq n, hy.injective, hy_err⟩
  · exact ⟨maxShiftedSeq (maxBaseSeq n) i, injective_maxShiftedSeq hy.injective i, hz_err⟩

/-- **Theorem 2.3 / Section 4.1 Minimax Error Probability Lower Bound under Worst-Case Query
Budget for Randomized Policies (lines 255 & 505)**:
if `pol` makes at most $m$ expected queries on every injective input
$\mathbf{x} : \mathrm{Fin}\ n \to \mathbb{R}$, then there exists an injective input $\mathbf{x}$
with error probability at least
$\frac{1}{4}\exp\left(-\frac{m \cdot D_{\mathsf{KL}}(p \| 1-p)}{(n : \mathbb{R}) - 1}\right)$. -/
theorem RandQueryPolicy.thm_max_lower_errorProb_of_all {ι : Type*} [Fintype ι]
    {n : ℕ} [NeZero n] (hn : 2 ≤ n) (pol : RandQueryPolicy ι (Fin n × Fin n) (Fin n))
    {p m : ℝ} (hp0 : 0 < p) (hp12 : p < 1 / 2)
    (hm : ∀ x : Fin n → ℝ, Function.Injective x →
      pol.expectedTotalQueries (maxQueryEnv p x) ≤ m) :
    ∃ x : Fin n → ℝ, Function.Injective x ∧
      (1 / 4) * Real.exp (-(m * bscKL p / ((n : ℝ) - 1))) ≤
        pol.errorProb (maxQueryEnv p x) (maxIndex x) :=
  pol.thm_max_lower_errorProb hn hp0 hp12 (hm _ (strictMono_maxBaseSeq n).injective)

/-- **Theorem 2.3 / Section 4.1 Minimax Error Probability Lower Bound for Deterministic
`QueryTree`s (line 505)**. -/
theorem QueryTree.thm_max_lower_errorProb {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (T : QueryTree (Fin n × Fin n) (Fin n)) {p m : ℝ} (hp0 : 0 < p) (hp12 : p < 1 / 2)
    (hm : T.expectedTotalQueries (maxQueryEnv p (maxBaseSeq n)) ≤ m) :
    ∃ x : Fin n → ℝ, Function.Injective x ∧
      (1 / 4) * Real.exp (-(m * bscKL p / ((n : ℝ) - 1))) ≤
        T.errorProb (maxQueryEnv p x) (maxIndex x) := by
  have hy := strictMono_maxBaseSeq n
  obtain ⟨i, _, hmax⟩ := T.exists_max_lower_bound_of_strictMono hn hp0 hp12 hy hm
  rcases le_max_iff.mp hmax with hy_err | hz_err
  · exact ⟨maxBaseSeq n, hy.injective, hy_err⟩
  · exact ⟨maxShiftedSeq (maxBaseSeq n) i, injective_maxShiftedSeq hy.injective i, hz_err⟩

private lemma thm_max_lower_queries_of_errorProb {n : ℕ} (hn : 2 ≤ n) {p δ m : ℝ}
    (hp0 : 0 < p) (hp12 : p < 1 / 2) (hδ0 : 0 < δ)
    (hlow : (1 / 4) * Real.exp (-(m * bscKL p / ((n : ℝ) - 1))) ≤ δ) :
    ((n : ℝ) - 1) * Real.log (1 / (4 * δ)) / bscKL p ≤ m := by
  have _h4δ : 0 < 4 * δ := mul_pos (by norm_num) hδ0
  have hexp_le : Real.exp (-(m * bscKL p / ((n : ℝ) - 1))) ≤ 4 * δ := by linarith
  have hlog_le : -(m * bscKL p / ((n : ℝ) - 1)) ≤ Real.log (4 * δ) := by
    rw [← Real.log_exp (-(m * bscKL p / ((n : ℝ) - 1)))]
    exact Real.log_le_log (Real.exp_pos _) hexp_le
  have hlog_inv : Real.log (1 / (4 * δ)) ≤ m * bscKL p / ((n : ℝ) - 1) := by
    rw [one_div, Real.log_inv]; linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [div_le_iff₀ (bscKL_pos hp0 hp12)]
  exact (le_div_iff₀' hn1_pos).mp hlog_inv

/-- **Theorem 2.3 / Section 4.1 Sample Complexity Lower Bound for Randomized Policies
(line 509)**:
if $n \ge 2$, $p \in (0, 1/2)$, $\delta > 0$, and `pol` achieves error probability at most
$\delta$ on every injective input sequence $\mathbf{x} : \mathrm{Fin}\ n \to \mathbb{R}$ with
expected query count at most $m$, then
$$\frac{((n : \mathbb{R}) - 1) \log(1 / (4\delta))}{D_{\mathsf{KL}}(p \| 1-p)} \le m.$$ -/
theorem RandQueryPolicy.thm_max_lower_queries {ι : Type*} [Fintype ι]
    {n : ℕ} [NeZero n] (hn : 2 ≤ n) (pol : RandQueryPolicy ι (Fin n × Fin n) (Fin n))
    {p δ m : ℝ} (hp0 : 0 < p) (hp12 : p < 1 / 2) (hδ0 : 0 < δ)
    (hm : pol.expectedTotalQueries (maxQueryEnv p (maxBaseSeq n)) ≤ m)
    (herr : ∀ x : Fin n → ℝ, Function.Injective x →
      pol.errorProb (maxQueryEnv p x) (maxIndex x) ≤ δ) :
    ((n : ℝ) - 1) * Real.log (1 / (4 * δ)) / bscKL p ≤ m :=
  let ⟨x, hinj, hlow⟩ := pol.thm_max_lower_errorProb hn hp0 hp12 hm
  thm_max_lower_queries_of_errorProb hn hp0 hp12 hδ0 (hlow.trans (herr x hinj))

/-- **Theorem 2.3 / Section 4.1 Sample Complexity Lower Bound under Worst-Case Query Budget for
Randomized Policies (lines 257 & 509)**. -/
theorem RandQueryPolicy.thm_max_lower_queries_of_all {ι : Type*} [Fintype ι]
    {n : ℕ} [NeZero n] (hn : 2 ≤ n) (pol : RandQueryPolicy ι (Fin n × Fin n) (Fin n))
    {p δ m : ℝ} (hp0 : 0 < p) (hp12 : p < 1 / 2) (hδ0 : 0 < δ)
    (hm : ∀ x : Fin n → ℝ, Function.Injective x →
      pol.expectedTotalQueries (maxQueryEnv p x) ≤ m)
    (herr : ∀ x : Fin n → ℝ, Function.Injective x →
      pol.errorProb (maxQueryEnv p x) (maxIndex x) ≤ δ) :
    ((n : ℝ) - 1) * Real.log (1 / (4 * δ)) / bscKL p ≤ m :=
  pol.thm_max_lower_queries hn hp0 hp12 hδ0 (hm _ (strictMono_maxBaseSeq n).injective) herr

/-- **Theorem 2.3 / Section 4.1 Sample Complexity Lower Bound for Deterministic `QueryTree`s
(line 509)**. -/
theorem QueryTree.thm_max_lower_queries {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (T : QueryTree (Fin n × Fin n) (Fin n)) {p δ m : ℝ}
    (hp0 : 0 < p) (hp12 : p < 1 / 2) (hδ0 : 0 < δ)
    (hm : T.expectedTotalQueries (maxQueryEnv p (maxBaseSeq n)) ≤ m)
    (herr : ∀ x : Fin n → ℝ, Function.Injective x →
      T.errorProb (maxQueryEnv p x) (maxIndex x) ≤ δ) :
    ((n : ℝ) - 1) * Real.log (1 / (4 * δ)) / bscKL p ≤ m :=
  let ⟨x, hinj, hlow⟩ := T.thm_max_lower_errorProb hn hp0 hp12 hm
  thm_max_lower_queries_of_errorProb hn hp0 hp12 hδ0 (hlow.trans (herr x hinj))

/-- Helper limit: when $\delta_n > 0$ eventually and $\delta_n \to 0$,
$(\log(1/\delta_n))^{-1} \to 0$. -/
theorem tendsto_inv_log_one_div_zero {δ : ℕ → ℝ}
    (hδ_pos : ∀ᶠ n in atTop, 0 < δ n) (hδ_tendsto : Tendsto δ atTop (nhds 0)) :
    Tendsto (fun n : ℕ ↦ (Real.log (1 / δ n))⁻¹) atTop (nhds 0) := by
  have hinv_atTop : Tendsto (fun n : ℕ ↦ 1 / δ n) atTop atTop := by
    simp_rw [one_div]
    exact Tendsto.inv_tendsto_nhdsGT_zero
      (tendsto_nhdsWithin_iff.mpr ⟨hδ_tendsto, hδ_pos⟩)
  exact tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp hinv_atTop)

/-- **Theorem 2.3 Asymptotic $(1 - o(1))$ Equivalency (lines 257 & 509)**:
for any $p \in (0, 1/2)$ and vanishing error sequence $\delta_n \to 0^+$ as $n \to \infty$,
$$\lim_{n \to \infty}
  \frac{((n - 1)\log(1 / (4\delta_n))) / D_{\mathsf{KL}}(p \| 1-p)}
    {(n \log(1 / \delta_n)) / D_{\mathsf{KL}}(p \| 1-p)} = 1.$$ -/
theorem thm_max_lower_asymptotic_ratio {p : ℝ} (hp0 : 0 < p) (hp12 : p < 1 / 2)
    {δ : ℕ → ℝ} (hδ_pos : ∀ᶠ n in atTop, 0 < δ n) (hδ_tendsto : Tendsto δ atTop (nhds 0)) :
    Tendsto
      (fun n : ℕ ↦
        (((n : ℝ) - 1) * Real.log (1 / (4 * δ n)) / bscKL p) /
          ((n : ℝ) * Real.log (1 / δ n) / bscKL p))
      atTop (nhds 1) := by
  have hkl_ne : bscKL p ≠ 0 := (bscKL_pos hp0 hp12).ne'
  have hlog_inv_zero := tendsto_inv_log_one_div_zero hδ_pos hδ_tendsto
  have hn_inv_zero : Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hfactor1 : Tendsto (fun n : ℕ ↦ 1 - ((n : ℝ))⁻¹) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hn_inv_zero
  have hfactor2 :
      Tendsto (fun n : ℕ ↦ 1 - Real.log 4 * (Real.log (1 / δ n))⁻¹) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hlog_inv_zero.const_mul (Real.log 4))
  have hprod :
      Tendsto
        (fun n : ℕ ↦ (1 - ((n : ℝ))⁻¹) * (1 - Real.log 4 * (Real.log (1 / δ n))⁻¹))
        atTop (nhds 1) := by
    simpa using hfactor1.mul hfactor2
  refine hprod.congr' ?_
  have hδ_lt1 : ∀ᶠ n in atTop, δ n < 1 := hδ_tendsto.eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [eventually_ge_atTop 1, hδ_pos, hδ_lt1] with n hn1 hδn0 hδn1
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlog_ne : Real.log (1 / δ n) ≠ 0 := (Real.log_pos ((one_lt_div hδn0).mpr hδn1)).ne'
  have hlog_4δ : Real.log (1 / (4 * δ n)) = Real.log (1 / δ n) - Real.log 4 := by
    rw [show 1 / (4 * δ n) = (1 / δ n) / 4 by ring,
      Real.log_div (div_pos one_pos hδn0).ne' (by norm_num)]
  rw [hlog_4δ]; field_simp [hn_ne, hlog_ne, hkl_ne]

/-! ### Counterexample to Unshifted Denominator $n$ at $n = 2, m = 1, p = 1/16$ -/

/-- Single-query comparison tree on $n = 2$ items that queries $(0, 1)$ once and outputs $1$ if
$x_0 < x_1$ is observed (`true`) and $0$ otherwise (`false`). -/
def singleComparisonTree : QueryTree (Fin 2 × Fin 2) (Fin 2) :=
  QueryTree.node (0, 1) (QueryTree.leaf 0) (QueryTree.leaf 1)

/-- `singleComparisonTree` makes exactly $1$ query in expectation under any query environment
$\nu$. -/
@[simp, grind =]
theorem singleComparisonTree_expectedTotalQueries (ν : Fin 2 × Fin 2 → ℝ) :
    singleComparisonTree.expectedTotalQueries ν = 1 := by
  unfold singleComparisonTree
  rw [QueryTree.expectedTotalQueries_node, QueryTree.expectedTotalQueries_leaf,
    QueryTree.expectedTotalQueries_leaf]
  ring

/-- With deterministic tie-breaking argmax `if x 0 < x 1 then 1 else 0` on $n = 2$ items,
`singleComparisonTree` has exact error probability $p$ on every input
$x : \mathrm{Fin}\ 2 \to \mathbb{R}$. -/
theorem singleComparisonTree_errorProb_tieBreak (p : ℝ) (x : Fin 2 → ℝ) :
    singleComparisonTree.errorProb (maxQueryEnv p x) (if x 0 < x 1 then 1 else 0) = p := by
  unfold singleComparisonTree
  rw [QueryTree.errorProb_node, QueryTree.errorProb_leaf, QueryTree.errorProb_leaf,
    maxQueryEnv_apply]
  by_cases h : x 0 < x 1 <;> simp [h]

/-- On every two-element input $x : \mathrm{Fin}\ 2 \to \mathbb{R}$ with distinct entries
($x_0 \neq x_1$), `singleComparisonTree` has exact error probability $p$ against `maxIndex x`. -/
theorem singleComparisonTree_errorProb_of_ne (p : ℝ) {x : Fin 2 → ℝ} (hne : x 0 ≠ x 1) :
    singleComparisonTree.errorProb (maxQueryEnv p x) (maxIndex x) = p := by
  have hmax : maxIndex x = if x 0 < x 1 then 1 else 0 := by
    split_ifs with hlt
    · refine maxIndex_eq_of_strictMaxIndex ((strictMaxIndex_def _ _).mpr fun j hj ↦ ?_)
      fin_cases j
      · exact hlt
      · exact False.elim (hj rfl)
    · have hgt : x 1 < x 0 := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
      refine maxIndex_eq_of_strictMaxIndex ((strictMaxIndex_def _ _).mpr fun j hj ↦ ?_)
      fin_cases j
      · exact False.elim (hj rfl)
      · exact hgt
  rw [hmax, singleComparisonTree_errorProb_tieBreak]

/-- **Counterexample to the unshifted denominator $n$ in the Theorem 2.3 summary display
(`arXiv:2309.03986v1`, line 255 vs. line 505)**:
at $n = 2$, $m = 1$, and $p = 1/16 \in (0, 1/2)$, `singleComparisonTree` makes $1$ query on every
input $x : \mathrm{Fin}\ 2 \to \mathbb{R}$ and achieves error probability $1/16$ (both against
`maxIndex x` for all $x_0 \neq x_1$ and against `if x 0 < x 1 then 1 else 0` for all
$x \in \mathbb{R}^2$), whereas the unshifted formula with denominator $n = 2$ exceeds $1/16$:
$$\frac{1}{16} < \frac{1}{4}\exp\left(-\frac{1 \cdot D_{\mathsf{KL}}(1/16 \| 15/16)}{2}\right),$$
while the sharp Section 4.1 bound with denominator $n - 1 = 1$ evaluates to
$$\frac{1}{4}\exp\left(-\frac{1 \cdot D_{\mathsf{KL}}(1/16 \| 15/16)}{2 - 1}\right)
  < \frac{1}{16}.$$ -/
theorem thm_max_lower_unshifted_denominator_counterexample :
    (∀ x : Fin 2 → ℝ,
      singleComparisonTree.expectedTotalQueries (maxQueryEnv (1 / 16) x) = 1) ∧
    (∀ x : Fin 2 → ℝ,
      singleComparisonTree.errorProb (maxQueryEnv (1 / 16) x)
        (if x 0 < x 1 then 1 else 0) = 1 / 16) ∧
    (∀ x : Fin 2 → ℝ, x 0 ≠ x 1 →
      singleComparisonTree.errorProb (maxQueryEnv (1 / 16) x) (maxIndex x) = 1 / 16) ∧
    (1 / 16 : ℝ) < (1 / 4) * Real.exp (-(1 * bscKL (1 / 16) / 2)) ∧
    (1 / 4) * Real.exp (-(1 * bscKL (1 / 16) / ((2 : ℝ) - 1))) < 1 / 16 := by
  have hkl_val : bscKL (1 / 16) = (7 / 8) * Real.log 15 := by rw [bscKL_def]; norm_num
  have hlog4_inv : Real.log (1 / 4 : ℝ) = -Real.log 4 := by
    rw [one_div (4 : ℝ), Real.log_inv]
  refine ⟨fun x ↦ singleComparisonTree_expectedTotalQueries _,
    fun x ↦ singleComparisonTree_errorProb_tieBreak (1 / 16) x,
    fun x hx ↦ singleComparisonTree_errorProb_of_ne (1 / 16) hx, ?_, ?_⟩
  · have hlog15_lt : Real.log (15 : ℝ) < 2 * Real.log 4 := by
      have h16 : Real.log (16 : ℝ) = 2 * Real.log 4 := by
        rw [show (16 : ℝ) = 4 ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
      rw [← h16]; exact Real.log_lt_log (by norm_num) (by norm_num)
    have hlog4_pos : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num)
    have hneg_gt : Real.log (1 / 4 : ℝ) < -(1 * bscKL (1 / 16) / 2) := by
      rw [hlog4_inv, hkl_val]; linarith
    have hexp_gt : (1 / 4 : ℝ) < Real.exp (-(1 * bscKL (1 / 16) / 2)) := by
      rw [← Real.exp_log (by norm_num : (0 : ℝ) < 1 / 4)]
      exact Real.exp_lt_exp.mpr hneg_gt
    linarith
  · have hpow : Real.log ((4 : ℝ) ^ (8 : ℕ)) < Real.log ((15 : ℝ) ^ (7 : ℕ)) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at hpow
    have hneg_lt : -(1 * bscKL (1 / 16) / ((2 : ℝ) - 1)) < Real.log (1 / 4 : ℝ) := by
      rw [hlog4_inv, hkl_val]; push_cast at hpow; linarith
    have hexp_lt : Real.exp (-(1 * bscKL (1 / 16) / ((2 : ℝ) - 1))) < 1 / 4 := by
      rw [← Real.exp_log (by norm_num : (0 : ℝ) < 1 / 4)]
      exact Real.exp_lt_exp.mpr hneg_lt
    linarith

/-! ### Theorem 2.3 for Unbounded Randomized Sequential Policies (`RandSeqPolicy`) -/

/-- Expected unordered pairwise comparison count $\mathbb{E}_{\mathbf{y}}^{\mathrm{pol}}[M_{i, j}]$
between elements $i$ and $j$ under an unbounded randomized sequential policy `pol`
(Section 4.1, line 492). -/
noncomputable def RandSeqPolicy.pairComparisonCount {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (pol : RandSeqPolicy Ω (Fin n × Fin n) (Fin n)) (p : ℝ) (y : Fin n → ℝ)
    (i j : Fin n) : ℝ :=
  pol.expectedQueryCount (maxQueryEnv p y) (i, j) +
    pol.expectedQueryCount (maxQueryEnv p y) (j, i)

theorem RandSeqPolicy.pairComparisonCount_nonneg {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (pol : RandSeqPolicy Ω (Fin n × Fin n) (Fin n)) (p : ℝ) (y : Fin n → ℝ) (i j : Fin n) :
    0 ≤ pol.pairComparisonCount p y i j := by
  have hnonneg : ∀ q, 0 ≤ pol.expectedQueryCount (maxQueryEnv p y) q := fun q ↦ by
    rw [RandSeqPolicy.expectedQueryCount_def]; exact ENNReal.toReal_nonneg
  exact add_nonneg (hnonneg (i, j)) (hnonneg (j, i))

/-- **Section 4.1 Divergence Decomposition Identity for `RandSeqPolicy` (line 501)**:
$$\sum_{q} \mathbb{E}_{\mathbf{y}}^{\mathrm{pol}}[M_q] \cdot
    D_{\mathsf{KL}}(\nu_{\mathbf{y}}(q) \| \nu_{\mathbf{z}_i}(q)) =
  \left(\sum_{j > i} \mathbb{E}_{\mathbf{y}}^{\mathrm{pol}}[M_{i, j}]\right)
    D_{\mathsf{KL}}(p \| 1-p).$$ -/
theorem RandSeqPolicy.transcriptKL_maxQueryEnv_maxShiftedSeq {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} [NeZero n] (pol : RandSeqPolicy Ω (Fin n × Fin n) (Fin n)) (p : ℝ)
    {y : Fin n → ℝ} (hy : StrictMono y) (i : Fin n) :
    (∑ q : Fin n × Fin n,
        pol.expectedQueryCount (maxQueryEnv p y) q *
          InformationTheory.binaryKLDiv (maxQueryEnv p y q)
            (maxQueryEnv p (maxShiftedSeq y i) q)) =
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
        pol.pairComparisonCount p y i j) * bscKL p := by
  simpa [RandSeqPolicy.pairComparisonCount] using
    sum_mul_binaryKLDiv_maxShiftedSeq (pol.expectedQueryCount (maxQueryEnv p y)) p hy i

/-- Summing $\mathbb{E}_{\mathbf{y}}^{\mathrm{pol}}[M_{i, j}]$ over all pairs $i < j$
($i \neq n - 1$) is at most $\mathbb{E}_{\mathbf{y}}^{\mathrm{pol}}[M]$ when finite. -/
theorem RandSeqPolicy.sum_pairComparisonCount_le_expectedTotalQueries
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} [NeZero n]
    (pol : RandSeqPolicy Ω (Fin n × Fin n) (Fin n)) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (y : Fin n → ℝ) (hfin : pol.ennrealExpectedTotalQueries (maxQueryEnv p y) ≠ ⊤) :
    (∑ i ∈ Finset.univ.erase (lastIndex n),
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
        pol.pairComparisonCount p y i j) ≤
      pol.expectedTotalQueries (maxQueryEnv p y) := by
  have hν : ∀ q : Fin n × Fin n, maxQueryEnv p y q ∈ Set.Icc 0 1 := fun _ ↦ by
    rw [maxQueryEnv_def]; exact bscBitParam_mem_Icc hp0 hp1 _
  rw [← pol.sum_expectedQueryCount_eq_expectedTotalQueries hν hfin]
  exact sum_pairComparisonCount_le_sum_queryCount _ fun _ ↦ by
    rw [RandSeqPolicy.expectedQueryCount_def]; exact ENNReal.toReal_nonneg

/-- **Pigeonhole Averaging Bound for `RandSeqPolicy` (Section 4.1, line 503)**. -/
theorem RandSeqPolicy.exists_lt_lastIndex_sum_pairComparisonCount_le
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (pol : RandSeqPolicy Ω (Fin n × Fin n) (Fin n)) {p m : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (y : Fin n → ℝ) (hfin : pol.ennrealExpectedTotalQueries (maxQueryEnv p y) ≠ ⊤)
    (hm : pol.expectedTotalQueries (maxQueryEnv p y) ≤ m) :
    ∃ i : Fin n, i.val < n - 1 ∧
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
        pol.pairComparisonCount p y i j) ≤ m / ((n : ℝ) - 1) :=
  exists_lt_lastIndex_of_sum_le hn _
    ((pol.sum_pairComparisonCount_le_expectedTotalQueries hp0 hp1 y hfin).trans hm)

/-- **Section 4.1 Two-Point Lower Bound on $\{\mathbf{y}, \mathbf{z}_i\}$ for `RandSeqPolicy`**
(lines 498–505). -/
theorem RandSeqPolicy.exists_max_lower_bound_of_strictMono {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} [NeZero n] (hn : 2 ≤ n) (pol : RandSeqPolicy Ω (Fin n × Fin n) (Fin n))
    {p m : ℝ} (hp0 : 0 < p) (hp12 : p < 1 / 2) {y : Fin n → ℝ} (hy : StrictMono y)
    (hfin : pol.ennrealExpectedTotalQueries (maxQueryEnv p y) ≠ ⊤)
    (hm : pol.expectedTotalQueries (maxQueryEnv p y) ≤ m) :
    ∃ i : Fin n, i.val < n - 1 ∧
      (1 / 4) * Real.exp (-(m * bscKL p / ((n : ℝ) - 1))) ≤
        max (pol.errorProb (maxQueryEnv p y) (maxIndex y))
          (pol.errorProb (maxQueryEnv p (maxShiftedSeq y i))
            (maxIndex (maxShiftedSeq y i))) := by
  have hp1 : p < 1 := by linarith
  obtain ⟨i, hi_lt, hi_sum⟩ :=
    pol.exists_lt_lastIndex_sum_pairComparisonCount_le hn hp0.le hp1.le y hfin hm
  obtain ⟨hle1, hle2⟩ := pol.leCam_bretagnolle_huber_errorProb (maxQueryEnv_mem_Ioo hp0 hp1 y)
    (maxQueryEnv_mem_Ioo hp0 hp1 (maxShiftedSeq y i))
    (maxIndex_ne_maxIndex_maxShiftedSeq hy hi_lt) hfin
  exact ⟨i, hi_lt, max_lower_exp_le_of_leCam hp0 hp12 hi_sum
    (pol.transcriptKL_maxQueryEnv_maxShiftedSeq p hy i) (hle1.trans hle2)⟩

/-- **Theorem 2.3 / Section 4.1 Minimax Error Probability Lower Bound for Unbounded
`RandSeqPolicy` (line 505)**. -/
theorem RandSeqPolicy.thm_max_lower_errorProb {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} [NeZero n] (hn : 2 ≤ n) (pol : RandSeqPolicy Ω (Fin n × Fin n) (Fin n))
    {p m : ℝ} (hp0 : 0 < p) (hp12 : p < 1 / 2)
    (hfin : pol.ennrealExpectedTotalQueries (maxQueryEnv p (maxBaseSeq n)) ≠ ⊤)
    (hm : pol.expectedTotalQueries (maxQueryEnv p (maxBaseSeq n)) ≤ m) :
    ∃ x : Fin n → ℝ, Function.Injective x ∧
      (1 / 4) * Real.exp (-(m * bscKL p / ((n : ℝ) - 1))) ≤
        pol.errorProb (maxQueryEnv p x) (maxIndex x) := by
  have hy := strictMono_maxBaseSeq n
  obtain ⟨i, _, hmax⟩ := pol.exists_max_lower_bound_of_strictMono hn hp0 hp12 hy hfin hm
  rcases le_max_iff.mp hmax with hy_err | hz_err
  · exact ⟨maxBaseSeq n, hy.injective, hy_err⟩
  · exact ⟨maxShiftedSeq (maxBaseSeq n) i, injective_maxShiftedSeq hy.injective i, hz_err⟩

/-- **Theorem 2.3 / Section 4.1 Minimax Error Probability Lower Bound under Worst-Case Query
Budget for Unbounded `RandSeqPolicy` (lines 255 & 505)**:
if `pol` has finite expected total queries at most $m$ on every injective input
$\mathbf{x} : \mathrm{Fin}\ n \to \mathbb{R}$, then there exists an injective input $\mathbf{x}$
with error probability at least
$\frac{1}{4}\exp\left(-\frac{m \cdot D_{\mathsf{KL}}(p \| 1-p)}{(n : \mathbb{R}) - 1}\right)$. -/
theorem RandSeqPolicy.thm_max_lower_errorProb_of_all {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} [NeZero n] (hn : 2 ≤ n) (pol : RandSeqPolicy Ω (Fin n × Fin n) (Fin n))
    {p m : ℝ} (hp0 : 0 < p) (hp12 : p < 1 / 2)
    (hfin : ∀ x : Fin n → ℝ, Function.Injective x →
      pol.ennrealExpectedTotalQueries (maxQueryEnv p x) ≠ ⊤)
    (hm : ∀ x : Fin n → ℝ, Function.Injective x →
      pol.expectedTotalQueries (maxQueryEnv p x) ≤ m) :
    ∃ x : Fin n → ℝ, Function.Injective x ∧
      (1 / 4) * Real.exp (-(m * bscKL p / ((n : ℝ) - 1))) ≤
        pol.errorProb (maxQueryEnv p x) (maxIndex x) :=
  pol.thm_max_lower_errorProb hn hp0 hp12
    (hfin _ (strictMono_maxBaseSeq n).injective)
    (hm _ (strictMono_maxBaseSeq n).injective)

/-- **Theorem 2.3 / Section 4.1 Minimax Error Probability Lower Bound for Unbounded
`RandSeqPolicy` under an `ℝ≥0∞` Worst-Case Budget** (no `hfin` assumption needed). -/
theorem RandSeqPolicy.thm_max_lower_errorProb_of_ennreal_le {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} [NeZero n] (hn : 2 ≤ n) (pol : RandSeqPolicy Ω (Fin n × Fin n) (Fin n))
    {p m : ℝ} (hp0 : 0 < p) (hp12 : p < 1 / 2) (hm0 : 0 ≤ m)
    (hm : ∀ x : Fin n → ℝ, Function.Injective x →
      pol.ennrealExpectedTotalQueries (maxQueryEnv p x) ≤ ENNReal.ofReal m) :
    ∃ x : Fin n → ℝ, Function.Injective x ∧
      (1 / 4) * Real.exp (-(m * bscKL p / ((n : ℝ) - 1))) ≤
        pol.errorProb (maxQueryEnv p x) (maxIndex x) := by
  have hx := (strictMono_maxBaseSeq n).injective
  have hfin : pol.ennrealExpectedTotalQueries (maxQueryEnv p (maxBaseSeq n)) ≠ ⊤ :=
    ((hm _ hx).trans_lt ENNReal.ofReal_lt_top).ne
  have hm_real : pol.expectedTotalQueries (maxQueryEnv p (maxBaseSeq n)) ≤ m := by
    rw [RandSeqPolicy.expectedTotalQueries_def]
    simpa [ENNReal.toReal_ofReal hm0] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (hm _ hx)
  exact pol.thm_max_lower_errorProb hn hp0 hp12 hfin hm_real

private lemma exists_sort_equiv_of_injective {n : ℕ} {x : Fin n → ℝ}
    (hx : Function.Injective x) :
    ∃ perm : Fin n ≃ Fin n, StrictMono (x ∘ perm) := by
  let s : Finset ℝ := Finset.univ.image x
  have hs : s.card = n :=
    (Finset.card_image_of_injective Finset.univ hx).trans (Fintype.card_fin n)
  let e : Fin n ≃o s := s.orderIsoOfFin hs
  let f : Fin n → Fin n := fun k ↦ Classical.choose (Finset.mem_image.mp (e k).property)
  have hxf : ∀ k : Fin n, x (f k) = (e k).val := fun k ↦
    (Classical.choose_spec (Finset.mem_image.mp (e k).property)).right
  have hmono : StrictMono (x ∘ f) := fun a b hab ↦ by
    change x (f a) < x (f b)
    rw [hxf a, hxf b]
    exact e.strictMono hab
  have hfinj : Function.Injective f := fun a b hab ↦
    hmono.injective (congrArg x hab)
  have hfbij : Function.Bijective f := Finite.injective_iff_bijective.mp hfinj
  exact ⟨Equiv.ofBijective f hfbij, fun _ _ hab ↦ hmono hab⟩

private lemma maxIndex_comp_equiv_symm {n : ℕ} [NeZero n] {y : Fin n → ℝ}
    (perm : Fin n ≃ Fin n) {a : Fin n} (ha : StrictMaxIndex y a) :
    maxIndex (y ∘ perm.symm) = perm a := by
  refine maxIndex_eq_of_strictMaxIndex ((strictMaxIndex_def _ _).mpr fun j hj ↦ ?_)
  have hj' : perm.symm j ≠ a := fun h ↦ hj (by rw [← h, perm.apply_symm_apply])
  simpa [Function.comp_apply, perm.symm_apply_apply] using
    (strictMaxIndex_def _ _).mp ha (perm.symm j) hj'

/-- **Section 4.1 Two-Point Lower Bound for Arbitrary Injective Inputs (`RandSeqPolicy`,
lines 490–505)**:
for any $n \ge 2$, $p \in (0, 1/2)$, and arbitrary injective input
$\mathbf{x} : \mathrm{Fin}\ n \to \mathbb{R}$ (not necessarily sorted or equal to `maxBaseSeq n`),
if `pol` has finite expected total queries at most $m$ on $\mathbf{x}$, there exists an
injective shifted input $\mathbf{z}$ with $\mathsf{MAX}(\mathbf{x}) \neq \mathsf{MAX}(\mathbf{z})$
such that
$$\frac{1}{4}\exp\left(-\frac{m \cdot D_{\mathsf{KL}}(p \| 1-p)}{(n : \mathbb{R}) - 1}\right)
  \le \max\left(\mathbb{P}_{\mathbf{x}}^{\mathrm{pol}}(\hat\mu \neq \mathsf{MAX}(\mathbf{x})),
    \mathbb{P}_{\mathbf{z}}^{\mathrm{pol}}(\hat\mu \neq \mathsf{MAX}(\mathbf{z}))\right).$$ -/
theorem RandSeqPolicy.exists_max_lower_bound_of_injective {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} [NeZero n] (hn : 2 ≤ n) (pol : RandSeqPolicy Ω (Fin n × Fin n) (Fin n))
    {p m : ℝ} (hp0 : 0 < p) (hp12 : p < 1 / 2) {x : Fin n → ℝ} (hx : Function.Injective x)
    (hfin : pol.ennrealExpectedTotalQueries (maxQueryEnv p x) ≠ ⊤)
    (hm : pol.expectedTotalQueries (maxQueryEnv p x) ≤ m) :
    ∃ z : Fin n → ℝ, Function.Injective z ∧ maxIndex x ≠ maxIndex z ∧
      (1 / 4) * Real.exp (-(m * bscKL p / ((n : ℝ) - 1))) ≤
        max (pol.errorProb (maxQueryEnv p x) (maxIndex x))
          (pol.errorProb (maxQueryEnv p z) (maxIndex z)) := by
  have hp1 : p < 1 := by linarith
  obtain ⟨perm, hy⟩ := exists_sort_equiv_of_injective hx
  let y : Fin n → ℝ := x ∘ perm
  have hy_inj : Function.Injective y := hx.comp perm.injective
  have hx_eq : y ∘ perm.symm = x := by ext k; simp [y]
  have hx_max : maxIndex x = perm (lastIndex n) := by
    rw [← hx_eq]
    exact maxIndex_comp_equiv_symm perm (strictMaxIndex_lastIndex_of_strictMono hy)
  let cnt : Fin n × Fin n → ℝ := fun q ↦ pol.expectedQueryCount (maxQueryEnv p x) q
  let cnt' : Fin n × Fin n → ℝ := fun q ↦ cnt (perm q.fst, perm q.snd)
  let eProd : Fin n × Fin n ≃ Fin n × Fin n := Equiv.prodCongr perm perm
  have hν_icc : ∀ q : Fin n × Fin n, maxQueryEnv p x q ∈ Set.Icc 0 1 := fun _ ↦ by
    rw [maxQueryEnv_def]; exact bscBitParam_mem_Icc hp0.le hp1.le _
  have hcnt'_nn : ∀ q : Fin n × Fin n, 0 ≤ cnt' q := fun _ ↦ by
    dsimp only [cnt', cnt]
    rw [RandSeqPolicy.expectedQueryCount_def]
    exact ENNReal.toReal_nonneg
  have hsum_cnt' : ∑ q' : Fin n × Fin n, cnt' q' ≤ m := by
    have heq : ∑ q' : Fin n × Fin n, cnt' q' = ∑ q : Fin n × Fin n, cnt q :=
      Fintype.sum_equiv eProd cnt' cnt fun _ ↦ rfl
    rw [heq]
    dsimp only [cnt]
    rw [pol.sum_expectedQueryCount_eq_expectedTotalQueries hν_icc hfin]
    exact hm
  have havg := sum_pairComparisonCount_le_sum_queryCount cnt' hcnt'_nn
  obtain ⟨i, hi_lt, hi_sum⟩ := exists_lt_lastIndex_of_sum_le hn _ (havg.trans hsum_cnt')
  let z : Fin n → ℝ := maxShiftedSeq y i ∘ perm.symm
  have hz_inj : Function.Injective z :=
    (injective_maxShiftedSeq hy_inj i).comp perm.symm.injective
  have hz_max : maxIndex z = perm i :=
    maxIndex_comp_equiv_symm perm (strictMaxIndex_maxShiftedSeq hy i)
  have hne_max : maxIndex x ≠ maxIndex z := by
    rw [hx_max, hz_max]
    exact perm.injective.ne ((val_lt_sub_one_iff_ne_lastIndex i).mp hi_lt).symm
  have hkl_eq :
      (∑ q : Fin n × Fin n,
          cnt q * InformationTheory.binaryKLDiv (maxQueryEnv p x q) (maxQueryEnv p z q)) =
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
          (cnt' (i, j) + cnt' (j, i))) * bscKL p := by
    have hreindex :
        (∑ q' : Fin n × Fin n,
            cnt' q' * InformationTheory.binaryKLDiv (maxQueryEnv p y q')
              (maxQueryEnv p (maxShiftedSeq y i) q')) =
          ∑ q : Fin n × Fin n,
            cnt q * InformationTheory.binaryKLDiv (maxQueryEnv p x q) (maxQueryEnv p z q) := by
      refine Fintype.sum_equiv eProd _ _ fun ⟨u, v⟩ ↦ ?_
      simp [cnt', eProd, y, z]
    rw [← hreindex]
    exact sum_mul_binaryKLDiv_maxShiftedSeq cnt' p hy i
  obtain ⟨hle1, hle2⟩ := pol.leCam_bretagnolle_huber_errorProb (maxQueryEnv_mem_Ioo hp0 hp1 x)
    (maxQueryEnv_mem_Ioo hp0 hp1 z) hne_max hfin
  exact ⟨z, hz_inj, hne_max,
    max_lower_exp_le_of_leCam hp0 hp12 hi_sum hkl_eq (hle1.trans hle2)⟩

/-- **Theorem 2.3 / Section 4.1 Minimax Error Probability Lower Bound from Any Injective Input
for `RandSeqPolicy` (line 490 & line 505)**:
requires finiteness and expected-query budget only at the single injective input `x₀`. -/
theorem RandSeqPolicy.thm_max_lower_errorProb_of_injective {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} [NeZero n] (hn : 2 ≤ n) (pol : RandSeqPolicy Ω (Fin n × Fin n) (Fin n))
    {p m : ℝ} (hp0 : 0 < p) (hp12 : p < 1 / 2) {x₀ : Fin n → ℝ} (hx₀ : Function.Injective x₀)
    (hfin : pol.ennrealExpectedTotalQueries (maxQueryEnv p x₀) ≠ ⊤)
    (hm : pol.expectedTotalQueries (maxQueryEnv p x₀) ≤ m) :
    ∃ x : Fin n → ℝ, Function.Injective x ∧
      (1 / 4) * Real.exp (-(m * bscKL p / ((n : ℝ) - 1))) ≤
        pol.errorProb (maxQueryEnv p x) (maxIndex x) := by
  obtain ⟨z, hz_inj, _, hmax⟩ :=
    pol.exists_max_lower_bound_of_injective hn hp0 hp12 hx₀ hfin hm
  rcases le_max_iff.mp hmax with hx_err | hz_err
  · exact ⟨x₀, hx₀, hx_err⟩
  · exact ⟨z, hz_inj, hz_err⟩

/-- **Theorem 2.3 / Section 4.1 Sample Complexity Lower Bound for Unbounded `RandSeqPolicy`
(line 509)**. -/
theorem RandSeqPolicy.thm_max_lower_queries {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} [NeZero n] (hn : 2 ≤ n) (pol : RandSeqPolicy Ω (Fin n × Fin n) (Fin n))
    {p δ m : ℝ} (hp0 : 0 < p) (hp12 : p < 1 / 2) (hδ0 : 0 < δ)
    (hfin : pol.ennrealExpectedTotalQueries (maxQueryEnv p (maxBaseSeq n)) ≠ ⊤)
    (hm : pol.expectedTotalQueries (maxQueryEnv p (maxBaseSeq n)) ≤ m)
    (herr : ∀ x : Fin n → ℝ, Function.Injective x →
      pol.errorProb (maxQueryEnv p x) (maxIndex x) ≤ δ) :
    ((n : ℝ) - 1) * Real.log (1 / (4 * δ)) / bscKL p ≤ m :=
  let ⟨x, hinj, hlow⟩ := pol.thm_max_lower_errorProb hn hp0 hp12 hfin hm
  thm_max_lower_queries_of_errorProb hn hp0 hp12 hδ0 (hlow.trans (herr x hinj))

/-- **Theorem 2.3 / Section 4.1 Sample Complexity Lower Bound from Any Injective Input for
Unbounded `RandSeqPolicy` (line 490 & line 509)**. -/
theorem RandSeqPolicy.thm_max_lower_queries_of_injective {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} [NeZero n] (hn : 2 ≤ n) (pol : RandSeqPolicy Ω (Fin n × Fin n) (Fin n))
    {p δ m : ℝ} (hp0 : 0 < p) (hp12 : p < 1 / 2) (hδ0 : 0 < δ)
    {x₀ : Fin n → ℝ} (hx₀ : Function.Injective x₀)
    (hfin : pol.ennrealExpectedTotalQueries (maxQueryEnv p x₀) ≠ ⊤)
    (hm : pol.expectedTotalQueries (maxQueryEnv p x₀) ≤ m)
    (herr : ∀ x : Fin n → ℝ, Function.Injective x →
      pol.errorProb (maxQueryEnv p x) (maxIndex x) ≤ δ) :
    ((n : ℝ) - 1) * Real.log (1 / (4 * δ)) / bscKL p ≤ m :=
  let ⟨x, hinj, hlow⟩ := pol.thm_max_lower_errorProb_of_injective hn hp0 hp12 hx₀ hfin hm
  thm_max_lower_queries_of_errorProb hn hp0 hp12 hδ0 (hlow.trans (herr x hinj))

/-- **Theorem 2.3 / Section 4.1 Sample Complexity Lower Bound under Worst-Case Query Budget for
Unbounded `RandSeqPolicy` (lines 257 & 509)**. -/
theorem RandSeqPolicy.thm_max_lower_queries_of_all {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} [NeZero n] (hn : 2 ≤ n) (pol : RandSeqPolicy Ω (Fin n × Fin n) (Fin n))
    {p δ m : ℝ} (hp0 : 0 < p) (hp12 : p < 1 / 2) (hδ0 : 0 < δ)
    (hfin : ∀ x : Fin n → ℝ, Function.Injective x →
      pol.ennrealExpectedTotalQueries (maxQueryEnv p x) ≠ ⊤)
    (hm : ∀ x : Fin n → ℝ, Function.Injective x →
      pol.expectedTotalQueries (maxQueryEnv p x) ≤ m)
    (herr : ∀ x : Fin n → ℝ, Function.Injective x →
      pol.errorProb (maxQueryEnv p x) (maxIndex x) ≤ δ) :
    ((n : ℝ) - 1) * Real.log (1 / (4 * δ)) / bscKL p ≤ m :=
  let ⟨x, hinj, hlow⟩ := pol.thm_max_lower_errorProb_of_all hn hp0 hp12 hfin hm
  thm_max_lower_queries_of_errorProb hn hp0 hp12 hδ0 (hlow.trans (herr x hinj))

/-- **Unconditional `ℝ≥0∞` Sample Complexity Lower Bound for Unbounded `RandSeqPolicy`**
(no finiteness assumption needed on `pol`). -/
theorem RandSeqPolicy.thm_max_lower_ennrealQueries {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} [NeZero n] (hn : 2 ≤ n) (pol : RandSeqPolicy Ω (Fin n × Fin n) (Fin n))
    {p δ : ℝ} (hp0 : 0 < p) (hp12 : p < 1 / 2) (hδ0 : 0 < δ)
    (herr : ∀ x : Fin n → ℝ, Function.Injective x →
      pol.errorProb (maxQueryEnv p x) (maxIndex x) ≤ δ) :
    ENNReal.ofReal (((n : ℝ) - 1) * Real.log (1 / (4 * δ)) / bscKL p) ≤
      pol.ennrealExpectedTotalQueries (maxQueryEnv p (maxBaseSeq n)) := by
  by_cases hfin : pol.ennrealExpectedTotalQueries (maxQueryEnv p (maxBaseSeq n)) = ⊤
  · simp [hfin]
  · have hreal := pol.thm_max_lower_queries hn hp0 hp12 hδ0 hfin le_rfl herr
    rw [pol.expectedTotalQueries_def] at hreal
    exact ENNReal.ofReal_le_of_le_toReal hreal

/-- **Unconditional `ℝ≥0∞` Sample Complexity Lower Bound at Any Injective Input for Unbounded
`RandSeqPolicy`** (requires no finiteness assumption `hfin` on any input, including
non-`maxBaseSeq` inputs). -/
theorem RandSeqPolicy.thm_max_lower_ennrealQueries_of_injective {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} [NeZero n] (hn : 2 ≤ n) (pol : RandSeqPolicy Ω (Fin n × Fin n) (Fin n))
    {p δ : ℝ} (hp0 : 0 < p) (hp12 : p < 1 / 2) (hδ0 : 0 < δ)
    (herr : ∀ z : Fin n → ℝ, Function.Injective z →
      pol.errorProb (maxQueryEnv p z) (maxIndex z) ≤ δ)
    {x : Fin n → ℝ} (hx : Function.Injective x) :
    ENNReal.ofReal (((n : ℝ) - 1) * Real.log (1 / (4 * δ)) / bscKL p) ≤
      pol.ennrealExpectedTotalQueries (maxQueryEnv p x) := by
  by_cases hfin : pol.ennrealExpectedTotalQueries (maxQueryEnv p x) = ⊤
  · simp [hfin]
  · have hreal := pol.thm_max_lower_queries_of_injective hn hp0 hp12 hδ0 hx hfin le_rfl herr
    rw [pol.expectedTotalQueries_def] at hreal
    exact ENNReal.ofReal_le_of_le_toReal hreal

/-- **Unconditional `ℝ≥0∞` Worst-Case Sample Complexity Lower Bound for Unbounded
`RandSeqPolicy`** (no finiteness assumption needed). -/
theorem RandSeqPolicy.thm_max_lower_ennrealQueries_iSup {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} [NeZero n] (hn : 2 ≤ n) (pol : RandSeqPolicy Ω (Fin n × Fin n) (Fin n))
    {p δ : ℝ} (hp0 : 0 < p) (hp12 : p < 1 / 2) (hδ0 : 0 < δ)
    (herr : ∀ x : Fin n → ℝ, Function.Injective x →
      pol.errorProb (maxQueryEnv p x) (maxIndex x) ≤ δ) :
    ENNReal.ofReal (((n : ℝ) - 1) * Real.log (1 / (4 * δ)) / bscKL p) ≤
      ⨆ x : {x : Fin n → ℝ // Function.Injective x},
        pol.ennrealExpectedTotalQueries (maxQueryEnv p x.val) :=
  le_iSup_of_le ⟨maxBaseSeq n, (strictMono_maxBaseSeq n).injective⟩
    (pol.thm_max_lower_ennrealQueries hn hp0 hp12 hδ0 herr)

/-- **Unconditional `ℝ≥0∞` Worst-Case Sample Complexity Lower Bound over All Inputs for Unbounded
`RandSeqPolicy`** (matching $\sup_{\mathbf{x} \in \mathbb{R}^n}$ literally, with no finiteness
assumption needed). -/
theorem RandSeqPolicy.thm_max_lower_ennrealQueries_iSup_all {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} [NeZero n] (hn : 2 ≤ n) (pol : RandSeqPolicy Ω (Fin n × Fin n) (Fin n))
    {p δ : ℝ} (hp0 : 0 < p) (hp12 : p < 1 / 2) (hδ0 : 0 < δ)
    (herr : ∀ x : Fin n → ℝ, Function.Injective x →
      pol.errorProb (maxQueryEnv p x) (maxIndex x) ≤ δ) :
    ENNReal.ofReal (((n : ℝ) - 1) * Real.log (1 / (4 * δ)) / bscKL p) ≤
      ⨆ x : Fin n → ℝ, pol.ennrealExpectedTotalQueries (maxQueryEnv p x) :=
  le_iSup_of_le (maxBaseSeq n) (pol.thm_max_lower_ennrealQueries hn hp0 hp12 hδ0 herr)

/-- Deterministic sequential strategy for $n = 2$ corresponding to `singleComparisonTree`:
queries $(0, 1)$ at the empty history and outputs $1$ if `true` is observed or $0$ if `false` is
observed. -/
def singleComparisonSeq : SeqStrategy (Fin 2 × Fin 2) (Fin 2) where
  step
    | [] => Sum.inl (0, 1)
    | (_, false) :: _ => Sum.inr 0
    | (_, true) :: _ => Sum.inr 1

/-- Definitional unfolding of `singleComparisonSeq.step` at the empty history. -/
@[simp, grind =]
theorem singleComparisonSeq_step_nil :
    singleComparisonSeq.step [] = Sum.inl (0, 1) := (rfl)

/-- Definitional unfolding of `singleComparisonSeq.step` after a `false` response. -/
@[simp, grind =]
theorem singleComparisonSeq_step_cons_false (q : Fin 2 × Fin 2)
    (hist : List ((Fin 2 × Fin 2) × Bool)) :
    singleComparisonSeq.step ((q, false) :: hist) = Sum.inr 0 := (rfl)

/-- Definitional unfolding of `singleComparisonSeq.step` after a `true` response. -/
@[simp, grind =]
theorem singleComparisonSeq_step_cons_true (q : Fin 2 × Fin 2)
    (hist : List ((Fin 2 × Fin 2) × Bool)) :
    singleComparisonSeq.step ((q, true) :: hist) = Sum.inr 1 := (rfl)

/-- For every horizon $k + 2 \ge 2$, `singleComparisonSeq.evalTree (k + 2)` stabilizes to the
single-comparison tree `node (0, 1) (leaf (some 0)) (leaf (some 1))`. -/
theorem singleComparisonSeq_evalTree_succ_succ (k : ℕ) :
    singleComparisonSeq.evalTree (k + 2) =
      QueryTree.node (0, 1) (QueryTree.leaf (some 0)) (QueryTree.leaf (some 1)) := by
  rw [SeqStrategy.evalTree_def, SeqStrategy.evalTreeAux_succ, singleComparisonSeq_step_nil]
  simp only [List.nil_append, SeqStrategy.evalTreeAux_succ, singleComparisonSeq_step_cons_false,
    singleComparisonSeq_step_cons_true]

/-- `RandSeqPolicy.deterministic singleComparisonSeq` makes finite expected total queries equal
to $1$ under every query environment $\nu : \mathrm{Fin}\ 2 \times \mathrm{Fin}\ 2 \to [0, 1]$. -/
theorem singleComparisonSeq_expectedTotalQueries {ν : Fin 2 × Fin 2 → ℝ}
    (hν : ∀ q, ν q ∈ Set.Icc 0 1) :
    (RandSeqPolicy.deterministic singleComparisonSeq).ennrealExpectedTotalQueries ν = 1 ∧
    (RandSeqPolicy.deterministic singleComparisonSeq).expectedTotalQueries ν = 1 := by
  have htend : Tendsto (fun k : ℕ ↦ (singleComparisonSeq.evalTree k).expectedTotalQueries ν)
      atTop (nhds 1) := by
    refine tendsto_atTop_of_eventually_const (i₀ := 2) fun k hk ↦ ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [singleComparisonSeq_evalTree_succ_succ, QueryTree.expectedTotalQueries_node,
      QueryTree.expectedTotalQueries_leaf, QueryTree.expectedTotalQueries_leaf]; ring
  rw [RandSeqPolicy.deterministic_ennrealExpectedTotalQueries,
    RandSeqPolicy.deterministic_expectedTotalQueries,
    singleComparisonSeq.ennrealExpectedTotalQueries_eq_of_tendsto hν htend,
    singleComparisonSeq.expectedTotalQueries_eq_of_tendsto hν zero_le_one htend]; norm_num

private lemma singleComparisonSeq_errorProb_eq_tree (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x : Fin 2 → ℝ) (a : Fin 2) :
    (RandSeqPolicy.deterministic singleComparisonSeq).errorProb (maxQueryEnv p x) a =
      singleComparisonTree.errorProb (maxQueryEnv p x) a := by
  have hν : ∀ q : Fin 2 × Fin 2, maxQueryEnv p x q ∈ Set.Icc 0 1 := fun _ ↦ by
    rw [maxQueryEnv_def]; exact bscBitParam_mem_Icc hp0 hp1 _
  have htree : Tendsto (fun k : ℕ ↦ (singleComparisonSeq.evalTree k).errorProb (maxQueryEnv p x)
      (some a)) atTop (nhds (singleComparisonTree.errorProb (maxQueryEnv p x) a)) := by
    refine tendsto_atTop_of_eventually_const (i₀ := 2) fun k hk ↦ ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [singleComparisonSeq_evalTree_succ_succ]
    simp [singleComparisonTree, QueryTree.errorProb_node]
  rw [RandSeqPolicy.deterministic_errorProb,
    tendsto_nhds_unique (singleComparisonSeq.tendsto_evalTree_errorProb hν a) htree]

/-- On every two-element input $x : \mathrm{Fin}\ 2 \to \mathbb{R}$ with $x_0 \neq x_1$ and
$p \in [0, 1]$, `RandSeqPolicy.deterministic singleComparisonSeq` has exact error probability $p$
against `maxIndex x`. -/
theorem singleComparisonSeq_errorProb_of_ne {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {x : Fin 2 → ℝ} (hne : x 0 ≠ x 1) :
    (RandSeqPolicy.deterministic singleComparisonSeq).errorProb (maxQueryEnv p x)
        (maxIndex x) = p := by
  rw [singleComparisonSeq_errorProb_eq_tree p hp0 hp1 x (maxIndex x),
    singleComparisonTree_errorProb_of_ne p hne]

/-- With deterministic tie-breaking argmax `if x 0 < x 1 then 1 else 0` on $n = 2$ items and
$p \in [0, 1]$, `RandSeqPolicy.deterministic singleComparisonSeq` has exact error probability $p$
on every input $x : \mathrm{Fin}\ 2 \to \mathbb{R}$. -/
theorem singleComparisonSeq_errorProb_tieBreak (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x : Fin 2 → ℝ) :
    (RandSeqPolicy.deterministic singleComparisonSeq).errorProb (maxQueryEnv p x)
        (if x 0 < x 1 then 1 else 0) = p := by
  rw [singleComparisonSeq_errorProb_eq_tree p hp0 hp1 x _,
    singleComparisonTree_errorProb_tieBreak p x]

/-- **`RandSeqPolicy` counterexample to the unshifted denominator $n$ at $n = 2, m = 1,
p = 1/16$**: `RandSeqPolicy.deterministic singleComparisonSeq` makes finite expected total
queries equal to $1$ and achieves error probability $1/16$ on every input
$x : \mathrm{Fin}\ 2 \to \mathbb{R}$, violating the unshifted denominator-$n$ bound while
satisfying the sharp denominator-$(n - 1)$ bound. -/
theorem thm_max_lower_unshifted_denominator_counterexample_seq :
    (∀ x : Fin 2 → ℝ,
      (RandSeqPolicy.deterministic singleComparisonSeq).ennrealExpectedTotalQueries
          (maxQueryEnv (1 / 16) x) = 1 ∧
        (RandSeqPolicy.deterministic singleComparisonSeq).expectedTotalQueries
          (maxQueryEnv (1 / 16) x) = 1) ∧
    (∀ x : Fin 2 → ℝ,
      (RandSeqPolicy.deterministic singleComparisonSeq).errorProb (maxQueryEnv (1 / 16) x)
        (if x 0 < x 1 then 1 else 0) = 1 / 16) ∧
    (∀ x : Fin 2 → ℝ, x 0 ≠ x 1 →
      (RandSeqPolicy.deterministic singleComparisonSeq).errorProb (maxQueryEnv (1 / 16) x)
        (maxIndex x) = 1 / 16) ∧
    (1 / 16 : ℝ) < (1 / 4) * Real.exp (-(1 * bscKL (1 / 16) / 2)) ∧
    (1 / 4) * Real.exp (-(1 * bscKL (1 / 16) / ((2 : ℝ) - 1))) < 1 / 16 := by
  have hp0 : (0 : ℝ) ≤ 1 / 16 := by norm_num
  have hp1 : (1 / 16 : ℝ) ≤ 1 := by norm_num
  obtain ⟨_, _, _, hce4, hce5⟩ := thm_max_lower_unshifted_denominator_counterexample
  refine ⟨fun x ↦ singleComparisonSeq_expectedTotalQueries fun _ ↦ ?_,
    fun x ↦ singleComparisonSeq_errorProb_tieBreak (1 / 16) hp0 hp1 x,
    fun x hx ↦ singleComparisonSeq_errorProb_of_ne hp0 hp1 hx, hce4, hce5⟩
  rw [maxQueryEnv_def]; exact bscBitParam_mem_Icc hp0 hp1 _

/-- **Intended-domain non-vacuity witness for `RandSeqPolicy` Theorem 2.3 bounds**:
at $n = 2$, $p = 1/16$, $\delta = 1/16$, $m = 1$, a uniform `Fin 2` `RandSeqPolicy` executing
`singleComparisonSeq` simultaneously inhabits all hypotheses of
`RandSeqPolicy.thm_max_lower_errorProb_of_all`, `RandSeqPolicy.thm_max_lower_queries_of_all`, and
`RandSeqPolicy.thm_max_lower_ennrealQueries`, satisfying both sharp Section 4.1 bounds strictly
while witnessing the counterexample to the unshifted denominator $n = 2$. -/
theorem exists_randSeqPolicy_thm_max_lower_witness :
    let n : ℕ := 2
    let pol : RandSeqPolicy (Fin 2) (Fin n × Fin n) (Fin n) :=
      { μ := (PMF.ofFintype (fun _ : Fin 2 ↦ (2⁻¹ : ℝ≥0∞))
          (by simp [ENNReal.mul_inv_cancel])).toMeasure
        isProb := PMF.toMeasure.isProbabilityMeasure _
        strategy := fun _ ↦ singleComparisonSeq
        measurable_step := fun _ _ ↦ MeasurableSet.of_discrete }
    let p : ℝ := 1 / 16; let δ : ℝ := 1 / 16; let m : ℝ := 1
    2 ≤ n ∧ 0 < p ∧ p < 1 / 2 ∧ 0 < δ ∧ δ < 1 / 2 ∧
      (∀ x : Fin n → ℝ, Function.Injective x →
        pol.ennrealExpectedTotalQueries (maxQueryEnv p x) ≠ ⊤ ∧
        pol.expectedTotalQueries (maxQueryEnv p x) ≤ m ∧
        pol.errorProb (maxQueryEnv p x) (maxIndex x) ≤ δ) ∧
      ((1 / 4 : ℝ) * Real.exp (-(m * bscKL p / ((n : ℝ) - 1))) <
        pol.errorProb (maxQueryEnv p (maxBaseSeq n)) (maxIndex (maxBaseSeq n))) ∧
      (((n : ℝ) - 1) * Real.log (1 / (4 * δ)) / bscKL p < m) ∧
      (pol.errorProb (maxQueryEnv p (maxBaseSeq n)) (maxIndex (maxBaseSeq n)) <
        (1 / 4 : ℝ) * Real.exp (-(m * bscKL p / (n : ℝ)))) := by
  dsimp only
  set pol : RandSeqPolicy (Fin 2) (Fin 2 × Fin 2) (Fin 2) :=
    { μ := (PMF.ofFintype (fun _ : Fin 2 ↦ (2⁻¹ : ℝ≥0∞))
        (by simp [ENNReal.mul_inv_cancel])).toMeasure
      isProb := PMF.toMeasure.isProbabilityMeasure _
      strategy := fun _ ↦ singleComparisonSeq
      measurable_step := fun _ _ ↦ MeasurableSet.of_discrete }
  have henn (ν : Fin 2 × Fin 2 → ℝ) : pol.ennrealExpectedTotalQueries ν =
      (RandSeqPolicy.deterministic singleComparisonSeq).ennrealExpectedTotalQueries ν := by
    rw [RandSeqPolicy.ennrealExpectedTotalQueries_def]; dsimp only [pol]
    rw [lintegral_const, measure_univ, mul_one,
      RandSeqPolicy.deterministic_ennrealExpectedTotalQueries]
  have herr_eq (ν : Fin 2 × Fin 2 → ℝ) (a : Fin 2) : pol.errorProb ν a =
      (RandSeqPolicy.deterministic singleComparisonSeq).errorProb ν a := by
    rw [RandSeqPolicy.errorProb_def, RandSeqPolicy.outputProb_def,
      RandSeqPolicy.ennrealOutputProb_def]; dsimp only [pol]
    rw [lintegral_const, measure_univ, mul_one, ← RandSeqPolicy.deterministic_ennrealOutputProb,
      ← RandSeqPolicy.outputProb_def, ← RandSeqPolicy.errorProb_def]
  have hp0 : (0 : ℝ) < 1 / 16 := by norm_num
  have hp12 : (1 / 16 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨_, _, _, hce4, hce5⟩ := thm_max_lower_unshifted_denominator_counterexample
  have hbase_ne : maxBaseSeq 2 0 ≠ maxBaseSeq 2 1 :=
    (strictMono_maxBaseSeq 2).injective.ne (by decide)
  have herr_base : pol.errorProb (maxQueryEnv (1 / 16) (maxBaseSeq 2))
      (maxIndex (maxBaseSeq 2)) = 1 / 16 := by
    rw [herr_eq]; exact singleComparisonSeq_errorProb_of_ne hp0.le (by linarith) hbase_ne
  refine ⟨by decide, hp0, hp12, by norm_num, by norm_num, fun x hx ↦ ?_, ?_, ?_, ?_⟩
  · have hν : ∀ q : Fin 2 × Fin 2, maxQueryEnv (1 / 16) x q ∈ Set.Icc 0 1 := fun _ ↦ by
      rw [maxQueryEnv_def]; exact bscBitParam_mem_Icc hp0.le (by linarith) _
    obtain ⟨hq1, hq2⟩ := singleComparisonSeq_expectedTotalQueries hν
    have herr := singleComparisonSeq_errorProb_of_ne hp0.le (by linarith) (hx.ne (by decide))
    refine ⟨by rw [henn, hq1]; exact ENNReal.one_ne_top,
      by rw [RandSeqPolicy.expectedTotalQueries_def, henn,
        ← RandSeqPolicy.expectedTotalQueries_def, hq2],
      by rw [herr_eq, herr]⟩
  · rw [herr_base]; exact hce5
  · have hexp_lt : Real.exp (-(1 * bscKL (1 / 16) / ((2 : ℝ) - 1))) < 4 * (1 / 16 : ℝ) := by
      linarith [hce5]
    have hlog_lt : -(1 * bscKL (1 / 16) / ((2 : ℝ) - 1)) < Real.log (4 * (1 / 16 : ℝ)) := by
      rw [← Real.log_exp (-(1 * bscKL (1 / 16) / ((2 : ℝ) - 1)))]
      exact Real.log_lt_log (Real.exp_pos _) hexp_lt
    have hlog_inv : Real.log (1 / (4 * (1 / 16 : ℝ))) < 1 * bscKL (1 / 16) / ((2 : ℝ) - 1) := by
      rw [one_div, Real.log_inv]; linarith
    rw [div_lt_iff₀ (bscKL_pos hp0 hp12)]
    exact (lt_div_iff₀' (by norm_num : (0 : ℝ) < (2 : ℝ) - 1)).mp hlog_inv
  · rw [herr_base]; exact hce4

/-! ### Explicit Minimax `sInf`/`iSup` Formulations of Theorem 2.3 -/

private lemma maxQueryEnv_mem_Icc {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x : Fin n → ℝ) (q : Fin n × Fin n) : maxQueryEnv p x q ∈ Set.Icc 0 1 := by
  rw [maxQueryEnv_def]; exact bscBitParam_mem_Icc hp0 hp1 _

private lemma max_minimax_sInf_lower_of_set {α : Type*} (x₀ : α) {S : Set ℝ} {lb : ℝ}
    (hS_ne : S.Nonempty)
    (hS_mem : ∀ r ∈ S, ∃ f : α → ℝ, (∀ x, 0 ≤ f x) ∧ (∀ x, f x ≤ 1) ∧
      (∃ x, lb ≤ f x) ∧ r = ⨆ x, f x) :
    S.Nonempty ∧ BddBelow S ∧ lb ≤ sInf S := by
  have hS_bdd : BddBelow S := by
    refine ⟨0, fun r hr ↦ ?_⟩
    rcases hS_mem r hr with ⟨f, hnn, hle, _, rfl⟩
    have hbdd : BddAbove (Set.range f) := ⟨1, by rintro _ ⟨x, rfl⟩; exact hle x⟩
    exact (hnn x₀).trans (le_ciSup hbdd x₀)
  refine ⟨hS_ne, hS_bdd, le_csInf hS_ne fun r hr ↦ ?_⟩
  rcases hS_mem r hr with ⟨f, _, hle, ⟨x, hx⟩, rfl⟩
  have hbdd : BddAbove (Set.range f) := ⟨1, by rintro _ ⟨y, rfl⟩; exact hle y⟩
  exact hx.trans (le_ciSup hbdd x)

private noncomputable def maxConstFin2Policy {Q α : Type*} (a : α) :
    RandSeqPolicy (Fin 2) Q α where
  μ := (PMF.ofFintype (fun _ : Fin 2 ↦ (2⁻¹ : ℝ≥0∞))
    (by simp [ENNReal.mul_inv_cancel])).toMeasure
  isProb := PMF.toMeasure.isProbabilityMeasure _
  strategy := fun _ ↦ ⟨fun _ ↦ Sum.inr a⟩
  measurable_step := fun _ _ ↦ MeasurableSet.of_discrete

private lemma maxConstFin2Policy_expectedTotalQueries {Q α : Type*} (a : α) (ν : Q → ℝ)
    (hν : ∀ q, ν q ∈ Set.Icc 0 1) :
    (maxConstFin2Policy (Q := Q) a).ennrealExpectedTotalQueries ν = 0 ∧
      (maxConstFin2Policy (Q := Q) a).expectedTotalQueries ν = 0 := by
  let s : SeqStrategy Q α := ⟨fun _ ↦ Sum.inr a⟩
  have htend :
      Tendsto (fun k : ℕ ↦ (s.evalTree k).expectedTotalQueries ν) atTop (nhds 0) := by
    have heq : (fun k : ℕ ↦ (s.evalTree k).expectedTotalQueries ν) = fun _ ↦ 0 := by
      ext k; cases k with
      | zero => simp [SeqStrategy.evalTree_def]
      | succ k => rw [SeqStrategy.evalTree_def, SeqStrategy.evalTreeAux_succ]; simp [s]
    rw [heq]; exact tendsto_const_nhds
  have henn : (maxConstFin2Policy (Q := Q) a).ennrealExpectedTotalQueries ν = 0 := by
    rw [RandSeqPolicy.ennrealExpectedTotalQueries_def]
    have hconst : (fun _ : Fin 2 ↦ s.ennrealExpectedTotalQueries ν) = fun _ ↦ 0 := by
      ext _; exact (s.ennrealExpectedTotalQueries_eq_of_tendsto hν htend).trans ENNReal.ofReal_zero
    dsimp only [maxConstFin2Policy]
    rw [hconst, MeasureTheory.lintegral_zero]
  refine ⟨henn, ?_⟩
  rw [RandSeqPolicy.expectedTotalQueries_def, henn, ENNReal.toReal_zero]

/-- **Theorem 2.3 / Section 4.1 (Explicit Minimax Formulation for `QueryTree`)**: for $n \ge 2$, $p
\in (0, 1/2)$, and query budget $m \ge 0$, letting
$S$ be the set of worst-case error probabilities
$\sup_{\mathbf{x} \in \mathbb{R}^n_{\mathrm{distinct}}}
\mathbb{P}_{\mathbf{x}}^T(\hat{\mu} \neq \mathsf{MAX}(\mathbf{x}))$ over all deterministic
adaptive comparison trees `T` with $\mathbb{E}_{\mathbf{x}}^T[M] \le m$ on every injective input
$\mathbf{x} : \mathrm{Fin}\ n \to \mathbb{R}$, $S$ is nonempty and bounded below, and
$$\frac{1}{4}\exp\left(-\frac{m \cdot D_{\mathsf{KL}}(p \| 1-p)}{(n : \mathbb{R}) - 1}\right)
  \le \inf S.$$ -/
theorem noisyMax_minimax_lower_bound_tree {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {p m : ℝ} (hp0 : 0 < p) (hp12 : p < 1 / 2) (hm0 : 0 ≤ m) :
    let S : Set ℝ :=
      {r : ℝ | ∃ T : QueryTree (Fin n × Fin n) (Fin n),
        (∀ x : Fin n → ℝ, Function.Injective x →
          T.expectedTotalQueries (maxQueryEnv p x) ≤ m) ∧
          r = ⨆ x : {x : Fin n → ℝ // Function.Injective x},
            T.errorProb (maxQueryEnv p x.val) (maxIndex x.val)}
    S.Nonempty ∧ BddBelow S ∧
      (1 / 4) * Real.exp (-(m * bscKL p / ((n : ℝ) - 1))) ≤ sInf S := by
  intro S
  have hp1 : p < 1 := by linarith
  let x₀ : {x : Fin n → ℝ // Function.Injective x} :=
    ⟨maxBaseSeq n, (strictMono_maxBaseSeq n).injective⟩
  refine max_minimax_sInf_lower_of_set x₀ ?_ fun r hr ↦ ?_
  · refine ⟨⨆ x : {x : Fin n → ℝ // Function.Injective x},
        (QueryTree.leaf (0 : Fin n) : QueryTree (Fin n × Fin n) (Fin n)).errorProb
          (maxQueryEnv p x.val) (maxIndex x.val),
      QueryTree.leaf 0, fun _ _ ↦ by simpa using hm0, rfl⟩
  · rcases hr with ⟨T, hT, rfl⟩
    obtain ⟨x, hx_inj, hx⟩ := T.thm_max_lower_errorProb hn hp0 hp12 (hT x₀.val x₀.property)
    exact ⟨fun x ↦ T.errorProb (maxQueryEnv p x.val) (maxIndex x.val),
      fun x ↦ T.errorProb_nonneg (maxQueryEnv_mem_Icc hp0.le hp1.le x.val) _,
      fun x ↦ T.errorProb_le_one (maxQueryEnv_mem_Icc hp0.le hp1.le x.val) _,
      ⟨⟨x, hx_inj⟩, hx⟩, rfl⟩

/-- **Theorem 2.3 / Section 4.1 (Explicit Minimax Formulation for `RandSeqPolicy`)**: for $n \ge 2$,
$p \in (0, 1/2)$, and query budget $m \ge 0$, letting
$S$ be the set of worst-case error probabilities
$\sup_{\mathbf{x} \in \mathbb{R}^n_{\mathrm{distinct}}}
\mathbb{P}_{\mathbf{x}}^{\mathrm{pol}}(\hat{\mu} \neq \mathsf{MAX}(\mathbf{x}))$ over all
unbounded randomized adaptive sequential policies `pol` with finite expected query count at most
$m$ on every injective input $\mathbf{x} : \mathrm{Fin}\ n \to \mathbb{R}$, $S$ is nonempty and
bounded below, and
$$\frac{1}{4}\exp\left(-\frac{m \cdot D_{\mathsf{KL}}(p \| 1-p)}{(n : \mathbb{R}) - 1}\right)
  \le \inf S.$$ -/
theorem noisyMax_minimax_lower_bound_seq {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {p m : ℝ} (hp0 : 0 < p) (hp12 : p < 1 / 2) (hm0 : 0 ≤ m) :
    let S : Set ℝ :=
      {r : ℝ | ∃ (Ω : Type) (_ : MeasurableSpace Ω)
        (pol : RandSeqPolicy Ω (Fin n × Fin n) (Fin n)),
        (∀ x : Fin n → ℝ, Function.Injective x →
          pol.ennrealExpectedTotalQueries (maxQueryEnv p x) ≠ ⊤ ∧
          pol.expectedTotalQueries (maxQueryEnv p x) ≤ m) ∧
          r = ⨆ x : {x : Fin n → ℝ // Function.Injective x},
            pol.errorProb (maxQueryEnv p x.val) (maxIndex x.val)}
    S.Nonempty ∧ BddBelow S ∧
      (1 / 4) * Real.exp (-(m * bscKL p / ((n : ℝ) - 1))) ≤ sInf S := by
  intro S
  have hp1 : p < 1 := by linarith
  let x₀ : {x : Fin n → ℝ // Function.Injective x} :=
    ⟨maxBaseSeq n, (strictMono_maxBaseSeq n).injective⟩
  refine max_minimax_sInf_lower_of_set x₀ ?_ fun r hr ↦ ?_
  · let pol0 := maxConstFin2Policy (Q := Fin n × Fin n) (0 : Fin n)
    refine ⟨⨆ x : {x : Fin n → ℝ // Function.Injective x},
        pol0.errorProb (maxQueryEnv p x.val) (maxIndex x.val),
      Fin 2, inferInstance, pol0, fun x _ ↦ ?_, rfl⟩
    obtain ⟨hq1, hq2⟩ := maxConstFin2Policy_expectedTotalQueries (Q := Fin n × Fin n) (0 : Fin n)
      (maxQueryEnv p x) (maxQueryEnv_mem_Icc hp0.le hp1.le x)
    exact ⟨by rw [hq1]; exact ENNReal.zero_ne_top, by rw [hq2]; exact hm0⟩
  · obtain ⟨Ω, _, pol, hpol, rfl⟩ := hr
    obtain ⟨x, hx_inj, hx⟩ := pol.thm_max_lower_errorProb_of_all hn hp0 hp12
      (fun x hx ↦ (hpol x hx).left) (fun x hx ↦ (hpol x hx).right)
    exact ⟨fun x ↦ pol.errorProb (maxQueryEnv p x.val) (maxIndex x.val),
      fun x ↦ pol.errorProb_nonneg (maxQueryEnv_mem_Icc hp0.le hp1.le x.val) _,
      fun x ↦ pol.errorProb_le_one (maxQueryEnv p x.val) _, ⟨⟨x, hx_inj⟩, hx⟩, rfl⟩

/-- **Theorem 2.3 / Section 4.1 (Unrestricted Minimax Formulation for `QueryTree`)**: for $n \ge 2$,
$p \in (0, 1/2)$, and query budget $m \ge 0$, letting $S$ be the set of worst-case error
probabilities $\sup_{\mathbf{x} \in \mathbb{R}^n} \mathbb{P}_{\mathbf{x}}^T(\hat{\mu} \neq
\mathsf{MAX}(\mathbf{x}))$ over deterministic comparison trees `T` with
$\mathbb{E}_{\mathbf{x}}^T[M] \le m$ on all $\mathbf{x} : \mathrm{Fin}\ n \to \mathbb{R}$,
$S$ is nonempty and bounded below, and
$\frac{1}{4}\exp(-\frac{m \cdot D_{\mathsf{KL}}(p \| 1-p)}{(n : \mathbb{R}) - 1}) \le \inf S$. -/
theorem noisyMax_minimax_lower_bound_tree_all {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {p m : ℝ} (hp0 : 0 < p) (hp12 : p < 1 / 2) (hm0 : 0 ≤ m) :
    let S : Set ℝ :=
      {r : ℝ | ∃ T : QueryTree (Fin n × Fin n) (Fin n),
        (∀ x : Fin n → ℝ, T.expectedTotalQueries (maxQueryEnv p x) ≤ m) ∧
          r = ⨆ x : Fin n → ℝ, T.errorProb (maxQueryEnv p x) (maxIndex x)}
    S.Nonempty ∧ BddBelow S ∧
      (1 / 4) * Real.exp (-(m * bscKL p / ((n : ℝ) - 1))) ≤ sInf S := by
  intro S
  have hp1 : p < 1 := by linarith
  refine max_minimax_sInf_lower_of_set (maxBaseSeq n) ?_ fun r hr ↦ ?_
  · refine ⟨⨆ x : Fin n → ℝ,
        (QueryTree.leaf (0 : Fin n) : QueryTree (Fin n × Fin n) (Fin n)).errorProb
          (maxQueryEnv p x) (maxIndex x),
      QueryTree.leaf 0, fun _ ↦ by simpa using hm0, rfl⟩
  · obtain ⟨T, hT, rfl⟩ := hr
    obtain ⟨x, _, hx⟩ := T.thm_max_lower_errorProb hn hp0 hp12 (hT (maxBaseSeq n))
    exact ⟨fun x ↦ T.errorProb (maxQueryEnv p x) (maxIndex x),
      fun x ↦ T.errorProb_nonneg (maxQueryEnv_mem_Icc hp0.le hp1.le x) _,
      fun x ↦ T.errorProb_le_one (maxQueryEnv_mem_Icc hp0.le hp1.le x) _, ⟨x, hx⟩, rfl⟩

/-- **Theorem 2.3 / Section 4.1 (Unrestricted Minimax Formulation for `RandSeqPolicy`)**: for $n \ge
2$, $p \in (0, 1/2)$, and query budget $m \ge 0$, letting $S$ be the set of worst-case error
probabilities $\sup_{\mathbf{x} \in \mathbb{R}^n} \mathbb{P}_{\mathbf{x}}^{\mathrm{pol}}(\hat{\mu}
\neq \mathsf{MAX}(\mathbf{x}))$ over unbounded randomized adaptive sequential policies `pol` with
finite expected query count at most $m$ on all $\mathbf{x} : \mathrm{Fin}\ n \to \mathbb{R}$,
$S$ is nonempty and bounded below, and
$\frac{1}{4}\exp(-\frac{m \cdot D_{\mathsf{KL}}(p \| 1-p)}{(n : \mathbb{R}) - 1}) \le \inf S$. -/
theorem noisyMax_minimax_lower_bound_seq_all {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {p m : ℝ} (hp0 : 0 < p) (hp12 : p < 1 / 2) (hm0 : 0 ≤ m) :
    let S : Set ℝ :=
      {r : ℝ | ∃ (Ω : Type) (_ : MeasurableSpace Ω)
        (pol : RandSeqPolicy Ω (Fin n × Fin n) (Fin n)),
        (∀ x : Fin n → ℝ,
          pol.ennrealExpectedTotalQueries (maxQueryEnv p x) ≠ ⊤ ∧
          pol.expectedTotalQueries (maxQueryEnv p x) ≤ m) ∧
          r = ⨆ x : Fin n → ℝ, pol.errorProb (maxQueryEnv p x) (maxIndex x)}
    S.Nonempty ∧ BddBelow S ∧
      (1 / 4) * Real.exp (-(m * bscKL p / ((n : ℝ) - 1))) ≤ sInf S := by
  intro S
  have hp1 : p < 1 := by linarith
  refine max_minimax_sInf_lower_of_set (maxBaseSeq n) ?_ fun r hr ↦ ?_
  · let pol0 := maxConstFin2Policy (Q := Fin n × Fin n) (0 : Fin n)
    refine ⟨⨆ x : Fin n → ℝ, pol0.errorProb (maxQueryEnv p x) (maxIndex x),
      Fin 2, inferInstance, pol0, fun x ↦ ?_, rfl⟩
    have hq := maxConstFin2Policy_expectedTotalQueries (Q := Fin n × Fin n) (0 : Fin n)
      (maxQueryEnv p x) (maxQueryEnv_mem_Icc hp0.le hp1.le x)
    exact ⟨by rw [hq.left]; exact ENNReal.zero_ne_top, by rw [hq.right]; exact hm0⟩
  · obtain ⟨Ω, _, pol, hpol, rfl⟩ := hr
    obtain ⟨x, _, hx⟩ := pol.thm_max_lower_errorProb hn hp0 hp12
      (hpol (maxBaseSeq n)).left (hpol (maxBaseSeq n)).right
    exact ⟨fun x ↦ pol.errorProb (maxQueryEnv p x) (maxIndex x),
      fun x ↦ pol.errorProb_nonneg (maxQueryEnv_mem_Icc hp0.le hp1.le x) _,
      fun x ↦ pol.errorProb_le_one (maxQueryEnv p x) _, ⟨x, hx⟩, rfl⟩

end Papers.arxiv_2309_03986
