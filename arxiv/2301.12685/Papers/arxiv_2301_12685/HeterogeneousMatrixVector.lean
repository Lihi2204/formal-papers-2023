module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anindya Bijoy Das, Aditya Ramamoorthy,
   David J. Love, Christopher G. Brinton, "Distributed Matrix Computations with Low-weight
   Encodings", arXiv:2301.12685 (v3), https://arxiv.org/abs/2301.12685v3. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Copula.Measure
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2301_12685.CyclicWindow
public import Papers.arxiv_2301_12685.MatrixVector

import Mathlib.Algebra.Order.Field.Basic
import Papers.arxiv_2301_12685.RandomCoefficients

/-!
# Heterogeneous Low-Weight Distributed Matrix-Vector Multiplication

This module formalizes Section III-B, Corollary 1, Remark 2 (weaker-node straggler count
advantage), and Example 2 / Figure 2 of Anindya Bijoy Das, Aditya Ramamoorthy, David J. Love, and
Christopher G. Brinton, *"Distributed Matrix Computations with Low-weight Encodings"*
(`arXiv:2301.12685v3`), proved under standard Lean axioms.

## Main declarations

* `heteroTotalTasks`, `heteroActiveTasks`, `heteroStragglerTasks`, `heteroTotalTasks_eq_add`,
  `heteroWorkerTaskOffset`, `heteroWorkerTaskSet`, `heteroTaskIndex`: partition of `n_bar`
  heterogeneous workers of capacities `c : Fin n_bar → ℕ` into `n = k_A + s` virtual weakest-type
  tasks, together with the worker-order bijection `((i : Fin n_bar) × Fin (c i)) ≃ Fin n`.
* `heteroProcessingTime_eq`, `homogeneous_specialization`, `heteroTasks_mono_cutoff`,
  `weaker_straggler_count_advantage`: proportional speed/storage time normalization (`c_i * α /
  (c_i * β) = α / β`), reduction to the homogeneous regime (`∀ i, c i = 1`), cutoff trade-off,
  and physical straggler-count advantage for weaker nodes.
* `cor_matvec_hetero_resilience`, `cor_matvec_hetero_ae_resilience`,
  `cor_matvec_hetero_ae_resilience_unitInterval`, `cor_matvec_hetero_unitInterval_witness`,
  `cor_matvec_hetero_q_div_delta`, `cor_matvec_hetero_ae_q_div_delta`: universal, almost-sure,
  `[0, 1]`-witnessed, physical-straggler, sequential-order partial-computation, and `Q / Δ = 1`
  (`Q_seq / Δ = 1`) resilience results for Corollary 1.
* `example2Capacities`, `example2_hetero_n7`: full `7`-worker (`n = 9, k_A = 7, s = 2`)
  verification of Example 2 and Figure 2, including all `9` task supports, two type-0 or one
  type-1 straggler resilience, and partial-computation recovery when `W_6` fails and `W_0` finishes
  `1` of `2` assigned tasks.

## Source correspondence

* `\label{sec:hetero_mv}` (Section III-B) -> `heteroTotalTasks`, `heteroActiveTasks`,
  `heteroStragglerTasks`, `heteroTotalTasks_eq_add`, `neZero_heteroActiveTasks`,
  `heteroWorkerTaskOffset`, `heteroWorkerTaskSet`, `card_heteroWorkerTaskSet`,
  `pairwiseDisjoint_heteroWorkerTaskSet`, `biUnion_heteroWorkerTaskSet_eq_univ`,
  `heteroTaskIndex`, `heteroProcessingTime_eq`, `homogeneous_specialization`,
  `heteroTasks_mono_cutoff`.
* `\label{cor:matvec}` (Corollary 1) -> `cor_matvec_hetero_resilience`,
  `cor_matvec_hetero_ae_resilience`, `cor_matvec_hetero_ae_resilience_unitInterval`,
  `cor_matvec_hetero_unitInterval_witness`, `cor_matvec_hetero_q_div_delta`,
  `cor_matvec_hetero_ae_q_div_delta`.
* `\label{exmpl:hetero}`, `\label{hetero_ex}` (Example 2, Figure 2) -> `example2Capacities`,
  `example2_hetero_n7`.
* Remark after Example 2 (`longer_version_for_arxiv.tex`, lines 578--580) ->
  `weaker_straggler_count_advantage`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_12685

open MeasureTheory
open scoped BigOperators

/-! ### Section III-B: Task Partition, Normalization & Bijection -/

/-- Total number of weakest-type homogeneous tasks `∑ i, c i` for capacities `c : Fin n_bar → ℕ`. -/
def heteroTotalTasks {n_bar : ℕ} (c : Fin n_bar → ℕ) : ℕ := ∑ i : Fin n_bar, c i

/-- Definitional expansion of `heteroTotalTasks`. -/
theorem heteroTotalTasks_def {n_bar : ℕ} (c : Fin n_bar → ℕ) :
    heteroTotalTasks c = ∑ i : Fin n_bar, c i := by rfl

/-- Number of active tasks `∑_{i < k_bar} c i` for active worker cutoff `k_bar : ℕ`. -/
def heteroActiveTasks {n_bar : ℕ} (c : Fin n_bar → ℕ) (k_bar : ℕ) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n_bar ↦ i.val < k_bar), c i

/-- Definitional expansion of `heteroActiveTasks`. -/
theorem heteroActiveTasks_def {n_bar : ℕ} (c : Fin n_bar → ℕ) (k_bar : ℕ) :
    heteroActiveTasks c k_bar =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n_bar ↦ i.val < k_bar), c i := by rfl

/-- Number of straggler tasks `∑_{i ≥ k_bar} c i` for active worker cutoff `k_bar : ℕ`. -/
def heteroStragglerTasks {n_bar : ℕ} (c : Fin n_bar → ℕ) (k_bar : ℕ) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n_bar ↦ k_bar ≤ i.val), c i

/-- Definitional expansion of `heteroStragglerTasks`. -/
theorem heteroStragglerTasks_def {n_bar : ℕ} (c : Fin n_bar → ℕ) (k_bar : ℕ) :
    heteroStragglerTasks c k_bar =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n_bar ↦ k_bar ≤ i.val), c i := by rfl

/-- Active tasks and straggler tasks sum to `heteroTotalTasks c`. -/
@[simp]
theorem heteroTotalTasks_eq_add {n_bar : ℕ} (c : Fin n_bar → ℕ) (k_bar : ℕ) :
    heteroActiveTasks c k_bar + heteroStragglerTasks c k_bar = heteroTotalTasks c := by
  rw [heteroActiveTasks_def, heteroStragglerTasks_def, heteroTotalTasks_def]
  have hf : Finset.univ.filter (fun i : Fin n_bar ↦ k_bar ≤ i.val) =
      Finset.univ.filter (fun i : Fin n_bar ↦ ¬i.val < k_bar) := by ext i; simp [not_lt]
  rw [hf]
  exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n_bar ↦ i.val < k_bar) c

/-- When `1 ≤ k_bar ≤ n_bar` and all `c i ≥ 1`, `heteroActiveTasks c k_bar` is nonzero. -/
theorem neZero_heteroActiveTasks {n_bar k_bar : ℕ} {c : Fin n_bar → ℕ}
    (hk1 : 1 ≤ k_bar) (hkn : k_bar ≤ n_bar) (hc : ∀ i : Fin n_bar, 1 ≤ c i) :
    NeZero (heteroActiveTasks c k_bar) := by
  refine ⟨Nat.ne_of_gt ?_⟩; rw [heteroActiveTasks_def]
  let i₀ : Fin n_bar := ⟨0, by omega⟩
  have hi₀ : i₀ ∈ Finset.univ.filter (fun i : Fin n_bar ↦ i.val < k_bar) := by simp [i₀]; omega
  exact lt_of_lt_of_le (hc i₀) (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi₀)

/-- Starting virtual-task index `∑_{i < k} c i` assigned to heterogeneous worker `k : Fin n_bar`. -/
def heteroWorkerTaskOffset {n_bar : ℕ} (c : Fin n_bar → ℕ) (k : Fin n_bar) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n_bar ↦ i.val < k.val), c i

/-- Definitional expansion of `heteroWorkerTaskOffset`. -/
theorem heteroWorkerTaskOffset_def {n_bar : ℕ} (c : Fin n_bar → ℕ) (k : Fin n_bar) :
    heteroWorkerTaskOffset c k =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n_bar ↦ i.val < k.val), c i := by rfl

/-- Contiguous virtual-task interval `{m, ..., m + c k - 1}` in `Fin (heteroTotalTasks c)` assigned
to heterogeneous worker `k : Fin n_bar`. -/
def heteroWorkerTaskSet {n_bar : ℕ} (c : Fin n_bar → ℕ) (k : Fin n_bar) :
    Finset (Fin (heteroTotalTasks c)) :=
  Finset.univ.filter fun m ↦
    heteroWorkerTaskOffset c k ≤ m.val ∧ m.val < heteroWorkerTaskOffset c k + c k

/-- Definitional expansion of `heteroWorkerTaskSet`. -/
theorem heteroWorkerTaskSet_def {n_bar : ℕ} (c : Fin n_bar → ℕ) (k : Fin n_bar) :
    heteroWorkerTaskSet c k = Finset.univ.filter fun m ↦
      heteroWorkerTaskOffset c k ≤ m.val ∧ m.val < heteroWorkerTaskOffset c k + c k := by rfl

/-- Membership characterization for `heteroWorkerTaskSet c k`. -/
@[simp, grind =]
theorem mem_heteroWorkerTaskSet_iff {n_bar : ℕ} {c : Fin n_bar → ℕ} {k : Fin n_bar}
    {m : Fin (heteroTotalTasks c)} :
    m ∈ heteroWorkerTaskSet c k ↔
      heteroWorkerTaskOffset c k ≤ m.val ∧ m.val < heteroWorkerTaskOffset c k + c k := by
  simp [heteroWorkerTaskSet_def]

private lemma heteroWorkerTaskOffset_add_eq_sum_le {n_bar : ℕ} (c : Fin n_bar → ℕ)
    (k : Fin n_bar) :
    heteroWorkerTaskOffset c k + c k =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n_bar ↦ i.val ≤ k.val), c i := by
  rw [heteroWorkerTaskOffset_def]
  have hins : insert k (Finset.univ.filter (fun i : Fin n_bar ↦ i.val < k.val)) =
      Finset.univ.filter (fun i : Fin n_bar ↦ i.val ≤ k.val) := by
    ext i; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
    omega
  rw [← hins, Finset.sum_insert (by simp), add_comm]

private lemma heteroWorkerTaskOffset_add_le_total {n_bar : ℕ} (c : Fin n_bar → ℕ)
    (k : Fin n_bar) : heteroWorkerTaskOffset c k + c k ≤ heteroTotalTasks c := by
  rw [heteroWorkerTaskOffset_add_eq_sum_le, heteroTotalTasks_def]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- Heterogeneous worker `k` is assigned `c k` virtual tasks in `Fin (heteroTotalTasks c)`. -/
@[simp]
theorem card_heteroWorkerTaskSet {n_bar : ℕ} (c : Fin n_bar → ℕ) (k : Fin n_bar) :
    (heteroWorkerTaskSet c k).card = c k := by
  have hbound := heteroWorkerTaskOffset_add_le_total c k
  symm; rw [← Finset.card_range (c k)]
  refine Finset.card_bij
    (fun u hu ↦ ⟨heteroWorkerTaskOffset c k + u, by rw [Finset.mem_range] at hu; omega⟩)
    (fun u hu ↦ ?_) (fun u₁ _ u₂ _ h ↦ ?_) (fun m hm ↦ ?_)
  · rw [Finset.mem_range] at hu; rw [mem_heteroWorkerTaskSet_iff]; dsimp only; omega
  · have hval := congr_arg Fin.val h; dsimp only at hval; omega
  · rw [mem_heteroWorkerTaskSet_iff] at hm
    exact ⟨m.val - heteroWorkerTaskOffset c k, Finset.mem_range.mpr (by omega),
      Fin.ext (by dsimp only; omega)⟩

/-- Virtual-task intervals assigned to distinct heterogeneous workers are pairwise disjoint. -/
theorem pairwiseDisjoint_heteroWorkerTaskSet {n_bar : ℕ} (c : Fin n_bar → ℕ) :
    ((Finset.univ : Finset (Fin n_bar)) : Set (Fin n_bar)).PairwiseDisjoint
      (heteroWorkerTaskSet c) := by
  have key : ∀ {a b : Fin n_bar}, a < b →
      Disjoint (heteroWorkerTaskSet c a) (heteroWorkerTaskSet c b) := fun {a b} hab ↦ by
    have hle : heteroWorkerTaskOffset c a + c a ≤ heteroWorkerTaskOffset c b := by
      rw [heteroWorkerTaskOffset_add_eq_sum_le, heteroWorkerTaskOffset_def]
      exact Finset.sum_le_sum_of_subset fun i hi ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ i, lt_of_le_of_lt (Finset.mem_filter.mp hi).2 hab⟩
    exact Finset.disjoint_left.mpr fun m hma hmb ↦ by
      rw [mem_heteroWorkerTaskSet_iff] at hma hmb; omega
  intro j _ k _ hne
  rcases lt_trichotomy j k with hjk | rfl | hkj
  · exact key hjk
  · exact (hne rfl).elim
  · exact (key hkj).symm

/-- The virtual-task sets `heteroWorkerTaskSet c k` partition all `heteroTotalTasks c` tasks. -/
theorem biUnion_heteroWorkerTaskSet_eq_univ {n_bar : ℕ} (c : Fin n_bar → ℕ) :
    (Finset.univ : Finset (Fin n_bar)).biUnion (heteroWorkerTaskSet c) = Finset.univ := by
  refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
  rw [Finset.card_biUnion (pairwiseDisjoint_heteroWorkerTaskSet c)]
  simp [card_heteroWorkerTaskSet, heteroTotalTasks_def]

private def heteroTaskToFin {n_bar : ℕ} (c : Fin n_bar → ℕ)
    (p : (i : Fin n_bar) × Fin (c i)) : Fin (heteroTotalTasks c) :=
  ⟨heteroWorkerTaskOffset c p.1 + p.2.val,
    lt_of_lt_of_le (Nat.add_lt_add_left p.2.isLt _) (heteroWorkerTaskOffset_add_le_total c p.1)⟩

private lemma heteroTaskToFin_mem {n_bar : ℕ} (c : Fin n_bar → ℕ)
    (p : (i : Fin n_bar) × Fin (c i)) :
    heteroTaskToFin c p ∈ heteroWorkerTaskSet c p.1 := by
  rw [mem_heteroWorkerTaskSet_iff]; dsimp only [heteroTaskToFin]; have := p.2.isLt; omega

private lemma heteroTaskToFin_bijective {n_bar : ℕ} (c : Fin n_bar → ℕ) :
    Function.Bijective (heteroTaskToFin c) := by
  refine ⟨fun p₁ p₂ hp ↦ ?_, fun m ↦ ?_⟩
  · have hm₁ : heteroTaskToFin c p₁ ∈ heteroWorkerTaskSet c p₁.1 := heteroTaskToFin_mem c p₁
    have hm₂ : heteroTaskToFin c p₁ ∈ heteroWorkerTaskSet c p₂.1 :=
      hp ▸ heteroTaskToFin_mem c p₂
    have hi : p₁.1 = p₂.1 := by
      by_contra hne
      exact Finset.disjoint_left.mp
        (pairwiseDisjoint_heteroWorkerTaskSet c (Finset.mem_univ p₁.1) (Finset.mem_univ p₂.1) hne)
        hm₁ hm₂
    rcases p₁ with ⟨i₁, t₁⟩; rcases p₂ with ⟨i₂, t₂⟩; dsimp only at hi; subst hi
    have hval : heteroWorkerTaskOffset c i₁ + t₁.val = heteroWorkerTaskOffset c i₁ + t₂.val :=
      congr_arg Fin.val hp
    exact Sigma.ext rfl (heq_of_eq (Fin.ext (Nat.add_left_cancel hval)))
  · have hm : m ∈ (Finset.univ : Finset (Fin n_bar)).biUnion (heteroWorkerTaskSet c) := by
      rw [biUnion_heteroWorkerTaskSet_eq_univ]; exact Finset.mem_univ m
    obtain ⟨i, -, hmi⟩ := Finset.mem_biUnion.mp hm
    rw [mem_heteroWorkerTaskSet_iff] at hmi
    refine ⟨⟨i, ⟨m.val - heteroWorkerTaskOffset c i, by omega⟩⟩, Fin.ext ?_⟩
    dsimp only [heteroTaskToFin]; omega

/-- Canonical bijection between worker-indexed sequential tasks `(i : Fin n_bar) × Fin (c i)`
and flattened homogeneous tasks `Fin (heteroTotalTasks c)`. -/
noncomputable def heteroTaskIndex {n_bar : ℕ} (c : Fin n_bar → ℕ) :
    ((i : Fin n_bar) × Fin (c i)) ≃ Fin (heteroTotalTasks c) :=
  Equiv.ofBijective (heteroTaskToFin c) (heteroTaskToFin_bijective c)

/-- Underlying index formula
`(heteroTaskIndex c p).val = heteroWorkerTaskOffset c p.1 + p.2.val`. -/
@[simp, grind =]
theorem val_heteroTaskIndex {n_bar : ℕ} (c : Fin n_bar → ℕ)
    (p : (i : Fin n_bar) × Fin (c i)) :
    (heteroTaskIndex c p).val = heteroWorkerTaskOffset c p.1 + p.2.val := by
  simp [heteroTaskIndex, heteroTaskToFin]

/-- Every task `(i, t)` of worker `i` maps into `heteroWorkerTaskSet c i`. -/
theorem heteroTaskIndex_mem_heteroWorkerTaskSet {n_bar : ℕ} (c : Fin n_bar → ℕ)
    (p : (i : Fin n_bar) × Fin (c i)) :
    heteroTaskIndex c p ∈ heteroWorkerTaskSet c p.1 :=
  heteroTaskToFin_mem c p

/-- Characterization of `heteroWorkerTaskSet c i` as the image of worker `i`'s sequential tasks
under `heteroTaskIndex c`. -/
theorem mem_heteroWorkerTaskSet_iff_exists_heteroTaskIndex {n_bar : ℕ} {c : Fin n_bar → ℕ}
    {i : Fin n_bar} {m : Fin (heteroTotalTasks c)} :
    m ∈ heteroWorkerTaskSet c i ↔ ∃ t : Fin (c i), heteroTaskIndex c ⟨i, t⟩ = m := by
  constructor
  · intro hm; rw [mem_heteroWorkerTaskSet_iff] at hm
    exact ⟨⟨m.val - heteroWorkerTaskOffset c i, by omega⟩,
      Fin.ext (by simp [val_heteroTaskIndex]; omega)⟩
  · rintro ⟨t, rfl⟩; exact heteroTaskIndex_mem_heteroWorkerTaskSet c ⟨i, t⟩

/-- Proportional processing time `(c * α) / (c * β) = α / β`: a heterogeneous worker of relative
capacity/speed `c ≥ 1` receiving `c * α` columns at speed `c * β` finishes in the same time `μ =
α / β` as a weakest-type worker receiving `α` columns at speed `β`. -/
theorem heteroProcessingTime_eq {K : Type*} [Field K] {c : ℕ} (hcK : (c : K) ≠ 0)
    {α β : K} (hβ : β ≠ 0) :
    0 < c ∧ (c : K) * β ≠ 0 ∧ ((c : K) * α) / ((c : K) * β) = α / β :=
  ⟨Nat.pos_of_ne_zero fun h ↦ hcK (by simp [h]), mul_ne_zero hcK hβ, mul_div_mul_left α β hcK⟩

/-- Homogeneous specialization (`∀ i, c i = 1`): total tasks equal `n_bar`, active tasks equal
`min k_bar n_bar`, straggler tasks equal `n_bar - k_bar`, and each worker receives one task. -/
theorem homogeneous_specialization {n_bar : ℕ} (c : Fin n_bar → ℕ) (hc : ∀ i, c i = 1)
    (k_bar : ℕ) (k : Fin n_bar) :
    heteroTotalTasks c = n_bar ∧ heteroActiveTasks c k_bar = min k_bar n_bar ∧
      heteroStragglerTasks c k_bar = n_bar - k_bar ∧
      heteroWorkerTaskSet c k = {⟨k.val, by simp [heteroTotalTasks_def, hc]⟩} := by
  have htot : heteroTotalTasks c = n_bar := by simp [heteroTotalTasks_def, hc]
  have hact : heteroActiveTasks c k_bar = min k_bar n_bar := by
    rw [heteroActiveTasks_def]
    simp_rw [hc]; simp only [Finset.sum_const, smul_eq_mul, mul_one]
    rcases le_total k_bar n_bar with hk | hk
    · rw [min_eq_left hk]
      conv_rhs => rw [← Finset.card_range k_bar]
      refine Finset.card_bij (fun i _ ↦ i.val)
        (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun u hu ↦ ⟨⟨u, by rw [Finset.mem_range] at hu; omega⟩,
          by simp [Finset.mem_range.mp hu], rfl⟩)
    · rw [min_eq_right hk]
      have hall : Finset.univ.filter (fun i : Fin n_bar ↦ i.val < k_bar) = Finset.univ := by
        ext i; simp [lt_of_lt_of_le i.isLt hk]
      simp [hall]
  have hstr : heteroStragglerTasks c k_bar = n_bar - k_bar := by
    have hadd := heteroTotalTasks_eq_add c k_bar; omega
  have hset : heteroWorkerTaskSet c k = {⟨k.val, by simp [htot]⟩} := by
    have hoff : heteroWorkerTaskOffset c k = k.val := by
      rw [heteroWorkerTaskOffset_def]; simp_rw [hc]; simp only [Finset.sum_const, smul_eq_mul,
        mul_one]
      conv_rhs => rw [← Finset.card_range k.val]
      refine Finset.card_bij (fun i _ ↦ i.val)
        (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun u hu ↦ ⟨⟨u, by rw [Finset.mem_range] at hu; omega⟩, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact Finset.mem_range.mp hu, rfl⟩)
    ext m; rw [mem_heteroWorkerTaskSet_iff, hoff, hc k, Finset.mem_singleton, Fin.ext_iff]
    dsimp only; omega
  exact ⟨htot, hact, hstr, hset⟩

/-- Cutoff trade-off: raising the active cutoff `k_bar₁ ≤ k_bar₂` increases `heteroActiveTasks`
and decreases `heteroStragglerTasks` while keeping `heteroTotalTasks` fixed. -/
theorem heteroTasks_mono_cutoff {n_bar : ℕ} (c : Fin n_bar → ℕ) {k_bar₁ k_bar₂ : ℕ}
    (hle : k_bar₁ ≤ k_bar₂) :
    heteroActiveTasks c k_bar₁ ≤ heteroActiveTasks c k_bar₂ ∧
      heteroStragglerTasks c k_bar₂ ≤ heteroStragglerTasks c k_bar₁ := by
  have hact : heteroActiveTasks c k_bar₁ ≤ heteroActiveTasks c k_bar₂ := by
    rw [heteroActiveTasks_def, heteroActiveTasks_def]
    exact Finset.sum_le_sum_of_subset fun i hi ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ i, lt_of_lt_of_le (Finset.mem_filter.mp hi).2 hle⟩
  have hadd₁ := heteroTotalTasks_eq_add c k_bar₁
  have hadd₂ := heteroTotalTasks_eq_add c k_bar₂
  exact ⟨hact, by omega⟩

/-- Weaker-node straggler count advantage (Remark after Example 2): when weaker physical nodes
have smaller capacity `c i ≤ w₁` and stronger nodes have capacity `w₂ ≤ c j` with `0 < w₁ ≤ w₂`,
any `F` of weaker nodes with `F.card * w₁ ≤ s` stays within the straggler budget `s`, and if
`F` exceeds `G` in node count when `s < G.card * w₂`, more weaker nodes can straggle. -/
theorem weaker_straggler_count_advantage {n_bar s w₁ w₂ : ℕ} (c : Fin n_bar → ℕ)
    {F G : Finset (Fin n_bar)} (hF : ∀ i ∈ F, c i ≤ w₁) (hG : ∀ j ∈ G, w₂ ≤ c j)
    (hFw : F.card * w₁ ≤ s) (hGs : ∑ j ∈ G, c j ≤ s) (hw : 0 < w₁) (hw_le : w₁ ≤ w₂) :
    ∑ i ∈ F, c i ≤ s ∧ G.card * w₁ ≤ s ∧ G.card ≤ s / w₁ ∧ s / w₂ ≤ s / w₁ := by
  have hsumF : ∑ i ∈ F, c i ≤ F.card * w₁ := by
    simpa [smul_eq_mul] using Finset.sum_le_card_nsmul F c w₁ hF
  have hsumG : G.card * w₂ ≤ ∑ j ∈ G, c j := by
    simpa [smul_eq_mul] using Finset.card_nsmul_le_sum G c w₂ hG
  have hGw1 : G.card * w₁ ≤ s := (Nat.mul_le_mul_left G.card hw_le).trans (hsumG.trans hGs)
  exact ⟨hsumF.trans hFw, hGw1, (Nat.le_div_iff_mul_le hw).mpr hGw1,
    Nat.div_le_div_left hw_le hw⟩

/-! ### Physical Stragglers & Sequential Partial-Computation Helpers -/

private lemma card_biUnion_heteroWorkerTaskSet {n_bar : ℕ} (c : Fin n_bar → ℕ)
    (F : Finset (Fin n_bar)) :
    (F.biUnion (heteroWorkerTaskSet c)).card = ∑ i ∈ F, c i := by
  rw [Finset.card_biUnion ((pairwiseDisjoint_heteroWorkerTaskSet c).subset (Finset.subset_univ _))]
  exact Finset.sum_congr rfl fun i _ ↦ card_heteroWorkerTaskSet c i

private lemma exists_prefix_profile_le_sum_eq :
    ∀ {n_bar : ℕ} (b : Fin n_bar → ℕ) {q : ℕ}, q ≤ ∑ i : Fin n_bar, b i →
      ∃ r' : Fin n_bar → ℕ, (∀ i, r' i ≤ b i) ∧ ∑ i : Fin n_bar, r' i = q
  | 0, _, q, hq => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.le_zero] at hq
    subst hq; exact ⟨Fin.elim0, fun i ↦ i.elim0, by simp⟩
  | n + 1, b, q, hq => by
    rw [Fin.sum_univ_succ] at hq
    by_cases h0 : q ≤ b 0
    · exact ⟨Fin.cons q (fun _ ↦ 0), Fin.cases h0 (fun _ ↦ Nat.zero_le _), by simp⟩
    · obtain ⟨r', hr'le, hr'sum⟩ :=
        exists_prefix_profile_le_sum_eq (fun j : Fin n ↦ b j.succ)
          (by omega : q - b 0 ≤ ∑ j : Fin n, b j.succ)
      refine ⟨Fin.cons (b 0) r', Fin.cases le_rfl hr'le, ?_⟩
      rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ, hr'sum]; omega

/-- Given physical stragglers `F` whose combined task capacity is at most `s`, there exists an
embedding `Fin k_A ↪ Fin (k_A + s)` avoiding all virtual tasks assigned to nodes in `F`. -/
theorem exists_surviving_embedding_of_physical_stragglers {n_bar : ℕ} (c : Fin n_bar → ℕ)
    (k_bar k_A s : ℕ) (h_active : heteroActiveTasks c k_bar = k_A)
    (h_str : heteroStragglerTasks c k_bar = s) (F : Finset (Fin n_bar))
    (hF : ∑ i ∈ F, c i ≤ s) :
    ∃ e : Fin k_A ↪ Fin (k_A + s),
      ∀ a : Fin k_A, e a ∉ (F.biUnion (heteroWorkerTaskSet c)).map
        (finCongr (by rw [← heteroTotalTasks_eq_add c k_bar, h_active, h_str])).toEmbedding := by
  have htot : heteroTotalTasks c = k_A + s := by
    rw [← heteroTotalTasks_eq_add c k_bar, h_active, h_str]
  let castE : Fin (heteroTotalTasks c) ≃ Fin (k_A + s) := finCongr htot
  let bad : Finset (Fin (k_A + s)) := (F.biUnion (heteroWorkerTaskSet c)).map castE.toEmbedding
  have hbad : bad.card ≤ s := by
    dsimp only [bad]; rw [Finset.card_map, card_biUnion_heteroWorkerTaskSet]; exact hF
  have hgood : k_A ≤ (Finset.univ \ bad).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hgood
  obtain ⟨emb, hemb⟩ := Function.Embedding.exists_of_card_eq_finset
    (α := Fin k_A) (by simpa using hS_card.symm)
  refine ⟨emb, fun a ha ↦ ?_⟩
  have hmem : emb a ∈ S := by
    rw [← hemb]; exact Finset.mem_map_of_mem emb (Finset.mem_univ a)
  exact (Finset.mem_sdiff.mp (hS_sub hmem)).2 ha

/-- Given a partial-computation profile `r` completing at least `k_A` sequential tasks across all
heterogeneous workers, there exist a `k_A`-element prefix-closed subset `S ⊆ sequentialTaskSet c r`
and an embedding `Fin k_A ↪ Fin (k_A + s)` enumerating `S`. -/
theorem exists_surviving_embedding_of_sequential {n_bar : ℕ} (c : Fin n_bar → ℕ)
    (k_bar k_A s : ℕ) (h_active : heteroActiveTasks c k_bar = k_A)
    (h_str : heteroStragglerTasks c k_bar = s) (r : Fin n_bar → ℕ)
    (hr : k_A ≤ ∑ i : Fin n_bar, min (r i) (c i)) :
    ∃ (S : Finset ((i : Fin n_bar) × Fin (c i))) (e : Fin k_A ↪ Fin (k_A + s)),
      IsPrefixTaskSubset c S ∧ S ⊆ sequentialTaskSet c r ∧ S.card = k_A ∧
        Finset.univ.map e = (S.map (heteroTaskIndex c).toEmbedding).map
          (finCongr (by rw [← heteroTotalTasks_eq_add c k_bar, h_active, h_str])).toEmbedding := by
  have htot : heteroTotalTasks c = k_A + s := by
    rw [← heteroTotalTasks_eq_add c k_bar, h_active, h_str]
  obtain ⟨r', hr'le, hr'sum⟩ := exists_prefix_profile_le_sum_eq (fun i ↦ min (r i) (c i)) hr
  let S := sequentialTaskSet c r'
  have hS_pref : IsPrefixTaskSubset c S := isPrefixTaskSubset_sequentialTaskSet c r'
  have hS_sub : S ⊆ sequentialTaskSet c r := fun p hp ↦ by
    rw [mem_sequentialTaskSet_iff] at hp ⊢
    exact lt_of_lt_of_le hp ((hr'le p.1).trans (min_le_left _ _))
  have hS_card : S.card = k_A := by
    rw [card_sequentialTaskSet_of_le (fun i ↦ (hr'le i).trans (min_le_right _ _)), hr'sum]
  let castE : Fin (heteroTotalTasks c) ≃ Fin (k_A + s) := finCongr htot
  let T : Finset (Fin (k_A + s)) :=
    (S.map (heteroTaskIndex c).toEmbedding).map castE.toEmbedding
  have hT_card : Fintype.card (Fin k_A) = T.card := by simpa [T] using hS_card.symm
  obtain ⟨e, he⟩ := Function.Embedding.exists_of_card_eq_finset hT_card
  exact ⟨S, e, hS_pref, hS_sub, hS_card, he⟩

/-! ### Section III-B: Corollary 1 Resilience and `Q / Δ = 1` -/

/-- Universal single-matrix resilience over an infinite field `K` for the heterogeneous task
reduction: setting `k_A = heteroActiveTasks c k_bar` and
`s = heteroStragglerTasks c k_bar`, we have `heteroTotalTasks c = k_A + s`, and there exists a
low-weight cyclic matrix `R_mat` with exact support `matVecWorkerSupport k_A s` guaranteeing
recovery of all `(A q)^T x` and full `(assembleBlockCols A)^T x` from any `k_A` surviving tasks,
from any non-straggling worker subset avoiding physical stragglers `F` of total weight `≤ s`, and
from any sequential partial-computation prefix `r` completing `≥ k_A` tasks, with both worst-case
and sequential recovery threshold `k_A`. -/
theorem cor_matvec_hetero_resilience (K : Type*) [Field K] [Infinite K] {n_bar : ℕ}
    (c : Fin n_bar → ℕ) (k_bar : ℕ) [NeZero (heteroActiveTasks c k_bar)] :
    let k_A := heteroActiveTasks c k_bar
    let s := heteroStragglerTasks c k_bar
    let idx := ((heteroTaskIndex c).trans
      (finCongr (heteroTotalTasks_eq_add c k_bar).symm))
    heteroTotalTasks c = k_A + s ∧
      ∃ R_mat : Matrix (Fin (k_A + s)) (Fin k_A) K,
        (∀ i q, R_mat i q ≠ 0 ↔ q ∈ matVecWorkerSupport k_A s i) ∧
        (∀ e : Fin k_A ↪ Fin (k_A + s),
          IsUnit ((matVecSystemMatrix k_A s R_mat).submatrix e id).det ∧
          (∀ {t r_A : ℕ} (A : Fin k_A → Matrix (Fin t) (Fin r_A) K) (x : Fin t → K)
            (q : Fin k_A), decodeMatVecBlock (matVecSystemMatrix k_A s R_mat) e
              (fun a ↦ workerMatVecOutput A x R_mat (e a)) q = (A q).transpose.mulVec x) ∧
          (∀ {t r_A : ℕ} (A : Fin k_A → Matrix (Fin t) (Fin r_A) K) (x : Fin t → K),
            (fun p : Fin k_A × Fin r_A ↦ decodeMatVecBlock (matVecSystemMatrix k_A s R_mat) e
              (fun a ↦ workerMatVecOutput A x R_mat (e a)) p.1 p.2) =
              (assembleBlockCols A).transpose.mulVec x)) ∧
        (∀ F : Finset (Fin n_bar), ∑ i ∈ F, c i ≤ s →
          ∃ e : Fin k_A ↪ Fin (k_A + s),
            (∀ a : Fin k_A, e a ∉ (F.biUnion (heteroWorkerTaskSet c)).map
              (finCongr (heteroTotalTasks_eq_add c k_bar).symm).toEmbedding) ∧
            ∀ {t r_A : ℕ} (A : Fin k_A → Matrix (Fin t) (Fin r_A) K) (x : Fin t → K),
              (fun p : Fin k_A × Fin r_A ↦ decodeMatVecBlock (matVecSystemMatrix k_A s R_mat) e
                (fun a ↦ workerMatVecOutput A x R_mat (e a)) p.1 p.2) =
                (assembleBlockCols A).transpose.mulVec x) ∧
        (∀ r : Fin n_bar → ℕ, k_A ≤ ∑ i : Fin n_bar, min (r i) (c i) →
          ∃ e : Fin k_A ↪ Fin (k_A + s),
            Finset.univ.map e ⊆ ((sequentialTaskSet c r).map idx.toEmbedding) ∧
            ∀ {t r_A : ℕ} (A : Fin k_A → Matrix (Fin t) (Fin r_A) K) (x : Fin t → K),
              (fun p : Fin k_A × Fin r_A ↦ decodeMatVecBlock (matVecSystemMatrix k_A s R_mat) e
                (fun a ↦ workerMatVecOutput A x R_mat (e a)) p.1 p.2) =
                (assembleBlockCols A).transpose.mulVec x) ∧
        IsLeast {q : ℕ | GuaranteesTaskRecovery (matVecSystemMatrix k_A s R_mat) q} k_A ∧
        IsLeast {q : ℕ | GuaranteesSequentialTaskRecovery c
          ((matVecSystemMatrix k_A s R_mat).submatrix idx id) q} k_A := by
  dsimp only
  set k_A := heteroActiveTasks c k_bar
  set s := heteroStragglerTasks c k_bar
  set idx := ((heteroTaskIndex c).trans (finCongr (heteroTotalTasks_eq_add c k_bar).symm))
  obtain ⟨R_mat, hsupp, hall, hleast⟩ := thm_matvec_exists_universal_encoding K k_A s
  have hseq : IsLeast {q : ℕ | GuaranteesSequentialTaskRecovery c
      ((matVecSystemMatrix k_A s R_mat).submatrix idx id) q} k_A := by
    simpa only [Fintype.card_fin] using
      isLeast_guaranteesSequentialTaskRecovery idx
        (by rw [Fintype.card_fin]; exact Nat.le_add_right _ _) (fun e ↦ (hall e).1)
  refine ⟨(heteroTotalTasks_eq_add c k_bar).symm, R_mat, hsupp, hall, ?_, ?_, hleast, hseq⟩
  · intro F hF
    obtain ⟨e, he⟩ := exists_surviving_embedding_of_physical_stragglers c k_bar k_A s rfl rfl F hF
    exact ⟨e, he, fun A x ↦ (hall e).2.2 A x⟩
  · intro r hr
    obtain ⟨S, e, -, hS_sub, -, he_map⟩ :=
      exists_surviving_embedding_of_sequential c k_bar k_A s rfl rfl r hr
    have hsub : Finset.univ.map e ⊆ (sequentialTaskSet c r).map idx.toEmbedding := by
      intro x hx
      rw [he_map, Finset.mem_map] at hx
      rcases hx with ⟨y, hy, rfl⟩
      rw [Finset.mem_map] at hy
      rcases hy with ⟨p, hp, rfl⟩
      exact Finset.mem_map.mpr ⟨p, hS_sub hp, Fin.ext rfl⟩
    exact ⟨e, hsub, fun A x ↦ (hall e).2.2 A x⟩

/-- Almost-sure simultaneous task-straggler resilience over `ℝ` for the heterogeneous task
reduction under independent atomless probability distributions on the encoding coefficients. -/
theorem cor_matvec_hetero_ae_resilience {n_bar : ℕ} (c : Fin n_bar → ℕ) (k_bar : ℕ)
    [NeZero (heteroActiveTasks c k_bar)]
    (μ : Fin (heteroActiveTasks c k_bar + heteroStragglerTasks c k_bar) ×
      Fin (heteroActiveTasks c k_bar) → MeasureTheory.Measure ℝ)
    [∀ p, MeasureTheory.IsProbabilityMeasure (μ p)]
    [∀ p, MeasureTheory.NullSingletonClass (μ p)] :
    let k_A := heteroActiveTasks c k_bar
    let s := heteroStragglerTasks c k_bar
    let idx := ((heteroTaskIndex c).trans (finCongr (heteroTotalTasks_eq_add c k_bar).symm))
    heteroTotalTasks c = k_A + s ∧
      ∀ᵐ r ∂(MeasureTheory.Measure.pi μ),
        let R_mat := Matrix.of fun i q ↦ r (i, q)
        let M := matVecSystemMatrix k_A s R_mat
        (∀ e : Fin k_A ↪ Fin (k_A + s),
          IsUnit (M.submatrix e id).det ∧
          (∀ {t r_A : ℕ} (A : Fin k_A → Matrix (Fin t) (Fin r_A) ℝ) (x : Fin t → ℝ)
            (q : Fin k_A), decodeMatVecBlock M e (fun a ↦ workerMatVecOutput A x R_mat (e a)) q =
              (A q).transpose.mulVec x) ∧
          (∀ {t r_A : ℕ} (A : Fin k_A → Matrix (Fin t) (Fin r_A) ℝ) (x : Fin t → ℝ),
            (fun p : Fin k_A × Fin r_A ↦ decodeMatVecBlock M e
              (fun a ↦ workerMatVecOutput A x R_mat (e a)) p.1 p.2) =
              (assembleBlockCols A).transpose.mulVec x)) ∧
        IsLeast {q : ℕ | GuaranteesTaskRecovery M q} k_A ∧
        IsLeast {q : ℕ | GuaranteesSequentialTaskRecovery c (M.submatrix idx id) q} k_A ∧
        (∀ i q, M i q ≠ 0 ↔ q ∈ matVecWorkerSupport k_A s i) := by
  dsimp only
  refine ⟨(heteroTotalTasks_eq_add c k_bar).symm, ?_⟩
  filter_upwards [thm_matvec_ae_straggler_resilience
    (heteroActiveTasks c k_bar) (heteroStragglerTasks c k_bar) μ] with r hr
  dsimp only at hr ⊢
  have hseq : IsLeast {q : ℕ | GuaranteesSequentialTaskRecovery c
      ((matVecSystemMatrix (heteroActiveTasks c k_bar) (heteroStragglerTasks c k_bar)
        (Matrix.of fun i q ↦ r (i, q))).submatrix
          ((heteroTaskIndex c).trans (finCongr (heteroTotalTasks_eq_add c k_bar).symm)) id) q}
      (heteroActiveTasks c k_bar) := by
    simpa only [Fintype.card_fin] using isLeast_guaranteesSequentialTaskRecovery
      ((heteroTaskIndex c).trans (finCongr (heteroTotalTasks_eq_add c k_bar).symm))
      (by rw [Fintype.card_fin]; exact Nat.le_add_right _ _) (fun e ↦ (hr.1 e).1)
  exact ⟨hr.1, hr.2.1, hseq, hr.2.2⟩

/-- Almost-sure heterogeneous matrix-vector resilience under i.i.d. uniform `[0, 1]` draws on the
encoding coefficients, jointly with all entries lying in `[0, 1]`. -/
theorem cor_matvec_hetero_ae_resilience_unitInterval {n_bar : ℕ} (c : Fin n_bar → ℕ) (k_bar : ℕ)
    [NeZero (heteroActiveTasks c k_bar)] :
    let k_A := heteroActiveTasks c k_bar
    let s := heteroStragglerTasks c k_bar
    ∀ᵐ r ∂(Measure.pi fun _ : Fin (k_A + s) × Fin k_A ↦ ProbabilityTheory.unitUniformMeasure),
      let R_mat := Matrix.of fun i q ↦ r (i, q)
      let M := matVecSystemMatrix k_A s R_mat
      (∀ p, r p ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ e : Fin k_A ↪ Fin (k_A + s), IsUnit (M.submatrix e id).det) ∧
      IsLeast {q : ℕ | GuaranteesTaskRecovery M q} k_A ∧
      (∀ i q, M i q ≠ 0 ↔ q ∈ matVecWorkerSupport k_A s i) := by
  dsimp only
  filter_upwards [thm_matvec_ae_straggler_resilience_unitInterval
    (heteroActiveTasks c k_bar) (heteroStragglerTasks c k_bar)] with r hr
  exact ⟨hr.1, fun e ↦ (hr.2.1 e).1, hr.2.2.1, hr.2.2.2⟩

/-- Explicit `[0, 1]` witness extracted from `cor_matvec_hetero_ae_resilience_unitInterval`,
showing joint non-vacuity of the heterogeneous probabilistic resilience hypotheses. -/
theorem cor_matvec_hetero_unitInterval_witness {n_bar : ℕ} (c : Fin n_bar → ℕ) (k_bar : ℕ)
    [NeZero (heteroActiveTasks c k_bar)] :
    let k_A := heteroActiveTasks c k_bar
    let s := heteroStragglerTasks c k_bar
    ∃ r : Fin (k_A + s) × Fin k_A → ℝ,
      let M := matVecSystemMatrix k_A s (Matrix.of fun i q ↦ r (i, q))
      (∀ p, r p ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ e : Fin k_A ↪ Fin (k_A + s), IsUnit (M.submatrix e id).det) ∧
      IsLeast {q : ℕ | GuaranteesTaskRecovery M q} k_A ∧
      (∀ i q, M i q ≠ 0 ↔ q ∈ matVecWorkerSupport k_A s i) :=
  (cor_matvec_hetero_ae_resilience_unitInterval c k_bar).exists

/-- Optimal arbitrary-order and sequential-order partial-computation ratios `Q / Δ = 1` and
`Q_seq / Δ = 1` over any infinite field `K` for the heterogeneous matrix-vector task system
(`Δ = heteroActiveTasks c k_bar`). -/
theorem cor_matvec_hetero_q_div_delta (K : Type*) [Field K] [Infinite K] {n_bar : ℕ}
    (c : Fin n_bar → ℕ) (k_bar : ℕ) [NeZero (heteroActiveTasks c k_bar)] :
    let k_A := heteroActiveTasks c k_bar
    let s := heteroStragglerTasks c k_bar
    let idx := ((heteroTaskIndex c).trans (finCongr (heteroTotalTasks_eq_add c k_bar).symm))
    ∃ R_mat : Matrix (Fin (k_A + s)) (Fin k_A) K,
      (∀ i q, R_mat i q ≠ 0 ↔ q ∈ matVecWorkerSupport k_A s i) ∧
      IsLeast {q : ℕ | GuaranteesTaskRecovery (matVecSystemMatrix k_A s R_mat) q} k_A ∧
      (∀ Q : ℕ, IsLeast {q : ℕ | GuaranteesTaskRecovery (matVecSystemMatrix k_A s R_mat) q} Q →
        partialComputationRatio Q (heteroActiveTasks c k_bar) = 1) ∧
      IsLeast {q : ℕ | GuaranteesSequentialTaskRecovery c
        ((matVecSystemMatrix k_A s R_mat).submatrix idx id) q} k_A ∧
      ∀ Q_seq : ℕ, IsLeast {q : ℕ | GuaranteesSequentialTaskRecovery c
          ((matVecSystemMatrix k_A s R_mat).submatrix idx id) q} Q_seq →
        partialComputationRatio Q_seq (heteroActiveTasks c k_bar) = 1 := by
  dsimp only
  have hres := cor_matvec_hetero_resilience K c k_bar
  dsimp only at hres
  obtain ⟨-, R_mat, hsupp, hall, -, -, hLeast, hSeq⟩ := hres
  refine ⟨R_mat, hsupp, hLeast, fun Q hQ ↦ ?_, hSeq, fun Q_seq hQ_seq ↦ ?_⟩
  · exact partialComputationRatio_eq_one (NeZero.pos _)
      (le_antisymm (hQ.2 hLeast.1) (hLeast.2 hQ.1))
  · simpa only [Fintype.card_fin] using partialComputationRatio_eq_one_of_isLeast_sequential
      ((heteroTaskIndex c).trans (finCongr (heteroTotalTasks_eq_add c k_bar).symm))
      hQ_seq (fun e ↦ (hall e).1) (by rw [Fintype.card_fin]; exact Nat.le_add_right _ _)

/-- Almost-sure optimal arbitrary-order and sequential-order partial-computation ratios
`Q / Δ = 1` and `Q_seq / Δ = 1` over `ℝ` for the heterogeneous matrix-vector task system. -/
theorem cor_matvec_hetero_ae_q_div_delta {n_bar : ℕ} (c : Fin n_bar → ℕ) (k_bar : ℕ)
    [NeZero (heteroActiveTasks c k_bar)]
    (μ : Fin (heteroActiveTasks c k_bar + heteroStragglerTasks c k_bar) ×
      Fin (heteroActiveTasks c k_bar) → MeasureTheory.Measure ℝ)
    [∀ p, MeasureTheory.IsProbabilityMeasure (μ p)]
    [∀ p, MeasureTheory.NullSingletonClass (μ p)] :
    let k_A := heteroActiveTasks c k_bar
    let s := heteroStragglerTasks c k_bar
    let idx := ((heteroTaskIndex c).trans (finCongr (heteroTotalTasks_eq_add c k_bar).symm))
    ∀ᵐ r ∂(MeasureTheory.Measure.pi μ),
      let M := matVecSystemMatrix k_A s (Matrix.of fun i q ↦ r (i, q))
      IsLeast {q : ℕ | GuaranteesTaskRecovery M q} k_A ∧
      (∀ Q : ℕ, IsLeast {q : ℕ | GuaranteesTaskRecovery M q} Q →
        partialComputationRatio Q (heteroActiveTasks c k_bar) = 1) ∧
      IsLeast {q : ℕ | GuaranteesSequentialTaskRecovery c (M.submatrix idx id) q} k_A ∧
      ∀ Q_seq : ℕ, IsLeast {q : ℕ | GuaranteesSequentialTaskRecovery c (M.submatrix idx id) q}
          Q_seq →
        partialComputationRatio Q_seq (heteroActiveTasks c k_bar) = 1 := by
  dsimp only
  have hae := (cor_matvec_hetero_ae_resilience c k_bar μ).2
  filter_upwards [hae] with r hr
  dsimp only at hr ⊢
  refine ⟨hr.2.1, fun Q hQ ↦ ?_, hr.2.2.1, fun Q_seq hQ_seq ↦ ?_⟩
  · exact partialComputationRatio_eq_one (NeZero.pos _)
      (le_antisymm (hQ.2 hr.2.1.1) (hr.2.1.2 hQ.1))
  · simpa only [Fintype.card_fin] using partialComputationRatio_eq_one_of_isLeast_sequential
      ((heteroTaskIndex c).trans (finCongr (heteroTotalTasks_eq_add c k_bar).symm))
      hQ_seq (fun e ↦ (hr.1 e).1) (by rw [Fintype.card_fin]; exact Nat.le_add_right _ _)

/-! ### Section III-B: Example 2 and Figure 2 -/

/-- Concrete capacity profile `![2, 2, 1, 1, 1, 1, 1]` for a `7`-worker heterogeneous system. -/
def example2Capacities : Fin 7 → ℕ := ![2, 2, 1, 1, 1, 1, 1]

/-- Definitional expansion of `example2Capacities`. -/
theorem example2Capacities_def : example2Capacities = ![2, 2, 1, 1, 1, 1, 1] := by rfl

local instance instNeZeroHeteroTotalTasksExample2 : NeZero (heteroTotalTasks example2Capacities) :=
  ⟨by decide⟩

/-- Task-to-support check for all `9` virtual tasks of `example2Capacities` (`n = 9, k_A = 7,
s = 2, ω_A = 3`) matching Figure 2. -/
theorem example2_hetero_supports :
    heteroWorkerTaskSet example2Capacities 0 = {0, 1} ∧
      heteroWorkerTaskSet example2Capacities 1 = {2, 3} ∧
      heteroWorkerTaskSet example2Capacities 2 = {4} ∧
      heteroWorkerTaskSet example2Capacities 3 = {5} ∧
      heteroWorkerTaskSet example2Capacities 4 = {6} ∧
      heteroWorkerTaskSet example2Capacities 5 = {7} ∧
      heteroWorkerTaskSet example2Capacities 6 = {8} ∧
      matVecWorkerSupport 7 2 0 = {0, 1, 2} ∧ matVecWorkerSupport 7 2 1 = {1, 2, 3} ∧
      matVecWorkerSupport 7 2 2 = {2, 3, 4} ∧ matVecWorkerSupport 7 2 3 = {3, 4, 5} ∧
      matVecWorkerSupport 7 2 4 = {4, 5, 6} ∧ matVecWorkerSupport 7 2 5 = {5, 6, 0} ∧
      matVecWorkerSupport 7 2 6 = {6, 0, 1} ∧ matVecWorkerSupport 7 2 7 = {0, 1, 2} ∧
      matVecWorkerSupport 7 2 8 = {1, 2, 3} := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [matVecWorkerSupport_def, matVecWeight_def, cyclicWindow_def]; decide)

/-- Concrete verification of Example 2 and Figure 2: `9` total tasks,
`7` active tasks, `2` straggler tasks, weight `3`, universal encoding with exact support,
resilience to two type-0 nodes `{W_3, W_6}` or one type-1 node `{W_1}`, sequential partial
computation recovery `r = ![1, 2, 1, 1, 1, 1, 0]` (`W_6` fails, `W_0` completes `1` of `2` tasks,
`Q_seq / Δ = 1`), and exact `(assembleBlockCols A)^T x` recovery on `{0, 2, 3, 4, 5, 6, 7}`. -/
theorem example2_hetero_n7 :
    let e₇ : Fin 7 ↪ Fin (7 + 2) := ⟨![0, 2, 3, 4, 5, 6, 7], by decide⟩
    let r_part : Fin 7 → ℕ := ![1, 2, 1, 1, 1, 1, 0]
    heteroTotalTasks example2Capacities = 9 ∧
      heteroActiveTasks example2Capacities 5 = 7 ∧
      heteroStragglerTasks example2Capacities 5 = 2 ∧
      matVecWeight 2 7 = 3 ∧
      IsPrefixTaskSubset example2Capacities (sequentialTaskSet example2Capacities r_part) ∧
      (sequentialTaskSet example2Capacities r_part).card = 7 ∧
      Finset.univ.map e₇ = ({0, 2, 3, 4, 5, 6, 7} : Finset (Fin (7 + 2))) ∧
      (∃ σ : Equiv.Perm (Fin 7), ∀ a : Fin 7, σ a ∈ matVecWorkerSupport 7 2 (e₇ a)) ∧
      ∃ R_mat : Matrix (Fin (7 + 2)) (Fin 7) ℝ,
        (∀ i q, R_mat i q ≠ 0 ↔ q ∈ matVecWorkerSupport 7 2 i) ∧
        IsUnit ((matVecSystemMatrix 7 2 R_mat).submatrix e₇ id).det ∧
        (∀ {t r_A : ℕ} (A : Fin 7 → Matrix (Fin t) (Fin r_A) ℝ) (x : Fin t → ℝ),
          (fun p : Fin 7 × Fin r_A ↦ decodeMatVecBlock (matVecSystemMatrix 7 2 R_mat) e₇
            (fun a ↦ workerMatVecOutput A x R_mat (e₇ a)) p.1 p.2) =
            (assembleBlockCols A).transpose.mulVec x) ∧
        (∀ F : Finset (Fin 7), (F = ({3, 6} : Finset (Fin 7)) ∨ F = ({1} : Finset (Fin 7))) →
          ∑ i ∈ F, example2Capacities i ≤ 2) := by
  dsimp only
  let e₇ : Fin 7 ↪ Fin (7 + 2) := ⟨![0, 2, 3, 4, 5, 6, 7], by decide⟩
  let r_part : Fin 7 → ℕ := ![1, 2, 1, 1, 1, 1, 0]
  have hw3 : matVecWeight 2 7 = 3 := by rw [matVecWeight_def]; decide
  obtain ⟨R_mat, hsupp, hall, -⟩ := thm_matvec_exists_universal_encoding ℝ 7 2
  refine ⟨by decide, by decide, by decide, hw3,
    isPrefixTaskSubset_sequentialTaskSet example2Capacities r_part, ?_, by decide,
    exists_matvec_matching e₇, ⟨R_mat, hsupp, (hall e₇).1, fun A x ↦ (hall e₇).2.2 A x, ?_⟩⟩
  · rw [card_sequentialTaskSet]; decide
  · rintro F (rfl | rfl) <;> decide

end Papers.arxiv_2301_12685
