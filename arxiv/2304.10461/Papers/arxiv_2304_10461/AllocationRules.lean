module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Polina Alexeenko, Vasileios Charisopoulos,
   "Reducing Aggregate Electric Vehicle Battery Capacity through Sharing", arXiv:2304.10461
   (v2), https://arxiv.org/abs/2304.10461. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Sort
public import Papers.arxiv_2304_10461.Defs

/-!
# Shared Battery Allocation Rules

Formalization of the shared electric vehicle battery allocation rules studied in the paper:
proportional allocation, first-come first-served (`FCFS`) allocation, utilitarian allocation, and
equal allocation.

## Main declarations

- `proportionalRule`, `proportionalRule_nonneg`, `sum_proportionalRule_le`,
  `isValidAllocation_proportionalRule`, `isShortfallMinimizing_proportionalRule`,
  `measurable_proportionalRule`: proportional allocation rule, its validity, its
  shortfall-minimizing property, and measurability.
- `fcfsRule`, `isValidAllocation_fcfsRule`, `isShortfallMinimizing_fcfsRule`,
  `measurable_fcfsRule`: rank-ordered FCFS allocation rule, its validity, its shortfall-minimizing
  property, and measurability.
- `fcfsLiteralRule`, `not_isValidAllocation_fcfsLiteralRule`: literal source summation upper limit
  `\sum_{j=1}^{\pi(i)} (\xi_j - x_j)_+` and counterexample showing it violates the shared budget
  bound when `\pi` is not the identity permutation.
- `utilitarianRule`, `isValidAllocation_utilitarianRule`, `isShortfallMinimizing_utilitarianRule`,
  `utilitarianRule_sort_monotone`, `not_exists_perm_iff_shortfall_le_of_tie`,
  `utilitarianRule_maximizes_satisfied`, `measurable_utilitarianRule`: sorting-based utilitarian
  allocation rule, its validity, its shortfall-minimizing property, sorted-order monotonicity,
  tie-breaking impossibility for biconditional permutations, optimality for the number of satisfied
  drivers, and measurability.
- `utilitarianLiteralRule`, `isValidAllocation_utilitarianLiteralRule`,
  `isShortfallMinimizing_utilitarianLiteralRule`, `not_maximizes_satisfied_utilitarianLiteralRule`:
  literal source summation upper limit `\sum_{j=1}^{\pi^\star(i)} (\xi_j - x_j)_+`, proofs that
  it remains valid and shortfall-minimizing, and counterexample showing it fails satisfaction-count
  optimality.
- `equalRule`, `equalRule_nonneg`, `sum_equalRule_le`, `isValidAllocation_equalRule`,
  `not_isShortfallMinimizing_equalRule`, `isShortfallMinimizing_equalRule_of_card_le_one`,
  `isShortfallMinimizing_equalRule_iff`: equal allocation rule, its validity on nonempty driver
  sets, and full characterization showing it is shortfall-minimizing iff `Fintype.card ι ≤ 1`.

## Source correspondence

- `results.tex:36-39` (Footnote 2, equal allocation counterexample)
- `study_results.tex:7-16` (proportional allocation)
- `study_results.tex:17-33` (first-come first-served allocation)
- `study_results.tex:34-50` (utilitarian allocation)

## Formalization notes

- In `study_results.tex:26` and `study_results.tex:41`, the FCFS and
  utilitarian threshold conditions are printed with summation upper limit
  `\sum_{j=1}^{\pi(i)} (\xi_j - x_j)_+` (summing over driver indices `j ≤ π(i)`) rather than
  summing over drivers `k` with sorted rank `π(k) ≤ π(i)`; see
  `not_isValidAllocation_fcfsLiteralRule` and `not_maximizes_satisfied_utilitarianLiteralRule`.
- At `study_results.tex:47-49`, the utilitarian sorting relation is
  printed as a biconditional `\pi^\star(i) \le \pi^\star(j) \Leftrightarrow (\xi_i - x_i)_+ \le
  (\xi_j - x_j)_+`, which cannot hold for a permutation when two distinct drivers have equal
  shortfall (`not_exists_perm_iff_shortfall_le_of_tie`); the formalization uses the nondecreasing
  permutation `Tuple.sort` (`utilitarianRule_sort_monotone`), breaking ties by driver index.
- See `Papers/arxiv_2304_10461/README.md` (`## Formalization Notes`).
-/

namespace Papers.arxiv_2304_10461

public section

/-! ### Proportional allocation -/

/-- Proportional shared battery allocation rule: each driver receives a fraction of `s`
proportional to their energy shortfall `(ξ i - x i)_+` relative to the aggregate shortfall. -/
noncomputable def proportionalRule {ι : Type*} [Fintype ι] : AllocationRule ι :=
  fun x ξ s i ↦ s * (shortfall (x i) (ξ i) / totalShortfall x ξ)

@[simp]
theorem proportionalRule_apply {ι : Type*} [Fintype ι] (x ξ : ι → ℝ) (s : ℝ) (i : ι) :
    proportionalRule x ξ s i = s * (shortfall (x i) (ξ i) / totalShortfall x ξ) := by
  rfl

/-- Under proportional allocation, every driver receives a nonnegative share whenever `0 ≤ s`. -/
theorem proportionalRule_nonneg {ι : Type*} [Fintype ι] (x ξ : ι → ℝ) {s : ℝ} (hs : 0 ≤ s)
    (i : ι) :
    0 ≤ proportionalRule x ξ s i := by
  rw [proportionalRule_apply]
  exact mul_nonneg hs (div_nonneg (shortfall_nonneg _ _) (totalShortfall_nonneg _ _))

/-- Under proportional allocation, the total allocated energy does not exceed `s` whenever
`0 ≤ s` (with equality when `totalShortfall x ξ ≠ 0` and `0` when `totalShortfall x ξ = 0`). -/
theorem sum_proportionalRule_le {ι : Type*} [Fintype ι] (x ξ : ι → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    ∑ i, proportionalRule x ξ s i ≤ s := by
  simp only [proportionalRule_apply, ← Finset.mul_sum, ← Finset.sum_div, ← totalShortfall_def]
  by_cases hT : totalShortfall x ξ = 0
  · simp [hT, hs]
  · rw [div_self hT, mul_one]

/-- The proportional allocation rule is valid. -/
theorem isValidAllocation_proportionalRule {ι : Type*} [Fintype ι] :
    IsValidAllocation (proportionalRule (ι := ι)) := by
  rw [isValidAllocation_iff]
  exact ⟨fun x ξ s i hs ↦ proportionalRule_nonneg x ξ hs i,
    fun x ξ s hs ↦ sum_proportionalRule_le x ξ hs⟩

/-- Proportional allocation is shortfall-minimizing: whenever `totalShortfall x ξ ≤ s`, every
driver receives at least `ξ i - x i`. -/
theorem isShortfallMinimizing_proportionalRule {ι : Type*} [Fintype ι] :
    IsShortfallMinimizing (proportionalRule (ι := ι)) := by
  rw [isShortfallMinimizing_iff]
  intro x ξ s hs i
  refine (sub_le_shortfall (x i) (ξ i)).trans ?_
  rw [proportionalRule_apply]
  by_cases hT : totalShortfall x ξ = 0
  · have ha : shortfall (x i) (ξ i) = 0 :=
      le_antisymm (hT ▸ shortfall_le_totalShortfall x ξ i) (shortfall_nonneg _ _)
    simp [ha, hT]
  · have hdiv_nonneg : 0 ≤ shortfall (x i) (ξ i) / totalShortfall x ξ :=
      div_nonneg (shortfall_nonneg _ _) (totalShortfall_nonneg _ _)
    calc shortfall (x i) (ξ i)
        = totalShortfall x ξ * (shortfall (x i) (ξ i) / totalShortfall x ξ) :=
          (mul_div_cancel₀ _ hT).symm
      _ ≤ s * (shortfall (x i) (ξ i) / totalShortfall x ξ) :=
          mul_le_mul_of_nonneg_right hs hdiv_nonneg

private lemma measurable_shortfall_apply {ι : Type*} (x : ι → ℝ) (i : ι) :
    Measurable (fun ξ : ι → ℝ ↦ shortfall (x i) (ξ i)) := by
  simp only [shortfall_def]
  exact ((measurable_pi_apply i).sub measurable_const).max measurable_const

/-- The proportional allocation rule is measurable in the realized trip energies `ξ`. -/
theorem measurable_proportionalRule {ι : Type*} [Fintype ι] (x : ι → ℝ) (s : ℝ) :
    Measurable (fun ξ : ι → ℝ ↦ proportionalRule x ξ s) := by
  refine Measurable.of_eval fun i ↦ ?_
  simp only [proportionalRule_apply, totalShortfall_def]
  have htot : Measurable (fun ξ : ι → ℝ ↦ ∑ j : ι, shortfall (x j) (ξ j)) :=
    Finset.measurable_sum Finset.univ fun j _ ↦ measurable_shortfall_apply x j
  exact measurable_const.mul ((measurable_shortfall_apply x i).div htot)

/-! ### First-Come First-Served (`FCFS`) allocation -/

/-- First-come first-served (`FCFS`) shared battery allocation rule under arrival-rank
permutation `π` (where `π i` is the arrival position of driver `i`): driver `i` receives their full
shortfall `(ξ i - x i)_+` iff the cumulative shortfall of all drivers arriving at or before `i`
(`π k ≤ π i`) does not exceed `s`, and `0` otherwise. -/
noncomputable def fcfsRule {N : ℕ} (π : Equiv.Perm (Fin N)) : AllocationRule (Fin N) :=
  fun x ξ s i ↦
    if ∑ k with π k ≤ π i, shortfall (x k) (ξ k) ≤ s then shortfall (x i) (ξ i) else 0

@[simp]
theorem fcfsRule_apply {N : ℕ} (π : Equiv.Perm (Fin N)) (x ξ : Fin N → ℝ) (s : ℝ) (i : Fin N) :
    fcfsRule π x ξ s i =
      if ∑ k with π k ≤ π i, shortfall (x k) (ξ k) ≤ s then shortfall (x i) (ξ i) else 0 := by
  rfl

/-- Every rank-ordered `FCFS` allocation rule is valid: allocations are nonnegative and sum to at
most `s` whenever `0 ≤ s`. -/
theorem isValidAllocation_fcfsRule {N : ℕ} (π : Equiv.Perm (Fin N)) :
    IsValidAllocation (fcfsRule π) := by
  rw [isValidAllocation_iff]
  refine ⟨fun x ξ s _ i ↦ ?_, fun x ξ s hs ↦ ?_⟩
  · rw [fcfsRule_apply]
    split_ifs
    · exact shortfall_nonneg _ _
    · exact le_rfl
  · let S : Finset (Fin N) :=
      Finset.univ.filter fun i ↦ ∑ k with π k ≤ π i, shortfall (x k) (ξ k) ≤ s
    have hsum : ∑ i, fcfsRule π x ξ s i = ∑ i ∈ S, shortfall (x i) (ξ i) := by
      simp [fcfsRule_apply, Finset.sum_ite, S]
    rw [hsum]
    by_cases hS : S.Nonempty
    · obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_max_image S π hS
      have hsub : S ⊆ Finset.univ.filter fun k ↦ π k ≤ π m := by
        intro k hk
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, hm_max k hk⟩
      calc ∑ i ∈ S, shortfall (x i) (ξ i)
          ≤ ∑ k with π k ≤ π m, shortfall (x k) (ξ k) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ shortfall_nonneg _ _
        _ ≤ s := (Finset.mem_filter.mp hm_mem).2
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.sum_empty]
      exact hs

/-- Every rank-ordered `FCFS` allocation rule is shortfall-minimizing. -/
theorem isShortfallMinimizing_fcfsRule {N : ℕ} (π : Equiv.Perm (Fin N)) :
    IsShortfallMinimizing (fcfsRule π) := by
  rw [isShortfallMinimizing_iff]
  intro x ξ s hs i
  have hle : ∑ k with π k ≤ π i, shortfall (x k) (ξ k) ≤ s := by
    calc ∑ k with π k ≤ π i, shortfall (x k) (ξ k)
        ≤ ∑ k, shortfall (x k) (ξ k) :=
          Finset.sum_le_univ_sum_of_nonneg fun k ↦ shortfall_nonneg _ _
      _ = totalShortfall x ξ := (totalShortfall_def x ξ).symm
      _ ≤ s := hs
  simp only [fcfsRule_apply, hle, ↓reduceIte]
  exact sub_le_shortfall (x i) (ξ i)

/-- Every rank-ordered `FCFS` allocation rule is measurable in the realized trip energies `ξ`. -/
theorem measurable_fcfsRule {N : ℕ} (π : Equiv.Perm (Fin N)) (x : Fin N → ℝ) (s : ℝ) :
    Measurable (fun ξ : Fin N → ℝ ↦ fcfsRule π x ξ s) := by
  refine Measurable.of_eval fun i ↦ ?_
  simp only [fcfsRule_apply]
  have hsum : Measurable (fun ξ : Fin N → ℝ ↦ ∑ k with π k ≤ π i, shortfall (x k) (ξ k)) :=
    Finset.measurable_sum _ fun k _ ↦ measurable_shortfall_apply x k
  exact Measurable.ite (measurableSet_le hsum measurable_const)
    (measurable_shortfall_apply x i) measurable_const

/-- Literal transcription of the `FCFS` threshold `\sum_{j=1}^{\pi(i)} (\xi_j - x_j)_+ \le s`
summing over driver indices `j ≤ π i` rather than over drivers `k` arriving at or before `i`. -/
noncomputable def fcfsLiteralRule {N : ℕ} (π : Equiv.Perm (Fin N)) : AllocationRule (Fin N) :=
  fun x ξ s i ↦
    if ∑ j with j ≤ π i, shortfall (x j) (ξ j) ≤ s then shortfall (x i) (ξ i) else 0

@[simp]
theorem fcfsLiteralRule_apply {N : ℕ} (π : Equiv.Perm (Fin N)) (x ξ : Fin N → ℝ) (s : ℝ)
    (i : Fin N) :
    fcfsLiteralRule π x ξ s i =
      if ∑ j with j ≤ π i, shortfall (x j) (ξ j) ≤ s then shortfall (x i) (ξ i) else 0 := by
  rfl

/-- Counterexample showing that the literal upper limit `j ≤ π i` in `fcfsLiteralRule` fails
`IsValidAllocation` for `N = 2` and `π = Equiv.swap 0 1`: for `x = 0`, `ξ = ![0, 3]`, and `s = 2`,
driver `1` has `π 1 = 0`, sees cumulative shortfall `0 ≤ 2`, and receives `3 > 2`. -/
theorem not_isValidAllocation_fcfsLiteralRule :
    ¬ IsValidAllocation (fcfsLiteralRule (Equiv.swap (0 : Fin 2) 1)) := by
  rw [isValidAllocation_iff]
  rintro ⟨_, hbudget⟩
  let x : Fin 2 → ℝ := fun _ ↦ 0
  let ξ : Fin 2 → ℝ := ![0, 3]
  have hle := hbudget x ξ 2 (by norm_num)
  have h0 : shortfall (x 0) (ξ 0) = 0 := by
    rw [shortfall_def]
    norm_num [x, ξ]
  have h1 : shortfall (x 1) (ξ 1) = 3 := by
    rw [shortfall_def]
    norm_num [x, ξ]
  have hfilter1 : (Finset.univ.filter fun j : Fin 2 ↦ j ≤ 1) = Finset.univ := by
    decide
  have hfilter0 : (Finset.univ.filter fun j : Fin 2 ↦ j ≤ 0) = {0} := by
    decide
  have hf0 : fcfsLiteralRule (Equiv.swap (0 : Fin 2) 1) x ξ 2 0 = 0 := by
    have hnot : ¬ (∑ j with j ≤ Equiv.swap (0 : Fin 2) 1 0, shortfall (x j) (ξ j) ≤ 2) := by
      have hswap0 : Equiv.swap (0 : Fin 2) 1 0 = 1 := rfl
      rw [hswap0, hfilter1, Fin.sum_univ_two, h0, h1]
      norm_num
    simp only [fcfsLiteralRule_apply, hnot, ↓reduceIte]
  have hf1 : fcfsLiteralRule (Equiv.swap (0 : Fin 2) 1) x ξ 2 1 = 3 := by
    have hyes : ∑ j with j ≤ Equiv.swap (0 : Fin 2) 1 1, shortfall (x j) (ξ j) ≤ 2 := by
      have hswap1 : Equiv.swap (0 : Fin 2) 1 1 = 0 := rfl
      rw [hswap1, hfilter0, Finset.sum_singleton, h0]
      norm_num
    simp only [fcfsLiteralRule_apply, hyes, ↓reduceIte, h1]
  have htot : ∑ i : Fin 2, fcfsLiteralRule (Equiv.swap (0 : Fin 2) 1) x ξ 2 i = 3 := by
    simp only [Fin.sum_univ_two, hf0, hf1]
    norm_num
  linarith

/-! ### Utilitarian allocation -/

/-- Utilitarian shared battery allocation rule: drivers are ordered in nondecreasing order of
shortfall via `Tuple.sort (fun j ↦ shortfall (x j) (ξ j))`, and each driver receives their full
shortfall iff the cumulative shortfall up to their sorted position does not exceed `s`. -/
noncomputable def utilitarianRule {N : ℕ} : AllocationRule (Fin N) :=
  fun x ξ s i ↦
    let π := Tuple.sort (fun j : Fin N ↦ shortfall (x j) (ξ j))
    if ∑ k with π.symm k ≤ π.symm i, shortfall (x k) (ξ k) ≤ s then shortfall (x i) (ξ i) else 0

@[simp]
theorem utilitarianRule_apply {N : ℕ} (x ξ : Fin N → ℝ) (s : ℝ) (i : Fin N) :
    utilitarianRule x ξ s i =
      let π := Tuple.sort (fun j : Fin N ↦ shortfall (x j) (ξ j))
      if ∑ k with π.symm k ≤ π.symm i, shortfall (x k) (ξ k) ≤ s then
        shortfall (x i) (ξ i)
      else 0 := by
  rfl

private theorem utilitarianRule_eq_fcfsRule {N : ℕ} (x ξ : Fin N → ℝ) (s : ℝ) :
    utilitarianRule x ξ s =
      fcfsRule (Tuple.sort (fun j : Fin N ↦ shortfall (x j) (ξ j))).symm x ξ s := by
  rfl

/-- The utilitarian allocation rule is valid. -/
theorem isValidAllocation_utilitarianRule {N : ℕ} :
    IsValidAllocation (utilitarianRule (N := N)) := by
  rw [isValidAllocation_iff]
  refine ⟨fun x ξ s hs i ↦ ?_, fun x ξ s hs ↦ ?_⟩
  · rw [utilitarianRule_eq_fcfsRule]
    exact ((isValidAllocation_iff _).mp (isValidAllocation_fcfsRule _)).1 x ξ s hs i
  · rw [utilitarianRule_eq_fcfsRule]
    exact ((isValidAllocation_iff _).mp (isValidAllocation_fcfsRule _)).2 x ξ s hs

/-- The utilitarian allocation rule is shortfall-minimizing. -/
theorem isShortfallMinimizing_utilitarianRule {N : ℕ} :
    IsShortfallMinimizing (utilitarianRule (N := N)) := by
  rw [isShortfallMinimizing_iff]
  intro x ξ s hs i
  rw [utilitarianRule_eq_fcfsRule]
  exact (isShortfallMinimizing_iff _).mp (isShortfallMinimizing_fcfsRule _) x ξ s hs i

/-- Sorting drivers by `Tuple.sort (fun k ↦ shortfall (x k) (ξ k))` places shortfalls in
nondecreasing order: if driver `i` precedes driver `j` in the sorted rank order, then driver `i`'s
shortfall is at most driver `j`'s shortfall. -/
theorem utilitarianRule_sort_monotone {N : ℕ} (x ξ : Fin N → ℝ) {i j : Fin N}
    (hij :
      (Tuple.sort (fun k ↦ shortfall (x k) (ξ k))).symm i ≤
        (Tuple.sort (fun k ↦ shortfall (x k) (ξ k))).symm j) :
    shortfall (x i) (ξ i) ≤ shortfall (x j) (ξ j) := by
  simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
    Tuple.monotone_sort (fun k ↦ shortfall (x k) (ξ k)) hij

/-- A permutation `π : Equiv.Perm (Fin N)` cannot satisfy the biconditional
`π a ≤ π b ↔ shortfall (x a) (ξ a) ≤ shortfall (x b) (ξ b)` whenever two distinct drivers have
equal shortfall: `π i ≤ π j` and `π j ≤ π i` would force `π i = π j` and hence `i = j`. -/
theorem not_exists_perm_iff_shortfall_le_of_tie {N : ℕ} (x ξ : Fin N → ℝ) {i j : Fin N}
    (hne : i ≠ j) (heq : shortfall (x i) (ξ i) = shortfall (x j) (ξ j)) :
    ¬ ∃ π : Equiv.Perm (Fin N),
      ∀ a b, π a ≤ π b ↔ shortfall (x a) (ξ a) ≤ shortfall (x b) (ξ b) := by
  rintro ⟨π, hπ⟩
  have hij : π i ≤ π j := (hπ i j).mpr heq.le
  have hji : π j ≤ π i := (hπ j i).mpr heq.symm.le
  exact hne (π.injective (le_antisymm hij hji))

private lemma sum_Iic_le_sum_of_monotone_of_card_le {N : ℕ} {w : Fin N → ℝ} (hw : Monotone w)
    (hw_nonneg : ∀ r, 0 ≤ w r) {A : Finset (Fin N)} {p : Fin N}
    (hcard : (Finset.Iic p).card ≤ A.card) :
    ∑ r ∈ Finset.Iic p, w r ≤ ∑ r ∈ A, w r := by
  have hsdiff_card : (Finset.Iic p \ A).card ≤ (A \ Finset.Iic p).card := by
    have h1 := Finset.card_sdiff_add_card_inter (Finset.Iic p) A
    have h2 := Finset.card_sdiff_add_card_inter A (Finset.Iic p)
    rw [Finset.inter_comm] at h2
    omega
  have hle_left : ∑ r ∈ Finset.Iic p \ A, w r ≤ (Finset.Iic p \ A).card • w p := by
    refine Finset.sum_le_card_nsmul _ _ (w p) fun r hr ↦ ?_
    exact hw (Finset.mem_Iic.mp (Finset.mem_sdiff.mp hr).1)
  have hle_mid : (Finset.Iic p \ A).card • w p ≤ (A \ Finset.Iic p).card • w p :=
    nsmul_le_nsmul_left (hw_nonneg p) hsdiff_card
  have hle_right : (A \ Finset.Iic p).card • w p ≤ ∑ q ∈ A \ Finset.Iic p, w q := by
    refine Finset.card_nsmul_le_sum _ _ (w p) fun q hq ↦ ?_
    have hnot : ¬ (q ≤ p) := by
      simpa [Finset.mem_Iic] using (Finset.mem_sdiff.mp hq).2
    exact hw (le_of_not_ge hnot)
  have hdiff : ∑ r ∈ Finset.Iic p \ A, w r ≤ ∑ q ∈ A \ Finset.Iic p, w q :=
    hle_left.trans (hle_mid.trans hle_right)
  have hdecomp1 :
      ∑ r ∈ Finset.Iic p \ A, w r + ∑ r ∈ Finset.Iic p ∩ A, w r = ∑ r ∈ Finset.Iic p, w r := by
    have h := Finset.sum_sdiff (f := w) (Finset.inter_subset_left : Finset.Iic p ∩ A ⊆ Finset.Iic p)
    rwa [Finset.sdiff_inter_self_left] at h
  have hdecomp2 :
      ∑ q ∈ A \ Finset.Iic p, w q + ∑ q ∈ A ∩ Finset.Iic p, w q = ∑ q ∈ A, w q := by
    have h := Finset.sum_sdiff (f := w) (Finset.inter_subset_left : A ∩ Finset.Iic p ⊆ A)
    rwa [Finset.sdiff_inter_self_left] at h
  rw [← hdecomp1, ← hdecomp2, Finset.inter_comm (Finset.Iic p) A]
  exact add_le_add_left hdiff _

/-- Optimality of the utilitarian allocation rule: for any `x, ξ : Fin N → ℝ` and any nonnegative
allocation vector `a : Fin N → ℝ` with `∑ i, a i ≤ s` (so `0 ≤ s`), the number of satisfied drivers
under `a` is at most the number of satisfied drivers under `utilitarianRule x ξ s`. -/
theorem utilitarianRule_maximizes_satisfied {N : ℕ} (x ξ : Fin N → ℝ) (s : ℝ)
    (a : Fin N → ℝ) (ha_nonneg : ∀ i, 0 ≤ a i) (ha_sum : ∑ i, a i ≤ s) :
    (Finset.univ.filter fun i ↦ ξ i ≤ x i + a i).card ≤
      (Finset.univ.filter fun i ↦ ξ i ≤ x i + utilitarianRule x ξ s i).card := by
  classical
  by_contra! hlt
  set A : Finset (Fin N) := Finset.univ.filter fun i ↦ ξ i ≤ x i + a i
  set U : Finset (Fin N) := Finset.univ.filter fun i ↦ ξ i ≤ x i + utilitarianRule x ξ s i
  have hA_le_N : A.card ≤ N := by
    simpa using Finset.card_le_univ A
  let p : Fin N := ⟨U.card, lt_of_lt_of_le hlt hA_le_N⟩
  let v : Fin N → ℝ := fun i ↦ shortfall (x i) (ξ i)
  let π : Equiv.Perm (Fin N) := Tuple.sort v
  let P : Finset (Fin N) := (Finset.Iic p).map π.toEmbedding
  have hP_card : P.card = U.card + 1 := by
    simp [P, p]
  have hU_lt_P : U.card < P.card := by
    omega
  obtain ⟨k₀, hk₀P, hk₀U⟩ := Finset.exists_mem_notMem_of_card_lt_card hU_lt_P
  obtain ⟨r₀, hr₀_le, rfl⟩ := Finset.mem_map.mp hk₀P
  rw [Finset.mem_Iic] at hr₀_le
  have hnot_sat : ¬ (ξ (π r₀) ≤ x (π r₀) + utilitarianRule x ξ s (π r₀)) := by
    simpa [U] using hk₀U
  have hs_lt_prefix : s < ∑ k with π.symm k ≤ π.symm (π r₀), v k := by
    by_contra! hle
    have hval : utilitarianRule x ξ s (π r₀) = v (π r₀) := by
      simp only [utilitarianRule_apply, v, π, hle, ↓reduceIte]
    have hsat : ξ (π r₀) ≤ x (π r₀) + utilitarianRule x ξ s (π r₀) := by
      rw [hval]
      linarith [sub_le_shortfall (x (π r₀)) (ξ (π r₀))]
    exact hnot_sat hsat
  have hprefix_sub : (Finset.univ.filter fun k ↦ π.symm k ≤ π.symm (π r₀)) ⊆ P := by
    intro k hk
    rw [Finset.mem_filter, Equiv.symm_apply_apply] at hk
    refine Finset.mem_map.mpr ⟨π.symm k, Finset.mem_Iic.mpr (hk.2.trans hr₀_le), ?_⟩
    simp
  have hs_lt_P : s < ∑ k ∈ P, v k := by
    refine lt_of_lt_of_le hs_lt_prefix ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg hprefix_sub fun k _ _ ↦ shortfall_nonneg _ _
  have hP_sum : ∑ k ∈ P, v k = ∑ r ∈ Finset.Iic p, (v ∘ π) r := by
    simp [P]
  let A' : Finset (Fin N) := A.map π.symm.toEmbedding
  have hA'_card : (Finset.Iic p).card ≤ A'.card := by
    simp only [A', Finset.card_map, Fin.card_Iic, p]
    omega
  have hA'_sum : ∑ r ∈ A', (v ∘ π) r = ∑ i ∈ A, v i := by
    simp [A', Function.comp_apply]
  have hP_le_A : ∑ k ∈ P, v k ≤ ∑ i ∈ A, v i := by
    rw [hP_sum, ← hA'_sum]
    exact sum_Iic_le_sum_of_monotone_of_card_le (Tuple.monotone_sort v)
      (fun r ↦ shortfall_nonneg _ _) hA'_card
  have hA_le_s : ∑ i ∈ A, v i ≤ s := by
    calc ∑ i ∈ A, v i
        ≤ ∑ i ∈ A, a i := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hxi : ξ i ≤ x i + a i := (Finset.mem_filter.mp hi).2
          dsimp only [v]
          rw [shortfall_def]
          exact max_le (by linarith) (ha_nonneg i)
      _ ≤ ∑ i, a i := Finset.sum_le_univ_sum_of_nonneg ha_nonneg
      _ ≤ s := ha_sum
  linarith

private lemma measurableSet_sort_eq {N : ℕ} (x : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) :
    MeasurableSet
      {ξ : Fin N → ℝ | Tuple.sort (fun j : Fin N ↦ shortfall (x j) (ξ j)) = σ} := by
  have hset : {ξ : Fin N → ℝ | Tuple.sort (fun j : Fin N ↦ shortfall (x j) (ξ j)) = σ} =
      (⋂ p : {p : Fin N × Fin N // p.1 ≤ p.2},
        {ξ : Fin N → ℝ |
          shortfall (x (σ p.1.1)) (ξ (σ p.1.1)) ≤
            shortfall (x (σ p.1.2)) (ξ (σ p.1.2))}) ∩
      (⋂ p : {p : Fin N × Fin N // p.1 ≤ p.2 ∧ ¬ σ p.1 ≤ σ p.2},
        {ξ : Fin N → ℝ |
          shortfall (x (σ p.1.1)) (ξ (σ p.1.1)) ≠
            shortfall (x (σ p.1.2)) (ξ (σ p.1.2))}) := by
    ext ξ
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Subtype.forall, Prod.forall,
      eq_comm (a := Tuple.sort _), Tuple.eq_sort_iff]
    constructor
    · rintro ⟨hmono, hstab⟩
      exact ⟨fun i j hij ↦ hmono hij, fun i j ⟨hij, hnot⟩ heq ↦ hnot (hstab hij heq)⟩
    · rintro ⟨hmono, hstab⟩
      refine ⟨fun i j hij ↦ hmono i j hij, fun i j hij heq ↦ ?_⟩
      by_contra hnot
      exact hstab i j ⟨hij, hnot⟩ heq
  rw [hset]
  refine MeasurableSet.inter (MeasurableSet.iInter fun p ↦ ?_) (MeasurableSet.iInter fun p ↦ ?_)
  · exact measurableSet_le (measurable_shortfall_apply x (σ p.1.1))
      (measurable_shortfall_apply x (σ p.1.2))
  · exact (measurableSet_eq_fun (measurable_shortfall_apply x (σ p.1.1))
      (measurable_shortfall_apply x (σ p.1.2))).compl

/-- The utilitarian allocation rule is measurable in the realized trip energies `ξ`. -/
theorem measurable_utilitarianRule {N : ℕ} (x : Fin N → ℝ) (s : ℝ) :
    Measurable (fun ξ : Fin N → ℝ ↦ utilitarianRule x ξ s) := by
  refine Measurable.of_eval fun i ↦ ?_
  let fσ : Equiv.Perm (Fin N) → (Fin N → ℝ) → ℝ := fun σ ξ ↦ fcfsRule σ.symm x ξ s i
  let Pσ : Equiv.Perm (Fin N) → Set (Fin N → ℝ) := fun σ ↦
    {ξ : Fin N → ℝ | Tuple.sort (fun j : Fin N ↦ shortfall (x j) (ξ j)) = σ}
  have hfσ : ∀ σ, Measurable (fσ σ) := fun σ ↦ (measurable_fcfsRule σ.symm x s).eval
  have hPσ : ∀ σ, MeasurableSet (Pσ σ) := fun σ ↦ measurableSet_sort_eq x σ
  have hU : ∀ S : Set ℝ, MeasurableSet S →
      (fun ξ : Fin N → ℝ ↦ utilitarianRule x ξ s i) ⁻¹' S =
        ⋃ σ : Equiv.Perm (Fin N), Pσ σ ∩ fσ σ ⁻¹' S := by
    intro S _
    ext ξ
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Pσ, fσ, Set.mem_ofPred_eq]
    constructor
    · intro h
      refine ⟨Tuple.sort (fun j : Fin N ↦ shortfall (x j) (ξ j)), rfl, ?_⟩
      simpa [utilitarianRule_eq_fcfsRule] using h
    · rintro ⟨σ, rfl, h⟩
      simpa [utilitarianRule_eq_fcfsRule] using h
  intro S hS
  rw [hU S hS]
  exact MeasurableSet.iUnion fun σ ↦ (hPσ σ).inter ((hfσ σ) hS)

/-- Literal transcription of the utilitarian threshold
`\sum_{j=1}^{\pi^\star(i)} (\xi_j - x_j)_+ \le s` from `study_results.tex:36-49`, summing over
raw driver indices `j ≤ π.symm i` rather than over sorted positions `π.symm k ≤ π.symm i`, where
`π := Tuple.sort (fun j : Fin N ↦ shortfall (x j) (ξ j))`. -/
noncomputable def utilitarianLiteralRule {N : ℕ} : AllocationRule (Fin N) :=
  fun x ξ s i ↦
    let π := Tuple.sort (fun j : Fin N ↦ shortfall (x j) (ξ j))
    if ∑ j with j ≤ π.symm i, shortfall (x j) (ξ j) ≤ s then shortfall (x i) (ξ i) else 0

@[simp]
theorem utilitarianLiteralRule_apply {N : ℕ} (x ξ : Fin N → ℝ) (s : ℝ) (i : Fin N) :
    utilitarianLiteralRule x ξ s i =
      let π := Tuple.sort (fun j : Fin N ↦ shortfall (x j) (ξ j))
      if ∑ j with j ≤ π.symm i, shortfall (x j) (ξ j) ≤ s then
        shortfall (x i) (ξ i)
      else 0 := by
  rfl

/-- Even with the literal summation upper limit `j ≤ π.symm i`, `utilitarianLiteralRule` remains a
valid allocation rule: because `π` sorts shortfalls in nondecreasing order, the sum over the
`π.symm m + 1` smallest shortfalls does not exceed the sum over raw indices `j ≤ π.symm m`. -/
theorem isValidAllocation_utilitarianLiteralRule {N : ℕ} :
    IsValidAllocation (utilitarianLiteralRule (N := N)) := by
  rw [isValidAllocation_iff]
  refine ⟨fun x ξ s _ i ↦ ?_, fun x ξ s hs ↦ ?_⟩
  · rw [utilitarianLiteralRule_apply]
    dsimp only
    split_ifs
    · exact shortfall_nonneg _ _
    · exact le_rfl
  · let v : Fin N → ℝ := fun j ↦ shortfall (x j) (ξ j)
    let π : Equiv.Perm (Fin N) := Tuple.sort v
    let S : Finset (Fin N) :=
      Finset.univ.filter fun i ↦ ∑ j with j ≤ π.symm i, v j ≤ s
    have hsum : ∑ i, utilitarianLiteralRule x ξ s i = ∑ i ∈ S, v i := by
      simp [utilitarianLiteralRule_apply, Finset.sum_ite, S, v, π]
    rw [hsum]
    by_cases hS : S.Nonempty
    · obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_max_image S π.symm hS
      let r : Fin N := π.symm m
      have hsub : S ⊆ (Finset.Iic r).map π.toEmbedding := by
        intro i hi
        refine Finset.mem_map.mpr ⟨π.symm i, Finset.mem_Iic.mpr (hm_max i hi), ?_⟩
        simp
      let A : Finset (Fin N) := (Finset.Iic r).map π.symm.toEmbedding
      have hcard : (Finset.Iic r).card ≤ A.card := by
        simp [A]
      have hmono : ∑ q ∈ Finset.Iic r, (v ∘ π) q ≤ ∑ q ∈ A, (v ∘ π) q :=
        sum_Iic_le_sum_of_monotone_of_card_le (Tuple.monotone_sort v)
          (fun q ↦ shortfall_nonneg _ _) hcard
      have hA_eq : ∑ q ∈ A, (v ∘ π) q = ∑ j ∈ Finset.Iic r, v j := by
        simp [A, Function.comp_apply]
      have hIic_eq : ∑ j ∈ Finset.Iic r, v j = ∑ j with j ≤ π.symm m, v j := by
        congr 1
        ext j
        simp [r]
      calc ∑ i ∈ S, v i
          ≤ ∑ i ∈ (Finset.Iic r).map π.toEmbedding, v i :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ shortfall_nonneg _ _
        _ = ∑ q ∈ Finset.Iic r, (v ∘ π) q := by simp
        _ ≤ ∑ q ∈ A, (v ∘ π) q := hmono
        _ = ∑ j with j ≤ π.symm m, v j := hA_eq.trans hIic_eq
        _ ≤ s := (Finset.mem_filter.mp hm_mem).2
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.sum_empty]
      exact hs

/-- The literal utilitarian rule `utilitarianLiteralRule` is also shortfall-minimizing whenever
`totalShortfall x ξ ≤ s`. -/
theorem isShortfallMinimizing_utilitarianLiteralRule {N : ℕ} :
    IsShortfallMinimizing (utilitarianLiteralRule (N := N)) := by
  rw [isShortfallMinimizing_iff]
  intro x ξ s hs i
  let π := Tuple.sort (fun j : Fin N ↦ shortfall (x j) (ξ j))
  have hle : ∑ j with j ≤ π.symm i, shortfall (x j) (ξ j) ≤ s := by
    calc ∑ j with j ≤ π.symm i, shortfall (x j) (ξ j)
        ≤ ∑ j, shortfall (x j) (ξ j) :=
          Finset.sum_le_univ_sum_of_nonneg fun j ↦ shortfall_nonneg _ _
      _ = totalShortfall x ξ := (totalShortfall_def x ξ).symm
      _ ≤ s := hs
  simp only [utilitarianLiteralRule_apply, π, hle, ↓reduceIte]
  exact sub_le_shortfall (x i) (ξ i)

private lemma card_satisfied_utilitarianLiteralRule_example :
    (Finset.univ.filter fun i : Fin 3 ↦
      (![1, 2, 1] : Fin 3 → ℝ) i ≤
        0 + utilitarianLiteralRule (fun _ ↦ 0) ![1, 2, 1] 2 i).card ≤ 1 := by
  let x : Fin 3 → ℝ := fun _ ↦ 0
  let ξ : Fin 3 → ℝ := ![1, 2, 1]
  let v : Fin 3 → ℝ := fun j ↦ shortfall (x j) (ξ j)
  let π : Equiv.Perm (Fin 3) := Tuple.sort v
  have hv0 : v 0 = 1 := by
    dsimp only [v]
    rw [shortfall_def]
    norm_num [x, ξ]
  have hv1 : v 1 = 2 := by
    dsimp only [v]
    rw [shortfall_def]
    norm_num [x, ξ]
  have hsymm_eq : ∀ i : Fin 3, ξ i ≤ x i + utilitarianLiteralRule x ξ 2 i → π.symm i = 0 := by
    intro i hi
    have hnot_zero : utilitarianLiteralRule x ξ 2 i ≠ 0 := by
      intro hzero
      rw [hzero, add_zero] at hi
      fin_cases i <;> norm_num [x, ξ] at hi
    have hle : ∑ j with j ≤ π.symm i, v j ≤ 2 := by
      by_contra! hgt
      have hval : utilitarianLiteralRule x ξ 2 i = 0 := by
        simp only [utilitarianLiteralRule_apply]
        exact ite_eq_right_iff.mpr fun hle' ↦ False.elim (not_le_of_gt hgt hle')
      exact hnot_zero hval
    by_contra hne0
    have h1le : (1 : Fin 3) ≤ π.symm i := by
      omega
    have h0le : (0 : Fin 3) ≤ π.symm i := Fin.zero_le _
    have hsub : ({0, 1} : Finset (Fin 3)) ⊆ Finset.univ.filter fun j ↦ j ≤ π.symm i := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0le⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1le⟩
    have hsum_ge : (3 : ℝ) ≤ ∑ j with j ≤ π.symm i, v j := by
      calc (3 : ℝ) = v 0 + v 1 := by rw [hv0, hv1]; norm_num
        _ = ∑ j ∈ ({0, 1} : Finset (Fin 3)), v j := by
          rw [Finset.sum_pair (by decide)]
        _ ≤ ∑ j with j ≤ π.symm i, v j :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ shortfall_nonneg _ _
    linarith
  refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
  have ha0 := hsymm_eq a (by simpa [x, ξ] using (Finset.mem_filter.mp ha).2)
  have hb0 := hsymm_eq b (by simpa [x, ξ] using (Finset.mem_filter.mp hb).2)
  exact π.symm.injective (ha0.trans hb0.symm)

/-- On the 3-driver instance `x = 0`, `ξ = ![1, 2, 1]`, `s = 2`, `utilitarianLiteralRule`
satisfies strictly fewer drivers than `utilitarianRule`. -/
theorem utilitarianLiteralRule_satisfied_lt_utilitarianRule :
    let x : Fin 3 → ℝ := fun _ ↦ 0
    let ξ : Fin 3 → ℝ := ![1, 2, 1]
    let s : ℝ := 2
    (Finset.univ.filter fun i ↦ ξ i ≤ x i + utilitarianLiteralRule x ξ s i).card <
      (Finset.univ.filter fun i ↦ ξ i ≤ x i + utilitarianRule x ξ s i).card := by
  intro x ξ s
  let a : Fin 3 → ℝ := ![1, 0, 1]
  have ha_nonneg : ∀ i : Fin 3, 0 ≤ a i := by
    intro i
    fin_cases i <;> norm_num [a]
  have ha_sum : ∑ i : Fin 3, a i ≤ s := by
    norm_num [Fin.sum_univ_three, a, s]
  have ha_sub : ({0, 2} : Finset (Fin 3)) ⊆ Finset.univ.filter fun i ↦ ξ i ≤ x i + a i := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by norm_num [x, ξ, a]⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by norm_num [x, ξ, a]⟩
  have ha_card : 2 ≤ (Finset.univ.filter fun i ↦ ξ i ≤ x i + a i).card := by
    calc 2 = ({0, 2} : Finset (Fin 3)).card := by decide
      _ ≤ (Finset.univ.filter fun i ↦ ξ i ≤ x i + a i).card := Finset.card_le_card ha_sub
  have hutil := utilitarianRule_maximizes_satisfied x ξ s a ha_nonneg ha_sum
  have hlit :
      (Finset.univ.filter fun i ↦ ξ i ≤ x i + utilitarianLiteralRule x ξ s i).card ≤ 1 := by
    convert card_satisfied_utilitarianLiteralRule_example
  omega

/-- Counterexample showing that `utilitarianLiteralRule` fails the utilitarian satisfaction-count
optimality property: for `N = 3`, `x = fun _ ↦ 0`, `ξ = ![1, 2, 1]`, and `s = 2`,
`utilitarianLiteralRule` satisfies at most `1` driver while `utilitarianRule` satisfies `2`. -/
theorem not_maximizes_satisfied_utilitarianLiteralRule :
    ¬ ∀ (x ξ : Fin 3 → ℝ) (s : ℝ) (a : Fin 3 → ℝ),
      (∀ i, 0 ≤ a i) → ∑ i, a i ≤ s →
      (Finset.univ.filter fun i ↦ ξ i ≤ x i + a i).card ≤
        (Finset.univ.filter fun i ↦ ξ i ≤ x i + utilitarianLiteralRule x ξ s i).card := by
  intro hmax
  let x : Fin 3 → ℝ := fun _ ↦ 0
  let ξ : Fin 3 → ℝ := ![1, 2, 1]
  let s : ℝ := 2
  have hvalid := (isValidAllocation_iff (utilitarianRule (N := 3))).mp
    isValidAllocation_utilitarianRule
  have hle := hmax x ξ s (utilitarianRule x ξ s)
    (fun i ↦ hvalid.1 x ξ s i (by norm_num [s])) (hvalid.2 x ξ s (by norm_num [s]))
  have hlt := utilitarianLiteralRule_satisfied_lt_utilitarianRule
  dsimp only [x, ξ, s] at hle hlt
  omega

/-! ### Equal allocation counterexample -/

/-- Equal shared battery allocation rule: divides `s` equally among all drivers in `ι`. -/
noncomputable def equalRule {ι : Type*} [Fintype ι] : AllocationRule ι :=
  fun _ _ s _ ↦ s / (Fintype.card ι : ℝ)

@[simp]
theorem equalRule_apply {ι : Type*} [Fintype ι] (x ξ : ι → ℝ) (s : ℝ) (i : ι) :
    equalRule x ξ s i = s / (Fintype.card ι : ℝ) := by
  rfl

/-- Under equal allocation, every driver receives a nonnegative share whenever `0 ≤ s`. -/
theorem equalRule_nonneg {ι : Type*} [Fintype ι] (x ξ : ι → ℝ) {s : ℝ} (hs : 0 ≤ s) (i : ι) :
    0 ≤ equalRule x ξ s i := by
  rw [equalRule_apply]
  exact div_nonneg hs (Nat.cast_nonneg _)

/-- Under equal allocation on a nonempty driver set, the total allocated energy equals `s`. -/
theorem sum_equalRule_le {ι : Type*} [Fintype ι] [Nonempty ι] (x ξ : ι → ℝ) (s : ℝ) :
    ∑ i, equalRule x ξ s i ≤ s := by
  have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  simp [equalRule_apply, mul_div_cancel₀ _ hpos.ne']

/-- The equal allocation rule is valid whenever the driver set `ι` is nonempty. -/
theorem isValidAllocation_equalRule {ι : Type*} [Fintype ι] [Nonempty ι] :
    IsValidAllocation (equalRule (ι := ι)) := by
  rw [isValidAllocation_iff]
  exact ⟨fun x ξ s i hs ↦ equalRule_nonneg x ξ hs i,
    fun x ξ s _ ↦ sum_equalRule_le x ξ s⟩

/-- Equal allocation is not shortfall-minimizing whenever there are at least two drivers:
if one driver has shortfall `1` and the others have shortfall `0`, `s = 1` covers total shortfall
`1`, yet equal allocation assigns that driver only `1 / |ι| < 1`. -/
theorem not_isShortfallMinimizing_equalRule {ι : Type*} [Fintype ι]
    (hcard : 2 ≤ Fintype.card ι) :
    ¬ IsShortfallMinimizing (equalRule (ι := ι)) := by
  rw [isShortfallMinimizing_iff]
  intro hmin
  have h1lt : 1 < Fintype.card ι := lt_of_lt_of_le (by norm_num) hcard
  obtain ⟨i₀, i₁, hne⟩ := Fintype.one_lt_card_iff.mp h1lt
  classical
  let x : ι → ℝ := fun _ ↦ 0
  let ξ : ι → ℝ := fun i ↦ if i = i₀ then 1 else 0
  have htot : totalShortfall x ξ = 1 := by
    rw [totalShortfall_def]
    have hterm : ∀ i : ι, shortfall (x i) (ξ i) = if i = i₀ then 1 else 0 := by
      intro i
      by_cases hi : i = i₀
      · subst hi
        rw [shortfall_def]
        norm_num [x, ξ]
      · rw [shortfall_def]
        simp [x, ξ, hi]
    simp [hterm]
  have hcov := hmin x ξ 1 (le_of_eq htot) i₀
  rw [equalRule_apply] at hcov
  have hxi0 : ξ i₀ - x i₀ = 1 := by simp [x, ξ]
  rw [hxi0] at hcov
  have hcard_real : (2 : ℝ) ≤ Fintype.card ι := Nat.cast_le.mpr hcard
  have hpos : (0 : ℝ) < Fintype.card ι := by linarith
  have hmul := (le_div_iff₀ hpos).mp hcov
  linarith

/-- Equal allocation is shortfall-minimizing whenever there is at most one driver. -/
theorem isShortfallMinimizing_equalRule_of_card_le_one {ι : Type*} [Fintype ι]
    (hcard : Fintype.card ι ≤ 1) :
    IsShortfallMinimizing (equalRule (ι := ι)) := by
  rw [isShortfallMinimizing_iff]
  intro x ξ s hs i
  have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  have hcard1 : (Fintype.card ι : ℝ) = 1 := by exact_mod_cast le_antisymm hcard hpos
  rw [equalRule_apply, hcard1, div_one]
  exact (sub_le_shortfall (x i) (ξ i)).trans ((shortfall_le_totalShortfall x ξ i).trans hs)

/-- Equal allocation is shortfall-minimizing if and only if there is at most one driver. -/
theorem isShortfallMinimizing_equalRule_iff {ι : Type*} [Fintype ι] :
    IsShortfallMinimizing (equalRule (ι := ι)) ↔ Fintype.card ι ≤ 1 := by
  refine ⟨fun hmin ↦ ?_, isShortfallMinimizing_equalRule_of_card_le_one⟩
  by_contra! hlt
  exact not_isShortfallMinimizing_equalRule hlt hmin

end

end Papers.arxiv_2304_10461
