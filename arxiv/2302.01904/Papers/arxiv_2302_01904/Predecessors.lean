module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeraoulia Rafik, "Amazing behavior and
   transition to chaos of some sequences using Collatz like problems and Quibic duffing",
   arXiv:2302.01904 (v1), https://arxiv.org/abs/2302.01904v1. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_01904.CollatzLike
public import PaperLib.NumberTheory.Beatty.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Predecessor Classification, Beatty Sequences, Pell Convergents, and the Predecessor Tree of $73$

This module formalizes the number-theoretic results of Sections 3 and 4 of Zeraoulia Rafik,
*"Amazing behavior and transition to chaos of some sequences using Collatz like problems and
Quibic duffing"* (`arXiv:2302.01904v1`), under standard Lean axioms:

1. **Predecessor finsets, parity–Beatty bridge, and interval characterization**: `predecessorsOf`
   with exact membership equivalence `mem_predecessorsOf_iff`, the parity–Beatty identities
   `sqrtTwoCollatzMap (2 * j) = Beatty.natSeq (Real.sqrt 2) j` and
   `sqrtTwoCollatzMap n = Beatty.natSeq (Real.sqrt 2) n` for odd $n$, the odd/even doubling rule
   `sqrtTwoCollatzMap (2 * u) = sqrtTwoCollatzMap u` for odd $u$, and both the half-open and
   closed interval criteria (`predecessorsOf_eq_empty_iff_half_open_intervals` and
   `predecessorsOf_eq_empty_iff_closed_intervals`).
2. **Rayleigh–Beatty partition and complete 1-step predecessor trichotomy**: the general
   irrational Beatty partition (`exists_beatty_partition_of_irrational`), specialization to the
   conjugate pair $(\sqrt{2}, 2 + \sqrt{2})$ (`holderConjugate_sqrt_two`,
   `sqrt_two_beatty_partition`, `natSeq_two_add_sqrt_two`), and exact predecessor sets of size
   $0$, $1$, and $2$ (`predecessorsOf_eq_empty_iff_mem_natSeq`,
   `predecessorsOf_natSeq_two_mul`, `predecessorsOf_natSeq_two_mul_sub_one`,
   `card_predecessorsOf_le_two`, `predecessorsOf_trichotomy`).
3. **Exact counting formula, empirical table $r_\ell$, and universal decimal-truncation law**:
   `predecessorFreeCount`, the closed forms $M - 1 - \lfloor M / \sqrt{2} \rfloor_+$,
   $M - 1 - \lfloor \sqrt{M^2 / 2} \rfloor$, and $\lfloor M (1 - 1 / \sqrt{2}) \rfloor_+$, the six
   exact counts $r_1 = 2, r_2 = 29, r_3 = 292, r_4 = 2928, r_5 = 29289, r_6 = 292893$, the general
   radix-division identity `predecessorFreeCount (d * M) / d = predecessorFreeCount M` proving
   $r_{\ell - 1} = \lfloor r_\ell / 10 \rfloor$ for **all** $\ell \ge 1$, and asymptotic natural
   density $1 - 1 / \sqrt{2}$.
4. **Predecessor-free sequence, aperiodic $\{3, 4\}$ difference words, and $\sqrt{2}$ convergents**:
   `noPredSeq`, its initial terms and difference word, strict $\{3, 4\}$-valuedness and
   aperiodicity of consecutive differences, the $\sqrt{2}$ continued-fraction convergent sequences
   `pellNum` and `pellDen`, Pell's identity $p_k^2 - 2 q_k^2 = (-1)^k$, hierarchical short/long
   pattern identities ($a, b, c$ and $A, B, C$), and exact convergent-shift difference bounds.
5. **Complete backward predecessor tree of $m = 73$**: `predTree73Set` ($17$ nodes) and
   `predTree73Leaves` ($6$ predecessor-free leaves), exact equality with the global backward orbit
   $\{n \in \mathbb{N} : \exists r, f^{\circ r}(n) = 73\}$, depth bound $r \le 8$, and unconditional
   non-periodicity of $73$ (`not_isPeriodicPt_73`).
6. **Two-step fractional-part parity formulas and equidistribution identities**: exact deterministic
   two-step formulas across all four parity branches $(n \bmod 2, f(n) \bmod 2)$ — including that
   $f^{\circ 2}(n) = n - 1$ is always even whenever $n$ is odd and $f(n)$ is even — together with
   the algebraic 2-step and 3-step odd-parity expressions $(2\sqrt{2} + 1)/8$, $(\sqrt{2} + 7)/16$,
   and conjectured growth-parity relation at $(8 + 3\sqrt{2})/23$.

## Main declarations

- `Papers.arxiv_2302_01904.predecessorsOf`,
  `Papers.arxiv_2302_01904.mem_predecessorsOf_iff`,
  `Papers.arxiv_2302_01904.predecessorsOf_eq_empty_iff_closed_intervals`,
  `Papers.arxiv_2302_01904.predecessorsOf_eq_empty_iff_half_open_intervals`.
- `Papers.arxiv_2302_01904.exists_beatty_partition_of_irrational`,
  `Papers.arxiv_2302_01904.holderConjugate_sqrt_two`,
  `Papers.arxiv_2302_01904.natSeq_two_add_sqrt_two`,
  `Papers.arxiv_2302_01904.predecessorsOf_eq_empty_iff_mem_natSeq`,
  `Papers.arxiv_2302_01904.predecessorsOf_natSeq_two_mul`,
  `Papers.arxiv_2302_01904.predecessorsOf_natSeq_two_mul_sub_one`,
  `Papers.arxiv_2302_01904.predecessorsOf_trichotomy`.
- `Papers.arxiv_2302_01904.predecessorFreeCount`,
  `Papers.arxiv_2302_01904.predecessorFreeCount_eq_sub_natSqrt`,
  `Papers.arxiv_2302_01904.predecessorFreeCount_eq_floor`,
  `Papers.arxiv_2302_01904.predecessorFreeCount_mul_div`,
  `Papers.arxiv_2302_01904.predecessorFreeCount_pow_ten_div`,
  `Papers.arxiv_2302_01904.predecessorFreeCount_table_values`,
  `Papers.arxiv_2302_01904.hasAsymptoticDensity_predecessorFree`.
- `Papers.arxiv_2302_01904.noPredSeq`,
  `Papers.arxiv_2302_01904.noPredSeq_succ_sub_mem`,
  `Papers.arxiv_2302_01904.not_eventuallyPeriodic_noPredSeq_diff`,
  `Papers.arxiv_2302_01904.pellNum`, `Papers.arxiv_2302_01904.pellDen`,
  `Papers.arxiv_2302_01904.pell_sq_sub_two_mul_sq`,
  `Papers.arxiv_2302_01904.noPredSeq_add_pellDen_sub_of_odd`,
  `Papers.arxiv_2302_01904.noPredSeq_add_pellDen_sub_of_even`.
- `Papers.arxiv_2302_01904.predTree73Set`, `Papers.arxiv_2302_01904.predTree73Leaves`,
  `Papers.arxiv_2302_01904.setOf_reaches_73_eq_predTree73Set`,
  `Papers.arxiv_2302_01904.predTree73_leaves_eq`,
  `Papers.arxiv_2302_01904.forall_ge_nine_iterate_ne_73`,
  `Papers.arxiv_2302_01904.not_isPeriodicPt_73`.
- `Papers.arxiv_2302_01904.sqrtTwoCollatzMap_iterate_two_of_even_of_even`,
  `Papers.arxiv_2302_01904.sqrtTwoCollatzMap_iterate_two_of_even_of_odd`,
  `Papers.arxiv_2302_01904.sqrtTwoCollatzMap_iterate_two_of_odd_of_even`,
  `Papers.arxiv_2302_01904.sqrtTwoCollatzMap_iterate_two_of_odd_of_odd`.

## Source correspondence

- `templateArxiv.tex` (`arXiv:2302.01904v1`), Section 3 item 1
  (line 243): `predecessorsOf`, `predecessorsOf_def`, `mem_predecessorsOf_iff`,
  `mem_predecessorsOf_pos`, `predecessorsOf_zero`, `predecessorsOf_eq_empty_iff`,
  `sqrtTwoCollatzMap_even_eq_iff_mem_Ico`, `sqrtTwoCollatzMap_even_eq_iff_mem_Icc`,
  `sqrtTwoCollatzMap_odd_eq_iff_mem_Ico`, `sqrtTwoCollatzMap_odd_eq_iff_mem_Icc`,
  `predecessorsOf_eq_empty_iff_half_open_intervals`,
  `predecessorsOf_eq_empty_iff_closed_intervals`,
  `not_exists_pos_predecessor_iff_closed_intervals`, `predecessorFreeCount`,
  `predecessorFreeCount_def`, `predecessorFreeCount_eq_filter_range`,
  `predecessorFreeCount_eq_sub_floor`, `predecessorFreeCount_eq_sub_natSqrt`,
  `predecessorFreeCount_eq_floor`, `predecessorFreeCount_mul_div`,
  `predecessorFreeCount_pow_ten_div`, `predecessorFreeCount_pow_ten_div_le_six`,
  `predecessorFreeCount_pow_one`, `predecessorFreeCount_pow_two`,
  `predecessorFreeCount_pow_three`, `predecessorFreeCount_pow_four`,
  `predecessorFreeCount_pow_five`, `predecessorFreeCount_pow_six`,
  `predecessorFreeCount_table_values`, `tendsto_predecessorFreeCount_div`,
  `hasAsymptoticDensity_predecessorFree`.
- `templateArxiv.tex` (`arXiv:2302.01904v1`), Section 3 item 2
  (lines 244–245) and Section 4 (lines 254, 330–335, 372–379; Figure `ARCFt.png`):
  `sqrtTwoCollatzMap_two_mul`, `sqrtTwoCollatzMap_odd_eq_natSeq`,
  `sqrtTwoCollatzMap_two_mul_of_odd`, `sqrtTwoCollatzMap_div_two_of_even_of_odd`,
  `exists_beatty_partition_of_irrational`, `holderConjugate_sqrt_two`,
  `sqrt_two_beatty_partition`, `natSeq_two_add_sqrt_two`,
  `exists_pos_predecessor_iff_mem_natSeq_sqrt_two`,
  `predecessorsOf_eq_empty_iff_mem_natSeq`, `not_exists_pos_predecessor_iff_exists_natSeq`,
  `predecessorsOf_natSeq_two_mul`, `card_predecessorsOf_natSeq_two_mul`,
  `predecessorsOf_natSeq_two_mul_add_one`, `predecessorsOf_natSeq_two_mul_sub_one`,
  `card_predecessorsOf_natSeq_two_mul_sub_one`, `card_predecessorsOf_eq_one_iff`,
  `card_predecessorsOf_eq_two_iff`, `card_predecessorsOf_le_two`,
  `predecessorsOf_trichotomy`.
- `templateArxiv.tex` (`arXiv:2302.01904v1`), Section 4
  (lines 265–327): `noPredSeq`, `noPredSeq_def`, `noPredSeq_zero`, `noPredSeq_strictMono`,
  `noPredSeq_eq_add`, `noPredSeq_eq_step`, `noPredSeq_initial_nine`, `noPredSeq_initial_diffs`,
  `noPredSeq_succ_sub_mem`, `not_eventuallyPeriodic_noPredSeq_diff`, `pellNum`, `pellNum_zero`,
  `pellNum_one`, `pellNum_add_two`, `pellDen`, `pellDen_zero`, `pellDen_one`, `pellDen_add_two`,
  `pellNum_initial_nine`, `pellDen_initial_nine`, `pell_mutual_succ`, `pell_pattern_hierarchy`,
  `pell_pattern_values`, `pell_sq_sub_two_mul_sq`, `noPredSeq_pellDen_of_odd`,
  `noPredSeq_pellDen_of_even`, `noPredSeq_add_pellDen_sub_of_odd`,
  `noPredSeq_add_pellDen_sub_of_even`, `noPredSeq_add_pellDen_sub_mem`.
- `templateArxiv.tex` (`arXiv:2302.01904v1`), Section 4
  (lines 339–369): `predTree73Set`, `predTree73Set_def`, `card_predTree73Set`,
  `predTree73Leaves`, `predTree73Leaves_def`, `card_predTree73Leaves`,
  `reaches_73_within_eight_of_mem_predTree73Set`, `predecessorsOf_subset_predTree73Set`,
  `mem_predTree73Set_of_map_mem`, `setOf_reaches_73_eq_predTree73Set`, `predTree73_leaves_eq`,
  `forall_ge_nine_iterate_ne_73`, `le_eight_of_iterate_eq_73`, `not_isPeriodicPt_73`.
- `templateArxiv.tex` (`arXiv:2302.01904v1`), Section 4
  (lines 381–407): `sqrtTwoCollatzMap_iterate_two_of_even_of_even`,
  `sqrtTwoCollatzMap_iterate_two_of_even_of_odd`,
  `sqrtTwoCollatzMap_iterate_two_of_odd_of_even`,
  `even_sqrtTwoCollatzMap_iterate_two_of_odd_of_even`,
  `sqrtTwoCollatzMap_iterate_two_of_odd_of_odd`, `two_step_heuristic_odd_prob`,
  `three_step_heuristic_odd_prob`, `conjectured_asymptotic_parity_and_growth`.

## Formalization Notes

None in Sections 3–4 (items 1–2): the empirical truncation relation
$r_{\ell - 1} = \lfloor r_\ell / 10 \rfloor$ noted for $\ell \le 6$ in fact holds universally for
all $\ell \ge 1$ (`predecessorFreeCount_pow_ten_div`), and the 17-node backward predecessor tree
of $m = 73$ marked *"please check for errors!"* is verified to be complete and exact
(`setOf_reaches_73_eq_predTree73Set`, `predTree73_leaves_eq`).
-/

@[expose] public section

open Filter
open scoped Topology

namespace Papers.arxiv_2302_01904

/-! ### 1. Predecessor Finsets, Parity–Beatty Bridge, and Interval Criterion -/

private lemma sqrt_two_pos : 0 < Real.sqrt 2 :=
  Real.sqrt_pos.mpr (by norm_num)

private lemma one_lt_sqrt_two : 1 < Real.sqrt 2 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

private lemma sqrt_two_lt_two : Real.sqrt 2 < 2 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

private lemma mul_sqrt_two_ne_nat {a b : ℕ} (ha : a ≠ 0) :
    (a : ℝ) * Real.sqrt 2 ≠ (b : ℝ) :=
  (irrational_sqrt_two.natCast_mul ha).ne_nat b

private lemma div_sqrt_two_ne_nat {a b : ℕ} (ha : a ≠ 0) :
    (a : ℝ) / Real.sqrt 2 ≠ (b : ℝ) := by
  intro heq
  have hmul : (a : ℝ) = (b : ℝ) * Real.sqrt 2 :=
    (div_eq_iff sqrt_two_pos.ne').mp heq
  rcases eq_or_ne b 0 with rfl | hb
  · simp only [Nat.cast_zero, zero_mul, Nat.cast_eq_zero] at hmul
    exact ha hmul
  · exact mul_sqrt_two_ne_nat hb hmul.symm

private lemma preimage_lt_two_mul_add_three {n m : ℕ} (h : sqrtTwoCollatzMap n = m) :
    n < 2 * m + 3 := by
  rw [sqrtTwoCollatzMap_eq_step] at h
  have hsq := sq_lt_two_mul_succ_sq_of_sqrtTwoCollatzStep_le h.le
  nlinarith

/-- The finite set of $1$-step predecessors $\{n \in \mathbb{N} : f(n) = m\}$ of $m \in \mathbb{N}$
under `sqrtTwoCollatzMap`. Every predecessor satisfies $n < 2m + 3$. -/
noncomputable def predecessorsOf (m : ℕ) : Finset ℕ :=
  (Finset.range (2 * m + 3)).filter fun n ↦ sqrtTwoCollatzMap n = m

lemma predecessorsOf_def (m : ℕ) :
    predecessorsOf m = (Finset.range (2 * m + 3)).filter fun n ↦ sqrtTwoCollatzMap n = m := rfl

/-- Exact membership characterization: $n \in \mathrm{predecessorsOf}(m)$ iff
`sqrtTwoCollatzMap n = m`. -/
@[simp, grind =]
theorem mem_predecessorsOf_iff {m n : ℕ} :
    n ∈ predecessorsOf m ↔ sqrtTwoCollatzMap n = m := by
  rw [predecessorsOf_def, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨preimage_lt_two_mul_add_three h, h⟩⟩

/-- For every positive target $m > 0$, all predecessors $n \in \mathrm{predecessorsOf}(m)$ are
strictly positive, so predecessors in $\mathbb{N}$ and in $\mathbb{N}_{>0}$ coincide. -/
theorem mem_predecessorsOf_pos {m n : ℕ} (hm : 0 < m) (h : n ∈ predecessorsOf m) : 0 < n := by
  rw [mem_predecessorsOf_iff] at h
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [sqrtTwoCollatzMap_zero] at h; omega
  · exact Nat.pos_of_ne_zero hn0

/-- At $m = 0$, the unique natural-number predecessor is $0$ (`predecessorsOf 0 = {0}`). -/
@[simp, grind =]
theorem predecessorsOf_zero : predecessorsOf 0 = {0} := by
  ext n; simp

/-- `predecessorsOf m` is empty iff no natural number maps to $m$ under `sqrtTwoCollatzMap`. -/
theorem predecessorsOf_eq_empty_iff {m : ℕ} :
    predecessorsOf m = ∅ ↔ ∀ n : ℕ, sqrtTwoCollatzMap n ≠ m := by
  simp [Finset.eq_empty_iff_forall_notMem]

/-- Parity–Beatty bridge on even inputs: for every $j \in \mathbb{N}$,
$f(2j) = \lfloor (2j)/\sqrt{2} \rfloor_+ = \lfloor j\sqrt{2} \rfloor_+$. -/
@[simp, grind =]
theorem sqrtTwoCollatzMap_two_mul (j : ℕ) :
    sqrtTwoCollatzMap (2 * j) = Beatty.natSeq (Real.sqrt 2) j := by
  rw [sqrtTwoCollatzMap_of_even (even_two_mul j), Beatty.natSeq_def]
  have hdiv : ((2 * j : ℕ) : ℝ) / Real.sqrt 2 = (j : ℝ) * Real.sqrt 2 := by
    rw [div_eq_iff sqrt_two_pos.ne', mul_assoc, Real.mul_self_sqrt (by norm_num)]
    push_cast; ring
  rw [hdiv]

/-- Parity–Beatty bridge on odd inputs: for every odd $n \in \mathbb{N}$,
$f(n) = \lfloor n\sqrt{2} \rfloor_+$. -/
theorem sqrtTwoCollatzMap_odd_eq_natSeq {n : ℕ} (hn : Odd n) :
    sqrtTwoCollatzMap n = Beatty.natSeq (Real.sqrt 2) n := by
  rw [sqrtTwoCollatzMap_of_odd hn, Beatty.natSeq_def]

/-- Odd/even doubling collision: whenever $u$ is odd, $2u$ has the exact same image as $u$ under
`sqrtTwoCollatzMap`. -/
theorem sqrtTwoCollatzMap_two_mul_of_odd {u : ℕ} (hu : Odd u) :
    sqrtTwoCollatzMap (2 * u) = sqrtTwoCollatzMap u := by
  rw [sqrtTwoCollatzMap_two_mul, sqrtTwoCollatzMap_odd_eq_natSeq hu]

/-- Conversely, if an even predecessor $n$ has odd half $n / 2$, then $n / 2$ is a second (odd)
predecessor of the same target $f(n)$. -/
theorem sqrtTwoCollatzMap_div_two_of_even_of_odd {n : ℕ} (heven : Even n) (hodd : Odd (n / 2)) :
    sqrtTwoCollatzMap (n / 2) = sqrtTwoCollatzMap n := by
  obtain ⟨k, rfl⟩ := heven
  have hdiv : (k + k) / 2 = k := by omega
  rw [hdiv] at hodd ⊢
  rw [← two_mul, sqrtTwoCollatzMap_two_mul_of_odd hodd]

/-- For an even natural number $n$, $f(n) = m$ iff $n \in [m\sqrt{2}, (m + 1)\sqrt{2})$. -/
theorem sqrtTwoCollatzMap_even_eq_iff_mem_Ico {n m : ℕ} (hn : Even n) :
    sqrtTwoCollatzMap n = m ↔
      (n : ℝ) ∈ Set.Ico ((m : ℝ) * Real.sqrt 2) (((m + 1 : ℕ) : ℝ) * Real.sqrt 2) := by
  rw [sqrtTwoCollatzMap_of_even hn,
    Nat.floor_eq_iff (div_nonneg (Nat.cast_nonneg n) sqrt_two_pos.le),
    le_div_iff₀ sqrt_two_pos, div_lt_iff₀ sqrt_two_pos, Set.mem_Ico, Nat.cast_add, Nat.cast_one]

/-- Because $(m + 1)\sqrt{2}$ is irrational for every $m \in \mathbb{N}$, an even natural number
$n$ satisfies $f(n) = m$ iff $n$ belongs to the closed interval $[m\sqrt{2}, (m + 1)\sqrt{2}]$. -/
theorem sqrtTwoCollatzMap_even_eq_iff_mem_Icc {n m : ℕ} (hn : Even n) :
    sqrtTwoCollatzMap n = m ↔
      (n : ℝ) ∈ Set.Icc ((m : ℝ) * Real.sqrt 2) (((m + 1 : ℕ) : ℝ) * Real.sqrt 2) := by
  rw [sqrtTwoCollatzMap_even_eq_iff_mem_Ico hn, Set.mem_Ico, Set.mem_Icc]
  refine and_congr_right fun _ ↦ ⟨le_of_lt, fun hle ↦ lt_of_le_of_ne hle ?_⟩
  exact (mul_sqrt_two_ne_nat (Nat.succ_ne_zero m)).symm

/-- For an odd natural number $n$, $f(n) = m$ iff $n \in [m/\sqrt{2}, (m + 1)/\sqrt{2})$. -/
theorem sqrtTwoCollatzMap_odd_eq_iff_mem_Ico {n m : ℕ} (hn : Odd n) :
    sqrtTwoCollatzMap n = m ↔
      (n : ℝ) ∈ Set.Ico ((m : ℝ) / Real.sqrt 2) (((m + 1 : ℕ) : ℝ) / Real.sqrt 2) := by
  rw [sqrtTwoCollatzMap_of_odd hn,
    Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg n) sqrt_two_pos.le),
    ← div_le_iff₀ sqrt_two_pos, ← lt_div_iff₀ sqrt_two_pos, Set.mem_Ico, Nat.cast_add,
    Nat.cast_one]

/-- Because $(m + 1)/\sqrt{2}$ is irrational for every $m \in \mathbb{N}$, an odd natural number
$n$ satisfies $f(n) = m$ iff $n$ belongs to the closed interval $[m/\sqrt{2}, (m + 1)/\sqrt{2}]$. -/
theorem sqrtTwoCollatzMap_odd_eq_iff_mem_Icc {n m : ℕ} (hn : Odd n) :
    sqrtTwoCollatzMap n = m ↔
      (n : ℝ) ∈ Set.Icc ((m : ℝ) / Real.sqrt 2) (((m + 1 : ℕ) : ℝ) / Real.sqrt 2) := by
  rw [sqrtTwoCollatzMap_odd_eq_iff_mem_Ico hn, Set.mem_Ico, Set.mem_Icc]
  refine and_congr_right fun _ ↦ ⟨le_of_lt, fun hle ↦ lt_of_le_of_ne hle ?_⟩
  exact (div_sqrt_two_ne_nat (Nat.succ_ne_zero m)).symm

/-- **Half-open interval criterion for predecessor-free numbers**: for every $m \in \mathbb{N}$,
`predecessorsOf m = ∅` iff $[m\sqrt{2}, (m + 1)\sqrt{2})$ contains no even natural number and
$[m/\sqrt{2}, (m + 1)/\sqrt{2})$ contains no odd natural number. -/
theorem predecessorsOf_eq_empty_iff_half_open_intervals {m : ℕ} :
    predecessorsOf m = ∅ ↔
      (∀ n : ℕ, Even n →
        (n : ℝ) ∉ Set.Ico ((m : ℝ) * Real.sqrt 2) (((m + 1 : ℕ) : ℝ) * Real.sqrt 2)) ∧
      (∀ n : ℕ, Odd n →
        (n : ℝ) ∉ Set.Ico ((m : ℝ) / Real.sqrt 2) (((m + 1 : ℕ) : ℝ) / Real.sqrt 2)) := by
  rw [predecessorsOf_eq_empty_iff]
  refine ⟨fun h ↦ ⟨fun n hn hmem ↦ h n ((sqrtTwoCollatzMap_even_eq_iff_mem_Ico hn).mpr hmem),
      fun n hn hmem ↦ h n ((sqrtTwoCollatzMap_odd_eq_iff_mem_Ico hn).mpr hmem)⟩, ?_⟩
  rintro ⟨hev, hodd⟩ n heq
  rcases Nat.even_or_odd n with hn | hn
  · exact hev n hn ((sqrtTwoCollatzMap_even_eq_iff_mem_Ico hn).mp heq)
  · exact hodd n hn ((sqrtTwoCollatzMap_odd_eq_iff_mem_Ico hn).mp heq)

/-- **Closed-interval criterion for predecessor-free numbers**: for every $m \in \mathbb{N}$,
`predecessorsOf m = ∅` iff $[m\sqrt{2}, (m + 1)\sqrt{2}]$ contains no even natural number and
$[m/\sqrt{2}, (m + 1)/\sqrt{2}]$ contains no odd natural number. -/
theorem predecessorsOf_eq_empty_iff_closed_intervals {m : ℕ} :
    predecessorsOf m = ∅ ↔
      (∀ n : ℕ, Even n →
        (n : ℝ) ∉ Set.Icc ((m : ℝ) * Real.sqrt 2) (((m + 1 : ℕ) : ℝ) * Real.sqrt 2)) ∧
      (∀ n : ℕ, Odd n →
        (n : ℝ) ∉ Set.Icc ((m : ℝ) / Real.sqrt 2) (((m + 1 : ℕ) : ℝ) / Real.sqrt 2)) := by
  rw [predecessorsOf_eq_empty_iff]
  refine ⟨fun h ↦ ⟨fun n hn hmem ↦ h n ((sqrtTwoCollatzMap_even_eq_iff_mem_Icc hn).mpr hmem),
      fun n hn hmem ↦ h n ((sqrtTwoCollatzMap_odd_eq_iff_mem_Icc hn).mpr hmem)⟩, ?_⟩
  rintro ⟨hev, hodd⟩ n heq
  rcases Nat.even_or_odd n with hn | hn
  · exact hev n hn ((sqrtTwoCollatzMap_even_eq_iff_mem_Icc hn).mp heq)
  · exact hodd n hn ((sqrtTwoCollatzMap_odd_eq_iff_mem_Icc hn).mp heq)

/-- Positive-integer predecessor formulation of the closed-interval criterion for $m > 0$ (whereas
$m = 0$ has no positive predecessor even though $0 \in [0, \sqrt{2}]$ is even). -/
theorem not_exists_pos_predecessor_iff_closed_intervals {m : ℕ} (hm : 0 < m) :
    (¬ ∃ n > 0, sqrtTwoCollatzMap n = m) ↔
      (∀ n : ℕ, Even n →
        (n : ℝ) ∉ Set.Icc ((m : ℝ) * Real.sqrt 2) (((m + 1 : ℕ) : ℝ) * Real.sqrt 2)) ∧
      (∀ n : ℕ, Odd n →
        (n : ℝ) ∉ Set.Icc ((m : ℝ) / Real.sqrt 2) (((m + 1 : ℕ) : ℝ) / Real.sqrt 2)) := by
  rw [← predecessorsOf_eq_empty_iff_closed_intervals, predecessorsOf_eq_empty_iff]
  refine ⟨fun h n heq ↦ ?_, fun h ⟨n, _, heq⟩ ↦ h n heq⟩
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [sqrtTwoCollatzMap_zero] at heq; omega
  · exact h ⟨n, Nat.pos_of_ne_zero hn0, heq⟩

/-! ### 2. Rayleigh–Beatty Theorem and Complete Predecessor Trichotomy -/

/-- **Rayleigh–Beatty Theorem**: for every irrational $r > 1$, there exists $s > 1$ such that the
positive Beatty sequences `Beatty.natSeq r` and `Beatty.natSeq s` are disjoint and partition
$\mathbb{N}_{>0}$, with each positive integer occurring at a unique positive index. -/
theorem exists_beatty_partition_of_irrational {r : ℝ} (hr1 : 1 < r) (hr : Irrational r) :
    ∃ s : ℝ, 1 < s ∧
      Disjoint (Beatty.natSeq r '' Set.Ioi 0) (Beatty.natSeq s '' Set.Ioi 0) ∧
      Beatty.natSeq r '' Set.Ioi 0 ∪ Beatty.natSeq s '' Set.Ioi 0 = Set.Ioi 0 ∧
      ∀ m : ℕ, 0 < m → ∃! k : ℕ, 0 < k ∧ (Beatty.natSeq r k = m ∨ Beatty.natSeq s k = m) := by
  have hrs : r.HolderConjugate (Real.conjExponent r) := Real.HolderConjugate.conjExponent hr1
  exact ⟨Real.conjExponent r, hrs.symm.lt, Beatty.disjoint_natSeq_pos hrs hr,
    Beatty.natSeq_pos_union hrs hr, fun _ hm ↦ Beatty.existsUnique_natSeq_pos hrs hr hm⟩

/-- Real Hölder conjugacy of $(\sqrt{2}, 2 + \sqrt{2})$:
$1 / \sqrt{2} + 1 / (2 + \sqrt{2}) = 1$. -/
theorem holderConjugate_sqrt_two : (Real.sqrt 2).HolderConjugate (2 + Real.sqrt 2) := by
  have hpos : 0 < Real.sqrt 2 := sqrt_two_pos
  refine ⟨?_, hpos, by linarith⟩
  rw [inv_one]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hne1 : Real.sqrt 2 ≠ 0 := hpos.ne'
  have hne2 : 2 + Real.sqrt 2 ≠ 0 := by linarith
  field_simp [hne1, hne2]
  linarith

/-- Complementary Beatty partition of $\mathbb{N}_{>0}$ into
$\{\lfloor n\sqrt{2} \rfloor_+ : n \ge 1\}$ and
$\{\lfloor n(2 + \sqrt{2}) \rfloor_+ : n \ge 1\}$. -/
theorem sqrt_two_beatty_partition :
    Disjoint (Beatty.natSeq (Real.sqrt 2) '' Set.Ioi 0)
        (Beatty.natSeq (2 + Real.sqrt 2) '' Set.Ioi 0) ∧
      Beatty.natSeq (Real.sqrt 2) '' Set.Ioi 0 ∪
        Beatty.natSeq (2 + Real.sqrt 2) '' Set.Ioi 0 = Set.Ioi 0 :=
  ⟨Beatty.disjoint_natSeq_pos holderConjugate_sqrt_two irrational_sqrt_two,
    Beatty.natSeq_pos_union holderConjugate_sqrt_two irrational_sqrt_two⟩

/-- Shift identity $\lfloor n(2 + \sqrt{2}) \rfloor_+ = 2n + \lfloor n\sqrt{2} \rfloor_+$ for all
$n \in \mathbb{N}$. -/
theorem natSeq_two_add_sqrt_two (n : ℕ) :
    Beatty.natSeq (2 + Real.sqrt 2) n = 2 * n + Beatty.natSeq (Real.sqrt 2) n := by
  rw [Beatty.natSeq_def, Beatty.natSeq_def, mul_add]
  have hcast : (n : ℝ) * 2 = ((2 * n : ℕ) : ℝ) := by push_cast; ring
  rw [hcast, add_comm ((2 * n : ℕ) : ℝ),
    Nat.floor_add_natCast (mul_nonneg (Nat.cast_nonneg n) sqrt_two_pos.le), add_comm]

/-- For $m > 0$, `predecessorsOf m = ∅` iff $m$ has no positive predecessor under
`sqrtTwoCollatzMap`. -/
theorem predecessorsOf_eq_empty_iff_not_exists_pos {m : ℕ} (hm : 0 < m) :
    predecessorsOf m = ∅ ↔ ¬ ∃ k > 0, sqrtTwoCollatzMap k = m := by
  rw [predecessorsOf_eq_empty_iff]
  refine ⟨fun h ⟨k, _, heq⟩ ↦ h k heq, fun h n heq ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [sqrtTwoCollatzMap_zero] at heq; omega
  · exact h ⟨n, Nat.pos_of_ne_zero hn0, heq⟩

/-- A natural number $m$ admits a positive predecessor under `sqrtTwoCollatzMap` if and only if
$m = \lfloor j\sqrt{2} \rfloor_+$ for some $j > 0$. -/
theorem exists_pos_predecessor_iff_mem_natSeq_sqrt_two {m : ℕ} :
    (∃ n > 0, sqrtTwoCollatzMap n = m) ↔ m ∈ Beatty.natSeq (Real.sqrt 2) '' Set.Ioi 0 := by
  constructor
  · rintro ⟨n, hn, rfl⟩
    rcases Nat.even_or_odd n with ⟨j, rfl⟩ | hodd
    · exact ⟨j, Set.mem_Ioi.mpr (by omega), by rw [← two_mul, sqrtTwoCollatzMap_two_mul]⟩
    · exact ⟨n, Set.mem_Ioi.mpr hn, (sqrtTwoCollatzMap_odd_eq_natSeq hodd).symm⟩
  · rintro ⟨j, hj, rfl⟩
    have hj0 : 0 < j := Set.mem_Ioi.mp hj
    exact ⟨2 * j, by omega, sqrtTwoCollatzMap_two_mul j⟩

/-- **Characterization of predecessor-free numbers**: for every $m \in \mathbb{N}$,
`predecessorsOf m = ∅` if and only if $m = \lfloor n(2 + \sqrt{2}) \rfloor_+$ for some $n > 0$. -/
theorem predecessorsOf_eq_empty_iff_mem_natSeq {m : ℕ} :
    predecessorsOf m = ∅ ↔ ∃ n > 0, Beatty.natSeq (2 + Real.sqrt 2) n = m := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp only [predecessorsOf_zero, Finset.singleton_ne_empty, false_iff]
    rintro ⟨n, hn, heq⟩
    have hpos := Beatty.natSeq_pos (r := 2 + Real.sqrt 2) (by have := sqrt_two_pos; linarith) hn
    omega
  · have hm : 0 < m := Nat.pos_of_ne_zero hm0
    rw [predecessorsOf_eq_empty_iff_not_exists_pos hm,
      exists_pos_predecessor_iff_mem_natSeq_sqrt_two]
    obtain ⟨hdisj, hunion⟩ := sqrt_two_beatty_partition
    constructor
    · intro hnot
      have hmem : m ∈ Beatty.natSeq (Real.sqrt 2) '' Set.Ioi 0 ∪
          Beatty.natSeq (2 + Real.sqrt 2) '' Set.Ioi 0 := by rw [hunion]; exact hm
      exact hmem.resolve_left hnot
    · rintro ⟨n, hn, rfl⟩ hr
      exact Set.disjoint_left.mp hdisj hr ⟨n, hn, rfl⟩

/-- Including $n = 0$ characterizes all $m \in \mathbb{N}$ having no *positive* predecessor:
$(\neg \exists k > 0, f(k) = m) \iff \exists n \in \mathbb{N}, \lfloor n(2 + \sqrt{2}) \rfloor_+ =
m$. -/
theorem not_exists_pos_predecessor_iff_exists_natSeq {m : ℕ} :
    (¬ ∃ k > 0, sqrtTwoCollatzMap k = m) ↔ ∃ n : ℕ, Beatty.natSeq (2 + Real.sqrt 2) n = m := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp only [sqrtTwoCollatzMap_eq_zero_iff]
    exact ⟨fun _ ↦ ⟨0, Beatty.natSeq_zero _⟩, fun _ ⟨k, hk, hk0⟩ ↦ by omega⟩
  · have hm : 0 < m := Nat.pos_of_ne_zero hm0
    rw [← predecessorsOf_eq_empty_iff_not_exists_pos hm, predecessorsOf_eq_empty_iff_mem_natSeq]
    refine ⟨fun ⟨n, _, hn⟩ ↦ ⟨n, hn⟩, fun ⟨n, hn⟩ ↦ ⟨n, ?_, hn⟩⟩
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [Beatty.natSeq_zero] at hn; omega
    · exact Nat.pos_of_ne_zero hn0

/-- **Single-predecessor formula**: every number of the form $\lfloor 2k\sqrt{2} \rfloor_+$ has
unique predecessor $4k$ (`predecessorsOf ⌊2k√2⌋₊ = {4k}`). -/
@[simp, grind =]
theorem predecessorsOf_natSeq_two_mul (k : ℕ) :
    predecessorsOf (Beatty.natSeq (Real.sqrt 2) (2 * k)) = {4 * k} := by
  have hinj := Beatty.natSeq_injective one_lt_sqrt_two
  ext n
  rw [mem_predecessorsOf_iff, Finset.mem_singleton]
  rcases Nat.even_or_odd n with ⟨j, rfl⟩ | hodd
  · rw [← two_mul, sqrtTwoCollatzMap_two_mul, hinj.eq_iff]; omega
  · rw [sqrtTwoCollatzMap_odd_eq_natSeq hodd, hinj.eq_iff]; obtain ⟨i, rfl⟩ := hodd; omega

/-- Every number of the form $\lfloor 2k\sqrt{2} \rfloor_+$ has predecessor count $1$. -/
theorem card_predecessorsOf_natSeq_two_mul (k : ℕ) :
    (predecessorsOf (Beatty.natSeq (Real.sqrt 2) (2 * k))).card = 1 := by
  rw [predecessorsOf_natSeq_two_mul, Finset.card_singleton]

/-- **Two-predecessor formula ($2k + 1$ form)**: for every $k \in \mathbb{N}$,
$\lfloor (2k + 1)\sqrt{2} \rfloor_+$ has exact predecessor set $\{2k + 1, 4k + 2\}$. -/
@[simp, grind =]
theorem predecessorsOf_natSeq_two_mul_add_one (k : ℕ) :
    predecessorsOf (Beatty.natSeq (Real.sqrt 2) (2 * k + 1)) = {2 * k + 1, 4 * k + 2} := by
  have hinj := Beatty.natSeq_injective one_lt_sqrt_two
  ext n
  rw [mem_predecessorsOf_iff, Finset.mem_insert, Finset.mem_singleton]
  rcases Nat.even_or_odd n with ⟨j, rfl⟩ | hodd
  · rw [← two_mul, sqrtTwoCollatzMap_two_mul, hinj.eq_iff]; omega
  · rw [sqrtTwoCollatzMap_odd_eq_natSeq hodd, hinj.eq_iff]; obtain ⟨i, rfl⟩ := hodd; omega

/-- **Two-predecessor formula ($2k - 1$ form)**: for every $k \ge 1$,
$\lfloor (2k - 1)\sqrt{2} \rfloor_+$ has exact predecessor set $\{2k - 1, 4k - 2\}$. -/
theorem predecessorsOf_natSeq_two_mul_sub_one {k : ℕ} (hk : 1 ≤ k) :
    predecessorsOf (Beatty.natSeq (Real.sqrt 2) (2 * k - 1)) = {2 * k - 1, 4 * k - 2} := by
  rw [show 2 * k - 1 = 2 * (k - 1) + 1 by omega, show 4 * k - 2 = 4 * (k - 1) + 2 by omega,
    predecessorsOf_natSeq_two_mul_add_one]

/-- For every $k \ge 1$, $\lfloor (2k - 1)\sqrt{2} \rfloor_+$ has exact predecessor count $2$. -/
theorem card_predecessorsOf_natSeq_two_mul_sub_one {k : ℕ} (hk : 1 ≤ k) :
    (predecessorsOf (Beatty.natSeq (Real.sqrt 2) (2 * k - 1))).card = 2 := by
  rw [predecessorsOf_natSeq_two_mul_sub_one hk, Finset.card_pair (by omega)]

/-- Exact characterization of numbers with $1$ predecessor: `(predecessorsOf m).card = 1` iff
$m = \lfloor 2k\sqrt{2} \rfloor_+$ for some $k \in \mathbb{N}$ (with $k > 0$ when $m > 0$). -/
theorem card_predecessorsOf_eq_one_iff {m : ℕ} :
    (predecessorsOf m).card = 1 ↔ ∃ k : ℕ, Beatty.natSeq (Real.sqrt 2) (2 * k) = m := by
  refine ⟨fun hcard ↦ ?_, fun ⟨k, hk⟩ ↦ hk ▸ card_predecessorsOf_natSeq_two_mul k⟩
  rcases eq_or_ne m 0 with rfl | hm0
  · exact ⟨0, by simp⟩
  · have hne : predecessorsOf m ≠ ∅ := fun he ↦ by rw [he, Finset.card_empty] at hcard; omega
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    obtain ⟨j, _, hjm⟩ := exists_pos_predecessor_iff_mem_natSeq_sqrt_two.mp
      ⟨x, mem_predecessorsOf_pos (Nat.pos_of_ne_zero hm0) hx, mem_predecessorsOf_iff.mp hx⟩
    subst hjm
    rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k, by rw [two_mul]⟩
    · rw [predecessorsOf_natSeq_two_mul_add_one, Finset.card_pair (by omega)] at hcard; omega

/-- Exact characterization of numbers with $2$ predecessors: `(predecessorsOf m).card = 2` iff
$m = \lfloor (2k - 1)\sqrt{2} \rfloor_+$ for some $k \ge 1$. -/
theorem card_predecessorsOf_eq_two_iff {m : ℕ} :
    (predecessorsOf m).card = 2 ↔ ∃ k ≥ 1, Beatty.natSeq (Real.sqrt 2) (2 * k - 1) = m := by
  refine ⟨fun hcard ↦ ?_, fun ⟨k, hk, heq⟩ ↦ heq ▸ card_predecessorsOf_natSeq_two_mul_sub_one hk⟩
  rcases eq_or_ne m 0 with rfl | hm0
  · simp at hcard
  · have hne : predecessorsOf m ≠ ∅ := fun he ↦ by rw [he, Finset.card_empty] at hcard; omega
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    obtain ⟨j, _, hjm⟩ := exists_pos_predecessor_iff_mem_natSeq_sqrt_two.mp
      ⟨x, mem_predecessorsOf_pos (Nat.pos_of_ne_zero hm0) hx, mem_predecessorsOf_iff.mp hx⟩
    subst hjm
    rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [← two_mul, card_predecessorsOf_natSeq_two_mul] at hcard; omega
    · refine ⟨k + 1, by omega, ?_⟩
      rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega]

/-- Every natural number has at most $2$ predecessors under `sqrtTwoCollatzMap`. -/
theorem card_predecessorsOf_le_two (m : ℕ) : (predecessorsOf m).card ≤ 2 := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · by_cases hempty : predecessorsOf m = ∅
    · simp [hempty]
    · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      obtain ⟨j, _, hjm⟩ := exists_pos_predecessor_iff_mem_natSeq_sqrt_two.mp
        ⟨x, mem_predecessorsOf_pos (Nat.pos_of_ne_zero hm0) hx, mem_predecessorsOf_iff.mp hx⟩
      subst hjm
      rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rw [← two_mul, card_predecessorsOf_natSeq_two_mul]; omega
      · rw [predecessorsOf_natSeq_two_mul_add_one, Finset.card_pair (by omega)]

/-- **Complete Predecessor Trichotomy on $\mathbb{N}_{>0}$**: every positive integer $m > 0$ falls
into one of three mutually exclusive cases:
1. $m = \lfloor n(2 + \sqrt{2}) \rfloor_+$ ($n \ge 1$) with `predecessorsOf m = ∅` (card $0$);
2. $m = \lfloor 2k\sqrt{2} \rfloor_+$ ($k \ge 1$) with `predecessorsOf m = {4k}` (card $1$);
3. $m = \lfloor (2k - 1)\sqrt{2} \rfloor_+$ ($k \ge 1$) with
   `predecessorsOf m = {2k - 1, 4k - 2}` (card $2$). -/
theorem predecessorsOf_trichotomy {m : ℕ} (hm : 0 < m) :
    ((∃ n > 0, m = Beatty.natSeq (2 + Real.sqrt 2) n) ∧ predecessorsOf m = ∅) ∨
    ((∃ k > 0, m = Beatty.natSeq (Real.sqrt 2) (2 * k)) ∧ (predecessorsOf m).card = 1) ∨
    ((∃ k ≥ 1, m = Beatty.natSeq (Real.sqrt 2) (2 * k - 1)) ∧ (predecessorsOf m).card = 2) := by
  by_cases hempty : predecessorsOf m = ∅
  · obtain ⟨n, hn, rfl⟩ := predecessorsOf_eq_empty_iff_mem_natSeq.mp hempty
    exact Or.inl ⟨⟨n, hn, rfl⟩, hempty⟩
  · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    obtain ⟨j, hj, hjm⟩ := exists_pos_predecessor_iff_mem_natSeq_sqrt_two.mp
      ⟨x, mem_predecessorsOf_pos hm hx, mem_predecessorsOf_iff.mp hx⟩
    have hj0 : 0 < j := Set.mem_Ioi.mp hj
    subst hjm
    rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · refine Or.inr (Or.inl ⟨⟨k, by omega, by rw [two_mul]⟩, ?_⟩)
      rw [← two_mul, card_predecessorsOf_natSeq_two_mul]
    · refine Or.inr (Or.inr ⟨⟨k + 1, by omega, ?_⟩, ?_⟩)
      · rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
      · rw [predecessorsOf_natSeq_two_mul_add_one, Finset.card_pair (by omega)]

/-! ### 3. Counting Formula, Empirical Table $r_\ell$, and Universal Decimal-Truncation Law -/

/-- Count $r(M) = \lvert \{0 < m < M : \mathrm{predecessorsOf}(m) = \emptyset\} \rvert$ of
predecessor-free positive integers strictly below $M$. -/
noncomputable def predecessorFreeCount (M : ℕ) : ℕ :=
  ((Finset.Ico 1 M).filter fun m ↦ predecessorsOf m = ∅).card

lemma predecessorFreeCount_def (M : ℕ) :
    predecessorFreeCount M = ((Finset.Ico 1 M).filter fun m ↦ predecessorsOf m = ∅).card := rfl

/-- Because $0 \in \mathrm{predecessorsOf}(0) \ne \emptyset$, filtering `Finset.range M` gives the
exact same count as filtering `Finset.Ico 1 M`. -/
theorem predecessorFreeCount_eq_filter_range (M : ℕ) :
    predecessorFreeCount M = ((Finset.range M).filter fun m ↦ predecessorsOf m = ∅).card := by
  rw [predecessorFreeCount_def]
  congr 1; ext m
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range]
  refine ⟨fun ⟨⟨_, h2⟩, he⟩ ↦ ⟨h2, he⟩, fun ⟨h2, he⟩ ↦ ⟨⟨?_, h2⟩, he⟩⟩
  rcases eq_or_ne m 0 with rfl | hm0
  · simp at he
  · omega

/-- Exact closed-form count via real floor: for every $M \ge 1$,
`predecessorFreeCount M = M - 1 - ⌊M / √2⌋₊`. -/
theorem predecessorFreeCount_eq_sub_floor {M : ℕ} (hM : 0 < M) :
    predecessorFreeCount M = M - 1 - ⌊(M : ℝ) / Real.sqrt 2⌋₊ := by
  rw [predecessorFreeCount_def]
  set q := ⌊(M : ℝ) / Real.sqrt 2⌋₊
  have hpart := Finset.card_filter_add_card_filter_not (s := Finset.Ico 1 M)
    (p := fun m ↦ predecessorsOf m = ∅)
  have himg : ((Finset.Ico 1 M).filter fun m ↦ ¬ predecessorsOf m = ∅) =
      (Finset.Icc 1 q).image (Beatty.natSeq (Real.sqrt 2)) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hm1, hmM⟩, hne⟩
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      obtain ⟨j, hj, rfl⟩ := exists_pos_predecessor_iff_mem_natSeq_sqrt_two.mp
        ⟨x, mem_predecessorsOf_pos hm1 hx, mem_predecessorsOf_iff.mp hx⟩
      refine ⟨j, ⟨hj, ?_⟩, rfl⟩
      rw [Nat.le_floor_iff (div_nonneg (Nat.cast_nonneg M) sqrt_two_pos.le),
        le_div_iff₀ sqrt_two_pos]
      have hlt : (j : ℝ) * Real.sqrt 2 < (Beatty.natSeq (Real.sqrt 2) j : ℝ) + 1 := by
        rw [Beatty.natSeq_def]; exact Nat.lt_floor_add_one _
      have hleM : (Beatty.natSeq (Real.sqrt 2) j : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hmM
      exact hlt.le.trans hleM
    · rintro ⟨j, ⟨hj1, hjq⟩, rfl⟩
      have hpos : 1 ≤ Beatty.natSeq (Real.sqrt 2) j :=
        Beatty.natSeq_pos one_lt_sqrt_two.le hj1
      have hdiv_nn : 0 ≤ (M : ℝ) / Real.sqrt 2 :=
        div_nonneg (Nat.cast_nonneg M) sqrt_two_pos.le
      have hle_M : (j : ℝ) * Real.sqrt 2 ≤ (M : ℝ) :=
        (le_div_iff₀ sqrt_two_pos).mp ((Nat.cast_le.mpr hjq).trans (Nat.floor_le hdiv_nn))
      have hlt_M : (j : ℝ) * Real.sqrt 2 < (M : ℝ) :=
        lt_of_le_of_ne hle_M (mul_sqrt_two_ne_nat (by omega))
      have hfl_nn : 0 ≤ (j : ℝ) * Real.sqrt 2 := mul_nonneg (Nat.cast_nonneg j) sqrt_two_pos.le
      have hnat_lt : Beatty.natSeq (Real.sqrt 2) j < M := by
        rw [Beatty.natSeq_def]
        exact (Nat.cast_lt (α := ℝ)).mp ((Nat.floor_le hfl_nn).trans_lt hlt_M)
      refine ⟨⟨hpos, hnat_lt⟩, Finset.nonempty_iff_ne_empty.mp ⟨2 * j, ?_⟩⟩
      rw [mem_predecessorsOf_iff, sqrtTwoCollatzMap_two_mul]
  have hcard_img : ((Finset.Ico 1 M).filter fun m ↦ ¬ predecessorsOf m = ∅).card = q := by
    rw [himg, Finset.card_image_of_injective _ (Beatty.natSeq_injective one_lt_sqrt_two),
      Nat.card_Icc]
    omega
  rw [hcard_img, Nat.card_Ico] at hpart
  omega

/-- Exact integer-square-root closed form: for every $M \ge 1$,
`predecessorFreeCount M = M - 1 - Nat.sqrt (M ^ 2 / 2)`. -/
theorem predecessorFreeCount_eq_sub_natSqrt {M : ℕ} (hM : 0 < M) :
    predecessorFreeCount M = M - 1 - Nat.sqrt (M ^ 2 / 2) := by
  rw [predecessorFreeCount_eq_sub_floor hM, floor_div_sqrt_two_eq_natSqrt]

/-- Exact single-floor closed form: for every $M \ge 1$,
`predecessorFreeCount M = ⌊M (1 - 1 / √2)⌋₊`. -/
theorem predecessorFreeCount_eq_floor {M : ℕ} (hM : 0 < M) :
    predecessorFreeCount M = ⌊(M : ℝ) * (1 - 1 / Real.sqrt 2)⌋₊ := by
  rw [predecessorFreeCount_eq_sub_floor hM]
  set q := ⌊(M : ℝ) / Real.sqrt 2⌋₊
  have hdiv_nn : 0 ≤ (M : ℝ) / Real.sqrt 2 := div_nonneg (Nat.cast_nonneg M) sqrt_two_pos.le
  have hdiv_lt_M : (M : ℝ) / Real.sqrt 2 < (M : ℝ) :=
    div_lt_self (Nat.cast_pos.mpr hM) one_lt_sqrt_two
  have hq_lt_M : q < M := (Nat.cast_lt (α := ℝ)).mp ((Nat.floor_le hdiv_nn).trans_lt hdiv_lt_M)
  have hq_lt : (q : ℝ) < (M : ℝ) / Real.sqrt 2 :=
    lt_of_le_of_ne (Nat.floor_le hdiv_nn) (div_sqrt_two_ne_nat hM.ne').symm
  have hlt_q1 : (M : ℝ) / Real.sqrt 2 < (q : ℝ) + 1 := Nat.lt_floor_add_one _
  have hval : (M : ℝ) * (1 - 1 / Real.sqrt 2) = (M : ℝ) - (M : ℝ) / Real.sqrt 2 := by ring
  symm
  rw [Nat.floor_eq_iff (by linarith), hval]
  have hcast : ((M - 1 - q : ℕ) : ℝ) = (M : ℝ) - 1 - (q : ℝ) := by
    rw [Nat.cast_sub (by omega : q ≤ M - 1), Nat.cast_sub hM, Nat.cast_one]
  rw [hcast]
  constructor <;> linarith

/-- **Universal Radix-Truncation Theorem**: for all $M > 0$ and $d > 0$,
`predecessorFreeCount (d * M) / d = predecessorFreeCount M`. -/
theorem predecessorFreeCount_mul_div {M d : ℕ} (hM : 0 < M) (hd : 0 < d) :
    predecessorFreeCount (d * M) / d = predecessorFreeCount M := by
  rw [predecessorFreeCount_eq_floor (Nat.mul_pos hd hM), predecessorFreeCount_eq_floor hM]
  set β : ℝ := 1 - 1 / Real.sqrt 2
  have hβ : 0 ≤ β := by
    have h1 : 1 / Real.sqrt 2 ≤ 1 := (div_le_one sqrt_two_pos).mpr one_lt_sqrt_two.le
    dsimp [β]; linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hiff : ∀ k : ℕ, k ≤ ⌊((d * M : ℕ) : ℝ) * β⌋₊ / d ↔ k ≤ ⌊(M : ℝ) * β⌋₊ := fun k ↦ by
    rw [Nat.le_div_iff_mul_le hd,
      Nat.le_floor_iff (mul_nonneg (Nat.cast_nonneg _) hβ),
      Nat.le_floor_iff (mul_nonneg (Nat.cast_nonneg _) hβ)]
    have hmul : ((d * M : ℕ) : ℝ) * β = (d : ℝ) * ((M : ℝ) * β) := by push_cast; ring
    have hkm : ((k * d : ℕ) : ℝ) = (d : ℝ) * (k : ℝ) := by push_cast; ring
    rw [hmul, hkm, mul_le_mul_iff_right₀ hd_pos]
  exact le_antisymm ((hiff _).mp le_rfl) ((hiff _).mpr le_rfl)

/-- **Universal Decimal-Truncation Theorem**: the empirical relation
$r_{\ell - 1} = \lfloor r_\ell / 10 \rfloor$ observed for $\ell \le 6$ in fact holds for **every**
$\ell \ge 1$. -/
theorem predecessorFreeCount_pow_ten_div (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    predecessorFreeCount (10 ^ ℓ) / 10 = predecessorFreeCount (10 ^ (ℓ - 1)) := by
  have hpow : 10 ^ ℓ = 10 * 10 ^ (ℓ - 1) := by
    conv_lhs => rw [show ℓ = (ℓ - 1) + 1 by omega, pow_succ, mul_comm]
  rw [hpow]
  exact predecessorFreeCount_mul_div (by positivity) (by omega)

/-- Specialization of decimal truncation to the range $\ell \in \{2, 3, 4, 5, 6\}$. -/
theorem predecessorFreeCount_pow_ten_div_le_six :
    ∀ ℓ ∈ ({2, 3, 4, 5, 6} : Finset ℕ),
      predecessorFreeCount (10 ^ (ℓ - 1)) = predecessorFreeCount (10 ^ ℓ) / 10 := by
  intro ℓ hℓ
  simp only [Finset.mem_insert, Finset.mem_singleton] at hℓ
  exact (predecessorFreeCount_pow_ten_div ℓ (by omega)).symm

private lemma natSqrt_eq_of_sq_bounds {x s : ℕ} (hlo : s * s ≤ x) (hhi : x < (s + 1) * (s + 1)) :
    Nat.sqrt x = s := by
  refine le_antisymm ?_ (Nat.le_sqrt.mpr hlo)
  by_contra hgt
  have hge : s + 1 ≤ Nat.sqrt x := by omega
  exact ((Nat.mul_le_mul hge hge).trans (Nat.sqrt_le x)).not_gt hhi

/-- Exact count $r_1 = 2$ of predecessor-free positive integers below $10^1$. -/
theorem predecessorFreeCount_pow_one : predecessorFreeCount (10 ^ 1) = 2 := by
  rw [predecessorFreeCount_eq_sub_natSqrt (by norm_num),
    natSqrt_eq_of_sq_bounds (s := 7) (by norm_num) (by norm_num)]
  norm_num

/-- Exact count $r_2 = 29$ of predecessor-free positive integers below $10^2$. -/
theorem predecessorFreeCount_pow_two : predecessorFreeCount (10 ^ 2) = 29 := by
  rw [predecessorFreeCount_eq_sub_natSqrt (by norm_num),
    natSqrt_eq_of_sq_bounds (s := 70) (by norm_num) (by norm_num)]
  norm_num

/-- Exact count $r_3 = 292$ of predecessor-free positive integers below $10^3$. -/
theorem predecessorFreeCount_pow_three : predecessorFreeCount (10 ^ 3) = 292 := by
  rw [predecessorFreeCount_eq_sub_natSqrt (by norm_num),
    natSqrt_eq_of_sq_bounds (s := 707) (by norm_num) (by norm_num)]
  norm_num

/-- Exact count $r_4 = 2928$ of predecessor-free positive integers below $10^4$. -/
theorem predecessorFreeCount_pow_four : predecessorFreeCount (10 ^ 4) = 2928 := by
  rw [predecessorFreeCount_eq_sub_natSqrt (by norm_num),
    natSqrt_eq_of_sq_bounds (s := 7071) (by norm_num) (by norm_num)]
  norm_num

/-- Exact count $r_5 = 29289$ of predecessor-free positive integers below $10^5$. -/
theorem predecessorFreeCount_pow_five : predecessorFreeCount (10 ^ 5) = 29289 := by
  rw [predecessorFreeCount_eq_sub_natSqrt (by norm_num),
    natSqrt_eq_of_sq_bounds (s := 70710) (by norm_num) (by norm_num)]
  norm_num

/-- Exact count $r_6 = 292893$ of predecessor-free positive integers below $10^6$. -/
theorem predecessorFreeCount_pow_six : predecessorFreeCount (10 ^ 6) = 292893 := by
  rw [predecessorFreeCount_eq_sub_natSqrt (by norm_num),
    natSqrt_eq_of_sq_bounds (s := 707106) (by norm_num) (by norm_num)]
  norm_num

/-- Combined verification of all six empirical counts
$r_1, \dots, r_6 = 2, 29, 292, 2928, 29289, 292893$. -/
theorem predecessorFreeCount_table_values :
    [1, 2, 3, 4, 5, 6].map (fun ℓ ↦ predecessorFreeCount (10 ^ ℓ)) =
      [2, 29, 292, 2928, 29289, 292893] := by
  simp only [List.map_cons, List.map_nil, predecessorFreeCount_pow_one,
    predecessorFreeCount_pow_two, predecessorFreeCount_pow_three, predecessorFreeCount_pow_four,
    predecessorFreeCount_pow_five, predecessorFreeCount_pow_six]

/-- Asymptotic convergence $\mathrm{predecessorFreeCount}(M) / M \to 1 - 1 / \sqrt{2}$ as
$M \to \infty$. -/
theorem tendsto_predecessorFreeCount_div :
    Filter.Tendsto (fun M : ℕ ↦ (predecessorFreeCount M : ℝ) / (M : ℝ))
      Filter.atTop (nhds (1 - 1 / Real.sqrt 2)) := by
  set β : ℝ := 1 - 1 / Real.sqrt 2
  have hβ : 0 ≤ β := by
    have h1 : 1 / Real.sqrt 2 ≤ 1 := (div_le_one sqrt_two_pos).mpr one_lt_sqrt_two.le
    dsimp [β]; linarith
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have hba : 0 < β - a := sub_pos.mpr ha
    let R : ℕ := ⌈1 / (β - a)⌉₊ + 1
    filter_upwards [Filter.eventually_ge_atTop R] with M hM
    have hM1 : 1 ≤ M := by dsimp [R] at hM; omega
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
    have hgt : 1 / (β - a) < (M : ℝ) :=
      (Nat.le_ceil _).trans_lt (by exact_mod_cast (by dsimp [R] at hM; omega : ⌈1 / (β - a)⌉₊ < M))
    have h1_lt : 1 < (M : ℝ) * (β - a) := by
      have hm := (div_lt_iff₀ hba).mp hgt; linarith
    rw [predecessorFreeCount_eq_floor hM1, lt_div_iff₀ hM_pos]
    have hfl := Nat.lt_floor_add_one ((M : ℝ) * β)
    linarith
  · filter_upwards [Filter.eventually_ge_atTop 1] with M hM
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    rw [predecessorFreeCount_eq_floor hM]
    have hle : (⌊(M : ℝ) * β⌋₊ : ℝ) / (M : ℝ) ≤ β := by
      rw [div_le_iff₀ hM_pos, mul_comm β]
      exact Nat.floor_le (mul_nonneg hM_pos.le hβ)
    exact hle.trans_lt hb

/-- The set of predecessor-free natural numbers has exact asymptotic natural density
$1 - 1 / \sqrt{2} = (2 - \sqrt{2}) / 2 \approx 0.2928932\ldots$. -/
theorem hasAsymptoticDensity_predecessorFree :
    ProbabilityTheory.HasAsymptoticDensity {m : ℕ | predecessorsOf m = ∅}
      (1 - 1 / Real.sqrt 2) := by
  classical
  rw [ProbabilityTheory.hasAsymptoticDensity_iff]
  refine tendsto_predecessorFreeCount_div.congr fun M ↦ ?_
  rw [ProbabilityTheory.natInitialDensity_def, ProbabilityTheory.natInitialCount_eq_card_filter,
    predecessorFreeCount_eq_filter_range]
  rfl

/-! ### 4. Predecessor-Free Sequence, Difference Words, and Pell / $\sqrt{2}$ Convergents -/

/-- The strictly increasing sequence $m_n = \lfloor n(2 + \sqrt{2}) \rfloor_+$ of predecessor-free
numbers (with $m_0 = 0$ prepended). -/
noncomputable def noPredSeq (n : ℕ) : ℕ :=
  Beatty.natSeq (2 + Real.sqrt 2) n

lemma noPredSeq_def (n : ℕ) : noPredSeq n = Beatty.natSeq (2 + Real.sqrt 2) n := rfl

@[simp, grind =]
theorem noPredSeq_zero : noPredSeq 0 = 0 := by
  rw [noPredSeq_def, Beatty.natSeq_zero]

/-- `noPredSeq` is strictly increasing on $\mathbb{N}$. -/
theorem noPredSeq_strictMono : StrictMono noPredSeq :=
  Beatty.natSeq_strictMono (by have := one_lt_sqrt_two; linarith)

/-- Shift decomposition `noPredSeq n = 2 * n + Beatty.natSeq (Real.sqrt 2) n`. -/
theorem noPredSeq_eq_add (n : ℕ) : noPredSeq n = 2 * n + Beatty.natSeq (Real.sqrt 2) n := by
  rw [noPredSeq_def, natSeq_two_add_sqrt_two]

/-- Computable step-function formula `noPredSeq n = 2 * n + sqrtTwoCollatzStep (2 * n)`. -/
theorem noPredSeq_eq_step (n : ℕ) : noPredSeq n = 2 * n + sqrtTwoCollatzStep (2 * n) := by
  rw [noPredSeq_eq_add, ← sqrtTwoCollatzMap_two_mul, sqrtTwoCollatzMap_eq_step]

/-- Verification of the first nine positive predecessor-free integers
$3, 6, 10, 13, 17, 20, 23, 27, 30$. -/
theorem noPredSeq_initial_nine :
    [1, 2, 3, 4, 5, 6, 7, 8, 9].map noPredSeq = [3, 6, 10, 13, 17, 20, 23, 27, 30] := by
  rw [funext noPredSeq_eq_step]; decide

/-- Verification of the first twenty consecutive differences of `noPredSeq` (starting from
$m_0 = 0$), forming the blocks `3,3,4` ($A$) and `3,4` ($a$). -/
theorem noPredSeq_initial_diffs :
    (List.range 20).map (fun n ↦ noPredSeq (n + 1) - noPredSeq n) =
      [3, 3, 4, 3, 4, 3, 3, 4, 3, 4, 3, 3, 4, 3, 4, 3, 4, 3, 3, 4] := by
  rw [funext noPredSeq_eq_step]; decide

/-- Every consecutive difference `noPredSeq (n + 1) - noPredSeq n` equals $3$ or $4$. -/
theorem noPredSeq_succ_sub_mem (n : ℕ) :
    noPredSeq (n + 1) - noPredSeq n = 3 ∨ noPredSeq (n + 1) - noPredSeq n = 4 := by
  rw [noPredSeq_def, noPredSeq_def, Beatty.natSeq_def, Beatty.natSeq_def]
  set r : ℝ := 2 + Real.sqrt 2
  have hr_lo : 3 < r := by have := one_lt_sqrt_two; dsimp [r]; linarith
  have hr_hi : r < 4 := by have := sqrt_two_lt_two; dsimp [r]; linarith
  have hr_nn : 0 ≤ r := by linarith
  set x : ℝ := (n : ℝ) * r
  have hx_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) hr_nn)
  have hx_lt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  have hy_eq : ((n + 1 : ℕ) : ℝ) * r = x + r := by dsimp [x]; push_cast; ring
  rw [hy_eq]
  have hge3 : ⌊x⌋₊ + 3 ≤ ⌊x + r⌋₊ := by
    rw [Nat.le_floor_iff (by positivity)]
    push_cast; linarith
  have hlt5 : ⌊x + r⌋₊ < ⌊x⌋₊ + 5 := by
    refine (Nat.cast_lt (α := ℝ)).mp ?_
    have hfl : (⌊x + r⌋₊ : ℝ) ≤ x + r := Nat.floor_le (by positivity)
    push_cast; linarith
  omega

/-- **Strict Aperiodicity of the $\{3, 4\}$ Difference Word**: the consecutive difference sequence
$n \mapsto \mathrm{noPredSeq}(n + 1) - \mathrm{noPredSeq}(n)$ is never eventually periodic (for no
$N \in \mathbb{N}$ and period $p > 0$ does $d(n + p) = d(n)$ hold for all $n \ge N$). -/
theorem not_eventuallyPeriodic_noPredSeq_diff :
    ¬ ∃ N p : ℕ, 0 < p ∧ ∀ n ≥ N,
      noPredSeq (n + 1 + p) - noPredSeq (n + p) = noPredSeq (n + 1) - noPredSeq n := by
  rintro ⟨N, p, hp, hper⟩
  have hstep : ∀ m ≥ N, noPredSeq (m + 1 + p) - noPredSeq (m + 1) =
      noPredSeq (m + p) - noPredSeq m := fun m hm ↦ by
    have hmono := noPredSeq_strictMono.monotone
    have h1 : noPredSeq m ≤ noPredSeq (m + 1) := hmono (by omega)
    have h2 : noPredSeq m ≤ noPredSeq (m + p) := hmono (by omega)
    have h3 : noPredSeq (m + p) ≤ noPredSeq (m + 1 + p) := hmono (by omega)
    have hd := hper m hm
    omega
  set S : ℕ := noPredSeq (N + p) - noPredSeq N
  have hconst : ∀ m ≥ N, noPredSeq (m + p) - noPredSeq m = S := by
    intro m hm
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm
    clear hm
    induction t with
    | zero => simp [S]
    | succ t ih =>
      have hs := hstep (N + t) (by omega)
      simpa only [Nat.add_assoc, Nat.add_right_comm t 1 p] using hs.trans ih
  have hlin : ∀ k : ℕ, noPredSeq (N + k * p) = noPredSeq N + k * S := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hc := hconst (N + k * p) (by omega)
      have hle : noPredSeq (N + k * p) ≤ noPredSeq (N + k * p + p) :=
        noPredSeq_strictMono.monotone (by omega)
      rw [show N + (k + 1) * p = N + k * p + p by ring, add_mul, one_mul]; omega
  set r : ℝ := 2 + Real.sqrt 2
  have hr_nn : 0 ≤ r := by dsimp [r]; positivity
  have hNr : 0 ≤ (N : ℝ) * r := mul_nonneg (Nat.cast_nonneg N) hr_nn
  have hbound : ∀ k : ℕ, 1 ≤ k →
      |(S : ℝ) / (p : ℝ) - r| * ((k : ℝ) * (p : ℝ)) < (noPredSeq N : ℝ) + (N : ℝ) * r + 1 := by
    intro k hk
    have hkp_pos : (0 : ℝ) < (k : ℝ) * (p : ℝ) :=
      mul_pos (Nat.cast_pos.mpr hk) (Nat.cast_pos.mpr hp)
    have hfl_le : (noPredSeq (N + k * p) : ℝ) ≤ ((N + k * p : ℕ) : ℝ) * r := by
      rw [noPredSeq_def, Beatty.natSeq_def]
      exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) hr_nn)
    have hfl_lt : ((N + k * p : ℕ) : ℝ) * r < (noPredSeq (N + k * p) : ℝ) + 1 := by
      rw [noPredSeq_def, Beatty.natSeq_def]
      exact Nat.lt_floor_add_one _
    rw [hlin k] at hfl_le hfl_lt
    push_cast at hfl_le hfl_lt
    rw [add_mul] at hfl_le hfl_lt
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
    have hprod : ((S : ℝ) / (p : ℝ) - r) * ((k : ℝ) * (p : ℝ)) =
        (k : ℝ) * (S : ℝ) - (k : ℝ) * (p : ℝ) * r := by field_simp [hp0]
    rw [← abs_of_pos hkp_pos, ← abs_mul, hprod, abs_lt]
    have hN_nn : (0 : ℝ) ≤ (noPredSeq N : ℝ) := Nat.cast_nonneg _
    constructor <;> linarith
  have hrat_ne : (S : ℝ) / (p : ℝ) ≠ r := by
    intro heq
    have hirr : Irrational r := irrational_sqrt_two.natCast_add 2
    exact hirr ⟨(S : ℚ) / (p : ℚ), by push_cast; exact heq⟩
  have hdiff_pos : 0 < |(S : ℝ) / (p : ℝ) - r| := abs_pos.mpr (sub_ne_zero.mpr hrat_ne)
  set C : ℝ := (noPredSeq N : ℝ) + (N : ℝ) * r + 1
  let K : ℕ := ⌈C / |(S : ℝ) / (p : ℝ) - r|⌉₊ + 1
  have hK_ge : C / |(S : ℝ) / (p : ℝ) - r| < (K : ℝ) := by
    have h1 := Nat.le_ceil (C / |(S : ℝ) / (p : ℝ) - r|)
    have h2 : (⌈C / |(S : ℝ) / (p : ℝ) - r|⌉₊ : ℝ) < (K : ℝ) := by
      dsimp [K]; push_cast; linarith
    exact h1.trans_lt h2
  have hC_lt : C < |(S : ℝ) / (p : ℝ) - r| * (K : ℝ) := by
    have hm := (div_lt_iff₀ hdiff_pos).mp hK_ge; linarith
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hle_mul : |(S : ℝ) / (p : ℝ) - r| * (K : ℝ) ≤
      |(S : ℝ) / (p : ℝ) - r| * ((K : ℝ) * (p : ℝ)) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (Nat.cast_nonneg K) hp_ge1) hdiff_pos.le
  have hbad := hbound K (by dsimp [K]; omega)
  linarith

/-- Numerators $p_k$ ($1, 1, 3, 7, 17, 41, 99, 239, 577, \dots$) of the continued-fraction
convergents of $\sqrt{2}$. -/
def pellNum : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | k + 2 => 2 * pellNum (k + 1) + pellNum k

@[simp, grind =] theorem pellNum_zero : pellNum 0 = 1 := rfl
@[simp, grind =] theorem pellNum_one : pellNum 1 = 1 := rfl
@[simp, grind =] theorem pellNum_add_two (k : ℕ) :
    pellNum (k + 2) = 2 * pellNum (k + 1) + pellNum k := rfl

/-- Denominators $q_k$ ($0, 1, 2, 5, 12, 29, 70, 169, 408, \dots$) of the continued-fraction
convergents of $\sqrt{2}$. -/
def pellDen : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | k + 2 => 2 * pellDen (k + 1) + pellDen k

@[simp, grind =] theorem pellDen_zero : pellDen 0 = 0 := rfl
@[simp, grind =] theorem pellDen_one : pellDen 1 = 1 := rfl
@[simp, grind =] theorem pellDen_add_two (k : ℕ) :
    pellDen (k + 2) = 2 * pellDen (k + 1) + pellDen k := rfl

/-- Exact 9-term numerator table $[1, 1, 3, 7, 17, 41, 99, 239, 577]$. -/
theorem pellNum_initial_nine :
    (List.range 9).map pellNum = [1, 1, 3, 7, 17, 41, 99, 239, 577] := by decide

/-- Exact 9-term denominator table $[0, 1, 2, 5, 12, 29, 70, 169, 408]$. -/
theorem pellDen_initial_nine :
    (List.range 9).map pellDen = [0, 1, 2, 5, 12, 29, 70, 169, 408] := by decide

/-- Mutual first-order recurrence $q_{k+1} = p_k + q_k$ and $p_{k+1} = p_k + 2 q_k$ for all
$k \in \mathbb{N}$. -/
theorem pell_mutual_succ (k : ℕ) :
    pellDen (k + 1) = pellNum k + pellDen k ∧
      pellNum (k + 1) = pellNum k + 2 * pellDen k := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨hd, hn⟩ := ih
    rw [pellDen_add_two, pellNum_add_two]
    omega

/-- Recursive short/long difference-word hierarchy: setting short difference
$s_k = p_{k+1}$ and long difference $L_k = 2 q_{k+1}$ yields $s_k + L_k = s_{k+1}$ and
$2 s_k + L_k = L_{k+1}$ at every level $k \in \mathbb{N}$. -/
theorem pell_pattern_hierarchy (k : ℕ) :
    pellNum (k + 1) + 2 * pellDen (k + 1) = pellNum (k + 2) ∧
      2 * pellNum (k + 1) + 2 * pellDen (k + 1) = 2 * pellDen (k + 2) := by
  obtain ⟨hd, hn⟩ := pell_mutual_succ (k + 1)
  change pellDen (k + 2) = pellNum (k + 1) + pellDen (k + 1) at hd
  change pellNum (k + 2) = pellNum (k + 1) + 2 * pellDen (k + 1) at hn
  omega

/-- Concrete short-pattern differences $a = 7, b = 17, c = 41$ and long-pattern differences
$A = 10, B = 24, C = 58$ matching $p_3, p_4, p_5$ and $2q_3, 2q_4, 2q_5$. -/
theorem pell_pattern_values :
    pellNum 3 = 7 ∧ pellNum 4 = 17 ∧ pellNum 5 = 41 ∧
      2 * pellDen 3 = 10 ∧ 2 * pellDen 4 = 24 ∧ 2 * pellDen 5 = 58 := by decide

/-- **Pell's Identity** for all $k \in \mathbb{N}$: $p_k^2 - 2 q_k^2 = (-1)^k$. -/
theorem pell_sq_sub_two_mul_sq (k : ℕ) :
    (pellNum k : ℤ) ^ 2 - 2 * (pellDen k : ℤ) ^ 2 = (-1 : ℤ) ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨hd, hn⟩ := pell_mutual_succ k
    have hd_z : (pellDen (k + 1) : ℤ) = (pellNum k : ℤ) + (pellDen k : ℤ) := by exact_mod_cast hd
    have hn_z : (pellNum (k + 1) : ℤ) = (pellNum k : ℤ) + 2 * (pellDen k : ℤ) := by
      exact_mod_cast hn
    rw [hn_z, hd_z, pow_succ]
    linear_combination -ih

private lemma pellNum_pos (k : ℕ) : 1 ≤ pellNum k := by
  induction k with
  | zero => decide
  | succ k ih => have h := (pell_mutual_succ k).2; omega

private lemma pellDen_pos : ∀ {k : ℕ}, 1 ≤ k → 1 ≤ pellDen k
  | 0, hk => absurd hk (by omega)
  | 1, _ => by decide
  | k + 2, _ => by
    rw [pellDen_add_two]
    have h := pellDen_pos (k := k + 1) (by omega)
    omega

private lemma pell_approx_bounds {k : ℕ} (hk : 1 ≤ k) :
    (Odd k → (pellNum k : ℝ) < (pellDen k : ℝ) * Real.sqrt 2 ∧
      (pellDen k : ℝ) * Real.sqrt 2 < (pellNum k : ℝ) + 1) ∧
    (Even k → (pellNum k : ℝ) - 1 < (pellDen k : ℝ) * Real.sqrt 2 ∧
      (pellDen k : ℝ) * Real.sqrt 2 < (pellNum k : ℝ)) := by
  have hp1 : (1 : ℝ) ≤ (pellNum k : ℝ) := by exact_mod_cast pellNum_pos k
  have hq1 : (1 : ℝ) ≤ (pellDen k : ℝ) := by exact_mod_cast pellDen_pos hk
  have hsum_gt : 2 < (pellNum k : ℝ) + (pellDen k : ℝ) * Real.sqrt 2 := by
    have := one_lt_sqrt_two; nlinarith
  have hpell_r : (pellNum k : ℝ) ^ 2 - 2 * (pellDen k : ℝ) ^ 2 = (-1 : ℝ) ^ k := by
    exact_mod_cast pell_sq_sub_two_mul_sq k
  have hprod : ((pellNum k : ℝ) - (pellDen k : ℝ) * Real.sqrt 2) *
      ((pellNum k : ℝ) + (pellDen k : ℝ) * Real.sqrt 2) = (-1 : ℝ) ^ k := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  refine ⟨fun hodd ↦ ?_, fun heven ↦ ?_⟩
  · rw [Odd.neg_one_pow hodd] at hprod
    exact ⟨by nlinarith, by nlinarith⟩
  · rw [Even.neg_one_pow heven] at hprod
    exact ⟨by nlinarith, by nlinarith⟩

/-- For every odd index $k \ge 1$, `noPredSeq (pellDen k) = pellNum (k + 1)`. -/
theorem noPredSeq_pellDen_of_odd {k : ℕ} (hodd : Odd k) :
    noPredSeq (pellDen k) = pellNum (k + 1) := by
  have hk : 1 ≤ k := by obtain ⟨t, rfl⟩ := hodd; omega
  obtain ⟨hlo, hhi⟩ := (pell_approx_bounds hk).1 hodd
  rw [noPredSeq_eq_add, Beatty.natSeq_def, (pell_mutual_succ k).2]
  have hfl : ⌊(pellDen k : ℝ) * Real.sqrt 2⌋₊ = pellNum k :=
    (Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg _) sqrt_two_pos.le)).mpr ⟨hlo.le, hhi⟩
  rw [hfl, add_comm]

/-- For every even index $k \ge 1$, `noPredSeq (pellDen k) = pellNum (k + 1) - 1`. -/
theorem noPredSeq_pellDen_of_even {k : ℕ} (hk : 1 ≤ k) (heven : Even k) :
    noPredSeq (pellDen k) = pellNum (k + 1) - 1 := by
  obtain ⟨hlo, hhi⟩ := (pell_approx_bounds hk).2 heven
  have hp1 := pellNum_pos k
  rw [noPredSeq_eq_add, Beatty.natSeq_def, (pell_mutual_succ k).2]
  have hfl : ⌊(pellDen k : ℝ) * Real.sqrt 2⌋₊ = pellNum k - 1 := by
    rw [Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg _) sqrt_two_pos.le),
      Nat.cast_sub hp1, Nat.cast_one]
    exact ⟨hlo.le, by linarith⟩
  rw [hfl]; omega

/-- **Convergent-Shift Difference Theorem (Odd $k$)**: for every odd $k$ and every
$n \in \mathbb{N}$, `noPredSeq (n + pellDen k) - noPredSeq n` equals either `pellNum (k + 1)` or
`pellNum (k + 1) + 1`. -/
theorem noPredSeq_add_pellDen_sub_of_odd {k : ℕ} (hodd : Odd k) (n : ℕ) :
    noPredSeq (n + pellDen k) - noPredSeq n = pellNum (k + 1) ∨
      noPredSeq (n + pellDen k) - noPredSeq n = pellNum (k + 1) + 1 := by
  have hk : 1 ≤ k := by obtain ⟨t, rfl⟩ := hodd; omega
  obtain ⟨hlo, hhi⟩ := (pell_approx_bounds hk).1 hodd
  rw [noPredSeq_def, noPredSeq_def, Beatty.natSeq_def, Beatty.natSeq_def]
  set r : ℝ := 2 + Real.sqrt 2
  have hr_nn : 0 ≤ r := by dsimp [r]; positivity
  have hΔ : (pellDen k : ℝ) * r =
      (pellNum (k + 1) : ℝ) + ((pellDen k : ℝ) * Real.sqrt 2 - (pellNum k : ℝ)) := by
    have hn : (pellNum (k + 1) : ℝ) = (pellNum k : ℝ) + 2 * (pellDen k : ℝ) := by
      exact_mod_cast (pell_mutual_succ k).2
    dsimp [r]; linarith
  set x : ℝ := (n : ℝ) * r
  have hx_nn : 0 ≤ x := mul_nonneg (Nat.cast_nonneg n) hr_nn
  have hx_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx_nn
  have hx_lt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  have hy : ((n + pellDen k : ℕ) : ℝ) * r = x + (pellDen k : ℝ) * r := by
    dsimp [x]; push_cast; ring
  rw [hy, hΔ]
  set y : ℝ := x + ((pellNum (k + 1) : ℝ) + ((pellDen k : ℝ) * Real.sqrt 2 - (pellNum k : ℝ)))
  have hy_nn : 0 ≤ y := by
    have hp0 : (0 : ℝ) ≤ (pellNum (k + 1) : ℝ) := Nat.cast_nonneg _
    dsimp [y]; linarith
  have hge : ⌊x⌋₊ + pellNum (k + 1) ≤ ⌊y⌋₊ := by
    rw [Nat.le_floor_iff hy_nn]; dsimp [y]; push_cast; linarith
  have hlt : ⌊y⌋₊ < ⌊x⌋₊ + pellNum (k + 1) + 2 := by
    refine (Nat.cast_lt (α := ℝ)).mp ?_
    have hfl : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy_nn
    dsimp [y] at hfl; push_cast; linarith
  omega

/-- **Convergent-Shift Difference Theorem (Even $k \ge 1$)**: for every even $k \ge 1$ and every
$n \in \mathbb{N}$, `noPredSeq (n + pellDen k) - noPredSeq n` equals either
`pellNum (k + 1) - 1` or `pellNum (k + 1)`. -/
theorem noPredSeq_add_pellDen_sub_of_even {k : ℕ} (hk : 1 ≤ k) (heven : Even k) (n : ℕ) :
    noPredSeq (n + pellDen k) - noPredSeq n = pellNum (k + 1) - 1 ∨
      noPredSeq (n + pellDen k) - noPredSeq n = pellNum (k + 1) := by
  obtain ⟨hlo, hhi⟩ := (pell_approx_bounds hk).2 heven
  have hp1 := pellNum_pos (k + 1)
  have hp1_r : (1 : ℝ) ≤ (pellNum (k + 1) : ℝ) := by exact_mod_cast hp1
  rw [noPredSeq_def, noPredSeq_def, Beatty.natSeq_def, Beatty.natSeq_def]
  set r : ℝ := 2 + Real.sqrt 2
  have hr_nn : 0 ≤ r := by dsimp [r]; positivity
  have hΔ : (pellDen k : ℝ) * r =
      (pellNum (k + 1) : ℝ) + ((pellDen k : ℝ) * Real.sqrt 2 - (pellNum k : ℝ)) := by
    have hn : (pellNum (k + 1) : ℝ) = (pellNum k : ℝ) + 2 * (pellDen k : ℝ) := by
      exact_mod_cast (pell_mutual_succ k).2
    dsimp [r]; linarith
  set x : ℝ := (n : ℝ) * r
  have hx_nn : 0 ≤ x := mul_nonneg (Nat.cast_nonneg n) hr_nn
  have hx_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx_nn
  have hx_lt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  have hy : ((n + pellDen k : ℕ) : ℝ) * r = x + (pellDen k : ℝ) * r := by
    dsimp [x]; push_cast; ring
  rw [hy, hΔ]
  set y : ℝ := x + ((pellNum (k + 1) : ℝ) + ((pellDen k : ℝ) * Real.sqrt 2 - (pellNum k : ℝ)))
  have hy_nn : 0 ≤ y := by dsimp [y]; linarith
  have hge : ⌊x⌋₊ + (pellNum (k + 1) - 1) ≤ ⌊y⌋₊ := by
    rw [Nat.le_floor_iff hy_nn, Nat.cast_add, Nat.cast_sub hp1, Nat.cast_one]
    dsimp [y]; linarith
  have hlt : ⌊y⌋₊ < ⌊x⌋₊ + pellNum (k + 1) + 1 := by
    refine (Nat.cast_lt (α := ℝ)).mp ?_
    have hfl : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy_nn
    dsimp [y] at hfl; push_cast; linarith
  omega

/-- Combined three-value window for all $k \ge 1$ and $n \in \mathbb{N}$:
$\mathrm{noPredSeq}(n + q_k) - \mathrm{noPredSeq}(n) \in \{p_{k+1} - 1, p_{k+1}, p_{k+1} + 1\}$. -/
theorem noPredSeq_add_pellDen_sub_mem {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    noPredSeq (n + pellDen k) - noPredSeq n ∈
      ({pellNum (k + 1) - 1, pellNum (k + 1), pellNum (k + 1) + 1} : Finset ℕ) := by
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases Nat.even_or_odd k with hev | hodd
  · rcases noPredSeq_add_pellDen_sub_of_even hk hev n with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · rcases noPredSeq_add_pellDen_sub_of_odd hodd n with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

/-! ### 5. Complete Finite Backward Predecessor Tree of $m = 73$ -/

/-- The 17-element backward predecessor tree of $m = 73$ under `sqrtTwoCollatzMap`. -/
def predTree73Set : Finset ℕ :=
  {73, 104, 148, 105, 210, 149, 212, 300, 298, 211, 422, 299, 424, 600, 598, 423, 846}

lemma predTree73Set_def :
    predTree73Set =
      {73, 104, 148, 105, 210, 149, 212, 300, 298, 211, 422, 299, 424, 600, 598, 423, 846} := rfl

/-- `predTree73Set` has exact cardinality $17$. -/
@[simp, grind =]
theorem card_predTree73Set : predTree73Set.card = 17 := by decide

/-- The 6 predecessor-free leaf nodes $\{105, 300, 211, 600, 423, 846\}$ of `predTree73Set`. -/
def predTree73Leaves : Finset ℕ :=
  {105, 300, 211, 600, 423, 846}

lemma predTree73Leaves_def : predTree73Leaves = {105, 300, 211, 600, 423, 846} := rfl

/-- `predTree73Leaves` has exact cardinality $6$. -/
@[simp, grind =]
theorem card_predTree73Leaves : predTree73Leaves.card = 6 := by decide

private lemma predTree73_reach_step :
    ∀ n ∈ predTree73Set, ∃ r ∈ Finset.range 9, sqrtTwoCollatzStep^[r] n = 73 := by decide

/-- Every node $n \in \mathrm{predTree73Set}$ reaches $73$ in at most $8$ forward steps under
`sqrtTwoCollatzMap`. -/
theorem reaches_73_within_eight_of_mem_predTree73Set {n : ℕ} (hn : n ∈ predTree73Set) :
    ∃ r ≤ 8, sqrtTwoCollatzMap^[r] n = 73 := by
  obtain ⟨r, hr, heq⟩ := predTree73_reach_step n hn
  rw [Finset.mem_range] at hr
  exact ⟨r, by omega, (sqrtTwoCollatzMap_iterate_eq_step r n).trans heq⟩

private lemma natSeq_sqrt_two_eq_of_step {j m : ℕ} (h : sqrtTwoCollatzStep (2 * j) = m) :
    Beatty.natSeq (Real.sqrt 2) j = m := by
  rw [← sqrtTwoCollatzMap_two_mul, sqrtTwoCollatzMap_eq_step, h]

private lemma predecessorsOf_eq_singleton_of_step {k m : ℕ}
    (h : sqrtTwoCollatzStep (2 * (2 * k)) = m) : predecessorsOf m = {4 * k} := by
  rw [← natSeq_sqrt_two_eq_of_step h, predecessorsOf_natSeq_two_mul]

private lemma predecessorsOf_eq_pair_of_step {k m : ℕ}
    (h : sqrtTwoCollatzStep (2 * (2 * k + 1)) = m) :
    predecessorsOf m = {2 * k + 1, 4 * k + 2} := by
  rw [← natSeq_sqrt_two_eq_of_step h, predecessorsOf_natSeq_two_mul_add_one]

private lemma predecessorsOf_eq_empty_of_noPredSeq_step {n m : ℕ} (hn : 0 < n)
    (h : 2 * n + sqrtTwoCollatzStep (2 * n) = m) : predecessorsOf m = ∅ := by
  rw [predecessorsOf_eq_empty_iff_mem_natSeq]
  exact ⟨n, hn, by rw [← noPredSeq_def, noPredSeq_eq_step, h]⟩

private lemma predecessorsOf_predTree73_cases {m : ℕ} (hm : m ∈ predTree73Set) :
    (m ∈ predTree73Leaves ∧ predecessorsOf m = ∅) ∨
      (m ∉ predTree73Leaves ∧ predecessorsOf m ≠ ∅ ∧ predecessorsOf m ⊆ predTree73Set) := by
  rw [predTree73Set_def] at hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
  · exact Or.inr ⟨by decide,
      by rw [predecessorsOf_eq_singleton_of_step (k := 26) (by decide)]; decide,
      by rw [predecessorsOf_eq_singleton_of_step (k := 26) (by decide)]; decide⟩
  · exact Or.inr ⟨by decide,
      by rw [predecessorsOf_eq_singleton_of_step (k := 37) (by decide)]; decide,
      by rw [predecessorsOf_eq_singleton_of_step (k := 37) (by decide)]; decide⟩
  · exact Or.inr ⟨by decide,
      by rw [predecessorsOf_eq_pair_of_step (k := 52) (by decide)]; decide,
      by rw [predecessorsOf_eq_pair_of_step (k := 52) (by decide)]; decide⟩
  · exact Or.inl ⟨by decide,
      predecessorsOf_eq_empty_of_noPredSeq_step (n := 31) (by omega) (by decide)⟩
  · exact Or.inr ⟨by decide,
      by rw [predecessorsOf_eq_pair_of_step (k := 74) (by decide)]; decide,
      by rw [predecessorsOf_eq_pair_of_step (k := 74) (by decide)]; decide⟩
  · exact Or.inr ⟨by decide,
      by rw [predecessorsOf_eq_singleton_of_step (k := 53) (by decide)]; decide,
      by rw [predecessorsOf_eq_singleton_of_step (k := 53) (by decide)]; decide⟩
  · exact Or.inr ⟨by decide,
      by rw [predecessorsOf_eq_singleton_of_step (k := 75) (by decide)]; decide,
      by rw [predecessorsOf_eq_singleton_of_step (k := 75) (by decide)]; decide⟩
  · exact Or.inl ⟨by decide,
      predecessorsOf_eq_empty_of_noPredSeq_step (n := 88) (by omega) (by decide)⟩
  · exact Or.inr ⟨by decide,
      by rw [predecessorsOf_eq_pair_of_step (k := 105) (by decide)]; decide,
      by rw [predecessorsOf_eq_pair_of_step (k := 105) (by decide)]; decide⟩
  · exact Or.inl ⟨by decide,
      predecessorsOf_eq_empty_of_noPredSeq_step (n := 62) (by omega) (by decide)⟩
  · exact Or.inr ⟨by decide,
      by rw [predecessorsOf_eq_pair_of_step (k := 149) (by decide)]; decide,
      by rw [predecessorsOf_eq_pair_of_step (k := 149) (by decide)]; decide⟩
  · exact Or.inr ⟨by decide,
      by rw [predecessorsOf_eq_singleton_of_step (k := 106) (by decide)]; decide,
      by rw [predecessorsOf_eq_singleton_of_step (k := 106) (by decide)]; decide⟩
  · exact Or.inr ⟨by decide,
      by rw [predecessorsOf_eq_singleton_of_step (k := 150) (by decide)]; decide,
      by rw [predecessorsOf_eq_singleton_of_step (k := 150) (by decide)]; decide⟩
  · exact Or.inl ⟨by decide,
      predecessorsOf_eq_empty_of_noPredSeq_step (n := 176) (by omega) (by decide)⟩
  · exact Or.inr ⟨by decide,
      by rw [predecessorsOf_eq_pair_of_step (k := 211) (by decide)]; decide,
      by rw [predecessorsOf_eq_pair_of_step (k := 211) (by decide)]; decide⟩
  · exact Or.inl ⟨by decide,
      predecessorsOf_eq_empty_of_noPredSeq_step (n := 124) (by omega) (by decide)⟩
  · exact Or.inl ⟨by decide,
      predecessorsOf_eq_empty_of_noPredSeq_step (n := 248) (by omega) (by decide)⟩

/-- Every node $m \in \mathrm{predTree73Set}$ has `predecessorsOf m ⊆ predTree73Set`. -/
theorem predecessorsOf_subset_predTree73Set {m : ℕ} (hm : m ∈ predTree73Set) :
    predecessorsOf m ⊆ predTree73Set := by
  rcases predecessorsOf_predTree73_cases hm with ⟨_, he⟩ | ⟨_, _, hsub⟩
  · rw [he]; exact Finset.empty_subset _
  · exact hsub

/-- **Backward Closure of `predTree73Set`**: if $m \in \mathrm{predTree73Set}$ and
`sqrtTwoCollatzMap n = m`, then $n \in \mathrm{predTree73Set}$. -/
theorem mem_predTree73Set_of_map_mem {m n : ℕ} (hm : m ∈ predTree73Set)
    (h : sqrtTwoCollatzMap n = m) : n ∈ predTree73Set :=
  predecessorsOf_subset_predTree73Set hm (mem_predecessorsOf_iff.mpr h)

/-- **Completeness of the Backward Predecessor Tree of $73$**: across all of $\mathbb{N}$,
$\{n \in \mathbb{N} : \exists r \in \mathbb{N}, f^{\circ r}(n) = 73\} = \mathrm{predTree73Set}$. -/
theorem setOf_reaches_73_eq_predTree73Set :
    {n : ℕ | ∃ r : ℕ, sqrtTwoCollatzMap^[r] n = 73} = (predTree73Set : Set ℕ) := by
  ext n
  rw [Set.mem_ofPred_eq, Finset.mem_coe]
  constructor
  · rintro ⟨r, hr⟩
    induction r generalizing n with
    | zero =>
      simp only [Function.iterate_zero_apply] at hr
      subst hr; decide
    | succ r ih =>
      rw [Function.iterate_succ_apply] at hr
      exact mem_predTree73Set_of_map_mem (ih (sqrtTwoCollatzMap n) hr) rfl
  · intro hn
    obtain ⟨r, _, hr⟩ := reaches_73_within_eight_of_mem_predTree73Set hn
    exact ⟨r, hr⟩

/-- **Exact Leaf Set of `predTree73Set`**: the predecessor-free nodes in `predTree73Set` are
precisely `predTree73Leaves = {105, 300, 211, 600, 423, 846}`. -/
theorem predTree73_leaves_eq :
    predTree73Set.filter (fun m ↦ predecessorsOf m = ∅) = predTree73Leaves := by
  ext m
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hm, he⟩
    rcases predecessorsOf_predTree73_cases hm with ⟨hl, _⟩ | ⟨_, hne, _⟩
    · exact hl
    · exact absurd he hne
  · intro hl
    have hm : m ∈ predTree73Set := by
      have hsub : predTree73Leaves ⊆ predTree73Set := by decide
      exact hsub hl
    rcases predecessorsOf_predTree73_cases hm with ⟨_, he⟩ | ⟨hnl, _, _⟩
    · exact ⟨hm, he⟩
    · exact absurd hl hnl

private lemma predTree73_iterate_nine_ne :
    ∀ x ∈ predTree73Set, sqrtTwoCollatzStep^[9] x ≠ 73 := by decide

/-- **Bounded Backward Depth of $73$**: no natural number $n \in \mathbb{N}$ reaches $73$ after
$k \ge 9$ steps (`∀ n k, 9 ≤ k → sqrtTwoCollatzMap^[k] n ≠ 73`). -/
theorem forall_ge_nine_iterate_ne_73 (n k : ℕ) (hk : 9 ≤ k) :
    sqrtTwoCollatzMap^[k] n ≠ 73 := by
  intro heq
  set x := sqrtTwoCollatzMap^[k - 9] n
  have hx9 : sqrtTwoCollatzMap^[9] x = 73 := by
    rw [← Function.iterate_add_apply sqrtTwoCollatzMap 9 (k - 9) n,
      show 9 + (k - 9) = k by omega, heq]
  have hx_mem : x ∈ predTree73Set := by
    have hset : x ∈ {y : ℕ | ∃ r : ℕ, sqrtTwoCollatzMap^[r] y = 73} := ⟨9, hx9⟩
    rwa [setOf_reaches_73_eq_predTree73Set, Finset.mem_coe] at hset
  rw [sqrtTwoCollatzMap_iterate_eq_step] at hx9
  exact predTree73_iterate_nine_ne x hx_mem hx9

/-- Any forward path reaching $73$ has length at most $8$. -/
theorem le_eight_of_iterate_eq_73 {n k : ℕ} (h : sqrtTwoCollatzMap^[k] n = 73) : k ≤ 8 := by
  by_contra hgt
  exact forall_ge_nine_iterate_ne_73 n k (by omega) h

/-- **Unconditional Non-Periodicity of $73$**: $73$ never returns to $73$ under any positive number
of iterations of `sqrtTwoCollatzMap` (`∀ r > 0, sqrtTwoCollatzMap^[r] 73 ≠ 73`). -/
theorem not_isPeriodicPt_73 {r : ℕ} (hr : 0 < r) : sqrtTwoCollatzMap^[r] 73 ≠ 73 := by
  intro heq
  have hper : Function.IsPeriodicPt sqrtTwoCollatzMap r 73 := heq
  have h9 : sqrtTwoCollatzMap^[9 * r] 73 = 73 := by
    rw [mul_comm]; exact hper.mul_const 9
  have hle := le_eight_of_iterate_eq_73 h9
  omega

/-! ### 6. Two-Step Fractional-Part Parity Formulas and Equidistribution Identities -/

private lemma floor_natSeq_sqrt_two_div {k : ℕ} (hk : 1 ≤ k) :
    ⌊(Beatty.natSeq (Real.sqrt 2) k : ℝ) / Real.sqrt 2⌋₊ = k - 1 := by
  set m := Beatty.natSeq (Real.sqrt 2) k
  have hm_le : (m : ℝ) ≤ (k : ℝ) * Real.sqrt 2 := by
    dsimp [m]; rw [Beatty.natSeq_def]
    exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg k) sqrt_two_pos.le)
  have hm_lt : (m : ℝ) < (k : ℝ) * Real.sqrt 2 :=
    lt_of_le_of_ne hm_le (mul_sqrt_two_ne_nat (by omega)).symm
  have hk_lt : (k : ℝ) * Real.sqrt 2 < (m : ℝ) + 1 := by
    dsimp [m]; rw [Beatty.natSeq_def]; exact Nat.lt_floor_add_one _
  rw [Nat.floor_eq_iff (div_nonneg (Nat.cast_nonneg m) sqrt_two_pos.le),
    Nat.cast_sub hk, Nat.cast_one]
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ sqrt_two_pos]
    have := one_lt_sqrt_two; linarith
  · have hd : (m : ℝ) / Real.sqrt 2 < (k : ℝ) := (div_lt_iff₀ sqrt_two_pos).mpr hm_lt
    linarith

private lemma floor_natSeq_sqrt_two_mul {k : ℕ} (hk : 1 ≤ k) :
    ⌊(Beatty.natSeq (Real.sqrt 2) k : ℝ) * Real.sqrt 2⌋₊ =
      if Real.sqrt 2 * ((k : ℝ) * Real.sqrt 2 - (Beatty.natSeq (Real.sqrt 2) k : ℝ)) < 1
      then 2 * k - 1 else 2 * k - 2 := by
  set m := Beatty.natSeq (Real.sqrt 2) k
  have hm_pos : 1 ≤ m := Beatty.natSeq_pos one_lt_sqrt_two.le hk
  set θ : ℝ := (k : ℝ) * Real.sqrt 2 - (m : ℝ)
  have hθ_pos : 0 < θ := by
    have hm_le : (m : ℝ) ≤ (k : ℝ) * Real.sqrt 2 := by
      dsimp [m]; rw [Beatty.natSeq_def]
      exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg k) sqrt_two_pos.le)
    have hne : (m : ℝ) ≠ (k : ℝ) * Real.sqrt 2 := (mul_sqrt_two_ne_nat (by omega)).symm
    dsimp [θ]; linarith [lt_of_le_of_ne hm_le hne]
  have hθ_lt : θ < 1 := by
    have hk_lt : (k : ℝ) * Real.sqrt 2 < (m : ℝ) + 1 := by
      dsimp [m]; rw [Beatty.natSeq_def]; exact Nat.lt_floor_add_one _
    dsimp [θ]; linarith
  have hid : (m : ℝ) * Real.sqrt 2 = 2 * (k : ℝ) - Real.sqrt 2 * θ := by
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    dsimp [θ]; nlinarith
  have hne_one : Real.sqrt 2 * θ ≠ 1 := by
    intro heq
    have hm_eq : (m : ℝ) * Real.sqrt 2 = ((2 * k - 1 : ℕ) : ℝ) := by
      rw [hid, heq, Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    exact mul_sqrt_two_ne_nat (by omega) hm_eq
  split_ifs with hlt
  · rw [Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg m) sqrt_two_pos.le), hid,
      Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    have hpos_prod : 0 < Real.sqrt 2 * θ := mul_pos sqrt_two_pos hθ_pos
    constructor <;> linarith
  · have hgt : 1 < Real.sqrt 2 * θ := lt_of_le_of_ne (not_lt.mp hlt) hne_one.symm
    have hlt2 : Real.sqrt 2 * θ < 2 := by have := sqrt_two_lt_two; nlinarith
    rw [Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg m) sqrt_two_pos.le), hid,
      Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
    constructor <;> linarith

/-- **Two-step formula (Case 1: $n > 0$ even, $f(n)$ even)**: $f^{\circ 2}(n) = n / 2 - 1$. -/
theorem sqrtTwoCollatzMap_iterate_two_of_even_of_even {n : ℕ} (hn0 : 0 < n) (hn : Even n)
    (hfn : Even (sqrtTwoCollatzMap n)) :
    sqrtTwoCollatzMap (sqrtTwoCollatzMap n) = n / 2 - 1 := by
  obtain ⟨k, rfl⟩ := hn
  have hk : 1 ≤ k := by omega
  have hdiv : (k + k) / 2 = k := by omega
  rw [hdiv]
  rw [← two_mul] at hfn ⊢
  rw [sqrtTwoCollatzMap_of_even hfn, sqrtTwoCollatzMap_two_mul, floor_natSeq_sqrt_two_div hk]

/-- **Two-step formula (Case 2: $n > 0$ even, $f(n)$ odd)**: writing
$\theta = n / \sqrt{2} - f(n) \in (0, 1)$, $f^{\circ 2}(n) = n - 1$ (odd) if
$\sqrt{2}\theta < 1$, and $f^{\circ 2}(n) = n - 2$ (even) otherwise. -/
theorem sqrtTwoCollatzMap_iterate_two_of_even_of_odd {n : ℕ} (hn0 : 0 < n) (hn : Even n)
    (hfn : Odd (sqrtTwoCollatzMap n)) :
    sqrtTwoCollatzMap (sqrtTwoCollatzMap n) =
      if Real.sqrt 2 * ((n : ℝ) / Real.sqrt 2 - (sqrtTwoCollatzMap n : ℝ)) < 1
      then n - 1 else n - 2 := by
  obtain ⟨k, rfl⟩ := hn
  have hk : 1 ≤ k := by omega
  rw [← two_mul] at hfn ⊢
  have hdiv : ((2 * k : ℕ) : ℝ) / Real.sqrt 2 = (k : ℝ) * Real.sqrt 2 := by
    rw [div_eq_iff sqrt_two_pos.ne', mul_assoc, Real.mul_self_sqrt (by norm_num)]
    push_cast; ring
  rw [sqrtTwoCollatzMap_of_odd hfn, sqrtTwoCollatzMap_two_mul, hdiv,
    floor_natSeq_sqrt_two_mul hk]

/-- **Two-step formula (Case 3: $n$ odd, $f(n)$ even)**: $f^{\circ 2}(n) = n - 1$. -/
theorem sqrtTwoCollatzMap_iterate_two_of_odd_of_even {n : ℕ} (hn : Odd n)
    (hfn : Even (sqrtTwoCollatzMap n)) :
    sqrtTwoCollatzMap (sqrtTwoCollatzMap n) = n - 1 := by
  have hn1 : 1 ≤ n := by obtain ⟨k, rfl⟩ := hn; omega
  rw [sqrtTwoCollatzMap_of_even hfn, sqrtTwoCollatzMap_odd_eq_natSeq hn,
    floor_natSeq_sqrt_two_div hn1]

/-- In Case 3 ($n$ odd and $f(n)$ even), $f^{\circ 2}(n) = n - 1$ is unconditionally **even**
(zero odd probability). -/
theorem even_sqrtTwoCollatzMap_iterate_two_of_odd_of_even {n : ℕ} (hn : Odd n)
    (hfn : Even (sqrtTwoCollatzMap n)) :
    Even (sqrtTwoCollatzMap (sqrtTwoCollatzMap n)) := by
  rw [sqrtTwoCollatzMap_iterate_two_of_odd_of_even hn hfn]
  obtain ⟨k, rfl⟩ := hn
  exact ⟨k, by omega⟩

/-- **Two-step formula (Case 4: $n$ odd, $f(n)$ odd)**: writing
$\theta = n\sqrt{2} - f(n) \in (0, 1)$, $f^{\circ 2}(n) = 2n - 1$ (odd) if
$\sqrt{2}\theta < 1$, and $f^{\circ 2}(n) = 2n - 2$ (even) otherwise. -/
theorem sqrtTwoCollatzMap_iterate_two_of_odd_of_odd {n : ℕ} (hn : Odd n)
    (hfn : Odd (sqrtTwoCollatzMap n)) :
    sqrtTwoCollatzMap (sqrtTwoCollatzMap n) =
      if Real.sqrt 2 * ((n : ℝ) * Real.sqrt 2 - (sqrtTwoCollatzMap n : ℝ)) < 1
      then 2 * n - 1 else 2 * n - 2 := by
  have hn1 : 1 ≤ n := by obtain ⟨k, rfl⟩ := hn; omega
  rw [sqrtTwoCollatzMap_of_odd hfn, sqrtTwoCollatzMap_odd_eq_natSeq hn,
    floor_natSeq_sqrt_two_mul hn1]

/-- Algebraic two-step heuristic odd-parity combination
$\frac{1}{2} \cdot \frac{1}{2} \cdot \left(\frac{1}{2} + \frac{\sqrt{2}}{2} + 0 +
\frac{\sqrt{2}}{2}\right) = \frac{2\sqrt{2} + 1}{8}$. -/
theorem two_step_heuristic_odd_prob :
    (1 / 2 : ℝ) * (1 / 2) * (1 / 2 + Real.sqrt 2 / 2 + 0 + Real.sqrt 2 / 2) =
      (2 * Real.sqrt 2 + 1) / 8 := by ring

/-- Algebraic three-step heuristic odd-parity combination
$\frac{1}{4}\left(\frac{1}{2}\cdot\frac{1}{2} + \frac{1}{2}\cdot\frac{\sqrt{2}}{2} +
\left(\frac{\sqrt{2}}{2}\right)^2 + 1\cdot\frac{1}{2} +
\left(\frac{\sqrt{2}}{2}\right)^2\right) = \frac{\sqrt{2} + 7}{16}$. -/
theorem three_step_heuristic_odd_prob :
    (1 / 4 : ℝ) * ((1 / 2) * (1 / 2) + (1 / 2) * (Real.sqrt 2 / 2) +
      (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) + 1 * (1 / 2) +
      (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2)) = (Real.sqrt 2 + 7) / 16 := by
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  nlinarith

/-- Exact algebraic specialization at the conjectured odd-parity limit
$p_\infty = (8 + 3\sqrt{2})/23$: the complementary even-parity density is
$\alpha = (15 - 3\sqrt{2})/23$ and the corresponding root growth factor is
$\delta = \sqrt{2} / 2^\alpha = 2^{1/2 - \alpha} = 2^{(6\sqrt{2} - 7)/46}$. -/
theorem conjectured_asymptotic_parity_and_growth :
    let p : ℝ := (8 + 3 * Real.sqrt 2) / 23
    let α : ℝ := 1 - p
    α = (15 - 3 * Real.sqrt 2) / 23 ∧
      Real.sqrt 2 / (2 : ℝ) ^ α = (2 : ℝ) ^ (1 / 2 - α) ∧
      (2 : ℝ) ^ (1 / 2 - α) = (2 : ℝ) ^ ((6 * Real.sqrt 2 - 7) / 46) := by
  dsimp only
  refine ⟨by ring, ?_, ?_⟩
  · rw [Real.sqrt_eq_rpow 2, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
  · congr 1; ring

end Papers.arxiv_2302_01904
