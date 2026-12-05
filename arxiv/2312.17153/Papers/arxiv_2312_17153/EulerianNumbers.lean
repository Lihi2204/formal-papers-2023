module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tian-Xiao He, "The $m$th-order Eulerian
   Numbers", arXiv:2312.17153 (v1), https://arxiv.org/abs/2312.17153v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Combinatorics.Derangements.EulerianSeries
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Interval.Finset.Nat

/-!
# $m$th-Order Eulerian Numbers, $m$-Stirling Permutations, and Row Generating Polynomials

This module formalizes the combinatorial foundations of $m$th-order Eulerian numbers and
$m$th-order Eulerian polynomials from Tian-Xiao He, *The $m$th-order Eulerian Numbers*
(`arXiv:2312.17153v1`), under standard Lean axioms:

1. **Multisets and $m$-Stirling permutations**: `stirlMultiset m n` represents
   $\{1^m, \ldots, n^m\}$; `IsStirlingBetween` encodes betweenness ($u < v < r$ and $w_u = w_r$
   imply $w_v \le w_u$); and `stirlingPermFinset m n` enumerates all $m$-Stirling permutations of
   order $n$.
2. **Descent statistics and $m$th-order Eulerian numbers**: `wordDescentCount` counts strict
   interior descents $w_j > w_{j + 1}$, and `higherEulerian m n k` counts permutations in
   `stirlingPermFinset m n` with $k$ descents. `wordTerminalDescentCount` models the literal
   terminal-index clause $j = m n$ in the source text alongside concrete discrepancy witnesses.
3. **Combinatorial block-insertion recurrence, specializations, and low-order tables**: Because
   the $m$ occurrences of $1$ in any $w \in Q_{m(n + 1)}$ form a single contiguous block
   `List.replicate m 1`, inserting `List.replicate m 1` into `v.map (· + 1)` gives a bijection
   between `stirlingPermFinset m n × Fin (m * n + 1)` and `stirlingPermFinset m (n + 1)`. Tracking
   `wordDescentCount` across the $m n + 1$ slots proves `higherEulerian_succ_succ` and
   `higherEulerian_recurrence`, specializations for $m = 1, 2, 3, 4$, agreement with
   `Nat.eulerianNumber` and symmetry at $m = 1$, parametric rows $n = 1, \ldots, 5$, and tables for
   $m = 1, 2, 3, 4$.
4. **$m$th-order Eulerian polynomials and row sums**: `higherEulerianPoly R m n` defines
   $S_{m; n}(t) = \sum_{k = 0}^{n - 1} T^{(m)}_{n, k} t^k$, satisfies the differential recurrence
   $S_{m; n + 1}(t) = (1 + m n t) S_{m; n}(t) + t (1 - t) S'_{m; n}(t)$ over rings and via `deriv`
   on $\mathbb{R}$, and yields row sums and $|Q_{m n}| = \prod_{j = 0}^{n - 1} (j m + 1)$.

## Main declarations

* `Papers.arxiv_2312_17153.stirlMultiset`, `Papers.arxiv_2312_17153.IsStirlingBetween`,
  `Papers.arxiv_2312_17153.stirlingPermFinset`,
  `Papers.arxiv_2312_17153.mem_stirlingPermFinset_iff`: carrier multiset, betweenness predicate,
  and finite set of $m$-Stirling permutations.
* `Papers.arxiv_2312_17153.wordDescentCount`, `Papers.arxiv_2312_17153.higherEulerian`,
  `Papers.arxiv_2312_17153.wordTerminalDescentCount`,
  `Papers.arxiv_2312_17153.wordTerminalDescentCount_eq_succ`: interior descent statistic,
  $m$th-order Eulerian numbers, and terminal-descent comparison witnesses.
* `Papers.arxiv_2312_17153.higherEulerian_succ_succ`,
  `Papers.arxiv_2312_17153.higherEulerian_recurrence`,
  `Papers.arxiv_2312_17153.higherEulerian_one_eq_eulerianNumber`,
  `Papers.arxiv_2312_17153.higherEulerian_one_sub`: combinatorial recurrence, specializations for
  $m = 1, 2, 3, 4$, bridge to `Nat.eulerianNumber`, and first-order palindromic symmetry.
* `Papers.arxiv_2312_17153.higherEulerianPoly`,
  `Papers.arxiv_2312_17153.higherEulerianPoly_succ`,
  `Papers.arxiv_2312_17153.eval_higherEulerianPoly_succ`,
  `Papers.arxiv_2312_17153.sum_higherEulerian`,
  `Papers.arxiv_2312_17153.card_stirlingPermFinset`: $m$th-order Eulerian polynomials,
  differential recurrence, row sums, and total cardinality of `stirlingPermFinset m n`.

## Source correspondence

- `main.tex` (`arXiv:2312.17153v1`, Sections 1 and 2):
  - Section 1 (`main.tex:151-180`): `higherEulerian_one_eq_eulerianNumber`,
    `higherEulerian_one_sub`.
  - `\label{def:2.1}` (`main.tex:191-205`): `stirlMultiset`, `IsStirlingBetween`,
    `stirlingPermFinset`, `wordDescentCount`, `higherEulerian`, `wordTerminalDescentCount`,
    `wordTerminalDescentCount_eq_succ`, `card_filter_wordTerminalDescentCount_one_one`,
    `card_filter_wordTerminalDescentCount_one_zero`,
    `card_filter_wordTerminalDescentCount_two_three_zero`, `higherEulerian_two_three_zero`,
    `higherEulerian_two_three_one`, `higherEulerian_two_three_two`,
    `card_stirlingPermFinset_two_three`.
  - `\label{thm:2.2}`, `\label{2.1}`–`\label{2.4}` (`main.tex:207-232`):
    `higherEulerian_zero_right`, `higherEulerian_one_left_zero`,
    `higherEulerian_one_eq_zero_of_ne`, `higherEulerian_succ_succ`,
    `higherEulerian_eq_zero_of_le`, `higherEulerian_pos`, `higherEulerian_recurrence`,
    `higherEulerian_one_recurrence`, `higherEulerian_two_recurrence`,
    `higherEulerian_three_recurrence`, `higherEulerian_four_recurrence`.
  - `\label{2.5}`–`\label{2.8-2}` (`main.tex:245-306`): parametric row formulas
    `higherEulerian_two_one` through `higherEulerian_five_four` and table entries for
    $m = 1, 2, 3, 4$.
  - `\label{thm:2.3}`, `\label{2.10}` (`main.tex:313-352`):
    `higherEulerianPoly`, `higherEulerianPoly_one_eq_hirzebruchEulerianPoly`,
    `higherEulerianPoly_succ_add_X_sq_mul_derivative`, `higherEulerianPoly_succ`,
    `eval_higherEulerianPoly_succ_derivative`, `eval_higherEulerianPoly_succ`.
  - `\label{cor:2.4}`, `\label{2.12}` (`main.tex:354-375`):
    `sum_higherEulerian_succ`, `sum_higherEulerian`, `card_stirlingPermFinset`.

## Formalization Notes

- In Definition 2.1 (`main.tex:192`, `arXiv:2312.17153v1`), the parenthetical gloss defines a
  descent by "$a_j > a_{j + 1}$ or $j = m n$ for $j \in [m n]$" and writes $T^{(m)}_{1, 1} = 1$,
  while simultaneously stating "$T^{(m)}(n, k) = 0$ for all $k \ge n$", giving $T^{(2)}_{3, 0} = 1$,
  $T^{(2)}_{3, 1} = 8$, $T^{(2)}_{3, 2} = 6$ in the immediately following example (`main.tex:205`),
  and using $T^{(m)}_{1, 0} = 1$ in Theorem 2.2 (`main.tex:213`) and throughout Sections 2–4.
  Including the terminal index $j = m n$ shifts every nonempty word's descent count up by $1$
  (`wordTerminalDescentCount_eq_succ`), yielding $1$ rather than $0$ at $n = 1, k = 1$
  (`card_filter_wordTerminalDescentCount_one_one`) and $0$ rather than $1$ at $k = 0$
  (`card_filter_wordTerminalDescentCount_one_zero`,
  `card_filter_wordTerminalDescentCount_two_three_zero`). Accordingly, `wordDescentCount` and
  `higherEulerian` use standard strict interior descents $a_j > a_{j + 1}$ ($1 \le j \le m n - 1$).
-/

@[expose] public section

open scoped Polynomial

namespace Papers.arxiv_2312_17153

/-! ### Multisets and $m$-Stirling permutations -/

/-- The multiset $\{1^m, 2^m, \ldots, n^m\}$ in which each $i \in \{1, \ldots, n\}$ has
multiplicity $m$. -/
def stirlMultiset (m n : ℕ) : Multiset ℕ := ∑ i ∈ Finset.Icc 1 n, Multiset.replicate m i

/-- Definitional sum expansion of `stirlMultiset`. -/
theorem stirlMultiset_def (m n : ℕ) :
    stirlMultiset m n = ∑ i ∈ Finset.Icc 1 n, Multiset.replicate m i := rfl

/-- At $n = 0$, `stirlMultiset m 0` is the empty multiset. -/
@[simp, grind =] theorem stirlMultiset_zero_right (m : ℕ) : stirlMultiset m 0 = 0 := by
  simp [stirlMultiset]

/-- At $m = 0$, `stirlMultiset 0 n` is the empty multiset. -/
@[simp, grind =] theorem stirlMultiset_zero_left (n : ℕ) : stirlMultiset 0 n = 0 := by
  simp [stirlMultiset]

/-- Stepping $n$ to $n + 1$ appends $m$ copies of $n + 1$ to `stirlMultiset m n`. -/
theorem stirlMultiset_succ (m n : ℕ) :
    stirlMultiset m (n + 1) = stirlMultiset m n + Multiset.replicate m (n + 1) := by
  have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [stirlMultiset_def, hIcc, Finset.sum_insert (by simp), add_comm, ← stirlMultiset_def]

/-- Multiplicity of $x$ in `stirlMultiset m n`: $m$ for $1 \le x \le n$ and $0$ otherwise. -/
@[simp, grind =] theorem count_stirlMultiset (m n x : ℕ) :
    (stirlMultiset m n).count x = if 1 ≤ x ∧ x ≤ n then m else 0 := by
  induction n with
  | zero => rw [stirlMultiset_zero_right, Multiset.count_zero]; split_ifs <;> omega
  | succ n ih =>
    rw [stirlMultiset_succ, Multiset.count_add, ih, Multiset.count_replicate]; split_ifs <;> omega

/-- The cardinality of `stirlMultiset m n` is $m n$. -/
@[simp, grind =] theorem card_stirlMultiset (m n : ℕ) : (stirlMultiset m n).card = m * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [stirlMultiset_succ, Multiset.card_add, ih, Multiset.card_replicate, Nat.mul_succ]

/-- Membership in `stirlMultiset m n` holds if and only if $1 \le m$ and $1 \le x \le n$. -/
theorem mem_stirlMultiset_iff {m n x : ℕ} : x ∈ stirlMultiset m n ↔ 1 ≤ m ∧ 1 ≤ x ∧ x ≤ n := by
  rw [← Multiset.count_pos, count_stirlMultiset]; split_ifs <;> omega

private lemma map_succ_stirlMultiset_add_replicate (m n : ℕ) :
    (stirlMultiset m n).map (· + 1) + Multiset.replicate m 1 = stirlMultiset m (n + 1) := by
  ext x; rw [Multiset.count_add, Multiset.count_replicate, count_stirlMultiset]
  cases x with
  | zero => rw [Multiset.count_eq_zero_of_notMem (by simp)]; simp
  | succ x =>
    have hinj : Function.Injective (fun y : ℕ ↦ y + 1) := fun _ _ h ↦ Nat.succ.inj h
    rw [Multiset.count_map_eq_count' (fun y : ℕ ↦ y + 1) _ hinj x, count_stirlMultiset]
    split_ifs <;> omega

/-- The $m$-Stirling betweenness condition on a word $w$: whenever $u < v < r$ and $w_u = w_r$,
the intermediate entry satisfies $w_v \le w_u$. -/
def IsStirlingBetween (w : List ℕ) : Prop :=
  ∀ u v r : Fin w.length, u < v → v < r → w[u.val] = w[r.val] → w[v.val] ≤ w[u.val]

/-- Computable decidability instance for `IsStirlingBetween`. -/
instance instDecidablePredIsStirlingBetween : DecidablePred IsStirlingBetween := fun w ↦
  inferInstanceAs (Decidable
    (∀ u v r : Fin w.length, u < v → v < r → w[u.val] = w[r.val] → w[v.val] ≤ w[u.val]))

/-- Index-based characterization of `IsStirlingBetween` over natural-number indices. -/
theorem isStirlingBetween_iff {w : List ℕ} :
    IsStirlingBetween w ↔
      ∀ (u v r : ℕ) (hu : u < w.length) (hv : v < w.length) (hr : r < w.length),
        u < v → v < r → w[u] = w[r] → w[v] ≤ w[u] :=
  ⟨fun hw u v r hu hv hr huv hvr heq ↦ hw ⟨u, hu⟩ ⟨v, hv⟩ ⟨r, hr⟩ huv hvr heq,
   fun hw u v r huv hvr heq ↦ hw u.val v.val r.val u.isLt v.isLt r.isLt huv hvr heq⟩

/-- The empty word trivially satisfies `IsStirlingBetween`. -/
@[simp] theorem isStirlingBetween_nil : IsStirlingBetween [] := fun u ↦ Fin.elim0 u

/-- Every singleton word satisfies `IsStirlingBetween`. -/
@[simp] theorem isStirlingBetween_singleton (a : ℕ) : IsStirlingBetween [a] := by
  rw [isStirlingBetween_iff]; intro u v r hu hv hr _ _ _
  simp only [List.length_singleton] at hu hv hr; omega

/-- Every constant word `List.replicate m a` satisfies `IsStirlingBetween`. -/
@[simp] theorem isStirlingBetween_replicate (m a : ℕ) :
    IsStirlingBetween (List.replicate m a) := by
  rw [isStirlingBetween_iff]; intro u v r hu hv _ _ _ _; simp

private lemma sublist_index_mono {w₁ w₂ : List ℕ} (h : List.Sublist w₁ w₂) :
    ∃ f : Fin w₁.length → Fin w₂.length,
      StrictMono f ∧ ∀ i : Fin w₁.length, w₁[i.val] = w₂[(f i).val] := by
  induction h with
  | slnil => exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | cons a _ ih =>
    obtain ⟨f, hfmono, hfeq⟩ := ih
    exact ⟨fun i ↦ (f i).succ, fun _ _ hij ↦ Fin.succ_lt_succ_iff.mpr (hfmono hij),
      fun i ↦ by simpa using hfeq i⟩
  | cons_cons a _ ih =>
    obtain ⟨f, hfmono, hfeq⟩ := ih
    refine ⟨Fin.cases 0 (fun i ↦ (f i).succ), fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact absurd hij (lt_irrefl _)
        | succ _ => exact Fin.succ_pos _
      | succ _ =>
        cases j using Fin.cases with
        | zero => exact absurd hij (Fin.not_lt_zero _)
        | succ _ => exact Fin.succ_lt_succ_iff.mpr (hfmono (Fin.succ_lt_succ_iff.mp hij))
    · cases i using Fin.cases with
      | zero => rfl
      | succ i' => simpa using hfeq i'

/-- `IsStirlingBetween` is hereditary under taking sublists. -/
theorem isStirlingBetween_sublist {w₁ w₂ : List ℕ} (hsub : List.Sublist w₁ w₂)
    (hw₂ : IsStirlingBetween w₂) : IsStirlingBetween w₁ := by
  obtain ⟨f, hfmono, hfeq⟩ := sublist_index_mono hsub
  intro u v r huv hvr heq; rw [hfeq v, hfeq u]
  exact hw₂ (f u) (f v) (f r) (hfmono huv) (hfmono hvr) (by rw [← hfeq u, ← hfeq r, heq])

/-- Any prefix `w.take i` of an $m$-Stirling word satisfies `IsStirlingBetween`. -/
theorem isStirlingBetween_take {w : List ℕ} (hw : IsStirlingBetween w) (i : ℕ) :
    IsStirlingBetween (w.take i) := isStirlingBetween_sublist (List.take_sublist i w) hw

/-- Any suffix `w.drop i` of an $m$-Stirling word satisfies `IsStirlingBetween`. -/
theorem isStirlingBetween_drop {w : List ℕ} (hw : IsStirlingBetween w) (i : ℕ) :
    IsStirlingBetween (w.drop i) := isStirlingBetween_sublist (List.drop_sublist i w) hw

/-- Translating all entries of a word by a constant preserves `IsStirlingBetween`. -/
@[simp, grind =] theorem isStirlingBetween_map_add_right (w : List ℕ) (c : ℕ) :
    IsStirlingBetween (w.map (· + c)) ↔ IsStirlingBetween w := by
  simp only [isStirlingBetween_iff, List.length_map, List.getElem_map]
  constructor <;> intro hw u v r hu hv hr huv hvr heq
  · have := hw u v r hu hv hr huv hvr (by omega); omega
  · have := hw u v r hu hv hr huv hvr (by omega); omega

/-- The finite set $Q_{m n}$ of all $m$-Stirling permutations of `stirlMultiset m n`. -/
def stirlingPermFinset (m n : ℕ) : Finset (List ℕ) :=
  ((Fintype.piFinset fun _ : Fin (m * n) ↦ Finset.Icc 1 n).image List.ofFn).filter fun w ↦
    (w : Multiset ℕ) = stirlMultiset m n ∧ IsStirlingBetween w

/-- Definitional expansion of `stirlingPermFinset`. -/
theorem stirlingPermFinset_def (m n : ℕ) :
    stirlingPermFinset m n =
      ((Fintype.piFinset fun _ : Fin (m * n) ↦ Finset.Icc 1 n).image List.ofFn).filter
        fun w : List ℕ ↦ (w : Multiset ℕ) = stirlMultiset m n ∧ IsStirlingBetween w := rfl

/-- Membership in `stirlingPermFinset m n` holds if and only if $w$ is a permutation of
`stirlMultiset m n` satisfying `IsStirlingBetween w`. -/
@[simp, grind =] theorem mem_stirlingPermFinset_iff {m n : ℕ} {w : List ℕ} :
    w ∈ stirlingPermFinset m n ↔
      (w : Multiset ℕ) = stirlMultiset m n ∧ IsStirlingBetween w := by
  rw [stirlingPermFinset_def, Finset.mem_filter]
  refine ⟨fun h ↦ h.2, fun ⟨hms, hst⟩ ↦ ⟨?_, hms, hst⟩⟩
  have hlen : w.length = m * n := by simpa using congr_arg Multiset.card hms
  rw [Finset.mem_image]
  refine ⟨fun i ↦ w[i.val]'(by omega), Fintype.mem_piFinset.mpr fun i ↦ ?_,
    List.ext_getElem (by simp [hlen]) fun _ _ _ ↦ by simp⟩
  have hmem : w[i.val]'(by omega) ∈ stirlMultiset m n :=
    hms ▸ Multiset.mem_coe.mpr (List.getElem_mem _)
  exact Finset.mem_Icc.mpr (mem_stirlMultiset_iff.mp hmem).2

/-- Every word in `stirlingPermFinset m n` has length $m n$. -/
theorem length_of_mem_stirlingPermFinset {m n : ℕ} {w : List ℕ}
    (hw : w ∈ stirlingPermFinset m n) : w.length = m * n := by
  simpa using congr_arg Multiset.card (mem_stirlingPermFinset_iff.mp hw).1

/-- At $n = 0$, `stirlingPermFinset m 0` consists solely of the empty word. -/
@[simp, grind =] theorem stirlingPermFinset_zero_right (m : ℕ) : stirlingPermFinset m 0 = {[]} := by
  ext w; simp only [mem_stirlingPermFinset_iff, stirlMultiset_zero_right, Multiset.coe_eq_zero,
    Finset.mem_singleton]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ isStirlingBetween_nil⟩⟩

/-- At $m = 0$, `stirlingPermFinset 0 n` consists solely of the empty word. -/
@[simp, grind =] theorem stirlingPermFinset_zero_left (n : ℕ) : stirlingPermFinset 0 n = {[]} := by
  ext w; simp only [mem_stirlingPermFinset_iff, stirlMultiset_zero_left, Multiset.coe_eq_zero,
    Finset.mem_singleton]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ isStirlingBetween_nil⟩⟩

/-- At $n = 1$, `stirlingPermFinset m 1` consists solely of `List.replicate m 1`. -/
@[simp, grind =] theorem stirlingPermFinset_one_right (m : ℕ) :
    stirlingPermFinset m 1 = {List.replicate m 1} := by
  have hms1 : stirlMultiset m 1 = Multiset.replicate m 1 := by simp [stirlMultiset]
  ext w; rw [mem_stirlingPermFinset_iff, Finset.mem_singleton, hms1]
  refine ⟨fun ⟨hms, _⟩ ↦ List.eq_replicate_iff.mpr ⟨by simpa using congr_arg Multiset.card hms,
    fun x hx ↦ (Multiset.mem_replicate.mp (hms ▸ Multiset.mem_coe.mpr hx)).2⟩, ?_⟩
  rintro rfl; exact ⟨Multiset.coe_replicate m 1, isStirlingBetween_replicate m 1⟩

/-! ### Descent statistics, $m$th-order Eulerian numbers, and terminal-descent comparison -/

/-- Number of strict interior descents $w_j > w_{j + 1}$ ($0 \le j < |w| - 1$) of a word $w$. -/
def wordDescentCount (w : List ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin (w.length - 1))).filter fun j ↦ w[j.val + 1] < w[j.val]).card

/-- Definitional expansion of `wordDescentCount`. -/
theorem wordDescentCount_def (w : List ℕ) :
    wordDescentCount w =
      ((Finset.univ : Finset (Fin (w.length - 1))).filter fun j ↦ w[j.val + 1] < w[j.val]).card :=
  rfl

/-- The empty word has $0$ descents. -/
@[simp, grind =]
theorem wordDescentCount_nil : wordDescentCount [] = 0 := by simp [wordDescentCount]

/-- Every singleton word has $0$ descents. -/
@[simp, grind =]
theorem wordDescentCount_singleton (a : ℕ) : wordDescentCount [a] = 0 := by simp [wordDescentCount]

/-- Recursive step for `wordDescentCount` on a word of length at least $2$. -/
theorem wordDescentCount_cons_cons (a b : ℕ) (w : List ℕ) :
    wordDescentCount (a :: b :: w) = (if b < a then 1 else 0) + wordDescentCount (b :: w) := by
  rw [wordDescentCount_def, wordDescentCount_def, Finset.card_filter, Finset.card_filter]
  change (∑ j : Fin (w.length + 1),
      if (a :: b :: w)[j.val + 1]'(Nat.succ_lt_succ j.isLt) <
        (a :: b :: w)[j.val]'(Nat.lt_succ_of_lt j.isLt) then 1 else 0) =
    (if b < a then 1 else 0) + ∑ j : Fin w.length,
      if (b :: w)[j.val + 1]'(Nat.succ_lt_succ j.isLt) <
        (b :: w)[j.val]'(Nat.lt_succ_of_lt j.isLt) then 1 else 0
  rw [Fin.univ_succ, Finset.sum_cons, Finset.sum_map]; rfl

/-- Every constant word `List.replicate m a` has $0$ descents. -/
@[simp, grind =]
theorem wordDescentCount_replicate (m a : ℕ) : wordDescentCount (List.replicate m a) = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m =>
      rw [List.replicate_succ, List.replicate_succ, wordDescentCount_cons_cons,
        ← List.replicate_succ]
      simp [ih]

private lemma wordDescentCount_map_add_right (w : List ℕ) (c : ℕ) :
    wordDescentCount (w.map (· + c)) = wordDescentCount w := by
  induction w with
  | nil => simp
  | cons a w ih =>
    cases w with
    | nil => simp
    | cons b u =>
      simp only [List.map_cons] at ih ⊢
      rw [wordDescentCount_cons_cons, wordDescentCount_cons_cons, ih]
      congr 1; split_ifs <;> omega

private lemma wordDescentCount_append_snoc_cons (u : List ℕ) (x y : ℕ) (v : List ℕ) :
    wordDescentCount ((u ++ [x]) ++ (y :: v)) =
      wordDescentCount (u ++ [x]) + (if y < x then 1 else 0) + wordDescentCount (y :: v) := by
  induction u with
  | nil => simpa using wordDescentCount_cons_cons x y v
  | cons a u ih =>
    cases u with
    | nil =>
      simp only [List.cons_append, List.nil_append] at ih ⊢
      rw [wordDescentCount_cons_cons, ih, wordDescentCount_cons_cons, wordDescentCount_singleton]
      omega
    | cons b u' =>
      simp only [List.cons_append] at ih ⊢
      rw [wordDescentCount_cons_cons, ih, wordDescentCount_cons_cons]; omega

/-- The $m$th-order Eulerian number $T^{(m)}_{n, k}$, counting $m$-Stirling permutations of order
$n$ with $k$ descents. -/
def higherEulerian (m n k : ℕ) : ℕ :=
  ((stirlingPermFinset m n).filter fun w ↦ wordDescentCount w = k).card

/-- Definitional expansion of `higherEulerian`. -/
theorem higherEulerian_def (m n k : ℕ) :
    higherEulerian m n k =
      ((stirlingPermFinset m n).filter fun w ↦ wordDescentCount w = k).card := rfl

/-- Variant descent count including the terminal position $j = |w| - 1$ alongside strict interior
descents $w_j > w_{j + 1}$, modeling the literal clause "$a_j > a_{j + 1}$ or $j = m n$" in the
source text. -/
def wordTerminalDescentCount (w : List ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin w.length)).filter fun j ↦
    if h : j.val + 1 < w.length then w[j.val + 1] < w[j.val] else True).card

/-- Definitional expansion of `wordTerminalDescentCount`. -/
theorem wordTerminalDescentCount_def (w : List ℕ) :
    wordTerminalDescentCount w =
      ((Finset.univ : Finset (Fin w.length)).filter fun j ↦
        if h : j.val + 1 < w.length then w[j.val + 1] < w[j.val] else True).card := rfl

/-- On every nonempty word $w$, including the terminal index shifts the descent count up by $1$:
`wordTerminalDescentCount w = wordDescentCount w + 1`. -/
theorem wordTerminalDescentCount_eq_succ {w : List ℕ} (hw : w ≠ []) :
    wordTerminalDescentCount w = wordDescentCount w + 1 := by
  cases w with
  | nil => contradiction
  | cons a u =>
    rw [wordTerminalDescentCount_def, wordDescentCount_def, Finset.card_filter, Finset.card_filter]
    change (∑ j : Fin (u.length + 1),
        if (if h : j.val + 1 < u.length + 1 then (a :: u)[j.val + 1]'h < (a :: u)[j.val]'j.isLt
          else True) then 1 else 0) =
      (∑ j : Fin u.length,
        if (a :: u)[j.val + 1]'(Nat.succ_lt_succ j.isLt) <
          (a :: u)[j.val]'(Nat.lt_succ_of_lt j.isLt) then 1 else 0) + 1
    rw [Fin.univ_castSuccEmb, Finset.sum_cons, Finset.sum_map, add_comm]
    have hrest :
        (∑ j ∈ (Finset.univ : Finset (Fin u.length)),
          if (if h : (Fin.castSuccEmb j).val + 1 < u.length + 1 then
            (a :: u)[(Fin.castSuccEmb j).val + 1]'h < (a :: u)[(Fin.castSuccEmb j).val]'
              (Fin.castSuccEmb j).isLt else True) then 1 else 0) =
        ∑ j ∈ (Finset.univ : Finset (Fin u.length)),
          if (a :: u)[j.val + 1]'(Nat.succ_lt_succ j.isLt) <
            (a :: u)[j.val]'(Nat.lt_succ_of_lt j.isLt) then 1 else 0 :=
      Finset.sum_congr rfl fun _ _ ↦ by simp
    rw [hrest]; simp

/-- Discrepancy witness at $n = 1, k = 1$: for $1 \le m$, counting the terminal index as a descent
gives $1$ word in `stirlingPermFinset m 1` with count $1$, conflicting with boundary vanishing
for $k \ge n$ at $n = 1, k = 1$. -/
theorem card_filter_wordTerminalDescentCount_one_one {m : ℕ} (hm : 1 ≤ m) :
    ((stirlingPermFinset m 1).filter fun w ↦ wordTerminalDescentCount w = 1).card = 1 := by
  have hne : List.replicate m 1 ≠ [] := by simp; omega
  rw [stirlingPermFinset_one_right, Finset.filter_singleton,
    wordTerminalDescentCount_eq_succ hne, wordDescentCount_replicate]; simp

/-- Discrepancy witness at $n = 1, k = 0$: for $1 \le m$, counting the terminal index as a descent
gives $0$ words in `stirlingPermFinset m 1` with count $0$, conflicting with
$T^{(m)}_{1, 0} = 1$. -/
theorem card_filter_wordTerminalDescentCount_one_zero {m : ℕ} (hm : 1 ≤ m) :
    ((stirlingPermFinset m 1).filter fun w ↦ wordTerminalDescentCount w = 0).card = 0 := by
  have hne : List.replicate m 1 ≠ [] := by simp; omega
  rw [stirlingPermFinset_one_right, Finset.filter_singleton,
    wordTerminalDescentCount_eq_succ hne, wordDescentCount_replicate]; simp

/-- Discrepancy witness on $(m, n) = (2, 3)$: no permutation in `stirlingPermFinset 2 3` has
`wordTerminalDescentCount w = 0`. -/
theorem card_filter_wordTerminalDescentCount_two_three_zero :
    ((stirlingPermFinset 2 3).filter fun w ↦ wordTerminalDescentCount w = 0).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro w hw
  have hne : w ≠ [] := fun hnil ↦ by
    have hlen := length_of_mem_stirlingPermFinset hw; simp [hnil] at hlen
  rw [wordTerminalDescentCount_eq_succ hne]; omega

/-! ### Combinatorial block-insertion bijection and triangular recurrence -/

private def insertOnesBlock (m : ℕ) (v : List ℕ) (i : ℕ) : List ℕ :=
  (v.map (· + 1)).take i ++ List.replicate m 1 ++ (v.map (· + 1)).drop i

private lemma length_insertOnesBlock (m : ℕ) (v : List ℕ) (i : ℕ) :
    (insertOnesBlock m v i).length = v.length + m := by
  unfold insertOnesBlock
  have h := congr_arg List.length (List.take_append_drop i (v.map (· + 1)))
  rw [List.length_append, List.length_map] at h
  rw [List.length_append, List.length_append, List.length_replicate]; omega

private lemma getElem_insertOnesBlock {m : ℕ} {v : List ℕ} {i : ℕ} (hi : i ≤ v.length)
    {k : ℕ} (hk : k < v.length + m) :
    (insertOnesBlock m v i)[k]'(by rw [length_insertOnesBlock]; exact hk) =
      if h1 : k < i then v[k]'(by omega) + 1
      else if h2 : k < i + m then 1 else v[k - m]'(by omega) + 1 := by
  unfold insertOnesBlock
  have htl : ((v.map (· + 1)).take i).length = i := by
    rw [List.length_take, List.length_map]; omega
  have hml : ((v.map (· + 1)).take i ++ List.replicate m 1).length = i + m := by
    rw [List.length_append, htl, List.length_replicate]
  split_ifs with h1 h2
  · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]; simp
  · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]; simp
  · rw [List.getElem_append_right (by omega)]
    simp only [hml, List.getElem_drop, List.getElem_map]; congr 2; omega

private lemma getElem_insertOnesBlock_eq_one_iff {m : ℕ} {v : List ℕ}
    (hge1 : ∀ idx (hidx : idx < v.length), 1 ≤ v[idx]) {i : ℕ} (hi : i ≤ v.length)
    {k : ℕ} (hk : k < v.length + m) :
    (insertOnesBlock m v i)[k]'(by rw [length_insertOnesBlock]; exact hk) = 1 ↔
      i ≤ k ∧ k < i + m := by
  rw [getElem_insertOnesBlock hi hk]; split_ifs with h1 h2
  · have := hge1 k (by omega); omega
  · omega
  · have := hge1 (k - m) (by omega); omega

private lemma getElem_insertOnesBlock_of_not_block {m : ℕ} {v : List ℕ} {i : ℕ}
    (hi : i ≤ v.length) {k : ℕ} (hk : k < v.length + m) (hnb : ¬ (i ≤ k ∧ k < i + m)) :
    (insertOnesBlock m v i)[k]'(by rw [length_insertOnesBlock]; exact hk) =
      v[if k < i then k else k - m]'(by split_ifs <;> omega) + 1 := by
  rw [getElem_insertOnesBlock hi hk]; split_ifs with h1 h2 <;> first | rfl | omega

private lemma getElem_ge_one_of_mem {m n : ℕ} {v : List ℕ} (hv : v ∈ stirlingPermFinset m n)
    (idx : ℕ) (hidx : idx < v.length) : 1 ≤ v[idx] := by
  have hmem : v[idx] ∈ stirlMultiset m n :=
    (mem_stirlingPermFinset_iff.mp hv).1 ▸ Multiset.mem_coe.mpr (List.getElem_mem _)
  exact (mem_stirlMultiset_iff.mp hmem).2.1

private lemma insertOnesBlock_mem_stirlingPermFinset {m n : ℕ} {v : List ℕ}
    (hv : v ∈ stirlingPermFinset m n) {i : ℕ} (hi : i ≤ m * n) :
    insertOnesBlock m v i ∈ stirlingPermFinset m (n + 1) := by
  have hvlen : v.length = m * n := length_of_mem_stirlingPermFinset hv
  obtain ⟨hvms, hvst⟩ := mem_stirlingPermFinset_iff.mp hv
  have hge1 := getElem_ge_one_of_mem hv
  have hi' : i ≤ v.length := by omega
  rw [mem_stirlingPermFinset_iff]; refine ⟨?_, ?_⟩
  · have hperm : (insertOnesBlock m v i : Multiset ℕ) =
        (v : Multiset ℕ).map (· + 1) + Multiset.replicate m 1 := by
      unfold insertOnesBlock; ext x
      have htd := congr_arg (List.count x) (List.take_append_drop i (v.map (· + 1)))
      rw [List.count_append] at htd
      simp only [Multiset.coe_count, List.count_append, List.count_replicate, beq_iff_eq,
        Multiset.count_add, Multiset.map_coe, Multiset.count_replicate]; omega
    rw [hperm, hvms, map_succ_stirlMultiset_add_replicate]
  · rw [isStirlingBetween_iff]; intro u q r hu hq hr huq hqr heq
    have hu' : u < v.length + m := length_insertOnesBlock m v i ▸ hu
    have hq' : q < v.length + m := length_insertOnesBlock m v i ▸ hq
    have hr' : r < v.length + m := length_insertOnesBlock m v i ▸ hr
    by_cases hu_blk : i ≤ u ∧ u < i + m
    · have hu1 := (getElem_insertOnesBlock_eq_one_iff hge1 hi' hu').mpr hu_blk
      have hr_blk := (getElem_insertOnesBlock_eq_one_iff hge1 hi' hr').mp (heq.symm.trans hu1)
      have hq1 := (getElem_insertOnesBlock_eq_one_iff hge1 hi' hq').mpr (by omega)
      omega
    · have hu_ne1 : (insertOnesBlock m v i)[u] ≠ 1 :=
        fun h1 ↦ hu_blk ((getElem_insertOnesBlock_eq_one_iff hge1 hi' hu').mp h1)
      have hr_blk : ¬ (i ≤ r ∧ r < i + m) :=
        fun hrb ↦ hu_ne1 (heq.trans ((getElem_insertOnesBlock_eq_one_iff hge1 hi' hr').mpr hrb))
      rw [getElem_insertOnesBlock_of_not_block hi' hu' hu_blk] at heq ⊢
      rw [getElem_insertOnesBlock_of_not_block hi' hr' hr_blk] at heq
      by_cases hq_blk : i ≤ q ∧ q < i + m
      · rw [(getElem_insertOnesBlock_eq_one_iff hge1 hi' hq').mpr hq_blk]; omega
      · rw [getElem_insertOnesBlock_of_not_block hi' hq' hq_blk]
        rw [isStirlingBetween_iff] at hvst
        have hvle := hvst (if u < i then u else u - m) (if q < i then q else q - m)
          (if r < i then r else r - m) (by split_ifs <;> omega) (by split_ifs <;> omega)
          (by split_ifs <;> omega) (by split_ifs <;> omega) (by split_ifs <;> omega) (by omega)
        omega

private lemma insertOnesBlock_index_le {m n : ℕ} (hm : 1 ≤ m)
    {v₁ v₂ : List ℕ} (hv₁ : v₁ ∈ stirlingPermFinset m n) (hv₂ : v₂ ∈ stirlingPermFinset m n)
    {i₁ i₂ : ℕ} (hi₁ : i₁ ≤ m * n) (hi₂ : i₂ ≤ m * n)
    (heq : insertOnesBlock m v₁ i₁ = insertOnesBlock m v₂ i₂) : i₂ ≤ i₁ := by
  have hlen₁ : v₁.length = m * n := length_of_mem_stirlingPermFinset hv₁
  have hlen₂ : v₂.length = m * n := length_of_mem_stirlingPermFinset hv₂
  have hk₁ : i₁ < v₁.length + m := by omega
  have hk₂ : i₁ < v₂.length + m := by omega
  have h1 : (insertOnesBlock m v₁ i₁)[i₁]'(by rw [length_insertOnesBlock]; exact hk₁) = 1 :=
    (getElem_insertOnesBlock_eq_one_iff (getElem_ge_one_of_mem hv₁) (by omega) hk₁).mpr (by omega)
  have h2 : (insertOnesBlock m v₂ i₂)[i₁]'(by rw [length_insertOnesBlock]; exact hk₂) = 1 := by
    simpa [heq] using h1
  exact ((getElem_insertOnesBlock_eq_one_iff (getElem_ge_one_of_mem hv₂) (by omega) hk₂).mp h2).1

private lemma insertOnesBlock_injective {m n : ℕ} (hm : 1 ≤ m)
    {v₁ v₂ : List ℕ} (hv₁ : v₁ ∈ stirlingPermFinset m n) (hv₂ : v₂ ∈ stirlingPermFinset m n)
    {i₁ i₂ : ℕ} (hi₁ : i₁ ≤ m * n) (hi₂ : i₂ ≤ m * n)
    (heq : insertOnesBlock m v₁ i₁ = insertOnesBlock m v₂ i₂) : v₁ = v₂ ∧ i₁ = i₂ := by
  have hii : i₁ = i₂ := le_antisymm
    (insertOnesBlock_index_le hm hv₂ hv₁ hi₂ hi₁ heq.symm)
    (insertOnesBlock_index_le hm hv₁ hv₂ hi₁ hi₂ heq)
  subst hii; refine ⟨?_, rfl⟩; unfold insertOnesBlock at heq
  have htl : ((v₁.map (· + 1)).take i₁).length = ((v₂.map (· + 1)).take i₁).length := by
    simp [length_of_mem_stirlingPermFinset hv₁, length_of_mem_stirlingPermFinset hv₂]
  obtain ⟨hleft, hdrop⟩ := List.append_inj heq (by simp [htl])
  obtain ⟨htake, _⟩ := List.append_inj hleft htl
  have hmap : v₁.map (· + 1) = v₂.map (· + 1) := by
    rw [← List.take_append_drop i₁ (v₁.map (· + 1)), htake, hdrop,
      List.take_append_drop i₁ (v₂.map (· + 1))]
  exact List.map_injective_iff.mpr (fun _ _ h ↦ Nat.succ.inj h) hmap

private lemma card_filter_getElem_eq (w : List ℕ) (a : ℕ) :
    ((Finset.univ : Finset (Fin w.length)).filter fun j ↦ w[j.val] = a).card = w.count a := by
  induction w with
  | nil => simp
  | cons b u ih =>
    rw [Finset.card_filter] at ih ⊢
    change (∑ j : Fin (u.length + 1), if (b :: u)[j.val]'j.isLt = a then 1 else 0) =
      (b :: u).count a
    rw [Fin.univ_succ, Finset.sum_cons, Finset.sum_map]
    change (if b = a then 1 else 0) + (∑ j : Fin u.length, if u[j.val] = a then 1 else 0) =
      (b :: u).count a
    rw [ih, List.count_cons, add_comm]; simp only [beq_iff_eq]

private lemma exists_insertOnesBlock_of_mem {m n : ℕ} (hm : 1 ≤ m) {w : List ℕ}
    (hw : w ∈ stirlingPermFinset m (n + 1)) :
    ∃ v ∈ stirlingPermFinset m n, ∃ i ≤ m * n, insertOnesBlock m v i = w := by
  have hwlen : w.length = m * n + m := by
    simpa [Nat.mul_succ] using length_of_mem_stirlingPermFinset hw
  obtain ⟨hwms, hwst⟩ := mem_stirlingPermFinset_iff.mp hw
  have hge1 := getElem_ge_one_of_mem hw
  let S : Finset (Fin w.length) := Finset.univ.filter fun j ↦ w[j.val] = 1
  have hScard : S.card = m := by
    have hc : w.count 1 = (stirlMultiset m (n + 1)).count 1 := by rw [← hwms, Multiset.coe_count]
    rw [card_filter_getElem_eq, hc, count_stirlMultiset]; simp
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  let a : Fin w.length := S.min' hSne
  let b : Fin w.length := S.max' hSne
  have hab : a ≤ b := S.min'_le b (S.max'_mem hSne)
  have ha1 : w[a.val] = 1 := (Finset.mem_filter.mp (S.min'_mem hSne)).2
  have hb1 : w[b.val] = 1 := (Finset.mem_filter.mp (S.max'_mem hSne)).2
  have hS_iff : ∀ q : Fin w.length, q ∈ S ↔ a ≤ q ∧ q ≤ b := fun q ↦ by
    refine ⟨fun hq ↦ ⟨S.min'_le q hq, S.le_max' q hq⟩, fun ⟨haq, hqb⟩ ↦ ?_⟩
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ q, ?_⟩
    rcases eq_or_lt_of_le haq with rfl | hlt1
    · exact ha1
    · rcases eq_or_lt_of_le hqb with rfl | hlt2
      · exact hb1
      · have hle1 : w[q.val] ≤ 1 := ha1 ▸ hwst a q b hlt1 hlt2 (ha1.trans hb1.symm)
        have := hge1 q.val q.isLt; omega
  have hmap_eq : S.map Fin.valEmbedding = Finset.Icc a.val b.val := by
    ext k; simp only [Finset.mem_map, Fin.valEmbedding_apply, Finset.mem_Icc]
    exact ⟨fun ⟨q, hq, hqk⟩ ↦ hqk ▸ ⟨(hS_iff q).mp hq |>.1, (hS_iff q).mp hq |>.2⟩,
      fun ⟨hak, hkb⟩ ↦ ⟨⟨k, lt_of_le_of_lt hkb b.isLt⟩,
        (hS_iff ⟨k, lt_of_le_of_lt hkb b.isLt⟩).mpr ⟨hak, hkb⟩, rfl⟩⟩
  have hb_eq : b.val + 1 = a.val + m := by
    have hc := congr_arg Finset.card hmap_eq
    rw [Finset.card_map, hScard, Nat.card_Icc] at hc
    have hle : a.val ≤ b.val := hab; omega
  have hai : a.val ≤ m * n := by have hbw := b.isLt; omega
  have hsplit : w = w.take a.val ++ (w.drop a.val).take m ++ w.drop (a.val + m) := by
    rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have hmid : (w.drop a.val).take m = List.replicate m 1 := by
    apply List.ext_getElem (by simp [hwlen]; omega); intro k hk _
    simp only [List.getElem_take, List.getElem_drop, List.getElem_replicate]
    have hk_len : a.val + k < w.length := by rw [List.length_take] at hk; omega
    have hmemS : (⟨a.val + k, hk_len⟩ : Fin w.length) ∈ S := by
      rw [hS_iff]; change a.val ≤ a.val + k ∧ a.val + k ≤ b.val
      rw [List.length_take] at hk; omega
    exact (Finset.mem_filter.mp hmemS).2
  let u : List ℕ := w.take a.val ++ w.drop (a.val + m)
  have hu_ge2 : ∀ x ∈ u, 2 ≤ x := fun x hx ↦ by
    rcases List.mem_append.mp hx with hxt | hxd
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hxt
      rw [List.length_take] at hk
      have hkw : k < w.length := by omega
      have hnotS : (⟨k, hkw⟩ : Fin w.length) ∉ S := by
        rw [hS_iff]; change ¬ (a.val ≤ k ∧ k ≤ b.val); omega
      have hne1 : w[k] ≠ 1 := fun h1 ↦ hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      have := hge1 k hkw; simp only [List.getElem_take]; omega
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hxd
      rw [List.length_drop] at hk
      have hkw : a.val + m + k < w.length := by omega
      have hnotS : (⟨a.val + m + k, hkw⟩ : Fin w.length) ∉ S := by
        rw [hS_iff]; change ¬ (a.val ≤ a.val + m + k ∧ a.val + m + k ≤ b.val); omega
      have hne1 : w[a.val + m + k] ≠ 1 :=
        fun h1 ↦ hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      have := hge1 (a.val + m + k) hkw; simp only [List.getElem_drop]; omega
  let v : List ℕ := u.map (· - 1)
  have hv_map : v.map (· + 1) = u := by
    rw [List.map_map]; nth_rw 2 [← List.map_id u]
    exact List.map_congr_left fun x hx ↦ by dsimp; have := hu_ge2 x hx; omega
  have htl : (w.take a.val).length = a.val := by rw [List.length_take]; omega
  have hinsert : insertOnesBlock m v a.val = w := by
    unfold insertOnesBlock; rw [hv_map]
    have hutake : u.take a.val = w.take a.val := by
      unfold u; rw [List.take_append_of_le_length (by omega), List.take_take, min_self]
    rw [hutake, List.drop_left' htl, ← hmid, ← hsplit]
  refine ⟨v, mem_stirlingPermFinset_iff.mpr ⟨?_, ?_⟩, a.val, hai, hinsert⟩
  · have hw_ms : (w : Multiset ℕ) = (u : Multiset ℕ) + Multiset.replicate m 1 := by
      ext x; have hc := congr_arg (List.count x) hsplit; rw [hmid] at hc
      simp only [Multiset.coe_count, Multiset.count_add, Multiset.count_replicate, u,
        List.count_append, List.count_replicate, beq_iff_eq] at hc ⊢; omega
    have heq_add : (v : Multiset ℕ).map (· + 1) + Multiset.replicate m 1 =
        (stirlMultiset m n).map (· + 1) + Multiset.replicate m 1 := by
      rw [Multiset.map_coe, hv_map, ← hw_ms, hwms, map_succ_stirlMultiset_add_replicate]
    exact Multiset.map_injective (fun _ _ h ↦ Nat.succ.inj h) (add_right_cancel heq_add)
  · rw [← isStirlingBetween_map_add_right v 1, hv_map]
    have hsub : List.Sublist u w := by
      rw [hsplit, List.append_assoc]
      exact List.Sublist.append (List.Sublist.refl _) (List.sublist_append_right _ _)
    exact isStirlingBetween_sublist hsub hwst

private def insertOnesEmb {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    {v // v ∈ stirlingPermFinset m n} × Fin (m * n + 1) ↪ List ℕ where
  toFun p := insertOnesBlock m p.1.val p.2.val
  inj' p₁ p₂ h := by
    obtain ⟨hv, hi⟩ := insertOnesBlock_injective hm p₁.1.prop p₂.1.prop
      (Nat.le_of_lt_succ p₁.2.isLt) (Nat.le_of_lt_succ p₂.2.isLt) h
    exact Prod.ext (Subtype.ext hv) (Fin.ext hi)

private lemma map_insertOnesEmb {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    ((stirlingPermFinset m n).attach ×ˢ (Finset.univ : Finset (Fin (m * n + 1)))).map
      (insertOnesEmb hm n) = stirlingPermFinset m (n + 1) := by
  ext w; simp only [Finset.mem_map, Finset.mem_product, Finset.mem_attach, Finset.mem_univ,
    and_true, true_and, Prod.exists, Subtype.exists, insertOnesEmb]
  exact ⟨fun ⟨_, hv, i, hw⟩ ↦ hw ▸ insertOnesBlock_mem_stirlingPermFinset hv
    (Nat.le_of_lt_succ i.isLt), fun hw ↦ by
      obtain ⟨v, hv, i, hi, rfl⟩ := exists_insertOnesBlock_of_mem hm hw
      exact ⟨v, hv, ⟨i, Nat.lt_succ_of_le hi⟩, rfl⟩⟩

private lemma wordDescentCount_insertOnesBlock {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {v : List ℕ} (hv : v ∈ stirlingPermFinset m n) (i : Fin (m * n + 1)) :
    wordDescentCount (insertOnesBlock m v i.val) =
      if i.val = 0 then wordDescentCount v
      else if h : i.val < m * n then
        if v[i.val]'(by rw [length_of_mem_stirlingPermFinset hv]; exact h) <
            v[i.val - 1]'(by rw [length_of_mem_stirlingPermFinset hv]; omega)
        then wordDescentCount v else wordDescentCount v + 1
      else wordDescentCount v + 1 := by
  have hvlen : v.length = m * n := length_of_mem_stirlingPermFinset hv
  have hpos : 1 ≤ m * n := Nat.mul_pos hm hn
  let v' : List ℕ := v.map (· + 1)
  have hv'len : v'.length = m * n := by simp [v', hvlen]
  have hv'ge2 : ∀ x ∈ v', 2 ≤ x := fun x hx ↦ by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have h1 := getElem_ge_one_of_mem hv (List.idxOf y v) (List.idxOf_lt_length_of_mem hy)
    rw [List.getElem_idxOf] at h1; omega
  have hd_eq : wordDescentCount v' = wordDescentCount v := wordDescentCount_map_add_right v 1
  have hrep_snoc : List.replicate m 1 = List.replicate (m - 1) 1 ++ [1] := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, List.replicate_succ']
  have hrep_cons : List.replicate m 1 = 1 :: List.replicate (m - 1) 1 := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, List.replicate_succ]
  by_cases hi0 : i.val = 0
  · simp only [hi0, ↓reduceIte]; unfold insertOnesBlock
    rw [List.take_zero, List.nil_append, List.drop_zero]
    change wordDescentCount (List.replicate m 1 ++ v') = wordDescentCount v
    have hv'ne : v' ≠ [] := fun h ↦ by simp [h] at hv'len; omega
    obtain ⟨y, ys, hy_eq⟩ := List.exists_cons_of_ne_nil hv'ne
    have hy2 : 2 ≤ y := hv'ge2 y (hy_eq ▸ List.mem_cons_self)
    rw [hy_eq, hrep_snoc, wordDescentCount_append_snoc_cons, ← hrep_snoc,
      wordDescentCount_replicate, ← hy_eq, hd_eq]; split_ifs <;> omega
  · simp only [hi0, ↓reduceIte]
    by_cases hlt : i.val < m * n
    · simp only [hlt, ↓reduceDIte]; set j : ℕ := i.val - 1
      have hj_eq : i.val = j + 1 := by omega
      have hj_lt : j + 1 < v'.length := by omega
      have htake : v'.take (j + 1) = v'.take j ++ [v'[j]'(by omega)] :=
        List.take_succ_eq_append_getElem (by omega)
      have hdrop : v'.drop (j + 1) = v'[j + 1]'hj_lt :: v'.drop (j + 2) :=
        List.drop_eq_getElem_cons hj_lt
      have hv'_split :
          v' = (v'.take j ++ [v'[j]'(by omega)]) ++ (v'[j + 1]'hj_lt :: v'.drop (j + 2)) := by
        rw [← htake, ← hdrop, List.take_append_drop]
      have hx2 : 2 ≤ v'[j]'(by omega) := hv'ge2 _ (List.getElem_mem _)
      have hy2 : 2 ≤ v'[j + 1]'hj_lt := hv'ge2 _ (List.getElem_mem _)
      have hmid_snoc : (v'.take j ++ [v'[j]'(by omega)]) ++ List.replicate m 1 =
          ((v'.take j ++ [v'[j]'(by omega)]) ++ List.replicate (m - 1) 1) ++ [1] := by
        rw [hrep_snoc, ← List.append_assoc]
      have hleft_desc : wordDescentCount ((v'.take j ++ [v'[j]'(by omega)]) ++ List.replicate m 1) =
          wordDescentCount (v'.take j ++ [v'[j]'(by omega)]) + 1 := by
        rw [hrep_cons, wordDescentCount_append_snoc_cons, ← hrep_cons, wordDescentCount_replicate]
        split_ifs <;> omega
      have hlhs : wordDescentCount (insertOnesBlock m v i.val) =
          wordDescentCount (v'.take j ++ [v'[j]'(by omega)]) + 1 +
            (if v'[j + 1]'hj_lt < 1 then 1 else 0) +
            wordDescentCount (v'[j + 1]'hj_lt :: v'.drop (j + 2)) := by
        unfold insertOnesBlock
        change wordDescentCount (v'.take i.val ++ List.replicate m 1 ++ v'.drop i.val) = _
        rw [hj_eq, htake, hdrop, hmid_snoc, wordDescentCount_append_snoc_cons, ← hmid_snoc,
          hleft_desc]
      have hd_split : wordDescentCount v' =
          wordDescentCount (v'.take j ++ [v'[j]'(by omega)]) +
            (if v'[j + 1]'hj_lt < v'[j]'(by omega) then 1 else 0) +
            wordDescentCount (v'[j + 1]'hj_lt :: v'.drop (j + 2)) := by
        conv_lhs => rw [hv'_split]; exact wordDescentCount_append_snoc_cons _ _ _ _
      have hcmp : v'[j + 1]'hj_lt < v'[j]'(by omega) ↔
          v[i.val]'(by omega) < v[i.val - 1]'(by omega) := by
        simp only [v', List.getElem_map, hj_eq, Nat.add_sub_cancel]; omega
      rw [hlhs, ← hd_eq, hd_split]; simp only [hcmp]; split_ifs <;> omega
    · simp only [hlt, ↓reduceDIte]
      have hi_eq : i.val = m * n := by omega
      unfold insertOnesBlock
      rw [hi_eq, List.take_of_length_le (by simp [hvlen]), List.drop_of_length_le (by simp [hvlen]),
        List.append_nil]
      change wordDescentCount (v' ++ List.replicate m 1) = wordDescentCount v + 1
      have hv'ne : v' ≠ [] := fun h ↦ by simp [h] at hv'len; omega
      have hv'last : v' = v'.dropLast ++ [v'.getLast hv'ne] :=
        (List.dropLast_append_getLast hv'ne).symm
      have hx2 : 2 ≤ v'.getLast hv'ne := hv'ge2 _ (List.getLast_mem hv'ne)
      rw [hv'last, hrep_cons, wordDescentCount_append_snoc_cons, ← hv'last, ← hrep_cons,
        wordDescentCount_replicate, hd_eq]; split_ifs <;> omega

private def succSlotEmb {a b : ℕ} (hab : a ≤ b) : Fin a ↪ Fin (b + 1) where
  toFun j := ⟨j.val + 1, by omega⟩
  inj' _ _ h := Fin.ext (by simpa [Fin.ext_iff] using h)

private lemma card_slots_preserving_descent {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {v : List ℕ} (hv : v ∈ stirlingPermFinset m n) :
    ((Finset.univ : Finset (Fin (m * n + 1))).filter fun i ↦
      wordDescentCount (insertOnesBlock m v i.val) = wordDescentCount v).card =
      wordDescentCount v + 1 := by
  have hvlen : v.length = m * n := length_of_mem_stirlingPermFinset hv
  have hab : v.length - 1 ≤ m * n := by omega
  let D : Finset (Fin (v.length - 1)) := Finset.univ.filter fun j ↦ v[j.val + 1] < v[j.val]
  have hset : ((Finset.univ : Finset (Fin (m * n + 1))).filter fun i ↦
      wordDescentCount (insertOnesBlock m v i.val) = wordDescentCount v) =
      insert 0 (D.map (succSlotEmb hab)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_map]
    rw [wordDescentCount_insertOnesBlock hm hn hv i]; constructor
    · intro h; split_ifs at h with hi0 hlt hdesc
      · exact Or.inl (Fin.ext hi0)
      · refine Or.inr ⟨⟨i.val - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          Fin.ext (by change i.val - 1 + 1 = i.val; omega)⟩
        simpa [show i.val - 1 + 1 = i.val by omega] using hdesc
      · omega
      · omega
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · simp
      · have hj' : v[j.val + 1] < v[j.val] := (Finset.mem_filter.mp hj).2
        have hval : (succSlotEmb hab j).val = j.val + 1 := rfl
        split_ifs with hi0 hlt hdesc
        · omega
        · rfl
        · exfalso; apply hdesc; simpa [hval] using hj'
        · exfalso; apply hlt; rw [hval]; omega
  have hnotMem : (0 : Fin (m * n + 1)) ∉ D.map (succSlotEmb hab) := fun hmem ↦ by
    obtain ⟨j, _, hj0⟩ := Finset.mem_map.mp hmem
    have hv0 : j.val + 1 = 0 := congr_arg Fin.val hj0; omega
  rw [hset, Finset.card_insert_of_notMem hnotMem, Finset.card_map]; rfl

private lemma card_slots_eq {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {v : List ℕ} (hv : v ∈ stirlingPermFinset m n) (t : ℕ) :
    ((Finset.univ : Finset (Fin (m * n + 1))).filter fun i ↦
      wordDescentCount (insertOnesBlock m v i.val) = t).card =
      if wordDescentCount v = t then wordDescentCount v + 1
      else if wordDescentCount v + 1 = t then m * n - wordDescentCount v else 0 := by
  have hd_or : ∀ i : Fin (m * n + 1),
      wordDescentCount (insertOnesBlock m v i.val) = wordDescentCount v ∨
        wordDescentCount (insertOnesBlock m v i.val) = wordDescentCount v + 1 := fun i ↦ by
    rw [wordDescentCount_insertOnesBlock hm hn hv i]; split_ifs <;> simp
  split_ifs with h1 h2
  · subst h1; exact card_slots_preserving_descent hm hn hv
  · subst h2
    have hcompl : ((Finset.univ : Finset (Fin (m * n + 1))).filter fun i ↦
        wordDescentCount (insertOnesBlock m v i.val) = wordDescentCount v + 1) =
        ((Finset.univ : Finset (Fin (m * n + 1))).filter fun i ↦
          wordDescentCount (insertOnesBlock m v i.val) = wordDescentCount v)ᶜ := by
      ext i; simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hd_or i with h | h <;> omega
    have hd_le : wordDescentCount v ≤ m * n := by
      have hvlen := length_of_mem_stirlingPermFinset hv
      have hcard := Finset.card_filter_le (Finset.univ : Finset (Fin (v.length - 1)))
        (fun j ↦ v[j.val + 1] < v[j.val])
      rw [Finset.card_univ, Fintype.card_fin] at hcard
      change wordDescentCount v ≤ v.length - 1 at hcard; omega
    rw [hcompl, Finset.card_compl, Fintype.card_fin, card_slots_preserving_descent hm hn hv]; omega
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _; rcases hd_or i with h | h <;> omega

private lemma higherEulerian_succ_eq_sum {m n : ℕ} (hm : 1 ≤ m) (t : ℕ) :
    higherEulerian m (n + 1) t = ∑ v ∈ stirlingPermFinset m n,
      ((Finset.univ : Finset (Fin (m * n + 1))).filter fun i ↦
        wordDescentCount (insertOnesBlock m v i.val) = t).card := by
  rw [higherEulerian_def, ← map_insertOnesEmb hm n, Finset.filter_map, Finset.card_map,
    Finset.card_filter, Finset.sum_product, ← Finset.sum_attach (stirlingPermFinset m n)]
  refine Finset.sum_congr rfl fun v _ ↦ ?_; rw [Finset.card_filter]; rfl

/-- At $n = 1$, $T^{(m)}_{1, k} = 0$ for every $k \ne 0$. -/
theorem higherEulerian_one_eq_zero_of_ne (m : ℕ) {k : ℕ} (hk : k ≠ 0) :
    higherEulerian m 1 k = 0 := by
  rw [higherEulerian_def, stirlingPermFinset_one_right, Finset.filter_singleton,
    wordDescentCount_replicate, ite_eq_right (Ne.symm hk), Finset.card_empty]

/-- For all $m, n \in \mathbb{N}$, the zero-descent $m$th-order Eulerian number equals $1$. -/
@[simp, grind =] theorem higherEulerian_zero_right (m n : ℕ) : higherEulerian m n 0 = 1 := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [higherEulerian, Finset.filter_singleton]
  · have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
    induction n with
    | zero => simp [higherEulerian, Finset.filter_singleton]
    | succ n ih =>
      cases n with
      | zero =>
        rw [higherEulerian_def, stirlingPermFinset_one_right, Finset.filter_singleton,
          wordDescentCount_replicate]; simp
      | succ n' =>
        rw [higherEulerian_succ_eq_sum hm 0]
        have hcongr : (∑ v ∈ stirlingPermFinset m (n' + 1),
            ((Finset.univ : Finset (Fin (m * (n' + 1) + 1))).filter fun i ↦
              wordDescentCount (insertOnesBlock m v i.val) = 0).card) =
            ∑ v ∈ stirlingPermFinset m (n' + 1), if wordDescentCount v = 0 then 1 else 0 :=
          Finset.sum_congr rfl fun v hv ↦ by
            rw [card_slots_eq hm (Nat.succ_pos n') hv 0]
            by_cases hd : wordDescentCount v = 0 <;> simp [hd]
        rw [hcongr, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one,
          ← higherEulerian_def, ih]

/-- At $n = 1$, there is a unique $m$-Stirling permutation and it has $0$ descents:
$T^{(m)}_{1, 0} = 1$. -/
theorem higherEulerian_one_left_zero (m : ℕ) : higherEulerian m 1 0 = 1 :=
  higherEulerian_zero_right m 1

/-- Combinatorial recurrence for $m$th-order Eulerian numbers in successor form: for $1 \le m$,
$1 \le n$, and all $k \in \mathbb{N}$,
$T^{(m)}_{n + 1, k + 1} = (k + 2) T^{(m)}_{n, k + 1} + (m n - k) T^{(m)}_{n, k}$. -/
theorem higherEulerian_succ_succ {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (k : ℕ) :
    higherEulerian m (n + 1) (k + 1) =
      (k + 2) * higherEulerian m n (k + 1) + (m * n - k) * higherEulerian m n k := by
  rw [higherEulerian_succ_eq_sum hm (k + 1)]
  have hcongr : (∑ v ∈ stirlingPermFinset m n,
      ((Finset.univ : Finset (Fin (m * n + 1))).filter fun i ↦
        wordDescentCount (insertOnesBlock m v i.val) = k + 1).card) =
      ∑ v ∈ stirlingPermFinset m n, ((if wordDescentCount v = k + 1 then k + 2 else 0) +
        (if wordDescentCount v = k then m * n - k else 0)) :=
    Finset.sum_congr rfl fun v hv ↦ by rw [card_slots_eq hm hn hv (k + 1)]; split_ifs <;> omega
  rw [hcongr, Finset.sum_add_distrib]
  have h1 : (∑ v ∈ stirlingPermFinset m n, if wordDescentCount v = k + 1 then k + 2 else 0) =
      (k + 2) * higherEulerian m n (k + 1) := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm, higherEulerian_def]
  have h2 : (∑ v ∈ stirlingPermFinset m n, if wordDescentCount v = k then m * n - k else 0) =
      (m * n - k) * higherEulerian m n k := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm, higherEulerian_def]
  rw [h1, h2]

/-- Vanishing above the main diagonal: for $1 \le n \le k$, $T^{(m)}_{n, k} = 0$. -/
theorem higherEulerian_eq_zero_of_le (m : ℕ) {n k : ℕ} (hn : 1 ≤ n) (hk : n ≤ k) :
    higherEulerian m n k = 0 := by
  rcases eq_or_ne m 0 with rfl | hm0
  · have hk0 : k ≠ 0 := by omega
    simp [higherEulerian, Finset.filter_singleton, hk0.symm]
  · have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
    obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩; clear hn
    induction d generalizing k with
    | zero => exact higherEulerian_one_eq_zero_of_ne m (by omega)
    | succ d ih =>
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [higherEulerian_succ_succ hm (Nat.succ_pos d) j,
        ih (by omega : d + 1 ≤ j + 1), ih (by omega : d + 1 ≤ j)]; simp

/-- Every $m$-Stirling permutation of order $n \ge 1$ has strictly fewer than $n$ descents. -/
theorem wordDescentCount_lt_of_mem_stirlingPermFinset {m n : ℕ} {w : List ℕ}
    (hn : 1 ≤ n) (hw : w ∈ stirlingPermFinset m n) : wordDescentCount w < n := by
  by_contra hge
  have hpos : 0 < higherEulerian m n (wordDescentCount w) :=
    Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, rfl⟩⟩
  rw [higherEulerian_eq_zero_of_le m hn (Nat.le_of_not_lt hge)] at hpos; omega

/-- Strict interior positivity: for $1 \le m$ and $k < n$, $0 < T^{(m)}_{n, k}$. -/
theorem higherEulerian_pos {m n k : ℕ} (hm : 1 ≤ m) (hk : k < n) : 0 < higherEulerian m n k := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => obtain rfl : k = 0 := by omega
              simp
    | succ n' =>
      cases k with
      | zero => simp
      | succ j =>
        have hsub : 0 < m * (n' + 1) - j := by
          have := Nat.le_mul_of_pos_left (n' + 1) hm; omega
        rw [higherEulerian_succ_succ hm (Nat.succ_pos n') j]
        exact Nat.add_pos_right _ (Nat.mul_pos hsub (ih (by omega)))

/-- Triangular recurrence for $m$th-order Eulerian numbers: for $1 \le m$, $2 \le n$, and
$1 \le k < n$,
$T^{(m)}_{n, k} = (k + 1) T^{(m)}_{n - 1, k} + (m n - k - m + 1) T^{(m)}_{n - 1, k - 1}$. -/
theorem higherEulerian_recurrence {m n k : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n) (hk1 : 1 ≤ k)
    (hkn : k < n) :
    higherEulerian m n k =
      (k + 1) * higherEulerian m (n - 1) k +
        (m * n - k - m + 1) * higherEulerian m (n - 1) (k - 1) := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hcoeff : m * (n' + 2) - (j + 1) - m + 1 = m * (n' + 1) - j := by
    have := Nat.le_mul_of_pos_left (n' + 1) hm
    have : m * (n' + 2) = m * (n' + 1) + m := by ring
    omega
  rw [hcoeff]; exact higherEulerian_succ_succ hm (Nat.succ_pos n') j

/-- Specialization of `higherEulerian_recurrence` to first-order Eulerian numbers ($m = 1$). -/
theorem higherEulerian_one_recurrence {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hkn : k < n) :
    higherEulerian 1 n k =
      (k + 1) * higherEulerian 1 (n - 1) k + (n - k) * higherEulerian 1 (n - 1) (k - 1) := by
  rw [higherEulerian_recurrence le_rfl hn hk1 hkn]; congr 2; omega

/-- Specialization of `higherEulerian_recurrence` to second-order Eulerian numbers ($m = 2$). -/
theorem higherEulerian_two_recurrence {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hkn : k < n) :
    higherEulerian 2 n k =
      (k + 1) * higherEulerian 2 (n - 1) k +
        (2 * n - k - 1) * higherEulerian 2 (n - 1) (k - 1) := by
  rw [higherEulerian_recurrence (by omega) hn hk1 hkn]; congr 2; omega

/-- Specialization of `higherEulerian_recurrence` to third-order Eulerian numbers ($m = 3$). -/
theorem higherEulerian_three_recurrence {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hkn : k < n) :
    higherEulerian 3 n k =
      (k + 1) * higherEulerian 3 (n - 1) k +
        (3 * n - k - 2) * higherEulerian 3 (n - 1) (k - 1) := by
  rw [higherEulerian_recurrence (by omega) hn hk1 hkn]; congr 2; omega

/-- Specialization of `higherEulerian_recurrence` to fourth-order Eulerian numbers ($m = 4$). -/
theorem higherEulerian_four_recurrence {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hkn : k < n) :
    higherEulerian 4 n k =
      (k + 1) * higherEulerian 4 (n - 1) k +
        (4 * n - k - 3) * higherEulerian 4 (n - 1) (k - 1) := by
  rw [higherEulerian_recurrence (by omega) hn hk1 hkn]; congr 2; omega

/-- At $m = 1$, `higherEulerian 1 n k` agrees with `Nat.eulerianNumber n k` for all $n, k$. -/
theorem higherEulerian_one_eq_eulerianNumber (n k : ℕ) :
    higherEulerian 1 n k = n.eulerianNumber k := by
  induction n generalizing k with
  | zero => cases k with | zero => simp | succ _ => simp [higherEulerian, Finset.filter_singleton]
  | succ n ih =>
    cases n with
    | zero =>
      cases k with
      | zero => simp
      | succ j =>
        rw [higherEulerian_one_eq_zero_of_ne 1 (Nat.succ_ne_zero j),
          Nat.eulerianNumber_eq_zero_of_le le_rfl (by omega)]
    | succ n' =>
      cases k with
      | zero => simp
      | succ j =>
        rw [higherEulerian_succ_succ le_rfl (Nat.succ_pos n') j, one_mul,
          Nat.eulerianNumber_succ_succ, ih (j + 1), ih j]

/-- Palindromic symmetry of first-order Eulerian numbers: for $1 \le n$ and $k < n$,
$T^{(1)}_{n, n - 1 - k} = T^{(1)}_{n, k}$. -/
theorem higherEulerian_one_sub {n k : ℕ} (hn : 1 ≤ n) (hk : k < n) :
    higherEulerian 1 n (n - 1 - k) = higherEulerian 1 n k := by
  rw [higherEulerian_one_eq_eulerianNumber, higherEulerian_one_eq_eulerianNumber,
    Nat.eulerianNumber_sub hn hk]

/-! ### Parametric row formulas and low-order Eulerian triangles -/

/-- Parametric row $n = 2, k = 1$: $T^{(m)}_{2, 1} = m$ for $1 \le m$. -/
theorem higherEulerian_two_one {m : ℕ} (hm : 1 ≤ m) : higherEulerian m 2 1 = m := by
  rw [higherEulerian_succ_succ hm le_rfl 0, Nat.zero_add, Nat.zero_add,
    higherEulerian_one_eq_zero_of_ne m one_ne_zero, higherEulerian_zero_right]; omega

/-- Parametric row $n = 3, k = 1$: $T^{(m)}_{3, 1} = 4 m$ for $1 \le m$. -/
theorem higherEulerian_three_one {m : ℕ} (hm : 1 ≤ m) : higherEulerian m 3 1 = 4 * m := by
  rw [higherEulerian_succ_succ hm (by omega) 0, Nat.zero_add, Nat.zero_add,
    higherEulerian_two_one hm, higherEulerian_zero_right]; omega

/-- Parametric row $n = 3, k = 2$: $T^{(m)}_{3, 2} = m (2 m - 1)$ for $1 \le m$. -/
theorem higherEulerian_three_two {m : ℕ} (hm : 1 ≤ m) : higherEulerian m 3 2 = m * (2 * m - 1) := by
  rw [higherEulerian_succ_succ hm (by omega) 1, higherEulerian_eq_zero_of_le m (by omega) le_rfl,
    higherEulerian_two_one hm]; simp only [mul_zero, zero_add, mul_comm m 2]; ring

/-- Parametric row $n = 4, k = 1$: $T^{(m)}_{4, 1} = 11 m$ for $1 \le m$. -/
theorem higherEulerian_four_one {m : ℕ} (hm : 1 ≤ m) : higherEulerian m 4 1 = 11 * m := by
  rw [higherEulerian_succ_succ hm (by omega) 0, Nat.zero_add, Nat.zero_add,
    higherEulerian_three_one hm, higherEulerian_zero_right]; omega

/-- Parametric row $n = 4, k = 2$: $T^{(m)}_{4, 2} = m (18 m - 7)$ for $1 \le m$. -/
theorem higherEulerian_four_two {m : ℕ} (hm : 1 ≤ m) :
    higherEulerian m 4 2 = m * (18 * m - 7) := by
  rw [higherEulerian_succ_succ hm (by omega) 1, higherEulerian_three_two hm,
    higherEulerian_three_one hm]
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
  rw [show 2 * (d + 1) - 1 = 2 * d + 1 by omega, show (d + 1) * 3 - 1 = 3 * d + 2 by omega,
    show 18 * (d + 1) - 7 = 18 * d + 11 by omega]; ring

/-- Parametric row $n = 4, k = 3$: $T^{(m)}_{4, 3} = m (6 m^2 + 2 - 7 m)$ for $1 \le m$. -/
theorem higherEulerian_four_three {m : ℕ} (hm : 1 ≤ m) :
    higherEulerian m 4 3 = m * (6 * m ^ 2 + 2 - 7 * m) := by
  rw [higherEulerian_succ_succ hm (by omega) 2, higherEulerian_eq_zero_of_le m (by omega) le_rfl,
    higherEulerian_three_two hm]
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
  have h3 : 6 * (d + 1) ^ 2 + 2 - 7 * (d + 1) = 6 * d ^ 2 + 5 * d + 1 := by
    have : 6 * (d + 1) ^ 2 + 2 = (6 * d ^ 2 + 5 * d + 1) + 7 * (d + 1) := by ring
    omega
  rw [show (d + 1) * 3 - 2 = 3 * d + 1 by omega, show 2 * (d + 1) - 1 = 2 * d + 1 by omega, h3]
  ring

/-- Parametric row $n = 5, k = 1$: $T^{(m)}_{5, 1} = 26 m$ for $1 \le m$. -/
theorem higherEulerian_five_one {m : ℕ} (hm : 1 ≤ m) : higherEulerian m 5 1 = 26 * m := by
  rw [higherEulerian_succ_succ hm (by omega) 0, Nat.zero_add, Nat.zero_add,
    higherEulerian_four_one hm, higherEulerian_zero_right]; omega

/-- Parametric row $n = 5, k = 2$: $T^{(m)}_{5, 2} = 2 m (49 m - 16)$ for $1 \le m$. -/
theorem higherEulerian_five_two {m : ℕ} (hm : 1 ≤ m) :
    higherEulerian m 5 2 = 2 * m * (49 * m - 16) := by
  rw [higherEulerian_succ_succ hm (by omega) 1, higherEulerian_four_two hm,
    higherEulerian_four_one hm]
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
  rw [show 18 * (d + 1) - 7 = 18 * d + 11 by omega, show (d + 1) * 4 - 1 = 4 * d + 3 by omega,
    show 49 * (d + 1) - 16 = 49 * d + 33 by omega]; ring

/-- Parametric row $n = 5, k = 3$: $T^{(m)}_{5, 3} = 2 m (48 m^2 - 46 m + 11)$ for $1 \le m$. -/
theorem higherEulerian_five_three {m : ℕ} (hm : 1 ≤ m) :
    higherEulerian m 5 3 = 2 * m * (48 * m ^ 2 - 46 * m + 11) := by
  rw [higherEulerian_succ_succ hm (by omega) 2, higherEulerian_four_three hm,
    higherEulerian_four_two hm]
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
  have h1 : 6 * (d + 1) ^ 2 + 2 - 7 * (d + 1) = 6 * d ^ 2 + 5 * d + 1 := by
    have : 6 * (d + 1) ^ 2 + 2 = (6 * d ^ 2 + 5 * d + 1) + 7 * (d + 1) := by ring
    omega
  have h4 : 48 * (d + 1) ^ 2 - 46 * (d + 1) + 11 = 48 * d ^ 2 + 50 * d + 13 := by
    have : 48 * (d + 1) ^ 2 = (48 * d ^ 2 + 50 * d + 2) + 46 * (d + 1) := by ring
    omega
  rw [h1, show (d + 1) * 4 - 2 = 4 * d + 2 by omega, show 18 * (d + 1) - 7 = 18 * d + 11 by omega,
    h4]; ring

/-- Parametric row $n = 5, k = 4$: $T^{(m)}_{5, 4} = m (4 m - 3) (6 m^2 + 2 - 7 m)$ for
$1 \le m$. -/
theorem higherEulerian_five_four {m : ℕ} (hm : 1 ≤ m) :
    higherEulerian m 5 4 = m * (4 * m - 3) * (6 * m ^ 2 + 2 - 7 * m) := by
  rw [higherEulerian_succ_succ hm (by omega) 3, higherEulerian_eq_zero_of_le m (by omega) le_rfl,
    higherEulerian_four_three hm]
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
  rw [show (d + 1) * 4 - 3 = 4 * d + 1 by omega, show 4 * (d + 1) - 3 = 4 * d + 1 by omega]; ring

/-- Worked example $(m, n) = (2, 3)$, $k = 0$: $T^{(2)}_{3, 0} = 1$. -/
theorem higherEulerian_two_three_zero : higherEulerian 2 3 0 = 1 := higherEulerian_zero_right 2 3

/-- Worked example $(m, n) = (2, 3)$, $k = 1$: $T^{(2)}_{3, 1} = 8$. -/
theorem higherEulerian_two_three_one : higherEulerian 2 3 1 = 8 :=
  higherEulerian_three_one (by omega)

/-- Worked example $(m, n) = (2, 3)$, $k = 2$: $T^{(2)}_{3, 2} = 6$. -/
theorem higherEulerian_two_three_two : higherEulerian 2 3 2 = 6 :=
  higherEulerian_three_two (by omega)

/-- First-order Eulerian triangle entries ($m = 1$, rows $n = 1, \ldots, 5$). -/
theorem higherEulerian_table_one :
    higherEulerian 1 1 0 = 1 ∧ higherEulerian 1 2 0 = 1 ∧ higherEulerian 1 2 1 = 1 ∧
      higherEulerian 1 3 0 = 1 ∧ higherEulerian 1 3 1 = 4 ∧ higherEulerian 1 3 2 = 1 ∧
      higherEulerian 1 4 0 = 1 ∧ higherEulerian 1 4 1 = 11 ∧ higherEulerian 1 4 2 = 11 ∧
      higherEulerian 1 4 3 = 1 ∧ higherEulerian 1 5 0 = 1 ∧ higherEulerian 1 5 1 = 26 ∧
      higherEulerian 1 5 2 = 66 ∧ higherEulerian 1 5 3 = 26 ∧ higherEulerian 1 5 4 = 1 := by
  simp [higherEulerian_two_one, higherEulerian_three_one, higherEulerian_three_two,
    higherEulerian_four_one, higherEulerian_four_two, higherEulerian_four_three,
    higherEulerian_five_one, higherEulerian_five_two, higherEulerian_five_three,
    higherEulerian_five_four]

/-- Second-order Eulerian triangle entries ($m = 2$, rows $n = 1, \ldots, 5$). -/
theorem higherEulerian_table_two :
    higherEulerian 2 1 0 = 1 ∧ higherEulerian 2 2 0 = 1 ∧ higherEulerian 2 2 1 = 2 ∧
      higherEulerian 2 3 0 = 1 ∧ higherEulerian 2 3 1 = 8 ∧ higherEulerian 2 3 2 = 6 ∧
      higherEulerian 2 4 0 = 1 ∧ higherEulerian 2 4 1 = 22 ∧ higherEulerian 2 4 2 = 58 ∧
      higherEulerian 2 4 3 = 24 ∧ higherEulerian 2 5 0 = 1 ∧ higherEulerian 2 5 1 = 52 ∧
      higherEulerian 2 5 2 = 328 ∧ higherEulerian 2 5 3 = 444 ∧ higherEulerian 2 5 4 = 120 := by
  simp [higherEulerian_two_one, higherEulerian_three_one, higherEulerian_three_two,
    higherEulerian_four_one, higherEulerian_four_two, higherEulerian_four_three,
    higherEulerian_five_one, higherEulerian_five_two, higherEulerian_five_three,
    higherEulerian_five_four]

/-- Third-order Eulerian triangle entries ($m = 3$, rows $n = 1, \ldots, 5$, OEIS A219512). -/
theorem higherEulerian_table_three :
    higherEulerian 3 1 0 = 1 ∧ higherEulerian 3 2 0 = 1 ∧ higherEulerian 3 2 1 = 3 ∧
      higherEulerian 3 3 0 = 1 ∧ higherEulerian 3 3 1 = 12 ∧ higherEulerian 3 3 2 = 15 ∧
      higherEulerian 3 4 0 = 1 ∧ higherEulerian 3 4 1 = 33 ∧ higherEulerian 3 4 2 = 141 ∧
      higherEulerian 3 4 3 = 105 ∧ higherEulerian 3 5 0 = 1 ∧ higherEulerian 3 5 1 = 78 ∧
      higherEulerian 3 5 2 = 786 ∧ higherEulerian 3 5 3 = 1830 ∧ higherEulerian 3 5 4 = 945 := by
  simp [higherEulerian_two_one, higherEulerian_three_one, higherEulerian_three_two,
    higherEulerian_four_one, higherEulerian_four_two, higherEulerian_four_three,
    higherEulerian_five_one, higherEulerian_five_two, higherEulerian_five_three,
    higherEulerian_five_four]

/-- Fourth-order Eulerian triangle entries ($m = 4$, rows $n = 1, \ldots, 5$). -/
theorem higherEulerian_table_four :
    higherEulerian 4 1 0 = 1 ∧ higherEulerian 4 2 0 = 1 ∧ higherEulerian 4 2 1 = 4 ∧
      higherEulerian 4 3 0 = 1 ∧ higherEulerian 4 3 1 = 16 ∧ higherEulerian 4 3 2 = 28 ∧
      higherEulerian 4 4 0 = 1 ∧ higherEulerian 4 4 1 = 44 ∧ higherEulerian 4 4 2 = 260 ∧
      higherEulerian 4 4 3 = 280 ∧ higherEulerian 4 5 0 = 1 ∧ higherEulerian 4 5 1 = 104 ∧
      higherEulerian 4 5 2 = 1440 ∧ higherEulerian 4 5 3 = 4760 ∧ higherEulerian 4 5 4 = 3640 := by
  simp [higherEulerian_two_one, higherEulerian_three_one, higherEulerian_three_two,
    higherEulerian_four_one, higherEulerian_four_two, higherEulerian_four_three,
    higherEulerian_five_one, higherEulerian_five_two, higherEulerian_five_three,
    higherEulerian_five_four]

/-! ### $m$th-order Eulerian polynomials, differential recurrence, and row sums -/

/-- The $m$th-order Eulerian polynomial $S_{m; n}(X) = \sum_{k = 0}^{n - 1} T^{(m)}_{n, k} X^k$
over a semiring $R$. -/
noncomputable def higherEulerianPoly (R : Type*) [Semiring R] (m n : ℕ) : Polynomial R :=
  ∑ k ∈ Finset.range n, Polynomial.C (higherEulerian m n k : R) * Polynomial.X ^ k

/-- Definitional sum expansion of `higherEulerianPoly`. -/
theorem higherEulerianPoly_def (R : Type*) [Semiring R] (m n : ℕ) :
    higherEulerianPoly R m n =
      ∑ k ∈ Finset.range n, Polynomial.C (higherEulerian m n k : R) * Polynomial.X ^ k := rfl

/-- Coefficient extraction for `higherEulerianPoly`: the $k$-th coefficient is $T^{(m)}_{n, k}$ for
$k < n$ and $0$ otherwise. -/
@[simp, grind =] theorem coeff_higherEulerianPoly (R : Type*) [Semiring R] (m n k : ℕ) :
    (higherEulerianPoly R m n).coeff k = if k < n then (higherEulerian m n k : R) else 0 := by
  rw [higherEulerianPoly_def, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]; simp

/-- For $1 \le n$, every coefficient $k$ of `higherEulerianPoly R m n` equals
`(higherEulerian m n k : R)`. -/
theorem coeff_higherEulerianPoly_of_pos (R : Type*) [Semiring R] (m : ℕ) {n : ℕ} (hn : 1 ≤ n)
    (k : ℕ) : (higherEulerianPoly R m n).coeff k = (higherEulerian m n k : R) := by
  rw [coeff_higherEulerianPoly]; split_ifs with hlt
  · rfl
  · rw [higherEulerian_eq_zero_of_le m hn (Nat.le_of_not_lt hlt), Nat.cast_zero]

/-- Evaluating `higherEulerianPoly R m n` at $t \in R$ gives
$\sum_{k = 0}^{n - 1} T^{(m)}_{n, k} t^k$. -/
theorem eval_higherEulerianPoly (R : Type*) [Semiring R] (m n : ℕ) (t : R) :
    (higherEulerianPoly R m n).eval t =
      ∑ k ∈ Finset.range n, (higherEulerian m n k : R) * t ^ k := by
  have heval_sum : ∀ s : ℕ,
      (∑ k ∈ Finset.range s, Polynomial.C (higherEulerian m n k : R) * Polynomial.X ^ k).eval t =
        ∑ k ∈ Finset.range s, (higherEulerian m n k : R) * t ^ k := fun s ↦ by
    induction s with
    | zero => simp
    | succ s ih => rw [Finset.sum_range_succ, Polynomial.eval_add, ih, Finset.sum_range_succ]; simp
  exact heval_sum n

/-- Ring homomorphisms commute with `higherEulerianPoly`. -/
theorem map_higherEulerianPoly {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (m n : ℕ) :
    (higherEulerianPoly R m n).map f = higherEulerianPoly S m n := by
  ext k; rw [Polynomial.coeff_map, coeff_higherEulerianPoly, coeff_higherEulerianPoly]
  split_ifs <;> simp

/-- At $n = 0$, `higherEulerianPoly R m 0 = 0`. -/
@[simp, grind =] theorem higherEulerianPoly_zero_right (R : Type*) [Semiring R] (m : ℕ) :
    higherEulerianPoly R m 0 = 0 := by simp [higherEulerianPoly]

/-- At $n = 1$, `higherEulerianPoly R m 1 = 1`. -/
@[simp, grind =] theorem higherEulerianPoly_one_right (R : Type*) [Semiring R] (m : ℕ) :
    higherEulerianPoly R m 1 = 1 := by rw [higherEulerianPoly_def, Finset.sum_range_one]; simp

/-- At $m = 1$, `higherEulerianPoly R 1 n` equals `Polynomial.hirzebruchEulerianPoly R n`. -/
theorem higherEulerianPoly_one_eq_hirzebruchEulerianPoly (R : Type*) [Semiring R] (n : ℕ) :
    higherEulerianPoly R 1 n = Polynomial.hirzebruchEulerianPoly R n := by
  rw [higherEulerianPoly_def, Polynomial.hirzebruchEulerianPoly_def]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [higherEulerian_one_eq_eulerianNumber]

/-- Semiring form of the differential recurrence for $m$th-order Eulerian polynomials: for
$1 \le m$ and $1 \le n$,
$S_{m; n + 1}(X) + X^2 S'_{m; n}(X) = (1 + m n X) S_{m; n}(X) + X S'_{m; n}(X)$. -/
theorem higherEulerianPoly_succ_add_X_sq_mul_derivative (R : Type*) [Semiring R]
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    higherEulerianPoly R m (n + 1) +
        Polynomial.X ^ 2 * Polynomial.derivative (higherEulerianPoly R m n) =
      (1 + Polynomial.C ((m * n : ℕ) : R) * Polynomial.X) * higherEulerianPoly R m n +
        Polynomial.X * Polynomial.derivative (higherEulerianPoly R m n) := by
  ext d
  rw [Polynomial.coeff_add, coeff_higherEulerianPoly_of_pos R m (Nat.succ_pos n),
    Polynomial.coeff_add, add_mul, one_mul, Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul]
  match d with
  | 0 => simp [coeff_higherEulerianPoly_of_pos R m hn]
  | 1 =>
    rw [Polynomial.coeff_X_pow_mul']
    have hcoeff : (Polynomial.X * Polynomial.derivative (higherEulerianPoly R m n)).coeff 1 =
        (higherEulerianPoly R m n).coeff 1 := by
      rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]; simp
    rw [ite_eq_right (by omega), add_zero, hcoeff, Polynomial.coeff_X_mul,
      coeff_higherEulerianPoly_of_pos R m hn, coeff_higherEulerianPoly_of_pos R m hn,
      higherEulerian_succ_succ hm hn 0]
    have hnat : (0 + 2) * higherEulerian m n (0 + 1) + (m * n - 0) * higherEulerian m n 0 =
        higherEulerian m n 1 + m * n * higherEulerian m n 0 + higherEulerian m n 1 := by
      simp only [Nat.zero_add, Nat.sub_zero]; omega
    simpa only [Nat.cast_add, Nat.cast_mul] using congr_arg (Nat.cast : ℕ → R) hnat
  | k + 2 =>
    rw [Polynomial.coeff_X_pow_mul' (p := Polynomial.derivative (higherEulerianPoly R m n))
        (n := 2) (d := k + 2),
      ite_eq_left (by omega), show k + 2 - 2 = k by omega, Polynomial.coeff_derivative,
      Polynomial.coeff_X_mul, Polynomial.coeff_X_mul, Polynomial.coeff_derivative,
      higherEulerian_succ_succ hm hn (k + 1)]
    simp_rw [coeff_higherEulerianPoly_of_pos R m hn]
    by_cases hkmn : k + 1 ≤ m * n
    · have hsub : (m * n - (k + 1) : ℕ) + (k + 1) = m * n := Nat.sub_add_cancel hkmn
      have hnat : ((k + 1 + 2) * higherEulerian m n (k + 2) +
          (m * n - (k + 1)) * higherEulerian m n (k + 1)) +
          higherEulerian m n (k + 1) * (k + 1) =
          higherEulerian m n (k + 2) + m * n * higherEulerian m n (k + 1) +
            higherEulerian m n (k + 2) * (k + 1 + 1) := by
        have h1' : (m * n - (k + 1)) * higherEulerian m n (k + 1) +
            higherEulerian m n (k + 1) * (k + 1) = m * n * higherEulerian m n (k + 1) := by
          rw [mul_comm (higherEulerian m n (k + 1)) (k + 1), ← add_mul, hsub]
        have h2' : (k + 1 + 2) * higherEulerian m n (k + 2) =
            higherEulerian m n (k + 2) + higherEulerian m n (k + 2) * (k + 1 + 1) := by ring
        omega
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] using congr_arg (Nat.cast : ℕ → R) hnat
    · have := Nat.le_mul_of_pos_left n hm
      rw [higherEulerian_eq_zero_of_le m hn (by omega : n ≤ k + 1),
        higherEulerian_eq_zero_of_le m hn (by omega : n ≤ k + 2)]; simp

/-- Differential recurrence for $m$th-order Eulerian polynomials over any ring $R$: for $1 \le m$
and $1 \le n$,
$S_{m; n + 1}(X) = (1 + m n X) S_{m; n}(X) + X (1 - X) S'_{m; n}(X)$. -/
theorem higherEulerianPoly_succ (R : Type*) [Ring R] {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    higherEulerianPoly R m (n + 1) =
      (1 + Polynomial.C ((m * n : ℕ) : R) * Polynomial.X) * higherEulerianPoly R m n +
        Polynomial.X * (1 - Polynomial.X) * Polynomial.derivative (higherEulerianPoly R m n) := by
  have h := higherEulerianPoly_succ_add_X_sq_mul_derivative R hm hn
  have hmul :
      Polynomial.X * (1 - Polynomial.X) * Polynomial.derivative (higherEulerianPoly R m n) =
        Polynomial.X * Polynomial.derivative (higherEulerianPoly R m n) -
          Polynomial.X ^ 2 * Polynomial.derivative (higherEulerianPoly R m n) := by
    rw [mul_sub, mul_one, ← sq, sub_mul]
  rw [hmul, ← add_sub_assoc]; exact eq_sub_of_add_eq h

/-- Pointwise evaluation form of the differential recurrence over any commutative ring $R$ using
`Polynomial.derivative`. -/
theorem eval_higherEulerianPoly_succ_derivative (R : Type*) [CommRing R] {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (t : R) :
    (higherEulerianPoly R m (n + 1)).eval t =
      (1 + ((m * n : ℕ) : R) * t) * (higherEulerianPoly R m n).eval t +
        t * (1 - t) * (Polynomial.derivative (higherEulerianPoly R m n)).eval t := by
  rw [higherEulerianPoly_succ R hm hn]; simp

/-- Analytic evaluation form of the differential recurrence on $\mathbb{R}$ using `deriv`: for
$1 \le m$, $1 \le n$, and $t \in \mathbb{R}$,
$S_{m; n + 1}(t) = (1 + m n t) S_{m; n}(t) + t (1 - t) S'_{m; n}(t)$. -/
theorem eval_higherEulerianPoly_succ {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (t : ℝ) :
    (higherEulerianPoly ℝ m (n + 1)).eval t =
      (1 + (m : ℝ) * (n : ℝ) * t) * (higherEulerianPoly ℝ m n).eval t +
        t * (1 - t) * deriv (fun x : ℝ ↦ (higherEulerianPoly ℝ m n).eval x) t := by
  rw [eval_higherEulerianPoly_succ_derivative ℝ hm hn t, Polynomial.deriv]
  simp [Nat.cast_mul, mul_assoc]

/-- Row-sum recurrence: for $1 \le m$ and $1 \le n$,
$\sum_{k = 0}^n T^{(m)}_{n + 1, k} = (1 + n m) \sum_{k = 0}^{n - 1} T^{(m)}_{n, k}$. -/
theorem sum_higherEulerian_succ {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n + 1), higherEulerian m (n + 1) k =
      (1 + n * m) * ∑ k ∈ Finset.range n, higherEulerian m n k := by
  have heval := eval_higherEulerianPoly_succ_derivative ℤ hm hn 1
  simp only [eval_higherEulerianPoly, one_pow, mul_one, sub_self, mul_zero, zero_mul, add_zero]
    at heval
  rw [mul_comm m n] at heval; exact_mod_cast heval

/-- Closed-form multifactorial row sum: for $1 \le m$ and $1 \le n$,
$\sum_{k = 0}^{n - 1} T^{(m)}_{n, k} = \prod_{j = 0}^{n - 1} (j m + 1)$. -/
theorem sum_higherEulerian {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range n, higherEulerian m n k = ∏ j ∈ Finset.range n, (j * m + 1) := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩; clear hn
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_higherEulerian_succ hm (Nat.succ_pos d), ih, Finset.prod_range_succ _ (d + 1),
      mul_comm, add_comm 1 ((d + 1) * m)]

/-- Partitioning `stirlingPermFinset m n` by `wordDescentCount` decomposes its cardinality into the
row sum of `higherEulerian m n k` for $1 \le n$. -/
theorem card_stirlingPermFinset_eq_sum_higherEulerian {m n : ℕ} (hn : 1 ≤ n) :
    (stirlingPermFinset m n).card = ∑ k ∈ Finset.range n, higherEulerian m n k := by
  have hmaps : ∀ w ∈ stirlingPermFinset m n, wordDescentCount w ∈ Finset.range n := fun w hw ↦
    Finset.mem_range.mpr (wordDescentCount_lt_of_mem_stirlingPermFinset hn hw)
  rw [Finset.card_eq_sum_card_fiberwise hmaps]; rfl

/-- Total number of $m$-Stirling permutations of order $n$: for $1 \le m$ and $1 \le n$,
$|Q_{m n}| = \prod_{j = 0}^{n - 1} (j m + 1)$. -/
theorem card_stirlingPermFinset {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (stirlingPermFinset m n).card = ∏ j ∈ Finset.range n, (j * m + 1) := by
  rw [card_stirlingPermFinset_eq_sum_higherEulerian hn, sum_higherEulerian hm hn]

/-- Worked example $(m, n) = (2, 3)$: $|Q_{2 \cdot 3}| = 1 \cdot 3 \cdot 5 = 15$. -/
theorem card_stirlingPermFinset_two_three : (stirlingPermFinset 2 3).card = 15 := by
  rw [card_stirlingPermFinset (by omega) (by omega)]; simp [Finset.prod_range_succ]

end Papers.arxiv_2312_17153
