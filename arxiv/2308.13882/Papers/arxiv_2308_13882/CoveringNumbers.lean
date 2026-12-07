module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jarosław Grytczuk, Bartłomiej Pawlik, and Mariusz Pleszczyński, "Variations on shuffle squares",
arXiv:2308.13882 (v2), https://arxiv.org/abs/2308.13882v2. Original paper copyright (c) 2023 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2308_13882.CyclicShuffleSquares
public import Papers.arxiv_2308_13882.DihedralShuffleSquares

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases

/-!
# Large Alphabets, Permutation Covering Sets, and Covering Numbers $m_k(n)$

This module formalizes the bipartite covering graph $G_n$, permutation covering sets, minimum
covering sizes $m_k(n)$, binary cyclic/inverse-paired upper bounds, Conjecture 3
(`LinearCoveringConjecture`), and the conditional ternary bound from Conjecture 2 in Section 2.4
("Large alphabets and canonical words", lines 216–224) of Jarosław Grytczuk, Bartłomiej Pawlik,
and Mariusz Pleszczyński, *Variations on shuffle squares* (`arXiv:2308.13882v2`):

1. **Even $k$-ary words $E_{2n}$, bipartite neighborhood $N(X)$ in $G_n$, covering sets, and
   $m_k(n)$**: `evenWords k n` models all $k$-ary words of length $2n$ in which each letter of
   `Fin k` occurs an even number of times (with `not_isShufflePermSquare_length_two` and
   `not_even_count_of_length_three` recording the length-$2n$ convention on line 216).
   `permGraphNeighbors k n X` models the neighborhood $N(X) \subseteq E_{2n}$ in the bipartite
   graph $G_n$, `IsPermCoveringSet k n X` characterizes $N(X) = E_{2n}$, and
   `minPermCoverSize k n` defines $m_k(n)$ via `Finset.inf'`.
2. **Binary upper bounds $m_2(n) \le n$ and $m_2(n) \le \frac{1}{2}n + 1$**: derived from
   Theorem 2 (`exists_cyclic_isShufflePermSquare`) and inverse symmetry
   `isShufflePermSquare_inv_iff` (`minPermCoverSize_two_le`,
   `minPermCoverSize_two_le_half_add_one`, `two_mul_minPermCoverSize_two_le`).
3. **Conjecture 3 (`LinearCoveringConjecture`) and ternary bound from Conjecture 2**:
   formalization of `LinearCoveringConjecture` and proof that
   `TernaryDihedralConjecture` implies $m_3(n) \le 2n$ and $m_3(n) \le \frac{3}{2}n + 1$ for all
   $n \ge 1$.

## Main declarations

- `evenWords`, `mem_evenWords`, `not_isShufflePermSquare_length_two`,
  `not_even_count_of_length_three`: even $k$-ary words of length $2n$ and length-$2n$ witnesses.
- `permGraphNeighbors`, `mem_permGraphNeighbors`, `IsPermCoveringSet`, `isPermCoveringSet_iff`,
  `isPermCoveringSet_iff_permGraphNeighbors_eq`, `instDecidableIsPermCoveringSet`,
  `isPermCoveringSet_univ`, `minPermCoverSize`, `minPermCoverSize_le_of_isPermCoveringSet`,
  `exists_isPermCoveringSet_card_eq_minPermCoverSize`, `le_minPermCoverSize_iff`: bipartite
  neighborhood $N(X)$, covering sets, and minimum covering size $m_k(n)$.
- `isPermCoveringSet_cyclicPerms`, `minPermCoverSize_two_le`,
  `minPermCoverSize_two_le_half_add_one`, `two_mul_minPermCoverSize_two_le`: binary cyclic and
  inverse-paired upper bounds on $m_2(n)$.
- `LinearCoveringConjecture`, `linearCoveringConjecture_def`,
  `minPermCoverSize_three_le_two_mul_of_ternaryDihedralConjecture`,
  `minPermCoverSize_three_le_three_halves_add_one_of_ternaryDihedralConjecture`,
  `two_mul_minPermCoverSize_three_le_of_ternaryDihedralConjecture`: Conjecture 3 and conditional
  ternary bounds from Conjecture 2.

## Source correspondence

- `Variations.tex`, Section 2.4 (lines 216–224):
  - Bipartite graph $G_n$, neighborhood $N(X)$, covering sets $N(X) = E_n$, and $m_k(n)$
    (lines 216–218): `evenWords`, `permGraphNeighbors`, `IsPermCoveringSet`,
    `isPermCoveringSet_iff_permGraphNeighbors_eq`, `isPermCoveringSet_univ`, `minPermCoverSize`.
  - Binary upper bounds $m_2(n) \le n$ and $m_2(n) \le \frac{1}{2}n + 1$ (line 218):
    `isPermCoveringSet_cyclicPerms`, `minPermCoverSize_two_le`,
    `minPermCoverSize_two_le_half_add_one`, `two_mul_minPermCoverSize_two_le`.
  - Conjecture 3 (`\label{Conjecture Main}`, lines 220–222): `LinearCoveringConjecture`.
  - Implication from Conjecture 2 to $m_3(n) \le 2n$ and $m_3(n) \le \frac{3}{2}n + 1$ (line 224):
    `minPermCoverSize_three_le_two_mul_of_ternaryDihedralConjecture`,
    `minPermCoverSize_three_le_three_halves_add_one_of_ternaryDihedralConjecture`,
    `two_mul_minPermCoverSize_three_le_of_ternaryDihedralConjecture`.

## Formalization Notes

- On line 216 of Section 2.4, $E_n$ is written as "the set of all even $k$-ary words of length $n$"
  alongside $S_n$ (permutations of $[n]$); because every shuffle $\gamma$-square for
  $\gamma \in S_n$ has length $2n$ (`IsShufflePermSquare.length_eq`), the intended definition
  throughout Section 2.4 (e.g., $m_2(n) \le n$ on line 218 and double-occurrence words of length
  $2k$ for $m_k(k)$ on line 234) is even $k$-ary words of length $2n$. See
  `not_isShufflePermSquare_length_two` and `not_even_count_of_length_three`.
-/

@[expose] public section

namespace Papers.arxiv_2308_13882

open List

/-! ### 1. Even $k$-ary words of length $2n$, bipartite graph $G_n$, and $m_k(n)$ -/

/-- The finite set of all even $k$-ary words `w : List (Fin k)` of length `2 * n`, i.e., words of
length `2 * n` in which every symbol `a : Fin k` occurs an even number of times. -/
def evenWords (k n : ℕ) : Finset (List (Fin k)) :=
  ((Finset.univ : Finset (Fin (2 * n) → Fin k)).image List.ofFn).filter
    fun w ↦ ∀ a : Fin k, Even (w.count a)

lemma evenWords_def (k n : ℕ) :
    evenWords k n =
      ((Finset.univ : Finset (Fin (2 * n) → Fin k)).image List.ofFn).filter
        fun w ↦ ∀ a : Fin k, Even (w.count a) := rfl

@[simp, grind =]
theorem mem_evenWords {k n : ℕ} {w : List (Fin k)} :
    w ∈ evenWords k n ↔ w.length = 2 * n ∧ ∀ a : Fin k, Even (w.count a) := by
  simp only [evenWords, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun ⟨⟨f, hf⟩, hev⟩ ↦ ⟨by rw [← hf, length_ofFn], hev⟩, fun ⟨hlen, hev⟩ ↦ ?_⟩
  refine ⟨⟨fun i ↦ w.get (i.cast hlen.symm), ?_⟩, hev⟩
  exact ext_getElem (by simp [hlen]) fun i _ _ ↦ by simp

/-- Formal witness for the length-$2n$ convention on line 216: the even binary word `[0, 0]` of
literal length `2` is not a shuffle $\gamma$-square for any `γ : Equiv.Perm (Fin 2)`. -/
theorem not_isShufflePermSquare_length_two (γ : Equiv.Perm (Fin 2)) :
    ¬ IsShufflePermSquare γ [(0 : Fin 2), 0] := by
  intro h; have hlen := h.length_eq; simp at hlen

private lemma sum_count_fin {k : ℕ} (w : List (Fin k)) :
    ∑ a : Fin k, w.count a = w.length := by
  induction w with
  | nil => simp
  | cons c w ih =>
    have hcongr : ∑ a : Fin k, (c :: w).count a =
        ∑ a : Fin k, (w.count a + if a = c then 1 else 0) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases hac : a = c
      · subst hac; simp
      · simp [count_cons_of_ne (Ne.symm hac), hac]
    rw [hcongr, Finset.sum_add_distrib, ih, Finset.sum_ite_eq']
    simp

/-- Formal witness for the length-$2n$ convention on line 216: no ternary word of literal length `3`
has all letter counts even. -/
theorem not_even_count_of_length_three {w : List (Fin 3)} (hlen : w.length = 3) :
    ¬ ∀ a : Fin 3, Even (w.count a) := by
  intro hev
  have hsum := sum_count_fin w
  rw [Fin.sum_univ_three, hlen] at hsum
  obtain ⟨r₀, hr₀⟩ := hev 0; obtain ⟨r₁, hr₁⟩ := hev 1; obtain ⟨r₂, hr₂⟩ := hev 2
  omega

/-- The neighborhood $N(X) \subseteq E_{2n}$ of a permutation subset `X ⊆ Equiv.Perm (Fin n)` in
the bipartite graph $G_n$: all even $k$-ary words of length $2n$ that are shuffle $\gamma$-squares
for some `γ ∈ X`. -/
def permGraphNeighbors (k n : ℕ) (X : Finset (Equiv.Perm (Fin n))) : Finset (List (Fin k)) :=
  (evenWords k n).filter fun w ↦ ∃ γ ∈ X, IsShufflePermSquare γ w

lemma permGraphNeighbors_def (k n : ℕ) (X : Finset (Equiv.Perm (Fin n))) :
    permGraphNeighbors k n X =
      (evenWords k n).filter fun w ↦ ∃ γ ∈ X, IsShufflePermSquare γ w := rfl

@[simp, grind =]
theorem mem_permGraphNeighbors {k n : ℕ} {X : Finset (Equiv.Perm (Fin n))} {w : List (Fin k)} :
    w ∈ permGraphNeighbors k n X ↔
      w ∈ evenWords k n ∧ ∃ γ ∈ X, IsShufflePermSquare γ w :=
  Finset.mem_filter

/-- A set of permutations `X : Finset (Equiv.Perm (Fin n))` is a *covering set* for even $k$-ary
words of length $2n$ if every `w ∈ evenWords k n` is a shuffle $\gamma$-square for some `γ ∈ X`. -/
def IsPermCoveringSet (k n : ℕ) (X : Finset (Equiv.Perm (Fin n))) : Prop :=
  ∀ w ∈ evenWords k n, ∃ γ ∈ X, IsShufflePermSquare γ w

lemma isPermCoveringSet_def (k n : ℕ) (X : Finset (Equiv.Perm (Fin n))) :
    IsPermCoveringSet k n X = ∀ w ∈ evenWords k n, ∃ γ ∈ X, IsShufflePermSquare γ w := rfl

@[simp, grind =]
theorem isPermCoveringSet_iff {k n : ℕ} {X : Finset (Equiv.Perm (Fin n))} :
    IsPermCoveringSet k n X ↔ ∀ w ∈ evenWords k n, ∃ γ ∈ X, IsShufflePermSquare γ w := Iff.rfl

/-- Graph-neighborhood characterization: `X` is a covering set iff `permGraphNeighbors k n X`
equals the entire part `evenWords k n` ($N(X) = E_{2n}$). -/
theorem isPermCoveringSet_iff_permGraphNeighbors_eq (k n : ℕ)
    (X : Finset (Equiv.Perm (Fin n))) :
    IsPermCoveringSet k n X ↔ permGraphNeighbors k n X = evenWords k n := by
  rw [isPermCoveringSet_iff, permGraphNeighbors_def, Finset.filter_eq_self]

/-- Computable decidability of `IsPermCoveringSet`. -/
instance instDecidableIsPermCoveringSet (k n : ℕ) (X : Finset (Equiv.Perm (Fin n))) :
    Decidable (IsPermCoveringSet k n X) :=
  decidable_of_iff (∀ w ∈ evenWords k n, ∃ γ ∈ X, IsShufflePermSquare γ w) Iff.rfl

private lemma isShufflePermSquare_finCongr {n m : ℕ} (hnm : n = m) {γ₀ : Equiv.Perm (Fin n)}
    {α : Type*} {w : List α} (h : IsShufflePermSquare γ₀ w) :
    IsShufflePermSquare ((finCongr hnm).permCongr γ₀) w := by
  subst hnm
  have heq : (finCongr rfl).permCongr γ₀ = γ₀ := by ext i; rfl
  rwa [heq]

/-- The full symmetric group `Finset.univ : Finset (Equiv.Perm (Fin n))` covers all even $k$-ary
words of length $2n$. -/
theorem isPermCoveringSet_univ (k n : ℕ) :
    IsPermCoveringSet k n (Finset.univ : Finset (Equiv.Perm (Fin n))) := by
  intro w hw
  obtain ⟨hlen, hev⟩ := mem_evenWords.mp hw
  obtain ⟨γ₀, hγ₀⟩ := exists_isShufflePermSquare_of_forall_even_count hev
  have hdiv : w.length / 2 = n := by omega
  refine ⟨(finCongr hdiv).permCongr γ₀, Finset.mem_univ _,
    isShufflePermSquare_finCongr hdiv hγ₀⟩

/-- Minimum cardinality $m_k(n)$ of a permutation covering set `X ⊆ Equiv.Perm (Fin n)` for even
$k$-ary words of length $2n$, defined totalization-safely via `Finset.inf'` over the nonempty family
of covering subsets. -/
def minPermCoverSize (k n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Finset (Equiv.Perm (Fin n)))).filter (IsPermCoveringSet k n)).inf'
    ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isPermCoveringSet_univ k n⟩⟩
    Finset.card

lemma minPermCoverSize_def (k n : ℕ) :
    minPermCoverSize k n =
      ((Finset.univ : Finset (Finset (Equiv.Perm (Fin n)))).filter (IsPermCoveringSet k n)).inf'
        ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isPermCoveringSet_univ k n⟩⟩
        Finset.card := rfl

/-- Every covering set `X` for even $k$-ary words of length $2n$ has cardinality at least
`minPermCoverSize k n`. -/
theorem minPermCoverSize_le_of_isPermCoveringSet {k n : ℕ} {X : Finset (Equiv.Perm (Fin n))}
    (hX : IsPermCoveringSet k n X) : minPermCoverSize k n ≤ X.card :=
  Finset.inf'_le Finset.card (Finset.mem_filter.mpr ⟨Finset.mem_univ X, hX⟩)

/-- There exists a covering set `X : Finset (Equiv.Perm (Fin n))` realizing the minimum size
`minPermCoverSize k n`. -/
theorem exists_isPermCoveringSet_card_eq_minPermCoverSize (k n : ℕ) :
    ∃ X : Finset (Equiv.Perm (Fin n)),
      IsPermCoveringSet k n X ∧ X.card = minPermCoverSize k n := by
  obtain ⟨X, hXmem, hXeq⟩ := Finset.exists_mem_eq_inf'
    ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isPermCoveringSet_univ k n⟩⟩
    Finset.card
  exact ⟨X, (Finset.mem_filter.mp hXmem).2, hXeq.symm⟩

/-- Lower-bound characterization of `minPermCoverSize`: `m ≤ minPermCoverSize k n` iff every
covering set has size at least `m`. -/
theorem le_minPermCoverSize_iff {k n m : ℕ} :
    m ≤ minPermCoverSize k n ↔
      ∀ X : Finset (Equiv.Perm (Fin n)), IsPermCoveringSet k n X → m ≤ X.card := by
  refine ⟨fun h X hX ↦ h.trans (minPermCoverSize_le_of_isPermCoveringSet hX), fun h ↦ ?_⟩
  obtain ⟨X, hX, hcard⟩ := exists_isPermCoveringSet_card_eq_minPermCoverSize k n
  exact hcard ▸ h X hX

/-! ### 2. Binary upper bounds $m_2(n) \le n$ and $m_2(n) \le \frac{1}{2}n + 1$ -/

private def finTwoEquivBool : Fin 2 ≃ Bool where
  toFun i := decide (i = 1)
  invFun b := if b then 1 else 0
  left_inv i := by fin_cases i <;> rfl
  right_inv b := by cases b <;> rfl

/-- By Theorem 2, the set of cyclic permutations of `Fin n` is a covering set for even binary
words of length `2 * n`. -/
theorem isPermCoveringSet_cyclicPerms (n : ℕ) :
    IsPermCoveringSet 2 n ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter IsCyclicPerm) := by
  intro w hw
  obtain ⟨hlen, hev⟩ := mem_evenWords.mp hw
  let wb : List Bool := w.map finTwoEquivBool
  have hwb : wb.IsEvenWord := fun b ↦ by
    have hcnt : wb.count b = w.count (finTwoEquivBool.symm b) := by
      have hmap : wb.map finTwoEquivBool.symm = w := by
        simp only [wb, map_map]
        have hid : (finTwoEquivBool.symm ∘ finTwoEquivBool : Fin 2 → Fin 2) = id := by
          ext x; simp
        rw [hid, map_id]
      conv_rhs => rw [← hmap]
      exact (count_map_of_injective wb finTwoEquivBool.symm finTwoEquivBool.symm.injective b).symm
    rw [hcnt]
    exact hev (finTwoEquivBool.symm b)
  obtain ⟨γ₀, hcyc₀, hsq₀⟩ := exists_cyclic_isShufflePermSquare hwb
  have hdiv : wb.length / 2 = n := by simp [wb, hlen]
  let γ : Equiv.Perm (Fin n) := (finCongr hdiv).permCongr γ₀
  have hcyc : IsCyclicPerm γ := by
    obtain ⟨k, hk⟩ := hcyc₀
    refine ⟨k, ?_⟩
    subst hdiv
    have heq : (finCongr rfl).permCongr γ₀ = γ₀ := by ext i; rfl
    simpa [γ, heq] using hk
  have hsq_wb : IsShufflePermSquare γ wb := isShufflePermSquare_finCongr hdiv hsq₀
  have hsq_w : IsShufflePermSquare γ w := by
    have hback : wb.map finTwoEquivBool.symm = w := by
      simp only [wb, map_map]
      have hid : (finTwoEquivBool.symm ∘ finTwoEquivBool : Fin 2 → Fin 2) = id := by
        ext x; simp
      rw [hid, map_id]
    rw [← hback]
    exact hsq_wb.map finTwoEquivBool.symm
  exact ⟨γ, Finset.mem_filter.mpr ⟨Finset.mem_univ γ, hcyc⟩, hsq_w⟩

/-- Linear upper bound $m_2(n) \le n$ for every $n \ge 1$ (Section 2.4, line 218). -/
theorem minPermCoverSize_two_le {n : ℕ} (hn : 1 ≤ n) : minPermCoverSize 2 n ≤ n := by
  let C : Finset (Equiv.Perm (Fin n)) := (Finset.range n).image (fun k ↦ finRotate n ^ k)
  have hcov : IsPermCoveringSet 2 n C := by
    intro w hw
    obtain ⟨γ, hγ, hsq⟩ := isPermCoveringSet_cyclicPerms n w hw
    obtain ⟨i, rfl⟩ := (isCyclicPerm_iff_exists_fin (by omega : 0 < n) γ).mp
      (Finset.mem_filter.mp hγ).2
    exact ⟨finRotate n ^ i.val, Finset.mem_image.mpr ⟨i.val, Finset.mem_range.mpr i.isLt, rfl⟩, hsq⟩
  exact (minPermCoverSize_le_of_isPermCoveringSet hcov).trans
    ((Finset.card_image_le).trans_eq (Finset.card_range n))

private lemma finRotate_pow_inv_eq {n k : ℕ} (hk : k ≤ n) :
    (finRotate n ^ (n - k))⁻¹ = finRotate n ^ k := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [← pow_add, Nat.sub_add_cancel hk, finRotate_pow_self]

/-- Improved upper bound $m_2(n) \le \lfloor n / 2 \rfloor + 1$ for every $n \ge 1$ obtained by
identifying mutually inverse cyclic permutations (Section 2.4, line 218). -/
theorem minPermCoverSize_two_le_half_add_one {n : ℕ} (hn : 1 ≤ n) :
    minPermCoverSize 2 n ≤ n / 2 + 1 := by
  let H : Finset (Equiv.Perm (Fin n)) :=
    (Finset.range (n / 2 + 1)).image (fun k ↦ finRotate n ^ k)
  have hcov : IsPermCoveringSet 2 n H := by
    intro w hw
    obtain ⟨γ, hγ, hsq⟩ := isPermCoveringSet_cyclicPerms n w hw
    obtain ⟨i, rfl⟩ := (isCyclicPerm_iff_exists_fin (by omega : 0 < n) γ).mp
      (Finset.mem_filter.mp hγ).2
    by_cases hlt : i.val < n / 2 + 1
    · exact ⟨finRotate n ^ i.val,
        Finset.mem_image.mpr ⟨i.val, Finset.mem_range.mpr hlt, rfl⟩, hsq⟩
    · have hj_lt : n - i.val < n / 2 + 1 := by omega
      refine ⟨finRotate n ^ (n - i.val),
        Finset.mem_image.mpr ⟨n - i.val, Finset.mem_range.mpr hj_lt, rfl⟩, ?_⟩
      rw [← isShufflePermSquare_inv_iff, finRotate_pow_inv_eq i.isLt.le]
      exact hsq
  exact (minPermCoverSize_le_of_isPermCoveringSet hcov).trans
    ((Finset.card_image_le).trans_eq (Finset.card_range (n / 2 + 1)))

/-- Cleared-denominator form $2 m_2(n) \le n + 2$ for every $n \ge 1$ (Section 2.4, line 218). -/
theorem two_mul_minPermCoverSize_two_le {n : ℕ} (hn : 1 ≤ n) :
    2 * minPermCoverSize 2 n ≤ n + 2 := by
  have h := minPermCoverSize_two_le_half_add_one hn
  omega

/-! ### 3. Conjecture 3 (`LinearCoveringConjecture`) and ternary bounds from Conjecture 2 -/

/-- **Conjecture 3**: for every alphabet size `k : ℕ`, there exists a
constant `c : ℕ` such that `minPermCoverSize k n ≤ c * n` for all `n ≥ 1`. -/
def LinearCoveringConjecture : Prop :=
  ∀ k : ℕ, ∃ c : ℕ, ∀ n : ℕ, 1 ≤ n → minPermCoverSize k n ≤ c * n

lemma linearCoveringConjecture_def :
    LinearCoveringConjecture =
      ∀ k : ℕ, ∃ c : ℕ, ∀ n : ℕ, 1 ≤ n → minPermCoverSize k n ≤ c * n := rfl

private lemma isPermCoveringSet_dihedral_of_ternaryDihedralConjecture
    (hconj : TernaryDihedralConjecture) {n : ℕ} (hn : 3 ≤ n) :
    IsPermCoveringSet 3 n
      ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (· ∈ dihedralPermSubgroup n)) := by
  intro w hw
  obtain ⟨hlen, hev⟩ := mem_evenWords.mp hw
  obtain ⟨γ₀, hγ₀, hsq₀⟩ :=
    (isDihedralShuffleSquare_iff_exists_half_length.mp (hconj w hev)).2
  have hdiv : w.length / 2 = n := by omega
  let γ : Equiv.Perm (Fin n) := (finCongr hdiv).permCongr γ₀
  have hγ_mem : γ ∈ dihedralPermSubgroup n := by
    subst hdiv
    have heq : (finCongr rfl).permCongr γ₀ = γ₀ := by ext i; rfl
    simpa [γ, heq] using hγ₀
  exact ⟨γ, Finset.mem_filter.mpr ⟨Finset.mem_univ γ, hγ_mem⟩,
    isShufflePermSquare_finCongr hdiv hsq₀⟩

/-- Under Conjecture 2 (`TernaryDihedralConjecture`), the ternary covering number satisfies
$m_3(n) \le 2n$ for all $n \ge 1$ (Section 2.4, line 224). -/
theorem minPermCoverSize_three_le_two_mul_of_ternaryDihedralConjecture
    (hconj : TernaryDihedralConjecture) {n : ℕ} (hn : 1 ≤ n) :
    minPermCoverSize 3 n ≤ 2 * n := by
  rcases Nat.lt_or_ge n 3 with hlt | hge
  · have hle : minPermCoverSize 3 n ≤ (Finset.univ : Finset (Equiv.Perm (Fin n))).card :=
      minPermCoverSize_le_of_isPermCoveringSet (isPermCoveringSet_univ 3 n)
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hle
    interval_cases n <;> simp at hle ⊢ <;> omega
  · have hcov := isPermCoveringSet_dihedral_of_ternaryDihedralConjecture hconj hge
    have hle := minPermCoverSize_le_of_isPermCoveringSet hcov
    rw [← Fintype.card_subtype, fintype_card_dihedralPermSubgroup hge] at hle
    exact hle

/-- Under Conjecture 2 (`TernaryDihedralConjecture`), identifying inverse rotations in $D_n$ lowers
the ternary covering bound to $m_3(n) \le \lfloor \frac{3}{2}n \rfloor + 1$ for all $n \ge 1$
(Section 2.4, line 224). -/
theorem minPermCoverSize_three_le_three_halves_add_one_of_ternaryDihedralConjecture
    (hconj : TernaryDihedralConjecture) {n : ℕ} (hn : 1 ≤ n) :
    minPermCoverSize 3 n ≤ 3 * n / 2 + 1 := by
  rcases Nat.lt_or_ge n 3 with hlt | hge
  · have hle := minPermCoverSize_three_le_two_mul_of_ternaryDihedralConjecture hconj hn
    omega
  · let R : Finset (Equiv.Perm (Fin n)) :=
      (Finset.range (n / 2 + 1)).image (fun k ↦ finRotate n ^ k)
    let F : Finset (Equiv.Perm (Fin n)) :=
      (Finset.range n).image (fun k ↦ finRotate n ^ k * Fin.revPerm)
    let H : Finset (Equiv.Perm (Fin n)) := R ∪ F
    have hcov : IsPermCoveringSet 3 n H := by
      intro w hw
      obtain ⟨γ, hγ, hsq⟩ := isPermCoveringSet_dihedral_of_ternaryDihedralConjecture hconj hge w hw
      obtain ⟨i, rfl | rfl⟩ :=
        (mem_dihedralPermSubgroup_iff (by omega : 0 < n) γ).mp (Finset.mem_filter.mp hγ).2
      · by_cases hlt : i.val < n / 2 + 1
        · exact ⟨finRotate n ^ i.val, Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨i.val, Finset.mem_range.mpr hlt, rfl⟩), hsq⟩
        · have hj_lt : n - i.val < n / 2 + 1 := by omega
          refine ⟨finRotate n ^ (n - i.val), Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨n - i.val, Finset.mem_range.mpr hj_lt, rfl⟩), ?_⟩
          rw [← isShufflePermSquare_inv_iff, finRotate_pow_inv_eq i.isLt.le]
          exact hsq
      · exact ⟨finRotate n ^ i.val * Fin.revPerm, Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨i.val, Finset.mem_range.mpr i.isLt, rfl⟩), hsq⟩
    have hcard : H.card ≤ 3 * n / 2 + 1 := by
      dsimp only [H]
      have hu := Finset.card_union_le R F
      have hR : R.card ≤ n / 2 + 1 :=
        (Finset.card_image_le).trans_eq (Finset.card_range (n / 2 + 1))
      have hF : F.card ≤ n := (Finset.card_image_le).trans_eq (Finset.card_range n)
      omega
    exact (minPermCoverSize_le_of_isPermCoveringSet hcov).trans hcard

/-- Cleared-denominator form $2 m_3(n) \le 3n + 2$ for every $n \ge 1$ under Conjecture 2
(Section 2.4, line 224). -/
theorem two_mul_minPermCoverSize_three_le_of_ternaryDihedralConjecture
    (hconj : TernaryDihedralConjecture) {n : ℕ} (hn : 1 ≤ n) :
    2 * minPermCoverSize 3 n ≤ 3 * n + 2 := by
  have h := minPermCoverSize_three_le_three_halves_add_one_of_ternaryDihedralConjecture hconj hn
  omega

end Papers.arxiv_2308_13882
