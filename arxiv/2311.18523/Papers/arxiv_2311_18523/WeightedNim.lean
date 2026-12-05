module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keita Mizugaki, Shoei Takahashi,
   Hikaru Manabe, Aoi Murakami, and Ryohei Miyadera, "Games of Nim with Dynamic Restrictions",
   arXiv:2311.18523 (2023-11-30, icjtemplate.tex), https://arxiv.org/abs/2311.18523. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import PaperLib.Combinatorics.ImpartialGame.Remoteness

/-!
# Weighted Two-Type Restricted Nim (`arXiv:2311.18523`)

This module formalizes Section 1 (Definition 1.1 bridge) and Section 3 ("Restricted Nim with Two
Kinds of Stones") of Keita Mizugaki, Shoei Takahashi, Hikaru Manabe, Aoi Murakami, and Ryohei
Miyadera, *Games of Nim with Dynamic Restrictions* (`arXiv:2311.18523`,
`icjtemplate.tex`, lines 72–80 and 249–616), directly on `ℕ × ℕ`
and `Digraph (ℕ × ℕ)` from `PaperLib.Combinatorics.ImpartialGame.Remoteness`.

A position `p : ℕ × ℕ` records `p.1` stones of Type 2 (weight `2`) and `p.2` stones of Type 1
(weight `1`), with total weight `totalWeight p = 2 * p.1 + p.2`. A legal move from `p` removes `t`
Type 2 stones and `u` Type 1 stones satisfying `t ≤ p.1`, `u ≤ p.2`, and
`1 ≤ 2 * t + u ≤ totalWeight p / 2`. Normal-play P- and N-positions are modeled directly by
`Digraph.IsPPosition` and `Digraph.IsNPosition` on `weightedNimDigraph`.

## Main declarations

- `totalWeight`, `totalWeight_eq`
- `weightedMove`, `mem_weightedMove_iff`, `mem_weightedMove_iff_le_and_weight`,
  `weightedMove_zero_zero`, `weightedMove_zero_one`, `weightedMove_zero_two`
- `weightedNimDigraph`, `weightedNimDigraph_def`, `weightedNimDigraph_adj`,
  `outNeighborSet_weightedNimDigraph`, `isSink_weightedNimDigraph_iff`,
  `weightedNimDigraph_wellFounded_flip`, `weightedNimDigraph_isOutLocallyFinite`
- `weightedP1`, `weightedP2`, `weightedP3`, `weightedPSet`, `totalWeight_of_mem_weightedP1`,
  `totalWeight_of_mem_weightedP2`, `totalWeight_of_mem_weightedP3`,
  `notMem_weightedPSet_zero_zero`, `notMem_weightedPSet_zero_one`, `notMem_weightedPSet_zero_two`
- `disjoint_weightedMove_weightedPSet`, `weightedMove_inter_weightedPSet_eq_empty`
- `not_ntopposition_zero_zero`, `not_ntopposition_zero_one`, `not_ntopposition_zero_two`,
  `isPPosition_zero_zero_not_mem_weightedPSet`, `isPPosition_zero_one_not_mem_weightedPSet`,
  `area_three_even_literal_target_not_mem_weightedMove`,
  `zero_four_not_mem_weightedPSet_and_zero_three_mem`
- `nonempty_weightedMove_inter_weightedPSet`, `nonempty_weightedMove_inter_weightedPSet_of_three_le`
- `isPPosition_weightedNimDigraph_iff`, `isNPosition_weightedNimDigraph_iff`,
  `isPPosition_weightedNimDigraph_iff_of_two_le_totalWeight`
- `section_three_example_witnesses`

## Source correspondence

Anchored to `icjtemplate.tex` (lines 72–80, 249–616):

- Section 1 (`\label{NPpositions}`, Definition 1.1): bridged via `Digraph.IsPPosition` and
  `Digraph.IsNPosition` on `weightedNimDigraph`
  (`PaperLib.Combinatorics.ImpartialGame.Remoteness`).
- Section 3, Definition 3.1, Definition 3.2,
  and Definition 3.3: `totalWeight`, `weightedMove` (with explicit
  non-negative stone-count guards `t ≤ p.1` and `u ≤ p.2`), and `weightedNimDigraph`.
- Definition 3.4: `weightedP1`, `weightedP2`, `weightedP3`,
  `weightedPSet`.
- Lemma 3.1: `disjoint_weightedMove_weightedPSet` and
  `weightedMove_inter_weightedPSet_eq_empty` (proved unconditionally for all levels `n, m : ℕ+`,
  including `m = n` and `m < n - 1`).
- Section 3 Example (lines 381–391): `section_three_example_witnesses`.
- Lemma 3.2: counterexamples at `(0, 0)`, `(0, 1)`, `(0, 2)`, Area `(iii)`
  `(5, 2) ↦ (5, 3)`, and Area `(vi)` `x = 0` `(0, 4) ↦ (0, 3)`; repaired versions
  `nonempty_weightedMove_inter_weightedPSet` and
  `nonempty_weightedMove_inter_weightedPSet_of_three_le`.
- Theorem 3.1: counterexamples at `(0, 0)` and `(0, 1)`; repaired characterizations
  `isPPosition_weightedNimDigraph_iff`, `isNPosition_weightedNimDigraph_iff`, and
  `isPPosition_weightedNimDigraph_iff_of_two_le_totalWeight`.

## Formalization Notes

- **Missing small-weight boundary positions in Lemma 3.2 and Theorem 3.1**: The terminal positions
  `(0, 0)` and `(0, 1)` are sinks (`totalWeight < 2`) and therefore P-positions, yet neither
  belongs to `weightedPSet`, and `(0, 2)` has sole legal move `(0, 1) ∉ weightedPSet` so
  `weightedMove (0, 2) ∩ weightedPSet = ∅` (formalized in `not_ntopposition_zero_zero`,
  `not_ntopposition_zero_one`, `not_ntopposition_zero_two`,
  `isPPosition_zero_zero_not_mem_weightedPSet`, `isPPosition_zero_one_not_mem_weightedPSet`).
  The characterizations hold sharply upon excluding `(0, 0), (0, 1), (0, 2)` (equivalently
  `3 ≤ totalWeight p`) in Lemma 3.2 and adjoining `(0, 0)` and `(0, 1)` (equivalently assuming
  `2 ≤ totalWeight p`, noting `(1, 0) ∈ weightedP1 1` is also a sink) in Theorem 3.1.
- **Lemma 3.2 Area `(iii)` proof-step discrepancy**: In the source proof for even second
  coordinates `(x, 2i - 2)` (`i = 2, ..., n`), setting `x = 2^n - t - 1` and targeting
  `(2^n - t - 1, 2t - 1)` fails when `i ≤ t` (and misprints `\mathcal{P}_{n-1, 1}` for
  `\mathcal{P}_{n, 2}`). At `n = 3, i = 2, x = 5`, `(5, 2) ∉ weightedPSet` and
  `(5, 3) ∈ weightedP2 3`, yet `(5, 3) ∉ weightedMove (5, 2)` since `3 > 2`
  (`area_three_even_literal_target_not_mem_weightedMove`); `(5, 2)` instead moves to
  `(3, 0) ∈ weightedP1 2`.
- **Area `(vi)` `x = 0` omission and minor typographic slips**: Area `(vi)` restricts to `0 < x`,
  omitting positions with `x = 0` such as `(0, 4) ∉ weightedPSet` which moves to
  `(0, 3) ∈ weightedP3 1` (`zero_four_not_mem_weightedPSet_and_zero_three_mem`). The compiled text
  also contains minor typographic slips in Definition 3.2 ("Type 2 stones and Type 2 stones"),
  Lemma 3.1 (`\mathcal{P}_{n-1,2} \cup \mathcal{P}_{n-1,2}`), Example `(vi)` ("Area `(iv)`"),
  and Area `(vi)` (`2^m - 1`).
-/

@[expose] public section

namespace Papers.arxiv_2311_18523

section Definitions

/-- Total weight of a position `p = (x, y)` consisting of `x` Type 2 stones (weight `2`) and `y`
Type 1 stones (weight `1`). -/
def totalWeight (p : ℕ × ℕ) : ℕ := 2 * p.1 + p.2

/-- Definitional evaluation formula for `totalWeight`. -/
@[simp, grind =] theorem totalWeight_eq (p : ℕ × ℕ) : totalWeight p = 2 * p.1 + p.2 := rfl

/-- The set of positions reachable in one legal move from `p : ℕ × ℕ`: removing `t ≤ p.1` Type 2
stones and `u ≤ p.2` Type 1 stones whose total removed weight satisfies
`1 ≤ 2 * t + u ≤ totalWeight p / 2`. -/
def weightedMove (p : ℕ × ℕ) : Set (ℕ × ℕ) :=
  {q | ∃ t u : ℕ, t ≤ p.1 ∧ u ≤ p.2 ∧ 1 ≤ 2 * t + u ∧
    2 * t + u ≤ totalWeight p / 2 ∧ q = (p.1 - t, p.2 - u)}

/-- Definitional unfolding of `weightedMove`. -/
lemma weightedMove_def (p : ℕ × ℕ) :
    weightedMove p =
      {q | ∃ t u : ℕ, t ≤ p.1 ∧ u ≤ p.2 ∧ 1 ≤ 2 * t + u ∧
        2 * t + u ≤ totalWeight p / 2 ∧ q = (p.1 - t, p.2 - u)} := rfl

/-- Membership characterization for `weightedMove`. -/
@[simp, grind =] theorem mem_weightedMove_iff {p q : ℕ × ℕ} :
    q ∈ weightedMove p ↔
      ∃ t u : ℕ, t ≤ p.1 ∧ u ≤ p.2 ∧ 1 ≤ 2 * t + u ∧
        2 * t + u ≤ totalWeight p / 2 ∧ q = (p.1 - t, p.2 - u) := .rfl

/-- Coordinate and weight characterization of legal moves: `q ∈ weightedMove p` if and only if
`q ≤ p` coordinatewise, `totalWeight q < totalWeight p`, and `totalWeight p ≤ 2 * totalWeight q`.
-/
theorem mem_weightedMove_iff_le_and_weight {p q : ℕ × ℕ} :
    q ∈ weightedMove p ↔
      q.1 ≤ p.1 ∧ q.2 ≤ p.2 ∧
        totalWeight q < totalWeight p ∧ totalWeight p ≤ 2 * totalWeight q := by
  constructor
  · rintro ⟨t, u, ht, hu, hpos, hhalf, rfl⟩
    simp only [totalWeight_eq] at hhalf ⊢
    omega
  · rintro ⟨hq1, hq2, hlt, hhalf⟩
    refine ⟨p.1 - q.1, p.2 - q.2, Nat.sub_le p.1 q.1, Nat.sub_le p.2 q.2, ?_, ?_, ?_⟩
    · simp only [totalWeight_eq] at hlt
      omega
    · simp only [totalWeight_eq] at hlt hhalf ⊢
      omega
    · ext <;> dsimp only <;> omega

/-- No legal moves exist from `(0, 0)`. -/
theorem weightedMove_zero_zero : weightedMove (0, 0) = ∅ := by
  ext q
  simp only [mem_weightedMove_iff_le_and_weight, totalWeight_eq, Set.mem_empty_iff_false, iff_false]
  omega

/-- No legal moves exist from `(0, 1)`. -/
theorem weightedMove_zero_one : weightedMove (0, 1) = ∅ := by
  ext q
  simp only [mem_weightedMove_iff_le_and_weight, totalWeight_eq, Set.mem_empty_iff_false, iff_false]
  omega

/-- The sole legal move from `(0, 2)` is to `(0, 1)`. -/
theorem weightedMove_zero_two : weightedMove (0, 2) = {(0, 1)} := by
  ext q
  simp only [mem_weightedMove_iff_le_and_weight, totalWeight_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hq1, hq2, hlt, hhalf⟩
    ext <;> dsimp only <;> omega
  · rintro rfl
    simp

/-- No legal moves exist from `(1, 0)`. -/
theorem weightedMove_one_zero : weightedMove (1, 0) = ∅ := by
  ext q
  simp only [mem_weightedMove_iff_le_and_weight, totalWeight_eq, Set.mem_empty_iff_false, iff_false]
  omega

/-- The game digraph of two-type weighted restricted Nim on `ℕ × ℕ`, with directed arcs
`p → q` given by legal moves `q ∈ weightedMove p`. -/
def weightedNimDigraph : Digraph (ℕ × ℕ) where
  Adj p q := q ∈ weightedMove p

/-- Definitional unfolding of `weightedNimDigraph`. -/
lemma weightedNimDigraph_def : weightedNimDigraph = ⟨fun p q ↦ q ∈ weightedMove p⟩ := rfl

/-- Adjacency characterization for `weightedNimDigraph`. -/
@[simp, grind =] theorem weightedNimDigraph_adj (p q : ℕ × ℕ) :
    weightedNimDigraph.Adj p q ↔ q ∈ weightedMove p := .rfl

/-- The out-neighborhood of `p` in `weightedNimDigraph` is `weightedMove p`. -/
@[simp] theorem outNeighborSet_weightedNimDigraph (p : ℕ × ℕ) :
    weightedNimDigraph.outNeighborSet p = weightedMove p := by
  ext q
  simp only [Digraph.mem_outNeighborSet_iff, weightedNimDigraph_adj]

/-- A position `p` is a sink of `weightedNimDigraph` if and only if `totalWeight p < 2` or
`p = (1, 0)` (the three terminal positions `(0, 0)`, `(0, 1)`, and `(1, 0)`). -/
theorem isSink_weightedNimDigraph_iff {p : ℕ × ℕ} :
    weightedNimDigraph.IsSink p ↔ totalWeight p < 2 ∨ p = (1, 0) := by
  rw [Digraph.isSink_iff]
  constructor
  · intro hs
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hw, h10⟩
    by_cases hy : 1 ≤ p.2
    · apply hs (p.1, p.2 - 1)
      rw [weightedNimDigraph_adj, mem_weightedMove_iff_le_and_weight]
      simp only [totalWeight_eq] at hw ⊢
      omega
    · have hp2 : p.2 = 0 := by omega
      have hp1 : 2 ≤ p.1 := by
        simp only [totalWeight_eq] at hw
        by_contra hlt
        apply h10
        ext <;> dsimp only <;> omega
      apply hs (p.1 - 1, 0)
      rw [weightedNimDigraph_adj, mem_weightedMove_iff_le_and_weight]
      simp only [totalWeight_eq]
      omega
  · rintro (hw | rfl) q hq
    · rw [weightedNimDigraph_adj, mem_weightedMove_iff_le_and_weight] at hq
      omega
    · rw [weightedNimDigraph_adj, weightedMove_one_zero] at hq
      exact hq

/-- Every legal move strictly decreases `totalWeight`, so `flip weightedNimDigraph.Adj` is
well-founded. -/
theorem weightedNimDigraph_wellFounded_flip : WellFounded (flip weightedNimDigraph.Adj) :=
  Digraph.wellFounded_flip_of_measure (f := totalWeight) fun {u v} huv ↦
    (mem_weightedMove_iff_le_and_weight.mp ((weightedNimDigraph_adj u v).mp huv)).2.2.1

/-- Every position in `weightedNimDigraph` has only finitely many legal moves. -/
theorem weightedNimDigraph_isOutLocallyFinite : weightedNimDigraph.IsOutLocallyFinite := by
  intro p
  rw [outNeighborSet_weightedNimDigraph]
  have hsub : weightedMove p ⊆
      ((Finset.range (p.1 + 1) ×ˢ Finset.range (p.2 + 1) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro q hq
    obtain ⟨hq1, hq2, -, -⟩ := mem_weightedMove_iff_le_and_weight.mp hq
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range]
    omega
  exact (Finset.finite_toSet _).subset hsub

/-- The first family `P_{n, 1} = {(2^n - 1, 0)}` of candidate P-positions at level `n : ℕ+`. -/
def weightedP1 (n : ℕ+) : Set (ℕ × ℕ) :=
  {(2 ^ (n : ℕ) - 1, 0)}

/-- Definitional unfolding of `weightedP1`. -/
lemma weightedP1_def (n : ℕ+) : weightedP1 n = {(2 ^ (n : ℕ) - 1, 0)} := rfl

/-- Membership characterization for `weightedP1`. -/
@[simp, grind =] theorem mem_weightedP1_iff {n : ℕ+} {p : ℕ × ℕ} :
    p ∈ weightedP1 n ↔ p = (2 ^ (n : ℕ) - 1, 0) := .rfl

/-- The second family `P_{n, 2}` of candidate P-positions at level `n : ℕ+`, consisting of
`(2^n - i - 1, 2i - 1)` for `1 ≤ i ≤ n - 1`. -/
def weightedP2 (n : ℕ+) : Set (ℕ × ℕ) :=
  {p | ∃ i : ℕ, 1 ≤ i ∧ i ≤ (n : ℕ) - 1 ∧ p = (2 ^ (n : ℕ) - i - 1, 2 * i - 1)}

/-- Definitional unfolding of `weightedP2`. -/
lemma weightedP2_def (n : ℕ+) :
    weightedP2 n =
      {p | ∃ i : ℕ, 1 ≤ i ∧ i ≤ (n : ℕ) - 1 ∧ p = (2 ^ (n : ℕ) - i - 1, 2 * i - 1)} := rfl

/-- Membership characterization for `weightedP2`. -/
@[simp, grind =] theorem mem_weightedP2_iff {n : ℕ+} {p : ℕ × ℕ} :
    p ∈ weightedP2 n ↔
      ∃ i : ℕ, 1 ≤ i ∧ i ≤ (n : ℕ) - 1 ∧ p = (2 ^ (n : ℕ) - i - 1, 2 * i - 1) := .rfl

/-- The third family `P_{n, 3}` of candidate P-positions at level `n : ℕ+`, consisting of
`(2^n - n - i, 2n + 2i - 1)` for `1 ≤ i ≤ 2^n - n`. -/
def weightedP3 (n : ℕ+) : Set (ℕ × ℕ) :=
  {p | ∃ i : ℕ, 1 ≤ i ∧ i ≤ 2 ^ (n : ℕ) - (n : ℕ) ∧
    p = (2 ^ (n : ℕ) - (n : ℕ) - i, 2 * (n : ℕ) + 2 * i - 1)}

/-- Definitional unfolding of `weightedP3`. -/
lemma weightedP3_def (n : ℕ+) :
    weightedP3 n =
      {p | ∃ i : ℕ, 1 ≤ i ∧ i ≤ 2 ^ (n : ℕ) - (n : ℕ) ∧
        p = (2 ^ (n : ℕ) - (n : ℕ) - i, 2 * (n : ℕ) + 2 * i - 1)} := rfl

/-- Membership characterization for `weightedP3`. -/
@[simp, grind =] theorem mem_weightedP3_iff {n : ℕ+} {p : ℕ × ℕ} :
    p ∈ weightedP3 n ↔
      ∃ i : ℕ, 1 ≤ i ∧ i ≤ 2 ^ (n : ℕ) - (n : ℕ) ∧
        p = (2 ^ (n : ℕ) - (n : ℕ) - i, 2 * (n : ℕ) + 2 * i - 1) := .rfl

/-- The union `⋃_{n ≥ 1} (P_{n, 1} ∪ P_{n, 2} ∪ P_{n, 3})` of all candidate P-positions. -/
def weightedPSet : Set (ℕ × ℕ) :=
  ⋃ n : ℕ+, weightedP1 n ∪ weightedP2 n ∪ weightedP3 n

/-- Definitional unfolding of `weightedPSet`. -/
lemma weightedPSet_def :
    weightedPSet = ⋃ n : ℕ+, weightedP1 n ∪ weightedP2 n ∪ weightedP3 n := rfl

/-- Membership characterization for `weightedPSet`. -/
@[simp, grind =] theorem mem_weightedPSet_iff {p : ℕ × ℕ} :
    p ∈ weightedPSet ↔ ∃ n : ℕ+, p ∈ weightedP1 n ∨ p ∈ weightedP2 n ∨ p ∈ weightedP3 n := by
  simp only [weightedPSet_def, Set.mem_iUnion, Set.mem_union, or_assoc]

end Definitions

section WeightAndStructureLemmas

private lemma add_one_le_two_pow (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

private lemma two_pow_succ_ge_four (n : ℕ+) : 4 ≤ 2 ^ ((n : ℕ) + 1) := by
  have hn : 1 ≤ (n : ℕ) := n.pos
  calc
    4 = 2 ^ (1 + 1) := by norm_num
    _ ≤ 2 ^ ((n : ℕ) + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- Every position in `weightedP1 n` has total weight `2^(n+1) - 2`. -/
theorem totalWeight_of_mem_weightedP1 {n : ℕ+} {p : ℕ × ℕ} (hp : p ∈ weightedP1 n) :
    totalWeight p = 2 ^ ((n : ℕ) + 1) - 2 := by
  rw [mem_weightedP1_iff] at hp
  subst hp
  have hpow : 1 ≤ 2 ^ (n : ℕ) := Nat.one_le_two_pow
  simp only [totalWeight_eq, Nat.pow_succ]
  omega

/-- Every position in `weightedP2 n` has total weight `2^(n+1) - 3`. -/
theorem totalWeight_of_mem_weightedP2 {n : ℕ+} {p : ℕ × ℕ} (hp : p ∈ weightedP2 n) :
    totalWeight p = 2 ^ ((n : ℕ) + 1) - 3 := by
  obtain ⟨i, hi1, hin, rfl⟩ := mem_weightedP2_iff.mp hp
  have hle : i + 1 ≤ 2 ^ (n : ℕ) := by
    have hpow := add_one_le_two_pow (n : ℕ)
    omega
  simp only [totalWeight_eq, Nat.pow_succ]
  omega

/-- Every position in `weightedP3 n` has total weight `2^(n+1) - 1`. -/
theorem totalWeight_of_mem_weightedP3 {n : ℕ+} {p : ℕ × ℕ} (hp : p ∈ weightedP3 n) :
    totalWeight p = 2 ^ ((n : ℕ) + 1) - 1 := by
  obtain ⟨i, hi1, hin, rfl⟩ := mem_weightedP3_iff.mp hp
  have hle : (n : ℕ) + i ≤ 2 ^ (n : ℕ) := by
    have hpow := add_one_le_two_pow (n : ℕ)
    omega
  simp only [totalWeight_eq, Nat.pow_succ]
  omega

private lemma totalWeight_ge_two_of_mem_weightedPSet {p : ℕ × ℕ} (hp : p ∈ weightedPSet) :
    2 ≤ totalWeight p := by
  obtain ⟨n, h1 | h2 | h3⟩ := mem_weightedPSet_iff.mp hp
  · have h4 := two_pow_succ_ge_four n
    rw [totalWeight_of_mem_weightedP1 h1]
    omega
  · obtain ⟨i, hi1, hin, -⟩ := mem_weightedP2_iff.mp h2
    have hn2 : 2 ≤ (n : ℕ) := by omega
    have h8 : 8 ≤ 2 ^ ((n : ℕ) + 1) := by
      calc
        8 = 2 ^ (2 + 1) := by norm_num
        _ ≤ 2 ^ ((n : ℕ) + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [totalWeight_of_mem_weightedP2 h2]
    omega
  · have h4 := two_pow_succ_ge_four n
    rw [totalWeight_of_mem_weightedP3 h3]
    omega

private lemma notMem_weightedPSet_of_even_pos {x y : ℕ} (hy0 : 0 < y) (hy : y % 2 = 0) :
    (x, y) ∉ weightedPSet := by
  intro hp
  obtain ⟨n, h1 | h2 | h3⟩ := mem_weightedPSet_iff.mp hp
  · rw [mem_weightedP1_iff] at h1
    have : y = 0 := congrArg Prod.snd h1
    omega
  · obtain ⟨i, hi1, -, heq⟩ := mem_weightedP2_iff.mp h2
    have hy_eq : y = 2 * i - 1 := congrArg Prod.snd heq
    omega
  · obtain ⟨i, hi1, -, heq⟩ := mem_weightedP3_iff.mp h3
    have hy_eq : y = 2 * (n : ℕ) + 2 * i - 1 := congrArg Prod.snd heq
    omega

/-- The zero position `(0, 0)` does not lie in `weightedPSet`. -/
theorem notMem_weightedPSet_zero_zero : (0, 0) ∉ weightedPSet := by
  intro h
  have hw := totalWeight_ge_two_of_mem_weightedPSet h
  simp only [totalWeight_eq] at hw
  omega

/-- The unit position `(0, 1)` does not lie in `weightedPSet`. -/
theorem notMem_weightedPSet_zero_one : (0, 1) ∉ weightedPSet := by
  intro h
  have hw := totalWeight_ge_two_of_mem_weightedPSet h
  simp only [totalWeight_eq] at hw
  omega

/-- The position `(0, 2)` does not lie in `weightedPSet`. -/
theorem notMem_weightedPSet_zero_two : (0, 2) ∉ weightedPSet :=
  notMem_weightedPSet_of_even_pos (by norm_num) (by norm_num)

end WeightAndStructureLemmas

section LemmaThreeOne

private lemma totalWeight_bounds_of_mem_level {n : ℕ+} {p : ℕ × ℕ}
    (hp : p ∈ weightedP1 n ∨ p ∈ weightedP2 n ∨ p ∈ weightedP3 n) :
    2 ^ ((n : ℕ) + 1) - 3 ≤ totalWeight p ∧ totalWeight p ≤ 2 ^ ((n : ℕ) + 1) - 1 := by
  rcases hp with h1 | h2 | h3
  · rw [totalWeight_of_mem_weightedP1 h1]
    have h4 := two_pow_succ_ge_four n
    omega
  · rw [totalWeight_of_mem_weightedP2 h2]
    have h4 := two_pow_succ_ge_four n
    omega
  · rw [totalWeight_of_mem_weightedP3 h3]
    have h4 := two_pow_succ_ge_four n
    omega

private lemma fst_ge_of_mem_weightedP2 {n : ℕ+} {p : ℕ × ℕ} (hp : p ∈ weightedP2 n) :
    2 ^ (n : ℕ) - (n : ℕ) ≤ p.1 := by
  obtain ⟨i, -, hin, rfl⟩ := mem_weightedP2_iff.mp hp
  have hpow := add_one_le_two_pow (n : ℕ)
  have hn := n.pos
  dsimp only
  omega

private lemma snd_le_of_mem_weightedP2 {n : ℕ+} {p : ℕ × ℕ} (hp : p ∈ weightedP2 n) :
    p.2 ≤ 2 * (n : ℕ) - 3 := by
  obtain ⟨i, hi1, hin, rfl⟩ := mem_weightedP2_iff.mp hp
  dsimp only
  omega

private lemma fst_le_of_mem_weightedP3 {n : ℕ+} {p : ℕ × ℕ} (hp : p ∈ weightedP3 n) :
    p.1 ≤ 2 ^ (n : ℕ) - (n : ℕ) - 1 := by
  obtain ⟨i, hi1, -, rfl⟩ := mem_weightedP3_iff.mp hp
  dsimp only
  omega

private lemma snd_ge_of_mem_weightedP3 {n : ℕ+} {p : ℕ × ℕ} (hp : p ∈ weightedP3 n) :
    2 * (n : ℕ) + 1 ≤ p.2 := by
  obtain ⟨i, hi1, -, rfl⟩ := mem_weightedP3_iff.mp hp
  dsimp only
  omega

private lemma not_adj_same_level {n : ℕ+} {p q : ℕ × ℕ}
    (hp : p ∈ weightedP1 n ∨ p ∈ weightedP2 n ∨ p ∈ weightedP3 n)
    (hq : q ∈ weightedP1 n ∨ q ∈ weightedP2 n ∨ q ∈ weightedP3 n)
    (hq_move : q ∈ weightedMove p) : False := by
  obtain ⟨hq1, hq2, hlt, -⟩ := mem_weightedMove_iff_le_and_weight.mp hq_move
  have hn : 1 ≤ (n : ℕ) := n.pos
  have h4 := two_pow_succ_ge_four n
  have hpow : (n : ℕ) + 1 ≤ 2 ^ (n : ℕ) := add_one_le_two_pow (n : ℕ)
  rcases hp with hp1 | hp2 | hp3
  · have hwp := totalWeight_of_mem_weightedP1 hp1
    rcases hq with hq1' | hq2' | hq3'
    · rw [totalWeight_of_mem_weightedP1 hq1', hwp] at hlt
      omega
    · rw [mem_weightedP1_iff] at hp1
      obtain ⟨j, hj1, -, heq⟩ := mem_weightedP2_iff.mp hq2'
      rw [hp1, heq] at hq2
      dsimp only at hq2
      omega
    · rw [totalWeight_of_mem_weightedP3 hq3', hwp] at hlt
      omega
  · have hwp := totalWeight_of_mem_weightedP2 hp2
    rcases hq with hq1' | hq2' | hq3'
    · rw [totalWeight_of_mem_weightedP1 hq1', hwp] at hlt
      omega
    · rw [totalWeight_of_mem_weightedP2 hq2', hwp] at hlt
      omega
    · rw [totalWeight_of_mem_weightedP3 hq3', hwp] at hlt
      omega
  · have hwp := totalWeight_of_mem_weightedP3 hp3
    have hpf1 := fst_le_of_mem_weightedP3 hp3
    rcases hq with hq1' | hq2' | hq3'
    · rw [mem_weightedP1_iff] at hq1'
      rw [hq1'] at hq1
      dsimp only at hq1
      omega
    · have hqf1 := fst_ge_of_mem_weightedP2 hq2'
      omega
    · rw [totalWeight_of_mem_weightedP3 hq3', hwp] at hlt
      omega

private lemma not_adj_prev_level {m n : ℕ+} (hmn : (m : ℕ) + 1 = (n : ℕ)) {p q : ℕ × ℕ}
    (hp : p ∈ weightedP1 n ∨ p ∈ weightedP2 n ∨ p ∈ weightedP3 n)
    (hq : q ∈ weightedP1 m ∨ q ∈ weightedP2 m ∨ q ∈ weightedP3 m)
    (hq_move : q ∈ weightedMove p) : False := by
  obtain ⟨-, hq2, -, hhalf⟩ := mem_weightedMove_iff_le_and_weight.mp hq_move
  have hpow_m : 2 ^ ((n : ℕ) + 1) = 2 * 2 ^ ((m : ℕ) + 1) := by
    rw [← hmn, Nat.pow_succ]
    ring
  have hm4 : 4 ≤ 2 ^ ((m : ℕ) + 1) := two_pow_succ_ge_four m
  rcases hp with hp1 | hp2 | hp3
  · have hwp := totalWeight_of_mem_weightedP1 hp1
    rw [mem_weightedP1_iff] at hp1
    rcases hq with hq1' | hq2' | hq3'
    · have hwq := totalWeight_of_mem_weightedP1 hq1'
      omega
    · obtain ⟨j, hj1, -, heq⟩ := mem_weightedP2_iff.mp hq2'
      rw [hp1, heq] at hq2
      dsimp only at hq2
      omega
    · obtain ⟨j, hj1, -, heq⟩ := mem_weightedP3_iff.mp hq3'
      rw [hp1, heq] at hq2
      dsimp only at hq2
      omega
  · have hwp := totalWeight_of_mem_weightedP2 hp2
    have hp_snd := snd_le_of_mem_weightedP2 hp2
    rcases hq with hq1' | hq2' | hq3'
    · have hwq := totalWeight_of_mem_weightedP1 hq1'
      omega
    · have hwq := totalWeight_of_mem_weightedP2 hq2'
      omega
    · have hq_snd := snd_ge_of_mem_weightedP3 hq3'
      omega
  · have hwp := totalWeight_of_mem_weightedP3 hp3
    obtain ⟨-, hq_ub⟩ := totalWeight_bounds_of_mem_level hq
    omega

/-- No position in `weightedPSet` has a legal move into `weightedPSet`. -/
theorem disjoint_weightedMove_weightedPSet {p : ℕ × ℕ} (hp : p ∈ weightedPSet) :
    Disjoint (weightedMove p) weightedPSet := by
  rw [Set.disjoint_left]
  intro q hq_move hqP
  obtain ⟨n, hpn⟩ := mem_weightedPSet_iff.mp hp
  obtain ⟨m, hqm⟩ := mem_weightedPSet_iff.mp hqP
  obtain ⟨-, -, hlt, hhalf⟩ := mem_weightedMove_iff_le_and_weight.mp hq_move
  obtain ⟨hpn_lb, hpn_ub⟩ := totalWeight_bounds_of_mem_level hpn
  obtain ⟨hqm_lb, hqm_ub⟩ := totalWeight_bounds_of_mem_level hqm
  rcases lt_trichotomy (m : ℕ) (n : ℕ) with hmn | hmn | hmn
  · by_cases hstep : (m : ℕ) + 1 = (n : ℕ)
    · exact not_adj_prev_level hstep hpn hqm hq_move
    · have hle2 : (m : ℕ) + 2 ≤ (n : ℕ) := by omega
      have hpow_le : 2 ^ ((m : ℕ) + 1) * 4 ≤ 2 ^ ((n : ℕ) + 1) := by
        calc
          2 ^ ((m : ℕ) + 1) * 4 = 2 ^ (((m : ℕ) + 1) + 2) := by
            rw [Nat.pow_add]
            ring
          _ ≤ 2 ^ ((n : ℕ) + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hm4 := two_pow_succ_ge_four m
      omega
  · have hEq : m = n := PNat.eq hmn
    subst hEq
    exact not_adj_same_level hpn hqm hq_move
  · have hpow_le : 2 ^ ((n : ℕ) + 1) * 2 ≤ 2 ^ ((m : ℕ) + 1) := by
      calc
        2 ^ ((n : ℕ) + 1) * 2 = 2 ^ (((n : ℕ) + 1) + 1) := by
          rw [Nat.pow_succ]
          ring
        _ ≤ 2 ^ ((m : ℕ) + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hn4 := two_pow_succ_ge_four n
    omega

/-- Equivalently, `weightedMove p ∩ weightedPSet = ∅` whenever `p ∈ weightedPSet`. -/
theorem weightedMove_inter_weightedPSet_eq_empty {p : ℕ × ℕ} (hp : p ∈ weightedPSet) :
    weightedMove p ∩ weightedPSet = ∅ :=
  (disjoint_weightedMove_weightedPSet hp).inter_eq

end LemmaThreeOne

section Counterexamples

/-- `(0, 0)` lies outside `weightedPSet` and has no legal move into `weightedPSet`. -/
theorem not_ntopposition_zero_zero :
    (0, 0) ∉ weightedPSet ∧ ¬ (weightedMove (0, 0) ∩ weightedPSet).Nonempty := by
  refine ⟨notMem_weightedPSet_zero_zero, ?_⟩
  rw [weightedMove_zero_zero, Set.empty_inter]
  exact Set.not_nonempty_empty

/-- `(0, 1)` lies outside `weightedPSet` with positive total weight `1`, yet has no legal move into
`weightedPSet`. -/
theorem not_ntopposition_zero_one :
    (0, 1) ∉ weightedPSet ∧ 1 ≤ totalWeight (0, 1) ∧
      ¬ (weightedMove (0, 1) ∩ weightedPSet).Nonempty := by
  refine ⟨notMem_weightedPSet_zero_one, by simp, ?_⟩
  rw [weightedMove_zero_one, Set.empty_inter]
  exact Set.not_nonempty_empty

/-- `(0, 2)` lies outside `weightedPSet` with total weight `2`, yet has no legal move into
`weightedPSet`. -/
theorem not_ntopposition_zero_two :
    (0, 2) ∉ weightedPSet ∧ 1 ≤ totalWeight (0, 2) ∧
      ¬ (weightedMove (0, 2) ∩ weightedPSet).Nonempty := by
  refine ⟨notMem_weightedPSet_zero_two, by simp, ?_⟩
  rw [weightedMove_zero_two]
  rintro ⟨q, hq1, hq2⟩
  rw [Set.mem_singleton_iff] at hq1
  subst hq1
  exact notMem_weightedPSet_zero_one hq2

/-- `(0, 0)` is a P-position of `weightedNimDigraph` outside `weightedPSet`. -/
theorem isPPosition_zero_zero_not_mem_weightedPSet :
    weightedNimDigraph.IsPPosition weightedNimDigraph_wellFounded_flip (0, 0) ∧
      (0, 0) ∉ weightedPSet := by
  refine ⟨Digraph.isPPosition_of_isSink ?_, notMem_weightedPSet_zero_zero⟩
  rw [isSink_weightedNimDigraph_iff]
  left
  simp

/-- `(0, 1)` is a P-position of `weightedNimDigraph` of positive weight outside `weightedPSet`. -/
theorem isPPosition_zero_one_not_mem_weightedPSet :
    weightedNimDigraph.IsPPosition weightedNimDigraph_wellFounded_flip (0, 1) ∧
      1 ≤ totalWeight (0, 1) ∧ (0, 1) ∉ weightedPSet := by
  refine ⟨Digraph.isPPosition_of_isSink ?_, by simp, notMem_weightedPSet_zero_one⟩
  rw [isSink_weightedNimDigraph_iff]
  left
  simp

/-- Witness for the Area `(iii)` even-`y` proof-step discrepancy at `n = 3`, `i = 2`, `x = 5`:
`(5, 2) ∉ weightedPSet` and `(5, 3) ∈ weightedP2 3`, yet `(5, 3) ∉ weightedMove (5, 2)`. -/
theorem area_three_even_literal_target_not_mem_weightedMove :
    (5, 2) ∉ weightedPSet ∧ (5, 3) ∈ weightedP2 3 ∧ (5, 3) ∉ weightedMove (5, 2) := by
  refine ⟨notMem_weightedPSet_of_even_pos (by norm_num) (by norm_num), ?_, ?_⟩
  · rw [mem_weightedP2_iff]
    exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · intro h
    obtain ⟨-, hq2, -⟩ := mem_weightedMove_iff_le_and_weight.mp h
    dsimp only at hq2
    omega

/-- Witness for the Area `(vi)` `x = 0` omission: `(0, 4) ∉ weightedPSet`, while
`(0, 3) ∈ weightedMove (0, 4) ∩ weightedPSet`. -/
theorem zero_four_not_mem_weightedPSet_and_zero_three_mem :
    (0, 4) ∉ weightedPSet ∧ (0, 3) ∈ weightedMove (0, 4) ∩ weightedPSet := by
  refine ⟨notMem_weightedPSet_of_even_pos (by norm_num) (by norm_num), ?_, ?_⟩
  · rw [mem_weightedMove_iff_le_and_weight]
    simp
  · rw [mem_weightedPSet_iff]
    refine ⟨1, Or.inr (Or.inr ?_)⟩
    rw [mem_weightedP3_iff]
    exact ⟨1, by norm_num, by norm_num, by norm_num⟩

end Counterexamples

section RepairedLemmaThreeTwo

private lemma exists_pnat_dyadic_interval {w : ℕ} (hw : 3 ≤ w) :
    ∃ n : ℕ+, 2 ^ ((n : ℕ) + 1) - 1 ≤ w ∧ w ≤ 2 ^ ((n : ℕ) + 2) - 2 := by
  induction w, hw using Nat.le_induction with
  | base =>
    refine ⟨1, by norm_num, by norm_num⟩
  | succ k hk ih =>
    obtain ⟨n, hlo, hhi⟩ := ih
    by_cases hlt : k < 2 ^ ((n : ℕ) + 2) - 2
    · exact ⟨n, by omega, by omega⟩
    · refine ⟨n + 1, ?_, ?_⟩
      · have hk_eq : k = 2 ^ ((n : ℕ) + 2) - 2 := by omega
        have hn_eq : ((n + 1 : ℕ+) : ℕ) = (n : ℕ) + 1 := rfl
        rw [hn_eq, show (n : ℕ) + 1 + 1 = (n : ℕ) + 2 by omega]
        omega
      · have hpow_pos : 4 ≤ 2 ^ ((n : ℕ) + 2) := by
          have := two_pow_succ_ge_four n
          rw [Nat.pow_succ]
          omega
        have hn_eq : ((n + 1 : ℕ+) : ℕ) = (n : ℕ) + 1 := rfl
        rw [hn_eq]
        have hpow_step : 2 ^ ((n : ℕ) + 1 + 2) = 2 * 2 ^ ((n : ℕ) + 2) := by
          rw [show (n : ℕ) + 1 + 2 = ((n : ℕ) + 2) + 1 by omega, Nat.pow_succ]
          ring
        omega

/-- Every position `p ∉ weightedPSet` with `3 ≤ totalWeight p` has a legal move into
`weightedPSet`. -/
theorem nonempty_weightedMove_inter_weightedPSet_of_three_le {p : ℕ × ℕ}
    (hw : 3 ≤ totalWeight p) (hp : p ∉ weightedPSet) :
    (weightedMove p ∩ weightedPSet).Nonempty := by
  rcases p with ⟨x, y⟩
  have hw' : 3 ≤ 2 * x + y := by simpa [totalWeight_eq] using hw
  obtain ⟨n, hlo, hhi⟩ := exists_pnat_dyadic_interval hw'
  have hpow_n : (n : ℕ) + 1 ≤ 2 ^ (n : ℕ) := add_one_le_two_pow (n : ℕ)
  have h4 : 4 ≤ 2 ^ ((n : ℕ) + 1) := two_pow_succ_ge_four n
  have hpow2 : 2 ^ ((n : ℕ) + 1) = 2 * 2 ^ (n : ℕ) := by
    rw [Nat.pow_succ]
    ring
  have hpow3 : 2 ^ ((n : ℕ) + 2) = 4 * 2 ^ (n : ℕ) := by
    rw [show (n : ℕ) + 2 = (n : ℕ) + 1 + 1 by omega, Nat.pow_succ, hpow2]
    ring
  by_cases hcase1 : 2 * x + y = 2 ^ ((n : ℕ) + 1) - 1
  · have hy_odd : y % 2 = 1 := by omega
    have hy_le : y ≤ 2 * (n : ℕ) := by
      by_contra hgt
      have hi1 : 1 ≤ (y + 1) / 2 - (n : ℕ) := by omega
      have hin : (y + 1) / 2 - (n : ℕ) ≤ 2 ^ (n : ℕ) - (n : ℕ) := by omega
      apply hp
      rw [mem_weightedPSet_iff]
      refine ⟨n, Or.inr (Or.inr ?_)⟩
      rw [mem_weightedP3_iff]
      refine ⟨(y + 1) / 2 - (n : ℕ), hi1, hin, ?_⟩
      ext <;> dsimp only <;> omega
    by_cases hy1 : y = 1
    · refine ⟨(2 ^ (n : ℕ) - 1, 0), ?_, ?_⟩
      · rw [mem_weightedMove_iff_le_and_weight]
        simp only [totalWeight_eq]
        omega
      · rw [mem_weightedPSet_iff]
        exact ⟨n, Or.inl (mem_weightedP1_iff.mpr rfl)⟩
    · have hk2 : 2 ≤ (y + 1) / 2 := by omega
      have hkn : (y + 1) / 2 ≤ (n : ℕ) := by omega
      have hn2 : 2 ≤ (n : ℕ) := by omega
      have h8 : 8 ≤ 2 ^ ((n : ℕ) + 1) := by
        calc
          8 = 2 ^ (2 + 1) := by norm_num
          _ ≤ 2 ^ ((n : ℕ) + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      let k := (y + 1) / 2
      refine ⟨(2 ^ (n : ℕ) - k, 2 * k - 3), ?_, ?_⟩
      · rw [mem_weightedMove_iff_le_and_weight]
        simp only [totalWeight_eq]
        omega
      · rw [mem_weightedPSet_iff]
        refine ⟨n, Or.inr (Or.inl ?_)⟩
        rw [mem_weightedP2_iff]
        refine ⟨k - 1, by omega, by omega, ?_⟩
        ext <;> dsimp only <;> omega
  · have hw_ge : 2 ^ ((n : ℕ) + 1) ≤ 2 * x + y := by omega
    by_cases hcase2 : 2 * (n : ℕ) + 1 ≤ y
    · let m := min x (2 ^ (n : ℕ) - (n : ℕ) - 1)
      have hm_le_x : m ≤ x := min_le_left _ _
      have hm_le_ub : m ≤ 2 ^ (n : ℕ) - (n : ℕ) - 1 := min_le_right _ _
      have hm_snd : 2 ^ ((n : ℕ) + 1) - 1 - 2 * m ≤ y := by
        rcases le_total x (2 ^ (n : ℕ) - (n : ℕ) - 1) with hle | hle
        · have hm_eq : m = x := min_eq_left hle
          rw [hm_eq]
          omega
        · have hm_eq : m = 2 ^ (n : ℕ) - (n : ℕ) - 1 := min_eq_right hle
          rw [hm_eq]
          omega
      refine ⟨(m, 2 ^ ((n : ℕ) + 1) - 1 - 2 * m), ?_, ?_⟩
      · rw [mem_weightedMove_iff_le_and_weight]
        simp only [totalWeight_eq]
        omega
      · rw [mem_weightedPSet_iff]
        refine ⟨n, Or.inr (Or.inr ?_)⟩
        rw [mem_weightedP3_iff]
        refine ⟨2 ^ (n : ℕ) - (n : ℕ) - m, by omega, by omega, ?_⟩
        ext <;> dsimp only <;> omega
    · have hy_le : y ≤ 2 * (n : ℕ) := by omega
      by_cases hcase4 : 2 ^ ((n : ℕ) + 2) - 3 ≤ 2 * x + y
      · have hnot_odd : 2 * x + y ≠ 2 ^ ((n : ℕ) + 2) - 3 := by
          intro hodd
          have hy_odd : y % 2 = 1 := by omega
          let k := (y + 1) / 2
          apply hp
          rw [mem_weightedPSet_iff]
          refine ⟨n + 1, Or.inr (Or.inl ?_)⟩
          rw [mem_weightedP2_iff]
          have hn_eq : ((n + 1 : ℕ+) : ℕ) = (n : ℕ) + 1 := rfl
          rw [hn_eq]
          refine ⟨k, by omega, by omega, ?_⟩
          ext <;> dsimp only <;> omega
        have heven : 2 * x + y = 2 ^ ((n : ℕ) + 2) - 2 := by omega
        have hy_ne0 : y ≠ 0 := by
          intro hy0
          apply hp
          rw [mem_weightedPSet_iff]
          refine ⟨n + 1, Or.inl ?_⟩
          rw [mem_weightedP1_iff]
          have hn_eq : ((n + 1 : ℕ+) : ℕ) = (n : ℕ) + 1 := rfl
          rw [hn_eq]
          ext <;> dsimp only <;> omega
        have hy_even : y % 2 = 0 := by omega
        let k := y / 2
        refine ⟨(x, y - 1), ?_, ?_⟩
        · rw [mem_weightedMove_iff_le_and_weight]
          simp only [totalWeight_eq]
          omega
        · rw [mem_weightedPSet_iff]
          refine ⟨n + 1, Or.inr (Or.inl ?_)⟩
          rw [mem_weightedP2_iff]
          have hn_eq : ((n + 1 : ℕ+) : ℕ) = (n : ℕ) + 1 := rfl
          rw [hn_eq]
          refine ⟨k, by omega, by omega, ?_⟩
          ext <;> dsimp only <;> omega
      · have hw_le4 : 2 * x + y ≤ 2 ^ ((n : ℕ) + 2) - 4 := by omega
        by_cases hcase3 : 2 ^ (n : ℕ) - 1 ≤ x
        · refine ⟨(2 ^ (n : ℕ) - 1, 0), ?_, ?_⟩
          · rw [mem_weightedMove_iff_le_and_weight]
            simp only [totalWeight_eq]
            omega
          · rw [mem_weightedPSet_iff]
            exact ⟨n, Or.inl (mem_weightedP1_iff.mpr rfl)⟩
        · have hx_lt : x < 2 ^ (n : ℕ) - 1 := by omega
          have hn2 : 2 ≤ (n : ℕ) := by
            by_contra hlt1
            have hn1 : (n : ℕ) = 1 := by omega
            rw [hn1] at hw_ge hx_lt hy_le
            omega
          have hx_lo : 2 ^ (n : ℕ) - (n : ℕ) ≤ x := by omega
          let i := 2 ^ (n : ℕ) - 1 - x
          refine ⟨(x, 2 * i - 1), ?_, ?_⟩
          · rw [mem_weightedMove_iff_le_and_weight]
            simp only [totalWeight_eq]
            omega
          · rw [mem_weightedPSet_iff]
            refine ⟨n, Or.inr (Or.inl ?_)⟩
            rw [mem_weightedP2_iff]
            refine ⟨i, by omega, by omega, ?_⟩
            ext <;> omega

/-- Every position outside `weightedPSet` other than `(0, 0)`, `(0, 1)`, and `(0, 2)` has a
legal move into `weightedPSet`. -/
theorem nonempty_weightedMove_inter_weightedPSet {p : ℕ × ℕ}
    (hp : p ∉ weightedPSet) (h00 : p ≠ (0, 0)) (h01 : p ≠ (0, 1)) (h02 : p ≠ (0, 2)) :
    (weightedMove p ∩ weightedPSet).Nonempty := by
  have hw : 3 ≤ totalWeight p := by
    by_contra hlt
    rcases p with ⟨x, y⟩
    simp only [totalWeight_eq] at hlt
    have hcases : (x = 0 ∧ y = 0) ∨ (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = 2) ∨ (x = 1 ∧ y = 0) := by
      omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h00 rfl
    · exact h01 rfl
    · exact h02 rfl
    · apply hp
      rw [mem_weightedPSet_iff]
      exact ⟨1, Or.inl (mem_weightedP1_iff.mpr rfl)⟩
  exact nonempty_weightedMove_inter_weightedPSet_of_three_le hw hp

end RepairedLemmaThreeTwo

section RepairedTheoremThreeOne

private lemma notMem_extendedPSet_of_mem_extendedPSet_of_weightedMove {p q : ℕ × ℕ}
    (hp : p ∈ insert (0, 0) (insert (0, 1) weightedPSet)) (hq_move : q ∈ weightedMove p) :
    q ∉ insert (0, 0) (insert (0, 1) weightedPSet) := by
  intro hq_mem
  rcases hp with rfl | rfl | hpP
  · rw [weightedMove_zero_zero] at hq_move
    exact hq_move
  · rw [weightedMove_zero_one] at hq_move
    exact hq_move
  · rcases hq_mem with rfl | rfl | hqP
    · have hw := totalWeight_ge_two_of_mem_weightedPSet hpP
      have hle := (mem_weightedMove_iff_le_and_weight.mp hq_move).2.2.2
      simp only [totalWeight_eq] at hw hle
      omega
    · have hw := totalWeight_ge_two_of_mem_weightedPSet hpP
      have hcoord := mem_weightedMove_iff_le_and_weight.mp hq_move
      simp only [totalWeight_eq] at hw hcoord
      have hp02 : p = (0, 2) := by
        ext <;> dsimp only <;> omega
      exact notMem_weightedPSet_zero_two (hp02 ▸ hpP)
    · exact (Set.disjoint_left.mp (disjoint_weightedMove_weightedPSet hpP) hq_move) hqP

/-- Exact characterization of P-positions in `weightedNimDigraph`: a position is a P-position if
and only if it lies in `insert (0, 0) (insert (0, 1) weightedPSet)`. -/
theorem isPPosition_weightedNimDigraph_iff (p : ℕ × ℕ) :
    weightedNimDigraph.IsPPosition weightedNimDigraph_wellFounded_flip p ↔
      p ∈ insert (0, 0) (insert (0, 1) weightedPSet) := by
  induction p using weightedNimDigraph_wellFounded_flip.induction with
  | h p ih =>
    rw [Digraph.isPPosition_iff]
    have hiff : (∀ q : ℕ × ℕ, weightedNimDigraph.Adj p q →
        ¬ weightedNimDigraph.IsPPosition weightedNimDigraph_wellFounded_flip q) ↔
        ∀ q ∈ weightedMove p, q ∉ insert (0, 0) (insert (0, 1) weightedPSet) := by
      refine ⟨fun h q hq ↦ (ih q hq).not.mp (h q hq), fun h q hq ↦ (ih q hq).not.mpr (h q hq)⟩
    rw [hiff]
    constructor
    · intro h
      by_contra hp_not
      simp only [Set.mem_insert_iff, not_or] at hp_not
      rcases hp_not with ⟨h00, h01, hpP⟩
      by_cases h02 : p = (0, 2)
      · subst h02
        exact h (0, 1) (by rw [weightedMove_zero_two]; exact Set.mem_singleton _)
          (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      · obtain ⟨r, hr_move, hrP⟩ := nonempty_weightedMove_inter_weightedPSet hpP h00 h01 h02
        exact h r hr_move (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hrP))
    · intro hp_mem q hq_move
      exact notMem_extendedPSet_of_mem_extendedPSet_of_weightedMove hp_mem hq_move

/-- Exact characterization of N-positions in `weightedNimDigraph`: a position is an N-position if
and only if it lies outside `insert (0, 0) (insert (0, 1) weightedPSet)`. -/
theorem isNPosition_weightedNimDigraph_iff (p : ℕ × ℕ) :
    weightedNimDigraph.IsNPosition weightedNimDigraph_wellFounded_flip p ↔
      p ∉ insert (0, 0) (insert (0, 1) weightedPSet) := by
  rw [Digraph.isNPosition_iff_not_isPPosition, isPPosition_weightedNimDigraph_iff]

/-- On positions of total weight at least `2`, `weightedNimDigraph.IsPPosition` coincides exactly
with membership in `weightedPSet`. -/
theorem isPPosition_weightedNimDigraph_iff_of_two_le_totalWeight {p : ℕ × ℕ}
    (hw : 2 ≤ totalWeight p) :
    weightedNimDigraph.IsPPosition weightedNimDigraph_wellFounded_flip p ↔ p ∈ weightedPSet := by
  rw [isPPosition_weightedNimDigraph_iff]
  simp only [Set.mem_insert_iff]
  constructor
  · rintro (rfl | rfl | hp)
    · simp only [totalWeight_eq] at hw
      omega
    · simp only [totalWeight_eq] at hw
      omega
    · exact hp
  · intro hp
    exact Or.inr (Or.inr hp)

end RepairedTheoremThreeOne

section ExampleChecks

private lemma example_step_witness {s t : ℕ × ℕ}
    (hs_not : s ∉ weightedPSet) (ht_mem : t ∈ weightedPSet)
    (ht_move : t ∈ weightedMove s) :
    weightedNimDigraph.Adj s t ∧ s ∉ weightedPSet ∧ t ∈ weightedPSet ∧
      weightedNimDigraph.IsNPosition weightedNimDigraph_wellFounded_flip s ∧
      weightedNimDigraph.IsPPosition weightedNimDigraph_wellFounded_flip t := by
  have ht_pos : weightedNimDigraph.IsPPosition weightedNimDigraph_wellFounded_flip t :=
    (isPPosition_weightedNimDigraph_iff t).mpr
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ht_mem))
  exact ⟨ht_move, hs_not, ht_mem, ⟨t, ht_move, ht_pos⟩, ht_pos⟩

/-- Representative legal moves and P/N status checks around level `n = 3` across all six transition
regions of the two-weight game: `(8, 0) → (7, 0)`, `(7, 1) → (7, 0)`, `(5, 4) → (5, 3)`,
`(4, 8) → (4, 7)`, `(3, 10) → (3, 9)`, and `(0, 16) → (0, 15)`. -/
theorem section_three_example_witnesses :
    (weightedNimDigraph.Adj (8, 0) (7, 0) ∧ (8, 0) ∉ weightedPSet ∧ (7, 0) ∈ weightedPSet ∧
      weightedNimDigraph.IsNPosition weightedNimDigraph_wellFounded_flip (8, 0) ∧
      weightedNimDigraph.IsPPosition weightedNimDigraph_wellFounded_flip (7, 0)) ∧
    (weightedNimDigraph.Adj (7, 1) (7, 0) ∧ (7, 1) ∉ weightedPSet ∧ (7, 0) ∈ weightedPSet ∧
      weightedNimDigraph.IsNPosition weightedNimDigraph_wellFounded_flip (7, 1) ∧
      weightedNimDigraph.IsPPosition weightedNimDigraph_wellFounded_flip (7, 0)) ∧
    (weightedNimDigraph.Adj (5, 4) (5, 3) ∧ (5, 4) ∉ weightedPSet ∧ (5, 3) ∈ weightedPSet ∧
      weightedNimDigraph.IsNPosition weightedNimDigraph_wellFounded_flip (5, 4) ∧
      weightedNimDigraph.IsPPosition weightedNimDigraph_wellFounded_flip (5, 3)) ∧
    (weightedNimDigraph.Adj (4, 8) (4, 7) ∧ (4, 8) ∉ weightedPSet ∧ (4, 7) ∈ weightedPSet ∧
      weightedNimDigraph.IsNPosition weightedNimDigraph_wellFounded_flip (4, 8) ∧
      weightedNimDigraph.IsPPosition weightedNimDigraph_wellFounded_flip (4, 7)) ∧
    (weightedNimDigraph.Adj (3, 10) (3, 9) ∧ (3, 10) ∉ weightedPSet ∧ (3, 9) ∈ weightedPSet ∧
      weightedNimDigraph.IsNPosition weightedNimDigraph_wellFounded_flip (3, 10) ∧
      weightedNimDigraph.IsPPosition weightedNimDigraph_wellFounded_flip (3, 9)) ∧
    (weightedNimDigraph.Adj (0, 16) (0, 15) ∧ (0, 16) ∉ weightedPSet ∧ (0, 15) ∈ weightedPSet ∧
      weightedNimDigraph.IsNPosition weightedNimDigraph_wellFounded_flip (0, 16) ∧
      weightedNimDigraph.IsPPosition weightedNimDigraph_wellFounded_flip (0, 15)) := by
  have h70 : (7, 0) ∈ weightedPSet := by
    rw [mem_weightedPSet_iff]
    exact ⟨3, Or.inl (mem_weightedP1_iff.mpr (by norm_num))⟩
  have h53 : (5, 3) ∈ weightedPSet := by
    rw [mem_weightedPSet_iff]
    refine ⟨3, Or.inr (Or.inl ?_)⟩
    rw [mem_weightedP2_iff]
    exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  have h47 : (4, 7) ∈ weightedPSet := by
    rw [mem_weightedPSet_iff]
    refine ⟨3, Or.inr (Or.inr ?_)⟩
    rw [mem_weightedP3_iff]
    exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  have h39 : (3, 9) ∈ weightedPSet := by
    rw [mem_weightedPSet_iff]
    refine ⟨3, Or.inr (Or.inr ?_)⟩
    rw [mem_weightedP3_iff]
    exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  have h015 : (0, 15) ∈ weightedPSet := by
    rw [mem_weightedPSet_iff]
    refine ⟨3, Or.inr (Or.inr ?_)⟩
    rw [mem_weightedP3_iff]
    exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  have h80_not : (8, 0) ∉ weightedPSet := by
    intro hp
    obtain ⟨n, h1 | h2 | h3⟩ := mem_weightedPSet_iff.mp hp
    · rw [mem_weightedP1_iff] at h1
      have hx : 8 = 2 ^ (n : ℕ) - 1 := congrArg Prod.fst h1
      have hpow : 2 ^ (n : ℕ) = 9 := by omega
      have hle : (n : ℕ) ≤ 3 ∨ 4 ≤ (n : ℕ) := by omega
      rcases hle with h | h
      · have : 2 ^ (n : ℕ) ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) h
        omega
      · have : 2 ^ 4 ≤ 2 ^ (n : ℕ) := Nat.pow_le_pow_right (by norm_num) h
        omega
    · obtain ⟨i, hi1, -, heq⟩ := mem_weightedP2_iff.mp h2
      have hy : 0 = 2 * i - 1 := congrArg Prod.snd heq
      omega
    · obtain ⟨i, hi1, -, heq⟩ := mem_weightedP3_iff.mp h3
      have hy : 0 = 2 * (n : ℕ) + 2 * i - 1 := congrArg Prod.snd heq
      omega
  have h71_not : (7, 1) ∉ weightedPSet := by
    intro hp
    obtain ⟨n, h1 | h2 | h3⟩ := mem_weightedPSet_iff.mp hp
    · rw [mem_weightedP1_iff] at h1
      have hy : 1 = 0 := congrArg Prod.snd h1
      omega
    · have hw := totalWeight_of_mem_weightedP2 h2
      simp only [totalWeight_eq] at hw
      have hle : (n : ℕ) + 1 ≤ 4 ∨ 5 ≤ (n : ℕ) + 1 := by omega
      rcases hle with h | h
      · have : 2 ^ ((n : ℕ) + 1) ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) h
        omega
      · have : 2 ^ 5 ≤ 2 ^ ((n : ℕ) + 1) := Nat.pow_le_pow_right (by norm_num) h
        omega
    · have hw := totalWeight_of_mem_weightedP3 h3
      simp only [totalWeight_eq] at hw
      have hpow16 : 2 ^ ((n : ℕ) + 1) = 16 := by omega
      have hn3 : (n : ℕ) = 3 := by
        by_contra hne
        have hlt : (n : ℕ) + 1 ≤ 3 ∨ 5 ≤ (n : ℕ) + 1 := by omega
        rcases hlt with h | h
        · have : 2 ^ ((n : ℕ) + 1) ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) h
          omega
        · have : 2 ^ 5 ≤ 2 ^ ((n : ℕ) + 1) := Nat.pow_le_pow_right (by norm_num) h
          omega
      have hf := fst_le_of_mem_weightedP3 h3
      rw [hn3] at hf
      dsimp only at hf
      omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact example_step_witness h80_not h70
      ((mem_weightedMove_iff_le_and_weight).mpr (by simp))
  · exact example_step_witness h71_not h70
      ((mem_weightedMove_iff_le_and_weight).mpr (by simp))
  · exact example_step_witness (notMem_weightedPSet_of_even_pos (by norm_num) (by norm_num)) h53
      ((mem_weightedMove_iff_le_and_weight).mpr (by simp))
  · exact example_step_witness (notMem_weightedPSet_of_even_pos (by norm_num) (by norm_num)) h47
      ((mem_weightedMove_iff_le_and_weight).mpr (by simp))
  · exact example_step_witness (notMem_weightedPSet_of_even_pos (by norm_num) (by norm_num)) h39
      ((mem_weightedMove_iff_le_and_weight).mpr (by simp))
  · exact example_step_witness (notMem_weightedPSet_of_even_pos (by norm_num) (by norm_num)) h015
      ((mem_weightedMove_iff_le_and_weight).mpr (by simp))

end ExampleChecks

end Papers.arxiv_2311_18523
