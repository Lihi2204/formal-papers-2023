module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shun-ichi Kimura, Takahiro Yamashita, "On
   variations of Yama Nim and Triangular Nim", arXiv:2310.06610,
   https://arxiv.org/abs/2310.06610v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_06610.Preliminaries

/-!
# Three-Heap Variations of Triangular Nim (Rulesets 1–4)

This module formalizes Section 6 (`3 heaps`, rulesets `(1)–(4)`,
`main.tex` lines 414–438) of *On variations of Yama Nim and
Triangular Nim* (`arXiv:2310.06610`), proved entirely under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_06610.swap12`, `Papers.arxiv_2310_06610.swap23`,
  `Papers.arxiv_2310_06610.swap12Equiv`, `Papers.arxiv_2310_06610.swap23Equiv`,
  `Papers.arxiv_2310_06610.sort3`, and `Papers.arxiv_2310_06610.symSet`: heap-permutation
  symmetries and canonical triple sorting `a ≤ b ≤ c` on `ℕ × ℕ × ℕ`.
- `Papers.arxiv_2310_06610.threeHeapRuleset1`, `Papers.arxiv_2310_06610.ruleset1PSetSorted`,
  and `Papers.arxiv_2310_06610.thm_ruleset1`: ruleset `(1)` (take `i ≥ 2` from one heap, return
  `1 ≤ j < i` to one other heap) and its P-positions.
- `Papers.arxiv_2310_06610.threeHeapRuleset2`, `Papers.arxiv_2310_06610.ruleset2PSetSorted`,
  and `Papers.arxiv_2310_06610.thm_ruleset2`: ruleset `(2)` (take `i ≥ 2` from one heap, return
  `j, k ≥ 1` with `j + k < i` to both other heaps) and its P-positions.
- `Papers.arxiv_2310_06610.threeHeapRuleset3`,
  `Papers.arxiv_2310_06610.ruleset3PSetPaperSorted`,
  `Papers.arxiv_2310_06610.not_thm_ruleset3_literal`,
  `Papers.arxiv_2310_06610.ruleset3PSetRepairedSorted`, and
  `Papers.arxiv_2310_06610.thm_ruleset3_repaired`: ruleset `(3)` (take `i ≥ 2` from one heap,
  return `j, k ≥ 0` with `1 ≤ j + k < i` to the other two heaps), disproof of the paper's literal
  formula at `(2, 2, 2)`, and sharp repair adding `(2, 2, 2)`.
- `Papers.arxiv_2310_06610.threeHeapRuleset4`, `Papers.arxiv_2310_06610.ruleset4PSetSorted`,
  and `Papers.arxiv_2310_06610.thm_ruleset4`: ruleset `(4)` (take `i, j ≥ 1` from two heaps,
  return `1 ≤ k < i + j` to the third heap) and its P-positions.

## Source correspondence

- `main.tex` Section 6 (`3 heaps`, lines 414–438):
  - Definition `(1)`: `threeHeapRuleset1`; P-position characterization (line 431):
    `ruleset1PSetSorted`, `thm_ruleset1`.
  - Definition `(2)`: `threeHeapRuleset2`; P-position characterization (line 433):
    `ruleset2PSetSorted`, `thm_ruleset2`.
  - Definition `(3)`: `threeHeapRuleset3`; literal P-position formula (line 435):
    `ruleset3PSetPaperSorted`, `not_thm_ruleset3_literal`; repaired characterization:
    `ruleset3PSetRepairedSorted`, `thm_ruleset3_repaired`.
  - Definition `(4)`: `threeHeapRuleset4`; P-position characterization (line 437):
    `ruleset4PSetSorted`, `thm_ruleset4`.

## Formalization Notes

- Section 6, ruleset `(3)` (`main.tex:435`): the stated P-position set
  `{(x, y, z) | z ≤ 1} ∪ {(1, 1, 2)} ∪ {(0, y, y) | y ≥ 0}` omits `(2, 2, 2)`. Every legal move
  from `(2, 2, 2)` takes `2` tokens from one heap and returns `1` token to another, yielding a
  permutation of `(0, 2, 3)`, which moves to `(1, 1, 2)` (or `(0, 2, 2)`), so `(2, 2, 2)` is a
  P-position (`threeHeapRuleset3_isPPosition_two_two_two`, `not_thm_ruleset3_literal`). Adjoining
  `(2, 2, 2)` yields the exact P-position set (`thm_ruleset3_repaired`).
-/

public section

namespace Papers.arxiv_2310_06610

open Function

section HeapSymmetry

/-- Swap the first two heap coordinates of a triple `(x, y, z)`. -/
def swap12 (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (t.2.1, t.1, t.2.2)

/-- Definitional unfolding of `swap12`. -/
lemma swap12_def : swap12 = fun t : ℕ × ℕ × ℕ ↦ (t.2.1, t.1, t.2.2) := by
  rfl

/-- Pointwise evaluation of `swap12`. -/
theorem swap12_apply (t : ℕ × ℕ × ℕ) : swap12 t = (t.2.1, t.1, t.2.2) := by
  rfl

/-- Pointwise evaluation of `swap12` on a triple. -/
@[simp]
theorem swap12_mk (x y z : ℕ) : swap12 (x, y, z) = (y, x, z) := by
  rfl

/-- `swap12` is an involution. -/
@[simp]
theorem swap12_swap12 (t : ℕ × ℕ × ℕ) : swap12 (swap12 t) = t := by
  rfl

/-- Swap the last two heap coordinates of a triple `(x, y, z)`. -/
def swap23 (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (t.1, t.2.2, t.2.1)

/-- Definitional unfolding of `swap23`. -/
lemma swap23_def : swap23 = fun t : ℕ × ℕ × ℕ ↦ (t.1, t.2.2, t.2.1) := by
  rfl

/-- Pointwise evaluation of `swap23`. -/
theorem swap23_apply (t : ℕ × ℕ × ℕ) : swap23 t = (t.1, t.2.2, t.2.1) := by
  rfl

/-- Pointwise evaluation of `swap23` on a triple. -/
@[simp]
theorem swap23_mk (x y z : ℕ) : swap23 (x, y, z) = (x, z, y) := by
  rfl

/-- `swap23` is an involution. -/
@[simp]
theorem swap23_swap23 (t : ℕ × ℕ × ℕ) : swap23 (swap23 t) = t := by
  rfl

/-- Equivalence swapping the first two coordinates of `ℕ × ℕ × ℕ`. -/
def swap12Equiv : (ℕ × ℕ × ℕ) ≃ (ℕ × ℕ × ℕ) where
  toFun := swap12
  invFun := swap12
  left_inv := swap12_swap12
  right_inv := swap12_swap12

/-- Definitional unfolding of `swap12Equiv`. -/
lemma swap12Equiv_def :
    swap12Equiv = ⟨swap12, swap12, swap12_swap12, swap12_swap12⟩ := by
  rfl

/-- Pointwise evaluation of `swap12Equiv`. -/
@[simp]
theorem swap12Equiv_apply (t : ℕ × ℕ × ℕ) : swap12Equiv t = swap12 t := by
  rfl

/-- Pointwise evaluation of `swap12Equiv.symm`. -/
@[simp]
theorem swap12Equiv_symm_apply (t : ℕ × ℕ × ℕ) : swap12Equiv.symm t = swap12 t := by
  rfl

/-- Equivalence swapping the last two coordinates of `ℕ × ℕ × ℕ`. -/
def swap23Equiv : (ℕ × ℕ × ℕ) ≃ (ℕ × ℕ × ℕ) where
  toFun := swap23
  invFun := swap23
  left_inv := swap23_swap23
  right_inv := swap23_swap23

/-- Definitional unfolding of `swap23Equiv`. -/
lemma swap23Equiv_def :
    swap23Equiv = ⟨swap23, swap23, swap23_swap23, swap23_swap23⟩ := by
  rfl

/-- Pointwise evaluation of `swap23Equiv`. -/
@[simp]
theorem swap23Equiv_apply (t : ℕ × ℕ × ℕ) : swap23Equiv t = swap23 t := by
  rfl

/-- Pointwise evaluation of `swap23Equiv.symm`. -/
@[simp]
theorem swap23Equiv_symm_apply (t : ℕ × ℕ × ℕ) : swap23Equiv.symm t = swap23 t := by
  rfl

/-- Sort a triple of natural numbers `(x, y, z)` into nondecreasing order `(a, b, c)` with
`a ≤ b ≤ c`. -/
def sort3 (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (min t.1 (min t.2.1 t.2.2),
    max (min t.1 t.2.1) (min (max t.1 t.2.1) t.2.2),
    max t.1 (max t.2.1 t.2.2))

/-- Definitional unfolding of `sort3`. -/
lemma sort3_def :
    sort3 = fun t : ℕ × ℕ × ℕ ↦
      (min t.1 (min t.2.1 t.2.2),
        max (min t.1 t.2.1) (min (max t.1 t.2.1) t.2.2),
        max t.1 (max t.2.1 t.2.2)) := by
  rfl

/-- Pointwise evaluation of `sort3`. -/
theorem sort3_apply (t : ℕ × ℕ × ℕ) :
    sort3 t =
      (min t.1 (min t.2.1 t.2.2),
        max (min t.1 t.2.1) (min (max t.1 t.2.1) t.2.2),
        max t.1 (max t.2.1 t.2.2)) := by
  rfl

/-- The components of `sort3 t` are nondecreasing. -/
theorem sort3_mono (t : ℕ × ℕ × ℕ) :
    (sort3 t).1 ≤ (sort3 t).2.1 ∧ (sort3 t).2.1 ≤ (sort3 t).2.2 := by
  rcases t with ⟨x, y, z⟩
  simp only [sort3_apply, min_def, max_def]
  split_ifs <;> omega

/-- `sort3` preserves the total sum of the three heaps. -/
theorem sort3_sum (t : ℕ × ℕ × ℕ) :
    (sort3 t).1 + (sort3 t).2.1 + (sort3 t).2.2 = t.1 + t.2.1 + t.2.2 := by
  rcases t with ⟨x, y, z⟩
  simp only [sort3_apply, min_def, max_def]
  split_ifs <;> omega

/-- `sort3 t = t` if and only if `t` is already nondecreasing. -/
theorem sort3_eq_self_iff {t : ℕ × ℕ × ℕ} :
    sort3 t = t ↔ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 := by
  rcases t with ⟨x, y, z⟩
  constructor
  · intro h
    have hm := sort3_mono (x, y, z)
    rw [h] at hm
    exact hm
  · rintro ⟨hxy, hyz⟩
    simp only [sort3_apply, min_def, max_def]
    split_ifs <;> ext <;> dsimp only at * <;> omega

/-- Sorting a nondecreasing triple leaves it unchanged. -/
theorem sort3_of_mono {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z) :
    sort3 (x, y, z) = (x, y, z) :=
  sort3_eq_self_iff.mpr ⟨hxy, hyz⟩

/-- `sort3` is invariant under `swap12`. -/
@[simp]
theorem sort3_swap12 (t : ℕ × ℕ × ℕ) : sort3 (swap12 t) = sort3 t := by
  rcases t with ⟨x, y, z⟩
  simp only [sort3_apply, swap12_mk, min_def, max_def]
  split_ifs <;> ext <;> dsimp only at * <;> omega

/-- `sort3` is invariant under `swap23`. -/
@[simp]
theorem sort3_swap23 (t : ℕ × ℕ × ℕ) : sort3 (swap23 t) = sort3 t := by
  rcases t with ⟨x, y, z⟩
  simp only [sort3_apply, swap23_mk, min_def, max_def]
  split_ifs <;> ext <;> dsimp only at * <;> omega

/-- `sort3` is idempotent. -/
@[simp]
theorem sort3_sort3 (t : ℕ × ℕ × ℕ) : sort3 (sort3 t) = sort3 t :=
  sort3_eq_self_iff.mpr (sort3_mono t)

private lemma sort3_of_xzy {x y z : ℕ} (hxz : x ≤ z) (hzy : z ≤ y) :
    sort3 (x, y, z) = (x, z, y) := by
  rw [← sort3_swap23, swap23_mk, sort3_of_mono hxz hzy]

private lemma sort3_of_yxz {x y z : ℕ} (hyx : y ≤ x) (hxz : x ≤ z) :
    sort3 (x, y, z) = (y, x, z) := by
  rw [← sort3_swap12, swap12_mk, sort3_of_mono hyx hxz]

private lemma sort3_of_yzx {x y z : ℕ} (hyz : y ≤ z) (hzx : z ≤ x) :
    sort3 (x, y, z) = (y, z, x) := by
  rw [← sort3_swap12, swap12_mk, ← sort3_swap23, swap23_mk, sort3_of_mono hyz hzx]

private lemma sort3_of_zxy {x y z : ℕ} (hzx : z ≤ x) (hxy : x ≤ y) :
    sort3 (x, y, z) = (z, x, y) := by
  rw [← sort3_swap23, swap23_mk, ← sort3_swap12, swap12_mk, sort3_of_mono hzx hxy]

private lemma sort3_of_zyx {x y z : ℕ} (hzy : z ≤ y) (hyx : y ≤ x) :
    sort3 (x, y, z) = (z, y, x) := by
  rw [← sort3_swap12, swap12_mk, ← sort3_swap23, swap23_mk, ← sort3_swap12, swap12_mk,
    sort3_of_mono hzy hyx]

private lemma triple_eq {a b c d e f : ℕ} (h1 : a = d) (h2 : b = e) (h3 : c = f) :
    (a, b, c) = (d, e, f) := by
  subst h1 h2 h3; rfl

/-- Permutation-invariant lift of a sorted set `S ⊆ ℕ × ℕ × ℕ` to all triples via `sort3`. -/
def symSet (S : Set (ℕ × ℕ × ℕ)) : Set (ℕ × ℕ × ℕ) :=
  {t | sort3 t ∈ S}

/-- Definitional unfolding of `symSet`. -/
lemma symSet_def (S : Set (ℕ × ℕ × ℕ)) : symSet S = {t | sort3 t ∈ S} := by
  rfl

/-- Membership characterization for `symSet`. -/
@[simp]
theorem mem_symSet_iff {S : Set (ℕ × ℕ × ℕ)} {t : ℕ × ℕ × ℕ} :
    t ∈ symSet S ↔ sort3 t ∈ S := by
  rfl

/-- `symSet S` is invariant under `swap12`. -/
theorem mem_symSet_swap12_iff {S : Set (ℕ × ℕ × ℕ)} {t : ℕ × ℕ × ℕ} :
    swap12 t ∈ symSet S ↔ t ∈ symSet S := by
  simp

/-- `symSet S` is invariant under `swap23`. -/
theorem mem_symSet_swap23_iff {S : Set (ℕ × ℕ × ℕ)} {t : ℕ × ℕ × ℕ} :
    swap23 t ∈ symSet S ↔ t ∈ symSet S := by
  simp

/-- On a sorted triple `(x, y, z)`, `symSet S` coincides with `S`. -/
theorem mem_symSet_of_mono {S : Set (ℕ × ℕ × ℕ)} {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z) :
    (x, y, z) ∈ symSet S ↔ (x, y, z) ∈ S := by
  rw [mem_symSet_iff, sort3_of_mono hxy hyz]

private def sort23 (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  if t.2.1 ≤ t.2.2 then t else swap23 t

private def sort12 (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  if t.1 ≤ t.2.1 then t else swap12 t

private lemma sort3_eq_network (t : ℕ × ℕ × ℕ) :
    sort3 t = sort23 (sort12 (sort23 t)) := by
  rcases t with ⟨x, y, z⟩
  simp only [sort3_apply, sort23, sort12, swap23_apply, swap12_apply, min_def, max_def]
  split_ifs <;> ext <;> dsimp only at * <;> omega

private lemma forall_of_swap_invariant {P : ℕ × ℕ × ℕ → Prop}
    (h12 : ∀ t : ℕ × ℕ × ℕ, P (swap12 t) → P t)
    (h23 : ∀ t : ℕ × ℕ × ℕ, P (swap23 t) → P t)
    (hsorted : ∀ {x y z : ℕ}, x ≤ y → y ≤ z → P (x, y, z))
    (t : ℕ × ℕ × ℕ) : P t := by
  have hsort23 : ∀ u : ℕ × ℕ × ℕ, P (sort23 u) → P u := fun u hu ↦ by
    dsimp [sort23] at hu
    split_ifs at hu
    · exact hu
    · exact h23 u hu
  have hsort12 : ∀ u : ℕ × ℕ × ℕ, P (sort12 u) → P u := fun u hu ↦ by
    dsimp [sort12] at hu
    split_ifs at hu
    · exact hu
    · exact h12 u hu
  have hm := sort3_mono t
  have hs := hsorted hm.1 hm.2
  rw [sort3_eq_network] at hs
  exact hsort23 t (hsort12 _ (hsort23 _ hs))

private lemma isOutLocallyFinite_of_sum_lt {G : Digraph (ℕ × ℕ × ℕ)}
    (hdec : ∀ {p q : ℕ × ℕ × ℕ}, G.Adj p q → q.1 + q.2.1 + q.2.2 < p.1 + p.2.1 + p.2.2) :
    G.IsOutLocallyFinite := by
  rw [Digraph.isOutLocallyFinite_iff]
  intro p
  let N := p.1 + p.2.1 + p.2.2
  refine ((Set.finite_le_nat N).prod
    ((Set.finite_le_nat N).prod (Set.finite_le_nat N))).subset fun q hq ↦ ?_
  have hlt := hdec (Digraph.mem_outNeighborSet_iff.mp hq)
  change q.1 ≤ N ∧ q.2.1 ≤ N ∧ q.2.2 ≤ N
  exact ⟨by omega, by omega, by omega⟩

private lemma isPPosition_symSet_of_sorted {G : Digraph (ℕ × ℕ × ℕ)}
    (hwf : WellFounded (flip G.Adj))
    (h12 : ∀ {p q : ℕ × ℕ × ℕ}, G.Adj p q → G.Adj (swap12 p) (swap12 q))
    (h23 : ∀ {p q : ℕ × ℕ × ℕ}, G.Adj p q → G.Adj (swap23 p) (swap23 q))
    (S : Set (ℕ × ℕ × ℕ))
    (hstab : ∀ {x y z : ℕ}, x ≤ y → y ≤ z → (x, y, z) ∈ S →
      ∀ q : ℕ × ℕ × ℕ, G.Adj (x, y, z) q → sort3 q ∉ S)
    (hdom : ∀ {x y z : ℕ}, x ≤ y → y ≤ z → (x, y, z) ∉ S →
      ∃ q : ℕ × ℕ × ℕ, G.Adj (x, y, z) q ∧ sort3 q ∈ S) :
    ∀ t : ℕ × ℕ × ℕ, G.IsPPosition hwf t ↔ sort3 t ∈ S := by
  refine Digraph.isPPosition_iff_of_kernel hwf (K := fun t ↦ sort3 t ∈ S) ?_ ?_
  · intro p q hp hadj
    refine (forall_of_swap_invariant (P := fun t ↦ sort3 t ∈ S → ∀ q, G.Adj t q → sort3 q ∉ S)
      (fun t ht hp' r htr ↦ ?_) (fun t ht hp' r htr ↦ ?_)
      (fun {x y z} hxy hyz hx r hxr ↦ hstab hxy hyz (by rwa [sort3_of_mono hxy hyz] at hx) r hxr)
      p) hp q hadj
    · simpa only [sort3_swap12] using ht (by simpa using hp') (swap12 r) (h12 htr)
    · simpa only [sort3_swap23] using ht (by simpa using hp') (swap23 r) (h23 htr)
  · intro p hp
    refine (forall_of_swap_invariant (P := fun t ↦ sort3 t ∉ S → ∃ q, G.Adj t q ∧ sort3 q ∈ S)
      (fun t ht hp' ↦ ?_) (fun t ht hp' ↦ ?_)
      (fun {x y z} hxy hyz hx ↦ hdom hxy hyz (by rwa [sort3_of_mono hxy hyz] at hx))
      p) hp
    · obtain ⟨q, hq, hqS⟩ := ht (by simpa using hp')
      exact ⟨swap12 q, swap12_swap12 t ▸ swap12_swap12 q ▸ h12 hq, by simpa using hqS⟩
    · obtain ⟨q, hq, hqS⟩ := ht (by simpa using hp')
      exact ⟨swap23 q, swap23_swap23 t ▸ swap23_swap23 q ▸ h23 hq, by simpa using hqS⟩

end HeapSymmetry

/-! ### Ruleset (1): Take `i ≥ 2` from one heap, return `1 ≤ j < i` to another heap -/

section Ruleset1

/-- Game digraph of three-heap **Ruleset (1)**: from `(x, y, z)`, take `i ≥ 2` tokens from one
heap and return `1 ≤ j < i` tokens to another heap. -/
def threeHeapRuleset1 : Digraph (ℕ × ℕ × ℕ) where
  Adj p q :=
    (∃ i j : ℕ, 2 ≤ i ∧ i ≤ p.1 ∧ 1 ≤ j ∧ j < i ∧ q = (p.1 - i, p.2.1 + j, p.2.2)) ∨
    (∃ i j : ℕ, 2 ≤ i ∧ i ≤ p.1 ∧ 1 ≤ j ∧ j < i ∧ q = (p.1 - i, p.2.1, p.2.2 + j)) ∨
    (∃ i j : ℕ, 2 ≤ i ∧ i ≤ p.2.1 ∧ 1 ≤ j ∧ j < i ∧ q = (p.1 + j, p.2.1 - i, p.2.2)) ∨
    (∃ i j : ℕ, 2 ≤ i ∧ i ≤ p.2.1 ∧ 1 ≤ j ∧ j < i ∧ q = (p.1, p.2.1 - i, p.2.2 + j)) ∨
    (∃ i j : ℕ, 2 ≤ i ∧ i ≤ p.2.2 ∧ 1 ≤ j ∧ j < i ∧ q = (p.1 + j, p.2.1, p.2.2 - i)) ∨
    (∃ i j : ℕ, 2 ≤ i ∧ i ≤ p.2.2 ∧ 1 ≤ j ∧ j < i ∧ q = (p.1, p.2.1 + j, p.2.2 - i))

/-- Definitional unfolding of `threeHeapRuleset1`. -/
lemma threeHeapRuleset1_def :
    threeHeapRuleset1 =
      ⟨fun p q ↦
        (∃ i j : ℕ, 2 ≤ i ∧ i ≤ p.1 ∧ 1 ≤ j ∧ j < i ∧ q = (p.1 - i, p.2.1 + j, p.2.2)) ∨
        (∃ i j : ℕ, 2 ≤ i ∧ i ≤ p.1 ∧ 1 ≤ j ∧ j < i ∧ q = (p.1 - i, p.2.1, p.2.2 + j)) ∨
        (∃ i j : ℕ, 2 ≤ i ∧ i ≤ p.2.1 ∧ 1 ≤ j ∧ j < i ∧ q = (p.1 + j, p.2.1 - i, p.2.2)) ∨
        (∃ i j : ℕ, 2 ≤ i ∧ i ≤ p.2.1 ∧ 1 ≤ j ∧ j < i ∧ q = (p.1, p.2.1 - i, p.2.2 + j)) ∨
        (∃ i j : ℕ, 2 ≤ i ∧ i ≤ p.2.2 ∧ 1 ≤ j ∧ j < i ∧ q = (p.1 + j, p.2.1, p.2.2 - i)) ∨
        (∃ i j : ℕ, 2 ≤ i ∧ i ≤ p.2.2 ∧ 1 ≤ j ∧ j < i ∧ q = (p.1, p.2.1 + j, p.2.2 - i))⟩ := by
  rfl

/-- Adjacency characterization for `threeHeapRuleset1`. -/
@[simp]
theorem threeHeapRuleset1_adj_iff {p q : ℕ × ℕ × ℕ} :
    threeHeapRuleset1.Adj p q ↔
      (∃ i j : ℕ, 2 ≤ i ∧ i ≤ p.1 ∧ 1 ≤ j ∧ j < i ∧ q = (p.1 - i, p.2.1 + j, p.2.2)) ∨
      (∃ i j : ℕ, 2 ≤ i ∧ i ≤ p.1 ∧ 1 ≤ j ∧ j < i ∧ q = (p.1 - i, p.2.1, p.2.2 + j)) ∨
      (∃ i j : ℕ, 2 ≤ i ∧ i ≤ p.2.1 ∧ 1 ≤ j ∧ j < i ∧ q = (p.1 + j, p.2.1 - i, p.2.2)) ∨
      (∃ i j : ℕ, 2 ≤ i ∧ i ≤ p.2.1 ∧ 1 ≤ j ∧ j < i ∧ q = (p.1, p.2.1 - i, p.2.2 + j)) ∨
      (∃ i j : ℕ, 2 ≤ i ∧ i ≤ p.2.2 ∧ 1 ≤ j ∧ j < i ∧ q = (p.1 + j, p.2.1, p.2.2 - i)) ∨
      (∃ i j : ℕ, 2 ≤ i ∧ i ≤ p.2.2 ∧ 1 ≤ j ∧ j < i ∧ q = (p.1, p.2.1 + j, p.2.2 - i)) := by
  rfl

/-- `threeHeapRuleset1` adjacency is preserved by `swap12`. -/
theorem threeHeapRuleset1_adj_swap12 {p q : ℕ × ℕ × ℕ} (h : threeHeapRuleset1.Adj p q) :
    threeHeapRuleset1.Adj (swap12 p) (swap12 q) := by
  rcases threeHeapRuleset1_adj_iff.mp h with
    ⟨i, j, hi2, hip, hj1, hji, rfl⟩ | ⟨i, j, hi2, hip, hj1, hji, rfl⟩ |
    ⟨i, j, hi2, hip, hj1, hji, rfl⟩ | ⟨i, j, hi2, hip, hj1, hji, rfl⟩ |
    ⟨i, j, hi2, hip, hj1, hji, rfl⟩ | ⟨i, j, hi2, hip, hj1, hji, rfl⟩
  · exact threeHeapRuleset1_adj_iff.mpr (.inr (.inr (.inl ⟨i, j, hi2, hip, hj1, hji, rfl⟩)))
  · exact threeHeapRuleset1_adj_iff.mpr
      (.inr (.inr (.inr (.inl ⟨i, j, hi2, hip, hj1, hji, rfl⟩))))
  · exact threeHeapRuleset1_adj_iff.mpr (.inl ⟨i, j, hi2, hip, hj1, hji, rfl⟩)
  · exact threeHeapRuleset1_adj_iff.mpr (.inr (.inl ⟨i, j, hi2, hip, hj1, hji, rfl⟩))
  · exact threeHeapRuleset1_adj_iff.mpr
      (.inr (.inr (.inr (.inr (.inr ⟨i, j, hi2, hip, hj1, hji, rfl⟩)))))
  · exact threeHeapRuleset1_adj_iff.mpr
      (.inr (.inr (.inr (.inr (.inl ⟨i, j, hi2, hip, hj1, hji, rfl⟩)))))

/-- `threeHeapRuleset1` adjacency is preserved by `swap23`. -/
theorem threeHeapRuleset1_adj_swap23 {p q : ℕ × ℕ × ℕ} (h : threeHeapRuleset1.Adj p q) :
    threeHeapRuleset1.Adj (swap23 p) (swap23 q) := by
  rcases threeHeapRuleset1_adj_iff.mp h with
    ⟨i, j, hi2, hip, hj1, hji, rfl⟩ | ⟨i, j, hi2, hip, hj1, hji, rfl⟩ |
    ⟨i, j, hi2, hip, hj1, hji, rfl⟩ | ⟨i, j, hi2, hip, hj1, hji, rfl⟩ |
    ⟨i, j, hi2, hip, hj1, hji, rfl⟩ | ⟨i, j, hi2, hip, hj1, hji, rfl⟩
  · exact threeHeapRuleset1_adj_iff.mpr (.inr (.inl ⟨i, j, hi2, hip, hj1, hji, rfl⟩))
  · exact threeHeapRuleset1_adj_iff.mpr (.inl ⟨i, j, hi2, hip, hj1, hji, rfl⟩)
  · exact threeHeapRuleset1_adj_iff.mpr
      (.inr (.inr (.inr (.inr (.inl ⟨i, j, hi2, hip, hj1, hji, rfl⟩)))))
  · exact threeHeapRuleset1_adj_iff.mpr
      (.inr (.inr (.inr (.inr (.inr ⟨i, j, hi2, hip, hj1, hji, rfl⟩)))))
  · exact threeHeapRuleset1_adj_iff.mpr (.inr (.inr (.inl ⟨i, j, hi2, hip, hj1, hji, rfl⟩)))
  · exact threeHeapRuleset1_adj_iff.mpr
      (.inr (.inr (.inr (.inl ⟨i, j, hi2, hip, hj1, hji, rfl⟩))))

/-- Transposition of heaps `1` and `2` as a digraph automorphism of `threeHeapRuleset1`. -/
def threeHeapRuleset1_swap12Iso : threeHeapRuleset1.Iso threeHeapRuleset1 where
  toEquiv := swap12Equiv
  map_rel_iff' {p q} :=
    ⟨fun h ↦ swap12_swap12 p ▸ swap12_swap12 q ▸ threeHeapRuleset1_adj_swap12 h,
      threeHeapRuleset1_adj_swap12⟩

/-- Pointwise evaluation of `threeHeapRuleset1_swap12Iso`. -/
@[simp]
theorem threeHeapRuleset1_swap12Iso_apply (t : ℕ × ℕ × ℕ) :
    threeHeapRuleset1_swap12Iso t = swap12 t := by
  rfl

/-- Pointwise evaluation of `threeHeapRuleset1_swap12Iso.symm`. -/
@[simp]
theorem threeHeapRuleset1_swap12Iso_symm_apply (t : ℕ × ℕ × ℕ) :
    threeHeapRuleset1_swap12Iso.symm t = swap12 t := by
  rfl

/-- Transposition of heaps `2` and `3` as a digraph automorphism of `threeHeapRuleset1`. -/
def threeHeapRuleset1_swap23Iso : threeHeapRuleset1.Iso threeHeapRuleset1 where
  toEquiv := swap23Equiv
  map_rel_iff' {p q} :=
    ⟨fun h ↦ swap23_swap23 p ▸ swap23_swap23 q ▸ threeHeapRuleset1_adj_swap23 h,
      threeHeapRuleset1_adj_swap23⟩

/-- Pointwise evaluation of `threeHeapRuleset1_swap23Iso`. -/
@[simp]
theorem threeHeapRuleset1_swap23Iso_apply (t : ℕ × ℕ × ℕ) :
    threeHeapRuleset1_swap23Iso t = swap23 t := by
  rfl

/-- Pointwise evaluation of `threeHeapRuleset1_swap23Iso.symm`. -/
@[simp]
theorem threeHeapRuleset1_swap23Iso_symm_apply (t : ℕ × ℕ × ℕ) :
    threeHeapRuleset1_swap23Iso.symm t = swap23 t := by
  rfl

/-- Every move in `threeHeapRuleset1` strictly decreases the total token count. -/
theorem sum_lt_sum_of_threeHeapRuleset1_adj {p q : ℕ × ℕ × ℕ} (h : threeHeapRuleset1.Adj p q) :
    q.1 + q.2.1 + q.2.2 < p.1 + p.2.1 + p.2.2 := by
  rcases threeHeapRuleset1_adj_iff.mp h with
    ⟨i, j, _, _, _, _, rfl⟩ | ⟨i, j, _, _, _, _, rfl⟩ |
    ⟨i, j, _, _, _, _, rfl⟩ | ⟨i, j, _, _, _, _, rfl⟩ |
    ⟨i, j, _, _, _, _, rfl⟩ | ⟨i, j, _, _, _, _, rfl⟩ <;> dsimp only <;> omega

/-- The reverse move relation of `threeHeapRuleset1` is well-founded. -/
theorem threeHeapRuleset1_wellFounded_flip : WellFounded (flip threeHeapRuleset1.Adj) :=
  Digraph.wellFounded_flip_of_measure (f := fun t : ℕ × ℕ × ℕ ↦ t.1 + t.2.1 + t.2.2)
    sum_lt_sum_of_threeHeapRuleset1_adj

/-- `threeHeapRuleset1` is out-locally finite. -/
theorem threeHeapRuleset1_isOutLocallyFinite : threeHeapRuleset1.IsOutLocallyFinite :=
  isOutLocallyFinite_of_sum_lt sum_lt_sum_of_threeHeapRuleset1_adj

/-- Sorted normal-play P-positions of `threeHeapRuleset1`:
`{(0, 0, 1)} ∪ {(0, a, a) | a ≥ 0} ∪ {(a, a, a) | a ≥ 0} ∪ {(a, a, 2 * a) | a ≥ 0}`. -/
def ruleset1PSetSorted : Set (ℕ × ℕ × ℕ) :=
  {p | p = (0, 0, 1) ∨ (p.1 = 0 ∧ p.2.1 = p.2.2) ∨
    (p.1 = p.2.1 ∧ p.2.1 = p.2.2) ∨ (p.1 = p.2.1 ∧ p.2.2 = 2 * p.1)}

/-- Definitional unfolding of `ruleset1PSetSorted`. -/
lemma ruleset1PSetSorted_def :
    ruleset1PSetSorted =
      {p | p = (0, 0, 1) ∨ (p.1 = 0 ∧ p.2.1 = p.2.2) ∨
        (p.1 = p.2.1 ∧ p.2.1 = p.2.2) ∨ (p.1 = p.2.1 ∧ p.2.2 = 2 * p.1)} := by
  rfl

/-- Membership characterization for `ruleset1PSetSorted`. -/
@[simp]
theorem mem_ruleset1PSetSorted_iff {p : ℕ × ℕ × ℕ} :
    p ∈ ruleset1PSetSorted ↔
      p = (0, 0, 1) ∨ (p.1 = 0 ∧ p.2.1 = p.2.2) ∨
        (p.1 = p.2.1 ∧ p.2.1 = p.2.2) ∨ (p.1 = p.2.1 ∧ p.2.2 = 2 * p.1) := by
  rfl

private lemma ruleset1_notMem_of_sum_lt {a j i : ℕ} (hi2 : 2 ≤ i) (hia : i ≤ a) (hj1 : 1 ≤ j)
    (hji : j < i) : sort3 (j, a - i, a) ∉ ruleset1PSetSorted := by
  intro hmem
  rw [mem_ruleset1PSetSorted_iff] at hmem
  by_cases hle : j ≤ a - i
  · rw [sort3_of_mono hle (by omega)] at hmem
    simp only [Prod.mk.injEq] at hmem; omega
  · rw [sort3_of_yxz (by omega) (by omega)] at hmem
    simp only [Prod.mk.injEq] at hmem; omega

private lemma ruleset1_notMem_from_double {a j i : ℕ} (ha : 1 ≤ a) (hia : i ≤ 2 * a)
    (hj1 : 1 ≤ j) (hji : j < i) : sort3 (a, a + j, 2 * a - i) ∉ ruleset1PSetSorted := by
  intro hmem
  rw [mem_ruleset1PSetSorted_iff] at hmem
  rcases le_or_gt (2 * a - i) a with h1 | h1
  · rw [sort3_of_zxy h1 (by omega)] at hmem
    simp only [Prod.mk.injEq] at hmem; omega
  · rcases le_or_gt (2 * a - i) (a + j) with h2 | h2
    · rw [sort3_of_xzy (by omega) h2] at hmem
      simp only [Prod.mk.injEq] at hmem; omega
    · rw [sort3_of_mono (by omega) (by omega)] at hmem
      simp only [Prod.mk.injEq] at hmem; omega

private lemma ruleset1_stable {x y z : ℕ} (_ : x ≤ y) (_ : y ≤ z)
    (hx : (x, y, z) ∈ ruleset1PSetSorted) (q : ℕ × ℕ × ℕ)
    (hadj : threeHeapRuleset1.Adj (x, y, z) q) : sort3 q ∉ ruleset1PSetSorted := by
  rcases mem_ruleset1PSetSorted_iff.mp hx with h001 | ⟨hx0, hyz⟩ | ⟨hxy, hyz⟩ | ⟨hxy, hz⟩
  · simp only [Prod.mk.injEq] at h001; rcases h001 with ⟨rfl, rfl, rfl⟩
    rcases threeHeapRuleset1_adj_iff.mp hadj with
      ⟨_, _, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _, _⟩ <;>
      dsimp only at * <;> omega
  · dsimp only at hx0 hyz; subst hx0 hyz
    rcases threeHeapRuleset1_adj_iff.mp hadj with
      ⟨i, j, hi2, hip, hj1, hji, rfl⟩ | ⟨i, j, hi2, hip, hj1, hji, rfl⟩ |
      ⟨i, j, hi2, hip, hj1, hji, rfl⟩ | ⟨i, j, hi2, hip, hj1, hji, rfl⟩ |
      ⟨i, j, hi2, hip, hj1, hji, rfl⟩ | ⟨i, j, hi2, hip, hj1, hji, rfl⟩ <;> dsimp only at *
    · omega
    · omega
    · simpa only [Nat.zero_add] using ruleset1_notMem_of_sum_lt hi2 hip hj1 hji
    · rw [sort3_of_mono (by omega) (by omega)]
      simp only [mem_ruleset1PSetSorted_iff, Prod.mk.injEq]; omega
    · rw [← sort3_swap23, swap23_mk]
      simpa only [Nat.zero_add] using ruleset1_notMem_of_sum_lt hi2 hip hj1 hji
    · rw [← sort3_swap23, swap23_mk, sort3_of_mono (by omega) (by omega)]
      simp only [mem_ruleset1PSetSorted_iff, Prod.mk.injEq]; omega
  · dsimp only at hxy hyz; subst hxy hyz
    rcases threeHeapRuleset1_adj_iff.mp hadj with
      ⟨i, j, hi2, hip, hj1, hji, rfl⟩ | ⟨i, j, hi2, hip, hj1, hji, rfl⟩ |
      ⟨i, j, hi2, hip, hj1, hji, rfl⟩ | ⟨i, j, hi2, hip, hj1, hji, rfl⟩ |
      ⟨i, j, hi2, hip, hj1, hji, rfl⟩ | ⟨i, j, hi2, hip, hj1, hji, rfl⟩ <;> dsimp only at *
    · rw [sort3_of_xzy (by omega) (by omega)]
      simp only [mem_ruleset1PSetSorted_iff, Prod.mk.injEq]; omega
    · rw [sort3_of_mono (by omega) (by omega)]
      simp only [mem_ruleset1PSetSorted_iff, Prod.mk.injEq]; omega
    · rw [sort3_of_yzx (by omega) (by omega)]
      simp only [mem_ruleset1PSetSorted_iff, Prod.mk.injEq]; omega
    · rw [sort3_of_yxz (by omega) (by omega)]
      simp only [mem_ruleset1PSetSorted_iff, Prod.mk.injEq]; omega
    · rw [sort3_of_zyx (by omega) (by omega)]
      simp only [mem_ruleset1PSetSorted_iff, Prod.mk.injEq]; omega
    · rw [sort3_of_zxy (by omega) (by omega)]
      simp only [mem_ruleset1PSetSorted_iff, Prod.mk.injEq]; omega
  · dsimp only at hxy hz; subst hxy hz
    have ha : 1 ≤ x := by
      by_contra h0
      have hx0 : x = 0 := by omega
      subst hx0
      rcases threeHeapRuleset1_adj_iff.mp hadj with
        ⟨_, _, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _, _⟩ |
        ⟨_, _, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _, _⟩ <;>
        dsimp only at * <;> omega
    rcases threeHeapRuleset1_adj_iff.mp hadj with
      ⟨i, j, hi2, hip, hj1, hji, rfl⟩ | ⟨i, j, hi2, hip, hj1, hji, rfl⟩ |
      ⟨i, j, hi2, hip, hj1, hji, rfl⟩ | ⟨i, j, hi2, hip, hj1, hji, rfl⟩ |
      ⟨i, j, hi2, hip, hj1, hji, rfl⟩ | ⟨i, j, hi2, hip, hj1, hji, rfl⟩ <;> dsimp only at *
    · rw [sort3_of_mono (by omega) (by omega)]
      simp only [mem_ruleset1PSetSorted_iff, Prod.mk.injEq]; omega
    · rw [sort3_of_mono (by omega) (by omega)]
      simp only [mem_ruleset1PSetSorted_iff, Prod.mk.injEq]; omega
    · rw [sort3_of_yxz (by omega) (by omega)]
      simp only [mem_ruleset1PSetSorted_iff, Prod.mk.injEq]; omega
    · rw [sort3_of_yxz (by omega) (by omega)]
      simp only [mem_ruleset1PSetSorted_iff, Prod.mk.injEq]; omega
    · rw [← sort3_swap12, swap12_mk]
      exact ruleset1_notMem_from_double ha hip hj1 hji
    · exact ruleset1_notMem_from_double ha hip hj1 hji

private lemma ruleset1_dom {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (hnot : (x, y, z) ∉ ruleset1PSetSorted) :
    ∃ q : ℕ × ℕ × ℕ, threeHeapRuleset1.Adj (x, y, z) q ∧ sort3 q ∈ ruleset1PSetSorted := by
  by_cases h00 : x = 0 ∧ y = 0
  · obtain ⟨rfl, rfl⟩ := h00
    have hz2 : 2 ≤ z := by
      by_contra h
      rcases (by omega : z = 0 ∨ z = 1) with rfl | rfl <;> exact hnot (by simp)
    refine ⟨(1, 0, 0), threeHeapRuleset1_adj_iff.mpr (.inr (.inr (.inr (.inr
      (.inl ⟨z, 1, hz2, le_rfl, le_rfl, by omega,
        by dsimp only; refine triple_eq ?_ ?_ ?_ <;> omega⟩))))), ?_⟩
    rw [sort3_of_zyx (by omega) (by omega)]; simp
  · by_cases hlt : x < y
    · have hz2 : 2 ≤ z := by
        by_contra h
        have hy1 : y = 1 := by omega
        have hx0 : x = 0 := by omega
        have hz1 : z = 1 := by omega
        subst hx0 hy1 hz1
        exact hnot (by simp)
      have hyz_lt : x = 0 → y < z := fun hx0 ↦ by
        by_contra h
        have heq : y = z := by omega
        subst hx0 heq
        exact hnot (by simp)
      refine ⟨(y, y, 0), threeHeapRuleset1_adj_iff.mpr (.inr (.inr (.inr (.inr
        (.inl ⟨z, y - x, hz2, le_rfl, by omega, by by_cases hx0 : x = 0 <;>
          [exact (hyz_lt hx0 |> fun h ↦ by omega); omega],
          by dsimp only; refine triple_eq ?_ ?_ ?_ <;> omega⟩))))), ?_⟩
      rw [sort3_of_zxy (by omega) (by omega)]; simp
    · have heq : x = y := by omega
      subst heq
      have hx1 : 1 ≤ x := by omega
      have hyz' : x < z := by
        by_contra h
        have hzx : z = x := by omega
        subst hzx
        exact hnot (by simp)
      rcases lt_or_gt_of_ne (show z ≠ 2 * x from fun h ↦ hnot (by simp [h])) with hlt2 | hgt2
      · refine ⟨(0, z, z), threeHeapRuleset1_adj_iff.mpr
          (.inl ⟨x, z - x, by omega, le_rfl, by omega, by omega,
            by dsimp only; refine triple_eq ?_ ?_ ?_ <;> omega⟩), ?_⟩
        rw [sort3_of_mono (by omega) (by omega)]; simp
      · refine ⟨(2 * x, x, x), threeHeapRuleset1_adj_iff.mpr (.inr (.inr (.inr (.inr
          (.inl ⟨z - x, x, by omega, by dsimp only; omega, hx1, by omega,
            by dsimp only; refine triple_eq ?_ ?_ ?_ <;> omega⟩))))), ?_⟩
        rw [sort3_of_zyx (by omega) (by omega)]; simp

/-- Characterization of normal-play P-positions of `threeHeapRuleset1`. -/
theorem thm_ruleset1 (t : ℕ × ℕ × ℕ) :
    threeHeapRuleset1.IsPPosition threeHeapRuleset1_wellFounded_flip t ↔
      sort3 t ∈ ruleset1PSetSorted :=
  isPPosition_symSet_of_sorted threeHeapRuleset1_wellFounded_flip
    threeHeapRuleset1_adj_swap12 threeHeapRuleset1_adj_swap23
    ruleset1PSetSorted ruleset1_stable ruleset1_dom t

end Ruleset1

/-! ### Ruleset (2): Take `i ≥ 2` from one heap, return `j, k ≥ 1` to both other heaps -/

section Ruleset2

/-- Game digraph of three-heap **Ruleset (2)**: from `(x, y, z)`, take `i ≥ 2` tokens from one
heap and return `j ≥ 1` and `k ≥ 1` tokens to the other two heaps with `j + k < i`. -/
def threeHeapRuleset2 : Digraph (ℕ × ℕ × ℕ) where
  Adj p q :=
    (∃ i j k : ℕ, 2 ≤ i ∧ i ≤ p.1 ∧ 1 ≤ j ∧ 1 ≤ k ∧ j + k < i ∧
      q = (p.1 - i, p.2.1 + j, p.2.2 + k)) ∨
    (∃ i j k : ℕ, 2 ≤ i ∧ i ≤ p.2.1 ∧ 1 ≤ j ∧ 1 ≤ k ∧ j + k < i ∧
      q = (p.1 + j, p.2.1 - i, p.2.2 + k)) ∨
    (∃ i j k : ℕ, 2 ≤ i ∧ i ≤ p.2.2 ∧ 1 ≤ j ∧ 1 ≤ k ∧ j + k < i ∧
      q = (p.1 + j, p.2.1 + k, p.2.2 - i))

/-- Definitional unfolding of `threeHeapRuleset2`. -/
lemma threeHeapRuleset2_def :
    threeHeapRuleset2 =
      ⟨fun p q ↦
        (∃ i j k : ℕ, 2 ≤ i ∧ i ≤ p.1 ∧ 1 ≤ j ∧ 1 ≤ k ∧ j + k < i ∧
          q = (p.1 - i, p.2.1 + j, p.2.2 + k)) ∨
        (∃ i j k : ℕ, 2 ≤ i ∧ i ≤ p.2.1 ∧ 1 ≤ j ∧ 1 ≤ k ∧ j + k < i ∧
          q = (p.1 + j, p.2.1 - i, p.2.2 + k)) ∨
        (∃ i j k : ℕ, 2 ≤ i ∧ i ≤ p.2.2 ∧ 1 ≤ j ∧ 1 ≤ k ∧ j + k < i ∧
          q = (p.1 + j, p.2.1 + k, p.2.2 - i))⟩ := by rfl

/-- Adjacency characterization for `threeHeapRuleset2`. -/
@[simp]
theorem threeHeapRuleset2_adj_iff {p q : ℕ × ℕ × ℕ} :
    threeHeapRuleset2.Adj p q ↔
      (∃ i j k : ℕ, 2 ≤ i ∧ i ≤ p.1 ∧ 1 ≤ j ∧ 1 ≤ k ∧ j + k < i ∧
        q = (p.1 - i, p.2.1 + j, p.2.2 + k)) ∨
      (∃ i j k : ℕ, 2 ≤ i ∧ i ≤ p.2.1 ∧ 1 ≤ j ∧ 1 ≤ k ∧ j + k < i ∧
        q = (p.1 + j, p.2.1 - i, p.2.2 + k)) ∨
      (∃ i j k : ℕ, 2 ≤ i ∧ i ≤ p.2.2 ∧ 1 ≤ j ∧ 1 ≤ k ∧ j + k < i ∧
        q = (p.1 + j, p.2.1 + k, p.2.2 - i)) := by rfl

/-- `threeHeapRuleset2` adjacency is preserved by `swap12`. -/
theorem threeHeapRuleset2_adj_swap12 {p q : ℕ × ℕ × ℕ} (h : threeHeapRuleset2.Adj p q) :
    threeHeapRuleset2.Adj (swap12 p) (swap12 q) := by
  rcases threeHeapRuleset2_adj_iff.mp h with
    ⟨i, j, k, hi2, hip, hj1, hk1, hjk, rfl⟩ |
    ⟨i, j, k, hi2, hip, hj1, hk1, hjk, rfl⟩ |
    ⟨i, j, k, hi2, hip, hj1, hk1, hjk, rfl⟩
  · exact threeHeapRuleset2_adj_iff.mpr (.inr (.inl ⟨i, j, k, hi2, hip, hj1, hk1, hjk, rfl⟩))
  · exact threeHeapRuleset2_adj_iff.mpr (.inl ⟨i, j, k, hi2, hip, hj1, hk1, hjk, rfl⟩)
  · exact threeHeapRuleset2_adj_iff.mpr
      (.inr (.inr ⟨i, k, j, hi2, hip, hk1, hj1, by omega, rfl⟩))

/-- `threeHeapRuleset2` adjacency is preserved by `swap23`. -/
theorem threeHeapRuleset2_adj_swap23 {p q : ℕ × ℕ × ℕ} (h : threeHeapRuleset2.Adj p q) :
    threeHeapRuleset2.Adj (swap23 p) (swap23 q) := by
  rcases threeHeapRuleset2_adj_iff.mp h with
    ⟨i, j, k, hi2, hip, hj1, hk1, hjk, rfl⟩ |
    ⟨i, j, k, hi2, hip, hj1, hk1, hjk, rfl⟩ |
    ⟨i, j, k, hi2, hip, hj1, hk1, hjk, rfl⟩
  · exact threeHeapRuleset2_adj_iff.mpr (.inl ⟨i, k, j, hi2, hip, hk1, hj1, by omega, rfl⟩)
  · exact threeHeapRuleset2_adj_iff.mpr (.inr (.inr ⟨i, j, k, hi2, hip, hj1, hk1, hjk, rfl⟩))
  · exact threeHeapRuleset2_adj_iff.mpr (.inr (.inl ⟨i, j, k, hi2, hip, hj1, hk1, hjk, rfl⟩))

/-- Transposition of heaps `1` and `2` as a digraph automorphism of `threeHeapRuleset2`. -/
def threeHeapRuleset2_swap12Iso : threeHeapRuleset2.Iso threeHeapRuleset2 where
  toEquiv := swap12Equiv
  map_rel_iff' {p q} :=
    ⟨fun h ↦ swap12_swap12 p ▸ swap12_swap12 q ▸ threeHeapRuleset2_adj_swap12 h,
      threeHeapRuleset2_adj_swap12⟩

/-- Pointwise evaluation of `threeHeapRuleset2_swap12Iso`. -/
@[simp] theorem threeHeapRuleset2_swap12Iso_apply (t : ℕ × ℕ × ℕ) :
    threeHeapRuleset2_swap12Iso t = swap12 t := by rfl

/-- Pointwise evaluation of `threeHeapRuleset2_swap12Iso.symm`. -/
@[simp] theorem threeHeapRuleset2_swap12Iso_symm_apply (t : ℕ × ℕ × ℕ) :
    threeHeapRuleset2_swap12Iso.symm t = swap12 t := by rfl

/-- Transposition of heaps `2` and `3` as a digraph automorphism of `threeHeapRuleset2`. -/
def threeHeapRuleset2_swap23Iso : threeHeapRuleset2.Iso threeHeapRuleset2 where
  toEquiv := swap23Equiv
  map_rel_iff' {p q} :=
    ⟨fun h ↦ swap23_swap23 p ▸ swap23_swap23 q ▸ threeHeapRuleset2_adj_swap23 h,
      threeHeapRuleset2_adj_swap23⟩

/-- Pointwise evaluation of `threeHeapRuleset2_swap23Iso`. -/
@[simp] theorem threeHeapRuleset2_swap23Iso_apply (t : ℕ × ℕ × ℕ) :
    threeHeapRuleset2_swap23Iso t = swap23 t := by rfl

/-- Pointwise evaluation of `threeHeapRuleset2_swap23Iso.symm`. -/
@[simp] theorem threeHeapRuleset2_swap23Iso_symm_apply (t : ℕ × ℕ × ℕ) :
    threeHeapRuleset2_swap23Iso.symm t = swap23 t := by rfl

/-- Every move in `threeHeapRuleset2` strictly decreases the total token count. -/
theorem sum_lt_sum_of_threeHeapRuleset2_adj {p q : ℕ × ℕ × ℕ} (h : threeHeapRuleset2.Adj p q) :
    q.1 + q.2.1 + q.2.2 < p.1 + p.2.1 + p.2.2 := by
  rcases threeHeapRuleset2_adj_iff.mp h with
    ⟨i, j, k, _, _, _, _, _, rfl⟩ | ⟨i, j, k, _, _, _, _, _, rfl⟩ |
    ⟨i, j, k, _, _, _, _, _, rfl⟩ <;> dsimp only <;> omega

/-- The reverse move relation of `threeHeapRuleset2` is well-founded. -/
theorem threeHeapRuleset2_wellFounded_flip : WellFounded (flip threeHeapRuleset2.Adj) :=
  Digraph.wellFounded_flip_of_measure (f := fun t : ℕ × ℕ × ℕ ↦ t.1 + t.2.1 + t.2.2)
    sum_lt_sum_of_threeHeapRuleset2_adj

/-- `threeHeapRuleset2` is out-locally finite. -/
theorem threeHeapRuleset2_isOutLocallyFinite : threeHeapRuleset2.IsOutLocallyFinite :=
  isOutLocallyFinite_of_sum_lt sum_lt_sum_of_threeHeapRuleset2_adj

/-- Sorted normal-play P-positions of `threeHeapRuleset2`:
`{p | p.2.2 ≤ 2} ∪ {p | p.1 = 0 ∧ p.2.2 ≤ p.2.1 + 1} ∪
{p | p.1 = 1 ∧ 1 ≤ p.2.1 ∧ p.2.1 = p.2.2}`. -/
def ruleset2PSetSorted : Set (ℕ × ℕ × ℕ) :=
  {p | p.2.2 ≤ 2 ∨ (p.1 = 0 ∧ p.2.2 ≤ p.2.1 + 1) ∨ (p.1 = 1 ∧ 1 ≤ p.2.1 ∧ p.2.1 = p.2.2)}

/-- Definitional unfolding of `ruleset2PSetSorted`. -/
lemma ruleset2PSetSorted_def :
    ruleset2PSetSorted =
      {p | p.2.2 ≤ 2 ∨ (p.1 = 0 ∧ p.2.2 ≤ p.2.1 + 1) ∨
        (p.1 = 1 ∧ 1 ≤ p.2.1 ∧ p.2.1 = p.2.2)} := by rfl

/-- Membership characterization for `ruleset2PSetSorted`. -/
@[simp]
theorem mem_ruleset2PSetSorted_iff {p : ℕ × ℕ × ℕ} :
    p ∈ ruleset2PSetSorted ↔
      p.2.2 ≤ 2 ∨ (p.1 = 0 ∧ p.2.2 ≤ p.2.1 + 1) ∨
        (p.1 = 1 ∧ 1 ≤ p.2.1 ∧ p.2.1 = p.2.2) := by rfl

private lemma ruleset2_stable_one_yy {y i j k : ℕ} (hy3 : 3 ≤ y) (hiy : i ≤ y) (hj1 : 1 ≤ j)
    (hk1 : 1 ≤ k) (hjk : j + k < i) :
    sort3 (1 + j, y - i, y + k) ∉ ruleset2PSetSorted := by
  by_cases hle : 1 + j ≤ y - i
  · rw [sort3_of_mono hle (by omega)]; simp only [mem_ruleset2PSetSorted_iff]; omega
  · rw [sort3_of_yxz (by omega) (by omega)]; simp only [mem_ruleset2PSetSorted_iff]; omega

private lemma ruleset2_stable {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (hx : (x, y, z) ∈ ruleset2PSetSorted) (q : ℕ × ℕ × ℕ)
    (hadj : threeHeapRuleset2.Adj (x, y, z) q) : sort3 q ∉ ruleset2PSetSorted := by
  by_cases hz2 : z ≤ 2
  · rcases threeHeapRuleset2_adj_iff.mp hadj with
      ⟨_, _, _, _, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _⟩ <;> dsimp only at * <;> omega
  · rcases mem_ruleset2PSetSorted_iff.mp hx with hz2' | ⟨hx0, hzy⟩ | ⟨hx1, hy1, hyz'⟩
    · dsimp only at hz2'; omega
    · dsimp only at hx0 hzy; subst hx0
      rcases threeHeapRuleset2_adj_iff.mp hadj with
        ⟨i, j, k, hi2, hip, hj1, hk1, hjk, rfl⟩ |
        ⟨i, j, k, hi2, hip, hj1, hk1, hjk, rfl⟩ |
        ⟨i, j, k, hi2, hip, hj1, hk1, hjk, rfl⟩ <;> dsimp only at *
      · omega
      · simp only [Nat.zero_add]
        by_cases hle : j ≤ y - i
        · rw [sort3_of_mono hle (by omega)]; simp only [mem_ruleset2PSetSorted_iff]; omega
        · rw [sort3_of_yxz (by omega) (by omega)]; simp only [mem_ruleset2PSetSorted_iff]; omega
      · simp only [Nat.zero_add]
        by_cases hle : j ≤ z - i
        · rw [sort3_of_xzy hle (by omega)]; simp only [mem_ruleset2PSetSorted_iff]; omega
        · rw [sort3_of_zxy (by omega) (by omega)]; simp only [mem_ruleset2PSetSorted_iff]; omega
    · dsimp only at hx1 hy1 hyz'; subst hx1 hyz'
      rcases threeHeapRuleset2_adj_iff.mp hadj with
        ⟨i, j, k, hi2, hip, hj1, hk1, hjk, rfl⟩ |
        ⟨i, j, k, hi2, hip, hj1, hk1, hjk, rfl⟩ |
        ⟨i, j, k, hi2, hip, hj1, hk1, hjk, rfl⟩ <;> dsimp only at *
      · omega
      · exact ruleset2_stable_one_yy (by omega) hip hj1 hk1 hjk
      · rw [← sort3_swap23, swap23_mk]
        exact ruleset2_stable_one_yy (by omega) hip hj1 hk1 hjk

private lemma ruleset2_dom {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (hnot : (x, y, z) ∉ ruleset2PSetSorted) :
    ∃ q : ℕ × ℕ × ℕ, threeHeapRuleset2.Adj (x, y, z) q ∧ sort3 q ∈ ruleset2PSetSorted := by
  have hz3 : 3 ≤ z := by
    by_contra h
    exact hnot (mem_ruleset2PSetSorted_iff.mpr (.inl (by dsimp only; omega)))
  by_cases hx0 : x = 0
  · subst hx0
    have hzy : y + 2 ≤ z := by
      by_contra h
      exact hnot (mem_ruleset2PSetSorted_iff.mpr (.inr (.inl ⟨rfl, by dsimp only; omega⟩)))
    by_cases hy0 : y = 0
    · subst hy0
      refine ⟨(1, 1, 0), threeHeapRuleset2_adj_iff.mpr (.inr (.inr
        ⟨z, 1, 1, by omega, le_rfl, le_rfl, le_rfl, by omega,
          by dsimp only; refine triple_eq ?_ ?_ ?_ <;> omega⟩)), ?_⟩
      rw [sort3_of_zxy (by omega) (by omega)]; simp
    · refine ⟨(y, y + 1, 0), threeHeapRuleset2_adj_iff.mpr (.inr (.inr
        ⟨z, y, 1, by omega, le_rfl, by omega, le_rfl, by omega,
          by dsimp only; refine triple_eq ?_ ?_ ?_ <;> omega⟩)), ?_⟩
      rw [sort3_of_zxy (by omega) (by omega)]; simp
  · by_cases hx1 : x = 1
    · subst hx1
      have hyz' : y < z := by
        by_contra h
        have heq : y = z := by omega
        subst heq
        exact hnot (mem_ruleset2PSetSorted_iff.mpr (.inr (.inr ⟨rfl, by omega, rfl⟩)))
      by_cases hy1 : y = 1
      · subst hy1
        refine ⟨(2, 2, 0), threeHeapRuleset2_adj_iff.mpr (.inr (.inr
          ⟨z, 1, 1, by omega, le_rfl, le_rfl, le_rfl, by omega,
            by dsimp only; refine triple_eq ?_ ?_ ?_ <;> omega⟩)), ?_⟩
        rw [sort3_of_zxy (by omega) (by omega)]; simp
      · refine ⟨(y, y + 1, 0), threeHeapRuleset2_adj_iff.mpr (.inr (.inr
          ⟨z, y - 1, 1, by omega, le_rfl, by omega, le_rfl, by omega,
            by dsimp only; refine triple_eq ?_ ?_ ?_ <;> omega⟩)), ?_⟩
        rw [sort3_of_zxy (by omega) (by omega)]; simp
    · by_cases hlt : x < y
      · refine ⟨(y, y + 1, 0), threeHeapRuleset2_adj_iff.mpr (.inr (.inr
          ⟨z, y - x, 1, by omega, le_rfl, by omega, le_rfl, by omega,
            by dsimp only; refine triple_eq ?_ ?_ ?_ <;> omega⟩)), ?_⟩
        rw [sort3_of_zxy (by omega) (by omega)]; simp
      · refine ⟨(x + 1, x + 1, 0), threeHeapRuleset2_adj_iff.mpr (.inr (.inr
          ⟨z, 1, 1, by omega, le_rfl, le_rfl, le_rfl, by omega,
            by dsimp only; refine triple_eq ?_ ?_ ?_ <;> omega⟩)), ?_⟩
        rw [sort3_of_zxy (by omega) (by omega)]; simp

/-- Characterization of normal-play P-positions of `threeHeapRuleset2`. -/
theorem thm_ruleset2 (t : ℕ × ℕ × ℕ) :
    threeHeapRuleset2.IsPPosition threeHeapRuleset2_wellFounded_flip t ↔
      sort3 t ∈ ruleset2PSetSorted :=
  isPPosition_symSet_of_sorted threeHeapRuleset2_wellFounded_flip
    threeHeapRuleset2_adj_swap12 threeHeapRuleset2_adj_swap23
    ruleset2PSetSorted ruleset2_stable ruleset2_dom t

end Ruleset2

/-! ### Ruleset (3): Take `i ≥ 2` from one heap, return `1 ≤ j + k < i` to the other two heaps -/

section Ruleset3

/-- Game digraph of three-heap **Ruleset (3)**: from `(x, y, z)`, take `i ≥ 2` tokens from one
heap and return `j, k ≥ 0` tokens to the other two heaps with `1 ≤ j + k < i`. -/
def threeHeapRuleset3 : Digraph (ℕ × ℕ × ℕ) where
  Adj p q :=
    (∃ i j k : ℕ, 2 ≤ i ∧ i ≤ p.1 ∧ 1 ≤ j + k ∧ j + k < i ∧
      q = (p.1 - i, p.2.1 + j, p.2.2 + k)) ∨
    (∃ i j k : ℕ, 2 ≤ i ∧ i ≤ p.2.1 ∧ 1 ≤ j + k ∧ j + k < i ∧
      q = (p.1 + j, p.2.1 - i, p.2.2 + k)) ∨
    (∃ i j k : ℕ, 2 ≤ i ∧ i ≤ p.2.2 ∧ 1 ≤ j + k ∧ j + k < i ∧
      q = (p.1 + j, p.2.1 + k, p.2.2 - i))

/-- Definitional unfolding of `threeHeapRuleset3`. -/
lemma threeHeapRuleset3_def :
    threeHeapRuleset3 =
      ⟨fun p q ↦
        (∃ i j k : ℕ, 2 ≤ i ∧ i ≤ p.1 ∧ 1 ≤ j + k ∧ j + k < i ∧
          q = (p.1 - i, p.2.1 + j, p.2.2 + k)) ∨
        (∃ i j k : ℕ, 2 ≤ i ∧ i ≤ p.2.1 ∧ 1 ≤ j + k ∧ j + k < i ∧
          q = (p.1 + j, p.2.1 - i, p.2.2 + k)) ∨
        (∃ i j k : ℕ, 2 ≤ i ∧ i ≤ p.2.2 ∧ 1 ≤ j + k ∧ j + k < i ∧
          q = (p.1 + j, p.2.1 + k, p.2.2 - i))⟩ := by rfl

/-- Adjacency characterization for `threeHeapRuleset3`. -/
@[simp]
theorem threeHeapRuleset3_adj_iff {p q : ℕ × ℕ × ℕ} :
    threeHeapRuleset3.Adj p q ↔
      (∃ i j k : ℕ, 2 ≤ i ∧ i ≤ p.1 ∧ 1 ≤ j + k ∧ j + k < i ∧
        q = (p.1 - i, p.2.1 + j, p.2.2 + k)) ∨
      (∃ i j k : ℕ, 2 ≤ i ∧ i ≤ p.2.1 ∧ 1 ≤ j + k ∧ j + k < i ∧
        q = (p.1 + j, p.2.1 - i, p.2.2 + k)) ∨
      (∃ i j k : ℕ, 2 ≤ i ∧ i ≤ p.2.2 ∧ 1 ≤ j + k ∧ j + k < i ∧
        q = (p.1 + j, p.2.1 + k, p.2.2 - i)) := by rfl

/-- `threeHeapRuleset3` adjacency is preserved by `swap12`. -/
theorem threeHeapRuleset3_adj_swap12 {p q : ℕ × ℕ × ℕ} (h : threeHeapRuleset3.Adj p q) :
    threeHeapRuleset3.Adj (swap12 p) (swap12 q) := by
  rcases threeHeapRuleset3_adj_iff.mp h with
    ⟨i, j, k, hi2, hip, hj1, hjk, rfl⟩ |
    ⟨i, j, k, hi2, hip, hj1, hjk, rfl⟩ |
    ⟨i, j, k, hi2, hip, hj1, hjk, rfl⟩
  · exact threeHeapRuleset3_adj_iff.mpr (.inr (.inl ⟨i, j, k, hi2, hip, hj1, hjk, rfl⟩))
  · exact threeHeapRuleset3_adj_iff.mpr (.inl ⟨i, j, k, hi2, hip, hj1, hjk, rfl⟩)
  · exact threeHeapRuleset3_adj_iff.mpr
      (.inr (.inr ⟨i, k, j, hi2, hip, by omega, by omega, rfl⟩))

/-- `threeHeapRuleset3` adjacency is preserved by `swap23`. -/
theorem threeHeapRuleset3_adj_swap23 {p q : ℕ × ℕ × ℕ} (h : threeHeapRuleset3.Adj p q) :
    threeHeapRuleset3.Adj (swap23 p) (swap23 q) := by
  rcases threeHeapRuleset3_adj_iff.mp h with
    ⟨i, j, k, hi2, hip, hj1, hjk, rfl⟩ |
    ⟨i, j, k, hi2, hip, hj1, hjk, rfl⟩ |
    ⟨i, j, k, hi2, hip, hj1, hjk, rfl⟩
  · exact threeHeapRuleset3_adj_iff.mpr
      (.inl ⟨i, k, j, hi2, hip, by omega, by omega, rfl⟩)
  · exact threeHeapRuleset3_adj_iff.mpr (.inr (.inr ⟨i, j, k, hi2, hip, hj1, hjk, rfl⟩))
  · exact threeHeapRuleset3_adj_iff.mpr (.inr (.inl ⟨i, j, k, hi2, hip, hj1, hjk, rfl⟩))

/-- Transposition of heaps `1` and `2` as a digraph automorphism of `threeHeapRuleset3`. -/
def threeHeapRuleset3_swap12Iso : threeHeapRuleset3.Iso threeHeapRuleset3 where
  toEquiv := swap12Equiv
  map_rel_iff' {p q} :=
    ⟨fun h ↦ swap12_swap12 p ▸ swap12_swap12 q ▸ threeHeapRuleset3_adj_swap12 h,
      threeHeapRuleset3_adj_swap12⟩

/-- Pointwise evaluation of `threeHeapRuleset3_swap12Iso`. -/
@[simp] theorem threeHeapRuleset3_swap12Iso_apply (t : ℕ × ℕ × ℕ) :
    threeHeapRuleset3_swap12Iso t = swap12 t := by rfl

/-- Pointwise evaluation of `threeHeapRuleset3_swap12Iso.symm`. -/
@[simp] theorem threeHeapRuleset3_swap12Iso_symm_apply (t : ℕ × ℕ × ℕ) :
    threeHeapRuleset3_swap12Iso.symm t = swap12 t := by rfl

/-- Transposition of heaps `2` and `3` as a digraph automorphism of `threeHeapRuleset3`. -/
def threeHeapRuleset3_swap23Iso : threeHeapRuleset3.Iso threeHeapRuleset3 where
  toEquiv := swap23Equiv
  map_rel_iff' {p q} :=
    ⟨fun h ↦ swap23_swap23 p ▸ swap23_swap23 q ▸ threeHeapRuleset3_adj_swap23 h,
      threeHeapRuleset3_adj_swap23⟩

/-- Pointwise evaluation of `threeHeapRuleset3_swap23Iso`. -/
@[simp] theorem threeHeapRuleset3_swap23Iso_apply (t : ℕ × ℕ × ℕ) :
    threeHeapRuleset3_swap23Iso t = swap23 t := by rfl

/-- Pointwise evaluation of `threeHeapRuleset3_swap23Iso.symm`. -/
@[simp] theorem threeHeapRuleset3_swap23Iso_symm_apply (t : ℕ × ℕ × ℕ) :
    threeHeapRuleset3_swap23Iso.symm t = swap23 t := by rfl

/-- Every move in `threeHeapRuleset3` strictly decreases the total token count. -/
theorem sum_lt_sum_of_threeHeapRuleset3_adj {p q : ℕ × ℕ × ℕ} (h : threeHeapRuleset3.Adj p q) :
    q.1 + q.2.1 + q.2.2 < p.1 + p.2.1 + p.2.2 := by
  rcases threeHeapRuleset3_adj_iff.mp h with
    ⟨i, j, k, _, _, _, _, rfl⟩ | ⟨i, j, k, _, _, _, _, rfl⟩ |
    ⟨i, j, k, _, _, _, _, rfl⟩ <;> dsimp only <;> omega

/-- The reverse move relation of `threeHeapRuleset3` is well-founded. -/
theorem threeHeapRuleset3_wellFounded_flip : WellFounded (flip threeHeapRuleset3.Adj) :=
  Digraph.wellFounded_flip_of_measure (f := fun t : ℕ × ℕ × ℕ ↦ t.1 + t.2.1 + t.2.2)
    sum_lt_sum_of_threeHeapRuleset3_adj

/-- `threeHeapRuleset3` is out-locally finite. -/
theorem threeHeapRuleset3_isOutLocallyFinite : threeHeapRuleset3.IsOutLocallyFinite :=
  isOutLocallyFinite_of_sum_lt sum_lt_sum_of_threeHeapRuleset3_adj

/-- Literal sorted candidate set stated in the source for `threeHeapRuleset3`:
`{p | p.2.2 ≤ 1} ∪ {(1, 1, 2)} ∪ {p | p.1 = 0 ∧ p.2.1 = p.2.2}` (omits `(2, 2, 2)`). -/
def ruleset3PSetPaperSorted : Set (ℕ × ℕ × ℕ) :=
  {p | p.2.2 ≤ 1 ∨ p = (1, 1, 2) ∨ (p.1 = 0 ∧ p.2.1 = p.2.2)}

/-- Definitional unfolding of `ruleset3PSetPaperSorted`. -/
lemma ruleset3PSetPaperSorted_def :
    ruleset3PSetPaperSorted =
      {p | p.2.2 ≤ 1 ∨ p = (1, 1, 2) ∨ (p.1 = 0 ∧ p.2.1 = p.2.2)} := by rfl

/-- Membership characterization for `ruleset3PSetPaperSorted`. -/
@[simp]
theorem mem_ruleset3PSetPaperSorted_iff {p : ℕ × ℕ × ℕ} :
    p ∈ ruleset3PSetPaperSorted ↔
      p.2.2 ≤ 1 ∨ p = (1, 1, 2) ∨ (p.1 = 0 ∧ p.2.1 = p.2.2) := by rfl

/-- Sharp repaired sorted P-position set for `threeHeapRuleset3`, adjoining `(2, 2, 2)`. -/
def ruleset3PSetRepairedSorted : Set (ℕ × ℕ × ℕ) :=
  ruleset3PSetPaperSorted ∪ {(2, 2, 2)}

/-- Definitional unfolding of `ruleset3PSetRepairedSorted`. -/
lemma ruleset3PSetRepairedSorted_def :
    ruleset3PSetRepairedSorted = ruleset3PSetPaperSorted ∪ {(2, 2, 2)} := by rfl

/-- Membership characterization for `ruleset3PSetRepairedSorted`. -/
@[simp]
theorem mem_ruleset3PSetRepairedSorted_iff {p : ℕ × ℕ × ℕ} :
    p ∈ ruleset3PSetRepairedSorted ↔
      p.2.2 ≤ 1 ∨ p = (1, 1, 2) ∨ (p.1 = 0 ∧ p.2.1 = p.2.2) ∨ p = (2, 2, 2) := by
  rw [ruleset3PSetRepairedSorted_def, Set.mem_union, Set.mem_singleton_iff,
    mem_ruleset3PSetPaperSorted_iff]
  tauto

private lemma ruleset3_stable_zero_yy {y i j k : ℕ} (hy2 : 2 ≤ y) (hiy : i ≤ y) (hjk1 : 1 ≤ j + k)
    (hjki : j + k < i) : sort3 (j, y - i, y + k) ∉ ruleset3PSetRepairedSorted := by
  by_cases hle : j ≤ y - i
  · rw [sort3_of_mono hle (by omega)]
    simp only [mem_ruleset3PSetRepairedSorted_iff, Prod.mk.injEq]; omega
  · rw [sort3_of_yxz (by omega) (by omega)]
    simp only [mem_ruleset3PSetRepairedSorted_iff, Prod.mk.injEq]; omega

private lemma ruleset3_stable {x y z : ℕ} (_ : x ≤ y) (_ : y ≤ z)
    (hx : (x, y, z) ∈ ruleset3PSetRepairedSorted) (q : ℕ × ℕ × ℕ)
    (hadj : threeHeapRuleset3.Adj (x, y, z) q) : sort3 q ∉ ruleset3PSetRepairedSorted := by
  rcases mem_ruleset3PSetRepairedSorted_iff.mp hx with hz1 | h112 | ⟨hx0, hyz⟩ | h222
  · rcases threeHeapRuleset3_adj_iff.mp hadj with
      ⟨_, _, _, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _, _, _⟩ <;>
      dsimp only at * <;> omega
  · simp only [Prod.mk.injEq] at h112; rcases h112 with ⟨rfl, rfl, rfl⟩
    rcases threeHeapRuleset3_adj_iff.mp hadj with
      ⟨i, j, k, hi2, hip, hj1, hjk, rfl⟩ |
      ⟨i, j, k, hi2, hip, hj1, hjk, rfl⟩ |
      ⟨i, j, k, hi2, hip, hj1, hjk, rfl⟩ <;> dsimp only at *
    · omega
    · omega
    · rcases (by omega : (j = 1 ∧ k = 0) ∨ (j = 0 ∧ k = 1)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [sort3_of_zyx (by omega) (by omega)]
        simp only [mem_ruleset3PSetRepairedSorted_iff, Prod.mk.injEq]; omega
      · rw [sort3_of_zxy (by omega) (by omega)]
        simp only [mem_ruleset3PSetRepairedSorted_iff, Prod.mk.injEq]; omega
  · dsimp only at hx0 hyz; subst hx0 hyz
    rcases threeHeapRuleset3_adj_iff.mp hadj with
      ⟨i, j, k, hi2, hip, hj1, hjk, rfl⟩ |
      ⟨i, j, k, hi2, hip, hj1, hjk, rfl⟩ |
      ⟨i, j, k, hi2, hip, hj1, hjk, rfl⟩ <;> dsimp only at *
    · omega
    · simpa only [Nat.zero_add] using ruleset3_stable_zero_yy (by omega) hip hj1 hjk
    · rw [← sort3_swap23, swap23_mk]
      simpa only [Nat.zero_add] using ruleset3_stable_zero_yy (by omega) hip hj1 hjk
  · simp only [Prod.mk.injEq] at h222; rcases h222 with ⟨rfl, rfl, rfl⟩
    rcases threeHeapRuleset3_adj_iff.mp hadj with
      ⟨i, j, k, hi2, hip, hj1, hjk, rfl⟩ |
      ⟨i, j, k, hi2, hip, hj1, hjk, rfl⟩ |
      ⟨i, j, k, hi2, hip, hj1, hjk, rfl⟩ <;> dsimp only at * <;>
      rcases (by omega : (j = 1 ∧ k = 0) ∨ (j = 0 ∧ k = 1)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [sort3_of_xzy (by omega) (by omega)]
      simp only [mem_ruleset3PSetRepairedSorted_iff, Prod.mk.injEq]; omega
    · rw [sort3_of_mono (by omega) (by omega)]
      simp only [mem_ruleset3PSetRepairedSorted_iff, Prod.mk.injEq]; omega
    · rw [sort3_of_yzx (by omega) (by omega)]
      simp only [mem_ruleset3PSetRepairedSorted_iff, Prod.mk.injEq]; omega
    · rw [sort3_of_yxz (by omega) (by omega)]
      simp only [mem_ruleset3PSetRepairedSorted_iff, Prod.mk.injEq]; omega
    · rw [sort3_of_zyx (by omega) (by omega)]
      simp only [mem_ruleset3PSetRepairedSorted_iff, Prod.mk.injEq]; omega
    · rw [sort3_of_zxy (by omega) (by omega)]
      simp only [mem_ruleset3PSetRepairedSorted_iff, Prod.mk.injEq]; omega

private lemma ruleset3_dom {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (hnot : (x, y, z) ∉ ruleset3PSetRepairedSorted) :
    ∃ q : ℕ × ℕ × ℕ, threeHeapRuleset3.Adj (x, y, z) q ∧ sort3 q ∈ ruleset3PSetRepairedSorted := by
  have hz2 : 2 ≤ z := by
    by_contra h
    exact hnot (mem_ruleset3PSetRepairedSorted_iff.mpr (.inl (by dsimp only; omega)))
  by_cases hx0 : x = 0
  · subst hx0
    have hyz' : y < z := by
      by_contra h
      have heq : y = z := by omega
      subst heq
      exact hnot (by simp)
    by_cases hy0 : y = 0
    · subst hy0
      refine ⟨(1, 0, 0), threeHeapRuleset3_adj_iff.mpr (.inr (.inr
        ⟨z, 1, 0, hz2, le_rfl, by omega, by omega,
          by dsimp only; refine triple_eq ?_ ?_ ?_ <;> omega⟩)), ?_⟩
      rw [sort3_of_zyx (by omega) (by omega)]; simp
    · refine ⟨(y, y, 0), threeHeapRuleset3_adj_iff.mpr (.inr (.inr
        ⟨z, y, 0, hz2, le_rfl, by omega, by omega,
          by dsimp only; refine triple_eq ?_ ?_ ?_ <;> omega⟩)), ?_⟩
      rw [sort3_of_zxy (by omega) (by omega)]; simp
  · by_cases hlt : x < y
    · refine ⟨(y, y, 0), threeHeapRuleset3_adj_iff.mpr (.inr (.inr
        ⟨z, y - x, 0, hz2, le_rfl, by omega, by omega,
          by dsimp only; refine triple_eq ?_ ?_ ?_ <;> omega⟩)), ?_⟩
      rw [sort3_of_zxy (by omega) (by omega)]; simp
    · have heq : x = y := by omega
      subst heq
      have hz3 : 3 ≤ z := by
        by_contra h
        have hz2' : z = 2 := by omega
        subst hz2'
        rcases (by omega : x = 1 ∨ x = 2) with rfl | rfl <;> exact hnot (by simp)
      by_cases hbig : 4 ≤ z ∨ x = 1
      · refine ⟨(x + 1, x + 1, 0), threeHeapRuleset3_adj_iff.mpr (.inr (.inr
          ⟨z, 1, 1, hz2, le_rfl, by omega, by rcases hbig with h4 | rfl <;> omega,
            by dsimp only; refine triple_eq ?_ ?_ ?_ <;> omega⟩)), ?_⟩
        rw [sort3_of_zxy (by omega) (by omega)]; simp
      · rcases (by omega : (x = 2 ∧ z = 3) ∨ (x = 3 ∧ z = 3)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine ⟨(0, 3, 3), threeHeapRuleset3_adj_iff.mpr
            (.inl ⟨2, 1, 0, by omega, le_rfl, by omega, by omega, rfl⟩), ?_⟩
          rw [sort3_of_mono (by omega) (by omega)]; simp
        · refine ⟨(0, 4, 4), threeHeapRuleset3_adj_iff.mpr
            (.inl ⟨3, 1, 1, by omega, le_rfl, by omega, by omega, rfl⟩), ?_⟩
          rw [sort3_of_mono (by omega) (by omega)]; simp

/-- Sharp repaired characterization of normal-play P-positions of `threeHeapRuleset3`. -/
theorem thm_ruleset3_repaired (t : ℕ × ℕ × ℕ) :
    threeHeapRuleset3.IsPPosition threeHeapRuleset3_wellFounded_flip t ↔
      sort3 t ∈ ruleset3PSetRepairedSorted :=
  isPPosition_symSet_of_sorted threeHeapRuleset3_wellFounded_flip
    threeHeapRuleset3_adj_swap12 threeHeapRuleset3_adj_swap23
    ruleset3PSetRepairedSorted ruleset3_stable ruleset3_dom t

/-- The position `(2, 2, 2)` is a normal-play P-position of `threeHeapRuleset3` (omitted from the
literal formula in the source). -/
theorem threeHeapRuleset3_isPPosition_two_two_two :
    threeHeapRuleset3.IsPPosition threeHeapRuleset3_wellFounded_flip (2, 2, 2) :=
  (thm_ruleset3_repaired (2, 2, 2)).mpr (by rw [sort3_of_mono (by omega) (by omega)]; simp)

/-- Disproof of the literal source P-position formula for `threeHeapRuleset3`: `(2, 2, 2)` is a
P-position yet does not lie in `ruleset3PSetPaperSorted`. -/
theorem not_thm_ruleset3_literal :
    ¬ (∀ t : ℕ × ℕ × ℕ,
      threeHeapRuleset3.IsPPosition threeHeapRuleset3_wellFounded_flip t ↔
        sort3 t ∈ ruleset3PSetPaperSorted) := by
  intro h
  have hp := (h (2, 2, 2)).mp threeHeapRuleset3_isPPosition_two_two_two
  rw [sort3_of_mono (by omega) (by omega)] at hp
  simp only [mem_ruleset3PSetPaperSorted_iff, Prod.mk.injEq] at hp
  omega

end Ruleset3

/-! ### Ruleset (4): Take `i, j ≥ 1` from two heaps, return `1 ≤ k < i + j` to the third heap -/

section Ruleset4

/-- Game digraph of three-heap **Ruleset (4)**: from `(x, y, z)`, choose two heaps, take
`i ≥ 1` and `j ≥ 1` tokens from them, and return `1 ≤ k < i + j` tokens to the third heap. -/
def threeHeapRuleset4 : Digraph (ℕ × ℕ × ℕ) where
  Adj p q :=
    (∃ i j k : ℕ, 1 ≤ i ∧ i ≤ p.1 ∧ 1 ≤ j ∧ j ≤ p.2.1 ∧ 1 ≤ k ∧ k < i + j ∧
      q = (p.1 - i, p.2.1 - j, p.2.2 + k)) ∨
    (∃ i j k : ℕ, 1 ≤ i ∧ i ≤ p.1 ∧ 1 ≤ j ∧ j ≤ p.2.2 ∧ 1 ≤ k ∧ k < i + j ∧
      q = (p.1 - i, p.2.1 + k, p.2.2 - j)) ∨
    (∃ i j k : ℕ, 1 ≤ i ∧ i ≤ p.2.1 ∧ 1 ≤ j ∧ j ≤ p.2.2 ∧ 1 ≤ k ∧ k < i + j ∧
      q = (p.1 + k, p.2.1 - i, p.2.2 - j))

/-- Definitional unfolding of `threeHeapRuleset4`. -/
lemma threeHeapRuleset4_def :
    threeHeapRuleset4 =
      ⟨fun p q ↦
        (∃ i j k : ℕ, 1 ≤ i ∧ i ≤ p.1 ∧ 1 ≤ j ∧ j ≤ p.2.1 ∧ 1 ≤ k ∧ k < i + j ∧
          q = (p.1 - i, p.2.1 - j, p.2.2 + k)) ∨
        (∃ i j k : ℕ, 1 ≤ i ∧ i ≤ p.1 ∧ 1 ≤ j ∧ j ≤ p.2.2 ∧ 1 ≤ k ∧ k < i + j ∧
          q = (p.1 - i, p.2.1 + k, p.2.2 - j)) ∨
        (∃ i j k : ℕ, 1 ≤ i ∧ i ≤ p.2.1 ∧ 1 ≤ j ∧ j ≤ p.2.2 ∧ 1 ≤ k ∧ k < i + j ∧
          q = (p.1 + k, p.2.1 - i, p.2.2 - j))⟩ := by rfl

/-- Adjacency characterization for `threeHeapRuleset4`. -/
@[simp]
theorem threeHeapRuleset4_adj_iff {p q : ℕ × ℕ × ℕ} :
    threeHeapRuleset4.Adj p q ↔
      (∃ i j k : ℕ, 1 ≤ i ∧ i ≤ p.1 ∧ 1 ≤ j ∧ j ≤ p.2.1 ∧ 1 ≤ k ∧ k < i + j ∧
        q = (p.1 - i, p.2.1 - j, p.2.2 + k)) ∨
      (∃ i j k : ℕ, 1 ≤ i ∧ i ≤ p.1 ∧ 1 ≤ j ∧ j ≤ p.2.2 ∧ 1 ≤ k ∧ k < i + j ∧
        q = (p.1 - i, p.2.1 + k, p.2.2 - j)) ∨
      (∃ i j k : ℕ, 1 ≤ i ∧ i ≤ p.2.1 ∧ 1 ≤ j ∧ j ≤ p.2.2 ∧ 1 ≤ k ∧ k < i + j ∧
        q = (p.1 + k, p.2.1 - i, p.2.2 - j)) := by rfl

/-- `threeHeapRuleset4` adjacency is preserved by `swap12`. -/
theorem threeHeapRuleset4_adj_swap12 {p q : ℕ × ℕ × ℕ} (h : threeHeapRuleset4.Adj p q) :
    threeHeapRuleset4.Adj (swap12 p) (swap12 q) := by
  rcases threeHeapRuleset4_adj_iff.mp h with
    ⟨i, j, k, hi1, hip, hj1, hjp, hk1, hijk, rfl⟩ |
    ⟨i, j, k, hi1, hip, hj1, hjp, hk1, hijk, rfl⟩ |
    ⟨i, j, k, hi1, hip, hj1, hjp, hk1, hijk, rfl⟩
  · exact threeHeapRuleset4_adj_iff.mpr
      (.inl ⟨j, i, k, hj1, hjp, hi1, hip, hk1, by omega, rfl⟩)
  · exact threeHeapRuleset4_adj_iff.mpr
      (.inr (.inr ⟨i, j, k, hi1, hip, hj1, hjp, hk1, hijk, rfl⟩))
  · exact threeHeapRuleset4_adj_iff.mpr
      (.inr (.inl ⟨i, j, k, hi1, hip, hj1, hjp, hk1, hijk, rfl⟩))

/-- `threeHeapRuleset4` adjacency is preserved by `swap23`. -/
theorem threeHeapRuleset4_adj_swap23 {p q : ℕ × ℕ × ℕ} (h : threeHeapRuleset4.Adj p q) :
    threeHeapRuleset4.Adj (swap23 p) (swap23 q) := by
  rcases threeHeapRuleset4_adj_iff.mp h with
    ⟨i, j, k, hi1, hip, hj1, hjp, hk1, hijk, rfl⟩ |
    ⟨i, j, k, hi1, hip, hj1, hjp, hk1, hijk, rfl⟩ |
    ⟨i, j, k, hi1, hip, hj1, hjp, hk1, hijk, rfl⟩
  · exact threeHeapRuleset4_adj_iff.mpr
      (.inr (.inl ⟨i, j, k, hi1, hip, hj1, hjp, hk1, hijk, rfl⟩))
  · exact threeHeapRuleset4_adj_iff.mpr
      (.inl ⟨i, j, k, hi1, hip, hj1, hjp, hk1, hijk, rfl⟩)
  · exact threeHeapRuleset4_adj_iff.mpr
      (.inr (.inr ⟨j, i, k, hj1, hjp, hi1, hip, hk1, by omega, rfl⟩))

/-- Transposition of heaps `1` and `2` as a digraph automorphism of `threeHeapRuleset4`. -/
def threeHeapRuleset4_swap12Iso : threeHeapRuleset4.Iso threeHeapRuleset4 where
  toEquiv := swap12Equiv
  map_rel_iff' {p q} :=
    ⟨fun h ↦ swap12_swap12 p ▸ swap12_swap12 q ▸ threeHeapRuleset4_adj_swap12 h,
      threeHeapRuleset4_adj_swap12⟩

/-- Pointwise evaluation of `threeHeapRuleset4_swap12Iso`. -/
@[simp] theorem threeHeapRuleset4_swap12Iso_apply (t : ℕ × ℕ × ℕ) :
    threeHeapRuleset4_swap12Iso t = swap12 t := by rfl

/-- Pointwise evaluation of `threeHeapRuleset4_swap12Iso.symm`. -/
@[simp] theorem threeHeapRuleset4_swap12Iso_symm_apply (t : ℕ × ℕ × ℕ) :
    threeHeapRuleset4_swap12Iso.symm t = swap12 t := by rfl

/-- Transposition of heaps `2` and `3` as a digraph automorphism of `threeHeapRuleset4`. -/
def threeHeapRuleset4_swap23Iso : threeHeapRuleset4.Iso threeHeapRuleset4 where
  toEquiv := swap23Equiv
  map_rel_iff' {p q} :=
    ⟨fun h ↦ swap23_swap23 p ▸ swap23_swap23 q ▸ threeHeapRuleset4_adj_swap23 h,
      threeHeapRuleset4_adj_swap23⟩

/-- Pointwise evaluation of `threeHeapRuleset4_swap23Iso`. -/
@[simp] theorem threeHeapRuleset4_swap23Iso_apply (t : ℕ × ℕ × ℕ) :
    threeHeapRuleset4_swap23Iso t = swap23 t := by rfl

/-- Pointwise evaluation of `threeHeapRuleset4_swap23Iso.symm`. -/
@[simp] theorem threeHeapRuleset4_swap23Iso_symm_apply (t : ℕ × ℕ × ℕ) :
    threeHeapRuleset4_swap23Iso.symm t = swap23 t := by rfl

/-- Every move in `threeHeapRuleset4` strictly decreases the total token count. -/
theorem sum_lt_sum_of_threeHeapRuleset4_adj {p q : ℕ × ℕ × ℕ} (h : threeHeapRuleset4.Adj p q) :
    q.1 + q.2.1 + q.2.2 < p.1 + p.2.1 + p.2.2 := by
  rcases threeHeapRuleset4_adj_iff.mp h with
    ⟨i, j, k, _, _, _, _, _, _, rfl⟩ | ⟨i, j, k, _, _, _, _, _, _, rfl⟩ |
    ⟨i, j, k, _, _, _, _, _, _, rfl⟩ <;> dsimp only <;> omega

/-- The reverse move relation of `threeHeapRuleset4` is well-founded. -/
theorem threeHeapRuleset4_wellFounded_flip : WellFounded (flip threeHeapRuleset4.Adj) :=
  Digraph.wellFounded_flip_of_measure (f := fun t : ℕ × ℕ × ℕ ↦ t.1 + t.2.1 + t.2.2)
    sum_lt_sum_of_threeHeapRuleset4_adj

/-- `threeHeapRuleset4` is out-locally finite. -/
theorem threeHeapRuleset4_isOutLocallyFinite : threeHeapRuleset4.IsOutLocallyFinite :=
  isOutLocallyFinite_of_sum_lt sum_lt_sum_of_threeHeapRuleset4_adj

/-- Sorted normal-play P-positions of `threeHeapRuleset4`: `{(0, 0, z) | z ≥ 0}`. -/
def ruleset4PSetSorted : Set (ℕ × ℕ × ℕ) :=
  {p | p.1 = 0 ∧ p.2.1 = 0}

/-- Definitional unfolding of `ruleset4PSetSorted`. -/
lemma ruleset4PSetSorted_def :
    ruleset4PSetSorted = {p | p.1 = 0 ∧ p.2.1 = 0} := by rfl

/-- Membership characterization for `ruleset4PSetSorted`. -/
@[simp]
theorem mem_ruleset4PSetSorted_iff {p : ℕ × ℕ × ℕ} :
    p ∈ ruleset4PSetSorted ↔ p.1 = 0 ∧ p.2.1 = 0 := by rfl

private lemma ruleset4_stable {x y z : ℕ} (_ : x ≤ y) (_ : y ≤ z)
    (hx : (x, y, z) ∈ ruleset4PSetSorted) (q : ℕ × ℕ × ℕ)
    (hadj : threeHeapRuleset4.Adj (x, y, z) q) : sort3 q ∉ ruleset4PSetSorted := by
  rcases mem_ruleset4PSetSorted_iff.mp hx with ⟨hx0, hy0⟩
  dsimp only at hx0 hy0; subst hx0 hy0
  rcases threeHeapRuleset4_adj_iff.mp hadj with
    ⟨_, _, _, _, _, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _⟩ <;> dsimp only at * <;> omega

private lemma ruleset4_dom {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (hnot : (x, y, z) ∉ ruleset4PSetSorted) :
    ∃ q : ℕ × ℕ × ℕ, threeHeapRuleset4.Adj (x, y, z) q ∧ sort3 q ∈ ruleset4PSetSorted := by
  have hy1 : 1 ≤ y := by
    by_contra h
    exact hnot (mem_ruleset4PSetSorted_iff.mpr ⟨by dsimp only; omega, by dsimp only; omega⟩)
  refine ⟨(x + 1, 0, 0), threeHeapRuleset4_adj_iff.mpr (.inr (.inr
    ⟨y, z, 1, hy1, le_rfl, by omega, le_rfl, le_rfl, by omega,
      by dsimp only; refine triple_eq ?_ ?_ ?_ <;> omega⟩)), ?_⟩
  rw [sort3_of_zyx (by omega) (by omega)]; simp

/-- Characterization of normal-play P-positions of `threeHeapRuleset4`. -/
theorem thm_ruleset4 (t : ℕ × ℕ × ℕ) :
    threeHeapRuleset4.IsPPosition threeHeapRuleset4_wellFounded_flip t ↔
      sort3 t ∈ ruleset4PSetSorted :=
  isPPosition_symSet_of_sorted threeHeapRuleset4_wellFounded_flip
    threeHeapRuleset4_adj_swap12 threeHeapRuleset4_adj_swap23
    ruleset4PSetSorted ruleset4_stable ruleset4_dom t

end Ruleset4

end Papers.arxiv_2310_06610
