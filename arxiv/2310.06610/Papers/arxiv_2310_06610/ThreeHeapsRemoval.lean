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

public import Papers.arxiv_2310_06610.ThreeHeaps

/-!
# Three-Heap Removal Variations of Triangular Nim (Rulesets 5–6)

Formalization of Section 6 (`3 heaps`, rulesets `(5)` and `(6)` with zero-heap removal,
`main.tex` lines 425–442) of *On variations of Yama Nim and
Triangular Nim* (`arXiv:2310.06610`), proved under standard Lean axioms.

- **Ruleset `(5)`** (`main.tex:425,439`): `threeHeapRuleset5`, `ruleset5PSetPaperSorted`,
  `threeHeapRuleset5_isPPosition_triple` (`(a, a, a)` for `2 ≤ a`), `not_thm_ruleset5_literal`,
  `ruleset5PSetRepairedSorted`, `thm_ruleset5_repaired`.
- **Ruleset `(6)`** (`main.tex:426,441`): `threePositiveHeapRuleset6Adj`,
  `ruleset6PSetPaperSorted`, `not_thm_ruleset6_forall_wellFounded`, `threeHeapRuleset6Sink`,
  `thm_ruleset6Sink`, `threeHeapRuleset6Removal`,
  `threeHeapRuleset6Removal_isPPosition_one_two_three`,
  `threeHeapRuleset6Removal_isPPosition_one_three_four`.
-/

public section

namespace Papers.arxiv_2310_06610

open Function

section RemovalHelpers

private lemma sort3_of_xzy {x y z : ℕ} (hxz : x ≤ z) (hzy : z ≤ y) :
    sort3 (x, y, z) = (x, z, y) := by rw [← sort3_swap23, swap23_mk, sort3_of_mono hxz hzy]

private lemma sort3_of_yxz {x y z : ℕ} (hyx : y ≤ x) (hxz : x ≤ z) :
    sort3 (x, y, z) = (y, x, z) := by rw [← sort3_swap12, swap12_mk, sort3_of_mono hyx hxz]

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


private def sort23 (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := if t.2.1 ≤ t.2.2 then t else swap23 t

private def sort12 (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := if t.1 ≤ t.2.1 then t else swap12 t

private lemma sort3_eq_network (t : ℕ × ℕ × ℕ) : sort3 t = sort23 (sort12 (sort23 t)) := by
  rcases t with ⟨x, y, z⟩
  simp only [sort3_apply, sort23, sort12, swap23_apply, swap12_apply, min_def, max_def]
  split_ifs <;> ext <;> dsimp only at * <;> omega

private lemma forall_of_swap_invariant {P : ℕ × ℕ × ℕ → Prop}
    (h12 : ∀ t : ℕ × ℕ × ℕ, P (swap12 t) → P t)
    (h23 : ∀ t : ℕ × ℕ × ℕ, P (swap23 t) → P t)
    (hsorted : ∀ {x y z : ℕ}, x ≤ y → y ≤ z → P (x, y, z)) (t : ℕ × ℕ × ℕ) : P t := by
  have h23' : ∀ u, P (sort23 u) → P u := fun u hu ↦ by
    dsimp [sort23] at hu; split_ifs at hu; exacts [hu, h23 u hu]
  have h12' : ∀ u, P (sort12 u) → P u := fun u hu ↦ by
    dsimp [sort12] at hu; split_ifs at hu; exacts [hu, h12 u hu]
  have hs := sort3_eq_network t ▸ hsorted (sort3_mono t).1 (sort3_mono t).2
  exact h23' t (h12' _ (h23' _ hs))

private lemma isOutLocallyFinite_of_sum_lt {G : Digraph (ℕ × ℕ × ℕ)}
    (hdec : ∀ {p q : ℕ × ℕ × ℕ}, G.Adj p q → q.1 + q.2.1 + q.2.2 < p.1 + p.2.1 + p.2.2) :
    G.IsOutLocallyFinite := by
  rw [Digraph.isOutLocallyFinite_iff]; intro p
  let N := p.1 + p.2.1 + p.2.2
  refine ((Set.finite_le_nat N).prod
    ((Set.finite_le_nat N).prod (Set.finite_le_nat N))).subset fun q hq ↦ ?_
  have hlt := hdec (Digraph.mem_outNeighborSet_iff.mp hq)
  change q.1 ≤ N ∧ q.2.1 ≤ N ∧ q.2.2 ≤ N; exact ⟨by omega, by omega, by omega⟩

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
      (fun {x y z} hxy hyz hx r hxr ↦
        hstab hxy hyz (by rwa [sort3_of_mono hxy hyz] at hx) r hxr) p) hp q hadj
    · simpa only [sort3_swap12] using ht (by simpa using hp') (swap12 r) (h12 htr)
    · simpa only [sort3_swap23] using ht (by simpa using hp') (swap23 r) (h23 htr)
  · intro p hp
    refine (forall_of_swap_invariant (P := fun t ↦ sort3 t ∉ S → ∃ q, G.Adj t q ∧ sort3 q ∈ S)
      (fun t ht hp' ↦ ?_) (fun t ht hp' ↦ ?_)
      (fun {x y z} hxy hyz hx ↦ hdom hxy hyz (by rwa [sort3_of_mono hxy hyz] at hx)) p) hp
    · obtain ⟨q, hq, hqS⟩ := ht (by simpa using hp')
      exact ⟨swap12 q, by simpa only [swap12_swap12] using h12 hq, by simpa using hqS⟩
    · obtain ⟨q, hq, hqS⟩ := ht (by simpa using hp')
      exact ⟨swap23 q, by simpa only [swap23_swap23] using h23 hq, by simpa using hqS⟩

private lemma isPPosition_swap12 {G : Digraph (ℕ × ℕ × ℕ)} (hwf : WellFounded (flip G.Adj))
    (h12 : ∀ {p q : ℕ × ℕ × ℕ}, G.Adj p q → G.Adj (swap12 p) (swap12 q)) (p : ℕ × ℕ × ℕ) :
    G.IsPPosition hwf (swap12 p) ↔ G.IsPPosition hwf p := by
  let φ : G.Iso G := ⟨swap12Equiv,
    ⟨fun h ↦ by simpa [swap12_swap12] using h12 h, fun h ↦ by simpa using h12 h⟩⟩
  simpa [φ] using φ.isPPosition_iff hwf hwf p

private lemma isPPosition_swap23 {G : Digraph (ℕ × ℕ × ℕ)} (hwf : WellFounded (flip G.Adj))
    (h23 : ∀ {p q : ℕ × ℕ × ℕ}, G.Adj p q → G.Adj (swap23 p) (swap23 q)) (p : ℕ × ℕ × ℕ) :
    G.IsPPosition hwf (swap23 p) ↔ G.IsPPosition hwf p := by
  let φ : G.Iso G := ⟨swap23Equiv,
    ⟨fun h ↦ by simpa [swap23_swap23] using h23 h, fun h ↦ by simpa using h23 h⟩⟩
  simpa [φ] using φ.isPPosition_iff hwf hwf p

end RemovalHelpers

/-! ### Ruleset (5): Removal Triangular Nim on three heaps -/

section Ruleset5

/-- Game digraph of three-heap **Ruleset (5)**: once a heap hits `0`, it is removed, so a move
picks an active heap (`≥ 2`), takes `2 ≤ i` tokens from it, chooses another active heap (`≥ 1`),
and returns `1 ≤ j < i` tokens to that heap. -/
def threeHeapRuleset5 : Digraph (ℕ × ℕ × ℕ) where
  Adj p q :=
    (∃ i j, 2 ≤ i ∧ i ≤ p.1 ∧ 1 ≤ p.2.1 ∧ 1 ≤ j ∧ j < i ∧ q = (p.1 - i, p.2.1 + j, p.2.2)) ∨
    (∃ i j, 2 ≤ i ∧ i ≤ p.1 ∧ 1 ≤ p.2.2 ∧ 1 ≤ j ∧ j < i ∧ q = (p.1 - i, p.2.1, p.2.2 + j)) ∨
    (∃ i j, 2 ≤ i ∧ i ≤ p.2.1 ∧ 1 ≤ p.1 ∧ 1 ≤ j ∧ j < i ∧ q = (p.1 + j, p.2.1 - i, p.2.2)) ∨
    (∃ i j, 2 ≤ i ∧ i ≤ p.2.1 ∧ 1 ≤ p.2.2 ∧ 1 ≤ j ∧ j < i ∧ q = (p.1, p.2.1 - i, p.2.2 + j)) ∨
    (∃ i j, 2 ≤ i ∧ i ≤ p.2.2 ∧ 1 ≤ p.1 ∧ 1 ≤ j ∧ j < i ∧ q = (p.1 + j, p.2.1, p.2.2 - i)) ∨
    (∃ i j, 2 ≤ i ∧ i ≤ p.2.2 ∧ 1 ≤ p.2.1 ∧ 1 ≤ j ∧ j < i ∧ q = (p.1, p.2.1 + j, p.2.2 - i))

/-- Definitional unfolding of `threeHeapRuleset5`. -/
lemma threeHeapRuleset5_def :
    threeHeapRuleset5 =
      ⟨fun p q ↦
        (∃ i j, 2 ≤ i ∧ i ≤ p.1 ∧ 1 ≤ p.2.1 ∧ 1 ≤ j ∧ j < i ∧ q = (p.1 - i, p.2.1 + j, p.2.2)) ∨
        (∃ i j, 2 ≤ i ∧ i ≤ p.1 ∧ 1 ≤ p.2.2 ∧ 1 ≤ j ∧ j < i ∧ q = (p.1 - i, p.2.1, p.2.2 + j)) ∨
        (∃ i j, 2 ≤ i ∧ i ≤ p.2.1 ∧ 1 ≤ p.1 ∧ 1 ≤ j ∧ j < i ∧ q = (p.1 + j, p.2.1 - i, p.2.2)) ∨
        (∃ i j, 2 ≤ i ∧ i ≤ p.2.1 ∧ 1 ≤ p.2.2 ∧ 1 ≤ j ∧ j < i ∧ q = (p.1, p.2.1 - i, p.2.2 + j)) ∨
        (∃ i j, 2 ≤ i ∧ i ≤ p.2.2 ∧ 1 ≤ p.1 ∧ 1 ≤ j ∧ j < i ∧ q = (p.1 + j, p.2.1, p.2.2 - i)) ∨
        (∃ i j, 2 ≤ i ∧ i ≤ p.2.2 ∧ 1 ≤ p.2.1 ∧ 1 ≤ j ∧ j < i ∧ q = (p.1, p.2.1 + j, p.2.2 - i))⟩ :=
  by rfl

/-- Adjacency characterization for `threeHeapRuleset5`. -/
@[simp]
theorem threeHeapRuleset5_adj_iff {p q : ℕ × ℕ × ℕ} :
    threeHeapRuleset5.Adj p q ↔
      (∃ i j, 2 ≤ i ∧ i ≤ p.1 ∧ 1 ≤ p.2.1 ∧ 1 ≤ j ∧ j < i ∧ q = (p.1 - i, p.2.1 + j, p.2.2)) ∨
      (∃ i j, 2 ≤ i ∧ i ≤ p.1 ∧ 1 ≤ p.2.2 ∧ 1 ≤ j ∧ j < i ∧ q = (p.1 - i, p.2.1, p.2.2 + j)) ∨
      (∃ i j, 2 ≤ i ∧ i ≤ p.2.1 ∧ 1 ≤ p.1 ∧ 1 ≤ j ∧ j < i ∧ q = (p.1 + j, p.2.1 - i, p.2.2)) ∨
      (∃ i j, 2 ≤ i ∧ i ≤ p.2.1 ∧ 1 ≤ p.2.2 ∧ 1 ≤ j ∧ j < i ∧ q = (p.1, p.2.1 - i, p.2.2 + j)) ∨
      (∃ i j, 2 ≤ i ∧ i ≤ p.2.2 ∧ 1 ≤ p.1 ∧ 1 ≤ j ∧ j < i ∧ q = (p.1 + j, p.2.1, p.2.2 - i)) ∨
      (∃ i j, 2 ≤ i ∧ i ≤ p.2.2 ∧ 1 ≤ p.2.1 ∧ 1 ≤ j ∧ j < i ∧ q = (p.1, p.2.1 + j, p.2.2 - i)) :=
  by rfl

/-- `threeHeapRuleset5` adjacency is preserved by `swap12`. -/
theorem threeHeapRuleset5_adj_swap12 {p q : ℕ × ℕ × ℕ} (h : threeHeapRuleset5.Adj p q) :
    threeHeapRuleset5.Adj (swap12 p) (swap12 q) := by
  rcases p with ⟨x, y, z⟩
  rcases threeHeapRuleset5_adj_iff.mp h with
    ⟨i, j, hi2, hip, hr, hj1, hji, rfl⟩ | ⟨i, j, hi2, hip, hr, hj1, hji, rfl⟩ |
    ⟨i, j, hi2, hip, hr, hj1, hji, rfl⟩ | ⟨i, j, hi2, hip, hr, hj1, hji, rfl⟩ |
    ⟨i, j, hi2, hip, hr, hj1, hji, rfl⟩ | ⟨i, j, hi2, hip, hr, hj1, hji, rfl⟩ <;>
    simp only [threeHeapRuleset5_adj_iff, swap12_mk]
  · exact .inr (.inr (.inl ⟨i, j, hi2, hip, hr, hj1, hji, rfl⟩))
  · exact .inr (.inr (.inr (.inl ⟨i, j, hi2, hip, hr, hj1, hji, rfl⟩)))
  · exact .inl ⟨i, j, hi2, hip, hr, hj1, hji, rfl⟩
  · exact .inr (.inl ⟨i, j, hi2, hip, hr, hj1, hji, rfl⟩)
  · exact .inr (.inr (.inr (.inr (.inr ⟨i, j, hi2, hip, hr, hj1, hji, rfl⟩))))
  · exact .inr (.inr (.inr (.inr (.inl ⟨i, j, hi2, hip, hr, hj1, hji, rfl⟩))))

/-- `threeHeapRuleset5` adjacency is preserved by `swap23`. -/
theorem threeHeapRuleset5_adj_swap23 {p q : ℕ × ℕ × ℕ} (h : threeHeapRuleset5.Adj p q) :
    threeHeapRuleset5.Adj (swap23 p) (swap23 q) := by
  rcases p with ⟨x, y, z⟩
  rcases threeHeapRuleset5_adj_iff.mp h with
    ⟨i, j, hi2, hip, hr, hj1, hji, rfl⟩ | ⟨i, j, hi2, hip, hr, hj1, hji, rfl⟩ |
    ⟨i, j, hi2, hip, hr, hj1, hji, rfl⟩ | ⟨i, j, hi2, hip, hr, hj1, hji, rfl⟩ |
    ⟨i, j, hi2, hip, hr, hj1, hji, rfl⟩ | ⟨i, j, hi2, hip, hr, hj1, hji, rfl⟩ <;>
    simp only [threeHeapRuleset5_adj_iff, swap23_mk]
  · exact .inr (.inl ⟨i, j, hi2, hip, hr, hj1, hji, rfl⟩)
  · exact .inl ⟨i, j, hi2, hip, hr, hj1, hji, rfl⟩
  · exact .inr (.inr (.inr (.inr (.inl ⟨i, j, hi2, hip, hr, hj1, hji, rfl⟩))))
  · exact .inr (.inr (.inr (.inr (.inr ⟨i, j, hi2, hip, hr, hj1, hji, rfl⟩))))
  · exact .inr (.inr (.inl ⟨i, j, hi2, hip, hr, hj1, hji, rfl⟩))
  · exact .inr (.inr (.inr (.inl ⟨i, j, hi2, hip, hr, hj1, hji, rfl⟩)))

/-- Every move in `threeHeapRuleset5` strictly decreases the total token count. -/
theorem sum_lt_sum_of_threeHeapRuleset5_adj {p q : ℕ × ℕ × ℕ} (h : threeHeapRuleset5.Adj p q) :
    q.1 + q.2.1 + q.2.2 < p.1 + p.2.1 + p.2.2 := by
  rcases threeHeapRuleset5_adj_iff.mp h with h | h | h | h | h | h <;>
    rcases h with ⟨_, _, _, _, _, _, _, rfl⟩ <;> dsimp only <;> omega

/-- The reverse move relation of `threeHeapRuleset5` is well-founded. -/
theorem threeHeapRuleset5_wellFounded_flip : WellFounded (flip threeHeapRuleset5.Adj) :=
  Digraph.wellFounded_flip_of_measure (f := fun t : ℕ × ℕ × ℕ ↦ t.1 + t.2.1 + t.2.2)
    sum_lt_sum_of_threeHeapRuleset5_adj

/-- `threeHeapRuleset5` is out-locally finite. -/
theorem threeHeapRuleset5_isOutLocallyFinite : threeHeapRuleset5.IsOutLocallyFinite :=
  isOutLocallyFinite_of_sum_lt sum_lt_sum_of_threeHeapRuleset5_adj

/-- Literal sorted candidate set stated in the source for `threeHeapRuleset5`:
`{p | p.2.2 ≤ 1} ∪ {(0, 0, z) | z ≥ 0} ∪ {(1, y, y) | y ≥ 1} ∪ {(1, 1, 2)} ∪
{(x, x, 2 * x - 1) | x ≥ 1}` (omits `(a, a, a)` for `a ≥ 2`). -/
def ruleset5PSetPaperSorted : Set (ℕ × ℕ × ℕ) :=
  {p | p.2.2 ≤ 1 ∨ (p.1 = 0 ∧ p.2.1 = 0) ∨ (p.1 = 1 ∧ 1 ≤ p.2.1 ∧ p.2.1 = p.2.2) ∨
    p = (1, 1, 2) ∨ (1 ≤ p.1 ∧ p.1 = p.2.1 ∧ p.2.2 = 2 * p.1 - 1)}

/-- Definitional unfolding of `ruleset5PSetPaperSorted`. -/
lemma ruleset5PSetPaperSorted_def :
    ruleset5PSetPaperSorted =
      {p | p.2.2 ≤ 1 ∨ (p.1 = 0 ∧ p.2.1 = 0) ∨ (p.1 = 1 ∧ 1 ≤ p.2.1 ∧ p.2.1 = p.2.2) ∨
        p = (1, 1, 2) ∨ (1 ≤ p.1 ∧ p.1 = p.2.1 ∧ p.2.2 = 2 * p.1 - 1)} := by rfl

/-- Membership characterization for `ruleset5PSetPaperSorted`. -/
@[simp]
theorem mem_ruleset5PSetPaperSorted_iff {p : ℕ × ℕ × ℕ} :
    p ∈ ruleset5PSetPaperSorted ↔
      p.2.2 ≤ 1 ∨ (p.1 = 0 ∧ p.2.1 = 0) ∨ (p.1 = 1 ∧ 1 ≤ p.2.1 ∧ p.2.1 = p.2.2) ∨
        p = (1, 1, 2) ∨ (1 ≤ p.1 ∧ p.1 = p.2.1 ∧ p.2.2 = 2 * p.1 - 1) := by rfl

/-- Sharp repaired sorted P-position set for `threeHeapRuleset5`, adjoining equal triples
`(a, a, a)` with `2 ≤ a`. -/
def ruleset5PSetRepairedSorted : Set (ℕ × ℕ × ℕ) :=
  ruleset5PSetPaperSorted ∪ {p | 2 ≤ p.1 ∧ p.1 = p.2.1 ∧ p.2.1 = p.2.2}

/-- Definitional unfolding of `ruleset5PSetRepairedSorted`. -/
lemma ruleset5PSetRepairedSorted_def :
    ruleset5PSetRepairedSorted =
      ruleset5PSetPaperSorted ∪ {p | 2 ≤ p.1 ∧ p.1 = p.2.1 ∧ p.2.1 = p.2.2} := by rfl

/-- Membership characterization for `ruleset5PSetRepairedSorted`. -/
@[simp]
theorem mem_ruleset5PSetRepairedSorted_iff {p : ℕ × ℕ × ℕ} :
    p ∈ ruleset5PSetRepairedSorted ↔
      p.2.2 ≤ 1 ∨ (p.1 = 0 ∧ p.2.1 = 0) ∨ (p.1 = 1 ∧ 1 ≤ p.2.1 ∧ p.2.1 = p.2.2) ∨
        p = (1, 1, 2) ∨ (1 ≤ p.1 ∧ p.1 = p.2.1 ∧ p.2.2 = 2 * p.1 - 1) ∨
        (2 ≤ p.1 ∧ p.1 = p.2.1 ∧ p.2.1 = p.2.2) := by
  rw [ruleset5PSetRepairedSorted_def, Set.mem_union, mem_ruleset5PSetPaperSorted_iff,
    Set.mem_ofPred_eq]
  tauto

private lemma r5_notMem_strict {a b c : ℕ} (hab : a < b) (hbc : b < c) (hb2 : 2 ≤ b) :
    (a, b, c) ∉ ruleset5PSetRepairedSorted := by
  simp only [mem_ruleset5PSetRepairedSorted_iff, Prod.mk.injEq]; omega

private lemma r5_notMem_of_lt_fst {a b c : ℕ} (hab : a < b) (hbc : b ≤ c) (ha2 : 2 ≤ a) :
    (a, b, c) ∉ ruleset5PSetRepairedSorted := by
  simp only [mem_ruleset5PSetRepairedSorted_iff, Prod.mk.injEq]; omega

private lemma ruleset5_stable_one_yy {y i j : ℕ} (hy2 : 2 ≤ y) (hiy : i ≤ y) (hj1 : 1 ≤ j)
    (hji : j < i) : sort3 (1 + j, y - i, y) ∉ ruleset5PSetRepairedSorted := by
  by_cases hle : 1 + j ≤ y - i
  · rw [sort3_of_mono hle (by omega)]; simp [Prod.mk.injEq]; omega
  · rw [sort3_of_yxz (by omega) (by omega)]; simp [Prod.mk.injEq]; omega

private lemma ruleset5_stable_one_yy_top {y i j : ℕ} (hy2 : 2 ≤ y) (hiy : i ≤ y) (hj1 : 1 ≤ j)
    (hji : j < i) : sort3 (1, y - i, y + j) ∉ ruleset5PSetRepairedSorted := by
  by_cases hle : y - i = 0
  · rw [sort3_of_yxz (by omega) (by omega)]; simp [Prod.mk.injEq]; omega
  · rw [sort3_of_mono (by omega) (by omega)]; simp [Prod.mk.injEq]; omega

private lemma ruleset5_stable_double_top {x i j : ℕ} (hx2 : 2 ≤ x) (hj1 : 1 ≤ j) (hji : j < i) :
    sort3 (x + j, x, 2 * x - 1 - i) ∉ ruleset5PSetRepairedSorted := by
  rcases le_or_gt (2 * x - 1 - i) x with h1 | h1
  · rw [sort3_of_zyx h1 (by omega)]
    simp only [mem_ruleset5PSetRepairedSorted_iff, Prod.mk.injEq]; omega
  · rcases le_or_gt (2 * x - 1 - i) (x + j) with h2 | h2
    · rw [sort3_of_yzx (by omega) h2]; exact r5_notMem_of_lt_fst (by omega) h2 hx2
    · rw [sort3_of_yxz (by omega) (by omega)]; exact r5_notMem_of_lt_fst (by omega) (by omega) hx2

private lemma ruleset5_stable {x y z : ℕ} (_ : x ≤ y) (_ : y ≤ z)
    (hx : (x, y, z) ∈ ruleset5PSetRepairedSorted) (q : ℕ × ℕ × ℕ)
    (hadj : threeHeapRuleset5.Adj (x, y, z) q) : sort3 q ∉ ruleset5PSetRepairedSorted := by
  rcases mem_ruleset5PSetRepairedSorted_iff.mp hx with
    hz1 | ⟨hx0, hy0⟩ | ⟨hx1, hy1, hyz⟩ | h112 | ⟨hx1, hxy, hz⟩ | ⟨hx2, hxy, hyz⟩
  · rcases threeHeapRuleset5_adj_iff.mp hadj with h | h | h | h | h | h <;>
      rcases h with ⟨_, _, _, _, _, _, _, _⟩ <;> dsimp only at * <;> omega
  · dsimp only at hx0 hy0; subst hx0 hy0
    rcases threeHeapRuleset5_adj_iff.mp hadj with h | h | h | h | h | h <;>
      rcases h with ⟨_, _, _, _, _, _, _, _⟩ <;> dsimp only at * <;> omega
  · dsimp only at hx1 hy1 hyz; subst hx1 hyz
    rcases threeHeapRuleset5_adj_iff.mp hadj with
      ⟨i, j, hi2, hip, hr, hj1, hji, rfl⟩ | ⟨i, j, hi2, hip, hr, hj1, hji, rfl⟩ |
      ⟨i, j, hi2, hip, hr, hj1, hji, rfl⟩ | ⟨i, j, hi2, hip, hr, hj1, hji, rfl⟩ |
      ⟨i, j, hi2, hip, hr, hj1, hji, rfl⟩ | ⟨i, j, hi2, hip, hr, hj1, hji, rfl⟩ <;>
      dsimp only at * <;> try omega
    · exact ruleset5_stable_one_yy (by omega) hip hj1 hji
    · exact ruleset5_stable_one_yy_top (by omega) hip hj1 hji
    · rw [← sort3_swap23, swap23_mk]; exact ruleset5_stable_one_yy (by omega) hip hj1 hji
    · rw [← sort3_swap23, swap23_mk]; exact ruleset5_stable_one_yy_top (by omega) hip hj1 hji
  · simp only [Prod.mk.injEq] at h112; rcases h112 with ⟨rfl, rfl, rfl⟩
    rcases threeHeapRuleset5_adj_iff.mp hadj with
      ⟨i, j, hi2, hip, hr, hj1, hji, rfl⟩ | ⟨i, j, hi2, hip, hr, hj1, hji, rfl⟩ |
      ⟨i, j, hi2, hip, hr, hj1, hji, rfl⟩ | ⟨i, j, hi2, hip, hr, hj1, hji, rfl⟩ |
      ⟨i, j, hi2, hip, hr, hj1, hji, rfl⟩ | ⟨i, j, hi2, hip, hr, hj1, hji, rfl⟩ <;>
      dsimp only at * <;> try omega
    · rw [sort3_of_zyx (by omega) (by omega)]
      simp only [mem_ruleset5PSetRepairedSorted_iff, Prod.mk.injEq]; omega
    · rw [sort3_of_zxy (by omega) (by omega)]
      simp only [mem_ruleset5PSetRepairedSorted_iff, Prod.mk.injEq]; omega
  · dsimp only at hx1 hxy hz; subst hxy hz
    rcases (by omega : 2 ≤ x ∨ x = 1) with hx2 | rfl
    · rcases threeHeapRuleset5_adj_iff.mp hadj with
        ⟨i, j, hi2, hip, hr, hj1, hji, rfl⟩ | ⟨i, j, hi2, hip, hr, hj1, hji, rfl⟩ |
        ⟨i, j, hi2, hip, hr, hj1, hji, rfl⟩ | ⟨i, j, hi2, hip, hr, hj1, hji, rfl⟩ |
        ⟨i, j, hi2, hip, hr, hj1, hji, rfl⟩ | ⟨i, j, hi2, hip, hr, hj1, hji, rfl⟩ <;>
        dsimp only at *
      · rw [sort3_of_mono (by omega) (by omega)]
        simp only [mem_ruleset5PSetRepairedSorted_iff, Prod.mk.injEq]; omega
      · rw [sort3_of_mono (by omega) (by omega)]; exact r5_notMem_strict (by omega) (by omega) hx2
      · rw [← sort3_swap12, swap12_mk, sort3_of_mono (by omega) (by omega)]
        simp only [mem_ruleset5PSetRepairedSorted_iff, Prod.mk.injEq]; omega
      · rw [← sort3_swap12, swap12_mk, sort3_of_mono (by omega) (by omega)]
        exact r5_notMem_strict (by omega) (by omega) hx2
      · exact ruleset5_stable_double_top hx2 hj1 hji
      · rw [← sort3_swap12, swap12_mk]; exact ruleset5_stable_double_top hx2 hj1 hji
    · rcases threeHeapRuleset5_adj_iff.mp hadj with h | h | h | h | h | h <;>
        rcases h with ⟨_, _, _, _, _, _, _, _⟩ <;> dsimp only at * <;> omega
  · dsimp only at hx2 hxy hyz; subst hxy hyz
    rcases threeHeapRuleset5_adj_iff.mp hadj with
      ⟨i, j, hi2, hip, _, hj1, hji, rfl⟩ | ⟨i, j, hi2, hip, _, hj1, hji, rfl⟩ |
      ⟨i, j, hi2, hip, _, hj1, hji, rfl⟩ | ⟨i, j, hi2, hip, _, hj1, hji, rfl⟩ |
      ⟨i, j, hi2, hip, _, hj1, hji, rfl⟩ | ⟨i, j, hi2, hip, _, hj1, hji, rfl⟩ <;>
      dsimp only at *
    · rw [sort3_of_xzy (by omega) (by omega)]; exact r5_notMem_strict (by omega) (by omega) hx2
    · rw [sort3_of_mono (by omega) (by omega)]; exact r5_notMem_strict (by omega) (by omega) hx2
    · rw [sort3_of_yzx (by omega) (by omega)]; exact r5_notMem_strict (by omega) (by omega) hx2
    · rw [sort3_of_yxz (by omega) (by omega)]; exact r5_notMem_strict (by omega) (by omega) hx2
    · rw [sort3_of_zyx (by omega) (by omega)]; exact r5_notMem_strict (by omega) (by omega) hx2
    · rw [sort3_of_zxy (by omega) (by omega)]; exact r5_notMem_strict (by omega) (by omega) hx2

private lemma ruleset5_dom {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (hnot : (x, y, z) ∉ ruleset5PSetRepairedSorted) :
    ∃ q : ℕ × ℕ × ℕ, threeHeapRuleset5.Adj (x, y, z) q ∧
      sort3 q ∈ ruleset5PSetRepairedSorted := by
  simp only [mem_ruleset5PSetRepairedSorted_iff, Prod.mk.injEq, not_or, not_and] at hnot
  rcases hnot with ⟨hz2, hx0y, hx1y, h112, hdouble, htriple⟩
  by_cases hx0 : x = 0
  · subst hx0
    refine ⟨(0, y + 1, 0), threeHeapRuleset5_adj_iff.mpr (.inr (.inr (.inr (.inr (.inr
      ⟨z, 1, by omega, le_rfl, by have := hx0y rfl; dsimp only; omega, le_rfl, by omega,
        by simp⟩))))), ?_⟩
    rw [sort3_of_zxy (by omega) (by omega)]; simp
  · by_cases hx1 : x = 1
    · subst hx1
      have hyz' : y < z := hyz.lt_of_ne (hx1y rfl (by omega))
      by_cases hy1 : y = 1
      · subst hy1
        refine ⟨(1, 2, 1), threeHeapRuleset5_adj_iff.mpr (.inr (.inr (.inr (.inr (.inr
          ⟨z - 1, 1, by have := mt (h112 rfl rfl); omega, by dsimp only; omega, le_rfl, le_rfl,
            by omega, by simp [Prod.mk.injEq]; omega⟩))))), ?_⟩
        rw [sort3_of_xzy (by omega) (by omega)]; simp
      · refine ⟨(y, y, 1), threeHeapRuleset5_adj_iff.mpr (.inr (.inr (.inr (.inr (.inl
          ⟨z - 1, y - 1, by omega, by dsimp only; omega, le_rfl, by omega, by omega,
            by simp [Prod.mk.injEq]; omega⟩))))), ?_⟩
        rw [sort3_of_zyx (by omega) (by omega)]; simp; omega
    · rcases Nat.lt_or_eq_of_le hxy with hlt | rfl
      · refine ⟨(y, y, 1), threeHeapRuleset5_adj_iff.mpr (.inr (.inr (.inr (.inr (.inl
          ⟨z - 1, y - x, by omega, by dsimp only; omega, by dsimp only; omega,
            by omega, by omega, by simp [Prod.mk.injEq]; omega⟩))))), ?_⟩
        rw [sort3_of_zyx (by omega) (by omega)]; simp; omega
      · have hxz : x < z := hyz.lt_of_ne (htriple (by omega) rfl)
        rcases lt_or_gt_of_ne (hdouble (by omega) rfl) with hsmall | hbig
        · refine ⟨(1, z, z), threeHeapRuleset5_adj_iff.mpr (.inl
            ⟨x - 1, z - x, by omega, by dsimp only; omega, by dsimp only; omega,
              by omega, by omega, by simp [Prod.mk.injEq]; omega⟩), ?_⟩
          rw [sort3_of_mono (by omega) (by omega)]; simp; omega
        · refine ⟨(2 * x - 1, x, x), threeHeapRuleset5_adj_iff.mpr (.inr (.inr (.inr (.inr (.inl
            ⟨z - x, x - 1, by omega, by dsimp only; omega, by dsimp only; omega,
              by omega, by omega, by simp [Prod.mk.injEq]; omega⟩))))), ?_⟩
          rw [sort3_of_yzx (by omega) (by omega)]; simp; omega

/-- Sharp repaired characterization of normal-play P-positions of `threeHeapRuleset5`. -/
theorem thm_ruleset5_repaired (t : ℕ × ℕ × ℕ) :
    threeHeapRuleset5.IsPPosition threeHeapRuleset5_wellFounded_flip t ↔
      sort3 t ∈ ruleset5PSetRepairedSorted :=
  isPPosition_symSet_of_sorted threeHeapRuleset5_wellFounded_flip
    threeHeapRuleset5_adj_swap12 threeHeapRuleset5_adj_swap23
    ruleset5PSetRepairedSorted ruleset5_stable ruleset5_dom t

/-- Every equal triple `(a, a, a)` with `2 ≤ a` is a normal-play P-position of
`threeHeapRuleset5` (omitted from the literal source formula). -/
theorem threeHeapRuleset5_isPPosition_triple {a : ℕ} (ha : 2 ≤ a) :
    threeHeapRuleset5.IsPPosition threeHeapRuleset5_wellFounded_flip (a, a, a) := by
  rw [thm_ruleset5_repaired, sort3_of_mono le_rfl le_rfl]
  exact mem_ruleset5PSetRepairedSorted_iff.mpr (.inr (.inr (.inr (.inr (.inr ⟨ha, rfl, rfl⟩)))))

/-- Disproof of the literal source P-position formula for `threeHeapRuleset5`: `(2, 2, 2)` is a
P-position yet does not lie in `ruleset5PSetPaperSorted`. -/
theorem not_thm_ruleset5_literal :
    ¬ (∀ t : ℕ × ℕ × ℕ,
      threeHeapRuleset5.IsPPosition threeHeapRuleset5_wellFounded_flip t ↔
        sort3 t ∈ ruleset5PSetPaperSorted) := by
  intro h
  have hp := (h (2, 2, 2)).mp (threeHeapRuleset5_isPPosition_triple le_rfl)
  rw [sort3_of_mono le_rfl le_rfl] at hp
  simp only [mem_ruleset5PSetPaperSorted_iff, Prod.mk.injEq] at hp; omega

end Ruleset5

/-! ### Ruleset (6): Positive-triple move, universal impossibility, sink and removal -/

section Ruleset6

/-- Transition relation on three positive heaps for **Ruleset (6)**: when `0 < t.1`, `0 < t.2.1`,
and `0 < t.2.2`, take `2 ≤ i` tokens from one heap and return `1 ≤ j` and `1 ≤ k` tokens with
`j + k < i` to the other two heaps. -/
def threePositiveHeapRuleset6Adj (t q : ℕ × ℕ × ℕ) : Prop :=
  0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧
    ((∃ i j k : ℕ, 2 ≤ i ∧ i ≤ t.1 ∧ 1 ≤ j ∧ 1 ≤ k ∧ j + k < i ∧
        q = (t.1 - i, t.2.1 + j, t.2.2 + k)) ∨
     (∃ i j k : ℕ, 2 ≤ i ∧ i ≤ t.2.1 ∧ 1 ≤ j ∧ 1 ≤ k ∧ j + k < i ∧
        q = (t.1 + j, t.2.1 - i, t.2.2 + k)) ∨
     (∃ i j k : ℕ, 2 ≤ i ∧ i ≤ t.2.2 ∧ 1 ≤ j ∧ 1 ≤ k ∧ j + k < i ∧
        q = (t.1 + j, t.2.1 + k, t.2.2 - i)))

/-- Definitional unfolding of `threePositiveHeapRuleset6Adj`. -/
lemma threePositiveHeapRuleset6Adj_def :
    threePositiveHeapRuleset6Adj =
      fun t q ↦
        0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧
          ((∃ i j k : ℕ, 2 ≤ i ∧ i ≤ t.1 ∧ 1 ≤ j ∧ 1 ≤ k ∧ j + k < i ∧
              q = (t.1 - i, t.2.1 + j, t.2.2 + k)) ∨
           (∃ i j k : ℕ, 2 ≤ i ∧ i ≤ t.2.1 ∧ 1 ≤ j ∧ 1 ≤ k ∧ j + k < i ∧
              q = (t.1 + j, t.2.1 - i, t.2.2 + k)) ∨
           (∃ i j k : ℕ, 2 ≤ i ∧ i ≤ t.2.2 ∧ 1 ≤ j ∧ 1 ≤ k ∧ j + k < i ∧
              q = (t.1 + j, t.2.1 + k, t.2.2 - i))) := by rfl

/-- Pointwise characterization of `threePositiveHeapRuleset6Adj`. -/
@[simp]
theorem threePositiveHeapRuleset6Adj_apply (t q : ℕ × ℕ × ℕ) :
    threePositiveHeapRuleset6Adj t q ↔
      0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧
        ((∃ i j k : ℕ, 2 ≤ i ∧ i ≤ t.1 ∧ 1 ≤ j ∧ 1 ≤ k ∧ j + k < i ∧
            q = (t.1 - i, t.2.1 + j, t.2.2 + k)) ∨
         (∃ i j k : ℕ, 2 ≤ i ∧ i ≤ t.2.1 ∧ 1 ≤ j ∧ 1 ≤ k ∧ j + k < i ∧
            q = (t.1 + j, t.2.1 - i, t.2.2 + k)) ∨
         (∃ i j k : ℕ, 2 ≤ i ∧ i ≤ t.2.2 ∧ 1 ≤ j ∧ 1 ≤ k ∧ j + k < i ∧
            q = (t.1 + j, t.2.1 + k, t.2.2 - i))) := by rfl

/-- `threePositiveHeapRuleset6Adj` is preserved by `swap12`. -/
theorem threePositiveHeapRuleset6Adj_swap12 {p q : ℕ × ℕ × ℕ}
    (h : threePositiveHeapRuleset6Adj p q) :
    threePositiveHeapRuleset6Adj (swap12 p) (swap12 q) := by
  rcases p with ⟨x, y, z⟩
  rcases (threePositiveHeapRuleset6Adj_apply _ _).mp h with
    ⟨hp1, hp2, hp3,
      ⟨i, j, k, hi2, hip, hj1, hk1, hjk, rfl⟩ |
      ⟨i, j, k, hi2, hip, hj1, hk1, hjk, rfl⟩ |
      ⟨i, j, k, hi2, hip, hj1, hk1, hjk, rfl⟩⟩ <;>
    simp only [threePositiveHeapRuleset6Adj_apply, swap12_mk]
  · exact ⟨hp2, hp1, hp3, .inr (.inl ⟨i, j, k, hi2, hip, hj1, hk1, hjk, rfl⟩)⟩
  · exact ⟨hp2, hp1, hp3, .inl ⟨i, j, k, hi2, hip, hj1, hk1, hjk, rfl⟩⟩
  · exact ⟨hp2, hp1, hp3, .inr (.inr ⟨i, k, j, hi2, hip, hk1, hj1, by omega, rfl⟩)⟩

/-- `threePositiveHeapRuleset6Adj` is preserved by `swap23`. -/
theorem threePositiveHeapRuleset6Adj_swap23 {p q : ℕ × ℕ × ℕ}
    (h : threePositiveHeapRuleset6Adj p q) :
    threePositiveHeapRuleset6Adj (swap23 p) (swap23 q) := by
  rcases p with ⟨x, y, z⟩
  rcases (threePositiveHeapRuleset6Adj_apply _ _).mp h with
    ⟨hp1, hp2, hp3,
      ⟨i, j, k, hi2, hip, hj1, hk1, hjk, rfl⟩ |
      ⟨i, j, k, hi2, hip, hj1, hk1, hjk, rfl⟩ |
      ⟨i, j, k, hi2, hip, hj1, hk1, hjk, rfl⟩⟩ <;>
    simp only [threePositiveHeapRuleset6Adj_apply, swap23_mk]
  · exact ⟨hp1, hp3, hp2, .inl ⟨i, k, j, hi2, hip, hk1, hj1, by omega, rfl⟩⟩
  · exact ⟨hp1, hp3, hp2, .inr (.inr ⟨i, j, k, hi2, hip, hj1, hk1, hjk, rfl⟩)⟩
  · exact ⟨hp1, hp3, hp2, .inr (.inl ⟨i, j, k, hi2, hip, hj1, hk1, hjk, rfl⟩)⟩

/-- Every move in `threePositiveHeapRuleset6Adj` strictly decreases the total token count. -/
theorem sum_lt_sum_of_threePositiveHeapRuleset6Adj {p q : ℕ × ℕ × ℕ}
    (h : threePositiveHeapRuleset6Adj p q) :
    q.1 + q.2.1 + q.2.2 < p.1 + p.2.1 + p.2.2 := by
  rcases (threePositiveHeapRuleset6Adj_apply _ _).mp h with ⟨_, _, _, h3⟩
  rcases h3 with ⟨_, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, rfl⟩ |
    ⟨_, _, _, _, _, _, _, _, rfl⟩ <;> dsimp only <;> omega

/-- Literal sorted candidate set stated in the source for Ruleset `(6)`:
`{p | p.2.2 ≤ 2} ∪ {(2, 2, 3)} ∪ {(0, 0, z) | z ≥ 0} ∪ {(1, y, y) | y ≥ 1}`. -/
def ruleset6PSetPaperSorted : Set (ℕ × ℕ × ℕ) :=
  {p | p.2.2 ≤ 2 ∨ p = (2, 2, 3) ∨ (p.1 = 0 ∧ p.2.1 = 0) ∨
    (p.1 = 1 ∧ 1 ≤ p.2.1 ∧ p.2.1 = p.2.2)}

/-- Definitional unfolding of `ruleset6PSetPaperSorted`. -/
lemma ruleset6PSetPaperSorted_def :
    ruleset6PSetPaperSorted =
      {p | p.2.2 ≤ 2 ∨ p = (2, 2, 3) ∨ (p.1 = 0 ∧ p.2.1 = 0) ∨
        (p.1 = 1 ∧ 1 ≤ p.2.1 ∧ p.2.1 = p.2.2)} := by rfl

/-- Membership characterization for `ruleset6PSetPaperSorted`. -/
@[simp]
theorem mem_ruleset6PSetPaperSorted_iff {p : ℕ × ℕ × ℕ} :
    p ∈ ruleset6PSetPaperSorted ↔
      p.2.2 ≤ 2 ∨ p = (2, 2, 3) ∨ (p.1 = 0 ∧ p.2.1 = 0) ∨
        (p.1 = 1 ∧ 1 ≤ p.2.1 ∧ p.2.1 = p.2.2) := by rfl

private lemma threePositiveHeap_one_two_three_iff {q : ℕ × ℕ × ℕ} :
    threePositiveHeapRuleset6Adj (1, 2, 3) q ↔ q = (2, 3, 0) := by
  constructor
  · intro hq
    rcases (threePositiveHeapRuleset6Adj_apply _ _).mp hq with
      ⟨_, _, _, ⟨_, _, _, _, hip, _, _, _, rfl⟩ | ⟨_, _, _, _, hip, _, _, _, rfl⟩ |
        ⟨i, j, k, hi2, hip, hj1, hk1, hjk, rfl⟩⟩ <;> dsimp only at hip
    · omega
    · omega
    · obtain ⟨rfl, rfl, rfl⟩ : i = 3 ∧ j = 1 ∧ k = 1 := ⟨by omega, by omega, by omega⟩; rfl
  · rintro rfl; exact (threePositiveHeapRuleset6Adj_apply _ _).mpr ⟨by decide, by decide,
      by decide, .inr (.inr ⟨3, 1, 1, by decide, le_rfl, le_rfl, le_rfl, by decide, rfl⟩)⟩

/-- Universal impossibility theorem for Ruleset `(6)`: for any well-founded game digraph `G`
agreeing with `threePositiveHeapRuleset6Adj` on triples of three positive heaps,
`ruleset6PSetPaperSorted` cannot be the set of sorted P-positions of `G`, because `(1, 2, 3)` has
unique option `(2, 3, 0)` while neither `(1, 2, 3)` nor `sort3 (2, 3, 0) = (0, 2, 3)` belongs to
`ruleset6PSetPaperSorted`. -/
theorem not_thm_ruleset6_forall_wellFounded
    (G : Digraph (ℕ × ℕ × ℕ)) (hwf : WellFounded (flip G.Adj))
    (hpos : ∀ {t q : ℕ × ℕ × ℕ}, 0 < t.1 → 0 < t.2.1 → 0 < t.2.2 →
      (G.Adj t q ↔ threePositiveHeapRuleset6Adj t q)) :
    ¬ (∀ t : ℕ × ℕ × ℕ, G.IsPPosition hwf t ↔ sort3 t ∈ ruleset6PSetPaperSorted) := by
  intro h
  have hn123 : ¬ G.IsPPosition hwf (1, 2, 3) := fun hp ↦ by
    have hm := (h (1, 2, 3)).mp hp; rw [sort3_of_mono (by decide) (by decide)] at hm
    simp only [mem_ruleset6PSetPaperSorted_iff, Prod.mk.injEq] at hm; omega
  have hn230 : ¬ G.IsPPosition hwf (2, 3, 0) := fun hp ↦ by
    have hm := (h (2, 3, 0)).mp hp; rw [sort3_of_zxy (by decide) (by decide)] at hm
    simp only [mem_ruleset6PSetPaperSorted_iff, Prod.mk.injEq] at hm; omega
  refine hn123 (Digraph.isPPosition_iff.mpr fun q hq ↦ ?_)
  have hq' := threePositiveHeap_one_two_three_iff.mp
    ((hpos (by decide) (by decide) (by decide)).mp hq)
  subst hq'; exact hn230

/-- Sink continuation of Ruleset `(6)`: on three positive heaps uses `threePositiveHeapRuleset6Adj`,
and once any heap is `0`, no moves are available. -/
def threeHeapRuleset6Sink : Digraph (ℕ × ℕ × ℕ) where
  Adj := threePositiveHeapRuleset6Adj

/-- Definitional unfolding of `threeHeapRuleset6Sink`. -/
lemma threeHeapRuleset6Sink_def :
    threeHeapRuleset6Sink = ⟨threePositiveHeapRuleset6Adj⟩ := by rfl

/-- Adjacency characterization for `threeHeapRuleset6Sink`. -/
@[simp]
theorem threeHeapRuleset6Sink_adj_iff {p q : ℕ × ℕ × ℕ} :
    threeHeapRuleset6Sink.Adj p q ↔ threePositiveHeapRuleset6Adj p q := by rfl

/-- The reverse move relation of `threeHeapRuleset6Sink` is well-founded. -/
theorem threeHeapRuleset6Sink_wellFounded_flip :
    WellFounded (flip threeHeapRuleset6Sink.Adj) :=
  Digraph.wellFounded_flip_of_measure (f := fun t : ℕ × ℕ × ℕ ↦ t.1 + t.2.1 + t.2.2)
    sum_lt_sum_of_threePositiveHeapRuleset6Adj

/-- `threeHeapRuleset6Sink` is out-locally finite. -/
theorem threeHeapRuleset6Sink_isOutLocallyFinite : threeHeapRuleset6Sink.IsOutLocallyFinite :=
  isOutLocallyFinite_of_sum_lt sum_lt_sum_of_threePositiveHeapRuleset6Adj

/-- On triples with three positive heaps, `threeHeapRuleset6Sink` matches
`threePositiveHeapRuleset6Adj`. -/
theorem threeHeapRuleset6Sink_matches_positive {t q : ℕ × ℕ × ℕ}
    (_ : 0 < t.1) (_ : 0 < t.2.1) (_ : 0 < t.2.2) :
    threeHeapRuleset6Sink.Adj t q ↔ threePositiveHeapRuleset6Adj t q := by rfl

private lemma ruleset6Sink_stable {x y z : ℕ} (_ : x ≤ y) (_ : y ≤ z)
    (hx : (x, y, z) ∈ {p : ℕ × ℕ × ℕ | p.1 = 0 ∨ p.2.2 ≤ 2}) (q : ℕ × ℕ × ℕ)
    (hadj : threeHeapRuleset6Sink.Adj (x, y, z) q) :
    sort3 q ∉ {p : ℕ × ℕ × ℕ | p.1 = 0 ∨ p.2.2 ≤ 2} := by
  simp only [Set.mem_ofPred_eq] at hx
  rcases (threePositiveHeapRuleset6Adj_apply _ _).mp hadj with
    ⟨hxpos, _, _, ⟨_, _, _, _, hip, _, _, _, _⟩ | ⟨_, _, _, _, hip, _, _, _, _⟩ |
      ⟨_, _, _, _, hip, _, _, _, _⟩⟩ <;>
    dsimp only at hxpos hip <;> rcases hx with rfl | hz2 <;> omega

private lemma ruleset6Sink_dom {x y z : ℕ} (hxy : x ≤ y) (_ : y ≤ z)
    (hnot : (x, y, z) ∉ {p : ℕ × ℕ × ℕ | p.1 = 0 ∨ p.2.2 ≤ 2}) :
    ∃ q : ℕ × ℕ × ℕ, threeHeapRuleset6Sink.Adj (x, y, z) q ∧
      sort3 q ∈ {p : ℕ × ℕ × ℕ | p.1 = 0 ∨ p.2.2 ≤ 2} := by
  simp only [Set.mem_ofPred_eq, not_or] at hnot
  refine ⟨(x + 1, y + 1, 0), (threePositiveHeapRuleset6Adj_apply _ _).mpr
    ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
      .inr (.inr ⟨z, 1, 1, by omega, le_rfl, le_rfl, le_rfl, by omega, by simp⟩)⟩, ?_⟩
  rw [sort3_of_zxy (by omega) (by omega)]; exact .inl rfl

/-- Characterization of normal-play P-positions of `threeHeapRuleset6Sink`: a position is a
P-position if and only if its minimum heap is `0` or its maximum heap is at most `2`. -/
theorem thm_ruleset6Sink (t : ℕ × ℕ × ℕ) :
    threeHeapRuleset6Sink.IsPPosition threeHeapRuleset6Sink_wellFounded_flip t ↔
      (sort3 t).1 = 0 ∨ (sort3 t).2.2 ≤ 2 :=
  isPPosition_symSet_of_sorted threeHeapRuleset6Sink_wellFounded_flip
    threePositiveHeapRuleset6Adj_swap12 threePositiveHeapRuleset6Adj_swap23
    {p : ℕ × ℕ × ℕ | p.1 = 0 ∨ p.2.2 ≤ 2} ruleset6Sink_stable ruleset6Sink_dom t

/-- Two-heap removal continuation of Ruleset `(6)`: on three positive heaps uses
`threePositiveHeapRuleset6Adj`, and once at least one heap is `0`, the remaining positive heaps
play two-heap removal Triangular Nim as in `threeHeapRuleset5`. -/
def threeHeapRuleset6Removal : Digraph (ℕ × ℕ × ℕ) where
  Adj p q :=
    threePositiveHeapRuleset6Adj p q ∨
      ((p.1 = 0 ∨ p.2.1 = 0 ∨ p.2.2 = 0) ∧ threeHeapRuleset5.Adj p q)

/-- Definitional unfolding of `threeHeapRuleset6Removal`. -/
lemma threeHeapRuleset6Removal_def :
    threeHeapRuleset6Removal =
      ⟨fun p q ↦
        threePositiveHeapRuleset6Adj p q ∨
          ((p.1 = 0 ∨ p.2.1 = 0 ∨ p.2.2 = 0) ∧ threeHeapRuleset5.Adj p q)⟩ := by rfl

/-- Adjacency characterization for `threeHeapRuleset6Removal`. -/
@[simp]
theorem threeHeapRuleset6Removal_adj_iff {p q : ℕ × ℕ × ℕ} :
    threeHeapRuleset6Removal.Adj p q ↔
      threePositiveHeapRuleset6Adj p q ∨
        ((p.1 = 0 ∨ p.2.1 = 0 ∨ p.2.2 = 0) ∧ threeHeapRuleset5.Adj p q) := by rfl

/-- `threeHeapRuleset6Removal` adjacency is preserved by `swap12`. -/
theorem threeHeapRuleset6Removal_adj_swap12 {p q : ℕ × ℕ × ℕ}
    (h : threeHeapRuleset6Removal.Adj p q) :
    threeHeapRuleset6Removal.Adj (swap12 p) (swap12 q) := by
  rcases threeHeapRuleset6Removal_adj_iff.mp h with h6 | ⟨hz, h5⟩
  · exact threeHeapRuleset6Removal_adj_iff.mpr (.inl (threePositiveHeapRuleset6Adj_swap12 h6))
  · refine threeHeapRuleset6Removal_adj_iff.mpr (.inr ⟨?_, threeHeapRuleset5_adj_swap12 h5⟩)
    rcases p with ⟨x, y, z⟩
    simpa only [swap12_mk] using hz.elim (fun h1 ↦ .inr (.inl h1))
      (fun h23 ↦ h23.elim (fun h2 ↦ .inl h2) (fun h3 ↦ .inr (.inr h3)))

/-- `threeHeapRuleset6Removal` adjacency is preserved by `swap23`. -/
theorem threeHeapRuleset6Removal_adj_swap23 {p q : ℕ × ℕ × ℕ}
    (h : threeHeapRuleset6Removal.Adj p q) :
    threeHeapRuleset6Removal.Adj (swap23 p) (swap23 q) := by
  rcases threeHeapRuleset6Removal_adj_iff.mp h with h6 | ⟨hz, h5⟩
  · exact threeHeapRuleset6Removal_adj_iff.mpr (.inl (threePositiveHeapRuleset6Adj_swap23 h6))
  · refine threeHeapRuleset6Removal_adj_iff.mpr (.inr ⟨?_, threeHeapRuleset5_adj_swap23 h5⟩)
    rcases p with ⟨x, y, z⟩
    simpa only [swap23_mk] using hz.elim (fun h1 ↦ .inl h1)
      (fun h23 ↦ h23.elim (fun h2 ↦ .inr (.inr h2)) (fun h3 ↦ .inr (.inl h3)))

/-- The reverse move relation of `threeHeapRuleset6Removal` is well-founded. -/
theorem threeHeapRuleset6Removal_wellFounded_flip :
    WellFounded (flip threeHeapRuleset6Removal.Adj) :=
  Digraph.wellFounded_flip_of_measure (f := fun t : ℕ × ℕ × ℕ ↦ t.1 + t.2.1 + t.2.2) fun h ↦ by
    rcases threeHeapRuleset6Removal_adj_iff.mp h with h6 | ⟨_, h5⟩
    · exact sum_lt_sum_of_threePositiveHeapRuleset6Adj h6
    · exact sum_lt_sum_of_threeHeapRuleset5_adj h5

/-- `threeHeapRuleset6Removal` is out-locally finite. -/
theorem threeHeapRuleset6Removal_isOutLocallyFinite :
    threeHeapRuleset6Removal.IsOutLocallyFinite :=
  isOutLocallyFinite_of_sum_lt fun h ↦ by
    rcases threeHeapRuleset6Removal_adj_iff.mp h with h6 | ⟨_, h5⟩
    · exact sum_lt_sum_of_threePositiveHeapRuleset6Adj h6
    · exact sum_lt_sum_of_threeHeapRuleset5_adj h5

/-- On triples with three positive heaps, `threeHeapRuleset6Removal` matches
`threePositiveHeapRuleset6Adj`. -/
theorem threeHeapRuleset6Removal_matches_positive {t q : ℕ × ℕ × ℕ}
    (ht1 : 0 < t.1) (ht2 : 0 < t.2.1) (ht3 : 0 < t.2.2) :
    threeHeapRuleset6Removal.Adj t q ↔ threePositiveHeapRuleset6Adj t q := by
  constructor
  · rintro (h6 | ⟨hz, _⟩); exacts [h6, by omega]
  · exact fun h6 ↦ .inl h6

private lemma threeHeapRuleset6Removal_isPPosition_single (a : ℕ) :
    threeHeapRuleset6Removal.IsPPosition threeHeapRuleset6Removal_wellFounded_flip (a, 0, 0) := by
  refine Digraph.isPPosition_of_isSink (Digraph.isSink_iff.mpr fun q hq ↦ ?_)
  rcases threeHeapRuleset6Removal_adj_iff.mp hq with h6 | ⟨_, h5⟩
  · rcases (threePositiveHeapRuleset6Adj_apply _ _).mp h6 with ⟨_, hp2, _, _⟩
    dsimp only at hp2; omega
  · rcases threeHeapRuleset5_adj_iff.mp h5 with h | h | h | h | h | h <;>
      rcases h with ⟨_, _, _, _, _, _, _, _⟩ <;> dsimp only at * <;> omega

private lemma threeHeapRuleset6Removal_not_isPPosition_pos_pos_zero {a b : ℕ}
    (ha : 1 ≤ a) (hb : 2 ≤ b) :
    ¬ threeHeapRuleset6Removal.IsPPosition threeHeapRuleset6Removal_wellFounded_flip (a, b, 0) := by
  intro hp
  have hadj : threeHeapRuleset6Removal.Adj (a, b, 0) (a + 1, 0, 0) :=
    threeHeapRuleset6Removal_adj_iff.mpr (.inr ⟨.inr (.inr rfl),
      threeHeapRuleset5_adj_iff.mpr (.inr (.inr (.inl ⟨b, 1, hb, le_rfl, ha, le_rfl,
        by omega, by simp⟩)))⟩)
  exact Digraph.isPPosition_iff.mp hp (a + 1, 0, 0) hadj
    (threeHeapRuleset6Removal_isPPosition_single (a + 1))

/-- Under `threeHeapRuleset6Removal`, `(1, 2, 3)` is a normal-play P-position (despite being
absent from `ruleset6PSetPaperSorted`). -/
theorem threeHeapRuleset6Removal_isPPosition_one_two_three :
    threeHeapRuleset6Removal.IsPPosition threeHeapRuleset6Removal_wellFounded_flip (1, 2, 3) := by
  refine Digraph.isPPosition_iff.mpr fun q hq ↦ ?_
  have hq' := threePositiveHeap_one_two_three_iff.mp
    ((threeHeapRuleset6Removal_matches_positive (by decide) (by decide) (by decide)).mp hq)
  subst hq'; exact threeHeapRuleset6Removal_not_isPPosition_pos_pos_zero (by decide) (by decide)

/-- Under `threeHeapRuleset6Removal`, `(1, 3, 4)` is a normal-play P-position (despite being
absent from `ruleset6PSetPaperSorted`). -/
theorem threeHeapRuleset6Removal_isPPosition_one_three_four :
    threeHeapRuleset6Removal.IsPPosition threeHeapRuleset6Removal_wellFounded_flip (1, 3, 4) := by
  have hn205 : ¬ threeHeapRuleset6Removal.IsPPosition
      threeHeapRuleset6Removal_wellFounded_flip (2, 0, 5) := by
    rw [← swap23_mk 2 5 0, isPPosition_swap23 _ threeHeapRuleset6Removal_adj_swap23]
    exact threeHeapRuleset6Removal_not_isPPosition_pos_pos_zero (by decide) (by decide)
  have hn241 : ¬ threeHeapRuleset6Removal.IsPPosition
      threeHeapRuleset6Removal_wellFounded_flip (2, 4, 1) := fun hp ↦ by
    have hadj : threeHeapRuleset6Removal.Adj (2, 4, 1) (3, 1, 2) :=
      threeHeapRuleset6Removal_adj_iff.mpr (.inl ((threePositiveHeapRuleset6Adj_apply _ _).mpr
        ⟨by decide, by decide, by decide,
          .inr (.inl ⟨3, 1, 1, by decide, by decide, le_rfl, le_rfl, by decide, rfl⟩)⟩))
    have hp312 : threeHeapRuleset6Removal.IsPPosition
        threeHeapRuleset6Removal_wellFounded_flip (3, 1, 2) := by
      rw [show (3, 1, 2) = swap12 (swap23 (1, 2, 3)) by simp only [swap23_mk, swap12_mk],
        isPPosition_swap12 _ threeHeapRuleset6Removal_adj_swap12,
        isPPosition_swap23 _ threeHeapRuleset6Removal_adj_swap23]
      exact threeHeapRuleset6Removal_isPPosition_one_two_three
    exact Digraph.isPPosition_iff.mp hp (3, 1, 2) hadj hp312
  refine Digraph.isPPosition_iff.mpr fun q hq ↦ ?_
  have hq' := (threeHeapRuleset6Removal_matches_positive (by decide) (by decide) (by decide)).mp hq
  rcases (threePositiveHeapRuleset6Adj_apply _ _).mp hq' with
    ⟨_, _, _, ⟨_, _, _, _, hip, _, _, _, rfl⟩ |
      ⟨i, j, k, hi2, hip, hj1, hk1, hjk, rfl⟩ |
      ⟨i, j, k, hi2, hip, hj1, hk1, hjk, rfl⟩⟩ <;> dsimp only at *
  · omega
  · obtain ⟨rfl, rfl, rfl⟩ : i = 3 ∧ j = 1 ∧ k = 1 := ⟨by omega, by omega, by omega⟩; exact hn205
  · rcases (by omega : i = 3 ∨ i = 4) with rfl | rfl
    · obtain ⟨rfl, rfl⟩ : j = 1 ∧ k = 1 := ⟨by omega, by omega⟩; exact hn241
    · rcases (by omega : (j = 1 ∧ k = 1) ∨ (j = 1 ∧ k = 2) ∨ (j = 2 ∧ k = 1)) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        exact threeHeapRuleset6Removal_not_isPPosition_pos_pos_zero (by decide) (by decide)

end Ruleset6

end Papers.arxiv_2310_06610
