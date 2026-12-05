module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xiaocong He, Yongtao Li, Lihua Feng, "Spectral extremal graphs without intersecting triangles as a
minor", arXiv:2301.06008, https://arxiv.org/abs/2301.06008 (published in The Electronic Journal of
Combinatorics, 2024, https://doi.org/10.37236/11808). Original paper copyright (c) 2023-2024 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Combinatorics.GraphMinor.Contraction
public import PaperLib.Combinatorics.Ramsey.FriendshipGraph
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius

import PaperLib.Combinatorics.SpectralGraph.BipartiteExtremal
import PaperLib.Combinatorics.SpectralGraph.SpectralOperations

/-!
# Canonical Graphs, Pendant-Leaf Preservation, and Extremal Connectivity (`arXiv:2301.06008`)

Foundational graphs and minor/spectral connectivity lemmas for spectral extremal graphs without
intersecting triangles $F_s$ (`SimpleGraph.friendshipGraph`) or intersecting quadrilaterals $Q_t$
(`Papers.arxiv_2301_06008.intersectingC4Graph`) as a minor.

## Main declarations

- **Quadrilateral fan $Q_t$**: `Papers.arxiv_2301_06008.intersectingC4Graph` (`_def`,
  `instDecidableRelIntersectingC4GraphAdj`, `card_intersectingC4Graph_verts`,
  `connected_intersectingC4Graph`, `two_le_degree_intersectingC4Graph`,
  `two_le_degree_friendshipGraph`, `isMinor_friendshipGraph_intersectingC4Graph`,
  `isMinor_intersectingC4Graph_completeBipartiteGraph`,
  `isMinor_friendshipGraph_completeBipartiteGraph`,
  `not_isMinor_friendshipGraph_completeBipartiteGraph_succ_self`).
- **Maximum matching $M_m$**: `Papers.arxiv_2301_06008.maxMatchingGraph` (`_def`,
  `instDecidableRelMaxMatchingGraphAdj`, `maxMatchingGraph_adj_unique`,
  `maxMatchingGraph_degree_le_one`, `exists_equiv_hom_maxMatchingGraph_of_degree_le_one`).
- **Extremal joins $K_s \vee I_m$, $K_t \vee M_m$**: `Papers.arxiv_2301_06008.splitExtremalGraph`
  (`_def`, `instDecidableRelSplitExtremalGraphAdj`, `card_splitExtremalGraph_verts`,
  `connected_splitExtremalGraph`, `not_isMinor_friendshipGraph_splitExtremalGraph`,
  `adjSpectralRadius_completeBipartite_le_splitExtremalGraph`),
  `Papers.arxiv_2301_06008.joinMatchingGraph` (`_def`, `instDecidableRelJoinMatchingGraphAdj`,
  `card_joinMatchingGraph_verts`, `connected_joinMatchingGraph`,
  `not_isMinor_intersectingC4Graph_joinMatchingGraph`,
  `adjSpectralRadius_completeBipartite_le_joinMatchingGraph`).
- **Pendant leaves & connectivity**: `Papers.arxiv_2301_06008.attachLeaves` (`_def`,
  `instDecidableRelAttachLeavesAdj`, `induce_attachLeaves`, `connected_attachLeaves`,
  `not_isMinor_attachLeaves_of_two_le_degree`, `not_isMinor_of_attachLeaves_of_two_le_degree`),
  `Papers.arxiv_2301_06008.exists_component_adjSpectralRadius_eq`,
  `Papers.arxiv_2301_06008.connected_of_max_adjSpectralRadius_of_not_isMinor`,
  `Papers.arxiv_2301_06008.sqrt_mul_le_adjSpectralRadius_of_max_friendshipMinorFree`,
  `Papers.arxiv_2301_06008.sqrt_mul_le_adjSpectralRadius_of_max_intersectingC4MinorFree`.

## Source correspondence

Corresponds to `main.tex` (Sections 1–6; labels `thm1`, `thm2`,
`lem-27`, `e-minor3`, `spec1-minor3`, `spec1-minor3-ii`).

## Formalization Notes

Lemma 3.1 claims any $K_{s+1,s}$-minor contains $F_s$; for $s \ge 1$ both have
$2s+1$ vertices and $K_{s+1,s}$ is triangle-free
(`Papers.arxiv_2301_06008.not_isMinor_friendshipGraph_completeBipartiteGraph_succ_self`), so
$F_s \preceq K_{s+1, 2s}$
(`Papers.arxiv_2301_06008.isMinor_friendshipGraph_completeBipartiteGraph`) is used.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2301_06008

open SimpleGraph

/-! ### 1. Intersecting Quadrilaterals $Q_t$ -/

section IntersectingC4Graph

/-- The intersecting quadrilateral graph $Q_t$ on `Fin 1 ⊕ (Fin t × Fin 3)`: `t` copies of $C_4$
sharing `.inl 0`, with each blade `i` forming `(i, 0) - (i, 1) - (i, 2)` and `(i, 0), (i, 2)`
adjacent to `.inl 0`. -/
def intersectingC4Graph (t : ℕ) : SimpleGraph (Fin 1 ⊕ (Fin t × Fin 3)) where
  Adj
    | .inl _, .inl _ => False
    | .inl _, .inr p | .inr p, .inl _ => p.2 = 0 ∨ p.2 = 2
    | .inr p, .inr q => p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val)
  symm := ⟨fun x y h ↦ by
    rcases x with _ | p <;> rcases y with _ | q <;>
      first | exact h | exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun x h ↦ by
    rcases x with _ | p
    · exact h
    · rcases h with ⟨_, h⟩; omega⟩

/-- Definitional unfolding of adjacency in `Papers.arxiv_2301_06008.intersectingC4Graph`. -/
theorem intersectingC4Graph_def (t : ℕ) :
    (intersectingC4Graph t).Adj = fun x y ↦ match x, y with
      | .inl _, .inl _ => False
      | .inl _, .inr p | .inr p, .inl _ => p.2 = 0 ∨ p.2 = 2
      | .inr p, .inr q => p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val) := rfl

/-- Decidability of adjacency in `Papers.arxiv_2301_06008.intersectingC4Graph`. -/
instance instDecidableRelIntersectingC4GraphAdj (t : ℕ) :
    DecidableRel (intersectingC4Graph t).Adj
  | .inl _, .inl _ => isFalse id
  | .inl _, .inr p | .inr p, .inl _ => inferInstanceAs (Decidable (p.2 = 0 ∨ p.2 = 2))
  | .inr p, .inr q =>
    inferInstanceAs (Decidable (p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val)))

@[simp, grind =] theorem intersectingC4Graph_adj_inl {t : ℕ} {u v : Fin 1} :
    (intersectingC4Graph t).Adj (.inl u) (.inl v) ↔ False := Iff.rfl

@[simp, grind =] theorem intersectingC4Graph_adj_inl_inr {t : ℕ} {u : Fin 1} {p : Fin t × Fin 3} :
    (intersectingC4Graph t).Adj (.inl u) (.inr p) ↔ p.2 = 0 ∨ p.2 = 2 := Iff.rfl

@[simp, grind =] theorem intersectingC4Graph_adj_inr_inl {t : ℕ} {p : Fin t × Fin 3} {u : Fin 1} :
    (intersectingC4Graph t).Adj (.inr p) (.inl u) ↔ p.2 = 0 ∨ p.2 = 2 := Iff.rfl

@[simp, grind =] theorem intersectingC4Graph_adj_inr {t : ℕ} {p q : Fin t × Fin 3} :
    (intersectingC4Graph t).Adj (.inr p) (.inr q) ↔
      p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val) := Iff.rfl

/-- `Papers.arxiv_2301_06008.intersectingC4Graph t` has `3 * t + 1` vertices. -/
theorem card_intersectingC4Graph_verts (t : ℕ) :
    Fintype.card (Fin 1 ⊕ (Fin t × Fin 3)) = 3 * t + 1 := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring

private lemma fin_two_cases (b : Fin 2) : b = 0 ∨ b = 1 := by fin_cases b <;> simp

private lemma fin_three_cases (j : Fin 3) : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp

/-- `Papers.arxiv_2301_06008.intersectingC4Graph t` is connected for every `t : ℕ`. -/
theorem connected_intersectingC4Graph (t : ℕ) : (intersectingC4Graph t).Connected := by
  have hreach : ∀ x : Fin 1 ⊕ (Fin t × Fin 3), (intersectingC4Graph t).Reachable (.inl 0) x := by
    rintro (u | ⟨i, j⟩)
    · rw [Subsingleton.elim u 0]
    · rcases fin_three_cases j with rfl | rfl | rfl
      · exact Adj.reachable (by simp)
      · exact (Adj.reachable (by simp : (intersectingC4Graph t).Adj (.inl 0) (.inr (i, 0)))).trans
          (Adj.reachable (by simp : (intersectingC4Graph t).Adj (.inr (i, 0)) (.inr (i, 1))))
      · exact Adj.reachable (by simp)
  exact ⟨fun x y ↦ (hreach x).symm.trans (hreach y)⟩

private lemma two_le_degree_of_two_adj {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {x a b : V} (hab : a ≠ b) (hxa : G.Adj x a) (hxb : G.Adj x b) :
    2 ≤ G.degree x := by
  classical
  rw [← card_neighborFinset_eq_degree, ← Finset.card_pair hab]
  exact Finset.card_le_card fun z hz ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [mem_neighborFinset]; rcases hz with rfl | rfl <;> assumption

/-- Every vertex of `Papers.arxiv_2301_06008.intersectingC4Graph t` has degree at least `2`
when `1 ≤ t`. -/
theorem two_le_degree_intersectingC4Graph {t : ℕ} (ht : 1 ≤ t)
    (x : Fin 1 ⊕ (Fin t × Fin 3)) : 2 ≤ (intersectingC4Graph t).degree x := by
  rcases x with u | ⟨i, j⟩
  · exact two_le_degree_of_two_adj _ (a := .inr (⟨0, ht⟩, 0)) (b := .inr (⟨0, ht⟩, 2))
      (by simp) (by simp) (by simp)
  · have h02 : ∀ k : Fin 3, k = 0 ∨ k = 2 → 2 ≤ (intersectingC4Graph t).degree (.inr (i, k)) :=
      fun k hk ↦ two_le_degree_of_two_adj _ (a := .inl 0) (b := .inr (i, 1)) (by simp)
        (by simp [hk]) (by rcases hk with rfl | rfl <;> simp)
    rcases fin_three_cases j with rfl | rfl | rfl
    · exact h02 0 (Or.inl rfl)
    · exact two_le_degree_of_two_adj _ (a := .inr (i, 0)) (b := .inr (i, 2))
        (by simp) (by simp) (by simp)
    · exact h02 2 (Or.inr rfl)

/-- Every vertex of `SimpleGraph.friendshipGraph s` has degree at least `2` when `1 ≤ s`. -/
theorem two_le_degree_friendshipGraph {s : ℕ} (hs : 1 ≤ s)
    (x : Fin 1 ⊕ Σ _ : Fin s, Fin 2) : 2 ≤ (friendshipGraph s).degree x :=
  (minDegree_friendshipGraph hs).symm.le.trans ((friendshipGraph s).minDegree_le_degree x)

/-- Contracting one edge per blade exhibits `friendshipGraph t` as a minor of
`intersectingC4Graph t`. -/
theorem isMinor_friendshipGraph_intersectingC4Graph (t : ℕ) :
    IsMinor (friendshipGraph t) (intersectingC4Graph t) := by
  let B : (Fin 1 ⊕ Σ _ : Fin t, Fin 2) → Set (Fin 1 ⊕ (Fin t × Fin 3))
    | .inl _ => {.inl 0}
    | .inr ⟨i, b⟩ => if b = 0 then {.inr (i, 0)} else {.inr (i, 1), .inr (i, 2)}
  refine (isMinor_iff _ _).mpr ⟨B, (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · rintro (u | ⟨i, b⟩)
    · exact Set.singleton_nonempty _
    · rcases fin_two_cases b with rfl | rfl <;> simp [B]
  · rintro (u | ⟨i, b⟩)
    · rw [connected_iff]; exact ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ by cases hx; cases hy; rfl, ⟨⟨.inl 0, rfl⟩⟩⟩
    · rcases fin_two_cases b with rfl | rfl
      · rw [connected_iff]
        refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_, ⟨⟨.inr (i, 0), by simp [B]⟩⟩⟩
        simp only [B, ↓reduceIte, Set.mem_singleton_iff] at hx hy; subst hx hy; exact .refl _
      · rw [connected_iff]
        refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_, ⟨⟨.inr (i, 1), by simp [B]⟩⟩⟩
        simp only [B, Fin.isValue, one_ne_zero, ↓reduceIte, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx hy
        have hadj : ((intersectingC4Graph t).induce (B (.inr ⟨i, 1⟩))).Adj
            ⟨.inr (i, 1), by simp [B]⟩ ⟨.inr (i, 2), by simp [B]⟩ := by simp
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
          first | exact .refl _ | exact hadj.reachable | exact hadj.symm.reachable
  · rintro (u | ⟨i, a⟩) (v | ⟨j, b⟩) hne
    · exact False.elim (hne (congrArg Sum.inl (Subsingleton.elim u v)))
    · rcases fin_two_cases b with rfl | rfl <;> simp [B]
    · rcases fin_two_cases a with rfl | rfl <;> simp [B]
    · rw [Set.disjoint_left]; intro z hza hzb
      rcases fin_two_cases a with rfl | rfl <;> rcases fin_two_cases b with rfl | rfl
      · simp only [B, ↓reduceIte, Set.mem_singleton_iff] at hza hzb
        subst hza; cases hzb; exact hne rfl
      · simp only [B, Fin.isValue, ↓reduceIte, one_ne_zero, Set.mem_singleton_iff,
          Set.mem_insert_iff] at hza hzb
        subst hza; rcases hzb with h | h <;> cases h
      · simp only [B, Fin.isValue, one_ne_zero, ↓reduceIte, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hza hzb
        subst hzb; rcases hza with h | h <;> cases h
      · simp only [B, Fin.isValue, one_ne_zero, ↓reduceIte, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hza hzb
        rcases hza with rfl | rfl <;> rcases hzb with h | h <;> cases h <;> exact hne rfl
  · rintro (u | ⟨i, a⟩) (v | ⟨j, b⟩) hadj
    · simp at hadj
    · rcases fin_two_cases b with rfl | rfl <;>
        [exact ⟨.inl 0, rfl, .inr (j, 0), by simp [B], by simp⟩;
         exact ⟨.inl 0, rfl, .inr (j, 2), by simp [B], by simp⟩]
    · rcases fin_two_cases a with rfl | rfl <;>
        [exact ⟨.inr (i, 0), by simp [B], .inl 0, rfl, by simp⟩;
         exact ⟨.inr (i, 2), by simp [B], .inl 0, rfl, by simp⟩]
    · rw [friendshipGraph_adj_inr] at hadj; rcases hadj with ⟨hne, rfl⟩
      rcases fin_two_cases a with rfl | rfl <;> rcases fin_two_cases b with rfl | rfl
      · exact False.elim (hne rfl)
      · exact ⟨.inr (i, 0), by simp [B], .inr (i, 1), by simp [B], by simp⟩
      · exact ⟨.inr (i, 1), by simp [B], .inr (i, 0), by simp [B], by simp⟩
      · exact False.elim (hne rfl)

/-- `Papers.arxiv_2301_06008.intersectingC4Graph t` embeds as a subgraph (hence minor) of
$K_{t+1, 2t}$. -/
theorem isMinor_intersectingC4Graph_completeBipartiteGraph (t : ℕ) :
    IsMinor (intersectingC4Graph t) (completeBipartiteGraph (Fin (t + 1)) (Fin (2 * t))) := by
  let f : Fin 1 ⊕ (Fin t × Fin 3) → Fin (t + 1) ⊕ Fin (2 * t)
    | .inl _ => .inl 0
    | .inr (i, j) => if j = 0 then .inr ⟨2 * i.val, by omega⟩
        else if j = 1 then .inl i.succ else .inr ⟨2 * i.val + 1, by omega⟩
  refine IsMinor.of_injective_of_adj (f := f) ?_ ?_
  · rintro (u | ⟨i, a⟩) (v | ⟨j, b⟩) heq
    · exact congrArg Sum.inl (Subsingleton.elim u v)
    · rcases fin_three_cases b with rfl | rfl | rfl
      · simp [f] at heq
      · simp only [f, Fin.isValue, one_ne_zero, ↓reduceIte, Sum.inl.injEq] at heq
        exact absurd heq.symm (Fin.succ_ne_zero _)
      · simp [f] at heq
    · rcases fin_three_cases a with rfl | rfl | rfl <;> simp [f] at heq
    · rcases fin_three_cases a with rfl | rfl | rfl <;>
        rcases fin_three_cases b with rfl | rfl | rfl
      · simp only [f, ↓reduceIte, Sum.inr.injEq, Fin.mk.injEq] at heq
        have hij : i = j := Fin.ext (by omega)
        exact congrArg Sum.inr (Prod.ext hij rfl)
      · simp [f] at heq
      · simp only [f, Fin.isValue, ↓reduceIte, Fin.reduceEq, Sum.inr.injEq, Fin.mk.injEq] at heq
        omega
      · simp [f] at heq
      · simp only [f, Fin.isValue, one_ne_zero, ↓reduceIte, Sum.inl.injEq, Fin.succ_inj] at heq
        exact congrArg Sum.inr (Prod.ext heq rfl)
      · simp [f] at heq
      · simp only [f, Fin.isValue, Fin.reduceEq, ↓reduceIte, Sum.inr.injEq, Fin.mk.injEq] at heq
        omega
      · simp [f] at heq
      · simp only [f, Fin.isValue, Fin.reduceEq, ↓reduceIte, Sum.inr.injEq, Fin.mk.injEq] at heq
        have hij : i = j := Fin.ext (by omega)
        exact congrArg Sum.inr (Prod.ext hij rfl)
  · rintro (u | ⟨i, a⟩) (v | ⟨j, b⟩) hadj
    · simp at hadj
    · rw [intersectingC4Graph_adj_inl_inr] at hadj; rcases hadj with rfl | rfl <;> simp [f]
    · rw [intersectingC4Graph_adj_inr_inl] at hadj; rcases hadj with rfl | rfl <;> simp [f]
    · rw [intersectingC4Graph_adj_inr] at hadj; rcases hadj with ⟨rfl, hadj⟩
      rcases fin_three_cases a with rfl | rfl | rfl <;>
        rcases fin_three_cases b with rfl | rfl | rfl <;> simp at hadj <;> simp [f]

/-- Every friendship graph $F_s$ is a minor of the complete bipartite graph $K_{s+1, 2s}$. -/
theorem isMinor_friendshipGraph_completeBipartiteGraph (s : ℕ) :
    IsMinor (friendshipGraph s) (completeBipartiteGraph (Fin (s + 1)) (Fin (2 * s))) :=
  (isMinor_friendshipGraph_intersectingC4Graph s).trans
    (isMinor_intersectingC4Graph_completeBipartiteGraph s)

/-- For `1 ≤ s`, $F_s$ is not a minor of $K_{s+1, s}$: both graphs have `2 * s + 1` vertices, so
any minor model would force a triangle inside the bipartite graph $K_{s+1, s}$. -/
theorem not_isMinor_friendshipGraph_completeBipartiteGraph_succ_self (s : ℕ) (hs : 1 ≤ s) :
    ¬ IsMinor (friendshipGraph s) (completeBipartiteGraph (Fin (s + 1)) (Fin s)) := by
  classical
  rintro ⟨B, hB⟩
  let S : (Fin 1 ⊕ Σ _ : Fin s, Fin 2) → Finset (Fin (s + 1) ⊕ Fin s) := fun w ↦ (B w).toFinset
  have hS_pos : ∀ w, 1 ≤ (S w).card := fun w ↦
    let ⟨x, hx⟩ := hB.nonempty w; Finset.card_pos.mpr ⟨x, Set.mem_toFinset.mpr hx⟩
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 1 ⊕ Σ _ : Fin s, Fin 2)) S :=
    fun _ _ _ _ huv ↦ Set.disjoint_toFinset.mpr (hB.disjoint huv)
  have hsum_le : ∑ w : Fin 1 ⊕ Σ _ : Fin s, Fin 2, (S w).card ≤ 2 * s + 1 := by
    rw [← Finset.card_biUnion hdisj]
    exact (Finset.card_le_univ _).trans_eq (by simp [Fintype.card_sum]; omega)
  have hsum_one : ∑ _w : Fin 1 ⊕ Σ _ : Fin s, Fin 2, (1 : ℕ) = 2 * s + 1 := by
    rw [Finset.sum_const, Finset.card_univ, card_friendshipGraph_verts, smul_eq_mul, mul_one]
  have hS_eq : ∀ w, (S w).card = 1 := fun w ↦ by
    by_contra hne; have hgt : 2 ≤ (S w).card := by have := hS_pos w; omega
    have h1 := Finset.sum_le_sum (s := Finset.univ.erase w) fun x _ ↦ hS_pos x
    have h2 := Finset.add_sum_erase Finset.univ (fun x ↦ (S x).card) (Finset.mem_univ w)
    have h3 := Finset.add_sum_erase Finset.univ (fun _ ↦ (1 : ℕ)) (Finset.mem_univ w)
    omega
  let f : (Fin 1 ⊕ Σ _ : Fin s, Fin 2) → Fin (s + 1) ⊕ Fin s := fun w ↦ (hB.nonempty w).some
  have hf_eq : ∀ {w} {x}, x ∈ B w → x = f w := fun {w x} hx ↦ Finset.card_le_one.mp (hS_eq w).le
    x (Set.mem_toFinset.mpr hx) (f w) (Set.mem_toFinset.mpr (hB.nonempty w).some_mem)
  have hf_adj : ∀ {u v}, (friendshipGraph s).Adj u v →
      (completeBipartiteGraph (Fin (s + 1)) (Fin s)).Adj (f u) (f v) := fun {u v} huv ↦ by
    obtain ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj huv; rwa [hf_eq hx, hf_eq hy] at hxy
  have hab := hf_adj (friendshipGraph_adj_inl_inr 0 ⟨⟨0, hs⟩, 0⟩)
  have hac := hf_adj (friendshipGraph_adj_inl_inr 0 ⟨⟨0, hs⟩, 1⟩)
  have hbc := hf_adj (friendshipGraph_adj_inr.mpr ⟨by simp, rfl⟩ :
    (friendshipGraph s).Adj (.inr ⟨⟨0, hs⟩, 0⟩) (.inr ⟨⟨0, hs⟩, 1⟩))
  cases h0 : f (.inl 0) <;> cases h1 : f (.inr ⟨⟨0, hs⟩, 0⟩) <;>
    cases h2 : f (.inr ⟨⟨0, hs⟩, 1⟩) <;> simp only [h0, h1, h2, completeBipartiteGraph_adj,
      Sum.isLeft_inl, Sum.isLeft_inr, Sum.isRight_inl, Sum.isRight_inr, Bool.false_eq_true,
      and_self, and_false, false_and, or_self] at hab hac hbc

end IntersectingC4Graph

/-! ### 2. Maximum Matching Graph $M_m$ -/

section MaxMatchingGraph

/-- The maximum matching graph $M_m$ on `Fin m`, with `⌊m / 2⌋` independent edges
`2k ~ 2k + 1` and `m % 2` isolated vertices. -/
def maxMatchingGraph (m : ℕ) : SimpleGraph (Fin m) where
  Adj u v := (u.val + 1 = v.val ∧ u.val % 2 = 0) ∨ (v.val + 1 = u.val ∧ v.val % 2 = 0)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> omega⟩

/-- Definitional unfolding of adjacency in `Papers.arxiv_2301_06008.maxMatchingGraph`. -/
theorem maxMatchingGraph_def (m : ℕ) :
    (maxMatchingGraph m).Adj = fun u v ↦
      (u.val + 1 = v.val ∧ u.val % 2 = 0) ∨ (v.val + 1 = u.val ∧ v.val % 2 = 0) := rfl

/-- Decidability of adjacency in `Papers.arxiv_2301_06008.maxMatchingGraph`. -/
instance instDecidableRelMaxMatchingGraphAdj (m : ℕ) :
    DecidableRel (maxMatchingGraph m).Adj :=
  fun u v ↦ inferInstanceAs (Decidable
    ((u.val + 1 = v.val ∧ u.val % 2 = 0) ∨ (v.val + 1 = u.val ∧ v.val % 2 = 0)))

@[simp, grind =] theorem maxMatchingGraph_adj {m : ℕ} {u v : Fin m} :
    (maxMatchingGraph m).Adj u v ↔
      (u.val + 1 = v.val ∧ u.val % 2 = 0) ∨ (v.val + 1 = u.val ∧ v.val % 2 = 0) := Iff.rfl

/-- Every vertex in `Papers.arxiv_2301_06008.maxMatchingGraph m` has at most one neighbor. -/
theorem maxMatchingGraph_adj_unique {m : ℕ} {u v w : Fin m}
    (huv : (maxMatchingGraph m).Adj u v) (huw : (maxMatchingGraph m).Adj u w) : v = w := by
  rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases huw with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    exact Fin.ext (by omega)

/-- Every vertex in `Papers.arxiv_2301_06008.maxMatchingGraph m` has degree at most `1`. -/
theorem maxMatchingGraph_degree_le_one (m : ℕ) (u : Fin m) :
    (maxMatchingGraph m).degree u ≤ 1 := by
  rw [← card_neighborFinset_eq_degree]
  exact Finset.card_le_one.mpr fun v hv w hw ↦ by
    rw [mem_neighborFinset] at hv hw; exact maxMatchingGraph_adj_unique hv hw

/-- Any finite simple graph `G` on `m` vertices with maximum degree at most `1` embeds via a
vertex bijection into `Papers.arxiv_2301_06008.maxMatchingGraph m`. -/
theorem exists_equiv_hom_maxMatchingGraph_of_degree_le_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ} (hcard : Fintype.card V = m)
    (hdeg : ∀ v : V, G.degree v ≤ 1) :
    ∃ e : V ≃ Fin m, ∀ u v : V, G.Adj u v → (maxMatchingGraph m).Adj (e u) (e v) := by
  induction m using Nat.strong_induction_on generalizing V with
  | _ m ih =>
    classical
    by_cases hadj : ∃ u v : V, G.Adj u v
    · obtain ⟨u, v, huv⟩ := hadj
      have hne : u ≠ v := huv.ne
      have huniq : ∀ {x y z : V}, G.Adj x y → G.Adj x z → y = z := fun {x y z} hxy hxz ↦
        Finset.card_le_one.mp ((card_neighborFinset_eq_degree G x).symm ▸ hdeg x)
          y ((G.mem_neighborFinset x y).mpr hxy) z ((G.mem_neighborFinset x z).mpr hxz)
      let S : Set V := {x : V | x ≠ u ∧ x ≠ v}
      let G' : SimpleGraph S := G.induce S
      have htwo_le : 2 ≤ m := by
        rw [← hcard, ← Finset.card_pair hne]; exact Finset.card_le_univ _
      have hcard_S : Fintype.card S = m - 2 := by
        rw [Fintype.card_of_subtype (Finset.univ \ ({u, v} : Finset V)) (fun x ↦ by simp [S]),
          Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Finset.card_pair hne, hcard]
      have hdeg' : ∀ x : S, G'.degree x ≤ 1 := fun x ↦ by
        rw [← card_neighborFinset_eq_degree]
        have hsub : (G'.neighborFinset x).map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
            G.neighborFinset x.1 := fun y hy ↦ by
          rcases Finset.mem_map.mp hy with ⟨z, hz, rfl⟩
          rw [mem_neighborFinset] at hz ⊢; exact hz
        exact (Finset.card_map _ ▸ Finset.card_le_card hsub).trans
          ((card_neighborFinset_eq_degree G x.1).symm ▸ hdeg x.1)
      obtain ⟨e', he'⟩ := ih (m - 2) (by omega) G' hcard_S hdeg'
      let e : V ≃ Fin m :=
        { toFun x := if hxu : x = u then ⟨0, by omega⟩
            else if hxv : x = v then ⟨1, by omega⟩ else ⟨(e' ⟨x, hxu, hxv⟩).val + 2, by omega⟩
          invFun k := if hk0 : k.val = 0 then u else if hk1 : k.val = 1 then v
            else (e'.symm ⟨k.val - 2, by omega⟩).1
          left_inv x := by
            by_cases hxu : x = u; · simp [hxu]
            · by_cases hxv : x = v <;> simp [hxu, hxv, hne.symm]
          right_inv k := by
            by_cases hk0 : k.val = 0; · simp [hk0, Fin.ext_iff]
            · by_cases hk1 : k.val = 1; · simp [hk1, hne.symm, Fin.ext_iff]
              · have hmem := (e'.symm ⟨k.val - 2, by omega⟩).2
                simp only [S, Set.mem_ofPred_eq] at hmem
                apply Fin.ext; simp only [hk0, ↓reduceDIte, hk1, hmem.1, hmem.2, Fin.val_mk]
                have hsub : (⟨(e'.symm ⟨k.val - 2, by omega⟩).1, hmem.1, hmem.2⟩ : S) =
                    e'.symm ⟨k.val - 2, by omega⟩ := Subtype.ext rfl
                rw [hsub, Equiv.apply_symm_apply, Fin.val_mk]; omega }
      refine ⟨e, fun a b hab ↦ ?_⟩
      by_cases hau : a = u
      · subst hau; obtain rfl := huniq huv hab; simp [e, maxMatchingGraph_adj, hne.symm]
      · by_cases hav : a = v
        · subst hav; obtain rfl := huniq huv.symm hab; simp [e, maxMatchingGraph_adj, hne.symm]
        · have hbu : b ≠ u := fun hbu ↦ hav (huniq huv (hbu ▸ hab.symm)).symm
          have hbv : b ≠ v := fun hbv ↦ hau (huniq huv.symm (hbv ▸ hab.symm)).symm
          have hadj' := he' ⟨a, hau, hav⟩ ⟨b, hbu, hbv⟩ hab
          simp only [e, Equiv.coe_fn_mk, hau, ↓reduceDIte, hav, hbu, hbv, maxMatchingGraph_adj]
            at hadj' ⊢
          omega
    · exact ⟨Fintype.equivFinOfCardEq hcard, fun u v huv ↦ False.elim (hadj ⟨u, v, huv⟩)⟩

end MaxMatchingGraph

/-! ### 3. Extremal Join Graphs $K_s \vee I_m$ and $K_t \vee M_m$ -/

section SplitAndJoinMatching

/-- The split extremal graph $K_s \vee I_m$ on `Fin s ⊕ Fin m`. -/
def splitExtremalGraph (s m : ℕ) : SimpleGraph (Fin s ⊕ Fin m) :=
  (⊤ : SimpleGraph (Fin s)).join (⊥ : SimpleGraph (Fin m))

/-- Definitional unfolding of `Papers.arxiv_2301_06008.splitExtremalGraph`. -/
theorem splitExtremalGraph_def (s m : ℕ) :
    splitExtremalGraph s m = (⊤ : SimpleGraph (Fin s)).join (⊥ : SimpleGraph (Fin m)) := rfl

/-- Decidability of adjacency in `Papers.arxiv_2301_06008.splitExtremalGraph`. -/
instance instDecidableRelSplitExtremalGraphAdj (s m : ℕ) :
    DecidableRel (splitExtremalGraph s m).Adj :=
  instDecidableRelJoinAdj (⊤ : SimpleGraph (Fin s)) (⊥ : SimpleGraph (Fin m))

@[simp, grind =] theorem splitExtremalGraph_adj_inl {s m : ℕ} {u v : Fin s} :
    (splitExtremalGraph s m).Adj (.inl u) (.inl v) ↔ u ≠ v := Iff.rfl

@[simp, grind =] theorem splitExtremalGraph_adj_inr {s m : ℕ} {u v : Fin m} :
    (splitExtremalGraph s m).Adj (.inr u) (.inr v) ↔ False := Iff.rfl

@[simp, grind .] theorem splitExtremalGraph_adj_inl_inr {s m : ℕ} (u : Fin s) (v : Fin m) :
    (splitExtremalGraph s m).Adj (.inl u) (.inr v) := trivial

@[simp, grind .] theorem splitExtremalGraph_adj_inr_inl {s m : ℕ} (v : Fin m) (u : Fin s) :
    (splitExtremalGraph s m).Adj (.inr v) (.inl u) := trivial

/-- `Papers.arxiv_2301_06008.splitExtremalGraph s m` has `s + m` vertices. -/
theorem card_splitExtremalGraph_verts (s m : ℕ) : Fintype.card (Fin s ⊕ Fin m) = s + m := by simp

/-- `Papers.arxiv_2301_06008.splitExtremalGraph s m` is connected whenever `1 ≤ s`. -/
theorem connected_splitExtremalGraph {s m : ℕ} (hs : 1 ≤ s) :
    (splitExtremalGraph s m).Connected := by
  have : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩; exact connected_join_of_left connected_top

/-- For `1 ≤ s`, `Papers.arxiv_2301_06008.splitExtremalGraph s m` ($K_s \vee I_m$) is
$F_s$-minor-free. -/
theorem not_isMinor_friendshipGraph_splitExtremalGraph {s m : ℕ} (hs : 1 ≤ s) :
    ¬ IsMinor (friendshipGraph s) (splitExtremalGraph s m) := by
  classical
  rintro ⟨B, hB⟩
  have hblade : ∀ i : Fin s, ∃ k : Fin s, Sum.inl k ∈ B (.inr ⟨i, 0⟩) ∪ B (.inr ⟨i, 1⟩) :=
    fun i ↦ by
      obtain ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj (friendshipGraph_adj_inr.mpr ⟨by simp, rfl⟩ :
        (friendshipGraph s).Adj (.inr ⟨i, 0⟩) (.inr ⟨i, 1⟩))
      rcases x with k | _ <;> rcases y with k' | _ <;>
        first | exact ⟨k, Or.inl hx⟩ | exact ⟨k', Or.inr hy⟩ | simp at hxy
  let k : Fin s → Fin s := fun i ↦ (hblade i).choose
  have hk_mem : ∀ i : Fin s, Sum.inl (k i) ∈ B (.inr ⟨i, 0⟩) ∪ B (.inr ⟨i, 1⟩) :=
    fun i ↦ (hblade i).choose_spec
  have hk_inj : Function.Injective k := fun i j hij ↦ by
    by_contra hne
    have hdisj : Disjoint (B (.inr ⟨i, 0⟩) ∪ B (.inr ⟨i, 1⟩))
        (B (.inr ⟨j, 0⟩) ∪ B (.inr ⟨j, 1⟩)) :=
      Disjoint.union_left (Disjoint.union_right (hB.disjoint (by simp [hne]))
        (hB.disjoint (by simp [hne]))) (Disjoint.union_right (hB.disjoint (by simp [hne]))
        (hB.disjoint (by simp [hne])))
    exact Set.disjoint_left.mp hdisj (hk_mem i) (hij ▸ hk_mem j)
  have hk_surj := ((Fintype.bijective_iff_injective_and_card k).mpr ⟨hk_inj, rfl⟩).2
  have hhub_inr : ∀ x ∈ B (.inl 0), ∃ z : Fin m, x = Sum.inr z := by
    rintro (a | z) ha
    · obtain ⟨i, rfl⟩ := hk_surj a
      rcases hk_mem i with h0 | h1 <;>
        [exact False.elim (Set.disjoint_left.mp (hB.disjoint (by simp)) ha h0);
         exact False.elim (Set.disjoint_left.mp (hB.disjoint (by simp)) ha h1)]
    · exact ⟨z, rfl⟩
  have hpetal : ∀ p : Σ _ : Fin s, Fin 2, ∃ a : Fin s, Sum.inl a ∈ B (.inr p) := fun p ↦ by
    obtain ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj (friendshipGraph_adj_inl_inr 0 p)
    obtain ⟨_, rfl⟩ := hhub_inr x hx
    rcases y with a | _ <;> first | exact ⟨a, hy⟩ | simp at hxy
  let g : (Σ _ : Fin s, Fin 2) → Fin s := fun p ↦ (hpetal p).choose
  have hg_inj : Function.Injective g := fun p q hpq ↦ by
    by_contra hne
    have hp : Sum.inl (g p) ∈ B (.inr p) := (hpetal p).choose_spec
    have hq : Sum.inl (g q) ∈ B (.inr q) := (hpetal q).choose_spec
    exact Set.disjoint_left.mp (hB.disjoint (u := .inr p) (v := .inr q) (by simp [hne]))
      hp (hpq ▸ hq)
  have hcard := Fintype.card_le_of_injective g hg_inj
  simp only [Fintype.card_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at hcard; omega

/-- Spectral radius lower bound: `√(s * m) ≤ (splitExtremalGraph s m).adjSpectralRadius`. -/
theorem adjSpectralRadius_completeBipartite_le_splitExtremalGraph (s m : ℕ) :
    Real.sqrt ((s : ℝ) * (m : ℝ)) ≤ (splitExtremalGraph s m).adjSpectralRadius := by
  classical
  have hle : completeBipartiteGraph (Fin s) (Fin m) ≤ splitExtremalGraph s m := by
    rintro (a | b) (a' | b') <;> simp
  calc Real.sqrt ((s : ℝ) * (m : ℝ))
      = (completeBipartiteGraph (Fin s) (Fin m)).adjSpectralRadius :=
        (adjSpectralRadius_completeBipartiteGraph_fin s m).symm
    _ ≤ (splitExtremalGraph s m).adjSpectralRadius := adjSpectralRadius_mono hle

/-- The join-matching extremal graph $K_t \vee M_m$ on `Fin t ⊕ Fin m`. -/
def joinMatchingGraph (t m : ℕ) : SimpleGraph (Fin t ⊕ Fin m) :=
  (⊤ : SimpleGraph (Fin t)).join (maxMatchingGraph m)

/-- Definitional unfolding of `Papers.arxiv_2301_06008.joinMatchingGraph`. -/
theorem joinMatchingGraph_def (t m : ℕ) :
    joinMatchingGraph t m = (⊤ : SimpleGraph (Fin t)).join (maxMatchingGraph m) := rfl

/-- Decidability of adjacency in `Papers.arxiv_2301_06008.joinMatchingGraph`. -/
instance instDecidableRelJoinMatchingGraphAdj (t m : ℕ) :
    DecidableRel (joinMatchingGraph t m).Adj :=
  instDecidableRelJoinAdj (⊤ : SimpleGraph (Fin t)) (maxMatchingGraph m)

@[simp, grind =] theorem joinMatchingGraph_adj_inl {t m : ℕ} {u v : Fin t} :
    (joinMatchingGraph t m).Adj (.inl u) (.inl v) ↔ u ≠ v := Iff.rfl

@[simp, grind =] theorem joinMatchingGraph_adj_inr {t m : ℕ} {u v : Fin m} :
    (joinMatchingGraph t m).Adj (.inr u) (.inr v) ↔ (maxMatchingGraph m).Adj u v := Iff.rfl

@[simp, grind .] theorem joinMatchingGraph_adj_inl_inr {t m : ℕ} (u : Fin t) (v : Fin m) :
    (joinMatchingGraph t m).Adj (.inl u) (.inr v) := trivial

@[simp, grind .] theorem joinMatchingGraph_adj_inr_inl {t m : ℕ} (v : Fin m) (u : Fin t) :
    (joinMatchingGraph t m).Adj (.inr v) (.inl u) := trivial

/-- `Papers.arxiv_2301_06008.joinMatchingGraph t m` has `t + m` vertices. -/
theorem card_joinMatchingGraph_verts (t m : ℕ) : Fintype.card (Fin t ⊕ Fin m) = t + m := by simp

/-- `Papers.arxiv_2301_06008.joinMatchingGraph t m` is connected whenever `1 ≤ t`. -/
theorem connected_joinMatchingGraph {t m : ℕ} (ht : 1 ≤ t) :
    (joinMatchingGraph t m).Connected := by
  have : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩; exact connected_join_of_left connected_top

private lemma joinMatchingGraph_branch_fork_false {t m : ℕ} {S₁ S₂ S₃ : Set (Fin t ⊕ Fin m)}
    (h12 : Disjoint S₁ S₂) (h23 : Disjoint S₂ S₃)
    (hno1 : ∀ a : Fin t, Sum.inl a ∉ S₁) (hno2 : ∀ a : Fin t, Sum.inl a ∉ S₂)
    (hno3 : ∀ a : Fin t, Sum.inl a ∉ S₃) (hconn : ((joinMatchingGraph t m).induce S₁).Connected)
    {x₁ x₁' y₂ y₃ : Fin t ⊕ Fin m} (hx₁ : x₁ ∈ S₁) (hx₁' : x₁' ∈ S₁) (hy₂ : y₂ ∈ S₂)
    (hy₃ : y₃ ∈ S₃) (hadj₁₂ : (joinMatchingGraph t m).Adj x₁ y₂)
    (hadj₁₃ : (joinMatchingGraph t m).Adj x₁' y₃) : False := by
  rcases x₁ with a | u₁; · exact hno1 a hx₁
  rcases x₁' with a | u₁'; · exact hno1 a hx₁'
  rcases y₂ with a | v₂; · exact hno2 a hy₂
  rcases y₃ with a | v₃; · exact hno3 a hy₃
  rw [joinMatchingGraph_adj_inr] at hadj₁₂ hadj₁₃
  by_cases heq : u₁ = u₁'
  · subst heq; exact Set.disjoint_left.mp h23 hy₂ (maxMatchingGraph_adj_unique hadj₁₂ hadj₁₃ ▸ hy₃)
  · obtain ⟨⟨z, hz⟩, hadjz⟩ :=
      (hconn.preconnected ⟨.inr u₁, hx₁⟩ ⟨.inr u₁', hx₁'⟩).nonempty_neighborSet_left
        (fun h ↦ heq (Sum.inr.inj (congrArg Subtype.val h)))
    rcases z with a | w <;> [exact hno1 a hz;
      exact Set.disjoint_left.mp h12 hz
        (maxMatchingGraph_adj_unique hadj₁₂ ((joinMatchingGraph_adj_inr (t := t)).mp hadjz) ▸ hy₂)]

/-- For `1 ≤ t`, `Papers.arxiv_2301_06008.joinMatchingGraph t m` ($K_t \vee M_m$) is
$Q_t$-minor-free. -/
theorem not_isMinor_intersectingC4Graph_joinMatchingGraph {t m : ℕ} (ht : 1 ≤ t) :
    ¬ IsMinor (intersectingC4Graph t) (joinMatchingGraph t m) := by
  classical
  rintro ⟨B, hB⟩
  have hblade : ∀ i : Fin t, ∃ k : Fin t,
      Sum.inl k ∈ B (.inr (i, 0)) ∪ B (.inr (i, 1)) ∪ B (.inr (i, 2)) := fun i ↦ by
    by_contra hno; push Not at hno
    have hno' : ∀ j : Fin 3, ∀ k : Fin t, Sum.inl k ∉ B (.inr (i, j)) := fun j k hk ↦ by
      rcases fin_three_cases j with rfl | rfl | rfl <;>
        first | exact hno k (.inl (.inl hk)) | exact hno k (.inl (.inr hk)) | exact hno k (.inr hk)
    obtain ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj
      (intersectingC4Graph_adj_inr.mpr ⟨rfl, Or.inr rfl⟩ :
        (intersectingC4Graph t).Adj (.inr (i, 1)) (.inr (i, 0)))
    obtain ⟨x', hx', z, hz, hxz⟩ := hB.exists_adj
      (intersectingC4Graph_adj_inr.mpr ⟨rfl, Or.inl rfl⟩ :
        (intersectingC4Graph t).Adj (.inr (i, 1)) (.inr (i, 2)))
    exact joinMatchingGraph_branch_fork_false (hB.disjoint (by simp)) (hB.disjoint (by simp))
      (hno' 1) (hno' 0) (hno' 2) (hB.connected (.inr (i, 1))) hx hx' hy hz hxy hxz
  let k : Fin t → Fin t := fun i ↦ (hblade i).choose
  have hk_mem : ∀ i : Fin t,
      Sum.inl (k i) ∈ B (.inr (i, 0)) ∪ B (.inr (i, 1)) ∪ B (.inr (i, 2)) :=
    fun i ↦ (hblade i).choose_spec
  have hk_inj : Function.Injective k := fun i j hij ↦ by
    by_contra hne
    have hdisj : Disjoint (B (.inr (i, 0)) ∪ B (.inr (i, 1)) ∪ B (.inr (i, 2)))
        (B (.inr (j, 0)) ∪ B (.inr (j, 1)) ∪ B (.inr (j, 2))) := by
      refine Disjoint.union_left (Disjoint.union_left ?_ ?_) ?_ <;>
        refine Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_ <;>
        exact hB.disjoint (by simp [hne])
    exact Set.disjoint_left.mp hdisj (hk_mem i) (hij ▸ hk_mem j)
  have hk_surj := ((Fintype.bijective_iff_injective_and_card k).mpr ⟨hk_inj, rfl⟩).2
  have hmem_disj : ∀ {r : Fin t} {v : Fin 1 ⊕ (Fin t × Fin 3)} {a : Fin t},
      (∀ j : Fin 3, v ≠ .inr (r, j)) → a = k r → Sum.inl a ∉ B v := by
    rintro r v _ hne rfl ha
    rcases hk_mem r with (h0 | h1) | h2 <;>
      [exact Set.disjoint_left.mp (hB.disjoint (hne 0)) ha h0;
       exact Set.disjoint_left.mp (hB.disjoint (hne 1)) ha h1;
       exact Set.disjoint_left.mp (hB.disjoint (hne 2)) ha h2]
  have hhub_no : ∀ a : Fin t, Sum.inl a ∉ B (.inl 0) := fun a ha ↦
    let ⟨i, hi⟩ := hk_surj a; hmem_disj (fun _ ↦ by simp) hi.symm ha
  have hk_eq_of_mem : ∀ {i₀ : Fin t} {j : Fin 3} {a : Fin t},
      Sum.inl a ∈ B (.inr (i₀, j)) → a = k i₀ := fun {i₀ j a} ha ↦ by
    obtain ⟨r, rfl⟩ := hk_surj a; suffices r = i₀ by rw [this]
    by_contra hne; exact hmem_disj (fun j' h ↦ hne (Prod.ext_iff.mp (Sum.inr.inj h)).1.symm) rfl ha
  have huniq_blade : ∀ (i : Fin t) {j₁ j₂ : Fin 3}, j₁ ≠ j₂ →
      (∃ a₁ : Fin t, Sum.inl a₁ ∈ B (.inr (i, j₁))) →
      (∃ a₂ : Fin t, Sum.inl a₂ ∈ B (.inr (i, j₂))) → False := by
    rintro i j₁ j₂ hj ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩
    rw [hk_eq_of_mem ha₁] at ha₁; rw [hk_eq_of_mem ha₂] at ha₂
    exact Set.disjoint_left.mp (hB.disjoint (by simp [hj])) ha₁ ha₂
  let i₀ : Fin t := ⟨0, ht⟩
  have hfork : ∀ {b d : Fin 3}, (b = 0 ∧ d = 2) ∨ (b = 2 ∧ d = 0) →
      (∀ a : Fin t, Sum.inl a ∉ B (.inr (i₀, b))) → False := fun {b d} hbd hno_b ↦ by
    have hbd_adj : (intersectingC4Graph t).Adj (.inl 0) (.inr (i₀, b)) ∧
        (intersectingC4Graph t).Adj (.inr (i₀, b)) (.inr (i₀, 1)) ∧
        (intersectingC4Graph t).Adj (.inl 0) (.inr (i₀, d)) := by
      rcases hbd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [intersectingC4Graph_adj_inl_inr]
    have h1_hit : ∃ a : Fin t, Sum.inl a ∈ B (.inr (i₀, 1)) := by
      by_contra hno1; push Not at hno1
      obtain ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj hbd_adj.1.symm
      obtain ⟨x', hx', z, hz, hxz⟩ := hB.exists_adj hbd_adj.2.1
      exact joinMatchingGraph_branch_fork_false (hB.disjoint (by simp)) (hB.disjoint (by simp))
        hno_b hhub_no hno1 (hB.connected (.inr (i₀, b))) hx hx' hy hz hxy hxz
    have hd_hit : ∃ a : Fin t, Sum.inl a ∈ B (.inr (i₀, d)) := by
      by_contra hnod; push Not at hnod
      obtain ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj hbd_adj.1
      obtain ⟨x', hx', z, hz, hxz⟩ := hB.exists_adj hbd_adj.2.2
      exact joinMatchingGraph_branch_fork_false (hB.disjoint (by simp))
        (hB.disjoint (by rcases hbd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp))
        hhub_no hno_b hnod (hB.connected (.inl 0)) hx hx' hy hz hxy hxz
    exact huniq_blade i₀ (by rcases hbd with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide) h1_hit hd_hit
  by_cases h0 : ∃ a : Fin t, Sum.inl a ∈ B (.inr (i₀, 0))
  · exact hfork (Or.inr ⟨rfl, rfl⟩) fun a ha ↦ huniq_blade i₀ (by decide) h0 ⟨a, ha⟩
  · push Not at h0; exact hfork (Or.inl ⟨rfl, rfl⟩) h0

/-- Spectral radius lower bound: `√(t * m) ≤ (joinMatchingGraph t m).adjSpectralRadius`. -/
theorem adjSpectralRadius_completeBipartite_le_joinMatchingGraph (t m : ℕ) :
    Real.sqrt ((t : ℝ) * (m : ℝ)) ≤ (joinMatchingGraph t m).adjSpectralRadius := by
  classical
  have hle : completeBipartiteGraph (Fin t) (Fin m) ≤ joinMatchingGraph t m := by
    rintro (a | b) (a' | b') <;> simp
  calc Real.sqrt ((t : ℝ) * (m : ℝ))
      = (completeBipartiteGraph (Fin t) (Fin m)).adjSpectralRadius :=
        (adjSpectralRadius_completeBipartiteGraph_fin t m).symm
    _ ≤ (joinMatchingGraph t m).adjSpectralRadius := adjSpectralRadius_mono hle

end SplitAndJoinMatching

/-! ### 4. Pendant-Leaf Preservation, Component Spectral Radius, and Extremal Connectivity -/

section PendantLeavesAndConnectivity

/-- The graph obtained from `G` by keeping edges inside `C` and attaching every vertex `w ∉ C` as
a pendant leaf to `v₀` (provided `v₀ ∈ C`). -/
def attachLeaves {V : Type*} (G : SimpleGraph V) (C : Set V) (v₀ : V) : SimpleGraph V where
  Adj x y :=
    (x ∈ C ∧ y ∈ C ∧ G.Adj x y) ∨ (x = v₀ ∧ v₀ ∈ C ∧ y ∉ C) ∨ (y = v₀ ∧ v₀ ∈ C ∧ x ∉ C)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hx, hy, hxy⟩ | h | h <;>
      first | exact Or.inl ⟨hy, hx, hxy.symm⟩ | exact Or.inr (Or.inr h) | exact Or.inr (Or.inl h)⟩
  loopless := ⟨fun x h ↦ by
    rcases h with ⟨_, _, hxx⟩ | ⟨rfl, hv₀, hx⟩ | ⟨rfl, hv₀, hx⟩ <;>
      first | exact G.loopless.irrefl x hxx | exact hx hv₀⟩

/-- Definitional unfolding of `attachLeaves SimpleGraph`. -/
theorem attachLeaves_def {V : Type*} (G : SimpleGraph V) (C : Set V) (v₀ : V) :
    (attachLeaves G C v₀).Adj = fun x y ↦
      (x ∈ C ∧ y ∈ C ∧ G.Adj x y) ∨
        (x = v₀ ∧ v₀ ∈ C ∧ y ∉ C) ∨ (y = v₀ ∧ v₀ ∈ C ∧ x ∉ C) := rfl

/-- Decidability of adjacency in `attachLeaves SimpleGraph`. -/
instance instDecidableRelAttachLeavesAdj {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : Set V) [DecidablePred (· ∈ C)] (v₀ : V) :
    DecidableRel (attachLeaves G C v₀).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _ ∨ _))

@[simp, grind =] theorem attachLeaves_adj {V : Type*} {G : SimpleGraph V} {C : Set V} {v₀ x y : V} :
    (attachLeaves G C v₀).Adj x y ↔
      (x ∈ C ∧ y ∈ C ∧ G.Adj x y) ∨
        (x = v₀ ∧ v₀ ∈ C ∧ y ∉ C) ∨ (y = v₀ ∧ v₀ ∈ C ∧ x ∉ C) := Iff.rfl

/-- Simplified adjacency characterization for `attachLeaves SimpleGraph` when `v₀ ∈ C`. -/
theorem attachLeaves_adj_of_mem {V : Type*} {G : SimpleGraph V} {C : Set V} {v₀ : V}
    (hv₀ : v₀ ∈ C) {x y : V} :
    (attachLeaves G C v₀).Adj x y ↔
      (x ∈ C ∧ y ∈ C ∧ G.Adj x y) ∨ (x = v₀ ∧ y ∉ C) ∨ (y = v₀ ∧ x ∉ C) := by simp [hv₀]

/-- Restricting `attachLeaves G C v₀` to `C` recovers `G.induce C`. -/
theorem induce_attachLeaves {V : Type*} (G : SimpleGraph V) (C : Set V) (v₀ : V) :
    (attachLeaves G C v₀).induce C = G.induce C := by ext ⟨x, hx⟩ ⟨y, hy⟩; simp [hx, hy]

/-- Attaching pendant leaves from outside `C` to `v₀ ∈ C` yields a connected graph whenever
`G.induce C` is connected. -/
theorem connected_attachLeaves {V : Type*} {G : SimpleGraph V} {C : Set V} {v₀ : V}
    (hC : (G.induce C).Connected) (hv₀ : v₀ ∈ C) : (attachLeaves G C v₀).Connected := by
  have : Nonempty V := ⟨v₀⟩
  have hreach : ∀ x : V, (attachLeaves G C v₀).Reachable v₀ x := fun x ↦ by
    by_cases hx : x ∈ C
    · have hp := hC.preconnected ⟨v₀, hv₀⟩ ⟨x, hx⟩
      rw [← induce_attachLeaves G C v₀] at hp; exact hp.map (Embedding.induce C).toHom
    · exact Adj.reachable ((attachLeaves_adj_of_mem hv₀).mpr (Or.inr (Or.inl ⟨rfl, hx⟩)))
  exact ⟨fun x y ↦ (hreach x).symm.trans (hreach y)⟩

private lemma attachLeaves_adj_eq_of_notMem {V : Type*} {G : SimpleGraph V} {C : Set V}
    {v₀ a b : V} (hv₀ : v₀ ∈ C) (ha : a ∉ C) (hab : (attachLeaves G C v₀).Adj a b) : b = v₀ := by
  rcases (attachLeaves_adj_of_mem hv₀).mp hab with ⟨ha', _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
    first | exact absurd ha' ha | exact absurd hv₀ ha | rfl

private lemma attachLeaves_reachable_induce_of_walk {V : Type*} {G : SimpleGraph V} {C : Set V}
    {v₀ : V} (hv₀ : v₀ ∈ C) {S : Set V} :
    ∀ (n : ℕ) {u v : S} (p : ((attachLeaves G C v₀).induce S).Walk u v)
      (huC : u.1 ∈ C) (hvC : v.1 ∈ C), p.length ≤ n →
      (G.induce (S ∩ C)).Reachable ⟨u.1, u.2, huC⟩ ⟨v.1, v.2, hvC⟩
  | _, _, _, .nil, _, _, _ => .refl _
  | n + 1, u, v, .cons (v := w) hadj q, huC, hvC, hlen => by
    by_cases hwC : w.1 ∈ C
    · have hadj' : (G.induce (S ∩ C)).Adj ⟨u.1, u.2, huC⟩ ⟨w.1, w.2, hwC⟩ := by
        rcases (attachLeaves_adj_of_mem hv₀).mp hadj with ⟨_, _, hG⟩ | ⟨_, hnw⟩ | ⟨_, hnu⟩ <;>
          first | exact hG | exact absurd hwC hnw | exact absurd huC hnu
      exact hadj'.reachable.trans
        (attachLeaves_reachable_induce_of_walk hv₀ n q hwC hvC (by simp at hlen; omega))
    · have hu_eq : u.1 = v₀ := attachLeaves_adj_eq_of_notMem hv₀ hwC hadj.symm
      cases q with
      | nil => exact absurd hvC hwC
      | @cons _ w' _ hadj2 q2 =>
        have hw'_eq : w'.1 = v₀ := attachLeaves_adj_eq_of_notMem hv₀ hwC hadj2
        have hw'C : w'.1 ∈ C := hw'_eq ▸ hv₀
        have hreach := attachLeaves_reachable_induce_of_walk hv₀ n q2 hw'C hvC
          (by simp only [Walk.length_cons] at hlen; omega)
        exact (Subtype.ext (hw'_eq.trans hu_eq.symm) :
          (⟨w'.1, w'.2, hw'C⟩ : ↥(S ∩ C)) = ⟨u.1, u.2, huC⟩) ▸ hreach

private lemma attachLeaves_exists_adj_mem_notMem_of_walk {V : Type*} {G : SimpleGraph V}
    {C : Set V} {v₀ : V} {S : Set V} :
    ∀ {u v : S}, ((attachLeaves G C v₀).induce S).Walk u v → u.1 ∉ C → v.1 ∈ C →
      ∃ a ∈ S, ∃ b ∈ S, a ∉ C ∧ b ∈ C ∧ (attachLeaves G C v₀).Adj a b
  | _, _, .nil, huC, hvC => absurd hvC huC
  | u, _, .cons (v := w) hadj q, huC, hvC => by
    classical
    by_cases hwC : w.1 ∈ C
    · exact ⟨u.1, u.2, w.1, w.2, huC, hwC, hadj⟩
    · exact attachLeaves_exists_adj_mem_notMem_of_walk q hwC hvC

/-- If every vertex of `H` has degree at least `2` and `G` is `H`-minor-free, then
`attachLeaves G C v₀` (with `v₀ ∈ C`) is also `H`-minor-free. -/
theorem not_isMinor_attachLeaves_of_two_le_degree {W V : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hdeg : ∀ x : W, 2 ≤ H.degree x)
    {G : SimpleGraph V} (hfree : ¬ IsMinor H G) {C : Set V} {v₀ : V} (hv₀ : v₀ ∈ C) :
    ¬ IsMinor H (attachLeaves G C v₀) := by
  classical
  rintro ⟨B, hB⟩
  let G' := attachLeaves G C v₀
  let B' : W → Set V := fun x ↦ B x ∩ C
  have hB'_ne : ∀ x : W, (B' x).Nonempty := fun x ↦ by
    by_contra hmt; rw [Set.not_nonempty_iff_eq_empty] at hmt
    have hsub : ∀ a ∈ B x, a ∉ C := fun a ha haC ↦
      Set.eq_empty_iff_forall_notMem.mp hmt a ⟨ha, haC⟩
    have hno_edge : ∀ a b : B x, ¬ (G'.induce (B x)).Adj a b := fun a b hab ↦ by
      have hbv : b.1 = v₀ := attachLeaves_adj_eq_of_notMem hv₀ (hsub a.1 a.2) hab
      exact hsub b.1 b.2 (hbv.symm ▸ hv₀)
    obtain ⟨w, hw⟩ := hB.nonempty x
    have hsing : ∀ a ∈ B x, a = w := fun a ha ↦ by
      obtain ⟨p⟩ := (hB.connected x).preconnected ⟨w, hw⟩ ⟨a, ha⟩
      cases p with | nil => rfl | cons hadj _ => exact False.elim (hno_edge _ _ hadj)
    have htwo : 2 ≤ (H.neighborFinset x).card := by rw [card_neighborFinset_eq_degree]; exact hdeg x
    obtain ⟨y₁, hy₁, y₂, hy₂, hyne⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by decide) htwo)
    rw [mem_neighborFinset] at hy₁ hy₂
    obtain ⟨a₁, ha₁, b₁, hb₁, hab₁⟩ := hB.exists_adj hy₁
    obtain ⟨a₂, ha₂, b₂, hb₂, hab₂⟩ := hB.exists_adj hy₂
    rw [hsing a₁ ha₁] at hab₁; rw [hsing a₂ ha₂] at hab₂
    exact Set.disjoint_left.mp (hB.disjoint hyne)
      (attachLeaves_adj_eq_of_notMem hv₀ (hsub w hw) hab₁ ▸ hb₁)
      (attachLeaves_adj_eq_of_notMem hv₀ (hsub w hw) hab₂ ▸ hb₂)
  refine hfree ((isMinor_iff _ _).mpr ⟨B', (isMinorModel_iff _ _ _).mpr ⟨hB'_ne, ?_, ?_, ?_⟩⟩)
  · intro x; rw [connected_iff]
    refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_, ⟨⟨(hB'_ne x).some, (hB'_ne x).some_mem⟩⟩⟩
    obtain ⟨p⟩ := (hB.connected x).preconnected ⟨a, ha.1⟩ ⟨b, hb.1⟩
    exact attachLeaves_reachable_induce_of_walk hv₀ p.length p ha.2 hb.2 le_rfl
  · exact fun _ _ hne ↦ (hB.disjoint hne).mono Set.inter_subset_left Set.inter_subset_left
  · have hcontra : ∀ {z₁ z₂ : W} {u v : V},
        z₁ ≠ z₂ → u ∈ B z₁ → u ∉ C → v ∈ B z₂ → v = v₀ → False := by
      intro z₁ z₂ u v hne huB huC hvB hv0
      obtain ⟨c, hcB, hcC⟩ := hB'_ne z₁
      obtain ⟨p⟩ := (hB.connected z₁).preconnected ⟨u, huB⟩ ⟨c, hcB⟩
      obtain ⟨_, _, w, hwB, hw0, _, huw⟩ := attachLeaves_exists_adj_mem_notMem_of_walk p huC hcC
      exact Set.disjoint_left.mp (hB.disjoint hne)
        (attachLeaves_adj_eq_of_notMem hv₀ hw0 huw ▸ hwB) (hv0 ▸ hvB)
    intro x y hxy; obtain ⟨a, ha, b, hb, hab⟩ := hB.exists_adj hxy
    rcases (attachLeaves_adj_of_mem hv₀).mp hab with ⟨haC, hbC, hG⟩ | ⟨rfl, hbC⟩ | ⟨rfl, haC⟩
    · exact ⟨a, ⟨ha, haC⟩, b, ⟨hb, hbC⟩, hG⟩
    · exact False.elim (hcontra hxy.ne.symm hb hbC ha rfl)
    · exact False.elim (hcontra hxy.ne ha haC hb rfl)

/-- Equivalence form of `Papers.arxiv_2301_06008.not_isMinor_attachLeaves_of_two_le_degree` for
any graph `G'` keeping edges inside `C` and making every `w ∉ C` adjacent solely to `v₀ ∈ C`. -/
theorem not_isMinor_of_attachLeaves_of_two_le_degree {W V : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hdeg : ∀ x : W, 2 ≤ H.degree x)
    {G G' : SimpleGraph V} (hfree : ¬ IsMinor H G) {C : Set V} {v₀ : V} (hv₀ : v₀ ∈ C)
    (hG' : ∀ x y : V, G'.Adj x y ↔
      (x ∈ C ∧ y ∈ C ∧ G.Adj x y) ∨ (x = v₀ ∧ y ∉ C) ∨ (y = v₀ ∧ x ∉ C)) :
    ¬ IsMinor H G' := by
  have heq : G' = attachLeaves G C v₀ := by ext x y; rw [hG', attachLeaves_adj_of_mem hv₀]
  exact heq ▸ not_isMinor_attachLeaves_of_two_le_degree hdeg hfree hv₀

/-- Any nonempty finite simple graph has a connected component whose induced subgraph attains the
full adjacency spectral radius. -/
theorem exists_component_adjSpectralRadius_eq {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ c : G.ConnectedComponent,
      ∀ [Fintype c.supp] [DecidableRel (G.induce c.supp).Adj],
        (G.induce c.supp).adjSpectralRadius = G.adjSpectralRadius := by
  classical
  obtain ⟨x, hx_nn, hx1, heig⟩ := G.exists_unit_nonneg_eigenvector_adjSpectralRadius
  have hx_ne : x ≠ 0 := fun h0 ↦ by simp [h0] at hx1
  obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hx_ne
  refine ⟨G.connectedComponentMk v₀, fun [Fintype _] [DecidableRel _] ↦ ?_⟩
  let c := G.connectedComponentMk v₀
  let y : c.supp → ℝ := fun u ↦ x u.1
  have hy_nn : ∀ u : c.supp, 0 ≤ y u := fun u ↦ hx_nn u.1
  have hy_ne : y ≠ 0 := Function.ne_iff.mpr ⟨⟨v₀, (c.mem_supp_iff v₀).mpr rfl⟩, hv₀⟩
  have hy_eig : (G.induce c.supp).adjMatrix ℝ *ᵥ y = G.adjSpectralRadius • y := by
    ext u
    have hu_row := congrFun heig u.1
    simp only [Matrix.mulVec, dotProduct, adjMatrix_apply, Pi.smul_apply, smul_eq_mul] at hu_row ⊢
    have hif : ∀ w : c.supp, (if (G.induce c.supp).Adj u w then (1 : ℝ) else 0) =
        if G.Adj u.1 w.1 then 1 else 0 := fun w ↦ by by_cases h : G.Adj u.1 w.1 <;> simp [h]
    simp_rw [hif]
    change ∑ w : c.supp, (if G.Adj u.1 w.1 then (1 : ℝ) else 0) * x w.1 =
      G.adjSpectralRadius * x u.1
    rw [← hu_row]
    have hsum_sub :
        (∑ w ∈ (Finset.univ : Finset V).filter (· ∈ c.supp),
          (if G.Adj u.1 w then (1 : ℝ) else 0) * x w) =
        ∑ w : V, (if G.Adj u.1 w then (1 : ℝ) else 0) * x w :=
      Finset.sum_subset (Finset.filter_subset _ _) fun w _ hw ↦ by
        have hna : ¬ G.Adj u.1 w := fun hadj ↦
          hw (Finset.mem_filter.mpr ⟨Finset.mem_univ w, c.mem_supp_of_adj_mem_supp u.2 hadj⟩)
        simp [hna]
    rw [← hsum_sub]
    exact (Finset.sum_subtype (Finset.univ.filter (· ∈ c.supp)) (p := (· ∈ c.supp))
      (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))
      (fun w ↦ (if G.Adj u.1 w then (1 : ℝ) else 0) * x w)).symm
  have hconn : (G.induce c.supp).Connected := c.connected_toSimpleGraph
  exact (@Connected.eq_adjSpectralRadius_of_nonneg_mulVec_eq_smul _ _ (G.induce c.supp) _
    hconn y hy_nn hy_ne _ hy_eig).symm

/-- If every vertex of `H` has degree at least `2`, then any nonempty finite `H`-minor-free graph
maximizing `adjSpectralRadius` among all `H`-minor-free graphs on `V` is connected. -/
theorem connected_of_max_adjSpectralRadius_of_not_isMinor {W V : Type*} [Fintype W] [Fintype V]
    [Nonempty V] {H : SimpleGraph W} [DecidableRel H.Adj] (hdeg : ∀ x : W, 2 ≤ H.degree x)
    {G : SimpleGraph V} [DecidableRel G.Adj] (hfree : ¬ IsMinor H G)
    (hmax : ∀ (G' : SimpleGraph V) [DecidableRel G'.Adj],
      ¬ IsMinor H G' → G'.adjSpectralRadius ≤ G.adjSpectralRadius) :
    G.Connected := by
  classical
  by_contra hnconn
  obtain ⟨c, hc⟩ := exists_component_adjSpectralRadius_eq G
  have hne_univ : c.supp ≠ Set.univ := fun huniv ↦ hnconn ⟨fun u v ↦
    c.reachable_of_mem_supp (huniv.symm ▸ Set.mem_univ u) (huniv.symm ▸ Set.mem_univ v)⟩
  obtain ⟨v₀, hv₀⟩ := c.nonempty_supp
  let G' := attachLeaves G c.supp v₀
  have hG'_conn := connected_attachLeaves c.connected_toSimpleGraph hv₀
  have hG'_free := not_isMinor_attachLeaves_of_two_le_degree hdeg hfree hv₀
  have hlt := hG'_conn.adjSpectralRadius_induce_lt_of_ssubset c.nonempty_supp hne_univ
  have hiso : G'.induce c.supp ≃g G.induce c.supp :=
    { toEquiv := Equiv.refl _
      map_rel_iff' := fun {a b} ↦ by
        change (G.induce c.supp).Adj a b ↔ (G'.induce c.supp).Adj a b; rw [induce_attachLeaves] }
  linarith [hmax G' hG'_free, hiso.adjSpectralRadius_eq.trans hc]

private lemma sqrt_mul_le_adjSpectralRadius_of_comap {V : Type*} [Fintype V] {k : ℕ}
    (hkV : k ≤ Fintype.card V) {G'₀ : SimpleGraph (Fin k ⊕ Fin (Fintype.card V - k))}
    [DecidableRel G'₀.Adj] (hconn : G'₀.Connected)
    (hbound : Real.sqrt ((k : ℝ) * ((Fintype.card V - k : ℕ) : ℝ)) ≤ G'₀.adjSpectralRadius)
    {W : Type*} {H : SimpleGraph W} (hfree : ¬ IsMinor H G'₀)
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hmax : ∀ (G' : SimpleGraph V) [DecidableRel G'.Adj],
      G'.Connected → ¬ IsMinor H G' → G'.adjSpectralRadius ≤ G.adjSpectralRadius) :
    Real.sqrt ((k : ℝ) * ((Fintype.card V - k : ℕ) : ℝ)) ≤ G.adjSpectralRadius := by
  classical
  have hcard : Fintype.card V = Fintype.card (Fin k ⊕ Fin (Fintype.card V - k)) := by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  let G' : SimpleGraph V := G'₀.comap (Fintype.equivOfCardEq hcard)
  let φ : G' ≃g G'₀ := Iso.comap (Fintype.equivOfCardEq hcard) G'₀
  calc Real.sqrt ((k : ℝ) * ((Fintype.card V - k : ℕ) : ℝ))
      ≤ G'₀.adjSpectralRadius := hbound
    _ = G'.adjSpectralRadius := φ.adjSpectralRadius_eq.symm
    _ ≤ G.adjSpectralRadius :=
        hmax G' (φ.symm.connected_iff.mp hconn) (φ.isMinor_congr_right.not.mpr hfree)

/-- Spectral radius lower bound for connected $F_s$-minor-free maximizers: for `1 ≤ s ≤ |V|`, any
graph maximizing `adjSpectralRadius` among connected $F_s$-minor-free graphs on `V` satisfies
`√(s * (|V| - s)) ≤ G.adjSpectralRadius`. -/
theorem sqrt_mul_le_adjSpectralRadius_of_max_friendshipMinorFree {V : Type*} [Fintype V]
    {s : ℕ} (hs : 1 ≤ s) (hsV : s ≤ Fintype.card V) {G : SimpleGraph V} [DecidableRel G.Adj]
    (hmax : ∀ (G' : SimpleGraph V) [DecidableRel G'.Adj],
      G'.Connected → ¬ IsMinor (friendshipGraph s) G' →
        G'.adjSpectralRadius ≤ G.adjSpectralRadius) :
    Real.sqrt ((s : ℝ) * ((Fintype.card V - s : ℕ) : ℝ)) ≤ G.adjSpectralRadius :=
  sqrt_mul_le_adjSpectralRadius_of_comap hsV (connected_splitExtremalGraph hs)
    (adjSpectralRadius_completeBipartite_le_splitExtremalGraph s (Fintype.card V - s))
    (not_isMinor_friendshipGraph_splitExtremalGraph hs) hmax

/-- Spectral radius lower bound for connected $Q_t$-minor-free maximizers: for `1 ≤ t ≤ |V|`, any
graph maximizing `adjSpectralRadius` among connected $Q_t$-minor-free graphs on `V` satisfies
`√(t * (|V| - t)) ≤ G.adjSpectralRadius`. -/
theorem sqrt_mul_le_adjSpectralRadius_of_max_intersectingC4MinorFree {V : Type*} [Fintype V]
    {t : ℕ} (ht : 1 ≤ t) (htV : t ≤ Fintype.card V) {G : SimpleGraph V} [DecidableRel G.Adj]
    (hmax : ∀ (G' : SimpleGraph V) [DecidableRel G'.Adj],
      G'.Connected → ¬ IsMinor (intersectingC4Graph t) G' →
        G'.adjSpectralRadius ≤ G.adjSpectralRadius) :
    Real.sqrt ((t : ℝ) * ((Fintype.card V - t : ℕ) : ℝ)) ≤ G.adjSpectralRadius :=
  sqrt_mul_le_adjSpectralRadius_of_comap htV (connected_joinMatchingGraph ht)
    (adjSpectralRadius_completeBipartite_le_joinMatchingGraph t (Fintype.card V - t))
    (not_isMinor_intersectingC4Graph_joinMatchingGraph ht) hmax

end PendantLeavesAndConnectivity

end Papers.arxiv_2301_06008
