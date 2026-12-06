module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Ravindra, Sanghita Ghosh, and
   Abraham V. M., "Odd sun-free Triangulated Graphs are $S$-perfect", arXiv:2305.03540 (v1),
   https://arxiv.org/abs/2305.03540v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import PaperLib.Optimization.IntegerProgramming.BalancedMatrix.Defs
public import Papers.arxiv_2305_03540.BalancedNeighborhood

import Mathlib.Combinatorics.SimpleGraph.Metric
import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Combinatorics.SimpleGraph.Paths

/-!
# Chordal Odd-Cycle Submatrices and Edge Contraction

Infrastructure for analyzing odd-cycle submatrices of the closed-neighborhood matrix of a chordal
graph in Ravindra, Ghosh, and Abraham, *Odd sun-free Triangulated Graphs are $S$-perfect*
(`main.tex`, `arXiv:2305.03540v1`): chordless-cycle obstruction
(`shortest_chordless_cycle_of_two_nbrs`), disjointness of row and column ranges of an odd-cycle
submatrix of `closedNeighborMatrix` (`disjoint_range_of_isOddCycleSubmatrix_closedNeighborMatrix`),
and preservation of chordality under single-edge contraction (`contractEdgeGraph`,
`isChordal_contractEdgeGraph`).

## Main declarations

- `shortest_chordless_cycle_of_two_nbrs`: two non-adjacent neighbors of `x` connected in a set
  `S` where `x` has no other neighbors violate chordality.
- `disjoint_range_of_isOddCycleSubmatrix_closedNeighborMatrix`: row and column ranges of any
  odd-cycle submatrix of `closedNeighborMatrix G` are disjoint when `G` is chordal.
- `contractEdgeGraph`, `contractEdgeGraph_adj`, `isChordal_contractEdgeGraph`: contracting a
  single edge preserves chordality.

## Source correspondence

Supports the main theorem (`\ref{main}`, lines 251–258) of
`main.tex` (`arXiv:2305.03540v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_03540

open SimpleGraph

/-! ### 1. Chordless Cycles and Disjoint Odd-Cycle Submatrices -/

section ChordalDisjoint

variable {V : Type*}

private lemma fin_ne_add_one {k : ℕ} [NeZero k] (hk : 3 ≤ k) (i : Fin k) : i ≠ i + 1 := by
  intro h; have hv := congrArg Fin.val (add_left_cancel (show i + 1 = i + 0 by simpa using h.symm))
  simp [Nat.mod_eq_of_lt (by omega : 1 < k)] at hv

private lemma fin_ne_add_two {k : ℕ} [NeZero k] (hk : 3 ≤ k) (i : Fin k) : i ≠ i + 1 + 1 := by
  intro h; have hv := congrArg Fin.val
    (add_left_cancel (show i + (1 + 1) = i + 0 by simpa [add_assoc] using h.symm))
  simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < k),
    Nat.mod_eq_of_lt (by omega : 2 < k)] at hv

private lemma walk_length_ge_two {H : SimpleGraph V} {a b : V} (hne : a ≠ b)
    (hnadj : ¬ H.Adj a b) (p : H.Walk a b) : 2 ≤ p.length := by
  cases p with
  | nil => exact (hne rfl).elim
  | cons h q => cases q with
    | nil => exact (hnadj h).elim
    | cons _ _ => simp

/-- If `x ∉ S` is adjacent to non-adjacent `u, v ∈ S` and has no other neighbors in `S`, then
`u` and `v` cannot lie in the same connected component of `G.induce S` when `G` is chordal. -/
theorem shortest_chordless_cycle_of_two_nbrs {G : SimpleGraph V} (hG : G.IsChordal)
    {x u v : V} {S : Set V} (hx : x ∉ S) (hxu : G.Adj x u) (hxv : G.Adj x v)
    (huv_ne : u ≠ v) (huv_nadj : ¬ G.Adj u v)
    (honly : ∀ z ∈ S, G.Adj x z → z = u ∨ z = v)
    {huS : u ∈ S} {hvS : v ∈ S}
    (hreach : (G.induce S).Reachable ⟨u, huS⟩ ⟨v, hvS⟩) : False := by
  classical
  obtain ⟨w₀⟩ := hreach
  let uS : S := ⟨u, huS⟩; let vS : S := ⟨v, hvS⟩
  let P : ℕ → Prop := fun len ↦ ∃ p : (G.induce S).Walk uS vS, p.length = len
  obtain ⟨p, hp_len⟩ := Nat.find_spec (⟨w₀.length, w₀, rfl⟩ : ∃ len, P len)
  have hp_min : ∀ q : (G.induce S).Walk uS vS, p.length ≤ q.length :=
    fun q ↦ hp_len ▸ Nat.find_min' _ ⟨q, rfl⟩
  have hp_path : p.IsPath := p.bypass_eq_self_iff_isPath.mp
    (p.length_le_bypass_length_iff.mp (hp_min p.bypass))
  have hp_chordless : p.IsChordless := by
    rw [Walk.isChordless_iff_forall_mem_edges]; intro a b ha hb hadj; by_contra hnot
    obtain ⟨ia, hia, hia_le⟩ := Walk.mem_support_iff_exists_getVert.mp ha
    obtain ⟨ib, hib, hib_le⟩ := Walk.mem_support_iff_exists_getVert.mp hb
    wlog hle : ia ≤ ib generalizing a b ia ib
    · rw [Sym2.eq_swap] at hnot
      exact this hb ha hadj.symm hnot ib hib hib_le ia hia hia_le (by omega)
    have hlt : ia + 1 < ib := by
      rcases eq_or_lt_of_le hle with rfl | hlt'
      · exact (hadj.ne (hia.symm.trans hib)).elim
      · by_cases h1 : ia + 1 = ib
        · exact (hnot (hia ▸ hib ▸ h1 ▸ p.mk_mem_edges_iff_exists.mpr ⟨ia, by omega, rfl⟩)).elim
        · omega
    let q : (G.induce S).Walk uS vS :=
      ((p.take ia).copy rfl hia).append (Walk.cons hadj ((p.drop ib).copy hib rfl))
    have hq_lt : q.length < p.length := by
      simp only [q, Walk.length_append, Walk.length_cons, Walk.length_copy,
        Walk.take_length, Walk.drop_length]; omega
    exact absurd (hp_min q) (by omega)
  let pG : G.Walk u v := p.map (Embedding.induce S).toHom
  have hpG_path : pG.IsPath := hp_path.map Subtype.coe_injective
  have hpG_len : 2 ≤ pG.length := walk_length_ge_two huv_ne huv_nadj pG
  have hpG_supp : ∀ z ∈ pG.support, z ∈ S := fun z hz ↦ by
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp (Walk.support_map _ p ▸ hz); exact w.2
  have hx_not : x ∉ pG.support := fun h ↦ hx (hpG_supp _ h)
  let c : G.Walk x x := Walk.cons hxu (pG.concat hxv.symm)
  have hc_cyc : c.IsCycle := by
    rw [Walk.isCycle_iff_isPath_tail_and_le_length]
    exact ⟨by simpa [c] using (Walk.isPath_concat hxv.symm).mpr ⟨hpG_path, hx_not⟩,
      by simp only [c, Walk.length_cons, Walk.length_concat]; omega⟩
  have hcl_c : c.IsChordless := by
    rw [Walk.isChordless_iff_forall_mem_edges]; intro a b ha hb hadj
    have hmem_c : ∀ z ∈ c.support, z = x ∨ z ∈ pG.support := fun z hz ↦ by
      simp only [c, Walk.support_cons, Walk.support_concat, List.mem_cons,
        List.mem_append, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | h1 | rfl <;> tauto
    have hpe_sub : ∀ e ∈ pG.edges, e ∈ c.edges := fun e he ↦ by
      simp only [c, Walk.edges_cons, Walk.edges_concat, List.mem_cons,
        List.concat_eq_append, List.mem_append]
      exact Or.inr (Or.inl he)
    have hxe1 : s(x, u) ∈ c.edges := by simp [c]
    have hxe2 : s(x, v) ∈ c.edges := by
      simp only [c, Walk.edges_cons, Walk.edges_concat, List.mem_cons,
        List.concat_eq_append, List.mem_append, List.not_mem_nil, or_false]
      exact Or.inr (Or.inr Sym2.eq_swap)
    rcases hmem_c a ha with rfl | haP <;> rcases hmem_c b hb with rfl | hbP
    · exact (G.irrefl hadj).elim
    · rcases honly b (hpG_supp b hbP) hadj with rfl | rfl
      exacts [hxe1, hxe2]
    · rcases honly a (hpG_supp a haP) hadj.symm with rfl | rfl
      exacts [Sym2.eq_swap ▸ hxe1, Sym2.eq_swap ▸ hxe2]
    · obtain ⟨a', ha'P, rfl⟩ := List.mem_map.mp (Walk.support_map _ p ▸ haP)
      obtain ⟨b', hb'P, rfl⟩ := List.mem_map.mp (Walk.support_map _ p ▸ hbP)
      have he := hp_chordless.mem_edges ha'P hb'P hadj
      exact hpe_sub _ ((Walk.edges_map _ p) ▸ List.mem_map.mpr ⟨s(a', b'), he, rfl⟩)
  exact hG hc_cyc (by simp only [c, Walk.length_cons, Walk.length_concat]; omega) hcl_c

/-- In a chordal graph `G`, the row and column index ranges `Set.range f` and `Set.range g`
of any odd-cycle submatrix of `closedNeighborMatrix G` are disjoint. -/
theorem disjoint_range_of_isOddCycleSubmatrix_closedNeighborMatrix {G : SimpleGraph V}
    (hG : G.IsChordal) {k : ℕ} (hk : 3 ≤ k) {f g : Fin k → V}
    (hC : (closedNeighborMatrix G).IsOddCycleSubmatrix k f g) :
    Disjoint (Set.range f) (Set.range g) := by
  classical
  have : NeZero k := ⟨by omega⟩
  rw [Matrix.isOddCycleSubmatrix_iff_add_one] at hC
  rcases hC with ⟨_, _, hf, hg, hent⟩
  have hmem (i j : Fin k) : g j ∈ G.closedNeighborSet (f i) ↔ j = i ∨ j = i + 1 := by
    rw [← closedNeighborMatrix_apply_eq_one_iff G, hent i j]; split_ifs with h <;> simp [h]
  rw [Set.disjoint_left]
  rintro x ⟨a, rfl⟩ ⟨b, hb⟩
  have hab : b = a ∨ b = a + 1 := (hmem a b).mp (hb ▸ G.self_mem_closedNeighborSet (f a))
  have h_case0 : ∀ (f' g' : Fin k → V), Function.Injective f' → Function.Injective g' →
      (∀ i j : Fin k, g' j ∈ G.closedNeighborSet (f' i) ↔ j = i ∨ j = i + 1) →
      f' 0 = g' 0 → False := fun f' g' hf' hg' hmem' h0 ↦ by
    let S : Set V := (f' '' {i : Fin k | i ≠ 0}) ∪ (g' '' {j : Fin k | j ≠ 0})
    have hx_notS : f' 0 ∉ S := by
      rintro (⟨i, hi, heq⟩ | ⟨j, hj, heq⟩)
      · exact hi (hf' heq)
      · exact hj (hg' (heq.trans h0))
    have h1_ne0 : (1 : Fin k) ≠ 0 := by simpa using (fin_ne_add_one hk 0).symm
    have hm1_ne0 : (-1 : Fin k) ≠ 0 := fun h ↦ h1_ne0 (neg_eq_zero.mp h)
    have hadj_g1 : G.Adj (f' 0) (g' 1) := by
      have hm := (G.mem_closedNeighborSet (f' 0) (g' 1)).mp
        ((hmem' 0 1).mpr (Or.inr (zero_add 1).symm))
      exact hm.resolve_left (fun h ↦ h1_ne0 (hg' (h.trans h0)))
    have hadj_fm1 : G.Adj (f' 0) (f' (-1)) := by
      have hm := (G.mem_closedNeighborSet (f' (-1)) (g' 0)).mp
        ((hmem' (-1) 0).mpr (Or.inr (neg_add_cancel 1).symm))
      have hm' : g' 0 = f' (-1) ∨ G.Adj (f' (-1)) (g' 0) := hm
      rw [← h0] at hm'
      exact (hm'.resolve_left (fun h ↦ hm1_ne0 (hf' h.symm))).symm
    have hnbr_x : ∀ z ∈ S, G.Adj (f' 0) z → z = g' 1 ∨ z = f' (-1) := fun z hz hadj ↦ by
      rcases hz with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
      · right; apply congrArg f'
        have hadj' : f' 0 ∈ G.closedNeighborSet (f' i) :=
          (G.mem_closedNeighborSet (f' i) (f' 0)).mpr (Or.inr hadj.symm)
        have hm := (hmem' i 0).mp (h0 ▸ hadj')
        rcases hm with h' | h'
        · exact (hi h'.symm).elim
        · exact eq_neg_of_add_eq_zero_left h'.symm
      · left; apply congrArg g'
        have hm := (hmem' 0 j).mp ((G.mem_closedNeighborSet (f' 0) (g' j)).mpr (Or.inr hadj))
        rcases hm with h' | h'
        · exact (hj h').elim
        · rw [h', zero_add]
    have hg1_ne_fm1 : g' 1 ≠ f' (-1) := fun heq ↦ by
      have hm := (hmem' (-1) 1).mp (heq ▸ G.self_mem_closedNeighborSet (f' (-1)))
      rcases hm with h' | h'
      · exact fin_ne_add_two hk (-1) (by simpa [add_assoc] using h'.symm)
      · rw [neg_add_cancel] at h'; exact h1_ne0 h'
    have hnadj_g1_fm1 : ¬ G.Adj (g' 1) (f' (-1)) := fun hadj ↦ by
      have hadj' : g' 1 ∈ G.closedNeighborSet (f' (-1)) :=
        (G.mem_closedNeighborSet (f' (-1)) (g' 1)).mpr (Or.inr hadj.symm)
      have hm := (hmem' (-1) 1).mp hadj'
      rcases hm with h' | h'
      · exact fin_ne_add_two hk (-1) (by simpa [add_assoc] using h'.symm)
      · rw [neg_add_cancel] at h'; exact h1_ne0 h'
    have hreach : (G.induce S).Reachable ⟨g' 1, Or.inr ⟨1, h1_ne0, rfl⟩⟩
        ⟨f' (-1), Or.inl ⟨-1, hm1_ne0, rfl⟩⟩ := by
      have mk_ne0 {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ k - 1) : (⟨i, by omega⟩ : Fin k) ≠ 0 :=
        Fin.ne_of_val_ne (by simp only [Fin.val_zero]; omega)
      have step_fg (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ k - 1) :
          (G.induce S).Reachable
            ⟨g' ⟨i, by omega⟩, Or.inr ⟨⟨i, by omega⟩, mk_ne0 hi1 hi2, rfl⟩⟩
            ⟨f' ⟨i, by omega⟩, Or.inl ⟨⟨i, by omega⟩, mk_ne0 hi1 hi2, rfl⟩⟩ := by
        let ii : Fin k := ⟨i, by omega⟩
        have hm : g' ii ∈ G.closedNeighborSet (f' ii) := (hmem' ii ii).mpr (Or.inl rfl)
        rw [G.mem_closedNeighborSet] at hm
        rcases hm with heq | hadj
        · have heqS : (⟨g' ii, Or.inr ⟨ii, mk_ne0 hi1 hi2, rfl⟩⟩ : S) =
              ⟨f' ii, Or.inl ⟨ii, mk_ne0 hi1 hi2, rfl⟩⟩ := Subtype.ext heq
          rw [heqS]
        · exact Adj.reachable (show G.Adj (g' ii) (f' ii) from hadj.symm)
      have step_gf (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 1 ≤ k - 1) :
          (G.induce S).Reachable
            ⟨f' ⟨i, by omega⟩, Or.inl ⟨⟨i, by omega⟩, mk_ne0 hi1 (by omega), rfl⟩⟩
            ⟨g' ⟨i + 1, by omega⟩, Or.inr ⟨⟨i + 1, by omega⟩, mk_ne0 (by omega) hi2, rfl⟩⟩ := by
        let ii : Fin k := ⟨i, by omega⟩
        have hii1 : ii + 1 = ⟨i + 1, by omega⟩ := by
          ext; dsimp only [ii]; rw [Fin.val_add, Fin.val_one',
            Nat.mod_eq_of_lt (by omega : 1 < k), Nat.mod_eq_of_lt (by omega : i + 1 < k)]
        have hm : g' (ii + 1) ∈ G.closedNeighborSet (f' ii) := (hmem' ii (ii + 1)).mpr (Or.inr rfl)
        rw [G.mem_closedNeighborSet, hii1] at hm
        rcases hm with heq | hadj
        · have heqS : (⟨f' ii, Or.inl ⟨ii, mk_ne0 hi1 (by omega), rfl⟩⟩ : S) =
              ⟨g' ⟨i + 1, by omega⟩, Or.inr ⟨⟨i + 1, by omega⟩, mk_ne0 (by omega) hi2, rfl⟩⟩ :=
            Subtype.ext heq.symm
          rw [heqS]
        · exact Adj.reachable hadj
      have hchain : ∀ m : ℕ, (hm1 : 1 ≤ m) → (hm2 : m ≤ k - 1) →
          (G.induce S).Reachable
            ⟨g' ⟨1, by omega⟩, Or.inr ⟨⟨1, by omega⟩, mk_ne0 le_rfl (by omega), rfl⟩⟩
            ⟨f' ⟨m, by omega⟩, Or.inl ⟨⟨m, by omega⟩, mk_ne0 hm1 hm2, rfl⟩⟩ := by
        intro m hm1 hm2
        induction m with
        | zero => omega
        | succ m ih =>
          by_cases hm0 : m = 0
          · subst hm0; exact step_fg 1 le_rfl (by omega)
          · exact ((ih (by omega) (by omega)).trans (step_gf m (by omega) (by omega))).trans
              (step_fg (m + 1) (by omega) hm2)
      have h1_eq : (⟨1, by omega⟩ : Fin k) = 1 := Fin.ext (Nat.mod_eq_of_lt (by omega)).symm
      have hm1_eq : (⟨k - 1, by omega⟩ : Fin k) = -1 := by
        ext; rw [Fin.val_neg, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < k)]
        by_cases h10 : (1 : Fin k) = 0
        · exact (h1_ne0 h10).elim
        · simp [h10]
      simpa [h1_eq, hm1_eq] using hchain (k - 1) (by omega) le_rfl
    exact shortest_chordless_cycle_of_two_nbrs hG hx_notS hadj_g1 hadj_fm1 hg1_ne_fm1 hnadj_g1_fm1
      hnbr_x hreach
  rcases hab with hba | hba
  · refine h_case0 (fun i ↦ f (i + a)) (fun j ↦ g (j + a))
      (fun i j h ↦ add_right_cancel (hf h)) (fun i j h ↦ add_right_cancel (hg h))
      (fun i j ↦ ?_) (by simpa [hba] using hb.symm)
    rw [hmem]
    refine ⟨fun h ↦ h.elim (fun h' ↦ Or.inl (add_right_cancel h')) fun h' ↦ Or.inr ?_,
      fun h ↦ h.elim (fun h' ↦ Or.inl (congrArg (· + a) h'))
        (fun h' ↦ Or.inr (by rw [h']; abel))⟩
    exact eq_of_sub_eq_zero (by rw [show j - (i + 1) = (j + a) - (i + a + 1) by abel, h', sub_self])
  · refine h_case0 (fun i ↦ f (a - i)) (fun j ↦ g (a + 1 - j))
      (fun i j h ↦ sub_right_injective (hf h)) (fun i j h ↦ sub_right_injective (hg h))
      (fun i j ↦ ?_) (by simpa [hba] using hb.symm)
    rw [hmem]
    refine ⟨fun h ↦ h.elim (fun h' ↦ Or.inr ?_) (fun h' ↦ Or.inl ?_),
      fun h ↦ h.elim (fun h' ↦ Or.inr (by rw [h']; abel)) (fun h' ↦ Or.inl (by rw [h']; abel))⟩
    · exact eq_of_sub_eq_zero (by
        rw [show j - (i + 1) = (a - i) - (a + 1 - j) by abel, ← h', sub_self])
    · exact eq_of_sub_eq_zero (by
        rw [show j - i = (a - i + 1) - (a + 1 - j) by abel, ← h', sub_self])

end ChordalDisjoint

/-! ### 2. Contraction of a Single Edge Preserves Chordality -/

section EdgeContraction

variable {V : Type*}

/-- Graph obtained from `G` by contracting `b` into `a`, on vertex subtype `{x : V // x ≠ b}`. -/
def contractEdgeGraph (G : SimpleGraph V) (a b : V) :
    SimpleGraph {x : V // x ≠ b} where
  Adj x y := x ≠ y ∧ (G.Adj x.1 y.1 ∨ (x.1 = a ∧ G.Adj b y.1) ∨ (y.1 = a ∧ G.Adj x.1 b))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by
    rcases h with h1 | ⟨rfl, h2⟩ | ⟨rfl, h3⟩
    · exact Or.inl h1.symm
    · exact Or.inr (Or.inr ⟨rfl, h2.symm⟩)
    · exact Or.inr (Or.inl ⟨rfl, h3.symm⟩)⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

@[simp, grind =]
lemma contractEdgeGraph_adj (G : SimpleGraph V) (a b : V) (x y : {x : V // x ≠ b}) :
    (contractEdgeGraph G a b).Adj x y ↔
      x ≠ y ∧ (G.Adj x.1 y.1 ∨ (x.1 = a ∧ G.Adj b y.1) ∨ (y.1 = a ∧ G.Adj x.1 b)) := Iff.rfl

/-- Contracting an edge `{a, b}` of a chordal graph `G` yields a chordal graph. -/
theorem isChordal_contractEdgeGraph {G : SimpleGraph V} (hG : G.IsChordal) {a b : V}
    (hab : G.Adj a b) : (contractEdgeGraph G a b).IsChordal := by
  classical
  let H := contractEdgeGraph G a b
  let a' : {x : V // x ≠ b} := ⟨a, hab.ne⟩
  rw [isChordal_iff_forall_isEmpty_cycleGraph_embedding]
  intro m hm; refine ⟨fun f ↦ ?_⟩
  by_cases ha' : a' ∈ Set.range f
  · obtain ⟨r, hr⟩ := ha'
    have : NeZero m := ⟨by omega⟩
    let rot : cycleGraph m ↪g cycleGraph m :=
      { toEmbedding := ⟨(· + r), @fun _ _ h ↦ add_right_cancel h⟩,
        map_rel_iff' := fun {i j} ↦ by
          change (cycleGraph m).Adj (i + r) (j + r) ↔ (cycleGraph m).Adj i j
          simp only [cycleGraph_adj']
          rw [show (i + r) - (j + r) = i - j by abel, show (j + r) - (i + r) = j - i by abel] }
    let g0 : cycleGraph m ↪g H := f.comp rot
    have hg0_zero : g0 0 = a' := by change f (0 + r) = a'; rwa [zero_add]
    let u := (g0 1).1
    let w := (g0 (-1)).1
    have h_diff_ne_a' : ∀ {i : Fin m}, i ≠ 0 → (g0 i).1 ≠ a ∧ (g0 i).1 ≠ b := fun {i} hi ↦
      ⟨fun h ↦ hi (g0.injective (Subtype.ext (h.trans (congrArg Subtype.val hg0_zero).symm))),
       (g0 i).2⟩
    have hu_adj : G.Adj a u ∨ G.Adj b u := by
      have hadj : H.Adj (g0 0) (g0 1) := g0.map_adj_iff.mpr (by
        simpa using TauCeti.cycleGraph_adj_add_one (m := m) (by omega) 0)
      rw [hg0_zero, contractEdgeGraph_adj] at hadj
      rcases hadj.2 with h1 | ⟨_, h2⟩ | ⟨h3, _⟩
      exacts [Or.inl h1, Or.inr h2, (hadj.1 (Subtype.ext h3.symm)).elim]
    have hw_adj : G.Adj a w ∨ G.Adj b w := by
      have hadj : H.Adj (g0 0) (g0 (-1)) := by
        refine g0.map_adj_iff.mpr ?_
        have h := (TauCeti.cycleGraph_adj_add_one (m := m) (by omega) (-1)).symm
        rwa [neg_add_cancel] at h
      rw [hg0_zero, contractEdgeGraph_adj] at hadj
      rcases hadj.2 with h1 | ⟨_, h2⟩ | ⟨h3, _⟩
      exacts [Or.inl h1, Or.inr h2, (hadj.1 (Subtype.ext h3.symm)).elim]
    have hval1 (x : Fin m) : x.val = 1 ↔ x = 1 :=
      ⟨fun h ↦ Fin.ext (h.trans (Nat.mod_eq_of_lt (by omega : 1 < m)).symm),
       fun h ↦ by subst h; change 1 % m = 1; exact Nat.mod_eq_of_lt (by omega)⟩
    have h0_adj_fin (i : Fin m) : (cycleGraph m).Adj 0 i ↔ i = 1 ∨ i = -1 := by
      rw [cycleGraph_adj', hval1, hval1, zero_sub, sub_zero, neg_eq_iff_eq_neg, or_comm]
    have h0_adj_fin' (i : Fin m) : (cycleGraph m).Adj i 0 ↔ i = 1 ∨ i = -1 := by
      rw [(cycleGraph m).adj_comm, h0_adj_fin]
    have hmid_nadj : ∀ i : Fin m, i ≠ 0 → i ≠ 1 → i ≠ -1 →
        ¬ G.Adj a (g0 i).1 ∧ ¬ G.Adj b (g0 i).1 := fun i hi0 hi1 him1 ↦ by
      have hn : ¬ (cycleGraph m).Adj 0 i := fun h ↦ ((h0_adj_fin i).mp h).elim hi1 him1
      have hnH : ¬ H.Adj a' (g0 i) := fun hadj ↦ hn (g0.map_adj_iff.mp (hg0_zero ▸ hadj))
      have hne_i : a' ≠ g0 i := fun h ↦ hi0 (g0.injective (hg0_zero.trans h)).symm
      rw [contractEdgeGraph_adj] at hnH
      exact ⟨fun ha_i ↦ hnH ⟨hne_i, Or.inl ha_i⟩,
        fun hb_i ↦ hnH ⟨hne_i, Or.inr (Or.inl ⟨rfl, hb_i⟩)⟩⟩
    have h_outer_adj : ∀ {i j : Fin m}, i ≠ 0 → j ≠ 0 →
        (G.Adj (g0 i).1 (g0 j).1 ↔ (cycleGraph m).Adj i j) := fun {i j} hi0 hj0 ↦ by
      rw [← g0.map_adj_iff, contractEdgeGraph_adj]
      refine ⟨fun h ↦ ⟨g0.injective.ne (fun heq ↦ h.ne (by rw [heq])), Or.inl h⟩,
        fun ⟨_, h⟩ ↦ ?_⟩
      rcases h with h1 | ⟨ha_i, _⟩ | ⟨ha_j, _⟩
      · exact h1
      · exact ((h_diff_ne_a' hi0).1 ha_i).elim
      · exact ((h_diff_ne_a' hj0).1 ha_j).elim
    have embed_single (c : V) (hc_ne : ∀ i : Fin m, i ≠ 0 → (g0 i).1 ≠ c)
        (hcu : G.Adj c u) (hcw : G.Adj c w)
        (hmid : ∀ i : Fin m, i ≠ 0 → i ≠ 1 → i ≠ -1 → ¬ G.Adj c (g0 i).1) : False := by
      let toV : Fin m → V := fun i ↦ if i = 0 then c else (g0 i).1
      let emb : cycleGraph m ↪g G :=
        { toEmbedding :=
            ⟨toV, @fun i j heq ↦ by
              dsimp only [toV] at heq
              by_cases hi : i = 0 <;> by_cases hj : j = 0
              · exact hi.trans hj.symm
              · subst hi; simp only [↓reduceIte, hj] at heq; exact (hc_ne j hj heq.symm).elim
              · subst hj; simp only [hi, ↓reduceIte] at heq; exact (hc_ne i hi heq).elim
              · simp only [hi, hj, ↓reduceIte] at heq; exact g0.injective (Subtype.ext heq)⟩
          map_rel_iff' := fun {i j} ↦ by
            change G.Adj (toV i) (toV j) ↔ (cycleGraph m).Adj i j
            dsimp only [toV]
            by_cases hi : i = 0 <;> by_cases hj : j = 0
            · subst hi hj; simp
            · subst hi; simp only [↓reduceIte, hj, h0_adj_fin]
              by_cases hj1 : j = 1
              · subst hj1; simpa [u] using hcu
              · by_cases hjm1 : j = -1
                · subst hjm1; simpa [w] using hcw
                · simp only [hj1, hjm1, or_self, iff_false]; exact hmid j hj hj1 hjm1
            · subst hj; simp only [hi, ↓reduceIte, adj_comm, h0_adj_fin']
              by_cases hi1 : i = 1
              · subst hi1; simpa [u] using hcu
              · by_cases him1 : i = -1
                · subst him1; simpa [w] using hcw
                · simp only [hi1, him1, or_self, iff_false]; exact hmid i hi hi1 him1
            · simp only [hi, hj, ↓reduceIte]; exact h_outer_adj hi hj }
      exact (isChordal_iff_forall_isEmpty_cycleGraph_embedding.mp hG m hm).false emb
    have embed_pair (c₁ c₂ : V) (hc₁₂ : G.Adj c₁ c₂)
        (hc1_ne : ∀ i : Fin m, i ≠ 0 → (g0 i).1 ≠ c₁)
        (hc2_ne : ∀ i : Fin m, i ≠ 0 → (g0 i).1 ≠ c₂)
        (hc2_u : G.Adj c₂ u) (hc1_u : ¬ G.Adj c₁ u)
        (hc1_w : G.Adj c₁ w) (hc2_w : ¬ G.Adj c₂ w)
        (hmid : ∀ i : Fin m, i ≠ 0 → i ≠ 1 → i ≠ -1 →
          ¬ G.Adj c₁ (g0 i).1 ∧ ¬ G.Adj c₂ (g0 i).1) : False := by
      let toV : Fin (m + 1) → V := fun i ↦
        if i.val = 0 then c₁ else if i.val = 1 then c₂
        else (g0 ⟨i.val - 1, by omega⟩).1
      have hfin_pred {i : Fin (m + 1)} (h0 : i.val ≠ 0) : i.val - 1 < m := by
        have := i.isLt; omega
      have hfin_nz (i : Fin (m + 1)) (h0 : i.val ≠ 0) (h1 : i.val ≠ 1) :
          (⟨i.val - 1, hfin_pred h0⟩ : Fin m) ≠ 0 := by
        intro heq
        have hv : (⟨i.val - 1, hfin_pred h0⟩ : Fin m).val = (0 : Fin m).val :=
          congrArg Fin.val heq
        rw [Fin.val_zero] at hv; dsimp at hv; omega
      have h1_val : (1 : Fin m).val = 1 := by
        rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
      have h1_ne0 : (1 : Fin m) ≠ 0 := fun heq ↦ by
        have hv := congrArg Fin.val heq
        rw [h1_val, Fin.val_zero] at hv; omega
      have hm1_val : (-1 : Fin m).val = m - 1 := by
        rw [Fin.val_neg, h1_val]; simp [h1_ne0]
      have hfin_eq_1 {n : ℕ} (hn : n = 2) (hlt : n - 1 < m) : (⟨n - 1, hlt⟩ : Fin m) = 1 :=
        Fin.ext (by change n - 1 = (1 : Fin m).val; rw [h1_val]; omega)
      have hfin_eq_m1 {n : ℕ} (hn : n = m) (hlt : n - 1 < m) : (⟨n - 1, hlt⟩ : Fin m) = -1 :=
        Fin.ext (by change n - 1 = (-1 : Fin m).val; rw [hm1_val, hn])
      have hfin_ne_1 {n : ℕ} (hn : n ≠ 2) (hlt : n - 1 < m) : (⟨n - 1, hlt⟩ : Fin m) ≠ 1 :=
        fun heq ↦ hn (by have := congrArg Fin.val heq; rw [h1_val] at this; dsimp at this; omega)
      have hfin_ne_m1 {n : ℕ} (hn : n ≠ m) (hlt : n - 1 < m) : (⟨n - 1, hlt⟩ : Fin m) ≠ -1 :=
        fun heq ↦ hn (by have := congrArg Fin.val heq; rw [hm1_val] at this; dsimp at this; omega)
      have hcg_val {N : ℕ} (hN : 2 ≤ N) {x y : Fin N} : (cycleGraph N).Adj x y ↔
          x.val + 1 = y.val ∨ y.val + 1 = x.val ∨
          (x.val = 0 ∧ y.val = N - 1) ∨ (y.val = 0 ∧ x.val = N - 1) := by
        have hsub {p q : Fin N} :
            (p - q).val = 1 ↔ q.val + 1 = p.val ∨ (p.val = 0 ∧ q.val = N - 1) := by
          rcases le_or_gt q p with hle | hlt
          · rw [Fin.sub_val_of_le hle]; have := Fin.le_def.mp hle; omega
          · rw [Fin.coe_sub_iff_lt.mpr hlt]; have := Fin.lt_def.mp hlt; have := q.isLt; omega
        rw [cycleGraph_adj', hsub, hsub]; tauto
      let emb : cycleGraph (m + 1) ↪g G :=
        { toEmbedding :=
            ⟨toV, @fun i j heq ↦ by
              have hi := i.isLt; have hj := j.isLt
              dsimp only [toV] at heq
              by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
              · exact Fin.ext (hi0.trans hj0.symm)
              · simp only [hi0, ↓reduceIte, hj0] at heq
                by_cases hj1 : j.val = 1
                · simp only [hj1, ↓reduceIte] at heq; exact absurd heq hc₁₂.ne
                · simp only [hj1, ↓reduceIte] at heq
                  exact absurd heq.symm (hc1_ne _ (hfin_nz j hj0 hj1))
              · simp only [hi0, ↓reduceIte, hj0] at heq
                by_cases hi1 : i.val = 1
                · simp only [hi1, ↓reduceIte] at heq; exact absurd heq hc₁₂.ne.symm
                · simp only [hi1, ↓reduceIte] at heq
                  exact absurd heq (hc1_ne _ (hfin_nz i hi0 hi1))
              · simp only [hi0, hj0, ↓reduceIte] at heq
                by_cases hi1 : i.val = 1 <;> by_cases hj1 : j.val = 1
                · exact Fin.ext (hi1.trans hj1.symm)
                · simp only [hi1, ↓reduceIte, hj1] at heq
                  exact absurd heq.symm (hc2_ne _ (hfin_nz j hj0 hj1))
                · simp only [hi1, ↓reduceIte, hj1] at heq
                  exact absurd heq (hc2_ne _ (hfin_nz i hi0 hi1))
                · simp only [hi1, hj1, ↓reduceIte] at heq
                  have hv := congrArg Fin.val (g0.injective (Subtype.ext heq))
                  exact Fin.ext (by dsimp at hv; omega)⟩
          map_rel_iff' := fun {i j} ↦ by
            have hi := i.isLt; have hj := j.isLt
            change G.Adj (toV i) (toV j) ↔ (cycleGraph (m + 1)).Adj i j
            rw [hcg_val (by omega : 2 ≤ m + 1)]
            simp only [Nat.add_sub_cancel]; dsimp only [toV]
            by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
            · simp only [hi0, hj0, ↓reduceIte]
              refine ⟨fun h ↦ (G.irrefl h).elim, ?_⟩
              rintro (h | h | ⟨_, h⟩ | ⟨_, h⟩) <;> omega
            · simp only [hi0, ↓reduceIte, hj0, false_and, or_false]
              by_cases hj1 : j.val = 1
              · simp [hj1, hc₁₂]
              · simp only [hj1, ↓reduceIte]
                by_cases hjm : j.val = m
                · rw [hfin_eq_m1 hjm (by omega)]
                  exact ⟨fun _ ↦ Or.inr (Or.inr ⟨trivial, hjm⟩), fun _ ↦ hc1_w⟩
                · by_cases hj2 : j.val = 2
                  · rw [hfin_eq_1 hj2 (by omega)]
                    exact ⟨fun h ↦ (hc1_u h).elim, fun _ ↦ by omega⟩
                  · have hn := (hmid _ (hfin_nz j hj0 hj1) (hfin_ne_1 hj2 _)
                      (hfin_ne_m1 hjm _)).1
                    exact ⟨fun h ↦ (hn h).elim, fun _ ↦ by omega⟩
            · simp only [hi0, ↓reduceIte, hj0, false_and, false_or]
              by_cases hi1 : i.val = 1
              · simp [hi1, hc₁₂.symm]
              · simp only [hi1, ↓reduceIte]
                by_cases him : i.val = m
                · rw [hfin_eq_m1 him (by omega)]
                  exact ⟨fun _ ↦ Or.inr (Or.inr ⟨trivial, him⟩), fun _ ↦ hc1_w.symm⟩
                · by_cases hi2 : i.val = 2
                  · rw [hfin_eq_1 hi2 (by omega)]
                    exact ⟨fun h ↦ (hc1_u h.symm).elim, fun _ ↦ by omega⟩
                  · have hn := (hmid _ (hfin_nz i hi0 hi1) (hfin_ne_1 hi2 _)
                      (hfin_ne_m1 him _)).1
                    exact ⟨fun h ↦ (hn h.symm).elim, fun _ ↦ by omega⟩
            · simp only [hi0, hj0, ↓reduceIte, false_and, or_false]
              by_cases hi1 : i.val = 1 <;> by_cases hj1 : j.val = 1
              · simp [hi1, hj1]
              · simp only [hi1, ↓reduceIte, hj1]
                by_cases hj2 : j.val = 2
                · rw [hfin_eq_1 hj2 (by omega)]; exact ⟨fun _ ↦ by omega, fun _ ↦ hc2_u⟩
                · by_cases hjm : j.val = m
                  · rw [hfin_eq_m1 hjm (by omega)]
                    exact ⟨fun h ↦ (hc2_w h).elim, fun _ ↦ by omega⟩
                  · have hn := (hmid _ (hfin_nz j hj0 hj1) (hfin_ne_1 hj2 _)
                      (hfin_ne_m1 hjm _)).2
                    exact ⟨fun h ↦ (hn h).elim, fun _ ↦ by omega⟩
              · simp only [hi1, ↓reduceIte, hj1]
                by_cases hi2 : i.val = 2
                · rw [hfin_eq_1 hi2 (by omega)]; exact ⟨fun _ ↦ by omega, fun _ ↦ hc2_u.symm⟩
                · by_cases him : i.val = m
                  · rw [hfin_eq_m1 him (by omega)]
                    exact ⟨fun h ↦ (hc2_w h.symm).elim, fun _ ↦ by omega⟩
                  · have hn := (hmid _ (hfin_nz i hi0 hi1) (hfin_ne_1 hi2 _)
                      (hfin_ne_m1 him _)).2
                    exact ⟨fun h ↦ (hn h.symm).elim, fun _ ↦ by omega⟩
              · simp only [hi1, hj1, ↓reduceIte]
                rw [h_outer_adj (hfin_nz i hi0 hi1) (hfin_nz j hj0 hj1),
                  hcg_val (by omega : 2 ≤ m)]
                dsimp; omega }
      exact (isChordal_iff_forall_isEmpty_cycleGraph_embedding.mp hG (m + 1) (by omega)).false emb
    by_cases hau : G.Adj a u
    · by_cases haw : G.Adj a w
      · exact embed_single a (fun i hi ↦ (h_diff_ne_a' hi).1) hau haw
          (fun i hi0 hi1 him1 ↦ (hmid_nadj i hi0 hi1 him1).1)
      · have hbw : G.Adj b w := hw_adj.resolve_left haw
        by_cases hbu : G.Adj b u
        · exact embed_single b (fun i hi ↦ (h_diff_ne_a' hi).2) hbu hbw
            (fun i hi0 hi1 him1 ↦ (hmid_nadj i hi0 hi1 him1).2)
        · exact embed_pair b a hab.symm (fun i hi ↦ (h_diff_ne_a' hi).2)
            (fun i hi ↦ (h_diff_ne_a' hi).1) hau hbu hbw haw
            fun i hi0 hi1 him1 ↦ (hmid_nadj i hi0 hi1 him1).symm
    · have hbu : G.Adj b u := hu_adj.resolve_left hau
      by_cases hbw : G.Adj b w
      · exact embed_single b (fun i hi ↦ (h_diff_ne_a' hi).2) hbu hbw
          (fun i hi0 hi1 him1 ↦ (hmid_nadj i hi0 hi1 him1).2)
      · exact embed_pair a b hab (fun i hi ↦ (h_diff_ne_a' hi).1)
          (fun i hi ↦ (h_diff_ne_a' hi).2) hbu hau (hw_adj.resolve_right hbw) hbw hmid_nadj
  · let emb : cycleGraph m ↪g G :=
      { toEmbedding := ⟨fun i ↦ (f i).1, @fun i j h ↦ f.injective (Subtype.ext h)⟩,
        map_rel_iff' := fun {i j} ↦ by
          rw [← f.map_adj_iff, contractEdgeGraph_adj]
          refine ⟨fun h ↦ ⟨f.injective.ne (fun heq ↦ h.ne (by rw [heq])), Or.inl h⟩,
            fun ⟨_, h⟩ ↦ ?_⟩
          rcases h with h1 | ⟨h2, _⟩ | ⟨h3, _⟩
          · exact h1
          · exact (ha' ⟨i, Subtype.ext h2⟩).elim
          · exact (ha' ⟨j, Subtype.ext h3⟩).elim }
    exact (isChordal_iff_forall_isEmpty_cycleGraph_embedding.mp hG m hm).false emb

end EdgeContraction

end Papers.arxiv_2305_03540
