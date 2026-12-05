module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Fabian, Patrick Morris, Tibor Szabó,
   "Slow graph bootstrap percolation II: Accelerating properties", arXiv:2311.18786,
   https://arxiv.org/abs/2311.18786. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.BootstrapPercolation.Basic
public import Mathlib.Analysis.Asymptotics.Defs

/-!
# Linear Bootstrap Percolation Upper Bound for Complete Bipartite Graphs `K_{2, s}`

This module formalizes the linear upper bound on the `K_{2, s}`-bootstrap percolation running time
together with the basic structural invariants of `completeBipartiteGraph (Fin 2) (Fin s)`:

1. **Structural invariants of `K_{2, s}`**: connectedness for `1 ≤ s`
   (`SimpleGraph.completeBipartiteGraph_two_connected`), minimum degree `2` for `2 ≤ s`
   (`SimpleGraph.completeBipartiteGraph_two_minDegree`), and maximum degree `s` for `2 ≤ s`
   (`SimpleGraph.completeBipartiteGraph_two_maxDegree`).
2. **Neighborhood transfer and two-step block saturation**: if two vertices share at least `s - 1`
   common neighbors at time `i`, then one absorbs the other's neighborhood (except itself) at time
   `i + 1` (`SimpleGraph.k2s_neighborSet_subset_succ`); consequently, a single edge at time `i`
   between two (or within one) common-neighbor blocks saturates all pairs between them (or within
   the block) by time `i + 2` (`SimpleGraph.k2s_isCompleteBetween_of_edge`,
   `SimpleGraph.k2s_isClique_of_edge`).
3. **Partition coarsening and `O(n)` running-time bound**: while at least three steps remain in
   the `K_{2, s}`-process, two distinct blocks of a common-neighbor vertex partition can be merged
   into a single common-neighbor block four steps later
   (`SimpleGraph.k2s_exists_coarser_partition`), yielding
   `G.bootstrapTime (completeBipartiteGraph (Fin 2) (Fin s)) ≤ 4 * Fintype.card V + 3`,
   `maxBootstrapTime (completeBipartiteGraph (Fin 2) (Fin s)) n ≤ 4 * n + 3`, and
   `maxBootstrapTime (completeBipartiteGraph (Fin 2) (Fin s)) n = O(n)` for all `s : ℕ`
   (`SimpleGraph.bootstrapTime_completeBipartiteGraph_two_le`,
   `SimpleGraph.maxBootstrapTime_completeBipartiteGraph_two_le`,
   `SimpleGraph.isBigO_maxBootstrapTime_completeBipartiteGraph_two`).

## Main declarations

- `SimpleGraph.completeBipartiteGraph_two_connected`
- `SimpleGraph.completeBipartiteGraph_two_minDegree`
- `SimpleGraph.completeBipartiteGraph_two_maxDegree`
- `SimpleGraph.k2s_neighborSet_subset_succ`
- `SimpleGraph.k2s_isCompleteBetween_of_edge`, `SimpleGraph.k2s_isClique_of_edge`
- `SimpleGraph.k2s_exists_coarser_partition`
- `SimpleGraph.bootstrapTime_completeBipartiteGraph_two_le`
- `SimpleGraph.maxBootstrapTime_completeBipartiteGraph_two_le`
- `SimpleGraph.isBigO_maxBootstrapTime_completeBipartiteGraph_two`

## Source correspondence

Corresponds to `Paper_II.tex`, Section `sec:k2s_upper`
(Claims `clm:k2s_nbr`, `clm:k2s_blocks1`, `clm:k2s_blocks2`, and the upper-bound half and
structural degree/connectedness properties of Proposition `prop:k2s_upper`).

## Formalization Notes

- None. The partition-coarsening step `SimpleGraph.k2s_exists_coarser_partition` uses the slightly
  sharper hypothesis `i + 3 ≤ G.bootstrapTime (completeBipartiteGraph (Fin 2) (Fin s))` (rather
  than `i + 4 ≤ ...`), and the upper-bound theorems hold for all `s : ℕ` (with `s = 0` handled by
  `completeBipartiteGraph (Fin 2) (Fin 0) = ⊥`).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Structural Properties of `K_{2, s}` -/

section CompleteBipartiteTwoStructure

private lemma completeBipartiteGraph_two_degree_inl (s : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin 2) (Fin s)).Adj] (a : Fin 2) :
    (completeBipartiteGraph (Fin 2) (Fin s)).degree (.inl a) = s := by
  rw [← card_neighborFinset_eq_degree]
  have hnf : (completeBipartiteGraph (Fin 2) (Fin s)).neighborFinset (.inl a) =
      Finset.univ.map Function.Embedding.inr := by
    ext x
    rcases x with c | d <;> simp
  rw [hnf, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma completeBipartiteGraph_two_degree_inr (s : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin 2) (Fin s)).Adj] (b : Fin s) :
    (completeBipartiteGraph (Fin 2) (Fin s)).degree (.inr b) = 2 := by
  rw [← card_neighborFinset_eq_degree]
  have hnf : (completeBipartiteGraph (Fin 2) (Fin s)).neighborFinset (.inr b) =
      Finset.univ.map Function.Embedding.inl := by
    ext x
    rcases x with c | d <;> simp
  rw [hnf, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- For `1 ≤ s`, the complete bipartite graph `completeBipartiteGraph (Fin 2) (Fin s)` is
connected. -/
theorem completeBipartiteGraph_two_connected {s : ℕ} (hs : 1 ≤ s) :
    (completeBipartiteGraph (Fin 2) (Fin s)).Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨.inr ⟨0, hs⟩, fun w ↦ ?_⟩
  rcases w with a | b
  · exact Adj.reachable (by simp)
  · exact (Adj.reachable (by simp :
      (completeBipartiteGraph (Fin 2) (Fin s)).Adj (.inr ⟨0, hs⟩) (.inl 0))).trans
      (Adj.reachable (by simp))

/-- For `2 ≤ s`, the minimum degree of `completeBipartiteGraph (Fin 2) (Fin s)` is `2`. -/
theorem completeBipartiteGraph_two_minDegree {s : ℕ} (hs : 2 ≤ s)
    [DecidableRel (completeBipartiteGraph (Fin 2) (Fin s)).Adj] :
    (completeBipartiteGraph (Fin 2) (Fin s)).minDegree = 2 := by
  refine le_antisymm ?_ ?_
  · calc (completeBipartiteGraph (Fin 2) (Fin s)).minDegree
      _ ≤ (completeBipartiteGraph (Fin 2) (Fin s)).degree (.inr ⟨0, by omega⟩) :=
        minDegree_le_degree _ _
      _ = 2 := completeBipartiteGraph_two_degree_inr s ⟨0, by omega⟩
  · refine le_minDegree_of_forall_le_degree _ 2 fun v ↦ ?_
    rcases v with a | b
    · rw [completeBipartiteGraph_two_degree_inl]; exact hs
    · rw [completeBipartiteGraph_two_degree_inr]

/-- For `2 ≤ s`, the maximum degree of `completeBipartiteGraph (Fin 2) (Fin s)` is `s`. -/
theorem completeBipartiteGraph_two_maxDegree {s : ℕ} (hs : 2 ≤ s)
    [DecidableRel (completeBipartiteGraph (Fin 2) (Fin s)).Adj] :
    (completeBipartiteGraph (Fin 2) (Fin s)).maxDegree = s := by
  refine le_antisymm ?_ ?_
  · refine maxDegree_le_of_forall_degree_le _ s fun v ↦ ?_
    rcases v with a | b
    · rw [completeBipartiteGraph_two_degree_inl]
    · rw [completeBipartiteGraph_two_degree_inr]; exact hs
  · calc s = (completeBipartiteGraph (Fin 2) (Fin s)).degree (.inl 0) :=
        (completeBipartiteGraph_two_degree_inl s 0).symm
      _ ≤ (completeBipartiteGraph (Fin 2) (Fin s)).maxDegree := degree_le_maxDegree _ _

end CompleteBipartiteTwoStructure

/-! ### 2. Neighborhood Transfer and Block Saturation -/

section NeighborAndBlockSaturation

variable {V : Type*}

private lemma neighborSet_inter_ncard_mono [Finite V] {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂)
    (x y : V) :
    (G₁.neighborSet x ∩ G₁.neighborSet y).ncard ≤ (G₂.neighborSet x ∩ G₂.neighborSet y).ncard :=
  Set.ncard_le_ncard (Set.inter_subset_inter (neighborSet_mono hle x) (neighborSet_mono hle y))
    (Set.toFinite _)

/-- If `1 ≤ s` and vertices `x, y` share at least `s - 1` common neighbors at step `i` of the
`completeBipartiteGraph (Fin 2) (Fin s)`-bootstrap process on a finite graph `G`, then every
neighbor of `x` at step `i` other than `y` becomes a neighbor of `y` at step `i + 1`. -/
theorem k2s_neighborSet_subset_succ [Finite V] {s : ℕ} (hs : 1 ≤ s) {G : SimpleGraph V}
    {i : ℕ} {x y : V}
    (hxy : s - 1 ≤ ((G.bootstrapIter (completeBipartiteGraph (Fin 2) (Fin s)) i).neighborSet x ∩
      (G.bootstrapIter (completeBipartiteGraph (Fin 2) (Fin s)) i).neighborSet y).ncard) :
    (G.bootstrapIter (completeBipartiteGraph (Fin 2) (Fin s)) i).neighborSet x \ {y} ⊆
      (G.bootstrapIter (completeBipartiteGraph (Fin 2) (Fin s)) (i + 1)).neighborSet y := by
  classical
  set H := completeBipartiteGraph (Fin 2) (Fin s)
  set Gi := G.bootstrapIter H i
  intro v ⟨hxv, hvy⟩
  rw [mem_neighborSet] at hxv ⊢
  rw [bootstrapIter_succ]
  by_cases hxy_eq : x = y
  · subst hxy_eq; exact le_bootstrapStep Gi H hxv
  by_cases hyv : Gi.Adj y v
  · exact le_bootstrapStep Gi H hyv
  have hvy_ne : v ≠ y := hvy
  have hvx_ne : v ≠ x := hxv.ne'
  let _ : Fintype V := Fintype.ofFinite V
  let Sfin : Finset V := (Gi.neighborSet x ∩ Gi.neighborSet y).toFinset
  have hSfin_card : s - 1 ≤ Sfin.card := by
    rwa [← Set.ncard_coe_finset, Set.coe_toFinset]
  obtain ⟨T, hTS, hT_card⟩ := Finset.exists_subset_card_eq hSfin_card
  have hT_adj : ∀ w ∈ T, Gi.Adj x w ∧ Gi.Adj y w := fun w hw ↦ by
    have hm := (Set.mem_toFinset.mp (hTS hw))
    exact ⟨(mem_neighborSet _ _ _).mp hm.1, (mem_neighborSet _ _ _).mp hm.2⟩
  have hvT : v ∉ T := fun hv ↦ hyv (hT_adj v hv).2
  let U : Finset V := insert v T
  have hU_card : U.card = s := by
    rw [Finset.card_insert_of_notMem hvT, hT_card]; omega
  let e : Fin s ≃ U := Fintype.equivOfCardEq (by simp [hU_card])
  let k₀ : Fin s := e.symm ⟨v, Finset.mem_insert_self v T⟩
  have hek₀ : (e k₀).1 = v := by simp [k₀]
  let φFun : Fin 2 ⊕ Fin s → V
    | .inl a => if a = 0 then x else y
    | .inr k => (e k).1
  have hU_ne_x : ∀ u ∈ U, u ≠ x := fun u hu ↦ by
    rcases Finset.mem_insert.mp hu with rfl | huT
    · exact hvx_ne
    · exact (hT_adj u huT).1.ne'
  have hU_ne_y : ∀ u ∈ U, u ≠ y := fun u hu ↦ by
    rcases Finset.mem_insert.mp hu with rfl | huT
    · exact hvy_ne
    · exact (hT_adj u huT).2.ne'
  have hφ_inj : Function.Injective φFun := by
    rintro (a₁ | k₁) (a₂ | k₂) heq
    · fin_cases a₁ <;> fin_cases a₂
      · rfl
      · exact absurd heq hxy_eq
      · exact absurd heq.symm hxy_eq
      · rfl
    · fin_cases a₁
      · exact absurd heq.symm (hU_ne_x _ (e k₂).2)
      · exact absurd heq.symm (hU_ne_y _ (e k₂).2)
    · fin_cases a₂
      · exact absurd heq (hU_ne_x _ (e k₁).2)
      · exact absurd heq (hU_ne_y _ (e k₁).2)
    · exact congrArg Sum.inr (e.injective (Subtype.ext heq))
  refine bootstrapStep_adj.mpr (.inr ⟨.inl 1, .inr k₀, by simp [H], ⟨φFun, hφ_inj⟩,
    by simp [φFun], by simp [φFun, hek₀], fun p q hpq hne ↦ ?_⟩)
  have hside : ∀ (a : Fin 2) (k : Fin s),
      s((.inl a : Fin 2 ⊕ Fin s), .inr k) ≠ s(.inl 1, .inr k₀) →
        Gi.Adj (φFun (.inl a)) (φFun (.inr k)) := fun a k hne' ↦ by
    by_cases ha : a = 0
    · subst ha
      simp only [φFun, ↓reduceIte]
      rcases Finset.mem_insert.mp (e k).2 with hv_eq | hkT
      · rwa [hv_eq]
      · exact (hT_adj _ hkT).1
    · have ha1 : a = 1 := by fin_cases a <;> simp_all
      subst ha1
      simp only [φFun, Fin.isValue, one_ne_zero, ↓reduceIte]
      have hk_ne : k ≠ k₀ := fun hk ↦ hne' (by rw [hk])
      have hek_ne : (e k).1 ≠ v := by
        intro hv_eq; apply hk_ne; exact e.injective (Subtype.ext (hv_eq.trans hek₀.symm))
      rcases Finset.mem_insert.mp (e k).2 with hv_eq | hkT
      · exact absurd hv_eq hek_ne
      · exact (hT_adj _ hkT).2
  rcases p with a | k <;> rcases q with c | l
  · simp [H] at hpq
  · exact hside a l hne
  · exact (hside c k (by rwa [Sym2.eq_swap])).symm
  · simp [H] at hpq

/-- If `1 ≤ s`, `A` and `B` are disjoint vertex sets such that every distinct pair within `A`
and every distinct pair within `B` shares at least `s - 1` common neighbors at step `i` of the
`completeBipartiteGraph (Fin 2) (Fin s)`-process on a finite graph `G`, and some edge joins `A`
and `B` at step `i`, then `A` and `B` are completely joined at step `i + 2`. -/
theorem k2s_isCompleteBetween_of_edge [Finite V] {s : ℕ} (hs : 1 ≤ s) {G : SimpleGraph V}
    {i : ℕ} {A B : Set V} (hAB : Disjoint A B)
    (hA : ∀ x ∈ A, ∀ x' ∈ A, x ≠ x' →
      s - 1 ≤ ((G.bootstrapIter (completeBipartiteGraph (Fin 2) (Fin s)) i).neighborSet x ∩
        (G.bootstrapIter (completeBipartiteGraph (Fin 2) (Fin s)) i).neighborSet x').ncard)
    (hB : ∀ y ∈ B, ∀ y' ∈ B, y ≠ y' →
      s - 1 ≤ ((G.bootstrapIter (completeBipartiteGraph (Fin 2) (Fin s)) i).neighborSet y ∩
        (G.bootstrapIter (completeBipartiteGraph (Fin 2) (Fin s)) i).neighborSet y').ncard)
    (hedge : ∃ x₀ ∈ A, ∃ y₀ ∈ B,
      (G.bootstrapIter (completeBipartiteGraph (Fin 2) (Fin s)) i).Adj x₀ y₀) :
    (G.bootstrapIter (completeBipartiteGraph (Fin 2) (Fin s)) (i + 2)).IsCompleteBetween A B := by
  set H := completeBipartiteGraph (Fin 2) (Fin s)
  obtain ⟨x₀, hx₀A, y₀, hy₀B, hx₀y₀⟩ := hedge
  have hstep1 : ∀ y ∈ B, (G.bootstrapIter H (i + 1)).Adj x₀ y := fun y hyB ↦ by
    by_cases hy : y = y₀
    · subst hy; exact le_bootstrapStep _ _ hx₀y₀
    · have hx₀_ne_y : x₀ ≠ y := fun h ↦ Set.disjoint_left.mp hAB hx₀A (h ▸ hyB)
      have hmem : x₀ ∈ (G.bootstrapIter H i).neighborSet y₀ \ {y} :=
        ⟨(mem_neighborSet _ _ _).mpr hx₀y₀.symm, hx₀_ne_y⟩
      have hsub := k2s_neighborSet_subset_succ hs (hB y₀ hy₀B y hyB (Ne.symm hy))
      exact ((mem_neighborSet _ _ _).mp (hsub hmem)).symm
  intro x hxA y hyB
  by_cases hx : x = x₀
  · subst hx; exact le_bootstrapStep _ _ (hstep1 y hyB)
  · have hy_ne_x : y ≠ x := fun h ↦ Set.disjoint_left.mp hAB hxA (h ▸ hyB)
    have hmem : y ∈ (G.bootstrapIter H (i + 1)).neighborSet x₀ \ {x} :=
      ⟨(mem_neighborSet _ _ _).mpr (hstep1 y hyB), hy_ne_x⟩
    have hcn : s - 1 ≤ ((G.bootstrapIter H (i + 1)).neighborSet x₀ ∩
        (G.bootstrapIter H (i + 1)).neighborSet x).ncard :=
      (hA x₀ hx₀A x hxA (Ne.symm hx)).trans
        (neighborSet_inter_ncard_mono (le_bootstrapStep _ _) x₀ x)
    exact ((mem_neighborSet _ _ _).mp (k2s_neighborSet_subset_succ hs hcn hmem))

/-- If `1 ≤ s`, every distinct pair in `C` shares at least `s - 1` common neighbors at step `i`
of the `completeBipartiteGraph (Fin 2) (Fin s)`-process on a finite graph `G`, and `C` spans at
least one edge at step `i`, then `C` is a clique at step `i + 2`. -/
theorem k2s_isClique_of_edge [Finite V] {s : ℕ} (hs : 1 ≤ s) {G : SimpleGraph V}
    {i : ℕ} {C : Set V}
    (hC : ∀ x ∈ C, ∀ y ∈ C, x ≠ y →
      s - 1 ≤ ((G.bootstrapIter (completeBipartiteGraph (Fin 2) (Fin s)) i).neighborSet x ∩
        (G.bootstrapIter (completeBipartiteGraph (Fin 2) (Fin s)) i).neighborSet y).ncard)
    (hedge : ∃ x₀ ∈ C, ∃ y₀ ∈ C,
      (G.bootstrapIter (completeBipartiteGraph (Fin 2) (Fin s)) i).Adj x₀ y₀) :
    (G.bootstrapIter (completeBipartiteGraph (Fin 2) (Fin s)) (i + 2)).IsClique C := by
  set H := completeBipartiteGraph (Fin 2) (Fin s)
  obtain ⟨x₀, hx₀C, y₀, hy₀C, hx₀y₀⟩ := hedge
  have hstep1 : ∀ z ∈ C, z ≠ x₀ → (G.bootstrapIter H (i + 1)).Adj x₀ z := fun z hzC hzx₀ ↦ by
    by_cases hz : z = y₀
    · subst hz; exact le_bootstrapStep _ _ hx₀y₀
    · have hmem : x₀ ∈ (G.bootstrapIter H i).neighborSet y₀ \ {z} :=
        ⟨(mem_neighborSet _ _ _).mpr hx₀y₀.symm, hzx₀.symm⟩
      have hsub := k2s_neighborSet_subset_succ hs (hC y₀ hy₀C z hzC (Ne.symm hz))
      exact ((mem_neighborSet _ _ _).mp (hsub hmem)).symm
  intro x hxC y hyC hxy
  by_cases hx : x = x₀
  · subst hx; exact le_bootstrapStep _ _ (hstep1 y hyC hxy.symm)
  by_cases hy : y = x₀
  · subst hy; exact (le_bootstrapStep _ _ (hstep1 x hxC hxy)).symm
  have hmem : y ∈ (G.bootstrapIter H (i + 1)).neighborSet x₀ \ {x} :=
    ⟨(mem_neighborSet _ _ _).mpr (hstep1 y hyC hy), hxy.symm⟩
  have hcn : s - 1 ≤ ((G.bootstrapIter H (i + 1)).neighborSet x₀ ∩
      (G.bootstrapIter H (i + 1)).neighborSet x).ncard :=
    (hC x₀ hx₀C x hxC (Ne.symm hx)).trans
      (neighborSet_inter_ncard_mono (le_bootstrapStep _ _) x₀ x)
  exact (mem_neighborSet _ _ _).mp (k2s_neighborSet_subset_succ hs hcn hmem)

end NeighborAndBlockSaturation

/-! ### 3. Partition Coarsening -/

section PartitionCoarsening

variable {V : Type*}

private def mergeFinpartition [Fintype V] [DecidableEq V]
    (P : Finpartition (Finset.univ : Finset V)) {A B : Finset V}
    (hA : A ∈ P.parts) (hB : B ∈ P.parts) :
    Finpartition (Finset.univ : Finset V) where
  parts := insert (A ∪ B) ((P.parts.erase A).erase B)
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro X hX Y hY hXY
    rw [Finset.mem_coe, Finset.mem_insert] at hX hY
    rcases hX with rfl | hX' <;> rcases hY with rfl | hY'
    · exact absurd rfl hXY
    · have hYB : Y ≠ B := (Finset.mem_erase.mp hY').1
      have hYA : Y ≠ A := (Finset.mem_erase.mp (Finset.mem_erase.mp hY').2).1
      have hYP : Y ∈ P.parts := (Finset.mem_erase.mp (Finset.mem_erase.mp hY').2).2
      exact Finset.disjoint_union_left.mpr
        ⟨P.disjoint hA hYP hYA.symm, P.disjoint hB hYP hYB.symm⟩
    · have hXB : X ≠ B := (Finset.mem_erase.mp hX').1
      have hXA : X ≠ A := (Finset.mem_erase.mp (Finset.mem_erase.mp hX').2).1
      have hXP : X ∈ P.parts := (Finset.mem_erase.mp (Finset.mem_erase.mp hX').2).2
      exact Finset.disjoint_union_right.mpr
        ⟨P.disjoint hXP hA hXA, P.disjoint hXP hB hXB⟩
    · exact P.disjoint (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hX'))
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hY')) hXY
  sup_parts := by
    ext v
    simp only [Finset.mem_sup, id_eq, Finset.mem_univ, iff_true]
    have hv : P.part v ∈ P.parts := P.part_mem.mpr (Finset.mem_univ v)
    have hvm : v ∈ P.part v := P.mem_part (Finset.mem_univ v)
    by_cases h1 : P.part v = A
    · exact ⟨A ∪ B, Finset.mem_insert_self _ _, Finset.mem_union_left B (h1 ▸ hvm)⟩
    · by_cases h2 : P.part v = B
      · exact ⟨A ∪ B, Finset.mem_insert_self _ _, Finset.mem_union_right A (h2 ▸ hvm)⟩
      · exact ⟨P.part v, Finset.mem_insert_of_mem (Finset.mem_erase.mpr
          ⟨h2, Finset.mem_erase.mpr ⟨h1, hv⟩⟩), hvm⟩
  bot_notMem := by
    simp only [Finset.bot_eq_empty, Finset.mem_insert, not_or]
    refine ⟨fun h ↦ P.ne_empty hA (Finset.union_eq_empty.mp h.symm).1, fun h ↦ P.empty_notMem_parts
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))⟩

private lemma card_mergeFinpartition_parts [Fintype V] [DecidableEq V]
    (P : Finpartition (Finset.univ : Finset V)) {A B : Finset V}
    (hA : A ∈ P.parts) (hB : B ∈ P.parts) (hAB : A ≠ B) :
    (mergeFinpartition P hA hB).parts.card = P.parts.card - 1 := by
  have hnot : A ∪ B ∉ (P.parts.erase A).erase B := fun hm ↦ by
    have hAB_mem : A ∪ B ∈ P.parts := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm)
    have hneA : A ∪ B ≠ A := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
    obtain ⟨a, ha⟩ := P.nonempty_of_mem_parts hA
    exact hneA (P.eq_of_mem_parts hAB_mem hA (Finset.mem_union_left B ha) ha)
  have hB_in : B ∈ P.parts.erase A := Finset.mem_erase.mpr ⟨hAB.symm, hB⟩
  have hcard_ge : 2 ≤ P.parts.card := by
    have hpair : ({A, B} : Finset (Finset V)) ⊆ P.parts := by
      intro X hX; rcases Finset.mem_insert.mp hX with rfl | hX'
      · exact hA
      · exact (Finset.mem_singleton.mp hX') ▸ hB
    simpa [Finset.card_pair hAB] using Finset.card_le_card hpair
  change (insert (A ∪ B) ((P.parts.erase A).erase B)).card = P.parts.card - 1
  rw [Finset.card_insert_of_notMem hnot, Finset.card_erase_of_mem hB_in,
    Finset.card_erase_of_mem hA]
  omega

private lemma k2s_copy_endpoints_commonNbrs [Finite V] {s : ℕ} (hs : 1 ≤ s)
    {G : SimpleGraph V} {i iStar : ℕ} (hi : i ≤ iStar) (hiStar : iStar ≤ i + 3)
    {x₀ y₀ : V} {Z : Finset V} (hZ_card : Z.card = s) (hx₀Z : x₀ ∉ Z) (hy₀Z : y₀ ∉ Z)
    (hxy₀ : x₀ ≠ y₀)
    (hx₀_adj : ∀ z ∈ Z, (G.bootstrapIter (completeBipartiteGraph (Fin 2) (Fin s)) iStar).Adj x₀ z)
    (hy₀_adj : ∀ z ∈ Z, (G.bootstrapIter (completeBipartiteGraph (Fin 2) (Fin s)) iStar).Adj y₀ z)
    {x y : V} (hxy : x ≠ y)
    (hxx₀ : x ≠ x₀ →
      s - 1 ≤ ((G.bootstrapIter (completeBipartiteGraph (Fin 2) (Fin s)) i).neighborSet x ∩
        (G.bootstrapIter (completeBipartiteGraph (Fin 2) (Fin s)) i).neighborSet x₀).ncard)
    (hyy₀ : y ≠ y₀ →
      s - 1 ≤ ((G.bootstrapIter (completeBipartiteGraph (Fin 2) (Fin s)) i).neighborSet y ∩
        (G.bootstrapIter (completeBipartiteGraph (Fin 2) (Fin s)) i).neighborSet y₀).ncard) :
    s - 1 ≤ ((G.bootstrapIter (completeBipartiteGraph (Fin 2) (Fin s)) (i + 4)).neighborSet x ∩
      (G.bootstrapIter (completeBipartiteGraph (Fin 2) (Fin s)) (i + 4)).neighborSet y).ncard := by
  classical
  set H := completeBipartiteGraph (Fin 2) (Fin s)
  have hle_i : G.bootstrapIter H i ≤ G.bootstrapIter H iStar :=
    G.bootstrapIter_mono_nat H hi
  have hle_4 : G.bootstrapIter H (iStar + 1) ≤ G.bootstrapIter H (i + 4) :=
    G.bootstrapIter_mono_nat H (by omega)
  have hle_star4 : G.bootstrapIter H iStar ≤ G.bootstrapIter H (i + 4) :=
    G.bootstrapIter_mono_nat H (by omega)
  have hx_sub : (G.bootstrapIter H iStar).neighborSet x₀ \ {x} ⊆
      (G.bootstrapIter H (i + 4)).neighborSet x := by
    by_cases hx : x = x₀
    · subst hx
      exact fun z hz ↦ neighborSet_mono hle_star4 x hz.1
    · have hcn : s - 1 ≤ ((G.bootstrapIter H iStar).neighborSet x₀ ∩
          (G.bootstrapIter H iStar).neighborSet x).ncard := by
        rw [Set.inter_comm]
        exact (hxx₀ hx).trans (neighborSet_inter_ncard_mono hle_i x x₀)
      exact (k2s_neighborSet_subset_succ hs hcn).trans (neighborSet_mono hle_4 x)
  have hy_sub : (G.bootstrapIter H iStar).neighborSet y₀ \ {y} ⊆
      (G.bootstrapIter H (i + 4)).neighborSet y := by
    by_cases hy : y = y₀
    · subst hy
      exact fun z hz ↦ neighborSet_mono hle_star4 y hz.1
    · have hcn : s - 1 ≤ ((G.bootstrapIter H iStar).neighborSet y₀ ∩
          (G.bootstrapIter H iStar).neighborSet y).ncard := by
        rw [Set.inter_comm]
        exact (hyy₀ hy).trans (neighborSet_inter_ncard_mono hle_i y y₀)
      exact (k2s_neighborSet_subset_succ hs hcn).trans (neighborSet_mono hle_4 y)
  let Z' : Finset V := (Z.erase x).erase y
  have hZ'_sub : (Z' : Set V) ⊆
      (G.bootstrapIter H (i + 4)).neighborSet x ∩ (G.bootstrapIter H (i + 4)).neighborSet y := by
    intro z hz
    rw [Finset.mem_coe] at hz
    have hzy : z ≠ y := (Finset.mem_erase.mp hz).1
    have hzx : z ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
    have hzZ : z ∈ Z := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2
    exact ⟨hx_sub ⟨(mem_neighborSet _ _ _).mpr (hx₀_adj z hzZ), hzx⟩,
      hy_sub ⟨(mem_neighborSet _ _ _).mpr (hy₀_adj z hzZ), hzy⟩⟩
  by_cases hxZ : x ∈ Z
  · by_cases hyZ : y ∈ Z
    · let W : Finset V := insert x₀ (insert y₀ Z')
      have hW_sub : (W : Set V) ⊆ (G.bootstrapIter H (i + 4)).neighborSet x ∩
          (G.bootstrapIter H (i + 4)).neighborSet y := by
        intro z hz
        rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_insert] at hz
        rcases hz with rfl | rfl | hz'
        · exact ⟨(mem_neighborSet _ _ _).mpr (hle_star4 (hx₀_adj x hxZ)).symm,
            (mem_neighborSet _ _ _).mpr (hle_star4 (hx₀_adj y hyZ)).symm⟩
        · exact ⟨(mem_neighborSet _ _ _).mpr (hle_star4 (hy₀_adj x hxZ)).symm,
            (mem_neighborSet _ _ _).mpr (hle_star4 (hy₀_adj y hyZ)).symm⟩
        · exact hZ'_sub (Finset.mem_coe.mpr hz')
      have hy₀Z' : y₀ ∉ Z' :=
        fun h ↦ hy₀Z (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
      have hx₀W : x₀ ∉ insert y₀ Z' := by
        rw [Finset.mem_insert, not_or]
        exact ⟨hxy₀, fun h ↦ hx₀Z (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))⟩
      have hy_in : y ∈ Z.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hyZ⟩
      have hZ'_card : Z'.card = s - 2 := by
        dsimp only [Z']
        rw [Finset.card_erase_of_mem hy_in, Finset.card_erase_of_mem hxZ, hZ_card]
        omega
      have h2_le_s : 2 ≤ s := by
        have hpos : 0 < (Z.erase x).card := Finset.card_pos.mpr ⟨y, hy_in⟩
        rw [Finset.card_erase_of_mem hxZ, hZ_card] at hpos
        omega
      have hW_card : s - 1 ≤ W.card := by
        dsimp only [W]
        rw [Finset.card_insert_of_notMem hx₀W, Finset.card_insert_of_notMem hy₀Z', hZ'_card]
        omega
      exact hW_card.trans (by
        simpa [Set.ncard_coe_finset] using Set.ncard_le_ncard hW_sub (Set.toFinite _))
    · have hZ'_card : s - 1 ≤ Z'.card := by
        have hy_not : y ∉ Z.erase x := fun h ↦ hyZ (Finset.mem_of_mem_erase h)
        dsimp only [Z']
        rw [Finset.erase_eq_of_notMem hy_not, Finset.card_erase_of_mem hxZ, hZ_card]
      exact hZ'_card.trans (by
        simpa [Set.ncard_coe_finset] using Set.ncard_le_ncard hZ'_sub (Set.toFinite _))
  · have hZ'_card : s - 1 ≤ Z'.card := by
      dsimp only [Z']
      rw [Finset.erase_eq_of_notMem hxZ]
      have := Finset.pred_card_le_card_erase (s := Z) (a := y)
      rw [hZ_card] at this
      exact this
    exact hZ'_card.trans (by
      simpa [Set.ncard_coe_finset] using Set.ncard_le_ncard hZ'_sub (Set.toFinite _))

/-- If `1 ≤ s`, `i + 3 ≤ G.bootstrapTime (completeBipartiteGraph (Fin 2) (Fin s))`, and `P` is a
partition of the finite vertex set `V` in which every distinct pair in the same block shares at
least `s - 1` common neighbors at step `i`, then there exist two distinct blocks `A, B ∈ P.parts`
whose union yields a strictly coarser partition `P'` with `P'.parts.card = P.parts.card - 1`
having the same common-neighbor property at step `i + 4`. -/
theorem k2s_exists_coarser_partition [Fintype V] [DecidableEq V] {s : ℕ} (hs : 1 ≤ s)
    {G : SimpleGraph V} {i : ℕ}
    (hi : i + 3 ≤ G.bootstrapTime (completeBipartiteGraph (Fin 2) (Fin s)))
    (P : Finpartition (Finset.univ : Finset V))
    (hP : ∀ B ∈ P.parts, ∀ x ∈ B, ∀ y ∈ B, x ≠ y →
      s - 1 ≤ ((G.bootstrapIter (completeBipartiteGraph (Fin 2) (Fin s)) i).neighborSet x ∩
        (G.bootstrapIter (completeBipartiteGraph (Fin 2) (Fin s)) i).neighborSet y).ncard) :
    ∃ A ∈ P.parts, ∃ B ∈ P.parts, A ≠ B ∧
      ∃ P' : Finpartition (Finset.univ : Finset V),
        P'.parts = insert (A ∪ B) ((P.parts.erase A).erase B) ∧
        P'.parts.card = P.parts.card - 1 ∧
        ∀ C ∈ P'.parts, ∀ x ∈ C, ∀ y ∈ C, x ≠ y →
          s - 1 ≤
            ((G.bootstrapIter (completeBipartiteGraph (Fin 2) (Fin s)) (i + 4)).neighborSet x ∩
              (G.bootstrapIter (completeBipartiteGraph (Fin 2) (Fin s))
                (i + 4)).neighborSet y).ncard := by
  classical
  set H := completeBipartiteGraph (Fin 2) (Fin s)
  have hne23 : G.bootstrapIter H (i + 2) ≠ G.bootstrapIter H (i + 3) :=
    le_bootstrapTime_iff.mp hi (i + 2) (by omega)
  obtain ⟨u, v, huv3, huv2⟩ : ∃ u v : V,
      (G.bootstrapIter H (i + 3)).Adj u v ∧ ¬ (G.bootstrapIter H (i + 2)).Adj u v := by
    by_contra! hall
    exact hne23 (le_antisymm (le_bootstrapStep _ _) fun a b hab ↦ hall a b hab)
  let A' : Finset V := P.part u
  let B' : Finset V := P.part v
  have hA'_mem : A' ∈ P.parts := P.part_mem.mpr (Finset.mem_univ u)
  have hB'_mem : B' ∈ P.parts := P.part_mem.mpr (Finset.mem_univ v)
  have huA' : u ∈ A' := P.mem_part (Finset.mem_univ u)
  have hvB' : v ∈ B' := P.mem_part (Finset.mem_univ v)
  have hno_i : ∀ a ∈ A', ∀ b ∈ B', ¬ (G.bootstrapIter H i).Adj a b := by
    intro a ha b hb hab
    by_cases hAB' : A' = B'
    · have hcl := k2s_isClique_of_edge hs (C := (A' : Set V))
        (fun x hx y hy hxy ↦ hP A' hA'_mem x hx y hy hxy)
        ⟨a, ha, b, hAB' ▸ hb, hab⟩
      exact huv2 (hcl huA' (hAB' ▸ hvB') huv3.ne)
    · have hdisj : Disjoint (A' : Set V) (B' : Set V) :=
        Finset.disjoint_coe.mpr (P.disjoint hA'_mem hB'_mem hAB')
      have hcb := k2s_isCompleteBetween_of_edge hs hdisj
        (fun x hx x' hx' hne ↦ hP A' hA'_mem x hx x' hx' hne)
        (fun y hy y' hy' hne ↦ hP B' hB'_mem y hy y' hy' hne)
        ⟨a, ha, b, hb, hab⟩
      exact huv2 (hcb huA' hvB')
  have hex : ∃ t : ℕ, ∃ a ∈ A', ∃ b ∈ B', (G.bootstrapIter H t).Adj a b :=
    ⟨i + 3, u, huA', v, hvB', huv3⟩
  let iStar : ℕ := Nat.find hex
  have hiStar_spec : ∃ a ∈ A', ∃ b ∈ B', (G.bootstrapIter H iStar).Adj a b := Nat.find_spec hex
  have hiStar_le : iStar ≤ i + 3 := Nat.find_min' hex ⟨u, huA', v, hvB', huv3⟩
  have hi_lt : i < iStar := by
    by_contra! hle
    obtain ⟨a, ha, b, hb, hab⟩ := hiStar_spec
    exact hno_i a ha b hb (G.bootstrapIter_mono_nat H hle hab)
  let tStar : ℕ := iStar - 1
  have htStar_eq : tStar + 1 = iStar := by omega
  have hno_tStar : ∀ a ∈ A', ∀ b ∈ B', ¬ (G.bootstrapIter H tStar).Adj a b := by
    have hmin := Nat.find_min hex (show tStar < iStar by omega)
    push Not at hmin
    exact hmin
  obtain ⟨uStar, huStar, vStar, hvStar, hadjStar⟩ := hiStar_spec
  rw [← htStar_eq, bootstrapIter_succ, bootstrapStep_adj] at hadjStar
  rcases hadjStar with hadjPrev | ⟨p, q, hpq, φ, hφp, hφq, hφ⟩
  · exact absurd hadjPrev (hno_tStar uStar huStar vStar hvStar)
  have hφ_adj : ∀ (a : Fin 2) (k : Fin s),
      (G.bootstrapIter H iStar).Adj (φ (.inl a)) (φ (.inr k)) := fun a k ↦ by
    by_cases heq : s((.inl a : Fin 2 ⊕ Fin s), .inr k) = s(p, q)
    · have hmap : s(φ (.inl a), φ (.inr k)) = s(uStar, vStar) := by
        simpa [hφp, hφq] using congrArg (Sym2.map φ) heq
      have huvStar : (G.bootstrapIter H iStar).Adj uStar vStar := by
        rw [← htStar_eq, bootstrapIter_succ, bootstrapStep_adj]
        exact .inr ⟨p, q, hpq, φ, hφp, hφq, hφ⟩
      rcases Sym2.eq_iff.mp hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact huvStar
      · rw [h1, h2]; exact huvStar.symm
    · rw [← htStar_eq, bootstrapIter_succ]
      exact le_bootstrapStep _ _ (hφ (by simp [H]) heq)
  let x₀ : V := φ (.inl 0)
  let y₀ : V := φ (.inl 1)
  let Z : Finset V := Finset.univ.image fun k : Fin s ↦ φ (.inr k)
  have hZ_card : Z.card = s := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Sum.inr.inj (φ.injective h)),
      Finset.card_univ, Fintype.card_fin]
  have hx₀Z : x₀ ∉ Z := fun hm ↦ by
    obtain ⟨k, -, hk⟩ := Finset.mem_image.mp hm
    exact Sum.inr_ne_inl (φ.injective hk)
  have hy₀Z : y₀ ∉ Z := fun hm ↦ by
    obtain ⟨k, -, hk⟩ := Finset.mem_image.mp hm
    exact Sum.inr_ne_inl (φ.injective hk)
  have hxy₀ : x₀ ≠ y₀ := fun h ↦ by
    have := Sum.inl.inj (φ.injective h)
    exact absurd this (by decide)
  have hx₀_adj : ∀ z ∈ Z, (G.bootstrapIter H iStar).Adj x₀ z := fun z hz ↦ by
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hz
    exact hφ_adj 0 k
  have hy₀_adj : ∀ z ∈ Z, (G.bootstrapIter H iStar).Adj y₀ z := fun z hz ↦ by
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hz
    exact hφ_adj 1 k
  let A : Finset V := P.part x₀
  let B : Finset V := P.part y₀
  have hA_mem : A ∈ P.parts := P.part_mem.mpr (Finset.mem_univ x₀)
  have hB_mem : B ∈ P.parts := P.part_mem.mpr (Finset.mem_univ y₀)
  have hx₀A : x₀ ∈ A := P.mem_part (Finset.mem_univ x₀)
  have hy₀B : y₀ ∈ B := P.mem_part (Finset.mem_univ y₀)
  have hAB : A ≠ B := by
    intro hAB_eq
    have hpart_all : ∀ a₁ a₂ : Fin 2, P.part (φ (.inl a₁)) = P.part (φ (.inl a₂)) := by
      intro a₁ a₂
      fin_cases a₁ <;> fin_cases a₂
      · rfl
      · exact hAB_eq
      · exact hAB_eq.symm
      · rfl
    rcases p with a₀ | b₀ <;> rcases q with c₀ | d₀
    · simp [H] at hpq
    · let a₁ : Fin 2 := if a₀ = 0 then 1 else 0
      have ha₁_ne : a₁ ≠ a₀ := by fin_cases a₀ <;> decide
      have ha₁_in : φ (.inl a₁) ∈ A' := by
        have hpa : P.part (φ (.inl a₀)) = A' := P.part_eq_of_mem hA'_mem (hφp ▸ huStar)
        rw [← hpa, ← hpart_all a₁ a₀]
        exact P.mem_part (Finset.mem_univ _)
      have hne_e : s((.inl a₁ : Fin 2 ⊕ Fin s), .inr d₀) ≠ s(.inl a₀, .inr d₀) := by
        intro heq
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact ha₁_ne (Sum.inl.inj h1)
        · exact Sum.inl_ne_inr h1
      exact hno_tStar _ ha₁_in _ (hφq ▸ hvStar) (hφ (by simp [H]) hne_e)
    · let c₁ : Fin 2 := if c₀ = 0 then 1 else 0
      have hc₁_ne : c₁ ≠ c₀ := by fin_cases c₀ <;> decide
      have hc₁_in : φ (.inl c₁) ∈ B' := by
        have hpc : P.part (φ (.inl c₀)) = B' := P.part_eq_of_mem hB'_mem (hφq ▸ hvStar)
        rw [← hpc, ← hpart_all c₁ c₀]
        exact P.mem_part (Finset.mem_univ _)
      have hne_e : s((.inr b₀ : Fin 2 ⊕ Fin s), .inl c₁) ≠ s(.inr b₀, .inl c₀) := by
        intro heq
        rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hc₁_ne (Sum.inl.inj h2)
        · exact Sum.inr_ne_inl h1
      exact hno_tStar _ (hφp ▸ huStar) _ hc₁_in (hφ (by simp [H]) hne_e)
    · simp [H] at hpq
  let P' := mergeFinpartition P hA_mem hB_mem
  refine ⟨A, hA_mem, B, hB_mem, hAB, P', rfl, card_mergeFinpartition_parts P hA_mem hB_mem hAB,
    fun C hC x hx y hy hxy ↦ ?_⟩
  have hle_i4 : G.bootstrapIter H i ≤ G.bootstrapIter H (i + 4) :=
    G.bootstrapIter_mono_nat H (by omega)
  rcases Finset.mem_insert.mp hC with rfl | hC'
  · rcases Finset.mem_union.mp hx with hxA | hxB <;> rcases Finset.mem_union.mp hy with hyA | hyB
    · exact (hP A hA_mem x hxA y hyA hxy).trans (neighborSet_inter_ncard_mono hle_i4 x y)
    · exact k2s_copy_endpoints_commonNbrs hs (by omega : i ≤ iStar) hiStar_le hZ_card hx₀Z hy₀Z
        hxy₀ hx₀_adj hy₀_adj hxy (fun hne ↦ hP A hA_mem x hxA x₀ hx₀A hne)
        (fun hne ↦ hP B hB_mem y hyB y₀ hy₀B hne)
    · rw [Set.inter_comm]
      exact k2s_copy_endpoints_commonNbrs hs (by omega : i ≤ iStar) hiStar_le hZ_card hx₀Z hy₀Z
        hxy₀ hx₀_adj hy₀_adj hxy.symm (fun hne ↦ hP A hA_mem y hyA x₀ hx₀A hne)
        (fun hne ↦ hP B hB_mem x hxB y₀ hy₀B hne)
    · exact (hP B hB_mem x hxB y hyB hxy).trans (neighborSet_inter_ncard_mono hle_i4 x y)
  · have hCP : C ∈ P.parts := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hC')
    exact (hP C hCP x hx y hy hxy).trans (neighborSet_inter_ncard_mono hle_i4 x y)

end PartitionCoarsening

/-! ### 4. Linear Upper Bound for `K_{2, s}` -/

section UpperBound

variable {V : Type*}

/-- For every `s : ℕ` and every finite graph `G` on `V`, the
`completeBipartiteGraph (Fin 2) (Fin s)`-bootstrap running time is at most
`4 * Fintype.card V + 3`. -/
theorem bootstrapTime_completeBipartiteGraph_two_le [Fintype V] (s : ℕ) (G : SimpleGraph V) :
    G.bootstrapTime (completeBipartiteGraph (Fin 2) (Fin s)) ≤ 4 * Fintype.card V + 3 := by
  classical
  set H := completeBipartiteGraph (Fin 2) (Fin s)
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have hbot : H = ⊥ := by
      ext u v
      rcases u with a | b <;> rcases v with c | d
      · simp [H]
      · exact Fin.elim0 d
      · exact Fin.elim0 b
      · exact Fin.elim0 b
    rw [hbot, bootstrapTime_bot_right]
    exact Nat.zero_le _
  have hpart : ∀ k : ℕ, 4 * k ≤ G.bootstrapTime H →
      ∃ P : Finpartition (Finset.univ : Finset V),
        P.parts.card + k = Fintype.card V ∧
        ∀ B ∈ P.parts, ∀ x ∈ B, ∀ y ∈ B, x ≠ y →
          s - 1 ≤ ((G.bootstrapIter H (4 * k)).neighborSet x ∩
            (G.bootstrapIter H (4 * k)).neighborSet y).ncard := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨⊥, by simp, fun B hB x hx y hy hxy ↦ ?_⟩
      obtain ⟨v, -, rfl⟩ := Finpartition.mem_bot_iff.mp hB
      exact absurd ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm) hxy
    | succ k ih =>
      intro hk
      obtain ⟨P, hcard, hP⟩ := ih (by omega)
      obtain ⟨A, hA, B, -, -, P', -, hcard', hP'⟩ :=
        k2s_exists_coarser_partition hs (by omega : 4 * k + 3 ≤ G.bootstrapTime H) P hP
      have hpos : 1 ≤ P.parts.card := Finset.card_pos.mpr ⟨A, hA⟩
      refine ⟨P', by omega, ?_⟩
      simpa [show 4 * (k + 1) = 4 * k + 4 by omega] using hP'
  by_contra! hgt
  obtain ⟨P, hcard, -⟩ := hpart (Fintype.card V + 1) (by omega)
  omega

/-- For every `s, n : ℕ`, the extremal `completeBipartiteGraph (Fin 2) (Fin s)`-bootstrap
running time satisfies `maxBootstrapTime (completeBipartiteGraph (Fin 2) (Fin s)) n ≤ 4 * n + 3`. -/
theorem maxBootstrapTime_completeBipartiteGraph_two_le (s n : ℕ) :
    maxBootstrapTime (completeBipartiteGraph (Fin 2) (Fin s)) n ≤ 4 * n + 3 :=
  maxBootstrapTime_le_iff.mpr fun G ↦ by
    simpa using bootstrapTime_completeBipartiteGraph_two_le s G

/-- For every `s : ℕ`, `maxBootstrapTime (completeBipartiteGraph (Fin 2) (Fin s)) n = O(n)` as
`n → ∞`. -/
theorem isBigO_maxBootstrapTime_completeBipartiteGraph_two (s : ℕ) :
    (fun n : ℕ ↦ (maxBootstrapTime (completeBipartiteGraph (Fin 2) (Fin s)) n : ℝ))
      =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) :=
  Asymptotics.IsBigO.of_bound 5 (Filter.eventually_atTop.mpr ⟨3, fun n hn ↦ by
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hle : maxBootstrapTime (completeBipartiteGraph (Fin 2) (Fin s)) n ≤ 5 * n :=
      (maxBootstrapTime_completeBipartiteGraph_two_le s n).trans (by omega)
    exact_mod_cast hle⟩)

end UpperBound

end SimpleGraph
