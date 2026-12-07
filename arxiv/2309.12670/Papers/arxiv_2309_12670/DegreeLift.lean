module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuxuan Yang, "Weak degeneracy of regular
   graphs", arXiv:2309.12670v1, https://arxiv.org/abs/2309.12670v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.WeakDegeneracy

/-!
# Degree-Lifting Construction for Regular Graphs and Weak Degeneracy

This module formalizes under standard Lean axioms the explicit degree-lifting graph construction
and regularity-lifting weak degeneracy bound from Section 3 of Yuxuan Yang, *Weak degeneracy of
regular graphs* (`arXiv:2309.12670v2`).

Given a simple graph `G` on `V` and `d : ℕ`, `Papers.arxiv_2309_12670.yangLiftGraph G d` is the
simple graph on `V × Fin (d + 2)` obtained by taking `d + 1` disjoint copies of `G` on the nonzero
fibers `i ∈ {1, ..., d + 1}` and joining `(v, 0)` to `(v, i)` for every `v : V` and every `i ≠ 0`.
When `G` is `d`-regular, `yangLiftGraph G d` is `(d + 1)`-regular; deleting the independent zero
fiber `{p | p.2 = 0}` first reduces a constant `(k + 1)` threshold function to constant `k` on the
remaining `d + 1` disjoint copies of `G`, yielding `(yangLiftGraph G d).weakDegeneracy ≤
G.weakDegeneracy + 1`.

## Main declarations

- `Papers.arxiv_2309_12670.yangLiftGraph`,
  `Papers.arxiv_2309_12670.instDecidableRelYangLiftGraphAdj`,
  `Papers.arxiv_2309_12670.yangLiftGraph_def`, `Papers.arxiv_2309_12670.yangLiftGraph_adj`
- `Papers.arxiv_2309_12670.yangLiftGraph_isIndepSet_zero`,
  `Papers.arxiv_2309_12670.yangLiftGraph_comap_zero`,
  `Papers.arxiv_2309_12670.yangLiftGraph_comap_of_ne_zero`,
  `Papers.arxiv_2309_12670.yangLiftGraph_comap_subtype`
- `Papers.arxiv_2309_12670.degree_yangLiftGraph_zero`,
  `Papers.arxiv_2309_12670.degree_yangLiftGraph_of_ne_zero`,
  `Papers.arxiv_2309_12670.yangLiftGraph_isRegularOfDegree_succ`
- `Papers.arxiv_2309_12670.yangLiftGraphInduceComplZeroIso`,
  `Papers.arxiv_2309_12670.yangLiftGraph_isWeaklyDegenerate_succ`,
  `Papers.arxiv_2309_12670.yangLiftGraph_weakDegeneracy_le_succ`
- `Papers.arxiv_2309_12670.exists_succ_regular_weakDegeneracy_le`

## Source correspondence

Corresponds to `arXiv:2309.12670v2`, Section 3:
- Explicit construction of $G'$ on $V(G) \times \{0, 1, \dots, d + 1\}$ (Figure 3):
  `yangLiftGraph`, `instDecidableRelYangLiftGraphAdj`, `yangLiftGraph_def`, `yangLiftGraph_adj`,
  `yangLiftGraph_adj_mk`, `yangLiftGraph_isIndepSet_zero`, `yangLiftGraph_comap_zero`,
  `yangLiftGraph_comap_of_ne_zero`, `yangLiftGraph_comap_subtype`, `degree_yangLiftGraph_zero`,
  `degree_yangLiftGraph_of_ne_zero`, `yangLiftGraph_isRegularOfDegree_succ`.
- Theorem 4: `yangLiftGraphInduceComplZeroIso`, `yangLiftGraph_zero_neighbors_eq_singleton`,
  `ncard_yangLiftGraph_zero_neighbors_of_ne_zero`, `yangLiftGraph_isWeaklyDegenerate_succ`,
  `yangLiftGraph_weakDegeneracy_le_succ`, `exists_succ_regular_weakDegeneracy_le`.
-/

@[expose] public section

open scoped Finset
open SimpleGraph

namespace Papers.arxiv_2309_12670

universe u

/-! ### Explicit Degree-Lifting Graph Construction -/

section Construction

variable {V : Type u}

/-- Given `G : SimpleGraph V` and `d : ℕ`, `yangLiftGraph G d` is the simple graph on
`V × Fin (d + 2)` consisting of `d + 1` copies of `G` on the nonzero fibers `{1, ..., d + 1}`
together with edges between `(v, 0)` and `(v, i)` for each `v : V` and `i ≠ 0`. -/
def yangLiftGraph (G : SimpleGraph V) (d : ℕ) : SimpleGraph (V × Fin (d + 2)) where
  Adj p q :=
    (p.2 = q.2 ∧ p.2 ≠ 0 ∧ G.Adj p.1 q.1) ∨
      (p.1 = q.1 ∧ ((p.2 = 0 ∧ q.2 ≠ 0) ∨ (q.2 = 0 ∧ p.2 ≠ 0)))
  symm := ⟨by
    rintro ⟨u, i⟩ ⟨v, j⟩ (⟨hij, hi0, hadj⟩ | ⟨huv, ⟨hi0, hj0⟩ | ⟨hj0, hi0⟩⟩)
    · exact Or.inl ⟨hij.symm, hij ▸ hi0, hadj.symm⟩
    · exact Or.inr ⟨huv.symm, Or.inr ⟨hi0, hj0⟩⟩
    · exact Or.inr ⟨huv.symm, Or.inl ⟨hj0, hi0⟩⟩⟩
  loopless := ⟨by
    rintro ⟨u, i⟩ (⟨_, _, hadj⟩ | ⟨_, ⟨hi0, hni0⟩ | ⟨hi0, hni0⟩⟩)
    · exact G.loopless.irrefl u hadj
    · exact hni0 hi0
    · exact hni0 hi0⟩

/-- Decidable adjacency instance for `yangLiftGraph`. -/
instance instDecidableRelYangLiftGraphAdj [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) : DecidableRel (yangLiftGraph G d).Adj :=
  fun p q ↦ inferInstanceAs (Decidable
    ((p.2 = q.2 ∧ p.2 ≠ 0 ∧ G.Adj p.1 q.1) ∨
      (p.1 = q.1 ∧ ((p.2 = 0 ∧ q.2 ≠ 0) ∨ (q.2 = 0 ∧ p.2 ≠ 0)))))

/-- Definitional expansion of `yangLiftGraph`. -/
theorem yangLiftGraph_def (G : SimpleGraph V) (d : ℕ) :
    yangLiftGraph G d =
      { Adj := fun p q ↦
          (p.2 = q.2 ∧ p.2 ≠ 0 ∧ G.Adj p.1 q.1) ∨
            (p.1 = q.1 ∧ ((p.2 = 0 ∧ q.2 ≠ 0) ∨ (q.2 = 0 ∧ p.2 ≠ 0)))
        symm := (yangLiftGraph G d).symm
        loopless := (yangLiftGraph G d).loopless } := rfl

/-- Adjacency characterization in `yangLiftGraph`. -/
@[simp, grind =]
theorem yangLiftGraph_adj {G : SimpleGraph V} {d : ℕ} {p q : V × Fin (d + 2)} :
    (yangLiftGraph G d).Adj p q ↔
      (p.2 = q.2 ∧ p.2 ≠ 0 ∧ G.Adj p.1 q.1) ∨
        (p.1 = q.1 ∧ ((p.2 = 0 ∧ q.2 ≠ 0) ∨ (q.2 = 0 ∧ p.2 ≠ 0))) := Iff.rfl

/-- Pairwise coordinate form of adjacency in `yangLiftGraph`. -/
theorem yangLiftGraph_adj_mk {G : SimpleGraph V} {d : ℕ} {u v : V} {i j : Fin (d + 2)} :
    (yangLiftGraph G d).Adj (u, i) (v, j) ↔
      (i = j ∧ i ≠ 0 ∧ G.Adj u v) ∨ (u = v ∧ ((i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0))) := Iff.rfl

/-- The zero fiber `{p : V × Fin (d + 2) | p.2 = 0}` is an independent set in
`yangLiftGraph G d`. -/
theorem yangLiftGraph_isIndepSet_zero (G : SimpleGraph V) (d : ℕ) :
    (yangLiftGraph G d).IsIndepSet {p : V × Fin (d + 2) | p.2 = 0} := by
  intro p hp q hq _ hadj
  rw [Set.mem_ofPred_eq] at hp hq
  simp [hp, hq] at hadj

/-- Pulling back `yangLiftGraph G d` along the zero section `v ↦ (v, 0)` yields the edgeless
graph `⊥`. -/
@[simp]
theorem yangLiftGraph_comap_zero (G : SimpleGraph V) (d : ℕ) :
    (yangLiftGraph G d).comap (fun v : V ↦ (v, (0 : Fin (d + 2)))) = ⊥ := by
  ext u v
  simp

/-- For every nonzero index `i : Fin (d + 2)`, pulling back `yangLiftGraph G d` along `v ↦ (v, i)`
recovers `G`. -/
theorem yangLiftGraph_comap_of_ne_zero (G : SimpleGraph V) (d : ℕ) {i : Fin (d + 2)}
    (hi : i ≠ 0) : (yangLiftGraph G d).comap (fun v : V ↦ (v, i)) = G := by
  ext u v
  simp [hi]

/-- For each `i : {j : Fin (d + 2) // j ≠ 0}`, the fiber `(yangLiftGraph G d).comap (v ↦ (v, i.1))`
equals `G`. -/
@[simp]
theorem yangLiftGraph_comap_subtype (G : SimpleGraph V) (d : ℕ)
    (i : {j : Fin (d + 2) // j ≠ 0}) :
    (yangLiftGraph G d).comap (fun v : V ↦ (v, i.1)) = G :=
  yangLiftGraph_comap_of_ne_zero G d i.2

end Construction

/-! ### Vertex Degrees and `(d + 1)`-Regularity -/

section Regularity

variable {V : Type u}

/-- Every zero-fiber vertex `(v, 0)` in `yangLiftGraph G d` has degree `d + 1`. -/
@[simp]
theorem degree_yangLiftGraph_zero [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (v : V) :
    (yangLiftGraph G d).degree (v, 0) = d + 1 := by
  rw [← card_neighborFinset_eq_degree]
  have hset : (yangLiftGraph G d).neighborFinset (v, 0) =
      ((Finset.univ : Finset (Fin (d + 2))).erase 0).map
        ⟨fun j ↦ (v, j), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
    ext ⟨u, j⟩
    rw [mem_neighborFinset, Finset.mem_map]
    refine ⟨?_, ?_⟩
    · rintro (⟨_, h0, _⟩ | ⟨rfl, ⟨_, hj0⟩ | ⟨_, h0⟩⟩)
      · exact (h0 rfl).elim
      · exact ⟨j, Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ j⟩, rfl⟩
      · exact (h0 rfl).elim
    · rintro ⟨k, hk, heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact Or.inr ⟨rfl, Or.inl ⟨rfl, (Finset.mem_erase.mp hk).1⟩⟩
  rw [hset, Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ,
    Fintype.card_fin]
  omega

/-- Every nonzero-fiber vertex `(v, i)` (`i ≠ 0`) in `yangLiftGraph G d` has degree
`G.degree v + 1`. -/
theorem degree_yangLiftGraph_of_ne_zero [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (v : V) {i : Fin (d + 2)} (hi : i ≠ 0) :
    (yangLiftGraph G d).degree (v, i) = G.degree v + 1 := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  let emb : V ↪ V × Fin (d + 2) := ⟨fun u ↦ (u, i), fun _ _ h ↦ (Prod.mk.inj h).1⟩
  have hnotMem : (v, (0 : Fin (d + 2))) ∉ (G.neighborFinset v).map emb := by
    intro hmem
    obtain ⟨u, _, heq⟩ := Finset.mem_map.mp hmem
    exact hi (Prod.mk.inj heq).2
  have hset : (yangLiftGraph G d).neighborFinset (v, i) =
      insert (v, 0) ((G.neighborFinset v).map emb) := by
    ext ⟨u, j⟩
    rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_map]
    refine ⟨?_, ?_⟩
    · rintro (⟨rfl, _, hadj⟩ | ⟨rfl, ⟨hi0, _⟩ | ⟨rfl, _⟩⟩)
      · exact Or.inr ⟨u, (G.mem_neighborFinset v u).mpr hadj, rfl⟩
      · exact (hi hi0).elim
      · exact Or.inl rfl
    · rintro (heq | ⟨w, hw, heq⟩)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact Or.inr ⟨rfl, Or.inr ⟨rfl, hi⟩⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact Or.inl ⟨rfl, hi, (G.mem_neighborFinset v w).mp hw⟩
  rw [hset, Finset.card_insert_of_notMem hnotMem, Finset.card_map]

/-- If a finite graph `G` is `d`-regular, then `yangLiftGraph G d` is `(d + 1)`-regular. -/
theorem yangLiftGraph_isRegularOfDegree_succ [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    (yangLiftGraph G d).IsRegularOfDegree (d + 1) := by
  rintro ⟨v, i⟩
  by_cases hi : i = 0
  · subst hi
    exact degree_yangLiftGraph_zero G d v
  · rw [degree_yangLiftGraph_of_ne_zero G d v hi, hreg v]

end Regularity

/-! ### Weak Degeneracy Upper Bound and Existence of `(d + 1)`-Regular Lift -/

section WeakDegeneracyBound

variable {V : Type u}

/-- Graph isomorphism identifying the induced subgraph of `yangLiftGraph G d` on the complement of
the zero fiber `{p | p.2 = 0}` with the pullback graph on `V × {i : Fin (d + 2) // i ≠ 0}`. -/
def yangLiftGraphInduceComplZeroIso (G : SimpleGraph V) (d : ℕ) :
    (yangLiftGraph G d).induce ({p : V × Fin (d + 2) | p.2 = 0}ᶜ) ≃g
      (yangLiftGraph G d).comap (fun q : V × {i : Fin (d + 2) // i ≠ 0} ↦ (q.1, q.2.1)) where
  toFun p := (p.1.1, ⟨p.1.2, p.2⟩)
  invFun q := ⟨(q.1, q.2.1), q.2.2⟩
  left_inv _ := Subtype.ext (Prod.ext rfl rfl)
  right_inv _ := Prod.ext rfl (Subtype.ext rfl)
  map_rel_iff' := Iff.rfl

/-- Definitional expansion of `yangLiftGraphInduceComplZeroIso`. -/
theorem yangLiftGraphInduceComplZeroIso_def (G : SimpleGraph V) (d : ℕ) :
    yangLiftGraphInduceComplZeroIso G d =
      { toFun := fun p ↦ (p.1.1, ⟨p.1.2, p.2⟩)
        invFun := fun q ↦ ⟨(q.1, q.2.1), q.2.2⟩
        left_inv := fun _ ↦ Subtype.ext (Prod.ext rfl rfl)
        right_inv := fun _ ↦ Prod.ext rfl (Subtype.ext rfl)
        map_rel_iff' := Iff.rfl } := rfl

@[simp, grind =]
theorem yangLiftGraphInduceComplZeroIso_apply (G : SimpleGraph V) (d : ℕ)
    (p : ({p : V × Fin (d + 2) | p.2 = 0}ᶜ : Set (V × Fin (d + 2)))) :
    yangLiftGraphInduceComplZeroIso G d p = (p.1.1, ⟨p.1.2, p.2⟩) := rfl

@[simp, grind =]
theorem yangLiftGraphInduceComplZeroIso_symm_apply (G : SimpleGraph V) (d : ℕ)
    (q : V × {i : Fin (d + 2) // i ≠ 0}) :
    (yangLiftGraphInduceComplZeroIso G d).symm q = ⟨(q.1, q.2.1), q.2.2⟩ := rfl

/-- Every vertex `p` outside the zero fiber (`p.2 ≠ 0`) has `(p.1, 0)` as its unique neighbor in
`{q : V × Fin (d + 2) | q.2 = 0}`. -/
theorem yangLiftGraph_zero_neighbors_eq_singleton (G : SimpleGraph V) (d : ℕ)
    {p : V × Fin (d + 2)} (hp : p.2 ≠ 0) :
    ({u ∈ {q : V × Fin (d + 2) | q.2 = 0} | (yangLiftGraph G d).Adj u p} :
      Set (V × Fin (d + 2))) = {(p.1, 0)} := by
  ext ⟨u, j⟩
  simp only [Set.mem_ofPred_eq, yangLiftGraph_adj, Set.mem_singleton_iff, Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · rintro ⟨hj0, ⟨_, hnj0, _⟩ | ⟨hup, _⟩⟩
    · exact (hnj0 hj0).elim
    · exact ⟨hup, hj0⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, Or.inr ⟨rfl, Or.inl ⟨rfl, hp⟩⟩⟩

/-- Every vertex `p` outside the zero fiber (`p.2 ≠ 0`) has `ncard`-degree `1` into
`{q : V × Fin (d + 2) | q.2 = 0}`. -/
theorem ncard_yangLiftGraph_zero_neighbors_of_ne_zero (G : SimpleGraph V) (d : ℕ)
    {p : V × Fin (d + 2)} (hp : p.2 ≠ 0) :
    ({u ∈ {q : V × Fin (d + 2) | q.2 = 0} | (yangLiftGraph G d).Adj u p} :
      Set (V × Fin (d + 2))).ncard = 1 := by
  rw [yangLiftGraph_zero_neighbors_eq_singleton G d hp, Set.ncard_singleton]

/-- If a finite graph `G` is weakly `k`-degenerate, then `yangLiftGraph G d` is weakly
`(k + 1)`-degenerate. -/
theorem yangLiftGraph_isWeaklyDegenerate_succ [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hG : G.IsWeaklyDegenerate k) (d : ℕ) :
    (yangLiftGraph G d).IsWeaklyDegenerate (k + 1) := by
  rw [isWeaklyDegenerate_iff] at hG ⊢
  let S : Set (V × Fin (d + 2)) := {p | p.2 = 0}
  refine isWeaklyFDegenerate_of_isIndepSet (yangLiftGraph_isIndepSet_zero G d) (fun p ↦ ?_) ?_
  · rw [ncard_yangLiftGraph_zero_neighbors_of_ne_zero G d p.2]
    omega
  · have hres :
        (fun p : (Sᶜ : Set (V × Fin (d + 2))) ↦
          (k + 1) - ({u ∈ S | (yangLiftGraph G d).Adj u p.1} : Set (V × Fin (d + 2))).ncard) =
        (fun _ : V × {i : Fin (d + 2) // i ≠ 0} ↦ k) ∘ yangLiftGraphInduceComplZeroIso G d := by
      ext p
      dsimp only [Function.comp_apply]
      rw [ncard_yangLiftGraph_zero_neighbors_of_ne_zero G d p.2]
      omega
    rw [hres, (yangLiftGraphInduceComplZeroIso G d).isWeaklyFDegenerate_iff]
    refine isWeaklyFDegenerate_of_disjoint_copies (fun u v i j hadj ↦ ?_) (fun i ↦ ?_)
    · simp only [comap_adj, yangLiftGraph_adj_mk] at hadj
      rcases hadj with ⟨hij, _, _⟩ | ⟨_, ⟨hi0, _⟩ | ⟨hj0, _⟩⟩
      · exact Subtype.ext hij
      · exact (i.2 hi0).elim
      · exact (j.2 hj0).elim
    · have hfiber :
          ((yangLiftGraph G d).comap
            (fun q : V × {i : Fin (d + 2) // i ≠ 0} ↦ (q.1, q.2.1))).comap
            (fun v : V ↦ (v, i)) = G := by
        ext u v
        simp [i.2]
      rw [hfiber]
      exact hG

/-- For any finite simple graph `G` and `d : ℕ`, the weak degeneracy of `yangLiftGraph G d` is at
most `G.weakDegeneracy + 1`. -/
theorem yangLiftGraph_weakDegeneracy_le_succ [Finite V] (G : SimpleGraph V) (d : ℕ) :
    (yangLiftGraph G d).weakDegeneracy ≤ G.weakDegeneracy + 1 :=
  (yangLiftGraph_isWeaklyDegenerate_succ
    G.isWeaklyDegenerate_weakDegeneracy_of_finite d).weakDegeneracy_le

/-- If `G` is a finite `d`-regular simple graph on `V`, then there exists a finite `(d + 1)`-regular
simple graph `G'` in the same universe (nonempty whenever `V` is nonempty) satisfying
`G'.weakDegeneracy ≤ G.weakDegeneracy + 1`. -/
theorem exists_succ_regular_weakDegeneracy_le [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    ∃ (W : Type u) (_ : Fintype W) (G' : SimpleGraph W) (_ : DecidableRel G'.Adj),
      (Nonempty V → Nonempty W) ∧
        G'.IsRegularOfDegree (d + 1) ∧
        G'.weakDegeneracy ≤ G.weakDegeneracy + 1 := by
  classical
  exact ⟨V × Fin (d + 2), inferInstance, yangLiftGraph G d, inferInstance,
    fun ⟨v⟩ ↦ ⟨(v, 0)⟩,
    yangLiftGraph_isRegularOfDegree_succ hreg,
    yangLiftGraph_weakDegeneracy_le_succ G d⟩

end WeakDegeneracyBound

end Papers.arxiv_2309_12670
