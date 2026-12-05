module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Cembrano, Svenja M. Griesbach,
   Maximilian J. Stahlberg, "Deterministic Impartial Selection with Weights", arXiv:2310.14991,
   https://arxiv.org/abs/2310.14991, DOI: https://doi.org/10.1145/3677177. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import PaperLib.Combinatorics.Hypergraph.Cut
public import PaperLib.Combinatorics.Hypergraph.MultiHypergraph

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.EquivFin
import TauCeti.Combinatorics.Graph.Matching.EdgeColoring

/-!
# Partition Systems (Section 3)

This module formalizes Section 3 of *Deterministic Impartial Selection with Weights*
(Cembrano, Griesbach, and Stahlberg, `arXiv:2310.14991`):

- Hypergraph linearity and simple-graph duality on `PaperLib`'s `MultiHypergraph`, proving
  Lemma 3.1.
- The explicit `b`-regular bipartite graph construction `bipartiteRegularGraph k b` of order `k`
  and size `n`, proving Lemma 3.2.
- Robust balanced partition systems `PartitionSystem V k b`, proved to exist in Lemma 3.3 via
  `bipartiteRegularGraph`, hypergraph duality, and Kőnig's
  line-coloring theorem from `TauCeti.Combinatorics.Graph.Matching.EdgeColoring`.
- Canonical partition systems `canonicalPartitionSystem` on `Fin n` satisfying the technical
  normalization `S_2^0 = {j | j < b}`, together with the index pair `(l(j), r(j))` API.

## Main definitions

- `IsLinear`, `IsSimpleHypergraph`: linear and simple-graph predicates on `MultiHypergraph`.
- `bipartiteRegularGraph`: explicit `b`-regular bipartite simple graph on `Fin k`.
- `PartitionSystem`: robust balanced partition system satisfying properties (i)–(iv).
- `canonicalPartitionSystem`: fixed normalized partition system `\mathcal{S}(n, k)` on `Fin n`.
- `PartitionSystem.leftIdx`, `PartitionSystem.rightIdx`, `PartitionSystem.voters`.

## Main results

- `lemma_simple_dual`: Lemma 3.1.
- `lemma_graph`: Lemma 3.2.
- `lemma_partitions`: Lemma 3.3.
- `exists_normalized_partitionSystem`: existence of a partition system with `S_2^0 = {j | j < b}`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2310_14991

/-! ### Hypergraph linearity and Lemma 3.1 (`lem:simple_dual`) -/

/-- A multi-hypergraph `H` is *linear* if any two distinct hyperedges intersect in at most one
vertex (`|e_1 ∩ e_2| ≤ 1` for distinct hyperedges `e_1 ≠ e_2`, Section 2). -/
def IsLinear {V E : Type*} (H : MultiHypergraph V E) : Prop :=
  ∀ e₁ ∈ H.edges, ∀ e₂ ∈ H.edges, e₁ ≠ e₂ →
    let _ := Classical.decEq V
    #(H.inc e₁ ∩ H.inc e₂) ≤ 1

/-- Equivalent pairwise-uniqueness characterization of `IsLinear H`. -/
theorem isLinear_iff_unique_common_vert {V E : Type*} (H : MultiHypergraph V E) :
    IsLinear H ↔ ∀ e₁ ∈ H.edges, ∀ e₂ ∈ H.edges, e₁ ≠ e₂ →
      ∀ v₁ ∈ H.inc e₁, ∀ v₂ ∈ H.inc e₁, v₁ ∈ H.inc e₂ → v₂ ∈ H.inc e₂ → v₁ = v₂ := by
  classical
  constructor
  · intro h e₁ he₁ e₂ he₂ hne v₁ hv₁₁ v₂ hv₂₁ hv₁₂ hv₂₂
    have hcard := h e₁ he₁ e₂ he₂ hne
    rw [Finset.card_le_one] at hcard
    exact hcard v₁ (Finset.mem_inter.mpr ⟨hv₁₁, hv₁₂⟩) v₂ (Finset.mem_inter.mpr ⟨hv₂₁, hv₂₂⟩)
  · intro h e₁ he₁ e₂ he₂ hne
    rw [Finset.card_le_one]
    intro v₁ hv₁ v₂ hv₂
    exact h e₁ he₁ e₂ he₂ hne v₁ (Finset.mem_inter.mp hv₁).1 v₂ (Finset.mem_inter.mp hv₂).1
      (Finset.mem_inter.mp hv₁).2 (Finset.mem_inter.mp hv₂).2

/-- A multi-hypergraph `H` is a *(simple) graph* (in the hypergraph sense of Section 2) if it is
`2`-uniform and has no repeated edges (`H.inc` is injective on `H.edges`). -/
def IsSimpleHypergraph {V E : Type*} (H : MultiHypergraph V E) : Prop :=
  H.IsUniform 2 ∧ Set.InjOn H.inc H.edges

/-- **Lemma 3.1:** A multi-hypergraph `H` is `2`-regular and linear
if and only if its transpose dual `H.dual` is a simple graph (`2`-uniform with no repeated
edges). -/
theorem lemma_simple_dual {V E : Type*} (H : MultiHypergraph V E) :
    (H.IsRegular 2 ∧ IsLinear H) ↔ IsSimpleHypergraph H.dual := by
  classical
  constructor
  · rintro ⟨hreg, hlin⟩
    refine ⟨(MultiHypergraph.isUniform_dual_iff H 2).mpr hreg, ?_⟩
    intro v₁ hv₁ v₂ hv₂ heq
    rw [MultiHypergraph.dual_edges] at hv₁ hv₂
    rw [MultiHypergraph.dual_inc, MultiHypergraph.dual_inc] at heq
    by_contra hne
    have hdeg₁ : #(H.incEdges v₁) = 2 := by
      rw [← MultiHypergraph.degree_def]
      exact hreg v₁ hv₁
    obtain ⟨e₁, e₂, he₁₂, hpair⟩ := Finset.card_eq_two.mp hdeg₁
    have he₁_mem₁ : e₁ ∈ H.incEdges v₁ := hpair ▸ Finset.mem_insert_self e₁ {e₂}
    have he₂_mem₁ : e₂ ∈ H.incEdges v₁ :=
      hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self e₂)
    have he₁_mem₂ : e₁ ∈ H.incEdges v₂ := heq ▸ he₁_mem₁
    have he₂_mem₂ : e₂ ∈ H.incEdges v₂ := heq ▸ he₂_mem₁
    rcases MultiHypergraph.mem_incEdges_iff.mp he₁_mem₁ with ⟨he₁E, hv₁e₁⟩
    rcases MultiHypergraph.mem_incEdges_iff.mp he₂_mem₁ with ⟨he₂E, hv₁e₂⟩
    rcases MultiHypergraph.mem_incEdges_iff.mp he₁_mem₂ with ⟨_, hv₂e₁⟩
    rcases MultiHypergraph.mem_incEdges_iff.mp he₂_mem₂ with ⟨_, hv₂e₂⟩
    exact hne ((isLinear_iff_unique_common_vert H).mp hlin e₁ he₁E e₂ he₂E he₁₂
      v₁ hv₁e₁ v₂ hv₂e₁ hv₁e₂ hv₂e₂)
  · rintro ⟨hunif, hinj⟩
    have hreg : H.IsRegular 2 := (MultiHypergraph.isUniform_dual_iff H 2).mp hunif
    refine ⟨hreg, (isLinear_iff_unique_common_vert H).mpr ?_⟩
    intro e₁ he₁ e₂ he₂ hne v₁ hv₁e₁ v₂ hv₂e₁ hv₁e₂ hv₂e₂
    have hv₁V : v₁ ∈ H.verts := H.inc_subset_verts he₁ hv₁e₁
    have hv₂V : v₂ ∈ H.verts := H.inc_subset_verts he₁ hv₂e₁
    have hsub₁ : {e₁, e₂} ⊆ H.incEdges v₁ := by
      intro e he
      rcases Finset.mem_insert.mp he with rfl | he'
      · exact MultiHypergraph.mem_incEdges_iff.mpr ⟨he₁, hv₁e₁⟩
      · rw [Finset.mem_singleton.mp he']
        exact MultiHypergraph.mem_incEdges_iff.mpr ⟨he₂, hv₁e₂⟩
    have hsub₂ : {e₁, e₂} ⊆ H.incEdges v₂ := by
      intro e he
      rcases Finset.mem_insert.mp he with rfl | he'
      · exact MultiHypergraph.mem_incEdges_iff.mpr ⟨he₁, hv₂e₁⟩
      · rw [Finset.mem_singleton.mp he']
        exact MultiHypergraph.mem_incEdges_iff.mpr ⟨he₂, hv₂e₂⟩
    have hcard_pair : #({e₁, e₂} : Finset E) = 2 := Finset.card_pair hne
    have hdeg₁ : #(H.incEdges v₁) = 2 := by
      rw [← MultiHypergraph.degree_def]; exact hreg v₁ hv₁V
    have hdeg₂ : #(H.incEdges v₂) = 2 := by
      rw [← MultiHypergraph.degree_def]; exact hreg v₂ hv₂V
    have heq₁ : {e₁, e₂} = H.incEdges v₁ := Finset.eq_of_subset_of_card_le hsub₁ (by omega)
    have heq₂ : {e₁, e₂} = H.incEdges v₂ := Finset.eq_of_subset_of_card_le hsub₂ (by omega)
    exact hinj hv₁V hv₂V (by
      rw [MultiHypergraph.dual_inc, MultiHypergraph.dual_inc, ← heq₁, ← heq₂])

/-- Converting any finite `SimpleGraph` via `SimpleGraph.toMultiHypergraph` yields a
`MultiHypergraph` satisfying `IsSimpleHypergraph`. -/
theorem isSimpleHypergraph_toMultiHypergraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsSimpleHypergraph G.toMultiHypergraph := by
  refine ⟨G.isUniform_toMultiHypergraph, ?_⟩
  intro e₁ he₁ e₂ he₂ heq
  rw [SimpleGraph.toMultiHypergraph_edges] at he₁ he₂
  rw [SimpleGraph.toMultiHypergraph_inc_of_mem G he₁,
    SimpleGraph.toMultiHypergraph_inc_of_mem G he₂] at heq
  have hnd₁ : ¬ e₁.IsDiag := G.not_isDiag_of_mem_edgeSet (G.mem_edgeFinset.mp he₁)
  have hnd₂ : ¬ e₂.IsDiag := G.not_isDiag_of_mem_edgeSet (G.mem_edgeFinset.mp he₂)
  induction e₁ using Sym2.inductionOn with
  | _ a b =>
    induction e₂ using Sym2.inductionOn with
    | _ c d =>
      have hab : a ≠ b := fun h ↦ hnd₁ (by simp [h])
      have ha : a ∈ s(c, d).toFinset := by
        rw [← heq, Sym2.mem_toFinset]; exact Sym2.mem_mk_left a b
      have hb : b ∈ s(c, d).toFinset := by
        rw [← heq, Sym2.mem_toFinset]; exact Sym2.mem_mk_right a b
      rw [Sym2.mem_toFinset, Sym2.mem_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact False.elim (hab rfl)
      · rfl
      · exact Sym2.eq_swap
      · exact False.elim (hab rfl)

/-! ### Explicit `b`-regular bipartite graph and Lemma 3.2 (`lem:graph`) -/

/-- Adjacency predicate for the explicit `b`-regular bipartite graph of Lemma 3.2 on `Fin k`:
vertices `i < k/2` on the left are joined to `k/2 + (i + ℓ) % (k/2)` for `ℓ < b`. -/
@[expose]
def bipartiteRegularAdj (k b : ℕ) (u v : Fin k) : Prop :=
  (u.val < k / 2 ∧ ∃ l < b, v.val = k / 2 + (u.val + l) % (k / 2)) ∨
  (v.val < k / 2 ∧ ∃ l < b, u.val = k / 2 + (v.val + l) % (k / 2))

instance instDecidableRelBipartiteRegularAdj (k b : ℕ) :
    DecidableRel (bipartiteRegularAdj k b) := fun u v ↦
  inferInstanceAs (Decidable
    ((u.val < k / 2 ∧ ∃ l < b, v.val = k / 2 + (u.val + l) % (k / 2)) ∨
     (v.val < k / 2 ∧ ∃ l < b, u.val = k / 2 + (v.val + l) % (k / 2))))

/-- The explicit `b`-regular bipartite simple graph `G = (V, E)` of Lemma 3.2
on vertex set `Fin k` with edge set `{{i, k/2 + ((i + ℓ) mod (k/2))} | i < k/2, ℓ < b}`. -/
@[expose]
def bipartiteRegularGraph (k b : ℕ) : SimpleGraph (Fin k) where
  Adj := bipartiteRegularAdj k b
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨hu, l, _, heq⟩ | ⟨hu, l, _, heq⟩ <;> omega⟩

instance instDecidableRelBipartiteRegularGraph (k b : ℕ) :
    DecidableRel (bipartiteRegularGraph k b).Adj :=
  instDecidableRelBipartiteRegularAdj k b

private lemma mod_eq_cancel_left {m a x y : ℕ} (hx : x < m) (hy : y < m)
    (h : (a + x) % m = (a + y) % m) : x = y := by
  have hm : 0 < m := by omega
  have h1 : (a + x) ≡ (a + y) [MOD m] := h
  have h2 : x ≡ y [MOD m] := Nat.ModEq.add_left_cancel' a h1
  rwa [Nat.ModEq, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h2

private lemma mod_eq_cancel_right {m a x y : ℕ} (hx : x < m) (hy : y < m)
    (h : (x + a) % m = (y + a) % m) : x = y := by
  rw [Nat.add_comm x a, Nat.add_comm y a] at h
  exact mod_eq_cancel_left hx hy h

/-- The explicit graph `bipartiteRegularGraph k b` is bipartite with bipartition
`{u | u < k/2}` and `{u | k/2 ≤ u}`. -/
theorem isBipartiteWith_bipartiteRegularGraph (k b : ℕ) :
    (bipartiteRegularGraph k b).IsBipartiteWith
      {u : Fin k | u.val < k / 2} {u : Fin k | k / 2 ≤ u.val} := by
  refine ⟨Set.disjoint_left.mpr fun u hu₁ hu₂ ↦ by simp only [Set.mem_ofPred_eq] at hu₁ hu₂; omega,
    fun u v hadj ↦ ?_⟩
  rcases hadj with ⟨hu, l, _, hv⟩ | ⟨hv, l, _, hu⟩
  · exact Or.inl ⟨hu, by simp only [Set.mem_ofPred_eq]; omega⟩
  · exact Or.inr ⟨by simp only [Set.mem_ofPred_eq]; omega, hv⟩

/-- The explicit graph `bipartiteRegularGraph k b` is bipartite. -/
theorem isBipartite_bipartiteRegularGraph (k b : ℕ) :
    (bipartiteRegularGraph k b).IsBipartite :=
  (isBipartiteWith_bipartiteRegularGraph k b).isBipartite

/-- When `2 ∣ k` and `b ≤ k / 2`, `bipartiteRegularGraph k b` is `b`-regular. -/
theorem isRegularOfDegree_bipartiteRegularGraph {k b : ℕ} (hk_even : 2 ∣ k) (hb_le : b ≤ k / 2) :
    (bipartiteRegularGraph k b).IsRegularOfDegree b := by
  intro u
  set k' := k / 2 with hk'_def
  have hk2 : k = 2 * k' := by omega
  have hdeg : (bipartiteRegularGraph k b).degree u =
      ((bipartiteRegularGraph k b).neighborFinset u).card := rfl
  rw [hdeg]
  by_cases hu : u.val < k'
  · have hk'_pos : 0 < k' := by omega
    have hcard :
        ((bipartiteRegularGraph k b).neighborFinset u).card =
          (Finset.univ : Finset (Fin b)).card := by
      refine Finset.card_bij'
        (fun v hv ↦
          let hmem : (bipartiteRegularGraph k b).Adj u v :=
            (SimpleGraph.mem_neighborFinset _ _ _).mp hv
          ⟨(v.val - k' + (k' - u.val)) % k', by
            rcases hmem with ⟨_, l, hlb, hv_eq⟩ | ⟨hvlt, _, _, hueq⟩
            · rw [← hk'_def] at hv_eq
              have hl : (v.val - k' + (k' - u.val)) % k' = l := by
                have h1 : v.val - k' = (u.val + l) % k' := by omega
                rw [h1]
                calc
                  ((u.val + l) % k' + (k' - u.val)) % k'
                      = (u.val + l + (k' - u.val)) % k' := by rw [Nat.mod_add_mod]
                  _ = (k' + l) % k' := by congr 1; omega
                  _ = l % k' := Nat.add_mod_left k' l
                  _ = l := Nat.mod_eq_of_lt (by omega)
              omega
            · rw [← hk'_def] at hueq; omega⟩)
        (fun l _ ↦ ⟨k' + (u.val + l.val) % k', by
          have := Nat.mod_lt (u.val + l.val) hk'_pos; omega⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun l _ ↦ by
          rw [SimpleGraph.mem_neighborFinset]
          exact Or.inl ⟨hu, l.val, l.isLt, rfl⟩)
        (fun v hv ↦ by
          have hmem : (bipartiteRegularGraph k b).Adj u v :=
            (SimpleGraph.mem_neighborFinset _ _ _).mp hv
          rcases hmem with ⟨_, l, hlb, hv_eq⟩ | ⟨_, _, _, hueq⟩
          · rw [← hk'_def] at hv_eq
            ext
            dsimp only
            have h1 : v.val - k' = (u.val + l) % k' := by omega
            have hl : (v.val - k' + (k' - u.val)) % k' = l := by
              rw [h1]
              calc
                ((u.val + l) % k' + (k' - u.val)) % k'
                    = (u.val + l + (k' - u.val)) % k' := by rw [Nat.mod_add_mod]
                _ = (k' + l) % k' := by congr 1; omega
                _ = l % k' := Nat.add_mod_left k' l
                _ = l := Nat.mod_eq_of_lt (by omega)
            rw [hl, hv_eq]
          · rw [← hk'_def] at hueq; omega)
        (fun l _ ↦ by
          ext
          dsimp only
          have h1 : k' + (u.val + l.val) % k' - k' = (u.val + l.val) % k' := by omega
          rw [h1]
          calc
            ((u.val + l.val) % k' + (k' - u.val)) % k'
                = (u.val + l.val + (k' - u.val)) % k' := by rw [Nat.mod_add_mod]
            _ = (k' + l.val) % k' := by congr 1; omega
            _ = l.val % k' := Nat.add_mod_left k' l.val
            _ = l.val := Nat.mod_eq_of_lt (by omega))
    simpa using hcard
  · have hu_ge : k' ≤ u.val := by omega
    have hk'_pos : 0 < k' := by omega
    have hu_sub_lt : u.val - k' < k' := by omega
    have hcard :
        ((bipartiteRegularGraph k b).neighborFinset u).card =
          (Finset.univ : Finset (Fin b)).card := by
      refine Finset.card_bij'
        (fun v hv ↦
          let hmem : (bipartiteRegularGraph k b).Adj u v :=
            (SimpleGraph.mem_neighborFinset _ _ _).mp hv
          ⟨(u.val - k' + (k' - v.val)) % k', by
            rcases hmem with ⟨hult, _, _, _⟩ | ⟨hvlt, l, hlb, hueq⟩
            · rw [← hk'_def] at hult; omega
            · rw [← hk'_def] at hvlt hueq
              have hl : (u.val - k' + (k' - v.val)) % k' = l := by
                have h1 : u.val - k' = (v.val + l) % k' := by omega
                rw [h1]
                calc
                  ((v.val + l) % k' + (k' - v.val)) % k'
                      = (v.val + l + (k' - v.val)) % k' := by rw [Nat.mod_add_mod]
                  _ = (k' + l) % k' := by congr 1; omega
                  _ = l % k' := Nat.add_mod_left k' l
                  _ = l := Nat.mod_eq_of_lt (by omega)
              omega⟩)
        (fun l _ ↦ ⟨(u.val - k' + (k' - l.val)) % k', by
          have := Nat.mod_lt (u.val - k' + (k' - l.val)) hk'_pos; omega⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun l _ ↦ by
          rw [SimpleGraph.mem_neighborFinset]
          have hlt := Nat.mod_lt (u.val - k' + (k' - l.val)) hk'_pos
          refine Or.inr ⟨hlt, l.val, l.isLt, ?_⟩
          have hmod : ((u.val - k' + (k' - l.val)) % k' + l.val) % k' = u.val - k' := by
            calc
              ((u.val - k' + (k' - l.val)) % k' + l.val) % k'
                  = (u.val - k' + (k' - l.val) + l.val) % k' := by rw [Nat.mod_add_mod]
              _ = (u.val - k' + k') % k' := by congr 1; omega
              _ = (u.val - k') % k' := Nat.add_mod_right (u.val - k') k'
              _ = u.val - k' := Nat.mod_eq_of_lt hu_sub_lt
          dsimp only
          rw [← hk'_def]
          omega)
        (fun v hv ↦ by
          have hmem : (bipartiteRegularGraph k b).Adj u v :=
            (SimpleGraph.mem_neighborFinset _ _ _).mp hv
          rcases hmem with ⟨hult, _, _, _⟩ | ⟨hvlt, l, hlb, hueq⟩
          · rw [← hk'_def] at hult; omega
          · rw [← hk'_def] at hvlt hueq
            ext
            dsimp only
            have h1 : u.val - k' = (v.val + l) % k' := by omega
            have hl : (u.val - k' + (k' - v.val)) % k' = l := by
              rw [h1]
              calc
                ((v.val + l) % k' + (k' - v.val)) % k'
                    = (v.val + l + (k' - v.val)) % k' := by rw [Nat.mod_add_mod]
                _ = (k' + l) % k' := by congr 1; omega
                _ = l % k' := Nat.add_mod_left k' l
                _ = l := Nat.mod_eq_of_lt (by omega)
            rw [hl]
            have hmod : ((u.val - k' + (k' - l)) % k' + l) % k' = (v.val + l) % k' := by
              rw [← h1]
              calc
                ((u.val - k' + (k' - l)) % k' + l) % k'
                    = (u.val - k' + (k' - l) + l) % k' := by rw [Nat.mod_add_mod]
                _ = (u.val - k' + k') % k' := by congr 1; omega
                _ = (u.val - k') % k' := Nat.add_mod_right (u.val - k') k'
                _ = u.val - k' := Nat.mod_eq_of_lt hu_sub_lt
            exact mod_eq_cancel_right (Nat.mod_lt _ hk'_pos) hvlt hmod)
        (fun l _ ↦ by
          ext
          dsimp only
          set x := (u.val - k' + (k' - l.val)) % k'
          have hlt : x < k' := Nat.mod_lt _ hk'_pos
          have hmod : (x + l.val) % k' = u.val - k' := by
            calc
              (x + l.val) % k'
                  = (u.val - k' + (k' - l.val) + l.val) % k' := by rw [Nat.mod_add_mod]
              _ = (u.val - k' + k') % k' := by congr 1; omega
              _ = (u.val - k') % k' := Nat.add_mod_right (u.val - k') k'
              _ = u.val - k' := Nat.mod_eq_of_lt hu_sub_lt
          rw [← hmod]
          calc
            ((x + l.val) % k' + (k' - x)) % k'
                = (x + l.val + (k' - x)) % k' := by rw [Nat.mod_add_mod]
            _ = (k' + l.val) % k' := by congr 1; omega
            _ = l.val % k' := Nat.add_mod_left k' l.val
            _ = l.val := Nat.mod_eq_of_lt (by omega))
    simpa using hcard

/-- **Lemma 3.2:** For `b, k, n` with `2 ∣ k`, `k * b = 2 * n`, and
`b ≤ k / 2`, the graph `bipartiteRegularGraph k b` is a `b`-regular bipartite simple graph of
order `k` and size `n`. -/
theorem lemma_graph {b k n : ℕ} (hk_even : 2 ∣ k) (hkb : k * b = 2 * n) (hb_le : b ≤ k / 2) :
    let G := bipartiteRegularGraph k b
    Fintype.card (Fin k) = k ∧ G.IsBipartite ∧ G.IsRegularOfDegree b ∧ #G.edgeFinset = n := by
  have hreg := isRegularOfDegree_bipartiteRegularGraph hk_even hb_le
  refine ⟨Fintype.card_fin k, isBipartite_bipartiteRegularGraph k b, hreg, ?_⟩
  have hshake := (bipartiteRegularGraph k b).sum_degrees_eq_twice_card_edges
  have hsum : ∑ v : Fin k, (bipartiteRegularGraph k b).degree v = k * b := by
    calc
      ∑ v : Fin k, (bipartiteRegularGraph k b).degree v = ∑ _v : Fin k, b :=
        Finset.sum_congr rfl fun v _ ↦ hreg v
      _ = k * b := by simp
  omega

/-! ### Robust balanced partition systems and Lemma 3.3 (`lem:partitions`) -/

/-- A robust balanced `(k, b)`-partition system of a finite agent set `V` satisfying properties
(i)–(iv) of Lemma 3.3. The `p`-th partition splits `V` into candidate
set `cand p` (`S_2^p`) and voter set `voters p = univ \ cand p` (`S_1^p`). -/
@[ext]
structure PartitionSystem (V : Type*) [Fintype V] (k b : ℕ) where
  /-- The candidate set `S_2^p` for partition `p ∈ Fin k`. -/
  cand : Fin k → Finset V
  /-- Property (i): every candidate set has cardinality `b`. -/
  card_cand : ∀ p : Fin k, (cand p).card = b
  /-- Property (ii): any two distinct candidate sets intersect in at most one agent. -/
  card_inter_le_one : ∀ p q : Fin k, p ≠ q →
    let _ := Classical.decEq V
    (cand p ∩ cand q).card ≤ 1
  /-- Property (iii): every agent appears in exactly two candidate sets. -/
  card_containing : ∀ v : V,
    let _ := Classical.decEq V
    (Finset.univ.filter fun p : Fin k ↦ v ∈ cand p).card = 2
  /-- Property (iv): every subset `U ⊆ V` can be partitioned into `b` subsets such that no two
  distinct agents in the same subset appear together in any candidate set. -/
  exists_independent_partition : ∀ U : Finset V,
    ∃ f : Fin b → Finset V,
      (Pairwise fun t₁ t₂ ↦ Disjoint (f t₁) (f t₂)) ∧
      (let _ := Classical.decEq V; Finset.univ.biUnion f = U) ∧
      ∀ t : Fin b, ∀ u ∈ f t, ∀ v ∈ f t, u ≠ v → ∀ p : Fin k, u ∈ cand p → v ∉ cand p

namespace PartitionSystem

/-- The voter set `S_1^p = V \ S_2^p` of partition `p`. -/
def voters {V : Type*} [Fintype V] [DecidableEq V] {k b : ℕ}
    (S : PartitionSystem V k b) (p : Fin k) : Finset V :=
  Finset.univ \ S.cand p

/-- `S_1^p` and `S_2^p` are disjoint. -/
theorem disjoint_voters_cand {V : Type*} [Fintype V] [DecidableEq V] {k b : ℕ}
    (S : PartitionSystem V k b) (p : Fin k) : Disjoint (S.voters p) (S.cand p) :=
  Finset.sdiff_disjoint

/-- `S_1^p ∪ S_2^p = V`. -/
theorem voters_union_cand {V : Type*} [Fintype V] [DecidableEq V] {k b : ℕ}
    (S : PartitionSystem V k b) (p : Fin k) : S.voters p ∪ S.cand p = Finset.univ := by
  unfold voters
  exact Finset.sdiff_union_of_subset (Finset.subset_univ _)

/-- Membership in `S_1^p` is non-membership in `S_2^p`. -/
@[simp]
theorem mem_voters_iff {V : Type*} [Fintype V] [DecidableEq V] {k b : ℕ}
    (S : PartitionSystem V k b) (p : Fin k) (v : V) :
    v ∈ S.voters p ↔ v ∉ S.cand p := by
  simp [voters]

/-- From property (ii), two agents appearing together in two distinct candidate sets must be
equal. -/
theorem eq_of_mem_cand_of_mem_cand {V : Type*} [Fintype V] {k b : ℕ}
    (S : PartitionSystem V k b) {p q : Fin k} (hpq : p ≠ q) {u v : V}
    (hup : u ∈ S.cand p) (huq : u ∈ S.cand q) (hvp : v ∈ S.cand p) (hvq : v ∈ S.cand q) :
    u = v := by
  classical
  have hle := S.card_inter_le_one p q hpq
  rw [Finset.card_le_one] at hle
  exact hle u (Finset.mem_inter.mpr ⟨hup, huq⟩) v (Finset.mem_inter.mpr ⟨hvp, hvq⟩)

/-- The `2`-element set of partition indices `p ∈ Fin k` whose candidate set contains `v`. -/
noncomputable def containing {V : Type*} [Fintype V] {k b : ℕ}
    (S : PartitionSystem V k b) (v : V) : Finset (Fin k) :=
  let _ := Classical.decEq V
  Finset.univ.filter fun p : Fin k ↦ v ∈ S.cand p

/-- Membership in `S.containing v`. -/
@[simp]
theorem mem_containing_iff {V : Type*} [Fintype V] {k b : ℕ}
    (S : PartitionSystem V k b) (v : V) (p : Fin k) :
    p ∈ S.containing v ↔ v ∈ S.cand p := by
  classical
  simp [containing]

/-- `S.containing v` is nonempty (it has cardinality `2`). -/
theorem containing_nonempty {V : Type*} [Fintype V] {k b : ℕ}
    (S : PartitionSystem V k b) (v : V) : (S.containing v).Nonempty :=
  Finset.card_pos.mp (by rw [containing, S.card_containing v]; omega)

/-- The smaller index `l(v) ∈ Fin k` of the two candidate sets containing `v`. -/
noncomputable def leftIdx {V : Type*} [Fintype V] {k b : ℕ}
    (S : PartitionSystem V k b) (v : V) : Fin k :=
  (S.containing v).min' (S.containing_nonempty v)

/-- The larger index `r(v) ∈ Fin k` of the two candidate sets containing `v`. -/
noncomputable def rightIdx {V : Type*} [Fintype V] {k b : ℕ}
    (S : PartitionSystem V k b) (v : V) : Fin k :=
  (S.containing v).max' (S.containing_nonempty v)

/-- `v` belongs to `S_2^{l(v)}`. -/
theorem mem_cand_leftIdx {V : Type*} [Fintype V] {k b : ℕ}
    (S : PartitionSystem V k b) (v : V) : v ∈ S.cand (S.leftIdx v) :=
  (S.mem_containing_iff v _).mp (Finset.min'_mem _ _)

/-- `v` belongs to `S_2^{r(v)}`. -/
theorem mem_cand_rightIdx {V : Type*} [Fintype V] {k b : ℕ}
    (S : PartitionSystem V k b) (v : V) : v ∈ S.cand (S.rightIdx v) :=
  (S.mem_containing_iff v _).mp (Finset.max'_mem _ _)

/-- Strictly ordered indices: `l(v) < r(v)`. -/
theorem leftIdx_lt_rightIdx {V : Type*} [Fintype V] {k b : ℕ}
    (S : PartitionSystem V k b) (v : V) : S.leftIdx v < S.rightIdx v := by
  have hle : S.leftIdx v ≤ S.rightIdx v :=
    Finset.min'_le _ _ (Finset.max'_mem _ _)
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hcard : (S.containing v).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro p hp q hq
    have hp1 : S.leftIdx v ≤ p := Finset.min'_le _ _ hp
    have hp2 : p ≤ S.rightIdx v := Finset.le_max' _ _ hp
    have hq1 : S.leftIdx v ≤ q := Finset.min'_le _ _ hq
    have hq2 : q ≤ S.rightIdx v := Finset.le_max' _ _ hq
    exact le_antisymm (hp2.trans (heq ▸ hq1)) (hq2.trans (heq ▸ hp1))
  have htwo : (S.containing v).card = 2 := S.card_containing v
  omega

/-- `l(v) ≠ r(v)`. -/
theorem leftIdx_ne_rightIdx {V : Type*} [Fintype V] {k b : ℕ}
    (S : PartitionSystem V k b) (v : V) : S.leftIdx v ≠ S.rightIdx v :=
  ne_of_lt (S.leftIdx_lt_rightIdx v)

/-- Exact characterization of the two partitions containing `v`:
`v ∈ S_2^p ↔ p = l(v) ∨ p = r(v)`. -/
theorem mem_cand_iff_eq_leftIdx_or_rightIdx {V : Type*} [Fintype V] {k b : ℕ}
    (S : PartitionSystem V k b) (v : V) (p : Fin k) :
    v ∈ S.cand p ↔ p = S.leftIdx v ∨ p = S.rightIdx v := by
  have hsub : {S.leftIdx v, S.rightIdx v} ⊆ S.containing v := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq'
    · exact Finset.min'_mem _ _
    · rw [Finset.mem_singleton.mp hq']
      exact Finset.max'_mem _ _
  have heq : {S.leftIdx v, S.rightIdx v} = S.containing v :=
    Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_pair (S.leftIdx_ne_rightIdx v), containing, S.card_containing v])
  rw [← S.mem_containing_iff, ← heq, Finset.mem_insert, Finset.mem_singleton]

/-- If `v ∈ S_2^p`, then `l(v) ≤ p`. -/
theorem leftIdx_le_of_mem_cand {V : Type*} [Fintype V] {k b : ℕ}
    (S : PartitionSystem V k b) {v : V} {p : Fin k} (h : v ∈ S.cand p) :
    S.leftIdx v ≤ p :=
  Finset.min'_le _ _ ((S.mem_containing_iff v p).mpr h)

/-- The intersection of the two candidate sets containing `v` is `{v}`. -/
theorem cand_inter_leftIdx_rightIdx {V : Type*} [Fintype V] [DecidableEq V] {k b : ℕ}
    (S : PartitionSystem V k b) (v : V) :
    S.cand (S.leftIdx v) ∩ S.cand (S.rightIdx v) = {v} := by
  ext u
  simp only [Finset.mem_inter, Finset.mem_singleton]
  constructor
  · rintro ⟨hul, hur⟩
    exact S.eq_of_mem_cand_of_mem_cand (S.leftIdx_ne_rightIdx v) hul hur
      (S.mem_cand_leftIdx v) (S.mem_cand_rightIdx v)
  · rintro rfl
    exact ⟨S.mem_cand_leftIdx u, S.mem_cand_rightIdx u⟩

/-- The union of the two voter sets corresponding to `v`'s two candidacies is `V \ {v}`. -/
theorem voters_union_leftIdx_rightIdx {V : Type*} [Fintype V] [DecidableEq V] {k b : ℕ}
    (S : PartitionSystem V k b) (v : V) :
    S.voters (S.leftIdx v) ∪ S.voters (S.rightIdx v) = Finset.univ.erase v := by
  ext u
  simp only [Finset.mem_union, mem_voters_iff, Finset.mem_erase, Finset.mem_univ, and_true]
  constructor
  · intro h huv
    rw [huv] at h
    rcases h with hl | hr
    · exact hl (S.mem_cand_leftIdx v)
    · exact hr (S.mem_cand_rightIdx v)
  · intro hne
    by_contra h
    push Not at h
    exact hne (S.eq_of_mem_cand_of_mem_cand (S.leftIdx_ne_rightIdx v) h.1 h.2
      (S.mem_cand_leftIdx v) (S.mem_cand_rightIdx v))

/-- Transport a `PartitionSystem` along an equivalence `e : V ≃ W` of agent sets. -/
def mapEquiv {V W : Type*} [Fintype V] [Fintype W] {k b : ℕ}
    (S : PartitionSystem V k b) (e : V ≃ W) : PartitionSystem W k b where
  cand p := (S.cand p).map e.toEmbedding
  card_cand p := by rw [Finset.card_map, S.card_cand p]
  card_inter_le_one p q hpq := by
    classical
    have hinter :
        (S.cand p).map e.toEmbedding ∩ (S.cand q).map e.toEmbedding =
          (S.cand p ∩ S.cand q).map e.toEmbedding := by
      ext w
      simp only [Finset.mem_inter, Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨⟨v₁, hv₁, rfl⟩, ⟨v₂, hv₂, heq⟩⟩
        have h12 : v₂ = v₁ := e.injective heq
        exact ⟨v₁, ⟨hv₁, h12 ▸ hv₂⟩, rfl⟩
      · rintro ⟨v, ⟨hv₁, hv₂⟩, rfl⟩
        exact ⟨⟨v, hv₁, rfl⟩, ⟨v, hv₂, rfl⟩⟩
    dsimp only
    have hle : ((S.cand p).map e.toEmbedding ∩ (S.cand q).map e.toEmbedding).card ≤ 1 := by
      rw [hinter, Finset.card_map]
      convert S.card_inter_le_one p q hpq
    convert hle
  card_containing w := by
    classical
    dsimp only
    have hfilt :
        (Finset.univ.filter fun p : Fin k ↦ w ∈ (S.cand p).map e.toEmbedding) =
        (Finset.univ.filter fun p : Fin k ↦ e.symm w ∈ S.cand p) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Equiv.toEmbedding_apply]
      exact ⟨fun ⟨v, hv, hvw⟩ ↦ by simpa [← hvw] using hv,
        fun h ↦ ⟨e.symm w, h, e.apply_symm_apply w⟩⟩
    have hcard :
        (Finset.univ.filter fun p : Fin k ↦ w ∈ (S.cand p).map e.toEmbedding).card = 2 := by
      rw [hfilt]
      convert S.card_containing (e.symm w)
    convert hcard
  exists_independent_partition U := by
    classical
    let U' : Finset V := U.map e.symm.toEmbedding
    obtain ⟨f, hdisj, hunion, hindep⟩ := S.exists_independent_partition U'
    refine ⟨fun t ↦ (f t).map e.toEmbedding, ?_, ?_, ?_⟩
    · intro t₁ t₂ hne
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      rcases Finset.mem_map.mp hw₁ with ⟨v₁, hv₁, rfl⟩
      rcases Finset.mem_map.mp hw₂ with ⟨v₂, hv₂, heq⟩
      have h12 : v₂ = v₁ := e.injective heq
      exact Finset.disjoint_left.mp (hdisj hne) hv₁ (h12 ▸ hv₂)
    · ext w
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map,
        Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨t, v, hv, rfl⟩
        have hvU' : v ∈ U' := by
          rw [← hunion]
          exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, hv⟩
        rcases Finset.mem_map.mp hvU' with ⟨w', hw'U, heq⟩
        have : w' = e v := by simpa using congrArg e heq
        exact this ▸ hw'U
      · intro hwU
        have hmem : e.symm w ∈ Finset.univ.biUnion f := by
          rw [hunion]
          exact Finset.mem_map.mpr ⟨w, hwU, rfl⟩
        rcases Finset.mem_biUnion.mp hmem with ⟨t, -, ht⟩
        exact ⟨t, e.symm w, ht, e.apply_symm_apply w⟩
    · intro t u hu v hv huv p hup hvp
      rcases Finset.mem_map.mp hu with ⟨u', hu', rfl⟩
      rcases Finset.mem_map.mp hv with ⟨v', hv', rfl⟩
      rcases Finset.mem_map.mp hup with ⟨u'', hu'', hu_eq⟩
      rcases Finset.mem_map.mp hvp with ⟨v'', hv'', hv_eq⟩
      have hu_eq' : u'' = u' := e.injective hu_eq
      have hv_eq' : v'' = v' := e.injective hv_eq
      exact hindep t u' hu' v' hv' (fun h ↦ huv (congrArg e h)) p (hu_eq' ▸ hu'') (hv_eq' ▸ hv'')

end PartitionSystem

/-- **Lemma 3.3:** For `n, k, b` with `2 ∣ k`, `k * b = 2 * n`, and
`b ≤ k / 2`, any `n`-element agent set `V` admits a robust balanced `(k, b)`-partition system
`S : PartitionSystem V k b` (constructed via `bipartiteRegularGraph`, hypergraph duality, and
Kőnig's line-coloring theorem). -/
theorem lemma_partitions {n k b : ℕ} (hk_even : 2 ∣ k) (hkb : k * b = 2 * n)
    (hb_le : b ≤ k / 2) {V : Type*} [Fintype V] (hV : Fintype.card V = n) :
    Nonempty (PartitionSystem V k b) := by
  classical
  let G := bipartiteRegularGraph k b
  obtain ⟨_, hbip, hreg, hedge_card⟩ := lemma_graph hk_even hkb hb_le
  -- Apply Kőnig's line-coloring theorem from TauCeti
  have hmax : G.maxDegree ≤ b := by
    cases isEmpty_or_nonempty (Fin k) with
    | inl => simp
    | inr =>
      obtain ⟨x, hx⟩ := G.exists_maximal_degree_vertex
      rw [hx, hreg x]
  have hcol : G.EdgeColorable b :=
    (SimpleGraph.IsBipartite.edgeColorable_iff_maxDegree_le hbip).mpr hmax
  obtain ⟨c⟩ := hcol
  -- Identify V with the edge set of G
  have hcard_eq : Fintype.card V = Fintype.card G.edgeSet := by
    rw [hV, G.card_edgeSet, hedge_card]
  let eEquiv : V ≃ G.edgeSet := Fintype.equivOfCardEq hcard_eq
  -- Verify duality via Lemma 3.1 on G.toMultiHypergraph
  have hdual_props : G.toMultiHypergraph.dual.IsRegular 2 ∧ IsLinear G.toMultiHypergraph.dual :=
    (lemma_simple_dual G.toMultiHypergraph.dual).mpr (by
      rw [MultiHypergraph.dual_dual]
      exact isSimpleHypergraph_toMultiHypergraph G)
  refine ⟨{
    cand := fun p ↦ Finset.univ.filter fun v : V ↦ p ∈ (eEquiv v : Sym2 (Fin k))
    card_cand := fun p ↦ by
      have hbij :
          (Finset.univ.filter fun v : V ↦ p ∈ (eEquiv v : Sym2 (Fin k))).card =
            (G.incidenceFinset p).card := by
        refine Finset.card_bij (fun v _ ↦ (eEquiv v : Sym2 (Fin k))) ?_ ?_ ?_
        · intro v hv
          have hp : p ∈ (eEquiv v : Sym2 (Fin k)) := (Finset.mem_filter.mp hv).2
          exact G.mem_incidenceFinset.mpr ⟨(eEquiv v).2, hp⟩
        · intro v₁ _ v₂ _ heq
          exact eEquiv.injective (Subtype.ext heq)
        · intro e he
          rcases G.mem_incidenceFinset.mp he with ⟨heE, hpe⟩
          refine ⟨eEquiv.symm ⟨e, heE⟩, ?_, ?_⟩
          · rw [Finset.mem_filter]
            exact ⟨Finset.mem_univ _, by simpa using hpe⟩
          · simp
      rw [hbij, G.card_incidenceFinset_eq_degree, hreg p]
    card_inter_le_one := fun p q hpq ↦ by
      rw [Finset.card_le_one]
      intro u hu v hv
      rcases Finset.mem_inter.mp hu with ⟨hup, huq⟩
      rcases Finset.mem_inter.mp hv with ⟨hvp, hvq⟩
      have hup' : p ∈ (eEquiv u : Sym2 (Fin k)) := (Finset.mem_filter.mp hup).2
      have huq' : q ∈ (eEquiv u : Sym2 (Fin k)) := (Finset.mem_filter.mp huq).2
      have hvp' : p ∈ (eEquiv v : Sym2 (Fin k)) := (Finset.mem_filter.mp hvp).2
      have hvq' : q ∈ (eEquiv v : Sym2 (Fin k)) := (Finset.mem_filter.mp hvq).2
      have hlin := (isLinear_iff_unique_common_vert G.toMultiHypergraph.dual).mp hdual_props.2
      have hpE : p ∈ G.toMultiHypergraph.dual.edges := Finset.mem_univ p
      have hqE : q ∈ G.toMultiHypergraph.dual.edges := Finset.mem_univ q
      have hmem_inc : ∀ (x : V) (r : Fin k), r ∈ (eEquiv x : Sym2 (Fin k)) →
          (eEquiv x : Sym2 (Fin k)) ∈ G.toMultiHypergraph.dual.inc r := fun x r hrx ↦ by
        rw [MultiHypergraph.dual_inc, MultiHypergraph.mem_incEdges_iff,
          SimpleGraph.toMultiHypergraph_edges]
        have hxE : (eEquiv x : Sym2 (Fin k)) ∈ G.edgeFinset := G.mem_edgeFinset.mpr (eEquiv x).2
        refine ⟨hxE, ?_⟩
        rw [SimpleGraph.toMultiHypergraph_inc_of_mem G hxE, Sym2.mem_toFinset]
        exact hrx
      have heq_sym : (eEquiv u : Sym2 (Fin k)) = (eEquiv v : Sym2 (Fin k)) :=
        hlin p hpE q hqE hpq _ (hmem_inc u p hup') _ (hmem_inc v p hvp')
          (hmem_inc u q huq') (hmem_inc v q hvq')
      exact eEquiv.injective (Subtype.ext heq_sym)
    card_containing := fun v ↦ by
      dsimp only
      have hfilt :
          (Finset.univ.filter fun p : Fin k ↦
              v ∈ Finset.univ.filter fun w : V ↦ p ∈ (eEquiv w : Sym2 (Fin k))) =
            (eEquiv v : Sym2 (Fin k)).toFinset := by
        ext p
        simp [Sym2.mem_toFinset]
      have hcard :
          (Finset.univ.filter fun p : Fin k ↦
              v ∈ Finset.univ.filter fun w : V ↦ p ∈ (eEquiv w : Sym2 (Fin k))).card = 2 := by
        rw [hfilt]
        exact Sym2.card_toFinset_of_not_isDiag _ (G.not_isDiag_of_mem_edgeSet (eEquiv v).2)
      convert hcard
    exists_independent_partition := fun U ↦ by
      refine ⟨fun t ↦ U.filter fun v ↦ c (eEquiv v) = t, ?_, ?_, ?_⟩
      · intro t₁ t₂ hne
        rw [Finset.disjoint_left]
        intro v hv₁ hv₂
        exact hne ((Finset.mem_filter.mp hv₁).2.symm.trans (Finset.mem_filter.mp hv₂).2)
      · ext v
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
        exact ⟨fun ⟨_, hv, _⟩ ↦ hv, fun hv ↦ ⟨c (eEquiv v), hv, rfl⟩⟩
      · intro t u hu v hv huv p hup hvp
        have hcu : c (eEquiv u) = t := (Finset.mem_filter.mp hu).2
        have hcv : c (eEquiv v) = t := (Finset.mem_filter.mp hv).2
        have hpu : p ∈ (eEquiv u : Sym2 (Fin k)) := (Finset.mem_filter.mp hup).2
        have hpv : p ∈ (eEquiv v : Sym2 (Fin k)) := (Finset.mem_filter.mp hvp).2
        have hne_e : eEquiv u ≠ eEquiv v := fun h ↦ huv (eEquiv.injective h)
        exact SimpleGraph.EdgeColoring.ne_of_mem c hne_e hpu hpv (hcu.trans hcv.symm)
  }⟩

/-- Helper permutation of `Fin n` mapping any `b`-element finset `A` onto `{j : Fin n | j < b}`. -/
private theorem exists_perm_finset_to_iio {n b : ℕ} (A : Finset (Fin n)) (hA : A.card = b)
    (hbn : b ≤ n) :
    ∃ σ : Equiv.Perm (Fin n),
      A.map σ.toEmbedding = Finset.univ.filter fun j : Fin n ↦ j.val < b := by
  classical
  let B : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.val < b
  have hB : B.card = b := by
    have hbij : B.card = (Finset.univ : Finset (Fin b)).card := by
      refine Finset.card_bij (fun j hj ↦ (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin b))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun j₁ _ j₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun i _ ↦ ⟨⟨i.val, lt_of_lt_of_le i.isLt hbn⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩)
    simpa using hbij
  have hA_card : Fintype.card {x : Fin n // x ∈ A} = Fintype.card {x : Fin n // x ∈ B} := by
    rw [Fintype.card_coe, Fintype.card_coe, hA, hB]
  have hAc_card : Fintype.card {x : Fin n // x ∉ A} = Fintype.card {x : Fin n // x ∉ B} := by
    have h1 : Fintype.card {x : Fin n // x ∉ A} = (Aᶜ : Finset (Fin n)).card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun x ↦ by simp)
    have h2 : Fintype.card {x : Fin n // x ∉ B} = (Bᶜ : Finset (Fin n)).card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun x ↦ by simp)
    rw [h1, h2, Finset.card_compl, Finset.card_compl, Fintype.card_fin, hA, hB]
  let e₁ : {x : Fin n // x ∈ A} ≃ {x : Fin n // x ∈ B} := Fintype.equivOfCardEq hA_card
  let e₂ : {x : Fin n // x ∉ A} ≃ {x : Fin n // x ∉ B} := Fintype.equivOfCardEq hAc_card
  let σ : Equiv.Perm (Fin n) :=
    (Equiv.sumCompl (· ∈ A)).symm.trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ B)))
  refine ⟨σ, ?_⟩
  ext y
  simp only [Finset.mem_map, Equiv.toEmbedding_apply, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, hxA, rfl⟩
    have hσx : σ x = (e₁ ⟨x, hxA⟩).1 := by
      simp [σ, Equiv.sumCompl_symm_apply_of_pos hxA]
    rw [hσx]
    exact (Finset.mem_filter.mp (e₁ ⟨x, hxA⟩).2).2
  · intro hy
    have hyB : y ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
    refine ⟨σ.symm y, ?_, Equiv.apply_symm_apply σ y⟩
    have hσy : σ.symm y = (e₁.symm ⟨y, hyB⟩).1 := by
      simp [σ, Equiv.sumCompl_symm_apply_of_pos hyB]
    rw [hσy]
    exact (e₁.symm ⟨y, hyB⟩).2

/-- Existence of a normalized partition system `\mathcal{S}(n, k)` on `Fin n` satisfying the
technical assumption `S_2^0 = {j : Fin n | j < b}` (Section 3, after Lemma 3.3). -/
theorem exists_normalized_partitionSystem {n k b : ℕ} (hk_pos : 0 < k)
    (hk_even : 2 ∣ k) (hkb : k * b = 2 * n) (hb_le : b ≤ k / 2) :
    ∃ S : PartitionSystem (Fin n) k b,
      S.cand ⟨0, hk_pos⟩ = Finset.univ.filter fun j : Fin n ↦ j.val < b := by
  obtain ⟨S⟩ := lemma_partitions hk_even hkb hb_le (Fintype.card_fin n)
  have hbn : b ≤ n := by
    have hk2 : 2 ≤ k := by omega
    have hmul : 2 * b ≤ k * b := Nat.mul_le_mul_right b hk2
    omega
  obtain ⟨σ, hσ⟩ := exists_perm_finset_to_iio (S.cand ⟨0, hk_pos⟩) (S.card_cand ⟨0, hk_pos⟩) hbn
  exact ⟨S.mapEquiv σ, hσ⟩

/-- The fixed canonical normalized partition system `\mathcal{S}(n, k)` on `Fin n` with
`S_2^0 = {j : Fin n | j < b}` used by `Select_k` and `Assign_k`. -/
noncomputable def canonicalPartitionSystem {n k b : ℕ} (hk_pos : 0 < k)
    (hk_even : 2 ∣ k) (hkb : k * b = 2 * n) (hb_le : b ≤ k / 2) :
    PartitionSystem (Fin n) k b :=
  (exists_normalized_partitionSystem hk_pos hk_even hkb hb_le).choose

/-- The first candidate set of `canonicalPartitionSystem` consists of the `b` smallest agents
`{j : Fin n | j < b}` (matching `S_2^1 = [b]` in Section 3). -/
theorem canonicalPartitionSystem_cand_zero {n k b : ℕ} (hk_pos : 0 < k)
    (hk_even : 2 ∣ k) (hkb : k * b = 2 * n) (hb_le : b ≤ k / 2) :
    (canonicalPartitionSystem hk_pos hk_even hkb hb_le).cand ⟨0, hk_pos⟩ =
      Finset.univ.filter fun j : Fin n ↦ j.val < b :=
  (exists_normalized_partitionSystem hk_pos hk_even hkb hb_le).choose_spec

end Papers.arxiv_2310_14991
