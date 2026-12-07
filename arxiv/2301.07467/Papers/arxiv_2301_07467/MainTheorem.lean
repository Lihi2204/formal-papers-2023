module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Jun Gao, Hong Liu, "Many
   Hamiltonian subsets in large graphs with given density", arXiv:2301.07467
   (arXiv:2301.07467v1), https://arxiv.org/abs/2301.07467,
   DOI: https://doi.org/10.1017/s0963548323000317. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Papers.arxiv_2301_07467.ExpanderWheelAndHeavyVertex
public import Papers.arxiv_2301_07467.SpectralAndConcluding

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Proof of the Main Crux Lower Bound on Hamiltonian Subsets (`arXiv:2301.07467v1`)

This module formalizes under standard Lean axioms the main theorem (`\label{main:1}`, Section 1 and
Section 4) of Stijn Cambie, Jun Gao, and Hong Liu, *Many Hamiltonian subsets in large graphs with
given density* (`arXiv:2301.07467v1`), together with intended-domain joint non-vacuity benchmarks:

1. **Strategy 1 — Greedy heavy-vertex extraction in induced complements (`strategy1_dichotomy`)**:
   iteratively extracts heavy vertices from `G.induce Sᶜ` while `#E(G - S) ≥ (1 / 4) * #E(G)`,
   accumulating pairwise-disjoint families of Hamiltonian subsets of `G` until either at least
   `(n / B) * 2 ^ (β * t / (log t) ^ 16)` Hamiltonian subsets are found or a vertex set `S₁` with
   `#S₁ < n / B` and `#E(G - S₁) < (1 / 4) * #E(G)` is reached.
2. **Strategy 2 — Greedy heavy-vertex extraction in bipartite cuts (`strategy2_dichotomy`)**:
   restarts heavy-vertex extraction in `bipartiteSubgraph G S` from `S₁` while
   `#E(G[S, V \ S]) ≥ (1 / 4) * #E(G)`, using the bipartite half-intersection invariant
   `2 * #(A ∩ S) = #A` to guarantee zero double-counting across steps, until either the target bound
   is achieved or a set `S₂ ⊇ S₁` with `#S₂ < 2 * (n / B)`, `#E(G - S₂) < (1 / 4) * #E(G)`, and
   `#E(G[S₂, V \ S₂]) < (1 / 4) * #E(G)` is reached.
3. **Strategy 3 — Dense induced subgraph induction**
   (`exists_constants_hamiltonianSubsetCount_crux_bound`):
   when both Strategies 1 and 2 terminate early, `G[S₂]` retains more than half the edges of `G` on
   `#S₂ = n / b < n` vertices (`b > B / 2`), boosting its average degree by `γ > b / 2` and its
   `(1 / 5)`-crux order to `b' * t` (`b' > (2 / 5) * b > B / 5`), closing the strong induction on
   `|V|`.
4. **Intended-domain joint non-vacuity benchmarks**:
   explicit non-complete cocktail-party graphs (`SimpleGraph.cocktailPartyGraph`) and disconnected
   sums of cliques (`⊤ ⊕g ⊤`) witnessing joint satisfiability of
   `exists_wheel_in_sublinearExpander`, `exists_vertex_many_hamiltonianSubsets`, and
   `exists_constants_hamiltonianSubsetCount_crux_bound`.

## Main declarations

- `Papers.«arxiv-2301.07467».exists_constants_hamiltonianSubsetCount_crux_bound`
- `Papers.«arxiv-2301.07467».exists_noncomplete_sublinearExpander_wheel_benchmark`
- `Papers.«arxiv-2301.07467».exists_noncomplete_graph_satisfying_main_theorem`
- `Papers.«arxiv-2301.07467».exists_disconnected_graph_satisfying_main_theorem`

## Source correspondence

- Section 1 & Section 4 (`main.tex`, `arXiv:2301.07467v1`, lines 107–110, 646–753, `\label{main:1}`,
  `\label{sec:mainthr}`): `exists_constants_hamiltonianSubsetCount_crux_bound`.
-/

public section

open Finset Function SimpleGraph
open scoped BigOperators

namespace Papers.arxiv_2301_07467

universe u

/-! ### 1. Strategy 1: Iterative Extraction in `G - S` -/

section StrategyOne

private lemma card_edgeFinset_induce_compl_anti {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S₁ S₂ : Finset V} (hsub : S₁ ⊆ S₂) :
    #(G.induce ((S₂ᶜ : Finset V) : Set V)).edgeFinset ≤
      #(G.induce ((S₁ᶜ : Finset V) : Set V)).edgeFinset := by
  have hc : (S₂ᶜ : Finset V) ⊆ S₁ᶜ := Finset.compl_subset_compl.mpr hsub
  let ι : ((S₂ᶜ : Finset V) : Set V) → ((S₁ᶜ : Finset V) : Set V) :=
    fun x ↦ ⟨x.1, hc x.2⟩
  have hι_inj : Injective ι := fun _ _ h ↦ Subtype.ext (congrArg (·.1) h)
  refine Finset.card_le_card_of_injOn (Sym2.map ι)
    (fun e he ↦ ?_) (fun _ _ _ _ h ↦ Sym2.map.injective hι_inj h)
  induction e using Sym2.ind with
  | h a b =>
    have hab : G.Adj a.1 b.1 := (G.induce ((S₂ᶜ : Finset V) : Set V)).mem_edgeFinset.mp he
    exact (G.induce ((S₁ᶜ : Finset V) : Set V)).mem_edgeFinset.mpr hab

private lemma strategy1_dichotomy {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {N₀ : ℕ} {B d₀ : ℝ}
    (hd₀_ge : 100 ≤ d₀)
    (hN₀_wheel : ∀ {W : Type u} [Fintype W] (H : SimpleGraph W),
      N₀ ≤ Fintype.card W → IsSublinearExpander H (1 / (300 * Real.log 3)) 15 →
      ∃ (l : ℕ) (_ : Wheel H l),
        ((1 / (300 * Real.log 3) : ℝ) / 20) ^ 16 *
          (2 * (Fintype.card W : ℝ) / (Real.log (Fintype.card W : ℝ)) ^ 16) ≤ (l : ℝ))
    (hN₀_d₀ : (N₀ : ℝ) ≤ (1 / 5) * d₀)
    (hexp_d₀ : Real.exp 32 ≤ (1 / 5) * d₀)
    (hone_d₀ : ∀ t : ℝ, (1 / 5) * d₀ ≤ t →
      1 ≤ (6000 * Real.log 3) ^ (-(16 : ℝ)) * t / (Real.log t) ^ 16)
    (hdG : d₀ ≤ G.averageDegree) :
    let n : ℝ := Fintype.card V
    let t : ℝ := cruxOrder G (1 / 5)
    let β : ℝ := (6000 * Real.log 3) ^ (-(16 : ℝ))
    ((1 / B) * n * (2 : ℝ) ^ (β * t / (Real.log t) ^ 16) ≤ (hamiltonianSubsetCount G : ℝ)) ∨
    (∃ S₁ : Finset V, (#S₁ : ℝ) < n / B ∧
      (#(G.induce ((S₁ᶜ : Finset V) : Set V)).edgeFinset : ℝ) <
        (1 / 4) * (#G.edgeFinset : ℝ)) := by
  classical
  intro n t β
  let M : ℝ := (2 : ℝ) ^ (β * t / (Real.log t) ^ 16)
  have hind : ∀ k : ℕ,
      (∃ S₁ : Finset V, #S₁ < k ∧
        (#(G.induce ((S₁ᶜ : Finset V) : Set V)).edgeFinset : ℝ) <
          (1 / 4) * (#G.edgeFinset : ℝ)) ∨
      (∃ (S : Finset V) (Acc : Finset (Finset V)),
        #S = k ∧ Acc ⊆ hamiltonianSubsets G ∧ (∀ A ∈ Acc, ¬Disjoint A S) ∧
        (k : ℝ) * M ≤ (#Acc : ℝ)) := by
    intro k
    induction k with
    | zero =>
      exact Or.inr ⟨∅, ∅, rfl, Finset.empty_subset _,
        fun _ h ↦ absurd h (Finset.notMem_empty _), by simp⟩
    | succ k ih =>
      rcases ih with ⟨S₁, hS₁_lt, hlt⟩ | ⟨S, Acc, hS_card, hAcc_sub, hAcc_inter, hAcc_card⟩
      · exact Or.inl ⟨S₁, Nat.lt_succ_of_lt hS₁_lt, hlt⟩
      · by_cases hedges : (1 / 4) * (#G.edgeFinset : ℝ) ≤
            (#(G.induce ((Sᶜ : Finset V) : Set V)).edgeFinset : ℝ)
        · obtain ⟨s, F, hs_notS, hF_sub, hF_mem, hF_card⟩ :=
            exists_heavy_vertex_induce_compl G S hd₀_ge hN₀_wheel hN₀_d₀ hexp_d₀ hone_d₀
              hdG hedges
          have hdisj : Disjoint Acc F :=
            Finset.disjoint_left.mpr fun A hA_acc hA_F ↦ hAcc_inter A hA_acc (hF_mem A hA_F).2
          refine Or.inr ⟨insert s S, Acc ∪ F,
            by rw [Finset.card_insert_of_notMem hs_notS, hS_card],
            Finset.union_subset hAcc_sub hF_sub, ?_, ?_⟩
          · intro A hA
            rcases Finset.mem_union.mp hA with hA_acc | hA_F
            · exact fun hd ↦ hAcc_inter A hA_acc (hd.mono_right (Finset.subset_insert s S))
            · exact Finset.not_disjoint_iff.mpr ⟨s, (hF_mem A hA_F).1, Finset.mem_insert_self s S⟩
          · rw [Finset.card_union_of_disjoint hdisj, Nat.cast_add, Nat.cast_add, Nat.cast_one]
            linarith
        · exact Or.inl ⟨S, by omega, lt_of_not_ge hedges⟩
  rcases hind ⌈n / B⌉₊ with ⟨S₁, hS₁_lt, hlt⟩ | ⟨_, Acc, _, hAcc_sub, _, hAcc_card⟩
  · exact Or.inr ⟨S₁, Nat.lt_ceil.mp hS₁_lt, hlt⟩
  · left
    have hceil : n / B ≤ (⌈n / B⌉₊ : ℝ) := Nat.le_ceil (n / B)
    have hAcc_le : (#Acc : ℝ) ≤ (hamiltonianSubsetCount G : ℝ) :=
      Nat.cast_le.mpr (hamiltonianSubsetCount_def G ▸ Finset.card_le_card hAcc_sub)
    have hM_nn : 0 ≤ M := by dsimp [M]; positivity
    calc (1 / B) * n * M
        = (n / B) * M := by ring
      _ ≤ (⌈n / B⌉₊ : ℝ) * M := mul_le_mul_of_nonneg_right hceil hM_nn
      _ ≤ (#Acc : ℝ) := hAcc_card
      _ ≤ (hamiltonianSubsetCount G : ℝ) := hAcc_le

end StrategyOne

/-! ### 2. Strategy 2: Iterative Extraction in `bipartiteSubgraph G S` -/

section StrategyTwo

private lemma strategy2_dichotomy {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S₁ : Finset V)
    {N₀ : ℕ} {B d₀ : ℝ}
    (hd₀_ge : 100 ≤ d₀)
    (hN₀_wheel : ∀ {W : Type u} [Fintype W] (H : SimpleGraph W),
      N₀ ≤ Fintype.card W → IsSublinearExpander H (1 / (300 * Real.log 3)) 15 →
      ∃ (l : ℕ) (_ : Wheel H l),
        ((1 / (300 * Real.log 3) : ℝ) / 20) ^ 16 *
          (2 * (Fintype.card W : ℝ) / (Real.log (Fintype.card W : ℝ)) ^ 16) ≤ (l : ℝ))
    (hN₀_d₀ : (N₀ : ℝ) ≤ (1 / 5) * d₀)
    (hexp_d₀ : Real.exp 32 ≤ (1 / 5) * d₀)
    (hone_d₀ : ∀ t : ℝ, (1 / 5) * d₀ ≤ t →
      1 ≤ (6000 * Real.log 3) ^ (-(16 : ℝ)) * t / (Real.log t) ^ 16)
    (hdG : d₀ ≤ G.averageDegree)
    (hS₁_card : (#S₁ : ℝ) < (Fintype.card V : ℝ) / B)
    (hS₁_edges : (#(G.induce ((S₁ᶜ : Finset V) : Set V)).edgeFinset : ℝ) <
      (1 / 4) * (#G.edgeFinset : ℝ)) :
    let n : ℝ := Fintype.card V
    let t : ℝ := cruxOrder G (1 / 5)
    let β : ℝ := (6000 * Real.log 3) ^ (-(16 : ℝ))
    ((1 / B) * n * (2 : ℝ) ^ (β * t / (Real.log t) ^ 16) ≤ (hamiltonianSubsetCount G : ℝ)) ∨
    (∃ S₂ : Finset V, (#S₂ : ℝ) < 2 * (n / B) ∧
      (#(G.induce ((S₂ᶜ : Finset V) : Set V)).edgeFinset : ℝ) <
        (1 / 4) * (#G.edgeFinset : ℝ) ∧
      (#(bipartiteSubgraph G (S₂ : Set V)).edgeFinset : ℝ) <
        (1 / 4) * (#G.edgeFinset : ℝ)) := by
  classical
  intro n t β
  let M : ℝ := (2 : ℝ) ^ (β * t / (Real.log t) ^ 16)
  have hind : ∀ k : ℕ,
      (∃ (j : ℕ) (S₂ : Finset V), j < k ∧ S₁ ⊆ S₂ ∧ #S₂ = #S₁ + j ∧
        (#(bipartiteSubgraph G (S₂ : Set V)).edgeFinset : ℝ) <
          (1 / 4) * (#G.edgeFinset : ℝ)) ∨
      (∃ (S : Finset V) (Acc : Finset (Finset V)),
        S₁ ⊆ S ∧ #S = #S₁ + k ∧ Acc ⊆ hamiltonianSubsets G ∧
        (∀ A ∈ Acc, #A < 2 * #(A ∩ S)) ∧
        (k : ℝ) * M ≤ (#Acc : ℝ)) := by
    intro k
    induction k with
    | zero =>
      exact Or.inr ⟨S₁, ∅, Subset.rfl, by omega, Finset.empty_subset _,
        fun _ h ↦ absurd h (Finset.notMem_empty _), by simp⟩
    | succ k ih =>
      rcases ih with ⟨j, S₂, hj_lt, hsub, hcard, hlt⟩ |
          ⟨S, Acc, hsub, hS_card, hAcc_sub, hAcc_half, hAcc_card⟩
      · exact Or.inl ⟨j, S₂, Nat.lt_succ_of_lt hj_lt, hsub, hcard, hlt⟩
      · by_cases hedges : (1 / 4) * (#G.edgeFinset : ℝ) ≤
            (#(bipartiteSubgraph G (S : Set V)).edgeFinset : ℝ)
        · obtain ⟨s, hs_notS, hs_bd⟩ :=
            exists_heavy_vertex_bipartiteSubgraph G S hd₀_ge hN₀_wheel hN₀_d₀ hexp_d₀
              hone_d₀ hdG hedges
          let F := hamiltonianSubsetsContaining (bipartiteSubgraph G (S : Set V)) s
          have hF_sub_G : F ⊆ hamiltonianSubsets G := fun A hA ↦
            mem_hamiltonianSubsets_iff.mpr
              ((mem_hamiltonianSubsetsContaining_iff.mp hA).1.mono
                (bipartiteSubgraph_le G (S : Set V)))
          have hdisj : Disjoint Acc F := Finset.disjoint_left.mpr fun A hA_acc hA_F ↦ by
            have hlt_A := hAcc_half A hA_acc
            have heq_A := two_mul_card_inter_eq_card_of_isHamiltonianSubset_bipartiteSubgraph
              (mem_hamiltonianSubsetsContaining_iff.mp hA_F).1
            omega
          refine Or.inr ⟨insert s S, Acc ∪ F, hsub.trans (Finset.subset_insert s S),
            by rw [Finset.card_insert_of_notMem hs_notS, hS_card]; omega,
            Finset.union_subset hAcc_sub hF_sub_G, ?_, ?_⟩
          · intro A hA
            rcases Finset.mem_union.mp hA with hA_acc | hA_F
            · have hlt_A := hAcc_half A hA_acc
              have hmono : #(A ∩ S) ≤ #(A ∩ insert s S) :=
                Finset.card_le_card (Finset.inter_subset_inter_left (Finset.subset_insert s S))
              omega
            · obtain ⟨hA_bip, hsA⟩ := mem_hamiltonianSubsetsContaining_iff.mp hA_F
              have heq_A :=
                two_mul_card_inter_eq_card_of_isHamiltonianSubset_bipartiteSubgraph hA_bip
              have hins : A ∩ insert s S = insert s (A ∩ S) := by
                ext x; simp only [Finset.mem_inter, Finset.mem_insert]
                exact ⟨fun ⟨hxA, hxs⟩ ↦ hxs.elim Or.inl (fun hxS ↦ Or.inr ⟨hxA, hxS⟩),
                  fun h ↦ h.elim (fun hxs ↦ ⟨hxs.symm ▸ hsA, Or.inl hxs⟩)
                    (fun ⟨hxA, hxS⟩ ↦ ⟨hxA, Or.inr hxS⟩)⟩
              have hs_not_inter : s ∉ A ∩ S := fun h ↦ hs_notS (Finset.mem_inter.mp h).2
              rw [hins, Finset.card_insert_of_notMem hs_not_inter]
              omega
          · rw [Finset.card_union_of_disjoint hdisj, Nat.cast_add, Nat.cast_add, Nat.cast_one]
            change M ≤ (#F : ℝ) at hs_bd
            linarith
        · exact Or.inl ⟨k, S, Nat.lt_succ_self k, hsub, hS_card, lt_of_not_ge hedges⟩
  rcases hind ⌈n / B⌉₊ with ⟨j, S₂, hj_lt, hsub, hcard, hlt⟩ |
      ⟨_, Acc, _, _, hAcc_sub, _, hAcc_card⟩
  · right
    have hj_real : (j : ℝ) < n / B := Nat.lt_ceil.mp hj_lt
    have hS₂_card : (#S₂ : ℝ) < 2 * (n / B) := by
      rw [hcard, Nat.cast_add]; linarith
    have hS₂_compl : (#(G.induce ((S₂ᶜ : Finset V) : Set V)).edgeFinset : ℝ) <
        (1 / 4) * (#G.edgeFinset : ℝ) :=
      (Nat.cast_le.mpr (card_edgeFinset_induce_compl_anti G hsub)).trans_lt hS₁_edges
    refine ⟨S₂, hS₂_card, hS₂_compl, ?_⟩
    convert hlt
  · left
    have hceil : n / B ≤ (⌈n / B⌉₊ : ℝ) := Nat.le_ceil (n / B)
    have hAcc_le : (#Acc : ℝ) ≤ (hamiltonianSubsetCount G : ℝ) :=
      Nat.cast_le.mpr (hamiltonianSubsetCount_def G ▸ Finset.card_le_card hAcc_sub)
    have hM_nn : 0 ≤ M := by dsimp [M]; positivity
    calc (1 / B) * n * M
        = (n / B) * M := by ring
      _ ≤ (⌈n / B⌉₊ : ℝ) * M := mul_le_mul_of_nonneg_right hceil hM_nn
      _ ≤ (#Acc : ℝ) := hAcc_card
      _ ≤ (hamiltonianSubsetCount G : ℝ) := hAcc_le

end StrategyTwo

/-! ### 3. Strategy 3 & Proof of the Main Theorem (`\label{main:1}`) -/

section MainTheoremProof

private lemma cruxOrder_le_induce_div_gamma {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} (hS : S.Nonempty)
    {γ α : ℝ} (hγ : 1 ≤ γ) (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (havg : (G.induce (S : Set V)).averageDegree = γ * G.averageDegree) :
    cruxOrder G α ≤ cruxOrder (G.induce (S : Set V)) (α / γ) := by
  classical
  have _ : Nonempty (S : Set V) := hS.to_subtype
  have hγ_pos : 0 < γ := lt_of_lt_of_le zero_lt_one hγ
  have hdiv_le1 : α / γ ≤ 1 := (div_le_one hγ_pos).mpr (hα₁.trans hγ)
  obtain ⟨T, hT_ne, hT_deg, hT_card⟩ :=
    exists_finset_card_eq_cruxOrder (G.induce (S : Set V)) hdiv_le1
  let emb := Embedding.induce (G := G) (S : Set V)
  let T' : Finset V := T.map emb.toEmbedding
  have hT'_ne : T'.Nonempty := hT_ne.map
  have hT'_card : #T' = #T := Finset.card_map _
  have hT'_deg : α * G.averageDegree ≤ G.inducedAverageDegree T' := by
    rw [SimpleGraph.inducedAverageDegree_map_embedding emb T]
    have hmul : (α / γ) * (G.induce (S : Set V)).averageDegree = α * G.averageDegree := by
      rw [havg]; field_simp [hγ_pos.ne']
    rwa [← hmul]
  calc cruxOrder G α
      ≤ #T' := cruxOrder_le_card_of_inducedAverageDegree hT'_ne hT'_deg
    _ = cruxOrder (G.induce (S : Set V)) (α / γ) := hT'_card.trans hT_card

private lemma two_rpow_log2_mul {x a : ℝ} (ha : 0 < a) :
    (2 : ℝ) ^ (x + Real.log a / Real.log 2) = a * (2 : ℝ) ^ x := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.rpow_add (by norm_num), mul_comm ((2 : ℝ) ^ x)]
  congr 1
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
    mul_div_cancel₀ _ hlog2.ne', Real.exp_log ha]

/-- **Main Theorem** (`\label{main:1}`): there exist constants $B > 0$ and $d_0 > 0$ such that for
every finite simple graph $G$ on $n = |V|$ vertices with average degree $d(G) \ge d_0$, writing
$t = c_{1 / 5}(G)$ and $\beta = (6000 \log 3)^{-16}$,
$$h(G) \ge \frac{1}{B} n 2^{\beta t / \log^{16} t}.$$ -/
theorem exists_constants_hamiltonianSubsetCount_crux_bound :
    ∃ B d₀ : ℝ, 0 < B ∧ 0 < d₀ ∧
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        d₀ ≤ G.averageDegree →
        let n : ℝ := Fintype.card V
        let t : ℝ := cruxOrder G (1 / 5)
        let β : ℝ := (6000 * Real.log 3) ^ (-(16 : ℝ))
        (1 / B) * n * (2 : ℝ) ^ (β * t / (Real.log t) ^ 16) ≤
          (hamiltonianSubsetCount G : ℝ) := by
  obtain ⟨N₀, B, d₀, hB5000, hd₀100, hN₀_wheel, hN₀_d₀, hexp_d₀, hone_d₀, hboost⟩ :=
    exists_main_parameters.{u}
  have hB_pos : 0 < B := by linarith
  have hd₀_pos : 0 < d₀ := by linarith
  refine ⟨B, d₀, hB_pos, hd₀_pos, ?_⟩
  suffices hind : ∀ m_ord : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = m_ord → d₀ ≤ G.averageDegree →
      (1 / B) * (Fintype.card V : ℝ) *
        (2 : ℝ) ^ ((6000 * Real.log 3) ^ (-(16 : ℝ)) * (cruxOrder G (1 / 5) : ℝ) /
          (Real.log (cruxOrder G (1 / 5) : ℝ)) ^ 16) ≤
        (hamiltonianSubsetCount G : ℝ) by
    intro V _ G _ hdG
    exact hind (Fintype.card V) G rfl hdG
  intro m_ord
  induction m_ord using Nat.strongRecOn with
  | ind m_ord ih =>
    intro V _ G _ hcard_eq hdG
    classical
    let n : ℝ := Fintype.card V
    let t : ℝ := cruxOrder G (1 / 5)
    let β : ℝ := (6000 * Real.log 3) ^ (-(16 : ℝ))
    rcases strategy1_dichotomy G hd₀100 hN₀_wheel hN₀_d₀ hexp_d₀ hone_d₀ hdG with
      hdone1 | ⟨S₁, hS₁_card, hS₁_edges⟩
    · exact hdone1
    rcases strategy2_dichotomy G S₁ hd₀100 hN₀_wheel hN₀_d₀ hexp_d₀ hone_d₀ hdG
        hS₁_card hS₁_edges with
      hdone2 | ⟨S, hS_card, hS_compl_edges, hS_bip_edges⟩
    · exact hdone2
    -- Strategy 3: S has < 2 * (n / B) vertices and G[S] retains > (1 / 2) * #G.edgeFinset edges.
    have hd_pos : 0 < G.averageDegree := lt_of_lt_of_le hd₀_pos hdG
    have _ : Nonempty V := by
      by_contra hemp
      have := not_nonempty_iff.mp hemp
      rw [SimpleGraph.averageDegree_eq_zero_of_isEmpty] at hd_pos
      linarith
    have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
    have h2m_eq : G.averageDegree * n = 2 * (#G.edgeFinset : ℝ) :=
      G.averageDegree_mul_card_eq_two_mul_card_edgeFinset
    have hm_pos : 0 < (#G.edgeFinset : ℝ) := by nlinarith
    have hpart_nat := card_edgeFinset_eq_induce_add_bipartiteSubgraph G S
    have hpart_real : (#G.edgeFinset : ℝ) =
        (#(G.induce (S : Set V)).edgeFinset : ℝ) +
          (#(G.induce ((Sᶜ : Finset V) : Set V)).edgeFinset : ℝ) +
          (#(bipartiteSubgraph G (S : Set V)).edgeFinset : ℝ) := by
      exact_mod_cast hpart_nat
    have hbip_lt := hS_bip_edges
    have hGS_edges : (1 / 2) * (#G.edgeFinset : ℝ) < (#(G.induce (S : Set V)).edgeFinset : ℝ) := by
      linarith
    have hGS_edges_pos : 0 < (#(G.induce (S : Set V)).edgeFinset : ℝ) := by linarith
    have hS_ne : S.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have : IsEmpty (S : Set V) := by simp [hemp]
      have h0 : (G.induce (S : Set V)).edgeFinset = ∅ := Finset.eq_empty_of_isEmpty _
      simp [h0] at hGS_edges_pos
    have _ : Nonempty (S : Set V) := hS_ne.to_subtype
    have hS_pos : 0 < (#S : ℝ) := Nat.cast_pos.mpr hS_ne.card_pos
    have hS_lt_n_real : (#S : ℝ) < n := by
      have h2B : 2 * (n / B) ≤ 2 * (n / 5000) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left hn_pos.le (by norm_num) hB5000) (by norm_num)
      linarith
    have hcard_S_sub : Fintype.card (S : Set V) = #S := Fintype.card_coe S
    have hcard_S_lt : Fintype.card (S : Set V) < m_ord := by
      rw [← hcard_eq, hcard_S_sub]
      exact Nat.cast_lt.mp hS_lt_n_real
    let b : ℝ := n / (#S : ℝ)
    have hb_pos : 0 < b := div_pos hn_pos hS_pos
    have hS_eq_div : (#S : ℝ) = n / b := by dsimp [b]; field_simp [hS_pos.ne', hn_pos.ne']
    have hb_gt_half_B : B / 2 < b := by
      dsimp [b]
      rw [lt_div_iff₀ hS_pos]
      have hmul := mul_lt_mul_of_pos_left hS_card hB_pos
      have hr : B * (2 * (n / B)) = 2 * n := by field_simp [hB_pos.ne']
      linarith
    have hb_ge2500 : 2500 < b := by linarith
    let GS := G.induce (S : Set V)
    let γ : ℝ := GS.averageDegree / G.averageDegree
    have hGS_avg_eq : GS.averageDegree = γ * G.averageDegree := by
      dsimp [γ]; rw [div_mul_cancel₀ _ hd_pos.ne']
    have hGS_avg_gt : (b / 2) * G.averageDegree < GS.averageDegree := by
      rw [GS.averageDegree_def, hcard_S_sub]
      have h1 : (b / 2) * G.averageDegree * (#S : ℝ) = (#G.edgeFinset : ℝ) := by
        calc (b / 2) * G.averageDegree * (#S : ℝ)
            = (1 / 2) * (G.averageDegree * (b * (#S : ℝ))) := by ring
          _ = (1 / 2) * (G.averageDegree * n) := by
                have hbs : b * (#S : ℝ) = n := div_mul_cancel₀ n hS_pos.ne'
                rw [hbs]
          _ = (#G.edgeFinset : ℝ) := by linarith
      rw [lt_div_iff₀ hS_pos]
      linarith
    have hγ_gt : b / 2 < γ := by
      rw [hGS_avg_eq] at hGS_avg_gt
      exact lt_of_mul_lt_mul_right hGS_avg_gt hd_pos.le
    have hγ_ge1 : 1 ≤ γ := by linarith
    have hdGS : d₀ ≤ GS.averageDegree := by
      rw [hGS_avg_eq]
      exact hdG.trans (le_mul_of_one_le_left hd_pos.le hγ_ge1)
    let t' : ℝ := cruxOrder GS (1 / 5)
    have ht_ge_d₀ : (1 / 5) * d₀ ≤ t := by
      have := mul_averageDegree_add_one_le_cruxOrder G (α := 1 / 5) (by norm_num)
      linarith [mul_le_mul_of_nonneg_left hdG (by norm_num : (0 : ℝ) ≤ 1 / 5)]
    have ht_ge20 : 20 ≤ t := by linarith
    have ht_pos : 0 < t := by linarith
    have ht'_ge1 : 1 ≤ t' := Nat.one_le_cast.mpr (one_le_cruxOrder GS (by norm_num))
    have hcrux_chain : cruxOrder G (1 / 5) ≤ ⌈(1 / γ) * (t' - 1) + 1⌉₊ := by
      have h1 : cruxOrder G (1 / 5) ≤ cruxOrder GS ((1 / 5) / γ) :=
        cruxOrder_le_induce_div_gamma G hS_ne hγ_ge1 (by norm_num) (by norm_num) hGS_avg_eq
      have hdiv_pos : 0 < (1 / 5 : ℝ) / γ := by positivity
      have hdiv_le : (1 / 5 : ℝ) / γ ≤ 1 / 5 := div_le_self (by norm_num) hγ_ge1
      have h2 := cruxOrder_le_ceil_of_lt_nat GS hdiv_pos hdiv_le (by norm_num)
      have hrat : ((1 / 5 : ℝ) / γ) / (1 / 5 : ℝ) = 1 / γ := by field_simp
      rw [hrat] at h2
      exact h1.trans h2
    have hγ_t_lt_t' : γ * (t - 2) < t' := by
      have hγ_pos : 0 < γ := by linarith
      have harg_nn : 0 ≤ (1 / γ) * (t' - 1) + 1 := by
        have : 0 ≤ t' - 1 := by linarith
        positivity
      have hceil_lt : t < (1 / γ) * (t' - 1) + 2 := by
        have hle : t ≤ (⌈(1 / γ) * (t' - 1) + 1⌉₊ : ℝ) := Nat.cast_le.mpr hcrux_chain
        have hlt := Nat.ceil_lt_add_one harg_nn
        linarith
      have hmul := mul_lt_mul_of_pos_left (by linarith : t - 2 < (1 / γ) * (t' - 1)) hγ_pos
      have hr : γ * ((1 / γ) * (t' - 1)) = t' - 1 := by field_simp [hγ_pos.ne']
      linarith
    have hfour_fifths : (4 / 5) * γ * t < t' := by
      have ht_sub : (4 / 5) * t ≤ t - 2 := by linarith
      have hγ_pos : 0 < γ := by linarith
      nlinarith
    let b' : ℝ := t' / t
    have ht'_eq : t' = b' * t := by dsimp [b']; rw [div_mul_cancel₀ _ ht_pos.ne']
    have hb'_gt : (2 / 5) * b < b' := by
      have h1 : (4 / 5) * γ < b' := by
        dsimp [b']; rw [lt_div_iff₀ ht_pos]; linarith
      linarith
    have hb'_ge_B5 : B / 5 ≤ b' := by linarith
    have hb'_pos : 0 < b' := by linarith
    have hexp_boost : β * t / (Real.log t) ^ 16 + Real.log (5 * b') / Real.log 2 ≤
        β * t' / (Real.log t') ^ 16 := by
      rw [ht'_eq]
      exact hboost t b' ht_ge_d₀ hb'_ge_B5
    have hrpow_boost : 5 * b' * (2 : ℝ) ^ (β * t / (Real.log t) ^ 16) ≤
        (2 : ℝ) ^ (β * t' / (Real.log t') ^ 16) := by
      rw [← two_rpow_log2_mul (by positivity : 0 < 5 * b')]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_boost
    have hih_GS := ih (Fintype.card (S : Set V)) hcard_S_lt GS rfl hdGS
    have hGS_le_G : (hamiltonianSubsetCount GS : ℝ) ≤ (hamiltonianSubsetCount G : ℝ) :=
      Nat.cast_le.mpr (hamiltonianSubsetCount_induce_le G (S : Set V))
    have h1B_nn : 0 ≤ 1 / B := div_nonneg zero_le_one hB_pos.le
    have hcoeff : (1 / B) * n ≤ (1 / B) * (#S : ℝ) * (5 * b') := by
      rw [hS_eq_div]
      have h5b' : 2 * b ≤ 5 * b' := by linarith
      have h1 : (1 / B) * (n / b) * (2 * b) = 2 * ((1 / B) * n) := by
        field_simp [hB_pos.ne', hb_pos.ne']
      have h2 : (1 / B) * (n / b) * (2 * b) ≤ (1 / B) * (n / b) * (5 * b') :=
        mul_le_mul_of_nonneg_left h5b' (mul_nonneg h1B_nn (div_nonneg hn_pos.le hb_pos.le))
      linarith [mul_nonneg h1B_nn hn_pos.le]
    calc (1 / B) * n * (2 : ℝ) ^ (β * t / (Real.log t) ^ 16)
        ≤ ((1 / B) * (#S : ℝ) * (5 * b')) * (2 : ℝ) ^ (β * t / (Real.log t) ^ 16) :=
          mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg (by norm_num) _)
      _ = (1 / B) * (#S : ℝ) * (5 * b' * (2 : ℝ) ^ (β * t / (Real.log t) ^ 16)) := by ring
      _ ≤ (1 / B) * (#S : ℝ) * (2 : ℝ) ^ (β * t' / (Real.log t') ^ 16) :=
          mul_le_mul_of_nonneg_left hrpow_boost (mul_nonneg h1B_nn hS_pos.le)
      _ = (1 / B) * (Fintype.card (S : Set V) : ℝ) *
            (2 : ℝ) ^ (β * t' / (Real.log t') ^ 16) := by rw [hcard_S_sub]
      _ ≤ (hamiltonianSubsetCount GS : ℝ) := hih_GS
      _ ≤ (hamiltonianSubsetCount G : ℝ) := hGS_le_G

end MainTheoremProof

/-! ### 4. Intended-Domain Joint Non-Vacuity Benchmarks -/

section NonVacuityBenchmarks

private lemma isSublinearExpander_cocktailPartyGraph {m : ℕ}
    {ε₁ : ℝ} (hε₀ : 0 < ε₁) (hε₁ : ε₁ ≤ 1 / 2) :
    IsSublinearExpander (SimpleGraph.cocktailPartyGraph m) ε₁ 15 := by
  intro X hX_lo hX_hi
  have hcard : Fintype.card (Fin m × Bool) = 2 * m := by
    simp [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
  rw [hcard] at hX_hi
  have hX_ge8 : 8 ≤ #X := by
    by_contra! hlt
    have : (#X : ℝ) ≤ 7 := by exact_mod_cast Nat.le_of_lt_succ hlt
    linarith
  have hX_le_m : #X ≤ m := by
    have : (#X : ℝ) ≤ (m : ℝ) := by push_cast at hX_hi; linarith
    exact_mod_cast this
  obtain ⟨u, huX⟩ := Finset.card_pos.mp (by omega : 0 < #X)
  let mate : Fin m × Bool := (u.1, !u.2)
  let good : Finset (Fin m × Bool) := (Finset.univ \ X).erase mate
  have hgood_sub : good ⊆ extNeighborFinset (SimpleGraph.cocktailPartyGraph m) X := fun v hv ↦ by
    obtain ⟨hv_ne_mate, hv_sdiff⟩ := Finset.mem_erase.mp hv
    have hv_notX : v ∉ X := (Finset.mem_sdiff.mp hv_sdiff).2
    have hvu : v ≠ u := fun h ↦ hv_notX (h ▸ huX)
    have hfst_ne : u.1 ≠ v.1 := fun hfst ↦ hv_ne_mate (by
      rcases u with ⟨i, b₁⟩; rcases v with ⟨j, b₂⟩
      dsimp [mate] at hfst ⊢
      subst hfst
      cases b₁ <;> cases b₂ <;> simp_all)
    exact mem_extNeighborFinset.mpr ⟨hv_notX, u, huX,
      SimpleGraph.cocktailPartyGraph_adj.mpr hfst_ne⟩
  have hN_ge : 2 * m - #X - 1 ≤ #(extNeighborFinset (SimpleGraph.cocktailPartyGraph m) X) := by
    have h1 : #(Finset.univ \ X) - 1 ≤ #good := Finset.pred_card_le_card_erase
    have h2 : #(Finset.univ \ X) = 2 * m - #X := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ X), Finset.card_univ, hcard]
    have h3 := Finset.card_le_card hgood_sub
    omega
  have hN_real : ((#X - 1 : ℕ) : ℝ) ≤
      (#(extNeighborFinset (SimpleGraph.cocktailPartyGraph m) X) : ℝ) := by
    exact_mod_cast (show #X - 1 ≤ #(extNeighborFinset (SimpleGraph.cocktailPartyGraph m) X) by
      omega)
  rw [Nat.cast_sub (by omega : 1 ≤ #X), Nat.cast_one] at hN_real
  rw [sublinearEps_of_ge (by linarith), show 15 * (#X : ℝ) / 15 = (#X : ℝ) by ring]
  have hlogX_gt1 : 1 < Real.log (#X : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h8 : (8 : ℝ) ≤ (#X : ℝ) := by exact_mod_cast hX_ge8
    linarith
  have hsq_gt1 : 1 ≤ (Real.log (#X : ℝ)) ^ 2 := by nlinarith
  have hlhs_le : ε₁ / (Real.log (#X : ℝ)) ^ 2 * (#X : ℝ) ≤ (1 / 2) * (#X : ℝ) := by
    have hdiv : ε₁ / (Real.log (#X : ℝ)) ^ 2 ≤ 1 / 2 :=
      (div_le_self hε₀.le hsq_gt1).trans hε₁
    exact mul_le_mul_of_nonneg_right hdiv (Nat.cast_nonneg _)
  have h8 : (8 : ℝ) ≤ (#X : ℝ) := by exact_mod_cast hX_ge8
  linarith

/-- Non-vacuity benchmark for `exists_wheel_in_sublinearExpander`: for
$\varepsilon_1 = 1 / (300 \log 3)$, there exists $m \ge 8$ such that the canonical cocktail-party
graph `SimpleGraph.cocktailPartyGraph m` is non-complete, is an $(\varepsilon_1, 15)$-sublinear
expander above the wheel threshold $N_0$, and contains an $\ell$-wheel meeting the polylogarithmic
lower bound. -/
theorem exists_noncomplete_sublinearExpander_wheel_benchmark :
    let ε₁ : ℝ := 1 / (300 * Real.log 3)
    ∃ (m : ℕ) (l : ℕ) (_ : Wheel (SimpleGraph.cocktailPartyGraph m) l),
      8 ≤ m ∧ SimpleGraph.cocktailPartyGraph m ≠ ⊤ ∧
      IsSublinearExpander (SimpleGraph.cocktailPartyGraph m) ε₁ 15 ∧
      (ε₁ / 20) ^ 16 *
        (2 * (Fintype.card (Fin m × Bool) : ℝ) /
          (Real.log (Fintype.card (Fin m × Bool) : ℝ)) ^ 16) ≤ (l : ℝ) := by
  intro ε₁
  have hlog3 : 1 < Real.log 3 := lt_trans (by norm_num) Real.log_three_gt_d9
  have hε₀ : 0 < ε₁ := by dsimp [ε₁]; positivity
  have hε_half : ε₁ ≤ 1 / 2 := by
    dsimp [ε₁]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  obtain ⟨N₀, hN₀⟩ := exists_wheel_in_sublinearExpander hε₀ (by linarith)
  let m : ℕ := max 8 N₀
  let H := SimpleGraph.cocktailPartyGraph m
  have hm8 : 8 ≤ m := le_max_left 8 N₀
  have hne_top : H ≠ ⊤ := fun htop ↦ by
    let u₀ : Fin m × Bool := (⟨0, by omega⟩, false)
    let u₁ : Fin m × Bool := (⟨0, by omega⟩, true)
    have hadj : H.Adj u₀ u₁ := by
      rw [htop]; exact fun h ↦ Bool.false_ne_true (congrArg Prod.snd h)
    exact (SimpleGraph.cocktailPartyGraph_adj.mp hadj) rfl
  have hexp : IsSublinearExpander H ε₁ 15 :=
    isSublinearExpander_cocktailPartyGraph hε₀ hε_half
  have hcard : N₀ ≤ Fintype.card (Fin m × Bool) := by
    have hcard_eq : Fintype.card (Fin m × Bool) = 2 * m := by
      simp [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
    rw [hcard_eq]
    have : N₀ ≤ m := le_max_right 8 N₀
    omega
  obtain ⟨l, Wh, hl⟩ := hN₀ H hcard hexp
  exact ⟨m, l, Wh, hm8, hne_top, hexp, hl⟩

/-- Non-vacuity benchmark for `exists_constants_hamiltonianSubsetCount_crux_bound`: for the
constants $(B, d_0)$ of the main theorem, there exists $m : \mathbb{N}$ such that the canonical
cocktail-party graph `SimpleGraph.cocktailPartyGraph m` jointly satisfies $G \ne \top$,
$d(G) \ge d_0$, and the crux lower bound on $h(G)$. -/
theorem exists_noncomplete_graph_satisfying_main_theorem :
    ∃ B d₀ : ℝ, 0 < B ∧ 0 < d₀ ∧
      ∃ m : ℕ,
        SimpleGraph.cocktailPartyGraph m ≠ ⊤ ∧
        d₀ ≤ (SimpleGraph.cocktailPartyGraph m).averageDegree ∧
        let n : ℝ := Fintype.card (Fin m × Bool)
        let t : ℝ := cruxOrder (SimpleGraph.cocktailPartyGraph m) (1 / 5)
        let β : ℝ := (6000 * Real.log 3) ^ (-(16 : ℝ))
        (1 / B) * n * (2 : ℝ) ^ (β * t / (Real.log t) ^ 16) ≤
          (hamiltonianSubsetCount (SimpleGraph.cocktailPartyGraph m) : ℝ) := by
  obtain ⟨B, d₀, hB, hd₀, hmain⟩ := exists_constants_hamiltonianSubsetCount_crux_bound
  let m : ℕ := ⌈d₀⌉₊ + 2
  let G := SimpleGraph.cocktailPartyGraph m
  have _ : Nonempty (Fin m × Bool) := ⟨(⟨0, by omega⟩, false)⟩
  have hne_top : G ≠ ⊤ := fun htop ↦ by
    let u₀ : Fin m × Bool := (⟨0, by omega⟩, false)
    let u₁ : Fin m × Bool := (⟨0, by omega⟩, true)
    have hadj : G.Adj u₀ u₁ := by
      rw [htop]; exact fun h ↦ Bool.false_ne_true (congrArg Prod.snd h)
    exact (SimpleGraph.cocktailPartyGraph_adj.mp hadj) rfl
  have hdG : d₀ ≤ G.averageDegree := by
    have hreg := SimpleGraph.isRegularOfDegree_cocktailPartyGraph (d := m) (by omega)
    rw [hreg.averageDegree_eq]
    have hceil : d₀ ≤ (⌈d₀⌉₊ : ℝ) := Nat.le_ceil d₀
    have h2m : ((2 * (m - 1) : ℕ) : ℝ) = 2 * (⌈d₀⌉₊ : ℝ) + 2 := by
      have : 2 * (m - 1) = 2 * ⌈d₀⌉₊ + 2 := by dsimp [m]; omega
      rw [this]; push_cast; ring
    linarith [Nat.cast_nonneg (α := ℝ) ⌈d₀⌉₊]
  exact ⟨B, d₀, hB, hd₀, m, hne_top, hdG, hmain G hdG⟩

/-- Disconnected small-crux benchmark for `exists_constants_hamiltonianSubsetCount_crux_bound`:
the disjoint sum `(⊤ : SimpleGraph (Fin (d + 1))) ⊕g (⊤ : SimpleGraph (Fin (d + 1)))`
($d = \lceil d_0 \rceil + 2$) is disconnected, non-complete, has average degree $d \ge d_0$ while
its $(1 / 5)$-crux order is at most $d + 1 < |V|$, and satisfies the main theorem's lower bound. -/
theorem exists_disconnected_graph_satisfying_main_theorem :
    ∃ B d₀ : ℝ, 0 < B ∧ 0 < d₀ ∧
      ∃ (d : ℕ) (_ : DecidableRel
          (((⊤ : SimpleGraph (Fin (d + 1))) ⊕g (⊤ : SimpleGraph (Fin (d + 1))))).Adj),
        let G := (⊤ : SimpleGraph (Fin (d + 1))) ⊕g (⊤ : SimpleGraph (Fin (d + 1)))
        ¬G.Connected ∧ G ≠ ⊤ ∧ d₀ ≤ G.averageDegree ∧
        cruxOrder G (1 / 5) ≤ d + 1 ∧
        let n : ℝ := Fintype.card (Fin (d + 1) ⊕ Fin (d + 1))
        let t : ℝ := cruxOrder G (1 / 5)
        let β : ℝ := (6000 * Real.log 3) ^ (-(16 : ℝ))
        (1 / B) * n * (2 : ℝ) ^ (β * t / (Real.log t) ^ 16) ≤
          (hamiltonianSubsetCount G : ℝ) := by
  obtain ⟨B, d₀, hB, hd₀, hmain⟩ := exists_constants_hamiltonianSubsetCount_crux_bound
  let d : ℕ := ⌈d₀⌉₊ + 2
  let K : SimpleGraph (Fin (d + 1)) := ⊤
  let G : SimpleGraph (Fin (d + 1) ⊕ Fin (d + 1)) := K ⊕g K
  let instDec : DecidableRel G.Adj := fun x y ↦ by
    cases x <;> cases y <;> dsimp [G, K, SimpleGraph.sum] <;> infer_instance
  let _ : DecidableRel G.Adj := instDec
  have hreg₀ : G.IsRegularOfDegree d := by
    rintro (a | a) <;>
      simp [G, K, SimpleGraph.degree, SimpleGraph.neighborFinset, SimpleGraph.neighborSet_sum_inl,
        SimpleGraph.neighborSet_sum_inr, Set.toFinset_image,
        Finset.card_image_of_injective _ Sum.inl_injective,
        Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_compl, Fintype.card_fin]
  have hreg : @SimpleGraph.IsRegularOfDegree _ G (fun _ ↦ Subtype.fintype _) d :=
    fun v ↦ by convert hreg₀ v
  have hnot_conn : ¬G.Connected := SimpleGraph.not_connected_sum
  have hne_top : G ≠ ⊤ := fun htop ↦ by
    have hadj : G.Adj (Sum.inl 0) (Sum.inr 0) := by rw [htop]; simp
    exact SimpleGraph.not_adj_sum_inl_inr 0 0 hadj
  have hdG : d₀ ≤ G.averageDegree := by
    rw [hreg.averageDegree_eq]
    have hceil : d₀ ≤ (⌈d₀⌉₊ : ℝ) := Nat.le_ceil d₀
    have hd_cast : (d : ℝ) = (⌈d₀⌉₊ : ℝ) + 2 := by dsimp [d]; push_cast; ring
    linarith
  have hcrux_le : cruxOrder G (1 / 5) ≤ d + 1 := by
    let f : Copy K G := SimpleGraph.Embedding.sumInl.toCopy
    have hdeg_f : (1 / 5) * G.averageDegree ≤ K.averageDegree := by
      rw [hreg.averageDegree_eq, SimpleGraph.averageDegree_top, Fintype.card_fin]
      push_cast; linarith
    simpa [Fintype.card_fin] using cruxOrder_le_card_of_copy f hdeg_f
  exact ⟨B, d₀, hB, hd₀, d, instDec, hnot_conn, hne_top, hdG, hcrux_le, hmain G hdG⟩

end NonVacuityBenchmarks

end Papers.arxiv_2301_07467

end
