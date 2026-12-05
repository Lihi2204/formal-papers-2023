module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Athmakoori Prashant, S. Francis Raj, M.
   Gokulnath, "Linear $\chi$-binding functions for $\{P_3\cup P_2, gem\}$-free graphs",
   arXiv:2305.11757, https://arxiv.org/abs/2305.11757v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_11757.Defs

/-!
# Preliminaries and Structural Lemmas for $\{P_3 \cup P_2, \text{gem}\}$-Free Graphs

This module formalizes Fact 2.1 (`\label{true}`, `p2p3gem_13.tex:148-162`), Proposition 3.1
(`\label{gembound}`, `p2p3gem_13.tex:171-180`), Lemma 3.2 (`\label{gemlemma1}`,
`p2p3gem_13.tex:183-197`), and Lemma 3.3 (`\label{gemlemma}`, `p2p3gem_13.tex:203-268`) of
Athmakoori Prashant, S. Francis Raj, and M. Gokulnath, *"Linear $\chi$-binding functions for
$\{P_3\cup P_2, gem\}$-free graphs"* (`arXiv:2305.11757v1`):

1. **Fact 2.1**:
   - **(i)**: For any $(P_3 \cup P_2)$-free graph $G$ and $(i, j) \in L$,
     the induced subgraph $\langle C_{i,j} \rangle$ is $P_3$-free, hence a cluster graph (disjoint
     union of cliques), and satisfies $\chi(\langle C_{i,j} \rangle) = \omega(\langle C_{i,j}
     \rangle)$.
   - **(ii)**: For any $a \in C_{i,j}$,
     $N_A(a) \supseteq \{v_1, v_2, \ldots, v_j\} \setminus \{v_i, v_j\}$.
2. **Proposition 3.1**: Every finite $\{P_3 \cup P_2, \text{gem}\}$-free
   graph $G$ satisfies $\chi(G) \le 3\omega(G) - 2$.
3. **Lemma 3.2**: For any $\text{gem}$-free graph $G$ and $(i, j) \in L$
   with $j \ge 3$:
   - **(i)**: $\langle C_{i,j} \rangle$ is $P_4$-free (a cograph) and hence
     perfect.
   - **(ii)**: If $H$ is a connected component of $\langle C_{i,j} \rangle$
     and $a \in V(H)$ is adjacent to $v_l$, then $[V(H), v_l]$ is complete.
   - **(iii)**: If $a \in C_{i,j}$ is non-adjacent to $v_l$, then $[a, I_l] =
     \emptyset$.
   - **(iv)**: For every component $H$ of $\langle C_{i,j} \rangle$,
     $\omega(H) \le |A \setminus N_A(V(H))|$.
4. **Lemma 3.3**: For any $\{P_3 \cup P_2, \text{gem}\}$-free graph $G$ with
   $\omega(G) \ge 3$ and $(i, j) \in L$ with $j \ge 3$:
   - **(i)**: If $a \in C_{i,j}$ and $a v_\ell \in E(G)$, then
     $[C'_{i,j}, v_\ell]$ is complete; consequently, if $b \in C'_{i,j}$ and $b v_\ell \notin
     E(G)$, then $[C_{i,j}, v_\ell] = \emptyset$.
   - **(ii)**: $\omega(\langle C'_{i,j} \rangle) \le |A \setminus
     N_A(C'_{i,j})| = |D_{i,j}|$.
   - **(iii)**: For $j, \ell \ge 3$, $[C_{i,j}, C_{i,\ell}] =
     [C_{i,j}, C_{j,\ell}] = \emptyset$; if $j \ge 4$ and $k \neq i$, $[C_{i,j}, C_{k,j}] =
     \emptyset$.
   - **(iv)**: If $C'_{i,j} \neq \emptyset$, then $C_{i,\ell} = C_{j,\ell} =
     \emptyset$ for $j < \ell$, $C'_{i,\ell} = \emptyset$ for $3 \le \ell < j$, and
     $C_{k,j} = \emptyset$ for $j \ge 4$ and $k \neq i$.
-/

public section

namespace Papers.arxiv_2305_11757

open SimpleGraph

noncomputable section

variable {V : Type*}

/-! ### 1. Fact 2.1 (`\label{true}`, `p2p3gem_13.tex:148-162`) -/

theorem mem_indexSetL_of_mem_cellC {G : SimpleGraph V} {v : ℕ → V} {i j : ℕ} {a : V}
    (ha : a ∈ cellC G v i j) : (i, j) ∈ indexSetL G := by
  rw [mem_cellC_iff] at ha
  rw [mem_indexSetL_iff]
  exact ha.1

theorem notMem_cliqueSet_of_mem_cellC {G : SimpleGraph V} {v : ℕ → V} {i j : ℕ} {a : V}
    (ha : a ∈ cellC G v i j) : a ∉ cliqueSet G v := by
  rw [mem_cellC_iff] at ha
  exact ha.2.1

theorem not_adj_vi_of_mem_cellC {G : SimpleGraph V} {v : ℕ → V} {i j : ℕ} {a : V}
    (ha : a ∈ cellC G v i j) : ¬ G.Adj a (v i) := by
  rw [mem_cellC_iff] at ha
  exact ha.2.2.1

theorem not_adj_vj_of_mem_cellC {G : SimpleGraph V} {v : ℕ → V} {i j : ℕ} {a : V}
    (ha : a ∈ cellC G v i j) : ¬ G.Adj a (v j) := by
  rw [mem_cellC_iff] at ha
  exact ha.2.2.2.1

/-- **Fact 2.1(ii)** (`\label{joinvertex}`, `p2p3gem_13.tex:153`), pointwise form:
If $a \in C_{i,j}$ and $k \in \{1, \ldots, j\} \setminus \{i, j\}$, then $a v_k \in E(G)$. -/
theorem adj_v_of_mem_cellC {G : SimpleGraph V} {v : ℕ → V} {i j k : ℕ} {a : V}
    (ha : a ∈ cellC G v i j) (hk1 : 1 ≤ k) (hkj : k ≤ j) (hki : k ≠ i) (hkj_ne : k ≠ j) :
    G.Adj a (v k) := by
  rw [mem_cellC_iff] at ha
  exact ha.2.2.2.2 k hk1 hkj hki hkj_ne

theorem adj_v_of_mem_indepSetI {G : SimpleGraph V} {v : ℕ → V} {k i : ℕ} {x : V}
    (hx : x ∈ indepSetI G v k) (hi1 : 1 ≤ i) (hi2 : i ≤ G.cliqueNum) (hik : i ≠ k) :
    G.Adj x (v i) := by
  rw [mem_indepSetI_iff] at hx
  exact hx.2.2 i hi1 hi2 hik

/-- **Fact 2.1(ii)** (`\label{joinvertex}`, `p2p3gem_13.tex:153`):
If $a \in C_{i,j}$, then $N_A(a) \supseteq \{v_1, v_2, \ldots, v_j\} \setminus \{v_i, v_j\}$. -/
theorem fact_2_1_ii_joinvertex {G : SimpleGraph V} {v : ℕ → V} {i j : ℕ} {a : V}
    (ha : a ∈ cellC G v i j) :
    v '' (Set.Icc 1 j \ {i, j}) ⊆ cliqueNeighbors G v {a} := by
  rintro _ ⟨k, ⟨⟨hk1, hkj⟩, hk_ne⟩, rfl⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hk_ne
  have hij := (mem_indexSetL_iff.mp (mem_indexSetL_of_mem_cellC ha))
  rw [mem_cliqueNeighbors_iff]
  exact ⟨v_mem_cliqueSet v hk1 (le_trans hkj hij.2.2), a, rfl,
    adj_v_of_mem_cellC ha hk1 hkj hk_ne.1 hk_ne.2⟩

/-- For $(i, j) \in L$ with $j \ge 3$, there exists an index $s \in \{1, \ldots, j - 1\}$ with
$s \neq i$ (namely $s = 2$ if $i = 1$ and $s = 1$ otherwise) such that every vertex $a \in C_{i,j}$
is adjacent to $v_s$ (`p2p3gem_13.tex:153, 250`). -/
theorem exists_adj_v_of_three_le {G : SimpleGraph V} {v : ℕ → V} {i j : ℕ}
    (hij : (i, j) ∈ indexSetL G) (hj3 : 3 ≤ j) :
    ∃ s : ℕ, 1 ≤ s ∧ s < j ∧ s ≤ G.cliqueNum ∧ s ≠ i ∧
      ∀ a ∈ cellC G v i j, G.Adj a (v s) := by
  rw [mem_indexSetL_iff] at hij
  let s : ℕ := if i = 1 then 2 else 1
  have hs1 : 1 ≤ s := by dsimp [s]; split_ifs <;> omega
  have hsj : s < j := by dsimp [s]; split_ifs <;> omega
  have hsi : s ≠ i := by dsimp [s]; split_ifs <;> omega
  exact ⟨s, hs1, hsj, le_trans (le_of_lt hsj) hij.2.2, hsi, fun a ha ↦
    adj_v_of_mem_cellC ha hs1 (le_of_lt hsj) hsi (ne_of_lt hsj)⟩

/-- **Fact 2.1(i)** (`\label{CijClique}`, `p2p3gem_13.tex:152`), $P_3$-freeness:
If $G$ is $(P_3 \cup P_2)$-free and $(i, j) \in L$, then $\langle C_{i,j} \rangle$ is
$P_3$-free. -/
theorem fact_2_1_i_isInducedSubgraphFree_pathGraph_three {G : SimpleGraph V} {v : ℕ → V}
    (hG : IsP3UnionP2Free G) (hv : IsMaxCliqueEnum G v) {i j : ℕ}
    (hij : (i, j) ∈ indexSetL G) :
    (G.induce (cellC G v i j)).IsInducedSubgraphFree (pathGraph 3) := by
  rw [isP3UnionP2Free_iff, isInducedSubgraphFree_iff] at hG
  rw [mem_indexSetL_iff] at hij
  rw [isInducedSubgraphFree_iff]
  refine ⟨fun f ↦ ?_⟩
  have h0 := (f 0).2
  have h1 := (f 1).2
  have h2 := (f 2).2
  have hadj01 : G.Adj (f 0).1 (f 1).1 := f.map_adj_iff.mpr (by decide : (pathGraph 3).Adj 0 1)
  have hadj12 : G.Adj (f 1).1 (f 2).1 := f.map_adj_iff.mpr (by decide : (pathGraph 3).Adj 1 2)
  have hne02 : (f 0).1 ≠ (f 2).1 :=
    fun h ↦ (by decide : (0 : Fin 3) ≠ 2) (f.injective (Subtype.ext h))
  have hnadj02 : ¬ G.Adj (f 0).1 (f 2).1 := by
    intro h
    have hp : (pathGraph 3).Adj 0 2 := f.map_adj_iff.mp h
    revert hp; decide
  have hadj_ij : G.Adj (v i) (v j) :=
    hv.adj hij.1 (le_of_lt (lt_of_lt_of_le hij.2.1 hij.2.2))
      (le_of_lt (lt_of_le_of_lt hij.1 hij.2.1)) hij.2.2 (ne_of_lt hij.2.1)
  have emb : p3UnionP2Graph ↪g G :=
    p3UnionP2GraphEmbedding hadj01 hadj12 hne02 hnadj02 hadj_ij
      (not_adj_vi_of_mem_cellC h0) (not_adj_vj_of_mem_cellC h0)
      (not_adj_vi_of_mem_cellC h1) (not_adj_vj_of_mem_cellC h1)
      (not_adj_vi_of_mem_cellC h2) (not_adj_vj_of_mem_cellC h2)
  exact hG.false emb

/-- **Fact 2.1(i)** (`\label{CijClique}`, `p2p3gem_13.tex:152`), cluster-graph structure:
If $G$ is $(P_3 \cup P_2)$-free and $(i, j) \in L$, then $\langle C_{i,j} \rangle$ is a cluster
graph (disjoint union of cliques). -/
theorem fact_2_1_i_isClusterGraph {G : SimpleGraph V} {v : ℕ → V}
    (hG : IsP3UnionP2Free G) (hv : IsMaxCliqueEnum G v) {i j : ℕ}
    (hij : (i, j) ∈ indexSetL G) :
    (G.induce (cellC G v i j)).IsClusterGraph := by
  rw [isClusterGraph_iff_isEmpty_pathGraphThreeEmbedding, ← isInducedSubgraphFree_iff]
  exact fact_2_1_i_isInducedSubgraphFree_pathGraph_three hG hv hij

/-- In a $(P_3 \cup P_2)$-free graph $G$, adjacency inside $C_{i,j}$ is transitive on distinct
vertices (`p2p3gem_13.tex:152`). -/
theorem adj_trans_of_mem_cellC {G : SimpleGraph V} {v : ℕ → V}
    (hG : IsP3UnionP2Free G) (hv : IsMaxCliqueEnum G v) {i j : ℕ}
    (hij : (i, j) ∈ indexSetL G) {x y z : V}
    (hx : x ∈ cellC G v i j) (hy : y ∈ cellC G v i j) (hz : z ∈ cellC G v i j)
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hxz : x ≠ z) :
    G.Adj x z := by
  have hcl := fact_2_1_i_isClusterGraph hG hv hij
  rw [isClusterGraph_iff] at hcl
  exact hcl (u := ⟨x, hx⟩) (v := ⟨y, hy⟩) (w := ⟨z, hz⟩) hxy hyz
    (fun h ↦ hxz (congrArg Subtype.val h))

/-- **Fact 2.1(i)** (`\label{CijClique}`, `p2p3gem_13.tex:152`), chromatic number equality:
If $G$ is a finite $(P_3 \cup P_2)$-free graph and $(i, j) \in L$, then
$\chi(\langle C_{i,j} \rangle) = \omega(\langle C_{i,j} \rangle)$. -/
theorem fact_2_1_i_chromaticNumber_eq_cliqueNum [Finite V] {G : SimpleGraph V} {v : ℕ → V}
    (hG : IsP3UnionP2Free G) (hv : IsMaxCliqueEnum G v) {i j : ℕ}
    (hij : (i, j) ∈ indexSetL G) :
    (G.induce (cellC G v i j)).chromaticNumber = (G.induce (cellC G v i j)).cliqueNum := by
  exact (fact_2_1_i_isClusterGraph hG hv hij).isCograph.chromaticNumber_eq_cliqueNum

/-- For $(i, j) \in L$ in a finite $(P_3 \cup P_2)$-free graph $G$, $\langle C_{i,j} \rangle$ is
$\omega(\langle C_{i,j} \rangle)$-colorable (`p2p3gem_13.tex:152`). -/
theorem fact_2_1_i_colorable_cliqueNum_induce [Finite V] {G : SimpleGraph V} {v : ℕ → V}
    (hG : IsP3UnionP2Free G) (hv : IsMaxCliqueEnum G v) {i j : ℕ}
    (hij : (i, j) ∈ indexSetL G) :
    (G.induce (cellC G v i j)).Colorable (G.induce (cellC G v i j)).cliqueNum := by
  rw [← chromaticNumber_le_iff_colorable,
    fact_2_1_i_chromaticNumber_eq_cliqueNum hG hv hij]

/-- For $(i, j) \in L$ in a finite $(P_3 \cup P_2)$-free graph $G$, $\langle C_{i,j} \rangle$ is
$\omega(G)$-colorable (`p2p3gem_13.tex:152, 178`). -/
theorem fact_2_1_i_colorable_cliqueNum [Finite V] {G : SimpleGraph V} {v : ℕ → V}
    (hG : IsP3UnionP2Free G) (hv : IsMaxCliqueEnum G v) {i j : ℕ}
    (hij : (i, j) ∈ indexSetL G) :
    (G.induce (cellC G v i j)).Colorable G.cliqueNum := by
  exact (fact_2_1_i_colorable_cliqueNum_induce hG hv hij).mono
    (G.cliqueNum_induce_le (cellC G v i j))

/-- The induced subgraph $\langle C'_{i,j} \rangle$ of a $(P_3 \cup P_2)$-free graph is a cluster
graph (`p2p3gem_13.tex:152`). -/
theorem fact_2_1_i_isClusterGraph_cellCPrime {G : SimpleGraph V} {v : ℕ → V}
    (hG : IsP3UnionP2Free G) (hv : IsMaxCliqueEnum G v) {i j : ℕ}
    (hij : (i, j) ∈ indexSetL G) :
    (G.induce (cellCPrime G v i j)).IsClusterGraph := by
  have hcl := fact_2_1_i_isClusterGraph hG hv hij
  rw [isClusterGraph_iff] at hcl ⊢
  intro u v' w huv hvw huw
  have huC := cellCPrime_subset_cellC G v i j u.2
  have hvC := cellCPrime_subset_cellC G v i j v'.2
  have hwC := cellCPrime_subset_cellC G v i j w.2
  exact hcl (u := ⟨u.1, huC⟩) (v := ⟨v'.1, hvC⟩) (w := ⟨w.1, hwC⟩)
    huv hvw (fun h ↦ huw (Subtype.ext (Subtype.mk.inj h)))

/-- For $(i, j) \in L$ in a finite $(P_3 \cup P_2)$-free graph $G$,
$\chi(\langle C'_{i,j} \rangle) = \omega(\langle C'_{i,j} \rangle)$ (`p2p3gem_13.tex:152`). -/
theorem fact_2_1_i_chromaticNumber_cellCPrime_eq_cliqueNum [Finite V] {G : SimpleGraph V}
    {v : ℕ → V} (hG : IsP3UnionP2Free G) (hv : IsMaxCliqueEnum G v) {i j : ℕ}
    (hij : (i, j) ∈ indexSetL G) :
    (G.induce (cellCPrime G v i j)).chromaticNumber =
      (G.induce (cellCPrime G v i j)).cliqueNum := by
  exact (fact_2_1_i_isClusterGraph_cellCPrime hG hv hij).isCograph.chromaticNumber_eq_cliqueNum

/-- For $(i, j) \in L$ in a finite $(P_3 \cup P_2)$-free graph $G$, $\langle C'_{i,j} \rangle$ is
$\omega(\langle C'_{i,j} \rangle)$-colorable (`p2p3gem_13.tex:152`). -/
theorem fact_2_1_i_colorable_cellCPrime_cliqueNum_induce [Finite V] {G : SimpleGraph V}
    {v : ℕ → V} (hG : IsP3UnionP2Free G) (hv : IsMaxCliqueEnum G v) {i j : ℕ}
    (hij : (i, j) ∈ indexSetL G) :
    (G.induce (cellCPrime G v i j)).Colorable (G.induce (cellCPrime G v i j)).cliqueNum := by
  rw [← chromaticNumber_le_iff_colorable,
    fact_2_1_i_chromaticNumber_cellCPrime_eq_cliqueNum hG hv hij]

/-! ### 2. Proposition 3.1 (`\label{gembound}`, `p2p3gem_13.tex:171-180`) -/

/-- In a $\text{gem}$-free graph $G$, any subset $S \subseteq V(G)$ complete to a single vertex
$u$ induces a cograph ($P_4$-free graph) (`p2p3gem_13.tex:177, 189`). -/
theorem isCograph_induce_of_isCompleteBetween_singleton {G : SimpleGraph V}
    (hG : IsGemFree G) {u : V} {S : Set V} (hcomp : G.IsCompleteBetween {u} S) :
    (G.induce S).IsCograph := by
  rw [isGemFree_iff, isInducedSubgraphFree_iff] at hG
  rw [isCograph_iff_forall_four]
  rintro ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ ⟨hab, hbc, hcd, hnac, hnad, hnbd⟩
  have hua : G.Adj u a := hcomp (Set.mem_singleton u) ha
  have hub : G.Adj u b := hcomp (Set.mem_singleton u) hb
  have huc : G.Adj u c := hcomp (Set.mem_singleton u) hc
  have hud : G.Adj u d := hcomp (Set.mem_singleton u) hd
  have emb : gemGraph ↪g G :=
    gemGraphEmbedding hua hub huc hud hab hbc hcd hnac hnad hnbd
  exact hG.false emb

/-- In a finite graph $G$, any subset $S \subseteq V(G)$ complete to a single vertex $u$ satisfies
$\omega(\langle S \rangle) \le \omega(G) - 1$ (`p2p3gem_13.tex:176-177`). -/
theorem cliqueNum_induce_le_sub_one_of_isCompleteBetween_singleton [Finite V]
    {G : SimpleGraph V} {u : V} {S : Set V} (hcomp : G.IsCompleteBetween {u} S) :
    (G.induce S).cliqueNum ≤ G.cliqueNum - 1 := by
  classical
  obtain ⟨K, hK⟩ := (G.induce S).exists_isNClique_cliqueNum
  let K' : Finset V := K.map ⟨Subtype.val, Subtype.val_injective⟩
  have hu_not_in : u ∉ K' := by
    rw [Finset.mem_map]
    rintro ⟨⟨x, hxS⟩, _, hEq⟩
    dsimp at hEq
    subst hEq
    exact G.loopless.irrefl x (hcomp (Set.mem_singleton x) hxS)
  have hcl : G.IsClique ((insert u K' : Finset V) : Set V) := by
    intro x hx y hy hxy
    simp only [K', Finset.coe_insert, Finset.coe_map, Function.Embedding.coeFn_mk,
      Set.mem_insert_iff, Set.mem_image, Finset.mem_coe] at hx hy
    rcases hx with rfl | ⟨a, haK, rfl⟩ <;> rcases hy with rfl | ⟨b, hbK, rfl⟩
    · exact absurd rfl hxy
    · exact hcomp (Set.mem_singleton x) b.2
    · exact (hcomp (Set.mem_singleton y) a.2).symm
    · exact hK.1 haK hbK (fun h ↦ hxy (congrArg Subtype.val h))
  have hle := hcl.card_le_cliqueNum
  rw [Finset.card_insert_of_notMem hu_not_in, Finset.card_map, hK.2] at hle
  omega

/-- In a finite $\text{gem}$-free graph $G$, any subset $S \subseteq V(G)$ complete to a single
vertex $u$ is $(\omega(G) - 1)$-colorable (`p2p3gem_13.tex:177`). -/
theorem colorable_induce_cliqueNum_sub_one_of_isCompleteBetween_singleton [Finite V]
    {G : SimpleGraph V} (hG : IsGemFree G) {u : V} {S : Set V}
    (hcomp : G.IsCompleteBetween {u} S) :
    (G.induce S).Colorable (G.cliqueNum - 1) := by
  have hcog : (G.induce S).IsCograph := isCograph_induce_of_isCompleteBetween_singleton hG hcomp
  have hcol : (G.induce S).Colorable (G.induce S).cliqueNum := by
    rw [← chromaticNumber_le_iff_colorable, hcog.chromaticNumber_eq_cliqueNum]
  exact hcol.mono (cliqueNum_induce_le_sub_one_of_isCompleteBetween_singleton hcomp)

private theorem colorable_of_cliqueNum_le_one [Finite V] {G : SimpleGraph V}
    (hω : G.cliqueNum ≤ 1) : G.Colorable (3 * G.cliqueNum - 2) := by
  classical
  rcases isEmpty_or_nonempty V with hEmpty | hNonempty
  · exact ⟨Coloring.mk isEmptyElim (fun {x} ↦ isEmptyElim x)⟩
  · have hno_adj : ∀ x y : V, ¬ G.Adj x y := by
      intro x y hadj
      have hcl : G.IsNClique 2 {x, y} := by
        rw [isNClique_iff]
        refine ⟨?_, Finset.card_pair hadj.ne⟩
        intro a ha b hb hab
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl hab
        · exact hadj
        · exact hadj.symm
        · exact absurd rfl hab
      have hle := hcl.isClique.card_le_cliqueNum
      rw [hcl.2] at hle
      omega
    have h1 : 1 ≤ G.cliqueNum := by
      let x₀ : V := Classical.arbitrary V
      have hcl : G.IsClique (({x₀} : Finset V) : Set V) := by
        simp
      have hle := hcl.card_le_cliqueNum
      simpa using hle
    have hEq : G.cliqueNum = 1 := by omega
    rw [hEq]
    exact ⟨Coloring.mk (fun _ ↦ (0 : Fin 1)) (fun {x y} hadj ↦ False.elim (hno_adj x y hadj))⟩

/-- **Proposition 3.1** (`\label{gembound}`, `p2p3gem_13.tex:171-180`), colorability form:
Every finite $\{P_3 \cup P_2, \text{gem}\}$-free graph $G$ is $(3\omega(G) - 2)$-colorable. -/
theorem prop_3_1_colorable_three_mul_cliqueNum_sub_two [Finite V] {G : SimpleGraph V}
    (hG : IsP3UnionP2GemFree G) : G.Colorable (3 * G.cliqueNum - 2) := by
  have hP3 : IsP3UnionP2Free G := by
    rw [isP3UnionP2Free_iff]
    exact (isP3UnionP2GemFree_iff G).mp hG |>.1
  have hGem : IsGemFree G := by
    rw [isGemFree_iff]
    exact (isP3UnionP2GemFree_iff G).mp hG |>.2
  by_cases hω : G.cliqueNum ≤ 1
  · exact colorable_of_cliqueNum_le_one hω
  · have hω2 : 2 ≤ G.cliqueNum := by omega
    have hne : Nonempty V := by
      obtain ⟨K, hK⟩ := G.exists_isNClique_cliqueNum
      have hKne : K.Nonempty := Finset.card_pos.mp (by rw [hK.2]; omega)
      exact ⟨hKne.choose⟩
    obtain ⟨v, hv⟩ := exists_isMaxCliqueEnum G
    let S₁ : Set V :=
      (⋃ k ∈ Set.Icc 2 G.cliqueNum, insert (v k) (indepSetI G v k)) ∪
        (⋃ p ∈ {q ∈ indexSetL G | 2 ≤ q.1}, cellC G v p.1 p.2)
    let S₂ : Set V :=
      (⋃ j ∈ Set.Icc 3 G.cliqueNum, cellC G v 1 j) ∪ insert (v 1) (indepSetI G v 1)
    have hcomp₁ : G.IsCompleteBetween {v 1} S₁ := by
      intro u hu x hx
      rw [Set.mem_singleton_iff] at hu; subst hu
      rcases hx with hx1 | hx2
      · simp only [Set.mem_iUnion, Set.mem_Icc, Set.mem_insert_iff] at hx1
        rcases hx1 with ⟨k, ⟨hk2, hkω⟩, rfl | hxI⟩
        · exact hv.adj (by omega) (by omega) (by omega) hkω (by omega)
        · exact (adj_v_of_mem_indepSetI hxI (by omega) (by omega) (by omega)).symm
      · simp only [Set.mem_iUnion] at hx2
        rcases hx2 with ⟨⟨i, j⟩, ⟨hij, hi2⟩, hxC⟩
        rw [mem_indexSetL_iff] at hij
        dsimp at hi2
        exact (adj_v_of_mem_cellC hxC (by omega) (by omega) (by omega) (by omega)).symm
    have hcomp₂ : G.IsCompleteBetween {v 2} S₂ := by
      intro u hu x hx
      rw [Set.mem_singleton_iff] at hu; subst hu
      rcases hx with hx1 | hx2
      · simp only [Set.mem_iUnion, Set.mem_Icc] at hx1
        rcases hx1 with ⟨j, ⟨hj3, _⟩, hxC⟩
        exact (adj_v_of_mem_cellC hxC (by omega) (by omega) (by omega) (by omega)).symm
      · rcases Set.mem_insert_iff.mp hx2 with rfl | hxI
        · exact hv.adj (by omega) hω2 (by omega) (by omega) (by omega)
        · exact (adj_v_of_mem_indepSetI hxI (by omega) hω2 (by omega)).symm
    have hcol₁ : (G.induce S₁).Colorable (G.cliqueNum - 1) :=
      colorable_induce_cliqueNum_sub_one_of_isCompleteBetween_singleton hGem hcomp₁
    have hcol₂ : (G.induce S₂).Colorable (G.cliqueNum - 1) :=
      colorable_induce_cliqueNum_sub_one_of_isCompleteBetween_singleton hGem hcomp₂
    have hcol₁₂ : (G.induce (S₁ ∪ S₂)).Colorable ((G.cliqueNum - 1) + (G.cliqueNum - 1)) :=
      colorable_induce_of_subset_union Set.Subset.rfl hcol₁ hcol₂
    have h12L : (1, 2) ∈ indexSetL G := by
      rw [mem_indexSetL_iff]; exact ⟨by omega, by omega, hω2⟩
    have hcolC12 : (G.induce (cellC G v 1 2)).Colorable G.cliqueNum :=
      fact_2_1_i_colorable_cliqueNum hP3 hv h12L
    have hcov : ∀ x : V, x ∈ S₁ ∪ S₂ ∨ x ∈ cellC G v 1 2 := by
      intro x
      rcases mem_cliqueSet_or_indepSetI_or_cellC hv x with hxA | ⟨k, hk1, hk2, hxI⟩ |
        ⟨i, j, hij, hxC⟩
      · rw [mem_cliqueSet_iff] at hxA
        rcases hxA with ⟨k, ⟨hk1, hk2⟩, rfl⟩
        by_cases hk : k = 1
        · subst hk
          exact Or.inl (Or.inr (Or.inr (Set.mem_insert (v 1) _)))
        · refine Or.inl (Or.inl (Or.inl ?_))
          simp only [Set.mem_iUnion, Set.mem_Icc]
          exact ⟨k, ⟨by omega, hk2⟩, Set.mem_insert (v k) _⟩
      · by_cases hk : k = 1
        · subst hk
          exact Or.inl (Or.inr (Or.inr (Set.mem_insert_of_mem (v 1) hxI)))
        · refine Or.inl (Or.inl (Or.inl ?_))
          simp only [Set.mem_iUnion, Set.mem_Icc]
          exact ⟨k, ⟨by omega, hk2⟩, Set.mem_insert_of_mem (v k) hxI⟩
      · have hij' := mem_indexSetL_iff.mp hij
        by_cases hi : i = 1
        · subst hi
          by_cases hj : j = 2
          · subst hj; exact Or.inr hxC
          · refine Or.inl (Or.inr (Or.inl ?_))
            simp only [Set.mem_iUnion, Set.mem_Icc]
            exact ⟨j, ⟨by omega, hij'.2.2⟩, hxC⟩
        · refine Or.inl (Or.inl (Or.inr ?_))
          simp only [Set.mem_iUnion]
          exact ⟨(i, j), ⟨hij, by dsimp; omega⟩, hxC⟩
    have htot := colorable_of_union_induce hcov hcol₁₂ hcolC12
    exact htot.mono (by omega)

/-- **Proposition 3.1** (`\label{gembound}`, `p2p3gem_13.tex:171-180`):
If $G$ is a finite $\{P_3 \cup P_2, \text{gem}\}$-free graph, then
$\chi(G) \le 3\omega(G) - 2$. -/
theorem prop_3_1_chromaticNumber_le_three_mul_cliqueNum_sub_two [Finite V] {G : SimpleGraph V}
    (hG : IsP3UnionP2GemFree G) :
    G.chromaticNumber ≤ (3 * G.cliqueNum - 2 : ℕ) := by
  rw [chromaticNumber_le_iff_colorable]
  exact prop_3_1_colorable_three_mul_cliqueNum_sub_two hG

/-- The pair $\{P_3 \cup P_2, \text{gem}\}$ is $\chi$-bounded by the linear binding function
$f(\omega) = 3\omega - 2$ (`p2p3gem_13.tex:169-173`). -/
theorem isChiBoundedClassWith_p3UnionP2Graph_gemGraph_three_mul_sub_two :
    IsChiBoundedClassWith (FreePairGraphClass p3UnionP2Graph gemGraph)
      (fun ω ↦ 3 * ω - 2) := by
  rw [isChiBoundedClassWith_def]
  intro W _ G hG
  rw [freePairGraphClass_apply] at hG
  exact prop_3_1_chromaticNumber_le_three_mul_cliqueNum_sub_two
    ((isP3UnionP2GemFree_iff G).mpr hG)

/-! ### 3. Lemma 3.2 (`\label{gemlemma1}`, `p2p3gem_13.tex:183-197`) -/

/-- **Lemma 3.2(i)** (`\label{Gperfect1}`, `p2p3gem_13.tex:189`), cograph structure:
If $G$ is a $\text{gem}$-free graph and $(i, j) \in L$ with $j \ge 3$, then
$\langle C_{i,j} \rangle$ is a cograph ($P_4$-free). -/
theorem lemma_3_2_i_isCograph {G : SimpleGraph V} {v : ℕ → V}
    (hG : IsGemFree G) {i j : ℕ} (hij : (i, j) ∈ indexSetL G) (hj3 : 3 ≤ j) :
    (G.induce (cellC G v i j)).IsCograph := by
  obtain ⟨s, _, _, _, _, hs_adj⟩ := exists_adj_v_of_three_le (v := v) hij hj3
  refine isCograph_induce_of_isCompleteBetween_singleton hG (u := v s) ?_
  intro u hu a ha
  rw [Set.mem_singleton_iff] at hu; subst hu
  exact (hs_adj a ha).symm

/-- **Lemma 3.2(i)** (`\label{Gperfect1}`, `p2p3gem_13.tex:189`), $P_4$-freeness:
If $G$ is a $\text{gem}$-free graph and $(i, j) \in L$ with $j \ge 3$, then
$\langle C_{i,j} \rangle$ is $P_4$-free. -/
theorem lemma_3_2_i_isInducedSubgraphFree_pathGraph_four {G : SimpleGraph V} {v : ℕ → V}
    (hG : IsGemFree G) {i j : ℕ} (hij : (i, j) ∈ indexSetL G) (hj3 : 3 ≤ j) :
    (G.induce (cellC G v i j)).IsInducedSubgraphFree (pathGraph 4) := by
  rw [← isCograph_iff_isInducedSubgraphFree]
  exact lemma_3_2_i_isCograph hG hij hj3

/-- **Lemma 3.2(i)** (`\label{Gperfect1}`, `p2p3gem_13.tex:189`), perfection:
If $G$ is a $\text{gem}$-free graph and $(i, j) \in L$ with $j \ge 3$, then
$\langle C_{i,j} \rangle$ is perfect. -/
theorem lemma_3_2_i_isPerfect {G : SimpleGraph V} {v : ℕ → V}
    (hG : IsGemFree G) {i j : ℕ} (hij : (i, j) ∈ indexSetL G) (hj3 : 3 ≤ j) :
    (G.induce (cellC G v i j)).IsPerfect := by
  exact (lemma_3_2_i_isCograph hG hij hj3).isPerfect

/-- **Lemma 3.2(ii)** (`\label{Gadjacency1}`, `p2p3gem_13.tex:191`), edge form:
In a $\text{gem}$-free graph $G$, for $(i, j) \in L$ with $j \ge 3$ and $1 \le l \le \omega(G)$,
if $a, b \in C_{i,j}$ are adjacent and $a v_l \in E(G)$, then $b v_l \in E(G)$. -/
theorem lemma_3_2_ii_adj_of_adj {G : SimpleGraph V} {v : ℕ → V}
    (hG : IsGemFree G) (hv : IsMaxCliqueEnum G v) {i j l : ℕ}
    (hij : (i, j) ∈ indexSetL G) (hj3 : 3 ≤ j)
    (hl1 : 1 ≤ l) (hl2 : l ≤ G.cliqueNum)
    {a b : V} (ha : a ∈ cellC G v i j) (hb : b ∈ cellC G v i j)
    (hab : G.Adj a b) (hal : G.Adj a (v l)) :
    G.Adj b (v l) := by
  by_contra hnbl
  obtain ⟨s, hs1, _, hs_le, hsi, hs_adj⟩ := exists_adj_v_of_three_le (v := v) hij hj3
  rw [mem_indexSetL_iff] at hij
  rw [isGemFree_iff, isInducedSubgraphFree_iff] at hG
  have hsa : G.Adj (v s) a := (hs_adj a ha).symm
  have hsb : G.Adj (v s) b := (hs_adj b hb).symm
  have hsl : s ≠ l := fun h ↦ hnbl (h ▸ hsb.symm)
  have hli : l ≠ i := fun h ↦ not_adj_vi_of_mem_cellC ha (h ▸ hal)
  have hi_le : i ≤ G.cliqueNum := le_of_lt (lt_of_lt_of_le hij.2.1 hij.2.2)
  have hsl_adj : G.Adj (v s) (v l) := hv.adj hs1 hs_le hl1 hl2 hsl
  have hsi_adj : G.Adj (v s) (v i) := hv.adj hs1 hs_le hij.1 hi_le hsi
  have hli_adj : G.Adj (v l) (v i) := hv.adj hl1 hl2 hij.1 hi_le hli
  have emb : gemGraph ↪g G :=
    gemGraphEmbedding hsb hsa hsl_adj hsi_adj hab.symm hal hli_adj
      hnbl (not_adj_vi_of_mem_cellC hb) (not_adj_vi_of_mem_cellC ha)
  exact hG.false emb

private theorem adj_v_of_reachable_induce_cellC {G : SimpleGraph V} {v : ℕ → V}
    (hG : IsGemFree G) (hv : IsMaxCliqueEnum G v) {i j l : ℕ}
    (hij : (i, j) ∈ indexSetL G) (hj3 : 3 ≤ j)
    (hl1 : 1 ≤ l) (hl2 : l ≤ G.cliqueNum)
    {a b : cellC G v i j} (hreach : (G.induce (cellC G v i j)).Reachable a b)
    (hal : G.Adj a.1 (v l)) :
    G.Adj b.1 (v l) := by
  obtain ⟨w⟩ := hreach
  induction w with
  | nil => exact hal
  | @cons x y z hxy _ ih =>
    exact ih (lemma_3_2_ii_adj_of_adj hG hv hij hj3 hl1 hl2 x.2 y.2 hxy hal)

/-- **Lemma 3.2(ii)** (`\label{Gadjacency1}`, `p2p3gem_13.tex:191`), component form:
In a $\text{gem}$-free graph $G$, for $(i, j) \in L$ with $j \ge 3$ and $1 \le l \le \omega(G)$,
if $H$ is a connected component of $\langle C_{i,j} \rangle$ and $a \in V(H)$ satisfies
$a v_l \in E(G)$, then $[V(H), v_l]$ is complete. -/
theorem lemma_3_2_ii_component_isCompleteBetween {G : SimpleGraph V} {v : ℕ → V}
    (hG : IsGemFree G) (hv : IsMaxCliqueEnum G v) {i j l : ℕ}
    (hij : (i, j) ∈ indexSetL G) (hj3 : 3 ≤ j)
    (hl1 : 1 ≤ l) (hl2 : l ≤ G.cliqueNum)
    (H : (G.induce (cellC G v i j)).ConnectedComponent)
    {a : cellC G v i j} (ha : a ∈ H.supp) (hal : G.Adj a.1 (v l)) :
    G.IsCompleteBetween (Subtype.val '' H.supp) {v l} := by
  rintro _ ⟨b, hb, rfl⟩ u hu
  rw [Set.mem_singleton_iff] at hu; subst hu
  have hreach : (G.induce (cellC G v i j)).Reachable a b :=
    ConnectedComponent.exact (ha.trans hb.symm)
  exact adj_v_of_reachable_induce_cellC hG hv hij hj3 hl1 hl2 hreach hal

/-- **Lemma 3.2(iii)** (`\label{GIp}`, `p2p3gem_13.tex:193`), pointwise form:
In a finite $\text{gem}$-free graph $G$, for $(i, j) \in L$ with $j \ge 3$ and
$1 \le l \le \omega(G)$, if $a \in C_{i,j}$ satisfies $a v_l \notin E(G)$, then no vertex
$b \in I_l$ is adjacent to $a$. -/
theorem lemma_3_2_iii_not_adj_of_mem_indepSetI [Finite V] {G : SimpleGraph V} {v : ℕ → V}
    (hG : IsGemFree G) (hv : IsMaxCliqueEnum G v) {i j l : ℕ}
    (hij : (i, j) ∈ indexSetL G) (hj3 : 3 ≤ j)
    (hl1 : 1 ≤ l) (hl2 : l ≤ G.cliqueNum)
    {a b : V} (ha : a ∈ cellC G v i j) (hnal : ¬ G.Adj a (v l))
    (hb : b ∈ indepSetI G v l) :
    ¬ G.Adj a b := by
  intro hab
  obtain ⟨s, hs1, hsj, hs_le, hsi, hs_adj⟩ := exists_adj_v_of_three_le (v := v) hij hj3
  rw [mem_indexSetL_iff] at hij
  rw [isGemFree_iff, isInducedSubgraphFree_iff] at hG
  have hsa : G.Adj (v s) a := (hs_adj a ha).symm
  have hsl : s ≠ l := fun h ↦ hnal (h ▸ hsa.symm)
  have hsb : G.Adj (v s) b := (adj_v_of_mem_indepSetI hb hs1 hs_le hsl).symm
  let k : ℕ := if l = i then j else i
  have hk1 : 1 ≤ k := by
    dsimp [k]; split_ifs
    · exact le_of_lt (lt_of_le_of_lt hij.1 hij.2.1)
    · exact hij.1
  have hk2 : k ≤ G.cliqueNum := by
    dsimp [k]; split_ifs
    · exact hij.2.2
    · exact le_of_lt (lt_of_lt_of_le hij.2.1 hij.2.2)
  have hkl : k ≠ l := by
    dsimp [k]; split_ifs with hli
    · exact ne_of_gt (hli ▸ hij.2.1)
    · exact Ne.symm hli
  have hsk : s ≠ k := by
    dsimp [k]; split_ifs
    · exact ne_of_lt hsj
    · exact hsi
  have hnak : ¬ G.Adj a (v k) := by
    dsimp [k]; split_ifs
    · exact not_adj_vj_of_mem_cellC ha
    · exact not_adj_vi_of_mem_cellC ha
  have hbk : G.Adj b (v k) := adj_v_of_mem_indepSetI hb hk1 hk2 hkl
  have hsk_adj : G.Adj (v s) (v k) := hv.adj hs1 hs_le hk1 hk2 hsk
  have hsl_adj : G.Adj (v s) (v l) := hv.adj hs1 hs_le hl1 hl2 hsl
  have hkl_adj : G.Adj (v k) (v l) := hv.adj hk1 hk2 hl1 hl2 hkl
  have hnbl : ¬ G.Adj b (v l) := not_adj_v_of_mem_indepSetI hv hb
  have emb : gemGraph ↪g G :=
    gemGraphEmbedding hsa hsb hsk_adj hsl_adj hab hbk hkl_adj hnak hnal hnbl
  exact hG.false emb

/-- **Lemma 3.2(iii)** (`\label{GIp}`, `p2p3gem_13.tex:193`):
In a finite $\text{gem}$-free graph $G$, for $(i, j) \in L$ with $j \ge 3$ and
$1 \le l \le \omega(G)$, if $a \in C_{i,j}$ satisfies $a v_l \notin E(G)$, then
$[a, I_l] = \emptyset$. -/
theorem lemma_3_2_iii_isAntiCompleteBetween_indepSetI [Finite V] {G : SimpleGraph V} {v : ℕ → V}
    (hG : IsGemFree G) (hv : IsMaxCliqueEnum G v) {i j l : ℕ}
    (hij : (i, j) ∈ indexSetL G) (hj3 : 3 ≤ j)
    (hl1 : 1 ≤ l) (hl2 : l ≤ G.cliqueNum)
    {a : V} (ha : a ∈ cellC G v i j) (hnal : ¬ G.Adj a (v l)) :
    G.IsAntiCompleteBetween {a} (indepSetI G v l) := by
  intro x hx b hb
  rw [Set.mem_singleton_iff] at hx; subst hx
  exact lemma_3_2_iii_not_adj_of_mem_indepSetI hG hv hij hj3 hl1 hl2 ha hnal hb

private theorem cliqueNum_induce_le_natCard_cliqueSet_sdiff [Finite V] {G : SimpleGraph V}
    {v : ℕ → V} (hv : IsMaxCliqueEnum G v) {i j : ℕ} (hij : (i, j) ∈ indexSetL G)
    {S : Set V} (hS : S ⊆ cellC G v i j)
    (hcomp : ∀ ⦃l : ℕ⦄, 1 ≤ l → l ≤ G.cliqueNum → (∃ s ∈ S, G.Adj s (v l)) →
      ∀ x ∈ S, G.Adj x (v l)) :
    (G.induce S).cliqueNum ≤ Nat.card ↥(cliqueSet G v \ cliqueNeighbors G v S) := by
  classical
  cases nonempty_fintype V
  rw [mem_indexSetL_iff] at hij
  obtain ⟨K, hK⟩ := (G.induce S).exists_isNClique_cliqueNum
  let K_V : Finset V := K.map ⟨Subtype.val, Subtype.val_injective⟩
  let N_F : Finset V := (cliqueNeighbors G v S).toFinset
  let D_F : Finset V := (cliqueSet G v \ cliqueNeighbors G v S).toFinset
  have hdisj_KN : Disjoint K_V N_F := by
    rw [Finset.disjoint_left]
    intro x hxK hxN
    rw [Finset.mem_map] at hxK
    rcases hxK with ⟨⟨y, hyS⟩, _, rfl⟩
    have hyN : y ∈ cliqueNeighbors G v S := Set.mem_toFinset.mp hxN
    exact notMem_cliqueSet_of_mem_cellC (hS hyS) (cliqueNeighbors_subset_cliqueSet G v S hyN)
  have hcl_KN : G.IsClique ((K_V ∪ N_F : Finset V) : Set V) := by
    intro x hx y hy hxy
    simp only [K_V, N_F, Finset.coe_union, Finset.coe_map, Function.Embedding.coeFn_mk,
      Set.coe_toFinset, Set.mem_union, Set.mem_image, Finset.mem_coe] at hx hy
    rcases hx with ⟨a, haK, rfl⟩ | hxN <;> rcases hy with ⟨b, hbK, rfl⟩ | hyN
    · exact hK.1 haK hbK (fun h ↦ hxy (congrArg Subtype.val h))
    · rw [mem_cliqueNeighbors_iff] at hyN
      rcases hyN with ⟨hA, s, hsS, hsl⟩
      rw [mem_cliqueSet_iff] at hA
      rcases hA with ⟨l, ⟨hl1, hl2⟩, rfl⟩
      exact hcomp hl1 hl2 ⟨s, hsS, hsl⟩ a.1 a.2
    · rw [mem_cliqueNeighbors_iff] at hxN
      rcases hxN with ⟨hA, s, hsS, hsl⟩
      rw [mem_cliqueSet_iff] at hA
      rcases hA with ⟨l, ⟨hl1, hl2⟩, rfl⟩
      exact (hcomp hl1 hl2 ⟨s, hsS, hsl⟩ b.1 b.2).symm
    · exact hv.isClique_cliqueSet (cliqueNeighbors_subset_cliqueSet G v S hxN)
        (cliqueNeighbors_subset_cliqueSet G v S hyN) hxy
  have hcard_le : (K_V ∪ N_F).card ≤ G.cliqueNum := hcl_KN.card_le_cliqueNum
  rw [Finset.card_union_of_disjoint hdisj_KN, Finset.card_map, hK.2] at hcard_le
  have hdisj_DN : Disjoint D_F N_F := by
    rw [Finset.disjoint_left]
    intro x hxD hxN
    have hxD' : x ∈ cliqueSet G v \ cliqueNeighbors G v S := Set.mem_toFinset.mp hxD
    have hxN' : x ∈ cliqueNeighbors G v S := Set.mem_toFinset.mp hxN
    exact hxD'.2 hxN'
  have hunion_DN : D_F ∪ N_F = (cliqueSet G v).toFinset := by
    ext x
    simp only [D_F, N_F, Finset.mem_union, Set.mem_toFinset]
    exact ⟨fun h ↦ h.elim And.left (fun hN ↦ cliqueNeighbors_subset_cliqueSet G v S hN),
      fun hA ↦ if hN : x ∈ cliqueNeighbors G v S then Or.inr hN else Or.inl ⟨hA, hN⟩⟩
  have hA_eq : (cliqueSet G v).toFinset = (Finset.Icc 1 G.cliqueNum).image v := by
    ext x
    simp [mem_cliqueSet_iff]
  have hA_card : (cliqueSet G v).toFinset.card = G.cliqueNum := by
    have hω1 : 1 ≤ G.cliqueNum := le_trans hij.1 (le_trans (le_of_lt hij.2.1) hij.2.2)
    rw [hA_eq, Finset.card_image_of_injOn (by simpa [Finset.coe_Icc] using hv.injOn),
      Nat.card_Icc]
    omega
  have hsum_DN : D_F.card + N_F.card = G.cliqueNum := by
    rw [← Finset.card_union_of_disjoint hdisj_DN, hunion_DN, hA_card]
  have hD_card : Nat.card ↥(cliqueSet G v \ cliqueNeighbors G v S) = D_F.card := by
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
  omega

/-- **Lemma 3.2(iv)** (`\label{Gclique1}`, `p2p3gem_13.tex:195`):
In a finite $\text{gem}$-free graph $G$, for $(i, j) \in L$ with $j \ge 3$ and any connected
component $H$ of $\langle C_{i,j} \rangle$, $\omega(H) \le |A \setminus N_A(V(H))|$. -/
theorem lemma_3_2_iv_component_cliqueNum_le [Finite V] {G : SimpleGraph V} {v : ℕ → V}
    (hG : IsGemFree G) (hv : IsMaxCliqueEnum G v) {i j : ℕ}
    (hij : (i, j) ∈ indexSetL G) (hj3 : 3 ≤ j)
    (H : (G.induce (cellC G v i j)).ConnectedComponent) :
    (G.induce (Subtype.val '' H.supp)).cliqueNum ≤
      Nat.card ↥(cliqueSet G v \ cliqueNeighbors G v (Subtype.val '' H.supp)) := by
  refine cliqueNum_induce_le_natCard_cliqueSet_sdiff hv hij ?_ ?_
  · rintro _ ⟨a, _, rfl⟩; exact a.2
  · rintro l hl1 hl2 ⟨_, ⟨a, haH, rfl⟩, hal⟩ x hxS
    exact lemma_3_2_ii_component_isCompleteBetween hG hv hij hj3 hl1 hl2 H haH hal hxS
      (Set.mem_singleton (v l))

/-! ### 4. Lemma 3.3 (`\label{gemlemma}`, `p2p3gem_13.tex:203-268`) -/

/-- **Lemma 3.3(i)** (`\label{Gadjacency}`, `p2p3gem_13.tex:211, 233-241`), pointwise form:
In a $\{P_3 \cup P_2, \text{gem}\}$-free graph $G$, for $(i, j) \in L$ with $j \ge 3$ and
$1 \le \ell \le \omega(G)$, if $a \in C_{i,j}$ satisfies $a v_\ell \in E(G)$, then every
$b \in C'_{i,j}$ satisfies $b v_\ell \in E(G)$. -/
theorem lemma_3_3_i_adj_of_mem_cellCPrime {G : SimpleGraph V} {v : ℕ → V}
    (hG : IsP3UnionP2GemFree G) (hv : IsMaxCliqueEnum G v) {i j ℓ : ℕ}
    (hij : (i, j) ∈ indexSetL G) (hj3 : 3 ≤ j)
    (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ ≤ G.cliqueNum)
    {a b : V} (ha : a ∈ cellC G v i j) (haℓ : G.Adj a (v ℓ))
    (hb : b ∈ cellCPrime G v i j) :
    G.Adj b (v ℓ) := by
  have hGem : IsGemFree G := by
    rw [isGemFree_iff]; exact ((isP3UnionP2GemFree_iff G).mp hG).2
  have hP3 : IsEmpty (p3UnionP2Graph ↪g G) := by
    rw [← isInducedSubgraphFree_iff]; exact ((isP3UnionP2GemFree_iff G).mp hG).1
  rw [mem_cellCPrime_iff] at hb
  rcases hb with ⟨hbC, c, hcC, hbc⟩
  have hℓi : ℓ ≠ i := fun h ↦ not_adj_vi_of_mem_cellC ha (h ▸ haℓ)
  have hℓj : ℓ ≠ j := fun h ↦ not_adj_vj_of_mem_cellC ha (h ▸ haℓ)
  rcases lt_or_gt_of_ne hℓj with hℓ_lt_j | hj_lt_ℓ
  · exact adj_v_of_mem_cellC hbC hℓ1 (le_of_lt hℓ_lt_j) hℓi hℓj
  · by_contra hnbℓ
    have hnab : ¬ G.Adj a b := fun hab ↦
      hnbℓ (lemma_3_2_ii_adj_of_adj hGem hv hij hj3 hℓ1 hℓ2 ha hbC hab haℓ)
    have hncℓ : ¬ G.Adj c (v ℓ) := fun hcℓ ↦
      hnbℓ (lemma_3_2_ii_adj_of_adj hGem hv hij hj3 hℓ1 hℓ2 hcC hbC hbc.symm hcℓ)
    have hnac : ¬ G.Adj a c := fun hac ↦
      hncℓ (lemma_3_2_ii_adj_of_adj hGem hv hij hj3 hℓ1 hℓ2 ha hcC hac haℓ)
    have hij' := mem_indexSetL_iff.mp hij
    have hj1 : 1 ≤ j := le_of_lt (lt_of_le_of_lt hij'.1 hij'.2.1)
    have hℓj_adj : G.Adj (v ℓ) (v j) := hv.adj hℓ1 hℓ2 hj1 hij'.2.2 (ne_of_gt hj_lt_ℓ)
    have ha_ne_vj : a ≠ v j := fun h ↦
      notMem_cliqueSet_of_mem_cellC ha (h ▸ v_mem_cliqueSet v hj1 hij'.2.2)
    have emb : p3UnionP2Graph ↪g G :=
      p3UnionP2GraphEmbedding haℓ hℓj_adj ha_ne_vj (not_adj_vj_of_mem_cellC ha) hbc
        hnab hnac
        (fun h ↦ hnbℓ h.symm) (fun h ↦ hncℓ h.symm)
        (fun h ↦ not_adj_vj_of_mem_cellC hbC h.symm) (fun h ↦ not_adj_vj_of_mem_cellC hcC h.symm)
    exact hP3.false emb

/-- **Lemma 3.3(i)** (`\label{Gadjacency}`, `p2p3gem_13.tex:211`):
In a $\{P_3 \cup P_2, \text{gem}\}$-free graph $G$, for $(i, j) \in L$ with $j \ge 3$ and
$1 \le \ell \le \omega(G)$, if $a \in C_{i,j}$ satisfies $a v_\ell \in E(G)$, then
$[C'_{i,j}, v_\ell]$ is complete. -/
theorem lemma_3_3_i_isCompleteBetween_cellCPrime {G : SimpleGraph V} {v : ℕ → V}
    (hG : IsP3UnionP2GemFree G) (hv : IsMaxCliqueEnum G v) {i j ℓ : ℕ}
    (hij : (i, j) ∈ indexSetL G) (hj3 : 3 ≤ j)
    (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ ≤ G.cliqueNum)
    {a : V} (ha : a ∈ cellC G v i j) (haℓ : G.Adj a (v ℓ)) :
    G.IsCompleteBetween (cellCPrime G v i j) {v ℓ} := by
  intro b hb u hu
  rw [Set.mem_singleton_iff] at hu; subst hu
  exact lemma_3_3_i_adj_of_mem_cellCPrime hG hv hij hj3 hℓ1 hℓ2 ha haℓ hb

/-- **Lemma 3.3(i)** (`\label{Gadjacency}`, `p2p3gem_13.tex:211`), anti-complete consequence:
If $b \in C'_{i,j}$ and $b v_\ell \notin E(G)$ for $1 \le \ell \le \omega(G)$, then
$[C_{i,j}, v_\ell] = \emptyset$. -/
theorem lemma_3_3_i_isAntiCompleteBetween_cellC {G : SimpleGraph V} {v : ℕ → V}
    (hG : IsP3UnionP2GemFree G) (hv : IsMaxCliqueEnum G v) {i j ℓ : ℕ}
    (hij : (i, j) ∈ indexSetL G) (hj3 : 3 ≤ j)
    (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ ≤ G.cliqueNum)
    {b : V} (hb : b ∈ cellCPrime G v i j) (hnbℓ : ¬ G.Adj b (v ℓ)) :
    G.IsAntiCompleteBetween (cellC G v i j) {v ℓ} := by
  intro a ha u hu haℓ
  rw [Set.mem_singleton_iff] at hu; subst hu
  exact hnbℓ (lemma_3_3_i_adj_of_mem_cellCPrime hG hv hij hj3 hℓ1 hℓ2 ha haℓ hb)

/-- **Lemma 3.3(ii)** (`\label{Gclique}`, `p2p3gem_13.tex:215, 252`):
In a finite $\{P_3 \cup P_2, \text{gem}\}$-free graph $G$, for $(i, j) \in L$ with $j \ge 3$,
$\omega(\langle C'_{i,j} \rangle) \le |A \setminus N_A(C'_{i,j})| = |D_{i,j}|$. -/
theorem lemma_3_3_ii_cliqueNum_cellCPrime_le [Finite V] {G : SimpleGraph V} {v : ℕ → V}
    (hG : IsP3UnionP2GemFree G) (hv : IsMaxCliqueEnum G v) {i j : ℕ}
    (hij : (i, j) ∈ indexSetL G) (hj3 : 3 ≤ j) :
    (G.induce (cellCPrime G v i j)).cliqueNum ≤ Nat.card ↥(cellD G v i j) := by
  rw [cellD_def]
  refine cliqueNum_induce_le_natCard_cliqueSet_sdiff hv hij
    (cellCPrime_subset_cellC G v i j) ?_
  rintro ℓ hℓ1 hℓ2 ⟨s, hs, hsℓ⟩ b hb
  exact lemma_3_3_i_adj_of_mem_cellCPrime hG hv hij hj3 hℓ1 hℓ2
    (cellCPrime_subset_cellC G v i j hs) hsℓ hb

private theorem isAntiCompleteBetween_same_first_of_lt {G : SimpleGraph V} {v : ℕ → V}
    (hG : IsGemFree G) (hv : IsMaxCliqueEnum G v) {i j ℓ : ℕ}
    (hij : (i, j) ∈ indexSetL G) (hj3 : 3 ≤ j) (hjℓ : j < ℓ) :
    G.IsAntiCompleteBetween (cellC G v i j) (cellC G v i ℓ) := by
  intro a ha b hb hab
  obtain ⟨s, hs1, hsj, hs_le, hsi, hs_adj⟩ := exists_adj_v_of_three_le (v := v) hij hj3
  rw [mem_indexSetL_iff] at hij
  rw [isGemFree_iff, isInducedSubgraphFree_iff] at hG
  have hsa : G.Adj (v s) a := (hs_adj a ha).symm
  have hsb : G.Adj (v s) b :=
    (adj_v_of_mem_cellC hb hs1 (le_of_lt (lt_trans hsj hjℓ)) hsi (ne_of_lt (lt_trans hsj hjℓ))).symm
  have hj1 : 1 ≤ j := le_of_lt (lt_of_le_of_lt hij.1 hij.2.1)
  have hi_le : i ≤ G.cliqueNum := le_of_lt (lt_of_lt_of_le hij.2.1 hij.2.2)
  have hsj_adj : G.Adj (v s) (v j) := hv.adj hs1 hs_le hj1 hij.2.2 (ne_of_lt hsj)
  have hsi_adj : G.Adj (v s) (v i) := hv.adj hs1 hs_le hij.1 hi_le hsi
  have hji_adj : G.Adj (v j) (v i) := hv.adj hj1 hij.2.2 hij.1 hi_le (ne_of_gt hij.2.1)
  have hbj : G.Adj b (v j) :=
    adj_v_of_mem_cellC hb hj1 (le_of_lt hjℓ) (ne_of_gt hij.2.1) (ne_of_lt hjℓ)
  have emb : gemGraph ↪g G :=
    gemGraphEmbedding hsa hsb hsj_adj hsi_adj hab hbj hji_adj
      (not_adj_vj_of_mem_cellC ha) (not_adj_vi_of_mem_cellC ha) (not_adj_vi_of_mem_cellC hb)
  exact hG.false emb

/-- **Lemma 3.3(iii)** (`\label{cijcil}`, `p2p3gem_13.tex:217, 254-256`), first relation:
In a $\text{gem}$-free graph $G$, for $(i, j), (i, \ell) \in L$ with $j, \ell \ge 3$ and
$j \neq \ell$, $[C_{i,j}, C_{i,\ell}] = \emptyset$. -/
theorem lemma_3_3_iii_isAntiCompleteBetween_same_first {G : SimpleGraph V} {v : ℕ → V}
    (hG : IsGemFree G) (hv : IsMaxCliqueEnum G v) {i j ℓ : ℕ}
    (hij : (i, j) ∈ indexSetL G) (hiℓ : (i, ℓ) ∈ indexSetL G)
    (hj3 : 3 ≤ j) (hℓ3 : 3 ≤ ℓ) (hne : j ≠ ℓ) :
    G.IsAntiCompleteBetween (cellC G v i j) (cellC G v i ℓ) := by
  rcases lt_or_gt_of_ne hne with hjℓ | hℓj
  · exact isAntiCompleteBetween_same_first_of_lt hG hv hij hj3 hjℓ
  · exact (isAntiCompleteBetween_same_first_of_lt hG hv hiℓ hℓ3 hℓj).symm

/-- **Lemma 3.3(iii)** (`\label{cijcil}`, `p2p3gem_13.tex:217, 254-256`), second relation:
In a $\text{gem}$-free graph $G$, for $(i, j), (j, \ell) \in L$ with $j \ge 3$,
$[C_{i,j}, C_{j,\ell}] = \emptyset$. -/
theorem lemma_3_3_iii_isAntiCompleteBetween_chain {G : SimpleGraph V} {v : ℕ → V}
    (hG : IsGemFree G) (hv : IsMaxCliqueEnum G v) {i j ℓ : ℕ}
    (hij : (i, j) ∈ indexSetL G) (hj3 : 3 ≤ j) (hjℓ : j < ℓ) :
    G.IsAntiCompleteBetween (cellC G v i j) (cellC G v j ℓ) := by
  intro a ha b hb hab
  obtain ⟨s, hs1, hsj, hs_le, hsi, hs_adj⟩ := exists_adj_v_of_three_le (v := v) hij hj3
  rw [mem_indexSetL_iff] at hij
  rw [isGemFree_iff, isInducedSubgraphFree_iff] at hG
  have hsa : G.Adj (v s) a := (hs_adj a ha).symm
  have hsb : G.Adj (v s) b :=
    (adj_v_of_mem_cellC hb hs1 (le_of_lt (lt_trans hsj hjℓ))
      (ne_of_lt hsj) (ne_of_lt (lt_trans hsj hjℓ))).symm
  have hj1 : 1 ≤ j := le_of_lt (lt_of_le_of_lt hij.1 hij.2.1)
  have hi_le : i ≤ G.cliqueNum := le_of_lt (lt_of_lt_of_le hij.2.1 hij.2.2)
  have hsi_adj : G.Adj (v s) (v i) := hv.adj hs1 hs_le hij.1 hi_le hsi
  have hsj_adj : G.Adj (v s) (v j) := hv.adj hs1 hs_le hj1 hij.2.2 (ne_of_lt hsj)
  have hij_adj : G.Adj (v i) (v j) := hv.adj hij.1 hi_le hj1 hij.2.2 (ne_of_lt hij.2.1)
  have hbi : G.Adj b (v i) :=
    adj_v_of_mem_cellC hb hij.1 (le_of_lt (lt_trans hij.2.1 hjℓ))
      (ne_of_lt hij.2.1) (ne_of_lt (lt_trans hij.2.1 hjℓ))
  have emb : gemGraph ↪g G :=
    gemGraphEmbedding hsa hsb hsi_adj hsj_adj hab hbi hij_adj
      (not_adj_vi_of_mem_cellC ha) (not_adj_vj_of_mem_cellC ha) (not_adj_vi_of_mem_cellC hb)
  exact hG.false emb

/-- **Lemma 3.3(iii)** (`\label{cijcil}`, `p2p3gem_13.tex:217, 257`), third relation:
In a $\text{gem}$-free graph $G$, for $(i, j) \in L$ with $j \ge 4$ and $k \neq i$,
$[C_{i,j}, C_{k,j}] = \emptyset$. -/
theorem lemma_3_3_iii_isAntiCompleteBetween_same_second {G : SimpleGraph V} {v : ℕ → V}
    (hG : IsGemFree G) (hv : IsMaxCliqueEnum G v) {i j k : ℕ}
    (hij : (i, j) ∈ indexSetL G) (hj4 : 4 ≤ j) (hki : k ≠ i) :
    G.IsAntiCompleteBetween (cellC G v i j) (cellC G v k j) := by
  intro a ha b hb hab
  rw [mem_indexSetL_iff] at hij
  rw [isGemFree_iff, isInducedSubgraphFree_iff] at hG
  let s : ℕ := if 1 ≠ i ∧ 1 ≠ k then 1 else if 2 ≠ i ∧ 2 ≠ k then 2 else 3
  have hs1 : 1 ≤ s := by dsimp [s]; split_ifs <;> omega
  have hsj : s < j := by dsimp [s]; split_ifs <;> omega
  have hsi : s ≠ i := by dsimp [s]; split_ifs <;> omega
  have hsk : s ≠ k := by dsimp [s]; split_ifs <;> omega
  have hs_le : s ≤ G.cliqueNum := le_trans (le_of_lt hsj) hij.2.2
  have hsa : G.Adj (v s) a :=
    (adj_v_of_mem_cellC ha hs1 (le_of_lt hsj) hsi (ne_of_lt hsj)).symm
  have hsb : G.Adj (v s) b :=
    (adj_v_of_mem_cellC hb hs1 (le_of_lt hsj) hsk (ne_of_lt hsj)).symm
  have hj1 : 1 ≤ j := le_of_lt (lt_of_le_of_lt hij.1 hij.2.1)
  have hi_le : i ≤ G.cliqueNum := le_of_lt (lt_of_lt_of_le hij.2.1 hij.2.2)
  have hsi_adj : G.Adj (v s) (v i) := hv.adj hs1 hs_le hij.1 hi_le hsi
  have hsj_adj : G.Adj (v s) (v j) := hv.adj hs1 hs_le hj1 hij.2.2 (ne_of_lt hsj)
  have hij_adj : G.Adj (v i) (v j) := hv.adj hij.1 hi_le hj1 hij.2.2 (ne_of_lt hij.2.1)
  have hbi : G.Adj b (v i) :=
    adj_v_of_mem_cellC hb hij.1 (le_of_lt hij.2.1) hki.symm (ne_of_lt hij.2.1)
  have emb : gemGraph ↪g G :=
    gemGraphEmbedding hsa hsb hsi_adj hsj_adj hab hbi hij_adj
      (not_adj_vi_of_mem_cellC ha) (not_adj_vj_of_mem_cellC ha) (not_adj_vj_of_mem_cellC hb)
  exact hG.false emb

/-- **Lemma 3.3(iv)** (`\label{edgerow}`, `p2p3gem_13.tex:219, 259-262`), first part:
In a $\{P_3 \cup P_2, \text{gem}\}$-free graph $G$, if $(i, j) \in L$ with $j \ge 3$ and
$C'_{i,j} \neq \emptyset$, then for every $\ell > j$, $C_{i,\ell} = \emptyset$ and
$C_{j,\ell} = \emptyset$. -/
theorem lemma_3_3_iv_cellC_eq_empty_of_lt {G : SimpleGraph V} {v : ℕ → V}
    (hG : IsP3UnionP2GemFree G) (hv : IsMaxCliqueEnum G v) {i j ℓ : ℕ}
    (hij : (i, j) ∈ indexSetL G) (hj3 : 3 ≤ j)
    (hne : (cellCPrime G v i j).Nonempty) (hjℓ : j < ℓ) :
    cellC G v i ℓ = ∅ ∧ cellC G v j ℓ = ∅ := by
  have hGem : IsGemFree G := by
    rw [isGemFree_iff]; exact ((isP3UnionP2GemFree_iff G).mp hG).2
  have hP3 : IsEmpty (p3UnionP2Graph ↪g G) := by
    rw [← isInducedSubgraphFree_iff]; exact ((isP3UnionP2GemFree_iff G).mp hG).1
  obtain ⟨a, ha'⟩ := hne
  rw [mem_cellCPrime_iff] at ha'
  rcases ha' with ⟨haC, b, hbC, hab⟩
  have hij' := mem_indexSetL_iff.mp hij
  have hj1 : 1 ≤ j := le_of_lt (lt_of_le_of_lt hij'.1 hij'.2.1)
  have hi_le : i ≤ G.cliqueNum := le_of_lt (lt_of_lt_of_le hij'.2.1 hij'.2.2)
  have hij_adj : G.Adj (v i) (v j) := hv.adj hij'.1 hi_le hj1 hij'.2.2 (ne_of_lt hij'.2.1)
  refine ⟨Set.eq_empty_iff_forall_notMem.mpr fun c hc ↦ ?_,
    Set.eq_empty_iff_forall_notMem.mpr fun c hc ↦ ?_⟩
  · have hcj : G.Adj c (v j) :=
      adj_v_of_mem_cellC hc hj1 (le_of_lt hjℓ) (ne_of_gt hij'.2.1) (ne_of_lt hjℓ)
    have hc_ne_vi : c ≠ v i := fun h ↦
      notMem_cliqueSet_of_mem_cellC hc (h ▸ v_mem_cliqueSet v hij'.1 hi_le)
    have hanti := isAntiCompleteBetween_same_first_of_lt hGem hv hij hj3 hjℓ
    have emb : p3UnionP2Graph ↪g G :=
      p3UnionP2GraphEmbedding hcj hij_adj.symm hc_ne_vi (not_adj_vi_of_mem_cellC hc) hab
        (fun h ↦ hanti haC hc h.symm) (fun h ↦ hanti hbC hc h.symm)
        (fun h ↦ not_adj_vj_of_mem_cellC haC h.symm) (fun h ↦ not_adj_vj_of_mem_cellC hbC h.symm)
        (fun h ↦ not_adj_vi_of_mem_cellC haC h.symm) (fun h ↦ not_adj_vi_of_mem_cellC hbC h.symm)
    exact hP3.false emb
  · have hci : G.Adj c (v i) :=
      adj_v_of_mem_cellC hc hij'.1 (le_of_lt (lt_trans hij'.2.1 hjℓ))
        (ne_of_lt hij'.2.1) (ne_of_lt (lt_trans hij'.2.1 hjℓ))
    have hc_ne_vj : c ≠ v j := fun h ↦
      notMem_cliqueSet_of_mem_cellC hc (h ▸ v_mem_cliqueSet v hj1 hij'.2.2)
    have hanti := lemma_3_3_iii_isAntiCompleteBetween_chain hGem hv hij hj3 hjℓ
    have emb : p3UnionP2Graph ↪g G :=
      p3UnionP2GraphEmbedding hci hij_adj hc_ne_vj (not_adj_vi_of_mem_cellC hc) hab
        (fun h ↦ hanti haC hc h.symm) (fun h ↦ hanti hbC hc h.symm)
        (fun h ↦ not_adj_vi_of_mem_cellC haC h.symm) (fun h ↦ not_adj_vi_of_mem_cellC hbC h.symm)
        (fun h ↦ not_adj_vj_of_mem_cellC haC h.symm) (fun h ↦ not_adj_vj_of_mem_cellC hbC h.symm)
    exact hP3.false emb

/-- **Lemma 3.3(iv)** (`\label{edgerow}`, `p2p3gem_13.tex:219, 263`), second part (repaired with
the sharp condition $3 \le \ell$; see `README.md` (`## Formalization Notes`) and
`lemma_3_3_iv_counterexample` for the counterexample at $i = 1, \ell = 2, j = 3$):
In a $\{P_3 \cup P_2, \text{gem}\}$-free graph $G$, if $(i, j) \in L$ with $C'_{i,j} \neq
\emptyset$, then for every $(i, \ell) \in L$ with $3 \le \ell < j$, $C'_{i,\ell} = \emptyset$. -/
theorem lemma_3_3_iv_cellCPrime_eq_empty_of_lt {G : SimpleGraph V} {v : ℕ → V}
    (hG : IsP3UnionP2GemFree G) (hv : IsMaxCliqueEnum G v) {i j ℓ : ℕ}
    (hiℓ : (i, ℓ) ∈ indexSetL G) (hℓ3 : 3 ≤ ℓ)
    (hne : (cellCPrime G v i j).Nonempty) (hℓj : ℓ < j) :
    cellCPrime G v i ℓ = ∅ := by
  by_contra hne_iℓ
  obtain ⟨a, ha'⟩ := hne
  have haC : a ∈ cellC G v i j := cellCPrime_subset_cellC G v i j ha'
  have hempty := (lemma_3_3_iv_cellC_eq_empty_of_lt hG hv hiℓ hℓ3
    (Set.nonempty_iff_ne_empty.mpr hne_iℓ) hℓj).1
  rw [hempty] at haC
  exact haC

/-- **Lemma 3.3(iv)** (`\label{edgerow}`, `p2p3gem_13.tex:219, 264`), third part:
In a $\{P_3 \cup P_2, \text{gem}\}$-free graph $G$, if $(i, j) \in L$ with $j \ge 4$ and
$C'_{i,j} \neq \emptyset$, then for every $k \neq i$, $C_{k,j} = \emptyset$. -/
theorem lemma_3_3_iv_cellC_eq_empty_same_second {G : SimpleGraph V} {v : ℕ → V}
    (hG : IsP3UnionP2GemFree G) (hv : IsMaxCliqueEnum G v) {i j k : ℕ}
    (hij : (i, j) ∈ indexSetL G) (hj4 : 4 ≤ j)
    (hne : (cellCPrime G v i j).Nonempty) (hki : k ≠ i) :
    cellC G v k j = ∅ := by
  have hGem : IsGemFree G := by
    rw [isGemFree_iff]; exact ((isP3UnionP2GemFree_iff G).mp hG).2
  have hP3 : IsEmpty (p3UnionP2Graph ↪g G) := by
    rw [← isInducedSubgraphFree_iff]; exact ((isP3UnionP2GemFree_iff G).mp hG).1
  obtain ⟨a, ha'⟩ := hne
  rw [mem_cellCPrime_iff] at ha'
  rcases ha' with ⟨haC, b, hbC, hab⟩
  have hij' := mem_indexSetL_iff.mp hij
  have hj1 : 1 ≤ j := le_of_lt (lt_of_le_of_lt hij'.1 hij'.2.1)
  have hi_le : i ≤ G.cliqueNum := le_of_lt (lt_of_lt_of_le hij'.2.1 hij'.2.2)
  have hij_adj : G.Adj (v i) (v j) := hv.adj hij'.1 hi_le hj1 hij'.2.2 (ne_of_lt hij'.2.1)
  refine Set.eq_empty_iff_forall_notMem.mpr fun c hc ↦ ?_
  have hci : G.Adj c (v i) :=
    adj_v_of_mem_cellC hc hij'.1 (le_of_lt hij'.2.1) hki.symm (ne_of_lt hij'.2.1)
  have hc_ne_vj : c ≠ v j := fun h ↦
    notMem_cliqueSet_of_mem_cellC hc (h ▸ v_mem_cliqueSet v hj1 hij'.2.2)
  have hanti := lemma_3_3_iii_isAntiCompleteBetween_same_second hGem hv hij hj4 hki
  have emb : p3UnionP2Graph ↪g G :=
    p3UnionP2GraphEmbedding hci hij_adj hc_ne_vj (not_adj_vj_of_mem_cellC hc) hab
      (fun h ↦ hanti haC hc h.symm) (fun h ↦ hanti hbC hc h.symm)
      (fun h ↦ not_adj_vi_of_mem_cellC haC h.symm) (fun h ↦ not_adj_vi_of_mem_cellC hbC h.symm)
      (fun h ↦ not_adj_vj_of_mem_cellC haC h.symm) (fun h ↦ not_adj_vj_of_mem_cellC hbC h.symm)
  exact hP3.false emb

end

end Papers.arxiv_2305_11757
