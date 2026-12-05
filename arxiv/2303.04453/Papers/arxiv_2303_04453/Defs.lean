module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Bogdan Alecu, Vladimir E. Alekseev, Aistis Atminas, Vadim Lozin, Viktor Zamaraev, "Graph
   parameters, implicit representations and factorial properties", arXiv:2303.04453 (v1),
   https://arxiv.org/abs/2303.04453v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Combinatorics.HereditaryGraph.BipartitePart
public import PaperLib.Combinatorics.HereditaryGraph.ImplicitRepresentation
public import PaperLib.Combinatorics.HereditaryGraph.Speed
public import PaperLib.Combinatorics.SimpleGraph.ChainGraph
public import PaperLib.Combinatorics.SimpleGraph.ChordalBipartite
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import PaperLib.Combinatorics.SimpleGraph.SymmetricDifference
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import PaperLib.Combinatorics.SimpleGraph.VertexCritical
import Mathlib.Tactic.FinCases

/-!
# Forbidden Bipartite Configurations, One-Sided Freeness, and Auxiliary Graph Families

This module formalizes the specific graph families, one-sided forbidden bipartite subgraph
notions, vertex bi-codegree and degree-difference functions, linked chain graphs, and maximal
proper induced subgraphs of $2C_4$ and $2C_4^+$ studied in B. Alecu, V.E. Alekseev, A. Atminas,
V. Lozin, and V. Zamaraev, *Graph parameters, implicit representations and factorial properties*
(`arXiv:2303.04453`). All proofs rely exclusively on standard Lean axioms.

## Main declarations

- `Papers.arxiv_2303_04453.ftpBipartite`, `Papers.arxiv_2303_04453.ftpGraph`,
  `Papers.arxiv_2303_04453.f1tpBipartite`, `Papers.arxiv_2303_04453.f1tpGraph`: the forbidden
  bipartite forests $F_{t,p}$ and $F^1_{t,p}$, together with complement/swap isomorphisms,
  parameter-monotonicity embeddings, tree/acyclicity theorems, and simple-graph bridges.
- `Papers.arxiv_2303_04453.BipartiteNoOneSidedCopy`,
  `Papers.arxiv_2303_04453.IsOneSidedBipartiteFree`,
  `Papers.arxiv_2303_04453.topBiCodegree`, `Papers.arxiv_2303_04453.botBiCodegree`,
  `Papers.arxiv_2303_04453.biCodegree`, `Papers.arxiv_2303_04453.degDiff`: one-sided forbidden
  induced bipartite copies, vertex bi-codegrees in bipartite complements, and degree differences.
- `Papers.arxiv_2303_04453.dkGraph`, `Papers.arxiv_2303_04453.graphQ`,
  `Papers.arxiv_2303_04453.graphA`, `Papers.arxiv_2303_04453.IsLinkedChainGraph`: the
  unicyclic chordal bipartite graphs $D_k$, $Q$, and $A$, their induced containments and chain
  graph properties, and linked chain graphs.
- `Papers.arxiv_2303_04453.twoC4`, `Papers.arxiv_2303_04453.twoC4Plus`,
  `Papers.arxiv_2303_04453.graphX`, `Papers.arxiv_2303_04453.graphY`,
  `Papers.arxiv_2303_04453.graphZ`, `Papers.arxiv_2303_04453.hypercubeSubgraphClass`: the
  chordal bipartite graphs $2C_4$, $2C_4^+$, $X$, $Y$, $Z$, classification of proper induced
  subgraphs of $2C_4$ and $2C_4^+$, pairwise non-isomorphisms, $2K_2$ embeddings, and the
  hypercube induced-subgraph class $\mathcal{Q}$.

## Source correspondence

- `main.tex` lines 181–190, 873–880: `topBiCodegree`, `botBiCodegree`, `biCodegree`,
  `BipartiteNoOneSidedCopy`, `IsOneSidedBipartiteFree`.
- `main.tex` lines 218–263, 795–796, 880 (Figure 1): `ftpBipartite`, `ftpGraph`, `f1tpBipartite`,
  `f1tpGraph`, `ftpBipartiteComplIso`, `isAcyclic_ftpGraph`, `isTree_f1tpGraph`.
- `main.tex` line 509: `degDiff`.
- `main.tex` lines 976–1025 (Figure 2): `IsLinkedChainGraph`, `dkGraph`, `graphQ`, `graphA`.
- `main.tex` lines 1118, 1196–1263 (Figure 4): `hypercubeSubgraphClass`, `twoC4`, `twoC4Plus`,
  `graphX`, `graphY`, `graphZ`, `isIndContained_graphXYZ_of_lt_eight`.
-/

public section

namespace Papers.arxiv_2303_04453

open SimpleGraph

/-! ### 1. Forbidden Bipartite Forests $F_{t,p}$ and $F^1_{t,p}$ -/

section FtpGraphs

/-- The bipartite graph $F_{t,p}$ on top part `Fin 2` and bottom part `Fin t ⊕ Fin p ⊕ Bool`,
consisting of two stars of sizes $t$ and $p$ sharing a common neighbor `.inr (.inr true)` together
with an isolated bottom vertex `.inr (.inr false)`. -/
def ftpBipartite (t p : ℕ) : BipartiteGraph (Fin 2) (Fin t ⊕ Fin p ⊕ Bool) :=
  BipartiteGraph.ofAdj fun a b ↦
    match b with
    | .inl _ => a = 0
    | .inr (.inl _) => a = 1
    | .inr (.inr c) => c = true

theorem ftpBipartite_def (t p : ℕ) :
    ftpBipartite t p = BipartiteGraph.ofAdj fun a b ↦
      match b with
      | .inl _ => a = 0 | .inr (.inl _) => a = 1 | .inr (.inr c) => c = true := by rfl

@[simp, grind =] theorem ftpBipartite_adj_inl (t p : ℕ) (a : Fin 2) (i : Fin t) :
    (ftpBipartite t p).Adj a (.inl i) ↔ a = 0 := by rfl
@[simp, grind =] theorem ftpBipartite_adj_inr_inl (t p : ℕ) (a : Fin 2) (j : Fin p) :
    (ftpBipartite t p).Adj a (.inr (.inl j)) ↔ a = 1 := by rfl
@[simp, grind =] theorem ftpBipartite_adj_inr_inr (t p : ℕ) (a : Fin 2) (c : Bool) :
    (ftpBipartite t p).Adj a (.inr (.inr c)) ↔ c = true := by rfl

instance instDecidableRelFtpBipartiteAdj (t p : ℕ) : DecidableRel (ftpBipartite t p).Adj :=
  fun a b ↦ match b with
    | .inl i => decidable_of_iff (a = 0) (ftpBipartite_adj_inl t p a i).symm
    | .inr (.inl j) => decidable_of_iff (a = 1) (ftpBipartite_adj_inr_inl t p a j).symm
    | .inr (.inr c) => decidable_of_iff (c = true) (ftpBipartite_adj_inr_inr t p a c).symm

theorem ftpBipartite_adj (t p : ℕ) (a : Fin 2) (b : Fin t ⊕ Fin p ⊕ Bool) :
    (ftpBipartite t p).Adj a b ↔
      (a = 0 ∧ ∃ i, b = .inl i) ∨ (a = 1 ∧ ∃ j, b = .inr (.inl j)) ∨ b = .inr (.inr true) := by
  rcases b with i | j | (_ | _) <;> simp

/-- The underlying simple graph on `Fin 2 ⊕ (Fin t ⊕ Fin p ⊕ Bool)` of $F_{t,p}$. -/
def ftpGraph (t p : ℕ) : SimpleGraph (Fin 2 ⊕ (Fin t ⊕ Fin p ⊕ Bool)) :=
  (ftpBipartite t p).toSimpleGraph

theorem ftpGraph_def (t p : ℕ) : ftpGraph t p = (ftpBipartite t p).toSimpleGraph := by rfl

@[simp, grind =] theorem ftpGraph_adj_inl_inr (t p : ℕ) (a : Fin 2) (b : Fin t ⊕ Fin p ⊕ Bool) :
    (ftpGraph t p).Adj (.inl a) (.inr b) ↔ (ftpBipartite t p).Adj a b := by rfl
@[simp, grind =] theorem ftpGraph_adj_inr_inl (t p : ℕ) (b : Fin t ⊕ Fin p ⊕ Bool) (a : Fin 2) :
    (ftpGraph t p).Adj (.inr b) (.inl a) ↔ (ftpBipartite t p).Adj a b := by rfl
@[simp] theorem not_ftpGraph_adj_inl_inl (t p : ℕ) (a₁ a₂ : Fin 2) :
    ¬ (ftpGraph t p).Adj (.inl a₁) (.inl a₂) := by
  rw [ftpGraph_def]; exact BipartiteGraph.toSimpleGraph_adj_inl_inl _ a₁ a₂
@[simp] theorem not_ftpGraph_adj_inr_inr (t p : ℕ) (b₁ b₂ : Fin t ⊕ Fin p ⊕ Bool) :
    ¬ (ftpGraph t p).Adj (.inr b₁) (.inr b₂) := by
  rw [ftpGraph_def]; exact BipartiteGraph.toSimpleGraph_adj_inr_inr _ b₁ b₂

instance instDecidableRelFtpGraphAdj (t p : ℕ) : DecidableRel (ftpGraph t p).Adj := fun x y ↦
  match x, y with
  | .inl a, .inr b => decidable_of_iff _ (ftpGraph_adj_inl_inr t p a b).symm
  | .inr b, .inl a => decidable_of_iff _ (ftpGraph_adj_inr_inl t p b a).symm
  | .inl a₁, .inl a₂ => isFalse (not_ftpGraph_adj_inl_inl t p a₁ a₂)
  | .inr b₁, .inr b₂ => isFalse (not_ftpGraph_adj_inr_inr t p b₁ b₂)

/-- Every underlying simple graph `B.toSimpleGraph` of a bipartite graph is bipartite. -/
theorem isBipartite_toSimpleGraph {A B : Type*} (G : BipartiteGraph A B) :
    G.toSimpleGraph.IsBipartite :=
  ⟨Coloring.mk (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)) fun {x y} h ↦ by
    cases x <;> cases y <;> simp at h ⊢⟩

theorem isBipartite_ftpGraph (t p : ℕ) : (ftpGraph t p).IsBipartite := by
  rw [ftpGraph_def]; exact isBipartite_toSimpleGraph (ftpBipartite t p)

/-- Part-preserving isomorphism between the bipartite complement of $F_{t,p}$ and $F_{p,t}$. -/
def ftpBipartiteComplIso (t p : ℕ) : (ftpBipartite t p).compl.Iso (ftpBipartite p t) where
  topEquiv := Equiv.refl (Fin 2)
  botEquiv :=
    { toFun := fun
        | .inl i => .inr (.inl i) | .inr (.inl j) => .inl j | .inr (.inr c) => .inr (.inr (!c))
      invFun := fun
        | .inl j => .inr (.inl j) | .inr (.inl i) => .inl i | .inr (.inr c) => .inr (.inr (!c))
      left_inv := fun b ↦ by rcases b with i | j | c <;> simp
      right_inv := fun b ↦ by rcases b with j | i | c <;> simp }
  map_rel_iff' := by intro a b; fin_cases a <;> rcases b with i | j | (_ | _) <;> simp

@[simp] theorem ftpBipartiteComplIso_topEquiv_apply (t p : ℕ) (a : Fin 2) :
    (ftpBipartiteComplIso t p).topEquiv a = a := by rfl
@[simp] theorem ftpBipartiteComplIso_botEquiv_inl (t p : ℕ) (i : Fin t) :
    (ftpBipartiteComplIso t p).botEquiv (.inl i) = .inr (.inl i) := by rfl
@[simp] theorem ftpBipartiteComplIso_botEquiv_inr_inl (t p : ℕ) (j : Fin p) :
    (ftpBipartiteComplIso t p).botEquiv (.inr (.inl j)) = .inl j := by rfl
@[simp] theorem ftpBipartiteComplIso_botEquiv_inr_inr (t p : ℕ) (c : Bool) :
    (ftpBipartiteComplIso t p).botEquiv (.inr (.inr c)) = .inr (.inr (!c)) := by rfl

/-- Part-preserving symmetry isomorphism between $F_{t,p}$ and $F_{p,t}$. -/
def ftpBipartiteSymmIso (t p : ℕ) : (ftpBipartite t p).Iso (ftpBipartite p t) where
  topEquiv := Equiv.swap 0 1
  botEquiv :=
    { toFun := fun
        | .inl i => .inr (.inl i) | .inr (.inl j) => .inl j | .inr (.inr c) => .inr (.inr c)
      invFun := fun
        | .inl j => .inr (.inl j) | .inr (.inl i) => .inl i | .inr (.inr c) => .inr (.inr c)
      left_inv := fun b ↦ by rcases b with i | j | c <;> rfl
      right_inv := fun b ↦ by rcases b with j | i | c <;> rfl }
  map_rel_iff' := by intro a b; fin_cases a <;> rcases b with i | j | (_ | _) <;> simp

/-- Graph isomorphism `ftpGraph t p ≃g ftpGraph p t` exchanging $t$ and $p$. -/
def ftpGraphSymmIso (t p : ℕ) : ftpGraph t p ≃g ftpGraph p t :=
  (ftpBipartiteSymmIso t p).toSimpleGraph

/-- Parameter-monotonicity embedding `F_{t₁,p₁} ↪ F_{t₂,p₂}` for `t₁ ≤ t₂` and `p₁ ≤ p₂`. -/
def ftpBipartiteEmbeddingOfLe {t₁ t₂ p₁ p₂ : ℕ} (ht : t₁ ≤ t₂) (hp : p₁ ≤ p₂) :
    (ftpBipartite t₁ p₁).Embedding (ftpBipartite t₂ p₂) where
  topEmbedding := Function.Embedding.refl (Fin 2)
  botEmbedding := Function.Embedding.sumMap (Fin.castLEEmb ht)
    (Function.Embedding.sumMap (Fin.castLEEmb hp) (Function.Embedding.refl Bool))
  map_rel_iff' := by intro a b; rcases b with i | j | c <;> simp

theorem ftpGraph_isIndContained_of_le {t₁ t₂ p₁ p₂ : ℕ} (ht : t₁ ≤ t₂) (hp : p₁ ≤ p₂) :
    ftpGraph t₁ p₁ ⊴ ftpGraph t₂ p₂ := by
  rw [ftpGraph_def, ftpGraph_def]
  exact (ftpBipartiteEmbeddingOfLe ht hp).toSimpleGraph.isIndContained

private lemma ftpGraph_mem_core_of_two_adj {t p : ℕ} {x y z : Fin 2 ⊕ (Fin t ⊕ Fin p ⊕ Bool)}
    (hxy : (ftpGraph t p).Adj x y) (hxz : (ftpGraph t p).Adj x z) (hyz : y ≠ z) :
    x = .inl 0 ∨ x = .inl 1 ∨ x = .inr (.inr (.inr true)) := by
  rcases x with a | (i | j | c)
  · fin_cases a; exacts [Or.inl rfl, Or.inr (Or.inl rfl)]
  · rcases y with ay | _; swap; · exact absurd hxy (not_ftpGraph_adj_inr_inr t p _ _)
    rcases z with az | _; swap; · exact absurd hxz (not_ftpGraph_adj_inr_inr t p _ _)
    simp only [ftpGraph_adj_inr_inl, ftpBipartite_adj_inl] at hxy hxz
    exact absurd (by rw [hxy, hxz]) hyz
  · rcases y with ay | _; swap; · exact absurd hxy (not_ftpGraph_adj_inr_inr t p _ _)
    rcases z with az | _; swap; · exact absurd hxz (not_ftpGraph_adj_inr_inr t p _ _)
    simp only [ftpGraph_adj_inr_inl, ftpBipartite_adj_inr_inl] at hxy hxz
    exact absurd (by rw [hxy, hxz]) hyz
  · cases c; · (rcases y with ay | _ <;> simp at hxy)
    exact Or.inr (Or.inr rfl)

private lemma even_length_walk_ftpGraph {t p : ℕ} :
    ∀ {u v : Fin 2 ⊕ (Fin t ⊕ Fin p ⊕ Bool)} (w : (ftpGraph t p).Walk u v),
      (u.isLeft = v.isLeft ↔ Even w.length) := by
  intro u v w; induction w with
  | nil => simp
  | @cons a b c hab _ ih =>
    rw [Walk.length_cons, Nat.even_add_one, ← ih]
    rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;> simp at hab ⊢

/-- The graph `ftpGraph t p` is acyclic (a forest). -/
theorem isAcyclic_ftpGraph (t p : ℕ) : (ftpGraph t p).IsAcyclic := by
  intro v₀ c hc
  have hlen4 : 4 ≤ c.length := by
    have := hc.three_le_length; obtain ⟨k, hk⟩ := (even_length_walk_ftpGraph c).mp rfl; omega
  rcases c with _ | @⟨_, v₁, _, h01, p₁⟩; · simp at hlen4
  rcases p₁ with _ | @⟨_, v₂, _, h12, p₂⟩; · simp at hlen4
  rcases p₂ with _ | @⟨_, v₃, _, h23, p₃⟩; · simp at hlen4
  rcases p₃ with _ | @⟨_, v₄, _, h34, p₄⟩; · simp at hlen4
  have hnodup_edges := hc.isTrail.edges_nodup
  have hnodup_supp := hc.support_nodup
  have hc1 := ftpGraph_mem_core_of_two_adj h01.symm h12
    (fun heq ↦ by subst heq; simp [Sym2.eq_swap] at hnodup_edges)
  have hc2 := ftpGraph_mem_core_of_two_adj h12.symm h23
    (fun heq ↦ by subst heq; simp [Sym2.eq_swap] at hnodup_edges)
  have hc3 := ftpGraph_mem_core_of_two_adj h23.symm h34
    (fun heq ↦ by subst heq; simp [Sym2.eq_swap] at hnodup_edges)
  have hc4 : v₄ = .inl 0 ∨ v₄ = .inl 1 ∨ v₄ = .inr (.inr (.inr true)) := by
    rcases p₄ with _ | @⟨_, v₅, _, h45, _⟩
    · refine ftpGraph_mem_core_of_two_adj h34.symm h01 fun heq ↦ ?_; subst heq
      simp only [Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false] at hnodup_edges
      exact hnodup_edges.1 (Or.inr (Or.inr Sym2.eq_swap))
    · exact ftpGraph_mem_core_of_two_adj h34.symm h45
        (fun heq ↦ by subst heq; simp [Sym2.eq_swap] at hnodup_edges)
  have hdist : v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₁ ≠ v₄ ∧ v₂ ≠ v₃ ∧ v₂ ≠ v₄ ∧ v₃ ≠ v₄ := by
    rcases p₄ with _ | @⟨_, v₅, _, h45, _⟩ <;>
      simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
        List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup_supp
    · exact ⟨hnodup_supp.1.1, hnodup_supp.1.2.1, hnodup_supp.1.2.2,
        hnodup_supp.2.1.1, hnodup_supp.2.1.2, hnodup_supp.2.2.1⟩
    · exact ⟨hnodup_supp.1.1, hnodup_supp.1.2.1, hnodup_supp.1.2.2.1,
        hnodup_supp.2.1.1, hnodup_supp.2.1.2.1, hnodup_supp.2.2.1.1⟩
  rcases hc1 with rfl | rfl | rfl <;> rcases hc2 with rfl | rfl | rfl <;>
    rcases hc3 with rfl | rfl | rfl <;> rcases hc4 with rfl | rfl | rfl <;> simp at hdist

/-- The bipartite complement of $F_{t,p}$ is also a forest (`IsAcyclic`). -/
theorem isAcyclic_compl_ftpBipartite (t p : ℕ) :
    (ftpBipartite t p).compl.toSimpleGraph.IsAcyclic := by
  have h := isAcyclic_ftpGraph p t; rw [ftpGraph_def] at h
  exact h.comap (ftpBipartiteComplIso t p).toSimpleGraph.toHom
    (ftpBipartiteComplIso t p).toSimpleGraph.injective

/-- The bipartite graph $F^1_{t,p}$ on top part `Fin 2` and bottom part `Fin t ⊕ Fin p ⊕ Unit`,
obtained from $F_{t,p}$ by deleting the isolated vertex. -/
def f1tpBipartite (t p : ℕ) : BipartiteGraph (Fin 2) (Fin t ⊕ Fin p ⊕ Unit) :=
  BipartiteGraph.ofAdj fun a b ↦
    match b with
    | .inl _ => a = 0 | .inr (.inl _) => a = 1 | .inr (.inr _) => True

theorem f1tpBipartite_def (t p : ℕ) :
    f1tpBipartite t p = BipartiteGraph.ofAdj fun a b ↦
      match b with
      | .inl _ => a = 0 | .inr (.inl _) => a = 1 | .inr (.inr _) => True := by rfl

@[simp, grind =] theorem f1tpBipartite_adj_inl (t p : ℕ) (a : Fin 2) (i : Fin t) :
    (f1tpBipartite t p).Adj a (.inl i) ↔ a = 0 := by rfl
@[simp, grind =] theorem f1tpBipartite_adj_inr_inl (t p : ℕ) (a : Fin 2) (j : Fin p) :
    (f1tpBipartite t p).Adj a (.inr (.inl j)) ↔ a = 1 := by rfl
@[simp] theorem f1tpBipartite_adj_inr_inr (t p : ℕ) (a : Fin 2) (u : Unit) :
    (f1tpBipartite t p).Adj a (.inr (.inr u)) := by trivial

instance instDecidableRelF1tpBipartiteAdj (t p : ℕ) : DecidableRel (f1tpBipartite t p).Adj :=
  fun a b ↦ match b with
    | .inl i => decidable_of_iff (a = 0) (f1tpBipartite_adj_inl t p a i).symm
    | .inr (.inl j) => decidable_of_iff (a = 1) (f1tpBipartite_adj_inr_inl t p a j).symm
    | .inr (.inr u) => isTrue (f1tpBipartite_adj_inr_inr t p a u)

theorem f1tpBipartite_adj (t p : ℕ) (a : Fin 2) (b : Fin t ⊕ Fin p ⊕ Unit) :
    (f1tpBipartite t p).Adj a b ↔
      (a = 0 ∧ ∃ i, b = .inl i) ∨ (a = 1 ∧ ∃ j, b = .inr (.inl j)) ∨ b = .inr (.inr ()) := by
  rcases b with i | j | ⟨⟩ <;> simp

/-- The underlying simple graph on `Fin 2 ⊕ (Fin t ⊕ Fin p ⊕ Unit)` of $F^1_{t,p}$. -/
def f1tpGraph (t p : ℕ) : SimpleGraph (Fin 2 ⊕ (Fin t ⊕ Fin p ⊕ Unit)) :=
  (f1tpBipartite t p).toSimpleGraph

theorem f1tpGraph_def (t p : ℕ) : f1tpGraph t p = (f1tpBipartite t p).toSimpleGraph := by rfl

@[simp, grind =] theorem f1tpGraph_adj_inl_inr (t p : ℕ) (a : Fin 2) (b : Fin t ⊕ Fin p ⊕ Unit) :
    (f1tpGraph t p).Adj (.inl a) (.inr b) ↔ (f1tpBipartite t p).Adj a b := by rfl
@[simp, grind =] theorem f1tpGraph_adj_inr_inl (t p : ℕ) (b : Fin t ⊕ Fin p ⊕ Unit) (a : Fin 2) :
    (f1tpGraph t p).Adj (.inr b) (.inl a) ↔ (f1tpBipartite t p).Adj a b := by rfl
@[simp] theorem not_f1tpGraph_adj_inl_inl (t p : ℕ) (a₁ a₂ : Fin 2) :
    ¬ (f1tpGraph t p).Adj (.inl a₁) (.inl a₂) := by
  rw [f1tpGraph_def]; exact BipartiteGraph.toSimpleGraph_adj_inl_inl _ a₁ a₂
@[simp] theorem not_f1tpGraph_adj_inr_inr (t p : ℕ) (b₁ b₂ : Fin t ⊕ Fin p ⊕ Unit) :
    ¬ (f1tpGraph t p).Adj (.inr b₁) (.inr b₂) := by
  rw [f1tpGraph_def]; exact BipartiteGraph.toSimpleGraph_adj_inr_inr _ b₁ b₂

instance instDecidableRelF1tpGraphAdj (t p : ℕ) : DecidableRel (f1tpGraph t p).Adj := fun x y ↦
  match x, y with
  | .inl a, .inr b => decidable_of_iff _ (f1tpGraph_adj_inl_inr t p a b).symm
  | .inr b, .inl a => decidable_of_iff _ (f1tpGraph_adj_inr_inl t p b a).symm
  | .inl a₁, .inl a₂ => isFalse (not_f1tpGraph_adj_inl_inl t p a₁ a₂)
  | .inr b₁, .inr b₂ => isFalse (not_f1tpGraph_adj_inr_inr t p b₁ b₂)

theorem isBipartite_f1tpGraph (t p : ℕ) : (f1tpGraph t p).IsBipartite := by
  rw [f1tpGraph_def]; exact isBipartite_toSimpleGraph (f1tpBipartite t p)

/-- Canonical part-preserving induced embedding of $F^1_{t,p}$ into $F_{t,p}$. -/
def f1tpToFtpEmbedding (t p : ℕ) : (f1tpBipartite t p).Embedding (ftpBipartite t p) where
  topEmbedding := Function.Embedding.refl (Fin 2)
  botEmbedding := Function.Embedding.sumMap (.refl _)
    (Function.Embedding.sumMap (.refl _) ⟨fun _ ↦ true, fun _ _ _ ↦ Subsingleton.elim _ _⟩)
  map_rel_iff' := by
    intro a b; rcases b with i | j | _
    · simp
    · simp
    · simp; rfl

theorem f1tpGraph_isIndContained_ftpGraph (t p : ℕ) : f1tpGraph t p ⊴ ftpGraph t p := by
  rw [f1tpGraph_def, ftpGraph_def]; exact (f1tpToFtpEmbedding t p).toSimpleGraph.isIndContained

/-- Parameter-monotonicity embedding `F^1_{t₁,p₁} ↪ F^1_{t₂,p₂}` for `t₁ ≤ t₂` and `p₁ ≤ p₂`. -/
def f1tpBipartiteEmbeddingOfLe {t₁ t₂ p₁ p₂ : ℕ} (ht : t₁ ≤ t₂) (hp : p₁ ≤ p₂) :
    (f1tpBipartite t₁ p₁).Embedding (f1tpBipartite t₂ p₂) where
  topEmbedding := Function.Embedding.refl (Fin 2)
  botEmbedding := Function.Embedding.sumMap (Fin.castLEEmb ht)
    (Function.Embedding.sumMap (Fin.castLEEmb hp) (Function.Embedding.refl Unit))
  map_rel_iff' := by intro a b; rcases b with i | j | ⟨⟩ <;> simp

theorem f1tpGraph_isIndContained_of_le {t₁ t₂ p₁ p₂ : ℕ} (ht : t₁ ≤ t₂) (hp : p₁ ≤ p₂) :
    f1tpGraph t₁ p₁ ⊴ f1tpGraph t₂ p₂ := by
  rw [f1tpGraph_def, f1tpGraph_def]
  exact (f1tpBipartiteEmbeddingOfLe ht hp).toSimpleGraph.isIndContained

/-- Part-preserving symmetry isomorphism between $F^1_{t,p}$ and $F^1_{p,t}$. -/
def f1tpBipartiteSymmIso (t p : ℕ) : (f1tpBipartite t p).Iso (f1tpBipartite p t) where
  topEquiv := Equiv.swap 0 1
  botEquiv :=
    { toFun := fun
        | .inl i => .inr (.inl i) | .inr (.inl j) => .inl j | .inr (.inr ()) => .inr (.inr ())
      invFun := fun
        | .inl j => .inr (.inl j) | .inr (.inl i) => .inl i | .inr (.inr ()) => .inr (.inr ())
      left_inv := fun b ↦ by rcases b with i | j | ⟨⟩ <;> rfl
      right_inv := fun b ↦ by rcases b with j | i | ⟨⟩ <;> rfl }
  map_rel_iff' := by intro a b; fin_cases a <;> rcases b with i | j | ⟨⟩ <;> simp

/-- Graph isomorphism `f1tpGraph t p ≃g f1tpGraph p t`. -/
def f1tpGraphSymmIso (t p : ℕ) : f1tpGraph t p ≃g f1tpGraph p t :=
  (f1tpBipartiteSymmIso t p).toSimpleGraph

/-- Every `f1tpGraph t p` is a tree. -/
theorem isTree_f1tpGraph (t p : ℕ) : (f1tpGraph t p).IsTree := by
  have hconn : (f1tpGraph t p).Connected := by
    have hr : ∀ x : Fin 2 ⊕ (Fin t ⊕ Fin p ⊕ Unit),
        (f1tpGraph t p).Reachable x (.inr (.inr (.inr ()))) := by
      rintro (a | (i | j | ⟨⟩))
      · exact Adj.reachable (by simp)
      · exact (Adj.reachable (by simp : (f1tpGraph t p).Adj (.inr (.inl i)) (.inl 0))).trans
          (Adj.reachable (by simp))
      · exact (Adj.reachable (by simp : (f1tpGraph t p).Adj (.inr (.inr (.inl j))) (.inl 1))).trans
          (Adj.reachable (by simp))
      · exact Reachable.refl _
    exact ⟨fun x y ↦ (hr x).trans (hr y).symm⟩
  have hacyc : (f1tpGraph t p).IsAcyclic := by
    have h := isAcyclic_ftpGraph t p; rw [ftpGraph_def] at h; rw [f1tpGraph_def]
    exact h.comap (f1tpToFtpEmbedding t p).toSimpleGraph.toHom
      (f1tpToFtpEmbedding t p).toSimpleGraph.injective
  exact ⟨hconn, hacyc⟩

theorem isAcyclic_f1tpGraph (t p : ℕ) : (f1tpGraph t p).IsAcyclic :=
  (isTree_f1tpGraph t p).isAcyclic

theorem isAcyclic_compl_f1tpBipartite (t p : ℕ) :
    (f1tpBipartite t p).compl.toSimpleGraph.IsAcyclic :=
  (isAcyclic_compl_ftpBipartite t p).comap (f1tpToFtpEmbedding t p).compl.toSimpleGraph.toHom
    (f1tpToFtpEmbedding t p).compl.toSimpleGraph.injective

end FtpGraphs

/-! ### 2. One-Sided Forbidden Bipartite Copies, Bi-Codegree, and Degree Difference -/

section OneSidedAndDegrees

/-- A bipartite graph $G = (A_1, B_1, E_1)$ contains no **one-sided copy** of a bipartite graph
$H = (A_2, B_2, E_2)$ if either `G` or `G.swap` omits `H` as a part-preserving induced subgraph. -/
def BipartiteNoOneSidedCopy {A₁ B₁ A₂ B₂ : Type*}
    (G : BipartiteGraph A₁ B₁) (H : BipartiteGraph A₂ B₂) : Prop :=
  G.IsInducedSubgraphFree H ∨ G.swap.IsInducedSubgraphFree H

theorem bipartiteNoOneSidedCopy_def {A₁ B₁ A₂ B₂ : Type*}
    (G : BipartiteGraph A₁ B₁) (H : BipartiteGraph A₂ B₂) :
    BipartiteNoOneSidedCopy G H =
      (G.IsInducedSubgraphFree H ∨ G.swap.IsInducedSubgraphFree H) := by rfl

@[simp, grind =] theorem bipartiteNoOneSidedCopy_iff {A₁ B₁ A₂ B₂ : Type*}
    {G : BipartiteGraph A₁ B₁} {H : BipartiteGraph A₂ B₂} :
    BipartiteNoOneSidedCopy G H ↔
      G.IsInducedSubgraphFree H ∨ G.swap.IsInducedSubgraphFree H := by rfl

theorem bipartiteNoOneSidedCopy_swap_left {A₁ B₁ A₂ B₂ : Type*}
    (G : BipartiteGraph A₁ B₁) (H : BipartiteGraph A₂ B₂) :
    BipartiteNoOneSidedCopy G.swap H ↔ BipartiteNoOneSidedCopy G H := by simp [or_comm]

theorem bipartiteNoOneSidedCopy_swap_right {A₁ B₁ A₂ B₂ : Type*}
    (G : BipartiteGraph A₁ B₁) (H : BipartiteGraph A₂ B₂) :
    BipartiteNoOneSidedCopy G H.swap ↔ BipartiteNoOneSidedCopy G H := by
  rw [bipartiteNoOneSidedCopy_iff, bipartiteNoOneSidedCopy_iff,
    ← BipartiteGraph.isInducedSubgraphFree_swap_iff G.swap H, BipartiteGraph.swap_swap,
    ← BipartiteGraph.isInducedSubgraphFree_swap_iff G H, or_comm]

theorem bipartiteNoOneSidedCopy_compl_iff {A₁ B₁ A₂ B₂ : Type*}
    (G : BipartiteGraph A₁ B₁) (H : BipartiteGraph A₂ B₂) :
    BipartiteNoOneSidedCopy G.compl H.compl ↔ BipartiteNoOneSidedCopy G H := by simp

theorem BipartiteNoOneSidedCopy.of_embedding {A₁ B₁ A₁' B₁' A₂ B₂ : Type*}
    {G : BipartiteGraph A₁ B₁} {G' : BipartiteGraph A₁' B₁'} {H : BipartiteGraph A₂ B₂}
    (h : BipartiteNoOneSidedCopy G' H) (f : G.Embedding G') : BipartiteNoOneSidedCopy G H :=
  h.elim (fun h₁ ↦ Or.inl (h₁.of_embedding f)) (fun h₂ ↦ Or.inr (h₂.of_embedding f.swap))

theorem BipartiteNoOneSidedCopy.induce {A₁ B₁ A₂ B₂ : Type*}
    {G : BipartiteGraph A₁ B₁} {H : BipartiteGraph A₂ B₂}
    (h : BipartiteNoOneSidedCopy G H) (A' : Set A₁) (B' : Set B₁) :
    BipartiteNoOneSidedCopy (G.induce A' B') H :=
  h.of_embedding (BipartiteGraph.Embedding.induce G A' B')

/-- A part-preserving embedding `H.Embedding (BipartiteGraph.betweenParts G A₁ B₁)` into a
disjoint bipartition of `G` induces a simple-graph embedding `H.toSimpleGraph ↪g G`. -/
def embeddingOfBetweenPartsEmbedding {V A₂ B₂ : Type*} {G : SimpleGraph V} {A₁ B₁ : Set V}
    (hbip : G.IsBipartiteWith A₁ B₁) (hdisj : Disjoint A₁ B₁) {H : BipartiteGraph A₂ B₂}
    (f : H.Embedding (BipartiteGraph.betweenParts G A₁ B₁)) : H.toSimpleGraph ↪g G where
  toFun := Sum.elim (fun a ↦ (f.topEmbedding a).1) (fun b ↦ (f.botEmbedding b).1)
  inj' x y hxy := by
    rcases x with a₁ | b₁ <;> rcases y with a₂ | b₂ <;> dsimp at hxy
    · exact congrArg Sum.inl (f.topEmbedding.injective (Subtype.ext hxy))
    · exact (Set.disjoint_left.mp hdisj (f.topEmbedding a₁).2 (hxy ▸ (f.botEmbedding b₂).2)).elim
    · exact (Set.disjoint_left.mp hdisj (f.topEmbedding a₂).2
        (hxy.symm ▸ (f.botEmbedding b₁).2)).elim
    · exact congrArg Sum.inr (f.botEmbedding.injective (Subtype.ext hxy))
  map_rel_iff' := by
    rintro (a₁ | b₁) (a₂ | b₂)
    · refine ⟨fun hadj ↦ False.elim ?_,
        fun h ↦ (BipartiteGraph.toSimpleGraph_adj_inl_inl _ _ _ h).elim⟩
      rcases hbip.mem_of_adj hadj with ⟨_, hm⟩ | ⟨hm, _⟩
      exacts [Set.disjoint_left.mp hdisj (f.topEmbedding a₂).2 hm,
        Set.disjoint_left.mp hdisj (f.topEmbedding a₁).2 hm]
    · exact f.map_rel_iff.trans (BipartiteGraph.toSimpleGraph_adj_inl_inr _ _ _).symm
    · exact G.adj_comm _ _ |>.trans (f.map_rel_iff.trans
        (BipartiteGraph.toSimpleGraph_adj_inr_inl _ _ _).symm)
    · refine ⟨fun hadj ↦ False.elim ?_,
        fun h ↦ (BipartiteGraph.toSimpleGraph_adj_inr_inr _ _ _ h).elim⟩
      rcases hbip.mem_of_adj hadj with ⟨hm, _⟩ | ⟨_, hm⟩
      exacts [Set.disjoint_left.mp hdisj hm (f.botEmbedding b₁).2,
        Set.disjoint_left.mp hdisj hm (f.botEmbedding b₂).2]

/-- A simple graph $G$ is bipartite without a one-sided copy of a bipartite graph $H$ if $V(G)$
admits a bipartition $(A_1, B_1)$ into disjoint independent sets covering $V(G)$ such that the
induced bipartite graph between $A_1$ and $B_1$ contains no one-sided copy of $H$. -/
def IsOneSidedBipartiteFree {V A₂ B₂ : Type*}
    (G : SimpleGraph V) (H : BipartiteGraph A₂ B₂) : Prop :=
  ∃ A₁ B₁ : Set V, G.IsBipartiteWith A₁ B₁ ∧ A₁ ∪ B₁ = Set.univ ∧ Disjoint A₁ B₁ ∧
    BipartiteNoOneSidedCopy (BipartiteGraph.betweenParts G A₁ B₁) H

theorem isOneSidedBipartiteFree_def {V A₂ B₂ : Type*}
    (G : SimpleGraph V) (H : BipartiteGraph A₂ B₂) :
    IsOneSidedBipartiteFree G H = ∃ A₁ B₁ : Set V,
      G.IsBipartiteWith A₁ B₁ ∧ A₁ ∪ B₁ = Set.univ ∧ Disjoint A₁ B₁ ∧
        BipartiteNoOneSidedCopy (BipartiteGraph.betweenParts G A₁ B₁) H := by rfl

@[simp, grind =]
theorem isOneSidedBipartiteFree_iff_exists_betweenParts_free {V A₂ B₂ : Type*}
    {G : SimpleGraph V} {H : BipartiteGraph A₂ B₂} :
    IsOneSidedBipartiteFree G H ↔
      ∃ A₁ B₁ : Set V, G.IsBipartiteWith A₁ B₁ ∧ A₁ ∪ B₁ = Set.univ ∧ Disjoint A₁ B₁ ∧
        (BipartiteGraph.betweenParts G A₁ B₁).IsInducedSubgraphFree H := by
  rw [isOneSidedBipartiteFree_def]
  refine ⟨?_, fun ⟨A₁, B₁, hbip, huniv, hdisj, hfree⟩ ↦ ⟨A₁, B₁, hbip, huniv, hdisj, Or.inl hfree⟩⟩
  rintro ⟨A₁, B₁, hbip, huniv, hdisj, hfree | hswap⟩
  · exact ⟨A₁, B₁, hbip, huniv, hdisj, hfree⟩
  · rw [BipartiteGraph.betweenParts_swap] at hswap
    exact ⟨B₁, A₁, hbip.symm, Set.union_comm A₁ B₁ ▸ huniv, hdisj.symm, hswap⟩

theorem IsOneSidedBipartiteFree.isBipartite {V A₂ B₂ : Type*}
    {G : SimpleGraph V} {H : BipartiteGraph A₂ B₂} (h : IsOneSidedBipartiteFree G H) :
    G.IsBipartite := by
  classical
  obtain ⟨A₁, B₁, hbip, _, _, _⟩ := isOneSidedBipartiteFree_iff_exists_betweenParts_free.mp h
  refine ⟨Coloring.mk (fun v ↦ if v ∈ A₁ then 0 else 1) fun {u v} hadj ↦ ?_⟩
  rcases hbip.mem_of_adj hadj with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · have hnot : v ∉ A₁ := fun hvA ↦ hbip.disjoint.le_bot ⟨hvA, hv⟩; simp [hu, hnot]
  · have hnot : u ∉ A₁ := fun huA ↦ hbip.disjoint.le_bot ⟨huA, hu⟩; simp [hv, hnot]

theorem isOneSidedBipartiteFree_of_isBipartite_of_isInducedSubgraphFree {V A₂ B₂ : Type*}
    {G : SimpleGraph V} {H : BipartiteGraph A₂ B₂} (hbip : G.IsBipartite)
    (hfree : G.IsInducedSubgraphFree H.toSimpleGraph) :
    IsOneSidedBipartiteFree G H := by
  obtain ⟨c⟩ := hbip
  let A₁ : Set V := {v | c v = 0}; let B₁ : Set V := {v | c v ≠ 0}
  have hdisj : Disjoint A₁ B₁ := Set.disjoint_left.mpr fun _ hA hB ↦ hB hA
  have huniv : A₁ ∪ B₁ = Set.univ := Set.ext fun v ↦ ⟨fun _ ↦ trivial, fun _ ↦ em (c v = 0)⟩
  have hbipW : G.IsBipartiteWith A₁ B₁ :=
    { disjoint := hdisj
      mem_of_adj := fun {u v} hadj ↦ by
        by_cases hu : c u = 0
        · exact Or.inl ⟨hu, fun hv ↦ c.valid hadj (hu.trans hv.symm)⟩
        · by_cases hv : c v = 0
          · exact Or.inr ⟨hu, hv⟩
          · exact False.elim (c.valid hadj (by omega)) }
  exact isOneSidedBipartiteFree_iff_exists_betweenParts_free.mpr ⟨A₁, B₁, hbipW, huniv, hdisj,
    (BipartiteGraph.isInducedSubgraphFree_iff _ _).mpr ⟨fun f ↦
      (SimpleGraph.isInducedSubgraphFree_iff G H.toSimpleGraph |>.mp hfree).false
        (embeddingOfBetweenPartsEmbedding hbipW hdisj f)⟩⟩

theorem IsOneSidedBipartiteFree.of_embedding {V W A₂ B₂ : Type*}
    {G : SimpleGraph V} {G' : SimpleGraph W} {H : BipartiteGraph A₂ B₂}
    (h : IsOneSidedBipartiteFree G' H) (f : G ↪g G') : IsOneSidedBipartiteFree G H := by
  rw [isOneSidedBipartiteFree_iff_exists_betweenParts_free] at h ⊢
  obtain ⟨A₁, B₁, hbip, huniv, hdisj, hfree⟩ := h
  refine ⟨f ⁻¹' A₁, f ⁻¹' B₁,
    ⟨hdisj.preimage f, fun {_ _} hadj ↦ hbip.mem_of_adj (f.map_rel_iff.mpr hadj)⟩,
    by rw [← Set.preimage_union, huniv, Set.preimage_univ], hdisj.preimage f, hfree.of_embedding ?_⟩
  exact
    { topEmbedding := ⟨fun a ↦ ⟨f a.1, a.2⟩, fun _ _ heq ↦
        Subtype.ext (f.injective (congrArg Subtype.val heq))⟩
      botEmbedding := ⟨fun b ↦ ⟨f b.1, b.2⟩, fun _ _ heq ↦
        Subtype.ext (f.injective (congrArg Subtype.val heq))⟩
      map_rel_iff' := f.map_rel_iff }

theorem IsOneSidedBipartiteFree.induce {V A₂ B₂ : Type*}
    {G : SimpleGraph V} {H : BipartiteGraph A₂ B₂}
    (h : IsOneSidedBipartiteFree G H) (s : Set V) : IsOneSidedBipartiteFree (G.induce s) H :=
  h.of_embedding (Embedding.induce s)

theorem Iso.isOneSidedBipartiteFree_iff {V W A₂ B₂ : Type*}
    {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') (H : BipartiteGraph A₂ B₂) :
    IsOneSidedBipartiteFree G H ↔ IsOneSidedBipartiteFree G' H :=
  ⟨fun h ↦ h.of_embedding e.symm.toEmbedding, fun h ↦ h.of_embedding e.toEmbedding⟩

theorem IsOneSidedBipartiteFree.mono_right {V A₁ B₁ A₂ B₂ : Type*}
    {G : SimpleGraph V} {H₁ : BipartiteGraph A₁ B₁} {H₂ : BipartiteGraph A₂ B₂}
    (h : IsOneSidedBipartiteFree G H₁) (f : H₁.Embedding H₂) : IsOneSidedBipartiteFree G H₂ := by
  rw [isOneSidedBipartiteFree_iff_exists_betweenParts_free] at h ⊢
  obtain ⟨A, B, hbip, huniv, hdisj, hfree⟩ := h
  exact ⟨A, B, hbip, huniv, hdisj, hfree.mono_right ⟨f⟩⟩

/-- For every bipartite graph `H`, one-sided `H`-freeness is a hereditary graph class. -/
theorem isHereditaryGraphClass_oneSidedBipartiteFree {A₂ B₂ : Type*}
    (H : BipartiteGraph A₂ B₂) :
    IsHereditaryGraphClass (fun ⦃_⦄ G ↦ IsOneSidedBipartiteFree G H) := by
  rw [isHereditaryGraphClass_def, isGraphClass_def]
  exact ⟨fun _ _ _ _ e hG ↦ (Iso.isOneSidedBipartiteFree_iff e H).mp hG,
    fun _ _ s hG ↦ hG.induce s⟩

/-- The **bi-codegree** of a top-part vertex `a : A` in a bipartite graph `G = (A, B, E)`. -/
noncomputable def topBiCodegree {A B : Type*} (G : BipartiteGraph A B) (a : A) : ℕ :=
  (G.compl.topNeighborSet a).ncard

/-- The **bi-codegree** of a bottom-part vertex `b : B` in a bipartite graph `G = (A, B, E)`. -/
noncomputable def botBiCodegree {A B : Type*} (G : BipartiteGraph A B) (b : B) : ℕ :=
  (G.compl.botNeighborSet b).ncard

/-- Unified vertex **bi-codegree** on `A ⊕ B` of a bipartite graph `G = (A, B, E)`. -/
noncomputable def biCodegree {A B : Type*} (G : BipartiteGraph A B) : A ⊕ B → ℕ
  | .inl a => topBiCodegree G a
  | .inr b => botBiCodegree G b

theorem topBiCodegree_def {A B : Type*} (G : BipartiteGraph A B) :
    topBiCodegree G = fun a ↦ (G.compl.topNeighborSet a).ncard := by rfl
theorem botBiCodegree_def {A B : Type*} (G : BipartiteGraph A B) :
    botBiCodegree G = fun b ↦ (G.compl.botNeighborSet b).ncard := by rfl
theorem biCodegree_def {A B : Type*} (G : BipartiteGraph A B) :
    biCodegree G = Sum.elim (topBiCodegree G) (botBiCodegree G) := by ext (a | b) <;> rfl
theorem topBiCodegree_eq_ncard_compl {A B : Type*} (G : BipartiteGraph A B) (a : A) :
    topBiCodegree G a = (G.topNeighborSet a)ᶜ.ncard := by rfl
theorem botBiCodegree_eq_ncard_compl {A B : Type*} (G : BipartiteGraph A B) (b : B) :
    botBiCodegree G b = (G.botNeighborSet b)ᶜ.ncard := by rfl

@[simp, grind =] theorem biCodegree_inl {A B : Type*} (G : BipartiteGraph A B) (a : A) :
    biCodegree G (.inl a) = topBiCodegree G a := by rfl
@[simp, grind =] theorem biCodegree_inr {A B : Type*} (G : BipartiteGraph A B) (b : B) :
    biCodegree G (.inr b) = botBiCodegree G b := by rfl
@[simp] theorem topBiCodegree_compl {A B : Type*} (G : BipartiteGraph A B) (a : A) :
    topBiCodegree G.compl a = (G.topNeighborSet a).ncard := by
  rw [topBiCodegree_def, BipartiteGraph.compl_compl]
@[simp] theorem botBiCodegree_compl {A B : Type*} (G : BipartiteGraph A B) (b : B) :
    botBiCodegree G.compl b = (G.botNeighborSet b).ncard := by
  rw [botBiCodegree_def, BipartiteGraph.compl_compl]
@[simp] theorem topBiCodegree_swap {A B : Type*} (G : BipartiteGraph A B) (b : B) :
    topBiCodegree G.swap b = botBiCodegree G b := by rfl
@[simp] theorem botBiCodegree_swap {A B : Type*} (G : BipartiteGraph A B) (a : A) :
    botBiCodegree G.swap a = topBiCodegree G a := by rfl

theorem topNeighborSet_ncard_add_topBiCodegree {A B : Type*} [Finite B]
    (G : BipartiteGraph A B) (a : A) :
    (G.topNeighborSet a).ncard + topBiCodegree G a = Nat.card B := by
  rw [topBiCodegree_eq_ncard_compl, Set.ncard_add_ncard_compl]

theorem botNeighborSet_ncard_add_botBiCodegree {A B : Type*} [Finite A]
    (G : BipartiteGraph A B) (b : B) :
    (G.botNeighborSet b).ncard + botBiCodegree G b = Nat.card A := by
  rw [botBiCodegree_eq_ncard_compl, Set.ncard_add_ncard_compl]

/-- The **degree difference** $\mathrm{dd}_G(x, y) = |\deg_G(x) - \deg_G(y)|$ between vertices `x`
and `y` of a simple graph `G`. -/
noncomputable def degDiff {V : Type*} (G : SimpleGraph V) (x y : V) : ℕ :=
  Int.natAbs (((G.neighborSet x).ncard : ℤ) - ((G.neighborSet y).ncard : ℤ))

theorem degDiff_def {V : Type*} (G : SimpleGraph V) :
    degDiff G = fun x y ↦
      Int.natAbs (((G.neighborSet x).ncard : ℤ) - ((G.neighborSet y).ncard : ℤ)) := by rfl
theorem degDiff_apply {V : Type*} (G : SimpleGraph V) (x y : V) :
    degDiff G x y =
      Int.natAbs (((G.neighborSet x).ncard : ℤ) - ((G.neighborSet y).ncard : ℤ)) := by rfl

@[simp, grind =] theorem degDiff_self {V : Type*} (G : SimpleGraph V) (x : V) :
    degDiff G x x = 0 := by simp [degDiff_apply]

theorem degDiff_comm {V : Type*} (G : SimpleGraph V) (x y : V) :
    degDiff G x y = degDiff G y x := by
  rw [degDiff_apply, degDiff_apply, ← Int.natAbs_neg, neg_sub]

theorem degDiff_eq_sub_of_le {V : Type*} (G : SimpleGraph V) {x y : V}
    (h : (G.neighborSet y).ncard ≤ (G.neighborSet x).ncard) :
    degDiff G x y = (G.neighborSet x).ncard - (G.neighborSet y).ncard := by
  rw [degDiff_apply]; omega

theorem degDiff_eq_natAbs_ncard_sdiff_sub {V : Type*} [Finite V]
    (G : SimpleGraph V) (x y : V) :
    degDiff G x y = Int.natAbs (((G.neighborSet x \ G.neighborSet y).ncard : ℤ) -
      ((G.neighborSet y \ G.neighborSet x).ncard : ℤ)) := by
  have hx := Set.ncard_inter_add_ncard_sdiff_eq_ncard (G.neighborSet x) (G.neighborSet y)
  have hy : (G.neighborSet x ∩ G.neighborSet y).ncard +
      (G.neighborSet y \ G.neighborSet x).ncard = (G.neighborSet y).ncard := by
    rw [Set.inter_comm]
    exact Set.ncard_inter_add_ncard_sdiff_eq_ncard (G.neighborSet y) (G.neighborSet x)
  rw [degDiff_apply]; omega

theorem degDiff_le_ncard_sdiff {V : Type*} [Finite V] {G : SimpleGraph V} {x y : V}
    (h : (G.neighborSet y).ncard ≤ (G.neighborSet x).ncard) :
    degDiff G x y ≤ (G.neighborSet x \ G.neighborSet y).ncard := by
  have hx := Set.ncard_inter_add_ncard_sdiff_eq_ncard (G.neighborSet x) (G.neighborSet y)
  have hy := Set.inter_comm (G.neighborSet x) (G.neighborSet y) ▸
    Set.ncard_inter_add_ncard_sdiff_eq_ncard (G.neighborSet y) (G.neighborSet x)
  rw [degDiff_eq_sub_of_le G h]; omega

theorem degDiff_le_symmDiffPair_of_not_adj {V : Type*} [Finite V]
    {G : SimpleGraph V} {x y : V} (hxy : ¬ G.Adj x y) :
    degDiff G x y ≤ G.symmDiffPair x y := by
  rw [degDiff_eq_natAbs_ncard_sdiff_sub, G.symmDiffPair_eq_add_ncard_sdiff_of_not_adj hxy]; omega

end OneSidedAndDegrees

/-! ### 3. Unicyclic Chordal Bipartite Graphs $D_k$, $Q$, $A$ and Linked Chain Graphs -/

section UnicyclicAndLinkedChain

/-- The unicyclic chordal bipartite graph $D_k$ on `Fin 4 ⊕ Unit ⊕ Unit ⊕ Fin k`, obtained from
a 4-cycle $(0, 1, 2, 3)$ by attaching one pendant to `0`, one pendant to `1`, and $k$ pendants to
`3`. -/
def dkGraph (k : ℕ) : SimpleGraph (Fin 4 ⊕ Unit ⊕ Unit ⊕ Fin k) where
  Adj u v :=
    match u, v with
    | .inl a, .inl b => (cycleGraph 4).Adj a b
    | .inl a, .inr (.inl ()) | .inr (.inl ()), .inl a => a = 0
    | .inl a, .inr (.inr (.inl ())) | .inr (.inr (.inl ())), .inl a => a = 1
    | .inl a, .inr (.inr (.inr _)) | .inr (.inr (.inr _)), .inl a => a = 3
    | .inr _, .inr _ => False
  symm := ⟨fun u v h ↦ by
    rcases u with a | (⟨⟩ | ⟨⟩ | j) <;> rcases v with b | (⟨⟩ | ⟨⟩ | j')
    · exact Adj.symm h
    all_goals exact h⟩
  loopless := ⟨fun u h ↦ by
    rcases u with a | (⟨⟩ | ⟨⟩ | j)
    · exact (cycleGraph 4).ne_of_adj h rfl
    all_goals exact h⟩

@[simp, grind =] theorem dkGraph_adj_inl_inl (k : ℕ) (a b : Fin 4) :
    (dkGraph k).Adj (.inl a) (.inl b) ↔ (cycleGraph 4).Adj a b := by rfl
@[simp, grind =] theorem dkGraph_adj_inl_pendantZero (k : ℕ) (a : Fin 4) (u : Unit) :
    (dkGraph k).Adj (.inl a) (.inr (.inl u)) ↔ a = 0 := by cases u; rfl
@[simp, grind =] theorem dkGraph_adj_pendantZero_inl (k : ℕ) (u : Unit) (a : Fin 4) :
    (dkGraph k).Adj (.inr (.inl u)) (.inl a) ↔ a = 0 := by cases u; rfl
@[simp, grind =] theorem dkGraph_adj_inl_pendantOne (k : ℕ) (a : Fin 4) (u : Unit) :
    (dkGraph k).Adj (.inl a) (.inr (.inr (.inl u))) ↔ a = 1 := by cases u; rfl
@[simp, grind =] theorem dkGraph_adj_pendantOne_inl (k : ℕ) (u : Unit) (a : Fin 4) :
    (dkGraph k).Adj (.inr (.inr (.inl u))) (.inl a) ↔ a = 1 := by cases u; rfl
@[simp, grind =] theorem dkGraph_adj_inl_pendantThree (k : ℕ) (a : Fin 4) (j : Fin k) :
    (dkGraph k).Adj (.inl a) (.inr (.inr (.inr j))) ↔ a = 3 := by rfl
@[simp, grind =] theorem dkGraph_adj_pendantThree_inl (k : ℕ) (j : Fin k) (a : Fin 4) :
    (dkGraph k).Adj (.inr (.inr (.inr j))) (.inl a) ↔ a = 3 := by rfl
@[simp] theorem not_dkGraph_adj_inr_inr (k : ℕ) (x y : Unit ⊕ Unit ⊕ Fin k) :
    ¬ (dkGraph k).Adj (.inr x) (.inr y) := by
  rcases x with ⟨⟩ | ⟨⟩ | _ <;> rcases y with ⟨⟩ | ⟨⟩ | _ <;> intro h <;> exact h

instance instDecidableRelDkGraphAdj (k : ℕ) : DecidableRel (dkGraph k).Adj := fun u v ↦
  match u, v with
  | .inl a, .inl b => decidable_of_iff _ (dkGraph_adj_inl_inl k a b).symm
  | .inl a, .inr (.inl u) => decidable_of_iff (a = 0) (dkGraph_adj_inl_pendantZero k a u).symm
  | .inr (.inl u), .inl a => decidable_of_iff (a = 0) (dkGraph_adj_pendantZero_inl k u a).symm
  | .inl a, .inr (.inr (.inl u)) =>
      decidable_of_iff (a = 1) (dkGraph_adj_inl_pendantOne k a u).symm
  | .inr (.inr (.inl u)), .inl a =>
      decidable_of_iff (a = 1) (dkGraph_adj_pendantOne_inl k u a).symm
  | .inl a, .inr (.inr (.inr j)) =>
      decidable_of_iff (a = 3) (dkGraph_adj_inl_pendantThree k a j).symm
  | .inr (.inr (.inr j)), .inl a =>
      decidable_of_iff (a = 3) (dkGraph_adj_pendantThree_inl k j a).symm
  | .inr x, .inr y => isFalse (not_dkGraph_adj_inr_inr k x y)

/-- Parameter-monotonicity embedding `dkGraph k₁ ↪g dkGraph k₂` for `k₁ ≤ k₂`. -/
def dkGraphEmbeddingOfLe {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) : dkGraph k₁ ↪g dkGraph k₂ where
  toEmbedding := Function.Embedding.sumMap (.refl _)
    (Function.Embedding.sumMap (.refl _) (Function.Embedding.sumMap (.refl _) (Fin.castLEEmb hk)))
  map_rel_iff' := by
    intro u v
    rcases u with a | (⟨⟩ | ⟨⟩ | j₁) <;> rcases v with b | (⟨⟩ | ⟨⟩ | j₂) <;> simp

theorem dkGraph_isIndContained_of_le {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) : dkGraph k₁ ⊴ dkGraph k₂ :=
  (dkGraphEmbeddingOfLe hk).isIndContained

/-- Every `dkGraph k` is chordal bipartite. -/
theorem isChordalBipartite_dkGraph (k : ℕ) : (dkGraph k).IsChordalBipartite := by
  rw [isChordalBipartite_iff_forall_isInducedSubgraphFree_cycleGraph]
  refine ⟨⟨Coloring.mk
      (fun
        | .inl a => if a.val % 2 = 0 then 0 else 1
        | .inr (.inl ()) => 1 | .inr (.inr (.inl ())) => 0 | .inr (.inr (.inr _)) => 0)
      fun {u v} h ↦ ?_⟩,
    fun m hm ↦ (SimpleGraph.isInducedSubgraphFree_iff _ _).mpr ⟨fun f ↦ ?_⟩⟩
  · have h4 : ∀ x y : Fin 4, (cycleGraph 4).Adj x y →
        (if x.val % 2 = 0 then (0 : Fin 2) else 1) ≠
          (if y.val % 2 = 0 then 0 else 1) := by decide
    have h0 : (if (0 : Fin 4).val % 2 = 0 then (0 : Fin 2) else 1) ≠ 1 := by decide
    have h1 : (if (1 : Fin 4).val % 2 = 0 then (0 : Fin 2) else 1) ≠ 0 := by decide
    have h3 : (if (3 : Fin 4).val % 2 = 0 then (0 : Fin 2) else 1) ≠ 0 := by decide
    rcases u with a | (⟨⟩ | ⟨⟩ | j) <;> rcases v with b | (⟨⟩ | ⟨⟩ | j') <;>
      try exact False.elim (not_dkGraph_adj_inr_inr k _ _ h)
    · exact h4 a b (dkGraph_adj_inl_inl k a b |>.mp h)
    · rw [dkGraph_adj_inl_pendantZero] at h; subst h; exact h0
    · rw [dkGraph_adj_inl_pendantOne] at h; subst h; exact h1
    · rw [dkGraph_adj_inl_pendantThree] at h; subst h; exact h3
    · rw [dkGraph_adj_pendantZero_inl] at h; subst h; exact h0.symm
    · rw [dkGraph_adj_pendantOne_inl] at h; subst h; exact h1.symm
    · rw [dkGraph_adj_pendantThree_inl] at h; subst h; exact h3.symm
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 3 := ⟨m - 3, by omega⟩
    have hpend : ∀ (x : Unit ⊕ Unit ⊕ Fin k) {y z},
        (dkGraph k).Adj (.inr x) y → (dkGraph k).Adj (.inr x) z → y = z := by
      rintro (⟨⟩ | ⟨⟩ | j) (a₁ | _) (a₂ | _) h₁ h₂ <;> simp at h₁ h₂; all_goals simp [h₁, h₂]
    have hinC4 : ∀ i : Fin (n + 3), ∃ a : Fin 4, f i = .inl a := fun i ↦ by
      have hdeg : ((cycleGraph (n + 3)).neighborFinset i).card = 2 := by
        rw [← SimpleGraph.degree, cycleGraph_degree_three_le]
      obtain ⟨j₁, j₂, hjne, heq⟩ := Finset.card_eq_two.mp hdeg
      have hj₁ : j₁ ∈ (cycleGraph (n + 3)).neighborFinset i := heq ▸ Finset.mem_insert_self j₁ {j₂}
      have hj₂ : j₂ ∈ (cycleGraph (n + 3)).neighborFinset i :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j₂)
      rw [mem_neighborFinset] at hj₁ hj₂
      rcases hfi : f i with a | x
      · exact ⟨a, rfl⟩
      · exact absurd (f.injective (hpend x (hfi ▸ f.map_rel_iff.mpr hj₁)
          (hfi ▸ f.map_rel_iff.mpr hj₂))) hjne
    choose g hg using hinC4
    have hginj : Function.Injective g := fun i₁ i₂ heq ↦ f.injective (by rw [hg i₁, hg i₂, heq])
    have hle := Fintype.card_le_of_injective g hginj
    simp only [Fintype.card_fin] at hle; omega

/-- The unicyclic 6-vertex graph $Q$: a 4-cycle $(0, 1, 2, 3)$ with pendants `4` and `5` on `3`. -/
def graphQ : SimpleGraph (Fin 6) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨ (u = 3 ∧ v = 0) ∨ (u = 0 ∧ v = 3) ∨
    (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) ∨ (u = 3 ∧ v = 5) ∨ (u = 5 ∧ v = 3)
  symm := ⟨fun u v h ↦ by fin_cases u <;> fin_cases v <;> revert h <;> decide⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> revert h <;> decide⟩

theorem graphQ_adj_iff (u v : Fin 6) :
    graphQ.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
      (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨ (u = 3 ∧ v = 0) ∨ (u = 0 ∧ v = 3) ∨
      (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) ∨ (u = 3 ∧ v = 5) ∨ (u = 5 ∧ v = 3) := by rfl

instance instDecidableRelGraphQ : DecidableRel graphQ.Adj := fun u v ↦
  decidable_of_iff _ (graphQ_adj_iff u v).symm

/-- Explicit induced embedding `graphQ ↪g dkGraph 2`. -/
def graphQEmbeddingDkTwo : graphQ ↪g dkGraph 2 where
  toFun | 0 => .inl 0 | 1 => .inl 1 | 2 => .inl 2 | 3 => .inl 3
        | 4 => .inr (.inr (.inr 0)) | 5 => .inr (.inr (.inr 1))
  inj' := fun u v h ↦ by fin_cases u <;> fin_cases v <;> revert h <;> decide
  map_rel_iff' := by intro u v; fin_cases u <;> fin_cases v <;> decide

theorem graphQ_isIndContained_dkGraph_two : graphQ ⊴ dkGraph 2 :=
  graphQEmbeddingDkTwo.isIndContained

theorem isChainGraph_graphQ : graphQ.IsChainGraph := by
  rw [isChainGraph_iff_exists_isNestedBipartition]
  refine ⟨({1, 3} : Set (Fin 6)), ({0, 2, 4, 5} : Set (Fin 6)),
    isNestedBipartition_of_left
      { disjoint := Set.disjoint_left.mpr fun x h₁ h₂ ↦ by fin_cases x <;> simp at h₁ h₂
        mem_of_adj := fun {u v} h ↦ by fin_cases u <;> fin_cases v <;> revert h <;> decide }
      (by ext u; fin_cases u <;> decide) fun u₁ hu₁ u₂ hu₂ ↦ ?_⟩
  simp only [SimpleGraph.neighborSet, Set.subset_def, Set.mem_ofPred_eq]
  revert hu₁ hu₂; fin_cases u₁ <;> fin_cases u₂ <;> decide

/-- The unicyclic 6-vertex graph $A$: a 4-cycle $(0, 1, 2, 3)$ with pendant `4` on `0` and `5` on
`1`. -/
def graphA : SimpleGraph (Fin 6) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨ (u = 3 ∧ v = 0) ∨ (u = 0 ∧ v = 3) ∨
    (u = 0 ∧ v = 4) ∨ (u = 4 ∧ v = 0) ∨ (u = 1 ∧ v = 5) ∨ (u = 5 ∧ v = 1)
  symm := ⟨fun u v h ↦ by fin_cases u <;> fin_cases v <;> revert h <;> decide⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> revert h <;> decide⟩

theorem graphA_adj_iff (u v : Fin 6) :
    graphA.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
      (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨ (u = 3 ∧ v = 0) ∨ (u = 0 ∧ v = 3) ∨
      (u = 0 ∧ v = 4) ∨ (u = 4 ∧ v = 0) ∨ (u = 1 ∧ v = 5) ∨ (u = 5 ∧ v = 1) := by rfl

instance instDecidableRelGraphA : DecidableRel graphA.Adj := fun u v ↦
  decidable_of_iff _ (graphA_adj_iff u v).symm

/-- Explicit graph isomorphism `graphA ≃g dkGraph 0`. -/
def graphAIsoDkZero : graphA ≃g dkGraph 0 where
  toFun | 0 => .inl 0 | 1 => .inl 1 | 2 => .inl 2 | 3 => .inl 3
        | 4 => .inr (.inl ()) | 5 => .inr (.inr (.inl ()))
  invFun | .inl 0 => 0 | .inl 1 => 1 | .inl 2 => 2 | .inl 3 => 3
         | .inr (.inl ()) => 4 | .inr (.inr (.inl ())) => 5 | .inr (.inr (.inr j)) => j.elim0
  left_inv := fun u ↦ by fin_cases u <;> rfl
  right_inv := fun v ↦ by
    rcases v with a | (⟨⟩ | ⟨⟩ | j); · (fin_cases a <;> rfl)
    exacts [rfl, rfl, j.elim0]
  map_rel_iff' := by intro u v; fin_cases u <;> fin_cases v <;> decide

theorem nonempty_graphA_iso_dkGraph_zero : Nonempty (graphA ≃g dkGraph 0) := ⟨graphAIsoDkZero⟩

theorem graphA_isIndContained_dkGraph (k : ℕ) : graphA ⊴ dkGraph k :=
  ((dkGraphEmbeddingOfLe (Nat.zero_le k)).comp graphAIsoDkZero.toEmbedding).isIndContained

theorem isChainGraph_graphA : graphA.IsChainGraph := by
  rw [isChainGraph_iff_exists_isNestedBipartition]
  refine ⟨({1, 3, 4} : Set (Fin 6)), ({0, 2, 5} : Set (Fin 6)),
    isNestedBipartition_of_left
      { disjoint := Set.disjoint_left.mpr fun x h₁ h₂ ↦ by fin_cases x <;> simp at h₁ h₂
        mem_of_adj := fun {u v} h ↦ by fin_cases u <;> fin_cases v <;> revert h <;> decide }
      (by ext u; fin_cases u <;> decide) fun u₁ hu₁ u₂ hu₂ ↦ ?_⟩
  simp only [SimpleGraph.neighborSet, Set.subset_def, Set.mem_ofPred_eq]
  revert hu₁ hu₂; fin_cases u₁ <;> fin_cases u₂ <;> decide

/-- A simple graph $G$ is a **linked chain graph** if its vertex set partitions into pairwise
disjoint sets $A, B, C$ such that $G$ is bipartite between $A$ and $B \cup C$, and both
$G[A \cup B]$ and $G[A \cup C]$ are chain graphs. -/
def IsLinkedChainGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ A B C : Set V, Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧ A ∪ (B ∪ C) = Set.univ ∧
    G.IsBipartiteWith A (B ∪ C) ∧ (G.induce (A ∪ B)).IsChainGraph ∧ (G.induce (A ∪ C)).IsChainGraph

theorem isLinkedChainGraph_def {V : Type*} (G : SimpleGraph V) :
    IsLinkedChainGraph G = ∃ A B C : Set V,
      Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧ A ∪ (B ∪ C) = Set.univ ∧
        G.IsBipartiteWith A (B ∪ C) ∧
        (G.induce (A ∪ B)).IsChainGraph ∧ (G.induce (A ∪ C)).IsChainGraph := by rfl

@[simp, grind =] theorem isLinkedChainGraph_iff {V : Type*} {G : SimpleGraph V} :
    IsLinkedChainGraph G ↔ ∃ A B C : Set V,
      Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧ A ∪ (B ∪ C) = Set.univ ∧
        G.IsBipartiteWith A (B ∪ C) ∧
        (G.induce (A ∪ B)).IsChainGraph ∧ (G.induce (A ∪ C)).IsChainGraph := by rfl

theorem IsChainGraph.isLinkedChainGraph {V : Type*} {G : SimpleGraph V} (hG : G.IsChainGraph) :
    IsLinkedChainGraph G := by
  obtain ⟨A, B, hnest⟩ := isChainGraph_iff_exists_isNestedBipartition.mp hG
  exact ⟨A, B, ∅, hnest.disjoint, Set.disjoint_empty A, Set.disjoint_empty B,
    by simpa using hnest.union_eq_univ, by simpa using hnest.isBipartiteWith,
    hG.induce (A ∪ B), hG.induce (A ∪ ∅)⟩

end UnicyclicAndLinkedChain

/-! ### 4. Graphs $2C_4$, $2C_4^+$, $X$, $Y$, $Z$ and Hypercube Class $\mathcal{Q}$ -/

section TwoC4AndHypercubes

/-- The graph $2C_4$ on `Fin 2 × Fin 4` consisting of two vertex-disjoint 4-cycles. -/
def twoC4 : SimpleGraph (Fin 2 × Fin 4) where
  Adj u v := u.1 = v.1 ∧ (cycleGraph 4).Adj u.2 v.2
  symm := ⟨fun _ _ ⟨h₁, h₂⟩ ↦ ⟨h₁.symm, Adj.symm h₂⟩⟩
  loopless := ⟨fun _ ⟨_, h₂⟩ ↦ (cycleGraph 4).ne_of_adj h₂ rfl⟩

@[simp, grind =] theorem twoC4_adj (u v : Fin 2 × Fin 4) :
    twoC4.Adj u v ↔ u.1 = v.1 ∧ (cycleGraph 4).Adj u.2 v.2 := by rfl

instance instDecidableRelTwoC4 : DecidableRel twoC4.Adj := fun u v ↦
  decidable_of_iff _ (twoC4_adj u v).symm

/-- The graph $2C_4^+$ on `Fin 2 × Fin 4` obtained from $2C_4$ by adding edge `(0, 0) -- (1, 0)`. -/
def twoC4Plus : SimpleGraph (Fin 2 × Fin 4) where
  Adj u v := twoC4.Adj u v ∨ (u = (0, 0) ∧ v = (1, 0)) ∨ (u = (1, 0) ∧ v = (0, 0))
  symm := ⟨fun _ _ h ↦ by
    rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl (Adj.symm h)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with h | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact twoC4.ne_of_adj h rfl
    · simp at h
    · simp at h⟩

@[simp, grind =] theorem twoC4Plus_adj (u v : Fin 2 × Fin 4) :
    twoC4Plus.Adj u v ↔
      twoC4.Adj u v ∨ (u = (0, 0) ∧ v = (1, 0)) ∨ (u = (1, 0) ∧ v = (0, 0)) := by rfl

instance instDecidableRelTwoC4Plus : DecidableRel twoC4Plus.Adj := fun u v ↦
  decidable_of_iff _ (twoC4Plus_adj u v).symm

/-- The 7-vertex graph $X$: a 4-cycle $(0, 1, 2, 3)$ with `2 -- 4`, `4 -- 5`, and `4 -- 6`. -/
def graphX : SimpleGraph (Fin 7) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨ (u = 3 ∧ v = 0) ∨ (u = 0 ∧ v = 3) ∨
    (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 2) ∨ (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 4) ∨
    (u = 4 ∧ v = 6) ∨ (u = 6 ∧ v = 4)
  symm := ⟨fun u v h ↦ by fin_cases u <;> fin_cases v <;> revert h <;> decide⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> revert h <;> decide⟩

theorem graphX_adj_iff (u v : Fin 7) :
    graphX.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
      (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨ (u = 3 ∧ v = 0) ∨ (u = 0 ∧ v = 3) ∨
      (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 2) ∨ (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 4) ∨
      (u = 4 ∧ v = 6) ∨ (u = 6 ∧ v = 4) := by rfl

instance instDecidableRelGraphX : DecidableRel graphX.Adj := fun u v ↦
  decidable_of_iff _ (graphX_adj_iff u v).symm

/-- The 7-vertex graph $Y$: disjoint union of a 4-cycle $(0, 1, 2, 3)$ and `4 -- 5 -- 6`. -/
def graphY : SimpleGraph (Fin 7) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨ (u = 3 ∧ v = 0) ∨ (u = 0 ∧ v = 3) ∨
    (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 4) ∨ (u = 5 ∧ v = 6) ∨ (u = 6 ∧ v = 5)
  symm := ⟨fun u v h ↦ by fin_cases u <;> fin_cases v <;> revert h <;> decide⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> revert h <;> decide⟩

theorem graphY_adj_iff (u v : Fin 7) :
    graphY.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
      (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨ (u = 3 ∧ v = 0) ∨ (u = 0 ∧ v = 3) ∨
      (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 4) ∨ (u = 5 ∧ v = 6) ∨ (u = 6 ∧ v = 5) := by rfl

instance instDecidableRelGraphY : DecidableRel graphY.Adj := fun u v ↦
  decidable_of_iff _ (graphY_adj_iff u v).symm

/-- The 7-vertex graph $Z$: a 4-cycle $(0, 1, 2, 3)$ with attached tail `2 -- 4 -- 5 -- 6`. -/
def graphZ : SimpleGraph (Fin 7) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨ (u = 3 ∧ v = 0) ∨ (u = 0 ∧ v = 3) ∨
    (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 2) ∨ (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 4) ∨
    (u = 5 ∧ v = 6) ∨ (u = 6 ∧ v = 5)
  symm := ⟨fun u v h ↦ by fin_cases u <;> fin_cases v <;> revert h <;> decide⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> revert h <;> decide⟩

theorem graphZ_adj_iff (u v : Fin 7) :
    graphZ.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
      (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨ (u = 3 ∧ v = 0) ∨ (u = 0 ∧ v = 3) ∨
      (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 2) ∨ (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 4) ∨
      (u = 5 ∧ v = 6) ∨ (u = 6 ∧ v = 5) := by rfl

instance instDecidableRelGraphZ : DecidableRel graphZ.Adj := fun u v ↦
  decidable_of_iff _ (graphZ_adj_iff u v).symm

/-- Explicit induced embedding `graphY ↪g twoC4` whose image is `{(1, 0)}ᶜ`. -/
def graphYEmbeddingTwoC4 : graphY ↪g twoC4 where
  toFun | 0 => (0, 0) | 1 => (0, 1) | 2 => (0, 2) | 3 => (0, 3)
        | 4 => (1, 1) | 5 => (1, 2) | 6 => (1, 3)
  inj' := fun u v h ↦ by fin_cases u <;> fin_cases v <;> revert h <;> decide
  map_rel_iff' := by intro u v; fin_cases u <;> fin_cases v <;> decide

/-- Explicit induced embedding `graphY ↪g twoC4Plus` whose image is `{(1, 0)}ᶜ`. -/
def graphYEmbeddingTwoC4Plus : graphY ↪g twoC4Plus where
  toFun := graphYEmbeddingTwoC4
  inj' := graphYEmbeddingTwoC4.injective
  map_rel_iff' := by intro u v; fin_cases u <;> fin_cases v <;> decide

/-- Explicit induced embedding `graphX ↪g twoC4Plus` whose image is `{(1, 2)}ᶜ`. -/
def graphXEmbeddingTwoC4Plus : graphX ↪g twoC4Plus where
  toFun | 0 => (0, 2) | 1 => (0, 1) | 2 => (0, 0) | 3 => (0, 3)
        | 4 => (1, 0) | 5 => (1, 1) | 6 => (1, 3)
  inj' := fun u v h ↦ by fin_cases u <;> fin_cases v <;> revert h <;> decide
  map_rel_iff' := by intro u v; fin_cases u <;> fin_cases v <;> decide

/-- Explicit induced embedding `graphZ ↪g twoC4Plus` whose image is `{(1, 3)}ᶜ`. -/
def graphZEmbeddingTwoC4Plus : graphZ ↪g twoC4Plus where
  toFun | 0 => (0, 2) | 1 => (0, 1) | 2 => (0, 0) | 3 => (0, 3)
        | 4 => (1, 0) | 5 => (1, 1) | 6 => (1, 2)
  inj' := fun u v h ↦ by fin_cases u <;> fin_cases v <;> revert h <;> decide
  map_rel_iff' := by intro u v; fin_cases u <;> fin_cases v <;> decide

theorem graphY_isIndContained_twoC4 : graphY ⊴ twoC4 := graphYEmbeddingTwoC4.isIndContained
theorem graphX_isIndContained_twoC4Plus : graphX ⊴ twoC4Plus :=
  graphXEmbeddingTwoC4Plus.isIndContained
theorem graphY_isIndContained_twoC4Plus : graphY ⊴ twoC4Plus :=
  graphYEmbeddingTwoC4Plus.isIndContained
theorem graphZ_isIndContained_twoC4Plus : graphZ ⊴ twoC4Plus :=
  graphZEmbeddingTwoC4Plus.isIndContained

theorem isEmpty_graphX_iso_graphY : IsEmpty (graphX ≃g graphY) := ⟨fun e ↦ by
  have hdeg : graphY.degree (e 2) = 3 := (e.degree_eq 2).trans (by decide)
  exact (by decide : ∀ v : Fin 7, graphY.degree v ≠ 3) (e 2) hdeg⟩

theorem isEmpty_graphX_iso_graphZ : IsEmpty (graphX ≃g graphZ) := ⟨fun e ↦ by
  have h2 : graphZ.degree (e 2) = 3 := (e.degree_eq 2).trans (by decide)
  have h4 : graphZ.degree (e 4) = 3 := (e.degree_eq 4).trans (by decide)
  have huniq : ∀ u v : Fin 7, graphZ.degree u = 3 → graphZ.degree v = 3 → u = v := by decide
  have heq : (2 : Fin 7) = 4 := e.injective (huniq (e 2) (e 4) h2 h4)
  revert heq; decide⟩

theorem isEmpty_graphY_iso_graphZ : IsEmpty (graphY ≃g graphZ) := ⟨fun e ↦ by
  have hdeg : graphY.degree (e.symm 2) = 3 := (e.symm.degree_eq 2).trans (by decide)
  exact (by decide : ∀ v : Fin 7, graphY.degree v ≠ 3) (e.symm 2) hdeg⟩

private def twoC4MoveToOneZero (v₀ : Fin 2 × Fin 4) : twoC4 ≃g twoC4 where
  toFun u := (if v₀.1 = 0 then 1 - u.1 else u.1, u.2 - v₀.2)
  invFun u := (if v₀.1 = 0 then 1 - u.1 else u.1, u.2 + v₀.2)
  left_inv := fun ⟨x, y⟩ ↦ by
    rcases v₀ with ⟨b, i⟩; fin_cases b <;> fin_cases i <;> fin_cases x <;> fin_cases y <;> decide
  right_inv := fun ⟨x, y⟩ ↦ by
    rcases v₀ with ⟨b, i⟩; fin_cases b <;> fin_cases i <;> fin_cases x <;> fin_cases y <;> decide
  map_rel_iff' := by
    rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩; rcases v₀ with ⟨b, i⟩
    fin_cases b <;> fin_cases i <;> fin_cases x₁ <;> fin_cases y₁ <;>
      fin_cases x₂ <;> fin_cases y₂ <;> decide

private def twoC4PlusSwapIso : twoC4Plus ≃g twoC4Plus where
  toFun u := (1 - u.1, u.2)
  invFun u := (1 - u.1, u.2)
  left_inv := fun ⟨x, y⟩ ↦ by fin_cases x <;> fin_cases y <;> decide
  right_inv := fun ⟨x, y⟩ ↦ by fin_cases x <;> fin_cases y <;> decide
  map_rel_iff' := by
    rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
    fin_cases x₁ <;> fin_cases y₁ <;> fin_cases x₂ <;> fin_cases y₂ <;> decide

private def twoC4PlusNegIso : twoC4Plus ≃g twoC4Plus where
  toFun u := (u.1, -u.2)
  invFun u := (u.1, -u.2)
  left_inv u := by simp
  right_inv u := by simp
  map_rel_iff' := by
    rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
    fin_cases x₁ <;> fin_cases y₁ <;> fin_cases x₂ <;> fin_cases y₂ <;> decide

private def liftEmbeddingAvoiding {W V₀ V : Type*} {H : SimpleGraph W} {G₀ : SimpleGraph V₀}
    {G : SimpleGraph V} (φ : G₀ ↪g G) (ψ : V → V₀) (v₀ : V)
    (hψ : ∀ u : V, u ≠ v₀ → φ (ψ u) = u) (f : H ↪g G) (hf : ∀ w : W, f w ≠ v₀) : H ↪g G₀ where
  toFun w := ψ (f w)
  inj' w₁ w₂ heq := f.injective
    ((hψ (f w₁) (hf w₁)).symm.trans ((congrArg φ heq).trans (hψ (f w₂) (hf w₂))))
  map_rel_iff' := by
    intro w₁ w₂; change G₀.Adj (ψ (f w₁)) (ψ (f w₂)) ↔ H.Adj w₁ w₂
    rw [← φ.map_rel_iff, hψ (f w₁) (hf w₁), hψ (f w₂) (hf w₂), f.map_rel_iff]

private lemma exists_missed_vertex_fin2_fin4 {W : Type*} {H : SimpleGraph W}
    {G : SimpleGraph (Fin 2 × Fin 4)} (hcard : Nat.card W < 8) (f : H ↪g G) :
    ∃ v₀ : Fin 2 × Fin 4, ∀ w : W, f w ≠ v₀ := by
  by_contra! hsurj
  have hbij : Function.Bijective f := ⟨f.injective, hsurj⟩
  have heq : Nat.card W = Nat.card (Fin 2 × Fin 4) := Nat.card_congr (Equiv.ofBijective f hbij)
  have h8 : Nat.card (Fin 2 × Fin 4) = 8 := by simp
  omega

theorem isIndContained_graphY_of_lt_eight_of_twoC4 {W : Type*} {H : SimpleGraph W}
    (hcard : Nat.card W < 8) (hH : H ⊴ twoC4) : H ⊴ graphY := by
  obtain ⟨f⟩ := hH; obtain ⟨v₀, hv₀⟩ := exists_missed_vertex_fin2_fin4 hcard f
  let f' : H ↪g twoC4 := (twoC4MoveToOneZero v₀).toEmbedding.comp f
  have hf' : ∀ w : W, f' w ≠ (1, 0) := fun w heq ↦ hv₀ w (by
    have hinv := congrArg (twoC4MoveToOneZero v₀).symm heq
    have rhs : (twoC4MoveToOneZero v₀).symm (1, 0) = v₀ := by
      rcases v₀ with ⟨b, i⟩; fin_cases b <;> fin_cases i <;> decide
    exact ((twoC4MoveToOneZero v₀).symm_apply_apply (f w)).symm.trans (hinv.trans rhs))
  let ψY : Fin 2 × Fin 4 → Fin 7 := fun
    | (0, 0) => 0 | (0, 1) => 1 | (0, 2) => 2 | (0, 3) => 3
    | (1, 0) => 0 | (1, 1) => 4 | (1, 2) => 5 | (1, 3) => 6
  have hψY : ∀ u : Fin 2 × Fin 4, u ≠ (1, 0) → graphYEmbeddingTwoC4 (ψY u) = u := by
    rintro ⟨b, i⟩; fin_cases b <;> fin_cases i <;> decide
  exact (liftEmbeddingAvoiding graphYEmbeddingTwoC4 ψY (1, 0) hψY f' hf').isIndContained

theorem isIndContained_graphXYZ_of_lt_eight_of_twoC4Plus {W : Type*} {H : SimpleGraph W}
    (hcard : Nat.card W < 8) (hH : H ⊴ twoC4Plus) :
    H ⊴ graphX ∨ H ⊴ graphY ∨ H ⊴ graphZ := by
  obtain ⟨f₀⟩ := hH; obtain ⟨⟨b₀, i₀⟩, hv₀⟩ := exists_missed_vertex_fin2_fin4 hcard f₀
  have hex : ∃ (i : Fin 4) (f : H ↪g twoC4Plus), ∀ w : W, f w ≠ (1, i) := by
    fin_cases b₀
    · refine ⟨i₀, twoC4PlusSwapIso.toEmbedding.comp f₀, fun w heq ↦ hv₀ w ?_⟩
      have hinv := congrArg twoC4PlusSwapIso.symm heq
      have rhs : twoC4PlusSwapIso.symm (1, i₀) = (0, i₀) := by fin_cases i₀ <;> decide
      exact (twoC4PlusSwapIso.symm_apply_apply (f₀ w)).symm.trans (hinv.trans rhs)
    · exact ⟨i₀, f₀, hv₀⟩
  obtain ⟨i, f, hf⟩ := hex
  let ψX : Fin 2 × Fin 4 → Fin 7 := fun
    | (0, 2) => 0 | (0, 1) => 1 | (0, 0) => 2 | (0, 3) => 3
    | (1, 0) => 4 | (1, 1) => 5 | (1, 2) => 0 | (1, 3) => 6
  let ψY : Fin 2 × Fin 4 → Fin 7 := fun
    | (0, 0) => 0 | (0, 1) => 1 | (0, 2) => 2 | (0, 3) => 3
    | (1, 0) => 0 | (1, 1) => 4 | (1, 2) => 5 | (1, 3) => 6
  let ψZ : Fin 2 × Fin 4 → Fin 7 := fun
    | (0, 2) => 0 | (0, 1) => 1 | (0, 0) => 2 | (0, 3) => 3
    | (1, 0) => 4 | (1, 1) => 5 | (1, 2) => 6 | (1, 3) => 0
  have hψX : ∀ u : Fin 2 × Fin 4, u ≠ (1, 2) → graphXEmbeddingTwoC4Plus (ψX u) = u := by
    rintro ⟨b, j⟩; fin_cases b <;> fin_cases j <;> decide
  have hψY : ∀ u : Fin 2 × Fin 4, u ≠ (1, 0) → graphYEmbeddingTwoC4Plus (ψY u) = u := by
    rintro ⟨b, j⟩; fin_cases b <;> fin_cases j <;> decide
  have hψZ : ∀ u : Fin 2 × Fin 4, u ≠ (1, 3) → graphZEmbeddingTwoC4Plus (ψZ u) = u := by
    rintro ⟨b, j⟩; fin_cases b <;> fin_cases j <;> decide
  fin_cases i
  · exact Or.inr (Or.inl
      (liftEmbeddingAvoiding graphYEmbeddingTwoC4Plus ψY (1, 0) hψY f hf).isIndContained)
  · let f' : H ↪g twoC4Plus := twoC4PlusNegIso.toEmbedding.comp f
    have hf' : ∀ w : W, f' w ≠ (1, 3) := fun w heq ↦ hf w (by
      have hinv := congrArg twoC4PlusNegIso.symm heq
      have rhs : twoC4PlusNegIso.symm (1, 3) = (1, 1) := by decide
      exact (twoC4PlusNegIso.symm_apply_apply (f w)).symm.trans (hinv.trans rhs))
    exact Or.inr (Or.inr
      (liftEmbeddingAvoiding graphZEmbeddingTwoC4Plus ψZ (1, 3) hψZ f' hf').isIndContained)
  · exact Or.inl
      (liftEmbeddingAvoiding graphXEmbeddingTwoC4Plus ψX (1, 2) hψX f hf).isIndContained
  · exact Or.inr (Or.inr
      (liftEmbeddingAvoiding graphZEmbeddingTwoC4Plus ψZ (1, 3) hψZ f hf).isIndContained)

/-- **Characterization of proper induced subgraphs of $2C_4$ and $2C_4^+$**: every graph `H` on
fewer than 8 vertices that is an induced subgraph of `twoC4` or `twoC4Plus` is an induced subgraph
of `graphX`, `graphY`, or `graphZ`. -/
theorem isIndContained_graphXYZ_of_lt_eight {W : Type*} {H : SimpleGraph W}
    (hcard : Nat.card W < 8) (hH : H ⊴ twoC4 ∨ H ⊴ twoC4Plus) :
    H ⊴ graphX ∨ H ⊴ graphY ∨ H ⊴ graphZ :=
  hH.elim
    (fun h₁ ↦ Or.inr (Or.inl (isIndContained_graphY_of_lt_eight_of_twoC4 hcard h₁)))
    (isIndContained_graphXYZ_of_lt_eight_of_twoC4Plus hcard)

/-- Explicit `2K_2` induced embedding into `graphX` on `{0, 1, 4, 5}`. -/
def twoK2EmbeddingGraphX : twoK2Graph ↪g graphX :=
  twoK2GraphEmbedding (G := graphX) (v₀ := 0) (v₁ := 1) (v₂ := 4) (v₃ := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Explicit `2K_2` induced embedding into `graphY` on `{0, 1, 4, 5}`. -/
def twoK2EmbeddingGraphY : twoK2Graph ↪g graphY :=
  twoK2GraphEmbedding (G := graphY) (v₀ := 0) (v₁ := 1) (v₂ := 4) (v₃ := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Explicit `2K_2` induced embedding into `graphZ` on `{0, 1, 4, 5}`. -/
def twoK2EmbeddingGraphZ : twoK2Graph ↪g graphZ :=
  twoK2GraphEmbedding (G := graphZ) (v₀ := 0) (v₁ := 1) (v₂ := 4) (v₃ := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem IsChainGraph.isInducedSubgraphFree_graphX {V : Type*} {G : SimpleGraph V}
    (hG : G.IsChainGraph) : G.IsInducedSubgraphFree graphX :=
  (SimpleGraph.isInducedSubgraphFree_iff G graphX).mpr
    ⟨fun f ↦ hG.isEmpty_twoK2Graph_embedding.false (f.comp twoK2EmbeddingGraphX)⟩

theorem IsChainGraph.isInducedSubgraphFree_graphY {V : Type*} {G : SimpleGraph V}
    (hG : G.IsChainGraph) : G.IsInducedSubgraphFree graphY :=
  (SimpleGraph.isInducedSubgraphFree_iff G graphY).mpr
    ⟨fun f ↦ hG.isEmpty_twoK2Graph_embedding.false (f.comp twoK2EmbeddingGraphY)⟩

theorem IsChainGraph.isInducedSubgraphFree_graphZ {V : Type*} {G : SimpleGraph V}
    (hG : G.IsChainGraph) : G.IsInducedSubgraphFree graphZ :=
  (SimpleGraph.isInducedSubgraphFree_iff G graphZ).mpr
    ⟨fun f ↦ hG.isEmpty_twoK2Graph_embedding.false (f.comp twoK2EmbeddingGraphZ)⟩

private lemma twoC4Plus_walk_same_fst_of_not_mem {u v : Fin 2 × Fin 4}
    (w : twoC4Plus.Walk u v) (hw : s((0, 0), (1, 0)) ∉ w.edges) :
    u.1 = v.1 ∧ ∀ z ∈ w.support, z.1 = u.1 := by
  induction w with
  | nil => exact ⟨rfl, fun z hz ↦ congrArg Prod.fst (List.mem_singleton.mp hz)⟩
  | @cons a b _ hab _ ih =>
    simp only [Walk.edges_cons, List.mem_cons, not_or] at hw
    have hab1 : a.1 = b.1 := by
      rcases hab with h2 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h2.1
      · exact absurd rfl hw.1
      · exact absurd Sym2.eq_swap hw.1
    refine ⟨hab1.trans (ih hw.2).1, fun z hz ↦ ?_⟩
    rcases List.mem_cons.mp hz with rfl | hz'
    · rfl
    · exact ((ih hw.2).2 z hz').trans hab1.symm

private lemma twoC4Plus_walk_fst_ne_of_mem_nodup {u v : Fin 2 × Fin 4}
    (w : twoC4Plus.Walk u v) (hnodup : w.edges.Nodup) (hmem : s((0, 0), (1, 0)) ∈ w.edges) :
    u.1 ≠ v.1 := by
  induction w with
  | nil => simp at hmem
  | @cons a b d hab rest ih =>
    simp only [Walk.edges_cons, List.nodup_cons, List.mem_cons] at hnodup hmem
    by_cases heq : s(a, b) = s((0, 0), (1, 0))
    · have hb : b.1 = d.1 := (twoC4Plus_walk_same_fst_of_not_mem rest (heq ▸ hnodup.1)).1
      rcases hab with h2 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exfalso; rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at h2
      · rw [← hb]; decide
      · rw [← hb]; decide
    · have hab1 : a.1 = b.1 := by
        rcases hab with h2 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h2.1
        · exact absurd rfl heq
        · exact absurd Sym2.eq_swap heq
      rw [hab1]; exact ih hnodup.2 (hmem.resolve_left (Ne.symm heq))

/-- The graph `twoC4Plus` is chordal bipartite. -/
theorem isChordalBipartite_twoC4Plus : twoC4Plus.IsChordalBipartite := by
  rw [isChordalBipartite_iff_forall_isInducedSubgraphFree_cycleGraph]
  refine ⟨⟨Coloring.mk (fun u ↦ if (u.1.val + u.2.val) % 2 = 0 then 0 else 1) fun {u v} h ↦ ?_⟩,
    fun m hm ↦ (SimpleGraph.isInducedSubgraphFree_iff _ _).mpr ⟨fun f ↦ ?_⟩⟩
  · rcases u with ⟨x₁, y₁⟩; rcases v with ⟨x₂, y₂⟩
    fin_cases x₁ <;> fin_cases y₁ <;> fin_cases x₂ <;> fin_cases y₂ <;> revert h <;> decide
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 3 := ⟨m - 3, by omega⟩
    let c := (cycleGraph.cycle n).map f.toHom
    have hc : c.IsCycle := cycleGraph.isCycle_cycle.map f.injective
    have hnotmem : s((0, 0), (1, 0)) ∉ c.edges := fun hmem ↦
      twoC4Plus_walk_fst_ne_of_mem_nodup c hc.isTrail.edges_nodup hmem rfl
    have hside : ∀ i : Fin (n + 3), (f i).1 = (f 0).1 := fun i ↦
      (twoC4Plus_walk_same_fst_of_not_mem c hnotmem).2 (f i)
        (Walk.support_map f.toHom _ ▸ List.mem_map_of_mem (cycleGraph.mem_support_cycle i))
    have hinj2 : Function.Injective (fun i : Fin (n + 3) ↦ (f i).2) := fun i₁ i₂ heq ↦
      f.injective (Prod.ext ((hside i₁).trans (hside i₂).symm) heq)
    have hle := Fintype.card_le_of_injective _ hinj2
    simp only [Fintype.card_fin] at hle; omega

/-- The graph `twoC4` is chordal bipartite. -/
theorem isChordalBipartite_twoC4 : twoC4.IsChordalBipartite := by
  rw [isChordalBipartite_iff_forall_isInducedSubgraphFree_cycleGraph]
  refine ⟨⟨Coloring.mk (fun u ↦ if u.2.val % 2 = 0 then 0 else 1) fun {u v} h ↦ ?_⟩,
    fun m hm ↦ (SimpleGraph.isInducedSubgraphFree_iff _ _).mpr ⟨fun f ↦ ?_⟩⟩
  · rcases u with ⟨x₁, y₁⟩; rcases v with ⟨x₂, y₂⟩
    fin_cases x₁ <;> fin_cases y₁ <;> fin_cases x₂ <;> fin_cases y₂ <;> revert h <;> decide
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 3 := ⟨m - 3, by omega⟩
    have hwalk : ∀ {a b : Fin (n + 3)}, (cycleGraph (n + 3)).Walk a b → (f a).1 = (f b).1 := by
      intro a b q; induction q with
      | nil => rfl
      | @cons _ _ _ hxy _ ih => exact ((f.map_rel_iff.mpr hxy).1).trans ih
    have hside : ∀ i : Fin (n + 3), (f i).1 = (f 0).1 := fun i ↦
      hwalk ((connected_cycleGraph_add_one (n := n + 2)).preconnected i 0).some
    have hinj2 : Function.Injective (fun i : Fin (n + 3) ↦ (f i).2) := fun i₁ i₂ heq ↦
      f.injective (Prod.ext ((hside i₁).trans (hside i₂).symm) heq)
    have hle := Fintype.card_le_of_injective _ hinj2
    simp only [Fintype.card_fin] at hle; omega

theorem isChordalBipartite_graphX : graphX.IsChordalBipartite :=
  isChordalBipartite_twoC4Plus.of_embedding graphXEmbeddingTwoC4Plus

theorem isChordalBipartite_graphY : graphY.IsChordalBipartite :=
  isChordalBipartite_twoC4.of_embedding graphYEmbeddingTwoC4

theorem isChordalBipartite_graphZ : graphZ.IsChordalBipartite :=
  isChordalBipartite_twoC4Plus.of_embedding graphZEmbeddingTwoC4Plus

/-- The hereditary class $\mathcal{Q}$ of all simple graphs isomorphic to induced subgraphs of
hypercubes $Q_m$. -/
def hypercubeSubgraphClass : GraphClass :=
  fun ⦃_⦄ G ↦ ∃ m : ℕ, Nonempty (G ↪g hypercubeGraph m)

theorem hypercubeSubgraphClass_def :
    hypercubeSubgraphClass = fun ⦃_⦄ G ↦ ∃ m : ℕ, Nonempty (G ↪g hypercubeGraph m) := by rfl

@[simp, grind =] theorem hypercubeSubgraphClass_apply {V : Type} (G : SimpleGraph V) :
    hypercubeSubgraphClass G ↔ ∃ m : ℕ, Nonempty (G ↪g hypercubeGraph m) := by rfl

theorem isHereditaryGraphClass_hypercubeSubgraphClass :
    IsHereditaryGraphClass hypercubeSubgraphClass :=
  SimpleGraph.isHereditaryGraphClass_hypercubeSubgraphClass

theorem hypercubeSubgraphSmallConjecture_iff_isSmall :
    HypercubeSubgraphSmallConjecture ↔ IsSmallGraphClass hypercubeSubgraphClass :=
  SimpleGraph.hypercubeSubgraphSmallConjecture_iff

end TwoC4AndHypercubes

end Papers.arxiv_2303_04453
