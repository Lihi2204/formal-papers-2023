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

public import PaperLib.Combinatorics.HereditaryGraph.NearOptimal
public import PaperLib.NumberTheory.PseudoCographsPolar.PolarGraph

/-!
# Definitions and Vertex Partition for $\{P_3 \cup P_2, \text{gem}\}$-Free Graphs

This module formalizes the foundational definitions from Section 1 (`\label{intro}`,
`p2p3gem_13.tex:48-126`) and Section 2 (`p2p3gem_13.tex:129-146`) of Athmakoori Prashant,
S. Francis Raj, and M. Gokulnath, *"Linear $\chi$-binding functions for
$\{P_3\cup P_2, gem\}$-free graphs"* (`arXiv:2305.11757v1`):

1. **Forbidden induced subgraphs and Figure 1** (`p2p3gem_13.tex:44-110`):
   - `p3UnionP2Graph`: the disjoint union $P_3 \cup P_2$ (`pathGraph 3 ⊕g pathGraph 2`), with
     explicit 5-vertex induced embedding constructor `p3UnionP2GraphEmbedding`.
   - `gemGraph`: the gem graph $K_1 + P_4$ (`(⊤ : SimpleGraph (Fin 1)).join (pathGraph 4)`), with
     explicit 5-vertex induced embedding constructor `gemGraphEmbedding` and induced containment
     `diamondGraphEmbeddingGemGraph : SimpleGraph.diamondGraph ↪g gemGraph`.
   - `hvnGraph`: the 5-vertex graph $HVN$ from Figure 1.
   - Induced-freeness predicates `IsP3UnionP2Free`, `IsGemFree`, `IsP3UnionP2GemFree`,
     `IsP3UnionP2DiamondFree`, and the special-linear $\chi$-binding predicate
     `IsSpecialLinearChiBound` (`p2p3gem_13.tex:86`). Pair $\chi$-boundedness uses the canonical
     `SimpleGraph.FreePairGraphClass`, `SimpleGraph.IsChiBoundedClassWith`, and
     `SimpleGraph.IsChiBoundedClass` from `PaperLib.Combinatorics.HereditaryGraph.NearOptimal`,
     and Conjecture 1.1 (`p2p3gem_13.tex:93-95`) uses `SimpleGraph.GyarfasSumnerConjecture` and
     its forest equivalence `SimpleGraph.gyarfasSumnerConjecture_iff_forall_isAcyclic`.
2. **Wagon–Bharathi–Choudum vertex partition** (`p2p3gem_13.tex:131-146`):
   - Maximum clique enumeration $A = \{v_1, v_2, \ldots, v_\omega\}$ (`IsMaxCliqueEnum`,
     `cliqueSet`), the index set $L = \{(i, j) : 1 \le i < j \le \omega(G)\}$ (`indexSetL`), and
     the lexicographic order $<_L$ (`lexLt`).
   - The vertex partition cells $C_{i,j}$ (`cellC`), $I_k$ (`indepSetI`), $C'_{i,j}$
     (`cellCPrime`), $N_A(S)$ (`cliqueNeighbors`), and $D_{i,j} = A \setminus N_A(C'_{i,j})$
     (`cellD`), together with their structural partition and maximality lemmas.
-/

public section

namespace Papers.arxiv_2305_11757

open SimpleGraph

variable {V W : Type*}

/-! ### 1. Forbidden Subgraphs, Figure 1, and Conjecture 1.1 -/

/-- The graph $P_3 \cup P_2$ on `Fin 3 ⊕ Fin 2`, defined as the disjoint union
`pathGraph 3 ⊕g pathGraph 2` (`p2p3gem_13.tex:44, 53`). -/
@[expose]
def p3UnionP2Graph : SimpleGraph (Fin 3 ⊕ Fin 2) :=
  pathGraph 3 ⊕g pathGraph 2

theorem p3UnionP2Graph_def : p3UnionP2Graph = (pathGraph 3 ⊕g pathGraph 2) := by rfl

instance instDecidableRelP3UnionP2GraphAdj : DecidableRel p3UnionP2Graph.Adj
  | .inl u, .inl v => inferInstanceAs (Decidable ((pathGraph 3).Adj u v))
  | .inr u, .inr v => inferInstanceAs (Decidable ((pathGraph 2).Adj u v))
  | .inl u, .inr v => isFalse (not_adj_sum_inl_inr u v)
  | .inr u, .inl v => isFalse (fun h ↦ not_adj_sum_inl_inr v u h.symm)

@[simp]
theorem p3UnionP2Graph_adj_inl {u v : Fin 3} :
    p3UnionP2Graph.Adj (.inl u) (.inl v) ↔ (pathGraph 3).Adj u v := by exact sum_adj_inl

@[simp]
theorem p3UnionP2Graph_adj_inr {u v : Fin 2} :
    p3UnionP2Graph.Adj (.inr u) (.inr v) ↔ (pathGraph 2).Adj u v := by exact sum_adj_inr

@[simp]
theorem not_p3UnionP2Graph_adj_inl_inr (u : Fin 3) (v : Fin 2) :
    ¬ p3UnionP2Graph.Adj (.inl u) (.inr v) := not_adj_sum_inl_inr u v

@[simp]
theorem not_p3UnionP2Graph_adj_inr_inl (u : Fin 2) (v : Fin 3) :
    ¬ p3UnionP2Graph.Adj (.inr u) (.inl v) := fun h ↦ not_adj_sum_inl_inr v u h.symm

/-- Construct an induced embedding `p3UnionP2Graph ↪g G` from an induced $P_3 = (x_1, x_2, x_3)$
and an induced $P_2 = (y_1, y_2)$ with no edges between $\{x_1, x_2, x_3\}$ and $\{y_1, y_2\}$. -/
def p3UnionP2GraphEmbedding {G : SimpleGraph V} {x₁ x₂ x₃ y₁ y₂ : V}
    (hx12 : G.Adj x₁ x₂) (hx23 : G.Adj x₂ x₃) (hx13_ne : x₁ ≠ x₃) (hnx13 : ¬ G.Adj x₁ x₃)
    (hy12 : G.Adj y₁ y₂)
    (h11 : ¬ G.Adj x₁ y₁) (h12 : ¬ G.Adj x₁ y₂)
    (h21 : ¬ G.Adj x₂ y₁) (h22 : ¬ G.Adj x₂ y₂)
    (h31 : ¬ G.Adj x₃ y₁) (h32 : ¬ G.Adj x₃ y₂) :
    p3UnionP2Graph ↪g G where
  toFun
    | .inl ⟨0, _⟩ => x₁ | .inl ⟨1, _⟩ => x₂ | .inl ⟨_, _⟩ => x₃
    | .inr ⟨0, _⟩ => y₁ | .inr ⟨_, _⟩ => y₂
  inj' := by
    have hx1y1 : x₁ ≠ y₁ := fun h ↦ h12 (h ▸ hy12)
    have hx1y2 : x₁ ≠ y₂ := fun h ↦ h11 (h ▸ hy12.symm)
    have hx2y1 : x₂ ≠ y₁ := fun h ↦ h22 (h ▸ hy12)
    have hx2y2 : x₂ ≠ y₂ := fun h ↦ h21 (h ▸ hy12.symm)
    have hx3y1 : x₃ ≠ y₁ := fun h ↦ h32 (h ▸ hy12)
    have hx3y2 : x₃ ≠ y₂ := fun h ↦ h31 (h ▸ hy12.symm)
    intro a b hab
    rcases a with a | a <;> rcases b with b | b <;>
      fin_cases a <;> fin_cases b <;> dsimp at hab <;>
      first | rfl | exact absurd hab (by first
        | exact hx12.ne | exact hx12.ne.symm | exact hx23.ne | exact hx23.ne.symm
        | exact hx13_ne | exact hx13_ne.symm | exact hy12.ne | exact hy12.ne.symm
        | exact hx1y1 | exact hx1y1.symm | exact hx1y2 | exact hx1y2.symm
        | exact hx2y1 | exact hx2y1.symm | exact hx2y2 | exact hx2y2.symm
        | exact hx3y1 | exact hx3y1.symm | exact hx3y2 | exact hx3y2.symm)
  map_rel_iff' {a b} := by
    have hx21 := hx12.symm; have hx32 := hx23.symm; have hy21 := hy12.symm
    have hnx31 : ¬ G.Adj x₃ x₁ := fun h ↦ hnx13 h.symm
    have hn11 : ¬ G.Adj y₁ x₁ := fun h ↦ h11 h.symm
    have hn12 : ¬ G.Adj y₂ x₁ := fun h ↦ h12 h.symm
    have hn21 : ¬ G.Adj y₁ x₂ := fun h ↦ h21 h.symm
    have hn22 : ¬ G.Adj y₂ x₂ := fun h ↦ h22 h.symm
    have hn31 : ¬ G.Adj y₁ x₃ := fun h ↦ h31 h.symm
    have hn32 : ¬ G.Adj y₂ x₃ := fun h ↦ h32 h.symm
    rcases a with a | a <;> rcases b with b | b <;>
      fin_cases a <;> fin_cases b <;> dsimp <;>
      simp only [p3UnionP2Graph_adj_inl, p3UnionP2Graph_adj_inr,
        not_p3UnionP2Graph_adj_inl_inr, not_p3UnionP2Graph_adj_inr_inl,
        pathGraph_adj, G.loopless.irrefl] <;>
      first
        | decide
        | exact iff_of_true hx12 (by decide) | exact iff_of_true hx21 (by decide)
        | exact iff_of_true hx23 (by decide) | exact iff_of_true hx32 (by decide)
        | exact iff_of_true hy12 (by decide) | exact iff_of_true hy21 (by decide)
        | exact iff_of_false hnx13 (by decide) | exact iff_of_false hnx31 (by decide)
        | exact iff_of_false h11 not_false | exact iff_of_false h12 not_false
        | exact iff_of_false h21 not_false | exact iff_of_false h22 not_false
        | exact iff_of_false h31 not_false | exact iff_of_false h32 not_false
        | exact iff_of_false hn11 not_false | exact iff_of_false hn12 not_false
        | exact iff_of_false hn21 not_false | exact iff_of_false hn22 not_false
        | exact iff_of_false hn31 not_false | exact iff_of_false hn32 not_false

/-- The **gem** graph $K_1 + P_4$ on `Fin 1 ⊕ Fin 4`, shown in Figure 1 (`\label{freegraphs}`,
`p2p3gem_13.tex:106-110, 384`). -/
@[expose]
def gemGraph : SimpleGraph (Fin 1 ⊕ Fin 4) :=
  (⊤ : SimpleGraph (Fin 1)).join (pathGraph 4)

theorem gemGraph_def : gemGraph = ((⊤ : SimpleGraph (Fin 1)).join (pathGraph 4)) := by rfl

instance instDecidableRelGemGraphAdj : DecidableRel gemGraph.Adj :=
  inferInstanceAs (DecidableRel ((⊤ : SimpleGraph (Fin 1)).join (pathGraph 4)).Adj)

@[simp]
theorem not_gemGraph_adj_inl (u v : Fin 1) : ¬ gemGraph.Adj (.inl u) (.inl v) := by
  rw [gemGraph_def, join_adj_inl]
  exact fun h ↦ h (Subsingleton.elim u v)

@[simp]
theorem gemGraph_adj_inr {u v : Fin 4} :
    gemGraph.Adj (.inr u) (.inr v) ↔ (pathGraph 4).Adj u v := by exact join_adj_inr

@[simp]
theorem gemGraph_adj_inl_inr (u : Fin 1) (v : Fin 4) :
    gemGraph.Adj (.inl u) (.inr v) := by exact join_adj_inl_inr u v

@[simp]
theorem gemGraph_adj_inr_inl (v : Fin 4) (u : Fin 1) :
    gemGraph.Adj (.inr v) (.inl u) := by exact join_adj_inr_inl v u

/-- Construct an induced embedding `gemGraph ↪g G` from a universal apex vertex `u` and an induced
$P_4 = (x_1, x_2, x_3, x_4)$ in the neighborhood of `u`. -/
def gemGraphEmbedding {G : SimpleGraph V} {u x₁ x₂ x₃ x₄ : V}
    (hu1 : G.Adj u x₁) (hu2 : G.Adj u x₂) (hu3 : G.Adj u x₃) (hu4 : G.Adj u x₄)
    (h12 : G.Adj x₁ x₂) (h23 : G.Adj x₂ x₃) (h34 : G.Adj x₃ x₄)
    (hn13 : ¬ G.Adj x₁ x₃) (hn14 : ¬ G.Adj x₁ x₄) (hn24 : ¬ G.Adj x₂ x₄) :
    gemGraph ↪g G where
  toFun
    | .inl _ => u
    | .inr ⟨0, _⟩ => x₁ | .inr ⟨1, _⟩ => x₂ | .inr ⟨2, _⟩ => x₃ | .inr ⟨_, _⟩ => x₄
  inj' := by
    have h13_ne : x₁ ≠ x₃ := fun h ↦ hn14 (h ▸ h34)
    have h14_ne : x₁ ≠ x₄ := fun h ↦ hn13 (h ▸ h34.symm)
    have h24_ne : x₂ ≠ x₄ := fun h ↦ hn14 (h ▸ h12)
    intro a b hab
    rcases a with a | a <;> rcases b with b | b <;>
      fin_cases a <;> fin_cases b <;> dsimp at hab <;>
      first | rfl | exact absurd hab (by first
        | exact hu1.ne | exact hu1.ne.symm | exact hu2.ne | exact hu2.ne.symm
        | exact hu3.ne | exact hu3.ne.symm | exact hu4.ne | exact hu4.ne.symm
        | exact h12.ne | exact h12.ne.symm | exact h23.ne | exact h23.ne.symm
        | exact h34.ne | exact h34.ne.symm | exact h13_ne | exact h13_ne.symm
        | exact h14_ne | exact h14_ne.symm | exact h24_ne | exact h24_ne.symm)
  map_rel_iff' {a b} := by
    have h1u := hu1.symm; have h2u := hu2.symm; have h3u := hu3.symm; have h4u := hu4.symm
    have h21 := h12.symm; have h32 := h23.symm; have h43 := h34.symm
    have hn31 : ¬ G.Adj x₃ x₁ := fun h ↦ hn13 h.symm
    have hn41 : ¬ G.Adj x₄ x₁ := fun h ↦ hn14 h.symm
    have hn42 : ¬ G.Adj x₄ x₂ := fun h ↦ hn24 h.symm
    rcases a with a | a <;> rcases b with b | b <;>
      fin_cases a <;> fin_cases b <;> dsimp <;>
      simp only [not_gemGraph_adj_inl, gemGraph_adj_inr,
        gemGraph_adj_inl_inr, gemGraph_adj_inr_inl,
        pathGraph_adj, G.loopless.irrefl] <;>
      first
        | decide
        | exact iff_of_true hu1 trivial | exact iff_of_true hu2 trivial
        | exact iff_of_true hu3 trivial | exact iff_of_true hu4 trivial
        | exact iff_of_true h1u trivial | exact iff_of_true h2u trivial
        | exact iff_of_true h3u trivial | exact iff_of_true h4u trivial
        | exact iff_of_true h12 (by decide) | exact iff_of_true h21 (by decide)
        | exact iff_of_true h23 (by decide) | exact iff_of_true h32 (by decide)
        | exact iff_of_true h34 (by decide) | exact iff_of_true h43 (by decide)
        | exact iff_of_false hn13 (by decide) | exact iff_of_false hn31 (by decide)
        | exact iff_of_false hn14 (by decide) | exact iff_of_false hn41 (by decide)
        | exact iff_of_false hn24 (by decide) | exact iff_of_false hn42 (by decide)

/-- Canonical induced embedding `diamondGraph ↪g gemGraph` showing $\text{diamond} \sqsubseteq
\text{gem}$ (`p2p3gem_13.tex:109, 402`). -/
def diamondGraphEmbeddingGemGraph : diamondGraph ↪g gemGraph where
  toFun | 0 => .inr 0 | 1 => .inl 0 | 2 => .inr 1 | 3 => .inr 2
  inj' a b hab := by fin_cases a <;> fin_cases b <;> cases hab <;> rfl
  map_rel_iff' {a b} := by fin_cases a <;> fin_cases b <;> decide

/-- `diamondGraph` is an induced subgraph of `gemGraph` (`diamondGraph ⊴ gemGraph`). -/
theorem diamondGraph_isIndContained_gemGraph : diamondGraph ⊴ gemGraph :=
  ⟨diamondGraphEmbeddingGemGraph⟩

/-- The adjacency relation of the 5-vertex graph **HVN** from Figure 1 (`\label{freegraphs}`,
`p2p3gem_13.tex:101, 109`). -/
@[expose]
def hvnAdj : Fin 4 ⊕ Fin 1 → Fin 4 ⊕ Fin 1 → Prop
  | .inl u, .inl v => u ≠ v
  | .inl u, .inr _ => u = 0 ∨ u = 1
  | .inr _, .inl v => v = 0 ∨ v = 1
  | .inr _, .inr _ => False

/-- The 5-vertex graph **HVN** shown in Figure 1 (`\label{freegraphs}`, `p2p3gem_13.tex:101, 109`),
consisting of a $K_4$ on `Fin 4` and a degree-2 vertex on `Fin 1` adjacent to vertices `0` and `1`
of the $K_4$. -/
@[expose]
def hvnGraph : SimpleGraph (Fin 4 ⊕ Fin 1) where
  Adj := hvnAdj
  symm := ⟨fun x y h ↦ by
    rcases x with u | u <;> rcases y with v | v
    · exact Ne.symm h
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨fun x h ↦ by
    rcases x with u | u
    · exact h rfl
    · exact h⟩

instance instDecidableRelHvnGraphAdj : DecidableRel hvnGraph.Adj := fun x y ↦
  match x, y with
  | .inl u, .inl v => inferInstanceAs (Decidable (u ≠ v))
  | .inl u, .inr _ => inferInstanceAs (Decidable (u = 0 ∨ u = 1))
  | .inr _, .inl v => inferInstanceAs (Decidable (v = 0 ∨ v = 1))
  | .inr _, .inr _ => isFalse not_false

@[simp]
theorem hvnGraph_adj_inl {u v : Fin 4} : hvnGraph.Adj (.inl u) (.inl v) ↔ u ≠ v := by rfl

@[simp]
theorem hvnGraph_adj_inl_inr (u : Fin 4) (v : Fin 1) :
    hvnGraph.Adj (.inl u) (.inr v) ↔ u = 0 ∨ u = 1 := by rfl

@[simp]
theorem hvnGraph_adj_inr_inl (v : Fin 1) (u : Fin 4) :
    hvnGraph.Adj (.inr v) (.inl u) ↔ u = 0 ∨ u = 1 := by rfl

@[simp]
theorem not_hvnGraph_adj_inr (u v : Fin 1) : ¬ hvnGraph.Adj (.inr u) (.inr v) := fun h ↦ h

/-- A graph `G` is **$(P_3 \cup P_2)$-free** if it contains no induced copy of `p3UnionP2Graph`
(`p2p3gem_13.tex:72, 111`). -/
def IsP3UnionP2Free (G : SimpleGraph V) : Prop := G.IsInducedSubgraphFree p3UnionP2Graph

theorem isP3UnionP2Free_def (G : SimpleGraph V) :
    IsP3UnionP2Free G = G.IsInducedSubgraphFree p3UnionP2Graph := by rfl

@[simp]
theorem isP3UnionP2Free_iff (G : SimpleGraph V) :
    IsP3UnionP2Free G ↔ G.IsInducedSubgraphFree p3UnionP2Graph := by rfl

/-- A graph `G` is **$\text{gem}$-free** if it contains no induced copy of `gemGraph`
(`p2p3gem_13.tex:72, 183`). -/
def IsGemFree (G : SimpleGraph V) : Prop := G.IsInducedSubgraphFree gemGraph

theorem isGemFree_def (G : SimpleGraph V) :
    IsGemFree G = G.IsInducedSubgraphFree gemGraph := by rfl

@[simp]
theorem isGemFree_iff (G : SimpleGraph V) :
    IsGemFree G ↔ G.IsInducedSubgraphFree gemGraph := by rfl

/-- A graph `G` is **$\{P_3 \cup P_2, \text{gem}\}$-free** if it is both $(P_3 \cup P_2)$-free and
$\text{gem}$-free (`p2p3gem_13.tex:72, 118`). -/
def IsP3UnionP2GemFree (G : SimpleGraph V) : Prop := IsP3UnionP2Free G ∧ IsGemFree G

theorem isP3UnionP2GemFree_def (G : SimpleGraph V) :
    IsP3UnionP2GemFree G = (IsP3UnionP2Free G ∧ IsGemFree G) := by rfl

@[simp]
theorem isP3UnionP2GemFree_iff (G : SimpleGraph V) :
    IsP3UnionP2GemFree G ↔ G.IsInducedSubgraphFree p3UnionP2Graph ∧
      G.IsInducedSubgraphFree gemGraph := by rfl

/-- A graph `G` is **$\{P_3 \cup P_2, \text{diamond}\}$-free** if it is both $(P_3 \cup P_2)$-free
and $\text{diamond}$-free (`p2p3gem_13.tex:112, 400-402`). -/
def IsP3UnionP2DiamondFree (G : SimpleGraph V) : Prop :=
  IsP3UnionP2Free G ∧ G.IsInducedSubgraphFree diamondGraph

theorem isP3UnionP2DiamondFree_def (G : SimpleGraph V) :
    IsP3UnionP2DiamondFree G = (IsP3UnionP2Free G ∧ G.IsInducedSubgraphFree diamondGraph) := by rfl

@[simp]
theorem isP3UnionP2DiamondFree_iff (G : SimpleGraph V) :
    IsP3UnionP2DiamondFree G ↔ G.IsInducedSubgraphFree p3UnionP2Graph ∧
      G.IsInducedSubgraphFree diamondGraph := by rfl

/-- Every $\{P_3 \cup P_2, \text{diamond}\}$-free graph is $\{P_3 \cup P_2, \text{gem}\}$-free
(`p2p3gem_13.tex:402`). -/
theorem IsP3UnionP2DiamondFree.isP3UnionP2GemFree {G : SimpleGraph V}
    (hG : IsP3UnionP2DiamondFree G) : IsP3UnionP2GemFree G :=
  ⟨hG.1, hG.2.mono_right diamondGraph_isIndContained_gemGraph⟩

/-- A $\chi$-binding function `f : ℕ → ℕ` is **special linear** if there exists a constant `c : ℕ`
such that `f x = x + c` for all `x` (`p2p3gem_13.tex:86`). -/
def IsSpecialLinearChiBound (f : ℕ → ℕ) : Prop := ∃ c : ℕ, ∀ x : ℕ, f x = x + c

theorem isSpecialLinearChiBound_def (f : ℕ → ℕ) :
    IsSpecialLinearChiBound f = ∃ c : ℕ, ∀ x : ℕ, f x = x + c := by rfl

@[simp]
theorem isSpecialLinearChiBound_iff (f : ℕ → ℕ) :
    IsSpecialLinearChiBound f ↔ ∃ c : ℕ, ∀ x : ℕ, f x = x + c := by rfl

/-! ### 2. Wagon–Bharathi–Choudum Vertex Partition (`p2p3gem_13.tex:131-146`) -/

noncomputable section

/-- The maximum clique vertex set $A = \{v_1, v_2, \ldots, v_\omega\}$ associated with a 1-indexed
enumeration `v : ℕ → V` on `{1, ..., ω(G)}` (`p2p3gem_13.tex:132`). -/
def cliqueSet (G : SimpleGraph V) (v : ℕ → V) : Set V := v '' Set.Icc 1 G.cliqueNum

theorem cliqueSet_def (G : SimpleGraph V) (v : ℕ → V) :
    cliqueSet G v = v '' Set.Icc 1 G.cliqueNum := by rfl

@[simp]
theorem mem_cliqueSet_iff {G : SimpleGraph V} {v : ℕ → V} {x : V} :
    x ∈ cliqueSet G v ↔ ∃ i : ℕ, (1 ≤ i ∧ i ≤ G.cliqueNum) ∧ v i = x := by
  simp [cliqueSet, Set.mem_image, Set.mem_Icc]

theorem v_mem_cliqueSet {G : SimpleGraph V} (v : ℕ → V) {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ G.cliqueNum) : v i ∈ cliqueSet G v := ⟨i, ⟨hi1, hi2⟩, rfl⟩

/-- `IsMaxCliqueEnum G v` asserts that $A = \{v_1, v_2, \ldots, v_{\omega(G)}\}$ is a maximum
clique of $G$, i.e., $v_i$ and $v_j$ are adjacent in $G$ whenever $1 \le i < j \le \omega(G)$
(`p2p3gem_13.tex:132`). -/
def IsMaxCliqueEnum (G : SimpleGraph V) (v : ℕ → V) : Prop :=
  ∀ ⦃i j : ℕ⦄, 1 ≤ i → i < j → j ≤ G.cliqueNum → G.Adj (v i) (v j)

theorem isMaxCliqueEnum_def (G : SimpleGraph V) (v : ℕ → V) :
    IsMaxCliqueEnum G v =
      (∀ ⦃i j : ℕ⦄, 1 ≤ i → i < j → j ≤ G.cliqueNum → G.Adj (v i) (v j)) := by rfl

theorem IsMaxCliqueEnum.adj {G : SimpleGraph V} {v : ℕ → V} (hv : IsMaxCliqueEnum G v)
    {i j : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ G.cliqueNum)
    (hj1 : 1 ≤ j) (hj2 : j ≤ G.cliqueNum) (hij : i ≠ j) : G.Adj (v i) (v j) := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hv hi1 hlt hj2
  · exact (hv hj1 hgt hi2).symm

theorem IsMaxCliqueEnum.ne {G : SimpleGraph V} {v : ℕ → V} (hv : IsMaxCliqueEnum G v)
    {i j : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ G.cliqueNum)
    (hj1 : 1 ≤ j) (hj2 : j ≤ G.cliqueNum) (hij : i ≠ j) : v i ≠ v j :=
  (hv.adj hi1 hi2 hj1 hj2 hij).ne

theorem IsMaxCliqueEnum.injOn {G : SimpleGraph V} {v : ℕ → V} (hv : IsMaxCliqueEnum G v) :
    Set.InjOn v (Set.Icc 1 G.cliqueNum) := by
  intro i ⟨hi1, hi2⟩ j ⟨hj1, hj2⟩ hEq
  by_contra hij
  exact hv.ne hi1 hi2 hj1 hj2 hij hEq

theorem IsMaxCliqueEnum.isClique_cliqueSet {G : SimpleGraph V} {v : ℕ → V}
    (hv : IsMaxCliqueEnum G v) : G.IsClique (cliqueSet G v) := by
  rintro _ ⟨i, ⟨hi1, hi2⟩, rfl⟩ _ ⟨j, ⟨hj1, hj2⟩, rfl⟩ hne
  exact hv.adj hi1 hi2 hj1 hj2 (fun h ↦ hne (congrArg v h))

/-- Every nonempty simple graph `G` admits a maximum clique enumeration
$A = \{v_1, v_2, \ldots, v_{\omega(G)}\}$. -/
theorem exists_isMaxCliqueEnum [Nonempty V] (G : SimpleGraph V) :
    ∃ v : ℕ → V, IsMaxCliqueEnum G v := by
  classical
  obtain ⟨K, hK⟩ := G.exists_isNClique_cliqueNum
  have hK_card : Fintype.card K = G.cliqueNum := by rw [Fintype.card_coe, hK.2]
  obtain ⟨e⟩ := Fintype.truncEquivFinOfCardEq hK_card
  let v₀ : V := Classical.arbitrary V
  let v : ℕ → V := fun i ↦
    if h : 1 ≤ i ∧ i ≤ G.cliqueNum then
      (e.symm ⟨i - 1, Nat.sub_lt_left_of_lt_add h.1 (by omega)⟩).1
    else v₀
  refine ⟨v, fun i j hi1 hij hj2 ↦ ?_⟩
  have hi2 : i ≤ G.cliqueNum := le_of_lt (lt_of_lt_of_le hij hj2)
  have hj1 : 1 ≤ j := le_of_lt (lt_of_le_of_lt hi1 hij)
  have hi_cond : 1 ≤ i ∧ i ≤ G.cliqueNum := ⟨hi1, hi2⟩
  have hj_cond : 1 ≤ j ∧ j ≤ G.cliqueNum := ⟨hj1, hj2⟩
  have hvi : v i = (e.symm ⟨i - 1, Nat.sub_lt_left_of_lt_add hi1 (by omega)⟩).1 :=
    dite_eq_left_of_eq_true (eq_true hi_cond)
  have hvj : v j = (e.symm ⟨j - 1, Nat.sub_lt_left_of_lt_add hj1 (by omega)⟩).1 :=
    dite_eq_left_of_eq_true (eq_true hj_cond)
  rw [hvi, hvj]
  have hfi_ne : (⟨i - 1, Nat.sub_lt_left_of_lt_add hi1 (by omega)⟩ : Fin G.cliqueNum) ≠
      ⟨j - 1, Nat.sub_lt_left_of_lt_add hj1 (by omega)⟩ := by
    intro hEq; have hval := congrArg Fin.val hEq; dsimp at hval; omega
  have hsub_ne : (e.symm ⟨i - 1, _⟩).1 ≠ (e.symm ⟨j - 1, _⟩).1 :=
    fun hval ↦ hfi_ne (e.symm.injective (Subtype.ext hval))
  exact hK.1 (e.symm _).2 (e.symm _).2 hsub_ne

/-- The index set $L = \{(i, j) : 1 \le i < j \le \omega(G)\}$ (`p2p3gem_13.tex:133`). -/
def indexSetL (G : SimpleGraph V) : Set (ℕ × ℕ) :=
  {p : ℕ × ℕ | 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ G.cliqueNum}

theorem indexSetL_def (G : SimpleGraph V) :
    indexSetL G = {p : ℕ × ℕ | 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ G.cliqueNum} := by rfl

@[simp]
theorem mem_indexSetL_iff {G : SimpleGraph V} {i j : ℕ} :
    (i, j) ∈ indexSetL G ↔ 1 ≤ i ∧ i < j ∧ j ≤ G.cliqueNum := by rfl

/-- The reduced index set $L' = L \setminus \{(1, 2)\} = \{(i, j) \in L : 3 \le j\}$ used in the
proof of Theorem 3.4 (`p2p3gem_13.tex:279`). -/
def indexSetLPrime (G : SimpleGraph V) : Set (ℕ × ℕ) := indexSetL G \ {(1, 2)}

theorem indexSetLPrime_def (G : SimpleGraph V) : indexSetLPrime G = indexSetL G \ {(1, 2)} := by rfl

@[simp]
theorem mem_indexSetLPrime_iff {G : SimpleGraph V} {i j : ℕ} :
    (i, j) ∈ indexSetLPrime G ↔ 1 ≤ i ∧ i < j ∧ j ≤ G.cliqueNum ∧ 3 ≤ j := by
  simp only [indexSetLPrime, Set.mem_sdiff, mem_indexSetL_iff, Set.mem_singleton_iff,
    Prod.mk.injEq, not_and]
  omega

/-- The lexicographic ordering $(i_1, j_1) <_L (i_2, j_2)$ on pairs (`p2p3gem_13.tex:134`). -/
def lexLt (p q : ℕ × ℕ) : Prop := p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)

theorem lexLt_def (p q : ℕ × ℕ) : lexLt p q = (p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)) := by rfl

@[simp]
theorem lexLt_iff {i₁ j₁ i₂ j₂ : ℕ} :
    lexLt (i₁, j₁) (i₂, j₂) ↔ i₁ < i₂ ∨ (i₁ = i₂ ∧ j₁ < j₂) := by rfl

theorem lexLt_irrefl (p : ℕ × ℕ) : ¬ lexLt p p := by simp [lexLt]

theorem lexLt_trans {p q r : ℕ × ℕ} (hpq : lexLt p q) (hqr : lexLt q r) : lexLt p r := by
  rcases hpq with h1 | ⟨h1, h2⟩ <;> rcases hqr with h3 | ⟨h3, h4⟩
  · exact Or.inl (lt_trans h1 h3)
  · exact Or.inl (h3 ▸ h1)
  · exact Or.inl (h1 ▸ h3)
  · exact Or.inr ⟨h1.trans h3, lt_trans h2 h4⟩

theorem lexLt_trichotomy (p q : ℕ × ℕ) : lexLt p q ∨ p = q ∨ lexLt q p := by
  rcases lt_trichotomy p.1 q.1 with h1 | h1 | h1
  · exact Or.inl (Or.inl h1)
  · rcases lt_trichotomy p.2 q.2 with h2 | h2 | h2
    · exact Or.inl (Or.inr ⟨h1, h2⟩)
    · exact Or.inr (Or.inl (Prod.ext h1 h2))
    · exact Or.inr (Or.inr (Or.inr ⟨h1.symm, h2⟩))
  · exact Or.inr (Or.inr (Or.inl h1))

/-- The partition cell $C_{i,j}$ for $(i, j) \in L$, consisting of all vertices
$x \in V(G) \setminus A$ for which $(i, j)$ is the $<_L$-least pair in $L$ such that
$x v_i, x v_j \notin E(G)$ (`p2p3gem_13.tex:135-136`). -/
def cellC (G : SimpleGraph V) (v : ℕ → V) (i j : ℕ) : Set V :=
  {x : V | (i, j) ∈ indexSetL G ∧ x ∉ cliqueSet G v ∧
    ¬ G.Adj x (v i) ∧ ¬ G.Adj x (v j) ∧
    ∀ k : ℕ, 1 ≤ k → k ≤ j → k ≠ i → k ≠ j → G.Adj x (v k)}

theorem cellC_def (G : SimpleGraph V) (v : ℕ → V) (i j : ℕ) :
    cellC G v i j =
      {x : V | (i, j) ∈ indexSetL G ∧ x ∉ cliqueSet G v ∧
        ¬ G.Adj x (v i) ∧ ¬ G.Adj x (v j) ∧
        ∀ k : ℕ, 1 ≤ k → k ≤ j → k ≠ i → k ≠ j → G.Adj x (v k)} := by rfl

@[simp]
theorem mem_cellC_iff {G : SimpleGraph V} {v : ℕ → V} {i j : ℕ} {x : V} :
    x ∈ cellC G v i j ↔
      (1 ≤ i ∧ i < j ∧ j ≤ G.cliqueNum) ∧ x ∉ cliqueSet G v ∧
      ¬ G.Adj x (v i) ∧ ¬ G.Adj x (v j) ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ j → k ≠ i → k ≠ j → G.Adj x (v k) := by rfl

/-- Equivalence with the $<_L$-minimal non-neighbor definition of $C_{i,j}$
(`p2p3gem_13.tex:135-136`). -/
theorem mem_cellC_iff_lexMin {G : SimpleGraph V} {v : ℕ → V} {i j : ℕ} {x : V} :
    x ∈ cellC G v i j ↔
      (i, j) ∈ indexSetL G ∧ x ∉ cliqueSet G v ∧
      ¬ G.Adj x (v i) ∧ ¬ G.Adj x (v j) ∧
      ∀ p ∈ indexSetL G, lexLt p (i, j) → ¬ (¬ G.Adj x (v p.1) ∧ ¬ G.Adj x (v p.2)) := by
  refine ⟨fun ⟨hij, hxA, hni, hnj, hall⟩ ↦ ⟨hij, hxA, hni, hnj, ?_⟩,
    fun ⟨hij, hxA, hni, hnj, hlex⟩ ↦ ⟨hij, hxA, hni, hnj, ?_⟩⟩
  · rintro ⟨i', j'⟩ ⟨hi'1, hi'j', hj'2⟩ hlt ⟨hni', hnj'⟩
    rcases hlt with h1 | ⟨rfl, h2⟩
    · exact hni' (hall i' hi'1 (le_of_lt (lt_trans h1 hij.2.1)) (ne_of_lt h1)
        (ne_of_lt (lt_trans h1 hij.2.1)))
    · exact hnj' (hall j' (le_of_lt (lt_of_le_of_lt hij.1 hi'j')) (le_of_lt h2)
        (ne_of_gt hi'j') (ne_of_lt h2))
  · intro k hk1 hkj hki hkj_ne
    by_contra hnk
    have hkj_lt : k < j := lt_of_le_of_ne hkj hkj_ne
    rcases lt_or_gt_of_ne hki with hki_lt | hik_lt
    · exact hlex (k, i) ⟨hk1, hki_lt, le_of_lt (lt_of_lt_of_le hij.2.1 hij.2.2)⟩
        (Or.inl hki_lt) ⟨hnk, hni⟩
    · exact hlex (i, k) ⟨hij.1, hik_lt, le_of_lt (lt_of_lt_of_le hkj_lt hij.2.2)⟩
        (Or.inr ⟨rfl, hkj_lt⟩) ⟨hni, hnk⟩

/-- Distinct pairs $(i, j) \neq (i', j')$ give disjoint cells $C_{i,j} \cap C_{i',j'} = \emptyset$
(`p2p3gem_13.tex:137`). -/
theorem disjoint_cellC {G : SimpleGraph V} (v : ℕ → V) {i j i' j' : ℕ}
    (hne : (i, j) ≠ (i', j')) : Disjoint (cellC G v i j) (cellC G v i' j') := by
  rw [Set.disjoint_left]
  intro x hx hx'
  rw [mem_cellC_iff_lexMin] at hx hx'
  rcases lexLt_trichotomy (i, j) (i', j') with hlt | hEq | hgt
  · exact hx'.2.2.2.2 (i, j) hx.1 hlt ⟨hx.2.2.1, hx.2.2.2.1⟩
  · exact hne hEq
  · exact hx.2.2.2.2 (i', j') hx'.1 hgt ⟨hx'.2.2.1, hx'.2.2.2.1⟩

/-- The recursive $<_L$-exclusion formula
$C_{i,j} = \{x \in V(G) \setminus A : x \notin N(v_i) \land x \notin N(v_j)\} \setminus
\bigcup_{(i', j') <_L (i, j)} C_{i', j'}$ (`p2p3gem_13.tex:135`). -/
theorem cellC_eq_sdiff_biUnion_lexLt {G : SimpleGraph V} (v : ℕ → V) {i j : ℕ}
    (hij : (i, j) ∈ indexSetL G) :
    cellC G v i j =
      {x : V | x ∉ cliqueSet G v ∧ ¬ G.Adj x (v i) ∧ ¬ G.Adj x (v j)} \
        ⋃ p ∈ {q ∈ indexSetL G | lexLt q (i, j)}, cellC G v p.1 p.2 := by
  classical
  ext x
  simp only [Set.mem_sdiff, Set.mem_iUnion, exists_prop]
  change x ∈ cellC G v i j ↔
    (x ∉ cliqueSet G v ∧ ¬ G.Adj x (v i) ∧ ¬ G.Adj x (v j)) ∧
      ¬ ∃ a, (a ∈ indexSetL G ∧ lexLt a (i, j)) ∧ x ∈ cellC G v a.1 a.2
  rw [mem_cellC_iff_lexMin]
  refine ⟨fun ⟨_, hxA, hni, hnj, hmin⟩ ↦ ⟨⟨hxA, hni, hnj⟩, ?_⟩,
    fun ⟨⟨hxA, hni, hnj⟩, hnot⟩ ↦ ⟨hij, hxA, hni, hnj, ?_⟩⟩
  · rintro ⟨⟨i', j'⟩, ⟨_, hlt⟩, hx'⟩
    rw [mem_cellC_iff_lexMin] at hx'
    exact hmin (i', j') hx'.1 hlt ⟨hx'.2.2.1, hx'.2.2.2.1⟩
  · intro p hp hlt ⟨hnp1, hnp2⟩
    let S : Finset (ℕ × ℕ) :=
      ((Finset.Icc 1 G.cliqueNum ×ˢ Finset.Icc 1 G.cliqueNum).filter fun q ↦
        q.1 < q.2 ∧ ¬ G.Adj x (v q.1) ∧ ¬ G.Adj x (v q.2))
    have hpS : p ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨⟨hp.1, le_of_lt (lt_of_lt_of_le hp.2.1 hp.2.2)⟩,
        ⟨le_of_lt (lt_of_le_of_lt hp.1 hp.2.1), hp.2.2⟩⟩, hp.2.1, hnp1, hnp2⟩
    let i₀ : ℕ := Finset.min' (S.image Prod.fst) ⟨p.1, Finset.mem_image_of_mem _ hpS⟩
    have hi₀_mem : i₀ ∈ S.image Prod.fst := Finset.min'_mem _ _
    let S₂ : Finset (ℕ × ℕ) := S.filter (fun q ↦ q.1 = i₀)
    obtain ⟨q₀, hq₀S, hq₀1⟩ := Finset.mem_image.mp hi₀_mem
    have hq₀S₂ : q₀ ∈ S₂ := Finset.mem_filter.mpr ⟨hq₀S, hq₀1⟩
    let j₀ : ℕ := Finset.min' (S₂.image Prod.snd) ⟨q₀.2, Finset.mem_image_of_mem _ hq₀S₂⟩
    have hj₀_mem : j₀ ∈ S₂.image Prod.snd := Finset.min'_mem _ _
    obtain ⟨r₀, hr₀S₂, hr₀2⟩ := Finset.mem_image.mp hj₀_mem
    obtain ⟨hr₀S, hr₀1⟩ := Finset.mem_filter.mp hr₀S₂
    have hr₀S_unpacked := Finset.mem_filter.mp hr₀S
    have hr₀_prod := Finset.mem_product.mp hr₀S_unpacked.1
    have hr₀_Icc1 := Finset.mem_Icc.mp hr₀_prod.1
    have hr₀_Icc2 := Finset.mem_Icc.mp hr₀_prod.2
    have hr₀_lt := hr₀S_unpacked.2.1
    have hnr₀1 := hr₀S_unpacked.2.2.1
    have hnr₀2 := hr₀S_unpacked.2.2.2
    have hr₀_L : r₀ ∈ indexSetL G := ⟨hr₀_Icc1.1, hr₀_lt, hr₀_Icc2.2⟩
    have hle_p : r₀ = p ∨ lexLt r₀ p := by
      have hi₀_le : r₀.1 ≤ p.1 := hr₀1 ▸ Finset.min'_le _ p.1 (Finset.mem_image_of_mem _ hpS)
      rcases lt_or_eq_of_le hi₀_le with hlt1 | hEq1
      · exact Or.inr (Or.inl hlt1)
      · have hpS₂ : p ∈ S₂ := Finset.mem_filter.mpr ⟨hpS, (hr₀1.symm.trans hEq1).symm⟩
        have hj₀_le : r₀.2 ≤ p.2 := hr₀2 ▸ Finset.min'_le _ p.2 (Finset.mem_image_of_mem _ hpS₂)
        rcases lt_or_eq_of_le hj₀_le with hlt2 | hEq2
        · exact Or.inr (Or.inr ⟨hEq1, hlt2⟩)
        · exact Or.inl (Prod.ext hEq1 hEq2)
    have hlt_ij : lexLt r₀ (i, j) := by
      rcases hle_p with rfl | hlt_p
      · exact hlt
      · exact lexLt_trans hlt_p hlt
    have hx_r₀ : x ∈ cellC G v r₀.1 r₀.2 := by
      rw [mem_cellC_iff_lexMin]
      refine ⟨hr₀_L, hxA, hnr₀1, hnr₀2, fun q hq hq_lt ⟨hnq1, hnq2⟩ ↦ ?_⟩
      have hqS : q ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨⟨hq.1, le_of_lt (lt_of_lt_of_le hq.2.1 hq.2.2)⟩,
          ⟨le_of_lt (lt_of_le_of_lt hq.1 hq.2.1), hq.2.2⟩⟩, hq.2.1, hnq1, hnq2⟩
      have hi₀_le_q : r₀.1 ≤ q.1 := hr₀1 ▸ Finset.min'_le _ q.1 (Finset.mem_image_of_mem _ hqS)
      rcases hq_lt with h1 | ⟨h1, h2⟩
      · omega
      · have hqS₂ : q ∈ S₂ := Finset.mem_filter.mpr ⟨hqS, h1.trans hr₀1⟩
        have hj₀_le_q : r₀.2 ≤ q.2 := hr₀2 ▸ Finset.min'_le _ q.2 (Finset.mem_image_of_mem _ hqS₂)
        omega
    exact hnot ⟨r₀, ⟨hr₀_L, hlt_ij⟩, hx_r₀⟩

/-- The set $I_k = \{x \in V(G) \setminus A : x \in N(v_i) \text{ for every }
i \in \{1, \ldots, \omega\} \setminus \{k\}\}$ for $1 \le k \le \omega(G)$
(`p2p3gem_13.tex:139`). -/
def indepSetI (G : SimpleGraph V) (v : ℕ → V) (k : ℕ) : Set V :=
  {x : V | 1 ≤ k ∧ k ≤ G.cliqueNum ∧ x ∉ cliqueSet G v ∧
    ∀ i : ℕ, 1 ≤ i → i ≤ G.cliqueNum → i ≠ k → G.Adj x (v i)}

theorem indepSetI_def (G : SimpleGraph V) (v : ℕ → V) (k : ℕ) :
    indepSetI G v k =
      {x : V | 1 ≤ k ∧ k ≤ G.cliqueNum ∧ x ∉ cliqueSet G v ∧
        ∀ i : ℕ, 1 ≤ i → i ≤ G.cliqueNum → i ≠ k → G.Adj x (v i)} := by rfl

@[simp]
theorem mem_indepSetI_iff {G : SimpleGraph V} {v : ℕ → V} {k : ℕ} {x : V} :
    x ∈ indepSetI G v k ↔
      (1 ≤ k ∧ k ≤ G.cliqueNum) ∧ x ∉ cliqueSet G v ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ G.cliqueNum → i ≠ k → G.Adj x (v i) :=
  ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h1, h2⟩, h3, h4⟩, fun ⟨⟨h1, h2⟩, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Every vertex $x \in V(G) \setminus A$ is non-adjacent to at least one vertex in the maximum
clique $A$ (`p2p3gem_13.tex:142`). -/
theorem exists_not_adj_of_notMem_cliqueSet [Finite V] {G : SimpleGraph V} {v : ℕ → V}
    (hv : IsMaxCliqueEnum G v) {x : V} (hx : x ∉ cliqueSet G v) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ G.cliqueNum ∧ ¬ G.Adj x (v k) := by
  classical
  by_contra hall
  push Not at hall
  let S : Finset V := insert x ((Finset.Icc 1 G.cliqueNum).image v)
  have hx_not_in : x ∉ (Finset.Icc 1 G.cliqueNum).image v := by
    rw [Finset.mem_image]
    rintro ⟨i, hi, rfl⟩
    rw [Finset.mem_Icc] at hi
    exact hx (v_mem_cliqueSet v hi.1 hi.2)
  have hcl : G.IsClique (S : Set V) := by
    intro a ha b hb hab
    simp only [S, Finset.coe_insert, Finset.coe_image, Finset.coe_Icc,
      Set.mem_insert_iff] at ha hb
    rcases ha with rfl | ⟨i, ⟨hi1, hi2⟩, rfl⟩ <;>
      rcases hb with rfl | ⟨j, ⟨hj1, hj2⟩, rfl⟩
    · exact absurd rfl hab
    · exact hall j hj1 hj2
    · exact (hall i hi1 hi2).symm
    · exact hv.adj hi1 hi2 hj1 hj2 (fun h ↦ hab (congrArg v h))
  have hcard_image : ((Finset.Icc 1 G.cliqueNum).image v).card = G.cliqueNum := by
    rw [Finset.card_image_of_injOn (by simpa [Finset.coe_Icc] using hv.injOn),
      Nat.card_Icc, Nat.add_sub_cancel]
  have hle := hcl.card_le_cliqueNum
  rw [Finset.card_insert_of_notMem hx_not_in, hcard_image] at hle
  omega

/-- For any $x \in I_k$, $x v_k \notin E(G)$ (`p2p3gem_13.tex:140`). -/
theorem not_adj_v_of_mem_indepSetI [Finite V] {G : SimpleGraph V} {v : ℕ → V}
    (hv : IsMaxCliqueEnum G v) {k : ℕ} {x : V} (hx : x ∈ indepSetI G v k) :
    ¬ G.Adj x (v k) := by
  rcases hx with ⟨_, _, hxA, hx_adj⟩
  intro hadj
  obtain ⟨i, hi1, hi2, hni⟩ := exists_not_adj_of_notMem_cliqueSet hv hxA
  by_cases hik : i = k
  · exact hni (hik ▸ hadj)
  · exact hni (hx_adj i hi1 hi2 hik)

/-- Since $A$ is a maximum clique, $I_k$ is an independent set for every $1 \le k \le \omega(G)$
(`p2p3gem_13.tex:140`). -/
theorem isIndepSet_indepSetI [Finite V] {G : SimpleGraph V} {v : ℕ → V}
    (hv : IsMaxCliqueEnum G v) (k : ℕ) : G.IsIndepSet (indepSetI G v k) := by
  classical
  intro x hx y hy hxy hadj
  rcases hx with ⟨hk1, hk2, hxA, hx_adj⟩
  rcases hy with ⟨_, _, hyA, hy_adj⟩
  let A_minus : Finset V := ((Finset.Icc 1 G.cliqueNum).erase k).image v
  let S : Finset V := insert x (insert y A_minus)
  have hx_not_in_A : x ∉ A_minus := by
    rw [Finset.mem_image]
    rintro ⟨i, hi, rfl⟩
    have hi_Icc := Finset.mem_Icc.mp (Finset.mem_of_mem_erase hi)
    exact hxA (v_mem_cliqueSet v hi_Icc.1 hi_Icc.2)
  have hy_not_in_A : y ∉ A_minus := by
    rw [Finset.mem_image]
    rintro ⟨i, hi, rfl⟩
    have hi_Icc := Finset.mem_Icc.mp (Finset.mem_of_mem_erase hi)
    exact hyA (v_mem_cliqueSet v hi_Icc.1 hi_Icc.2)
  have hx_not_insert : x ∉ insert y A_minus := by
    rw [Finset.mem_insert, not_or]; exact ⟨hxy, hx_not_in_A⟩
  have hcl : G.IsClique (S : Set V) := by
    intro a ha b hb hab
    simp only [S, A_minus, Finset.coe_insert, Finset.coe_image, Finset.coe_erase,
      Finset.coe_Icc, Set.mem_insert_iff, Set.mem_image, Set.mem_sdiff,
      Set.mem_Icc, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | ⟨i, ⟨⟨hi1, hi2⟩, hik⟩, rfl⟩ <;>
      rcases hb with rfl | rfl | ⟨j, ⟨⟨hj1, hj2⟩, hjk⟩, rfl⟩
    · exact absurd rfl hab
    · exact hadj
    · exact hx_adj j hj1 hj2 hjk
    · exact hadj.symm
    · exact absurd rfl hab
    · exact hy_adj j hj1 hj2 hjk
    · exact (hx_adj i hi1 hi2 hik).symm
    · exact (hy_adj i hi1 hi2 hik).symm
    · exact hv.adj hi1 hi2 hj1 hj2 (fun h ↦ hab (congrArg v h))
  have hA_card : A_minus.card = G.cliqueNum - 1 := by
    rw [Finset.card_image_of_injOn
      (hv.injOn.mono (by intro z hz; simpa using Finset.mem_of_mem_erase hz)),
      Finset.card_erase_of_mem (Finset.mem_Icc.mpr ⟨hk1, hk2⟩),
      Nat.card_Icc, Nat.add_sub_cancel]
  have hle := hcl.card_le_cliqueNum
  rw [Finset.card_insert_of_notMem hx_not_insert,
    Finset.card_insert_of_notMem hy_not_in_A, hA_card] at hle
  omega

/-- The union $\{v_k\} \cup I_k$ is an independent set for every $1 \le k \le \omega(G)$
(`p2p3gem_13.tex:140, 278`). -/
theorem isIndepSet_insert_v_indepSetI [Finite V] {G : SimpleGraph V} {v : ℕ → V}
    (hv : IsMaxCliqueEnum G v) (k : ℕ) : G.IsIndepSet (insert (v k) (indepSetI G v k)) := by
  intro x hx y hy hxy hadj
  rcases Set.mem_insert_iff.mp hx with rfl | hxI <;>
    rcases Set.mem_insert_iff.mp hy with rfl | hyI
  · exact hxy rfl
  · exact not_adj_v_of_mem_indepSetI hv hyI hadj.symm
  · exact not_adj_v_of_mem_indepSetI hv hxI hadj
  · exact isIndepSet_indepSetI hv k hxI hyI hxy hadj

/-- Distinct indices $k \neq k'$ give disjoint sets $I_k \cap I_{k'} = \emptyset$. -/
theorem disjoint_indepSetI [Finite V] {G : SimpleGraph V} {v : ℕ → V}
    (hv : IsMaxCliqueEnum G v) {k k' : ℕ} (hne : k ≠ k') :
    Disjoint (indepSetI G v k) (indepSetI G v k') := by
  rw [Set.disjoint_left]
  intro x hx hx'
  exact not_adj_v_of_mem_indepSetI hv hx (hx'.2.2.2 k hx.1 hx.2.1 hne)

/-- For every $(i, j) \in L$ and $k \in \{1, \ldots, \omega\}$, $I_k \cap C_{i,j} = \emptyset$
(`p2p3gem_13.tex:141`). -/
theorem disjoint_indepSetI_cellC {G : SimpleGraph V} (v : ℕ → V) (k i j : ℕ) :
    Disjoint (indepSetI G v k) (cellC G v i j) := by
  rw [Set.disjoint_left]
  intro x hxI hxC
  by_cases hik : i = k
  · have hjk : j ≠ k := hik ▸ ne_of_gt hxC.1.2.1
    exact hxC.2.2.2.1 (hxI.2.2.2 j (le_of_lt (lt_of_le_of_lt hxC.1.1 hxC.1.2.1)) hxC.1.2.2 hjk)
  · exact hxC.2.2.1 (hxI.2.2.2 i hxC.1.1
      (le_of_lt (lt_of_lt_of_le hxC.1.2.1 hxC.1.2.2)) hik)

/-- Full Wagon–Bharathi–Choudum vertex partition:
$V(G) = A \cup (\bigcup_{k=1}^\omega I_k) \cup (\bigcup_{(i,j)\in L} C_{i,j})$
(`p2p3gem_13.tex:144`). -/
theorem mem_cliqueSet_or_indepSetI_or_cellC [Finite V] {G : SimpleGraph V} {v : ℕ → V}
    (hv : IsMaxCliqueEnum G v) (x : V) :
    x ∈ cliqueSet G v ∨
      (∃ k : ℕ, 1 ≤ k ∧ k ≤ G.cliqueNum ∧ x ∈ indepSetI G v k) ∨
      (∃ i j : ℕ, (i, j) ∈ indexSetL G ∧ x ∈ cellC G v i j) := by
  classical
  by_cases hxA : x ∈ cliqueSet G v
  · exact Or.inl hxA
  · let N : Finset ℕ := (Finset.Icc 1 G.cliqueNum).filter (fun k ↦ ¬ G.Adj x (v k))
    obtain ⟨k₀, hk₀1, hk₀2, hnk₀⟩ := exists_not_adj_of_notMem_cliqueSet hv hxA
    have hk₀N : k₀ ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk₀1, hk₀2⟩, hnk₀⟩
    by_cases hcard1 : N.card ≤ 1
    · refine Or.inr (Or.inl ⟨k₀, hk₀1, hk₀2, hk₀1, hk₀2, hxA, fun i hi1 hi2 hik₀ ↦ ?_⟩)
      by_contra hni
      have hiN : i ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi1, hi2⟩, hni⟩
      have h2 : 2 ≤ N.card :=
        Finset.card_pair hik₀ ▸ Finset.card_le_card
          (Finset.insert_subset_iff.mpr ⟨hiN, Finset.singleton_subset_iff.mpr hk₀N⟩)
      omega
    · let i₁ : ℕ := N.min' ⟨k₀, hk₀N⟩
      have hi₁N : i₁ ∈ N := Finset.min'_mem N ⟨k₀, hk₀N⟩
      have hN_erase_ne : (N.erase i₁).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hi₁N]; omega
      let j₁ : ℕ := (N.erase i₁).min' hN_erase_ne
      have hj₁_erase : j₁ ∈ N.erase i₁ := Finset.min'_mem (N.erase i₁) hN_erase_ne
      have hj₁_ne_i₁ : j₁ ≠ i₁ := (Finset.mem_erase.mp hj₁_erase).1
      have hj₁N : j₁ ∈ N := (Finset.mem_erase.mp hj₁_erase).2
      have hi₁_lt_j₁ : i₁ < j₁ := lt_of_le_of_ne (Finset.min'_le N j₁ hj₁N) hj₁_ne_i₁.symm
      obtain ⟨hi₁_Icc, hni₁⟩ := Finset.mem_filter.mp hi₁N
      obtain ⟨hj₁_Icc, hnj₁⟩ := Finset.mem_filter.mp hj₁N
      rw [Finset.mem_Icc] at hi₁_Icc hj₁_Icc
      have hL : (i₁, j₁) ∈ indexSetL G := ⟨hi₁_Icc.1, hi₁_lt_j₁, hj₁_Icc.2⟩
      refine Or.inr (Or.inr ⟨i₁, j₁, hL, hL, hxA, hni₁, hnj₁, fun k hk1 hkj hki hkj_ne ↦ ?_⟩)
      by_contra hnk
      have hkN : k ∈ N := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hk1, le_trans hkj hj₁_Icc.2⟩, hnk⟩
      have hi₁_le_k : i₁ ≤ k := Finset.min'_le N k hkN
      have hj₁_le_k : j₁ ≤ k := Finset.min'_le (N.erase i₁) k (Finset.mem_erase.mpr ⟨hki, hkN⟩)
      omega

/-- The subset $C'_{i,j} \subseteq C_{i,j}$ defined as the maximal subset of $C_{i,j}$ such that
$\langle C'_{i,j} \rangle$ contains no isolated vertices (`p2p3gem_13.tex:145`). -/
def cellCPrime (G : SimpleGraph V) (v : ℕ → V) (i j : ℕ) : Set V :=
  {x ∈ cellC G v i j | ∃ y ∈ cellC G v i j, G.Adj x y}

theorem cellCPrime_def (G : SimpleGraph V) (v : ℕ → V) (i j : ℕ) :
    cellCPrime G v i j = {x ∈ cellC G v i j | ∃ y ∈ cellC G v i j, G.Adj x y} := by rfl

@[simp]
theorem mem_cellCPrime_iff {G : SimpleGraph V} {v : ℕ → V} {i j : ℕ} {x : V} :
    x ∈ cellCPrime G v i j ↔ x ∈ cellC G v i j ∧ ∃ y ∈ cellC G v i j, G.Adj x y := by rfl

theorem cellCPrime_subset_cellC (G : SimpleGraph V) (v : ℕ → V) (i j : ℕ) :
    cellCPrime G v i j ⊆ cellC G v i j := fun _ hx ↦ hx.1

/-- $\langle C'_{i,j} \rangle$ contains no isolated vertices (`p2p3gem_13.tex:145`). -/
theorem exists_mem_cellCPrime_adj_of_mem_cellCPrime {G : SimpleGraph V} {v : ℕ → V} {i j : ℕ}
    {x : V} (hx : x ∈ cellCPrime G v i j) : ∃ y ∈ cellCPrime G v i j, G.Adj x y := by
  obtain ⟨hxC, y, hyC, hxy⟩ := hx
  exact ⟨y, ⟨hyC, x, hxC, hxy.symm⟩, hxy⟩

/-- Maximality of $C'_{i,j}$: every subset $T \subseteq C_{i,j}$ whose induced subgraph contains no
isolated vertices is contained in $C'_{i,j}$ (`p2p3gem_13.tex:145`). -/
theorem subset_cellCPrime_of_no_isolated {G : SimpleGraph V} {v : ℕ → V} {i j : ℕ}
    {T : Set V} (hT : T ⊆ cellC G v i j) (hno_iso : ∀ x ∈ T, ∃ y ∈ T, G.Adj x y) :
    T ⊆ cellCPrime G v i j := by
  intro x hx; obtain ⟨y, hy, hxy⟩ := hno_iso x hx; exact ⟨hT hx, y, hT hy, hxy⟩

/-- Every vertex in $C_{i,j} \setminus C'_{i,j}$ has no neighbors in $C_{i,j}$. -/
theorem not_adj_of_mem_cellC_sdiff_cellCPrime {G : SimpleGraph V} {v : ℕ → V} {i j : ℕ}
    {x y : V} (hx : x ∈ cellC G v i j \ cellCPrime G v i j) (hy : y ∈ cellC G v i j) :
    ¬ G.Adj x y := fun hxy ↦ hx.2 ⟨hx.1, y, hy, hxy⟩

/-- The clique-neighborhood $N_A(S) = N(S) \cap A$ of a vertex subset $S \subseteq V(G)$ in the
maximum clique $A$ (`p2p3gem_13.tex:57, 145`). -/
def cliqueNeighbors (G : SimpleGraph V) (v : ℕ → V) (S : Set V) : Set V :=
  {a ∈ cliqueSet G v | ∃ s ∈ S, G.Adj s a}

theorem cliqueNeighbors_def (G : SimpleGraph V) (v : ℕ → V) (S : Set V) :
    cliqueNeighbors G v S = {a ∈ cliqueSet G v | ∃ s ∈ S, G.Adj s a} := by rfl

@[simp]
theorem mem_cliqueNeighbors_iff {G : SimpleGraph V} {v : ℕ → V} {S : Set V} {a : V} :
    a ∈ cliqueNeighbors G v S ↔ a ∈ cliqueSet G v ∧ ∃ s ∈ S, G.Adj s a := by rfl

theorem cliqueNeighbors_subset_cliqueSet (G : SimpleGraph V) (v : ℕ → V) (S : Set V) :
    cliqueNeighbors G v S ⊆ cliqueSet G v := fun _ ha ↦ ha.1

/-- The set $D_{i,j} = A \setminus N_A(C'_{i,j})$ of vertices in the maximum clique $A$ with no
neighbors in $C'_{i,j}$ (`p2p3gem_13.tex:145`). -/
def cellD (G : SimpleGraph V) (v : ℕ → V) (i j : ℕ) : Set V :=
  cliqueSet G v \ cliqueNeighbors G v (cellCPrime G v i j)

theorem cellD_def (G : SimpleGraph V) (v : ℕ → V) (i j : ℕ) :
    cellD G v i j = cliqueSet G v \ cliqueNeighbors G v (cellCPrime G v i j) := by rfl

@[simp]
theorem mem_cellD_iff {G : SimpleGraph V} {v : ℕ → V} {i j : ℕ} {a : V} :
    a ∈ cellD G v i j ↔ a ∈ cliqueSet G v ∧ ∀ s ∈ cellCPrime G v i j, ¬ G.Adj s a := by
  refine ⟨fun ⟨ha, hna⟩ ↦ ⟨ha, fun s hs hadj ↦ hna ⟨ha, s, hs, hadj⟩⟩,
    fun ⟨ha, hall⟩ ↦ ⟨ha, fun ⟨_, s, hs, hadj⟩ ↦ hall s hs hadj⟩⟩

end

end Papers.arxiv_2305_11757
