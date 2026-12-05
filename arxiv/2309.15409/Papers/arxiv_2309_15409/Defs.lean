module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael A. Henning, Sandi Klavžar, Elżbieta
   Kleszcz, Monika Pilśniak, "The Sierpi\'{n}ski Domination Number", arXiv:2309.15409,
   https://arxiv.org/abs/2309.15409. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.Domination.Bounds
public import PaperLib.Combinatorics.Domination.Contraction
public import PaperLib.Combinatorics.Domination.Packing
public import PaperLib.Combinatorics.Domination.Tree
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Definitions for *The Sierpiński Domination Number* (`arXiv:2309.15409`)

This module formalizes the core definitions from Section 1 and Section 3.1 of
Michael A. Henning, Sandi Klavžar, Elżbieta Kleszcz, and Monika Pilśniak,
*The Sierpiński Domination Number* (`arXiv:2309.15409v1`):

* `sierpinskiProduct G H f` ($G \otimes_f H$): the Sierpiński product of graphs $G$ and $H$ with
  respect to $f : V(G) \to V(H)$, on vertex set $V(G) \times V(H)$ with type-1 edges within each
  $H$-layer and type-2 connecting edges $(g, f(g'))(g', f(g))$ for $gg' \in E(G)$
  (`main.tex:97-105`).
* `sierpinskiDominationNumber G H` ($\gamma_{\mathrm{S}}(G, H)$): the minimum of
  $\gamma(G \otimes_f H)$ over all functions $f : V(G) \to V(H)$ (`main.tex:107-110`).
* `upperSierpinskiDominationNumber G H` ($\Gamma_{\mathrm{S}}(G, H)$): the maximum of
  $\gamma(G \otimes_f H)$ over all functions $f : V(G) \to V(H)$ (`main.tex:107-114`).
* `relDominationNumber G S` ($\gamma(G|S)$) and `relVertexDominationNumber G x` ($\gamma(G|x)$):
  the minimum number of vertices in $G$ needed to dominate $V(G) \setminus S$ (respectively
  $V(G) \setminus \{x\}$) (`main.tex:126-127`).
* `InClassHk k H` ($\mathcal{H}_k$, Definition 3.4, `main.tex:219-226`): the class of graphs $H$
  satisfying $\gamma(H) = k + 1$, $\gamma(H - v) = k$ for every $v \in V(H)$, and the property
  that every pair of vertices $x, y \in V(H)$ (with $x = y$ allowed) is contained in some
  $\gamma$-set of $H$.
-/

public section

namespace Papers.arxiv_2309_15409

open SimpleGraph

variable {V W : Type*}

/-! ## Sierpiński Product of Graphs -/

/-- A type-1 edge of the Sierpiński product $G \otimes_f H$ joins $(g, h)$ and $(g, h')$ inside
the same $H$-layer $gH$ whenever $hh' \in E(H)$ (`main.tex:99-100`). -/
def IsType1Edge (H : SimpleGraph W) (p q : V × W) : Prop :=
  p.1 = q.1 ∧ H.Adj p.2 q.2

@[simp]
lemma isType1Edge_iff (H : SimpleGraph W) (p q : V × W) :
    IsType1Edge H p q ↔ p.1 = q.1 ∧ H.Adj p.2 q.2 := by
  rfl

lemma isType1Edge_def (H : SimpleGraph W) (p q : V × W) :
    IsType1Edge H p q = (p.1 = q.1 ∧ H.Adj p.2 q.2) := by
  rfl

/-- A type-2 edge (connecting edge) of the Sierpiński product $G \otimes_f H$ joins $(g, f(g'))$
and $(g', f(g))$ whenever $gg' \in E(G)$ (`main.tex:101-104`). -/
def IsType2Edge (G : SimpleGraph V) (f : V → W) (p q : V × W) : Prop :=
  G.Adj p.1 q.1 ∧ p.2 = f q.1 ∧ q.2 = f p.1

@[simp]
lemma isType2Edge_iff (G : SimpleGraph V) (f : V → W) (p q : V × W) :
    IsType2Edge G f p q ↔ G.Adj p.1 q.1 ∧ p.2 = f q.1 ∧ q.2 = f p.1 := by
  rfl

lemma isType2Edge_def (G : SimpleGraph V) (f : V → W) (p q : V × W) :
    IsType2Edge G f p q = (G.Adj p.1 q.1 ∧ p.2 = f q.1 ∧ q.2 = f p.1) := by
  rfl

/-- The Sierpiński product $G \otimes_f H$ of graphs $G$ and $H$ with respect to
$f : V(G) \to V(H)$, defined on $V(G) \times V(H)$ by combining type-1 edges within each
$H$-layer and type-2 connecting edges across adjacent $H$-layers (`main.tex:97-103`). -/
def sierpinskiProduct (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W) :
    SimpleGraph (V × W) where
  Adj p q := IsType1Edge H p q ∨ IsType2Edge G f p q
  symm := ⟨fun p q h ↦ by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h1.symm, h3, h2⟩⟩
  loopless := ⟨fun p h ↦ by
    rcases h with ⟨_, h2⟩ | ⟨h1, _, _⟩
    · exact H.loopless.irrefl p.2 h2
    · exact G.loopless.irrefl p.1 h1⟩

@[simp]
lemma sierpinskiProduct_adj (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W) (p q : V × W) :
    (sierpinskiProduct G H f).Adj p q ↔
      (p.1 = q.1 ∧ H.Adj p.2 q.2) ∨ (G.Adj p.1 q.1 ∧ p.2 = f q.1 ∧ q.2 = f p.1) := by
  rfl

lemma sierpinskiProduct_adj_mk (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W)
    (g g' : V) (h h' : W) :
    (sierpinskiProduct G H f).Adj (g, h) (g', h') ↔
      (g = g' ∧ H.Adj h h') ∨ (G.Adj g g' ∧ h = f g' ∧ h' = f g) := by
  rfl

/-- Decidable adjacency on $G \otimes_f H$. -/
instance instDecidableRelSierpinskiProductAdj [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj]
    (f : V → W) : DecidableRel (sierpinskiProduct G H f).Adj :=
  fun p q ↦ decidable_of_iff _ (sierpinskiProduct_adj G H f p q).symm

/-- The $H$-layer $gH = \{g\} \times V(H)$ corresponding to a vertex $g \in V(G)$ in the
Sierpiński product $G \otimes_f H$ (`main.tex:104-105`). -/
def hLayer (g : V) : Set (V × W) :=
  {p : V × W | p.1 = g}

@[simp]
lemma mem_hLayer_iff (g : V) (p : V × W) : p ∈ (hLayer g : Set (V × W)) ↔ p.1 = g := by
  rfl

/-- A vertex of $G \otimes_f H$ is a connecting vertex if it is incident with a type-2 connecting
edge (`main.tex:104`). -/
def IsConnectingVertex (G : SimpleGraph V) (f : V → W) (p : V × W) : Prop :=
  ∃ q : V × W, IsType2Edge G f p q

@[simp]
lemma isConnectingVertex_iff (G : SimpleGraph V) (f : V → W) (p : V × W) :
    IsConnectingVertex G f p ↔ ∃ g' : V, G.Adj p.1 g' ∧ p.2 = f g' := by
  constructor
  · rintro ⟨⟨g', h'⟩, h1, h2, _⟩
    exact ⟨g', h1, h2⟩
  · rintro ⟨g', h1, h2⟩
    exact ⟨(g', f p.1), h1, h2, rfl⟩

/-! ## Sierpiński Domination Numbers -/

/-- The Sierpiński domination number $\gamma_{\mathrm{S}}(G, H) = \min_{f \in H^G}
\gamma(G \otimes_f H)$ (`main.tex:107-110`). -/
noncomputable def sierpinskiDominationNumber [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) : ℕ :=
  sInf (Set.range fun f : V → W ↦ (sierpinskiProduct G H f).dominationNumber)

lemma sierpinskiDominationNumber_def [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    sierpinskiDominationNumber G H =
      sInf (Set.range fun f : V → W ↦ (sierpinskiProduct G H f).dominationNumber) := by
  rfl

/-- The upper Sierpiński domination number $\Gamma_{\mathrm{S}}(G, H) = \max_{f \in H^G}
\gamma(G \otimes_f H)$ (`main.tex:107-114`). -/
noncomputable def upperSierpinskiDominationNumber [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) : ℕ :=
  sSup (Set.range fun f : V → W ↦ (sierpinskiProduct G H f).dominationNumber)

lemma upperSierpinskiDominationNumber_def [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    upperSierpinskiDominationNumber G H =
      sSup (Set.range fun f : V → W ↦ (sierpinskiProduct G H f).dominationNumber) := by
  rfl

lemma sierpinskiDominationNumber_le [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W) :
    sierpinskiDominationNumber G H ≤ (sierpinskiProduct G H f).dominationNumber :=
  Nat.sInf_le ⟨f, rfl⟩

lemma le_upperSierpinskiDominationNumber [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W) :
    (sierpinskiProduct G H f).dominationNumber ≤ upperSierpinskiDominationNumber G H := by
  refine le_csSup ?_ ⟨f, rfl⟩
  exact ⟨Fintype.card (V × W), by
    rintro _ ⟨g, rfl⟩
    exact (sierpinskiProduct G H g).dominationNumber_le_card⟩

lemma exists_eq_sierpinskiDominationNumber [Fintype V] [Fintype W] [Nonempty (V → W)]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    ∃ f : V → W, (sierpinskiProduct G H f).dominationNumber = sierpinskiDominationNumber G H :=
  Nat.sInf_mem (Set.range_nonempty fun f : V → W ↦ (sierpinskiProduct G H f).dominationNumber)

lemma exists_eq_upperSierpinskiDominationNumber [Fintype V] [Fintype W] [Nonempty (V → W)]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    ∃ f : V → W,
      (sierpinskiProduct G H f).dominationNumber = upperSierpinskiDominationNumber G H := by
  have hfin : (Set.range fun f : V → W ↦ (sierpinskiProduct G H f).dominationNumber).Finite :=
    Set.finite_range _
  exact Nat.sSup_mem (Set.range_nonempty _) hfin.bddAbove

lemma le_sierpinskiDominationNumber_iff [Fintype V] [Fintype W] [Nonempty (V → W)]
    (G : SimpleGraph V) (H : SimpleGraph W) (m : ℕ) :
    m ≤ sierpinskiDominationNumber G H ↔
      ∀ f : V → W, m ≤ (sierpinskiProduct G H f).dominationNumber := by
  constructor
  · intro hm f
    exact hm.trans (sierpinskiDominationNumber_le G H f)
  · intro h
    obtain ⟨f, hf⟩ := exists_eq_sierpinskiDominationNumber G H
    rw [← hf]
    exact h f

lemma upperSierpinskiDominationNumber_le_iff [Fintype V] [Fintype W] [Nonempty (V → W)]
    (G : SimpleGraph V) (H : SimpleGraph W) (m : ℕ) :
    upperSierpinskiDominationNumber G H ≤ m ↔
      ∀ f : V → W, (sierpinskiProduct G H f).dominationNumber ≤ m := by
  constructor
  · intro hm f
    exact (le_upperSierpinskiDominationNumber G H f).trans hm
  · intro h
    obtain ⟨f, hf⟩ := exists_eq_upperSierpinskiDominationNumber G H
    rw [← hf]
    exact h f

lemma sierpinskiDominationNumber_le_upperSierpinskiDominationNumber
    [Fintype V] [Fintype W] [Nonempty (V → W)]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    sierpinskiDominationNumber G H ≤ upperSierpinskiDominationNumber G H := by
  obtain ⟨f⟩ := ‹Nonempty (V → W)›
  exact (sierpinskiDominationNumber_le G H f).trans (le_upperSierpinskiDominationNumber G H f)

/-! ## Relative Domination Number $\gamma(G|S)$ and $\gamma(G|x)$ -/

/-- The relative domination number $\gamma(G|S)$ is the minimum number of vertices in $G$ needed
to dominate $V(G) \setminus S$, where vertices in $S$ are assumed already dominated but may still
belong to a minimum dominating set (`main.tex:126-127`). -/
noncomputable def relDominationNumber [Fintype V] (G : SimpleGraph V) (S : Set V) : ℕ :=
  G.subsetDominationNumber Sᶜ

lemma relDominationNumber_def [Fintype V] (G : SimpleGraph V) (S : Set V) :
    relDominationNumber G S = G.subsetDominationNumber Sᶜ := by
  rfl

/-- The single-vertex relative domination number $\gamma(G|x) = \gamma(G|\{x\})$, the minimum
number of vertices in $G$ needed to dominate $V(G) \setminus \{x\}$ (`main.tex:126-127`). -/
noncomputable def relVertexDominationNumber [Fintype V] (G : SimpleGraph V) (x : V) : ℕ :=
  relDominationNumber G {x}

@[simp]
lemma relVertexDominationNumber_eq_relDominationNumber_singleton [Fintype V]
    (G : SimpleGraph V) (x : V) :
    relVertexDominationNumber G x = relDominationNumber G {x} := by
  rfl

lemma relVertexDominationNumber_def [Fintype V] (G : SimpleGraph V) (x : V) :
    relVertexDominationNumber G x = G.subsetDominationNumber ({x} : Set V)ᶜ := by
  rfl

lemma relDominationNumber_le_dominationNumber [Fintype V] (G : SimpleGraph V) (S : Set V) :
    relDominationNumber G S ≤ G.dominationNumber := by
  rw [relDominationNumber_def, ← G.subsetDominationNumber_univ]
  exact G.subsetDominationNumber_mono_set (Set.subset_univ _)

lemma relVertexDominationNumber_le_dominationNumber [Fintype V] (G : SimpleGraph V) (x : V) :
    relVertexDominationNumber G x ≤ G.dominationNumber :=
  relDominationNumber_le_dominationNumber G {x}

/-! ## The Graph Class $\mathcal{H}_k$ (Definition 3.4) -/

/-- Definition 3.4 (`defn1`, `main.tex:219-226`): For $k \ge 1$, a graph $H$ belongs to the class
$\mathcal{H}_k$ if:
(a) $\gamma(H) = k + 1$ and $\gamma(H - v) = k$ for every vertex $v \in V(H)$, and
(b) for every $x, y \in V(H)$ (where $x = y$ is allowed), there exists a $\gamma$-set of $H$
containing both $x$ and $y$. -/
structure InClassHk [Fintype W] (k : ℕ) (H : SimpleGraph W) : Prop where
  /-- $\gamma(H) = k + 1$. -/
  dominationNumber_eq : H.dominationNumber = k + 1
  /-- $\gamma(H - v) = k$ for every $v \in V(H)$. -/
  dominationNumber_deleteVertex_eq : ∀ v : W, [Fintype {w : W // w ≠ v}] →
    (H.deleteVertex v).dominationNumber = k
  /-- Every pair of vertices $x, y \in V(H)$ is contained in some $\gamma$-set of $H$. -/
  exists_gammaSet_mem : ∀ x y : W, ∃ D : Finset W,
    H.IsDominatingSet (D : Set W) ∧ D.card = k + 1 ∧ x ∈ D ∧ y ∈ D

lemma InClassHk.nonempty [Fintype W] {k : ℕ} {H : SimpleGraph W} (hH : InClassHk k H) :
    Nonempty W := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h0 : H.dominationNumber = 0 := H.dominationNumber_of_isEmpty
  have h1 : H.dominationNumber = k + 1 := hH.dominationNumber_eq
  omega

/-! ## Layer Slices and Reassembly in $G \otimes_f H$ -/

/-- The slice $D_g = \{w \in V(H) \mid (g, w) \in D\}$ of a vertex finset
$D \subseteq V(G) \times V(H)$ in the $H$-layer $gH$. -/
def layerSlice [Fintype W] [DecidableEq V] [DecidableEq W]
    (D : Finset (V × W)) (g : V) : Finset W :=
  Finset.univ.filter fun w ↦ (g, w) ∈ D

@[simp]
lemma mem_layerSlice [Fintype W] [DecidableEq V] [DecidableEq W]
    (D : Finset (V × W)) (g : V) (w : W) :
    w ∈ layerSlice D g ↔ (g, w) ∈ D := by
  simp [layerSlice]

lemma sum_card_layerSlice [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (D : Finset (V × W)) :
    ∑ g : V, (layerSlice D g).card = D.card := by
  have h1 : D.card = ∑ p : V × W, if p ∈ D then 1 else 0 := by
    simp
  rw [h1, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  simp [layerSlice]

/-- Reassembling a family of per-layer finsets $D_g \subseteq V(H)$ into
$\bigcup_{g \in V(G)} (\{g\} \times D_g) \subseteq V(G) \times V(H)$. -/
def layerBiUnion [Fintype V] [Fintype W] [DecidableEq W]
    (D : V → Finset W) : Finset (V × W) :=
  Finset.univ.filter fun p : V × W ↦ p.2 ∈ D p.1

@[simp]
lemma mem_layerBiUnion [Fintype V] [Fintype W] [DecidableEq W]
    (D : V → Finset W) (p : V × W) :
    p ∈ layerBiUnion D ↔ p.2 ∈ D p.1 := by
  simp [layerBiUnion]

@[simp]
lemma layerSlice_layerBiUnion [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (D : V → Finset W) (g : V) :
    layerSlice (layerBiUnion D) g = D g := by
  ext w
  simp

@[simp]
lemma card_layerBiUnion [Fintype V] [Fintype W] [DecidableEq W]
    (D : V → Finset W) :
    (layerBiUnion D).card = ∑ g : V, (D g).card := by
  classical
  rw [← sum_card_layerSlice (layerBiUnion D)]
  simp

lemma mem_or_adj_or_type2_of_isDominatingSet_sierpinskiProduct
    [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} {f : V → W} {D : Finset (V × W)}
    (hD : (sierpinskiProduct G H f).IsDominatingSet (D : Set (V × W))) (g : V) (w : W) :
    (w ∈ layerSlice D g ∨ ∃ w' ∈ layerSlice D g, H.Adj w' w) ∨
      ∃ g' : V, G.Adj g g' ∧ w = f g' ∧ f g ∈ layerSlice D g' := by
  by_cases hw : (g, w) ∈ D
  · exact Or.inl (Or.inl (by simpa using hw))
  · obtain ⟨⟨g', w'⟩, hmem, hadj⟩ := hD (g, w) hw
    rw [sierpinskiProduct_adj_mk] at hadj
    rcases hadj with ⟨rfl, hadj⟩ | ⟨hadj, rfl, rfl⟩
    · exact Or.inl (Or.inr ⟨w', by simpa using hmem, hadj.symm⟩)
    · exact Or.inr ⟨g', hadj, rfl, by simpa using hmem⟩

lemma isDominatingSet_layerBiUnion_iff
    [Fintype V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W) (D : V → Finset W) :
    (sierpinskiProduct G H f).IsDominatingSet (layerBiUnion D : Set (V × W)) ↔
      ∀ g : V, ∀ w : W,
        (w ∈ D g ∨ ∃ w' ∈ D g, H.Adj w' w) ∨
          ∃ g' : V, G.Adj g g' ∧ w = f g' ∧ f g ∈ D g' := by
  classical
  constructor
  · intro hD g w
    simpa using mem_or_adj_or_type2_of_isDominatingSet_sierpinskiProduct hD g w
  · intro h ⟨g, w⟩ hgw
    have hnot : w ∉ D g := by simpa using hgw
    rcases h g w with (hmem | ⟨w', hw', hadj⟩) | ⟨g', hadj, rfl, hfg⟩
    · exact (hnot hmem).elim
    · exact ⟨(g, w'), by simpa using hw', Or.inl ⟨rfl, hadj.symm⟩⟩
    · exact ⟨(g', f g), by simpa using hfg, Or.inr ⟨hadj, rfl, rfl⟩⟩

/-! ## Closed-Neighborhood Bounds and Observation 3.1 (`main.tex:173-175`) -/

lemma card_closedNeighborFinset_of_le_cycleGraph {m : ℕ} {G : SimpleGraph (Fin m)}
    (hG : G ≤ cycleGraph m) (v : Fin m) :
    (G.closedNeighborFinset v).card ≤ 3 := by
  have hm : 0 < m := Nat.pos_of_ne_zero fun h ↦ by subst h; exact Fin.elim0 v
  have : NeZero m := ⟨by omega⟩
  have hsub : G.closedNeighborFinset v ⊆ ({v, v + 1, v - 1} : Finset (Fin m)) := by
    intro w hw
    rw [mem_closedNeighborFinset] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hw with rfl | hadj
    · exact Or.inl rfl
    · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj (hG hadj) with rfl | h
      · exact Or.inr (Or.inl rfl)
      · right; right
        rw [h, add_sub_cancel_right]
  refine (Finset.card_le_card hsub).trans ?_
  exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
    (by simp)))

lemma card_finsetClosedNeighborFinset_of_le_cycleGraph {m : ℕ} {G : SimpleGraph (Fin m)}
    (hG : G ≤ cycleGraph m) (D : Finset (Fin m)) :
    (G.finsetClosedNeighborFinset D).card ≤ 3 * D.card := by
  rw [finsetClosedNeighborFinset_eq_biUnion_closedNeighborFinset]
  refine Finset.card_biUnion_le.trans ?_
  calc
    ∑ v ∈ D, (G.closedNeighborFinset v).card ≤ ∑ _v ∈ D, 3 :=
      Finset.sum_le_sum fun v _ ↦ card_closedNeighborFinset_of_le_cycleGraph hG v
    _ = 3 * D.card := by simp [Nat.mul_comm]

lemma card_le_three_mul_card_of_isSubsetDominatingSet_of_le_cycleGraph {m : ℕ}
    {G : SimpleGraph (Fin m)} (hG : G ≤ cycleGraph m) {X D : Finset (Fin m)}
    (hD : G.IsSubsetDominatingSet (X : Set (Fin m)) (D : Set (Fin m))) :
    X.card ≤ 3 * D.card := by
  have hsub : X ⊆ G.finsetClosedNeighborFinset D := by
    intro x hx
    have hx' : x ∈ G.setClosedNeighborSet (D : Set (Fin m)) := hD hx
    simpa using hx'
  exact (Finset.card_le_card hsub).trans (card_finsetClosedNeighborFinset_of_le_cycleGraph hG D)

lemma div_three_le_dominationNumber_of_le_cycleGraph {m : ℕ} {G : SimpleGraph (Fin m)}
    (hG : G ≤ cycleGraph m) :
    (m + 2) / 3 ≤ G.dominationNumber := by
  obtain ⟨D, hD, hcard⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
  have hD' : G.IsSubsetDominatingSet (Finset.univ : Finset (Fin m)) (D : Set (Fin m)) := by
    simpa [isSubsetDominatingSet_univ_iff] using hD
  have hle := card_le_three_mul_card_of_isSubsetDominatingSet_of_le_cycleGraph hG hD'
  simp only [Finset.card_univ, Fintype.card_fin] at hle
  omega

/-- The domination number of the cycle graph $C_n$ is $\lceil n / 3 \rceil = (n + 2) / 3$
(`main.tex:173-175`). -/
theorem dominationNumber_cycleGraph (n : ℕ) :
    (cycleGraph n).dominationNumber = (n + 2) / 3 := by
  apply le_antisymm
  · obtain ⟨D, hD, hcard⟩ := (pathGraph n).exists_isDominatingSet_card_eq_dominationNumber
    rw [SimpleGraph.dominationNumber_pathGraph] at hcard
    rw [← hcard]
    exact (cycleGraph n).dominationNumber_le_of_isDominatingSet (hD.of_le pathGraph_le_cycleGraph)
  · exact div_three_le_dominationNumber_of_le_cycleGraph le_rfl

/-- Observation 3.1 (`main.tex:173-175`): For $n \ge 3$ (and unconditionally for all
$n : \mathbb{N}$), $\gamma(P_n) = \gamma(C_n) = \lceil n / 3 \rceil$. -/
theorem observation_3_1 (n : ℕ) :
    (pathGraph n).dominationNumber = (n + 2) / 3 ∧
      (cycleGraph n).dominationNumber = (n + 2) / 3 :=
  ⟨SimpleGraph.dominationNumber_pathGraph n, dominationNumber_cycleGraph n⟩

lemma dominationNumber_sierpinskiProduct_le_card_mul [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W) :
    (sierpinskiProduct G H f).dominationNumber ≤ Fintype.card V * H.dominationNumber := by
  classical
  obtain ⟨DH, hDH, hcard⟩ := H.exists_isDominatingSet_card_eq_dominationNumber
  have hdom : (sierpinskiProduct G H f).IsDominatingSet
      (layerBiUnion (fun _ : V ↦ DH) : Set (V × W)) := by
    rw [isDominatingSet_layerBiUnion_iff]
    intro g w
    by_cases hw : w ∈ DH
    · exact Or.inl (Or.inl hw)
    · obtain ⟨w', hw', hadj⟩ := hDH w hw
      exact Or.inl (Or.inr ⟨w', hw', hadj.symm⟩)
  refine ((sierpinskiProduct G H f).dominationNumber_le_of_isDominatingSet hdom).trans ?_
  simp [hcard]

lemma isSubsetDominatingSet_layerSlice_cycleGraph {n : ℕ} [NeZero n]
    [Fintype W] [DecidableEq W] {H : SimpleGraph W} {f : Fin n → W}
    {D : Finset (Fin n × W)}
    (hD : (sierpinskiProduct (cycleGraph n) H f).IsDominatingSet (D : Set (Fin n × W)))
    (i : Fin n) :
    H.IsSubsetDominatingSet (({f (i - 1), f (i + 1)} : Finset W)ᶜ : Finset W)
      (layerSlice D i : Set W) := by
  rw [isSubsetDominatingSet_iff]
  intro w hw
  have hw' : w ≠ f (i + 1) ∧ w ≠ f (i - 1) := by
    simpa [Finset.mem_compl] using hw
  rcases mem_or_adj_or_type2_of_isDominatingSet_sierpinskiProduct hD i w with h1 | ⟨j, hadj, rfl, _⟩
  · exact h1
  · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | h
    · exact (hw'.1 rfl).elim
    · have : j = i - 1 := by rw [h, add_sub_cancel_right]
      exact (hw'.2 (by rw [this])).elim

lemma sub_two_le_three_mul_card_layerSlice_cycleGraph {n m : ℕ} [NeZero n]
    {f : Fin n → Fin m} {D : Finset (Fin n × Fin m)}
    (hD : (sierpinskiProduct (cycleGraph n) (cycleGraph m) f).IsDominatingSet
      (D : Set (Fin n × Fin m))) (i : Fin n) :
    m - 2 ≤ 3 * (layerSlice D i).card := by
  have hsub := isSubsetDominatingSet_layerSlice_cycleGraph hD i
  have hle := card_le_three_mul_card_of_isSubsetDominatingSet_of_le_cycleGraph le_rfl hsub
  have hc : m - 2 ≤ (({f (i - 1), f (i + 1)} : Finset (Fin m))ᶜ : Finset (Fin m)).card := by
    rw [Finset.card_compl, Fintype.card_fin]
    have : ({f (i - 1), f (i + 1)} : Finset (Fin m)).card ≤ 2 :=
      (Finset.card_insert_le _ _).trans (by simp)
    omega
  exact hc.trans hle

end Papers.arxiv_2309_15409
