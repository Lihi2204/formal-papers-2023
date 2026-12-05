module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Carmon, Amir Yehudayoff, "Dual
   Systolic Graphs", arXiv:2304.05456, https://arxiv.org/abs/2304.05456. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeColoring.ColorSubgraph
public import PaperLib.Combinatorics.SpectralGraph.SpectralCutBounds
public import Mathlib.Combinatorics.Graph.Simple

/-!
# Core Definitions for Dual Systolic Graphs

Core expansion, isoperimetric profile, and edge-color operations from Daniel Carmon and Amir
Yehudayoff, "Dual systolic graphs" (`arXiv:2304.05456`):

- Cross-edge count `crossEdgeCount`, edge expansion `edgeExpansion`, and isoperimetric profiles
  `isoProfile` (`WithTop ℝ`) and `isoProfileReal` (`ℝ`).
- Cut decomposition `edgeCutCount_union_add_two_mul_crossEdgeCount` and isomorphism invariance.
- Color-deleted spanning subgraphs `deleteColor`, prefix-color subgraphs `prefixColorSubgraph`, and
  the contracted multigraph `contractExceptColor` on `Mathlib`'s `Graph` type, with looplessness
  (`loopless_contractExceptColor_iff_no_single_color_cycle`) and simplicity
  (`simple_contractExceptColor_iff`) characterizations.

## Main declarations

- `Papers.arxiv_2304_05456.edgeExpansion`, `Papers.arxiv_2304_05456.isoProfile`,
  `Papers.arxiv_2304_05456.isoProfileReal`
- `Papers.arxiv_2304_05456.deleteColor`, `Papers.arxiv_2304_05456.prefixColorSubgraph`,
  `Papers.arxiv_2304_05456.contractExceptColor`
- `Papers.arxiv_2304_05456.loopless_contractExceptColor_iff_no_single_color_cycle`,
  `Papers.arxiv_2304_05456.simple_contractExceptColor_iff`

## Source correspondence

- `main.tex:190-200`: `deleteColor`, `contractExceptColor`, `loopless_contractExceptColor_iff`,
  and `loopless_contractExceptColor_iff_no_single_color_cycle`.
- `main.tex:668-679`: `simple_contractExceptColor_iff`.
- `main.tex:750-757`: `edgeExpansion`, `isoProfile`, `isoProfileReal`.
- `main.tex:852-857`: `prefixColorSubgraph` and its boundary characterizations.

## Formalization Notes

None.
-/

universe u

public section

open Finset SimpleGraph

namespace Papers.arxiv_2304_05456

/-! ### 1. Edge Expansion and Isoperimetric Profile -/

section CrossEdgeCount

variable {V : Type*}

/-- Number of edges of `G` with one endpoint in `A` and the other in `B`. -/
def crossEdgeCount (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) : ℕ :=
  (G.interedges A B).card

/-- Definitional expansion of `crossEdgeCount`. -/
theorem crossEdgeCount_def (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    crossEdgeCount G A B = (G.interedges A B).card := by
  rw [crossEdgeCount.eq_1]

end CrossEdgeCount

section IsoperimetryDefs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The edge expansion $\phi_G(U) = |\partial_G(U)| / |U|$ of a vertex subset `U : Finset V`. -/
noncomputable def edgeExpansion (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) : ℝ :=
  (G.edgeCutCount U : ℝ) / (U.card : ℝ)

/-- Definitional expansion of `edgeExpansion`. -/
theorem edgeExpansion_def (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    edgeExpansion G U = (G.edgeCutCount U : ℝ) / (U.card : ℝ) := by
  rw [edgeExpansion.eq_1]

/-- Nonnegativity of `edgeExpansion`. -/
theorem edgeExpansion_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    0 ≤ edgeExpansion G U := by
  rw [edgeExpansion_def]
  positivity

/-- For any `d`-regular graph, a singleton vertex set `{v}` has edge expansion `d`. -/
theorem edgeExpansion_singleton_of_regular {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (v : V) :
    edgeExpansion G {v} = (d : ℝ) := by
  rw [edgeExpansion_def, Finset.card_singleton, Nat.cast_one, div_one]
  have hcut : G.edgeCutCount {v} = d := by
    rw [G.edgeCutCount_eq_card_filter, ← hreg.degree_eq v, ← G.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
    · rintro ⟨a, b⟩ hp
      simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, true_and] at hp
      rcases hp with ⟨rfl, _, hab⟩
      exact (G.mem_neighborFinset a b).mpr hab
    · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ hbeq
      simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, true_and] at hp₁ hp₂
      rcases hp₁ with ⟨rfl, _⟩
      rcases hp₂ with ⟨rfl, _⟩
      exact Prod.ext rfl hbeq
    · intro b hb
      have hadj : G.Adj v b := (G.mem_neighborFinset v b).mp hb
      exact ⟨(v, b), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Finset.mem_singleton_self v,
          fun hbv ↦ hadj.ne' (Finset.mem_singleton.mp hbv), hadj⟩, rfl⟩
  rw [hcut]

/-- The extended-real isoperimetric profile $P_G(s) = \inf \{\phi_G(U) : |U| = s\}$ in
`WithTop ℝ` (taking value `⊤` when no subset of size `s` exists). -/
noncomputable def isoProfile (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℕ) : WithTop ℝ :=
  sInf ((fun U : Finset V ↦ (edgeExpansion G U : WithTop ℝ)) '' {U : Finset V | U.card = s})

/-- Definitional expansion of `isoProfile`. -/
theorem isoProfile_def (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℕ) :
    isoProfile G s =
      sInf ((fun U : Finset V ↦ (edgeExpansion G U : WithTop ℝ)) ''
        {U : Finset V | U.card = s}) := by
  rw [isoProfile.eq_1]

/-- Lower-bound characterization for `isoProfile` (`WithTop ℝ`). -/
theorem le_isoProfile_iff (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℕ) (b : ℝ) :
    (b : WithTop ℝ) ≤ isoProfile G s ↔
      ∀ U : Finset V, U.card = s → b ≤ edgeExpansion G U := by
  rw [isoProfile_def]
  have hbdd : BddBelow ((fun U : Finset V ↦ (edgeExpansion G U : WithTop ℝ)) ''
      {U : Finset V | U.card = s}) :=
    ⟨(0 : WithTop ℝ), by
      rintro _ ⟨U, _, rfl⟩
      exact WithTop.coe_le_coe.mpr (edgeExpansion_nonneg G U)⟩
  rw [le_isGLB_iff (WithTop.isGLB_sInf' hbdd)]
  exact ⟨fun h U hU ↦ WithTop.coe_le_coe.mp (h ⟨U, hU, rfl⟩),
    fun h y ⟨U, hU, hy⟩ ↦ hy ▸ WithTop.coe_le_coe.mpr (h U hU)⟩

/-- The real-valued isoperimetric profile $P_G(s) = \inf \{\phi_G(U) : |U| = s\}$. -/
noncomputable def isoProfileReal (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℕ) : ℝ :=
  sInf ((fun U : Finset V ↦ edgeExpansion G U) '' {U : Finset V | U.card = s})

/-- Definitional expansion of `isoProfileReal`. -/
theorem isoProfileReal_def (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℕ) :
    isoProfileReal G s =
      sInf ((fun U : Finset V ↦ edgeExpansion G U) '' {U : Finset V | U.card = s}) := by
  rw [isoProfileReal.eq_1]

/-- Lower-bound characterization for `isoProfileReal` when a subset of size `s` exists. -/
theorem le_isoProfileReal_iff (G : SimpleGraph V) [DecidableRel G.Adj] {s : ℕ}
    (hex : ∃ U : Finset V, U.card = s) (b : ℝ) :
    b ≤ isoProfileReal G s ↔ ∀ U : Finset V, U.card = s → b ≤ edgeExpansion G U := by
  rw [isoProfileReal_def]
  obtain ⟨U₀, hU₀⟩ := hex
  have hne : ((fun U : Finset V ↦ edgeExpansion G U) '' {U : Finset V | U.card = s}).Nonempty :=
    ⟨edgeExpansion G U₀, U₀, hU₀, rfl⟩
  have hbdd : BddBelow ((fun U : Finset V ↦ edgeExpansion G U) '' {U : Finset V | U.card = s}) :=
    ⟨0, by rintro _ ⟨U, _, rfl⟩; exact edgeExpansion_nonneg G U⟩
  rw [le_csInf_iff hbdd hne]
  simp only [Set.mem_image, Set.mem_ofPred_eq, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]

/-- Cut decomposition for disjoint vertex subsets:
`∂(A ∪ B) + 2 * e(A, B) = ∂(A) + ∂(B)`. -/
theorem edgeCutCount_union_add_two_mul_crossEdgeCount (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V} (hAB : Disjoint A B) :
    G.edgeCutCount (A ∪ B) + 2 * crossEdgeCount G A B =
      G.edgeCutCount A + G.edgeCutCount B := by
  have hfilter : ∀ S : Finset V, G.edgeCutCount S =
      #{p : V × V | p.1 ∈ S ∧ p.2 ∉ S ∧ G.Adj p.1 p.2} := G.edgeCutCount_eq_card_filter
  rw [hfilter (A ∪ B), hfilter A, hfilter B, crossEdgeCount_def]
  have hA : ({p : V × V | p.1 ∈ A ∧ p.2 ∉ A ∧ G.Adj p.1 p.2} : Finset (V × V)) =
      ({p : V × V | p.1 ∈ A ∧ p.2 ∉ A ∪ B ∧ G.Adj p.1 p.2} : Finset (V × V)) ∪
        G.interedges A B := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_union,
      SimpleGraph.mem_interedges_iff, true_and]
    constructor
    · rintro ⟨hu, hvA, hadj⟩
      by_cases hvB : v ∈ B
      · exact Or.inr ⟨hu, hvB, hadj⟩
      · exact Or.inl ⟨hu, fun h ↦ h.elim hvA hvB, hadj⟩
    · rintro (⟨hu, hv, hadj⟩ | ⟨hu, hvB, hadj⟩)
      · exact ⟨hu, fun h ↦ hv (Or.inl h), hadj⟩
      · exact ⟨hu, Finset.disjoint_right.mp hAB hvB, hadj⟩
  have hB : ({p : V × V | p.1 ∈ B ∧ p.2 ∉ B ∧ G.Adj p.1 p.2} : Finset (V × V)) =
      ({p : V × V | p.1 ∈ B ∧ p.2 ∉ A ∪ B ∧ G.Adj p.1 p.2} : Finset (V × V)) ∪
        G.interedges B A := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_union,
      SimpleGraph.mem_interedges_iff, true_and]
    constructor
    · rintro ⟨hu, hvB, hadj⟩
      by_cases hvA : v ∈ A
      · exact Or.inr ⟨hu, hvA, hadj⟩
      · exact Or.inl ⟨hu, fun h ↦ h.elim hvA hvB, hadj⟩
    · rintro (⟨hu, hv, hadj⟩ | ⟨hu, hvA, hadj⟩)
      · exact ⟨hu, fun h ↦ hv (Or.inr h), hadj⟩
      · exact ⟨hu, Finset.disjoint_left.mp hAB hvA, hadj⟩
  have hdA : Disjoint
      ({p : V × V | p.1 ∈ A ∧ p.2 ∉ A ∪ B ∧ G.Adj p.1 p.2} : Finset (V × V))
      (G.interedges A B) := by
    rw [Finset.disjoint_left]
    rintro ⟨u, v⟩ h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_union, true_and] at h1
    simp only [SimpleGraph.mem_interedges_iff] at h2
    exact h1.2.1 (Or.inr h2.2.1)
  have hdB : Disjoint
      ({p : V × V | p.1 ∈ B ∧ p.2 ∉ A ∪ B ∧ G.Adj p.1 p.2} : Finset (V × V))
      (G.interedges B A) := by
    rw [Finset.disjoint_left]
    rintro ⟨u, v⟩ h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_union, true_and] at h1
    simp only [SimpleGraph.mem_interedges_iff] at h2
    exact h1.2.1 (Or.inl h2.2.1)
  have hAB_split : ({p : V × V | p.1 ∈ A ∪ B ∧ p.2 ∉ A ∪ B ∧ G.Adj p.1 p.2} : Finset (V × V)) =
      ({p : V × V | p.1 ∈ A ∧ p.2 ∉ A ∪ B ∧ G.Adj p.1 p.2} : Finset (V × V)) ∪
        ({p : V × V | p.1 ∈ B ∧ p.2 ∉ A ∪ B ∧ G.Adj p.1 p.2} : Finset (V × V)) := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_union, true_and]
    tauto
  have hdAB : Disjoint
      ({p : V × V | p.1 ∈ A ∧ p.2 ∉ A ∪ B ∧ G.Adj p.1 p.2} : Finset (V × V))
      ({p : V × V | p.1 ∈ B ∧ p.2 ∉ A ∪ B ∧ G.Adj p.1 p.2} : Finset (V × V)) := by
    rw [Finset.disjoint_left]
    rintro ⟨u, v⟩ h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact Finset.disjoint_left.mp hAB h1.1 h2.1
  have hcomm : (G.interedges B A).card = (G.interedges A B).card := by
    have := G.symm
    exact Rel.card_interedges_comm (r := G.Adj) B A
  have hcA := Finset.card_union_of_disjoint hdA
  have hcB := Finset.card_union_of_disjoint hdB
  have hcAB := Finset.card_union_of_disjoint hdAB
  rw [← hA] at hcA
  rw [← hB] at hcB
  rw [← hAB_split] at hcAB
  omega

/-- Graph isomorphisms preserve `edgeCutCount`. -/
theorem edgeCutCount_iso {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (U : Finset V) :
    H.edgeCutCount (U.map e.toEquiv.toEmbedding) = G.edgeCutCount U := by
  rw [H.edgeCutCount_eq_card_filter, G.edgeCutCount_eq_card_filter]
  refine (Finset.card_bij (fun p _ ↦ (e p.1, e p.2)) ?_ ?_ ?_).symm
  · intro ⟨u, v⟩ hp
    obtain ⟨hu, hv, hadj⟩ := (Finset.mem_filter.mp hp).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Finset.mem_map.mpr ⟨u, hu, rfl⟩,
      fun h ↦ by
        obtain ⟨w, hw, hew⟩ := Finset.mem_map.mp h
        exact hv (e.injective hew ▸ hw),
      e.map_rel_iff.mpr hadj⟩
  · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
    obtain ⟨ha, hb⟩ := Prod.mk.inj h
    exact Prod.ext (e.injective ha) (e.injective hb)
  · intro ⟨a, b⟩ hp
    obtain ⟨ha, hb, hadj⟩ := (Finset.mem_filter.mp hp).2
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp ha
    refine ⟨(u, e.symm b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu,
      fun hu' ↦ hb (Finset.mem_map.mpr ⟨e.symm b, hu', e.apply_symm_apply b⟩),
      e.map_rel_iff.mp (by simpa using hadj)⟩, ?_⟩
    simp

/-- Graph isomorphisms preserve `edgeExpansion`. -/
theorem edgeExpansion_iso {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (U : Finset V) :
    edgeExpansion H (U.map e.toEquiv.toEmbedding) = edgeExpansion G U := by
  rw [edgeExpansion_def, edgeExpansion_def, edgeCutCount_iso e U, Finset.card_map]

end IsoperimetryDefs

/-! ### 2. Color-Deleted Subgraphs and Contraction Multigraphs -/

section ColorOperations

variable {V : Type*} {G : SimpleGraph V} {d : ℕ}

/-- The spanning subgraph $G_{-i}$ obtained from `G` by deleting all edges of color `i`. -/
def deleteColor (χ : G.EdgeLabeling (Fin d)) (i : Fin d) : SimpleGraph V :=
  χ.colorSubgraph {j : Fin d | j ≠ i}

/-- Definitional expansion of `deleteColor`. -/
theorem deleteColor_def (χ : G.EdgeLabeling (Fin d)) (i : Fin d) :
    deleteColor χ i = χ.colorSubgraph {j : Fin d | j ≠ i} := by
  rw [deleteColor.eq_1]

/-- Adjacency characterization for `deleteColor`. -/
@[simp, grind =]
theorem deleteColor_adj {χ : G.EdgeLabeling (Fin d)} {i : Fin d} {u v : V} :
    (deleteColor χ i).Adj u v ↔ ∃ h : G.Adj u v, χ.get u v h ≠ i := by
  rw [deleteColor_def, χ.colorSubgraph_adj]
  rfl

/-- `deleteColor χ i` is a spanning subgraph of `G`. -/
theorem deleteColor_le (χ : G.EdgeLabeling (Fin d)) (i : Fin d) : deleteColor χ i ≤ G := by
  rw [deleteColor_def]
  exact χ.colorSubgraph_le _

/-- Deleting color `i` equals `G \ χ.labelGraph i`. -/
theorem deleteColor_eq_sdiff_labelGraph (χ : G.EdgeLabeling (Fin d)) (i : Fin d) :
    deleteColor χ i = G \ χ.labelGraph i := by
  have hset : ({j : Fin d | j ≠ i} : Set (Fin d)) = ({i} : Set (Fin d))ᶜ := by
    ext j; simp
  rw [deleteColor_def, hset, χ.colorSubgraph_compl, χ.colorSubgraph_singleton]

/-- The spanning subgraph obtained by keeping only edges of colors strictly below `i`. -/
def prefixColorSubgraph (χ : G.EdgeLabeling (Fin d)) (i : Fin d) : SimpleGraph V :=
  χ.colorSubgraph {j : Fin d | j < i}

/-- Definitional expansion of `prefixColorSubgraph`. -/
theorem prefixColorSubgraph_def (χ : G.EdgeLabeling (Fin d)) (i : Fin d) :
    prefixColorSubgraph χ i = χ.colorSubgraph {j : Fin d | j < i} := by
  rw [prefixColorSubgraph.eq_1]

/-- Adjacency characterization for `prefixColorSubgraph`. -/
@[simp, grind =]
theorem prefixColorSubgraph_adj {χ : G.EdgeLabeling (Fin d)} {i : Fin d} {u v : V} :
    (prefixColorSubgraph χ i).Adj u v ↔ ∃ h : G.Adj u v, χ.get u v h < i := by
  rw [prefixColorSubgraph_def, χ.colorSubgraph_adj]
  rfl

/-- `prefixColorSubgraph χ i` is a spanning subgraph of `G`. -/
theorem prefixColorSubgraph_le (χ : G.EdgeLabeling (Fin d)) (i : Fin d) :
    prefixColorSubgraph χ i ≤ G := by
  rw [prefixColorSubgraph_def]
  exact χ.colorSubgraph_le _

/-- For the smallest color `0`, `prefixColorSubgraph` is edgeless (`⊥`). -/
@[simp]
theorem prefixColorSubgraph_zero (χ : G.EdgeLabeling (Fin (d + 1))) :
    prefixColorSubgraph χ 0 = ⊥ := by
  ext u v
  simp only [prefixColorSubgraph_adj, Fin.lt_def, Fin.val_zero, Nat.not_lt_zero, exists_false,
    bot_adj]

/-- For the largest color `Fin.last d`, `prefixColorSubgraph` coincides with `deleteColor`. -/
@[simp]
theorem prefixColorSubgraph_last (χ : G.EdgeLabeling (Fin (d + 1))) :
    prefixColorSubgraph χ (Fin.last d) = deleteColor χ (Fin.last d) := by
  ext u v
  simp only [prefixColorSubgraph_adj, deleteColor_adj, Fin.lt_def, Fin.val_last,
    ne_eq, Fin.ext_iff]
  refine exists_congr fun h ↦ ⟨fun hlt ↦ hlt.ne, fun hne ↦ Nat.lt_of_le_of_ne ?_ hne⟩
  exact Nat.le_of_lt_succ (χ.get u v h).isLt

/-- The multigraph obtained from `G` by contracting all edges of color `≠ i`. Its vertices are
connected components of `deleteColor χ i`, and its edges are the edges of `G` colored `i`. -/
def contractExceptColor (χ : G.EdgeLabeling (Fin d)) (i : Fin d) :
    Graph (deleteColor χ i).ConnectedComponent G.edgeSet where
  vertexSet := Set.univ
  edgeSet := {e : G.edgeSet | χ e = i}
  IsLink e C₁ C₂ :=
    χ e = i ∧ ∃ u v : V, e.1 = s(u, v) ∧
      (deleteColor χ i).connectedComponentMk u = C₁ ∧
      (deleteColor χ i).connectedComponentMk v = C₂
  isLink_symm e he := ⟨fun C₁ C₂ ⟨hcol, u, v, heq, hu, hv⟩ ↦
    ⟨hcol, v, u, by rw [heq, Sym2.eq_swap], hv, hu⟩⟩
  eq_or_eq_of_isLink_of_isLink e C₁ C₂ D₁ D₂ hC hD := by
    obtain ⟨_, u₁, v₁, he₁, hu₁, hv₁⟩ := hC
    obtain ⟨_, u₂, v₂, he₂, hu₂, hv₂⟩ := hD
    rw [he₁, Sym2.eq_iff] at he₂
    rcases he₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl (hu₁.symm.trans hu₂)
    · exact Or.inr (hu₁.symm.trans hv₂)
  edge_mem_iff_exists_isLink e := by
    refine ⟨fun he ↦ ?_, fun ⟨_, _, h, _⟩ ↦ h⟩
    rcases e with ⟨e, hmem⟩
    induction e using Sym2.ind with
    | _ u v => exact ⟨_, _, he, u, v, rfl, rfl, rfl⟩

/-- Vertex set of `contractExceptColor χ i` is `Set.univ`. -/
@[simp]
theorem contractExceptColor_vertexSet (χ : G.EdgeLabeling (Fin d)) (i : Fin d) :
    (contractExceptColor χ i).vertexSet = Set.univ := by
  rw [contractExceptColor.eq_1]

/-- Edge set of `contractExceptColor χ i` consists of color-`i` edges of `G`. -/
@[simp]
theorem contractExceptColor_edgeSet (χ : G.EdgeLabeling (Fin d)) (i : Fin d) :
    (contractExceptColor χ i).edgeSet = {e : G.edgeSet | χ e = i} := by
  rw [contractExceptColor.eq_1]

/-- Incidence characterization for `contractExceptColor`. -/
@[simp, grind =]
theorem contractExceptColor_isLink (χ : G.EdgeLabeling (Fin d)) (i : Fin d)
    (e : G.edgeSet) (C₁ C₂ : (deleteColor χ i).ConnectedComponent) :
    (contractExceptColor χ i).IsLink e C₁ C₂ ↔
      χ e = i ∧ ∃ u v : V, e.1 = s(u, v) ∧
        (deleteColor χ i).connectedComponentMk u = C₁ ∧
        (deleteColor χ i).connectedComponentMk v = C₂ := by
  rw [contractExceptColor.eq_1]

/-- `contractExceptColor χ i` is loopless iff no color-`i` edge connects two vertices in the
same connected component of `deleteColor χ i`. -/
theorem loopless_contractExceptColor_iff (χ : G.EdgeLabeling (Fin d)) (i : Fin d) :
    (contractExceptColor χ i).Loopless ↔
      ∀ ⦃u v : V⦄ (h : G.Adj u v), χ.get u v h = i →
        (deleteColor χ i).connectedComponentMk u ≠
          (deleteColor χ i).connectedComponentMk v := by
  rw [Graph.loopless_iff_forall_ne_of_adj]
  constructor
  · intro hloop u v h hcol heq
    have hadj : (contractExceptColor χ i).Adj
        ((deleteColor χ i).connectedComponentMk u)
        ((deleteColor χ i).connectedComponentMk v) :=
      ⟨⟨s(u, v), h⟩, hcol, u, v, rfl, rfl, rfl⟩
    exact hloop _ _ hadj heq
  · rintro hno C₁ C₂ ⟨e, hcol, u, v, heq, rfl, rfl⟩
    have hadj : G.Adj u v := by
      have he := e.2
      rw [heq, SimpleGraph.mem_edgeSet] at he
      exact he
    have hget : χ.get u v hadj = i := by
      rw [SimpleGraph.EdgeLabeling.get_eq]
      convert hcol using 2
      exact Subtype.ext heq.symm
    exact hno hadj hget

/-- `contractExceptColor χ i` is loopless iff no color-`i` edge has endpoints reachable in
`deleteColor χ i`. -/
theorem loopless_contractExceptColor_iff_not_reachable (χ : G.EdgeLabeling (Fin d)) (i : Fin d) :
    (contractExceptColor χ i).Loopless ↔
      ∀ ⦃u v : V⦄ (h : G.Adj u v), χ.get u v h = i → ¬ (deleteColor χ i).Reachable u v := by
  rw [loopless_contractExceptColor_iff]
  simp_rw [ne_eq, SimpleGraph.ConnectedComponent.eq]

/-- `contractExceptColor χ i` is simple iff it is loopless and there is at most one color-`i`
edge between any two connected components of `deleteColor χ i`. -/
theorem simple_contractExceptColor_iff (χ : G.EdgeLabeling (Fin d)) (i : Fin d) :
    (contractExceptColor χ i).Simple ↔
      (contractExceptColor χ i).Loopless ∧
      ∀ ⦃u₁ v₁ u₂ v₂ : V⦄ (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂),
        χ.get u₁ v₁ h₁ = i → χ.get u₂ v₂ h₂ = i →
        (deleteColor χ i).connectedComponentMk u₁ = (deleteColor χ i).connectedComponentMk u₂ →
        (deleteColor χ i).connectedComponentMk v₁ = (deleteColor χ i).connectedComponentMk v₂ →
        s(u₁, v₁) = s(u₂, v₂) := by
  rw [Graph.simple_iff]
  constructor
  · rintro ⟨hloop, heq⟩
    refine ⟨hloop, fun u₁ v₁ u₂ v₂ h₁ h₂ hc₁ hc₂ hu hv ↦ ?_⟩
    have hl₁ : (contractExceptColor χ i).IsLink ⟨s(u₁, v₁), h₁⟩
        ((deleteColor χ i).connectedComponentMk u₁)
        ((deleteColor χ i).connectedComponentMk v₁) :=
      ⟨hc₁, u₁, v₁, rfl, rfl, rfl⟩
    have hl₂ : (contractExceptColor χ i).IsLink ⟨s(u₂, v₂), h₂⟩
        ((deleteColor χ i).connectedComponentMk u₁)
        ((deleteColor χ i).connectedComponentMk v₁) :=
      ⟨hc₂, u₂, v₂, rfl, hu.symm, hv.symm⟩
    exact congrArg Subtype.val (heq hl₁ hl₂)
  · rintro ⟨hloop, huniq⟩
    refine ⟨hloop, fun e₁ e₂ C₁ C₂ hl₁ hl₂ ↦ ?_⟩
    obtain ⟨hc₁, u₁, v₁, he₁, hu₁, hv₁⟩ := hl₁
    obtain ⟨hc₂, u₂, v₂, he₂, hu₂, hv₂⟩ := hl₂
    have hadj₁ : G.Adj u₁ v₁ := by have := e₁.2; rwa [he₁, SimpleGraph.mem_edgeSet] at this
    have hadj₂ : G.Adj u₂ v₂ := by have := e₂.2; rwa [he₂, SimpleGraph.mem_edgeSet] at this
    have hg₁ : χ.get u₁ v₁ hadj₁ = i := by
      rw [SimpleGraph.EdgeLabeling.get_eq]; convert hc₁ using 2; exact Subtype.ext he₁.symm
    have hg₂ : χ.get u₂ v₂ hadj₂ = i := by
      rw [SimpleGraph.EdgeLabeling.get_eq]; convert hc₂ using 2; exact Subtype.ext he₂.symm
    apply Subtype.ext
    rw [he₁, he₂]
    exact huniq hadj₁ hadj₂ hg₁ hg₂ (hu₁.trans hu₂.symm) (hv₁.trans hv₂.symm)

private lemma split_walk_at_unique_color_dart {χ : G.EdgeLabeling (Fin d)} {i : Fin d}
    {a b : V} (p : G.Walk a b) (d₀ : G.Dart) (hd₀ : d₀ ∈ p.darts)
    (hother : ∀ d' ∈ p.darts, d' ≠ d₀ → χ ⟨d'.edge, d'.edge_mem⟩ ≠ i) :
    (deleteColor χ i).Reachable a d₀.fst ∧ (deleteColor χ i).Reachable d₀.snd b := by
  induction p with
  | nil => simp at hd₀
  | @cons u w b hadj p' ih =>
    let d₁ : G.Dart := ⟨(u, w), hadj⟩
    have hdarts : (SimpleGraph.Walk.cons hadj p').darts = d₁ :: p'.darts := rfl
    rw [hdarts] at hd₀ hother
    by_cases heq : d₁ = d₀
    · subst heq
      refine ⟨SimpleGraph.Reachable.refl u, ?_⟩
      by_cases hd_in : d₁ ∈ p'.darts
      · exact (ih hd_in fun d' hd' hne ↦ hother d' (List.mem_cons_of_mem d₁ hd') hne).2
      · refine ⟨SimpleGraph.Walk.transfer p' (deleteColor χ i) fun e he ↦ ?_⟩
        rw [SimpleGraph.Walk.edges_eq_map_darts, List.mem_map] at he
        obtain ⟨d', hd', rfl⟩ := he
        refine deleteColor_adj.mpr ⟨d'.adj, ?_⟩
        have hne : d' ≠ d₁ := fun h ↦ hd_in (h ▸ hd')
        exact hother d' (List.mem_cons_of_mem d₁ hd') hne
    · have hmem' : d₀ ∈ p'.darts := (List.mem_cons.mp hd₀).resolve_left (Ne.symm heq)
      have hcol₁ : χ ⟨d₁.edge, d₁.edge_mem⟩ ≠ i :=
        hother d₁ (List.mem_cons_self) heq
      have hadj_del : (deleteColor χ i).Adj u w := deleteColor_adj.mpr ⟨hadj, hcol₁⟩
      have ih' := ih hmem' fun d' hd' hne ↦ hother d' (List.mem_cons_of_mem d₁ hd') hne
      exact ⟨(SimpleGraph.Adj.reachable hadj_del).trans ih'.1, ih'.2⟩

/-- `(contractExceptColor χ i).Loopless` is equivalent to forbidding cycles in `G` with exactly
one edge of color `i` (`main.tex:197-200`). -/
theorem loopless_contractExceptColor_iff_no_single_color_cycle (χ : G.EdgeLabeling (Fin d))
    (i : Fin d) :
    (contractExceptColor χ i).Loopless ↔
      ∀ {v : V} (p : G.Walk v v), p.IsCycle →
        (p.darts.filter fun d' : G.Dart ↦ χ ⟨d'.edge, d'.edge_mem⟩ = i).length ≠ 1 := by
  rw [loopless_contractExceptColor_iff_not_reachable]
  constructor
  · intro hno v p hp hlen
    obtain ⟨d₀, hd₀_eq⟩ := List.length_eq_one_iff.mp hlen
    have hd₀_filt : d₀ ∈ p.darts.filter fun d' : G.Dart ↦ χ ⟨d'.edge, d'.edge_mem⟩ = i := by
      rw [hd₀_eq]; simp
    obtain ⟨hd₀_darts, hd₀_col⟩ := List.mem_filter.mp hd₀_filt
    have hother : ∀ d' ∈ p.darts, d' ≠ d₀ → χ ⟨d'.edge, d'.edge_mem⟩ ≠ i := by
      intro d' hd' hne hcol'
      have hf : d' ∈ p.darts.filter fun x : G.Dart ↦ χ ⟨x.edge, x.edge_mem⟩ = i :=
        List.mem_filter.mpr ⟨hd', decide_eq_true hcol'⟩
      rw [hd₀_eq, List.mem_singleton] at hf
      exact hne hf
    obtain ⟨hr1, hr2⟩ := split_walk_at_unique_color_dart p d₀ hd₀_darts hother
    have hget : χ.get d₀.fst d₀.snd d₀.adj = i := of_decide_eq_true hd₀_col
    exact hno d₀.adj hget (hr2.trans hr1).symm
  · classical
    intro hcyc u v h hcol hreach
    obtain ⟨w⟩ := hreach
    let p := w.toPath
    let hp_walk : G.Walk u v := p.val.mapLe (deleteColor_le χ i)
    have hp_path : hp_walk.IsPath := p.property.mapLe (deleteColor_le χ i)
    have hmap : hp_walk.edges = p.val.edges :=
      SimpleGraph.Walk.edges_mapLe_eq_edges (deleteColor_le χ i) p.val
    have hedge_not_mem : s(v, u) ∉ hp_walk.edges := by
      intro hmem
      rw [hmap, SimpleGraph.Walk.edges_eq_map_darts, List.mem_map] at hmem
      obtain ⟨d', _, hd'_edge⟩ := hmem
      have hd'_col : χ ⟨s(d'.fst, d'.snd), deleteColor_le χ i d'.adj⟩ ≠ i :=
        (deleteColor_adj.mp d'.adj).2
      have heq_edge : (⟨s(d'.fst, d'.snd), deleteColor_le χ i d'.adj⟩ : G.edgeSet) =
          ⟨s(u, v), h⟩ := by
        apply Subtype.ext
        change d'.edge = s(u, v)
        rw [hd'_edge, Sym2.eq_swap]
      rw [heq_edge] at hd'_col
      exact hd'_col hcol
    have hcycle : (SimpleGraph.Walk.cons h.symm hp_walk).IsCycle :=
      (SimpleGraph.Walk.cons_isCycle_iff hp_walk h.symm).mpr ⟨hp_path, hedge_not_mem⟩
    have htail_ne : ∀ d' ∈ hp_walk.darts, χ ⟨d'.edge, d'.edge_mem⟩ ≠ i := by
      intro d' hd'
      have hed : d'.edge ∈ hp_walk.edges :=
        SimpleGraph.Walk.edge_mem_edges_of_mem_darts hd'
      rw [hmap, SimpleGraph.Walk.edges_eq_map_darts, List.mem_map] at hed
      obtain ⟨d'', _, hd''_edge⟩ := hed
      have hd''_col : χ ⟨d''.edge, deleteColor_le χ i d''.adj⟩ ≠ i :=
        (deleteColor_adj.mp d''.adj).2
      have heq_sub : (⟨d'.edge, d'.edge_mem⟩ : G.edgeSet) =
          ⟨d''.edge, deleteColor_le χ i d''.adj⟩ := Subtype.ext hd''_edge.symm
      rw [heq_sub]
      exact hd''_col
    have hfilt_tail :
        (hp_walk.darts.filter fun d' : G.Dart ↦ χ ⟨d'.edge, d'.edge_mem⟩ = i) = [] := by
      rw [List.filter_eq_nil_iff]
      intro d' hd' hcol'
      exact absurd (of_decide_eq_true hcol') (htail_ne d' hd')
    have hhead : χ ⟨s(v, u), h.symm⟩ = i := by
      have heq_e : (⟨s(v, u), h.symm⟩ : G.edgeSet) = ⟨s(u, v), h⟩ :=
        Subtype.ext Sym2.eq_swap
      rw [heq_e]
      exact hcol
    have hdarts_cons : (SimpleGraph.Walk.cons h.symm hp_walk).darts =
        ⟨(v, u), h.symm⟩ :: hp_walk.darts := rfl
    have hcons :
        ((SimpleGraph.Walk.cons h.symm hp_walk).darts.filter
          fun d' : G.Dart ↦ χ ⟨d'.edge, d'.edge_mem⟩ = i) =
          [⟨(v, u), h.symm⟩] := by
      rw [hdarts_cons, List.filter_cons]
      change (if decide (χ ⟨s(v, u), h.symm⟩ = i) then
          ⟨(v, u), h.symm⟩ :: hp_walk.darts.filter fun d' : G.Dart ↦ χ ⟨d'.edge, d'.edge_mem⟩ = i
        else hp_walk.darts.filter fun d' : G.Dart ↦ χ ⟨d'.edge, d'.edge_mem⟩ = i) =
          [⟨(v, u), h.symm⟩]
      simp only [decide_eq_true hhead, ↓reduceIte, hfilt_tail]
    have hlen :
        ((SimpleGraph.Walk.cons h.symm hp_walk).darts.filter
          fun d' : G.Dart ↦ χ ⟨d'.edge, d'.edge_mem⟩ = i).length = 1 := by
      rw [hcons, List.length_singleton]
    exact hcyc _ hcycle hlen

end ColorOperations

end Papers.arxiv_2304_05456
