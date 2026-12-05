module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nemanja Draganić, Abhishek Methuku, David
   Munhá Correia, Benny Sudakov, "Cycles with many chords", arXiv:2306.09157,
   https://arxiv.org/abs/2306.09157, DOI: https://doi.org/10.1002/rsa.21207. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import PaperLib.Combinatorics.ExtremalGraphTheory.AlmostRegular

/-!
# Core Definitions for "Cycles with many chords" (`arXiv:2306.09157`)

This module establishes the shared graph-theoretic, spectral, and random-walk definitions used
throughout the formalization of Draganić–Methuku–Munhá Correia–Sudakov (2024), *Cycles with many
chords*:

* Average degree `avgDegree`, almost-regularity `IsKAlmostRegular` (bridged to
  `SimpleGraph.IsAlmostRegular`), edge cuts `edgeCut`, and expansion `IsExpander` (Section 2).
* Random walk transition matrix `walkMatrix`, symmetric normalized adjacency matrix `normAdjMatrix`,
  second eigenvalue `eigenvalue2`, vertex stationary distribution `stationaryWeight`, cut
  conductance `setConductance`, graph conductance `conductance`, and bipartite mixing time
  `HasMixingTime` (Section 2.2).
* Finite-horizon nearest-neighbor random walks `walkWeight`, `rwProb`, odd sampling step `oddStep`,
  sampled vertex set `sampledWalkVertices`, self-avoidance `IsSelfAvoiding`, star forests
  `ABStarForest` / `RootDisjoint`, and cycle chords `cycleChords` (Section 3).
-/

public section

namespace Papers.arxiv_2306_09157

open Finset SimpleGraph

section GraphBasics

variable {V : Type*}

/-- The average degree `d(G) = 2 e(G) / |V(G)|` of a finite simple graph `G`. -/
noncomputable def avgDegree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  (2 * (G.edgeFinset.card : ℝ)) / (Fintype.card V : ℝ)

theorem avgDegree_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    avgDegree G = (2 * (G.edgeFinset.card : ℝ)) / (Fintype.card V : ℝ) := by
  rfl

theorem avgDegree_nonneg [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    0 ≤ avgDegree G := by
  unfold avgDegree
  positivity

theorem avgDegree_eq_sum_degrees [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    avgDegree G = (∑ v : V, (G.degree v : ℝ)) / (Fintype.card V : ℝ) := by
  unfold avgDegree
  congr 1
  have h := G.sum_degrees_eq_twice_card_edges
  exact_mod_cast h.symm

/-- A finite simple graph `G` is `K`-almost-regular (`K > 0`) if `Δ(G) ≤ K · δ(G)` (Def. 2.1). -/
def IsKAlmostRegular [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (K : ℝ) : Prop :=
  (G.maxDegree : ℝ) ≤ K * (G.minDegree : ℝ)

theorem isKAlmostRegular_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (K : ℝ) :
    IsKAlmostRegular G K = ((G.maxDegree : ℝ) ≤ K * (G.minDegree : ℝ)) := by
  rfl

@[simp]
theorem isKAlmostRegular_iff [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (K : ℝ) :
    IsKAlmostRegular G K ↔ (G.maxDegree : ℝ) ≤ K * (G.minDegree : ℝ) := by
  rfl

/-- Bridge between `IsKAlmostRegular` for integer `K` and `SimpleGraph.IsAlmostRegular`. -/
theorem isKAlmostRegular_nat_iff_isAlmostRegular [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (K : ℕ) :
    IsKAlmostRegular G (K : ℝ) ↔ G.IsAlmostRegular K G.minDegree := by
  rw [isKAlmostRegular_iff, SimpleGraph.isAlmostRegular_iff]
  constructor
  · intro h v
    refine ⟨G.minDegree_le_degree v, ?_⟩
    have hmax : (G.degree v : ℝ) ≤ (G.maxDegree : ℝ) := by exact_mod_cast G.degree_le_maxDegree v
    have hle : (G.degree v : ℝ) ≤ ((K * G.minDegree : ℕ) : ℝ) := by
      push_cast
      exact hmax.trans h
    exact_mod_cast hle
  · intro h
    by_cases hne : Nonempty V
    · obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
      have := (h v).2
      rw [← hv] at this
      exact_mod_cast this
    · have : IsEmpty V := not_nonempty_iff.mp hne
      have h0 : G.maxDegree = 0 := by
        rw [SimpleGraph.maxDegree, WithBot.unbotD_eq_iff]
        right
        simp
      rw [h0, Nat.cast_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem IsKAlmostRegular.degree_le_mul_degree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {K : ℝ} (hK : IsKAlmostRegular G K) (hK0 : 0 ≤ K) (u v : V) :
    (G.degree u : ℝ) ≤ K * (G.degree v : ℝ) := by
  rw [isKAlmostRegular_iff] at hK
  have h1 : (G.degree u : ℝ) ≤ (G.maxDegree : ℝ) := by exact_mod_cast G.degree_le_maxDegree u
  have h2 : (G.minDegree : ℝ) ≤ (G.degree v : ℝ) := by exact_mod_cast G.minDegree_le_degree v
  exact h1.trans (hK.trans (mul_le_mul_of_nonneg_left h2 hK0))

theorem IsKAlmostRegular.mono [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {K₁ K₂ : ℝ}
    (h : IsKAlmostRegular G K₁) (hK : K₁ ≤ K₂) : IsKAlmostRegular G K₂ := by
  rw [isKAlmostRegular_iff] at h ⊢
  exact h.trans (mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg _))

theorem minDegree_le_avgDegree [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.minDegree : ℝ) ≤ avgDegree G := by
  rw [avgDegree_eq_sum_degrees]
  have hn : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [le_div_iff₀ hn]
  calc (G.minDegree : ℝ) * (Fintype.card V : ℝ)
      = ∑ _v : V, (G.minDegree : ℝ) := by simp [mul_comm]
    _ ≤ ∑ v : V, (G.degree v : ℝ) :=
        Finset.sum_le_sum (fun v _ => by exact_mod_cast G.minDegree_le_degree v)

theorem avgDegree_le_maxDegree [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    avgDegree G ≤ (G.maxDegree : ℝ) := by
  rw [avgDegree_eq_sum_degrees]
  have hn : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_le_iff₀ hn]
  calc ∑ v : V, (G.degree v : ℝ)
      ≤ ∑ _v : V, (G.maxDegree : ℝ) :=
        Finset.sum_le_sum (fun v _ => by exact_mod_cast G.degree_le_maxDegree v)
    _ = (G.maxDegree : ℝ) * (Fintype.card V : ℝ) := by simp [mul_comm]

/-- Number of ordered adjacent pairs `(u, v) ∈ X × Y` with `G.Adj u v`. For disjoint `X, Y`,
this equals `e_G(X, Y)`, the number of undirected edges between `X` and `Y`. -/
def edgeCut (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) : ℕ :=
  ((X ×ˢ Y).filter (fun p => G.Adj p.1 p.2)).card

theorem edgeCut_def (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) :
    edgeCut G X Y = ((X ×ˢ Y).filter (fun p => G.Adj p.1 p.2)).card := by
  rfl

theorem edgeCut_comm (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) :
    edgeCut G X Y = edgeCut G Y X := by
  unfold edgeCut
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter, mem_product] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, G.adj_symm hp.2⟩
  · intro p₁ _ p₂ _ h
    exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  · intro p hp
    simp only [mem_filter, mem_product] at hp
    exact ⟨(p.2, p.1), by simp [hp.1.1, hp.1.2, G.adj_symm hp.2], rfl⟩

theorem edgeCut_eq_sum_card_filter (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) :
    edgeCut G X Y = ∑ x ∈ X, (Y.filter (G.Adj x)).card := by
  unfold edgeCut
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.card_filter]

/-- Undirected edges with one endpoint in `X` and the other in `Y` (counted without repetition
even if `X` and `Y` overlap). -/
def edgesBetween [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X Y : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e => ∃ u ∈ X, ∃ v ∈ Y, e = s(u, v))

theorem edgesBetween_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X Y : Finset V) :
    edgesBetween G X Y =
      G.edgeFinset.filter (fun e => ∃ u ∈ X, ∃ v ∈ Y, e = s(u, v)) := by
  rfl

/-- Number of edges of `G` with both endpoints in `S`. -/
def inducedEdgeCount [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : ℕ :=
  (G.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ S)).card

theorem inducedEdgeCount_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) :
    inducedEdgeCount G S = (G.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ S)).card := by
  rfl

/-- `G` is a `λ`-expander (`λ > 0`) if every set `X ⊆ V(G)` with `|X| ≤ |V(G)| / 2` satisfies
`e(X, Xᶜ) ≥ λ · d(G) · |X|` (Def. 2.2). -/
def IsExpander [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (lam : ℝ) : Prop :=
  ∀ X : Finset V, (X.card : ℝ) ≤ (Fintype.card V : ℝ) / 2 →
    lam * avgDegree G * (X.card : ℝ) ≤ (edgeCut G X Xᶜ : ℝ)

theorem isExpander_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (lam : ℝ) :
    IsExpander G lam =
      (∀ X : Finset V, (X.card : ℝ) ≤ (Fintype.card V : ℝ) / 2 →
        lam * avgDegree G * (X.card : ℝ) ≤ (edgeCut G X Xᶜ : ℝ)) := by
  rfl

@[simp]
theorem isExpander_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (lam : ℝ) :
    IsExpander G lam ↔
      ∀ X : Finset V, (X.card : ℝ) ≤ (Fintype.card V : ℝ) / 2 →
        lam * avgDegree G * (X.card : ℝ) ≤ (edgeCut G X Xᶜ : ℝ) := by
  rfl

/-- A `λ`-expander (`λ > 0`) with positive average degree is connected. -/
theorem IsExpander.connected [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {lam : ℝ} (hexp : IsExpander G lam) (hlam : 0 < lam) (hd : 0 < avgDegree G) : G.Connected := by
  classical
  rw [isExpander_iff] at hexp
  have hne : Nonempty V := by
    by_contra h
    have : IsEmpty V := not_nonempty_iff.mp h
    simp [avgDegree] at hd
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  obtain ⟨v₀⟩ := hne
  refine ⟨v₀, fun w => ?_⟩
  by_contra hnr
  let C : Finset V := Finset.univ.filter (fun u => G.Reachable v₀ u)
  have hv₀ : v₀ ∈ C := by simp [C]
  have hw : w ∈ Cᶜ := by
    simp only [C, mem_compl, mem_filter, mem_univ, true_and]
    exact hnr
  have hC_pos : 0 < C.card := Finset.card_pos.mpr ⟨v₀, hv₀⟩
  have hCc_pos : 0 < Cᶜ.card := Finset.card_pos.mpr ⟨w, hw⟩
  have hcut0 : edgeCut G C Cᶜ = 0 := by
    rw [edgeCut_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro ⟨a, b⟩ hab hadj
    simp only [mem_product, mem_compl, C, mem_filter, mem_univ, true_and] at hab
    exact hab.2 (hab.1.trans hadj.reachable)
  have hsum : (C.card : ℝ) + (Cᶜ.card : ℝ) = (Fintype.card V : ℝ) := by
    exact_mod_cast Finset.card_add_card_compl C
  rcases le_total (C.card : ℝ) (Cᶜ.card : ℝ) with hle | hle
  · have hhalf : (C.card : ℝ) ≤ (Fintype.card V : ℝ) / 2 := by linarith
    have h1 := hexp C hhalf
    rw [hcut0, Nat.cast_zero] at h1
    have hpos : 0 < lam * avgDegree G * (C.card : ℝ) := by
      have : (0 : ℝ) < (C.card : ℝ) := Nat.cast_pos.mpr hC_pos
      positivity
    linarith
  · have hhalf : (Cᶜ.card : ℝ) ≤ (Fintype.card V : ℝ) / 2 := by linarith
    have h1 := hexp Cᶜ hhalf
    rw [compl_compl, edgeCut_comm, hcut0, Nat.cast_zero] at h1
    have hpos : 0 < lam * avgDegree G * (Cᶜ.card : ℝ) := by
      have : (0 : ℝ) < (Cᶜ.card : ℝ) := Nat.cast_pos.mpr hCc_pos
      positivity
    linarith

end GraphBasics

section MatricesAndConductance

variable {V : Type*}

/-- Transition matrix `M = D A` of the simple random walk on `G`, where
`M_{v, u} = 1 / d(v)` if `G.Adj v u` and `0` otherwise (Section 2.2). -/
noncomputable def walkMatrix [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Matrix V V ℝ :=
  Matrix.of fun v u => if G.Adj v u then (1 : ℝ) / (G.degree v : ℝ) else 0

theorem walkMatrix_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    walkMatrix G =
      Matrix.of fun v u => if G.Adj v u then (1 : ℝ) / (G.degree v : ℝ) else 0 := by
  rfl

@[simp]
theorem walkMatrix_apply [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v u : V) :
    walkMatrix G v u = if G.Adj v u then (1 : ℝ) / (G.degree v : ℝ) else 0 := by
  rfl

theorem walkMatrix_nonneg [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v u : V) :
    0 ≤ walkMatrix G v u := by
  simp only [walkMatrix_apply]
  split_ifs <;> positivity

theorem walkMatrix_row_sum [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {v : V}
    (hv : 0 < G.degree v) : ∑ u : V, walkMatrix G v u = 1 := by
  simp only [walkMatrix_apply, ← Finset.sum_filter]
  have hfilt : (Finset.univ.filter (fun u => G.Adj v u)).card = G.degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext u
    simp [SimpleGraph.mem_neighborFinset]
  rw [Finset.sum_const, nsmul_eq_mul, hfilt]
  have hd : (G.degree v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hv)
  field_simp

/-- Symmetric normalized adjacency matrix `N(G) = D^{1/2} A D^{1/2}` (Def. 2.6). -/
noncomputable def normAdjMatrix [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Matrix V V ℝ :=
  Matrix.of fun v u =>
    if G.Adj v u then (1 : ℝ) / Real.sqrt ((G.degree v : ℝ) * (G.degree u : ℝ)) else 0

theorem normAdjMatrix_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    normAdjMatrix G = Matrix.of fun v u =>
      if G.Adj v u then (1 : ℝ) / Real.sqrt ((G.degree v : ℝ) * (G.degree u : ℝ)) else 0 := by
  rfl

@[simp]
theorem normAdjMatrix_apply [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v u : V) :
    normAdjMatrix G v u =
      if G.Adj v u then (1 : ℝ) / Real.sqrt ((G.degree v : ℝ) * (G.degree u : ℝ)) else 0 := by
  rfl

theorem isHermitian_normAdjMatrix [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (normAdjMatrix G).IsHermitian := by
  ext v u
  simp only [Matrix.conjTranspose_apply, star_trivial, normAdjMatrix_apply,
    SimpleGraph.adj_comm, mul_comm]

/-- Second largest eigenvalue `λ₂(N(G))` of `N(G)` when `|V| ≥ 2` (Def. 2.6). -/
noncomputable def eigenvalue2 [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h2 : 2 ≤ Fintype.card V) : ℝ :=
  (isHermitian_normAdjMatrix G).eigenvalues₀ ⟨1, by omega⟩

theorem eigenvalue2_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h2 : 2 ≤ Fintype.card V) :
    eigenvalue2 G h2 = (isHermitian_normAdjMatrix G).eigenvalues₀ ⟨1, by omega⟩ := by
  rfl

/-- Stationary vertex weight `π(v) = d(v) / (2 m)` (Def. 2.8). -/
noncomputable def stationaryWeight [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : ℝ :=
  (G.degree v : ℝ) / (2 * (G.edgeFinset.card : ℝ))

theorem stationaryWeight_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    stationaryWeight G v = (G.degree v : ℝ) / (2 * (G.edgeFinset.card : ℝ)) := by
  rfl

/-- Stationary set weight `π(S) = ∑_{v ∈ S} π(v)` (Def. 2.8). -/
noncomputable def stationarySetWeight [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : ℝ :=
  ∑ v ∈ S, stationaryWeight G v

theorem stationarySetWeight_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : stationarySetWeight G S = ∑ v ∈ S, stationaryWeight G v := by
  rfl

theorem stationarySetWeight_nonneg [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : 0 ≤ stationarySetWeight G S :=
  Finset.sum_nonneg fun _ _ => div_nonneg (Nat.cast_nonneg _) (by positivity)

theorem stationarySetWeight_univ [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hm : 0 < G.edgeFinset.card) : stationarySetWeight G Finset.univ = 1 := by
  unfold stationarySetWeight stationaryWeight
  rw [← Finset.sum_div]
  have h := G.sum_degrees_eq_twice_card_edges
  have hR : (∑ v : V, (G.degree v : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by exact_mod_cast h
  rw [hR, div_self]
  positivity

theorem stationarySetWeight_le_one [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hm : 0 < G.edgeFinset.card) (S : Finset V) : stationarySetWeight G S ≤ 1 := by
  calc stationarySetWeight G S
      ≤ stationarySetWeight G Finset.univ :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => div_nonneg (Nat.cast_nonneg _) (by positivity)
    _ = 1 := stationarySetWeight_univ G hm

/-- Conductance `Φ(S) = e(S, Sᶜ) / (2 m · π(S) · π(Sᶜ))` of a set `S ⊆ V(G)` (Def. 2.8). -/
noncomputable def setConductance [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) : ℝ :=
  (edgeCut G S Sᶜ : ℝ) /
    (2 * (G.edgeFinset.card : ℝ) * stationarySetWeight G S * stationarySetWeight G Sᶜ)

theorem setConductance_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) :
    setConductance G S =
      (edgeCut G S Sᶜ : ℝ) /
        (2 * (G.edgeFinset.card : ℝ) * stationarySetWeight G S * stationarySetWeight G Sᶜ) := by
  rfl

theorem setConductance_compl [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : setConductance G Sᶜ = setConductance G S := by
  unfold setConductance
  rw [compl_compl, edgeCut_comm]
  ring

/-- Graph conductance `Φ_G = min_{∅ ⊂neq S ⊂neq V} Φ(S)` (Def. 2.8). -/
noncomputable def conductance [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℝ :=
  sInf (setConductance G '' {S : Finset V | S.Nonempty ∧ Sᶜ.Nonempty})

theorem conductance_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    conductance G = sInf (setConductance G '' {S : Finset V | S.Nonempty ∧ Sᶜ.Nonempty}) := by
  rfl

theorem conductance_le_setConductance [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {S : Finset V} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) :
    conductance G ≤ setConductance G S := by
  unfold conductance
  refine csInf_le ?_ ⟨S, ⟨hS, hSc⟩, rfl⟩
  exact (Set.toFinite _).bddBelow

theorem le_conductance [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {c : ℝ} (h2 : 2 ≤ Fintype.card V)
    (hc : ∀ S : Finset V, S.Nonempty → Sᶜ.Nonempty → c ≤ setConductance G S) :
    c ≤ conductance G := by
  unfold conductance
  obtain ⟨u, v, huv⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card V)
  have hne : (setConductance G '' {S : Finset V | S.Nonempty ∧ Sᶜ.Nonempty}).Nonempty := by
    refine ⟨setConductance G {u}, {u}, ⟨Finset.singleton_nonempty u, ?_⟩, rfl⟩
    exact ⟨v, by simp [huv.symm]⟩
  refine le_csInf hne ?_
  rintro _ ⟨S, ⟨hS, hSc⟩, rfl⟩
  exact hc S hS hSc

/-- Bipartite mixing time `k`: for all `v, u`, the `k`-step transition probability satisfies
`|(M^k)_{v, u} - (d(u) / (2m)) (1 + (-1)^{k + 1_{v ∈ X} + 1_{u ∈ X}})| ≤ 1 / n²` (Def. 2.12). -/
def HasMixingTime [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X Y : Finset V) (k : ℕ) : Prop :=
  G.IsBipartiteWith (X : Set V) (Y : Set V) ∧ Disjoint X Y ∧ X ∪ Y = Finset.univ ∧
  (∀ v : V, 0 < G.degree v) ∧
  ∀ v u : V,
    |((walkMatrix G) ^ k) v u -
      ((G.degree u : ℝ) / (2 * (G.edgeFinset.card : ℝ))) *
        (1 + (-1 : ℝ) ^ (k + (if v ∈ X then 1 else 0) + (if u ∈ X then 1 else 0)))| ≤
      1 / (Fintype.card V : ℝ) ^ 2

theorem hasMixingTime_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X Y : Finset V) (k : ℕ) :
    HasMixingTime G X Y k =
      (G.IsBipartiteWith (X : Set V) (Y : Set V) ∧ Disjoint X Y ∧ X ∪ Y = Finset.univ ∧
      (∀ v : V, 0 < G.degree v) ∧
      ∀ v u : V,
        |((walkMatrix G) ^ k) v u -
          ((G.degree u : ℝ) / (2 * (G.edgeFinset.card : ℝ))) *
            (1 + (-1 : ℝ) ^ (k + (if v ∈ X then 1 else 0) + (if u ∈ X then 1 else 0)))| ≤
          1 / (Fintype.card V : ℝ) ^ 2) := by
  rfl

end MatricesAndConductance

section RandomWalksAndStructures

variable {V : Type*}

/-- Exact probability weight of a length-`t` trajectory `w : Fin (t + 1) → V` for the
nearest-neighbor random walk starting at `v₀`. -/
noncomputable def walkWeight [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v₀ : V) {t : ℕ} (w : Fin (t + 1) → V) : ℝ :=
  (if w 0 = v₀ then (1 : ℝ) else 0) *
    ∏ i : Fin t, walkMatrix G (w i.castSucc) (w i.succ)

theorem walkWeight_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v₀ : V) {t : ℕ} (w : Fin (t + 1) → V) :
    walkWeight G v₀ w =
      (if w 0 = v₀ then (1 : ℝ) else 0) *
        ∏ i : Fin t, walkMatrix G (w i.castSucc) (w i.succ) := by
  rfl

theorem walkWeight_nonneg [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v₀ : V) {t : ℕ} (w : Fin (t + 1) → V) : 0 ≤ walkWeight G v₀ w := by
  unfold walkWeight
  refine mul_nonneg (by split_ifs <;> norm_num) ?_
  exact Finset.prod_nonneg fun i _ => walkMatrix_nonneg G _ _

/-- Probability of an event `P` under the length-`t` nearest-neighbor random walk in `G`
starting at `v₀`. -/
noncomputable def rwProb [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v₀ : V) (t : ℕ) (P : (Fin (t + 1) → V) → Prop) : ℝ :=
  ∑ w : Fin (t + 1) → V, by classical exact if P w then walkWeight G v₀ w else 0

theorem rwProb_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v₀ : V) (t : ℕ) (P : (Fin (t + 1) → V) → Prop) [DecidablePred P] :
    rwProb G v₀ t P = ∑ w : Fin (t + 1) → V, if P w then walkWeight G v₀ w else 0 := by
  unfold rwProb
  congr 1; ext w; split_ifs <;> rfl

theorem rwProb_nonneg [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v₀ : V) (t : ℕ) (P : (Fin (t + 1) → V) → Prop) : 0 ≤ rwProb G v₀ t P := by
  classical
  rw [rwProb_def]
  refine Finset.sum_nonneg fun w _ => ?_
  split_ifs
  · exact walkWeight_nonneg G v₀ w
  · exact le_rfl

theorem rwProb_mono [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v₀ : V) (t : ℕ) {P Q : (Fin (t + 1) → V) → Prop} (h : ∀ w, P w → Q w) :
    rwProb G v₀ t P ≤ rwProb G v₀ t Q := by
  classical
  rw [rwProb_def, rwProb_def]
  refine Finset.sum_le_sum fun w _ => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h w h1) h2
  · exact walkWeight_nonneg G v₀ w
  · exact le_rfl

theorem rwProb_or_le [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v₀ : V) (t : ℕ) (P Q : (Fin (t + 1) → V) → Prop) :
    rwProb G v₀ t (fun w => P w ∨ Q w) ≤ rwProb G v₀ t P + rwProb G v₀ t Q := by
  classical
  rw [rwProb_def, rwProb_def, rwProb_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun w _ => ?_
  have hw := walkWeight_nonneg G v₀ w
  by_cases hP : P w <;> by_cases hQ : Q w <;> simp [hP, hQ, hw]

theorem rwProb_exists_le_sum [Fintype V] [DecidableEq V] {ι : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (v₀ : V) (t : ℕ) (s : Finset ι)
    (P : ι → (Fin (t + 1) → V) → Prop) :
    rwProb G v₀ t (fun w => ∃ i ∈ s, P i w) ≤ ∑ i ∈ s, rwProb G v₀ t (P i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.notMem_empty, false_and, exists_false, Finset.sum_empty]
    rw [rwProb_def]
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have heq : (fun w => ∃ i ∈ insert a s, P i w) = fun w => P a w ∨ ∃ i ∈ s, P i w := by
      ext w; simp [Finset.mem_insert]
    rw [heq]
    exact (rwProb_or_le G v₀ t _ _).trans (by linarith)

/-- Endpoint marginal identity: the probability that the length-`t` walk ends at `u` equals
`(M^t)_{v₀, u}`. -/
theorem rwProb_last_eq_pow [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v₀ u : V) (t : ℕ) :
    rwProb G v₀ t (fun w => w (Fin.last t) = u) = ((walkMatrix G) ^ t) v₀ u := by
  classical
  induction t generalizing u with
  | zero =>
    rw [rwProb_def, pow_zero, Matrix.one_apply]
    have hsum : (∑ w : Fin 1 → V, if w (Fin.last 0) = u then walkWeight G v₀ w else 0) =
        walkWeight G v₀ (fun (_ : Fin 1) => u) := by
      rw [Finset.sum_eq_single (fun (_ : Fin 1) => u)]
      · simp
      · intro w _ hw
        have hne : w (Fin.last 0) ≠ u := by
          intro h
          apply hw
          ext i
          fin_cases i
          exact h
        simp only [hne, ↓reduceIte]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum, walkWeight_def]
    simp [eq_comm]
  | succ t ih =>
    rw [rwProb_def, pow_succ, Matrix.mul_apply]
    have hsplit :
        (∑ w : Fin (t + 2) → V, if w (Fin.last (t + 1)) = u then walkWeight G v₀ w else 0) =
        ∑ y : V, (∑ w' : Fin (t + 1) → V,
          if w' (Fin.last t) = y then walkWeight G v₀ w' else 0) * walkMatrix G y u := by
      let e : (Fin (t + 1) → V) × V ≃ (Fin (t + 2) → V) :=
        { toFun := fun p => Fin.snoc (α := fun _ => V) p.1 p.2
          invFun := fun w => (Fin.init w, w (Fin.last (t + 1)))
          left_inv := fun ⟨w', x⟩ => by
            ext i
            · simp [Fin.init, Fin.snoc_castSucc]
            · simp [Fin.snoc_last]
          right_inv := fun w => Fin.snoc_init_self w }
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      have hterm : ∀ (w' : Fin (t + 1) → V) (x : V),
          walkWeight G v₀ (Fin.snoc (α := fun _ => V) w' x) =
            walkWeight G v₀ w' * walkMatrix G (w' (Fin.last t)) x := by
        intro w' x
        unfold walkWeight
        have h0 : Fin.snoc (α := fun _ => V) w' x 0 = w' 0 := by
          change Fin.snoc (α := fun _ => V) w' x (0 : Fin (t + 1)).castSucc = w' 0
          simp
        rw [h0, Fin.prod_univ_castSucc, mul_assoc]
        congr 2
        · refine Finset.prod_congr rfl fun i _ => ?_
          have h1 : Fin.snoc (α := fun _ => V) w' x i.castSucc.castSucc = w' i.castSucc := by
            simp
          have h2 : Fin.snoc (α := fun _ => V) w' x i.castSucc.succ = w' i.succ := by
            have : i.castSucc.succ = i.succ.castSucc := rfl
            rw [this, Fin.snoc_castSucc]
          rw [h1, h2]
        · have h1 : Fin.snoc (α := fun _ => V) w' x (Fin.last t).castSucc = w' (Fin.last t) := by
            simp
          have h2 : Fin.snoc (α := fun _ => V) w' x (Fin.last t).succ = x := by
            have : (Fin.last t).succ = Fin.last (t + 1) := rfl
            rw [this, Fin.snoc_last]
          rw [h1, h2]
      calc ∑ w' : Fin (t + 1) → V, ∑ x : V,
            (if e (w', x) (Fin.last (t + 1)) = u then walkWeight G v₀ (e (w', x)) else 0)
          = ∑ w' : Fin (t + 1) → V,
              walkWeight G v₀ w' * walkMatrix G (w' (Fin.last t)) u := by
              refine Finset.sum_congr rfl fun w' _ => ?_
              rw [Finset.sum_eq_single u]
              · simp [e, Fin.snoc_last, hterm]
              · intro x _ hx; simp [e, Fin.snoc_last, hx]
              · intro h; exact absurd (Finset.mem_univ _) h
        _ = ∑ y : V, ∑ w' : Fin (t + 1) → V,
              (if w' (Fin.last t) = y then walkWeight G v₀ w' else 0) * walkMatrix G y u := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun w' _ => ?_
              rw [Finset.sum_eq_single (w' (Fin.last t))]
              · simp
              · intro y _ hy; simp [hy.symm]
              · intro h; exact absurd (Finset.mem_univ _) h
        _ = ∑ y : V, (∑ w' : Fin (t + 1) → V,
              if w' (Fin.last t) = y then walkWeight G v₀ w' else 0) * walkMatrix G y u := by
              refine Finset.sum_congr rfl fun y _ => (Finset.sum_mul ..).symm
    rw [hsplit]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← rwProb_def, ih y]

theorem walkMatrix_pow_row_sum [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hd : ∀ v : V, 0 < G.degree v) (t : ℕ) (v : V) :
    ∑ u : V, ((walkMatrix G) ^ t) v u = 1 := by
  induction t generalizing v with
  | zero => simp [Matrix.one_apply]
  | succ t ih =>
    simp_rw [pow_succ', Matrix.mul_apply]
    rw [Finset.sum_comm]
    calc ∑ y : V, ∑ u : V, walkMatrix G v y * ((walkMatrix G) ^ t) y u
        = ∑ y : V, walkMatrix G v y * ∑ u : V, ((walkMatrix G) ^ t) y u := by
          refine Finset.sum_congr rfl fun y _ => (Finset.mul_sum ..).symm
      _ = ∑ y : V, walkMatrix G v y * 1 := by
          refine Finset.sum_congr rfl fun y _ => by rw [ih y]
      _ = ∑ y : V, walkMatrix G v y := by simp
      _ = 1 := walkMatrix_row_sum G (hd v)

theorem rwProb_true [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hd : ∀ v : V, 0 < G.degree v) (v₀ : V) (t : ℕ) :
    rwProb G v₀ t (fun _ => True) = 1 := by
  classical
  have h1 : rwProb G v₀ t (fun _ => True) =
      ∑ u : V, rwProb G v₀ t (fun w => w (Fin.last t) = u) := by
    simp_rw [rwProb_def]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_eq_single (w (Fin.last t))]
    · simp
    · intro u _ hu; simp [hu.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1]
  simp_rw [rwProb_last_eq_pow]
  exact walkMatrix_pow_row_sum G hd t v₀

theorem rwProb_compl [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hd : ∀ v : V, 0 < G.degree v) (v₀ : V) (t : ℕ) (P : (Fin (t + 1) → V) → Prop) :
    rwProb G v₀ t (fun w => ¬ P w) = 1 - rwProb G v₀ t P := by
  classical
  have hsum : rwProb G v₀ t P + rwProb G v₀ t (fun w => ¬ P w) = 1 := by
    rw [← rwProb_true G hd v₀ t, rwProb_def, rwProb_def, rwProb_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => by by_cases h : P w <;> simp [h]
  linarith

/-- Odd step `k' ∈ {k, k + 1}` used in `R(k)` (Sections 3.2–3.3). -/
def oddStep (k : ℕ) : ℕ :=
  if k % 2 = 1 then k else k + 1

theorem oddStep_def (k : ℕ) : oddStep k = if k % 2 = 1 then k else k + 1 := by
  rfl

theorem oddStep_odd (k : ℕ) : Odd (oddStep k) := by
  unfold oddStep
  split_ifs with h
  · exact Nat.odd_iff.mpr h
  · exact Nat.odd_iff.mpr (by omega)

theorem le_oddStep (k : ℕ) : k ≤ oddStep k := by
  unfold oddStep; split_ifs <;> omega

theorem oddStep_le_succ (k : ℕ) : oddStep k ≤ k + 1 := by
  unfold oddStep; split_ifs <;> omega

theorem oddStep_pos (k : ℕ) : 0 < oddStep k := by
  unfold oddStep; split_ifs <;> omega

/-- The sampled vertex set `R(k) = {w(i · k') : 1 ≤ i ≤ ⌊t / k'⌋}` of a length-`t` walk `w`
(Sections 3.2–3.3). -/
def sampledWalkVertices [DecidableEq V] (k t : ℕ) (w : Fin (t + 1) → V) : Finset V :=
  (Finset.Icc 1 (t / oddStep k)).attach.image fun ⟨i, hi⟩ =>
    w ⟨i * oddStep k, by
      have h1 : i ≤ t / oddStep k := (Finset.mem_Icc.mp hi).2
      have h2 : i * oddStep k ≤ t :=
        (Nat.mul_le_mul_right (oddStep k) h1).trans (Nat.div_mul_le_self t (oddStep k))
      omega⟩

theorem sampledWalkVertices_def [DecidableEq V] (k t : ℕ) (w : Fin (t + 1) → V) :
    sampledWalkVertices k t w =
      (Finset.Icc 1 (t / oddStep k)).attach.image fun ⟨i, hi⟩ =>
        w ⟨i * oddStep k, by
          have h1 : i ≤ t / oddStep k := (Finset.mem_Icc.mp hi).2
          have h2 : i * oddStep k ≤ t :=
            (Nat.mul_le_mul_right (oddStep k) h1).trans (Nat.div_mul_le_self t (oddStep k))
          omega⟩ := by
  rfl

/-- A walk trajectory `w : Fin (t + 1) → V` is self-avoiding if all visited vertices are
distinct (Section 3.4). -/
def IsSelfAvoiding {t : ℕ} (w : Fin (t + 1) → V) : Prop :=
  Function.Injective w

theorem isSelfAvoiding_def {t : ℕ} (w : Fin (t + 1) → V) :
    IsSelfAvoiding w = Function.Injective w := by
  rfl

@[simp]
theorem isSelfAvoiding_iff {t : ℕ} (w : Fin (t + 1) → V) :
    IsSelfAvoiding w ↔ Function.Injective w := by
  rfl

/-- An `AB`-star-forest in `G` of vertex-disjoint stars rooted in `A` with leaves in `B`
(Section 3.1). -/
structure ABStarForest (G : SimpleGraph V) (A B : Finset V) where
  /-- The root vertices of the stars (all in `A`). -/
  roots : Finset V
  /-- The leaf set assigned to each root (all in `B`, adjacent to the root, pairwise disjoint). -/
  leaves : V → Finset V
  /-- Every root belongs to `A`. -/
  roots_subset : roots ⊆ A
  /-- Every leaf of every root belongs to `B`. -/
  leaves_subset : ∀ r ∈ roots, leaves r ⊆ B
  /-- Every leaf of a root is adjacent to that root in `G`. -/
  leaves_adj : ∀ r ∈ roots, ∀ b ∈ leaves r, G.Adj r b
  /-- Distinct stars have disjoint leaf sets. -/
  leaves_disjoint : (roots : Set V).PairwiseDisjoint leaves

/-- Two `AB`-star-forests are root-disjoint if their root sets are disjoint (Section 3.1). -/
def RootDisjoint {G : SimpleGraph V} {A B : Finset V}
    (F₁ F₂ : ABStarForest G A B) : Prop :=
  Disjoint F₁.roots F₂.roots

theorem rootDisjoint_def {G : SimpleGraph V} {A B : Finset V}
    (F₁ F₂ : ABStarForest G A B) :
    RootDisjoint F₁ F₂ = Disjoint F₁.roots F₂.roots := by
  rfl

/-- The set of chords of a cycle `c` in `G`: edges of `G` with both endpoints on `c` that are
not edges of `c` itself (Theorem 1.1). -/
def cycleChords [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {u : V}
    (c : G.Walk u u) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e => (∀ v ∈ e, v ∈ c.support) ∧ e ∉ c.edges)

theorem cycleChords_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {u : V} (c : G.Walk u u) :
    cycleChords G c = G.edgeFinset.filter (fun e => (∀ v ∈ e, v ∈ c.support) ∧ e ∉ c.edges) := by
  rfl

end RandomWalksAndStructures

end Papers.arxiv_2306_09157
