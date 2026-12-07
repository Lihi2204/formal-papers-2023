module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh A. Taylor, "Information Structures in
   AC/DC Grids", arXiv:2307.09922, https://arxiv.org/abs/2307.09922. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_09922.PosetCausality
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# AC/DC Network Graph Structure, State Partitions, and Linear Grid Model

Formalizes Sections 3 (*Network modeling*), 4 (*Linear model*), and 6 (*Information structures*,
linear results) of Josh A. Taylor, *Information Structures in AC/DC Grids* (`arXiv:2307.09922`):

1. **AC/DC graph structure (`ACDCGridNetwork`)**: undirected AC and DC bus graphs, connected
   subgrids (`G_A.ConnectedComponent ⊕ G_D.ConnectedComponent`), bipartite subgrid coupling graph
   `subgridGraph`, consistent acyclic converter orientations `IsConsistentOrientation`, universal
   existence of acyclic converter orientations (`exists_consistentOrientation`), and directed path
   reachability (`subgrid_le_imp_network_reachable`).
2. **State partitions (`IsOneWayPartition`, `IsFullPartition`)**: Definitions 1 and 2 specifying
   how one-way or full decoupling across a converter determines its orientation in $\mathcal{C}$
   and assigns its control input to the upstream subgrid.
3. **Linear AC/DC model (`LinearACDCParams`, `linStateMatrix`, `linInputMatrix`)**: swing-equation
   AC bus dynamics, capacitive DC bus dynamics, inductive-resistive DC line dynamics
   (eq. (4)), full state partitioning across converters, poset-causality under any DAG
   subgrid orientation (`linearModel_posetCausal`, Lemma 1), and coordinated / leader-follower
   specializations (`oneAC_multipleDC_coordinated`, `oneDC_multipleAC_coordinated`,
   `oneAC_oneDC_leaderFollower`, Corollaries 1 and 2).

## Main declarations

- `Papers.arxiv_2307_09922.ConverterDir`, `Papers.arxiv_2307_09922.ACDCGridNetwork`,
  `Papers.arxiv_2307_09922.ACDCGridNetwork.subgridGraph`,
  `Papers.arxiv_2307_09922.ACDCGridNetwork.IsConsistentOrientation`,
  `Papers.arxiv_2307_09922.exists_consistentOrientation`,
  `Papers.arxiv_2307_09922.ACDCGridNetwork.subgrid_le_imp_network_reachable`
- `Papers.arxiv_2307_09922.IsOneWayPartitionACToDC`,
  `Papers.arxiv_2307_09922.IsOneWayPartitionDCToAC`,
  `Papers.arxiv_2307_09922.IsOneWayPartition`, `Papers.arxiv_2307_09922.IsFullPartition`
- `Papers.arxiv_2307_09922.LinearACDCParams`,
  `Papers.arxiv_2307_09922.linStateMatrix`, `Papers.arxiv_2307_09922.linInputMatrix`,
  `Papers.arxiv_2307_09922.linearModel_inBlockIncidence`,
  `Papers.arxiv_2307_09922.linearModel_posetCausal`,
  `Papers.arxiv_2307_09922.oneAC_multipleDC_coordinated`,
  `Papers.arxiv_2307_09922.oneDC_multipleAC_coordinated`,
  `Papers.arxiv_2307_09922.oneAC_oneDC_leaderFollower`

## Source correspondence

- `ACDCPSCC.tex` Section 3.1: `ConverterDir`, `ACDCGridNetwork`, `ACDCGridNetwork.Subgrid`,
  `ACDCGridNetwork.subgridGraph`, `ACDCGridNetwork.subgridGraph_isBipartite`,
  `ACDCGridNetwork.IsConsistentOrientation`, `exists_consistentOrientation`,
  `ACDCGridNetwork.subgrid_le_imp_network_reachable`.
- `ACDCPSCC.tex` Section 3.2 (Definitions 1 and 2):
  `IsOneWayPartitionACToDC`, `IsOneWayPartitionDCToAC`, `IsOneWayPartition`, `IsFullPartition`,
  `ACDCGridNetwork.converterTailSubgrid`.
- `ACDCPSCC.tex` Section 4 (eq. (4)): `LinearACDCParams`,
  `LinStateIdx`, `linStateMatrix`, `linInputMatrix`, `linExternalInput`,
  `linearModel_fullPartition`.
- `ACDCPSCC.tex` Section 6:
  `linearModel_inBlockIncidence`, `linearModel_posetCausal`,
  `oneAC_multipleDC_coordinated`, `oneDC_multipleAC_coordinated`, `oneAC_oneDC_leaderFollower`.

## Formalization Notes

None.
-/

public section

open Function Matrix Relation SimpleGraph

namespace Papers.arxiv_2307_09922

/-! ### Section 3.1: AC/DC Grid Graph Structure -/

section GraphStructure

/-- Orientation of a converter between an AC bus $i \in \mathcal{N}^{\mathrm{A}}$ and a DC bus
$j \in \mathcal{N}^{\mathrm{D}}$ in $\mathcal{C}$: `acToDc` ($ij \in \mathcal{C}$) or `dcToAc`
($ji \in \mathcal{C}$). -/
inductive ConverterDir : Type
  | acToDc : ConverterDir
  | dcToAc : ConverterDir
  deriving DecidableEq

/-- An AC/DC power network consisting of an undirected AC bus graph `(VA, acGraph)`, an
undirected DC bus graph `(VD, dcGraph)`, and a family `ιC` of directed converters connecting AC
buses to DC buses. -/
@[ext]
structure ACDCGridNetwork (VA VD ιC : Type*) where
  /-- Undirected graph of AC buses and AC transmission lines $(\mathcal{N}^{\mathrm{A}},
  \mathcal{E}^{\mathrm{A}})$. -/
  acGraph : SimpleGraph VA
  /-- Undirected graph of DC buses and DC lines $(\mathcal{N}^{\mathrm{D}},
  \mathcal{E}^{\mathrm{D}})$. -/
  dcGraph : SimpleGraph VD
  /-- AC bus endpoint of each converter. -/
  acBus : ιC → VA
  /-- DC bus endpoint of each converter. -/
  dcBus : ιC → VD
  /-- Chosen direction of each converter in $\mathcal{C}$. -/
  dir : ιC → ConverterDir

namespace ACDCGridNetwork

variable {VA VD ιC : Type*} (N : ACDCGridNetwork VA VD ιC)

/-- Connected AC and DC subgrids $\mathcal{P}$: the disjoint union of the connected components of
`N.acGraph` and `N.dcGraph`. -/
abbrev Subgrid : Type _ :=
  N.acGraph.ConnectedComponent ⊕ N.dcGraph.ConnectedComponent

/-- The AC subgrid $\mathcal{M}^{\mathrm{A}}(i)$ containing AC bus `i : VA`. -/
@[expose] def acSubgrid (i : VA) : N.Subgrid :=
  Sum.inl (N.acGraph.connectedComponentMk i)

/-- The DC subgrid $\mathcal{M}^{\mathrm{D}}(j)$ containing DC bus `j : VD`. -/
@[expose] def dcSubgrid (j : VD) : N.Subgrid :=
  Sum.inr (N.dcGraph.connectedComponentMk j)

/-- The subgrid $\mathcal{M}(u)$ containing a bus `u : VA ⊕ VD`. -/
@[expose] def busSubgrid : VA ⊕ VD → N.Subgrid
  | Sum.inl i => N.acSubgrid i
  | Sum.inr j => N.dcSubgrid j

/-- The tail (upstream) subgrid of converter `c`, to which its control variable is assigned. -/
@[expose] def converterTailSubgrid (c : ιC) : N.Subgrid :=
  match N.dir c with
  | .acToDc => N.acSubgrid (N.acBus c)
  | .dcToAc => N.dcSubgrid (N.dcBus c)

/-- The head (downstream) subgrid of converter `c`. -/
@[expose] def converterHeadSubgrid (c : ιC) : N.Subgrid :=
  match N.dir c with
  | .acToDc => N.dcSubgrid (N.dcBus c)
  | .dcToAc => N.acSubgrid (N.acBus c)

/-- Two buses in the same AC connected component have identical `acSubgrid`. -/
theorem acSubgrid_eq_of_adj {i₁ i₂ : VA} (h : N.acGraph.Adj i₁ i₂) :
    N.acSubgrid i₁ = N.acSubgrid i₂ :=
  congrArg Sum.inl (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable h))

/-- Two buses in the same DC connected component have identical `dcSubgrid`. -/
theorem dcSubgrid_eq_of_adj {j₁ j₂ : VD} (h : N.dcGraph.Adj j₁ j₂) :
    N.dcSubgrid j₁ = N.dcSubgrid j₂ :=
  congrArg Sum.inr (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable h))

/-- The simple undirected subgrid coupling graph on `N.Subgrid`, where an AC subgrid `k` and a DC
subgrid `l` are adjacent iff at least one converter in `ιC` connects a bus in `k` to a bus in `l`.
-/
@[expose] def subgridGraph : SimpleGraph N.Subgrid where
  Adj u v := ∃ c : ιC,
    (N.acSubgrid (N.acBus c) = u ∧ N.dcSubgrid (N.dcBus c) = v) ∨
      (N.dcSubgrid (N.dcBus c) = u ∧ N.acSubgrid (N.acBus c) = v)
  symm := ⟨by
    rintro _ _ ⟨c, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨c, Or.inr ⟨h2, h1⟩⟩
    · exact ⟨c, Or.inl ⟨h2, h1⟩⟩⟩
  loopless := ⟨fun _ ⟨_, h⟩ ↦ by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    · have heq := h1.trans h2.symm
      cases heq⟩

/-- Definitional expansion of `N.acSubgrid i`. -/
theorem acSubgrid_def (i : VA) :
    N.acSubgrid i = Sum.inl (N.acGraph.connectedComponentMk i) := rfl

/-- Definitional expansion of `N.dcSubgrid j`. -/
theorem dcSubgrid_def (j : VD) :
    N.dcSubgrid j = Sum.inr (N.dcGraph.connectedComponentMk j) := rfl

/-- Definitional expansion of `N.converterTailSubgrid c`. -/
theorem converterTailSubgrid_def (c : ιC) :
    N.converterTailSubgrid c =
      match N.dir c with
      | .acToDc => N.acSubgrid (N.acBus c)
      | .dcToAc => N.dcSubgrid (N.dcBus c) := rfl

/-- Definitional expansion of `N.converterHeadSubgrid c`. -/
theorem converterHeadSubgrid_def (c : ιC) :
    N.converterHeadSubgrid c =
      match N.dir c with
      | .acToDc => N.dcSubgrid (N.dcBus c)
      | .dcToAc => N.acSubgrid (N.acBus c) := rfl

/-- Adjacency characterization for `N.subgridGraph`. -/
theorem subgridGraph_adj_iff (u v : N.Subgrid) :
    N.subgridGraph.Adj u v ↔ ∃ c : ιC,
      (N.acSubgrid (N.acBus c) = u ∧ N.dcSubgrid (N.dcBus c) = v) ∨
        (N.dcSubgrid (N.dcBus c) = u ∧ N.acSubgrid (N.acBus c) = v) := Iff.rfl

/-- The subgrid coupling graph `N.subgridGraph` is bipartite with parts `Sum.inl` (AC subgrids)
and `Sum.inr` (DC subgrids). -/
theorem subgridGraph_isBipartite {u v : N.Subgrid} (h : N.subgridGraph.Adj u v) :
    (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft) := by
  obtain ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

/-- Every converter connects two adjacent subgrids in `N.subgridGraph`. -/
theorem subgridGraph_adj_converter (c : ιC) :
    N.subgridGraph.Adj (N.converterTailSubgrid c) (N.converterHeadSubgrid c) := by
  cases hdir : N.dir c
  · exact ⟨c, Or.inl ⟨by simp [converterTailSubgrid, hdir], by simp [converterHeadSubgrid, hdir]⟩⟩
  · exact ⟨c, Or.inr ⟨by simp [converterTailSubgrid, hdir], by simp [converterHeadSubgrid, hdir]⟩⟩

/-- A converter orientation `N.dir` is *consistent* with an acyclic orientation `ρ` of
`N.subgridGraph` if every converter `c` is directed along `ρ.toDigraph`. -/
@[expose] def IsConsistentOrientation (ρ : N.subgridGraph.AcyclicOrientation) : Prop :=
  ∀ c : ιC, ρ.toDigraph.Adj (N.converterTailSubgrid c) (N.converterHeadSubgrid c)

variable {N} in
/-- Under a consistent orientation `ρ`, every converter satisfies
`⟨N.converterTailSubgrid c⟩ < ⟨N.converterHeadSubgrid c⟩` in `ρ.InducedPoset`. -/
theorem IsConsistentOrientation.converter_lt {ρ : N.subgridGraph.AcyclicOrientation}
    (hρ : N.IsConsistentOrientation ρ) (c : ιC) :
    (⟨N.converterTailSubgrid c⟩ : ρ.InducedPoset) < ⟨N.converterHeadSubgrid c⟩ :=
  SimpleGraph.AcyclicOrientation.InducedPoset.mk_lt_mk_of_adj (hρ c)

/-- Single-step directed traversal in the full AC/DC network: an undirected AC line step, an
undirected DC line step, or a directed converter step. -/
@[expose] def NetworkStep (u v : VA ⊕ VD) : Prop :=
  (∃ i₁ i₂, u = Sum.inl i₁ ∧ v = Sum.inl i₂ ∧ N.acGraph.Adj i₁ i₂) ∨
  (∃ j₁ j₂, u = Sum.inr j₁ ∧ v = Sum.inr j₂ ∧ N.dcGraph.Adj j₁ j₂) ∨
  (∃ c : ιC,
    (N.dir c = .acToDc ∧ u = Sum.inl (N.acBus c) ∧ v = Sum.inr (N.dcBus c)) ∨
    (N.dir c = .dcToAc ∧ u = Sum.inr (N.dcBus c) ∧ v = Sum.inl (N.acBus c)))

private theorem acReachable_imp_networkStep {i₁ i₂ : VA} (hr : N.acGraph.Reachable i₁ i₂) :
    ReflTransGen N.NetworkStep (Sum.inl i₁) (Sum.inl i₂) := by
  obtain ⟨w⟩ := hr
  induction w with
  | nil => exact .refl
  | @cons a b _ hab _ ih =>
    exact ReflTransGen.head (Or.inl ⟨a, b, rfl, rfl, hab⟩) ih

private theorem dcReachable_imp_networkStep {j₁ j₂ : VD} (hr : N.dcGraph.Reachable j₁ j₂) :
    ReflTransGen N.NetworkStep (Sum.inr j₁) (Sum.inr j₂) := by
  obtain ⟨w⟩ := hr
  induction w with
  | nil => exact .refl
  | @cons a b _ hab _ ih =>
    exact ReflTransGen.head (Or.inr (Or.inl ⟨a, b, rfl, rfl, hab⟩)) ih

private theorem same_subgrid_imp_networkStep {u v : VA ⊕ VD}
    (hsub : N.busSubgrid u = N.busSubgrid v) :
    ReflTransGen N.NetworkStep u v := by
  cases u with
  | inl i₁ =>
    cases v with
    | inl i₂ =>
      simp only [busSubgrid, acSubgrid, Sum.inl.injEq,
        SimpleGraph.ConnectedComponent.eq] at hsub
      exact N.acReachable_imp_networkStep hsub
    | inr _ => simp [busSubgrid, acSubgrid, dcSubgrid] at hsub
  | inr j₁ =>
    cases v with
    | inl _ => simp [busSubgrid, acSubgrid, dcSubgrid] at hsub
    | inr j₂ =>
      simp only [busSubgrid, dcSubgrid, Sum.inr.injEq,
        SimpleGraph.ConnectedComponent.eq] at hsub
      exact N.dcReachable_imp_networkStep hsub

/-- Path property (Section 3.1): if $\mathcal{M}(u) \preceq \mathcal{M}(v)$ in the subgrid poset
induced by a consistent converter orientation `ρ`, then either $\mathcal{M}(u) = \mathcal{M}(v)$
or there is a directed path from `u` to `v` through AC lines, DC lines, and directed converters.
-/
theorem subgrid_le_imp_network_reachable {ρ : N.subgridGraph.AcyclicOrientation}
    (hρ : N.IsConsistentOrientation ρ) {u v : VA ⊕ VD}
    (hle : (⟨N.busSubgrid u⟩ : ρ.InducedPoset) ≤ ⟨N.busSubgrid v⟩) :
    ReflTransGen N.NetworkStep u v := by
  have hreach : ReflTransGen ρ.toDigraph.Adj (N.busSubgrid u) (N.busSubgrid v) := hle
  suffices ∀ s₁ s₂ : N.Subgrid, ReflTransGen ρ.toDigraph.Adj s₁ s₂ →
      ∀ u' v' : VA ⊕ VD, N.busSubgrid u' = s₁ → N.busSubgrid v' = s₂ →
        ReflTransGen N.NetworkStep u' v' from
    this _ _ hreach u v rfl rfl
  intro s₁ s₂ hrs
  induction hrs with
  | refl =>
    intro u' v' hu hv
    exact N.same_subgrid_imp_networkStep (hu.trans hv.symm)
  | @tail s₂ s₃ _ hadj ih =>
    intro u' v' hu hv
    obtain ⟨c, hc⟩ := ρ.adj_of_toDigraph_adj hadj
    have hdir_arc := hρ c
    cases hdir : N.dir c
    · have htail : N.converterTailSubgrid c = N.acSubgrid (N.acBus c) := by
        simp [converterTailSubgrid, hdir]
      have hhead : N.converterHeadSubgrid c = N.dcSubgrid (N.dcBus c) := by
        simp [converterHeadSubgrid, hdir]
      rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hw : ReflTransGen N.NetworkStep u' (Sum.inl (N.acBus c)) :=
          ih u' (Sum.inl (N.acBus c)) hu h1
        have hstep : N.NetworkStep (Sum.inl (N.acBus c)) (Sum.inr (N.dcBus c)) :=
          Or.inr (Or.inr ⟨c, Or.inl ⟨hdir, rfl, rfl⟩⟩)
        have hw2 : ReflTransGen N.NetworkStep (Sum.inr (N.dcBus c)) v' :=
          N.same_subgrid_imp_networkStep (h2.trans hv.symm)
        exact (hw.tail hstep).trans hw2
      · exfalso
        rw [htail, hhead] at hdir_arc
        exact ρ.not_adj_symm hdir_arc (h1 ▸ h2 ▸ hadj)
    · have htail : N.converterTailSubgrid c = N.dcSubgrid (N.dcBus c) := by
        simp [converterTailSubgrid, hdir]
      have hhead : N.converterHeadSubgrid c = N.acSubgrid (N.acBus c) := by
        simp [converterHeadSubgrid, hdir]
      rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exfalso
        rw [htail, hhead] at hdir_arc
        exact ρ.not_adj_symm hdir_arc (h1 ▸ h2 ▸ hadj)
      · have hw : ReflTransGen N.NetworkStep u' (Sum.inr (N.dcBus c)) :=
          ih u' (Sum.inr (N.dcBus c)) hu h1
        have hstep : N.NetworkStep (Sum.inr (N.dcBus c)) (Sum.inl (N.acBus c)) :=
          Or.inr (Or.inr ⟨c, Or.inr ⟨hdir, rfl, rfl⟩⟩)
        have hw2 : ReflTransGen N.NetworkStep (Sum.inl (N.acBus c)) v' :=
          N.same_subgrid_imp_networkStep (h2.trans hv.symm)
        exact (hw.tail hstep).trans hw2

end ACDCGridNetwork

/-- Existence of a consistent acyclic converter orientation for any undirected AC/DC grid
topology `(acGraph, dcGraph, acBus, dcBus)` (Result 2 applied to the bipartite subgrid graph). -/
theorem exists_consistentOrientation {VA VD ιC : Type*}
    (acGraph : SimpleGraph VA) (dcGraph : SimpleGraph VD)
    (acBus : ιC → VA) (dcBus : ιC → VD) :
    ∃ (dir : ιC → ConverterDir)
      (ρ : ({ acGraph, dcGraph, acBus, dcBus, dir := dir } :
        ACDCGridNetwork VA VD ιC).subgridGraph.AcyclicOrientation),
      ({ acGraph, dcGraph, acBus, dcBus, dir := dir } :
        ACDCGridNetwork VA VD ιC).IsConsistentOrientation ρ := by
  let N₀ : ACDCGridNetwork VA VD ιC :=
    { acGraph := acGraph, dcGraph := dcGraph, acBus := acBus, dcBus := dcBus,
      dir := fun _ ↦ .acToDc }
  obtain ⟨ρ₀⟩ := SimpleGraph.nonempty_acyclicOrientation N₀.subgridGraph
  classical
  let dir : ιC → ConverterDir := fun c ↦
    if ρ₀.toDigraph.Adj (N₀.acSubgrid (acBus c)) (N₀.dcSubgrid (dcBus c)) then .acToDc else .dcToAc
  let N : ACDCGridNetwork VA VD ιC :=
    { acGraph := acGraph, dcGraph := dcGraph, acBus := acBus, dcBus := dcBus, dir := dir }
  have hsub : N.subgridGraph = N₀.subgridGraph := rfl
  let ρ : N.subgridGraph.AcyclicOrientation :=
    { toDigraph := ρ₀.toDigraph
      isOrientationOf := by rw [hsub]; exact ρ₀.isOrientationOf
      isAcyclic := ρ₀.isAcyclic }
  refine ⟨dir, ρ, fun c ↦ ?_⟩
  have hadj : N₀.subgridGraph.Adj (N₀.acSubgrid (acBus c)) (N₀.dcSubgrid (dcBus c)) :=
    ⟨c, Or.inl ⟨rfl, rfl⟩⟩
  rcases (ρ₀.adj_iff_or_rev).mp hadj with h12 | h21
  · have hdc : dir c = .acToDc := by simp [dir, h12]
    change ρ₀.toDigraph.Adj (N.converterTailSubgrid c) (N.converterHeadSubgrid c)
    simp only [N, ACDCGridNetwork.converterTailSubgrid, ACDCGridNetwork.converterHeadSubgrid, hdc]
    exact h12
  · have hnot : ¬ ρ₀.toDigraph.Adj (N₀.acSubgrid (acBus c)) (N₀.dcSubgrid (dcBus c)) :=
      ρ₀.not_adj_symm h21
    have hdc : dir c = .dcToAc := by simp [dir, hnot]
    change ρ₀.toDigraph.Adj (N.converterTailSubgrid c) (N.converterHeadSubgrid c)
    simp only [N, ACDCGridNetwork.converterTailSubgrid, ACDCGridNetwork.converterHeadSubgrid, hdc]
    exact h21

end GraphStructure

/-! ### Section 3.2: One-Way and Full State Partitions -/

section StatePartitions

/-- One-way partition from AC bus `i` to DC bus `j` (`ij ∈ C`, Definition 1): the evolution
`fA x y u i` of AC state `x i` does not depend on DC state `y j`. -/
@[expose] def IsOneWayPartitionACToDC {VA VD SA SD U : Type*}
    (fA : (VA → SA) → (VD → SD) → U → (VA → SA)) (i : VA) (j : VD) : Prop :=
  ∀ (x : VA → SA) (y y' : VD → SD) (u : U),
    (∀ k ≠ j, y k = y' k) → fA x y u i = fA x y' u i

/-- One-way partition from DC bus `j` to AC bus `i` (`ji ∈ C`, Definition 1): the evolution
`fD x y u j` of DC state `y j` does not depend on AC state `x i`. -/
@[expose] def IsOneWayPartitionDCToAC {VA VD SA SD U : Type*}
    (fD : (VA → SA) → (VD → SD) → U → (VD → SD)) (i : VA) (j : VD) : Prop :=
  ∀ (x x' : VA → SA) (y : VD → SD) (u : U),
    (∀ k ≠ i, x k = x' k) → fD x y u j = fD x' y u j

/-- Definition 1 (One-way partition): either the evolution of AC state `x i` does not depend on
DC state `y j` ($ij \in \mathcal{C}$), or the evolution of DC state `y j` does not depend on AC
state `x i` ($ji \in \mathcal{C}$). -/
@[expose] def IsOneWayPartition {VA VD SA SD U : Type*}
    (fA : (VA → SA) → (VD → SD) → U → (VA → SA))
    (fD : (VA → SA) → (VD → SD) → U → (VD → SD)) (i : VA) (j : VD) : Prop :=
  IsOneWayPartitionACToDC fA i j ∨ IsOneWayPartitionDCToAC fD i j

/-- Definition 2 (Full partition): the evolution of AC state `x i` does not depend on DC state
`y j`, AND the evolution of DC state `y j` does not depend on AC state `x i`. -/
@[expose] def IsFullPartition {VA VD SA SD U : Type*}
    (fA : (VA → SA) → (VD → SD) → U → (VA → SA))
    (fD : (VA → SA) → (VD → SD) → U → (VD → SD)) (i : VA) (j : VD) : Prop :=
  IsOneWayPartitionACToDC fA i j ∧ IsOneWayPartitionDCToAC fD i j

/-- Every full partition yields a one-way partition in either direction. -/
theorem IsFullPartition.toIsOneWayPartition {VA VD SA SD U : Type*}
    {fA : (VA → SA) → (VD → SD) → U → (VA → SA)}
    {fD : (VA → SA) → (VD → SD) → U → (VD → SD)} {i : VA} {j : VD}
    (h : IsFullPartition fA fD i j) : IsOneWayPartition fA fD i j :=
  Or.inl h.1

end StatePartitions

/-! ### Section 4 & Section 6: Linear AC/DC Grid Model and Poset-Causality -/

section LinearModel

/-- Physical parameters of the linear AC/DC power system model (eq. (4), Section 4). -/
structure LinearACDCParams (VA VD ιED ιC : Type*) where
  /-- AC bus rotor inertia $J_i$. -/
  J : VA → ℝ
  /-- AC bus damping coefficient $D_i$. -/
  D : VA → ℝ
  /-- AC transmission line susceptance $B_{ij}$. -/
  B : VA → VA → ℝ
  /-- DC bus capacitance $C_i$. -/
  C : VD → ℝ
  /-- Sending (tail) DC bus of each DC transmission line. -/
  dcSrc : ιED → VD
  /-- Receiving (head) DC bus of each DC transmission line. -/
  dcDst : ιED → VD
  /-- DC line inductance $L_{ij}$. -/
  L : ιED → ℝ
  /-- DC line resistance $R_{ij}$. -/
  R : ιED → ℝ
  /-- Nominal DC voltage $\hat{v}_j$ at each converter. -/
  vHat : ιC → ℝ

/-- Compatibility of `LinearACDCParams` with `ACDCGridNetwork N`: AC susceptances vanish off
`N.acGraph`, DC lines belong to `N.dcGraph`, and inertias, capacitances, and inductances are
nonzero. -/
@[expose] def LinearACDCParams.IsCompatible {VA VD ιED ιC : Type*}
    (P : LinearACDCParams VA VD ιED ιC) (N : ACDCGridNetwork VA VD ιC) : Prop :=
  (∀ i j, ¬ N.acGraph.Adj i j → P.B i j = 0) ∧
  (∀ e : ιED, N.dcGraph.Adj (P.dcSrc e) (P.dcDst e)) ∧
  (∀ i : VA, P.J i ≠ 0) ∧
  (∀ k : VD, P.C k ≠ 0) ∧
  (∀ e : ιED, P.L e ≠ 0)

/-- State index type for the linear AC/DC model (eq. (4)):
- `.inl (.inl i)`: AC voltage angle $\theta_i$
- `.inl (.inr i)`: AC frequency $\omega_i$
- `.inr (.inl k)`: DC bus voltage $v_k$
- `.inr (.inr e)`: DC line current $i_e$. -/
abbrev LinStateIdx (VA VD ιED : Type*) : Type _ :=
  (VA ⊕ VA) ⊕ (VD ⊕ ιED)

/-- Subgrid assignment of each state variable in `LinStateIdx VA VD ιED`. -/
@[expose] def linStateSubgrid {VA VD ιED ιC : Type*}
    (N : ACDCGridNetwork VA VD ιC) (P : LinearACDCParams VA VD ιED ιC) :
    LinStateIdx VA VD ιED → N.Subgrid
  | .inl (.inl i) => N.acSubgrid i
  | .inl (.inr i) => N.acSubgrid i
  | .inr (.inl k) => N.dcSubgrid k
  | .inr (.inr e) => N.dcSubgrid (P.dcSrc e)

/-- The state matrix $A_{\mathrm{lin}}$ of the linear AC/DC system (eq. (4)). -/
@[expose] noncomputable def linStateMatrix {VA VD ιED ιC : Type*}
    [Fintype VA] [DecidableEq VA] [DecidableEq VD] [DecidableEq ιED]
    (N : ACDCGridNetwork VA VD ιC) [DecidableRel N.acGraph.Adj]
    (P : LinearACDCParams VA VD ιED ιC) :
    Matrix (LinStateIdx VA VD ιED) (LinStateIdx VA VD ιED) ℝ
  | .inl (.inl i), .inl (.inr i') => if i = i' then 1 else 0
  | .inl (.inr i), .inl (.inl i') =>
      if i = i' then -(∑ j : VA, if N.acGraph.Adj i j then P.B i j else 0) / P.J i
      else if N.acGraph.Adj i i' then P.B i i' / P.J i else 0
  | .inl (.inr i), .inl (.inr i') => if i = i' then -P.D i / P.J i else 0
  | .inr (.inl k), .inr (.inr e) =>
      ((if P.dcDst e = k then (1 : ℝ) else 0) - (if P.dcSrc e = k then 1 else 0)) / P.C k
  | .inr (.inr e), .inr (.inl k) =>
      ((if P.dcSrc e = k then (1 : ℝ) else 0) - (if P.dcDst e = k then 1 else 0)) / P.L e
  | .inr (.inr e), .inr (.inr e') => if e = e' then -P.R e / P.L e else 0
  | _, _ => 0

section LinStateMatrixSimp

variable {VA VD ιED ιC : Type*} [Fintype VA] [DecidableEq VA] [DecidableEq VD] [DecidableEq ιED]
  (N : ACDCGridNetwork VA VD ιC) [DecidableRel N.acGraph.Adj]
  (P : LinearACDCParams VA VD ιED ιC)

@[simp] theorem linStateMatrix_inl_inl_inl_inr (i i' : VA) :
    linStateMatrix N P (.inl (.inl i)) (.inl (.inr i')) = if i = i' then 1 else 0 := rfl

@[simp] theorem linStateMatrix_inl_inr_inl_inl (i i' : VA) :
    linStateMatrix N P (.inl (.inr i)) (.inl (.inl i')) =
      if i = i' then -(∑ j : VA, if N.acGraph.Adj i j then P.B i j else 0) / P.J i
      else if N.acGraph.Adj i i' then P.B i i' / P.J i else 0 := rfl

@[simp] theorem linStateMatrix_inl_inr_inl_inr (i i' : VA) :
    linStateMatrix N P (.inl (.inr i)) (.inl (.inr i')) =
      if i = i' then -P.D i / P.J i else 0 := rfl

@[simp] theorem linStateMatrix_inr_inl_inr_inr (k : VD) (e : ιED) :
    linStateMatrix N P (.inr (.inl k)) (.inr (.inr e)) =
      ((if P.dcDst e = k then (1 : ℝ) else 0) - (if P.dcSrc e = k then 1 else 0)) / P.C k := rfl

@[simp] theorem linStateMatrix_inr_inr_inr_inl (e : ιED) (k : VD) :
    linStateMatrix N P (.inr (.inr e)) (.inr (.inl k)) =
      ((if P.dcSrc e = k then (1 : ℝ) else 0) - (if P.dcDst e = k then 1 else 0)) / P.L e := rfl

@[simp] theorem linStateMatrix_inr_inr_inr_inr (e e' : ιED) :
    linStateMatrix N P (.inr (.inr e)) (.inr (.inr e')) =
      if e = e' then -P.R e / P.L e else 0 := rfl

end LinStateMatrixSimp

/-- The converter control input matrix $B_{\mathrm{lin}}$ of the linear AC/DC system
(eq. (4)), mapping converter current injections $\zeta_c$ (`c : ιC`) to AC frequency and
DC bus voltage derivatives. -/
@[expose] noncomputable def linInputMatrix {VA VD ιED ιC : Type*}
    [DecidableEq VA] [DecidableEq VD]
    (N : ACDCGridNetwork VA VD ιC) (P : LinearACDCParams VA VD ιED ιC) :
    Matrix (LinStateIdx VA VD ιED) ιC ℝ
  | .inl (.inr i), c =>
      if N.acBus c = i then
        match N.dir c with
        | .acToDc => -P.vHat c / P.J i
        | .dcToAc => P.vHat c / P.J i
      else 0
  | .inr (.inl k), c =>
      if N.dcBus c = k then
        match N.dir c with
        | .dcToAc => -1 / P.C k
        | .acToDc => 1 / P.C k
      else 0
  | _, _ => 0

/-- External generation/load disturbance vector in (eq. (4)). -/
@[expose] noncomputable def linExternalInput {VA VD ιED ιC : Type*}
    (P : LinearACDCParams VA VD ιED ιC) (P_gen : VA → ℝ) :
    LinStateIdx VA VD ιED → ℝ
  | .inl (.inr i) => P_gen i / P.J i
  | _ => 0

/-- Full state partition of (eq. (4)): the AC state derivatives $(\dot{\theta}_i,
\dot{\omega}_i)$ have zero dependence on DC states $(v, i^{\mathrm{D}})$, and the DC state
derivatives $(\dot{v}_k, \dot{i}_e)$ have zero dependence on AC states $(\theta, \omega)$. -/
theorem linearModel_fullPartition {VA VD ιED ιC : Type*}
    [Fintype VA] [DecidableEq VA] [DecidableEq VD] [DecidableEq ιED]
    (N : ACDCGridNetwork VA VD ιC) [DecidableRel N.acGraph.Adj]
    (P : LinearACDCParams VA VD ιED ιC) :
    (∀ (i : VA) (s : VD ⊕ ιED),
      linStateMatrix N P (.inl (.inl i)) (.inr s) = 0 ∧
      linStateMatrix N P (.inl (.inr i)) (.inr s) = 0) ∧
    (∀ (s : VD ⊕ ιED) (i : VA),
      linStateMatrix N P (.inr s) (.inl (.inl i)) = 0 ∧
      linStateMatrix N P (.inr s) (.inl (.inr i)) = 0) := by
  refine ⟨fun i s ↦ ?_, fun s i ↦ ?_⟩
  · cases s <;> exact ⟨rfl, rfl⟩
  · cases s <;> exact ⟨rfl, rfl⟩

/-- Block-incidence membership of $A_{\mathrm{lin}}$ and $B_{\mathrm{lin}}$ under any consistent
converter orientation `ρ`: $A_{\mathrm{lin}} \in I_A(\Phi)$ (block diagonal across subgrids) and
$B_{\mathrm{lin}} \in I_B(\Phi)$. -/
theorem linearModel_inBlockIncidence {VA VD ιED ιC : Type*}
    [Fintype VA] [DecidableEq VA] [DecidableEq VD] [DecidableEq ιED]
    {N : ACDCGridNetwork VA VD ιC} [DecidableRel N.acGraph.Adj]
    {P : LinearACDCParams VA VD ιED ιC}
    (hP : P.IsCompatible N) {ρ : N.subgridGraph.AcyclicOrientation}
    (hρ : N.IsConsistentOrientation ρ) :
    InBlockIncidenceAlgebra (linStateMatrix N P)
      (fun s ↦ (⟨linStateSubgrid N P s⟩ : ρ.InducedPoset))
      (fun s ↦ (⟨linStateSubgrid N P s⟩ : ρ.InducedPoset)) ∧
    InBlockIncidenceAlgebra (linInputMatrix N P)
      (fun s ↦ (⟨linStateSubgrid N P s⟩ : ρ.InducedPoset))
      (fun c ↦ (⟨N.converterTailSubgrid c⟩ : ρ.InducedPoset)) := by
  refine ⟨?_, ?_⟩
  · intro r s hnot
    have hsub_ne : linStateSubgrid N P r ≠ linStateSubgrid N P s :=
      fun heq ↦ hnot (by
        have hidx : (⟨linStateSubgrid N P s⟩ : ρ.InducedPoset) = ⟨linStateSubgrid N P r⟩ :=
          SimpleGraph.AcyclicOrientation.InducedPoset.ext heq.symm
        dsimp only
        rw [hidx])
    rcases r with (i | i) | (k | e) <;> rcases s with (i' | i') | (k' | e')
    · rfl
    · simp only [linStateMatrix]
      split_ifs with hii
      · subst hii; exact False.elim (hsub_ne rfl)
      · rfl
    · rfl
    · rfl
    · simp only [linStateMatrix]
      split_ifs with hii hadj
      · subst hii; exact False.elim (hsub_ne rfl)
      · exact False.elim (hsub_ne (N.acSubgrid_eq_of_adj hadj))
      · rfl
    · simp only [linStateMatrix]
      split_ifs with hii
      · subst hii; exact False.elim (hsub_ne rfl)
      · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · by_cases hdst : P.dcDst e' = k
      · rw [← hdst] at hsub_ne
        exact False.elim (hsub_ne (N.dcSubgrid_eq_of_adj (hP.2.1 e')).symm)
      · by_cases hsrc : P.dcSrc e' = k
        · rw [← hsrc] at hsub_ne; exact False.elim (hsub_ne rfl)
        · simp [linStateMatrix, hdst, hsrc]
    · rfl
    · rfl
    · by_cases hsrc : P.dcSrc e = k'
      · rw [← hsrc] at hsub_ne; exact False.elim (hsub_ne rfl)
      · by_cases hdst : P.dcDst e = k'
        · rw [← hdst] at hsub_ne
          exact False.elim (hsub_ne (N.dcSubgrid_eq_of_adj (hP.2.1 e)))
        · simp [linStateMatrix, hsrc, hdst]
    · simp only [linStateMatrix]
      split_ifs with hee
      · subst hee; exact False.elim (hsub_ne rfl)
      · rfl
  · intro r c hnot
    have hlt : (⟨N.converterTailSubgrid c⟩ : ρ.InducedPoset) < ⟨N.converterHeadSubgrid c⟩ :=
      hρ.converter_lt c
    rcases r with (i | i) | (k | e)
    · rfl
    · simp only [linInputMatrix]
      split_ifs with hac
      · subst hac
        cases hdir : N.dir c
        · exfalso
          apply hnot
          have htail : N.converterTailSubgrid c = N.acSubgrid (N.acBus c) := by
            simp [ACDCGridNetwork.converterTailSubgrid, hdir]
          dsimp only [linStateSubgrid]
          rw [htail]
        · exfalso
          apply hnot
          have hhead : N.converterHeadSubgrid c = N.acSubgrid (N.acBus c) := by
            simp [ACDCGridNetwork.converterHeadSubgrid, hdir]
          dsimp only [linStateSubgrid]
          rw [← hhead]
          exact hlt.le
      · rfl
    · simp only [linInputMatrix]
      split_ifs with hdc
      · subst hdc
        cases hdir : N.dir c
        · exfalso
          apply hnot
          have hhead : N.converterHeadSubgrid c = N.dcSubgrid (N.dcBus c) := by
            simp [ACDCGridNetwork.converterHeadSubgrid, hdir]
          dsimp only [linStateSubgrid]
          rw [← hhead]
          exact hlt.le
        · exfalso
          apply hnot
          have htail : N.converterTailSubgrid c = N.dcSubgrid (N.dcBus c) := by
            simp [ACDCGridNetwork.converterTailSubgrid, hdir]
          dsimp only [linStateSubgrid]
          rw [htail]
      · rfl
    · rfl

/-- Lemma 1: System (eq. (4)) is poset-causal whenever $(\mathcal{P},
\mathcal{G})$ is a DAG (i.e. `N.IsConsistentOrientation ρ` holds for an acyclic orientation `ρ`
of the subgrid graph), so $P_{22}(s) \in I_{P_{22}}(\Phi)$. -/
theorem linearModel_posetCausal {VA VD ιED ιC : Type*}
    [Fintype VA] [DecidableEq VA] [Fintype VD] [DecidableEq VD]
    [Fintype ιED] [DecidableEq ιED]
    {N : ACDCGridNetwork VA VD ιC} [DecidableRel N.acGraph.Adj]
    {P : LinearACDCParams VA VD ιED ιC}
    (hP : P.IsCompatible N) {ρ : N.subgridGraph.AcyclicOrientation}
    (hρ : N.IsConsistentOrientation ρ) (s : ℝ)
    [Invertible (s • (1 : Matrix (LinStateIdx VA VD ιED) (LinStateIdx VA VD ιED) ℝ) -
      linStateMatrix N P)] :
    InBlockIncidenceAlgebra (transferP22 (linStateMatrix N P) (linInputMatrix N P) s)
      (fun idx ↦ (⟨linStateSubgrid N P idx⟩ : ρ.InducedPoset))
      (fun c ↦ (⟨N.converterTailSubgrid c⟩ : ρ.InducedPoset)) := by
  obtain ⟨hA, hB⟩ := linearModel_inBlockIncidence hP hρ
  exact lti_posetCausal_of_blockIncidence (linStateMatrix N P) (linInputMatrix N P) s hA hB

/-- Corollary 1a: An AC/DC grid with one connected AC subgrid and multiple
DC subgrids (each connected to the AC subgrid) has a coordinated poset when converters point out
of the AC subgrid, and a dual-coordinated poset when converters point into the AC subgrid. -/
theorem oneAC_multipleDC_coordinated {VA VD ιC : Type*}
    (N : ACDCGridNetwork VA VD ιC) [Unique N.acGraph.ConnectedComponent]
    {ρ : N.subgridGraph.AcyclicOrientation} (hρ : N.IsConsistentOrientation ρ)
    (hconn : ∀ d : N.dcGraph.ConnectedComponent, ∃ c : ιC,
      N.dcGraph.connectedComponentMk (N.dcBus c) = d) :
    ((∀ c : ιC, N.dir c = .acToDc) →
      IsCoordinatedPoset (⟨Sum.inl default⟩ : ρ.InducedPoset)) ∧
    ((∀ c : ιC, N.dir c = .dcToAc) →
      IsDualCoordinatedPoset (⟨Sum.inl default⟩ : ρ.InducedPoset)) := by
  refine ⟨fun hout ↦ ?_, fun hin ↦ ?_⟩
  · refine ⟨fun x ↦ ?_, fun x y hx hy hxy ↦ ?_⟩
    · rcases x with ⟨a | d⟩
      · rw [Unique.eq_default a]
      · obtain ⟨c, hc⟩ := hconn d
        have hlt := hρ.converter_lt c
        have htail : N.converterTailSubgrid c = Sum.inl default := by
          simp [ACDCGridNetwork.converterTailSubgrid, hout c,
            ACDCGridNetwork.acSubgrid, Unique.eq_default]
        have hhead : N.converterHeadSubgrid c = Sum.inr d := by
          simp [ACDCGridNetwork.converterHeadSubgrid, hout c,
            ACDCGridNetwork.dcSubgrid, hc]
        rw [htail, hhead] at hlt
        exact hlt.le
    · obtain ⟨d₁, rfl⟩ : ∃ d₁, x = ⟨Sum.inr d₁⟩ := by
        rcases x with ⟨a | d₁⟩
        · exact False.elim (hx (by rw [Unique.eq_default a]))
        · exact ⟨d₁, rfl⟩
      obtain ⟨d₂, rfl⟩ : ∃ d₂, y = ⟨Sum.inr d₂⟩ := by
        rcases y with ⟨a | d₂⟩
        · exact False.elim (hy (by rw [Unique.eq_default a]))
        · exact ⟨d₂, rfl⟩
      rcases reflTransGen_iff_eq_or_transGen.mp hxy with heq | ht
      · exact congrArg (fun z : N.Subgrid ↦ (⟨z⟩ : ρ.InducedPoset)) heq.symm
      · obtain ⟨w, hadj, _⟩ := TransGen.head'_iff.mp ht
        obtain ⟨c, hc⟩ := ρ.adj_of_toDigraph_adj hadj
        have hdir_arc := hρ c
        have htail : N.converterTailSubgrid c = Sum.inl default := by
          simp [ACDCGridNetwork.converterTailSubgrid, hout c,
            ACDCGridNetwork.acSubgrid, Unique.eq_default]
        rcases hc with ⟨h1, _⟩ | ⟨h1, h2⟩
        · simp [ACDCGridNetwork.acSubgrid] at h1
        · have hhead : N.converterHeadSubgrid c = Sum.inr d₁ := by
            simp only [ACDCGridNetwork.converterHeadSubgrid, hout c,
              ACDCGridNetwork.dcSubgrid] at h1 ⊢
            exact h1
          have hw : w = Sum.inl default := by
            simp only [ACDCGridNetwork.acSubgrid, Unique.eq_default] at h2
            exact h2.symm
          rw [htail, hhead] at hdir_arc
          change ρ.toDigraph.Adj (Sum.inr d₁) w at hadj
          rw [hw] at hadj
          exact False.elim (ρ.not_adj_symm hdir_arc hadj)
  · refine ⟨fun x ↦ ?_, fun x y hx hy hxy ↦ ?_⟩
    · rcases x with ⟨a | d⟩
      · rw [Unique.eq_default a]
      · obtain ⟨c, hc⟩ := hconn d
        have hlt := hρ.converter_lt c
        have htail : N.converterTailSubgrid c = Sum.inr d := by
          simp [ACDCGridNetwork.converterTailSubgrid, hin c,
            ACDCGridNetwork.dcSubgrid, hc]
        have hhead : N.converterHeadSubgrid c = Sum.inl default := by
          simp [ACDCGridNetwork.converterHeadSubgrid, hin c,
            ACDCGridNetwork.acSubgrid, Unique.eq_default]
        rw [htail, hhead] at hlt
        exact hlt.le
    · obtain ⟨d₁, rfl⟩ : ∃ d₁, x = ⟨Sum.inr d₁⟩ := by
        rcases x with ⟨a | d₁⟩
        · exact False.elim (hx (by rw [Unique.eq_default a]))
        · exact ⟨d₁, rfl⟩
      obtain ⟨d₂, rfl⟩ : ∃ d₂, y = ⟨Sum.inr d₂⟩ := by
        rcases y with ⟨a | d₂⟩
        · exact False.elim (hy (by rw [Unique.eq_default a]))
        · exact ⟨d₂, rfl⟩
      rcases reflTransGen_iff_eq_or_transGen.mp hxy with heq | ht
      · exact congrArg (fun z : N.Subgrid ↦ (⟨z⟩ : ρ.InducedPoset)) heq.symm
      · obtain ⟨w, _, hadj⟩ := TransGen.tail'_iff.mp ht
        obtain ⟨c, hc⟩ := ρ.adj_of_toDigraph_adj hadj
        have hdir_arc := hρ c
        have hhead : N.converterHeadSubgrid c = Sum.inl default := by
          simp [ACDCGridNetwork.converterHeadSubgrid, hin c,
            ACDCGridNetwork.acSubgrid, Unique.eq_default]
        rcases hc with ⟨h1, h2⟩ | ⟨_, h2⟩
        · have htail : N.converterTailSubgrid c = Sum.inr d₂ := by
            simp only [ACDCGridNetwork.converterTailSubgrid, hin c,
              ACDCGridNetwork.dcSubgrid] at h2 ⊢
            exact h2
          have hw : w = Sum.inl default := by
            simp only [ACDCGridNetwork.acSubgrid, Unique.eq_default] at h1
            exact h1.symm
          rw [htail, hhead] at hdir_arc
          change ρ.toDigraph.Adj w (Sum.inr d₂) at hadj
          rw [hw] at hadj
          exact False.elim (ρ.not_adj_symm hdir_arc hadj)
        · simp [ACDCGridNetwork.acSubgrid] at h2

/-- Corollary 1b (Corollary 1, MTDC grid): An AC/DC grid with one connected DC subgrid and
multiple AC subgrids (each connected to the DC subgrid) has a coordinated poset when converters
point out of the DC subgrid, and a dual-coordinated poset when converters point into the DC
subgrid. -/
theorem oneDC_multipleAC_coordinated {VA VD ιC : Type*}
    (N : ACDCGridNetwork VA VD ιC) [Unique N.dcGraph.ConnectedComponent]
    {ρ : N.subgridGraph.AcyclicOrientation} (hρ : N.IsConsistentOrientation ρ)
    (hconn : ∀ a : N.acGraph.ConnectedComponent, ∃ c : ιC,
      N.acGraph.connectedComponentMk (N.acBus c) = a) :
    ((∀ c : ιC, N.dir c = .dcToAc) →
      IsCoordinatedPoset (⟨Sum.inr default⟩ : ρ.InducedPoset)) ∧
    ((∀ c : ιC, N.dir c = .acToDc) →
      IsDualCoordinatedPoset (⟨Sum.inr default⟩ : ρ.InducedPoset)) := by
  refine ⟨fun hout ↦ ?_, fun hin ↦ ?_⟩
  · refine ⟨fun x ↦ ?_, fun x y hx hy hxy ↦ ?_⟩
    · rcases x with ⟨a | d⟩
      · obtain ⟨c, hc⟩ := hconn a
        have hlt := hρ.converter_lt c
        have htail : N.converterTailSubgrid c = Sum.inr default := by
          simp [ACDCGridNetwork.converterTailSubgrid, hout c,
            ACDCGridNetwork.dcSubgrid, Unique.eq_default]
        have hhead : N.converterHeadSubgrid c = Sum.inl a := by
          simp [ACDCGridNetwork.converterHeadSubgrid, hout c,
            ACDCGridNetwork.acSubgrid, hc]
        rw [htail, hhead] at hlt
        exact hlt.le
      · rw [Unique.eq_default d]
    · obtain ⟨a₁, rfl⟩ : ∃ a₁, x = ⟨Sum.inl a₁⟩ := by
        rcases x with ⟨a₁ | d⟩
        · exact ⟨a₁, rfl⟩
        · exact False.elim (hx (by rw [Unique.eq_default d]))
      obtain ⟨a₂, rfl⟩ : ∃ a₂, y = ⟨Sum.inl a₂⟩ := by
        rcases y with ⟨a₂ | d⟩
        · exact ⟨a₂, rfl⟩
        · exact False.elim (hy (by rw [Unique.eq_default d]))
      rcases reflTransGen_iff_eq_or_transGen.mp hxy with heq | ht
      · exact congrArg (fun z : N.Subgrid ↦ (⟨z⟩ : ρ.InducedPoset)) heq.symm
      · obtain ⟨w, hadj, _⟩ := TransGen.head'_iff.mp ht
        obtain ⟨c, hc⟩ := ρ.adj_of_toDigraph_adj hadj
        have hdir_arc := hρ c
        have htail : N.converterTailSubgrid c = Sum.inr default := by
          simp [ACDCGridNetwork.converterTailSubgrid, hout c,
            ACDCGridNetwork.dcSubgrid, Unique.eq_default]
        rcases hc with ⟨h1, h2⟩ | ⟨h1, _⟩
        · have hhead : N.converterHeadSubgrid c = Sum.inl a₁ := by
            simp only [ACDCGridNetwork.converterHeadSubgrid, hout c,
              ACDCGridNetwork.acSubgrid] at h1 ⊢
            exact h1
          have hw : w = Sum.inr default := by
            simp only [ACDCGridNetwork.dcSubgrid, Unique.eq_default] at h2
            exact h2.symm
          rw [htail, hhead] at hdir_arc
          change ρ.toDigraph.Adj (Sum.inl a₁) w at hadj
          rw [hw] at hadj
          exact False.elim (ρ.not_adj_symm hdir_arc hadj)
        · simp [ACDCGridNetwork.dcSubgrid] at h1
  · refine ⟨fun x ↦ ?_, fun x y hx hy hxy ↦ ?_⟩
    · rcases x with ⟨a | d⟩
      · obtain ⟨c, hc⟩ := hconn a
        have hlt := hρ.converter_lt c
        have htail : N.converterTailSubgrid c = Sum.inl a := by
          simp [ACDCGridNetwork.converterTailSubgrid, hin c,
            ACDCGridNetwork.acSubgrid, hc]
        have hhead : N.converterHeadSubgrid c = Sum.inr default := by
          simp [ACDCGridNetwork.converterHeadSubgrid, hin c,
            ACDCGridNetwork.dcSubgrid, Unique.eq_default]
        rw [htail, hhead] at hlt
        exact hlt.le
      · rw [Unique.eq_default d]
    · obtain ⟨a₁, rfl⟩ : ∃ a₁, x = ⟨Sum.inl a₁⟩ := by
        rcases x with ⟨a₁ | d⟩
        · exact ⟨a₁, rfl⟩
        · exact False.elim (hx (by rw [Unique.eq_default d]))
      obtain ⟨a₂, rfl⟩ : ∃ a₂, y = ⟨Sum.inl a₂⟩ := by
        rcases y with ⟨a₂ | d⟩
        · exact ⟨a₂, rfl⟩
        · exact False.elim (hy (by rw [Unique.eq_default d]))
      rcases reflTransGen_iff_eq_or_transGen.mp hxy with heq | ht
      · exact congrArg (fun z : N.Subgrid ↦ (⟨z⟩ : ρ.InducedPoset)) heq.symm
      · obtain ⟨w, _, hadj⟩ := TransGen.tail'_iff.mp ht
        obtain ⟨c, hc⟩ := ρ.adj_of_toDigraph_adj hadj
        have hdir_arc := hρ c
        have hhead : N.converterHeadSubgrid c = Sum.inr default := by
          simp [ACDCGridNetwork.converterHeadSubgrid, hin c,
            ACDCGridNetwork.dcSubgrid, Unique.eq_default]
        rcases hc with ⟨_, h2⟩ | ⟨h1, h2⟩
        · simp [ACDCGridNetwork.dcSubgrid] at h2
        · have htail : N.converterTailSubgrid c = Sum.inl a₂ := by
            simp only [ACDCGridNetwork.converterTailSubgrid, hin c,
              ACDCGridNetwork.acSubgrid] at h2 ⊢
            exact h2
          have hw : w = Sum.inr default := by
            simp only [ACDCGridNetwork.dcSubgrid, Unique.eq_default] at h1
            exact h1.symm
          rw [htail, hhead] at hdir_arc
          change ρ.toDigraph.Adj w (Sum.inl a₂) at hadj
          rw [hw] at hadj
          exact False.elim (ρ.not_adj_symm hdir_arc hadj)

/-- Corollary 2: An AC/DC grid with one connected AC subgrid and one connected
DC subgrid (joined by at least one converter, with all converters oriented consistently) has a
leader-follower poset (`AC < DC` if oriented `acToDc`, and `DC < AC` if oriented `dcToAc`). -/
theorem oneAC_oneDC_leaderFollower {VA VD ιC : Type*}
    (N : ACDCGridNetwork VA VD ιC)
    [Unique N.acGraph.ConnectedComponent] [Unique N.dcGraph.ConnectedComponent]
    [Nonempty ιC] {ρ : N.subgridGraph.AcyclicOrientation}
    (hρ : N.IsConsistentOrientation ρ) :
    ((∀ c : ιC, N.dir c = .acToDc) →
      IsLeaderFollowerPoset (⟨Sum.inl default⟩ : ρ.InducedPoset) ⟨Sum.inr default⟩) ∧
    ((∀ c : ιC, N.dir c = .dcToAc) →
      IsLeaderFollowerPoset (⟨Sum.inr default⟩ : ρ.InducedPoset) ⟨Sum.inl default⟩) := by
  obtain ⟨c₀⟩ := ‹Nonempty ιC›
  refine ⟨fun hac ↦ ⟨?_, fun x ↦ ?_⟩, fun hdc ↦ ⟨?_, fun x ↦ ?_⟩⟩
  · have hlt := hρ.converter_lt c₀
    simpa [ACDCGridNetwork.converterTailSubgrid, ACDCGridNetwork.converterHeadSubgrid,
      hac c₀, ACDCGridNetwork.acSubgrid, ACDCGridNetwork.dcSubgrid, Unique.eq_default] using hlt
  · rcases x with ⟨a | d⟩
    · exact Or.inl (by rw [Unique.eq_default a])
    · exact Or.inr (by rw [Unique.eq_default d])
  · have hlt := hρ.converter_lt c₀
    simpa [ACDCGridNetwork.converterTailSubgrid, ACDCGridNetwork.converterHeadSubgrid,
      hdc c₀, ACDCGridNetwork.acSubgrid, ACDCGridNetwork.dcSubgrid, Unique.eq_default] using hlt
  · rcases x with ⟨a | d⟩
    · exact Or.inr (by rw [Unique.eq_default a])
    · exact Or.inl (by rw [Unique.eq_default d])

end LinearModel

end Papers.arxiv_2307_09922
