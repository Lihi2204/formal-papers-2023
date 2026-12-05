module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeev Nutov, "Extending the primal-dual
   2-approximation algorithm beyond uncrossable set families", arXiv:2307.08270,
   https://arxiv.org/abs/2307.08270. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.MaxFlow.Menger
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2307_08270.Combinations
public import Papers.arxiv_2307_08270.PrimalDual
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto

/-!
# Applications, Problem Combinations, and Table 2

Formalizes Section 2 of Zeev Nutov, "Extending the primal-dual 2-approximation
algorithm beyond uncrossable set families" (`arXiv:2307.08270`):

- The six combinatorial network design problems (`Steiner Forest`, `T-Join`,
  `(T, k)-Constrained Forest`, `k-Constrained Forest`, `Generalized Point-To-Point Connection`,
  `Steiner Network Augmentation`) plus `Shortest st-Path`, with exact graph-theoretic
  characterizations of edge covers (using `SimpleGraph.ConnectedComponent` and undirected Menger's
  theorem from `CslibFrontier.Algorithms.Lean.MaxFlow.Menger` and
  `TauCeti.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity`).
- Observations (A)–(E) (`main.tex:573-610`).
- Complete verification of all entries in Table 2, including the explicit
  `5`-vertex counterexample for `((T, k)-CF, (T, k)-CF)` and the `4`-vertex `SNA` instance for
  Observation (E).
- Capstone `2`-approximation corollaries combining Theorem `\label{t:main}` and Theorem
  `\label{t:comb}`, including the abstract's combined `Steiner Forest` + `(T, k)-Constrained Forest`
  problem.
-/

public section

namespace Papers.arxiv_2307_08270

section ConnectedComponentsBridge

variable {V : Type*}

/-- Vertex set of a connected component `c` of a finite simple graph `H`. -/
noncomputable def componentFinset [Fintype V] (H : SimpleGraph V) (c : H.ConnectedComponent) :
    Finset V := by
  classical
  exact Finset.univ.filter fun v ↦ H.connectedComponentMk v = c

/-- Membership characterization for `componentFinset`. -/
@[simp]
theorem mem_componentFinset [Fintype V] {H : SimpleGraph V} {c : H.ConnectedComponent} {v : V} :
    v ∈ componentFinset H c ↔ H.connectedComponentMk v = c := by
  classical
  simp [componentFinset]

/-- Every connected component of a finite simple graph is nonempty. -/
theorem componentFinset_nonempty [Fintype V] (H : SimpleGraph V) (c : H.ConnectedComponent) :
    (componentFinset H c).Nonempty := by
  obtain ⟨v, rfl⟩ := c.exists_rep
  exact ⟨v, mem_componentFinset.mpr rfl⟩

/-- Distinct connected components have disjoint vertex sets. -/
theorem pairwiseDisjoint_componentFinset [Fintype V] (H : SimpleGraph V) :
    (Set.univ : Set H.ConnectedComponent).PairwiseDisjoint (componentFinset H) := by
  intro c₁ _ c₂ _ hne
  refine Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ hne ?_
  rw [mem_componentFinset] at hv₁ hv₂
  exact hv₁.symm.trans hv₂

/-- A vertex set `S` has zero cut degree in `H` if and only if `S` is closed under reachability
in `H`. -/
theorem cutDegree_edgeFinset_eq_zero_iff [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {S : Finset V} :
    cutDegree H.edgeFinset S = 0 ↔ ∀ u ∈ S, ∀ v, H.Reachable u v → v ∈ S := by
  rw [cutDegree_eq_zero_iff]
  constructor
  · intro hzero u hu v ⟨w⟩
    induction w with
    | nil => exact hu
    | @cons x y z hadj _ ih =>
      apply ih
      have he : s(x, y) ∈ H.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hadj
      have hnc := hzero s(x, y) he
      rw [coversEdge_mk] at hnc
      by_contra hynot
      exact hnc (Or.inl ⟨hu, hynot⟩)
  · intro hclosed e he hcov
    obtain ⟨u, huS, v, hvS, rfl⟩ := coversEdge_iff.mp hcov
    have hadj : H.Adj u v := SimpleGraph.mem_edgeFinset.mp he
    exact hvS (hclosed u huS v hadj.reachable)

/-- Every connected component of `H` has cut degree `0` in `H`. -/
theorem cutDegree_componentFinset_eq_zero [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (c : H.ConnectedComponent) :
    cutDegree H.edgeFinset (componentFinset H c) = 0 := by
  rw [cutDegree_edgeFinset_eq_zero_iff]
  intro u hu v huv
  rw [mem_componentFinset] at hu ⊢
  rw [← hu]
  exact (SimpleGraph.ConnectedComponent.eq.mpr huv).symm

/-- Any vertex set `S` with `d_H(S) = 0` decomposes as the disjoint union of finitely many
connected components of `H`. -/
theorem eq_biUnion_componentFinset_of_cutDegree_eq_zero [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {S : Finset V}
    (h0 : cutDegree H.edgeFinset S = 0) :
    ∃ comps : Finset H.ConnectedComponent,
      S = comps.biUnion (componentFinset H) ∧
      (comps : Set H.ConnectedComponent).PairwiseDisjoint (componentFinset H) := by
  classical
  have hclosed := (cutDegree_edgeFinset_eq_zero_iff H).mp h0
  refine ⟨S.image H.connectedComponentMk, ?_,
    (pairwiseDisjoint_componentFinset H).subset (Set.subset_univ _)⟩
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_image, mem_componentFinset]
  constructor
  · intro hvS
    exact ⟨H.connectedComponentMk v, ⟨v, hvS, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨u, huS, rfl⟩, heq⟩
    exact hclosed u huS v (SimpleGraph.ConnectedComponent.exact heq.symm)

end ConnectedComponentsBridge

section MengerBridge

variable {V : Type*}

/-- Undirected local edge connectivity `λ_G(u, v)` as a natural number, defined via
`TauCeti`'s `SimpleGraph.edgeReachability`. -/
noncomputable def edgeConn (G : SimpleGraph V) (u v : V) : ℕ :=
  (G.edgeReachability u v).toNat

/-- Characterization of `k ≤ edgeConn G u v` via `k` pairwise edge-disjoint `u`–`v` paths
(Menger's theorem, directly reusing `CslibFrontier.Algorithms.Lean.MaxFlow.Menger` and
`TauCeti.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity`). -/
theorem le_edgeConn_iff_exists_edgeDisjoint_paths [Finite V] (G : SimpleGraph V) {u v : V}
    (huv : u ≠ v) (k : ℕ) :
    k ≤ edgeConn G u v ↔
      ∃ W : Fin k → G.Walk u v, (∀ i, (W i).IsPath) ∧
        Pairwise fun i j ↦ ∀ e ∈ (W i).edges, e ∉ (W j).edges := by
  let _ : Fintype V := Fintype.ofFinite V
  have hne_top : G.edgeReachability u v ≠ ⊤ := fun h ↦
    huv (SimpleGraph.edgeReachability_eq_top_iff.mp h)
  rw [← Cslib.Algorithms.Lean.MaxFlow.isEdgeReachable_iff_exists_edgeDisjoint,
    SimpleGraph.isEdgeReachable_iff_le_edgeReachability]
  unfold edgeConn
  constructor
  · intro hle
    have := Nat.cast_le (α := ℕ∞).mpr hle
    rwa [ENat.natCast_toNat hne_top] at this
  · intro hle
    rw [← ENat.natCast_toNat hne_top] at hle
    exact Nat.cast_le.mp hle

/-- Min-cut characterization of `edgeConn G u v`: `k ≤ edgeConn G u v` if and only if every
`u`–`v` cut `S` has `k ≤ d_G(S)`. -/
theorem le_edgeConn_iff_forall_cutDegree [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : u ≠ v) (k : ℕ) :
    k ≤ edgeConn G u v ↔ ∀ S : Finset V, u ∈ S → v ∉ S → k ≤ cutDegree G.edgeFinset S := by
  have hne_top : G.edgeReachability u v ≠ ⊤ := fun h ↦
    huv (SimpleGraph.edgeReachability_eq_top_iff.mp h)
  have hiff_er : k ≤ edgeConn G u v ↔ G.IsEdgeReachable k u v := by
    rw [SimpleGraph.isEdgeReachable_iff_le_edgeReachability]
    unfold edgeConn
    constructor
    · intro hle
      have := Nat.cast_le (α := ℕ∞).mpr hle
      rwa [ENat.natCast_toNat hne_top] at this
    · intro hle
      rw [← ENat.natCast_toNat hne_top] at hle
      exact Nat.cast_le.mp hle
  rw [hiff_er]
  constructor
  · intro her S hu hv
    by_contra hlt
    push Not at hlt
    have henc : ((edgeCut G.edgeFinset S : Finset (Sym2 V)) : Set (Sym2 V)).encard < k := by
      rw [Set.encard_coe_eq_coe_finsetCard]
      exact_mod_cast hlt
    have hreach := her henc
    have hnot : ¬ (G.deleteEdges (edgeCut G.edgeFinset S : Set (Sym2 V))).Reachable u v := by
      apply SimpleGraph.not_reachable_deleteEdges_of_forall_adj (S := (S : Set V)) hu hv
      intro x hx y hxy hy
      exact Finset.mem_coe.mpr (mem_edgeCut.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hxy,
        coversEdge_mk x y S |>.mpr (Or.inl ⟨hx, hy⟩)⟩)
    exact hnot hreach
  · intro hcuts C hC
    classical
    let H := G.deleteEdges C
    let S : Finset V := Finset.univ.filter fun x ↦ H.Reachable u x
    have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl u⟩
    by_contra hvnot
    have hvS : v ∉ S := fun h ↦ hvnot (Finset.mem_filter.mp h).2
    have hsub : (edgeCut G.edgeFinset S : Set (Sym2 V)) ⊆ C := by
      intro e he
      obtain ⟨heG, hecov⟩ := mem_edgeCut.mp (Finset.mem_coe.mp he)
      obtain ⟨x, hxS, y, hyS, rfl⟩ := coversEdge_iff.mp hecov
      have hxyG : G.Adj x y := SimpleGraph.mem_edgeFinset.mp heG
      by_contra hnotC
      have hxyH : H.Adj x y := SimpleGraph.deleteEdges_adj.mpr ⟨hxyG, hnotC⟩
      have hux : H.Reachable u x := (Finset.mem_filter.mp hxS).2
      exact hyS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hux.trans hxyH.reachable⟩)
    have hle1 : (k : ℕ∞) ≤ (edgeCut G.edgeFinset S : Set (Sym2 V)).encard := by
      rw [Set.encard_coe_eq_coe_finsetCard]
      exact_mod_cast hcuts S huS hvS
    have hle2 := hle1.trans (Set.encard_le_encard hsub)
    exact not_lt_of_ge hle2 hC

/-- Every set separating `u` and `v` has cut degree at least `edgeConn G u v`. -/
theorem edgeConn_le_cutDegree [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} {S : Finset V}
    (hsep : (S ∩ {u, v}).card = 1) : edgeConn G u v ≤ cutDegree G.edgeFinset S := by
  by_cases huv : u = v
  · subst huv
    simp [edgeConn]
  · have hor : (u ∈ S ∧ v ∉ S) ∨ (v ∈ S ∧ u ∉ S) := by
      by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
      · have : S ∩ {u, v} = {u, v} := Finset.inter_eq_right.mpr (by
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hu
          · rw [Finset.mem_singleton.mp hx']; exact hv)
        rw [this, Finset.card_pair huv] at hsep
        omega
      · exact Or.inl ⟨hu, hv⟩
      · exact Or.inr ⟨hv, hu⟩
      · have : S ∩ {u, v} = ∅ := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
            Finset.notMem_empty, iff_false, not_and]
          intro hxS hxt
          rcases hxt with rfl | rfl
          · exact hu hxS
          · exact hv hxS
        rw [this, Finset.card_empty] at hsep
        omega
    rcases hor with ⟨hu, hv⟩ | ⟨hv, hu⟩
    · exact (le_edgeConn_iff_forall_cutDegree G huv _).mp le_rfl S hu hv
    · have := (le_edgeConn_iff_forall_cutDegree G huv _).mp le_rfl Sᶜ
        (Finset.mem_compl.mpr hu) (by simp [hv])
      simpa using this

/-- Symmetry of `edgeConn`. -/
theorem edgeConn_comm (G : SimpleGraph V) (u v : V) :
    edgeConn G u v = edgeConn G v u := by
  simp [edgeConn, SimpleGraph.edgeReachability_comm]

end MengerBridge

section ProblemFamilies

variable {V : Type*}

/-- **Shortest `st`-Path (`SP`)** set family `{S : |S ∩ {s, t}| = 1}`
(`arXiv:2307.08270`, Section 1 and Section 2). -/
def shortestPathFamily [Fintype V] [DecidableEq V] (s t : V) : Finset (Finset V) :=
  Finset.univ.filter fun S ↦ (S ∩ {s, t}).card = 1

/-- Helper: `(S ∩ {s, t}).card = 1` for `s ≠ t` iff `S` separates `s` and `t`. -/
theorem card_inter_pair_eq_one_iff [DecidableEq V] {S : Finset V} {s t : V} (hst : s ≠ t) :
    (S ∩ {s, t}).card = 1 ↔ (s ∈ S ∧ t ∉ S) ∨ (t ∈ S ∧ s ∉ S) := by
  by_cases hs : s ∈ S <;> by_cases ht : t ∈ S
  · have : S ∩ {s, t} = {s, t} := Finset.inter_eq_right.mpr fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hs
      · rw [Finset.mem_singleton.mp hx']; exact ht
    rw [this, Finset.card_pair hst]
    simp [hs, ht]
  · have : S ∩ {s, t} = {s} := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hx, h⟩ ↦ h.elim id (fun hxt ↦ absurd (hxt ▸ hx) ht),
        fun h ↦ by subst h; exact ⟨hs, Or.inl rfl⟩⟩
    rw [this, Finset.card_singleton]
    simp [hs, ht]
  · have : S ∩ {s, t} = {t} := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hx, h⟩ ↦ h.elim (fun hxs ↦ absurd (hxs ▸ hx) hs) id,
        fun h ↦ by subst h; exact ⟨ht, Or.inr rfl⟩⟩
    rw [this, Finset.card_singleton]
    simp [hs, ht]
  · have : S ∩ {s, t} = ∅ := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty, iff_false, not_and]
      intro hx h
      rcases h with rfl | rfl
      · exact hs hx
      · exact ht hx
    rw [this, Finset.card_empty]
    simp [hs, ht]

/-- `shortestPathFamily s t` is proper (and hence uncrossable) for `s ≠ t`. -/
theorem isProper_shortestPathFamily [Fintype V] [DecidableEq V] {s t : V} (hst : s ≠ t) :
    IsProper (shortestPathFamily s t) := by
  rw [isProper_iff]
  refine ⟨isSymmetric_iff.mpr fun S hS ↦ ?_, isDisjointnessCompliable_iff_disjoint_union.mpr ?_⟩
  · have h := (card_inter_pair_eq_one_iff hst).mp (Finset.mem_filter.mp hS).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (card_inter_pair_eq_one_iff hst).mpr (by simp only [Finset.mem_compl]; tauto)⟩
  · intro A B hdisj hU
    have hcard : ((A ∪ B) ∩ {s, t}).card = 1 := (Finset.mem_filter.mp hU).2
    rw [Finset.union_inter_distrib_right,
      Finset.card_union_of_disjoint (hdisj.mono Finset.inter_subset_left Finset.inter_subset_left)]
      at hcard
    have hor : (A ∩ {s, t}).card = 1 ∨ (B ∩ {s, t}).card = 1 := by omega
    exact hor.imp (fun h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      (fun h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)

/-- A subgraph `H` covers `shortestPathFamily s t` iff `s` and `t` are connected in `H`. -/
theorem isCover_shortestPathFamily_iff [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {s t : V} (hst : s ≠ t) :
    IsCover H.edgeFinset (shortestPathFamily s t) ↔ H.Reachable s t := by
  rw [isCover_iff]
  constructor
  · intro hcov
    let C := componentFinset H (H.connectedComponentMk s)
    have h0 : cutDegree H.edgeFinset C = 0 := cutDegree_componentFinset_eq_zero H _
    have hnotmem : C ∉ shortestPathFamily s t := fun hm ↦ by
      have := hcov C hm; omega
    have hsC : s ∈ C := mem_componentFinset.mpr rfl
    have htC : t ∈ C := by
      by_contra htnot
      exact hnotmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (card_inter_pair_eq_one_iff hst).mpr (Or.inl ⟨hsC, htnot⟩)⟩)
    exact (SimpleGraph.ConnectedComponent.exact (mem_componentFinset.mp htC)).symm
  · intro hreach S hS
    by_contra hlt
    have h0 : cutDegree H.edgeFinset S = 0 := by omega
    have hclosed := (cutDegree_edgeFinset_eq_zero_iff H).mp h0
    rcases (card_inter_pair_eq_one_iff hst).mp (Finset.mem_filter.mp hS).2 with
      ⟨hs, ht⟩ | ⟨ht, hs⟩
    · exact ht (hclosed s hs t hreach)
    · exact hs (hclosed t ht s hreach.symm)

/-- **Steiner Forest (`SF`)** set family `{S : ∃ P ∈ parts, ∅ ≠ S ∩ P ≠ P}`
(`arXiv:2307.08270`, Section 2). -/
def steinerForestFamily [Fintype V] [DecidableEq V] (parts : Finset (Finset V)) :
    Finset (Finset V) :=
  Finset.univ.filter fun S ↦ ∃ P ∈ parts, (S ∩ P).Nonempty ∧ S ∩ P ≠ P

/-- The Steiner Forest set family is proper (and hence uncrossable)
(`arXiv:2307.08270`, Section 2). -/
theorem isProper_steinerForestFamily [Fintype V] [DecidableEq V] (parts : Finset (Finset V)) :
    IsProper (steinerForestFamily parts) := by
  rw [isProper_iff]
  refine ⟨isSymmetric_iff.mpr fun S hS ↦ ?_, isDisjointnessCompliable_iff_disjoint_union.mpr ?_⟩
  · obtain ⟨P, hP, ⟨u, hu⟩, hne⟩ := (Finset.mem_filter.mp hS).2
    have hsub : S ∩ P ⊂ P := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, hne⟩
    obtain ⟨v, hvP, hvnot⟩ := Finset.exists_of_ssubset hsub
    have hvnotS : v ∉ S := fun hvS ↦ hvnot (Finset.mem_inter.mpr ⟨hvS, hvP⟩)
    have huS : u ∈ S := (Finset.mem_inter.mp hu).1
    have huP : u ∈ P := (Finset.mem_inter.mp hu).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, P, hP,
      ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_compl.mpr hvnotS, hvP⟩⟩, ?_⟩
    intro heq
    have : u ∈ Sᶜ ∩ P := heq.symm ▸ huP
    exact (Finset.mem_compl.mp (Finset.mem_inter.mp this).1) huS
  · intro A B _ hU
    obtain ⟨P, hP, ⟨u, hu⟩, hne⟩ := (Finset.mem_filter.mp hU).2
    have hsub : (A ∪ B) ∩ P ⊂ P :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, hne⟩
    obtain ⟨v, hvP, hvnot⟩ := Finset.exists_of_ssubset hsub
    have hvnotA : v ∉ A := fun h ↦ hvnot (Finset.mem_inter.mpr ⟨Finset.mem_union_left B h, hvP⟩)
    have hvnotB : v ∉ B := fun h ↦ hvnot (Finset.mem_inter.mpr ⟨Finset.mem_union_right A h, hvP⟩)
    obtain ⟨huAB, huP⟩ := Finset.mem_inter.mp hu
    rcases Finset.mem_union.mp huAB with huA | huB
    · left
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, P, hP,
        ⟨u, Finset.mem_inter.mpr ⟨huA, huP⟩⟩, fun heq ↦ ?_⟩
      exact hvnotA (Finset.mem_inter.mp (heq.symm ▸ hvP)).1
    · right
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, P, hP,
        ⟨u, Finset.mem_inter.mpr ⟨huB, huP⟩⟩, fun heq ↦ ?_⟩
      exact hvnotB (Finset.mem_inter.mp (heq.symm ▸ hvP)).1

/-- A subgraph `H` covers `steinerForestFamily parts` iff every part `P ∈ parts` lies inside a
single connected component of `H` (`arXiv:2307.08270`, Section 2). -/
theorem isCover_steinerForestFamily_iff [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (parts : Finset (Finset V)) :
    IsCover H.edgeFinset (steinerForestFamily parts) ↔
      ∀ P ∈ parts, ∀ u ∈ P, ∀ v ∈ P, H.Reachable u v := by
  rw [isCover_iff]
  constructor
  · intro hcov P hP u huP v hvP
    let C := componentFinset H (H.connectedComponentMk u)
    have h0 : cutDegree H.edgeFinset C = 0 := cutDegree_componentFinset_eq_zero H _
    have hnotmem : C ∉ steinerForestFamily parts := fun hm ↦ by have := hcov C hm; omega
    have huC : u ∈ C := mem_componentFinset.mpr rfl
    have hEq : C ∩ P = P := by
      by_contra hne
      exact hnotmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, P, hP,
        ⟨u, Finset.mem_inter.mpr ⟨huC, huP⟩⟩, hne⟩)
    have hvC : v ∈ C := (Finset.mem_inter.mp (hEq.symm ▸ hvP)).1
    exact (SimpleGraph.ConnectedComponent.exact (mem_componentFinset.mp hvC)).symm
  · intro hreach S hS
    by_contra hlt
    have h0 : cutDegree H.edgeFinset S = 0 := by omega
    have hclosed := (cutDegree_edgeFinset_eq_zero_iff H).mp h0
    obtain ⟨P, hP, ⟨u, hu⟩, hne⟩ := (Finset.mem_filter.mp hS).2
    have hsub : S ∩ P ⊂ P := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, hne⟩
    obtain ⟨v, hvP, hvnot⟩ := Finset.exists_of_ssubset hsub
    obtain ⟨huS, huP⟩ := Finset.mem_inter.mp hu
    exact hvnot (Finset.mem_inter.mpr ⟨hclosed u huS v (hreach P hP u huP v hvP), hvP⟩)

/-- **`T`-Join** set family `{S : |S ∩ T| is odd}` (`arXiv:2307.08270`, Section 2). -/
def tJoinFamily [Fintype V] [DecidableEq V] (T : Finset V) : Finset (Finset V) :=
  Finset.univ.filter fun S ↦ Odd (S ∩ T).card

/-- The `T`-Join set family is proper (and hence uncrossable) whenever `|T|` is even
(`arXiv:2307.08270`, Section 2). -/
theorem isProper_tJoinFamily [Fintype V] [DecidableEq V] {T : Finset V} (hT : Even T.card) :
    IsProper (tJoinFamily T) := by
  rw [isProper_iff]
  refine ⟨isSymmetric_iff.mpr fun S hS ↦ ?_, isDisjointnessCompliable_iff_disjoint_union.mpr ?_⟩
  · have hodd : Odd (S ∩ T).card := (Finset.mem_filter.mp hS).2
    have htot : (S ∩ T).card + (Sᶜ ∩ T).card = T.card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext v; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
      · exact Finset.disjoint_left.mpr fun v h1 h2 ↦
          (Finset.mem_compl.mp (Finset.mem_inter.mp h2).1) (Finset.mem_inter.mp h1).1
    obtain ⟨k, hk⟩ := hT
    obtain ⟨m, hm⟩ := hodd
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨k - m - 1, by omega⟩⟩
  · intro A B hdisj hU
    have hodd : Odd ((A ∪ B) ∩ T).card := (Finset.mem_filter.mp hU).2
    rw [Finset.union_inter_distrib_right,
      Finset.card_union_of_disjoint (hdisj.mono Finset.inter_subset_left Finset.inter_subset_left)]
      at hodd
    by_cases hA : Odd (A ∩ T).card
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA⟩)
    · refine Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      have hAe : Even (A ∩ T).card := Nat.not_odd_iff_even.mp hA
      by_contra hB
      exact (Nat.not_odd_iff_even.mpr (hAe.add (Nat.not_odd_iff_even.mp hB))) hodd

/-- A subgraph `H` covers `tJoinFamily T` iff every connected component of `H` contains an even
number of terminals from `T` (`arXiv:2307.08270`, Section 2). -/
theorem isCover_tJoinFamily_iff [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (T : Finset V) :
    IsCover H.edgeFinset (tJoinFamily T) ↔
      ∀ c : H.ConnectedComponent, Even (componentFinset H c ∩ T).card := by
  rw [isCover_iff]
  constructor
  · intro hcov c
    have h0 := cutDegree_componentFinset_eq_zero H c
    have hnot : componentFinset H c ∉ tJoinFamily T := fun hm ↦ by have := hcov _ hm; omega
    simp only [tJoinFamily, Finset.mem_filter, Finset.mem_univ, true_and, Nat.not_odd_iff_even]
      at hnot
    exact hnot
  · intro heven S hS
    by_contra hlt
    have h0 : cutDegree H.edgeFinset S = 0 := by omega
    obtain ⟨comps, hS_eq, hdisj⟩ := eq_biUnion_componentFinset_of_cutDegree_eq_zero H h0
    have hodd : Odd (S ∩ T).card := (Finset.mem_filter.mp hS).2
    have hcard : (S ∩ T).card = ∑ c ∈ comps, (componentFinset H c ∩ T).card := by
      have hinter : S ∩ T = comps.biUnion fun c ↦ componentFinset H c ∩ T := by
        rw [hS_eq]
        ext v; simp only [Finset.mem_inter, Finset.mem_biUnion]; tauto
      rw [hinter, Finset.card_biUnion]
      intro c₁ hc₁ c₂ hc₂ hne
      exact (hdisj hc₁ hc₂ hne).mono Finset.inter_subset_left Finset.inter_subset_left
    have hsum_even : ∀ s : Finset H.ConnectedComponent,
        Even (∑ c ∈ s, (componentFinset H c ∩ T).card) := by
      classical
      intro s
      induction s using Finset.induction with
      | empty => simp
      | @insert c s hc ih =>
        rw [Finset.sum_insert hc]
        exact (heven c).add ih
    rw [hcard] at hodd
    exact (Nat.not_odd_iff_even.mpr (hsum_even comps)) hodd

/-- **`(T, k)`-Constrained Forest (`(T,k)-CF`)** set family `{S : 1 ≤ |S ∩ T| < k}`
(`arXiv:2307.08270`, Section 2). -/
def tkConstrainedForestFamily [Fintype V] [DecidableEq V] (T : Finset V) (k : ℕ) :
    Finset (Finset V) :=
  Finset.univ.filter fun S ↦ 1 ≤ (S ∩ T).card ∧ (S ∩ T).card < k

/-- The `(T, k)-CF` set family is disjointness compliable (`arXiv:2307.08270`, Section 2). -/
theorem isDisjointnessCompliable_tkConstrainedForestFamily [Fintype V] [DecidableEq V]
    (T : Finset V) (k : ℕ) : IsDisjointnessCompliable (tkConstrainedForestFamily T k) := by
  rw [isDisjointnessCompliable_iff_disjoint_union]
  intro A B hdisj hU
  obtain ⟨h1, hlt⟩ := (Finset.mem_filter.mp hU).2
  rw [Finset.union_inter_distrib_right,
    Finset.card_union_of_disjoint (hdisj.mono Finset.inter_subset_left Finset.inter_subset_left)]
    at h1 hlt
  have hor : (1 ≤ (A ∩ T).card ∧ (A ∩ T).card < k) ∨
      (1 ≤ (B ∩ T).card ∧ (B ∩ T).card < k) := by omega
  exact hor.imp (fun h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    (fun h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)

/-- The `(T, k)-CF` set family is uncrossable (`arXiv:2307.08270`, Section 2). -/
theorem isUncrossable_tkConstrainedForestFamily [Fintype V] [DecidableEq V]
    (T : Finset V) (k : ℕ) : IsUncrossable (tkConstrainedForestFamily T k) := by
  rw [isUncrossable_iff]
  intro A hA B hB
  obtain ⟨hA1, hAlt⟩ := (Finset.mem_filter.mp hA).2
  obtain ⟨hB1, hBlt⟩ := (Finset.mem_filter.mp hB).2
  have hpartA : (A ∩ T).card = ((A \ B) ∩ T).card + ((A ∩ B) ∩ T).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext v; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]; tauto
    · exact Finset.disjoint_left.mpr fun v h1 h2 ↦
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).1).2
          (Finset.mem_inter.mp (Finset.mem_inter.mp h2).1).2
  have hpartB : (B ∩ T).card = ((B \ A) ∩ T).card + ((A ∩ B) ∩ T).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext v; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]; tauto
    · exact Finset.disjoint_left.mpr fun v h1 h2 ↦
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).1).2
          (Finset.mem_inter.mp (Finset.mem_inter.mp h2).1).1
  have hpartU : ((A ∪ B) ∩ T).card =
      ((A \ B) ∩ T).card + ((B \ A) ∩ T).card + ((A ∩ B) ∩ T).card := by
    have hdisj1 : Disjoint ((A \ B) ∩ T) ((B \ A) ∩ T) :=
      Finset.disjoint_left.mpr fun v h1 h2 ↦
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).1).2
          (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).1).1
    have hdisj2 : Disjoint (((A \ B) ∩ T) ∪ ((B \ A) ∩ T)) ((A ∩ B) ∩ T) :=
      Finset.disjoint_left.mpr fun v h1 h2 ↦ by
        rcases Finset.mem_union.mp h1 with h1a | h1b
        · exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1a).1).2
            (Finset.mem_inter.mp (Finset.mem_inter.mp h2).1).2
        · exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1b).1).2
            (Finset.mem_inter.mp (Finset.mem_inter.mp h2).1).1
    rw [← Finset.card_union_of_disjoint hdisj1, ← Finset.card_union_of_disjoint hdisj2]
    congr 1
    ext v; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]; tauto
  by_cases ha : 1 ≤ ((A \ B) ∩ T).card
  · by_cases hb : 1 ≤ ((B \ A) ∩ T).card
    · exact Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb, by omega⟩⟩
    · exact Or.inl ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩⟩
  · exact Or.inl ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩⟩

/-- A spanning subgraph `H` covers `tkConstrainedForestFamily T k` iff every connected component
of `H` contains either `0` or at least `k` terminals from `T` (`arXiv:2307.08270`, Section 2). -/
theorem isCover_tkConstrainedForestFamily_iff [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (T : Finset V) (k : ℕ) :
    IsCover H.edgeFinset (tkConstrainedForestFamily T k) ↔
      ∀ c : H.ConnectedComponent,
        (componentFinset H c ∩ T).card = 0 ∨ k ≤ (componentFinset H c ∩ T).card := by
  rw [isCover_iff]
  constructor
  · intro hcov c
    have h0 := cutDegree_componentFinset_eq_zero H c
    have hnot : componentFinset H c ∉ tkConstrainedForestFamily T k :=
      fun hm ↦ by have := hcov _ hm; omega
    simp only [tkConstrainedForestFamily, Finset.mem_filter, Finset.mem_univ, true_and,
      not_and, not_lt] at hnot
    omega
  · intro hcomp S hS
    by_contra hlt
    have h0 : cutDegree H.edgeFinset S = 0 := by omega
    obtain ⟨comps, hS_eq, hdisj⟩ := eq_biUnion_componentFinset_of_cutDegree_eq_zero H h0
    obtain ⟨hS1, hSlt⟩ := (Finset.mem_filter.mp hS).2
    have hcard : (S ∩ T).card = ∑ c ∈ comps, (componentFinset H c ∩ T).card := by
      have hinter : S ∩ T = comps.biUnion fun c ↦ componentFinset H c ∩ T := by
        rw [hS_eq]
        ext v; simp only [Finset.mem_inter, Finset.mem_biUnion]; tauto
      rw [hinter, Finset.card_biUnion]
      intro c₁ hc₁ c₂ hc₂ hne
      exact (hdisj hc₁ hc₂ hne).mono Finset.inter_subset_left Finset.inter_subset_left
    rw [hcard] at hS1 hSlt
    have hex : ∃ c ∈ comps, 1 ≤ (componentFinset H c ∩ T).card := by
      by_contra hnone
      push Not at hnone
      have hzero : ∑ c ∈ comps, (componentFinset H c ∩ T).card = 0 :=
        Finset.sum_eq_zero fun c hc ↦ by have := hnone c hc; omega
      omega
    obtain ⟨c, hc, hcpos⟩ := hex
    have hck : k ≤ (componentFinset H c ∩ T).card := (hcomp c).resolve_left (by omega)
    have hle : (componentFinset H c ∩ T).card ≤
        ∑ c' ∈ comps, (componentFinset H c' ∩ T).card :=
      Finset.single_le_sum (f := fun c' ↦ (componentFinset H c' ∩ T).card)
        (fun _ _ ↦ Nat.zero_le _) hc
    omega

/-- **`k`-Constrained Forest (`k-CF`)** set family `{S : 1 ≤ |S| < k}`
(`arXiv:2307.08270`, Section 1 and Section 2). -/
def kConstrainedForestFamily [Fintype V] (k : ℕ) : Finset (Finset V) :=
  Finset.univ.filter fun S ↦ 1 ≤ S.card ∧ S.card < k

/-- `k-CF` is the special case `T = V` of `(T, k)-CF` (`arXiv:2307.08270`, Section 2). -/
theorem kConstrainedForestFamily_eq_tk [Fintype V] [DecidableEq V] (k : ℕ) :
    kConstrainedForestFamily (V := V) k = tkConstrainedForestFamily Finset.univ k := by
  ext S
  simp [kConstrainedForestFamily, tkConstrainedForestFamily]

/-- The `k-CF` set family is monotone (and hence uncrossable)
(`arXiv:2307.08270`, Section 2). -/
theorem isMonotone_kConstrainedForestFamily [Fintype V] (k : ℕ) :
    IsMonotone (kConstrainedForestFamily (V := V) k) := by
  rw [isMonotone_iff]
  intro S hS S' hne hsub
  have hlt := (Finset.mem_filter.mp hS).2.2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.one_le_card.mpr hne,
    lt_of_le_of_lt (Finset.card_le_card hsub) hlt⟩

/-- A spanning subgraph `H` covers `kConstrainedForestFamily k` iff every connected component
of `H` has at least `k` vertices (`arXiv:2307.08270`, Section 1 and Section 2). -/
theorem isCover_kConstrainedForestFamily_iff [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (k : ℕ) :
    IsCover H.edgeFinset (kConstrainedForestFamily k) ↔
      ∀ c : H.ConnectedComponent, k ≤ (componentFinset H c).card := by
  rw [kConstrainedForestFamily_eq_tk, isCover_tkConstrainedForestFamily_iff]
  constructor
  · intro h c
    have hne : (componentFinset H c).Nonempty := componentFinset_nonempty H c
    have hpos : 0 < (componentFinset H c).card := Finset.card_pos.mpr hne
    have hc := h c
    simp only [Finset.inter_univ] at hc
    exact hc.resolve_left (by omega)
  · intro h c
    simp only [Finset.inter_univ]
    exact Or.inr (h c)

/-- **Generalized Point-To-Point Connection (`G-P2P`)** set family `{S : b(S) ≠ 0}`
(`arXiv:2307.08270`, Section 2). -/
def generalizedP2PFamily [Fintype V] (b : V → ℤ) : Finset (Finset V) :=
  Finset.univ.filter fun S ↦ ∑ v ∈ S, b v ≠ 0

/-- The `G-P2P` set family is proper (and hence uncrossable) whenever `b(V) = 0`
(`arXiv:2307.08270`, Section 2). -/
theorem isProper_generalizedP2PFamily [Fintype V] [DecidableEq V] {b : V → ℤ}
    (hb : ∑ v : V, b v = 0) : IsProper (generalizedP2PFamily b) := by
  rw [isProper_iff]
  refine ⟨isSymmetric_iff.mpr fun S hS ↦ ?_, isDisjointnessCompliable_iff_disjoint_union.mpr ?_⟩
  · have hne : ∑ v ∈ S, b v ≠ 0 := (Finset.mem_filter.mp hS).2
    have hsum : ∑ v ∈ S, b v + ∑ v ∈ Sᶜ, b v = 0 := by
      rw [← Finset.sum_union disjoint_compl_right]
      have huniv : S ∪ Sᶜ = Finset.univ := by ext v; simp
      rw [huniv]
      exact hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  · intro A B hdisj hU
    have hne : ∑ v ∈ A ∪ B, b v ≠ 0 := (Finset.mem_filter.mp hU).2
    rw [Finset.sum_union hdisj] at hne
    by_cases hA : ∑ v ∈ A, b v ≠ 0
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA⟩)
    · push Not at hA
      exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)

/-- A spanning subgraph `H` covers `generalizedP2PFamily b` iff every connected component of `H`
has zero total charge (`arXiv:2307.08270`, Section 2). -/
theorem isCover_generalizedP2PFamily_iff [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (b : V → ℤ) :
    IsCover H.edgeFinset (generalizedP2PFamily b) ↔
      ∀ c : H.ConnectedComponent, ∑ v ∈ componentFinset H c, b v = 0 := by
  rw [isCover_iff]
  constructor
  · intro hcov c
    have h0 := cutDegree_componentFinset_eq_zero H c
    have hnot : componentFinset H c ∉ generalizedP2PFamily b :=
      fun hm ↦ by have := hcov _ hm; omega
    simp only [generalizedP2PFamily, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
    exact hnot
  · intro hzero S hS
    by_contra hlt
    have h0 : cutDegree H.edgeFinset S = 0 := by omega
    obtain ⟨comps, hS_eq, hdisj⟩ := eq_biUnion_componentFinset_of_cutDegree_eq_zero H h0
    have hne : ∑ v ∈ S, b v ≠ 0 := (Finset.mem_filter.mp hS).2
    have hsum : ∑ v ∈ S, b v = 0 := by
      rw [hS_eq, Finset.sum_biUnion hdisj]
      exact Finset.sum_eq_zero fun c _ ↦ hzero c
    exact hne hsum

/-- **Steiner Network Augmentation (`SNA`)** set family
`{S : ∃ (u, v) ∈ D, |S ∩ {u, v}| = 1 ∧ d_{G₀}(S) = λ_{G₀}(u, v)}`
(`arXiv:2307.08270`, Section 2). -/
noncomputable def snaFamily [Fintype V] [DecidableEq V] (G₀ : SimpleGraph V)
    [DecidableRel G₀.Adj] (D : Finset (V × V)) : Finset (Finset V) := by
  classical
  exact Finset.univ.filter fun S ↦
    ∃ p ∈ D, (S ∩ {p.1, p.2}).card = 1 ∧ cutDegree G₀.edgeFinset S = edgeConn G₀ p.1 p.2

/-- Membership characterization for `snaFamily`. -/
theorem mem_snaFamily [Fintype V] [DecidableEq V] {G₀ : SimpleGraph V}
    [DecidableRel G₀.Adj] {D : Finset (V × V)} {S : Finset V} :
    S ∈ snaFamily G₀ D ↔
      ∃ p ∈ D, (S ∩ {p.1, p.2}).card = 1 ∧ cutDegree G₀.edgeFinset S = edgeConn G₀ p.1 p.2 := by
  classical
  simp [snaFamily]

/-- The `SNA` set family is symmetric (`arXiv:2307.08270`, Section 2). -/
theorem isSymmetric_snaFamily [Fintype V] [DecidableEq V] (G₀ : SimpleGraph V)
    [DecidableRel G₀.Adj] {D : Finset (V × V)} (hD : ∀ p ∈ D, p.1 ≠ p.2) :
    IsSymmetric (snaFamily G₀ D) := by
  rw [isSymmetric_iff]
  intro S hS
  obtain ⟨p, hpD, hsep, hdeg⟩ := mem_snaFamily.mp hS
  refine mem_snaFamily.mpr ⟨p, hpD, ?_, by simpa using hdeg⟩
  have h1 := (card_inter_pair_eq_one_iff (hD p hpD)).mp hsep
  exact (card_inter_pair_eq_one_iff (hD p hpD)).mpr (by simp only [Finset.mem_compl]; tauto)

/-- The `SNA` set family is uncrossable (`arXiv:2307.08270`, Section 2). -/
theorem isUncrossable_snaFamily [Fintype V] [DecidableEq V] (G₀ : SimpleGraph V)
    [DecidableRel G₀.Adj] {D : Finset (V × V)} (hD : ∀ p ∈ D, p.1 ≠ p.2) :
    IsUncrossable (snaFamily G₀ D) := by
  rw [isUncrossable_iff]
  intro A hA B hB
  obtain ⟨p₁, hp₁D, hsep₁, hdegA⟩ := mem_snaFamily.mp hA
  obtain ⟨p₂, hp₂D, hsep₂, hdegB⟩ := mem_snaFamily.mp hB
  have hne₁ : p₁.1 ≠ p₁.2 := hD p₁ hp₁D
  have hne₂ : p₂.1 ≠ p₂.2 := hD p₂ hp₂D
  have hsubmod := cutDegree_inter_add_union_le G₀.edgeFinset A B
  have hposimod := cutDegree_sdiff_add_sdiff_le G₀.edgeFinset A B
  let sep (X : Finset V) (p : V × V) : Prop := (X ∩ {p.1, p.2}).card = 1
  -- Helper: if X and Y separate p and q and d(X) + d(Y) ≤ d(A) + d(B) = λ(p) + λ(q), both are tight
  have htight_pair : ∀ (X Y : Finset V) (p q : V × V),
      p ∈ D → q ∈ D → sep X p → sep Y q →
      cutDegree G₀.edgeFinset X + cutDegree G₀.edgeFinset Y ≤
        edgeConn G₀ p.1 p.2 + edgeConn G₀ q.1 q.2 →
      X ∈ snaFamily G₀ D ∧ Y ∈ snaFamily G₀ D := by
    intro X Y p q hp hq hXp hYq hsum
    have hXge := edgeConn_le_cutDegree G₀ hXp
    have hYge := edgeConn_le_cutDegree G₀ hYq
    exact ⟨mem_snaFamily.mpr ⟨p, hp, hXp, by omega⟩, mem_snaFamily.mpr ⟨q, hq, hYq, by omega⟩⟩
  -- Helper for separating pairs via membership
  have hsep_iff : ∀ (X : Finset V) (p : V × V), p.1 ≠ p.2 →
      (sep X p ↔ (p.1 ∈ X ∧ p.2 ∉ X) ∨ (p.2 ∈ X ∧ p.1 ∉ X)) :=
    fun X p hne ↦ card_inter_pair_eq_one_iff hne
  have h1 := (hsep_iff A p₁ hne₁).mp hsep₁
  have h2 := (hsep_iff B p₂ hne₂).mp hsep₂
  -- Check all 16 membership patterns of p₁ in B and p₂ in A
  have hcase : ∀ (u₁ v₁ u₂ v₂ : V) (q₁ q₂ : V × V),
      q₁ ∈ D → q₂ ∈ D →
      ((q₁ = (u₁, v₁) ∨ q₁ = (v₁, u₁)) ∧ u₁ ≠ v₁) →
      ((q₂ = (u₂, v₂) ∨ q₂ = (v₂, u₂)) ∧ u₂ ≠ v₂) →
      u₁ ∈ A → v₁ ∉ A → u₂ ∈ B → v₂ ∉ B →
      cutDegree G₀.edgeFinset A = edgeConn G₀ q₁.1 q₁.2 →
      cutDegree G₀.edgeFinset B = edgeConn G₀ q₂.1 q₂.2 →
      (A ∩ B ∈ snaFamily G₀ D ∧ A ∪ B ∈ snaFamily G₀ D) ∨
        (A \ B ∈ snaFamily G₀ D ∧ B \ A ∈ snaFamily G₀ D) := by
    intro u₁ v₁ u₂ v₂ q₁ q₂ hq₁ hq₂ ⟨hq1eq, hne1⟩ ⟨hq2eq, hne2⟩
      hu1A hv1A hu2B hv2B hdA hdB
    have hsep_q1 : ∀ X : Finset V, ((u₁ ∈ X ∧ v₁ ∉ X) ∨ (v₁ ∈ X ∧ u₁ ∉ X)) → sep X q₁ := by
      intro X hX
      rcases hq1eq with rfl | rfl
      · exact (hsep_iff X (u₁, v₁) hne1).mpr hX
      · exact (hsep_iff X (v₁, u₁) hne1.symm).mpr hX.symm
    have hsep_q2 : ∀ X : Finset V, ((u₂ ∈ X ∧ v₂ ∉ X) ∨ (v₂ ∈ X ∧ u₂ ∉ X)) → sep X q₂ := by
      intro X hX
      rcases hq2eq with rfl | rfl
      · exact (hsep_iff X (u₂, v₂) hne2).mpr hX
      · exact (hsep_iff X (v₂, u₂) hne2.symm).mpr hX.symm
    have hsum_iu : cutDegree G₀.edgeFinset (A ∩ B) + cutDegree G₀.edgeFinset (A ∪ B) ≤
        edgeConn G₀ q₁.1 q₁.2 + edgeConn G₀ q₂.1 q₂.2 := by omega
    have hsum_sd : cutDegree G₀.edgeFinset (A \ B) + cutDegree G₀.edgeFinset (B \ A) ≤
        edgeConn G₀ q₁.1 q₁.2 + edgeConn G₀ q₂.1 q₂.2 := by omega
    by_cases hu1B : u₁ ∈ B <;> by_cases hv1B : v₁ ∈ B <;>
      by_cases hu2A : u₂ ∈ A <;> by_cases hv2A : v₂ ∈ A
    · -- (1c) u1, v1 ∈ B; (2c) u2, v2 ∈ A: A\B sep q2, B\A sep q1
      exact Or.inr (htight_pair (A \ B) (B \ A) q₂ q₁ hq₂ hq₁
        (hsep_q2 _ (Or.inr ⟨Finset.mem_sdiff.mpr ⟨hv2A, hv2B⟩,
          fun h ↦ (Finset.mem_sdiff.mp h).2 hu2B⟩))
        (hsep_q1 _ (Or.inr ⟨Finset.mem_sdiff.mpr ⟨hv1B, hv1A⟩,
          fun h ↦ (Finset.mem_sdiff.mp h).2 hu1A⟩)) (by omega))
    · -- (1c) u1, v1 ∈ B; (2a) u2 ∈ A, v2 ∉ A: A∩B sep q1, A∪B sep q2
      exact Or.inl (htight_pair (A ∩ B) (A ∪ B) q₁ q₂ hq₁ hq₂
        (hsep_q1 _ (Or.inl ⟨Finset.mem_inter.mpr ⟨hu1A, hu1B⟩,
          fun h ↦ hv1A (Finset.mem_inter.mp h).1⟩))
        (hsep_q2 _ (Or.inl ⟨Finset.mem_union_left B hu2A,
          fun h ↦ (Finset.mem_union.mp h).elim hv2A hv2B⟩)) hsum_iu)
    · -- (1c) u1, v1 ∈ B; (2b) u2 ∉ A, v2 ∈ A: A\B sep q2, B\A sep q1
      exact Or.inr (htight_pair (A \ B) (B \ A) q₂ q₁ hq₂ hq₁
        (hsep_q2 _ (Or.inr ⟨Finset.mem_sdiff.mpr ⟨hv2A, hv2B⟩,
          fun h ↦ (Finset.mem_sdiff.mp h).2 hu2B⟩))
        (hsep_q1 _ (Or.inr ⟨Finset.mem_sdiff.mpr ⟨hv1B, hv1A⟩,
          fun h ↦ (Finset.mem_sdiff.mp h).2 hu1A⟩)) (by omega))
    · -- (1c) u1, v1 ∈ B; (2d) u2, v2 ∉ A: A∩B sep q1, A∪B sep q2
      exact Or.inl (htight_pair (A ∩ B) (A ∪ B) q₁ q₂ hq₁ hq₂
        (hsep_q1 _ (Or.inl ⟨Finset.mem_inter.mpr ⟨hu1A, hu1B⟩,
          fun h ↦ hv1A (Finset.mem_inter.mp h).1⟩))
        (hsep_q2 _ (Or.inl ⟨Finset.mem_union_right A hu2B,
          fun h ↦ (Finset.mem_union.mp h).elim hv2A hv2B⟩)) hsum_iu)
    · -- (1a) u1 ∈ B, v1 ∉ B; (2c) u2, v2 ∈ A: A∩B sep q2, A∪B sep q1
      exact Or.inl (htight_pair (A ∩ B) (A ∪ B) q₂ q₁ hq₂ hq₁
        (hsep_q2 _ (Or.inl ⟨Finset.mem_inter.mpr ⟨hu2A, hu2B⟩,
          fun h ↦ hv2B (Finset.mem_inter.mp h).2⟩))
        (hsep_q1 _ (Or.inl ⟨Finset.mem_union_left B hu1A,
          fun h ↦ (Finset.mem_union.mp h).elim hv1A hv1B⟩)) (by omega))
    · -- (1a) u1 ∈ B, v1 ∉ B; (2a) u2 ∈ A, v2 ∉ A: A∩B sep q1, A∪B sep q2
      exact Or.inl (htight_pair (A ∩ B) (A ∪ B) q₁ q₂ hq₁ hq₂
        (hsep_q1 _ (Or.inl ⟨Finset.mem_inter.mpr ⟨hu1A, hu1B⟩,
          fun h ↦ hv1A (Finset.mem_inter.mp h).1⟩))
        (hsep_q2 _ (Or.inl ⟨Finset.mem_union_left B hu2A,
          fun h ↦ (Finset.mem_union.mp h).elim hv2A hv2B⟩)) hsum_iu)
    · -- (1a) u1 ∈ B, v1 ∉ B; (2b) u2 ∉ A, v2 ∈ A: λ(q1) = λ(q2) and all four are tight!
      have hs1 : sep (A ∩ B) q₁ := hsep_q1 _ (Or.inl ⟨Finset.mem_inter.mpr ⟨hu1A, hu1B⟩,
        fun h ↦ hv1A (Finset.mem_inter.mp h).1⟩)
      have hs2 : sep (A ∪ B) q₁ := hsep_q1 _ (Or.inl ⟨Finset.mem_union_left B hu1A,
        fun h ↦ (Finset.mem_union.mp h).elim hv1A hv1B⟩)
      have hs3 : sep (A \ B) q₂ := hsep_q2 _ (Or.inr ⟨Finset.mem_sdiff.mpr ⟨hv2A, hv2B⟩,
        fun h ↦ (Finset.mem_sdiff.mp h).2 hu2B⟩)
      have hs4 : sep (B \ A) q₂ := hsep_q2 _ (Or.inl ⟨Finset.mem_sdiff.mpr ⟨hu2B, hu2A⟩,
        fun h ↦ (Finset.mem_sdiff.mp h).2 hv2A⟩)
      have hge1 := edgeConn_le_cutDegree G₀ hs1
      have hge2 := edgeConn_le_cutDegree G₀ hs2
      have hge3 := edgeConn_le_cutDegree G₀ hs3
      have hge4 := edgeConn_le_cutDegree G₀ hs4
      exact Or.inl ⟨mem_snaFamily.mpr ⟨q₁, hq₁, hs1, by omega⟩,
        mem_snaFamily.mpr ⟨q₁, hq₁, hs2, by omega⟩⟩
    · -- (1a) u1 ∈ B, v1 ∉ B; (2d) u2, v2 ∉ A: A∩B sep q1, A∪B sep q2
      exact Or.inl (htight_pair (A ∩ B) (A ∪ B) q₁ q₂ hq₁ hq₂
        (hsep_q1 _ (Or.inl ⟨Finset.mem_inter.mpr ⟨hu1A, hu1B⟩,
          fun h ↦ hv1A (Finset.mem_inter.mp h).1⟩))
        (hsep_q2 _ (Or.inl ⟨Finset.mem_union_right A hu2B,
          fun h ↦ (Finset.mem_union.mp h).elim hv2A hv2B⟩)) hsum_iu)
    · -- (1b) u1 ∉ B, v1 ∈ B; (2c) u2, v2 ∈ A: A\B sep q2, B\A sep q1
      exact Or.inr (htight_pair (A \ B) (B \ A) q₂ q₁ hq₂ hq₁
        (hsep_q2 _ (Or.inr ⟨Finset.mem_sdiff.mpr ⟨hv2A, hv2B⟩,
          fun h ↦ (Finset.mem_sdiff.mp h).2 hu2B⟩))
        (hsep_q1 _ (Or.inr ⟨Finset.mem_sdiff.mpr ⟨hv1B, hv1A⟩,
          fun h ↦ (Finset.mem_sdiff.mp h).2 hu1A⟩)) (by omega))
    · -- (1b) u1 ∉ B, v1 ∈ B; (2a) u2 ∈ A, v2 ∉ A: λ(q1) = λ(q2) and all four are tight!
      have hs1 : sep (A ∩ B) q₂ := hsep_q2 _ (Or.inl ⟨Finset.mem_inter.mpr ⟨hu2A, hu2B⟩,
        fun h ↦ hv2B (Finset.mem_inter.mp h).2⟩)
      have hs2 : sep (A ∪ B) q₂ := hsep_q2 _ (Or.inl ⟨Finset.mem_union_left B hu2A,
        fun h ↦ (Finset.mem_union.mp h).elim hv2A hv2B⟩)
      have hs3 : sep (A \ B) q₁ := hsep_q1 _ (Or.inl ⟨Finset.mem_sdiff.mpr ⟨hu1A, hu1B⟩,
        fun h ↦ (Finset.mem_sdiff.mp h).2 hv1B⟩)
      have hs4 : sep (B \ A) q₁ := hsep_q1 _ (Or.inr ⟨Finset.mem_sdiff.mpr ⟨hv1B, hv1A⟩,
        fun h ↦ (Finset.mem_sdiff.mp h).2 hu1A⟩)
      have hge1 := edgeConn_le_cutDegree G₀ hs1
      have hge2 := edgeConn_le_cutDegree G₀ hs2
      have hge3 := edgeConn_le_cutDegree G₀ hs3
      have hge4 := edgeConn_le_cutDegree G₀ hs4
      exact Or.inl ⟨mem_snaFamily.mpr ⟨q₂, hq₂, hs1, by omega⟩,
        mem_snaFamily.mpr ⟨q₂, hq₂, hs2, by omega⟩⟩
    · -- (1b) u1 ∉ B, v1 ∈ B; (2b) u2 ∉ A, v2 ∈ A: A\B sep q1, B\A sep q2
      exact Or.inr (htight_pair (A \ B) (B \ A) q₁ q₂ hq₁ hq₂
        (hsep_q1 _ (Or.inl ⟨Finset.mem_sdiff.mpr ⟨hu1A, hu1B⟩,
          fun h ↦ (Finset.mem_sdiff.mp h).2 hv1B⟩))
        (hsep_q2 _ (Or.inl ⟨Finset.mem_sdiff.mpr ⟨hu2B, hu2A⟩,
          fun h ↦ (Finset.mem_sdiff.mp h).2 hv2A⟩)) hsum_sd)
    · -- (1b) u1 ∉ B, v1 ∈ B; (2d) u2, v2 ∉ A: A\B sep q1, B\A sep q2
      exact Or.inr (htight_pair (A \ B) (B \ A) q₁ q₂ hq₁ hq₂
        (hsep_q1 _ (Or.inl ⟨Finset.mem_sdiff.mpr ⟨hu1A, hu1B⟩,
          fun h ↦ (Finset.mem_sdiff.mp h).2 hv1B⟩))
        (hsep_q2 _ (Or.inl ⟨Finset.mem_sdiff.mpr ⟨hu2B, hu2A⟩,
          fun h ↦ hv2B (Finset.mem_sdiff.mp h).1⟩)) hsum_sd)
    · -- (1d) u1, v1 ∉ B; (2c) u2, v2 ∈ A: A∩B sep q2, A∪B sep q1
      exact Or.inl (htight_pair (A ∩ B) (A ∪ B) q₂ q₁ hq₂ hq₁
        (hsep_q2 _ (Or.inl ⟨Finset.mem_inter.mpr ⟨hu2A, hu2B⟩,
          fun h ↦ hv2B (Finset.mem_inter.mp h).2⟩))
        (hsep_q1 _ (Or.inl ⟨Finset.mem_union_left B hu1A,
          fun h ↦ (Finset.mem_union.mp h).elim hv1A hv1B⟩)) (by omega))
    · -- (1d) u1, v1 ∉ B; (2a) u2 ∈ A, v2 ∉ A: A∩B sep q2, A∪B sep q1
      exact Or.inl (htight_pair (A ∩ B) (A ∪ B) q₂ q₁ hq₂ hq₁
        (hsep_q2 _ (Or.inl ⟨Finset.mem_inter.mpr ⟨hu2A, hu2B⟩,
          fun h ↦ hv2B (Finset.mem_inter.mp h).2⟩))
        (hsep_q1 _ (Or.inl ⟨Finset.mem_union_left B hu1A,
          fun h ↦ (Finset.mem_union.mp h).elim hv1A hv1B⟩)) (by omega))
    · -- (1d) u1, v1 ∉ B; (2b) u2 ∉ A, v2 ∈ A: A\B sep q1, B\A sep q2
      exact Or.inr (htight_pair (A \ B) (B \ A) q₁ q₂ hq₁ hq₂
        (hsep_q1 _ (Or.inl ⟨Finset.mem_sdiff.mpr ⟨hu1A, hu1B⟩,
          fun h ↦ hv1A (Finset.mem_sdiff.mp h).1⟩))
        (hsep_q2 _ (Or.inl ⟨Finset.mem_sdiff.mpr ⟨hu2B, hu2A⟩,
          fun h ↦ (Finset.mem_sdiff.mp h).2 hv2A⟩)) hsum_sd)
    · -- (1d) u1, v1 ∉ B; (2d) u2, v2 ∉ A: A\B sep q1, B\A sep q2
      exact Or.inr (htight_pair (A \ B) (B \ A) q₁ q₂ hq₁ hq₂
        (hsep_q1 _ (Or.inl ⟨Finset.mem_sdiff.mpr ⟨hu1A, hu1B⟩,
          fun h ↦ hv1A (Finset.mem_sdiff.mp h).1⟩))
        (hsep_q2 _ (Or.inl ⟨Finset.mem_sdiff.mpr ⟨hu2B, hu2A⟩,
          fun h ↦ hv2B (Finset.mem_sdiff.mp h).1⟩)) hsum_sd)
  rcases h1 with ⟨hu1, hv1⟩ | ⟨hv1, hu1⟩ <;> rcases h2 with ⟨hu2, hv2⟩ | ⟨hv2, hu2⟩
  · exact hcase p₁.1 p₁.2 p₂.1 p₂.2 p₁ p₂ hp₁D hp₂D ⟨Or.inl rfl, hne₁⟩ ⟨Or.inl rfl, hne₂⟩
      hu1 hv1 hu2 hv2 hdegA hdegB
  · exact hcase p₁.1 p₁.2 p₂.2 p₂.1 p₁ p₂ hp₁D hp₂D ⟨Or.inl rfl, hne₁⟩ ⟨Or.inr rfl, hne₂.symm⟩
      hu1 hv1 hv2 hu2 hdegA hdegB
  · exact hcase p₁.2 p₁.1 p₂.1 p₂.2 p₁ p₂ hp₁D hp₂D ⟨Or.inr rfl, hne₁.symm⟩ ⟨Or.inl rfl, hne₂⟩
      hv1 hu1 hu2 hv2 hdegA hdegB
  · exact hcase p₁.2 p₁.1 p₂.2 p₂.1 p₁ p₂ hp₁D hp₂D ⟨Or.inr rfl, hne₁.symm⟩
      ⟨Or.inr rfl, hne₂.symm⟩ hv1 hu1 hv2 hu2 hdegA hdegB

/-- A subgraph `H` edge-disjoint from `G₀` covers `snaFamily G₀ D` if and only if
`λ_{G₀ ∪ H}(u, v) ≥ λ_{G₀}(u, v) + 1` for every demand pair `(u, v) ∈ D`
(`arXiv:2307.08270`, Section 2). -/
theorem isCover_snaFamily_iff [Fintype V] [DecidableEq V]
    (G₀ H : SimpleGraph V) [DecidableRel G₀.Adj] [DecidableRel H.Adj]
    (hdisj : Disjoint G₀ H) {D : Finset (V × V)} (hD : ∀ p ∈ D, p.1 ≠ p.2) :
    IsCover H.edgeFinset (snaFamily G₀ D) ↔
      ∀ p ∈ D, edgeConn G₀ p.1 p.2 + 1 ≤ edgeConn (G₀ ⊔ H) p.1 p.2 := by
  let _instSup : DecidableRel (G₀ ⊔ H).Adj :=
    fun u v ↦ inferInstanceAs (Decidable (G₀.Adj u v ∨ H.Adj u v))
  have hedge_union : ∀ {inst : Fintype (G₀ ⊔ H).edgeSet},
      @SimpleGraph.edgeFinset V (G₀ ⊔ H) inst = G₀.edgeFinset ∪ H.edgeFinset := by
    intro inst
    ext e
    induction e using Sym2.ind with
    | _ u v => simp [SimpleGraph.mem_edgeFinset]
  have hedge_disj : Disjoint G₀.edgeFinset H.edgeFinset := by
    refine Finset.disjoint_left.mpr fun e he₀ heH ↦ ?_
    induction e using Sym2.ind with
    | _ u v =>
      have h0 : G₀.Adj u v := SimpleGraph.mem_edgeFinset.mp he₀
      have h1 : H.Adj u v := SimpleGraph.mem_edgeFinset.mp heH
      have hinf : (G₀ ⊓ H).Adj u v := ⟨h0, h1⟩
      rw [hdisj.eq_bot] at hinf
      exact hinf
  have hdeg_add : ∀ {inst : Fintype (G₀ ⊔ H).edgeSet} (S : Finset V),
      cutDegree (@SimpleGraph.edgeFinset V (G₀ ⊔ H) inst) S =
        cutDegree G₀.edgeFinset S + cutDegree H.edgeFinset S := by
    intro inst S
    rw [@hedge_union inst, cutDegree_union_of_disjoint hedge_disj]
  rw [isCover_iff]
  constructor
  · intro hcov p hpD
    rw [le_edgeConn_iff_forall_cutDegree (G₀ ⊔ H) (hD p hpD)]
    intro S hu hv
    rw [hdeg_add S]
    have hsep : (S ∩ {p.1, p.2}).card = 1 :=
      (card_inter_pair_eq_one_iff (hD p hpD)).mpr (Or.inl ⟨hu, hv⟩)
    have hle := edgeConn_le_cutDegree G₀ hsep
    by_cases heq : cutDegree G₀.edgeFinset S = edgeConn G₀ p.1 p.2
    · have h1 := hcov S (mem_snaFamily.mpr ⟨p, hpD, hsep, heq⟩)
      omega
    · omega
  · intro haug S hS
    obtain ⟨p, hpD, hsep, hdeg⟩ := mem_snaFamily.mp hS
    have h1 := (le_edgeConn_iff_forall_cutDegree (G₀ ⊔ H) (hD p hpD) _).mp (haug p hpD)
    rcases (card_inter_pair_eq_one_iff (hD p hpD)).mp hsep with ⟨hu, hv⟩ | ⟨hv, hu⟩
    · have hle := h1 S hu hv
      rw [hdeg_add S, hdeg] at hle
      omega
    · have hle := h1 Sᶜ (Finset.mem_compl.mpr hu) (by simp [hv])
      rw [hdeg_add Sᶜ, cutDegree_compl, cutDegree_compl, hdeg] at hle
      omega

end ProblemFamilies

section ObservationsAndTable2

variable {V : Type*}

/-- **Observation (C.1)** (`arXiv:2307.08270`, Section 2): Shortest `st`-Path is a special case
of Steiner Forest with `parts = {{s, t}}`. -/
theorem shortestPathFamily_eq_steinerForest [Fintype V] [DecidableEq V] {s t : V} (hst : s ≠ t) :
    shortestPathFamily s t = steinerForestFamily {{s, t}} := by
  ext S
  simp only [shortestPathFamily, steinerForestFamily, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_singleton, exists_eq_left]
  rw [card_inter_pair_eq_one_iff hst]
  constructor
  · rintro (⟨hs, ht⟩ | ⟨ht, hs⟩)
    · refine ⟨⟨s, Finset.mem_inter.mpr ⟨hs, by simp⟩⟩, fun h ↦ ht (Finset.mem_inter.mp
        (h.symm ▸ (by simp : t ∈ ({s, t} : Finset V)))).1⟩
    · refine ⟨⟨t, Finset.mem_inter.mpr ⟨ht, by simp⟩⟩, fun h ↦ hs (Finset.mem_inter.mp
        (h.symm ▸ (by simp : s ∈ ({s, t} : Finset V)))).1⟩
  · rintro ⟨⟨x, hx⟩, hne⟩
    obtain ⟨hxS, hxst⟩ := Finset.mem_inter.mp hx
    rcases Finset.mem_insert.mp hxst with rfl | hxt
    · left
      refine ⟨hxS, fun htS ↦ hne ?_⟩
      ext y; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨And.right, fun hy ↦ ⟨hy.elim (fun h ↦ h ▸ hxS) (fun h ↦ h ▸ htS), hy⟩⟩
    · rw [Finset.mem_singleton] at hxt; subst hxt
      right
      refine ⟨hxS, fun hsS ↦ hne ?_⟩
      ext y; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨And.right, fun hy ↦ ⟨hy.elim (fun h ↦ h ▸ hsS) (fun h ↦ h ▸ hxS), hy⟩⟩

/-- **Observation (C.2)** (`arXiv:2307.08270`, Section 2): Shortest `st`-Path is a special case
of `T`-Join with `T = {s, t}`. -/
theorem shortestPathFamily_eq_tJoin [Fintype V] [DecidableEq V] {s t : V} (hst : s ≠ t) :
    shortestPathFamily s t = tJoinFamily {s, t} := by
  ext S
  simp only [shortestPathFamily, tJoinFamily, Finset.mem_filter, Finset.mem_univ, true_and]
  have hle : (S ∩ {s, t}).card ≤ 2 := by
    calc (S ∩ {s, t}).card
        ≤ ({s, t} : Finset V).card := Finset.card_le_card Finset.inter_subset_right
      _ = 2 := Finset.card_pair hst
  constructor
  · intro h; rw [h]; exact ⟨0, rfl⟩
  · rintro ⟨k, hk⟩; omega

/-- **Observation (C.3)** (`arXiv:2307.08270`, Section 2): Shortest `st`-Path is a special case
of `G-P2P` with `b(s) = 1`, `b(t) = -1`, and `b(v) = 0` otherwise. -/
theorem shortestPathFamily_eq_generalizedP2P [Fintype V] [DecidableEq V] {s t : V} (hst : s ≠ t) :
    let b : V → ℤ := fun v ↦ if v = s then 1 else if v = t then -1 else 0
    (∑ v : V, b v = 0) ∧ shortestPathFamily s t = generalizedP2PFamily b := by
  intro b
  have hb_sum : ∑ v : V, b v = 0 := by
    have hsplit : ∑ v : V, b v = ∑ v ∈ ({s, t} : Finset V), b v := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun v _ hvnot ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hvnot
      simp [b, hvnot.1, hvnot.2]
    rw [hsplit, Finset.sum_pair hst]
    simp [b, hst.symm]
  refine ⟨hb_sum, ?_⟩
  ext S
  simp only [shortestPathFamily, generalizedP2PFamily, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [card_inter_pair_eq_one_iff hst]
  have hsumS : ∑ v ∈ S, b v = (if s ∈ S then (1 : ℤ) else 0) + (if t ∈ S then -1 else 0) := by
    have h1 : ∑ v ∈ S, b v = ∑ v ∈ S ∩ {s, t}, b v := by
      symm
      refine Finset.sum_subset Finset.inter_subset_left fun v hvS hvnot ↦ ?_
      have hvnot' : v ≠ s ∧ v ≠ t :=
        ⟨fun h ↦ hvnot (Finset.mem_inter.mpr ⟨hvS, by simp [h]⟩),
         fun h ↦ hvnot (Finset.mem_inter.mpr ⟨hvS, by simp [h]⟩)⟩
      simp [b, hvnot'.1, hvnot'.2]
    rw [h1]
    by_cases hs : s ∈ S <;> by_cases ht : t ∈ S
    · have : S ∩ {s, t} = {s, t} := Finset.inter_eq_right.mpr fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hs
        · rw [Finset.mem_singleton.mp hx']; exact ht
      rw [this, Finset.sum_pair hst]; simp [b, hs, ht, hst.symm]
    · have : S ∩ {s, t} = {s} := by
        ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨hx, h⟩ ↦ h.elim id (fun hxt ↦ absurd (hxt ▸ hx) ht),
          fun h ↦ by subst h; exact ⟨hs, Or.inl rfl⟩⟩
      rw [this, Finset.sum_singleton]; simp [b, hs, ht]
    · have : S ∩ {s, t} = {t} := by
        ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨hx, h⟩ ↦ h.elim (fun hxs ↦ absurd (hxs ▸ hx) hs) id,
          fun h ↦ by subst h; exact ⟨ht, Or.inr rfl⟩⟩
      rw [this, Finset.sum_singleton]; simp [b, hs, ht, hst.symm]
    · have : S ∩ {s, t} = ∅ := by
        ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
          Finset.notMem_empty, iff_false, not_and]
        intro hx h
        rcases h with rfl | rfl
        · exact hs hx
        · exact ht hx
      rw [this, Finset.sum_empty]; simp [hs, ht]
  rw [hsumS]
  by_cases hs : s ∈ S <;> by_cases ht : t ∈ S <;> simp [hs, ht]

/-- **Observation (C.4)** (`arXiv:2307.08270`, Section 2): Shortest `st`-Path is a special case
of `(T, k)-CF` with `T = {s, t}` and `k = 2`. -/
theorem shortestPathFamily_eq_tkConstrainedForest [Fintype V] [DecidableEq V] (s t : V) :
    shortestPathFamily s t = tkConstrainedForestFamily {s, t} 2 := by
  ext S
  simp only [shortestPathFamily, tkConstrainedForestFamily, Finset.mem_filter, Finset.mem_univ,
    true_and]
  omega

/-- **Observation (C.5)** (`arXiv:2307.08270`, Section 2): Shortest `st`-Path is a special case
of `SNA` with `G₀ = ⊥` (empty edge set) and `D = {(s, t)}`. -/
theorem shortestPathFamily_eq_sna [Fintype V] [DecidableEq V] {s t : V} (hst : s ≠ t) :
    shortestPathFamily s t = snaFamily (⊥ : SimpleGraph V) {(s, t)} := by
  have hbot : ∀ {inst : Fintype (⊥ : SimpleGraph V).edgeSet},
      @SimpleGraph.edgeFinset V (⊥ : SimpleGraph V) inst = ∅ := by
    intro inst
    ext e
    induction e using Sym2.ind with
    | _ u v => simp
  have hconn0 : edgeConn (⊥ : SimpleGraph V) s t = 0 := by
    by_contra hne
    have h1 : 1 ≤ edgeConn (⊥ : SimpleGraph V) s t := Nat.one_le_iff_ne_zero.mpr hne
    have hcut := (le_edgeConn_iff_forall_cutDegree (⊥ : SimpleGraph V) hst 1).mp h1 {s}
      (Finset.mem_singleton_self s) (fun h ↦ hst (Finset.mem_singleton.mp h).symm)
    rw [hbot, cutDegree_empty_left] at hcut
    omega
  ext S
  rw [mem_snaFamily]
  simp only [shortestPathFamily, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton, exists_eq_left, hconn0, hbot, cutDegree_empty_left, and_true]

/-- **Observation (D)** (`arXiv:2307.08270`, Section 2): combining Shortest `st`-Path with `3-CF`
(and hence with `(T, 3)-CF`) gives a semi-uncrossable family that is not uncrossable. -/
theorem observation_D :
    IsSemiUncrossable
      (kConstrainedForestFamily (V := Fin 8) 3 ∪ shortestPathFamily (V := Fin 8) 0 1) ∧
    ¬ IsUncrossable
      (kConstrainedForestFamily (V := Fin 8) 3 ∪ shortestPathFamily (V := Fin 8) 0 1) := by
  have h := example2_fin8
  have h1 : kConstrainedForestFamily (V := Fin 8) 3 =
      Finset.univ.filter fun S : Finset (Fin 8) ↦ 1 ≤ S.card ∧ S.card ≤ 2 := by
    ext S; simp only [kConstrainedForestFamily, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [h1]
  exact ⟨h.2.2.1, h.2.2.2⟩

/-- **Observation (E)** (`arXiv:2307.08270`, Section 2): on `V = {0, 1, 2, 3}` (`{x, y, s, t}`),
with `G₀` having edge set `{01, 23}` (`{xy, st}`) and `D = {(0, 2)}`, the `SNA` family equals
`{{0, 1}, {2, 3}}`, so `SP ∪ SNA` is not semi-uncrossable. -/
theorem observation_E :
    let G₀ : SimpleGraph (Fin 4) := SimpleGraph.fromEdgeSet {s(0, 1), s(2, 3)}
    ∀ [DecidableRel G₀.Adj],
      snaFamily G₀ {(0, 2)} = ({{0, 1}, {2, 3}} : Finset (Finset (Fin 4))) ∧
        ¬ IsSemiUncrossable (shortestPathFamily (V := Fin 4) 2 3 ∪ snaFamily G₀ {(0, 2)}) := by
  intro G₀ _
  have hG₀_edges : ∀ {inst : Fintype G₀.edgeSet},
      @SimpleGraph.edgeFinset (Fin 4) G₀ inst = {s(0, 1), s(2, 3)} := by
    intro inst
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, G₀,
        SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · exact And.left
      · intro h
        refine ⟨h, ?_⟩
        rcases h with h1 | h2
        · rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
        · rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hconn0 : edgeConn G₀ 0 2 = 0 := by
    by_contra hne
    have h1 : 1 ≤ edgeConn G₀ 0 2 := Nat.one_le_iff_ne_zero.mpr hne
    have hcut := (le_edgeConn_iff_forall_cutDegree G₀ (by decide) 1).mp h1 {0, 1}
      (by decide) (by decide)
    rw [hG₀_edges] at hcut
    have h0 : cutDegree ({s(0, 1), s(2, 3)} : Finset (Sym2 (Fin 4))) {0, 1} = 0 := by decide
    omega
  have hsna_eq : snaFamily G₀ {(0, 2)} = ({{0, 1}, {2, 3}} : Finset (Finset (Fin 4))) := by
    ext S
    rw [mem_snaFamily]
    simp only [Finset.mem_singleton, exists_eq_left, hconn0]
    rw [hG₀_edges]
    revert S
    decide
  refine ⟨hsna_eq, ?_⟩
  rw [hsna_eq]
  exact example4_fin4.2.2.2

/-- **Table 2 negative entry `((T, k)-CF, (T, k)-CF)`** (`arXiv:2307.08270`, Table 2):
the union of two `(T, k)-CF` families need not be semi-uncrossable, witnessed on `Fin 5` with
`T₁ = {0, 3, 4}`, `T₂ = {0, 1, 2}`, and `k₁ = k₂ = 2`. -/
theorem tkCF_union_tkCF_not_semiUncrossable :
    ¬ IsSemiUncrossable
      (tkConstrainedForestFamily (V := Fin 5) {0, 3, 4} 2 ∪
        tkConstrainedForestFamily (V := Fin 5) {0, 1, 2} 2) := by
  decide

/-- **Table 2 first 3 columns (`+^*`)** (`arXiv:2307.08270`, Table 2): the union of any two
proper families (in particular any pair among `SF`, `T-Join`, `G-P2P`, and `SP`) is uncrossable. -/
theorem table2_proper_union_isUncrossable [Fintype V] [DecidableEq V] {𝒜 ℬ : Finset (Finset V)}
    (hA : IsProper 𝒜) (hB : IsProper ℬ) : IsUncrossable (𝒜 ∪ ℬ) :=
  isUncrossable_union_of_proper hA hB

/-- **Table 2 entry `(k-CF, k-CF)` (`+^*`)** (`arXiv:2307.08270`, Table 2 & Observation (B)):
the union of two `k-CF` families is monotone and hence uncrossable. -/
theorem kCF_union_kCF_isUncrossable [Fintype V] [DecidableEq V] (k₁ k₂ : ℕ) :
    IsUncrossable
      (kConstrainedForestFamily (V := V) k₁ ∪ kConstrainedForestFamily (V := V) k₂) :=
  isUncrossable_union_of_monotone
    (isMonotone_kConstrainedForestFamily k₁) (isMonotone_kConstrainedForestFamily k₂)

/-- **Table 2 positive entries `(k-CF, ℬ)`** (`arXiv:2307.08270`, Table 2): combining `k-CF` with
any semi-uncrossable family (including `SF`, `T-Join`, `G-P2P`, `SP`, `(T, k)-CF`, and `SNA`)
yields a semi-uncrossable family. -/
theorem kCF_union_semiUncrossable [Fintype V] [DecidableEq V] (k : ℕ) {ℬ : Finset (Finset V)}
    (hB : IsSemiUncrossable ℬ) :
    IsSemiUncrossable (kConstrainedForestFamily (V := V) k ∪ ℬ) :=
  isSemiUncrossable_union_of_monotone
    (isMonotone_kConstrainedForestFamily k).isUncrossable.isSemiUncrossable
    hB (isMonotone_kConstrainedForestFamily k)

/-- **Table 2 positive entries `(SF, (T, k)-CF)`** (`arXiv:2307.08270`, Table 2). -/
theorem steinerForest_union_tkCF_isSemiUncrossable [Fintype V] [DecidableEq V]
    (parts : Finset (Finset V)) (T : Finset V) (k : ℕ) :
    IsSemiUncrossable (steinerForestFamily parts ∪ tkConstrainedForestFamily T k) :=
  isSemiUncrossable_union_of_proper_disjointness
    (isProper_steinerForestFamily parts).isUncrossable.isSemiUncrossable
    (isUncrossable_tkConstrainedForestFamily T k).isSemiUncrossable
    (isProper_steinerForestFamily parts)
    (isDisjointnessCompliable_tkConstrainedForestFamily T k)

/-- Table 2 positive entry `(T-Join, (T, k)-CF)` (`arXiv:2307.08270`, Table 2). -/
theorem tJoin_union_tkCF_isSemiUncrossable [Fintype V] [DecidableEq V]
    {T₁ : Finset V} (hT₁ : Even T₁.card) (T₂ : Finset V) (k : ℕ) :
    IsSemiUncrossable (tJoinFamily T₁ ∪ tkConstrainedForestFamily T₂ k) :=
  isSemiUncrossable_union_of_proper_disjointness
    (isProper_tJoinFamily hT₁).isUncrossable.isSemiUncrossable
    (isUncrossable_tkConstrainedForestFamily T₂ k).isSemiUncrossable
    (isProper_tJoinFamily hT₁)
    (isDisjointnessCompliable_tkConstrainedForestFamily T₂ k)

/-- Table 2 positive entry `(G-P2P, (T, k)-CF)` (`arXiv:2307.08270`, Table 2). -/
theorem generalizedP2P_union_tkCF_isSemiUncrossable [Fintype V] [DecidableEq V]
    {b : V → ℤ} (hb : ∑ v : V, b v = 0) (T : Finset V) (k : ℕ) :
    IsSemiUncrossable (generalizedP2PFamily b ∪ tkConstrainedForestFamily T k) :=
  isSemiUncrossable_union_of_proper_disjointness
    (isProper_generalizedP2PFamily hb).isUncrossable.isSemiUncrossable
    (isUncrossable_tkConstrainedForestFamily T k).isSemiUncrossable
    (isProper_generalizedP2PFamily hb)
    (isDisjointnessCompliable_tkConstrainedForestFamily T k)

/-- Table 2 positive entry `(SP, (T, k)-CF)` (`arXiv:2307.08270`, Table 2). -/
theorem shortestPath_union_tkCF_isSemiUncrossable [Fintype V] [DecidableEq V]
    {s t : V} (hst : s ≠ t) (T : Finset V) (k : ℕ) :
    IsSemiUncrossable (shortestPathFamily s t ∪ tkConstrainedForestFamily T k) :=
  isSemiUncrossable_union_of_proper_disjointness
    (isProper_shortestPathFamily hst).isUncrossable.isSemiUncrossable
    (isUncrossable_tkConstrainedForestFamily T k).isSemiUncrossable
    (isProper_shortestPathFamily hst)
    (isDisjointnessCompliable_tkConstrainedForestFamily T k)

/-- Table 2 positive entry `(k-CF, SNA)` (`arXiv:2307.08270`, Table 2). -/
theorem kCF_union_sna_isSemiUncrossable [Fintype V] [DecidableEq V]
    (k : ℕ) (G₀ : SimpleGraph V) [DecidableRel G₀.Adj]
    {D : Finset (V × V)} (hD : ∀ p ∈ D, p.1 ≠ p.2) :
    IsSemiUncrossable (kConstrainedForestFamily k ∪ snaFamily G₀ D) :=
  kCF_union_semiUncrossable k (isUncrossable_snaFamily G₀ hD).isSemiUncrossable

/-- Table 2 positive entry `(k-CF, (T, k)-CF)` (`arXiv:2307.08270`, Table 2). -/
theorem kCF_union_tkCF_isSemiUncrossable [Fintype V] [DecidableEq V]
    (k₁ : ℕ) (T : Finset V) (k₂ : ℕ) :
    IsSemiUncrossable (kConstrainedForestFamily k₁ ∪ tkConstrainedForestFamily T k₂) :=
  kCF_union_semiUncrossable k₁ (isUncrossable_tkConstrainedForestFamily T k₂).isSemiUncrossable

/-- **Table 2 sharpness for all `+` entries** (`arXiv:2307.08270`, Section 2, Observations (C)
and (D)): combining `3-CF` (or `(Finset.univ, 3)-CF`) with `SF`, `T-Join`, `G-P2P`, `(T, k)-CF`,
or `SNA` yields a semi-uncrossable family that is not uncrossable in general. -/
theorem table2_plus_sharpness_not_uncrossable :
    let b : Fin 8 → ℤ := fun v ↦ if v = 0 then 1 else if v = 1 then -1 else 0
    ¬ IsUncrossable (kConstrainedForestFamily (V := Fin 8) 3 ∪ steinerForestFamily {{0, 1}}) ∧
    ¬ IsUncrossable (kConstrainedForestFamily (V := Fin 8) 3 ∪ tJoinFamily {0, 1}) ∧
    ¬ IsUncrossable (kConstrainedForestFamily (V := Fin 8) 3 ∪ generalizedP2PFamily b) ∧
    ¬ IsUncrossable
        (kConstrainedForestFamily (V := Fin 8) 3 ∪ tkConstrainedForestFamily {0, 1} 2) ∧
    ¬ IsUncrossable
        (kConstrainedForestFamily (V := Fin 8) 3 ∪ snaFamily (⊥ : SimpleGraph (Fin 8)) {(0, 1)}) ∧
    ¬ IsUncrossable
        (tkConstrainedForestFamily (V := Fin 8) Finset.univ 3 ∪ steinerForestFamily {{0, 1}}) ∧
    ¬ IsUncrossable
        (tkConstrainedForestFamily (V := Fin 8) Finset.univ 3 ∪ tJoinFamily {0, 1}) ∧
    ¬ IsUncrossable
        (tkConstrainedForestFamily (V := Fin 8) Finset.univ 3 ∪ generalizedP2PFamily b) := by
  intro b
  have hD := observation_D.2
  have hne : (0 : Fin 8) ≠ 1 := by decide
  have hsf := shortestPathFamily_eq_steinerForest hne
  have htj := shortestPathFamily_eq_tJoin hne
  have hgp : shortestPathFamily (0 : Fin 8) 1 = generalizedP2PFamily b :=
    (shortestPathFamily_eq_generalizedP2P hne).2
  have htk := shortestPathFamily_eq_tkConstrainedForest (0 : Fin 8) 1
  have hsna := shortestPathFamily_eq_sna hne
  have hkcf := kConstrainedForestFamily_eq_tk (V := Fin 8) 3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [← hsf]
  · rwa [← htj]
  · rwa [← hgp]
  · rwa [← htk]
  · rwa [← hsna]
  · rwa [← hkcf, ← hsf]
  · rwa [← hkcf, ← htj]
  · rwa [← hkcf, ← hgp]

/-- **Table 2 negative entries in the `SNA` column** (`arXiv:2307.08270`, Section 2, Observations
(C) and (E)): combining `SNA` with any of `SF`, `T-Join`, `G-P2P`, `(T, k)-CF`, or `SNA` yields a
set family that is not semi-uncrossable in general. -/
theorem table2_sna_column_not_semiUncrossable :
    let G₀ : SimpleGraph (Fin 4) := SimpleGraph.fromEdgeSet {s(0, 1), s(2, 3)}
    let b : Fin 4 → ℤ := fun v ↦ if v = 2 then 1 else if v = 3 then -1 else 0
    ∀ [DecidableRel G₀.Adj],
      ¬ IsSemiUncrossable (steinerForestFamily {{2, 3}} ∪ snaFamily G₀ {(0, 2)}) ∧
      ¬ IsSemiUncrossable (tJoinFamily {2, 3} ∪ snaFamily G₀ {(0, 2)}) ∧
      ¬ IsSemiUncrossable (generalizedP2PFamily b ∪ snaFamily G₀ {(0, 2)}) ∧
      ¬ IsSemiUncrossable (tkConstrainedForestFamily {2, 3} 2 ∪ snaFamily G₀ {(0, 2)}) ∧
      ¬ IsSemiUncrossable
          (snaFamily (⊥ : SimpleGraph (Fin 4)) {(2, 3)} ∪ snaFamily G₀ {(0, 2)}) := by
  intro G₀ b _
  have hE := observation_E.2
  have hne : (2 : Fin 4) ≠ 3 := by decide
  have hsf := shortestPathFamily_eq_steinerForest hne
  have htj := shortestPathFamily_eq_tJoin hne
  have hgp : shortestPathFamily (2 : Fin 4) 3 = generalizedP2PFamily b :=
    (shortestPathFamily_eq_generalizedP2P hne).2
  have htk := shortestPathFamily_eq_tkConstrainedForest (2 : Fin 4) 3
  have hsna := shortestPathFamily_eq_sna hne
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rwa [← hsf]
  · rwa [← htj]
  · rwa [← hgp]
  · rwa [← htk]
  · rwa [← hsna]

/-- **Capstone Application Corollary** (`arXiv:2307.08270`, Abstract and Section 2):
Combining `Steiner Forest` (`parts`) with `(T, k)-Constrained Forest` admits a primal-dual
`2`-approximation algorithm finding a spanning subgraph `H ≤ G` such that every `P ∈ parts` lies in
one connected component of `H` and every connected component of `H` has `0` or at least `k`
terminals from `T`, with cost at most `2` times that of any feasible spanning subgraph `H' ≤ G`. -/
theorem steinerForest_union_tkCF_two_approx [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {c : Sym2 V → ℝ}
    (hc : ∀ e ∈ G.edgeFinset, 0 ≤ c e) (parts : Finset (Finset V)) (T : Finset V) (k : ℕ)
    (hG_sf : ∀ P ∈ parts, ∀ u ∈ P, ∀ v ∈ P, G.Reachable u v)
    (hG_tk : ∀ comp : G.ConnectedComponent,
      (componentFinset G comp ∩ T).card = 0 ∨ k ≤ (componentFinset G comp ∩ T).card) :
    ∃ H : SimpleGraph V, ∃ _ : DecidableRel H.Adj,
      H ≤ G ∧
      (∀ P ∈ parts, ∀ u ∈ P, ∀ v ∈ P, H.Reachable u v) ∧
      (∀ comp : H.ConnectedComponent,
        (componentFinset H comp ∩ T).card = 0 ∨ k ≤ (componentFinset H comp ∩ T).card) ∧
      ∀ (H' : SimpleGraph V) [DecidableRel H'.Adj], H' ≤ G →
        (∀ P ∈ parts, ∀ u ∈ P, ∀ v ∈ P, H'.Reachable u v) →
        (∀ comp : H'.ConnectedComponent,
          (componentFinset H' comp ∩ T).card = 0 ∨ k ≤ (componentFinset H' comp ∩ T).card) →
        coverCost H.edgeFinset c ≤ 2 * coverCost H'.edgeFinset c := by
  classical
  let ℱ := steinerForestFamily parts ∪ tkConstrainedForestFamily T k
  have hsemi : IsSemiUncrossable ℱ := steinerForest_union_tkCF_isSemiUncrossable parts T k
  have hcovG : IsCover G.edgeFinset ℱ := by
    rw [isCover_iff]
    intro S hS
    rcases Finset.mem_union.mp hS with h1 | h2
    · exact isCover_iff.mp ((isCover_steinerForestFamily_iff G parts).mpr hG_sf) S h1
    · exact isCover_iff.mp ((isCover_tkConstrainedForestFamily_iff G T k).mpr hG_tk) S h2
  have hmain := theorem_main G hsemi hcovG hc
  let I := (primalDualRun hcovG hc).cover
  have hIG : I ⊆ G.edgeFinset := hmain.1
  let H : SimpleGraph V := SimpleGraph.fromEdgeSet (I : Set (Sym2 V))
  have hH_edges : ∀ {inst : Fintype H.edgeSet}, @SimpleGraph.edgeFinset V H inst = I := by
    intro inst
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, H,
        SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, and_iff_left_iff_imp]
      intro heI
      exact G.ne_of_adj (SimpleGraph.mem_edgeFinset.mp (hIG heI))
  have hHG : H ≤ G := by
    intro u v huv
    have heI : s(u, v) ∈ I := hH_edges ▸ SimpleGraph.mem_edgeFinset.mpr huv
    exact SimpleGraph.mem_edgeFinset.mp (hIG heI)
  have hcovH : ∀ {inst : Fintype H.edgeSet},
      IsCover (@SimpleGraph.edgeFinset V H inst) ℱ := by
    intro inst
    rw [@hH_edges inst]
    exact hmain.2.1
  have hH_sf : ∀ P ∈ parts, ∀ u ∈ P, ∀ v ∈ P, H.Reachable u v :=
    (isCover_steinerForestFamily_iff H parts).mp (hcovH.anti_family Finset.subset_union_left)
  have hH_tk : ∀ comp : H.ConnectedComponent,
      (componentFinset H comp ∩ T).card = 0 ∨ k ≤ (componentFinset H comp ∩ T).card :=
    (isCover_tkConstrainedForestFamily_iff H T k).mp (hcovH.anti_family Finset.subset_union_right)
  refine ⟨H, inferInstance, hHG, hH_sf, hH_tk, ?_⟩
  intro H' _ hH'G hH'_sf hH'_tk
  have hH'sub : H'.edgeFinset ⊆ G.edgeFinset := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      exact SimpleGraph.mem_edgeFinset.mpr (hH'G (SimpleGraph.mem_edgeFinset.mp he))
  have hH'cov : IsCover H'.edgeFinset ℱ := by
    rw [isCover_iff]
    intro S hS
    rcases Finset.mem_union.mp hS with h1 | h2
    · exact isCover_iff.mp ((isCover_steinerForestFamily_iff H' parts).mpr hH'_sf) S h1
    · exact isCover_iff.mp ((isCover_tkConstrainedForestFamily_iff H' T k).mpr hH'_tk) S h2
  rw [hH_edges]
  exact hmain.2.2.2.2.2.2 H'.edgeFinset hH'sub hH'cov

end ObservationsAndTable2

end Papers.arxiv_2307_08270
