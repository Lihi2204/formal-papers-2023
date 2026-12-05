module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iswar Mahato, M. Rajesh Kannan, "A note on
   the distance and distance signless Laplacian spectral radius of complements of trees",
   arXiv:2306.05155, https://arxiv.org/abs/2306.05155, DOI:
   https://doi.org/10.1016/j.laa.2023.06.029. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.DistanceSpectrum.SignlessLaplacian
public import PaperLib.Combinatorics.SpectralGraph.DistanceMatrix.SpectralRadius
public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Star

import PaperLib.Combinatorics.SimpleGraph.BoxProductMetric
import PaperLib.Combinatorics.SimpleGraph.GraphBurning
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Complements of Trees: Connectedness, Distances, Diameter Bounds, and Transmissions

This module establishes the structural and metric properties of finite trees and their complements
used throughout the formalization of `arXiv:2306.05155`:

1. **Diameters and star characterization**: isomorphism invariance of `SimpleGraph.diam`, exact
   diameters of `pathGraph n` and `starGraph r`, and the characterization of trees with
   `T.diam ≤ 2` as stars (`T = starGraph r`).
2. **Complement connectedness and distances**: for any tree `T` with `3 ≤ T.diam`, the complement
   `Tᶜ` is connected with `Tᶜ.dist u v = 1` for distinct non-adjacent vertices and
   `2 ≤ Tᶜ.dist u v ≤ 3` for adjacent vertices; when `4 ≤ T.diam`, every edge of `T` has
   complement distance `2`, yielding `Tᶜ.distanceMatrix ℝ = T.adjMatrix ℝ + (J - I)`.
3. **Pendant vertices, diameter-4 characterization, and 4-vertex trees**: `4 ≤ T.diam` holds
   iff `(pendantFinset T).card + 3 ≤ Fintype.card V`, trees of diameter `3` have
   `Fintype.card V - 2` pendant vertices, and every 4-vertex tree is isomorphic to `starGraph 0`
   or `pathGraph 4`.
4. **Complement transmissions**: for `4 ≤ T.diam`, `Tᶜ.transmission w = (|V| - 1) + T.degree w`,
   giving `(pathGraph n)ᶜ.maxTransmission = n + 1` for `5 ≤ n` and
   `|V| + 2 ≤ Tᶜ.maxTransmission` for every non-path tree with `3 ≤ T.diam` on `5 ≤ |V|`
   vertices.

## Main declarations

- **Diameters & stars**: `iso_diam_eq`, `diam_pathGraph`, `diam_starGraph_eq_two`,
  `exists_starGraph_of_isTree_of_diam_le_two`, `three_le_diam_of_isTree_of_not_iso_starGraph`.
- **Complement distances**: `compl_dist_of_not_adj`, `two_le_compl_dist_of_adj`,
  `compl_dist_le_three`, `connected_compl_of_three_le_diam`, `compl_dist_eq_two_of_four_le_diam`,
  `compl_dist_eq_one_or_two_of_four_le_diam`,
  `distanceMatrix_compl_eq_adjMatrix_add_of_four_le_diam`.
- **Pendant vertices & `4`-vertex trees**: `pendantFinset`, `pendantFinset_def`,
  `mem_pendantFinset`, `four_le_diam_of_card_pendantFinset_add_three_le`,
  `card_pendantFinset_add_three_le_of_four_le_diam`,
  `four_le_diam_iff_card_pendantFinset_add_three_le`,
  `card_pendantFinset_add_two_le_of_three_le_diam`,
  `card_pendantFinset_eq_card_sub_two_of_diam_eq_three`, `iso_starGraph_or_pathGraph_of_card_four`,
  `two_le_card_pendantFinset_of_isTree`, `card_pendantFinset_pathGraph`.
- **Complement transmissions**: `transmission_compl_of_four_le_diam`,
  `maxTransmission_compl_pathGraph`, `card_add_two_le_maxTransmission_compl`.

## Source correspondence

Corresponds to background and structural arguments in
`15-04-2023.tex`:
- Section `\label{sec1}` (`arXiv:2306.05155`): graph distance, diameter, distance matrix, and
  vertex transmissions.
- Theorems `\label{dist-comple}`, `\label{dalpha-comple}`
  (`arXiv:2306.05155`): complement distance formulas for trees with `3 ≤ diam(T)` and
  `4 ≤ diam(T)`, the matrix identity `D(Tᶜ) = A(T) + J - I`, and the `α = 1` transmission
  extremality of `P_nᶜ`.

## Formalization Notes

In `arXiv:2306.05155` (proof of Theorem `\label{dist-comple}`, `15-04-2023.tex`), the distance
matrix of `Tᶜ` for a tree with `4 ≤ diam(T)` is printed as `D(Tᶜ) = 2A(T) + J - I`; the exact
identity is `D(Tᶜ) = A(T) + J - I` (`distanceMatrix_compl_eq_adjMatrix_add_of_four_le_diam`), since
adjacent vertices in `T` have distance `2 = 1 + 1` in `Tᶜ`.
-/

public section

namespace SimpleGraph

/-- Alias for `PaperLib.SimpleGraph.distSpectralRadius` in the `SimpleGraph` namespace. -/
noncomputable abbrev distSpectralRadius {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  PaperLib.SimpleGraph.distSpectralRadius G

end SimpleGraph

namespace Papers.arxiv_2306_05155

open SimpleGraph

/-! ### 1. Graph Diameters and Star Characterization -/

section DiameterAndStars

/-- Isomorphic simple graphs have equal `ℕ`-valued diameters. -/
theorem iso_diam_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.diam = H.diam := by
  have hecc : ∀ u : V, H.eccent (e u) = G.eccent u := fun u ↦ by
    rw [eccent, eccent, ← e.surjective.iSup_comp (H.edist (e u))]
    exact iSup_congr fun v ↦ e.edist_eq u v
  have hed : H.ediam = G.ediam := by
    rw [ediam, ediam, ← e.surjective.iSup_comp H.eccent]
    exact iSup_congr hecc
  exact congrArg ENat.toNat hed.symm

/-- For `1 ≤ n`, the path graph `pathGraph n` on `n` vertices has diameter `n - 1`. -/
theorem diam_pathGraph {n : ℕ} (hn : 1 ≤ n) : (pathGraph n).diam = n - 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hconn : (pathGraph n).Connected := connected_pathGraph.mpr (by omega)
  refine le_antisymm ?_ ?_
  · obtain ⟨u, v, huv⟩ := exists_dist_eq_diam (G := pathGraph n)
    rw [← huv, dist_pathGraph]; omega
  · calc n - 1
        = (pathGraph n).dist ⟨0, hn⟩ ⟨n - 1, by omega⟩ := by
          rw [dist_pathGraph]; dsimp; omega
      _ ≤ (pathGraph n).diam := dist_le_diam (connected_iff_ediam_ne_top.mp hconn)

/-- On a finite vertex type of cardinality at least `3`, every star graph `starGraph r` has
diameter `2`. -/
theorem diam_starGraph_eq_two {V : Type*} [Fintype V] {r : V} (hV : 3 ≤ Fintype.card V) :
    (starGraph r).diam = 2 := by
  classical
  have hcard : 1 < (Finset.univ.erase r).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]; omega
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hcard
  exact SimpleGraph.diam_starGraph_eq_two r
    ⟨u, v, (Finset.mem_erase.mp hu).1, (Finset.mem_erase.mp hv).1, huv⟩

private lemma iso_starGraph_zero_of_eq_starGraph {V : Type*} [Fintype V] {T : SimpleGraph V}
    {r : V} (hV : 0 < Fintype.card V) (hT : T = starGraph r) :
    Nonempty (T ≃g starGraph (⟨0, hV⟩ : Fin (Fintype.card V))) := by
  subst hT
  let e₀ := Fintype.equivFin V
  let e : V ≃ Fin (Fintype.card V) := e₀.trans (Equiv.swap (e₀ r) ⟨0, hV⟩)
  have her : e r = ⟨0, hV⟩ := by simp [e]
  refine ⟨{ toEquiv := e, map_rel_iff' := fun {a b} ↦ ?_ }⟩
  simp only [starGraph_adj, ne_eq, ← her, e.injective.eq_iff]

/-- Every finite tree on at least `3` vertices with diameter at most `2` is a star graph. -/
theorem exists_starGraph_of_isTree_of_diam_le_two {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hV : 3 ≤ Fintype.card V) (hT : T.IsTree) (hd : T.diam ≤ 2) :
    ∃ r : V, T = starGraph r := by
  classical
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, hdeg⟩ := hT.exists_vert_degree_one_of_nontrivial
  obtain ⟨r, hur, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hdeg
  refine ⟨r, eq_starGraph_of_isUniversal_of_cliqueFree_three (fun v hrv ↦ ?_)
    hT.isAcyclic.cliqueFree_three⟩
  by_cases hvu : v = u
  · exact hvu ▸ hur.symm
  · have hnot : ¬ T.Adj u v := fun hadj ↦ hrv (huniq v hadj).symm
    have hdist2 : T.dist u v = 2 := by
      have hge2 : 2 ≤ T.dist u v :=
        hT.connected.one_lt_dist_of_ne_of_not_adj (Ne.symm hvu) hnot
      have hle2 : T.dist u v ≤ 2 :=
        (dist_le_diam (connected_iff_ediam_ne_top.mp hT.connected)).trans hd
      omega
    obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist u v
    have hplen : p.length = 2 := hp.trans hdist2
    have hux : T.Adj u (p.getVert 1) := by simpa using p.adj_getVert_succ (i := 0) (by omega)
    have hxv : T.Adj (p.getVert 1) (p.getVert 2) := p.adj_getVert_succ (i := 1) (by omega)
    have h2 : p.getVert 2 = v := hplen ▸ p.getVert_length
    rwa [huniq (p.getVert 1) hux, h2] at hxv

/-- Every finite tree on at least `3` vertices that is not isomorphic to a star graph has
diameter at least `3`. -/
theorem three_le_diam_of_isTree_of_not_iso_starGraph {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hV : 3 ≤ Fintype.card V)
    (hniso : ¬ Nonempty (T ≃g starGraph (⟨0, by omega⟩ : Fin (Fintype.card V)))) :
    3 ≤ T.diam := by
  by_contra hlt
  obtain ⟨r, hr⟩ := exists_starGraph_of_isTree_of_diam_le_two hV hT (by omega)
  exact hniso (iso_starGraph_zero_of_eq_starGraph (by omega) hr)

end DiameterAndStars

/-! ### 2. Complement Connectedness, Distances, and Distance Matrix -/

section ComplementDistances

private lemma dist_le_one_or_of_not_common_nonadj {V : Type*} {T : SimpleGraph V}
    {u v : V} (hc : ¬ ∃ c : V, c ≠ u ∧ c ≠ v ∧ ¬ T.Adj u c ∧ ¬ T.Adj v c) (x : V) :
    T.dist x u ≤ 1 ∨ T.dist x v ≤ 1 := by
  push Not at hc
  by_cases hxu : x = u
  · exact Or.inl (by simp [hxu])
  · by_cases hxv : x = v
    · exact Or.inr (by simp [hxv])
    · by_cases hux : T.Adj u x
      · exact Or.inl (by rw [T.dist_comm, dist_eq_one_iff_adj.mpr hux])
      · exact Or.inr (by rw [T.dist_comm, dist_eq_one_iff_adj.mpr (hc x hxu hxv hux)])

private lemma compl_walk_length_two_or_three_of_adj {V : Type*} {T : SimpleGraph V}
    (hconn : T.Connected) (hd : 3 ≤ T.diam) (u v : V) :
    ∃ w : Tᶜ.Walk u v, w.length = 2 ∨ w.length = 3 := by
  by_cases hc : ∃ c : V, c ≠ u ∧ c ≠ v ∧ ¬ T.Adj u c ∧ ¬ T.Adj v c
  · obtain ⟨c, hcu, hcv, huc, hvc⟩ := hc
    exact ⟨Walk.cons ⟨hcu.symm, huc⟩ (Walk.cons ⟨hcv, fun h ↦ hvc h.symm⟩ .nil), Or.inl rfl⟩
  · have hcov := dist_le_one_or_of_not_common_nonadj hc
    have : Nonempty V := hconn.nonempty
    obtain ⟨p, q, hpq⟩ := exists_dist_eq_diam (G := T)
    have h3pq : 3 ≤ T.dist p q := hpq.symm ▸ hd
    have hnot_eq : ∀ z : V, ¬ (T.dist p z ≤ 1 ∧ T.dist q z ≤ 1) := fun z ⟨hp1, hq1⟩ ↦ by
      have htri := hconn.dist_triangle (u := p) (v := z) (w := q)
      rw [T.dist_comm (u := z) (v := q)] at htri; omega
    have mk_three : ∀ {a b : V}, 3 ≤ T.dist a b → T.dist a u ≤ 1 → T.dist b v ≤ 1 →
        ∃ w : Tᶜ.Walk u v, w.length = 2 ∨ w.length = 3 := fun {a b} hab hau hbv ↦ by
      have hub : u ≠ b ∧ ¬ T.Adj u b := ⟨fun heq ↦ by rw [← heq] at hab; omega, fun hadj ↦ by
        have htri := hconn.dist_triangle (u := a) (v := u) (w := b)
        rw [dist_eq_one_iff_adj.mpr hadj] at htri; omega⟩
      have hba : b ≠ a ∧ ¬ T.Adj b a := ⟨fun heq ↦ by rw [heq, T.dist_self] at hab; omega,
        fun hadj ↦ by rw [dist_eq_one_iff_adj.mpr hadj.symm] at hab; omega⟩
      have hav : a ≠ v ∧ ¬ T.Adj a v := ⟨fun heq ↦ by rw [heq, T.dist_comm] at hab; omega,
        fun hadj ↦ by
          have htri := hconn.dist_triangle (u := a) (v := v) (w := b)
          rw [dist_eq_one_iff_adj.mpr hadj, T.dist_comm (u := v) (v := b)] at htri; omega⟩
      exact ⟨Walk.cons hub (Walk.cons hba (Walk.cons hav .nil)), Or.inr rfl⟩
    rcases hcov p with hpu | hpv <;> rcases hcov q with hqu | hqv
    · exact (hnot_eq u ⟨hpu, hqu⟩).elim
    · exact mk_three h3pq hpu hqv
    · rw [T.dist_comm] at h3pq; exact mk_three h3pq hqu hpv
    · exact (hnot_eq v ⟨hpv, hqv⟩).elim

private lemma compl_walk_length_two_of_adj_of_four_le_diam {V : Type*} {T : SimpleGraph V}
    (hconn : T.Connected) (hd : 4 ≤ T.diam) {u v : V} (huv : T.Adj u v) :
    ∃ w : Tᶜ.Walk u v, w.length = 2 := by
  by_cases hc : ∃ c : V, c ≠ u ∧ c ≠ v ∧ ¬ T.Adj u c ∧ ¬ T.Adj v c
  · obtain ⟨c, hcu, hcv, huc, hvc⟩ := hc
    exact ⟨Walk.cons ⟨hcu.symm, huc⟩ (Walk.cons ⟨hcv, fun h ↦ hvc h.symm⟩ .nil), rfl⟩
  · exfalso
    have hcov := dist_le_one_or_of_not_common_nonadj hc
    have : Nonempty V := hconn.nonempty
    obtain ⟨p, q, hpq⟩ := exists_dist_eq_diam (G := T)
    have h1 : ∀ z : V, T.dist p z ≤ 1 → T.dist q z ≤ 1 → T.dist p q ≤ 2 := fun z hp1 hq1 ↦ by
      have htri := hconn.dist_triangle (u := p) (v := z) (w := q)
      rw [T.dist_comm (u := z) (v := q)] at htri; omega
    have h2 : ∀ a b : V, T.Adj a b → T.dist p a ≤ 1 → T.dist q b ≤ 1 → T.dist p q ≤ 3 :=
      fun a b hab hp1 hq1 ↦ by
        have htri1 := hconn.dist_triangle (u := p) (v := a) (w := q)
        have htri2 := hconn.dist_triangle (u := a) (v := b) (w := q)
        rw [dist_eq_one_iff_adj.mpr hab, T.dist_comm (u := b) (v := q)] at htri2; omega
    have hle3 : T.dist p q ≤ 3 := by
      rcases hcov p with hpu | hpv <;> rcases hcov q with hqu | hqv
      · exact (h1 u hpu hqu).trans (by omega)
      · exact h2 u v huv hpu hqv
      · exact h2 v u huv.symm hpv hqu
      · exact (h1 v hpv hqv).trans (by omega)
    omega

/-- Any two distinct non-adjacent vertices have distance `1` in `Tᶜ`. -/
theorem compl_dist_of_not_adj {V : Type*} {T : SimpleGraph V} {u v : V}
    (hne : u ≠ v) (hnadj : ¬ T.Adj u v) : Tᶜ.dist u v = 1 :=
  dist_eq_one_iff_adj.mpr ⟨hne, hnadj⟩

/-- In a tree with diameter at least `3`, adjacent vertices have distance at least `2` in `Tᶜ`. -/
theorem two_le_compl_dist_of_adj {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (hd : 3 ≤ T.diam) {u v : V} (huv : T.Adj u v) : 2 ≤ Tᶜ.dist u v := by
  obtain ⟨w, _⟩ := compl_walk_length_two_or_three_of_adj hT.connected hd u v
  exact w.reachable.one_lt_dist_of_ne_of_not_adj huv.ne fun hadj ↦ hadj.2 huv

/-- In a tree with diameter at least `3`, every pair of vertices has distance at most `3` in `Tᶜ`.
-/
theorem compl_dist_le_three {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (hd : 3 ≤ T.diam) (u v : V) : Tᶜ.dist u v ≤ 3 := by
  obtain ⟨w, hw⟩ := compl_walk_length_two_or_three_of_adj hT.connected hd u v
  have := dist_le w; omega

/-- The complement `Tᶜ` of any tree `T` with diameter at least `3` is connected. -/
theorem connected_compl_of_three_le_diam {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (hd : 3 ≤ T.diam) : Tᶜ.Connected := by
  have : Nonempty V := hT.connected.nonempty
  refine ⟨fun u v ↦ ?_⟩
  rcases eq_or_ne u v with rfl | hne
  · exact .refl u
  · by_cases hadj : T.Adj u v
    · exact (compl_walk_length_two_or_three_of_adj hT.connected hd u v).choose.reachable
    · exact Adj.reachable ⟨hne, hadj⟩

/-- In a tree with diameter at least `4`, adjacent vertices have distance exactly `2` in `Tᶜ`. -/
theorem compl_dist_eq_two_of_four_le_diam {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (hd : 4 ≤ T.diam) {u v : V} (huv : T.Adj u v) : Tᶜ.dist u v = 2 := by
  have hge := two_le_compl_dist_of_adj hT (by omega) huv
  obtain ⟨w, hw⟩ := compl_walk_length_two_of_adj_of_four_le_diam hT.connected hd huv
  have hle : Tᶜ.dist u v ≤ 2 := hw ▸ dist_le w
  omega

/-- In a tree with diameter at least `4`, distinct vertices have distance `1` or `2` in `Tᶜ`. -/
theorem compl_dist_eq_one_or_two_of_four_le_diam {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (hd : 4 ≤ T.diam) {u v : V} (hne : u ≠ v) : Tᶜ.dist u v = 1 ∨ Tᶜ.dist u v = 2 := by
  classical
  by_cases hadj : T.Adj u v
  · exact Or.inr (compl_dist_eq_two_of_four_le_diam hT hd hadj)
  · exact Or.inl (compl_dist_of_not_adj hne hadj)

/-- For a tree `T` with diameter at least `4`, the real distance matrix of `Tᶜ` equals
`T.adjMatrix ℝ + (J - I)`. -/
theorem distanceMatrix_compl_eq_adjMatrix_add_of_four_le_diam {V : Type*} [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (hd : 4 ≤ T.diam) :
    Tᶜ.distanceMatrix ℝ = T.adjMatrix ℝ + Matrix.of fun u v ↦ if u = v then 0 else 1 := by
  ext u v
  simp only [distanceMatrix_apply, Matrix.add_apply, adjMatrix_apply, Matrix.of_apply]
  by_cases huv : u = v
  · subst huv; simp
  · by_cases hadj : T.Adj u v
    · simp only [huv, ↓reduceIte, hadj, compl_dist_eq_two_of_four_le_diam hT hd hadj]; norm_num
    · simp only [huv, ↓reduceIte, hadj, compl_dist_of_not_adj huv hadj]; norm_num

end ComplementDistances

/-! ### 3. Pendant Vertices, Diameter-4 Characterization, and 4-Vertex Trees -/

section PendantAndCardFour

/-- The finite set of pendant (`SimpleGraph.IsTerminalVertex`) vertices of a finite simple graph
`G`. -/
noncomputable def pendantFinset {V : Type*} [Fintype V] (G : SimpleGraph V) : Finset V := by
  classical exact Finset.univ.filter G.IsTerminalVertex

/-- Definitional unfolding of `pendantFinset`. -/
theorem pendantFinset_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidablePred G.IsTerminalVertex] :
    pendantFinset G = Finset.univ.filter G.IsTerminalVertex := by
  unfold pendantFinset
  congr 1

/-- Membership in `pendantFinset G` characterizes `G.IsTerminalVertex`. -/
@[simp, grind =]
theorem mem_pendantFinset {V : Type*} [Fintype V] {G : SimpleGraph V} {v : V} :
    v ∈ pendantFinset G ↔ G.IsTerminalVertex v := by
  classical simp [pendantFinset]

/-- On a finite vertex type, `G.IsTerminalVertex v` holds if and only if `G.degree v = 1`. -/
theorem isTerminalVertex_iff_degree_eq_one {V : Type*} {G : SimpleGraph V} {v : V}
    [Fintype (G.neighborSet v)] :
    G.IsTerminalVertex v ↔ G.degree v = 1 := by
  rw [isTerminalVertex_def, degree_eq_one_iff_existsUnique_adj]

/-- A vertex `v` is terminal iff its neighbor set is a singleton `{y}`. -/
theorem isTerminalVertex_iff_exists_neighborSet_eq_singleton {V : Type*} {G : SimpleGraph V}
    {x : V} : G.IsTerminalVertex x ↔ ∃ y : V, G.neighborSet x = {y} := by
  rw [isTerminalVertex_def]
  constructor
  · rintro ⟨y, hxy, huniq⟩
    exact ⟨y, Set.ext fun z ↦ ⟨fun hz ↦ huniq z hz, fun hz ↦ (Set.mem_singleton_iff.mp hz) ▸ hxy⟩⟩
  · rintro ⟨y, hy⟩
    refine ⟨y, ?_, fun z hz ↦ ?_⟩
    · change y ∈ G.neighborSet x; rw [hy]; exact Set.mem_singleton y
    · change z ∈ G.neighborSet x at hz; rw [hy] at hz; exact Set.mem_singleton_iff.mp hz

/-- When `G.Adj x y`, `x` is terminal iff `G.neighborSet x = {y}`. -/
theorem isTerminalVertex_iff_neighborSet_eq_singleton_of_adj {V : Type*} {G : SimpleGraph V}
    {x y : V} (hxy : G.Adj x y) :
    G.IsTerminalVertex x ↔ G.neighborSet x = {y} := by
  rw [isTerminalVertex_def]
  refine ⟨fun h ↦ Set.ext fun z ↦ ?_,
    fun h ↦ ⟨y, hxy, fun z hz ↦ Set.mem_singleton_iff.mp (h ▸ hz)⟩⟩
  simp only [mem_neighborSet, Set.mem_singleton_iff]
  exact ⟨fun hxz ↦ h.unique hxz hxy, fun hzy ↦ hzy ▸ hxy⟩

/-- A terminal vertex has a unique neighbor: two distinct adjacencies rule it out. -/
theorem not_isTerminalVertex_of_adj_ne {V : Type*} {G : SimpleGraph V} {x a b : V}
    (ha : G.Adj x a) (hb : G.Adj x b) (hab : a ≠ b) : ¬ G.IsTerminalVertex x :=
  fun hx ↦ hab (hx.unique ha hb)

/-- A non-terminal vertex adjacent to `y` has another neighbor distinct from `y`. -/
theorem exists_adj_ne_of_not_isTerminalVertex {V : Type*} {G : SimpleGraph V} {x y : V}
    (hx : ¬ G.IsTerminalVertex x) (hxy : G.Adj x y) : ∃ z : V, G.Adj x z ∧ z ≠ y := by
  by_contra hno
  push Not at hno
  exact hx ⟨y, hxy, hno⟩

/-- Graph isomorphisms preserve `IsTerminalVertex`. -/
theorem isTerminalVertex_iso_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) : H.IsTerminalVertex (e v) ↔ G.IsTerminalVertex v := by
  simp only [isTerminalVertex_def]
  constructor
  · rintro ⟨w, hvw, huniq⟩
    refine ⟨e.symm w, e.map_rel_iff.mp (by simpa using hvw), fun z hz ↦ ?_⟩
    exact e.injective (by simpa using huniq (e z) (e.map_rel_iff.mpr hz))
  · rintro ⟨u, hvu, huniq⟩
    refine ⟨e u, e.map_rel_iff.mpr hvu, fun w hw ↦ ?_⟩
    have := huniq (e.symm w) (e.map_rel_iff.mp (by simpa using hw))
    rw [← this, e.apply_symm_apply]

/-- Graph isomorphisms preserve the cardinality of `pendantFinset`. -/
theorem card_pendantFinset_eq_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    (pendantFinset G).card = (pendantFinset H).card := by
  classical
  refine Finset.card_bij (fun v _ ↦ e v) (fun v hv ↦ ?_) (fun _ _ _ _ h ↦ e.injective h) ?_
  · rw [mem_pendantFinset] at hv ⊢
    exact (isTerminalVertex_iso_iff e v).mpr hv
  · intro w hw
    rw [mem_pendantFinset] at hw
    refine ⟨e.symm w, mem_pendantFinset.mpr ?_, e.apply_symm_apply w⟩
    exact (isTerminalVertex_iso_iff e (e.symm w)).mp (by simpa using hw)

/-- Neighborhood equivalence preserves `IsTerminalVertex`. -/
theorem isTerminalVertex_iff_of_adj_equiv {V : Type*} {G₁ G₂ : SimpleGraph V} {w : V}
    (e : V ≃ V) (h : ∀ z, G₁.Adj w z ↔ G₂.Adj w (e z)) :
    G₁.IsTerminalVertex w ↔ G₂.IsTerminalVertex w := by
  simp only [isTerminalVertex_def]
  refine ⟨fun ⟨z, hz, hu⟩ ↦ ⟨e z, (h z).mp hz, fun z' hz' ↦ ?_⟩,
    fun ⟨z, hz, hu⟩ ↦ ⟨e.symm z, (h (e.symm z)).mpr (by simpa using hz), fun z' hz' ↦ ?_⟩⟩
  · have := hu (e.symm z') ((h (e.symm z')).mpr (by simpa using hz'))
    rw [← this, e.apply_symm_apply]
  · have h1 := hu (e z') ((h z').mp hz')
    rw [← e.apply_symm_apply z] at h1
    exact e.injective h1

/-- A finite tree with at least `3` non-pendant vertices
(`(pendantFinset T).card + 3 ≤ Fintype.card V`) has diameter at least `4`. -/
theorem four_le_diam_of_card_pendantFinset_add_three_le {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hcard : (pendantFinset T).card + 3 ≤ Fintype.card V) :
    4 ≤ T.diam := by
  classical
  have hnonleaf : 2 < (Finset.univ \ pendantFinset T).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]; omega
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp hnonleaf
  have hnot_tri : ¬ (T.Adj a b ∧ T.Adj a c ∧ T.Adj b c) := fun ⟨hab', hac', hbc'⟩ ↦
    hT.isAcyclic.cliqueFree_three {a, b, c} (is3Clique_iff.mpr ⟨a, b, c, hab', hac', hbc', rfl⟩)
  obtain ⟨u, v, hu, hv, huv, hnadj⟩ :
      ∃ u v : V, u ∉ pendantFinset T ∧ v ∉ pendantFinset T ∧ u ≠ v ∧ ¬ T.Adj u v := by
    by_cases h1 : T.Adj a b
    · by_cases h2 : T.Adj a c
      · exact ⟨b, c, (Finset.mem_sdiff.mp hb).2, (Finset.mem_sdiff.mp hc).2, hbc,
          fun h3 ↦ hnot_tri ⟨h1, h2, h3⟩⟩
      · exact ⟨a, c, (Finset.mem_sdiff.mp ha).2, (Finset.mem_sdiff.mp hc).2, hac, h2⟩
    · exact ⟨a, b, (Finset.mem_sdiff.mp ha).2, (Finset.mem_sdiff.mp hb).2, hab, h1⟩
  have h2uv : 2 ≤ T.dist u v := hT.connected.one_lt_dist_of_ne_of_not_adj huv hnadj
  let p : T.Walk u v := hT.uniquePath u v
  have hp : p.IsPath := hT.uniquePath_isPath u v
  have hplen : 2 ≤ p.length := by rw [hT.uniquePath_length_eq_dist]; exact h2uv
  have hnil : ¬ p.Nil := Walk.not_nil_of_ne huv
  obtain ⟨u', hu', hu'_ne⟩ :=
    exists_adj_ne_of_not_isTerminalVertex (fun h ↦ hu (mem_pendantFinset.mpr h)) (p.adj_snd hnil)
  obtain ⟨v', hv', hv'_ne⟩ :=
    exists_adj_ne_of_not_isTerminalVertex
      (fun h ↦ hv (mem_pendantFinset.mpr h)) (p.adj_penultimate hnil).symm
  have hu'_supp : u' ∉ p.support := fun hmem ↦
    hu'_ne (hT.isAcyclic.eq_snd_of_adj_start hp hu' hmem)
  have hv'_supp : v' ∉ p.support := fun hmem ↦
    hv'_ne (hT.isAcyclic.eq_penultimate_of_adj_end hp hv' hmem)
  have hu'_ne_v' : u' ≠ v' := fun heq ↦ by
    subst heq
    have huv'_path : (Walk.cons hu' (Walk.cons hv'.symm .nil)).IsPath := by
      refine Walk.IsPath.cons (Walk.IsPath.cons .nil (by simp [hv'.ne.symm])) ?_
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false,
        not_or]
      exact ⟨hu'.ne, huv⟩
    exact hu'_ne (congrArg Walk.snd (hT.uniquePath_eq_of_isPath huv'_path))
  have hv'_supp1 : v' ∉ (Walk.cons hu'.symm p).support := by
    rw [Walk.support_cons, List.mem_cons]
    rintro (rfl | hmem) <;> [exact hu'_ne_v' rfl; exact hv'_supp hmem]
  have hq : ((Walk.cons hu'.symm p).concat hv').IsPath := (hp.cons hu'_supp).concat hv'_supp1 hv'
  have hdist_q : T.dist u' v' = ((Walk.cons hu'.symm p).concat hv').length := by
    have huq := (hT.uniquePath_eq_of_isPath hq).symm
    rw [← hT.uniquePath_length_eq_dist, huq]
  have : Nonempty V := hT.connected.nonempty
  have := dist_le_diam (connected_iff_ediam_ne_top.mp hT.connected) (u := u') (v := v')
  rw [Walk.length_concat, Walk.length_cons] at hdist_q; omega

private lemma card_sdiff_pendantFinset_ge_of_diam {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {k : ℕ} (hk : k + 1 ≤ T.diam) :
    (pendantFinset T).card + k ≤ Fintype.card V := by
  classical
  have : Nonempty V := hT.connected.nonempty
  obtain ⟨a, b, hab⟩ := exists_dist_eq_diam (G := T)
  let p : T.Walk a b := hT.uniquePath a b
  have hp : p.IsPath := hT.uniquePath_isPath a b
  have hplen : k + 1 ≤ p.length := by rw [hT.uniquePath_length_eq_dist, hab]; exact hk
  have hS_sub : (Finset.Icc 1 k).image p.getVert ⊆ Finset.univ \ pendantFinset T := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    rw [Finset.mem_Icc] at hi
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hl ↦ ?_⟩
    have h1 : T.Adj (p.getVert i) (p.getVert (i - 1)) := by
      simpa [Nat.sub_add_cancel hi.1] using (p.adj_getVert_succ (i := i - 1) (by omega)).symm
    have h2 : T.Adj (p.getVert i) (p.getVert (i + 1)) := p.adj_getVert_succ (by omega)
    have hne : p.getVert (i - 1) ≠ p.getVert (i + 1) := fun h ↦ by
      have := hp.getVert_injOn (show i - 1 ∈ {m | m ≤ p.length} by dsimp; omega)
        (show i + 1 ∈ {m | m ≤ p.length} by dsimp; omega) h; omega
    exact not_isTerminalVertex_of_adj_ne h1 h2 hne (mem_pendantFinset.mp hl)
  have hS_card : ((Finset.Icc 1 k).image p.getVert).card = k := by
    rw [Finset.card_image_of_injOn, Nat.card_Icc]
    · omega
    · exact hp.getVert_injOn.mono fun i hi ↦ by
        rw [Finset.mem_coe, Finset.mem_Icc] at hi; exact show i ≤ p.length by omega
  have hle_sdiff : k ≤ (Finset.univ \ pendantFinset T).card := hS_card ▸ Finset.card_le_card hS_sub
  have hle_card : (pendantFinset T).card ≤ Fintype.card V := by
    simpa [Finset.card_univ] using Finset.card_le_univ (pendantFinset T)
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ] at hle_sdiff; omega

/-- Every finite tree with diameter at least `4` has at least `3` non-pendant vertices
(`(pendantFinset T).card + 3 ≤ Fintype.card V`). -/
theorem card_pendantFinset_add_three_le_of_four_le_diam {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hd : 4 ≤ T.diam) :
    (pendantFinset T).card + 3 ≤ Fintype.card V :=
  card_sdiff_pendantFinset_ge_of_diam hT hd

/-- A finite tree has diameter at least `4` if and only if
`(pendantFinset T).card + 3 ≤ Fintype.card V`. -/
theorem four_le_diam_iff_card_pendantFinset_add_three_le {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) :
    4 ≤ T.diam ↔ (pendantFinset T).card + 3 ≤ Fintype.card V :=
  ⟨card_pendantFinset_add_three_le_of_four_le_diam hT,
    four_le_diam_of_card_pendantFinset_add_three_le hT⟩

/-- Every finite tree with diameter at least `3` has at least `2` non-pendant vertices
(`(pendantFinset T).card + 2 ≤ Fintype.card V`). -/
theorem card_pendantFinset_add_two_le_of_three_le_diam {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hd : 3 ≤ T.diam) :
    (pendantFinset T).card + 2 ≤ Fintype.card V :=
  card_sdiff_pendantFinset_ge_of_diam hT hd

/-- Every finite tree of diameter `3` has exactly `Fintype.card V - 2` pendant vertices. -/
theorem card_pendantFinset_eq_card_sub_two_of_diam_eq_three {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hd : T.diam = 3) :
    (pendantFinset T).card = Fintype.card V - 2 := by
  have h2 := card_pendantFinset_add_two_le_of_three_le_diam hT (by omega)
  have hnot4 : ¬ (pendantFinset T).card + 3 ≤ Fintype.card V := fun h ↦
    (by omega : ¬ 4 ≤ T.diam) (four_le_diam_of_card_pendantFinset_add_three_le hT h)
  omega

/-- Every tree on `4` vertices is isomorphic to either `starGraph (0 : Fin 4)` or `pathGraph 4`. -/
theorem iso_starGraph_or_pathGraph_of_card_four {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hcard : Fintype.card V = 4) (hT : T.IsTree) :
    Nonempty (T ≃g starGraph (0 : Fin 4)) ∨ Nonempty (T ≃g pathGraph 4) := by
  classical
  by_cases hdeg : ∃ r : V, 3 ≤ T.degree r
  · obtain ⟨r, hr⟩ := hdeg
    have hfin : T.neighborFinset r = Finset.univ.erase r := by
      refine Finset.eq_of_subset_of_card_le (fun w hw ↦
        Finset.mem_erase.mpr ⟨((T.mem_neighborFinset r w).mp hw).ne.symm, Finset.mem_univ w⟩) ?_
      rw [card_neighborFinset_eq_degree, Finset.card_erase_of_mem (Finset.mem_univ r),
        Finset.card_univ, hcard]; omega
    have huniv : T.IsUniversal r := fun w hrw ↦
      (T.mem_neighborFinset r w).mp <| hfin ▸ Finset.mem_erase.mpr ⟨hrw.symm, Finset.mem_univ w⟩
    have hstar : T = starGraph r :=
      eq_starGraph_of_isUniversal_of_cliqueFree_three huniv hT.isAcyclic.cliqueFree_three
    let e₀ : V ≃ Fin 4 := Fintype.equivOfCardEq (by simp [hcard])
    let e : V ≃ Fin 4 := e₀.trans (Equiv.swap (e₀ r) 0)
    have her : e r = 0 := by simp [e]
    refine Or.inl ⟨{ toEquiv := e, map_rel_iff' := fun {a b} ↦ ?_ }⟩
    change (starGraph (0 : Fin 4)).Adj (e a) (e b) ↔ T.Adj a b
    rw [hstar, starGraph_adj, starGraph_adj, ← her, e.injective.eq_iff, e.injective.eq_iff,
      e.injective.ne_iff]
  · push Not at hdeg
    have hiso := hT.nonempty_iso_pathGraph_of_degree_le_two fun x ↦ Nat.lt_succ_iff.mp (hdeg x)
    rw [hcard] at hiso; exact Or.inr hiso

/-- Every finite tree on at least `2` vertices has at least `2` pendant vertices. -/
theorem two_le_card_pendantFinset_of_isTree {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hV : 2 ≤ Fintype.card V) (hT : T.IsTree) : 2 ≤ (pendantFinset T).card := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a, b, hab⟩ := exists_dist_eq_diam (G := T)
  have hne : a ≠ b := by
    obtain ⟨x, y, hxy⟩ := exists_pair_ne V
    have := hT.connected.pos_dist_of_ne hxy
    have := dist_le_diam (connected_iff_ediam_ne_top.mp hT.connected) (u := x) (v := y)
    intro h; subst h; rw [T.dist_self] at hab; omega
  have term_end : ∀ {x y : V}, x ≠ y → T.dist x y = T.diam → T.IsTerminalVertex x := by
    intro x y hxy hdiam
    by_contra hnl
    let p := hT.uniquePath x y
    have hnil : ¬ p.Nil := Walk.not_nil_of_ne hxy
    obtain ⟨c, hxc, hcs⟩ := exists_adj_ne_of_not_isTerminalVertex hnl (p.adj_snd hnil)
    have hcsupp : c ∉ p.support := fun hm ↦
      hcs (hT.isAcyclic.eq_snd_of_adj_start (hT.uniquePath_isPath x y) hxc hm)
    have hq : (Walk.cons hxc.symm p).IsPath := (hT.uniquePath_isPath x y).cons hcsupp
    have hdist_q : T.dist c y = (Walk.cons hxc.symm p).length := by
      rw [← hT.uniquePath_length_eq_dist, (hT.uniquePath_eq_of_isPath hq).symm]
    have hle := dist_le_diam (connected_iff_ediam_ne_top.mp hT.connected) (u := c) (v := y)
    rw [Walk.length_cons, hT.uniquePath_length_eq_dist, hdiam] at hdist_q
    omega
  have ha : a ∈ pendantFinset T := mem_pendantFinset.mpr (term_end hne hab)
  have hb : b ∈ pendantFinset T :=
    mem_pendantFinset.mpr (term_end hne.symm (by rw [T.dist_comm, hab]))
  exact Finset.one_lt_card.mpr ⟨a, ha, b, hb, hne⟩

/-- For `2 ≤ n`, the path graph `pathGraph n` has exactly `2` pendant vertices (`0` and `n - 1`).
-/
theorem card_pendantFinset_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    (pendantFinset (pathGraph n)).card = 2 := by
  have hleaf : pendantFinset (pathGraph n) = {⟨0, by omega⟩, ⟨n - 1, by omega⟩} := by
    ext x
    rw [mem_pendantFinset, isTerminalVertex_def, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨w, _, huniq⟩
      by_cases hx0 : x.val = 0
      · exact Or.inl (Fin.ext hx0)
      · by_cases hxn : x.val + 1 = n
        · exact Or.inr (Fin.ext (by dsimp; omega))
        · exfalso
          have h1 := huniq ⟨x.val - 1, by omega⟩ (by dsimp; rw [pathGraph_adj]; dsimp; omega)
          have h2 := huniq ⟨x.val + 1, by omega⟩ (by dsimp; rw [pathGraph_adj]; dsimp; omega)
          have hv := congrArg Fin.val (h1.trans h2.symm); dsimp at hv; omega
    · rintro (rfl | rfl)
      · refine ⟨⟨1, by omega⟩, by dsimp; rw [pathGraph_adj]; dsimp; omega, fun w hw ↦ ?_⟩
        dsimp only at hw; rw [pathGraph_adj] at hw; ext; dsimp at hw ⊢; omega
      · refine ⟨⟨n - 2, by omega⟩, by dsimp; rw [pathGraph_adj]; dsimp; omega, fun w hw ↦ ?_⟩
        dsimp only at hw; rw [pathGraph_adj] at hw; ext; dsimp at hw ⊢; omega
  have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := fun heq ↦ by
    have := congrArg Fin.val heq; dsimp at this; omega
  rw [hleaf, Finset.card_pair hne]

end PendantAndCardFour

/-! ### 4. Complement Transmission Bounds -/

section ComplementTransmissions

private lemma sum_compl_term_eq_card_sub_one_add_degree {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (w : V) [Fintype (T.neighborSet w)] :
    (∑ v ∈ Finset.univ.erase w, (1 + if v ∈ T.neighborFinset w then 1 else 0)) =
      (Fintype.card V - 1) + T.degree w := by
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
    Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ, Finset.sum_boole, Nat.cast_id]
  have hfilt : (Finset.univ.erase w).filter (fun v ↦ v ∈ T.neighborFinset w) =
      T.neighborFinset w := by
    ext v; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨((T.mem_neighborFinset w v).mp h).ne.symm, h⟩⟩
  rw [hfilt, card_neighborFinset_eq_degree]

private lemma card_sub_one_add_degree_le_transmission_compl {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hd : 3 ≤ T.diam) (w : V)
    [Fintype (T.neighborSet w)] :
    (Fintype.card V - 1) + T.degree w ≤ Tᶜ.transmission w := by
  classical
  rw [transmission_def, ← Finset.add_sum_erase Finset.univ (fun v ↦ Tᶜ.dist w v)
    (Finset.mem_univ w), Tᶜ.dist_self, zero_add,
    ← sum_compl_term_eq_card_sub_one_add_degree (T := T) w]
  refine Finset.sum_le_sum fun v hv ↦ ?_
  have hvw : w ≠ v := (Finset.mem_erase.mp hv).1.symm
  by_cases hadj : T.Adj w v
  · simp only [(T.mem_neighborFinset w v).mpr hadj, ↓reduceIte]
    exact two_le_compl_dist_of_adj hT hd hadj
  · simp only [show v ∉ T.neighborFinset w from fun h ↦ hadj ((T.mem_neighborFinset w v).mp h),
      ↓reduceIte, add_zero]
    exact (compl_dist_of_not_adj hvw hadj).ge

/-- For a finite tree `T` with diameter at least `4`, the complement transmission of every vertex
`w` equals `(Fintype.card V - 1) + T.degree w`. -/
theorem transmission_compl_of_four_le_diam {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hd : 4 ≤ T.diam) (w : V) [Fintype (T.neighborSet w)] :
    Tᶜ.transmission w = (Fintype.card V - 1) + T.degree w := by
  classical
  rw [transmission_def, ← Finset.add_sum_erase Finset.univ (fun v ↦ Tᶜ.dist w v)
    (Finset.mem_univ w), Tᶜ.dist_self, zero_add,
    ← sum_compl_term_eq_card_sub_one_add_degree (T := T) w]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  have hvw : w ≠ v := (Finset.mem_erase.mp hv).1.symm
  by_cases hadj : T.Adj w v
  · simp only [(T.mem_neighborFinset w v).mpr hadj, ↓reduceIte]
    exact compl_dist_eq_two_of_four_le_diam hT hd hadj
  · simp only [show v ∉ T.neighborFinset w from fun h ↦ hadj ((T.mem_neighborFinset w v).mp h),
      ↓reduceIte, add_zero]
    exact compl_dist_of_not_adj hvw hadj

private lemma degree_pathGraph_le_two {n : ℕ} (w : Fin n) : (pathGraph n).degree w ≤ 2 := by
  by_contra hgt
  rw [not_le, ← card_neighborFinset_eq_degree] at hgt
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp hgt
  rw [mem_neighborFinset, pathGraph_adj] at ha hb hc
  have h1 : a.val ≠ b.val := Fin.val_ne_of_ne hab
  have h2 : a.val ≠ c.val := Fin.val_ne_of_ne hac
  have h3 : b.val ≠ c.val := Fin.val_ne_of_ne hbc
  omega

/-- For `5 ≤ n`, the maximum transmission of `(pathGraph n)ᶜ` equals `n + 1`. -/
theorem maxTransmission_compl_pathGraph {n : ℕ} (hn : 5 ≤ n) :
    (pathGraph n)ᶜ.maxTransmission = n + 1 := by
  have hT : (pathGraph n).IsTree := isTree_pathGraph.mpr (by omega)
  have hd : 4 ≤ (pathGraph n).diam := by rw [diam_pathGraph (by omega)]; omega
  refine le_antisymm ?_ ?_
  · rw [maxTransmission_def]
    refine Finset.sup_le fun w _ ↦ ?_
    rw [transmission_compl_of_four_le_diam hT hd w, Fintype.card_fin]
    have := degree_pathGraph_le_two w; omega
  · let w₁ : Fin n := ⟨1, by omega⟩
    have hdeg2 : 2 ≤ (pathGraph n).degree w₁ := by
      rw [← card_neighborFinset_eq_degree]
      have h0 : (⟨0, by omega⟩ : Fin n) ∈ (pathGraph n).neighborFinset w₁ := by
        rw [mem_neighborFinset, pathGraph_adj]; dsimp [w₁]; omega
      have h2 : (⟨2, by omega⟩ : Fin n) ∈ (pathGraph n).neighborFinset w₁ := by
        rw [mem_neighborFinset, pathGraph_adj]; dsimp [w₁]; omega
      exact Finset.one_lt_card.mpr ⟨_, h0, _, h2, by simp [Fin.ext_iff]⟩
    have htr := transmission_compl_of_four_le_diam hT hd w₁
    have hmax := (pathGraph n)ᶜ.transmission_le_maxTransmission w₁
    rw [Fintype.card_fin] at htr; omega

/-- For every finite non-path tree `T` on at least `5` vertices with diameter at least `3`, the
maximum transmission of `Tᶜ` is at least `Fintype.card V + 2`. -/
theorem card_add_two_le_maxTransmission_compl {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hV : 5 ≤ Fintype.card V) (hT : T.IsTree) (hd : 3 ≤ T.diam)
    (hniso : ¬ Nonempty (T ≃g pathGraph (Fintype.card V))) :
    Fintype.card V + 2 ≤ Tᶜ.maxTransmission := by
  classical
  have hdeg : ∃ w : V, 3 ≤ T.degree w := by
    by_contra hno; push Not at hno
    exact hniso (hT.nonempty_iso_pathGraph_of_degree_le_two fun w ↦ by have := hno w; omega)
  obtain ⟨w, hw⟩ := hdeg
  have hle := card_sub_one_add_degree_le_transmission_compl hT hd w
  have hmax := Tᶜ.transmission_le_maxTransmission w
  omega

end ComplementTransmissions

end Papers.arxiv_2306_05155
