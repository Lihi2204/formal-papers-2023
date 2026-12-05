/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Itai Benjamini, Elad Tzalik, "On the Number
   of Shortest Paths in Graphs", arXiv:2311.10014, https://arxiv.org/abs/2311.10014. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_10014.EntropyBound
public import PaperLib.AlgebraicTopology.SimplicialComplex.SurfaceTriangulation.Orientability

import PaperLib.AlgebraicTopology.SimplicialComplex.SurfaceTriangulation.LinkCycle

/-!
# Shortest-Path Counting in Sphere Triangulations

This module formalizes the improved shortest-path upper bound for triangulations of the
two-dimensional sphere from `arXiv:2311.10014` (*On the Number of Shortest Paths in Graphs* by
Itai Benjamini and Elad Tzalik), together with the octahedron sharpness witness and the
seven-vertex pentagonal bipyramid counterexample for off-geodesic vertices.

## Main declarations

* `Papers.arxiv_2311_10014.towardDegree_ofSimpleGraph`: neighbor-count formula for
  `towardDegree` on `Graph.ofSimpleGraph H`.
* `Papers.arxiv_2311_10014.towardDegree_add_towardDegree_le_sub_two_of_isInteriorVertex`,
  `Papers.arxiv_2311_10014.towardDegree_add_towardDegree_le_delta_sub_two`: cyclic-link two-cut
  bound `deg_x(v) + deg_y(v) ≤ deg(v) - 2 ≤ Δ - 2` along shortest paths.
* `Papers.arxiv_2311_10014.counting_shortest_paths_sphere_triangulation_sq_le`,
  `Papers.arxiv_2311_10014.counting_shortest_paths_sphere_triangulation`: sphere-triangulation
  shortest-path upper bound `Δ * (⌊(Δ - 2) / 2⌋ ⌈(Δ - 2) / 2⌉)^((t - 1) / 2)` for `t > 1`.
* `Papers.arxiv_2311_10014.octahedronComplex`,
  `Papers.arxiv_2311_10014.octahedronComplex_attains_sphere_bound`: regular octahedron sharpness
  witness (`Δ = 4`, `t = 2`, `n = 4`).
* `Papers.arxiv_2311_10014.pentagonalBipyramidComplex`,
  `Papers.arxiv_2311_10014.exists_sphereTriangulation_towardDegree_add_gt_sub_two`: seven-vertex
  sphere triangulation (`Δ = 5`, `t = 2`) with an off-geodesic vertex satisfying
  `deg_x(v) + deg_y(v) = 4 > Δ - 2`.

## Source correspondence

Source file: `main.tex` (Proposition 2 and proof, `L195-204`).
-/

public section

namespace Papers.arxiv_2311_10014

open scoped BigOperators
open AbstractSimplicialComplex Graph PreAbstractSimplicialComplex Set

private lemma isLink_ofSimpleGraph_iff {ι : Type*} {H : SimpleGraph ι} {e : Sym2 ι} {u w : ι} :
    (Graph.ofSimpleGraph H).IsLink e u w ↔ e = s(u, w) ∧ H.Adj u w := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases (by simpa using h : e = s(u, w) ∧ e ∈ H.edgeSet) with ⟨rfl, hmem⟩
    exact ⟨rfl, by simpa using hmem⟩
  · rintro ⟨rfl, hadj⟩; simp [hadj]

private lemma reachable_ofSimpleGraph {ι : Type*} {H : SimpleGraph ι} {x y : ι}
    (hr : H.Reachable x y) : (Graph.ofSimpleGraph H).Reachable x y :=
  let ⟨p⟩ := hr; p.toGraph.reachable (by simp)

/-- On `Graph.ofSimpleGraph H`, `towardDegree` counts neighbors of `v` strictly closer to `x` in
extended simple-graph distance. -/
theorem towardDegree_ofSimpleGraph {ι : Type*} (H : SimpleGraph ι) (x v : ι) :
    towardDegree (Graph.ofSimpleGraph H) x v =
      ({w : ι | H.Adj v w ∧ H.edist x w < H.edist x v}).ncard := by
  rw [towardDegree_def, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  symm
  refine Nat.card_congr
    { toFun := fun ⟨w, hadj, hlt⟩ ↦ ⟨s(v, w), mem_towardEdgeSet_iff.mpr
        ⟨w, isLink_ofSimpleGraph_iff.mpr ⟨rfl, hadj⟩, by simpa [Graph.edist_ofSimpleGraph]⟩⟩
      invFun := fun ⟨e, he⟩ ↦ by
        classical
        have hspec := Classical.choose_spec (mem_towardEdgeSet_iff.mp he)
        exact ⟨Classical.choose (mem_towardEdgeSet_iff.mp he),
          (isLink_ofSimpleGraph_iff.mp hspec.1).2,
          by simpa [Graph.edist_ofSimpleGraph] using hspec.2⟩
      left_inv := fun ⟨w, hadj, hlt⟩ ↦ Subtype.ext <| by
        dsimp only
        have he : s(v, w) ∈ towardEdgeSet (Graph.ofSimpleGraph H) x v :=
          mem_towardEdgeSet_iff.mpr ⟨w, isLink_ofSimpleGraph_iff.mpr ⟨rfl, hadj⟩,
            by simpa [Graph.edist_ofSimpleGraph] using hlt⟩
        exact (Classical.choose_spec (mem_towardEdgeSet_iff.mp he)).1.right_unique
          (isLink_ofSimpleGraph_iff.mpr ⟨rfl, hadj⟩)
      right_inv := fun ⟨_, he⟩ ↦ Subtype.ext <|
        (isLink_ofSimpleGraph_iff.mp
          (Classical.choose_spec (mem_towardEdgeSet_iff.mp he)).1).1.symm }

private lemma mod_shift_injective {m : ℕ} (hm : 0 < m) (b : Fin m) :
    Function.Injective (fun k : Fin m ↦ (⟨(b.1 + k.1) % m, Nat.mod_lt _ hm⟩ : Fin m)) := by
  intro k₁ k₂ h
  have heq : (b.1 + k₁.1) % m = (b.1 + k₂.1) % m := congrArg Fin.val h
  have hmod : ∀ n < 2 * m, n % m = if n < m then n else n - m := fun n hn ↦ by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt hlt), Nat.mod_eq_of_lt (by omega)]
  rw [hmod (b.1 + k₁.1) (by omega), hmod (b.1 + k₂.1) (by omega)] at heq
  ext; split_ifs at heq <;> omega

private lemma card_add_card_le_sub_two_of_no_cycAdj {m : ℕ} (hm : 0 < m)
    (A B : Finset (Fin m)) (hA : A.Nonempty) (hB : B.Nonempty) (hdisj : Disjoint A B)
    (hnoadj : ∀ i ∈ A, ∀ j ∈ B, ¬ cycAdj m i j) : A.card + B.card ≤ m - 2 := by
  classical
  obtain ⟨b₀, hb₀⟩ := hB
  let f : Fin m → Fin m := fun k ↦ ⟨(b₀.1 + k.1) % m, Nat.mod_lt _ hm⟩
  have hf_inj : Function.Injective f := mod_shift_injective hm b₀
  have hf_zero : f ⟨0, hm⟩ = b₀ := Fin.ext (by simp [f, Nat.mod_eq_of_lt b₀.2])
  have hf_step : ∀ (k : ℕ) (hk : k + 1 < m),
      cycAdj m (f ⟨k, by omega⟩) (f ⟨k + 1, hk⟩) := fun k _ ↦ by
    rw [cycAdj_iff]; left; dsimp only [f]; rw [Nat.mod_add_mod, add_assoc]
  have hf_wrap : cycAdj m (f ⟨m - 1, by omega⟩) b₀ := by
    rw [cycAdj_iff]; left; dsimp only [f]; rw [Nat.mod_add_mod]
    have hsum : b₀.1 + (m - 1) + 1 = b₀.1 + m := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt b₀.2]
  let S : Finset (Fin m) := Finset.univ.filter fun k ↦ f k ∈ A
  have hS : S.Nonempty := by
    obtain ⟨a₀, ha₀⟩ := hA; obtain ⟨k₀, rfl⟩ := Finite.surjective_of_injective hf_inj a₀
    exact ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₀⟩⟩
  let kmin : Fin m := S.min' hS
  let kmax : Fin m := S.max' hS
  have hkmin_A : f kmin ∈ A := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
  have hkmax_A : f kmax ∈ A := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
  have hkmin_le_kmax : kmin.1 ≤ kmax.1 := S.min'_le kmax (Finset.max'_mem S hS)
  have hkmin_ne_zero : kmin.1 ≠ 0 := fun h0 ↦ Finset.disjoint_left.mp hdisj
    (by rwa [show kmin = ⟨0, hm⟩ from Fin.ext h0, hf_zero] at hkmin_A) hb₀
  have hkmin_ge_two : 2 ≤ kmin.1 := by
    by_contra hlt
    have hm1 : 1 < m := by have := kmin.2; omega
    have hadj : cycAdj m b₀ (f kmin) := by
      rw [← hf_zero, show kmin = ⟨1, hm1⟩ from Fin.ext (by dsimp only; omega)]
      exact hf_step 0 hm1
    exact hnoadj (f kmin) hkmin_A b₀ hb₀ (cycAdj_comm.mp hadj)
  have hkmax_lt : kmax.1 + 1 < m := by
    by_contra hge
    have heq : kmax = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp only; have := kmax.2; omega)
    exact hnoadj (f kmax) hkmax_A b₀ hb₀ (by rw [heq]; exact hf_wrap)
  let i₁ : Fin m := ⟨kmin.1 - 1, by omega⟩
  let i₂ : Fin m := ⟨kmax.1 + 1, hkmax_lt⟩
  have hi₁_notA : f i₁ ∉ A := fun hmem ↦ by
    have hle : kmin.1 ≤ i₁.1 := S.min'_le i₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
    dsimp only [i₁] at hle; omega
  have hi₂_notA : f i₂ ∉ A := fun hmem ↦ by
    have hle : i₂.1 ≤ kmax.1 := S.le_max' i₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
    dsimp only [i₂] at hle; omega
  have hi₁_notB : f i₁ ∉ B := fun hmem ↦ by
    have hkmin_eq : kmin = ⟨(kmin.1 - 1) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
    have hadj : cycAdj m (f i₁) (f kmin) := by
      rw [hkmin_eq]; exact hf_step (kmin.1 - 1) (by omega)
    exact hnoadj (f kmin) hkmin_A (f i₁) hmem (cycAdj_comm.mp hadj)
  have hi₂_notB : f i₂ ∉ B := fun hmem ↦
    hnoadj (f kmax) hkmax_A (f i₂) hmem (hf_step kmax.1 hkmax_lt)
  have hu_ne : f i₁ ≠ f i₂ := fun heq ↦ by
    have hval : i₁.1 = i₂.1 := congrArg Fin.val (hf_inj heq); dsimp only [i₁, i₂] at hval; omega
  have hpair_sub : ({f i₁, f i₂} : Finset (Fin m)) ⊆ Finset.univ \ (A ∪ B) := fun z hz ↦ by
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.notMem_union.mpr ⟨hi₁_notA, hi₁_notB⟩⟩
    · rw [Finset.mem_singleton.mp hz']
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.notMem_union.mpr ⟨hi₂_notA, hi₂_notB⟩⟩
  have hcardC : 2 ≤ (Finset.univ \ (A ∪ B)).card :=
    (Finset.card_pair hu_ne).symm.trans_le (Finset.card_le_card hpair_sub)
  have hunion_card : (Finset.univ \ (A ∪ B)).card + (A ∪ B).card = m := by
    simpa [Finset.card_univ, Fintype.card_fin] using
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (A ∪ B))
  rw [Finset.card_union_of_disjoint hdisj] at hunion_card; omega

private lemma degree_ofSimpleGraph_eq_ncard {ι : Type*} (H : SimpleGraph ι) (v : ι)
    (hfin : ({w : ι | H.Adj v w}).Finite) :
    (Graph.ofSimpleGraph H).degree v = ({w : ι | H.Adj v w}).ncard := by
  have hinc : (Graph.ofSimpleGraph H).incidenceSet v = (fun w ↦ s(v, w)) '' {w : ι | H.Adj v w} :=
    Set.ext fun e ↦ ((Graph.ofSimpleGraph H).mem_incidenceSet v e).trans
      ⟨fun ⟨w, hvw⟩ ↦ let ⟨he, hadj⟩ := isLink_ofSimpleGraph_iff.mp hvw; ⟨w, hadj, he.symm⟩,
       fun ⟨w, hadj, he⟩ ↦ ⟨w, isLink_ofSimpleGraph_iff.mpr ⟨he.symm, hadj⟩⟩⟩
  have hinj : Set.InjOn (fun w : ι ↦ s(v, w)) {w : ι | H.Adj v w} := fun w₁ hw₁ _ _ h ↦
    (Sym2.eq_iff.mp h).elim And.right fun h' ↦ absurd h'.2.symm hw₁.ne
  rw [(Graph.ofSimpleGraph H).degree_eq_ncard_add_ncard (hinc ▸ hfin.image _),
    (Graph.ofSimpleGraph H).loopSet_eq_empty v, Set.ncard_empty, add_zero, hinc, hinj.ncard_image]

/-- **Cyclic-link two-cut inequality along shortest paths**: if `v ≠ x, y` is an interior vertex
of an abstract simplicial complex `K` (its vertex link is a cycle) and `v` lies on a shortest path
between reachable vertices `x` and `y` in `K.oneSkeleton`, then at least two neighbors of `v` lie
outside `N_x(v) ∪ N_y(v)`, so `deg_x(v) + deg_y(v) ≤ deg(v) - 2`. -/
theorem towardDegree_add_towardDegree_le_sub_two_of_isInteriorVertex {ι : Type*}
    (K : AbstractSimplicialComplex ι) {x y v : ι} (hv_int : K.IsInteriorVertex v)
    (hr : K.oneSkeleton.Reachable x y) (hvx : v ≠ x) (hvy : v ≠ y)
    (hadd : K.oneSkeleton.edist x v + K.oneSkeleton.edist v y = K.oneSkeleton.edist x y) :
    towardDegree (Graph.ofSimpleGraph K.oneSkeleton) x v +
      towardDegree (Graph.ofSimpleGraph K.oneSkeleton) y v ≤
      (Graph.ofSimpleGraph K.oneSkeleton).degree v - 2 := by
  classical
  set G : Graph ι (Sym2 ι) := Graph.ofSimpleGraph K.oneSkeleton
  have hlink : (K.vertexLink v).IsLinkCycle := isInteriorVertex_iff.mp hv_int
  set m : ℕ := (K.vertexLink v).vertices.ncard
  have hm0 : 0 < m := lt_of_lt_of_le (by omega) hlink.three_le_ncard_vertices
  obtain ⟨c, hc_inj, hverts, hadj_cyc⟩ := hlink.exists_cyclic_enum
  have hadj_iff : ∀ w : ι, K.oneSkeleton.Adj v w ↔ w ∈ Set.range c := fun w ↦
    (mem_vertices_vertexLink_iff ..).symm.trans (Set.ext_iff.mp hverts w)
  have hnbr_eq : {w : ι | K.oneSkeleton.Adj v w} = Set.range c := Set.ext hadj_iff
  have hdeg_v : G.degree v = m :=
    (degree_ofSimpleGraph_eq_ncard K.oneSkeleton v (hnbr_eq ▸ Set.finite_range c)).trans
      ((congrArg Set.ncard hnbr_eq).trans (congrArg Set.ncard hverts.symm))
  let F : ι → Finset (Fin m) := fun z ↦
    Finset.univ.filter fun i ↦ K.oneSkeleton.edist z (c i) < K.oneSkeleton.edist z v
  have hset_eq : ∀ z : ι, {w : ι | K.oneSkeleton.Adj v w ∧
      K.oneSkeleton.edist z w < K.oneSkeleton.edist z v} = c '' (F z : Set (Fin m)) := fun z ↦ by
    ext w
    simp only [Set.mem_ofPred_eq, hadj_iff, Set.mem_range, Set.mem_image, Finset.mem_coe, F,
      Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨⟨i, hi⟩, hlt⟩ ↦ ⟨i, hi.symm ▸ hlt, hi⟩, fun ⟨i, hlt, hi⟩ ↦ ⟨⟨i, hi⟩, hi ▸ hlt⟩⟩
  have hcard : ∀ z : ι, towardDegree G z v = (F z).card := fun z ↦ by
    rw [towardDegree_ofSimpleGraph, hset_eq z, hc_inj.injOn.ncard_image, Set.ncard_coe_finset]
  have hrG : G.Reachable x y := reachable_ofSimpleGraph hr
  have hxy_ne : G.edist x y ≠ ⊤ := Graph.edist_ne_top_iff_reachable.mpr hrG
  have haddG : G.edist x v + G.edist v y = G.edist x y := by
    simpa [G, Graph.edist_ofSimpleGraph] using hadd
  have hrxv : G.Reachable x v :=
    Graph.reachable_of_edist_ne_top fun h ↦ hxy_ne (by rw [← haddG, h]; simp)
  have hrvy : G.Reachable v y :=
    Graph.reachable_of_edist_ne_top fun h ↦ hxy_ne (by rw [← haddG, h]; simp)
  have hne_side : ∀ {z : ι} (hrvz : G.Reachable v z) (hvz : v ≠ z), (F z).Nonempty :=
    fun {z} hrvz hvz ↦ by
      obtain ⟨p, hp⟩ := hrvz.exists_isGeodesic
      have hpos : 0 < p.length := hp.length_eq_dist ▸ hrvz.pos_dist_of_ne hvz
      have hmem := walkEdge_mem_towardEdgeSet_right_of_isGeodesic hp ⟨0, hpos⟩
      have h0 : walkVertex p (⟨0, hpos⟩ : Fin p.length).castSucc = v := walkVertex_zero p
      rw [h0, mem_towardEdgeSet_iff] at hmem; obtain ⟨w, hvw, hlt⟩ := hmem
      have hw : w ∈ c '' (F z : Set (Fin m)) := hset_eq z ▸
        ⟨(isLink_ofSimpleGraph_iff.mp hvw).2, by simpa [G, Graph.edist_ofSimpleGraph] using hlt⟩
      obtain ⟨i, hi, _⟩ := hw; exact ⟨i, Finset.mem_coe.mp hi⟩
  have hdisj : Disjoint (F x) (F y) := Finset.disjoint_left.mpr fun i hix hiy ↦ by
    have hl : G.IsLink s(v, c i) v (c i) :=
      isLink_ofSimpleGraph_iff.mpr ⟨rfl, (hadj_iff (c i)).mpr ⟨i, rfl⟩⟩
    exact Set.disjoint_left.mp (towardEdgeSet_disjoint hrG haddG)
      (mem_towardEdgeSet_iff.mpr
        ⟨c i, hl, by simpa [G, Graph.edist_ofSimpleGraph] using (Finset.mem_filter.mp hix).2⟩)
      (mem_towardEdgeSet_iff.mpr
        ⟨c i, hl, by simpa [G, Graph.edist_ofSimpleGraph] using (Finset.mem_filter.mp hiy).2⟩)
  have hnoadj : ∀ i ∈ F x, ∀ j ∈ F y, ¬ cycAdj m i j := fun i hi j hj hcyc ↦ by
    obtain ⟨hne_ij, _, _, htri⟩ := oneSkeleton_vertexLink_adj_iff.mp ((hadj_cyc i j).mpr hcyc)
    have hedge_mem : ({c i, c j} : Finset ι) ∈ K :=
      (K.isRelLowerSet_faces htri).2
        (fun z hz ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto)
        (Finset.insert_nonempty _ _)
    have hed_ij : G.edist (c i) (c j) = 1 := Graph.edist_eq_one_iff_adj.mpr
      ((Graph.ofSimpleGraph_adj_iff _ _).mpr
        (AbstractSimplicialComplex.oneSkeleton_adj.mpr ⟨hne_ij, hedge_mem⟩))
    have hle_x : G.edist x (c i) + 1 ≤ G.edist x v := Order.add_one_le_of_lt
      (by simpa [G, Graph.edist_ofSimpleGraph] using (Finset.mem_filter.mp hi).2)
    have hle_y : G.edist (c j) y + 1 ≤ G.edist v y := Order.add_one_le_of_lt <| by
      rw [Graph.edist_comm (x := c j), Graph.edist_comm (x := v)]
      simpa [G, Graph.edist_ofSimpleGraph] using (Finset.mem_filter.mp hj).2
    have htri3 : G.edist x y ≤ G.edist x (c i) + (G.edist (c i) (c j) + G.edist (c j) y) :=
      G.edist_triangle.trans (add_le_add_right G.edist_triangle _)
    have hstep : G.edist x y + 1 ≤ G.edist x y := calc
      G.edist x y + 1 ≤ (G.edist x (c i) + (G.edist (c i) (c j) + G.edist (c j) y)) + 1 :=
        add_le_add_left htri3 1
      _ = (G.edist x (c i) + 1) + (G.edist (c j) y + 1) := by rw [hed_ij]; ac_rfl
      _ ≤ G.edist x v + G.edist v y := add_le_add hle_x hle_y
      _ = G.edist x y := haddG
    rw [← hrG.coe_dist_eq_edist, ← Nat.cast_one, ← Nat.cast_add] at hstep
    exact absurd (ENat.natCast_le_natCast.mp hstep) (by omega)
  rw [hcard x, hcard y, hdeg_v]
  exact card_add_card_le_sub_two_of_no_cycAdj hm0 (F x) (F y) (hne_side hrxv.symm hvx)
    (hne_side hrvy hvy) hdisj hnoadj

/-- In a sphere triangulation of maximum degree at most `Δ`, every vertex `v ≠ x, y` lying on a
shortest `x`-`y` path satisfies `deg_x(v) + deg_y(v) ≤ Δ - 2`. -/
theorem towardDegree_add_towardDegree_le_delta_sub_two {ι : Type*}
    (K : AbstractSimplicialComplex ι) (hK : K.IsSphereTriangulation) (Δ : ℕ)
    (hdeg : ∀ u : ι, (Graph.ofSimpleGraph K.oneSkeleton).eDegree u ≤ (Δ : ℕ∞))
    {x y v : ι} (hvx : v ≠ x) (hvy : v ≠ y)
    (hadd : K.oneSkeleton.edist x v + K.oneSkeleton.edist v y = K.oneSkeleton.edist x y) :
    towardDegree (Graph.ofSimpleGraph K.oneSkeleton) x v +
      towardDegree (Graph.ofSimpleGraph K.oneSkeleton) y v ≤ Δ - 2 := by
  have hclosed := (isSphereTriangulation_iff.mp hK).1
  have hle := towardDegree_add_towardDegree_le_sub_two_of_isInteriorVertex K
    (hclosed.isInteriorVertex v) (hclosed.isSurfaceTriangulation.oneSkeleton_connected x y)
    hvx hvy hadd
  have hfin : ((Graph.ofSimpleGraph K.oneSkeleton).incidenceSet v).Finite :=
    (Graph.finite_incidenceSet_iff_eDegree_lt_top _ v).mpr
      (lt_of_le_of_lt (hdeg v) (ENat.natCast_lt_top Δ))
  have hdeg_le : (Graph.ofSimpleGraph K.oneSkeleton).degree v ≤ Δ :=
    Nat.cast_le.mp ((Graph.cast_degree_eq hfin).trans_le (hdeg v))
  omega

/-- Squared integer shortest-path upper bound for triangulations of the two-dimensional sphere at
distance `t > 1`. -/
theorem counting_shortest_paths_sphere_triangulation_sq_le {ι : Type*}
    (K : AbstractSimplicialComplex ι) (hK : K.IsSphereTriangulation) (Δ : ℕ)
    (hdeg : ∀ v : ι, (Graph.ofSimpleGraph K.oneSkeleton).eDegree v ≤ (Δ : ℕ∞))
    {x y : ι} (ht : 1 < K.oneSkeleton.dist x y) :
    shortestPathCount (Graph.ofSimpleGraph K.oneSkeleton) x y ^ 2 ≤
      Δ ^ 2 * (floorCeilProd (Δ - 2)) ^ (K.oneSkeleton.dist x y - 1) := by
  set G : Graph ι (Sym2 ι) := Graph.ofSimpleGraph K.oneSkeleton
  have hr : G.Reachable x y := reachable_ofSimpleGraph
    ((isSphereTriangulation_iff.mp hK).1.isSurfaceTriangulation.oneSkeleton_connected x y)
  have htG : 1 < G.dist x y := by simpa [G, Graph.dist_ofSimpleGraph] using ht
  have hfin : ∀ v ∈ V(G), (G.incidenceSet v).Finite := fun v _ ↦
    (Graph.finite_incidenceSet_iff_eDegree_lt_top G v).mpr
      (lt_of_le_of_lt (hdeg v) (ENat.natCast_lt_top Δ))
  have hdeg_le : ∀ v : ι, G.degree v ≤ Δ := fun v ↦
    Nat.cast_le.mp ((Graph.cast_degree_eq (hfin v (by simp [G]))).trans_le (hdeg v))
  have hd₀ : towardDegree G y x ≤ Δ := le_add_self.trans
    ((towardDegree_add_towardDegree_le hr (by rw [Graph.edist_self hr.left_mem, zero_add])
      (hfin x hr.left_mem)).trans (hdeg_le x))
  have hdₜ : towardDegree G x y ≤ Δ := le_self_add.trans
    ((towardDegree_add_towardDegree_le hr (by rw [Graph.edist_self hr.right_mem, add_zero])
      (hfin y hr.right_mem)).trans (hdeg_le y))
  have hM : ∀ (i : Fin (G.dist x y - 1)) (p : G.Walk x y) (hp : p.IsGeodesic),
      let v := walkVertex p ⟨i.1 + 1, by rw [hp.length_eq_dist]; omega⟩
      towardDegree G x v * towardDegree G y v ≤ floorCeilProd (Δ - 2) := fun i p hp ↦ by
    intro v
    have idx_lt : i.1 + 1 < p.length + 1 := by rw [hp.length_eq_dist]; omega
    have hvx : v ≠ x := fun hvx ↦ by
      have hd := dist_left_walkVertex_of_isGeodesic hp ⟨i.1 + 1, idx_lt⟩
      change G.dist x v = i.1 + 1 at hd; rw [hvx, Graph.dist_self] at hd; omega
    have hvy : v ≠ y := fun hvy ↦ by
      have hd := dist_walkVertex_right_of_isGeodesic hp ⟨i.1 + 1, idx_lt⟩
      change G.dist v y = p.length - (i.1 + 1) at hd
      rw [hvy, Graph.dist_self, hp.length_eq_dist] at hd; omega
    exact mul_le_floorCeilProd (towardDegree_add_towardDegree_le_delta_sub_two K hK Δ hdeg hvx hvy
      (by simpa [G, Graph.edist_ofSimpleGraph] using
        edist_walkVertex_add_of_isGeodesic hp ⟨i.1 + 1, idx_lt⟩))
  have hbound := counting_shortest_paths_of_layer_prod_le G x y hr (by omega) hfin Δ Δ
    (fun _ ↦ floorCeilProd (Δ - 2)) hd₀ hdₜ hM
  have hdist_eq : G.dist x y = K.oneSkeleton.dist x y := Graph.dist_ofSimpleGraph _ _ _
  simpa [sq, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hdist_eq] using hbound

/-- In a triangulation of the two-dimensional sphere with maximum degree at most `Δ`, any two
vertices `x` and `y` at distance `t > 1` satisfy
`n_G(x, y) ≤ Δ * (⌊(Δ - 2) / 2⌋ * ⌈(Δ - 2) / 2⌉)^((t - 1) / 2)`. -/
theorem counting_shortest_paths_sphere_triangulation {ι : Type*}
    (K : AbstractSimplicialComplex ι) (hK : K.IsSphereTriangulation) (Δ : ℕ)
    (hdeg : ∀ v : ι, (Graph.ofSimpleGraph K.oneSkeleton).eDegree v ≤ (Δ : ℕ∞))
    {x y : ι} (ht : 1 < K.oneSkeleton.dist x y) :
    (shortestPathCount (Graph.ofSimpleGraph K.oneSkeleton) x y : ℝ) ≤
      (Δ : ℝ) * (floorCeilProd (Δ - 2) : ℝ) ^ (((K.oneSkeleton.dist x y : ℝ) - 1) / 2) := by
  have hsq_real : (shortestPathCount (Graph.ofSimpleGraph K.oneSkeleton) x y : ℝ) ^ 2 ≤
      (Δ : ℝ) ^ 2 * (floorCeilProd (Δ - 2) : ℝ) ^ (K.oneSkeleton.dist x y - 1) := by
    exact_mod_cast counting_shortest_paths_sphere_triangulation_sq_le K hK Δ hdeg ht
  set B : ℝ := (Δ : ℝ) * (floorCeilProd (Δ - 2) : ℝ) ^ (((K.oneSkeleton.dist x y : ℝ) - 1) / 2)
  have hB_sq : B ^ 2 =
      (Δ : ℝ) ^ 2 * (floorCeilProd (Δ - 2) : ℝ) ^ (K.oneSkeleton.dist x y - 1) := by
    dsimp only [B]
    rw [mul_pow, ← Real.rpow_natCast ((floorCeilProd (Δ - 2) : ℝ) ^ _) 2,
      ← Real.rpow_mul (Nat.cast_nonneg _), show (((K.oneSkeleton.dist x y : ℝ) - 1) / 2) *
        (2 : ℕ) = ((K.oneSkeleton.dist x y - 1 : ℕ) : ℝ) by
        rw [Nat.cast_sub (by omega)]; push_cast; ring, Real.rpow_natCast]
  have hB_nn : 0 ≤ B :=
    mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  nlinarith [sq_nonneg ((shortestPathCount (Graph.ofSimpleGraph K.oneSkeleton) x y : ℝ) - B),
    hsq_real, hB_sq]

private def triFin {n : ℕ} (t : Fin n × Fin n × Fin n) : Finset (Fin n) := {t.1, t.2.1, t.2.2}
private def listTris {n : ℕ} (L : List (Fin n × Fin n × Fin n)) : Finset (Finset (Fin n)) :=
  (L.map triFin).toFinset
private def triHas {n : ℕ} (t : Fin n × Fin n × Fin n) (v : Fin n) : Bool :=
  v == t.1 || v == t.2.1 || v == t.2.2
private def hasEdge {n : ℕ} (L : List (Fin n × Fin n × Fin n)) (u w : Fin n) : Bool :=
  u != w && L.any fun t ↦ triHas t u && triHas t w
private def hasTri {n : ℕ} (L : List (Fin n × Fin n × Fin n)) (v u w : Fin n) : Bool :=
  u != w && v != u && v != w && L.any fun t ↦ triHas t v && triHas t u && triHas t w
private def degB {n : ℕ} (adj : Fin n → Fin n → Bool) (u : Fin n) : ℕ :=
  ((List.finRange n).filter (adj u)).length
private def chainP {α : Type*} : List α → List (α × α)
  | [] | [_] => []
  | a :: b :: r => (a, b) :: chainP (b :: r)
private def orientOfList {n : ℕ} (posL : List (Fin n × Fin n × Fin n)) (a b c : Fin n) : Bool :=
  posL.any fun t ↦ (a == t.1 && b == t.2.1 && c == t.2.2) ||
    (a == t.2.1 && b == t.2.2 && c == t.1) || (a == t.2.2 && b == t.1 && c == t.2.1)
private lemma mem_triFin_iff_triHas {n : ℕ} {t : Fin n × Fin n × Fin n} {v : Fin n} :
    v ∈ triFin t ↔ triHas t v = true := by simp [triFin, triHas, or_assoc]

private lemma reachable_of_chainP {α : Type*} {H : SimpleGraph α} :
    ∀ {xs : List α}, (∀ p ∈ chainP xs, H.Adj p.1 p.2) → ∀ u ∈ xs, ∀ v ∈ xs, H.Reachable u v
  | [], _, _, hu, _, _ => (List.not_mem_nil hu).elim
  | [_], _, _, hu, _, hv => by rw [List.mem_singleton.mp hu, List.mem_singleton.mp hv]
  | a :: b :: r, hch, u, hu, v, hv => by
    have hab : H.Reachable a b := (hch (a, b) (by simp [chainP])).reachable
    have ih := reachable_of_chainP (xs := b :: r) (fun p hp ↦ hch p (by simp [chainP, hp]))
    rcases List.mem_cons.mp hu with rfl | hu' <;> rcases List.mem_cons.mp hv with rfl | hv'
    · exact SimpleGraph.Reachable.refl _
    · exact hab.trans (ih b (by simp) v hv')
    · exact (ih u hu' b (by simp)).trans hab.symm
    · exact ih u hu' v hv'

private lemma cover_ofList {n : ℕ} (L : List (Fin n × Fin n × Fin n))
    (h : (List.finRange n).all (fun v ↦ L.any (fun t ↦ triHas t v)) = true) :
    ∀ v : Fin n, ∃ t ∈ listTris L, v ∈ t := fun v ↦ by
  obtain ⟨t, htL, htv⟩ := List.any_eq_true.mp (List.all_eq_true.mp h v (List.mem_finRange v))
  exact ⟨triFin t, List.mem_toFinset.mpr (List.mem_map.mpr ⟨t, htL, rfl⟩),
    mem_triFin_iff_triHas.mpr htv⟩

private lemma ofTriangles_eq_ofList {n : ℕ} {F : Finset (Finset (Fin n))}
    {h1 : ∀ v : Fin n, ∃ t ∈ F, v ∈ t} {L : List (Fin n × Fin n × Fin n)}
    {h2 : ∀ v : Fin n, ∃ t ∈ listTris L, v ∈ t} (h : F = listTris L) :
    ofTriangles F h1 = ofTriangles (listTris L) h2 :=
  SetLike.ext fun _ ↦ by simp [mem_ofTriangles_iff, h]

private lemma adj_ofList {n : ℕ} (L : List (Fin n × Fin n × Fin n))
    (hcover : ∀ v : Fin n, ∃ t ∈ listTris L, v ∈ t) (u w : Fin n) :
    (ofTriangles (listTris L) hcover).oneSkeleton.Adj u w ↔ hasEdge L u w = true := by
  rw [AbstractSimplicialComplex.oneSkeleton_adj, mem_ofTriangles_iff]
  simp only [hasEdge, Bool.and_eq_true, bne_iff_ne, List.any_eq_true, Finset.insert_nonempty,
    true_and, listTris, List.mem_toFinset, List.mem_map, Finset.insert_subset_iff,
    Finset.singleton_subset_iff]
  exact and_congr_right fun _ ↦
    ⟨fun ⟨_, ⟨t, htL, rfl⟩, hu, hw⟩ ↦
        ⟨t, htL, mem_triFin_iff_triHas.mp hu, mem_triFin_iff_triHas.mp hw⟩,
     fun ⟨t, htL, hu, hw⟩ ↦
        ⟨triFin t, ⟨t, htL, rfl⟩, mem_triFin_iff_triHas.mpr hu, mem_triFin_iff_triHas.mpr hw⟩⟩

private lemma link_adj_ofList {n : ℕ} (L : List (Fin n × Fin n × Fin n))
    (hcover : ∀ v : Fin n, ∃ t ∈ listTris L, v ∈ t) (v u w : Fin n) :
    ((ofTriangles (listTris L) hcover).vertexLink v).oneSkeleton.Adj u w ↔
      hasTri L v u w = true := by
  rw [ofTriangles_vertexLink_adj]
  simp only [hasTri, Bool.and_eq_true, bne_iff_ne, List.any_eq_true, listTris, List.mem_toFinset,
    List.mem_map]
  exact ⟨fun ⟨h1, h2, h3, _, ⟨t, htL, rfl⟩, hv, hu, hw⟩ ↦
      ⟨⟨⟨h1, h2⟩, h3⟩, t, htL,
        ⟨mem_triFin_iff_triHas.mp hv, mem_triFin_iff_triHas.mp hu⟩, mem_triFin_iff_triHas.mp hw⟩,
    fun ⟨⟨⟨h1, h2⟩, h3⟩, t, htL, ⟨hv, hu⟩, hw⟩ ↦
      ⟨h1, h2, h3, triFin t, ⟨t, htL, rfl⟩,
        mem_triFin_iff_triHas.mpr hv, mem_triFin_iff_triHas.mpr hu, mem_triFin_iff_triHas.mpr hw⟩⟩

private lemma sorted_card3 {n : ℕ} {t : Fin n × Fin n × Fin n}
    (h : t.1 < t.2.1 ∧ t.2.1 < t.2.2) : (triFin t).card = 3 := by
  rw [triFin, Finset.card_insert_of_notMem (by simp [h.1.ne, (h.1.trans h.2).ne]),
    Finset.card_insert_of_notMem (by simp [h.2.ne]), Finset.card_singleton]

private lemma sorted_triFin_inj {n : ℕ} {t₁ t₂ : Fin n × Fin n × Fin n}
    (h1 : t₁.1 < t₁.2.1 ∧ t₁.2.1 < t₁.2.2) (h2 : t₂.1 < t₂.2.1 ∧ t₂.2.1 < t₂.2.2)
    (heq : triFin t₁ = triFin t₂) : t₁ = t₂ := by
  have hm : ∀ x, x ∈ triFin t₁ ↔ x ∈ triFin t₂ := fun x ↦ by rw [heq]
  simp only [triFin, Finset.mem_insert, Finset.mem_singleton] at hm
  have a1 := (hm t₁.1).mp (Or.inl rfl); have b1 := (hm t₁.2.1).mp (Or.inr (Or.inl rfl))
  have c1 := (hm t₁.2.2).mp (Or.inr (Or.inr rfl)); have a2 := (hm t₂.1).mpr (Or.inl rfl)
  have b2 := (hm t₂.2.1).mpr (Or.inr (Or.inl rfl))
  have c2 := (hm t₂.2.2).mpr (Or.inr (Or.inr rfl))
  rcases t₁ with ⟨x₁, y₁, z₁⟩; rcases t₂ with ⟨x₂, y₂, z₂⟩
  simp only [Prod.mk.injEq] at *; exact ⟨by omega, by omega, by omega⟩

private lemma isSphereTriangulation_ofSortedList {n : ℕ} [NeZero n]
    (L posL : List (Fin n × Fin n × Fin n)) (hcover : ∀ v : Fin n, ∃ t ∈ listTris L, v ∈ t)
    (hsort : L.all (fun t ↦ decide (t.1 < t.2.1 ∧ t.2.1 < t.2.2)) = true) (hnodup : L.Nodup)
    (xs : List (Fin n)) (hconn : ((List.finRange n).all (fun v ↦ decide (v ∈ xs)) &&
      (chainP xs).all (fun p ↦ hasEdge L p.1 p.2)) = true) (cyc : Fin n → List (Fin n))
    (hlk : ((List.finRange n).all fun v ↦ (List.finRange n).any (hasEdge L v) &&
      (List.finRange n).all (fun u ↦ !hasEdge L v u ||
        (decide (u ∈ cyc v) && (degB (hasTri L v) u == 2))) &&
      (chainP (cyc v)).all (fun p ↦ hasTri L v p.1 p.2)) = true)
    (horient : ((List.finRange n).all fun a ↦ (List.finRange n).all fun b ↦
      (List.finRange n).all fun c ↦ !hasTri L a b c ||
        ((orientOfList posL b a c == !orientOfList posL a b c) &&
         (orientOfList posL a c b == !orientOfList posL a b c) &&
         (List.finRange n).all fun d ↦ !(c != d && hasTri L a b d) ||
           (orientOfList posL a b c != orientOfList posL a b d))) = true)
    (hchi : 2 * (n : ℤ) - (L.length : ℤ) = 4) :
    (ofTriangles (listTris L) hcover).IsSphereTriangulation := by
  have hs : ∀ t ∈ L, t.1 < t.2.1 ∧ t.2.1 < t.2.2 := fun t ht ↦
    of_decide_eq_true (List.all_eq_true.mp hsort t ht)
  have h3 : ∀ s ∈ listTris L, s.card = 3 := fun s hs' ↦ by
    obtain ⟨t, htL, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs')
    exact sorted_card3 (hs t htL)
  have hfcard : (listTris L).card = L.length := by
    rw [listTris, List.toFinset_card_of_nodup, List.length_map]
    exact hnodup.map_on fun t₁ ht₁ t₂ ht₂ h ↦ sorted_triFin_inj (hs t₁ ht₁) (hs t₂ ht₂) h
  let K := ofTriangles (listTris L) hcover
  have hconnK : K.oneSkeleton.Connected := by
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hconn
    exact ⟨fun u v ↦ reachable_of_chainP
      (fun p hp ↦ (adj_ofList L hcover p.1 p.2).mpr (hconn.2 p hp))
      u (hconn.1 u (List.mem_finRange u)) v (hconn.1 v (List.mem_finRange v))⟩
  have hlkK : ∀ v : Fin n, (K.vertexLink v).IsLinkCycle := fun v ↦ by
    have hvchk := List.all_eq_true.mp hlk v (List.mem_finRange v)
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true,
      List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at hvchk
    obtain ⟨⟨⟨u₀, -, hu₀⟩, hvu⟩, hch⟩ := hvchk
    have hV : ∀ u, u ∈ (K.vertexLink v).vertices ↔ hasEdge L v u = true := fun u ↦ by
      rw [mem_vertices_vertexLink_iff, adj_ofList]
    have hA : ∀ u w, (K.vertexLink v).oneSkeleton.Adj u w ↔ hasTri L v u w = true :=
      link_adj_ofList L hcover v
    have hinfo : ∀ u ∈ (K.vertexLink v).vertices, u ∈ cyc v ∧ degB (hasTri L v) u = 2 :=
      fun u hu ↦ (hvu u (List.mem_finRange u)).elim
        (fun h0 ↦ absurd ((hV u).mp hu) (by rw [h0]; decide)) id
    refine PreAbstractSimplicialComplex.isLinkCycle_iff.mpr
      ⟨PreAbstractSimplicialComplex.isFinite_of_finite _,
       ofTriangles_vertexLink_isPure_one hcover h3 v,
       PreAbstractSimplicialComplex.vertices_nonempty_iff.mp ⟨u₀, (hV u₀).mpr hu₀⟩,
       fun u hu w hw ↦ reachable_of_chainP (fun p hp ↦ (hA p.1 p.2).mpr (hch p hp))
         u (hinfo u hu).1 w (hinfo w hw).1, fun u hu ↦ ?_⟩
    have hset : {w : Fin n | (K.vertexLink v).oneSkeleton.Adj u w} =
        ↑(((List.finRange n).filter (hasTri L v u)).toFinset) := by
      ext w
      simp only [Set.mem_ofPred_eq, hA, Finset.mem_coe, List.mem_toFinset, List.mem_filter,
        List.mem_finRange, true_and]
    rw [hset, Set.ncard_coe_finset,
      List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
    exact (hinfo u hu).2
  have hclosed : K.IsClosedSurfaceTriangulation :=
    isClosedSurfaceTriangulation_iff.mpr
      ⟨isSurfaceTriangulation_iff.mpr ⟨inferInstance, hconnK, fun v ↦ Or.inl (hlkK v)⟩,
        fun v ↦ isInteriorVertex_iff.mpr (hlkK v)⟩
  have hmem_tri : ∀ a b c : Fin n, a ≠ b → b ≠ c → a ≠ c →
      (({a, b, c} : Finset (Fin n)) ∈ K ↔ hasTri L a b c = true) := fun a b c hab hbc hac ↦ by
    have hA := link_adj_ofList L hcover a b c; rw [oneSkeleton_vertexLink_adj_iff] at hA
    exact ⟨fun hm ↦ hA.mp ⟨hbc, hab, hac, hm⟩, fun ht ↦ (hA.mpr ht).2.2.2⟩
  have horientK : K.IsCombinatoriallyOrientable := by
    refine isCombinatoriallyOrientable_iff_finset.mpr ⟨orientOfList posL, ?_, ?_⟩
    · intro a b c hab hbc hac hm
      have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp horient
        a (List.mem_finRange a)) b (List.mem_finRange b)) c (List.mem_finRange c)
      rw [(hmem_tri a b c hab hbc hac).mp hm] at h
      simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨h.1.1, h.1.2⟩
    · intro a b c d hab hac hbc had hbd hcd h1 h2
      have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp horient
        a (List.mem_finRange a)) b (List.mem_finRange b)) c (List.mem_finRange c)
      rw [(hmem_tri a b c hab hbc hac).mp h1] at h
      simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
      have hd := List.all_eq_true.mp h.2 d (List.mem_finRange d)
      rw [bne_iff_ne.mpr hcd, (hmem_tri a b d hab hbd had).mp h2] at hd
      simpa [bne_iff_ne] using hd
  have hf2 : K.faceCount 2 = L.length := (ofTriangles_faceCount_two hcover h3).trans hfcard
  have hchiK : K.eulerChar = 2 := by
    have heq := hclosed.faceCount_two_eq
    rw [faceCount_zero_eq_natCard, Nat.card_eq_fintype_card, Fintype.card_fin, hf2] at heq; omega
  exact isSphereTriangulation_iff.mpr ⟨hclosed, horientK, hchiK⟩

private lemma degree_ofList {n : ℕ} (L : List (Fin n × Fin n × Fin n))
    (hcover : ∀ v : Fin n, ∃ t ∈ listTris L, v ∈ t) (v : Fin n) :
    (Graph.ofSimpleGraph (ofTriangles (listTris L) hcover).oneSkeleton).degree v =
      degB (hasEdge L) v := by
  rw [degree_ofSimpleGraph_eq_ncard _ v (Set.toFinite _)]
  have hset : {w : Fin n | (ofTriangles (listTris L) hcover).oneSkeleton.Adj v w} =
      ↑(((List.finRange n).filter (hasEdge L v)).toFinset) := Set.ext fun w ↦ by
    simp only [Set.mem_ofPred_eq, adj_ofList, Finset.mem_coe, List.mem_toFinset, List.mem_filter,
      List.mem_finRange, true_and]
  rw [hset, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]; rfl

private lemma eDegree_ofList {n : ℕ} (L : List (Fin n × Fin n × Fin n))
    (hcover : ∀ v : Fin n, ∃ t ∈ listTris L, v ∈ t) (v : Fin n) :
    (Graph.ofSimpleGraph (ofTriangles (listTris L) hcover).oneSkeleton).eDegree v =
      (degB (hasEdge L) v : ℕ∞) := by
  rw [← Graph.cast_degree_eq (Set.toFinite _), degree_ofList]

private lemma simpleGraph_dist_eq_two {α : Type*} {H : SimpleGraph α} {u w z : α}
    (hne : u ≠ w) (hnadj : ¬ H.Adj u w) (huz : H.Adj u z) (hzw : H.Adj z w) :
    H.dist u w = 2 ∧ H.edist u w = 2 := by
  set G := Graph.ofSimpleGraph H
  obtain ⟨e₁, hl₁⟩ := (Graph.ofSimpleGraph_adj_iff _ _).mpr huz
  obtain ⟨e₂, hl₂⟩ := (Graph.ofSimpleGraph_adj_iff _ _).mpr hzw
  let p : G.Walk u w := .cons e₁ hl₁ (.cons e₂ hl₂ .nil)
  have huV : u ∈ V(G) := by simp [G]
  have hrG : G.Reachable u w := p.reachable huV
  have hle : G.dist u w ≤ 2 := (Graph.dist_le huV p).trans (by simp [p])
  have hpos : 0 < G.dist u w := hrG.pos_dist_of_ne hne
  have hne1 : G.dist u w ≠ 1 := fun h1 ↦
    hnadj ((Graph.ofSimpleGraph_adj_iff _ _).mp (Graph.dist_eq_one_iff_adj.mp h1))
  have hdG : G.dist u w = 2 := by omega
  refine ⟨by rwa [Graph.dist_ofSimpleGraph] at hdG, ?_⟩
  rw [← Graph.edist_ofSimpleGraph, ← hrG.coe_dist_eq_edist, hdG]; rfl

private lemma simpleGraph_edist_lt_two_iff {α : Type*} {H : SimpleGraph α} {u w : α} :
    H.edist u w < 2 ↔ u = w ∨ H.Adj u w := by
  refine ⟨fun hlt ↦ (eq_or_ne u w).imp_right fun hne ↦ ?_, fun h ↦ h.elim (fun he ↦ by simp [he])
    fun hadj ↦ ?_⟩
  · rw [← Graph.ofSimpleGraph_adj_iff, ← Graph.edist_eq_one_iff_adj, Graph.edist_ofSimpleGraph]
    exact le_antisymm (by simpa using hlt)
      (Order.one_le_iff_ne_zero.mpr fun h0 ↦ hne (SimpleGraph.edist_eq_zero_iff.mp h0))
  · have h1 : H.edist u w = 1 := by
      rw [← Graph.edist_ofSimpleGraph, Graph.edist_eq_one_iff_adj, Graph.ofSimpleGraph_adj_iff]
      exact hadj
    rw [h1]; decide

private def walkLenTwoMid {α : Type*} {H : SimpleGraph α} {u w : α} :
    (p : H.Walk u w) → p.length = 2 → {z : α // H.Adj u z ∧ H.Adj z w}
  | .nil, h | .cons _ .nil, h | .cons _ (.cons _ (.cons _ _)), h => absurd h (by simp)
  | .cons h₁ (.cons h₂ .nil), _ => ⟨_, h₁, h₂⟩

private lemma shortestPathCount_ofSimpleGraph_dist_two {α : Type*} (H : SimpleGraph α) {u w : α}
    (hd : H.dist u w = 2) :
    shortestPathCount (Graph.ofSimpleGraph H) u w = ({z : α | H.Adj u z ∧ H.Adj z w}).ncard := by
  rw [shortestPathCount_ofSimpleGraph, hd, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr
    { toFun := fun ⟨p, hp⟩ ↦ walkLenTwoMid p hp
      invFun := fun ⟨z, h₁, h₂⟩ ↦ ⟨.cons h₁ (.cons h₂ .nil), rfl⟩
      left_inv := fun ⟨p, hp⟩ ↦ by
        rcases p with _ | ⟨h₁, _ | ⟨h₂, _ | ⟨_, _⟩⟩⟩ <;> [simp at hp; simp at hp; rfl; simp at hp]
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }

private def octaSortedList : List (Fin 6 × Fin 6 × Fin 6) :=
  [(0, 2, 3), (0, 2, 5), (0, 3, 4), (0, 4, 5), (1, 2, 3), (1, 2, 5), (1, 3, 4), (1, 4, 5)]
private def octaPosList : List (Fin 6 × Fin 6 × Fin 6) :=
  [(0, 2, 3), (0, 3, 4), (0, 4, 5), (0, 5, 2), (1, 3, 2), (1, 4, 3), (1, 5, 4), (1, 2, 5)]

/-- The six-vertex regular octahedron triangulation of the two-dimensional sphere on `Fin 6`,
with antipodal poles `0, 1` and equatorial cycle `2 - 3 - 4 - 5 - 2`. -/
def octahedronComplex : AbstractSimplicialComplex (Fin 6) :=
  ofTriangles {{0, 2, 3}, {0, 3, 4}, {0, 4, 5}, {0, 2, 5},
               {1, 2, 3}, {1, 3, 4}, {1, 4, 5}, {1, 2, 5}} (fun v ↦ by fin_cases v <;> simp)

/-- Explicit description of the simplices of `octahedronComplex`. -/
theorem octahedronComplex_faces :
    octahedronComplex.faces = {σ : Finset (Fin 6) | σ.Nonempty ∧
      ∃ t ∈ ({{0, 2, 3}, {0, 3, 4}, {0, 4, 5}, {0, 2, 5},
              {1, 2, 3}, {1, 3, 4}, {1, 4, 5}, {1, 2, 5}} : Finset (Finset (Fin 6))), σ ⊆ t} :=
  ofTriangles_def _ _

private lemma octahedronComplex_eq_ofList :
    octahedronComplex = ofTriangles (listTris octaSortedList)
      (cover_ofList octaSortedList (by decide)) :=
  ofTriangles_eq_ofList (by ext s; simp [listTris, triFin, octaSortedList]; tauto)

/-- `octahedronComplex` is a triangulation of the two-dimensional sphere. -/
theorem isSphereTriangulation_octahedronComplex : octahedronComplex.IsSphereTriangulation := by
  rw [octahedronComplex_eq_ofList]
  exact isSphereTriangulation_ofSortedList octaSortedList octaPosList
    (cover_ofList octaSortedList (by decide)) (by decide) (by decide) [0, 2, 1, 3, 4, 5]
    (by decide) ![[2, 3, 4, 5], [2, 3, 4, 5], [0, 3, 1, 5], [0, 4, 1, 2], [0, 5, 1, 3],
      [0, 2, 1, 4]] (by decide) (by decide) (by decide)

/-- Every vertex of `octahedronComplex` has extended degree `4` in `K.oneSkeleton`. -/
theorem eDegree_octahedronComplex (v : Fin 6) :
    (Graph.ofSimpleGraph octahedronComplex.oneSkeleton).eDegree v = 4 := by
  rw [octahedronComplex_eq_ofList, eDegree_ofList]
  have h4 : degB (hasEdge octaSortedList) v = 4 := by fin_cases v <;> decide
  rw [h4]; rfl

/-- Antipodal poles `0` and `1` in `octahedronComplex` have graph distance `2`. -/
theorem dist_octahedronComplex_antipodal : octahedronComplex.oneSkeleton.dist 0 1 = 2 := by
  rw [octahedronComplex_eq_ofList]
  refine (simpleGraph_dist_eq_two (z := 2) (by decide) ?_ ?_ ?_).1 <;> (rw [adj_ofList]; decide)

/-- Antipodal poles `0` and `1` in `octahedronComplex` have `4` shortest paths between them. -/
theorem shortestPathCount_octahedronComplex_antipodal :
    shortestPathCount (Graph.ofSimpleGraph octahedronComplex.oneSkeleton) 0 1 = 4 := by
  rw [shortestPathCount_ofSimpleGraph_dist_two octahedronComplex.oneSkeleton
    dist_octahedronComplex_antipodal]
  have hset : {z : Fin 6 | octahedronComplex.oneSkeleton.Adj 0 z ∧
      octahedronComplex.oneSkeleton.Adj z 1} = ↑(({2, 3, 4, 5} : Finset (Fin 6))) := by
    ext z; simp only [Set.mem_ofPred_eq, octahedronComplex_eq_ofList, adj_ofList]
    fin_cases z <;> decide
  rw [hset, Set.ncard_coe_finset]; decide

/-- The regular octahedron (`Δ = 4`, `t = 2`) attains equality in the sphere-triangulation
shortest-path bound (`4 = 4 * 1^(1 / 2)`). -/
theorem octahedronComplex_attains_sphere_bound :
    octahedronComplex.IsSphereTriangulation ∧
    (∀ v : Fin 6, (Graph.ofSimpleGraph octahedronComplex.oneSkeleton).eDegree v ≤ (4 : ℕ∞)) ∧
    1 < octahedronComplex.oneSkeleton.dist 0 1 ∧
    shortestPathCount (Graph.ofSimpleGraph octahedronComplex.oneSkeleton) 0 1 = 4 ∧
    (shortestPathCount (Graph.ofSimpleGraph octahedronComplex.oneSkeleton) 0 1 : ℝ) =
      (4 : ℝ) * (floorCeilProd (4 - 2) : ℝ) ^
        (((octahedronComplex.oneSkeleton.dist 0 1 : ℝ) - 1) / 2) := by
  refine ⟨isSphereTriangulation_octahedronComplex, fun v ↦ (eDegree_octahedronComplex v).le,
    by rw [dist_octahedronComplex_antipodal]; omega,
    shortestPathCount_octahedronComplex_antipodal, ?_⟩
  rw [shortestPathCount_octahedronComplex_antipodal, dist_octahedronComplex_antipodal,
    floorCeilProd_def]; norm_num

private def bipyramidSortedList : List (Fin 7 × Fin 7 × Fin 7) :=
  [(0, 2, 3), (0, 2, 5), (0, 3, 6), (0, 5, 6), (1, 3, 4),
   (1, 3, 6), (1, 4, 5), (1, 5, 6), (2, 3, 4), (2, 4, 5)]
private def bipyramidPosList : List (Fin 7 × Fin 7 × Fin 7) :=
  [(3, 0, 2), (3, 2, 4), (3, 4, 1), (3, 1, 6), (3, 6, 0),
   (5, 2, 0), (5, 4, 2), (5, 1, 4), (5, 6, 1), (5, 0, 6)]

/-- Seven-vertex pentagonal bipyramid triangulation of the two-dimensional sphere on `Fin 7`
(poles `3, 5` of degree `5` over the equatorial `5`-cycle `0 - 2 - 4 - 1 - 6 - 0`). -/
def pentagonalBipyramidComplex : AbstractSimplicialComplex (Fin 7) :=
  ofTriangles {{2, 0, 3}, {2, 3, 4}, {2, 4, 5}, {2, 5, 0}, {1, 3, 4},
               {1, 4, 5}, {1, 5, 6}, {1, 6, 3}, {0, 3, 6}, {0, 6, 5}}
    (fun v ↦ by fin_cases v <;> simp)

/-- Explicit description of the simplices of `pentagonalBipyramidComplex`. -/
theorem pentagonalBipyramidComplex_faces :
    pentagonalBipyramidComplex.faces = {σ : Finset (Fin 7) | σ.Nonempty ∧
      ∃ t ∈ ({{2, 0, 3}, {2, 3, 4}, {2, 4, 5}, {2, 5, 0}, {1, 3, 4},
              {1, 4, 5}, {1, 5, 6}, {1, 6, 3}, {0, 3, 6}, {0, 6, 5}} :
        Finset (Finset (Fin 7))), σ ⊆ t} := ofTriangles_def _ _

private lemma pentagonalBipyramidComplex_eq_ofList :
    pentagonalBipyramidComplex = ofTriangles (listTris bipyramidSortedList)
      (cover_ofList bipyramidSortedList (by decide)) := by
  refine ofTriangles_eq_ofList ?_; ext s
  have h1 : ({2, 0, 3} : Finset (Fin 7)) = {0, 2, 3} := by decide
  have h2 : ({2, 5, 0} : Finset (Fin 7)) = {0, 2, 5} := by decide
  have h3 : ({1, 6, 3} : Finset (Fin 7)) = {1, 3, 6} := by decide
  have h4 : ({0, 6, 5} : Finset (Fin 7)) = {0, 5, 6} := by decide
  rw [h1, h2, h3, h4]; simp [listTris, triFin, bipyramidSortedList]; tauto

/-- `pentagonalBipyramidComplex` is a triangulation of the two-dimensional sphere. -/
theorem isSphereTriangulation_pentagonalBipyramidComplex :
    pentagonalBipyramidComplex.IsSphereTriangulation := by
  rw [pentagonalBipyramidComplex_eq_ofList]
  exact isSphereTriangulation_ofSortedList bipyramidSortedList bipyramidPosList
    (cover_ofList bipyramidSortedList (by decide)) (by decide) (by decide) [3, 0, 5, 2, 4, 1, 6]
    (by decide) ![[2, 3, 6, 5], [3, 4, 5, 6], [0, 3, 4, 5], [0, 2, 4, 1, 6], [2, 3, 1, 5],
      [2, 4, 1, 6, 0], [1, 5, 0, 3]] (by decide) (by decide) (by decide)

/-- Every vertex of `pentagonalBipyramidComplex` has extended degree at most `5`. -/
theorem eDegree_pentagonalBipyramidComplex_le (v : Fin 7) :
    (Graph.ofSimpleGraph pentagonalBipyramidComplex.oneSkeleton).eDegree v ≤ (5 : ℕ∞) := by
  rw [pentagonalBipyramidComplex_eq_ofList, eDegree_ofList]
  exact ENat.natCast_le_natCast.mpr (by fin_cases v <;> decide)

/-- Pole `3` of `pentagonalBipyramidComplex` has exact degree `5`. -/
theorem degree_pentagonalBipyramidComplex_three :
    (Graph.ofSimpleGraph pentagonalBipyramidComplex.oneSkeleton).degree 3 = 5 := by
  rw [pentagonalBipyramidComplex_eq_ofList, degree_ofList]; decide

private lemma dist_edist_pentagonalBipyramidComplex_zero_one :
    pentagonalBipyramidComplex.oneSkeleton.dist 0 1 = 2 ∧
      pentagonalBipyramidComplex.oneSkeleton.edist 0 1 = 2 := by
  rw [pentagonalBipyramidComplex_eq_ofList]
  refine simpleGraph_dist_eq_two (z := 3) (by decide) ?_ ?_ ?_ <;> (rw [adj_ofList]; decide)

/-- Vertices `0` and `1` in `pentagonalBipyramidComplex` have distance `2`. -/
theorem dist_pentagonalBipyramidComplex_zero_one :
    pentagonalBipyramidComplex.oneSkeleton.dist 0 1 = 2 :=
  dist_edist_pentagonalBipyramidComplex_zero_one.1

private lemma edist_pentagonalBipyramidComplex_zero_two :
    pentagonalBipyramidComplex.oneSkeleton.edist 0 2 = 1 := by
  rw [← Graph.edist_ofSimpleGraph, Graph.edist_eq_one_iff_adj, Graph.ofSimpleGraph_adj_iff,
    pentagonalBipyramidComplex_eq_ofList, adj_ofList]; decide

private lemma edist_pentagonalBipyramidComplex_one_two :
    pentagonalBipyramidComplex.oneSkeleton.edist 1 2 = 2 := by
  rw [pentagonalBipyramidComplex_eq_ofList]
  refine (simpleGraph_dist_eq_two (z := 3) (by decide) ?_ ?_ ?_).2 <;> (rw [adj_ofList]; decide)

/-- In `pentagonalBipyramidComplex`, vertex `2` has backward degree `1` toward `0`. -/
theorem towardDegree_pentagonalBipyramidComplex_zero_two :
    towardDegree (Graph.ofSimpleGraph pentagonalBipyramidComplex.oneSkeleton) 0 2 = 1 := by
  rw [towardDegree_ofSimpleGraph, edist_pentagonalBipyramidComplex_zero_two]
  have hset : {w : Fin 7 | pentagonalBipyramidComplex.oneSkeleton.Adj 2 w ∧
      pentagonalBipyramidComplex.oneSkeleton.edist 0 w < 1} = ({0} : Set (Fin 7)) := by
    ext w; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Order.lt_one_iff,
      SimpleGraph.edist_eq_zero_iff, eq_comm (a := (0 : Fin 7)),
      pentagonalBipyramidComplex_eq_ofList, adj_ofList]; fin_cases w <;> decide
  rw [hset, Set.ncard_singleton]

/-- In `pentagonalBipyramidComplex`, vertex `2` has backward degree `3` toward `1`. -/
theorem towardDegree_pentagonalBipyramidComplex_one_two :
    towardDegree (Graph.ofSimpleGraph pentagonalBipyramidComplex.oneSkeleton) 1 2 = 3 := by
  rw [towardDegree_ofSimpleGraph, edist_pentagonalBipyramidComplex_one_two]
  have hset : {w : Fin 7 | pentagonalBipyramidComplex.oneSkeleton.Adj 2 w ∧
      pentagonalBipyramidComplex.oneSkeleton.edist 1 w < 2} =
      ↑(({3, 4, 5} : Finset (Fin 7))) := by
    ext w; simp only [Set.mem_ofPred_eq, simpleGraph_edist_lt_two_iff,
      pentagonalBipyramidComplex_eq_ofList, adj_ofList, Finset.mem_coe, Finset.mem_insert,
      Finset.mem_singleton]; fin_cases w <;> decide
  rw [hset, Set.ncard_coe_finset]; decide

/-- Counterexample showing that in a sphere triangulation of maximum degree `Δ = 5`, a vertex
`v ≠ x, y` that does not lie on a shortest `x`-`y` path can satisfy
`deg_x(v) + deg_y(v) = 4 > Δ - 2`. -/
theorem exists_sphereTriangulation_towardDegree_add_gt_sub_two :
    pentagonalBipyramidComplex.IsSphereTriangulation ∧
    (∀ u : Fin 7, (Graph.ofSimpleGraph pentagonalBipyramidComplex.oneSkeleton).eDegree u ≤
      (5 : ℕ∞)) ∧
    (Graph.ofSimpleGraph pentagonalBipyramidComplex.oneSkeleton).degree 3 = 5 ∧
    pentagonalBipyramidComplex.oneSkeleton.dist 0 1 = 2 ∧
    (2 : Fin 7) ≠ 0 ∧ (2 : Fin 7) ≠ 1 ∧
    pentagonalBipyramidComplex.oneSkeleton.edist 0 2 +
      pentagonalBipyramidComplex.oneSkeleton.edist 2 1 ≠
      pentagonalBipyramidComplex.oneSkeleton.edist 0 1 ∧
    towardDegree (Graph.ofSimpleGraph pentagonalBipyramidComplex.oneSkeleton) 0 2 +
      towardDegree (Graph.ofSimpleGraph pentagonalBipyramidComplex.oneSkeleton) 1 2 = 4 ∧
    5 - 2 < towardDegree (Graph.ofSimpleGraph pentagonalBipyramidComplex.oneSkeleton) 0 2 +
      towardDegree (Graph.ofSimpleGraph pentagonalBipyramidComplex.oneSkeleton) 1 2 := by
  refine ⟨isSphereTriangulation_pentagonalBipyramidComplex,
    eDegree_pentagonalBipyramidComplex_le, degree_pentagonalBipyramidComplex_three,
    dist_pentagonalBipyramidComplex_zero_one, by decide, by decide, ?_, ?_, ?_⟩
  · rw [edist_pentagonalBipyramidComplex_zero_two,
      SimpleGraph.edist_comm.trans edist_pentagonalBipyramidComplex_one_two,
      dist_edist_pentagonalBipyramidComplex_zero_one.2]; decide
  · rw [towardDegree_pentagonalBipyramidComplex_zero_two,
      towardDegree_pentagonalBipyramidComplex_one_two]
  · rw [towardDegree_pentagonalBipyramidComplex_zero_two,
      towardDegree_pentagonalBipyramidComplex_one_two]; omega

end Papers.arxiv_2311_10014

end
