module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eli Berger, Paul Seymour, "Bounded diameter
   tree-decompositions", arXiv:2306.13282, https://arxiv.org/abs/2306.13282v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_13282.MainTheorem
public import Papers.arxiv_2306_13282.QuasiIsometry

import TauCeti.Combinatorics.SimpleGraph.Paths

/-!
# Manning's Bottleneck Criterion and Geodesic Loaded Cycles

This module formalizes the bottleneck-constant theorems from Section 5 of Eli
Berger and Paul Seymour's *Bounded-diameter tree-decompositions* (`arXiv:2306.13282`). All
declarations live in `namespace Papers.arxiv_2306_13282`:

1. **Bottleneck constant lower-bounds $\mathrm{glc}(G)$ (`\label{bottle}`, `main.tex:674–688`)**:
   - `exists_isGeodesicLoadedCycle_of_not_hasBottleneckConstantLe`: whenever
     `¬ HasBottleneckConstantLe G m`, splitting a witnessing even-length geodesic $P_0 : u \to v$
     at distances $m + 1$ on either side of its midpoint $w$ and closing via a bypassed path
     from a distant $u$–$v$ path constructs a simple cycle $C$ and a geodesic subpath $PQ$ of
     length $2(m + 1)$ along $C$ such that $(C, E(PQ))$ is a geodesic loaded cycle.
   - `two_mul_add_one_le_glc_of_not_hasBottleneckConstantLe`,
     `two_mul_bottleneckConstant_le_glc`,
     `two_mul_le_glc_of_bottleneckConstant_eq`, and
     `hasBottleneckConstantLe_div_two_of_glc_le`: $2\,\Delta(G) \le \mathrm{glc}(G)$ in
     $\mathbb{N}_\infty$, and its finite-bound contrapositive $\mathrm{glc}(G) \le k \implies
     \mathrm{HasBottleneckConstantLe}(G, \lfloor k / 2 \rfloor)$.
2. **Bottleneck constant bounds $\mathrm{odw}(G)$ and gives a `(1, 24Δ + 18)`-quasi-isometry
   (`\label{tomanning}`, `main.tex:698–712`)**:
   - `odw_le_four_mul_add_three_of_hasBottleneckConstantLe` and
     `odw_le_four_mul_bottleneckConstant_add_three`: unconditionally for every graph $G$,
     $\mathrm{odw}(G) \le 4\,\Delta(G) + 3$, via `\label{mainthm3}` applied at $d = 4\Delta + 4$
     followed by restricting the load to one length-$(2\Delta + 2)$ geodesic arc.
   - `odw_ne_top_iff_bottleneckConstant_ne_top` and `glc_ne_top_iff_bottleneckConstant_ne_top`:
     exact finiteness equivalences.
   - `Connected.exists_isGraphQuasiIsometry_of_hasBottleneckConstantLe`,
     `Connected.odw_le_and_exists_isGraphQuasiIsometry_of_hasBottleneckConstantLe`, and
     `Connected.odw_le_and_exists_isGraphQuasiIsometry_of_bottleneckConstant_eq`: for connected $G$
     with $\Delta(G) \le \Delta$, $G$ admits a $(1, 24\Delta + 18)$-quasi-isometry to a tree via
     `\label{kerr2}`.
3. **Manning's bottleneck criterion for graphs (`\label{manning2}`, `main.tex:667–672`)**:
   - `IsGraphQuasiIsometry.hasBottleneckConstantLe`,
     `hasBottleneckConstantLe_of_isGraphQuasiIsometry`,
     `exists_isGraphQuasiIsometry_of_hasBottleneckConstantLe`,
     `manning_graph_criterion`,
     `exists_isGraphQuasiIsometry_iff_connected_and_bottleneckConstant_ne_top`, and
     `Connected.exists_isGraphQuasiIsometry_iff_bottleneckConstant_ne_top`: explicit uniform
     quantitative equivalence between admitting an $(L, C)$-quasi-isometry to a tree and being
     connected with bounded bottleneck constant.
4. **Concrete `[Nontrivial]` witnesses**:
   - Tight witnesses on `pathGraph 3`, `cycleGraph 4` (with `bottleneckConstant = 1`), and
     the disconnected counterexample `⊥ : SimpleGraph (Fin 2)`.

## Main declarations (in `Papers.arxiv_2306_13282`)

- `exists_isGeodesicLoadedCycle_of_not_hasBottleneckConstantLe`,
  `two_mul_add_one_le_glc_of_not_hasBottleneckConstantLe`,
  `two_mul_bottleneckConstant_le_glc`,
  `two_mul_le_glc_of_bottleneckConstant_eq`,
  `hasBottleneckConstantLe_div_two_of_glc_le`
- `odw_le_four_mul_add_three_of_hasBottleneckConstantLe`,
  `odw_le_four_mul_bottleneckConstant_add_three`,
  `odw_ne_top_iff_bottleneckConstant_ne_top`,
  `glc_ne_top_iff_bottleneckConstant_ne_top`,
  `Connected.exists_isGraphQuasiIsometry_of_hasBottleneckConstantLe`,
  `Connected.odw_le_and_exists_isGraphQuasiIsometry_of_hasBottleneckConstantLe`,
  `Connected.odw_le_and_exists_isGraphQuasiIsometry_of_bottleneckConstant_eq`
- `IsGraphQuasiIsometry.hasBottleneckConstantLe`,
  `hasBottleneckConstantLe_of_isGraphQuasiIsometry`,
  `exists_isGraphQuasiIsometry_of_hasBottleneckConstantLe`,
  `manning_graph_criterion`,
  `exists_isGraphQuasiIsometry_iff_connected_and_bottleneckConstant_ne_top`,
  `Connected.exists_isGraphQuasiIsometry_iff_bottleneckConstant_ne_top`
- `bottleneck_witness_pathGraph_three`,
  `bottleneck_witness_cycleGraph_four`,
  `bottleneck_witness_bot_fin_two`

## Source correspondence

- `main.tex` (Section 5, lines 674–688):
  `exists_isGeodesicLoadedCycle_of_not_hasBottleneckConstantLe`,
  `two_mul_add_one_le_glc_of_not_hasBottleneckConstantLe`,
  `two_mul_bottleneckConstant_le_glc`,
  `two_mul_le_glc_of_bottleneckConstant_eq`,
  `hasBottleneckConstantLe_div_two_of_glc_le`.
- `main.tex` (Section 5, lines 698–712):
  `odw_le_four_mul_add_three_of_hasBottleneckConstantLe`,
  `odw_le_four_mul_bottleneckConstant_add_three`,
  `odw_ne_top_iff_bottleneckConstant_ne_top`,
  `glc_ne_top_iff_bottleneckConstant_ne_top`,
  `Connected.exists_isGraphQuasiIsometry_of_hasBottleneckConstantLe`,
  `Connected.odw_le_and_exists_isGraphQuasiIsometry_of_hasBottleneckConstantLe`,
  `Connected.odw_le_and_exists_isGraphQuasiIsometry_of_bottleneckConstant_eq`.
- `main.tex` (Section 5, lines 667–672):
  `IsGraphQuasiIsometry.hasBottleneckConstantLe`,
  `hasBottleneckConstantLe_of_isGraphQuasiIsometry`,
  `exists_isGraphQuasiIsometry_of_hasBottleneckConstantLe`,
  `manning_graph_criterion`,
  `exists_isGraphQuasiIsometry_iff_connected_and_bottleneckConstant_ne_top`,
  `Connected.exists_isGraphQuasiIsometry_iff_bottleneckConstant_ne_top`.

## Formalization notes

- In `main.tex` (lines 667–672, and lines
  698–712), both statements omit the hypothesis `G.Connected` for the
  existence of a quasi-isometry from `G` to a tree. Disconnected graphs such as
  `pathGraph 2 ⊕g pathGraph 2` (or `⊥ : SimpleGraph (Fin 2)`) have bottleneck constant `0` and
  `odw ≤ 1`, yet admit no quasi-isometry to any tree (`Counterexamples.lean`). The `odw` bound
  `G.odw ≤ 4 * Δ + 3` holds unconditionally for all graphs, while the quasi-isometry conclusions
  in `\label{tomanning}` and the converse of `\label{manning2}` are stated with `G.Connected`.
- In `\label{manning2}` (lines 668–670), the forward direction holds uniformly for all `L, C : ℝ`
  (without separately requiring `1 ≤ L` or `0 ≤ C` since `IsGraphQuasiIsometry` packs
  `1 ≤ L ∧ 0 ≤ C`), with explicit bottleneck constant `Δ = ⌊3 * L * (L + 2 * C + 1)⌋ / 2`
  (using the sharp `L * (L + 2 * C + 1)` bound from `QuasiIsometry.lean`).
-/

public section

universe u v

namespace Papers.arxiv_2306_13282

open SimpleGraph

/-! ### 1. `\label{bottle}`: Bottleneck Constant Lower-Bounds `glc(G)` -/

section Bottle

private lemma ncard_edges_inter_le_length {V : Type*} {G : SimpleGraph V} {a b c d : V}
    {T : G.Walk a b} {A : G.Walk c d} {F : Finset (Sym2 V)}
    (hsub : ∀ e ∈ T.edges, e ∈ F → e ∈ A.edges) :
    ({e : Sym2 V | e ∈ T.edges} ∩ (F : Set (Sym2 V))).ncard ≤ A.length := by
  classical
  have hset : {e : Sym2 V | e ∈ T.edges} ∩ (F : Set (Sym2 V)) ⊆
      ({e : Sym2 V | e ∈ A.edges} : Set (Sym2 V)) := by
    rintro e ⟨heT, heF⟩
    exact hsub e heT (Finset.mem_coe.mp heF)
  have hA_eq : ({e : Sym2 V | e ∈ A.edges} : Set (Sym2 V)) =
      (A.edges.toFinset : Set (Sym2 V)) := by
    ext e; simp
  have hle : ({e : Sym2 V | e ∈ T.edges} ∩ (F : Set (Sym2 V))).ncard ≤
      ({e : Sym2 V | e ∈ A.edges} : Set (Sym2 V)).ncard :=
    Set.ncard_le_ncard hset (hA_eq ▸ A.edges.toFinset.finite_toSet)
  have hA_le : ({e : Sym2 V | e ∈ A.edges} : Set (Sym2 V)).ncard ≤ A.length := by
    rw [hA_eq, Set.ncard_coe_finset, ← A.length_edges]
    exact List.toFinset_card_le _
  exact hle.trans hA_le

private lemma length_le_ncard_edges_inter {V : Type*} {G : SimpleGraph V} {a b c d : V}
    {T : G.Walk a b} {A : G.Walk c d} (hA : A.IsPath) {F : Finset (Sym2 V)}
    (hAT : ∀ e ∈ A.edges, e ∈ T.edges) (hAF : ∀ e ∈ A.edges, e ∈ F) :
    A.length ≤ ({e : Sym2 V | e ∈ T.edges} ∩ (F : Set (Sym2 V))).ncard := by
  classical
  have hset : ({e : Sym2 V | e ∈ A.edges} : Set (Sym2 V)) ⊆
      {e : Sym2 V | e ∈ T.edges} ∩ (F : Set (Sym2 V)) :=
    fun e he ↦ ⟨hAT e he, Finset.mem_coe.mpr (hAF e he)⟩
  have hA_eq : ({e : Sym2 V | e ∈ A.edges} : Set (Sym2 V)) =
      (A.edges.toFinset : Set (Sym2 V)) := by
    ext e; simp
  have hcard : ({e : Sym2 V | e ∈ A.edges} : Set (Sym2 V)).ncard = A.length := by
    rw [hA_eq, Set.ncard_coe_finset, List.toFinset_card_of_nodup hA.isTrail.edges_nodup,
      A.length_edges]
  exact hcard ▸ Set.ncard_le_ncard hset (F.finite_toSet.subset Set.inter_subset_right)

private lemma bottleneck_prefix_ge {V : Type*} {G : SimpleGraph V} {u v : V} {m₀ Δ : ℕ}
    {P₀ : G.Walk u v} (hP₀_geo : P₀.IsGeodesic) (hP₀_len : P₀.length = 2 * m₀) (hΔ : Δ ≤ m₀) :
    ∀ z ∈ (P₀.take (m₀ - Δ)).support, Δ ≤ G.dist z (P₀.getVert m₀) := by
  intro z hz
  obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hz
  have hk₁ : (P₀.take (m₀ - Δ)).length = m₀ - Δ := by
    rw [Walk.take_length, hP₀_len]
    exact min_eq_left (by omega)
  have hj' : j ≤ m₀ - Δ := by omega
  have hget : (P₀.take (m₀ - Δ)).getVert j = P₀.getVert j := by
    rw [Walk.take_getVert, min_eq_right hj']
  rw [hget]
  have hd := hP₀_geo.dist_getVert (by omega : j ≤ m₀) (by omega : m₀ ≤ P₀.length)
  omega

private lemma bottleneck_suffix_ge {V : Type*} {G : SimpleGraph V} {u v : V} {m₀ Δ : ℕ}
    {P₀ : G.Walk u v} (hP₀_geo : P₀.IsGeodesic) (hP₀_len : P₀.length = 2 * m₀) (hΔ : Δ ≤ m₀) :
    ∀ z ∈ ((P₀.drop (m₀ - Δ)).drop (2 * Δ)).support, Δ ≤ G.dist z (P₀.getVert m₀) := by
  intro z hz
  obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hz
  have htail_len : (P₀.drop (m₀ - Δ)).length = m₀ + Δ := by
    rw [Walk.drop_length, hP₀_len]; omega
  have hQ_len : ((P₀.drop (m₀ - Δ)).drop (2 * Δ)).length = m₀ - Δ := by
    rw [Walk.drop_length, htail_len]; omega
  have hget : ((P₀.drop (m₀ - Δ)).drop (2 * Δ)).getVert j = P₀.getVert (m₀ + Δ + j) := by
    rw [Walk.drop_getVert, Walk.drop_getVert]
    congr 1; omega
  rw [hget, G.dist_comm]
  have hd := hP₀_geo.dist_getVert (by omega : m₀ ≤ m₀ + Δ + j)
    (by omega : m₀ + Δ + j ≤ P₀.length)
  omega

private lemma bottleneck_same_PQ {V : Type*} {G : SimpleGraph V} {C : SimpleCycle G}
    {F : Finset (Sym2 V)} {p q : V} {PQ : G.Walk p q} (hPQ_geo : PQ.IsGeodesic)
    (hPQ_arc : IsCycleArc C PQ) {a b : V} (haPQ : a ∈ PQ.support) (hbPQ : b ∈ PQ.support)
    (hab : a ≠ b) : loadedCycleDist C F a b ≤ G.dist a b := by
  rcases walk_isPath_exists_subwalk_of_mem_support hPQ_geo.isPath haPQ hbPQ with
    ⟨T, hT, hTP⟩ | ⟨T, hT, hTP⟩
  · have hT_arc : IsCycleArc C T :=
      isCycleArc_iff.mpr ⟨hT, hab, fun e he ↦ hPQ_arc.mem_edges (hTP.edges_subset he)⟩
    have hT_geo : T.IsGeodesic := hPQ_geo.subwalk hTP
    have hle := (loadedCycleDist_le_ncard_of_isCycleArc F hT_arc).trans
      (ncard_edges_inter_le_length (A := T) fun _ he _ ↦ he)
    rwa [hT_geo] at hle
  · have hT_arc : IsCycleArc C T :=
      isCycleArc_iff.mpr ⟨hT, hab.symm, fun e he ↦ hPQ_arc.mem_edges (hTP.edges_subset he)⟩
    have hT_geo : T.IsGeodesic := hPQ_geo.subwalk hTP
    have hle := (loadedCycleDist_le_ncard_of_isCycleArc F hT_arc).trans
      (ncard_edges_inter_le_length (A := T) fun _ he _ ↦ he)
    rw [loadedCycleDist_comm, hT_geo, G.dist_comm] at hle
    exact hle

private lemma bottleneck_same_R {V : Type*} {G : SimpleGraph V} {C : SimpleCycle G}
    {F : Finset (Sym2 V)} {p q : V} {PQ R : G.Walk p q} (hR_path : R.IsPath)
    (hR_edges : ∀ e ∈ R.edges, e ∈ C.edges) (hPQ_R_disj : List.Disjoint PQ.edges R.edges)
    (hF_mem : ∀ e : Sym2 V, e ∈ F ↔ e ∈ PQ.edges) {a b : V} (haR : a ∈ R.support)
    (hbR : b ∈ R.support) (hab : a ≠ b) : loadedCycleDist C F a b ≤ G.dist a b := by
  rcases walk_isPath_exists_subwalk_of_mem_support hR_path haR hbR with
    ⟨T, hT, hTR⟩ | ⟨T, hT, hTR⟩
  · have hT_arc : IsCycleArc C T :=
      isCycleArc_iff.mpr ⟨hT, hab, fun e he ↦ hR_edges e (hTR.edges_subset he)⟩
    have hdisj : ∀ e ∈ T.edges, e ∈ F → e ∈ (Walk.nil : G.Walk a a).edges := fun e heT heF ↦
      (hPQ_R_disj ((hF_mem e).mp heF) (hTR.edges_subset heT)).elim
    have hle := (loadedCycleDist_le_ncard_of_isCycleArc F hT_arc).trans
      (ncard_edges_inter_le_length (A := (Walk.nil : G.Walk a a)) hdisj)
    rw [Walk.length_nil] at hle
    omega
  · have hT_arc : IsCycleArc C T :=
      isCycleArc_iff.mpr ⟨hT, hab.symm, fun e he ↦ hR_edges e (hTR.edges_subset he)⟩
    have hdisj : ∀ e ∈ T.edges, e ∈ F → e ∈ (Walk.nil : G.Walk b b).edges := fun e heT heF ↦
      (hPQ_R_disj ((hF_mem e).mp heF) (hTR.edges_subset heT)).elim
    have hle := (loadedCycleDist_le_ncard_of_isCycleArc F hT_arc).trans
      (ncard_edges_inter_le_length (A := (Walk.nil : G.Walk b b)) hdisj)
    rw [loadedCycleDist_comm, Walk.length_nil] at hle
    omega

private lemma bottleneck_cross_left {V : Type*} {G : SimpleGraph V} {C : SimpleCycle G}
    {F : Finset (Sym2 V)} {p q w b : V} {Δ i : ℕ} {PQ R : G.Walk p q} (hΔ : 1 ≤ Δ)
    (hiΔ : i ≤ Δ) (hi : i ≤ PQ.length)
    (hPQ_geo : PQ.IsGeodesic) (hPQ_len : PQ.length = 2 * Δ)
    (hw_eq : PQ.getVert Δ = w) (hdist_pq : G.dist p q = 2 * Δ) (hR_path : R.IsPath)
    (hPQ_arc : IsCycleArc C PQ) (hR_edges : ∀ e ∈ R.edges, e ∈ C.edges)
    (hF_mem : ∀ e : Sym2 V, e ∈ F ↔ e ∈ PQ.edges) (hPQ_R_disj : List.Disjoint PQ.edges R.edges)
    (hPQ_R_inter : ∀ x ∈ PQ.support, x ∈ R.support → x = p ∨ x = q)
    (haPQ : PQ.getVert i ∈ PQ.support) (hbR : b ∈ R.support) (hab : PQ.getVert i ≠ b)
    (hwb : Δ ≤ G.dist w b)
    (htri : G.dist w b ≤ G.dist w (PQ.getVert i) + G.dist (PQ.getVert i) b) :
    loadedCycleDist C F (PQ.getVert i) b ≤ G.dist (PQ.getVert i) b := by
  classical
  let A_P : G.Walk p (PQ.getVert i) := PQ.takeUntil (PQ.getVert i) haPQ
  let A_R : G.Walk p b := R.takeUntil b hbR
  let T : G.Walk (PQ.getVert i) b := A_P.reverse.append A_R
  have hA_P_sub : A_P.IsSubwalk PQ := PQ.isSubwalk_takeUntil haPQ
  have hA_R_sub : A_R.IsSubwalk R := R.isSubwalk_takeUntil hbR
  have hA_P_geo : A_P.IsGeodesic := hPQ_geo.subwalk hA_P_sub
  have hA_P_len : A_P.length = i := by
    rw [hA_P_geo]; simpa using hPQ_geo.dist_getVert (Nat.zero_le i) hi
  have hT_path : T.IsPath := by
    refine walk_isPath_append_of_inter_eq (hPQ_arc.isPath.takeUntil haPQ).reverse
      (hR_path.takeUntil hbR) fun z hzP hzR ↦ ?_
    have hzPQ : z ∈ PQ.support := hA_P_sub.support_subset (by simpa [A_P] using hzP)
    have hzR' : z ∈ R.support := hA_R_sub.support_subset hzR
    rcases hPQ_R_inter z hzPQ hzR' with hzp | hzq
    · exact hzp
    · exfalso
      have hqP : q ∈ A_P.support := (congrArg (· ∈ A_P.support) hzq).mp (by simpa [A_P] using hzP)
      have hsub := A_P.isSubwalk_takeUntil hqP
      have hz_geo : (A_P.takeUntil q hqP).IsGeodesic := hA_P_geo.subwalk hsub
      have hle_len := A_P.length_takeUntil_le_length hqP
      rw [hz_geo, hdist_pq] at hle_len
      omega
  have hT_arc : IsCycleArc C T := by
    refine isCycleArc_iff.mpr ⟨hT_path, hab, fun e he ↦ ?_⟩
    rw [Walk.edges_append, List.mem_append, Walk.edges_reverse, List.mem_reverse] at he
    exact he.elim (fun heP ↦ hPQ_arc.mem_edges (hA_P_sub.edges_subset heP))
      (fun heR ↦ hR_edges e (hA_R_sub.edges_subset heR))
  have hle_T : loadedCycleDist C F (PQ.getVert i) b ≤ A_P.length := by
    refine (loadedCycleDist_le_ncard_of_isCycleArc F hT_arc).trans
      (ncard_edges_inter_le_length fun e heT heF ↦ ?_)
    rw [Walk.edges_append, List.mem_append, Walk.edges_reverse, List.mem_reverse] at heT
    exact heT.resolve_right fun heR ↦
      hPQ_R_disj ((hF_mem e).mp heF) (hA_R_sub.edges_subset heR)
  have hwa : G.dist w (PQ.getVert i) = Δ - i := by
    rw [← hw_eq, G.dist_comm]
    exact hPQ_geo.dist_getVert hiΔ (by omega : Δ ≤ PQ.length)
  omega

private lemma bottleneck_cross_right {V : Type*} {G : SimpleGraph V} {C : SimpleCycle G}
    {F : Finset (Sym2 V)} {p q w b : V} {Δ i : ℕ} {PQ R : G.Walk p q} (hΔ : 1 ≤ Δ)
    (hΔi : Δ ≤ i) (hi : i ≤ PQ.length)
    (hPQ_geo : PQ.IsGeodesic) (hPQ_len : PQ.length = 2 * Δ)
    (hw_eq : PQ.getVert Δ = w) (hq_eq : q = PQ.getVert (2 * Δ)) (hdist_pq : G.dist p q = 2 * Δ)
    (hR_path : R.IsPath) (hPQ_arc : IsCycleArc C PQ) (hR_edges : ∀ e ∈ R.edges, e ∈ C.edges)
    (hF_mem : ∀ e : Sym2 V, e ∈ F ↔ e ∈ PQ.edges) (hPQ_R_disj : List.Disjoint PQ.edges R.edges)
    (hPQ_R_inter : ∀ x ∈ PQ.support, x ∈ R.support → x = p ∨ x = q)
    (haPQ : PQ.getVert i ∈ PQ.support) (hbR : b ∈ R.support) (hab : PQ.getVert i ≠ b)
    (hwb : Δ ≤ G.dist w b)
    (htri : G.dist w b ≤ G.dist w (PQ.getVert i) + G.dist (PQ.getVert i) b) :
    loadedCycleDist C F (PQ.getVert i) b ≤ G.dist (PQ.getVert i) b := by
  classical
  let B_P : G.Walk (PQ.getVert i) q := PQ.dropUntil (PQ.getVert i) haPQ
  let B_R : G.Walk b q := R.dropUntil b hbR
  let T : G.Walk (PQ.getVert i) b := B_P.append B_R.reverse
  have hB_P_sub : B_P.IsSubwalk PQ := PQ.isSubwalk_dropUntil haPQ
  have hB_R_sub : B_R.IsSubwalk R := R.isSubwalk_dropUntil hbR
  have hB_P_geo : B_P.IsGeodesic := hPQ_geo.subwalk hB_P_sub
  have hB_P_len : B_P.length = 2 * Δ - i := by
    have hd := hPQ_geo.dist_getVert (by omega : i ≤ 2 * Δ) (by omega : 2 * Δ ≤ PQ.length)
    rw [hB_P_geo]
    rwa [← hq_eq] at hd
  have hT_path : T.IsPath := by
    refine walk_isPath_append_of_inter_eq (hPQ_arc.isPath.dropUntil haPQ)
      (hR_path.dropUntil hbR).reverse fun z hzP hzR ↦ ?_
    have hzPQ : z ∈ PQ.support := hB_P_sub.support_subset hzP
    have hzR' : z ∈ R.support := hB_R_sub.support_subset (by simpa [B_R] using hzR)
    rcases hPQ_R_inter z hzPQ hzR' with hzp | hzq
    · exfalso
      have hp_B : p ∈ B_P.support := hzp ▸ hzP
      have hp_geo := hB_P_geo.subwalk (B_P.isSubwalk_dropUntil hp_B)
      have hle_len := B_P.length_dropUntil_le_length hp_B
      rw [hp_geo, hdist_pq] at hle_len
      omega
    · exact hzq
  have hT_arc : IsCycleArc C T := by
    refine isCycleArc_iff.mpr ⟨hT_path, hab, fun e he ↦ ?_⟩
    rw [Walk.edges_append, List.mem_append, Walk.edges_reverse, List.mem_reverse] at he
    exact he.elim (fun heP ↦ hPQ_arc.mem_edges (hB_P_sub.edges_subset heP))
      (fun heR ↦ hR_edges e (hB_R_sub.edges_subset heR))
  have hle_T : loadedCycleDist C F (PQ.getVert i) b ≤ B_P.length := by
    refine (loadedCycleDist_le_ncard_of_isCycleArc F hT_arc).trans
      (ncard_edges_inter_le_length fun e heT heF ↦ ?_)
    rw [Walk.edges_append, List.mem_append, Walk.edges_reverse, List.mem_reverse] at heT
    exact heT.resolve_right fun heR ↦
      hPQ_R_disj ((hF_mem e).mp heF) (hB_R_sub.edges_subset heR)
  have hwa : G.dist w (PQ.getVert i) = i - Δ := by
    rw [← hw_eq]; exact hPQ_geo.dist_getVert hΔi hi
  omega

private lemma bottleneck_isGeodesicLoadedCycle {V : Type*} {G : SimpleGraph V}
    {p q w : V} {Δ : ℕ} (hΔ : 1 ≤ Δ) {W : G.Walk p p} (hW_cyc : W.IsCycle)
    {PQ R : G.Walk p q} (hW_eq : W = PQ.append R.reverse) {F : Finset (Sym2 V)}
    (hPQ_geo : PQ.IsGeodesic) (hPQ_len : PQ.length = 2 * Δ)
    (hw_eq : PQ.getVert Δ = w) (hq_eq : q = PQ.getVert (2 * Δ)) (hdist_pq : G.dist p q = 2 * Δ)
    (hR_path : R.IsPath) (hPQ_arc : IsCycleArc (SimpleCycle.ofWalk W hW_cyc) PQ)
    (hF_mem : ∀ e : Sym2 V, e ∈ F ↔ e ∈ PQ.edges) (hPQ_R_disj : List.Disjoint PQ.edges R.edges)
    (hPQ_R_inter : ∀ x ∈ PQ.support, x ∈ R.support → x = p ∨ x = q)
    (hR_ge : ∀ z ∈ R.support, Δ ≤ G.dist z w) :
    IsGeodesicLoadedCycle G (SimpleCycle.ofWalk W hW_cyc) F := by
  classical
  let C := SimpleCycle.ofWalk W hW_cyc
  have hR_edges : ∀ e ∈ R.edges, e ∈ C.edges := fun e he ↦
    (SimpleCycle.mem_edges_ofWalk_iff W hW_cyc e).mpr (by simp [hW_eq, he])
  rw [isGeodesicLoadedCycle_iff_dist]
  refine ⟨fun e he ↦ hPQ_arc.mem_edges ((hF_mem e).mp he), fun x hx y hy ↦ ?_⟩
  by_cases hxy : x = y
  · subst hxy; simp
  · have hx_cases : x ∈ PQ.support ∨ x ∈ R.support := by
      have hxW := (mem_cycleVerts_ofWalk_iff W hW_cyc).mp hx
      simpa [hW_eq] using hxW
    have hy_cases : y ∈ PQ.support ∨ y ∈ R.support := by
      have hyW := (mem_cycleVerts_ofWalk_iff W hW_cyc).mp hy
      simpa [hW_eq] using hyW
    have hcross : ∀ {a b : V}, a ∈ PQ.support → b ∈ R.support → a ≠ b →
        loadedCycleDist C F a b ≤ G.dist a b := by
      intro a b haPQ hbR hab
      obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp haPQ
      have hreach_wa : G.Reachable w (PQ.getVert i) := by
        rw [← hw_eq]
        exact ⟨(PQ.takeUntil (PQ.getVert Δ) (PQ.getVert_mem_support _)).reverse.append
          (PQ.takeUntil (PQ.getVert i) haPQ)⟩
      have htri := hreach_wa.dist_triangle_left b
      have hwb : Δ ≤ G.dist w b := by rw [G.dist_comm]; exact hR_ge b hbR
      rcases le_total i Δ with hiΔ | hΔi
      · exact bottleneck_cross_left hΔ hiΔ hi hPQ_geo hPQ_len hw_eq hdist_pq hR_path hPQ_arc
          hR_edges hF_mem hPQ_R_disj hPQ_R_inter haPQ hbR hab hwb htri
      · exact bottleneck_cross_right hΔ hΔi hi hPQ_geo hPQ_len hw_eq hq_eq hdist_pq hR_path
          hPQ_arc hR_edges hF_mem hPQ_R_disj hPQ_R_inter haPQ hbR hab hwb htri
    rcases hx_cases with hxPQ | hxR <;> rcases hy_cases with hyPQ | hyR
    · exact bottleneck_same_PQ hPQ_geo hPQ_arc hxPQ hyPQ hxy
    · exact hcross hxPQ hyR hxy
    · rw [loadedCycleDist_comm, G.dist_comm]; exact hcross hyPQ hxR (Ne.symm hxy)
    · exact bottleneck_same_R hR_path hR_edges hPQ_R_disj hF_mem hxR hyR hxy

/-- **Constructive core of `\label{bottle}` (`main.tex:674–688`)**:
If `¬ HasBottleneckConstantLe G m`, then there exist a simple cycle `C` of `G` and a geodesic
arc `PQ : G.Walk p q` along `C` of length `2 * (m + 1)` such that `(C, E(PQ))` is a geodesic
loaded cycle of load `2 * (m + 1)` in `G`. -/
theorem exists_isGeodesicLoadedCycle_of_not_hasBottleneckConstantLe
    {V : Type*} {G : SimpleGraph V} {m : ℕ} (hnot : ¬ HasBottleneckConstantLe G m) :
    ∃ (C : SimpleCycle G) (F : Finset (Sym2 V)) (p q : V) (PQ : G.Walk p q),
      PQ.IsGeodesic ∧ PQ.length = 2 * (m + 1) ∧ IsCycleArc C PQ ∧
        (∀ e : Sym2 V, e ∈ F ↔ e ∈ PQ.edges) ∧ F.card = 2 * (m + 1) ∧
        IsGeodesicLoadedCycle G C F := by
  classical
  rw [hasBottleneckConstantLe_iff_dist] at hnot
  push Not at hnot
  obtain ⟨u, v, P₀, m₀, hP₀_geo, hP₀_len, S, _, hS_dist⟩ := hnot
  let Δ : ℕ := m + 1
  have hΔ_pos : 1 ≤ Δ := Nat.succ_pos m
  let w : V := P₀.getVert m₀
  have hS_ge : ∀ z ∈ S.support, Δ ≤ G.dist z w := fun z hz ↦ hS_dist z hz
  have hm₀_ge : Δ ≤ m₀ := by
    have hdist_uw : G.dist u w = m₀ := by
      simpa [w] using hP₀_geo.dist_getVert (Nat.zero_le m₀) (by omega : m₀ ≤ P₀.length)
    have hsu := hS_ge u S.start_mem_support
    omega
  let k₁ : ℕ := m₀ - Δ
  let P_prefix : G.Walk u (P₀.getVert k₁) := P₀.take k₁
  let P_tail : G.Walk (P₀.getVert k₁) v := P₀.drop k₁
  let p : V := P₀.getVert k₁
  let PQ : G.Walk p (P_tail.getVert (2 * Δ)) := P_tail.take (2 * Δ)
  let q : V := P_tail.getVert (2 * Δ)
  let Q_suffix : G.Walk q v := P_tail.drop (2 * Δ)
  have hP_tail_len : P_tail.length = m₀ + Δ := by rw [Walk.drop_length, hP₀_len]; omega
  have hPQ_sub : PQ.IsSubwalk P₀ := (P_tail.isSubwalk_take (2 * Δ)).trans (P₀.isSubwalk_drop k₁)
  have hPQ_geo : PQ.IsGeodesic := hP₀_geo.subwalk hPQ_sub
  have hPQ_path : PQ.IsPath := hPQ_geo.isPath
  have hPQ_len : PQ.length = 2 * Δ := by
    rw [Walk.take_length, hP_tail_len]; exact min_eq_left (by omega)
  have hPQ_getVert : ∀ i : ℕ, i ≤ 2 * Δ → PQ.getVert i = P₀.getVert (k₁ + i) := fun i hi ↦ by
    change (P_tail.take (2 * Δ)).getVert i = P₀.getVert (k₁ + i)
    rw [Walk.take_getVert, min_eq_right hi, Walk.drop_getVert]
  have hw_eq : PQ.getVert Δ = w := by
    rw [hPQ_getVert Δ (by omega), show k₁ + Δ = m₀ by omega]
  have hq_eq : q = PQ.getVert (2 * Δ) := by
    change P_tail.getVert (2 * Δ) = (P_tail.take (2 * Δ)).getVert (2 * Δ)
    rw [Walk.take_getVert, min_self]
  have hdist_pq : G.dist p q = 2 * Δ := by rw [← hPQ_geo, hPQ_len]
  have hp_ne_q : p ≠ q := fun h ↦ by rw [h, dist_self] at hdist_pq; omega
  let R₀ : G.Walk p q := (P_prefix.reverse.append S).append Q_suffix.reverse
  let R : G.Walk p q := R₀.bypass
  have hR_path : R.IsPath := R₀.bypass_isPath
  have hR_ge : ∀ z ∈ R.support, Δ ≤ G.dist z w := by
    intro z hz
    have hz₀ := R₀.support_bypass_subset_support hz
    rw [Walk.mem_support_append_iff, Walk.mem_support_append_iff,
      Walk.support_reverse, List.mem_reverse, Walk.support_reverse, List.mem_reverse] at hz₀
    rcases hz₀ with (hzP | hzS) | hzQ
    · exact bottleneck_prefix_ge hP₀_geo hP₀_len hm₀_ge z hzP
    · exact hS_ge z hzS
    · exact bottleneck_suffix_ge hP₀_geo hP₀_len hm₀_ge z hzQ
  have hPQ_R_inter : ∀ x ∈ PQ.support, x ∈ R.support → x = p ∨ x = q := by
    intro x hxPQ hxR
    obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hxPQ
    have hxw := hR_ge (PQ.getVert i) hxR
    have hi2 : i ≤ 2 * Δ := by omega
    rcases le_total i Δ with hiΔ | hΔi
    · have hd := hPQ_geo.dist_getVert hiΔ (by omega : Δ ≤ PQ.length)
      rw [hw_eq] at hd
      obtain rfl : i = 0 := by omega
      exact Or.inl PQ.getVert_zero
    · have hd := hPQ_geo.dist_getVert hΔi hi
      rw [hw_eq, G.dist_comm] at hd
      obtain rfl : i = 2 * Δ := by omega
      exact Or.inr hq_eq.symm
  let W : G.Walk p p := PQ.append R.reverse
  have htail_disj : PQ.support.tail.Disjoint R.reverse.support.tail := by
    intro z hzPQ hzR
    have hzp : z ≠ p := fun h ↦ hPQ_path.start_notMem_tail_support (h ▸ hzPQ)
    have hzq : z ≠ q := fun h ↦ hR_path.reverse.start_notMem_tail_support (h ▸ hzR)
    have hzR' : z ∈ R.support := by simpa using List.mem_of_mem_tail hzR
    rcases hPQ_R_inter z (List.mem_of_mem_tail hzPQ) hzR' with rfl | rfl
    · exact hzp rfl
    · exact hzq rfl
  have hW_cyc : W.IsCycle := hPQ_path.isCycle_append hR_path.reverse htail_disj (Or.inl (by omega))
  have hPQ_R_disj : List.Disjoint PQ.edges R.edges := fun e hePQ heR ↦
    hPQ_path.disjoint_edges_of_disjoint_support htail_disj (by omega) hePQ (by simpa using heR)
  let C : SimpleCycle G := SimpleCycle.ofWalk W hW_cyc
  let F : Finset (Sym2 V) := PQ.edges.toFinset
  have hPQ_arc : IsCycleArc C PQ :=
    isCycleArc_iff.mpr ⟨hPQ_path, hp_ne_q, fun e he ↦
      (SimpleCycle.mem_edges_ofWalk_iff W hW_cyc e).mpr (by simp [W, he])⟩
  have hF_mem : ∀ e : Sym2 V, e ∈ F ↔ e ∈ PQ.edges := fun e ↦ by simp [F]
  have hF_card : F.card = 2 * Δ := by
    rw [show F = PQ.edges.toFinset from rfl,
      List.toFinset_card_of_nodup hPQ_path.isTrail.edges_nodup, PQ.length_edges, hPQ_len]
  have hgeo_cyc : IsGeodesicLoadedCycle G C F :=
    bottleneck_isGeodesicLoadedCycle hΔ_pos hW_cyc rfl hPQ_geo hPQ_len hw_eq hq_eq hdist_pq hR_path
      hPQ_arc hF_mem hPQ_R_disj hPQ_R_inter hR_ge
  exact ⟨C, F, p, q, PQ, hPQ_geo, hPQ_len, hPQ_arc, hF_mem, hF_card, hgeo_cyc⟩

/-- Quantitative contrapositive of `\label{bottle}`: if `¬ HasBottleneckConstantLe G m`, then
`2 * (m + 1) ≤ glc G`. -/
theorem two_mul_add_one_le_glc_of_not_hasBottleneckConstantLe
    {V : Type*} {G : SimpleGraph V} {m : ℕ} (hnot : ¬ HasBottleneckConstantLe G m) :
    ((2 * (m + 1) : ℕ) : ℕ∞) ≤ glc G := by
  obtain ⟨C, F, _, _, _, _, _, _, _, hcard, hgeo⟩ :=
    exists_isGeodesicLoadedCycle_of_not_hasBottleneckConstantLe hnot
  have hle := le_glc_of_isGeodesicLoadedCycle hgeo
  rwa [hcard] at hle

/-- **Lemma `\label{bottle}` (`main.tex:674–688`)**: For every simple graph `G`,
`2 * bottleneckConstant G ≤ glc G` in `ℕ∞` (including the degenerate case
`bottleneckConstant G = ⊤`, which forces `glc G = ⊤`). -/
theorem two_mul_bottleneckConstant_le_glc {V : Type*} (G : SimpleGraph V) :
    2 * bottleneckConstant G ≤ glc G := by
  cases h : bottleneckConstant G with
  | top =>
    have hglc_top : glc G = ⊤ := by
      by_contra hne
      have hnot : ¬ HasBottleneckConstantLe G (glc G).toNat := by
        intro hle
        have hb := (bottleneckConstant_le_natCast_iff G (glc G).toNat).mpr hle
        rw [h] at hb
        exact ENat.natCast_ne_top _ (top_unique hb)
      have hle := two_mul_add_one_le_glc_of_not_hasBottleneckConstantLe hnot
      have hcoe : (((glc G).toNat : ℕ) : ℕ∞) = glc G := ENat.natCast_toNat hne
      have hnat : 2 * ((glc G).toNat + 1) ≤ (glc G).toNat :=
        Nat.cast_le.mp (hle.trans_eq hcoe.symm)
      omega
    rw [hglc_top]
    exact le_top
  | coe Δ =>
    rcases Δ with _ | m
    · simp
    · have hnot : ¬ HasBottleneckConstantLe G m := by
        intro hle
        have hb := (bottleneckConstant_le_natCast_iff G m).mpr hle
        rw [h, Nat.cast_le] at hb
        omega
      have hle := two_mul_add_one_le_glc_of_not_hasBottleneckConstantLe hnot
      have hcoe : (2 : ℕ∞) * ((m + 1 : ℕ) : ℕ∞) = ((2 * (m + 1) : ℕ) : ℕ∞) := by
        push_cast; rfl
      exact hcoe ▸ hle

/-- Exact finite-constant wording of `\label{bottle}` (`main.tex:675`): if `G` has bottleneck
constant `Δ`, then `2 * Δ ≤ glc G`. -/
theorem two_mul_le_glc_of_bottleneckConstant_eq {V : Type*} {G : SimpleGraph V} {Δ : ℕ}
    (h : bottleneckConstant G = (Δ : ℕ∞)) : ((2 * Δ : ℕ) : ℕ∞) ≤ glc G := by
  have hle := two_mul_bottleneckConstant_le_glc G
  rw [h] at hle
  simpa using hle

/-- Contrapositive upper bound from `\label{bottle}`: if `glc G ≤ k`, then `G` has bottleneck
constant at most `k / 2`. -/
theorem hasBottleneckConstantLe_div_two_of_glc_le {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (h : glc G ≤ (k : ℕ∞)) : HasBottleneckConstantLe G (k / 2) := by
  by_contra hnot
  have hle := two_mul_add_one_le_glc_of_not_hasBottleneckConstantLe hnot
  have hnat : 2 * (k / 2 + 1) ≤ k := Nat.cast_le.mp (hle.trans h)
  omega

end Bottle

/-! ### 2. `\label{tomanning}`: Bottleneck Constant Bounds `odw(G)` and Quasi-Isometry -/

section ToManning

private lemma exists_mem_edges_of_not_nil {V : Type*} {G : SimpleGraph V} {a b : V}
    (W : G.Walk a b) (hW : ¬ W.Nil) : ∃ e, e ∈ W.edges :=
  List.exists_mem_of_ne_nil _ <| List.ne_nil_of_length_pos <| by
    rw [W.length_edges]
    exact W.not_nil_iff_lt_length.mp hW

private lemma tomanning_mid_loadedCycleDist_ge {V : Type*} {G : SimpleGraph V}
    {C : SimpleCycle G} {F' : Finset (Sym2 V)} {u p z : V} {Δ : ℕ} {P R : G.Walk u p}
    (hP_geo : P.IsGeodesic) (hP_len' : P.length = 2 * Δ + 2) (hP_arc : IsCycleArc C P)
    (hR_arc : IsCycleArc C R) (hdisj : Disjoint {e : Sym2 V | e ∈ P.edges} {e | e ∈ R.edges})
    (hinter : {v : V | v ∈ P.support} ∩ {v | v ∈ R.support} = {u, p})
    (hF'_mem : ∀ e ∈ P.edges, e ∈ F') (hzR : z ∈ R.support)
    (hzw_ne : z ≠ P.getVert (Δ + 1)) :
    Δ + 1 ≤ loadedCycleDist C F' z (P.getVert (Δ + 1)) := by
  classical
  let w : V := P.getVert (Δ + 1)
  have hdist_up : G.dist u p = 2 * Δ + 2 := by rw [← hP_geo, hP_len']
  let P₁ : G.Walk u w := P.take (Δ + 1)
  let P₂ : G.Walk w p := P.drop (Δ + 1)
  have hP₁_sub : P₁.IsSubwalk P := P.isSubwalk_take (Δ + 1)
  have hP₂_sub : P₂.IsSubwalk P := P.isSubwalk_drop (Δ + 1)
  have hP₁_geo : P₁.IsGeodesic := hP_geo.subwalk hP₁_sub
  have hP₂_geo : P₂.IsGeodesic := hP_geo.subwalk hP₂_sub
  have hP₁_len : P₁.length = Δ + 1 := by
    rw [Walk.take_length, hP_len']; exact min_eq_left (by omega)
  have hP₂_len : P₂.length = Δ + 1 := by rw [Walk.drop_length, hP_len']; omega
  let R₁ : G.Walk u z := R.takeUntil z hzR
  let R₂ : G.Walk z p := R.dropUntil z hzR
  have hR₁_sub : R₁.IsSubwalk R := R.isSubwalk_takeUntil hzR
  have hR₂_sub : R₂.IsSubwalk R := R.isSubwalk_dropUntil hzR
  let A₁ : G.Walk z w := R₁.reverse.append P₁
  let A₂ : G.Walk z w := R₂.append P₂.reverse
  have hA₁_path : A₁.IsPath := by
    refine walk_isPath_append_of_inter_eq (hR_arc.isPath.takeUntil hzR).reverse hP₁_geo.isPath
      fun x hxR hxP ↦ ?_
    have hxR' : x ∈ R.support := hR₁_sub.support_subset (by simpa [R₁] using hxR)
    have hxP' : x ∈ P.support := hP₁_sub.support_subset hxP
    rcases (hinter ▸ ⟨hxP', hxR'⟩ : x ∈ ({u, p} : Set V)) with rfl | hxp
    · rfl
    · exfalso
      have hp_mem : p ∈ P₁.support := hxp ▸ hxP
      have hle := P₁.length_takeUntil_le_length hp_mem
      have hux : (P₁.takeUntil p hp_mem).IsGeodesic :=
        hP₁_geo.subwalk (P₁.isSubwalk_takeUntil hp_mem)
      rw [hux] at hle; omega
  have hA₂_path : A₂.IsPath := by
    refine walk_isPath_append_of_inter_eq (hR_arc.isPath.dropUntil hzR) hP₂_geo.isPath.reverse
      fun x hxR hxP ↦ ?_
    have hxR' : x ∈ R.support := hR₂_sub.support_subset hxR
    have hxP' : x ∈ P.support := hP₂_sub.support_subset (by simpa [P₂] using hxP)
    rcases (hinter ▸ ⟨hxP', hxR'⟩ : x ∈ ({u, p} : Set V)) with hxu | rfl
    · exfalso
      have hP₂_mem : u ∈ P₂.support := hxu ▸ (by simpa [P₂] using hxP)
      have hle := P₂.length_dropUntil_le_length hP₂_mem
      have hux : (P₂.dropUntil u hP₂_mem).IsGeodesic :=
        hP₂_geo.subwalk (P₂.isSubwalk_dropUntil hP₂_mem)
      rw [hux] at hle; omega
    · rfl
  have hA₁_arc : IsCycleArc C A₁ := by
    refine isCycleArc_iff.mpr ⟨hA₁_path, hzw_ne, fun e he ↦ ?_⟩
    rw [Walk.edges_append, List.mem_append, Walk.edges_reverse, List.mem_reverse] at he
    exact he.elim (fun heR ↦ hR_arc.mem_edges (hR₁_sub.edges_subset heR))
      (fun heP ↦ hP_arc.mem_edges (hP₁_sub.edges_subset heP))
  have hA₂_arc : IsCycleArc C A₂ := by
    refine isCycleArc_iff.mpr ⟨hA₂_path, hzw_ne, fun e he ↦ ?_⟩
    rw [Walk.edges_append, List.mem_append, Walk.edges_reverse, List.mem_reverse] at he
    exact he.elim (fun heR ↦ hR_arc.mem_edges (hR₂_sub.edges_subset heR))
      (fun heP ↦ hP_arc.mem_edges (hP₂_sub.edges_subset heP))
  have hP₁_P₂_disj : List.Disjoint P₁.edges P₂.edges := by
    have hnd : (P₁.edges ++ P₂.edges).Nodup := by
      change ((P.take (Δ + 1)).edges ++ (P.drop (Δ + 1)).edges).Nodup
      rw [← Walk.edges_append, Walk.append_take_drop_eq]
      exact hP_geo.isPath.isTrail.edges_nodup
    exact List.disjoint_of_nodup_append hnd
  have hA₁_ne_A₂ : A₁ ≠ A₂ := by
    intro heq
    have hnot_nil : ¬ P₁.Nil := by rw [Walk.not_nil_iff_lt_length, hP₁_len]; omega
    obtain ⟨e₀, he₀⟩ := exists_mem_edges_of_not_nil P₁ hnot_nil
    have heA₁ : e₀ ∈ A₁.edges := by simp [A₁, he₀]
    rw [heq] at heA₁
    simp only [A₂, Walk.edges_append, List.mem_append, Walk.edges_reverse, List.mem_reverse]
      at heA₁
    rcases heA₁ with heR₂ | heP₂
    · exact Set.disjoint_left.mp hdisj (hP₁_sub.edges_subset he₀) (hR₂_sub.edges_subset heR₂)
    · exact hP₁_P₂_disj he₀ heP₂
  obtain ⟨B₁, B₂, hB₁, hB₂, _, _, _, _, _, hB_uniq⟩ :=
    exists_compl_arc C hA₁_arc.start_mem_cycleVerts hA₁_arc.end_mem_cycleVerts hzw_ne
  have hmin_eq : loadedCycleDist C F' z w =
      min ({e : Sym2 V | e ∈ A₁.edges} ∩ (F' : Set (Sym2 V))).ncard
        ({e : Sym2 V | e ∈ A₂.edges} ∩ (F' : Set (Sym2 V))).ncard := by
    rw [loadedCycleDist_eq_min_of_arcs C F' hB₁ hB₂ hB_uniq]
    rcases hB_uniq A₁ hA₁_arc with h1 | h1 <;> rcases hB_uniq A₂ hA₂_arc with h2 | h2
    · exact (hA₁_ne_A₂ (h1.trans h2.symm)).elim
    · rw [← h1, ← h2]
    · rw [← h1, ← h2, min_comm]
    · exact (hA₁_ne_A₂ (h1.trans h2.symm)).elim
  have hle_A₁ : Δ + 1 ≤ ({e : Sym2 V | e ∈ A₁.edges} ∩ (F' : Set (Sym2 V))).ncard := by
    rw [← hP₁_len]
    exact length_le_ncard_edges_inter hP₁_geo.isPath
      (fun e he ↦ by simp [A₁, he]) (fun e he ↦ hF'_mem e (hP₁_sub.edges_subset he))
  have hle_A₂ : Δ + 1 ≤ ({e : Sym2 V | e ∈ A₂.edges} ∩ (F' : Set (Sym2 V))).ncard := by
    rw [← hP₂_len]
    exact length_le_ncard_edges_inter hP₂_geo.isPath
      (fun e he ↦ by simp [A₂, he]) (fun e he ↦ hF'_mem e (hP₂_sub.edges_subset he))
  change Δ + 1 ≤ loadedCycleDist C F' z w
  omega

/-- **First conclusion of `\label{tomanning}` (`main.tex:698–711`)**:
Unconditionally for every simple graph `G` with `HasBottleneckConstantLe G Δ`,
`G.odw ≤ 4 * Δ + 3`. -/
theorem odw_le_four_mul_add_three_of_hasBottleneckConstantLe {V : Type u} {G : SimpleGraph V}
    {Δ : ℕ} (hΔ : HasBottleneckConstantLe G Δ) :
    G.odw ≤ ((4 * Δ + 3 : ℕ) : ℕ∞) := by
  classical
  by_contra hnot
  have hodw : ((4 * Δ + 4 : ℕ) : ℕ∞) ≤ G.odw := by
    cases h : G.odw with
    | top => exact le_top
    | coe n =>
      rw [h] at hnot
      rw [Nat.cast_le] at hnot ⊢
      omega
  obtain ⟨C, F, u, p, _, _, P, _, hP_geo, _, hP_len, _, hP_arc, _, _, hF_mem, _, hgeo⟩ :=
    exists_isGeodesicLoadedCycle_of_le_odw (G := G) (d := 4 * Δ + 4) (by omega) hodw
  have hP_len' : P.length = 2 * Δ + 2 := by rw [hP_len]; omega
  let F' : Finset (Sym2 V) := P.edges.toFinset
  have hF'_sub : F' ⊆ F := fun e he ↦ (hF_mem e).mpr (Or.inl (List.mem_toFinset.mp he))
  have hgeo' : IsGeodesicLoadedCycle G C F' := hgeo.mono_subset hF'_sub
  obtain ⟨R, hR_arc, _, hdisj, _, hinter, _, huniq⟩ := hP_arc.exists_compl
  let w : V := P.getVert (Δ + 1)
  have hP_len_mul : P.length = 2 * (Δ + 1) := by omega
  obtain ⟨z, hzR, hzw_dist⟩ :=
    (hasBottleneckConstantLe_iff_dist.mp hΔ) P (Δ + 1) hP_geo hP_len_mul R hR_arc.isPath
  change G.dist z w ≤ Δ at hzw_dist
  have hdist_uw : G.dist u w = Δ + 1 := by
    simpa [w] using hP_geo.dist_getVert (Nat.zero_le (Δ + 1)) (by omega : Δ + 1 ≤ P.length)
  have hdist_wp : G.dist w p = Δ + 1 := by
    have hd := hP_geo.dist_getVert (by omega : Δ + 1 ≤ P.length) le_rfl
    simp only [Walk.getVert_length] at hd
    change G.dist w p = P.length - (Δ + 1) at hd
    omega
  have hw_ne_u : w ≠ u := fun h ↦ by rw [h, dist_self] at hdist_uw; omega
  have hw_ne_p : w ≠ p := fun h ↦ by rw [h, dist_self] at hdist_wp; omega
  have hwP : w ∈ P.support := P.getVert_mem_support (Δ + 1)
  have hzw_ne : z ≠ w := fun hzw ↦
    ((hinter ▸ ⟨hwP, hzw ▸ hzR⟩ : w ∈ ({u, p} : Set V))).elim hw_ne_u hw_ne_p
  have hmin_ge := tomanning_mid_loadedCycleDist_ge hP_geo hP_len' hP_arc hR_arc hdisj hinter
    (fun e he ↦ List.mem_toFinset.mpr he) hzR hzw_ne
  change Δ + 1 ≤ loadedCycleDist C F' z w at hmin_ge
  have hdist_cyc :=
    (isGeodesicLoadedCycle_iff_dist.mp hgeo').2 z (hR_arc.support_subset_cycleVerts hzR) w
      (hP_arc.support_subset_cycleVerts hwP)
  omega

/-- Unconditional `ℕ∞` form of the `odw` bound in `\label{tomanning}`: for every simple graph
`G`, `G.odw ≤ 4 * bottleneckConstant G + 3`. -/
theorem odw_le_four_mul_bottleneckConstant_add_three {V : Type u} (G : SimpleGraph V) :
    G.odw ≤ 4 * bottleneckConstant G + 3 := by
  cases h : bottleneckConstant G with
  | top =>
    have htop : (4 : ℕ∞) * ⊤ + 3 = ⊤ := by decide
    rw [htop]
    exact le_top
  | coe Δ =>
    have hΔ : HasBottleneckConstantLe G Δ := (bottleneckConstant_le_natCast_iff G Δ).mp h.le
    have hodw := odw_le_four_mul_add_three_of_hasBottleneckConstantLe hΔ
    have hcoe : ((4 * Δ + 3 : ℕ) : ℕ∞) = 4 * (Δ : ℕ∞) + 3 := by
      push_cast; rfl
    exact hodw.trans_eq hcoe

/-- Exact finiteness equivalence between outer diameter-width and bottleneck constant:
`G.odw ≠ ⊤ ↔ bottleneckConstant G ≠ ⊤`. -/
theorem odw_ne_top_iff_bottleneckConstant_ne_top {V : Type u} (G : SimpleGraph V) :
    G.odw ≠ ⊤ ↔ bottleneckConstant G ≠ ⊤ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h3odw : (3 : ℕ∞) * G.odw ≠ ⊤ := WithTop.mul_ne_top WithTop.coe_ne_top h
    have h2b : 2 * bottleneckConstant G ≠ ⊤ :=
      ne_top_of_le_ne_top h3odw
        ((two_mul_bottleneckConstant_le_glc G).trans (glc_le_three_mul_odw G))
    intro htop
    rw [htop] at h2b
    exact h2b (by decide)
  · have hbound : 4 * bottleneckConstant G + 3 ≠ ⊤ :=
      WithTop.add_ne_top.mpr ⟨WithTop.mul_ne_top WithTop.coe_ne_top h, WithTop.coe_ne_top⟩
    exact ne_top_of_le_ne_top hbound (odw_le_four_mul_bottleneckConstant_add_three G)

/-- Exact finiteness equivalence between geodesic-loaded-cycle load and bottleneck constant:
`glc G ≠ ⊤ ↔ bottleneckConstant G ≠ ⊤`. -/
theorem glc_ne_top_iff_bottleneckConstant_ne_top {V : Type u} (G : SimpleGraph V) :
    glc G ≠ ⊤ ↔ bottleneckConstant G ≠ ⊤ :=
  (odw_ne_top_iff_glc_ne_top G).symm.trans (odw_ne_top_iff_bottleneckConstant_ne_top G)

/-- **Quasi-isometry conclusion of `\label{tomanning}` (`main.tex:698–711`, adding the required
`G.Connected` hypothesis)**: If `G` is connected and `HasBottleneckConstantLe G Δ`, then `G`
admits a `(1, 24 * Δ + 18)`-quasi-isometry to a tree `T : SimpleGraph W` in `Type u`. -/
theorem Connected.exists_isGraphQuasiIsometry_of_hasBottleneckConstantLe {V : Type u}
    {G : SimpleGraph V} (hconn : G.Connected) {Δ : ℕ} (hΔ : HasBottleneckConstantLe G Δ) :
    ∃ (W : Type u) (T : SimpleGraph W) (φ : V → W),
      T.IsTree ∧ IsGraphQuasiIsometry G T 1 ((24 * Δ + 18 : ℕ) : ℝ) φ := by
  have hodw := odw_le_four_mul_add_three_of_hasBottleneckConstantLe hΔ
  have hfin : G.odw ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hodw
  have htoNat : G.odw.toNat ≤ 4 * Δ + 3 := by
    rw [← Nat.cast_le (α := ℕ∞), ENat.natCast_toNat hfin]
    exact hodw
  obtain ⟨W, T, φ, hT, hQI⟩ := exists_isGraphQuasiIsometry_one_six_mul_odw hconn hfin
  have hC : (6 * G.odw.toNat : ℝ) ≤ ((24 * Δ + 18 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 6 * G.odw.toNat ≤ 24 * Δ + 18)
  exact ⟨W, T, φ, hT, hQI.mono le_rfl hC⟩

/-- **Combined `\label{tomanning}` (`main.tex:698–712`, adding the required `G.Connected`
hypothesis)**: If `G` is connected and `HasBottleneckConstantLe G Δ`, then `G.odw ≤ 4 * Δ + 3`
and `G` admits a `(1, 24 * Δ + 18)`-quasi-isometry to a tree `T : SimpleGraph W` (`W : Type u`).
-/
theorem Connected.odw_le_and_exists_isGraphQuasiIsometry_of_hasBottleneckConstantLe
    {V : Type u} {G : SimpleGraph V} (hconn : G.Connected) {Δ : ℕ}
    (hΔ : HasBottleneckConstantLe G Δ) :
    G.odw ≤ ((4 * Δ + 3 : ℕ) : ℕ∞) ∧
      ∃ (W : Type u) (T : SimpleGraph W) (φ : V → W),
        T.IsTree ∧ IsGraphQuasiIsometry G T 1 ((24 * Δ + 18 : ℕ) : ℝ) φ :=
  ⟨odw_le_four_mul_add_three_of_hasBottleneckConstantLe hΔ,
    Connected.exists_isGraphQuasiIsometry_of_hasBottleneckConstantLe hconn hΔ⟩

/-- Exact `bottleneckConstant = Δ` form of `\label{tomanning}` (`main.tex:698–712`, adding the
required `G.Connected` hypothesis). -/
theorem Connected.odw_le_and_exists_isGraphQuasiIsometry_of_bottleneckConstant_eq
    {V : Type u} {G : SimpleGraph V} (hconn : G.Connected) {Δ : ℕ}
    (hΔ : bottleneckConstant G = (Δ : ℕ∞)) :
    G.odw ≤ ((4 * Δ + 3 : ℕ) : ℕ∞) ∧
      ∃ (W : Type u) (T : SimpleGraph W) (φ : V → W),
        T.IsTree ∧ IsGraphQuasiIsometry G T 1 ((24 * Δ + 18 : ℕ) : ℝ) φ :=
  Connected.odw_le_and_exists_isGraphQuasiIsometry_of_hasBottleneckConstantLe hconn
    ((bottleneckConstant_le_natCast_iff G Δ).mp hΔ.le)

end ToManning

/-! ### 3. `\label{manning2}`: Manning's Bottleneck Criterion for Graphs -/

section ManningCriterion

/-- Quantitative forward direction of `\label{manning2}`: any `(L, C)`-quasi-isometry from `G`
into a tree `T` in an arbitrary universe `W : Type v` forces `HasBottleneckConstantLe G Δ` with
`Δ = (3 * ⌊L * (L + 2 * C + 1)⌋) / 2`. -/
theorem IsGraphQuasiIsometry.hasBottleneckConstantLe {V : Type u} {W : Type v}
    {G : SimpleGraph V} {T : SimpleGraph W} {L C : ℝ} {φ : V → W}
    (h : IsGraphQuasiIsometry G T L C φ) (hT : T.IsTree) :
    HasBottleneckConstantLe G ((3 * Nat.floor (L * (L + 2 * C + 1))) / 2) := by
  have hodw := (h.connected_and_odw_le hT).2
  have hglc : glc G ≤ ((3 * Nat.floor (L * (L + 2 * C + 1)) : ℕ) : ℕ∞) := by
    calc glc G ≤ 3 * G.odw := glc_le_three_mul_odw G
      _ ≤ 3 * ((Nat.floor (L * (L + 2 * C + 1)) : ℕ) : ℕ∞) := by gcongr
      _ = ((3 * Nat.floor (L * (L + 2 * C + 1)) : ℕ) : ℕ∞) := by push_cast; rfl
  exact hasBottleneckConstantLe_div_two_of_glc_le hglc

/-- **Forward direction of `\label{manning2}` (`main.tex:667–670`)**:
For all `L, C : ℝ` (generalizing `1 ≤ L`, `0 ≤ C` since `IsGraphQuasiIsometry` packs both),
there exists `Δ : ℕ` depending only on `L, C` such that every graph admitting an
`(L, C)`-quasi-isometry to an arbitrary-universe tree has bottleneck constant at most `Δ`. -/
theorem hasBottleneckConstantLe_of_isGraphQuasiIsometry (L C : ℝ) :
    ∃ Δ : ℕ, ∀ {V : Type u} {W : Type v} {G : SimpleGraph V} {T : SimpleGraph W} {φ : V → W},
      T.IsTree → IsGraphQuasiIsometry G T L C φ → HasBottleneckConstantLe G Δ :=
  ⟨(3 * Nat.floor (L * (L + 2 * C + 1))) / 2, fun hT hQI ↦ hQI.hasBottleneckConstantLe hT⟩

/-- **Converse direction of `\label{manning2}` (`main.tex:670–672`, adding the required
`G.Connected` hypothesis)**: For every `Δ : ℕ`, there exist `L ≥ 1` and `C ≥ 0` (explicitly
`L = 1` and `C = 24 * Δ + 18`) such that every connected graph `G` with
`HasBottleneckConstantLe G Δ` admits an `(L, C)`-quasi-isometry to a tree
`T : SimpleGraph W` (`W : Type u`). -/
theorem exists_isGraphQuasiIsometry_of_hasBottleneckConstantLe (Δ : ℕ) :
    ∃ L C : ℝ, 1 ≤ L ∧ 0 ≤ C ∧
      ∀ {V : Type u} {G : SimpleGraph V}, G.Connected → HasBottleneckConstantLe G Δ →
        ∃ (W : Type u) (T : SimpleGraph W) (φ : V → W),
          T.IsTree ∧ IsGraphQuasiIsometry G T L C φ :=
  ⟨1, ((24 * Δ + 18 : ℕ) : ℝ), le_rfl, Nat.cast_nonneg _,
    fun hconn hΔ ↦ Connected.exists_isGraphQuasiIsometry_of_hasBottleneckConstantLe hconn hΔ⟩

/-- **Manning's bottleneck criterion for graphs (`\label{manning2}`, `main.tex:667–672`, adding
the required `G.Connected` hypothesis)**: uniform quantitative equivalence between admitting an
`(L, C)`-quasi-isometry to a tree and (when connected) having bounded bottleneck constant. -/
theorem manning_graph_criterion :
    (∀ L C : ℝ, ∃ Δ : ℕ,
      ∀ {V : Type u} {W : Type v} {G : SimpleGraph V} {T : SimpleGraph W} {φ : V → W},
        T.IsTree → IsGraphQuasiIsometry G T L C φ → HasBottleneckConstantLe G Δ) ∧
    (∀ Δ : ℕ, ∃ L C : ℝ, 1 ≤ L ∧ 0 ≤ C ∧
      ∀ {V : Type u} {G : SimpleGraph V}, G.Connected → HasBottleneckConstantLe G Δ →
        ∃ (W : Type u) (T : SimpleGraph W) (φ : V → W),
          T.IsTree ∧ IsGraphQuasiIsometry G T L C φ) :=
  ⟨hasBottleneckConstantLe_of_isGraphQuasiIsometry,
    exists_isGraphQuasiIsometry_of_hasBottleneckConstantLe⟩

/-- Qualitative Manning characterization for arbitrary graphs: `G` is connected with finite
bottleneck constant if and only if `G` admits an `(L, C)`-quasi-isometry to a tree. -/
theorem exists_isGraphQuasiIsometry_iff_connected_and_bottleneckConstant_ne_top
    {V : Type u} (G : SimpleGraph V) :
    G.Connected ∧ bottleneckConstant G ≠ ⊤ ↔
      ∃ (W : Type u) (T : SimpleGraph W) (L C : ℝ) (φ : V → W),
        T.IsTree ∧ IsGraphQuasiIsometry G T L C φ := by
  have heq : (G.Connected ∧ bottleneckConstant G ≠ ⊤) ↔ (G.Connected ∧ G.odw ≠ ⊤) :=
    and_congr_right fun _ ↦ (odw_ne_top_iff_bottleneckConstant_ne_top G).symm
  exact heq.trans (exists_isGraphQuasiIsometry_iff_connected_and_odw_ne_top G)

/-- Qualitative Manning characterization for connected graphs: `bottleneckConstant G ≠ ⊤` if and
only if `G` admits an `(L, C)`-quasi-isometry to a tree. -/
theorem Connected.exists_isGraphQuasiIsometry_iff_bottleneckConstant_ne_top
    {V : Type u} {G : SimpleGraph V} (hconn : G.Connected) :
    bottleneckConstant G ≠ ⊤ ↔
      ∃ (W : Type u) (T : SimpleGraph W) (L C : ℝ) (φ : V → W),
        T.IsTree ∧ IsGraphQuasiIsometry G T L C φ := by
  rw [← exists_isGraphQuasiIsometry_iff_connected_and_bottleneckConstant_ne_top G]
  exact ⟨fun h ↦ ⟨hconn, h⟩, fun h ↦ h.2⟩

end ManningCriterion

/-! ### 4. Concrete `[Nontrivial]` Witnesses -/

section BottleneckWitnesses

/-- Positive tight witness on `pathGraph 3`: bottleneck constant `0`, `glc = 0`, `odw = 1`, and
`id` is a `(1, 0)`-quasi-isometry onto `pathGraph 3`. -/
theorem bottleneck_witness_pathGraph_three :
    bottleneckConstant (pathGraph 3) = 0 ∧
      glc (pathGraph 3) = 0 ∧
      (pathGraph 3).odw = 1 ∧
      IsGraphQuasiIsometry (pathGraph 3) (pathGraph 3) 1 0 id := by
  have htree : (pathGraph 3).IsTree := isTree_pathGraph_add_one 2
  exact ⟨bottleneckConstant_eq_zero_of_isAcyclic htree.isAcyclic,
    glc_eq_zero_of_isAcyclic htree.isAcyclic, htree.odw_eq_one,
    isGraphQuasiIsometry_id (pathGraph 3)⟩

/-- Positive nontrivial witness on `cycleGraph 4`: `HasBottleneckConstantLe 1`,
`¬ HasBottleneckConstantLe 0`, exact `bottleneckConstant = 1`, together with the sharp
`\label{bottle}` and `\label{tomanning}` inequalities. -/
theorem bottleneck_witness_cycleGraph_four :
    HasBottleneckConstantLe (cycleGraph 4) 1 ∧
      ¬ HasBottleneckConstantLe (cycleGraph 4) 0 ∧
      bottleneckConstant (cycleGraph 4) = 1 ∧
      2 * bottleneckConstant (cycleGraph 4) ≤ glc (cycleGraph 4) ∧
      (cycleGraph 4).odw ≤ 4 * bottleneckConstant (cycleGraph 4) + 3 := by
  have h0 : ¬ HasBottleneckConstantLe (cycleGraph 4) 0 := hasBottleneckConstantLe_witnesses.2
  have h1 : HasBottleneckConstantLe (cycleGraph 4) 1 := by
    rw [hasBottleneckConstantLe_iff_dist]
    intro u v P m hP_geo hm Q _
    have hed : ∀ a b : Fin 4, (cycleGraph 4).edist a b ≤ 2 := by
      intro a b
      have hor : a = b ∨ (cycleGraph 4).Adj a b ∨
          ∃ w : Fin 4, (cycleGraph 4).Adj a w ∧ (cycleGraph 4).Adj w b := by
        fin_cases a <;> fin_cases b <;> decide
      rcases hor with rfl | hadj | ⟨w, h1, h2⟩
      · simp
      · exact (edist_eq_one_iff_adj.mpr hadj).le.trans (by decide)
      · exact edist_le (Walk.cons h1 (Walk.cons h2 .nil))
    have hdist_le : (cycleGraph 4).dist u v ≤ 2 := by
      have hconn : (cycleGraph 4).Connected := connected_cycleGraph_add_one
      have hed' := hed u v
      rw [← (hconn u v).coe_dist_eq_edist] at hed'
      exact_mod_cast hed'
    have hm_le : m ≤ 1 := by
      have : P.length = (cycleGraph 4).dist u v := hP_geo
      omega
    refine ⟨u, Q.start_mem_support, ?_⟩
    have hdu : (cycleGraph 4).dist u (P.getVert m) = m := by
      simpa using hP_geo.dist_getVert (Nat.zero_le m) (by omega : m ≤ P.length)
    omega
  have hbc : bottleneckConstant (cycleGraph 4) = 1 := by
    refine le_antisymm ?_ ?_
    · exact (bottleneckConstant_le_natCast_iff (cycleGraph 4) 1).mpr h1
    · by_contra! hlt
      have hle0 : bottleneckConstant (cycleGraph 4) ≤ ((0 : ℕ) : ℕ∞) := by
        cases h : bottleneckConstant (cycleGraph 4) with
        | top => rw [h] at hlt; exact absurd hlt (by simp)
        | coe d =>
          rw [h] at hlt
          have hlt' : (d : ℕ∞) < ((1 : ℕ) : ℕ∞) := hlt
          rw [Nat.cast_lt] at hlt'
          have hd0 : d = 0 := by omega
          subst hd0
          exact le_rfl
      exact h0 ((bottleneckConstant_le_natCast_iff (cycleGraph 4) 0).mp hle0)
  exact ⟨h1, h0, hbc, two_mul_bottleneckConstant_le_glc (cycleGraph 4),
    odw_le_four_mul_bottleneckConstant_add_three (cycleGraph 4)⟩

/-- Negative disconnected witness on `Fin 2`: `⊥ : SimpleGraph (Fin 2)` has bottleneck constant
`0` and `odw = 0`, yet is disconnected and admits no `(L, C)`-quasi-isometry to any tree. -/
theorem bottleneck_witness_bot_fin_two :
    HasBottleneckConstantLe (⊥ : SimpleGraph (Fin 2)) 0 ∧
      bottleneckConstant (⊥ : SimpleGraph (Fin 2)) = 0 ∧
      (⊥ : SimpleGraph (Fin 2)).odw = 0 ∧
      ¬ (⊥ : SimpleGraph (Fin 2)).Connected ∧
      ∀ {W : Type v} (T : SimpleGraph W) (L C : ℝ) (φ : Fin 2 → W),
        ¬ (T.IsTree ∧ IsGraphQuasiIsometry (⊥ : SimpleGraph (Fin 2)) T L C φ) :=
  ⟨hasBottleneckConstantLe_zero_of_isAcyclic isAcyclic_bot,
    bottleneckConstant_eq_zero_of_isAcyclic isAcyclic_bot,
    odw_eq_zero_iff.mpr rfl,
    fun hconn ↦ quasiIsometry_witness_bot_fin_two.{0}.1 hconn,
    fun T L C φ h ↦ quasiIsometry_witness_bot_fin_two.{v}.2.2 T L C φ h⟩

end BottleneckWitnesses

end Papers.arxiv_2306_13282
