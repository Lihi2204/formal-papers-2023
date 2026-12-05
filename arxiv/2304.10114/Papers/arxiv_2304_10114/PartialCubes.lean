module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandi Klavžar, Elif Tan, "Edge general
   position sets in Fibonacci and Lucas cubes", arXiv:2304.10114,
   https://arxiv.org/abs/2304.10114v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_10114.Basic
public import PaperLib.Combinatorics.SimpleGraph.IntervalIndex.BlockMetric

/-!
# Edge General Position Sets in Partial Cubes (Section 3)

This module formalizes Section 3 of Klavžar and Tan,
*"Edge general position sets in Fibonacci and Lucas cubes"* (`arXiv:2304.10114v1`):

- **Lemma 3.1** (`isEdgeGeneralPositionSet_coordThetaClass_union`): for a partial cube `G`
  isometrically embedded into $Q_n$, the union $\Theta_i(G) \cup \Theta_j(G)$ of any two
  coordinate $\Theta$-classes is an edge general position set of `G`.
- **Lemma 3.2** (`not_djokovicWinkler_of_ne_isBlock`): if `H` is an isometric subgraph of `G` and
  `e`, `f` are edges from different blocks of `H`, then `e` and `f` are not in the
  Djoković–Winkler relation $\Theta$ in `G`.
- **Proposition 3.3** (`isEdgeGeneralPositionSet_iUnion_leafBlock_theta`): if $B_1, \dots, B_k$
  are end blocks of a partial cube `G` and $\Theta^i(G)$ is a $\Theta$-class with an edge in $B_i$,
  then $\bigcup_{i \in [k]} \Theta^i(G)$ is an edge general position set of `G`.
- **Section 3 Example** (`examplePartialCube12`, `edgeGeneralPositionNum_examplePartialCube12`):
  the 12-vertex partial cube of Figure 3 has $\mathrm{gp}_e(G) = 8$,
  realized both by the union of its two largest $\Theta$-classes and by the union of four
  smaller $\Theta$-classes, and bounded above by $8$ via a 4-geodesic edge cover.
-/

namespace Papers.arxiv_2304_10114

open SimpleGraph

public section

section TwoClasses

variable {V : Type*}

/-- If `f : V → (Fin n → Bool)` is an isometric embedding of `G` into the hypercube $Q_n$, then
$\Theta_i(G) \cup \Theta_j(G)$ is an edge general position set of `G`. -/
theorem isEdgeGeneralPositionSet_coordThetaClass_union {G : SimpleGraph V} {n : ℕ}
    {f : V → (Fin n → Bool)} (hf : IsIsometricEmbedding G (hypercubeGraph n) f)
    (i j : Fin n) :
    IsEdgeGeneralPositionSet G (coordThetaClass G f i ∪ coordThetaClass G f j) := by
  refine isEdgeGeneralPositionSet_iff.mpr ⟨Set.union_subset
    (coordEdgeSet_subset_edgeSet G f i) (coordEdgeSet_subset_edgeSet G f j), ?_⟩
  intro u v p hp e₁ he₁ e₂ he₂ e₃ he₃ hp₁ hp₂ hp₃
  rcases he₁ with h1i | h1j <;> rcases he₂ with h2i | h2j <;> rcases he₃ with h3i | h3j
  · exact Or.inl (Walk.IsGeodesic.not_two_mem_coordThetaClass hf hp h1i h2i hp₁ hp₂)
  · exact Or.inl (Walk.IsGeodesic.not_two_mem_coordThetaClass hf hp h1i h2i hp₁ hp₂)
  · exact Or.inr (Or.inl (Walk.IsGeodesic.not_two_mem_coordThetaClass hf hp h1i h3i hp₁ hp₃))
  · exact Or.inr (Or.inr (Walk.IsGeodesic.not_two_mem_coordThetaClass hf hp h2j h3j hp₂ hp₃))
  · exact Or.inr (Or.inr (Walk.IsGeodesic.not_two_mem_coordThetaClass hf hp h2i h3i hp₂ hp₃))
  · exact Or.inr (Or.inl (Walk.IsGeodesic.not_two_mem_coordThetaClass hf hp h1j h3j hp₁ hp₃))
  · exact Or.inl (Walk.IsGeodesic.not_two_mem_coordThetaClass hf hp h1j h2j hp₁ hp₂)
  · exact Or.inl (Walk.IsGeodesic.not_two_mem_coordThetaClass hf hp h1j h2j hp₁ hp₂)

end TwoClasses

section BlocksAndPartialCubes

variable {V W : Type*}

private theorem mem_darts_iff_exists_append {H : SimpleGraph W} {u v : W}
    (p : H.Walk u v) (d : H.Dart) :
    d ∈ p.darts ↔
      ∃ (p₁ : H.Walk u d.fst) (p₂ : H.Walk d.snd v), p = p₁.append (Walk.cons d.adj p₂) := by
  induction p with
  | nil =>
    simp only [Walk.darts_nil, List.not_mem_nil, false_iff, not_exists]
    intro p₁ p₂ hp
    cases p₁ <;> cases hp
  | @cons u w v hadj q ih =>
    simp only [Walk.darts_cons, List.mem_cons]
    constructor
    · rintro (rfl | hd)
      · exact ⟨Walk.nil, q, rfl⟩
      · obtain ⟨p₁, p₂, rfl⟩ := ih.mp hd
        exact ⟨Walk.cons hadj p₁, p₂, rfl⟩
    · rintro ⟨p₁, p₂, hp⟩
      cases p₁ with
      | nil =>
        cases hp
        exact Or.inl rfl
      | @cons _ z _ hadj₁ q₁ =>
        cases hp
        exact Or.inr (ih.mpr ⟨q₁, p₂, rfl⟩)

private theorem mem_edges_iff_exists_append_walk {H : SimpleGraph W} {u v : W}
    (p : H.Walk u v) {x y : W} :
    s(x, y) ∈ p.edges ↔
      (∃ (p₁ : H.Walk u x) (p₂ : H.Walk y v) (hadj : H.Adj x y),
        p = p₁.append (Walk.cons hadj p₂)) ∨
      (∃ (p₁ : H.Walk u y) (p₂ : H.Walk x v) (hadj : H.Adj y x),
        p = p₁.append (Walk.cons hadj p₂)) := by
  rw [Walk.edges, List.mem_map]
  constructor
  · rintro ⟨d, hd, hedge⟩
    obtain ⟨p₁, p₂, rfl⟩ := (mem_darts_iff_exists_append p d).mp hd
    simp only [Dart.edge, Sym2.eq_iff] at hedge
    rcases hedge with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨p₁, p₂, d.adj, rfl⟩
    · exact Or.inr ⟨p₁, p₂, d.adj, rfl⟩
  · rintro (⟨p₁, p₂, hadj, rfl⟩ | ⟨p₁, p₂, hadj, rfl⟩)
    · refine ⟨⟨⟨x, y⟩, hadj⟩, (mem_darts_iff_exists_append _ _).mpr ⟨p₁, p₂, rfl⟩, rfl⟩
    · refine ⟨⟨⟨y, x⟩, hadj⟩, (mem_darts_iff_exists_append _ _).mpr ⟨p₁, p₂, rfl⟩, Sym2.eq_swap⟩

/-- If `p : H.Walk x u` is a path starting in block `B₁` and ending outside `B₁`, splitting `p`
at its boundary dart leaving `B₁` produces a vertex `c ∈ B₁ ∩ p.support` and a subpath
`q : H.Walk c u` whose only vertex in `B₁` is `c` and whose first edge is not `s(c, c')` for any
`c' ∈ B₁`. -/
private theorem exists_exit_subpath_of_isBlock {H : SimpleGraph W} {B₁ : Set W}
    (hB₁ : H.IsBlock B₁) {x u : W} (hx : x ∈ B₁) (hu : u ∉ B₁)
    (p : H.Walk x u) (hp : p.IsPath) :
    ∃ (c : W) (q : H.Walk c u),
      c ∈ B₁ ∧ c ∈ p.support ∧ q.IsPath ∧ (∀ z ∈ q.support, z ∈ B₁ → z = c) ∧
      ∀ c' ∈ B₁, s(c, c') ∉ q.edges := by
  classical
  obtain ⟨d, hd, hdfst, hdsnd⟩ := p.exists_boundary_dart B₁ hx hu
  obtain ⟨p₁, p₂, hp₁₂⟩ := (mem_darts_iff_exists_append p d).mp hd
  let q : H.Walk d.fst u := Walk.cons d.adj p₂
  have hp_eq : p = p₁.append q := hp₁₂
  have hc_supp : d.fst ∈ p.support := by
    rw [hp_eq, Walk.mem_support_append_iff]
    exact Or.inr (Walk.start_mem_support _)
  have hq_path : q.IsPath := by
    rw [hp_eq] at hp
    exact hp.of_append_right
  refine ⟨d.fst, q, hdfst, hc_supp, hq_path, ?_, ?_⟩
  · intro z hz hzB₁
    by_contra hzc
    have hz_p₂ : z ∈ p₂.support := by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact False.elim (hzc rfl)
      · exact hmem
    obtain ⟨q₁, q₂, hq₁₂⟩ := Walk.mem_support_iff_exists_append.mp hz_p₂
    have hp_prefix : ((p₁.append (Walk.cons d.adj q₁)).append q₂) = p := by
      dsimp [q] at hp_eq
      rw [hp_eq, hq₁₂, ← Walk.append_assoc]
      rfl
    have hpre_path : (p₁.append (Walk.cons d.adj q₁)).IsPath := by
      rw [← hp_prefix] at hp
      exact hp.of_append_left
    have hd_snd_mem : d.snd ∈ (p₁.append (Walk.cons d.adj q₁)).support := by
      simp [Walk.mem_support_append_iff]
    exact hdsnd (PaperLib.SimpleGraph.Walk.IsPath.subset_of_isBlock hB₁ hpre_path hx hzB₁
      d.snd hd_snd_mem)
  · intro c' hc' hmem
    simp only [q, Walk.edges_cons, List.mem_cons, Sym2.eq_iff] at hmem
    rcases hmem with (⟨_, rfl⟩ | ⟨h1, _⟩) | hmem_p₂
    · exact hdsnd hc'
    · exact hdsnd (h1 ▸ hdfst)
    · have h_end_mem : d.fst ∈ p₂.support :=
        Walk.fst_mem_support_of_mem_edges p₂ hmem_p₂
      have hnodup := hq_path.support_nodup
      simp only [q, Walk.support_cons, List.nodup_cons] at hnodup
      exact hnodup.1 h_end_mem

/-- Two distinct blocks `B₁ ≠ B₂` in the same connected component of `H` admit a gate vertex
`c ∈ B₁` lying on every path from `B₁` to `B₂`. -/
private theorem exists_path_gate_of_ne_isBlock {H : SimpleGraph W}
    {B₁ B₂ : Set W} (hB₁ : H.IsBlock B₁) (hB₂ : H.IsBlock B₂) (hne : B₁ ≠ B₂)
    {x u : W} (hx : x ∈ B₁) (hu : u ∈ B₂) (hreach : H.Reachable x u) :
    ∃ c ∈ B₁, ∀ a ∈ B₁, ∀ b ∈ B₂, ∀ r : H.Walk a b, r.IsPath → c ∈ r.support := by
  classical
  by_cases hinter : (B₁ ∩ B₂).Nonempty
  · obtain ⟨c, hc₁, hc₂⟩ := hinter
    exact ⟨c, hc₁, fun a ha b hb r _ ↦ hB₁.mem_support_of_ne hB₂ hne hc₁ hc₂ ha hb r⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hinter
    have hdisj : Disjoint B₁ B₂ := Set.disjoint_iff_inter_eq_empty.mpr hinter
    have hu_not : u ∉ B₁ := Set.disjoint_right.mp hdisj hu
    obtain ⟨p, hp, _⟩ := hreach.exists_path_of_dist
    obtain ⟨c, q, hcB₁, _, hq_path, hq_only, hq_no_edge⟩ :=
      exists_exit_subpath_of_isBlock hB₁ hx hu_not p hp
    refine ⟨c, hcB₁, fun a ha b hb r hr ↦ ?_⟩
    by_contra hcr
    have hb_not : b ∉ B₁ := Set.disjoint_right.mp hdisj hb
    obtain ⟨c_r, q_r, hc_rB₁, hc_r_supp, hqr_path, hqr_only, hqr_no_edge⟩ :=
      exists_exit_subpath_of_isBlock hB₁ ha hb_not r hr
    have hccr : c ≠ c_r := fun hEq ↦ hcr (hEq ▸ hc_r_supp)
    have hub : (H.induce B₂).Reachable ⟨u, hu⟩ ⟨b, hb⟩ :=
      hB₂.connected.preconnected ⟨u, hu⟩ ⟨b, hb⟩
    obtain ⟨s₂B, _, _⟩ := hub.exists_path_of_dist
    let s₂ : H.Walk u b := s₂B.map (Embedding.induce B₂).toHom
    have hs₂_in_B₂ : ∀ z ∈ s₂.support, z ∈ B₂ := by
      intro z hz
      change z ∈ (s₂B.map (Embedding.induce B₂).toHom).support at hz
      rw [Walk.support_map, List.mem_map] at hz
      obtain ⟨w, _, rfl⟩ := hz
      exact w.property
    let walkW : H.Walk c c_r := (q.append s₂).append q_r.reverse
    let pathP : H.Walk c c_r := walkW.bypass
    have hP_path : pathP.IsPath := walkW.bypass_isPath
    have hP_verts : ∀ z ∈ pathP.support, z = c ∨ z = c_r := by
      intro z hz
      have hzB₁ : z ∈ B₁ :=
        PaperLib.SimpleGraph.Walk.IsPath.subset_of_isBlock hB₁ hP_path hcB₁ hc_rB₁ z hz
      have hzW : z ∈ walkW.support := walkW.support_bypass_subset_support hz
      simp only [walkW, Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hzW
      rcases hzW with (hzq | hzs) | hzqr
      · exact Or.inl (hq_only z hzq hzB₁)
      · exact False.elim (Set.disjoint_left.mp hdisj hzB₁ (hs₂_in_B₂ z hzs))
      · exact Or.inr (hqr_only z hzqr hzB₁)
    have hedge_in_W : s(c, c_r) ∈ walkW.edges := by
      have hedge_in_P : s(c, c_r) ∈ pathP.edges := by
        change s(c, c_r) ∈ (walkW.bypass).edges
        have hbp_path : walkW.bypass.IsPath := hP_path
        have hbp_verts : ∀ z ∈ walkW.bypass.support, z = c ∨ z = c_r := hP_verts
        generalize hbp : walkW.bypass = bp at hbp_path hbp_verts
        cases bp with
        | nil => exact False.elim (hccr rfl)
        | @cons _ u₁ _ hadj rest =>
          cases rest with
          | nil => simp
          | @cons _ u₂ _ hadj₂ rest₂ =>
            exfalso
            have hnodup := hbp_path.support_nodup
            simp only [Walk.support_cons, List.nodup_cons] at hnodup
            rcases hbp_verts u₁ (by simp) with h1 | h1
            · exact hnodup.1 (List.mem_cons.mpr (Or.inl h1.symm))
            · rcases hbp_verts u₂ (by simp) with h2 | h2
              · exact hnodup.1 (List.mem_cons.mpr
                  (Or.inr (h2 ▸ Walk.start_mem_support rest₂)))
              · exact hnodup.2.1 ((h1.trans h2.symm) ▸ Walk.start_mem_support rest₂)
      exact walkW.edges_bypass_subset_edges hedge_in_P
    simp only [walkW, Walk.edges_append, List.mem_append, Walk.edges_reverse,
      List.mem_reverse] at hedge_in_W
    rcases hedge_in_W with (hq_e | hs₂_e) | hqr_e
    · exact hq_no_edge c_r hc_rB₁ hq_e
    · have hc_s₂ : c ∈ s₂.support := Walk.fst_mem_support_of_mem_edges s₂ hs₂_e
      exact Set.disjoint_left.mp hdisj hcB₁ (hs₂_in_B₂ c hc_s₂)
    · rw [Sym2.eq_swap] at hqr_e
      exact hqr_no_edge c hcB₁ hqr_e

/-- If `ι : W → V` is an isometric embedding of `H` into `G`, and `s(x, y)` and `s(u, v)` are
edges lying in distinct blocks `B₁ ≠ B₂` of `H`, then `s(ι x, ι y)` and `s(ι u, ι v)` are not in
the Djoković–Winkler relation $\Theta$ in `G`. -/
theorem not_djokovicWinkler_of_ne_isBlock {H : SimpleGraph W} {G : SimpleGraph V}
    {ι : W → V} (hι : IsIsometricEmbedding H G ι)
    {B₁ B₂ : Set W} (hB₁ : H.IsBlock B₁) (hB₂ : H.IsBlock B₂) (hne : B₁ ≠ B₂)
    {x y u v : W} (hxy : H.Adj x y) (hx : x ∈ B₁) (hy : y ∈ B₁)
    (huv : H.Adj u v) (hu : u ∈ B₂) (hv : v ∈ B₂) :
    ¬DjokovicWinkler G s(ι x, ι y) s(ι u, ι v) := by
  have hxyG : G.Adj (ι x) (ι y) := hι.adj_iff.mp hxy
  have huvG : G.Adj (ι u) (ι v) := hι.adj_iff.mp huv
  rw [djokovicWinkler_sym2_iff hxyG huvG, not_not,
    hι.dist_eq x u, hι.dist_eq y v, hι.dist_eq x v, hι.dist_eq y u]
  by_cases hreach : H.Reachable x u
  · obtain ⟨c, _, hc⟩ := exists_path_gate_of_ne_isBlock hB₁ hB₂ hne hx hu hreach
    have hdist : ∀ a ∈ B₁, ∀ b ∈ B₂, H.dist a b = H.dist a c + H.dist c b := by
      intro a ha b hb
      have hax : H.Reachable a x :=
        (hB₁.connected.preconnected ⟨a, ha⟩ ⟨x, hx⟩).map (Embedding.induce B₁).toHom
      have hub : H.Reachable u b :=
        (hB₂.connected.preconnected ⟨u, hu⟩ ⟨b, hb⟩).map (Embedding.induce B₂).toHom
      have hab : H.Reachable a b := hax.trans (hreach.trans hub)
      obtain ⟨r₀, hr₀_path, _⟩ := hab.exists_path_of_dist
      obtain ⟨s₁, _, _⟩ := Walk.mem_support_iff_exists_append.mp (hc a ha b hb r₀ hr₀_path)
      have hac : H.Reachable a c := ⟨s₁⟩
      have hcb : H.Reachable c b := hac.symm.trans hab
      refine le_antisymm (hac.dist_triangle_left b) ?_
      obtain ⟨r, hr_path, hr_len⟩ := hab.exists_path_of_dist
      obtain ⟨r₁, r₂, hr₁₂⟩ := Walk.mem_support_iff_exists_append.mp (hc a ha b hb r hr_path)
      calc H.dist a c + H.dist c b
          ≤ r₁.length + r₂.length := add_le_add (dist_le r₁) (dist_le r₂)
        _ = (r₁.append r₂).length := (Walk.length_append r₁ r₂).symm
        _ = r.length := by rw [hr₁₂]
        _ = H.dist a b := hr_len
    rw [hdist x hx u hu, hdist y hy v hv, hdist x hx v hv, hdist y hy u hu]
    ac_rfl
  · have h1 : ¬H.Reachable x u := hreach
    have h2 : ¬H.Reachable y v := fun h ↦ hreach (hxy.reachable.trans (h.trans huv.symm.reachable))
    have h3 : ¬H.Reachable x v := fun h ↦ hreach (h.trans huv.symm.reachable)
    have h4 : ¬H.Reachable y u := fun h ↦ hreach (hxy.reachable.trans h)
    rw [dist_eq_zero_of_not_reachable h1, dist_eq_zero_of_not_reachable h2,
      dist_eq_zero_of_not_reachable h3, dist_eq_zero_of_not_reachable h4]

/-- Compatibility alias exposing `PaperLib.SimpleGraph.IsLeafBlock` via `SimpleGraph` dot
notation. -/
abbrev _root_.SimpleGraph.IsLeafBlock {V : Type*} (G : SimpleGraph V) (B : Set V) : Prop :=
  PaperLib.SimpleGraph.IsLeafBlock G B

/-- If `f : V → (Fin n → Bool)` is an isometric embedding of `G` into the hypercube $Q_n$,
`B : ι → Set V` is an injective family of leaf blocks (`SimpleGraph.IsLeafBlock`) of `G`, and
for each `i : ι` the coordinate $\Theta$-class $\Theta_{c(i)}(G)$ contains an edge with both
endpoints in `B i`, then $\bigcup_{i : \iota} \Theta_{c(i)}(G)$ is an edge general position set
of `G`. -/
theorem isEdgeGeneralPositionSet_iUnion_leafBlock_theta {G : SimpleGraph V}
    {n : ℕ} {f : V → (Fin n → Bool)} (hf : IsIsometricEmbedding G (hypercubeGraph n) f)
    {ι : Type*} (B : ι → Set V) (hB : ∀ i, G.IsLeafBlock (B i)) (hB_inj : Function.Injective B)
    (c : ι → Fin n)
    (h_edge_in_B : ∀ i, ∃ x y,
      G.Adj x y ∧ x ∈ B i ∧ y ∈ B i ∧ s(x, y) ∈ coordThetaClass G f (c i)) :
    IsEdgeGeneralPositionSet G (⋃ i, coordThetaClass G f (c i)) := by
  have : Finite V := Finite.of_injective f hf.injective
  have hsub_block : ∀ i {u v : V}, s(u, v) ∈ coordThetaClass G f (c i) → u ∈ B i ∧ v ∈ B i := by
    intro i u v huv
    have hadj : G.Adj u v := (mem_coordEdgeSet.mp huv).1
    obtain ⟨C, hC, huvC⟩ := hadj.exists_isBlock_superset_pair
    obtain ⟨xi, yi, hxi_yi, hxiB, hyiB, hi_mem⟩ := h_edge_in_B i
    have htheta : DjokovicWinkler G s(u, v) s(xi, yi) :=
      (isIsometricEmbedding_hypercubeGraph_djokovicWinkler_iff hf
        (coordEdgeSet_subset_edgeSet G f (c i) huv)
        (coordEdgeSet_subset_edgeSet G f (c i) hi_mem)).mpr ⟨c i, huv, hi_mem⟩
    have hCB : C = B i := by
      by_contra hne
      exact not_djokovicWinkler_of_ne_isBlock (IsIsometricEmbedding.id G) hC (hB i).isBlock hne
        hadj (huvC (by simp)) (huvC (by simp)) hxi_yi hxiB hyiB htheta
    subst hCB
    exact ⟨huvC (by simp), huvC (by simp)⟩
  have hno_internal : ∀ i {u v : V} (p : G.Walk u v), p.IsPath →
      ∀ {w : V}, w ∈ B i → w ≠ (hB i).existsUnique_cutVertex.choose → w ∈ p.support →
      u ∈ B i \ {(hB i).existsUnique_cutVertex.choose} ∨
        v ∈ B i \ {(hB i).existsUnique_cutVertex.choose} := by
    intro i u v p hp w hwB hwa hw_supp
    set a := (hB i).existsUnique_cutVertex.choose
    have ha : G.IsCutVertex a := (hB i).existsUnique_cutVertex.choose_spec.1.1
    have haB : a ∈ B i := (hB i).existsUnique_cutVertex.choose_spec.1.2
    by_contra hneither
    rw [not_or] at hneither
    obtain ⟨q, r, hqr⟩ := Walk.mem_support_iff_exists_append.mp hw_supp
    have ha_q : a ∈ q.support := by
      by_cases hua : u = a
      · subst hua; exact q.start_mem_support
      · have huB : u ∉ B i := fun huB ↦ hneither.1 ⟨huB, hua⟩
        have := (hB i).mem_support_of_mem_of_notMem ha haB hwB huB q.reverse
        rwa [Walk.support_reverse, List.mem_reverse] at this
    have ha_r : a ∈ r.support := by
      by_cases hva : v = a
      · subst hva; exact r.end_mem_support
      · have hvB : v ∉ B i := fun hvB ↦ hneither.2 ⟨hvB, hva⟩
        exact (hB i).mem_support_of_mem_of_notMem ha haB hwB hvB r
    have hnodup := hp.support_nodup
    rw [hqr, Walk.support_append] at hnodup
    have ha_tail : a ∈ r.support.tail := by
      cases r with
      | nil =>
        simp only [Walk.support_nil, List.mem_singleton] at ha_r
        exact False.elim (hwa ha_r.symm)
      | @cons _ y _ hadj r' =>
        simp only [Walk.support_cons, List.mem_cons] at ha_r ⊢
        rcases ha_r with rfl | hmem
        · exact False.elim (hwa rfl)
        · exact hmem
    exact (List.nodup_append.mp hnodup).2.2 a ha_q a ha_tail rfl
  refine isEdgeGeneralPositionSet_iff.mpr
    ⟨Set.iUnion_subset fun i ↦ coordEdgeSet_subset_edgeSet G f (c i), ?_⟩
  intro u v p hp e₁ he₁ e₂ he₂ e₃ he₃ hp₁ hp₂ hp₃
  rw [Set.mem_iUnion] at he₁ he₂ he₃
  obtain ⟨i₁, he₁⟩ := he₁
  obtain ⟨i₂, he₂⟩ := he₂
  obtain ⟨i₃, he₃⟩ := he₃
  by_cases h12 : i₁ = i₂
  · subst h12; exact Or.inl (Walk.IsGeodesic.not_two_mem_coordThetaClass hf hp he₁ he₂ hp₁ hp₂)
  · by_cases h13 : i₁ = i₃
    · subst h13
      exact Or.inr (Or.inl (Walk.IsGeodesic.not_two_mem_coordThetaClass hf hp he₁ he₃ hp₁ hp₃))
    · by_cases h23 : i₂ = i₃
      · subst h23
        exact Or.inr (Or.inr (Walk.IsGeodesic.not_two_mem_coordThetaClass hf hp he₂ he₃ hp₂ hp₃))
      · exfalso
        have hexists_w : ∀ r : Fin 3,
            let idx := ![i₁, i₂, i₃] r
            u ∈ B idx \ {(hB idx).existsUnique_cutVertex.choose} ∨
              v ∈ B idx \ {(hB idx).existsUnique_cutVertex.choose} := by
          intro r
          fin_cases r
          · induction e₁ using Sym2.ind with
            | _ x y =>
              obtain ⟨hxB, hyB⟩ := hsub_block i₁ he₁
              have hxy_ne : x ≠ y := (mem_coordEdgeSet.mp he₁).1.ne
              have hx_supp : x ∈ p.support :=
                Walk.fst_mem_support_of_mem_edges p (Walk.mem_edgeSet.mp hp₁)
              have hy_supp : y ∈ p.support :=
                Walk.snd_mem_support_of_mem_edges p (Walk.mem_edgeSet.mp hp₁)
              by_cases hxa : x = (hB i₁).existsUnique_cutVertex.choose
              · exact hno_internal i₁ p hp.isPath hyB (fun h ↦ hxy_ne (hxa.trans h.symm)) hy_supp
              · exact hno_internal i₁ p hp.isPath hxB hxa hx_supp
          · induction e₂ using Sym2.ind with
            | _ x y =>
              obtain ⟨hxB, hyB⟩ := hsub_block i₂ he₂
              have hxy_ne : x ≠ y := (mem_coordEdgeSet.mp he₂).1.ne
              have hx_supp : x ∈ p.support :=
                Walk.fst_mem_support_of_mem_edges p (Walk.mem_edgeSet.mp hp₂)
              have hy_supp : y ∈ p.support :=
                Walk.snd_mem_support_of_mem_edges p (Walk.mem_edgeSet.mp hp₂)
              by_cases hxa : x = (hB i₂).existsUnique_cutVertex.choose
              · exact hno_internal i₂ p hp.isPath hyB (fun h ↦ hxy_ne (hxa.trans h.symm)) hy_supp
              · exact hno_internal i₂ p hp.isPath hxB hxa hx_supp
          · induction e₃ using Sym2.ind with
            | _ x y =>
              obtain ⟨hxB, hyB⟩ := hsub_block i₃ he₃
              have hxy_ne : x ≠ y := (mem_coordEdgeSet.mp he₃).1.ne
              have hx_supp : x ∈ p.support :=
                Walk.fst_mem_support_of_mem_edges p (Walk.mem_edgeSet.mp hp₃)
              have hy_supp : y ∈ p.support :=
                Walk.snd_mem_support_of_mem_edges p (Walk.mem_edgeSet.mp hp₃)
              by_cases hxa : x = (hB i₃).existsUnique_cutVertex.choose
              · exact hno_internal i₃ p hp.isPath hyB (fun h ↦ hxy_ne (hxa.trans h.symm)) hy_supp
              · exact hno_internal i₃ p hp.isPath hxB hxa hx_supp
        have hd12 : Disjoint (B i₁ \ {(hB i₁).existsUnique_cutVertex.choose})
            (B i₂ \ {(hB i₂).existsUnique_cutVertex.choose}) :=
          (hB i₁).disjoint_diff (hB i₂).isBlock (fun h ↦ h12 (hB_inj h))
            (hB i₁).existsUnique_cutVertex.choose_spec.1.1
            (hB i₁).existsUnique_cutVertex.choose_spec.1.2 _
        have hd13 : Disjoint (B i₁ \ {(hB i₁).existsUnique_cutVertex.choose})
            (B i₃ \ {(hB i₃).existsUnique_cutVertex.choose}) :=
          (hB i₁).disjoint_diff (hB i₃).isBlock (fun h ↦ h13 (hB_inj h))
            (hB i₁).existsUnique_cutVertex.choose_spec.1.1
            (hB i₁).existsUnique_cutVertex.choose_spec.1.2 _
        have hd23 : Disjoint (B i₂ \ {(hB i₂).existsUnique_cutVertex.choose})
            (B i₃ \ {(hB i₃).existsUnique_cutVertex.choose}) :=
          (hB i₂).disjoint_diff (hB i₃).isBlock (fun h ↦ h23 (hB_inj h))
            (hB i₂).existsUnique_cutVertex.choose_spec.1.1
            (hB i₂).existsUnique_cutVertex.choose_spec.1.2 _
        rcases hexists_w 0 with hu1 | hv1 <;>
          rcases hexists_w 1 with hu2 | hv2 <;>
          rcases hexists_w 2 with hu3 | hv3
        · exact Set.disjoint_left.mp hd12 hu1 hu2
        · exact Set.disjoint_left.mp hd12 hu1 hu2
        · exact Set.disjoint_left.mp hd13 hu1 hu3
        · exact Set.disjoint_left.mp hd23 hv2 hv3
        · exact Set.disjoint_left.mp hd23 hu2 hu3
        · exact Set.disjoint_left.mp hd13 hv1 hv3
        · exact Set.disjoint_left.mp hd12 hv1 hv2
        · exact Set.disjoint_left.mp hd12 hv1 hv2

/-- Non-vacuity check on `pathGraph 3`: it is a partial cube whose two leaf blocks `{0, 1}` and
`{1, 2}` meet coordinate $\Theta$-classes `0` and `1` respectively, and their union is an edge
general position set. -/
theorem pathGraph_three_leafBlocks_isEdgeGeneralPositionSet :
    let f : Fin 3 → Fin 2 → Bool := ![ ![false, false], ![true, false], ![true, true] ]
    let c : Fin 2 → Fin 2 := ![0, 1]
    IsPartialCube (pathGraph 3) ∧
      IsEdgeGeneralPositionSet (pathGraph 3)
        (⋃ i : Fin 2, coordThetaClass (pathGraph 3) f (c i)) := by
  let f : Fin 3 → Fin 2 → Bool := ![ ![false, false], ![true, false], ![true, true] ]
  have h01 : (pathGraph 3).Adj 0 1 := by simp [pathGraph_adj]
  have h12 : (pathGraph 3).Adj 1 2 := by simp [pathGraph_adj]
  have hreach : ∀ u v : Fin 3, (pathGraph 3).Reachable u v := by
    intro u v
    fin_cases u <;> fin_cases v
    · exact .rfl
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact h01.symm.reachable
    · exact .rfl
    · exact h12.reachable
    · exact h12.symm.reachable.trans h01.symm.reachable
    · exact h12.symm.reachable
    · exact .rfl
  have hf : IsIsometricEmbedding (pathGraph 3) (hypercubeGraph 2) f := by
    refine IsIsometricEmbedding.of_dist_eq hreach
      (fun u v ↦ (connected_hypercubeGraph 2) _ _) fun u v ↦ ?_
    rw [dist_hypercubeGraph]
    have hd02 : (pathGraph 3).dist 0 2 = 2 := by
      have hle : (pathGraph 3).dist 0 2 ≤ 2 :=
        dist_le (Walk.cons h01 (Walk.cons h12 Walk.nil))
      have hne0 : (pathGraph 3).dist 0 2 ≠ 0 := by
        intro h0
        have heq := (hreach 0 2).dist_eq_zero_iff.mp h0
        cases heq
      have hne1 : (pathGraph 3).dist 0 2 ≠ 1 := by
        intro h1
        have hadj := (pathGraph 3).dist_eq_one_iff_adj.mp h1
        simp [pathGraph_adj] at hadj
      omega
    fin_cases u <;> fin_cases v <;> dsimp
    · simp [SimpleGraph.dist_self]
    · rw [(pathGraph 3).dist_eq_one_iff_adj.mpr h01]; decide
    · rw [hd02]; decide
    · rw [(pathGraph 3).dist_eq_one_iff_adj.mpr h01.symm]; decide
    · simp [SimpleGraph.dist_self]
    · rw [(pathGraph 3).dist_eq_one_iff_adj.mpr h12]; decide
    · rw [(pathGraph 3).dist_comm, hd02]; decide
    · rw [(pathGraph 3).dist_eq_one_iff_adj.mpr h12.symm]; decide
    · simp [SimpleGraph.dist_self]
  refine ⟨isPartialCube_iff.mpr ⟨⟨hreach⟩, 2, f, hf⟩, ?_⟩
  let B : Fin 2 → Set (Fin 3) := ![({0, 1} : Set (Fin 3)), ({1, 2} : Set (Fin 3))]
  let c : Fin 2 → Fin 2 := ![0, 1]
  refine isEdgeGeneralPositionSet_iUnion_leafBlock_theta hf B ?_ ?_ c ?_
  · intro i
    fin_cases i
    · exact PaperLib.SimpleGraph.isLeafBlock_pathGraph_three_left
    · exact PaperLib.SimpleGraph.isLeafBlock_pathGraph_three_right
  · intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · have h0 : (0 : Fin 3) ∈ B 1 := hij ▸ (by simp [B])
      simp [B] at h0
    · have h0 : (0 : Fin 3) ∈ B 1 := hij.symm ▸ (by simp [B])
      simp [B] at h0
    · rfl
  · intro i
    fin_cases i <;> dsimp [c]
    · exact ⟨0, 1, h01, by simp [B], by simp [B], mem_coordEdgeSet.mpr ⟨h01, by decide⟩⟩
    · exact ⟨1, 2, h12, by simp [B], by simp [B], mem_coordEdgeSet.mpr ⟨h12, by decide⟩⟩

end BlocksAndPartialCubes

section ExampleFig3

/-- Vertex type of the 12-vertex grid-minus-corners partial cube: the $4 \times 4$ grid
$\{0,1,2,3\}^2$ with its four corner vertices removed. -/
abbrev ExampleVertex12 : Type :=
  {p : Fin 4 × Fin 4 // ¬((p.1 = 0 ∨ p.1 = 3) ∧ (p.2 = 0 ∨ p.2 = 3))}

/-- The 12-vertex grid-minus-corners partial cube: two grid vertices are adjacent iff they share
one coordinate and differ by $1$ in the other coordinate. -/
@[expose] def examplePartialCube12 : SimpleGraph ExampleVertex12 where
  Adj u v :=
    ((u.1.1 == v.1.1 && (u.1.2.val + 1 == v.1.2.val || v.1.2.val + 1 == u.1.2.val)) ||
     (u.1.2 == v.1.2 && (u.1.1.val + 1 == v.1.1.val || v.1.1.val + 1 == u.1.1.val))) = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Decidability of adjacency in `examplePartialCube12`. -/
instance instDecidableRelExamplePartialCube12 :
    DecidableRel examplePartialCube12.Adj :=
  fun u v ↦ Bool.decEq
    ((u.1.1 == v.1.1 && (u.1.2.val + 1 == v.1.2.val || v.1.2.val + 1 == u.1.2.val)) ||
     (u.1.2 == v.1.2 && (u.1.1.val + 1 == v.1.1.val || v.1.1.val + 1 == u.1.1.val))) true

/-- Unary thermometer embedding of `ExampleVertex12` into $Q_6$. -/
@[expose] def exampleEmbed6 (u : ExampleVertex12) : Fin 6 → Bool :=
  ![decide (1 ≤ u.1.1.val), decide (2 ≤ u.1.1.val), decide (3 ≤ u.1.1.val),
    decide (1 ≤ u.1.2.val), decide (2 ≤ u.1.2.val), decide (3 ≤ u.1.2.val)]

/-- `examplePartialCube12` is isometrically embedded into $Q_6$ via `exampleEmbed6`, hence is a
partial cube. -/
theorem isIsometricEmbedding_examplePartialCube12 :
    IsIsometricEmbedding examplePartialCube12 (hypercubeGraph 6) exampleEmbed6 := by
  have hstep : ∀ a b : ExampleVertex12, a ≠ b →
      ∃ c : ExampleVertex12, examplePartialCube12.Adj a c ∧
        hammingDist (exampleEmbed6 c) (exampleEmbed6 b) + 1 =
          hammingDist (exampleEmbed6 a) (exampleEmbed6 b) := by
    decide
  have hreach_all : ∀ a b : ExampleVertex12, examplePartialCube12.Reachable a b := by
    suffices h : ∀ (d : ℕ) (a b : ExampleVertex12),
        hammingDist (exampleEmbed6 a) (exampleEmbed6 b) = d →
        examplePartialCube12.Reachable a b from fun a b ↦ h _ a b rfl
    intro d
    induction d with
    | zero =>
      intro a b hd
      have heq : a = b := by
        have : ∀ x y : ExampleVertex12,
            hammingDist (exampleEmbed6 x) (exampleEmbed6 y) = 0 → x = y := by decide
        exact this a b hd
      subst heq
      exact Reachable.refl a
    | succ d ih =>
      intro a b hd
      have hne : a ≠ b := fun hEq ↦ by subst hEq; simp at hd
      obtain ⟨c, hadj, hc⟩ := hstep a b hne
      exact hadj.reachable.trans (ih c b (by omega))
  let hhom : examplePartialCube12 →g hypercubeGraph 6 :=
    { toFun := exampleEmbed6
      map_rel' := by
        have h : ∀ a b : ExampleVertex12, examplePartialCube12.Adj a b →
            hammingDist (exampleEmbed6 a) (exampleEmbed6 b) = 1 := by decide
        intro a b hadj
        exact hypercubeGraph_adj_iff_hammingDist_eq_one.mpr (h a b hadj) }
  refine IsIsometricEmbedding.of_dist_eq hreach_all
    (fun _ _ ↦ (connected_hypercubeGraph 6) _ _) fun u v ↦ ?_
  refine le_antisymm ?_ ?_
  · exact hhom.dist_le (hreach_all u v)
  · rw [dist_hypercubeGraph]
    suffices hwalk : ∀ (d : ℕ) (a b : ExampleVertex12),
        hammingDist (exampleEmbed6 a) (exampleEmbed6 b) = d →
        examplePartialCube12.dist a b ≤ d from hwalk _ u v rfl
    intro d
    induction d with
    | zero =>
      intro a b hd
      have heq : a = b := by
        have : ∀ x y : ExampleVertex12,
            hammingDist (exampleEmbed6 x) (exampleEmbed6 y) = 0 → x = y := by decide
        exact this a b hd
      subst heq
      simp
    | succ d ih =>
      intro a b hd
      have hne : a ≠ b := fun hEq ↦ by subst hEq; simp at hd
      obtain ⟨c, hadj, hc⟩ := hstep a b hne
      have hcd : hammingDist (exampleEmbed6 c) (exampleEmbed6 b) = d := by omega
      calc examplePartialCube12.dist a b
          ≤ examplePartialCube12.dist a c + examplePartialCube12.dist c b :=
            hadj.reachable.dist_triangle_left b
        _ = 1 + examplePartialCube12.dist c b := by
            rw [examplePartialCube12.dist_eq_one_iff_adj.mpr hadj]
        _ ≤ 1 + d := Nat.add_le_add_left (ih c b hcd) 1
        _ = d + 1 := Nat.add_comm 1 d

/-- The 12-vertex grid-minus-corners graph `examplePartialCube12` is a partial cube. -/
theorem isPartialCube_examplePartialCube12 :
    IsPartialCube examplePartialCube12 := by
  have : Nonempty ExampleVertex12 := ⟨⟨(1, 0), by decide⟩⟩
  exact isPartialCube_iff.mpr
    ⟨⟨fun u v ↦ isIsometricEmbedding_examplePartialCube12.reachable_iff.mpr
        ((connected_hypercubeGraph 6) _ _)⟩,
      6, exampleEmbed6, isIsometricEmbedding_examplePartialCube12⟩

private def mkV12 (x y : Fin 4)
    (h : ¬((x = 0 ∨ x = 3) ∧ (y = 0 ∨ y = 3)) := by decide) : ExampleVertex12 :=
  ⟨(x, y), h⟩

/-- The coordinate $\Theta$-classes of `examplePartialCube12` have cardinality $4$ for
coordinates `1` and `4` (the middle horizontal and vertical cuts) and cardinality $2$ for the
remaining four outer cuts `0`, `2`, `3`, and `5`, confirming that $\Theta_1$ and $\Theta_4$ are
its two largest $\Theta$-classes. -/
theorem exampleCoordThetaClass_ncard (i : Fin 6) :
    (coordThetaClass examplePartialCube12 exampleEmbed6 i).ncard =
      if i = 1 ∨ i = 4 then 4 else 2 := by
  have check_eq : ∀ (k : Fin 6) (F : Finset (Sym2 ExampleVertex12)),
      (∀ x y : ExampleVertex12,
        (examplePartialCube12.Adj x y ∧ exampleEmbed6 x k ≠ exampleEmbed6 y k) ↔
          s(x, y) ∈ F) →
      (coordThetaClass examplePartialCube12 exampleEmbed6 k).ncard = F.card := by
    intro k F hF
    have hset : coordThetaClass examplePartialCube12 exampleEmbed6 k = (F : Set _) := by
      ext e
      induction e using Sym2.ind with
      | _ x y => simp only [mem_coordEdgeSet, Finset.mem_coe]; exact hF x y
    rw [hset, Set.ncard_coe_finset]
  fin_cases i
  · refine (check_eq 0 {s(mkV12 0 1, mkV12 1 1), s(mkV12 0 2, mkV12 1 2)}
      (by intro x y; fin_cases x <;> fin_cases y <;> decide)).trans (by decide)
  · refine (check_eq 1
      {s(mkV12 1 0, mkV12 2 0), s(mkV12 1 1, mkV12 2 1),
       s(mkV12 1 2, mkV12 2 2), s(mkV12 1 3, mkV12 2 3)}
      (by intro x y; fin_cases x <;> fin_cases y <;> decide)).trans (by decide)
  · refine (check_eq 2 {s(mkV12 2 1, mkV12 3 1), s(mkV12 2 2, mkV12 3 2)}
      (by intro x y; fin_cases x <;> fin_cases y <;> decide)).trans (by decide)
  · refine (check_eq 3 {s(mkV12 1 0, mkV12 1 1), s(mkV12 2 0, mkV12 2 1)}
      (by intro x y; fin_cases x <;> fin_cases y <;> decide)).trans (by decide)
  · refine (check_eq 4
      {s(mkV12 0 1, mkV12 0 2), s(mkV12 1 1, mkV12 1 2),
       s(mkV12 2 1, mkV12 2 2), s(mkV12 3 1, mkV12 3 2)}
      (by intro x y; fin_cases x <;> fin_cases y <;> decide)).trans (by decide)
  · refine (check_eq 5 {s(mkV12 1 2, mkV12 1 3), s(mkV12 2 2, mkV12 2 3)}
      (by intro x y; fin_cases x <;> fin_cases y <;> decide)).trans (by decide)

/-- The union of the two largest coordinate $\Theta$-classes of `examplePartialCube12`
($\Theta_1$ and $\Theta_4$, corresponding to the middle horizontal and middle vertical cuts) is an
edge general position set of cardinality $8$. -/
theorem exampleTwoLargestTheta_isEdgeGeneralPositionSet :
    IsEdgeGeneralPositionSet examplePartialCube12
      (coordThetaClass examplePartialCube12 exampleEmbed6 1 ∪
        coordThetaClass examplePartialCube12 exampleEmbed6 4) :=
  isEdgeGeneralPositionSet_coordThetaClass_union isIsometricEmbedding_examplePartialCube12 1 4

/-- Cardinality of the union of the two largest $\Theta$-classes of `examplePartialCube12`. -/
theorem exampleTwoLargestTheta_ncard :
    (coordThetaClass examplePartialCube12 exampleEmbed6 1 ∪
      coordThetaClass examplePartialCube12 exampleEmbed6 4).ncard = 8 := by
  let F : Finset (Sym2 ExampleVertex12) :=
    {s(mkV12 1 0, mkV12 2 0), s(mkV12 1 1, mkV12 2 1),
     s(mkV12 1 2, mkV12 2 2), s(mkV12 1 3, mkV12 2 3),
     s(mkV12 0 1, mkV12 0 2), s(mkV12 1 1, mkV12 1 2),
     s(mkV12 2 1, mkV12 2 2), s(mkV12 3 1, mkV12 3 2)}
  have hset : (coordThetaClass examplePartialCube12 exampleEmbed6 1 ∪
      coordThetaClass examplePartialCube12 exampleEmbed6 4) = (F : Set (Sym2 ExampleVertex12)) := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [Set.mem_union, mem_coordEdgeSet, Finset.mem_coe]
      fin_cases x <;> fin_cases y <;> decide
  rw [hset, Set.ncard_coe_finset]
  decide

/-- The union of the four outer coordinate $\Theta$-classes of `examplePartialCube12`
($\Theta_0, \Theta_2, \Theta_3, \Theta_5$) forms an edge general position set of cardinality $8$.
-/
theorem exampleFourTheta_isEdgeGeneralPositionSet :
    IsEdgeGeneralPositionSet examplePartialCube12
      (coordThetaClass examplePartialCube12 exampleEmbed6 0 ∪
        coordThetaClass examplePartialCube12 exampleEmbed6 2 ∪
        coordThetaClass examplePartialCube12 exampleEmbed6 3 ∪
        coordThetaClass examplePartialCube12 exampleEmbed6 5) := by
  have hgeod_coord : ∀ {a b w : ExampleVertex12} (p : examplePartialCube12.Walk a b),
      p.IsGeodesic → w ∈ p.support → ∀ k : Fin 6,
      exampleEmbed6 a k = exampleEmbed6 b k → exampleEmbed6 w k = exampleEmbed6 a k := by
    intro a b w p hp hw k hab
    obtain ⟨q, r, hqr⟩ := Walk.mem_support_iff_exists_append.mp hw
    have hlen : p.length = q.length + r.length := by rw [hqr, Walk.length_append]
    have hsum : hammingDist (exampleEmbed6 a) (exampleEmbed6 w) +
        hammingDist (exampleEmbed6 w) (exampleEmbed6 b) =
        hammingDist (exampleEmbed6 a) (exampleEmbed6 b) := by
      have hp_dist : p.length = hammingDist (exampleEmbed6 a) (exampleEmbed6 b) := by
        have hiso : examplePartialCube12.dist a b =
            (hypercubeGraph 6).dist (exampleEmbed6 a) (exampleEmbed6 b) :=
          (isIsometricEmbedding_examplePartialCube12.dist_eq a b).symm
        rw [hp, hiso, dist_hypercubeGraph]
      have h1 : hammingDist (exampleEmbed6 a) (exampleEmbed6 w) ≤ q.length := by
        rw [← dist_hypercubeGraph, isIsometricEmbedding_examplePartialCube12.dist_eq]
        exact dist_le q
      have h2 : hammingDist (exampleEmbed6 w) (exampleEmbed6 b) ≤ r.length := by
        rw [← dist_hypercubeGraph, isIsometricEmbedding_examplePartialCube12.dist_eq]
        exact dist_le r
      have h3 : hammingDist (exampleEmbed6 a) (exampleEmbed6 b) ≤
          hammingDist (exampleEmbed6 a) (exampleEmbed6 w) +
            hammingDist (exampleEmbed6 w) (exampleEmbed6 b) := by
        rw [← dist_hypercubeGraph, isIsometricEmbedding_examplePartialCube12.dist_eq,
          ← dist_hypercubeGraph, isIsometricEmbedding_examplePartialCube12.dist_eq,
          ← dist_hypercubeGraph, isIsometricEmbedding_examplePartialCube12.dist_eq]
        exact q.reachable.dist_triangle_left b
      omega
    simp only [hammingDist, Finset.card_filter] at hsum
    have hle_j : ∀ j : Fin 6,
        (if exampleEmbed6 a j ≠ exampleEmbed6 b j then 1 else 0) ≤
        (if exampleEmbed6 a j ≠ exampleEmbed6 w j then 1 else 0) +
          (if exampleEmbed6 w j ≠ exampleEmbed6 b j then 1 else 0) := by
      intro j
      cases exampleEmbed6 a j <;> cases exampleEmbed6 w j <;> cases exampleEmbed6 b j <;> simp
    by_contra hne
    have hstrict :
        (if exampleEmbed6 a k ≠ exampleEmbed6 b k then 1 else 0) <
        (if exampleEmbed6 a k ≠ exampleEmbed6 w k then 1 else 0) +
          (if exampleEmbed6 w k ≠ exampleEmbed6 b k then 1 else 0) := by
      generalize exampleEmbed6 a k = ba, exampleEmbed6 w k = bw, exampleEmbed6 b k = bb at hab hne ⊢
      cases ba <;> cases bw <;> cases bb <;> simp_all
    have hlt := Finset.sum_lt_sum (fun j _ ↦ hle_j j) ⟨k, Finset.mem_univ k, hstrict⟩
    rw [Finset.sum_add_distrib] at hlt
    omega
  have hθ0 : ∀ {a b : ExampleVertex12} {p : examplePartialCube12.Walk a b}, p.IsGeodesic →
      ∀ {e}, e ∈ coordThetaClass examplePartialCube12 exampleEmbed6 0 → e ∈ p.edgeSet →
      a.1.1 = 0 ∨ b.1.1 = 0 := by
    intro a b p hp e he hpe
    induction e using Sym2.ind with
    | _ x y =>
      have h0 : x.1.1 = 0 ∨ y.1.1 = 0 := by
        obtain ⟨h1, h2⟩ := mem_coordEdgeSet.mp he
        revert h1 h2
        fin_cases x <;> fin_cases y <;> decide
      have hx : x ∈ p.support := Walk.fst_mem_support_of_mem_edges p (Walk.mem_edgeSet.mp hpe)
      have hy : y ∈ p.support := Walk.snd_mem_support_of_mem_edges p (Walk.mem_edgeSet.mp hpe)
      by_cases ha0 : a.1.1 = 0
      · exact Or.inl ha0
      · by_cases hb0 : b.1.1 = 0
        · exact Or.inr hb0
        · exfalso
          have hab : exampleEmbed6 a 0 = exampleEmbed6 b 0 := by
            revert ha0 hb0; fin_cases a <;> fin_cases b <;> decide
          rcases h0 with hx0 | hy0
          · have := hgeod_coord p hp hx 0 hab
            revert hx0 ha0 this; fin_cases x <;> fin_cases a <;> decide
          · have := hgeod_coord p hp hy 0 hab
            revert hy0 ha0 this; fin_cases y <;> fin_cases a <;> decide
  have hθ2 : ∀ {a b : ExampleVertex12} {p : examplePartialCube12.Walk a b}, p.IsGeodesic →
      ∀ {e}, e ∈ coordThetaClass examplePartialCube12 exampleEmbed6 2 → e ∈ p.edgeSet →
      a.1.1 = 3 ∨ b.1.1 = 3 := by
    intro a b p hp e he hpe
    induction e using Sym2.ind with
    | _ x y =>
      have h3 : x.1.1 = 3 ∨ y.1.1 = 3 := by
        obtain ⟨h1, h2⟩ := mem_coordEdgeSet.mp he
        revert h1 h2
        fin_cases x <;> fin_cases y <;> decide
      have hx : x ∈ p.support := Walk.fst_mem_support_of_mem_edges p (Walk.mem_edgeSet.mp hpe)
      have hy : y ∈ p.support := Walk.snd_mem_support_of_mem_edges p (Walk.mem_edgeSet.mp hpe)
      by_cases ha3 : a.1.1 = 3
      · exact Or.inl ha3
      · by_cases hb3 : b.1.1 = 3
        · exact Or.inr hb3
        · exfalso
          have hab : exampleEmbed6 a 2 = exampleEmbed6 b 2 := by
            revert ha3 hb3; fin_cases a <;> fin_cases b <;> decide
          rcases h3 with hx3 | hy3
          · have := hgeod_coord p hp hx 2 hab
            revert hx3 ha3 this; fin_cases x <;> fin_cases a <;> decide
          · have := hgeod_coord p hp hy 2 hab
            revert hy3 ha3 this; fin_cases y <;> fin_cases a <;> decide
  have hθ3 : ∀ {a b : ExampleVertex12} {p : examplePartialCube12.Walk a b}, p.IsGeodesic →
      ∀ {e}, e ∈ coordThetaClass examplePartialCube12 exampleEmbed6 3 → e ∈ p.edgeSet →
      a.1.2 = 0 ∨ b.1.2 = 0 := by
    intro a b p hp e he hpe
    induction e using Sym2.ind with
    | _ x y =>
      have h0 : x.1.2 = 0 ∨ y.1.2 = 0 := by
        obtain ⟨h1, h2⟩ := mem_coordEdgeSet.mp he
        revert h1 h2
        fin_cases x <;> fin_cases y <;> decide
      have hx : x ∈ p.support := Walk.fst_mem_support_of_mem_edges p (Walk.mem_edgeSet.mp hpe)
      have hy : y ∈ p.support := Walk.snd_mem_support_of_mem_edges p (Walk.mem_edgeSet.mp hpe)
      by_cases ha0 : a.1.2 = 0
      · exact Or.inl ha0
      · by_cases hb0 : b.1.2 = 0
        · exact Or.inr hb0
        · exfalso
          have hab : exampleEmbed6 a 3 = exampleEmbed6 b 3 := by
            revert ha0 hb0; fin_cases a <;> fin_cases b <;> decide
          rcases h0 with hx0 | hy0
          · have := hgeod_coord p hp hx 3 hab
            revert hx0 ha0 this; fin_cases x <;> fin_cases a <;> decide
          · have := hgeod_coord p hp hy 3 hab
            revert hy0 ha0 this; fin_cases y <;> fin_cases a <;> decide
  have hθ5 : ∀ {a b : ExampleVertex12} {p : examplePartialCube12.Walk a b}, p.IsGeodesic →
      ∀ {e}, e ∈ coordThetaClass examplePartialCube12 exampleEmbed6 5 → e ∈ p.edgeSet →
      a.1.2 = 3 ∨ b.1.2 = 3 := by
    intro a b p hp e he hpe
    induction e using Sym2.ind with
    | _ x y =>
      have h3 : x.1.2 = 3 ∨ y.1.2 = 3 := by
        obtain ⟨h1, h2⟩ := mem_coordEdgeSet.mp he
        revert h1 h2
        fin_cases x <;> fin_cases y <;> decide
      have hx : x ∈ p.support := Walk.fst_mem_support_of_mem_edges p (Walk.mem_edgeSet.mp hpe)
      have hy : y ∈ p.support := Walk.snd_mem_support_of_mem_edges p (Walk.mem_edgeSet.mp hpe)
      by_cases ha3 : a.1.2 = 3
      · exact Or.inl ha3
      · by_cases hb3 : b.1.2 = 3
        · exact Or.inr hb3
        · exfalso
          have hab : exampleEmbed6 a 5 = exampleEmbed6 b 5 := by
            revert ha3 hb3; fin_cases a <;> fin_cases b <;> decide
          rcases h3 with hx3 | hy3
          · have := hgeod_coord p hp hx 5 hab
            revert hx3 ha3 this; fin_cases x <;> fin_cases a <;> decide
          · have := hgeod_coord p hp hy 5 hab
            revert hy3 ha3 this; fin_cases y <;> fin_cases a <;> decide
  refine isEdgeGeneralPositionSet_iff.mpr ⟨Set.union_subset (Set.union_subset (Set.union_subset
    (coordEdgeSet_subset_edgeSet _ _ _) (coordEdgeSet_subset_edgeSet _ _ _))
    (coordEdgeSet_subset_edgeSet _ _ _)) (coordEdgeSet_subset_edgeSet _ _ _), ?_⟩
  intro a b p hp e₁ he₁ e₂ he₂ e₃ he₃ hp₁ hp₂ hp₃
  have hno_all : ¬((a.1.1 = 0 ∨ b.1.1 = 0) ∧ (a.1.1 = 3 ∨ b.1.1 = 3) ∧
      ((a.1.2 = 0 ∨ b.1.2 = 0) ∨ (a.1.2 = 3 ∨ b.1.2 = 3))) := by
    have ha := a.2
    have hb := b.2
    simp only [Fin.ext_iff, Fin.val_zero] at ha hb ⊢
    omega
  have hno_all2 : ¬(((a.1.1 = 0 ∨ b.1.1 = 0) ∨ (a.1.1 = 3 ∨ b.1.1 = 3)) ∧
      (a.1.2 = 0 ∨ b.1.2 = 0) ∧ (a.1.2 = 3 ∨ b.1.2 = 3)) := by
    have ha := a.2
    have hb := b.2
    simp only [Fin.ext_iff, Fin.val_zero] at ha hb ⊢
    omega
  have hmem_four : ∀ {e}, e ∈ (coordThetaClass examplePartialCube12 exampleEmbed6 0 ∪
      coordThetaClass examplePartialCube12 exampleEmbed6 2 ∪
      coordThetaClass examplePartialCube12 exampleEmbed6 3 ∪
      coordThetaClass examplePartialCube12 exampleEmbed6 5) →
      ∃ c : Fin 6, (c = 0 ∨ c = 2 ∨ c = 3 ∨ c = 5) ∧
        e ∈ coordThetaClass examplePartialCube12 exampleEmbed6 c := by
    intro e he
    rcases he with ((h0 | h2) | h3) | h5
    · exact ⟨0, Or.inl rfl, h0⟩
    · exact ⟨2, Or.inr (Or.inl rfl), h2⟩
    · exact ⟨3, Or.inr (Or.inr (Or.inl rfl)), h3⟩
    · exact ⟨5, Or.inr (Or.inr (Or.inr rfl)), h5⟩
  obtain ⟨c₁, hc₁, he₁'⟩ := hmem_four he₁
  obtain ⟨c₂, hc₂, he₂'⟩ := hmem_four he₂
  obtain ⟨c₃, hc₃, he₃'⟩ := hmem_four he₃
  have hf := isIsometricEmbedding_examplePartialCube12
  by_cases h12 : c₁ = c₂
  · subst h12; exact Or.inl (Walk.IsGeodesic.not_two_mem_coordThetaClass hf hp he₁' he₂' hp₁ hp₂)
  · by_cases h13 : c₁ = c₃
    · subst h13
      exact Or.inr (Or.inl (Walk.IsGeodesic.not_two_mem_coordThetaClass hf hp he₁' he₃' hp₁ hp₃))
    · by_cases h23 : c₂ = c₃
      · subst h23
        exact Or.inr (Or.inr (Walk.IsGeodesic.not_two_mem_coordThetaClass hf hp he₂' he₃' hp₂ hp₃))
      · exfalso
        have hex : ∀ k : Fin 6, (k = c₁ ∨ k = c₂ ∨ k = c₃) →
            ∃ e ∈ coordThetaClass examplePartialCube12 exampleEmbed6 k, e ∈ p.edgeSet := by
          rintro k (rfl | rfl | rfl)
          · exact ⟨e₁, he₁', hp₁⟩
          · exact ⟨e₂, he₂', hp₂⟩
          · exact ⟨e₃, he₃', hp₃⟩
        have hfour_sub : ∀ (x y z : Fin 6),
            (x = 0 ∨ x = 2 ∨ x = 3 ∨ x = 5) →
            (y = 0 ∨ y = 2 ∨ y = 3 ∨ y = 5) →
            (z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 5) →
            x ≠ y → x ≠ z → y ≠ z →
            ((0 = x ∨ 0 = y ∨ 0 = z) ∧ (2 = x ∨ 2 = y ∨ 2 = z) ∧
              ((3 = x ∨ 3 = y ∨ 3 = z) ∨ (5 = x ∨ 5 = y ∨ 5 = z))) ∨
            (((0 = x ∨ 0 = y ∨ 0 = z) ∨ (2 = x ∨ 2 = y ∨ 2 = z)) ∧
              (3 = x ∨ 3 = y ∨ 3 = z) ∧ (5 = x ∨ 5 = y ∨ 5 = z)) := by
          intro x y z hx hy hz hxy hxz hyz
          simp only [Fin.ext_iff, Fin.val_zero] at hx hy hz hxy hxz hyz ⊢
          omega
        rcases hfour_sub c₁ c₂ c₃ hc₁ hc₂ hc₃ h12 h13 h23 with
          ⟨h0, h2, h35⟩ | ⟨h02, h3, h5⟩
        · obtain ⟨e0, he0, hp0⟩ := hex 0 h0
          obtain ⟨e2, he2, hp2'⟩ := hex 2 h2
          rcases h35 with h3 | h5
          · obtain ⟨e3, he3, hp3'⟩ := hex 3 h3
            exact hno_all ⟨hθ0 hp he0 hp0, hθ2 hp he2 hp2', Or.inl (hθ3 hp he3 hp3')⟩
          · obtain ⟨e5, he5, hp5'⟩ := hex 5 h5
            exact hno_all ⟨hθ0 hp he0 hp0, hθ2 hp he2 hp2', Or.inr (hθ5 hp he5 hp5')⟩
        · obtain ⟨e3, he3, hp3'⟩ := hex 3 h3
          obtain ⟨e5, he5, hp5'⟩ := hex 5 h5
          rcases h02 with h0 | h2
          · obtain ⟨e0, he0, hp0⟩ := hex 0 h0
            exact hno_all2 ⟨Or.inl (hθ0 hp he0 hp0), hθ3 hp he3 hp3', hθ5 hp he5 hp5'⟩
          · obtain ⟨e2, he2, hp2'⟩ := hex 2 h2
            exact hno_all2 ⟨Or.inr (hθ2 hp he2 hp2'), hθ3 hp he3 hp3', hθ5 hp he5 hp5'⟩

/-- Cardinality of the union of the four outer $\Theta$-classes of `examplePartialCube12`. -/
theorem exampleFourTheta_ncard :
    (coordThetaClass examplePartialCube12 exampleEmbed6 0 ∪
      coordThetaClass examplePartialCube12 exampleEmbed6 2 ∪
      coordThetaClass examplePartialCube12 exampleEmbed6 3 ∪
      coordThetaClass examplePartialCube12 exampleEmbed6 5).ncard = 8 := by
  let F : Finset (Sym2 ExampleVertex12) :=
    {s(mkV12 0 1, mkV12 1 1), s(mkV12 0 2, mkV12 1 2),
     s(mkV12 2 1, mkV12 3 1), s(mkV12 2 2, mkV12 3 2),
     s(mkV12 1 0, mkV12 1 1), s(mkV12 2 0, mkV12 2 1),
     s(mkV12 1 2, mkV12 1 3), s(mkV12 2 2, mkV12 2 3)}
  have hset : (coordThetaClass examplePartialCube12 exampleEmbed6 0 ∪
      coordThetaClass examplePartialCube12 exampleEmbed6 2 ∪
      coordThetaClass examplePartialCube12 exampleEmbed6 3 ∪
      coordThetaClass examplePartialCube12 exampleEmbed6 5) = (F : Set (Sym2 ExampleVertex12)) := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [Set.mem_union, mem_coordEdgeSet, Finset.mem_coe]
      fin_cases x <;> fin_cases y <;> decide
  rw [hset, Set.ncard_coe_finset]
  decide

/-- The edge general position number of the 12-vertex partial cube `examplePartialCube12` is $8$.
-/
theorem edgeGeneralPositionNum_examplePartialCube12 :
    edgeGeneralPositionNum examplePartialCube12 = 8 := by
  refine le_antisymm ?_ ?_
  · let u : Fin 4 → ExampleVertex12 :=
      ![mkV12 1 0, mkV12 1 0, mkV12 0 1, mkV12 0 1]
    let v : Fin 4 → ExampleVertex12 :=
      ![mkV12 2 3, mkV12 2 3, mkV12 3 2, mkV12 3 2]
    let p0 : examplePartialCube12.Walk (mkV12 1 0) (mkV12 2 3) :=
      Walk.cons (u := mkV12 1 0) (v := mkV12 1 1) (by decide)
        (Walk.cons (u := mkV12 1 1) (v := mkV12 1 2) (by decide)
          (Walk.cons (u := mkV12 1 2) (v := mkV12 1 3) (by decide)
            (Walk.cons (u := mkV12 1 3) (v := mkV12 2 3) (by decide) Walk.nil)))
    let p1 : examplePartialCube12.Walk (mkV12 1 0) (mkV12 2 3) :=
      Walk.cons (u := mkV12 1 0) (v := mkV12 2 0) (by decide)
        (Walk.cons (u := mkV12 2 0) (v := mkV12 2 1) (by decide)
          (Walk.cons (u := mkV12 2 1) (v := mkV12 2 2) (by decide)
            (Walk.cons (u := mkV12 2 2) (v := mkV12 2 3) (by decide) Walk.nil)))
    let p2 : examplePartialCube12.Walk (mkV12 0 1) (mkV12 3 2) :=
      Walk.cons (u := mkV12 0 1) (v := mkV12 0 2) (by decide)
        (Walk.cons (u := mkV12 0 2) (v := mkV12 1 2) (by decide)
          (Walk.cons (u := mkV12 1 2) (v := mkV12 2 2) (by decide)
            (Walk.cons (u := mkV12 2 2) (v := mkV12 3 2) (by decide) Walk.nil)))
    let p3 : examplePartialCube12.Walk (mkV12 0 1) (mkV12 3 2) :=
      Walk.cons (u := mkV12 0 1) (v := mkV12 1 1) (by decide)
        (Walk.cons (u := mkV12 1 1) (v := mkV12 2 1) (by decide)
          (Walk.cons (u := mkV12 2 1) (v := mkV12 3 1) (by decide)
            (Walk.cons (u := mkV12 3 1) (v := mkV12 3 2) (by decide) Walk.nil)))
    let p : ∀ i : Fin 4, examplePartialCube12.Walk (u i) (v i)
      | ⟨0, _⟩ => p0
      | ⟨1, _⟩ => p1
      | ⟨2, _⟩ => p2
      | ⟨3, _⟩ => p3
    have hp : ∀ i : Fin 4, (p i).IsGeodesic := by
      intro i
      fin_cases i <;>
        (rw [Walk.isGeodesic_iff]
         dsimp [p, u, v, p0, p1, p2, p3]
         rw [← isIsometricEmbedding_examplePartialCube12.dist_eq, dist_hypercubeGraph]
         decide)
    have hcov : examplePartialCube12.edgeSet ⊆ (⋃ i : Fin 4, (p i).edgeSet) ∪ ∅ := by
      intro e he
      left
      rw [Set.mem_iUnion]
      induction e using Sym2.ind with
      | _ x y =>
        simp only [Walk.mem_edgeSet, mem_edgeSet] at he ⊢
        fin_cases x <;> fin_cases y <;> revert he <;> decide
    have hle := edgeGeneralPositionNum_le_two_mul_of_geodesicEdgeCover u v p hp ∅
      (Set.empty_subset _) hcov
    simpa using hle
  · calc 8
        = (coordThetaClass examplePartialCube12 exampleEmbed6 1 ∪
            coordThetaClass examplePartialCube12 exampleEmbed6 4).ncard :=
          exampleTwoLargestTheta_ncard.symm
      _ ≤ edgeGeneralPositionNum examplePartialCube12 :=
          exampleTwoLargestTheta_isEdgeGeneralPositionSet.ncard_le_edgeGeneralPositionNum

end ExampleFig3

end

end Papers.arxiv_2304_10114
