module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandip Das, Sk Samim Islam, Ritam M Mitra,
   Sanchita Paul, "Burning a binary tree and its generalization", arXiv:2308.02825,
   https://arxiv.org/abs/2308.02825. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_02825.Defs
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Burning Algorithms for FBTNP and General Tree Bounds (`arXiv:2308.02825`, Sections 5–6)

Formalizes the burning number upper bounds for full binary trees that are not perfect (FBTNP) and
general trees from Sections 5.1, 5.2, and 6 (`\label{firstalgo}`, `\label{secondalgo}`,
`\label{generaltree}`) of Sandip Das, Sk Samim Islam, Ritam M Mitra, and Sanchita Paul, *Burning a
binary tree and its generalization* (`arXiv:2308.02825v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2308.02825».internalVerts`, `Papers.«arxiv-2308.02825».internalFinset`,
  `Papers.«arxiv-2308.02825».isTree_induce_internalVerts`,
  `Papers.«arxiv-2308.02825».two_mul_ncard_internalVerts_le`,
  `Papers.«arxiv-2308.02825».degreeTwoCount_eq_one_of_isFullBinaryTree`: internal-vertex subtree
  reduction and degree-`2` handshaking inequality.
- `Papers.«arxiv-2308.02825».burningNumber_le_ceil_sqrt_of_isFBTNP`,
  `Papers.«arxiv-2308.02825».isWellBurnable_of_isFBTNP`: Theorem 5 (`\label{firstalgo}`).
- `Papers.«arxiv-2308.02825».isTree_exists_dist_cover_q1`,
  `Papers.«arxiv-2308.02825».dense_triple_cover`,
  `Papers.«arxiv-2308.02825».isTree_exists_dist_cover_with_top_bonus`: strengthened tree ball-cover
  theorems with dense-triple peeling bonus.
- `Papers.«arxiv-2308.02825».burningNumber_le_of_card_add_degreeTwoCount_le`,
  `Papers.«arxiv-2308.02825».burningNumber_sq_lt_card_add_degreeTwoCount_add_eight`,
  `Papers.«arxiv-2308.02825».burningNumber_le_ceil_sqrt_card_add_degreeTwoCount_add_eight_sub_one`:
  Theorem 7 (`\label{generaltree}`).
- `Papers.«arxiv-2308.02825».burningNumber_sq_lt_card_add_nine_of_isFBTNP`,
  `Papers.«arxiv-2308.02825».burningNumber_le_ceil_sqrt_card_add_nine_sub_one_of_isFBTNP`:
  Theorem 6 (`\label{secondalgo}`).
- `Papers.«arxiv-2308.02825».degreeTwoCount_le_card_sub_two`,
  `Papers.«arxiv-2308.02825».burningNumber_le_ceil_sqrt_two_mul_card_add_six_sub_one`,
  `Papers.«arxiv-2308.02825».burningNumber_le_ceil_sqrt_four_thirds_card_add_eight_sub_one`,
  `Papers.«arxiv-2308.02825».burningNumber_le_ceil_sqrt_two_mul_card_add_six_sub_one_of_connected`:
  Section 6 general-tree and connected-graph corollaries.
-/

public section

namespace Papers.arxiv_2308_02825

open SimpleGraph

/-! ### 1. Internal-Vertex Subtree and Degree-2 Handshaking Inequality -/

section InternalVerts

variable {V : Type*} {T : SimpleGraph V}

/-- The set of internal (degree `≥ 2`) vertices of a graph `T`. -/
def internalVerts (T : SimpleGraph V) : Set V :=
  {v : V | 2 ≤ (T.neighborSet v).encard}

theorem internalVerts_def (T : SimpleGraph V) :
    internalVerts T = {v : V | 2 ≤ (T.neighborSet v).encard} := by
  rfl

@[simp, grind =]
theorem mem_internalVerts_iff {v : V} :
    v ∈ internalVerts T ↔ 2 ≤ (T.neighborSet v).encard := by
  rfl

theorem mem_internalVerts_iff_ncard [Finite V] {v : V} :
    v ∈ internalVerts T ↔ 2 ≤ (T.neighborSet v).ncard := by
  rw [mem_internalVerts_iff, ← (Set.toFinite (T.neighborSet v)).cast_ncard_eq]
  norm_cast

/-- The finite set of internal (degree `≥ 2`) vertices of a finite graph `T`. -/
noncomputable def internalFinset [Fintype V] (T : SimpleGraph V) : Finset V :=
  @Finset.filter V (fun v ↦ 2 ≤ (T.neighborSet v).encard) (Classical.decPred _) Finset.univ

theorem internalFinset_def [Fintype V] (T : SimpleGraph V) :
    internalFinset T =
      @Finset.filter V (fun v ↦ 2 ≤ (T.neighborSet v).encard)
        (Classical.decPred _) Finset.univ := by
  rfl

@[simp, grind =]
theorem mem_internalFinset_iff [Fintype V] {v : V} :
    v ∈ internalFinset T ↔ 2 ≤ (T.neighborSet v).encard := by
  simp [internalFinset_def]

@[simp]
theorem coe_internalFinset [Fintype V] (T : SimpleGraph V) :
    (internalFinset T : Set V) = internalVerts T := by
  ext v; simp

theorem card_internalFinset_eq_ncard [Fintype V] (T : SimpleGraph V) :
    (internalFinset T).card = (internalVerts T).ncard := by
  rw [← coe_internalFinset, Set.ncard_coe_finset]

private lemma one_le_degree_of_connected [Fintype V] [DecidableRel T.Adj]
    (hT : T.Connected) (hcard : 2 ≤ Fintype.card V) (v : V) : 1 ≤ T.degree v := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨w, hw⟩ := exists_ne v
  obtain ⟨p⟩ := hT v w
  cases p with
  | nil => exact (hw rfl).elim
  | cons hadj _ => exact Finset.card_pos.mpr ⟨_, (T.mem_neighborFinset _ _).mpr hadj⟩

private lemma ncard_neighborSet_eq_degree [Fintype V] [DecidableRel T.Adj] (v : V) :
    (T.neighborSet v).ncard = T.degree v := by
  rw [← T.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, T.coe_neighborFinset]

private lemma card_internalVerts_eq_filter [Fintype V] [DecidableRel T.Adj] :
    (internalVerts T).ncard = (Finset.univ.filter fun v : V ↦ 2 ≤ T.degree v).card := by
  rw [← Set.ncard_coe_finset]
  congr 1; ext v
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_internalVerts_iff_ncard, ncard_neighborSet_eq_degree]

/-- **Degree-2 Handshaking Inequality**: in any finite tree `T` with at least `2` vertices,
`2 * (internalVerts T).ncard ≤ Fintype.card V + degreeTwoCount T - 2`. -/
theorem two_mul_ncard_internalVerts_le [Fintype V] (hT : T.IsTree)
    (hcard : 2 ≤ Fintype.card V) :
    2 * (internalVerts T).ncard ≤ Fintype.card V + degreeTwoCount T - 2 := by
  classical
  have hsum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) ↦ show
      1 + (if 2 ≤ T.degree v then 2 else 0) ≤
        T.degree v + (if T.degree v = 2 then 1 else 0) by
    have := one_le_degree_of_connected hT.connected hcard v; split_ifs <;> omega
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    Finset.sum_ite] at hsum
  have hhand := T.sum_degrees_eq_twice_card_edges
  have hedge := hT.card_edgeFinset
  have hint := card_internalVerts_eq_filter (T := T)
  have hdeg2 := degreeTwoCount_eq_card_filter T
  omega

/-- Every finite tree `T` on `n ≥ 2` vertices has at most `n - 2` vertices of degree `2`
(`main.tex:837`). -/
theorem degreeTwoCount_le_card_sub_two [Fintype V] (hT : T.IsTree)
    (hcard : 2 ≤ Fintype.card V) :
    degreeTwoCount T ≤ Fintype.card V - 2 := by
  classical
  have hsum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) ↦
    show 2 ≤ T.degree v + (if T.degree v = 1 then 1 else 0) by
      have := one_le_degree_of_connected hT.connected hcard v; split_ifs <;> omega
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Finset.sum_ite, mul_one] at hsum
  have hhand := T.sum_degrees_eq_twice_card_edges
  have hedge := hT.card_edgeFinset
  have hdisj : Disjoint (Finset.univ.filter fun v : V ↦ T.degree v = 2)
      (Finset.univ.filter fun v : V ↦ T.degree v = 1) :=
    Finset.disjoint_filter.mpr fun _ _ h2 h1 ↦ by omega
  have hunion : (Finset.univ.filter fun v : V ↦ T.degree v = 2).card +
      (Finset.univ.filter fun v : V ↦ T.degree v = 1).card ≤ Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj]; exact Finset.card_le_univ _
  have hdeg2 := degreeTwoCount_eq_card_filter T
  omega

/-- Every finite tree on at least `3` vertices has at least one internal vertex. -/
theorem internalVerts_nonempty [Fintype V] (hT : T.IsTree) (hcard : 3 ≤ Fintype.card V) :
    (internalVerts T).Nonempty := by
  classical
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have hsum : ∑ v : V, T.degree v ≤ Fintype.card V := by
    calc ∑ v : V, T.degree v ≤ ∑ _v : V, 1 := Finset.sum_le_sum fun v _ ↦ by
          have hnot : v ∉ internalVerts T := hne ▸ Set.notMem_empty v
          rw [mem_internalVerts_iff_ncard, ncard_neighborSet_eq_degree] at hnot; omega
      _ = Fintype.card V := by simp
  have hhand := T.sum_degrees_eq_twice_card_edges
  have hedge := hT.card_edgeFinset
  omega

private lemma interior_getVert_mem_internalVerts [Finite V] (hT : T.IsTree) {u v : V}
    {i : ℕ} (hi0 : 0 < i) (hi : i < T.dist u v) :
    (hT.uniquePath u v).getVert i ∈ internalVerts T := by
  set p := hT.uniquePath u v
  have hlen : p.length = T.dist u v := hT.uniquePath_length_eq_dist u v
  have hadj1 : T.Adj (p.getVert (i - 1)) (p.getVert i) := by
    simpa [show i - 1 + 1 = i by omega] using p.adj_getVert_succ (i := i - 1) (by omega)
  have hadj2 : T.Adj (p.getVert i) (p.getVert (i + 1)) := p.adj_getVert_succ (by omega)
  have hne : p.getVert (i - 1) ≠ p.getVert (i + 1) := fun heq ↦ by
    have hd := dist_uniquePath_getVert_eq_sub hT (u := u) (v := v)
      (a := i - 1) (b := i + 1) (by omega) (by omega)
    rw [heq, SimpleGraph.dist_self] at hd; omega
  have hsub : ({p.getVert (i - 1), p.getVert (i + 1)} : Set V) ⊆ T.neighborSet (p.getVert i) := by
    rintro w (rfl | rfl)
    · exact hadj1.symm
    · exact hadj2
  rw [mem_internalVerts_iff_ncard]
  exact Set.ncard_pair hne ▸ Set.ncard_le_ncard hsub (Set.toFinite _)

private lemma uniquePath_support_subset_internalVerts [Finite V] (hT : T.IsTree) {u v : V}
    (hu : u ∈ internalVerts T) (hv : v ∈ internalVerts T) :
    ∀ w ∈ (hT.uniquePath u v).support, w ∈ internalVerts T := by
  intro w hw
  set p := hT.uniquePath u v
  have hlen : p.length = T.dist u v := hT.uniquePath_length_eq_dist u v
  obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hw
  by_cases hi0 : i = 0
  · subst hi0; simpa [p] using hu
  · by_cases hil : i = p.length
    · subst hil; simpa [p] using hv
    · exact interior_getVert_mem_internalVerts hT (by omega) (by omega)

/-- In any finite tree `T` on at least `3` vertices, the induced subgraph on `internalVerts T`
is a tree. -/
theorem isTree_induce_internalVerts [Fintype V] (hT : T.IsTree) (hcard : 3 ≤ Fintype.card V) :
    (T.induce (internalVerts T)).IsTree := by
  have : Nonempty (internalVerts T) := (internalVerts_nonempty hT hcard).to_subtype
  exact ⟨⟨fun u v ↦ ⟨(hT.uniquePath u.1 v.1).induce (internalVerts T)
    (uniquePath_support_subset_internalVerts hT u.2 v.2)⟩⟩,
    hT.isAcyclic.induce (internalVerts T)⟩

/-- Distances in `T.induce (internalVerts T)` agree with distances in `T`. -/
theorem dist_induce_internalVerts [Fintype V] (hT : T.IsTree) (hcard : 3 ≤ Fintype.card V)
    (u v : internalVerts T) :
    (T.induce (internalVerts T)).dist u v = T.dist u.1 v.1 := by
  have hTI := isTree_induce_internalVerts hT hcard
  apply le_antisymm
  · let q := (hT.uniquePath u.1 v.1).induce (internalVerts T)
      (uniquePath_support_subset_internalVerts hT u.2 v.2)
    have hqlen : q.length = (hT.uniquePath u.1 v.1).length := by
      rw [← q.length_map (Embedding.induce (internalVerts T)).toHom]
      exact congrArg Walk.length (Walk.map_induce _ _)
    exact (dist_le q).trans_eq (hqlen.trans (hT.uniquePath_length_eq_dist u.1 v.1))
  · obtain ⟨q, -, hq⟩ := hTI.connected.exists_path_of_dist u v
    rw [← hq]
    exact (dist_le (q.map (Embedding.induce (internalVerts T)).toHom)).trans_eq (q.length_map _)

/-- In any finite tree `T` on at least `3` vertices, every non-internal vertex (leaf) is adjacent
to an internal vertex. -/
theorem exists_adj_internalVerts [Fintype V] (hT : T.IsTree) (hcard : 3 ≤ Fintype.card V)
    {z : V} (hz : z ∉ internalVerts T) :
    ∃ p ∈ internalVerts T, T.Adj z p := by
  obtain ⟨u, hu⟩ := internalVerts_nonempty hT hcard
  have hzu : z ≠ u := fun h ↦ hz (h ▸ hu)
  set q := hT.uniquePath z u
  have hlen : q.length = T.dist z u := hT.uniquePath_length_eq_dist z u
  have hdpos : 0 < T.dist z u := by
    by_contra h0; exact hzu (hT.connected.dist_eq_zero_iff.mp (by omega))
  refine ⟨q.getVert 1, ?_, by simpa [q] using q.adj_getVert_succ (i := 0) (by omega)⟩
  by_cases h1 : T.dist z u = 1
  · have hq1 : q.getVert 1 = u := by simpa [hlen, h1] using q.getVert_length
    exact hq1.symm ▸ hu
  · exact interior_getVert_mem_internalVerts hT (by omega) (by omega)

/-- **Internal-Vertex Covering Transfer**: if `T.induce (internalVerts T)` is covered by balls of
radii `x ∈ Finset.range (k - 1)` for `k ≥ 2`, then `T.burningNumber ≤ k`. -/
theorem cover_of_internalVerts_cover [Fintype V] (hT : T.IsTree) (hcard : 3 ≤ Fintype.card V)
    {k : ℕ} (hk : 2 ≤ k)
    (hcov : ∃ c : ℕ → internalVerts T, ∀ u : internalVerts T,
      ∃ x ∈ Finset.range (k - 1), (T.induce (internalVerts T)).dist (c x) u ≤ x) :
    T.burningNumber ≤ k := by
  obtain ⟨c, hc⟩ := hcov
  obtain ⟨u₀, _⟩ := internalVerts_nonempty hT hcard
  let seq : Fin k → V := fun i ↦ if i.val < k - 1 then (c (k - 2 - i.val)).1 else u₀
  refine T.burningNumber_le_of_isBurningSeq (x := seq)
    (hT.connected.isBurningSeq_iff.mpr fun z ↦ ?_)
  by_cases hz : z ∈ internalVerts T
  · obtain ⟨x, hx, hdist⟩ := hc ⟨z, hz⟩
    rw [Finset.mem_range] at hx
    rw [dist_induce_internalVerts hT hcard] at hdist
    dsimp only at hdist
    refine ⟨⟨k - 2 - x, by omega⟩, ?_⟩
    simp only [seq, show k - 2 - x < k - 1 by omega, ↓reduceIte,
      show k - 2 - (k - 2 - x) = x by omega]
    omega
  · obtain ⟨p, hp, hadj⟩ := exists_adj_internalVerts hT hcard hz
    obtain ⟨x, hx, hdist⟩ := hc ⟨p, hp⟩
    rw [Finset.mem_range] at hx
    rw [dist_induce_internalVerts hT hcard] at hdist
    dsimp only at hdist
    refine ⟨⟨k - 2 - x, by omega⟩, ?_⟩
    simp only [seq, show k - 2 - x < k - 1 by omega, ↓reduceIte,
      show k - 2 - (k - 2 - x) = x by omega]
    have htri : T.dist (c x).1 z ≤ T.dist (c x).1 p + T.dist p z := hT.connected.dist_triangle
    have hpz : T.dist p z = 1 := dist_eq_one_iff_adj.mpr hadj.symm
    omega

private lemma neighborSet_eq_children_root (hT : T.IsTree) (o : V) :
    T.neighborSet o = hT.children o o := by
  ext w
  rw [mem_neighborSet, hT.mem_children_iff, hT.adj_iff_isChild_or_isChild (o := o)]
  exact ⟨fun h ↦ h.resolve_right fun hc ↦ hc.ne_root rfl, Or.inl⟩

private lemma neighborSet_eq_insert_children (hT : T.IsTree) {o v : V} (hv : v ≠ o) :
    T.neighborSet v = insert (hT.treeParent o v) (hT.children o v) ∧
      hT.treeParent o v ∉ hT.children o v := by
  refine ⟨?_, fun hmem ↦ ?_⟩
  · ext w
    rw [mem_neighborSet, Set.mem_insert_iff, hT.mem_children_iff,
      hT.adj_iff_isChild_or_isChild (o := o)]
    exact ⟨fun h ↦ h.elim Or.inr fun hp ↦ Or.inl (hT.isAncestor_treeParent_of_isChild hp).symm,
      fun h ↦ h.elim (fun hw ↦ hw ▸ Or.inr (hT.isChild_treeParent hv)) Or.inl⟩
  · rw [hT.mem_children_iff] at hmem
    have h1 := hmem.vertexLength_eq
    have h2 := hT.vertexLength_treeParent_add_one hv
    omega

/-- In any finite full binary tree on at least `3` vertices, the root is the unique vertex of
degree `2`, so `degreeTwoCount T = 1`. -/
theorem degreeTwoCount_eq_one_of_isFullBinaryTree [Fintype V] (hT : T.IsTree) {o : V}
    (hfbt : IsFullBinaryTree hT o) (hcard : 3 ≤ Fintype.card V) :
    degreeTwoCount T = 1 := by
  classical
  have hroot_deg : (T.neighborSet o).ncard = 2 := by
    have h1 := one_le_degree_of_connected hT.connected (by omega) o
    rw [← ncard_neighborSet_eq_degree] at h1
    rw [neighborSet_eq_children_root hT o] at h1 ⊢
    rcases (isFullBinaryTree_iff_ncard hT).mp hfbt o with h0 | h2 <;> omega
  have hset : (Finset.univ.filter fun v : V ↦ T.degree v = 2) = {o} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      ← ncard_neighborSet_eq_degree]
    refine ⟨fun hv2 ↦ ?_, fun h ↦ h ▸ hroot_deg⟩
    by_contra hvo
    obtain ⟨hins, hnot⟩ := neighborSet_eq_insert_children hT hvo
    have hnc : (T.neighborSet v).ncard = (hT.children o v).ncard + 1 := by
      rw [hins, Set.ncard_insert_of_notMem hnot (Set.toFinite _)]
    rcases (isFullBinaryTree_iff_ncard hT).mp hfbt v with h0 | h2 <;> omega
  rw [degreeTwoCount_eq_card_filter, hset, Finset.card_singleton]

/-- In any finite full binary tree on at least `3` vertices,
`2 * (internalVerts T).ncard = Fintype.card V - 1`. -/
theorem two_mul_ncard_internalVerts_eq_of_isFullBinaryTree [Fintype V] (hT : T.IsTree) {o : V}
    (hfbt : IsFullBinaryTree hT o) (hcard : 3 ≤ Fintype.card V) :
    2 * (internalVerts T).ncard = Fintype.card V - 1 := by
  classical
  have hsum : ∑ v : V, (1 + if 2 ≤ T.degree v then 2 else 0) =
      ∑ v : V, (T.degree v + if T.degree v = 2 then 1 else 0) :=
    Finset.sum_congr rfl fun v _ ↦ by
      by_cases hvo : v = o
      · subst hvo
        have h1 := one_le_degree_of_connected hT.connected (by omega) v
        rw [← ncard_neighborSet_eq_degree, neighborSet_eq_children_root hT v] at h1
        have hdeg : T.degree v = 2 := by
          rw [← ncard_neighborSet_eq_degree, neighborSet_eq_children_root hT v]
          rcases (isFullBinaryTree_iff_ncard hT).mp hfbt v with h0 | h2 <;> omega
        simp [hdeg]
      · obtain ⟨hins, hnot⟩ := neighborSet_eq_insert_children hT hvo
        have hdeg : T.degree v = (hT.children o v).ncard + 1 := by
          rw [← ncard_neighborSet_eq_degree, hins, Set.ncard_insert_of_notMem hnot (Set.toFinite _)]
        rcases (isFullBinaryTree_iff_ncard hT).mp hfbt v with h0 | h2 <;> simp [*]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    Finset.sum_ite] at hsum
  have hhand := T.sum_degrees_eq_twice_card_edges
  have hedge := hT.card_edgeFinset
  have hint := card_internalVerts_eq_filter (T := T)
  have hdeg2 := degreeTwoCount_eq_card_filter T
  have hdeg2_one := degreeTwoCount_eq_one_of_isFullBinaryTree hT hfbt hcard
  omega

/-- Every finite FBTNP has at least `3` vertices (since a 1-vertex tree is perfect). -/
theorem three_le_card_of_isFBTNP [Fintype V] (hT : T.IsTree) {o : V} (hfbtnp : IsFBTNP hT o) :
    3 ≤ Fintype.card V := by
  by_contra hlt
  rcases (isFullBinaryTree_iff_ncard hT).mp hfbtnp.isFullBinaryTree o with h0 | h2
  · have hall : ∀ v : V, v = o := fun v ↦ by
      by_contra hvo
      obtain ⟨c, ⟨hco, -⟩, -⟩ :=
        hT.mem_sector_ne_iff_existsUnique_child.mp ⟨hT.isAncestor_root o v, hvo⟩
      have hpos : 0 < (hT.children o o).ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨c, hco⟩
      omega
    exact hfbtnp.not_isPerfectBinaryTree ((isPerfectBinaryTree_iff hT).mpr ⟨hfbtnp.isFullBinaryTree,
      fun v _ ↦ by rw [hall v, SimpleGraph.dist_self, hT.height_eq_zero_iff.mpr hall]⟩)
  · have hnc : (insert o (hT.children o o)).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (fun hc ↦ (hT.mem_children_iff.mp hc).ne rfl)
        (Set.toFinite _), h2]
    have hle := Set.ncard_le_ncard (Set.subset_univ (insert o (hT.children o o))) (Set.toFinite _)
    rw [hnc, Set.ncard_univ, Nat.card_eq_fintype_card] at hle
    omega

end InternalVerts

/-! ### 2. Theorem 5 (`\label{firstalgo}`, Section 5.1) -/

section Theorem5

variable {V : Type*} {T : SimpleGraph V}

private lemma sum_range_two_mul_add_three_eq (k : ℕ) :
    ∑ x ∈ Finset.range k, (2 * x + 3) = (k + 1) ^ 2 - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have hpos : 1 ≤ (k + 1) ^ 2 := Nat.one_le_pow 2 (k + 1) (by omega)
    have hsq : (k + 1 + 1) ^ 2 = (k + 1) ^ 2 + 2 * k + 3 := by ring
    omega

/-- **Theorem 5 (Nat-squared form)**: any FBTNP on `n ≤ k ^ 2` vertices has burning number `≤ k`. -/
theorem burningNumber_le_of_card_le_sq_of_isFBTNP [Fintype V] (hT : T.IsTree) {o : V}
    (hfbtnp : IsFBTNP hT o) {k : ℕ} (hcard : Fintype.card V ≤ k ^ 2) :
    T.burningNumber ≤ k := by
  classical
  have h3 := three_le_card_of_isFBTNP hT hfbtnp
  have hk2 : 2 ≤ k := by nlinarith
  have hTI := isTree_induce_internalVerts hT h3
  have hR : (Finset.range (k - 1)).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  have hint := two_mul_ncard_internalVerts_eq_of_isFullBinaryTree hT hfbtnp.isFullBinaryTree h3
  have hcard_I : Fintype.card (internalVerts T) = (internalVerts T).ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hsum : 2 * Fintype.card (internalVerts T) ≤ ∑ x ∈ Finset.range (k - 1), (2 * x + 3) := by
    rw [sum_range_two_mul_add_three_eq, show k - 1 + 1 = k by omega, hcard_I, hint]; omega
  obtain ⟨c, hcov⟩ := hTI.exists_biUnion_closedBallFinset_eq_univ_of_two_mul_card_le hR hsum
  refine cover_of_internalVerts_cover hT h3 hk2 ⟨c, fun u ↦ ?_⟩
  have hu : u ∈ (Finset.range (k - 1)).biUnion
      (fun x ↦ (T.induce (internalVerts T)).closedBallFinset (c x) x) :=
    hcov ▸ Finset.mem_univ u
  obtain ⟨x, hx, hux⟩ := Finset.mem_biUnion.mp hu
  exact ⟨x, hx, hTI.connected.mem_closedBallFinset_iff.mp hux⟩

/-- **Theorem 5 (`\label{firstalgo}`, `IsWellBurnable` form)**: every FBTNP satisfies the Burning
Number Conjecture (`main.tex:190-192, 486-528`). -/
theorem isWellBurnable_of_isFBTNP [Fintype V] (hT : T.IsTree) {o : V} (hfbtnp : IsFBTNP hT o) :
    T.IsWellBurnable := by
  rw [isWellBurnable_iff]
  set k := ⌈Real.sqrt (Fintype.card V : ℝ)⌉₊
  have hle : Real.sqrt (Fintype.card V : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
  have hsq : (Fintype.card V : ℝ) ≤ (k : ℝ) ^ 2 := by
    have h0 : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
    have hsq' : Real.sqrt (Fintype.card V : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := by
      nlinarith [Real.sqrt_nonneg (Fintype.card V : ℝ)]
    rwa [Real.sq_sqrt h0] at hsq'
  exact burningNumber_le_of_card_le_sq_of_isFBTNP hT hfbtnp (by exact_mod_cast hsq)

/-- **Theorem 5 (`\label{firstalgo}`, real ceiling form)**: for any FBTNP `T` on `n` vertices,
`b(T) ≤ ⌈√n⌉` (`main.tex:190-192, 486-528`). -/
theorem burningNumber_le_ceil_sqrt_of_isFBTNP [Fintype V] (hT : T.IsTree) {o : V}
    (hfbtnp : IsFBTNP hT o) :
    (T.burningNumber : ℝ) ≤ ⌈Real.sqrt (Fintype.card V)⌉ := by
  have hwb := isWellBurnable_iff.mp (isWellBurnable_of_isFBTNP hT hfbtnp)
  have hcast : ((⌈Real.sqrt (Fintype.card V : ℝ)⌉₊ : ℕ) : ℤ) =
      ⌈Real.sqrt (Fintype.card V : ℝ)⌉ := Int.natCast_ceil_eq_ceil (Real.sqrt_nonneg _)
  have hz : (T.burningNumber : ℤ) ≤ ⌈Real.sqrt (Fintype.card V : ℝ)⌉ := by
    rw [← hcast]; exact_mod_cast hwb
  exact_mod_cast hz

end Theorem5

/-! ### 3. Strengthened Tree Ball-Cover Theorem and Theorem 7 (`\label{generaltree}`) -/

section StrengthenedTreeCover

universe u

/-- Per-ball vertex weight `q1 x`: `1` at radius `0`, and `x + 2` for `x ≥ 1`. -/
def q1 (x : ℕ) : ℕ :=
  if x = 0 then 1 else x + 2

theorem q1_def (x : ℕ) : q1 x = if x = 0 then 1 else x + 2 := by
  rfl

@[simp, grind =]
theorem q1_zero : q1 0 = 1 := by
  rfl

@[simp, grind =]
theorem q1_of_pos {x : ℕ} (hx : 0 < x) : q1 x = x + 2 := by
  rw [q1_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.ne_of_gt hx)

private lemma isTree_induce_compl_sector {W : Type*} {T : SimpleGraph W} (hT : T.IsTree)
    {o a : W} (ha : a ≠ o) : (T.induce (hT.sector o a)ᶜ).IsTree := by
  rw [hT.compl_sector_eq_bridgeReachSet_treeParent ha]
  exact hT.isTree_induce_bridgeReachSet (hT.treeParent o a) a

private lemma dist_val_le_induce {W : Type*} {T : SimpleGraph W} {S : Set W}
    (hS : (T.induce S).Connected) (x y : S) : T.dist x.1 y.1 ≤ (T.induce S).dist x y := by
  obtain ⟨q, -, hq⟩ := hS.exists_path_of_dist x y
  rw [← hq]
  exact (dist_le (q.map (Embedding.induce S).toHom)).trans_eq (q.length_map _)

private lemma exists_diam_pair {W : Type*} [Finite W] {T : SimpleGraph W} (hT : T.IsTree) :
    ∃ u₀ v₀ : W, ∀ a b : W, T.dist a b ≤ T.dist u₀ v₀ := by
  have := Fintype.ofFinite W
  have huniv : (Finset.univ : Finset W).Nonempty :=
    Finset.univ_nonempty_iff.mpr hT.connected.nonempty
  obtain ⟨⟨u₀, v₀⟩, -, hmax⟩ := Finset.exists_max_image (Finset.univ ×ˢ Finset.univ)
    (fun p : W × W ↦ T.dist p.1 p.2) (huniv.product huniv)
  exact ⟨u₀, v₀, fun a b ↦
    hmax (a, b) (Finset.mem_product.mpr ⟨Finset.mem_univ a, Finset.mem_univ b⟩)⟩

private lemma one_add_sum_erase_max'_le :
    ∀ (n : ℕ) {S : Finset ℕ} (hS : S.Nonempty), S.card = n →
      (∀ x ∈ S, 1 ≤ x) → (∀ r ∈ S, ∀ s ∈ S, r < s → 2 * r + 1 ≤ s) →
      1 + ∑ x ∈ S.erase (S.max' hS), (x + 1) ≤ S.max' hS
  | 0, _, hS, hcard, _, _ => (Finset.card_ne_zero.mpr hS hcard).elim
  | 1, S, hS, hcard, hpos, _ => by
    obtain ⟨m, rfl⟩ := Finset.card_eq_one.mp hcard
    simpa using hpos m (Finset.mem_singleton_self m)
  | n + 2, S, hS, hcard, hpos, hgap => by
    set m := S.max' hS
    have hm : m ∈ S := Finset.max'_mem S hS
    set S' := S.erase m
    have hcard' : S'.card = n + 1 := by rw [Finset.card_erase_of_mem hm, hcard]; omega
    have hS' : S'.Nonempty := Finset.card_pos.mp (by omega)
    set m' := S'.max' hS'
    have hm'_S' : m' ∈ S' := Finset.max'_mem S' hS'
    have hm'_S : m' ∈ S := Finset.mem_of_mem_erase hm'_S'
    have hm'_gap : 2 * m' + 1 ≤ m :=
      hgap m' hm'_S m hm
        (lt_of_le_of_ne (Finset.le_max' S m' hm'_S) (Finset.ne_of_mem_erase hm'_S'))
    have hih : 1 + ∑ x ∈ S'.erase m', (x + 1) ≤ m' :=
      one_add_sum_erase_max'_le (n + 1) hS' hcard'
        (fun x hx ↦ hpos x (Finset.mem_of_mem_erase hx))
        (fun r hr s hs hrs ↦
          hgap r (Finset.mem_of_mem_erase hr) s (Finset.mem_of_mem_erase hs) hrs)
    have hsplit : ∑ x ∈ S', (x + 1) = (m' + 1) + ∑ x ∈ S'.erase m', (x + 1) :=
      (Finset.add_sum_erase S' (fun x ↦ x + 1) hm'_S').symm
    rw [hsplit]
    omega

private lemma sum_q1_le_of_sparse {R : Finset ℕ} (hR : R.Nonempty) (hcard2 : 2 ≤ R.card)
    (hsparse : ∀ r ∈ R, ∀ s ∈ R, 1 ≤ r → r < s → 2 * r + 1 ≤ s) :
    ∑ x ∈ R, q1 x ≤ (2 * R.max' hR + 1) + (R.card - 1) := by
  set s_max := R.max' hR
  have hs_max_mem : s_max ∈ R := Finset.max'_mem R hR
  have hs_max_pos : 1 ≤ s_max := by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < R.card)
    have := Finset.le_max' R a ha; have := Finset.le_max' R b hb; omega
  have hsum_pos : ∀ A : Finset ℕ, (∀ x ∈ A, 1 ≤ x) →
      ∑ x ∈ A, q1 x = (∑ x ∈ A, (x + 1)) + A.card := fun A hA ↦ by
    calc ∑ x ∈ A, q1 x = ∑ x ∈ A, ((x + 1) + 1) :=
          Finset.sum_congr rfl fun x hx ↦ q1_of_pos (by have := hA x hx; omega)
      _ = (∑ x ∈ A, (x + 1)) + A.card := by rw [Finset.sum_add_distrib]; simp
  by_cases h0 : 0 ∈ R
  · set S := R.erase 0
    have hs_S : s_max ∈ S := Finset.mem_erase.mpr ⟨by omega, hs_max_mem⟩
    have hS : S.Nonempty := ⟨s_max, hs_S⟩
    have hmax_S : S.max' hS = s_max := le_antisymm
      (Finset.max'_le S hS s_max fun x hx ↦ Finset.le_max' R x (Finset.mem_of_mem_erase hx))
      (Finset.le_max' S s_max hs_S)
    have hpos_S : ∀ x ∈ S, 1 ≤ x := fun x hx ↦ by have := (Finset.mem_erase.mp hx).1; omega
    have hbound := one_add_sum_erase_max'_le S.card hS rfl hpos_S fun r hr s hs hrs ↦
      hsparse r (Finset.mem_of_mem_erase hr) s (Finset.mem_of_mem_erase hs) (hpos_S r hr) hrs
    rw [hmax_S] at hbound
    have hp0 : ∑ x ∈ R, q1 x = 1 + ∑ x ∈ S, q1 x := by
      simpa [q1_zero] using (Finset.add_sum_erase R q1 h0).symm
    have hps : ∑ x ∈ S, q1 x = (s_max + 2) + ∑ x ∈ S.erase s_max, q1 x := by
      simpa [q1_of_pos hs_max_pos] using (Finset.add_sum_erase S q1 hs_S).symm
    have hcard_S : S.card = R.card - 1 := Finset.card_erase_of_mem h0
    have hcard_Se : (S.erase s_max).card = S.card - 1 := Finset.card_erase_of_mem hs_S
    rw [hp0, hps, hsum_pos _ fun x hx ↦ hpos_S x (Finset.mem_of_mem_erase hx), hcard_Se, hcard_S]
    omega
  · have hpos_R : ∀ x ∈ R, 1 ≤ x := fun x hx ↦ by have : x ≠ 0 := fun h ↦ h0 (h ▸ hx); omega
    have hbound : 1 + ∑ x ∈ R.erase s_max, (x + 1) ≤ s_max :=
      one_add_sum_erase_max'_le R.card hR rfl hpos_R
        fun r hr s hs hrs ↦ hsparse r hr s hs (hpos_R r hr) hrs
    have hpr : ∑ x ∈ R, q1 x = (s_max + 2) + ∑ x ∈ R.erase s_max, q1 x := by
      simpa [q1_of_pos hs_max_pos] using (Finset.add_sum_erase R q1 hs_max_mem).symm
    have hcard_Re : (R.erase s_max).card = R.card - 1 := Finset.card_erase_of_mem hs_max_mem
    rw [hpr, hsum_pos _ fun x hx ↦ hpos_R x (Finset.mem_of_mem_erase hx), hcard_Re]
    omega

private lemma sparse_path_cover {W : Type*} [Fintype W] {T : SimpleGraph W} (hT : T.IsTree)
    {R : Finset ℕ} (hR : R.Nonempty) {u₀ v₀ : W} (hd : 2 * R.max' hR + 1 ≤ T.dist u₀ v₀)
    (hv_card : Fintype.card W ≤ (2 * R.max' hR + 1) + (R.card - 1)) :
    ∃ c : ℕ → W, ∀ z : W, ∃ x ∈ R, T.dist (c x) z ≤ x := by
  classical
  set s_max := R.max' hR
  have hs_max_mem : s_max ∈ R := Finset.max'_mem R hR
  set d := T.dist u₀ v₀
  set p := hT.uniquePath u₀ v₀
  set c_max : W := p.getVert s_max
  let B : Finset W := (Finset.range (2 * s_max + 1)).image fun k ↦ p.getVert k
  have hinj_B : Set.InjOn (fun k ↦ p.getVert k) (Finset.range (2 * s_max + 1) : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ heq
    dsimp only at heq; rw [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
    rcases le_total k₁ k₂ with hle | hle
    · have h0 := dist_uniquePath_getVert_eq_sub hT (u := u₀) (v := v₀) hle (by omega)
      rw [heq, SimpleGraph.dist_self] at h0; omega
    · have h0 := dist_uniquePath_getVert_eq_sub hT (u := u₀) (v := v₀) hle (by omega)
      rw [heq, SimpleGraph.dist_self] at h0; omega
  have hB_card : B.card = 2 * s_max + 1 := by
    rw [Finset.card_image_of_injOn hinj_B, Finset.card_range]
  have hB_cov : ∀ y ∈ B, T.dist c_max y ≤ s_max := by
    intro y hy
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
    rw [Finset.mem_range] at hk
    rcases le_total k s_max with hks | hsk
    · rw [dist_comm]
      have h : T.dist (p.getVert k) c_max = s_max - k :=
        dist_uniquePath_getVert_eq_sub hT (u := u₀) (v := v₀) hks (by omega)
      omega
    · have h : T.dist c_max (p.getVert k) = k - s_max :=
        dist_uniquePath_getVert_eq_sub hT (u := u₀) (v := v₀) hsk (by omega)
      omega
  let U : Finset W := Finset.univ \ B
  have hU_card : U.card ≤ (R.erase s_max).card := by
    have h1 : U.card + B.card = Fintype.card W := by
      simpa [U, Finset.card_univ] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ B)
    have h2 := Finset.card_erase_of_mem hs_max_mem
    change Fintype.card W ≤ (2 * s_max + 1) + (R.card - 1) at hv_card
    omega
  let R' : Finset ℕ := R.erase s_max
  let eU : U ≃ Fin U.card := U.equivFin
  let eR : R' ≃ Fin R'.card := R'.equivFin
  let c : ℕ → W := fun r ↦
    if hr : r ∈ R' then
      if hj : (eR ⟨r, hr⟩).val < U.card then (eU.symm ⟨(eR ⟨r, hr⟩).val, hj⟩).1 else c_max
    else c_max
  refine ⟨c, fun z ↦ ?_⟩
  by_cases hzB : z ∈ B
  · refine ⟨s_max, hs_max_mem, ?_⟩
    have hnot : s_max ∉ R' := Finset.notMem_erase s_max R
    simp only [c, hnot, ↓reduceDIte]
    exact hB_cov z hzB
  · have hzU : z ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzB⟩
    let j : Fin U.card := eU ⟨z, hzU⟩
    let r_sub : R' := eR.symm ⟨j.val, j.isLt.trans_le hU_card⟩
    refine ⟨r_sub.1, Finset.mem_of_mem_erase r_sub.2, ?_⟩
    have her : eR ⟨r_sub.1, r_sub.2⟩ = ⟨j.val, j.isLt.trans_le hU_card⟩ := eR.apply_symm_apply _
    have hcz : c r_sub.1 = z := by
      simp only [c, r_sub.2, ↓reduceDIte, her, j.isLt]
      exact congrArg Subtype.val (eU.symm_apply_apply ⟨z, hzU⟩)
    rw [hcz, SimpleGraph.dist_self]; exact Nat.zero_le _

private lemma ncard_sector_ge_of_tail {W : Type*} [Finite W] {T : SimpleGraph W} (hT : T.IsTree)
    {u₀ v₀ : W} {r : ℕ} (hrd : r ≤ T.dist u₀ v₀) :
    r + 1 ≤ (hT.sector u₀ ((hT.uniquePath u₀ v₀).getVert (T.dist u₀ v₀ - r))).ncard := by
  classical
  set d := T.dist u₀ v₀
  set p := hT.uniquePath u₀ v₀
  let Ptail : Finset W := (Finset.range (r + 1)).image fun j ↦ p.getVert (d - r + j)
  have hinj : Set.InjOn (fun j ↦ p.getVert (d - r + j)) (Finset.range (r + 1) : Set ℕ) := by
    intro j₁ hj₁ j₂ hj₂ heq
    dsimp only at heq; rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
    rcases le_total j₁ j₂ with hle | hle
    · have h0 := dist_uniquePath_getVert_eq_sub hT (u := u₀) (v := v₀) (a := d - r + j₁)
        (b := d - r + j₂) (by omega) (by omega)
      rw [heq, SimpleGraph.dist_self] at h0; omega
    · have h0 := dist_uniquePath_getVert_eq_sub hT (u := u₀) (v := v₀) (a := d - r + j₂)
        (b := d - r + j₁) (by omega) (by omega)
      rw [heq, SimpleGraph.dist_self] at h0; omega
  have hsub : (Ptail : Set W) ⊆ hT.sector u₀ (p.getVert (d - r)) := by
    intro y hy
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    rw [Finset.mem_range] at hj
    rw [IsTree.mem_sector_iff, hT.isAncestor_iff_dist_add_dist_eq]
    have h0 : T.dist u₀ (p.getVert (d - r)) = d - r := by
      simpa [p] using dist_uniquePath_getVert_eq_sub hT (u := u₀) (v := v₀) (a := 0) (b := d - r)
        (Nat.zero_le _) (by omega)
    have h1 : T.dist (p.getVert (d - r)) (p.getVert (d - r + j)) = j := by
      simpa [p] using dist_uniquePath_getVert_eq_sub hT (u := u₀) (v := v₀) (a := d - r)
        (b := d - r + j) (by omega) (by omega)
    have h2 : T.dist u₀ (p.getVert (d - r + j)) = d - r + j := by
      simpa [p] using dist_uniquePath_getVert_eq_sub hT (u := u₀) (v := v₀) (a := 0)
        (b := d - r + j) (Nat.zero_le _) (by omega)
    omega
  calc r + 1 = Ptail.card := by rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    _ = (Ptail : Set W).ncard := (Set.ncard_coe_finset Ptail).symm
    _ ≤ (hT.sector u₀ (p.getVert (d - r))).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)

private lemma path_step_props {W : Type*} [Finite W] {T : SimpleGraph W} (hT : T.IsTree)
    {u₀ v₀ : W} {i : ℕ} (hi1 : 1 ≤ i) (hid : i ≤ T.dist u₀ v₀) :
    let p := hT.uniquePath u₀ v₀
    let a := p.getVert i
    let b := p.getVert (i - 1)
    T.dist u₀ a = i ∧ T.dist u₀ b = i - 1 ∧ a ≠ u₀ ∧ T.Adj b a ∧ hT.IsChild u₀ b a ∧
      hT.sector u₀ a ⊆ hT.sector u₀ b ∧ (hT.sector u₀ a).ncard + 1 ≤ (hT.sector u₀ b).ncard := by
  intro p a b
  have hda : T.dist u₀ a = i := by
    simpa using dist_uniquePath_getVert_eq_sub hT (u := u₀) (v := v₀) (Nat.zero_le i) hid
  have hdb : T.dist u₀ b = i - 1 := by
    simpa using dist_uniquePath_getVert_eq_sub hT (u := u₀) (v := v₀) (Nat.zero_le (i - 1))
      (by omega)
  have hane : a ≠ u₀ := fun h ↦ by rw [h, SimpleGraph.dist_self] at hda; omega
  have hp_len : p.length = T.dist u₀ v₀ := hT.uniquePath_length_eq_dist u₀ v₀
  have hadj : T.Adj b a := by
    simpa [b, a, show i - 1 + 1 = i by omega] using p.adj_getVert_succ (i := i - 1) (by omega)
  have hch : hT.IsChild u₀ b a := hT.isChild_iff_adj_and_dist_eq.mpr ⟨hadj, by omega⟩
  have hsub : hT.sector u₀ a ⊆ hT.sector u₀ b := fun z hz ↦ hT.isAncestor_trans hch.isAncestor hz
  have hcard : (hT.sector u₀ a).ncard + 1 ≤ (hT.sector u₀ b).ncard := by
    have hins := Set.ncard_insert_of_notMem (hT.notMem_sector_of_isChild hch) (Set.toFinite _)
    have hle := Set.ncard_le_ncard
      (Set.insert_subset (hT.self_mem_sector u₀ b) hsub) (Set.toFinite _)
    omega
  exact ⟨hda, hdb, hane, hadj, hch, hsub, hcard⟩

private lemma sector_ncard_ge_add_of_sdiff_dist {W : Type*} [Finite W] {T : SimpleGraph W}
    (hT : T.IsTree) {u₀ a b z : W} (hsub : hT.sector u₀ a ⊆ hT.sector u₀ b)
    (hz : z ∈ hT.sector u₀ b \ hT.sector u₀ a) :
    (hT.sector u₀ a).ncard + (T.dist b z + 1) ≤ (hT.sector u₀ b).ncard := by
  classical
  let Q : Set W := ((hT.uniquePath b z).support.toFinset : Set W)
  have hQ_sub : Q ⊆ hT.sector u₀ b \ hT.sector u₀ a := fun y hy ↦ by
    have hy_supp : y ∈ (hT.uniquePath b z).support := List.mem_toFinset.mp (Finset.mem_coe.mp hy)
    have hdz := hT.dist_add_dist_eq_of_mem_uniquePath_support hy_supp
    have hub := hT.isAncestor_iff_dist_add_dist_eq.mp hz.1
    have htri1 : T.dist u₀ y ≤ T.dist u₀ b + T.dist b y := hT.connected.dist_triangle
    have htri2 : T.dist u₀ z ≤ T.dist u₀ y + T.dist y z := hT.connected.dist_triangle
    exact ⟨hT.isAncestor_iff_dist_add_dist_eq.mpr (by omega),
      fun hya ↦ hz.2 (hT.isAncestor_trans hya (hT.isAncestor_iff_dist_add_dist_eq.mpr (by omega)))⟩
  have hQ_card : Q.ncard = T.dist b z + 1 := by
    rw [Set.ncard_coe_finset,
      List.toFinset_card_of_nodup (hT.uniquePath_isPath b z).support_nodup,
      Walk.length_support, hT.uniquePath_length_eq_dist]
  have hdisj : Disjoint (hT.sector u₀ a) Q :=
    Set.disjoint_left.mpr fun y hya hyQ ↦ (hQ_sub hyQ).2 hya
  have hle := Set.ncard_le_ncard (Set.union_subset hsub fun y hyQ ↦ (hQ_sub hyQ).1) (Set.toFinite _)
  rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hQ_card] at hle
  exact hle

private lemma peel_sector_cover_step {W : Type*} {T : SimpleGraph W} (hT : T.IsTree)
    {R : Finset ℕ} {u₀ a c_a : W} (ha : a ≠ u₀) {t : ℕ} (ht_mem : t ∈ R)
    (hcov_sec : ∀ z ∈ hT.sector u₀ a, T.dist c_a z ≤ t)
    (hrem : ∃ c' : ℕ → ((hT.sector u₀ a)ᶜ : Set W), ∀ z : ((hT.sector u₀ a)ᶜ : Set W),
      ∃ x ∈ R.erase t, (T.induce (hT.sector u₀ a)ᶜ).dist (c' x) z ≤ x) :
    ∃ c : ℕ → W, ∀ z : W, ∃ x ∈ R, T.dist (c x) z ≤ x := by
  classical
  have hS_tree := isTree_induce_compl_sector hT ha
  obtain ⟨c', hc'⟩ := hrem
  refine ⟨fun x ↦ if x = t then c_a else (c' x).1, fun z ↦ ?_⟩
  by_cases hz : z ∈ hT.sector u₀ a
  · exact ⟨t, ht_mem, by simp [hcov_sec z hz]⟩
  · obtain ⟨x, hxR', hdist⟩ := hc' ⟨z, hz⟩
    refine ⟨x, Finset.mem_of_mem_erase hxR', ?_⟩
    simp only [Finset.ne_of_mem_erase hxR', ↓reduceIte]
    exact (dist_val_le_induce hS_tree.connected (c' x) ⟨z, hz⟩).trans hdist

private lemma card_compl_sector_add {W : Type*} [Fintype W] {T : SimpleGraph W} (hT : T.IsTree)
    (u₀ a : W) [Fintype ((hT.sector u₀ a)ᶜ : Set W)] :
    Fintype.card ((hT.sector u₀ a)ᶜ : Set W) + (hT.sector u₀ a).ncard = Fintype.card W := by
  have h := Set.ncard_add_ncard_compl (hT.sector u₀ a)
  rw [Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq (hT.sector u₀ a)ᶜ,
    Nat.card_eq_fintype_card] at h
  omega

private lemma isTree_exists_dist_cover_q1_aux :
    ∀ (n : ℕ) {W : Type u} [Fintype W] {T : SimpleGraph W}, T.IsTree →
      ∀ {R : Finset ℕ}, R.card = n → R.Nonempty →
      Fintype.card W ≤ ∑ x ∈ R, q1 x →
      ∃ c : ℕ → W, ∀ z : W, ∃ x ∈ R, T.dist (c x) z ≤ x
  | 0, _, _, _, _, _, hR_card, hR, _ => (Finset.card_ne_zero.mpr hR hR_card).elim
  | 1, W, _, T, hT, R, hR_card, _, hcard => by
    obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp hR_card
    simp only [Finset.sum_singleton] at hcard
    by_cases hs0 : s = 0
    · subst hs0
      obtain ⟨v₀⟩ := hT.connected.nonempty
      refine ⟨fun _ ↦ v₀, fun z ↦ ⟨0, Finset.mem_singleton_self 0, ?_⟩⟩
      rw [Fintype.card_le_one_iff.mp (q1_zero ▸ hcard) v₀ z, SimpleGraph.dist_self]
    · rw [q1_of_pos (by omega)] at hcard
      obtain ⟨u₀, w₀, hd_max⟩ := exists_diam_pair hT
      have hnodup := (hT.uniquePath_isPath u₀ w₀).support_nodup.length_le_card
      rw [Walk.length_support, hT.uniquePath_length_eq_dist] at hnodup
      refine ⟨fun _ ↦ (hT.uniquePath u₀ w₀).getVert (T.dist u₀ w₀ / 2), fun z ↦
        ⟨s, Finset.mem_singleton_self s, ?_⟩⟩
      dsimp only
      have := hT.dist_uniquePath_getVert_half_le hd_max z; omega
  | n + 2, W, _, T, hT, R, hR_card, hR, hcard => by
    classical
    obtain ⟨u₀, v₀, hd_max⟩ := exists_diam_pair hT
    set d := T.dist u₀ v₀
    set s_max := R.max' hR
    have hs_max_mem : s_max ∈ R := Finset.max'_mem R hR
    by_cases hd_small : d ≤ 2 * s_max
    · refine ⟨fun _ ↦ (hT.uniquePath u₀ v₀).getVert (d / 2), fun z ↦ ⟨s_max, hs_max_mem, ?_⟩⟩
      dsimp only [d]
      have := hT.dist_uniquePath_getVert_half_le hd_max z; omega
    · have hd_ge : 2 * s_max + 1 ≤ d := by omega
      have hcard2 : 2 ≤ R.card := by omega
      by_cases hpair : ∃ r ∈ R, ∃ s ∈ R, 1 ≤ r ∧ r < s ∧ s ≤ 2 * r
      · obtain ⟨r, hr_mem, s, hs_mem, hr1, hrs, hs2r⟩ := hpair
        have hs_le : s ≤ s_max := Finset.le_max' R s hs_mem
        obtain ⟨hduw, hduw', hw_ne, hadj, _, hDw_sub, hDw'_step⟩ :=
          path_step_props hT (u₀ := u₀) (v₀ := v₀) (i := d - r) (by omega) (by omega)
        set w := (hT.uniquePath u₀ v₀).getVert (d - r)
        set w' := (hT.uniquePath u₀ v₀).getVert (d - r - 1)
        have hw'_ne : w' ≠ u₀ := fun h ↦ by rw [h, SimpleGraph.dist_self] at hduw'; omega
        set Dw := hT.sector u₀ w
        set Dw' := hT.sector u₀ w'
        have hDw_card : r + 1 ≤ Dw.ncard := ncard_sector_ge_of_tail hT (by omega)
        have hcov_Dw : ∀ z ∈ Dw, T.dist w z ≤ r := fun z hz ↦ by
          have := hT.isAncestor_iff_dist_add_dist_eq.mp hz
          have := hd_max u₀ z; omega
        have hpeel : ∀ {a c_a : W} {x : ℕ}, a ≠ u₀ → x ∈ R →
            (∀ z ∈ hT.sector u₀ a, T.dist c_a z ≤ x) → q1 x ≤ (hT.sector u₀ a).ncard →
            ∃ c : ℕ → W, ∀ z : W, ∃ y ∈ R, T.dist (c y) z ≤ y := by
          intro a c_a x ha hx hcov hsize
          refine peel_sector_cover_step hT ha hx hcov ?_
          have hR'_card : (R.erase x).card = n + 1 := by
            rw [Finset.card_erase_of_mem hx, hR_card]; omega
          have hpart := card_compl_sector_add hT u₀ a
          have hsum_split : ∑ y ∈ R, q1 y = q1 x + ∑ y ∈ R.erase x, q1 y :=
            (Finset.add_sum_erase R q1 hx).symm
          exact isTree_exists_dist_cover_q1_aux (n + 1) (isTree_induce_compl_sector hT ha)
            hR'_card (Finset.card_pos.mp (by omega)) (by omega)
        by_cases hDw_big : r + 2 ≤ Dw.ncard
        · exact hpeel hw_ne hr_mem hcov_Dw (by rw [q1_of_pos (by omega)]; exact hDw_big)
        · by_cases hshort : ∀ z ∈ Dw' \ Dw, T.dist w' z ≤ r - 1
          · refine hpeel (c_a := w) hw'_ne hr_mem (fun z hz ↦ ?_) ?_
            · by_cases hzw : z ∈ Dw
              · exact hcov_Dw z hzw
              · have := hshort z ⟨hz, hzw⟩
                have : T.dist w w' = 1 := dist_eq_one_iff_adj.mpr hadj.symm
                have : T.dist w z ≤ T.dist w w' + T.dist w' z := hT.connected.dist_triangle
                omega
            · rw [q1_of_pos (by omega)]
              change r + 2 ≤ Dw'.ncard
              omega
          · push Not at hshort
            obtain ⟨z₀, hz₀, hz₀_dist⟩ := hshort
            have hDw'_big : Dw.ncard + (T.dist w' z₀ + 1) ≤ Dw'.ncard :=
              sector_ncard_ge_add_of_sdiff_dist hT hDw_sub hz₀
            have hcov_s : ∀ z ∈ Dw', T.dist w' z ≤ s := fun z hz ↦ by
              have := hT.isAncestor_iff_dist_add_dist_eq.mp hz
              have := hd_max u₀ z; omega
            refine hpeel hw'_ne hs_mem hcov_s ?_
            rw [q1_of_pos (by omega)]
            change s + 2 ≤ Dw'.ncard
            omega
      · push Not at hpair
        have hsum_le := sum_q1_le_of_sparse hR hcard2 fun r hr s hs hr1 hrs ↦ by
          have := hpair r hr s hs hr1 hrs; omega
        exact sparse_path_cover hT hR hd_ge (by omega)

/-- **Strengthened Tree Ball-Cover Theorem (`q1` weights)**: any finite tree `T` with
`Fintype.card W ≤ ∑ x ∈ R, q1 x` is covered by closed balls of radii `x ∈ R`. -/
theorem isTree_exists_dist_cover_q1 {W : Type*} [Fintype W] {T : SimpleGraph W} (hT : T.IsTree)
    {R : Finset ℕ} (hR : R.Nonempty) (hcard : Fintype.card W ≤ ∑ x ∈ R, q1 x) :
    ∃ c : ℕ → W, ∀ z : W, ∃ x ∈ R, T.dist (c x) z ≤ x :=
  isTree_exists_dist_cover_q1_aux R.card hT rfl hR hcard

/-- **Dense-Triple Peeling Lemma**: given `2 ≤ r < t < s ≤ 2 * r` and a diameter-realizing pair
`(u₀, v₀)` with `2 * s + 1 ≤ T.dist u₀ v₀`, there is a non-root sector `hT.sector u₀ a` covered
within some radius `x ∈ {r, t, s}` of size at least `x + 3 = q1 x + 1`. -/
theorem dense_triple_cover {W : Type*} [Finite W] {T : SimpleGraph W} (hT : T.IsTree)
    {u₀ v₀ : W} (hd_max : ∀ a b : W, T.dist a b ≤ T.dist u₀ v₀)
    {r t s : ℕ} (hr : 2 ≤ r) (hrt : r < t) (hts : t < s) (hs2r : s ≤ 2 * r)
    (hd : 2 * s + 1 ≤ T.dist u₀ v₀) :
    ∃ (a c : W) (x : ℕ), a ≠ u₀ ∧ x ∈ ({r, t, s} : Finset ℕ) ∧
      (∀ z ∈ hT.sector u₀ a, T.dist c z ≤ x) ∧ x + 3 ≤ (hT.sector u₀ a).ncard := by
  set d := T.dist u₀ v₀
  set p := hT.uniquePath u₀ v₀
  obtain ⟨hduw, hduw', hw_ne, hadj1, _, hDw_sub, hDw'_step⟩ :=
    path_step_props hT (u₀ := u₀) (v₀ := v₀) (i := d - r) (by omega) (by omega)
  obtain ⟨_, hduw'', hw'_ne, hadj2, _, hDw'_sub, hDw''_step⟩ :=
    path_step_props hT (u₀ := u₀) (v₀ := v₀) (i := d - r - 1) (by omega) (by omega)
  set w := p.getVert (d - r)
  set w' := p.getVert (d - r - 1)
  set w'' := p.getVert (d - r - 1 - 1)
  have hw''_ne : w'' ≠ u₀ := fun h ↦ by rw [h, SimpleGraph.dist_self] at hduw''; omega
  set Dw := hT.sector u₀ w
  set Dw' := hT.sector u₀ w'
  set Dw'' := hT.sector u₀ w''
  have hDw_card : r + 1 ≤ Dw.ncard := ncard_sector_ge_of_tail hT (by omega)
  have hcov_Dw : ∀ z ∈ Dw, T.dist w z ≤ r := fun z hz ↦ by
    have := hT.isAncestor_iff_dist_add_dist_eq.mp hz; have := hd_max u₀ z; omega
  have hcov_Dw'_t : ∀ z ∈ Dw', T.dist w' z ≤ t := fun z hz ↦ by
    have := hT.isAncestor_iff_dist_add_dist_eq.mp hz; have := hd_max u₀ z; omega
  have hcov_Dw''_s : ∀ z ∈ Dw'', T.dist w'' z ≤ s := fun z hz ↦ by
    have := hT.isAncestor_iff_dist_add_dist_eq.mp hz; have := hd_max u₀ z; omega
  by_cases h1 : r + 3 ≤ Dw.ncard
  · exact ⟨w, w, r, hw_ne, by simp, hcov_Dw, h1⟩
  · by_cases h2 : ∀ z ∈ Dw' \ Dw, T.dist w' z ≤ r - 1
    · have hcov_w_Dw' : ∀ z ∈ Dw', T.dist w z ≤ r := fun z hz ↦ by
        by_cases hzw : z ∈ Dw
        · exact hcov_Dw z hzw
        · have := h2 z ⟨hz, hzw⟩
          have : T.dist w w' = 1 := dist_eq_one_iff_adj.mpr hadj1.symm
          have : T.dist w z ≤ T.dist w w' + T.dist w' z := hT.connected.dist_triangle
          omega
      by_cases h3 : r + 3 ≤ Dw'.ncard
      · exact ⟨w', w, r, hw'_ne, by simp, hcov_w_Dw', h3⟩
      · by_cases h4 : ∀ z ∈ Dw'' \ Dw', T.dist w'' z ≤ r - 2
        · refine ⟨w'', w, r, hw''_ne, by simp, fun z hz ↦ ?_, ?_⟩
          · by_cases hzw' : z ∈ Dw'
            · exact hcov_w_Dw' z hzw'
            · have := h4 z ⟨hz, hzw'⟩
              have : T.dist w w' = 1 := dist_eq_one_iff_adj.mpr hadj1.symm
              have : T.dist w' w'' = 1 := dist_eq_one_iff_adj.mpr hadj2.symm
              have : T.dist w z ≤ T.dist w w' + T.dist w' z := hT.connected.dist_triangle
              have : T.dist w' z ≤ T.dist w' w'' + T.dist w'' z := hT.connected.dist_triangle
              omega
          · change r + 3 ≤ Dw''.ncard; omega
        · push Not at h4
          obtain ⟨z₀, hz₀, hz₀_dist⟩ := h4
          by_cases h5 : ∀ z ∈ Dw'' \ Dw', T.dist w'' z ≤ r
          · have hbig : Dw'.ncard + (T.dist w'' z₀ + 1) ≤ Dw''.ncard :=
              sector_ncard_ge_add_of_sdiff_dist hT hDw'_sub hz₀
            refine ⟨w'', w', t, hw''_ne, by simp, fun z hz ↦ ?_, ?_⟩
            · by_cases hzw' : z ∈ Dw'
              · exact hcov_Dw'_t z hzw'
              · have := h5 z ⟨hz, hzw'⟩
                have : T.dist w' w'' = 1 := dist_eq_one_iff_adj.mpr hadj2.symm
                have : T.dist w' z ≤ T.dist w' w'' + T.dist w'' z := hT.connected.dist_triangle
                omega
            · change t + 3 ≤ Dw''.ncard; omega
          · push Not at h5
            obtain ⟨z₁, hz₁, hz₁_dist⟩ := h5
            have hbig : Dw'.ncard + (T.dist w'' z₁ + 1) ≤ Dw''.ncard :=
              sector_ncard_ge_add_of_sdiff_dist hT hDw'_sub hz₁
            refine ⟨w'', w'', s, hw''_ne, by simp, hcov_Dw''_s, ?_⟩
            change s + 3 ≤ Dw''.ncard; omega
    · push Not at h2
      obtain ⟨z₀, hz₀, hz₀_dist⟩ := h2
      have hbig : Dw.ncard + (T.dist w' z₀ + 1) ≤ Dw'.ncard :=
        sector_ncard_ge_add_of_sdiff_dist hT hDw_sub hz₀
      refine ⟨w', w', t, hw'_ne, by simp, hcov_Dw'_t, ?_⟩
      change t + 3 ≤ Dw'.ncard; omega

private lemma exists_three_lt_of_three_le_card {B : Finset ℕ} (hB : 3 ≤ B.card) :
    ∃ r t s : ℕ, r ∈ B ∧ t ∈ B ∧ s ∈ B ∧ r < t ∧ t < s := by
  have hne : B.Nonempty := Finset.card_pos.mp (by omega)
  set r := B.min' hne
  have hr : r ∈ B := Finset.min'_mem B hne
  set B1 := B.erase r
  have hB1_card : 2 ≤ B1.card := by rw [Finset.card_erase_of_mem hr]; omega
  have hB1_ne : B1.Nonempty := Finset.card_pos.mp (by omega)
  set t := B1.min' hB1_ne
  have ht1 : t ∈ B1 := Finset.min'_mem B1 hB1_ne
  have ht : t ∈ B := Finset.mem_of_mem_erase ht1
  have hrt : r < t := lt_of_le_of_ne (Finset.min'_le B t ht) (Finset.ne_of_mem_erase ht1).symm
  have hB2_card : 1 ≤ (B1.erase t).card := by rw [Finset.card_erase_of_mem ht1]; omega
  obtain ⟨s, hs2⟩ := Finset.card_pos.mp (by omega : 0 < (B1.erase t).card)
  have hs1 : s ∈ B1 := Finset.mem_of_mem_erase hs2
  exact ⟨r, t, s, hr, ht, Finset.mem_of_mem_erase hs1, hrt,
    lt_of_le_of_ne (Finset.min'_le B1 s hs1) (Finset.ne_of_mem_erase hs2).symm⟩

private lemma isTree_exists_dist_cover_with_top_bonus_aux {a : ℕ} (ha : 2 ≤ a) :
    ∀ (m : ℕ) {W : Type u} [Fintype W] {T : SimpleGraph W}, T.IsTree →
      ∀ {R : Finset ℕ}, R.Nonempty →
      (R.filter fun x ↦ a ≤ x ∧ x ≤ 2 * a).card - 2 = m →
      Fintype.card W ≤ (∑ x ∈ R, q1 x) + m →
      ∃ c : ℕ → W, ∀ z : W, ∃ x ∈ R, T.dist (c x) z ≤ x
  | 0, _, _, _, hT, _, hR, _, hcard => isTree_exists_dist_cover_q1 hT hR (by omega)
  | m + 1, W, _, T, hT, R, hR, hm, hcard => by
    classical
    set B := R.filter fun x ↦ a ≤ x ∧ x ≤ 2 * a
    obtain ⟨r, t, s, hrB, htB, hsB, hrt, hts⟩ :=
      exists_three_lt_of_three_le_card (by omega : 3 ≤ B.card)
    have hra : a ≤ r := (Finset.mem_filter.mp hrB).2.1
    have hs2a : s ≤ 2 * a := (Finset.mem_filter.mp hsB).2.2
    obtain ⟨u₀, v₀, hd_max⟩ := exists_diam_pair hT
    set d := T.dist u₀ v₀
    set s_max := R.max' hR
    have hs_max_mem : s_max ∈ R := Finset.max'_mem R hR
    by_cases hd_small : d ≤ 2 * s_max
    · refine ⟨fun _ ↦ (hT.uniquePath u₀ v₀).getVert (d / 2), fun z ↦ ⟨s_max, hs_max_mem, ?_⟩⟩
      dsimp only [d]
      have := hT.dist_uniquePath_getVert_half_le hd_max z; omega
    · have hs_le_max : s ≤ s_max := Finset.le_max' R s (Finset.mem_filter.mp hsB).1
      obtain ⟨v_cut, c_cut, x, hv_ne, hx_tri, hcov_sec, hsize⟩ :=
        dense_triple_cover hT hd_max (by omega : 2 ≤ r) hrt hts (by omega) (by omega)
      have hxB : x ∈ B := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx_tri
        rcases hx_tri with rfl | rfl | rfl <;> assumption
      have hxR : x ∈ R := (Finset.mem_filter.mp hxB).1
      have hx_pos : 0 < x := by have := (Finset.mem_filter.mp hxB).2.1; omega
      refine peel_sector_cover_step hT hv_ne hxR hcov_sec ?_
      have hB_erase : (R.erase x).filter (fun y ↦ a ≤ y ∧ y ≤ 2 * a) = B.erase x := by
        ext y; simp only [Finset.mem_filter, Finset.mem_erase, B]; tauto
      have hB'_card : ((R.erase x).filter fun y ↦ a ≤ y ∧ y ≤ 2 * a).card - 2 = m := by
        rw [hB_erase, Finset.card_erase_of_mem hxB]; omega
      have hR'_ne : (R.erase x).Nonempty := by
        have hle := Finset.card_le_card (hB_erase ▸ Finset.filter_subset _ (R.erase x))
        rw [Finset.card_erase_of_mem hxB] at hle
        exact Finset.card_pos.mp (by omega)
      have hpart := card_compl_sector_add hT u₀ v_cut
      have hsum_split : ∑ y ∈ R, q1 y = q1 x + ∑ y ∈ R.erase x, q1 y :=
        (Finset.add_sum_erase R q1 hxR).symm
      rw [q1_of_pos hx_pos] at hsum_split
      exact isTree_exists_dist_cover_with_top_bonus_aux ha m (isTree_induce_compl_sector hT hv_ne)
        hR'_ne hB'_card (by omega)

/-- **Strengthened Tree Ball-Cover Theorem with Top-Band Bonus**: for any `a ≥ 2`, any finite tree
`T`, and any nonempty `R : Finset ℕ` with
`Fintype.card W ≤ (∑ x ∈ R, q1 x) + ((R.filter fun x ↦ a ≤ x ∧ x ≤ 2 * a).card - 2)`,
`T` is covered by closed balls of radii `x ∈ R`. -/
theorem isTree_exists_dist_cover_with_top_bonus {W : Type*} [Fintype W] {T : SimpleGraph W}
    (hT : T.IsTree) {a : ℕ} (ha : 2 ≤ a) {R : Finset ℕ} (hR : R.Nonempty)
    (hcard : Fintype.card W ≤
      (∑ x ∈ R, q1 x) + ((R.filter fun x ↦ a ≤ x ∧ x ≤ 2 * a).card - 2)) :
    ∃ c : ℕ → W, ∀ z : W, ∃ x ∈ R, T.dist (c x) z ≤ x :=
  isTree_exists_dist_cover_with_top_bonus_aux ha _ hT hR rfl hcard

private lemma two_mul_sum_q1_range (m : ℕ) (hm : 1 ≤ m) :
    2 * ∑ x ∈ Finset.range m, q1 x = m * (m + 3) - 2 := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m =>
      rw [Finset.sum_range_succ, mul_add, ih (by omega), q1_of_pos (by omega)]
      have hge : 2 ≤ (m + 1) * (m + 1 + 3) := by nlinarith
      have hmul : (m + 1 + 1) * (m + 1 + 1 + 3) = (m + 1) * (m + 1 + 3) + 2 * (m + 3) := by ring
      omega

private lemma card_filter_top_band_range (k : ℕ) (hk : 5 ≤ k) :
    let a := (k - 1) / 2
    ((Finset.range (k - 1)).filter fun x ↦ a ≤ x ∧ x ≤ 2 * a).card = k / 2 := by
  intro a
  have heq : ((Finset.range (k - 1)).filter fun x ↦ a ≤ x ∧ x ≤ 2 * a) = Finset.Ico a (k - 1) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [heq, Nat.card_Ico]; omega

/-- **Theorem 7 (Nat-squared form)**: for any finite tree `T` and `k ≥ 2`, if
`Fintype.card V + degreeTwoCount T + 8 ≤ (k + 1) ^ 2`, then `T.burningNumber ≤ k`. -/
theorem burningNumber_le_of_card_add_degreeTwoCount_le {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {k : ℕ} (hk : 2 ≤ k)
    (hbound : Fintype.card V + degreeTwoCount T + 8 ≤ (k + 1) ^ 2) :
    T.burningNumber ≤ k := by
  classical
  by_cases hcard3 : Fintype.card V < 3
  · exact T.burningNumber_le_card.trans (by omega)
  · have h3 : 3 ≤ Fintype.card V := by omega
    have hTI := isTree_induce_internalVerts hT h3
    have hint := two_mul_ncard_internalVerts_le hT (by omega)
    have hcard_I : Fintype.card (internalVerts T) = (internalVerts T).ncard := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    have hR : (Finset.range (k - 1)).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
    have hsum := two_mul_sum_q1_range (k - 1) (by omega)
    have hsq : (k + 1) ^ 2 = (k - 1) * (k - 1 + 3) + k + 3 := by
      have hk1 : k = (k - 1) + 1 := by omega
      nth_rw 1 [hk1]; nth_rw 4 [hk1]; ring
    by_cases hk5 : k < 5
    · exact cover_of_internalVerts_cover hT h3 hk
        (isTree_exists_dist_cover_q1 hTI hR (by omega))
    · have ha : 2 ≤ (k - 1) / 2 := by omega
      have hband := card_filter_top_band_range k (by omega)
      have hge : 2 ≤ (k - 1) * (k - 1 + 3) := by nlinarith
      exact cover_of_internalVerts_cover hT h3 hk
        (isTree_exists_dist_cover_with_top_bonus hTI ha hR (by rw [hband]; omega))

/-- **Theorem 7 (`\label{generaltree}`, squared form)**: every finite tree `T` satisfies
`T.burningNumber ^ 2 < Fintype.card V + degreeTwoCount T + 8`. -/
theorem burningNumber_sq_lt_card_add_degreeTwoCount_add_eight {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) :
    T.burningNumber ^ 2 < Fintype.card V + degreeTwoCount T + 8 := by
  have : Nonempty V := hT.connected.nonempty
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
  by_cases hb2 : T.burningNumber ≤ 2
  · nlinarith
  · by_contra hnot
    have hle := burningNumber_le_of_card_add_degreeTwoCount_le hT (k := T.burningNumber - 1)
      (by omega) (by rw [show T.burningNumber - 1 + 1 = T.burningNumber by omega]; omega)
    omega

private lemma le_ceil_sqrt_sub_one_of_sq_lt {b : ℕ} {x : ℝ} (h : (b : ℝ) ^ 2 < x) :
    (b : ℝ) ≤ ⌈Real.sqrt x⌉ - 1 := by
  have hceil : (b : ℝ) < (⌈Real.sqrt x⌉ : ℝ) := (Real.lt_sqrt_of_sq_lt h).trans_le (Int.le_ceil _)
  have hz : (b : ℤ) < ⌈Real.sqrt x⌉ := by exact_mod_cast hceil
  have hz1 : (b : ℤ) ≤ ⌈Real.sqrt x⌉ - 1 := by omega
  exact_mod_cast hz1

/-- **Theorem 7 (`\label{generaltree}`, real ceiling form)**: for any finite tree `T` of order `n`
with `n₂` vertices of degree `2`, `b(T) ≤ ⌈√(n + n₂ + 8)⌉ - 1` (`main.tex:207-209, 830-835`). -/
theorem burningNumber_le_ceil_sqrt_card_add_degreeTwoCount_add_eight_sub_one {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) :
    (T.burningNumber : ℝ) ≤ ⌈Real.sqrt (Fintype.card V + degreeTwoCount T + 8)⌉ - 1 :=
  le_ceil_sqrt_sub_one_of_sq_lt
    (by exact_mod_cast burningNumber_sq_lt_card_add_degreeTwoCount_add_eight hT)

end StrengthenedTreeCover

/-! ### 4. Theorem 6 (`\label{secondalgo}`, Section 5.2) and Section 6 Corollaries -/

section Theorem6AndCorollaries

variable {V : Type*} {T G : SimpleGraph V}

/-- **Theorem 6 (`\label{secondalgo}`, squared form)**: for any FBTNP `T` on `n` vertices,
`b(T) ^ 2 < n + 9` (`main.tex:198-200, 739-779`). -/
theorem burningNumber_sq_lt_card_add_nine_of_isFBTNP [Fintype V] (hT : T.IsTree) {o : V}
    (hfbtnp : IsFBTNP hT o) :
    T.burningNumber ^ 2 < Fintype.card V + 9 := by
  have h3 := three_le_card_of_isFBTNP hT hfbtnp
  have hd2 := degreeTwoCount_eq_one_of_isFullBinaryTree hT hfbtnp.isFullBinaryTree h3
  have h7 := burningNumber_sq_lt_card_add_degreeTwoCount_add_eight hT
  omega

/-- **Theorem 6 (`\label{secondalgo}`, real ceiling form)**: for any FBTNP `T` on `n` vertices,
`b(T) ≤ ⌈√(n + 9)⌉ - 1` (`main.tex:198-200, 739-779`). -/
theorem burningNumber_le_ceil_sqrt_card_add_nine_sub_one_of_isFBTNP [Fintype V] (hT : T.IsTree)
    {o : V} (hfbtnp : IsFBTNP hT o) :
    (T.burningNumber : ℝ) ≤ ⌈Real.sqrt (Fintype.card V + 9)⌉ - 1 :=
  le_ceil_sqrt_sub_one_of_sq_lt
    (by exact_mod_cast burningNumber_sq_lt_card_add_nine_of_isFBTNP hT hfbtnp)

/-- In any finite `(3, k)`-ary tree (`main.tex:823`), at most the root can have degree `2`. -/
theorem degreeTwoCount_le_one_of_isThreeKAryTree [Fintype V] (hT : T.IsTree) {o : V} {k : ℕ}
    (h3k : IsThreeKAryTree hT o k) :
    degreeTwoCount T ≤ 1 := by
  classical
  have hsub : (Finset.univ.filter fun v : V ↦ T.degree v = 2) ⊆ {o} := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← ncard_neighborSet_eq_degree] at hv
    simp only [Finset.mem_singleton]
    by_contra hvo
    obtain ⟨hins, hnot⟩ := neighborSet_eq_insert_children hT hvo
    have hnc : (T.neighborSet v).ncard = (hT.children o v).ncard + 1 := by
      rw [hins, Set.ncard_insert_of_notMem hnot (Set.toFinite _)]
    rcases hT.isLeaf_or_isInternal o v with hleaf | hint
    · rw [hT.isLeaf_def] at hleaf; rw [hleaf, Set.ncard_empty] at hnc; omega
    · have h2 := ((isThreeKAryTree_iff_ncard hT).mp h3k v hint).1; omega
  rw [degreeTwoCount_eq_card_filter]
  exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton o)

/-- Every finite `(3, k)`-ary tree satisfies `b(T) ≤ ⌈√(n + 9)⌉ - 1` (`main.tex:823-824`). -/
theorem burningNumber_le_ceil_sqrt_card_add_nine_sub_one_of_isThreeKAryTree [Fintype V]
    (hT : T.IsTree) {o : V} {k : ℕ} (h3k : IsThreeKAryTree hT o k) :
    (T.burningNumber : ℝ) ≤ ⌈Real.sqrt (Fintype.card V + 9)⌉ - 1 := by
  have hd2 := degreeTwoCount_le_one_of_isThreeKAryTree hT h3k
  have h7 := burningNumber_sq_lt_card_add_degreeTwoCount_add_eight hT
  have hlt : T.burningNumber ^ 2 < Fintype.card V + 9 := by omega
  exact le_ceil_sqrt_sub_one_of_sq_lt (by exact_mod_cast hlt)

/-- **Section 6 Tree Corollary (squared form)**: every finite tree `T` satisfies
`b(T) ^ 2 < 2 * n + 6` (`main.tex:837`). -/
theorem burningNumber_sq_lt_two_mul_card_add_six [Fintype V] (hT : T.IsTree) :
    T.burningNumber ^ 2 < 2 * Fintype.card V + 6 := by
  have : Nonempty V := hT.connected.nonempty
  by_cases h2 : Fintype.card V < 2
  · have h1 : Fintype.card V = 1 := by have := Fintype.card_pos (α := V); omega
    rw [burningNumber_eq_one_iff_card_eq_one.mpr h1, h1]; norm_num
  · have hd2 := degreeTwoCount_le_card_sub_two hT (by omega)
    have h7 := burningNumber_sq_lt_card_add_degreeTwoCount_add_eight hT
    omega

/-- **Section 6 Tree Corollary**: every finite tree `T` of order `n` satisfies
`b(T) ≤ ⌈√(2n + 6)⌉ - 1` (`main.tex:837`). -/
theorem burningNumber_le_ceil_sqrt_two_mul_card_add_six_sub_one [Fintype V] (hT : T.IsTree) :
    (T.burningNumber : ℝ) ≤ ⌈Real.sqrt (2 * Fintype.card V + 6)⌉ - 1 :=
  le_ceil_sqrt_sub_one_of_sq_lt
    (by exact_mod_cast burningNumber_sq_lt_two_mul_card_add_six hT)

/-- **Section 6 Bounded-Degree-2 Corollary**: if a finite tree `T` of order `n` satisfies
`n₂ ≤ n / 3`, then `b(T) ≤ ⌈√(4n / 3 + 8)⌉ - 1` (`main.tex:838`). -/
theorem burningNumber_le_ceil_sqrt_four_thirds_card_add_eight_sub_one [Fintype V] (hT : T.IsTree)
    (hn2 : (degreeTwoCount T : ℝ) ≤ (Fintype.card V : ℝ) / 3) :
    (T.burningNumber : ℝ) ≤ ⌈Real.sqrt (4 * (Fintype.card V : ℝ) / 3 + 8)⌉ - 1 := by
  have h7 : (T.burningNumber : ℝ) ^ 2 < (Fintype.card V : ℝ) + (degreeTwoCount T : ℝ) + 8 := by
    exact_mod_cast burningNumber_sq_lt_card_add_degreeTwoCount_add_eight hT
  exact le_ceil_sqrt_sub_one_of_sq_lt (by linarith)

/-- **Section 6 Connected-Graph Corollary (squared form)**: every finite connected graph `G` of
order `n` satisfies `b(G) ^ 2 < 2 * n + 6` (`main.tex:836-837`). -/
theorem burningNumber_sq_lt_two_mul_card_add_six_of_connected [Fintype V] (hG : G.Connected) :
    G.burningNumber ^ 2 < 2 * Fintype.card V + 6 := by
  obtain ⟨T, -, hT, hburn⟩ := hG.exists_isTree_le_burningNumber_eq
  rw [← hburn]
  exact burningNumber_sq_lt_two_mul_card_add_six hT

/-- **Section 6 Connected-Graph Corollary**: every finite connected graph `G` of order `n`
satisfies `b(G) ≤ ⌈√(2n + 6)⌉ - 1` (`main.tex:836-837`). -/
theorem burningNumber_le_ceil_sqrt_two_mul_card_add_six_sub_one_of_connected [Fintype V]
    (hG : G.Connected) :
    (G.burningNumber : ℝ) ≤ ⌈Real.sqrt (2 * Fintype.card V + 6)⌉ - 1 :=
  le_ceil_sqrt_sub_one_of_sq_lt
    (by exact_mod_cast burningNumber_sq_lt_two_mul_card_add_six_of_connected hG)

/-- **Section 6 Spanning-Tree Corollary**: every finite connected graph `G` admits a spanning tree
`T ≤ G` such that `b(G) ≤ ⌈√(n + n₂(T) + 8)⌉ - 1` (`main.tex:836`). -/
theorem exists_spanningTree_burningNumber_le_ceil_sqrt_add_degreeTwoCount_add_eight_sub_one
    [Fintype V] (hG : G.Connected) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧
      (G.burningNumber : ℝ) ≤ ⌈Real.sqrt (Fintype.card V + degreeTwoCount T + 8)⌉ - 1 := by
  obtain ⟨T, hTG, hT, hburn⟩ := hG.exists_isTree_le_burningNumber_eq
  exact ⟨T, hTG, hT, hburn ▸
    burningNumber_le_ceil_sqrt_card_add_degreeTwoCount_add_eight_sub_one hT⟩

end Theorem6AndCorollaries

/-! ### 5. Concrete Non-Vacuity Witnesses -/

section Witnesses

private def fbtnpFin5Adj (u v : Fin 5) : Bool :=
  (u == 0 && (v == 1 || v == 2)) || ((u == 1 || u == 2) && v == 0) ||
  (u == 2 && (v == 3 || v == 4)) || ((u == 3 || u == 4) && v == 2)

/-- The 5-vertex FBTNP with root `0`, children `1, 2` of `0`, and children `3, 4` of `2`. -/
def fbtnpFin5 : SimpleGraph (Fin 5) where
  Adj u v := fbtnpFin5Adj u v = true
  symm := ⟨fun u v ↦ by fin_cases u <;> fin_cases v <;> decide⟩
  loopless := ⟨fun u ↦ by fin_cases u <;> decide⟩

private instance instDecidableRelFbtnpFin5Adj : DecidableRel fbtnpFin5.Adj := fun u v ↦ by
  change Decidable (fbtnpFin5Adj u v = true)
  infer_instance

/-- `fbtnpFin5` is a tree on `Fin 5`. -/
theorem isTree_fbtnpFin5 : fbtnpFin5.IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨Connected.mk fun u v ↦ ?_, ?_⟩
  · have h0 : ∀ x : Fin 5, fbtnpFin5.Reachable 0 x := fun x ↦ by
      fin_cases x
      · exact Reachable.refl 0
      · exact Adj.reachable (by decide : fbtnpFin5.Adj 0 1)
      · exact Adj.reachable (by decide : fbtnpFin5.Adj 0 2)
      · exact (Adj.reachable (by decide : fbtnpFin5.Adj 0 2)).trans
          (Adj.reachable (by decide : fbtnpFin5.Adj 2 3))
      · exact (Adj.reachable (by decide : fbtnpFin5.Adj 0 2)).trans
          (Adj.reachable (by decide : fbtnpFin5.Adj 2 4))
    exact (h0 u).symm.trans (h0 v)
  · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    decide

private lemma dist_fbtnpFin5_zero (v : Fin 5) :
    fbtnpFin5.dist 0 v = match v with | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 2 := by
  have h01 : fbtnpFin5.Adj 0 1 := by decide
  have h02 : fbtnpFin5.Adj 0 2 := by decide
  have h23 : fbtnpFin5.Adj 2 3 := by decide
  have h24 : fbtnpFin5.Adj 2 4 := by decide
  fin_cases v
  · exact SimpleGraph.dist_self
  · exact dist_eq_one_iff_adj.mpr h01
  · exact dist_eq_one_iff_adj.mpr h02
  · change fbtnpFin5.dist 0 3 = 2
    apply le_antisymm
    · exact (dist_le (Walk.cons h02 (Walk.cons h23 Walk.nil))).trans_eq rfl
    · have h0 : fbtnpFin5.dist 0 3 ≠ 0 := fun h ↦
        (by decide : (0 : Fin 5) ≠ 3) (isTree_fbtnpFin5.connected.dist_eq_zero_iff.mp h)
      have h1 : fbtnpFin5.dist 0 3 ≠ 1 := fun h ↦
        (by decide : ¬fbtnpFin5.Adj 0 3) (dist_eq_one_iff_adj.mp h)
      omega
  · change fbtnpFin5.dist 0 4 = 2
    apply le_antisymm
    · exact (dist_le (Walk.cons h02 (Walk.cons h24 Walk.nil))).trans_eq rfl
    · have h0 : fbtnpFin5.dist 0 4 ≠ 0 := fun h ↦
        (by decide : (0 : Fin 5) ≠ 4) (isTree_fbtnpFin5.connected.dist_eq_zero_iff.mp h)
      have h1 : fbtnpFin5.dist 0 4 ≠ 1 := fun h ↦
        (by decide : ¬fbtnpFin5.Adj 0 4) (dist_eq_one_iff_adj.mp h)
      omega

/-- `fbtnpFin5` rooted at `0` is a full binary tree that is not perfect (FBTNP). -/
theorem isFBTNP_fbtnpFin5 : IsFBTNP isTree_fbtnpFin5 0 := by
  have hchild : ∀ v w : Fin 5,
      isTree_fbtnpFin5.IsChild 0 v w ↔
        (v = 0 ∧ (w = 1 ∨ w = 2)) ∨ (v = 2 ∧ (w = 3 ∨ w = 4)) := fun v w ↦ by
    rw [isTree_fbtnpFin5.isChild_iff_adj_and_dist_eq, dist_fbtnpFin5_zero, dist_fbtnpFin5_zero]
    fin_cases v <;> fin_cases w <;> decide
  have hfull : IsFullBinaryTree isTree_fbtnpFin5 0 := (isFullBinaryTree_iff_ncard _).mpr fun v ↦ by
    fin_cases v
    · right
      change (isTree_fbtnpFin5.children 0 0).ncard = 2
      have hset : isTree_fbtnpFin5.children 0 0 = ({1, 2} : Set (Fin 5)) := by
        ext w; simp [isTree_fbtnpFin5.mem_children_iff, hchild]
      rw [hset, Set.ncard_pair (by decide)]
    · left
      change (isTree_fbtnpFin5.children 0 1).ncard = 0
      have hset : isTree_fbtnpFin5.children 0 1 = ∅ := by
        ext w; simp [isTree_fbtnpFin5.mem_children_iff, hchild]
      rw [hset, Set.ncard_empty]
    · right
      change (isTree_fbtnpFin5.children 0 2).ncard = 2
      have hset : isTree_fbtnpFin5.children 0 2 = ({3, 4} : Set (Fin 5)) := by
        ext w; simp [isTree_fbtnpFin5.mem_children_iff, hchild]
      rw [hset, Set.ncard_pair (by decide)]
    · left
      change (isTree_fbtnpFin5.children 0 3).ncard = 0
      have hset : isTree_fbtnpFin5.children 0 3 = ∅ := by
        ext w; simp [isTree_fbtnpFin5.mem_children_iff, hchild]
      rw [hset, Set.ncard_empty]
    · left
      change (isTree_fbtnpFin5.children 0 4).ncard = 0
      have hset : isTree_fbtnpFin5.children 0 4 = ∅ := by
        ext w; simp [isTree_fbtnpFin5.mem_children_iff, hchild]
      rw [hset, Set.ncard_empty]
  refine (isFBTNP_iff _).mpr ⟨hfull, fun hperf ↦ ?_⟩
  have hleaf1 : isTree_fbtnpFin5.IsLeaf 0 1 :=
    isTree_fbtnpFin5.isLeaf_iff.mpr fun w ↦ by rw [hchild]; fin_cases w <;> decide
  have h1 := ((isPerfectBinaryTree_iff _).mp hperf).2 1 hleaf1
  have h3 : fbtnpFin5.dist 0 3 ≤ isTree_fbtnpFin5.height 0 := by
    simpa [vertexLength_def] using isTree_fbtnpFin5.vertexLength_le_height 0 3
  rw [dist_fbtnpFin5_zero] at h1 h3
  dsimp only at h1 h3
  omega

/-- Non-vacuity witness for Theorem 5 on `fbtnpFin5`. -/
theorem witness_theorem5_fbtnpFin5 :
    fbtnpFin5.IsWellBurnable ∧
      (fbtnpFin5.burningNumber : ℝ) ≤ ⌈Real.sqrt (Fintype.card (Fin 5))⌉ :=
  ⟨isWellBurnable_of_isFBTNP isTree_fbtnpFin5 isFBTNP_fbtnpFin5,
    burningNumber_le_ceil_sqrt_of_isFBTNP isTree_fbtnpFin5 isFBTNP_fbtnpFin5⟩

/-- Non-vacuity witness for Theorem 6 on `fbtnpFin5`. -/
theorem witness_theorem6_fbtnpFin5 :
    fbtnpFin5.burningNumber ^ 2 < Fintype.card (Fin 5) + 9 ∧
      (fbtnpFin5.burningNumber : ℝ) ≤ ⌈Real.sqrt (Fintype.card (Fin 5) + 9)⌉ - 1 :=
  ⟨burningNumber_sq_lt_card_add_nine_of_isFBTNP isTree_fbtnpFin5 isFBTNP_fbtnpFin5,
    burningNumber_le_ceil_sqrt_card_add_nine_sub_one_of_isFBTNP isTree_fbtnpFin5
      isFBTNP_fbtnpFin5⟩

/-- Non-vacuity witness for Theorem 7 on the 4-vertex star `starGraph (0 : Fin 4)`. -/
theorem witness_theorem7_starFin4 :
    (starGraph (0 : Fin 4)).burningNumber ^ 2 <
        Fintype.card (Fin 4) + degreeTwoCount (starGraph (0 : Fin 4)) + 8 ∧
      ((starGraph (0 : Fin 4)).burningNumber : ℝ) ≤
        ⌈Real.sqrt (Fintype.card (Fin 4) + degreeTwoCount (starGraph (0 : Fin 4)) + 8)⌉ - 1 :=
  ⟨burningNumber_sq_lt_card_add_degreeTwoCount_add_eight (isTree_starGraph (0 : Fin 4)),
    burningNumber_le_ceil_sqrt_card_add_degreeTwoCount_add_eight_sub_one
      (isTree_starGraph (0 : Fin 4))⟩

end Witnesses

end Papers.arxiv_2308_02825
