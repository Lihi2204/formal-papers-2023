module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johnny Sierra, Daphne Der-Fen Liu, Jessica
   Toy, "Antimagic Labelings of Forests", arXiv:2307.16836, https://arxiv.org/abs/2307.16836.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_16836.Defs

/-!
# Section 3 Case Analysis: Root-Identification and Zero-Sum Labelings (`arXiv:2307.16836`)

This module formalizes the complete case-by-case proof of Section 3 of Johnny Sierra, Daphne
Der-Fen Liu, and Jessica Toy, *Antimagic Labelings of Forests* (`arXiv:2307.16836`,
`main.tex` lines 435–536) for a finite forest `F` with `s ≥ 2`
component trees, no isolated vertices, no `K_2` components, and at most one vertex of degree `2`:

- **Component & rooting infrastructure**: `component_isTree`, `three_le_card_component`,
  `exists_isLeaf_in_component`, `exists_three_le_degree_in_component`,
  `isAntimagic_pullbackIdentifyRoots_of_mod_inj`.
- **Case 1 (`m = |E(F)|` odd)**:
  - **Sub-case 1.1** (`subcase_1_1_odd_no_deg2`): `F` has no degree-`2` vertex; root each
    component tree at a leaf `w_i`, identify `w_1, ..., w_s` into `w`, place `m` on an outgoing
    edge of a vertex of odd out-degree `≥ 3` via `Nat.exists_odd_zerosum_partition_with_max`, and
    pull back along `identifyRoots`.
  - **Sub-case 1.2** (`subcase_1_2_odd_one_deg2`): `F` has a unique degree-`2` vertex `v'`; root
    each component tree at a leaf `w_i`, identify into `w`, partition `[1, m - 1]` modulo `m` on
    internal vertices other than `v'`, assign `m` to the unique outgoing edge `v'v''` of `v'`,
    and pull back along `identifyRoots`.
- **Case 2 (`m = |E(F)|` even)**:
  - **Sub-case 2.1** (`subcase_2_1_even_no_deg2`): `F` has no degree-`2` vertex; root each
    component tree at a leaf `w_i`, identify into `w`, apply the even-edge zero-sum antimagic tree
    theorem to `T`, and pull back along `identifyRoots`.
  - **Sub-case 2.2.1** (`subcase_2_2_1_even_deg2_two_comp`): `s = 2` and `F` has a unique
    degree-`2` vertex `u ∈ V(T_1)`; root `T_1` at `w_1 = u` and `T_2` at a vertex `w_2` of degree
    `≥ 3`, and construct a direct zero-sum antimagic labeling of `F` with `\phi_f(w_1) = m + 1`
    and `\phi_f(w_2) ≥ 2(m + 1)`.
  - **Sub-case 2.2.2** (`subcase_2_2_2_even_deg2_three_plus_comp`): `s ≥ 3` and `F` has a unique
    degree-`2` vertex `u ∈ V(T_1)`; root `T_1` at `w_1 = u` and each `T_i` (`i ≥ 2`) at a leaf
    `w_i`, identify into `w` (so `n_w = s + 1 ≥ 4`), pin the two outgoing edges of `w_1` onto a
    two-element `B`-set of sum `m + 1`, and pull back along `identifyRoots`.

## Main declarations

- `Papers.arxiv_2307_16836.subcase_1_1_odd_no_deg2`
- `Papers.arxiv_2307_16836.subcase_1_2_odd_one_deg2`
- `Papers.arxiv_2307_16836.subcase_2_1_even_no_deg2`
- `Papers.arxiv_2307_16836.subcase_2_2_1_even_deg2_two_comp`
- `Papers.arxiv_2307_16836.subcase_2_2_2_even_deg2_three_plus_comp`

## Source correspondence

Corresponds to `main.tex`, Section 3 (Sub-cases 1.1, 1.2, 2.1,
2.2.1, and 2.2.2).
-/

@[expose] public section

namespace Papers.arxiv_2307_16836

open SimpleGraph

/-! ### 1. Component Tree Properties and Rooting Helpers -/

section ComponentHelpers

variable {V : Type*} {F : SimpleGraph V}

/-- Every connected component `c` of an acyclic graph `F` induces a tree `c.toSimpleGraph`. -/
lemma component_isTree (hF : F.IsAcyclic) (c : F.ConnectedComponent) :
    c.toSimpleGraph.IsTree :=
  ⟨c.connected_toSimpleGraph, hF.induce c.supp⟩

private lemma ncard_neighborSet_toSimpleGraph (c : F.ConnectedComponent) (v : c.supp) :
    (c.toSimpleGraph.neighborSet v).ncard = (F.neighborSet v.1).ncard := by
  let emb : c.toSimpleGraph.neighborSet v → F.neighborSet v.1 :=
    fun w ↦ ⟨w.1.1, w.2⟩
  have hbij : Function.Bijective emb := by
    refine ⟨fun w₁ w₂ h ↦
      Subtype.ext (Subtype.ext (congrArg (Subtype.val : F.neighborSet v.1 → V) h)), fun w ↦ ?_⟩
    have hv2 := v.2
    have hw_supp : w.1 ∈ c.supp := by
      rw [ConnectedComponent.mem_supp_iff] at hv2 ⊢
      exact (ConnectedComponent.sound (Adj.reachable w.2)).symm.trans hv2
    exact ⟨⟨⟨w.1, hw_supp⟩, w.2⟩, Subtype.ext rfl⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.ofBijective emb hbij)

/-- If `F` is a finite forest with no isolated vertices and no `K_2` components, every connected
component `c` of `F` has at least `3` vertices. -/
lemma three_le_card_component [Finite V] (hF : F.IsAcyclic)
    (hiso : ∀ v : V, (F.neighborSet v).ncard ≠ 0)
    (hK2 : ∀ c : F.ConnectedComponent, ¬ Nonempty (c.toSimpleGraph ≃g completeGraph (Fin 2)))
    (c : F.ConnectedComponent) :
    3 ≤ Nat.card c.supp := by
  have hT := component_isTree hF c
  have hpos : 0 < Nat.card c.supp :=
    Nat.card_pos_iff.mpr ⟨c.nonempty_supp.to_subtype, inferInstance⟩
  have hne1 : Nat.card c.supp ≠ 1 := by
    intro h1
    have hss : Subsingleton c.supp := Finite.card_le_one_iff_subsingleton.mp (by omega)
    obtain ⟨v⟩ := c.nonempty_supp.to_subtype
    have h0 : (c.toSimpleGraph.neighborSet v).ncard = 0 :=
      ncard_neighborSet_eq_zero_iff.mpr fun w hadj ↦
        c.toSimpleGraph.ne_of_adj hadj (Subsingleton.elim v w)
    rw [ncard_neighborSet_toSimpleGraph] at h0
    exact hiso v.1 h0
  have hne2 : Nat.card c.supp ≠ 2 :=
    mt c.connected_toSimpleGraph.nonempty_iso_completeGraph_fin_two_iff.mpr (hK2 c)
  omega

/-- Every component `c` of a finite forest without isolated vertices or `K_2` components contains
a leaf of `F` (`(F.neighborSet w).ncard = 1`). -/
lemma exists_isLeaf_in_component [Finite V] (hF : F.IsAcyclic)
    (hiso : ∀ v : V, (F.neighborSet v).ncard ≠ 0)
    (hK2 : ∀ c : F.ConnectedComponent, ¬ Nonempty (c.toSimpleGraph ≃g completeGraph (Fin 2)))
    (c : F.ConnectedComponent) :
    ∃ w : V, w ∈ c.supp ∧ F.IsLeaf w := by
  classical
  let _ : Fintype c.supp := Fintype.ofFinite c.supp
  have hT := component_isTree hF c
  have h3 := three_le_card_component hF hiso hK2 c
  have _ : Nontrivial c.supp := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x, _, _, hdeg1, _⟩ := hT.exists_ne_and_degree_eq_one
  refine ⟨x.1, x.2, ?_⟩
  have hnc1 : (c.toSimpleGraph.neighborSet x).ncard = 1 := by
    rw [← coe_neighborFinset, Set.ncard_coe_finset]
    exact hdeg1
  rw [ncard_neighborSet_toSimpleGraph] at hnc1
  obtain ⟨y, hy⟩ := Set.ncard_eq_one.mp hnc1
  refine ⟨y, ?_, fun z hz ↦ ?_⟩
  · have : y ∈ F.neighborSet x.1 := by rw [hy]; exact Set.mem_singleton y
    exact this
  · have : z ∈ F.neighborSet x.1 := hz
    rw [hy, Set.mem_singleton_iff] at this
    exact this

/-- Every component `c` containing no degree-`2` vertex of a finite forest without isolated
vertices or `K_2` components contains a vertex of degree at least `3`. -/
lemma exists_three_le_degree_in_component [Finite V] (hF : F.IsAcyclic)
    (hiso : ∀ v : V, (F.neighborSet v).ncard ≠ 0)
    (hK2 : ∀ c : F.ConnectedComponent, ¬ Nonempty (c.toSimpleGraph ≃g completeGraph (Fin 2)))
    (c : F.ConnectedComponent)
    (hno2 : ∀ v ∈ c.supp, (F.neighborSet v).ncard ≠ 2) :
    ∃ w : V, w ∈ c.supp ∧ 3 ≤ (F.neighborSet w).ncard := by
  have hT := component_isTree hF c
  have h3 := three_le_card_component hF hiso hK2 c
  obtain ⟨x, hx_nl⟩ := c.connected_toSimpleGraph.exists_isNonLeaf h3
  have hge2 : 2 ≤ (c.toSimpleGraph.neighborSet x).ncard :=
    Set.one_lt_ncard_iff_nontrivial.mpr (isNonLeaf_iff.mp hx_nl)
  rw [ncard_neighborSet_toSimpleGraph] at hge2
  have hne2 := hno2 x.1 x.2
  exact ⟨x.1, x.2, by omega⟩

/-- Choosing one vertex `rootFn c ∈ c.supp` in every connected component `c` of an acyclic graph `F`
defines a rooted forest `(F, Set.range rootFn)`. -/
lemma isRootedForest_range (hF : F.IsAcyclic)
    (rootFn : F.ConnectedComponent → V) (hroot : ∀ c : F.ConnectedComponent, rootFn c ∈ c.supp) :
    F.IsRootedForest (Set.range rootFn) := by
  refine ⟨hF, fun c ↦
    ⟨rootFn c, ⟨⟨c, rfl⟩, (ConnectedComponent.mem_supp_iff _ _).mp (hroot c)⟩, ?_⟩⟩
  rintro y ⟨⟨c', rfl⟩, hyc⟩
  have hcc : c' = c := ((ConnectedComponent.mem_supp_iff _ _).mp (hroot c')).symm.trans hyc
  rw [hcc]

/-- In a finite graph with no `K_2` component, a neighbor `u` of a leaf `r` cannot itself be a
leaf, so `2 ≤ (F.neighborSet u).ncard`. -/
lemma two_le_ncard_neighborSet_of_adj_isLeaf [Finite V]
    (hK2 : ∀ c : F.ConnectedComponent, ¬ Nonempty (c.toSimpleGraph ≃g completeGraph (Fin 2)))
    {r u : V} (hr : F.IsLeaf r) (hadj : F.Adj r u) :
    2 ≤ (F.neighborSet u).ncard := by
  have hpos : 0 < (F.neighborSet u).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨r, hadj.symm⟩
  by_contra! hlt
  have h1 : (F.neighborSet u).ncard = 1 := by omega
  obtain ⟨z₀, hz₀⟩ := Set.ncard_eq_one.mp h1
  have hr_mem : r ∈ F.neighborSet u := hadj.symm
  rw [hz₀, Set.mem_singleton_iff] at hr_mem
  have huniq_u : ∀ z : V, F.Adj u z → z = r := fun z huz ↦ by
    have hz_mem : z ∈ F.neighborSet u := huz
    rw [hz₀, Set.mem_singleton_iff] at hz_mem
    exact hz_mem.trans hr_mem.symm
  obtain ⟨u', _, huniq_r'⟩ := hr
  have hu'_eq : u' = u := (huniq_r' u hadj).symm
  have huniq_r : ∀ z : V, F.Adj r z → z = u := fun z hrz ↦ (huniq_r' z hrz).trans hu'_eq
  let c := F.connectedComponentMk r
  have hsupp_eq : c.supp = ({r, u} : Set V) := by
    ext z
    simp only [c, ConnectedComponent.mem_supp_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hreach ↦ ?_, ?_⟩
    · obtain ⟨p⟩ := ConnectedComponent.exact hreach.symm
      have hwalk : ∀ {a b : V}, F.Walk a b → (a = r ∨ a = u) → (b = r ∨ b = u) := by
        intro a b q
        induction q with
        | nil => exact id
        | @cons x y w hxy _ ih =>
          intro hx
          apply ih
          rcases hx with rfl | rfl
          · exact Or.inr (huniq_r y hxy)
          · exact Or.inl (huniq_u y hxy)
      exact hwalk p (Or.inl rfl)
    · rintro (rfl | rfl)
      · rfl
      · exact ConnectedComponent.sound hadj.symm.reachable
  have hcard2 : Nat.card c.supp = 2 := by
    rw [hsupp_eq, Nat.card_coe_set_eq, Set.ncard_pair (F.ne_of_adj hadj)]
  exact hK2 c (c.connected_toSimpleGraph.nonempty_iso_completeGraph_fin_two_iff.mpr hcard2)

private lemma ncard_neighborSet_eq_one_of_isLeaf {r : V} (hr : F.IsLeaf r) :
    (F.neighborSet r).ncard = 1 := by
  obtain ⟨u, hadj, huniq⟩ := hr
  have hset : F.neighborSet r = {u} := Set.ext fun z ↦
    ⟨fun hz ↦ Set.mem_singleton_iff.mpr (huniq z hz),
     fun hz ↦ (Set.mem_singleton_iff.mp hz) ▸ hadj⟩
  rw [hset, Set.ncard_singleton]

variable [Finite V]

/-- Card of `Set.range rootFn` equals `Nat.card F.ConnectedComponent` when `rootFn c ∈ c.supp`. -/
lemma card_range_rootFn (rootFn : F.ConnectedComponent → V)
    (hroot : ∀ c : F.ConnectedComponent, rootFn c ∈ c.supp) :
    (Set.toFinite (Set.range rootFn)).toFinset.card = Nat.card F.ConnectedComponent := by
  have hinj : Function.Injective rootFn := fun c₁ c₂ heq ↦ by
    have h1 := (ConnectedComponent.mem_supp_iff _ _).mp (hroot c₁)
    have h2 := (ConnectedComponent.mem_supp_iff _ _).mp (hroot c₂)
    rw [← h1, ← h2, heq]
  rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, Set.ncard_range_of_injective hinj]

private lemma ncard_neighborSet_identifiedRoot_of_all_isLeaf
    (rootFn : F.ConnectedComponent → V)
    (hroot : ∀ c : F.ConnectedComponent, rootFn c ∈ c.supp)
    (hF_rf : F.IsRootedForest (Set.range rootFn))
    (hroots_ne : (Set.range rootFn).Nonempty)
    (hleaf_roots : ∀ r ∈ Set.range rootFn, F.IsLeaf r) :
    (hF_rf.identifyRoots.neighborSet (identifiedRoot hroots_ne)).ncard =
      Nat.card F.ConnectedComponent := by
  rw [hF_rf.ncard_neighborSet_identifiedRoot_eq_sum hroots_ne,
    ← card_range_rootFn rootFn hroot]
  have h1 : ∀ r ∈ (Set.toFinite (Set.range rootFn)).toFinset, (F.neighborSet r).ncard = 1 :=
    fun r hr ↦
      ncard_neighborSet_eq_one_of_isLeaf (hleaf_roots r ((Set.Finite.mem_toFinset _).mp hr))
  rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]

private lemma one_le_outDegree_identifyRootsMk_of_adj_isLeaf
    (hK2 : ∀ c : F.ConnectedComponent, ¬ Nonempty (c.toSimpleGraph ≃g completeGraph (Fin 2)))
    {roots : Set V} (hF_rf : F.IsRootedForest roots) (hroots_ne : roots.Nonempty)
    {r u : V} (hr_leaf : F.IsLeaf r) (hu : u ∉ roots) (hadj : F.Adj r u) :
    1 ≤ (hF_rf.isTree_identifyRoots hroots_ne).outDegree (identifiedRoot hroots_ne)
      (identifyRootsMk roots u) := by
  have hdeg_u := hF_rf.ncard_neighborSet_identifyRoots_of_notMem_roots hu
  have hqu := identifyRootsMk_ne_identifiedRoot_of_notMem hroots_ne hu
  have hout_u := (hF_rf.isTree_identifyRoots hroots_ne).outDegree_add_one_eq_ncard_neighborSet hqu
  rw [hdeg_u] at hout_u
  have hu_ge2 := two_le_ncard_neighborSet_of_adj_isLeaf hK2 hr_leaf hadj
  rw [← hout_u] at hu_ge2
  omega

/-- Leaf-root pullback antimagicness: if `(F, roots)` is a rooted forest whose roots are all
leaves of `F`, `f` is a zero-sum labeling of `(hF.identifyRoots, identifiedRoot hroots)` modulo
`M` (`= m` or `m + 1`), every non-root vertex `u` with a leaf-root parent has `1 ≤ outDegree u`,
and non-root vertices have pairwise distinct induced weights modulo `M`, then
`hF.pullbackIdentifyRoots f` is an antimagic labeling of `F`. -/
lemma isAntimagic_pullbackIdentifyRoots_of_mod_inj {roots : Set V}
    (hF : F.IsRootedForest roots) (hroots : roots.Nonempty)
    (hleaf : ∀ r ∈ roots, F.IsLeaf r)
    (hchild_out : ∀ r ∈ roots, ∀ u ∉ roots, F.Adj r u →
      1 ≤ (hF.isTree_identifyRoots hroots).outDegree (identifiedRoot hroots)
        (identifyRootsMk roots u))
    {f : hF.identifyRoots.EdgeLabeling ℕ}
    (hf : (hF.isTree_identifyRoots hroots).IsZeroSumLabeling (identifiedRoot hroots) f)
    (hmod_inj : ∀ u v : V, u ∉ roots → v ∉ roots →
      F.inducedWeight (hF.pullbackIdentifyRoots f) u %
        (if Even hF.identifyRoots.edgeSet.ncard then hF.identifyRoots.edgeSet.ncard + 1
         else hF.identifyRoots.edgeSet.ncard) =
      F.inducedWeight (hF.pullbackIdentifyRoots f) v %
        (if Even hF.identifyRoots.edgeSet.ncard then hF.identifyRoots.edgeSet.ncard + 1
         else hF.identifyRoots.edgeSet.ncard) → u = v) :
    IsAntimagic F := by
  let T := hF.identifyRoots
  let w := identifiedRoot hroots
  let hT := hF.isTree_identifyRoots hroots
  let M := if Even T.edgeSet.ncard then T.edgeSet.ncard + 1 else T.edgeSet.ncard
  let g := hF.pullbackIdentifyRoots f
  have hM_pos : 0 < M := by
    dsimp only [M]
    split_ifs with hev
    · omega
    · have hne0 : T.edgeSet.ncard ≠ 0 := fun h0 ↦ hev (h0 ▸ Even.zero)
      omega
  have hg_bij : F.IsBijectiveEdgeLabeling g :=
    (hF.isBijectiveEdgeLabeling_pullbackIdentifyRoots_iff f).mpr hf.isBijectiveEdgeLabeling
  have hleaf_step : ∀ r ∈ roots, ∃ u : V, u ∉ roots ∧ F.Adj r u ∧
      F.inducedWeight g r % M = F.inducedWeight g u % M ∧
      F.inducedWeight g r < F.inducedWeight g u := by
    intro r hr
    obtain ⟨u, hadj, _⟩ := hleaf r hr
    have hu : u ∉ roots := fun hur ↦ hF.not_adj_of_mem_roots hr hur hadj
    have hqu : identifyRootsMk roots u ≠ w := identifyRootsMk_ne_identifiedRoot_of_notMem hroots hu
    have hw_r : F.inducedWeight g r = f (hT.parentEdge w hqu) :=
      hF.inducedWeight_pullbackIdentifyRoots_of_isLeaf_mem_roots_eq_parentEdge hroots f hr
        (hleaf r hr) hadj
    have hw_u : F.inducedWeight g u =
        f (hT.parentEdge w hqu) + ∑ e ∈ hT.outEdgeFinset w (identifyRootsMk roots u), f e := by
      rw [hF.inducedWeight_pullbackIdentifyRoots_of_notMem_roots f hu,
        hT.inducedWeight_ne_root_eq_parentEdge_add_sum_outEdgeFinset hqu f]
    have hsum_mod : (∑ e ∈ hT.outEdgeFinset w (identifyRootsMk roots u), f e) % M = 0 :=
      (hT.isZeroSumLabeling_iff_forall.mp hf).2 (identifyRootsMk roots u)
    have hout_pos : 1 ≤ hT.outDegree w (identifyRootsMk roots u) := hchild_out r hr u hu hadj
    have hcard_pos : 0 < (hT.outEdgeFinset w (identifyRootsMk roots u)).card := by
      rw [hT.card_outEdgeFinset_eq_outDegree]; omega
    obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp hcard_pos
    have hsum_pos : 0 < ∑ e ∈ hT.outEdgeFinset w (identifyRootsMk roots u), f e :=
      lt_of_lt_of_le (hf.isBijectiveEdgeLabeling.pos e₀)
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) he₀)
    have hsum_ge_M : M ≤ ∑ e ∈ hT.outEdgeFinset w (identifyRootsMk roots u), f e := by
      have hdvd : M ∣ ∑ e ∈ hT.outEdgeFinset w (identifyRootsMk roots u), f e :=
        Nat.dvd_of_mod_eq_zero hsum_mod
      exact Nat.le_of_dvd hsum_pos hdvd
    refine ⟨u, hu, hadj, ?_, by omega⟩
    rw [hw_r, hw_u, Nat.add_mod, hsum_mod, add_zero, Nat.mod_mod]
  refine SimpleGraph.isAntimagic_iff.mpr ⟨g, SimpleGraph.isAntimagicLabeling_iff.mpr ⟨hg_bij, ?_⟩⟩
  intro x y huv
  by_cases hx : x ∈ roots <;> by_cases hy : y ∈ roots
  · obtain ⟨ux, _, hrx_adj, hux_mod, _⟩ := hleaf_step x hx
    obtain ⟨uy, _, hry_adj, huy_mod, _⟩ := hleaf_step y hy
    have hux_eq : ux = uy := hmod_inj ux uy ‹_› ‹_›
      (hux_mod.symm.trans ((congrArg (· % M) huv).trans huy_mod))
    subst hux_eq
    have hreach : F.Reachable x y := hrx_adj.reachable.trans hry_adj.symm.reachable
    exact (hF.2 (F.connectedComponentMk x)).unique ⟨hx, rfl⟩
      ⟨hy, ConnectedComponent.sound hreach.symm⟩
  · obtain ⟨ux, hux_not, _, hux_mod, hux_lt⟩ := hleaf_step x hx
    have hux_eq : ux = y := hmod_inj ux y hux_not hy (hux_mod.symm.trans (congrArg (· % M) huv))
    subst hux_eq
    omega
  · obtain ⟨uy, huy_not, _, huy_mod, huy_lt⟩ := hleaf_step y hy
    have huy_eq : x = uy := hmod_inj x uy hx huy_not ((congrArg (· % M) huv).trans huy_mod)
    subst huy_eq
    omega
  · exact hmod_inj x y hx hy (congrArg (· % M) huv)

private lemma exists_leafRooting (hF : F.IsAcyclic)
    (hiso : ∀ v : V, (F.neighborSet v).ncard ≠ 0)
    (hK2 : ∀ c : F.ConnectedComponent, ¬ Nonempty (c.toSimpleGraph ≃g completeGraph (Fin 2)))
    (hs : 1 ≤ Nat.card F.ConnectedComponent) :
    ∃ roots : Set V, ∃ hF_rf : F.IsRootedForest roots, ∃ hroots_ne : roots.Nonempty,
      (∀ r ∈ roots, F.IsLeaf r) ∧
      (hF_rf.identifyRoots.neighborSet (identifiedRoot hroots_ne)).ncard =
        Nat.card F.ConnectedComponent := by
  classical
  have hex_leaf : ∀ c : F.ConnectedComponent, ∃ w : V, w ∈ c.supp ∧ F.IsLeaf w :=
    exists_isLeaf_in_component hF hiso hK2
  choose rootFn hroot_supp hroot_leaf using hex_leaf
  have hroots_ne : (Set.range rootFn).Nonempty := by
    obtain ⟨c⟩ := Finite.card_pos_iff.mp (by omega : 0 < Nat.card F.ConnectedComponent)
    exact ⟨rootFn c, ⟨c, rfl⟩⟩
  have hleaf_roots : ∀ r ∈ Set.range rootFn, F.IsLeaf r := by
    rintro r ⟨c, rfl⟩; exact hroot_leaf c
  exact ⟨Set.range rootFn, isRootedForest_range hF rootFn hroot_supp, hroots_ne, hleaf_roots,
    ncard_neighborSet_identifiedRoot_of_all_isLeaf rootFn hroot_supp
      (isRootedForest_range hF rootFn hroot_supp) hroots_ne hleaf_roots⟩

private lemma isAntimagic_pullbackIdentifyRoots_of_odd_zeroSum
    (hK2 : ∀ c : F.ConnectedComponent, ¬ Nonempty (c.toSimpleGraph ≃g completeGraph (Fin 2)))
    {roots : Set V} (hF_rf : F.IsRootedForest roots) (hroots_ne : roots.Nonempty)
    (hleaf_roots : ∀ r ∈ roots, F.IsLeaf r)
    (hne_even : ¬ Even hF_rf.identifyRoots.edgeSet.ncard)
    {f : hF_rf.identifyRoots.EdgeLabeling ℕ}
    (hf_zs : (hF_rf.isTree_identifyRoots hroots_ne).IsZeroSumLabeling
      (identifiedRoot hroots_ne) f) :
    IsAntimagic F := by
  let T := hF_rf.identifyRoots
  let w := identifiedRoot hroots_ne
  let hT := hF_rf.isTree_identifyRoots hroots_ne
  let m := T.edgeSet.ncard
  have hf_bij : T.IsBijectiveEdgeLabeling f := hf_zs.isBijectiveEdgeLabeling
  have hchild_out : ∀ r ∈ roots, ∀ u ∉ roots, F.Adj r u →
      1 ≤ hT.outDegree w (identifyRootsMk roots u) := fun r hr u hu hadj ↦
    one_le_outDegree_identifyRootsMk_of_adj_isLeaf hK2 hF_rf hroots_ne (hleaf_roots r hr) hu hadj
  refine isAntimagic_pullbackIdentifyRoots_of_mod_inj
    hF_rf hroots_ne hleaf_roots hchild_out hf_zs ?_
  intro u v hu hv hmod
  let g := hF_rf.pullbackIdentifyRoots f
  have hqu := identifyRootsMk_ne_identifiedRoot_of_notMem hroots_ne hu
  have hqv := identifyRootsMk_ne_identifiedRoot_of_notMem hroots_ne hv
  have hmod_u : F.inducedWeight g u % m = f (hT.parentEdge w hqu) % m := by
    rw [hF_rf.inducedWeight_pullbackIdentifyRoots_of_notMem_roots f hu]
    have h1 := hf_zs.inducedWeight_mod_eq_parentEdge hqu
    rwa [ite_eq_right hne_even] at h1
  have hmod_v : F.inducedWeight g v % m = f (hT.parentEdge w hqv) % m := by
    rw [hF_rf.inducedWeight_pullbackIdentifyRoots_of_notMem_roots f hv]
    have h1 := hf_zs.inducedWeight_mod_eq_parentEdge hqv
    rwa [ite_eq_right hne_even] at h1
  rw [ite_eq_right hne_even, hmod_u, hmod_v] at hmod
  have hle_u := hf_bij.le_ncard_edgeSet (hT.parentEdge w hqu)
  have hle_v := hf_bij.le_ncard_edgeSet (hT.parentEdge w hqv)
  have h1_u := hf_bij.one_le (hT.parentEdge w hqu)
  have h1_v := hf_bij.one_le (hT.parentEdge w hqv)
  dsimp only [T, m] at hle_u hle_v hmod
  have hp_eq : hT.parentEdge w hqu = hT.parentEdge w hqv := by
    by_cases hmu : f (hT.parentEdge w hqu) = hF_rf.identifyRoots.edgeSet.ncard
    · have hmv : f (hT.parentEdge w hqv) = hF_rf.identifyRoots.edgeSet.ncard := by
        rw [hmu, Nat.mod_self] at hmod
        by_contra hne_m
        have hlt : f (hT.parentEdge w hqv) < hF_rf.identifyRoots.edgeSet.ncard := by omega
        rw [Nat.mod_eq_of_lt hlt] at hmod
        omega
      exact hf_bij.injective (hmu.trans hmv.symm)
    · have hmv : f (hT.parentEdge w hqv) ≠ hF_rf.identifyRoots.edgeSet.ncard := by
        intro hmv_eq
        have hlt : f (hT.parentEdge w hqu) < hF_rf.identifyRoots.edgeSet.ncard := by omega
        rw [hmv_eq, Nat.mod_self, Nat.mod_eq_of_lt hlt] at hmod
        omega
      have hltu : f (hT.parentEdge w hqu) < hF_rf.identifyRoots.edgeSet.ncard := by omega
      have hltv : f (hT.parentEdge w hqv) < hF_rf.identifyRoots.edgeSet.ncard := by omega
      rw [Nat.mod_eq_of_lt hltu, Nat.mod_eq_of_lt hltv] at hmod
      exact hf_bij.injective hmod
  have hq_eq : identifyRootsMk roots u = identifyRootsMk roots v :=
    hT.parentEdge_injective w hqu hqv hp_eq
  exact (identifyRootsMk_eq_iff_of_notMem_roots hu).mp hq_eq

end ComponentHelpers

/-! ### 2. Case 1: `m = |E(F)|` is Odd (`s ≥ 2` Components) -/

section Case1Odd

variable {V : Type*} [Finite V] {F : SimpleGraph V}

/-- **Sub-case 1.1** (`main.tex` lines 442–457): `s ≥ 2`, `m = |E(F)|` is odd, and `F` has no
degree-`2` vertices (and no isolated vertices or `K_2` components). -/
theorem subcase_1_1_odd_no_deg2 (hF : F.IsAcyclic)
    (hiso : ∀ v : V, (F.neighborSet v).ncard ≠ 0)
    (hK2 : ∀ c : F.ConnectedComponent, ¬ Nonempty (c.toSimpleGraph ≃g completeGraph (Fin 2)))
    (hs : 2 ≤ Nat.card F.ConnectedComponent)
    (hodd : Odd F.edgeSet.ncard)
    (hno2 : ∀ v : V, (F.neighborSet v).ncard ≠ 2) :
    IsAntimagic F := by
  classical
  obtain ⟨roots, hF_rf, hroots_ne, hleaf_roots, hw_deg⟩ := exists_leafRooting hF hiso hK2 (by omega)
  let T := hF_rf.identifyRoots
  let w := identifiedRoot hroots_ne
  let hT := hF_rf.isTree_identifyRoots hroots_ne
  have hodd_T : Odd T.edgeSet.ncard := hF_rf.ncard_edgeSet_identifyRoots.symm ▸ hodd
  have hne_even_T : ¬ Even T.edgeSet.ncard := Nat.not_even_iff_odd.mpr hodd_T
  let I := (Set.toFinite {x : IdentifyRootsVertex roots | 1 ≤ hT.outDegree w x}).toFinset
  have hsum : ∑ x ∈ I, hT.outDegree w x = T.edgeSet.ncard := hT.sum_outDegree_eq_ncard_edgeSet w
  have hr_ge2 : ∀ x ∈ I, 2 ≤ hT.outDegree w x := fun x hx ↦ by
    have hx1 : 1 ≤ hT.outDegree w x := (Set.Finite.mem_toFinset _).mp hx
    by_cases hxw : x = w
    · subst hxw
      rw [hT.outDegree_root_eq_ncard_neighborSet]
      dsimp only [T, w] at hw_deg ⊢
      omega
    · obtain ⟨u, rfl⟩ := identifyRootsMk_surjective roots x
      have hu : u ∉ roots := mt (identifyRootsMk_eq_identifiedRoot_iff hroots_ne).mpr hxw
      have hdeg_u := hF_rf.ncard_neighborSet_identifyRoots_of_notMem_roots hu
      have hout_u := hT.outDegree_add_one_eq_ncard_neighborSet hxw
      rw [hdeg_u] at hout_u
      have hno2_u := hno2 u
      omega
  have hodd_sum : Odd (∑ x ∈ I, hT.outDegree w x) := hsum.symm ▸ hodd_T
  have hex_odd : ∃ j ∈ I, Odd (hT.outDegree w j) := by
    by_contra! hall_even
    have hev : Even (∑ x ∈ I, hT.outDegree w x) := by
      rw [Nat.even_iff, Finset.sum_nat_mod]
      have h0 : ∑ x ∈ I, hT.outDegree w x % 2 = 0 :=
        Finset.sum_eq_zero fun x hx ↦ Nat.even_iff.mp (hall_even x hx)
      simp [h0]
    exact hne_even_T (hsum ▸ hev)
  obtain ⟨vj, hvjI, hvj_odd⟩ := hex_odd
  obtain ⟨D, hdisj, hbi, hempty, hm_mem, _, hD⟩ :=
    Nat.exists_odd_zerosum_partition_with_max I (hT.outDegree w) hr_ge2 hodd_sum hvjI hvj_odd
  rw [hsum] at hbi hm_mem
  have hvj1 : 1 ≤ hT.outDegree w vj := (Set.Finite.mem_toFinset _).mp hvjI
  have hvj_card : 0 < (hT.outEdgeFinset w vj).card := by
    rw [hT.card_outEdgeFinset_eq_outDegree]; omega
  obtain ⟨e_star, he_star_fin⟩ := Finset.card_pos.mp hvj_card
  have he_star : e_star ∈ hT.outEdgeSet w vj := (hT.mem_outEdgeFinset_iff).mp he_star_fin
  obtain ⟨f, hf_bij, himg, _⟩ :=
    hT.exists_bijectiveEdgeLabeling_of_partition_pin_edge w D hdisj hbi hempty
      (fun x hx ↦ (hD x hx).1) he_star hm_mem
  have hf_zs : hT.IsZeroSumLabeling w f := by
    rw [hT.isZeroSumLabeling_iff, ite_eq_right hne_even_T]
    refine ⟨hf_bij, fun x hx ↦ ?_⟩
    rw [hT.sum_outEdgeFinset_eq_sum_of_image_eq (himg x) hf_bij]
    simpa only [hsum] using (hD x ((Set.Finite.mem_toFinset _).mpr hx)).2.1
  exact isAntimagic_pullbackIdentifyRoots_of_odd_zeroSum hK2 hF_rf hroots_ne hleaf_roots
    hne_even_T hf_zs

/-- **Sub-case 1.2** (`main.tex` lines 467–479): `s ≥ 2`, `m = |E(F)|` is odd, and `F` has a
unique vertex `v'` of degree `2` (and no isolated vertices or `K_2` components). -/
theorem subcase_1_2_odd_one_deg2 (hF : F.IsAcyclic)
    (hiso : ∀ v : V, (F.neighborSet v).ncard ≠ 0)
    (hK2 : ∀ c : F.ConnectedComponent, ¬ Nonempty (c.toSimpleGraph ≃g completeGraph (Fin 2)))
    (hs : 2 ≤ Nat.card F.ConnectedComponent)
    (hodd : Odd F.edgeSet.ncard)
    {v' : V} (hv'2 : (F.neighborSet v').ncard = 2)
    (hne2 : ∀ v : V, v ≠ v' → (F.neighborSet v).ncard ≠ 2) :
    IsAntimagic F := by
  classical
  obtain ⟨roots, hF_rf, hroots_ne, hleaf_roots, hw_deg⟩ := exists_leafRooting hF hiso hK2 (by omega)
  have hv'_not_roots : v' ∉ roots := fun hvr ↦ by
    have h1 := ncard_neighborSet_eq_one_of_isLeaf (hleaf_roots v' hvr)
    omega
  let T := hF_rf.identifyRoots
  let w := identifiedRoot hroots_ne
  let hT := hF_rf.isTree_identifyRoots hroots_ne
  let m := T.edgeSet.ncard
  have hodd_T : Odd T.edgeSet.ncard := hF_rf.ncard_edgeSet_identifyRoots.symm ▸ hodd
  have hne_even_T : ¬ Even T.edgeSet.ncard := Nat.not_even_iff_odd.mpr hodd_T
  let qv' := identifyRootsMk roots v'
  have hqv'_ne_w : qv' ≠ w := identifyRootsMk_ne_identifiedRoot_of_notMem hroots_ne hv'_not_roots
  have hqv'_out : hT.outDegree w qv' = 1 := by
    have hdeg := hF_rf.ncard_neighborSet_identifyRoots_of_notMem_roots hv'_not_roots
    have hout := hT.outDegree_add_one_eq_ncard_neighborSet hqv'_ne_w
    rw [hdeg] at hout
    omega
  let I := (Set.toFinite {x : IdentifyRootsVertex roots | 1 ≤ hT.outDegree w x}).toFinset
  let I' := I.erase qv'
  have hqv'I : qv' ∈ I := (Set.Finite.mem_toFinset _).mpr (by rw [Set.mem_ofPred_eq]; omega)
  have hsum_I : ∑ x ∈ I, hT.outDegree w x = m := hT.sum_outDegree_eq_ncard_edgeSet w
  have hsum_I' : ∑ x ∈ I', hT.outDegree w x = m - 1 := by
    have h1 := Finset.add_sum_erase I (hT.outDegree w) hqv'I
    dsimp only [I'] at *
    omega
  have hr_I' : ∀ x ∈ I', 2 ≤ hT.outDegree w x := fun x hx ↦ by
    obtain ⟨hx_ne, hxI⟩ := Finset.mem_erase.mp hx
    have hx1 : 1 ≤ hT.outDegree w x := (Set.Finite.mem_toFinset _).mp hxI
    by_cases hxw : x = w
    · subst hxw
      rw [hT.outDegree_root_eq_ncard_neighborSet]
      dsimp only [T, w] at hw_deg ⊢
      omega
    · obtain ⟨u, rfl⟩ := identifyRootsMk_surjective roots x
      have hu : u ∉ roots := mt (identifyRootsMk_eq_identifiedRoot_iff hroots_ne).mpr hxw
      have huv' : u ≠ v' := fun h ↦ hx_ne (congrArg (identifyRootsMk roots) h)
      have hdeg_u := hF_rf.ncard_neighborSet_identifyRoots_of_notMem_roots hu
      have hout_u := hT.outDegree_add_one_eq_ncard_neighborSet hxw
      rw [hdeg_u] at hout_u
      have hne2_u := hne2 u huv'
      omega
  have heven_I' : Even (∑ x ∈ I', hT.outDegree w x) := by
    rw [hsum_I']
    obtain ⟨k, hk⟩ := hodd_T
    refine ⟨k, ?_⟩
    omega
  obtain ⟨D', hpd', hbi', hempty', hD'⟩ :=
    Nat.exists_even_zerosum_partition_finset I' (hT.outDegree w) hr_I' heven_I'
  have hm_pos : 1 ≤ m := by obtain ⟨k, hk⟩ := hodd_T; omega
  have hm_add : m - 1 + 1 = m := Nat.sub_add_cancel hm_pos
  let D : IdentifyRootsVertex roots → Finset ℕ := Function.update D' qv' {m}
  have hD_disj : (I : Set (IdentifyRootsVertex roots)).PairwiseDisjoint D := by
    intro x₁ hx₁ x₂ hx₂ hne
    dsimp only [Function.onFun, D]
    have hm_not : ∀ x ∈ I', m ∉ D' x := fun x hx hm_in ↦ by
      have hmem : m ∈ Finset.Icc 1 (m - 1) := by
        rw [← hsum_I', ← hbi']
        exact Finset.mem_biUnion.mpr ⟨x, hx, hm_in⟩
      rw [Finset.mem_Icc] at hmem
      omega
    by_cases h1 : x₁ = qv'
    · subst h1
      rw [Function.update_self, Function.update_of_ne hne.symm]
      exact Finset.disjoint_singleton_left.mpr
        (hm_not x₂ (Finset.mem_erase.mpr ⟨hne.symm, hx₂⟩))
    · by_cases h2 : x₂ = qv'
      · subst h2
        rw [Function.update_of_ne h1, Function.update_self]
        exact Finset.disjoint_singleton_right.mpr
          (hm_not x₁ (Finset.mem_erase.mpr ⟨h1, hx₁⟩))
      · rw [Function.update_of_ne h1, Function.update_of_ne h2]
        exact hpd' (Finset.mem_erase.mpr ⟨h1, hx₁⟩) (Finset.mem_erase.mpr ⟨h2, hx₂⟩) hne
  have hD_bi : I.biUnion D = Finset.Icc 1 m := by
    have hbi_eq : I.biUnion D = insert m (I'.biUnion D') := by
      ext a
      simp only [Finset.mem_biUnion, Finset.mem_insert]
      refine ⟨?_, ?_⟩
      · rintro ⟨x, hx, hax⟩
        by_cases hxq : x = qv'
        · subst hxq
          simp only [D, Function.update_self, Finset.mem_singleton] at hax
          exact Or.inl hax
        · simp only [D, Function.update_of_ne hxq] at hax
          exact Or.inr ⟨x, Finset.mem_erase.mpr ⟨hxq, hx⟩, hax⟩
      · rintro (rfl | ⟨x, hx', hax⟩)
        · exact ⟨qv', hqv'I, by simp [D]⟩
        · obtain ⟨hx_ne, hxI⟩ := Finset.mem_erase.mp hx'
          exact ⟨x, hxI, by simpa only [D, Function.update_of_ne hx_ne] using hax⟩
    rw [hbi_eq, hbi', hsum_I']
    ext a
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  have hD_empty : ∀ x ∉ I, D x = ∅ := fun x hx ↦ by
    have hxq : x ≠ qv' := fun h ↦ hx (h ▸ hqv'I)
    have hx' : x ∉ I' := fun h ↦ hx (Finset.mem_of_mem_erase h)
    simpa only [D, Function.update_of_ne hxq] using hempty' x hx'
  have hD_card : ∀ x ∈ I, (D x).card = hT.outDegree w x := fun x hx ↦ by
    by_cases hxq : x = qv'
    · subst hxq; simp [D, hqv'_out]
    · simp only [D, Function.update_of_ne hxq]
      exact (hD' x (Finset.mem_erase.mpr ⟨hxq, hx⟩)).1
  obtain ⟨f, hf_bij, himg⟩ :=
    hT.exists_bijectiveEdgeLabeling_of_partition w D hD_disj hD_bi hD_empty hD_card
  have hf_zs : hT.IsZeroSumLabeling w f := by
    rw [hT.isZeroSumLabeling_iff, ite_eq_right hne_even_T]
    refine ⟨hf_bij, fun x hx ↦ ?_⟩
    have hxI : x ∈ I := (Set.Finite.mem_toFinset _).mpr hx
    rw [hT.sum_outEdgeFinset_eq_sum_of_image_eq (himg x) hf_bij]
    by_cases hxq : x = qv'
    · subst hxq
      simp only [D, Function.update_self, Finset.sum_singleton]
      dsimp only [T, m]
      exact Nat.mod_self _
    · simp only [D, Function.update_of_ne hxq]
      have hm' := (hD' x (Finset.mem_erase.mpr ⟨hxq, hxI⟩)).2.1
      rwa [hsum_I', hm_add] at hm'
  exact isAntimagic_pullbackIdentifyRoots_of_odd_zeroSum hK2 hF_rf hroots_ne hleaf_roots
    hne_even_T hf_zs

end Case1Odd

/-! ### 3. Case 2: `m = |E(F)|` is Even (`s ≥ 2` Components) -/

section Case2Even

variable {V : Type*} [Finite V] {F : SimpleGraph V}

/-- **Sub-case 2.1** (`main.tex` lines 495–506): `s ≥ 2`, `m = |E(F)|` is even, and `F` has no
degree-`2` vertices (and no isolated vertices or `K_2` components). -/
theorem subcase_2_1_even_no_deg2 (hF : F.IsAcyclic)
    (hiso : ∀ v : V, (F.neighborSet v).ncard ≠ 0)
    (hK2 : ∀ c : F.ConnectedComponent, ¬ Nonempty (c.toSimpleGraph ≃g completeGraph (Fin 2)))
    (hs : 2 ≤ Nat.card F.ConnectedComponent)
    (heven : Even F.edgeSet.ncard)
    (hno2 : ∀ v : V, (F.neighborSet v).ncard ≠ 2) :
    IsAntimagic F := by
  classical
  obtain ⟨roots, hF_rf, hroots_ne, hleaf_roots, hw_deg⟩ := exists_leafRooting hF hiso hK2 (by omega)
  let T := hF_rf.identifyRoots
  let w := identifiedRoot hroots_ne
  let hT := hF_rf.isTree_identifyRoots hroots_ne
  let m := T.edgeSet.ncard
  have heven_T : Even T.edgeSet.ncard := hF_rf.ncard_edgeSet_identifyRoots.symm ▸ heven
  have hchild_out : ∀ r ∈ roots, ∀ u ∉ roots, F.Adj r u →
      1 ≤ hT.outDegree w (identifyRootsMk roots u) := fun r hr u hu hadj ↦
    one_le_outDegree_identifyRootsMk_of_adj_isLeaf hK2 hF_rf hroots_ne (hleaf_roots r hr) hu hadj
  have hout_ge2 : ∀ x : IdentifyRootsVertex roots, 1 ≤ hT.outDegree w x → 2 ≤ hT.outDegree w x := by
    intro x hx1
    by_cases hxw : x = w
    · subst hxw
      rw [hT.outDegree_root_eq_ncard_neighborSet]
      dsimp only [T, w] at hw_deg ⊢
      omega
    · obtain ⟨u, rfl⟩ := identifyRootsMk_surjective roots x
      have hu : u ∉ roots := mt (identifyRootsMk_eq_identifiedRoot_iff hroots_ne).mpr hxw
      have hdeg_u := hF_rf.ncard_neighborSet_identifyRoots_of_notMem_roots hu
      have hout_u := hT.outDegree_add_one_eq_ncard_neighborSet hxw
      rw [hdeg_u] at hout_u
      have hno2_u := hno2 u
      omega
  obtain ⟨f, hf_zs, _⟩ :=
    hT.exists_isZeroSumLabeling_and_isAntimagicLabeling_of_even_of_forall_two_le_outDegree
      w heven_T hout_ge2
  refine isAntimagic_pullbackIdentifyRoots_of_mod_inj
    hF_rf hroots_ne hleaf_roots hchild_out hf_zs ?_
  intro u v hu hv hmod
  let g := hF_rf.pullbackIdentifyRoots f
  have hqu := identifyRootsMk_ne_identifiedRoot_of_notMem hroots_ne hu
  have hqv := identifyRootsMk_ne_identifiedRoot_of_notMem hroots_ne hv
  have hmod_u : F.inducedWeight g u % (m + 1) = f (hT.parentEdge w hqu) := by
    rw [hF_rf.inducedWeight_pullbackIdentifyRoots_of_notMem_roots f hu]
    have h1 := hf_zs.inducedWeight_mod_eq_parentEdge hqu
    rw [ite_eq_left heven_T] at h1
    have hle := hf_zs.isBijectiveEdgeLabeling.le_ncard_edgeSet (hT.parentEdge w hqu)
    exact h1.trans (Nat.mod_eq_of_lt (by omega))
  have hmod_v : F.inducedWeight g v % (m + 1) = f (hT.parentEdge w hqv) := by
    rw [hF_rf.inducedWeight_pullbackIdentifyRoots_of_notMem_roots f hv]
    have h1 := hf_zs.inducedWeight_mod_eq_parentEdge hqv
    rw [ite_eq_left heven_T] at h1
    have hle := hf_zs.isBijectiveEdgeLabeling.le_ncard_edgeSet (hT.parentEdge w hqv)
    exact h1.trans (Nat.mod_eq_of_lt (by omega))
  rw [ite_eq_left heven_T, hmod_u, hmod_v] at hmod
  have hq_eq : identifyRootsMk roots u = identifyRootsMk roots v :=
    hT.parentEdge_injective w hqu hqv (hf_zs.isBijectiveEdgeLabeling.injective hmod)
  exact (identifyRootsMk_eq_iff_of_notMem_roots hu).mp hq_eq

/-- **Sub-case 2.2.1** (`main.tex` lines 515–518): `s = 2`, `m = |E(F)|` is even, and `F` has a
unique vertex `u` of degree `2` (and no isolated vertices or `K_2` components). -/
theorem subcase_2_2_1_even_deg2_two_comp (hF : F.IsAcyclic)
    (hiso : ∀ v : V, (F.neighborSet v).ncard ≠ 0)
    (hK2 : ∀ c : F.ConnectedComponent, ¬ Nonempty (c.toSimpleGraph ≃g completeGraph (Fin 2)))
    (hs : Nat.card F.ConnectedComponent = 2)
    (heven : Even F.edgeSet.ncard)
    {u : V} (hu2 : (F.neighborSet u).ncard = 2)
    (hne2 : ∀ v : V, v ≠ u → (F.neighborSet v).ncard ≠ 2) :
    IsAntimagic F := by
  classical
  let c₁ := F.connectedComponentMk u
  have hc₁_ne : ∃ c₂ : F.ConnectedComponent, c₂ ≠ c₁ := by
    have _ : Nontrivial F.ConnectedComponent := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    exact exists_ne c₁
  obtain ⟨c₂, hc₂_ne⟩ := hc₁_ne
  have hc₂_no2 : ∀ v ∈ c₂.supp, (F.neighborSet v).ncard ≠ 2 := fun v hv ↦
    hne2 v fun hvu ↦ hc₂_ne ((ConnectedComponent.mem_supp_iff _ _).mp (hvu ▸ hv)).symm
  obtain ⟨w₂, hw₂_supp, hw₂_deg3⟩ := exists_three_le_degree_in_component hF hiso hK2 c₂ hc₂_no2
  let rootFn : F.ConnectedComponent → V := fun c ↦ if c = c₁ then u else w₂
  have hroot_supp : ∀ c : F.ConnectedComponent, rootFn c ∈ c.supp := by
    intro c
    by_cases hc : c = c₁
    · subst hc; simp [rootFn, c₁]
    · have hc2 : c = c₂ := by
        let e : F.ConnectedComponent ≃ Fin 2 := Finite.equivFinOfCardEq hs
        have h12 : e c₁ ≠ e c₂ := e.injective.ne hc₂_ne.symm
        have h1 : e c ≠ e c₁ := e.injective.ne hc
        have h2 := (e c).isLt; have h3 := (e c₁).isLt; have h4 := (e c₂).isLt
        exact e.injective (Fin.ext (by omega))
      rw [hc2]
      simp only [rootFn, hc₂_ne, ↓reduceIte]
      exact hw₂_supp
  let roots : Set V := Set.range rootFn
  have hF_rf : F.IsRootedForest roots := isRootedForest_range hF rootFn hroot_supp
  have hu_mem : u ∈ roots := ⟨c₁, by simp [rootFn]⟩
  have hw₂_mem : w₂ ∈ roots := ⟨c₂, by simp [rootFn, hc₂_ne]⟩
  have hu_ne_w₂ : u ≠ w₂ :=
    fun h ↦ hc₂_ne ((ConnectedComponent.mem_supp_iff _ _).mp (h ▸ hw₂_supp)).symm
  have hroots_eq : roots = {u, w₂} := by
    ext x
    simp only [roots, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨c, rfl⟩
      dsimp only [rootFn]
      split_ifs <;> simp
    · rintro (rfl | rfl)
      · exact ⟨c₁, by simp [rootFn]⟩
      · exact ⟨c₂, by simp [rootFn, hc₂_ne]⟩
  let m := F.edgeSet.ncard
  let I := (Set.toFinite {v : V | 1 ≤ hF_rf.outDegree v}).toFinset
  have hsum : ∑ v ∈ I, hF_rf.outDegree v = m := hF_rf.sum_outDegree_eq_ncard_edgeSet
  have hr_ge2 : ∀ v ∈ I, 2 ≤ hF_rf.outDegree v := fun v hv ↦ by
    have hv1 : 1 ≤ hF_rf.outDegree v := (Set.Finite.mem_toFinset _).mp hv
    by_cases hvr : v ∈ roots
    · rw [hF_rf.outDegree_of_mem_roots_eq_ncard_neighborSet hvr]
      rw [hroots_eq] at hvr
      rcases hvr with rfl | rfl <;> omega
    · have hout := hF_rf.outDegree_add_one_of_notMem_roots_eq_ncard_neighborSet hvr
      have hvu : v ≠ u := fun h ↦ hvr (h ▸ hu_mem)
      have hne2_v := hne2 v hvu
      omega
  have huI : u ∈ I := (Set.Finite.mem_toFinset _).mpr (by
    rw [Set.mem_ofPred_eq, hF_rf.outDegree_of_mem_roots_eq_ncard_neighborSet hu_mem]; omega)
  have hw₂I : w₂ ∈ I := (Set.Finite.mem_toFinset _).mpr (by
    rw [Set.mem_ofPred_eq, hF_rf.outDegree_of_mem_roots_eq_ncard_neighborSet hw₂_mem]; omega)
  have hr_u : hF_rf.outDegree u = 2 := by
    rw [hF_rf.outDegree_of_mem_roots_eq_ncard_neighborSet hu_mem, hu2]
  have hr_w₂ : 3 ≤ hF_rf.outDegree w₂ := by
    rw [hF_rf.outDegree_of_mem_roots_eq_ncard_neighborSet hw₂_mem]; omega
  have heven_I : Even (∑ v ∈ I, hF_rf.outDegree v) := hsum.symm ▸ heven
  have hex_part : ∃ D : V → Finset ℕ,
      (I : Set V).PairwiseDisjoint D ∧
      I.biUnion D = Finset.Icc 1 m ∧
      (∀ v ∉ I, D v = ∅) ∧
      (∀ v ∈ I, (D v).card = hF_rf.outDegree v ∧ (∑ a ∈ D v, a) % (m + 1) = 0) ∧
      ∑ a ∈ D u, a = m + 1 ∧
      2 * (m + 1) ≤ ∑ a ∈ D w₂, a := by
    rcases Nat.even_or_odd (hF_rf.outDegree w₂) with hw₂_ev | hw₂_od
    · obtain ⟨D, hpd, hbi, hempty, hD⟩ :=
        Nat.exists_even_zerosum_partition_finset I hF_rf.outDegree hr_ge2 heven_I
      rw [hsum] at hbi
      refine ⟨D, hpd, hbi, hempty, fun v hv ↦ ?_, ?_, ?_⟩
      · exact ⟨(hD v hv).1, by simpa only [hsum] using (hD v hv).2.1⟩
      · have h1 := (hD u huI).2.2.2.1 (hr_u ▸ Even.add_self 1)
        rw [hr_u, hsum] at h1
        simpa using h1
      · have h2 := (hD w₂ hw₂I).2.2.2.1 hw₂_ev
        rw [hsum] at h2
        obtain ⟨q, hq⟩ := hw₂_ev
        have hmul := Nat.mul_le_mul_right (m + 1) (show 2 ≤ hF_rf.outDegree w₂ / 2 by omega)
        omega
    · obtain ⟨D, hpd, hbi, hempty, hsum_w₂, _, hD⟩ :=
        Nat.exists_even_zerosum_partition_with_setC I hF_rf.outDegree hr_ge2 heven_I hw₂I hw₂_od
      rw [hsum] at hbi
      refine ⟨D, hpd, hbi, hempty, fun v hv ↦ ?_, ?_, ?_⟩
      · exact ⟨(hD v hv).1, by simpa only [hsum] using (hD v hv).2.1⟩
      · have h1 := (hD u huI).2.2.2.1 (hr_u ▸ Even.add_self 1)
        rw [hr_u, hsum] at h1
        simpa using h1
      · rw [hsum] at hsum_w₂
        have hmul := Nat.mul_le_mul_right (m + 1) (show 2 ≤ (hF_rf.outDegree w₂ + 1) / 2 by omega)
        omega
  obtain ⟨D, hpd, hbi, hempty, hD, hsum_u, hsum_w₂⟩ := hex_part
  obtain ⟨f, hf_bij, himg⟩ :=
    hF_rf.exists_bijectiveEdgeLabeling_of_partition D hpd hbi hempty (fun v hv ↦ (hD v hv).1)
  have hf_zs : hF_rf.IsZeroSumLabeling f := by
    rw [hF_rf.isZeroSumLabeling_iff, ite_eq_left heven]
    refine ⟨hf_bij, fun v hv ↦ ?_⟩
    rw [hF_rf.sum_outEdgeFinset_eq_sum_of_image_eq (himg v) hf_bij]
    exact (hD v ((Set.Finite.mem_toFinset _).mpr hv)).2
  have hw_u : F.inducedWeight f u = m + 1 := by
    rw [hF_rf.inducedWeight_of_mem_roots_eq_sum_outEdgeFinset hu_mem,
      hF_rf.sum_outEdgeFinset_eq_sum_of_image_eq (himg u) hf_bij, hsum_u]
  have hw_w₂ : 2 * (m + 1) ≤ F.inducedWeight f w₂ := by
    rw [hF_rf.inducedWeight_of_mem_roots_eq_sum_outEdgeFinset hw₂_mem,
      hF_rf.sum_outEdgeFinset_eq_sum_of_image_eq (himg w₂) hf_bij]
    exact hsum_w₂
  refine SimpleGraph.isAntimagic_iff.mpr ⟨f, SimpleGraph.isAntimagicLabeling_iff.mpr ⟨hf_bij, ?_⟩⟩
  intro x y hxy
  have hmod_nonroot : ∀ (z : V) (hz : z ∉ roots),
      F.inducedWeight f z % (m + 1) = f (hF_rf.parentEdge hz) := by
    intro z hz
    have h1 := hf_zs.inducedWeight_mod_eq_parentEdge hz
    rw [ite_eq_left heven] at h1
    have hle := hf_bij.le_ncard_edgeSet (hF_rf.parentEdge hz)
    exact h1.trans (Nat.mod_eq_of_lt (by omega))
  by_cases hx : x ∈ roots <;> by_cases hy : y ∈ roots
  · rw [hroots_eq] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> first | rfl | omega
  · have hmod := congrArg (· % (m + 1)) hxy
    rw [hmod_nonroot y hy] at hmod
    have h1 := hf_bij.one_le (hF_rf.parentEdge hy)
    have hle := hf_bij.le_ncard_edgeSet (hF_rf.parentEdge hy)
    rw [hroots_eq] at hx
    rcases hx with hxu | hxw₂
    · rw [hxu, hw_u, Nat.mod_self] at hmod; omega
    · have h0 : F.inducedWeight f w₂ % (m + 1) = 0 := by
        rw [hF_rf.inducedWeight_of_mem_roots_eq_sum_outEdgeFinset hw₂_mem,
          hF_rf.sum_outEdgeFinset_eq_sum_of_image_eq (himg w₂) hf_bij]
        exact (hD w₂ hw₂I).2
      rw [hxw₂, h0] at hmod; omega
  · have hmod := congrArg (· % (m + 1)) hxy
    rw [hmod_nonroot x hx] at hmod
    have h1 := hf_bij.one_le (hF_rf.parentEdge hx)
    have hle := hf_bij.le_ncard_edgeSet (hF_rf.parentEdge hx)
    rw [hroots_eq] at hy
    rcases hy with hyu | hyw₂
    · rw [hyu, hw_u, Nat.mod_self] at hmod; omega
    · have h0 : F.inducedWeight f w₂ % (m + 1) = 0 := by
        rw [hF_rf.inducedWeight_of_mem_roots_eq_sum_outEdgeFinset hw₂_mem,
          hF_rf.sum_outEdgeFinset_eq_sum_of_image_eq (himg w₂) hf_bij]
        exact (hD w₂ hw₂I).2
      rw [hyw₂, h0] at hmod; omega
  · have hmod := congrArg (· % (m + 1)) hxy
    rw [hmod_nonroot x hx, hmod_nonroot y hy] at hmod
    exact hF_rf.parentEdge_injective hx hy (hf_bij.injective hmod)

/-- **Sub-case 2.2.2** (`main.tex` lines 521–535): `s ≥ 3`, `m = |E(F)|` is even, and `F` has a
unique vertex `u` of degree `2` (and no isolated vertices or `K_2` components). -/
theorem subcase_2_2_2_even_deg2_three_plus_comp (hF : F.IsAcyclic)
    (hiso : ∀ v : V, (F.neighborSet v).ncard ≠ 0)
    (hK2 : ∀ c : F.ConnectedComponent, ¬ Nonempty (c.toSimpleGraph ≃g completeGraph (Fin 2)))
    (hs : 3 ≤ Nat.card F.ConnectedComponent)
    (heven : Even F.edgeSet.ncard)
    {u : V} (hu2 : (F.neighborSet u).ncard = 2)
    (hne2 : ∀ v : V, v ≠ u → (F.neighborSet v).ncard ≠ 2) :
    IsAntimagic F := by
  classical
  let c₁ := F.connectedComponentMk u
  have hex_leaf : ∀ c : F.ConnectedComponent, ∃ w : V, w ∈ c.supp ∧ F.IsLeaf w :=
    exists_isLeaf_in_component hF hiso hK2
  choose leafFn hleaf_supp hleaf_isLeaf using hex_leaf
  let rootFn : F.ConnectedComponent → V := fun c ↦ if c = c₁ then u else leafFn c
  have hroot_supp : ∀ c : F.ConnectedComponent, rootFn c ∈ c.supp := fun c ↦ by
    by_cases hc : c = c₁
    · subst hc; simp [rootFn, c₁]
    · simp [rootFn, hc, hleaf_supp c]
  let roots : Set V := Set.range rootFn
  have hF_rf : F.IsRootedForest roots := isRootedForest_range hF rootFn hroot_supp
  have hroots_ne : roots.Nonempty := ⟨u, ⟨c₁, by simp [rootFn]⟩⟩
  have hu_mem : u ∈ roots := ⟨c₁, by simp [rootFn]⟩
  have hother_leaf : ∀ r ∈ roots, r ≠ u → F.IsLeaf r := by
    rintro r ⟨c, rfl⟩ hne
    by_cases hc : c = c₁
    · subst hc; simp [rootFn] at hne
    · simp only [rootFn, hc, ↓reduceIte]
      exact hleaf_isLeaf c
  let T := hF_rf.identifyRoots
  let w := identifiedRoot hroots_ne
  let hT := hF_rf.isTree_identifyRoots hroots_ne
  let m := T.edgeSet.ncard
  have hm_eq : m = F.edgeSet.ncard := hF_rf.ncard_edgeSet_identifyRoots
  have heven_T : Even m := hm_eq ▸ heven
  have hw_deg : (T.neighborSet w).ncard = Nat.card F.ConnectedComponent + 1 := by
    rw [hF_rf.ncard_neighborSet_identifiedRoot_eq_sum hroots_ne]
    let Rfin := (Set.toFinite roots).toFinset
    have huR : u ∈ Rfin := (Set.Finite.mem_toFinset _).mpr hu_mem
    have hsplit := Finset.add_sum_erase Rfin (fun r ↦ (F.neighborSet r).ncard) huR
    have herase : ∑ r ∈ Rfin.erase u, (F.neighborSet r).ncard = (Rfin.erase u).card := by
      have h1 : ∀ r ∈ Rfin.erase u, (F.neighborSet r).ncard = 1 := fun r hr ↦ by
        obtain ⟨hne, hrR⟩ := Finset.mem_erase.mp hr
        exact ncard_neighborSet_eq_one_of_isLeaf
          (hother_leaf r ((Set.Finite.mem_toFinset _).mp hrR) hne)
      rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
    have hcard_R : Rfin.card = Nat.card F.ConnectedComponent := card_range_rootFn rootFn hroot_supp
    have herase_card : (Rfin.erase u).card + 1 = Rfin.card := Finset.card_erase_add_one huR
    dsimp only [T, w, Rfin] at *
    omega
  let I := (Set.toFinite {x : IdentifyRootsVertex roots | 1 ≤ hT.outDegree w x}).toFinset
  have hsum : ∑ x ∈ I, hT.outDegree w x = m := hT.sum_outDegree_eq_ncard_edgeSet w
  have hr_ge2 : ∀ x ∈ I, 2 ≤ hT.outDegree w x := fun x hx ↦ by
    have hx1 : 1 ≤ hT.outDegree w x := (Set.Finite.mem_toFinset _).mp hx
    by_cases hxw : x = w
    · subst hxw
      rw [hT.outDegree_root_eq_ncard_neighborSet]
      dsimp only [T, w] at *
      omega
    · obtain ⟨v, rfl⟩ := identifyRootsMk_surjective roots x
      have hv : v ∉ roots := mt (identifyRootsMk_eq_identifiedRoot_iff hroots_ne).mpr hxw
      have hvu : v ≠ u := fun h ↦ hv (h ▸ hu_mem)
      have hdeg_v := hF_rf.ncard_neighborSet_identifyRoots_of_notMem_roots hv
      have hout_v := hT.outDegree_add_one_eq_ncard_neighborSet hxw
      rw [hdeg_v] at hout_v
      have hne2_v := hne2 v hvu
      omega
  have hwI : w ∈ I := (Set.Finite.mem_toFinset _).mpr (by
    rw [Set.mem_ofPred_eq, hT.outDegree_root_eq_ncard_neighborSet]
    dsimp only [T, w] at *
    omega)
  have hw_out_ge4 : 4 ≤ hT.outDegree w w := by
    rw [hT.outDegree_root_eq_ncard_neighborSet]
    dsimp only [T, w] at *
    omega
  obtain ⟨D, hpd, hbi, hempty, hD⟩ :=
    Nat.exists_even_zerosum_partition_finset I (hT.outDegree w) hr_ge2 (hsum.symm ▸ heven_T)
  obtain ⟨B, hB_sub, hB_card, hB_sum⟩ := (hD w hwI).2.2.2.2 (by omega : hT.outDegree w w ≠ 3)
  rw [hsum] at hbi hB_sum
  let E₀ : Finset T.edgeSet := (hF_rf.outEdgeFinset u).map hF_rf.identifyRootsEdgeEquiv.toEmbedding
  have hE₀_sub : E₀ ⊆ hT.outEdgeFinset w w :=
    hF_rf.map_outEdgeFinset_subset_identifiedRoot hroots_ne hu_mem
  have hE₀_card : E₀.card = 2 := by
    rw [Finset.card_map, hF_rf.card_outEdgeFinset_eq_outDegree,
      hF_rf.outDegree_of_mem_roots_eq_ncard_neighborSet hu_mem, hu2]
  obtain ⟨f, hf_bij, himg, hpin⟩ :=
    hT.exists_bijectiveEdgeLabeling_of_partition_pin_subset w D hpd hbi hempty
      (fun x hx ↦ (hD x hx).1) hE₀_sub hB_sub (hE₀_card.trans hB_card.symm)
  have hf_zs : hT.IsZeroSumLabeling w f := by
    rw [hT.isZeroSumLabeling_iff, ite_eq_left heven_T]
    refine ⟨hf_bij, fun x hx ↦ ?_⟩
    rw [hT.sum_outEdgeFinset_eq_sum_of_image_eq (himg x) hf_bij]
    simpa only [hsum] using (hD x ((Set.Finite.mem_toFinset _).mpr hx)).2.1
  let g := hF_rf.pullbackIdentifyRoots f
  have hg_bij : F.IsBijectiveEdgeLabeling g :=
    (hF_rf.isBijectiveEdgeLabeling_pullbackIdentifyRoots_iff f).mpr hf_bij
  have hw_u : F.inducedWeight g u = m + 1 := by
    rw [hF_rf.inducedWeight_pullbackIdentifyRoots_of_mem_roots f hu_mem]
    have hsum_map :
        ∑ e ∈ E₀, f e = ∑ e ∈ hF_rf.outEdgeFinset u, f (hF_rf.identifyRootsEdgeEquiv e) :=
      Finset.sum_map _ _ _
    have hsum_img : ∑ a ∈ E₀.image f, a = ∑ e ∈ E₀, f e :=
      Finset.sum_image (fun _ _ _ _ h ↦ hf_bij.injective h)
    rw [← hsum_map, ← hsum_img, hpin, hB_sum]
  have hmod_nonroot : ∀ (v : V) (hv : v ∉ roots),
      F.inducedWeight g v % (m + 1) =
        f (hT.parentEdge w (identifyRootsMk_ne_identifiedRoot_of_notMem hroots_ne hv)) := by
    intro v hv
    rw [hF_rf.inducedWeight_pullbackIdentifyRoots_of_notMem_roots f hv]
    have hqv := identifyRootsMk_ne_identifiedRoot_of_notMem hroots_ne hv
    have h1 := hf_zs.inducedWeight_mod_eq_parentEdge hqv
    rw [ite_eq_left heven_T] at h1
    have hle := hf_bij.le_ncard_edgeSet (hT.parentEdge w hqv)
    exact h1.trans (Nat.mod_eq_of_lt (by omega))
  have hleaf_step : ∀ r ∈ roots, r ≠ u → ∃ v : V, v ∉ roots ∧ F.Adj r v ∧
      F.inducedWeight g r % (m + 1) = F.inducedWeight g v % (m + 1) ∧
      F.inducedWeight g r < F.inducedWeight g v := by
    intro r hr hru
    have hrl := hother_leaf r hr hru
    obtain ⟨v, hadj, _⟩ := hother_leaf r hr hru
    have hv : v ∉ roots := fun hvr ↦ hF_rf.not_adj_of_mem_roots hr hvr hadj
    have hqv := identifyRootsMk_ne_identifiedRoot_of_notMem hroots_ne hv
    have hw_r : F.inducedWeight g r = f (hT.parentEdge w hqv) :=
      hF_rf.inducedWeight_pullbackIdentifyRoots_of_isLeaf_mem_roots_eq_parentEdge
        hroots_ne f hr hrl hadj
    have hw_v : F.inducedWeight g v =
        f (hT.parentEdge w hqv) + ∑ e ∈ hT.outEdgeFinset w (identifyRootsMk roots v), f e := by
      rw [hF_rf.inducedWeight_pullbackIdentifyRoots_of_notMem_roots f hv,
        hT.inducedWeight_ne_root_eq_parentEdge_add_sum_outEdgeFinset hqv f]
    have hsum_mod : (∑ e ∈ hT.outEdgeFinset w (identifyRootsMk roots v), f e) % (m + 1) = 0 := by
      have h0 := (hT.isZeroSumLabeling_iff_forall.mp hf_zs).2 (identifyRootsMk roots v)
      rwa [ite_eq_left heven_T] at h0
    have hdeg_v := hF_rf.ncard_neighborSet_identifyRoots_of_notMem_roots hv
    have hout_v := hT.outDegree_add_one_eq_ncard_neighborSet hqv
    rw [hdeg_v] at hout_v
    have hv_ge2 := two_le_ncard_neighborSet_of_adj_isLeaf hK2 hrl hadj
    rw [← hout_v] at hv_ge2
    have hcard_pos : 0 < (hT.outEdgeFinset w (identifyRootsMk roots v)).card := by
      rw [hT.card_outEdgeFinset_eq_outDegree]
      dsimp only [w, hT]
      omega
    obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp hcard_pos
    have hsum_pos : 0 < ∑ e ∈ hT.outEdgeFinset w (identifyRootsMk roots v), f e :=
      lt_of_lt_of_le (hf_bij.pos e₀) (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) he₀)
    have hsum_ge : m + 1 ≤ ∑ e ∈ hT.outEdgeFinset w (identifyRootsMk roots v), f e :=
      Nat.le_of_dvd hsum_pos (Nat.dvd_of_mod_eq_zero hsum_mod)
    refine ⟨v, hv, hadj, ?_, by omega⟩
    rw [hw_r, hw_v, Nat.add_mod, hsum_mod, add_zero, Nat.mod_mod]
  refine SimpleGraph.isAntimagic_iff.mpr ⟨g, SimpleGraph.isAntimagicLabeling_iff.mpr ⟨hg_bij, ?_⟩⟩
  intro x y hxy
  by_cases hxu : x = u <;> by_cases hyu : y = u
  · exact hxu.trans hyu.symm
  · subst hxu
    have hmod := congrArg (· % (m + 1)) hxy
    rw [hw_u, Nat.mod_self] at hmod
    by_cases hy : y ∈ roots
    · obtain ⟨vy, hvy_not, _, hvy_mod, _⟩ := hleaf_step y hy hyu
      rw [hvy_mod, hmod_nonroot vy hvy_not] at hmod
      have h1 := hf_bij.one_le
        (hT.parentEdge w (identifyRootsMk_ne_identifiedRoot_of_notMem hroots_ne hvy_not))
      omega
    · rw [hmod_nonroot y hy] at hmod
      have h1 := hf_bij.one_le
        (hT.parentEdge w (identifyRootsMk_ne_identifiedRoot_of_notMem hroots_ne hy))
      omega
  · subst hyu
    have hmod := congrArg (· % (m + 1)) hxy
    rw [hw_u, Nat.mod_self] at hmod
    by_cases hx : x ∈ roots
    · obtain ⟨vx, hvx_not, _, hvx_mod, _⟩ := hleaf_step x hx hxu
      rw [hvx_mod, hmod_nonroot vx hvx_not] at hmod
      have h1 := hf_bij.one_le
        (hT.parentEdge w (identifyRootsMk_ne_identifiedRoot_of_notMem hroots_ne hvx_not))
      omega
    · rw [hmod_nonroot x hx] at hmod
      have h1 := hf_bij.one_le
        (hT.parentEdge w (identifyRootsMk_ne_identifiedRoot_of_notMem hroots_ne hx))
      omega
  · by_cases hx : x ∈ roots <;> by_cases hy : y ∈ roots
    · obtain ⟨vx, hvx_not, hrx_adj, hvx_mod, _⟩ := hleaf_step x hx hxu
      obtain ⟨vy, hvy_not, hry_adj, hvy_mod, _⟩ := hleaf_step y hy hyu
      have hmod := hvx_mod.symm.trans ((congrArg (· % (m + 1)) hxy).trans hvy_mod)
      rw [hmod_nonroot vx hvx_not, hmod_nonroot vy hvy_not] at hmod
      have hv_eq : vx = vy :=
        (identifyRootsMk_eq_iff_of_notMem_roots hvx_not).mp
          (hT.parentEdge_injective w _ _ (hf_bij.injective hmod))
      subst hv_eq
      have hreach : F.Reachable x y := hrx_adj.reachable.trans hry_adj.symm.reachable
      exact (hF_rf.2 (F.connectedComponentMk x)).unique ⟨hx, rfl⟩
        ⟨hy, ConnectedComponent.sound hreach.symm⟩
    · obtain ⟨vx, hvx_not, _, hvx_mod, hvx_lt⟩ := hleaf_step x hx hxu
      have hmod := hvx_mod.symm.trans (congrArg (· % (m + 1)) hxy)
      rw [hmod_nonroot vx hvx_not, hmod_nonroot y hy] at hmod
      have hv_eq : vx = y :=
        (identifyRootsMk_eq_iff_of_notMem_roots hvx_not).mp
          (hT.parentEdge_injective w _ _ (hf_bij.injective hmod))
      subst hv_eq
      omega
    · obtain ⟨vy, hvy_not, _, hvy_mod, hvy_lt⟩ := hleaf_step y hy hyu
      have hmod := (congrArg (· % (m + 1)) hxy).trans hvy_mod
      rw [hmod_nonroot x hx, hmod_nonroot vy hvy_not] at hmod
      have hv_eq : x = vy :=
        (identifyRootsMk_eq_iff_of_notMem_roots hx).mp
          (hT.parentEdge_injective w _ _ (hf_bij.injective hmod))
      subst hv_eq
      omega
    · have hmod := congrArg (· % (m + 1)) hxy
      rw [hmod_nonroot x hx, hmod_nonroot y hy] at hmod
      exact (identifyRootsMk_eq_iff_of_notMem_roots hx).mp
        (hT.parentEdge_injective w _ _ (hf_bij.injective hmod))

end Case2Even

end Papers.arxiv_2307_16836
