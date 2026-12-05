module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriëlle Zwaneveld, "Recognizing Trees
   From Incomplete Decks", arXiv:2311.16665, https://arxiv.org/abs/2311.16665, DOI:
   https://doi.org/10.1002/jgt.23274. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_16665.TreeGapAnalysis

import Mathlib.Data.Finset.Card
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Recognizing Trees from `n / 2 + 2` Cards (`arXiv:2311.16665`, Theorem 1)

This module formalizes the completion of Theorem 1 from Section 3.1.2
of Gabriëlle Zwaneveld, *"Recognizing Trees From Incomplete Decks"*, `arXiv:2311.16665` (*Journal
of Graph Theory*, 2025), under standard Lean axioms, building on `TreeGapAnalysis.lean`: for all
`n ≥ 5000`, whether an `n`-vertex graph is a tree is recognizable from any `⌊n / 2⌋ + 2` of its
cards. It also records the exact threshold arithmetic for the Remark following Theorem 1
(`main.tex:355-357`).

## Main declarations

* `Papers.arxiv_2311_16665.not_hasCommonCards_isTree_isUnicyclic_of_ge`: no tree `T` and
  unicyclic graph `G` share `k ≥ max (n / 2 + 2) 2502` common cards.
* `Papers.arxiv_2311_16665.not_hasCommonCards_isTree_not_isTree_of_ge`: no tree `T` and
  non-tree `G` share `k ≥ max (n / 2 + 2) 2502` common cards.
* `Papers.arxiv_2311_16665.not_hasCommonCards_isTree_not_isTree`: `n ≥ 5000` and `k ≥ n / 2 + 2`
  preclude `T.HasCommonCards G k` for a tree `T` and non-tree `G`.
* `Papers.arxiv_2311_16665.isTree_isRecognizableFromCards`: for `n ≥ 5000`, `SimpleGraph.IsTree`
  is recognizable from any `n / 2 + 2` cards.
* `Papers.arxiv_2311_16665.remark_tree_sqrt_threshold_counterexample`,
  `Papers.arxiv_2311_16665.remark_tree_sqrt_threshold_sharp`: arithmetic analysis of the
  `k = √n / 80` threshold claimed in the Remark at `main.tex:355-357`.

## Source correspondence (`main.tex`)

* Lines 135–137 & 319–353: `not_hasCommonCards_isTree_isUnicyclic_of_ge`,
  `not_hasCommonCards_isTree_not_isTree_of_ge`, `not_hasCommonCards_isTree_not_isTree`,
  `isTree_isRecognizableFromCards`.
* Lines 355–357 (Remark): `remark_tree_sqrt_threshold_counterexample`,
  `remark_tree_sqrt_threshold_sharp`.

## Formalization notes

See `Papers/arxiv_2311_16665/README.md` (`## Formalization Notes`) regarding the Remark
(`main.tex:355-357`) claiming `n > 70000` suffices when `k = √n / 80` (counterexample `n = 78400`;
sharp integer threshold `n ≥ 23801805`, formalized in `remark_tree_sqrt_threshold_counterexample`
and `remark_tree_sqrt_threshold_sharp`).
-/

public section

namespace Papers.arxiv_2311_16665

open SimpleGraph

/-! ### 4. Step 3B: Pulling Back `S(w') ⊆ THeavy` and Outer Depth Comparison -/

private lemma untouched_comp_subset_M_set {V W : Type*} [Fintype W]
    {T : SimpleGraph V} {G : SimpleGraph W} [DecidableRel G.Adj]
    (hT : T.IsTree) (hG : G.IsUnicyclic) {v' : V} {w' : W} (hw' : w' ∈ cycleSet G)
    (e : T.deleteVertex v' ≃g G.deleteVertex w') {M_set : Set V}
    (hM_def : M_set = {x : V | ∃ hx : x ≠ v', e ⟨x, hx⟩ ∈ (cycRootNeComp hG hw').supp})
    {x : V} (hx : x ∈ M_set) (d : (T.deleteVertex x).ConnectedComponent)
    (hv' : v' ∉ Subtype.val '' d.supp) :
    Subtype.val '' d.supp ⊆ M_set := by
  subst hM_def
  obtain ⟨hx_ne, hx_supp⟩ := hx
  rintro y ⟨z, hz, rfl⟩
  have hzv' : z.1 ≠ v' := fun h ↦ hv' ⟨z, hz, h⟩
  obtain ⟨p, hp, _⟩ := hT.existsUnique_path x z.1
  have hv'_not_p : v' ∉ p.support := fun hm ↦ by
    by_cases hvx : v' = x
    · exact hx_ne hvx.symm
    · obtain ⟨hne, hmem⟩ := mem_supp_of_isPath_end_mem_supp hz hp hm hvx
      exact hv' ⟨⟨v', hne⟩, hmem, rfl⟩
  have hreach : (G.deleteVertex w').Reachable (e ⟨x, hx_ne⟩) (e ⟨z.1, hzv'⟩) :=
    ⟨(liftWalkDeleteVertex p hx_ne hzv' hv'_not_p).map e.toHom⟩
  rw [ConnectedComponent.mem_supp_iff] at hx_supp
  exact ⟨hzv', (ConnectedComponent.mem_supp_iff _ _).mpr
    ((ConnectedComponent.eq.mpr hreach).symm.trans hx_supp)⟩

private noncomputable def subtreeIsoMG {V W : Type*} {T : SimpleGraph V} {G : SimpleGraph W}
    {v' : V} {w' : W} (e : T.deleteVertex v' ≃g G.deleteVertex w')
    (C : (G.deleteVertex w').ConnectedComponent) :
    T.induce {x : V | ∃ hx : x ≠ v', e ⟨x, hx⟩ ∈ C.supp} ≃g
      (G.deleteVertex w').induce C.supp where
  toFun x := ⟨e ⟨x.1, x.2.choose⟩, x.2.choose_spec⟩
  invFun y := ⟨(e.symm y.1).1, ⟨(e.symm y.1).2, by
    have h : (⟨(e.symm y.1).1, (e.symm y.1).2⟩ : {u : V // u ≠ v'}) = e.symm y.1 :=
      Subtype.ext rfl
    rw [h, e.apply_symm_apply]; exact y.2⟩⟩
  left_inv x := Subtype.ext
    (congrArg (Subtype.val : {u : V // u ≠ v'} → V) (e.symm_apply_apply ⟨x.1, x.2.choose⟩))
  right_inv y := Subtype.ext (e.toEquiv.eq_symm_apply.mp (Subtype.ext rfl))
  map_rel_iff' {a b} := by
    change (G.deleteVertex w').Adj (e ⟨a.1, _⟩) (e ⟨b.1, _⟩) ↔ T.Adj a.1 b.1
    rw [e.map_adj_iff]; rfl

private lemma subtree_comp_push {V : Type*} [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {M_set : Set V} (hM_conn : (T.induce M_set).Connected) {x : V} (hx : x ∈ M_set)
    (c : ((T.induce M_set).deleteVertex ⟨x, hx⟩).ConnectedComponent) :
    ∃ d : (T.deleteVertex x).ConnectedComponent,
      (∀ u ∈ c.supp, ∃ hu : u.1.1 ≠ x, ⟨u.1.1, hu⟩ ∈ d.supp) ∧
      (IsLongComp (T.induce M_set) ⟨x, hx⟩ c → IsLongComp T x d) ∧
      (∀ c' : ((T.induce M_set).deleteVertex ⟨x, hx⟩).ConnectedComponent,
        ∀ u ∈ c'.supp, ∀ hu : u.1.1 ≠ x, ⟨u.1.1, hu⟩ ∈ d.supp → c' = c) := by
  classical
  obtain ⟨y₀, hy₀⟩ := c.nonempty_supp
  have hy₀_ne : y₀.1.1 ≠ x := fun h ↦ y₀.2 (Subtype.ext h)
  let d := (T.deleteVertex x).connectedComponentMk ⟨y₀.1.1, hy₀_ne⟩
  have hmem : ∀ u ∈ c.supp, ∃ hu : u.1.1 ≠ x, ⟨u.1.1, hu⟩ ∈ d.supp := fun u hu ↦ by
    have hu_ne : u.1.1 ≠ x := fun h ↦ u.2 (Subtype.ext h)
    rw [ConnectedComponent.mem_supp_iff] at hu hy₀
    have hreach_M := ConnectedComponent.eq.mp (hu.trans hy₀.symm)
    have hu' : (⟨⟨u.1.1, u.1.2⟩, fun h ↦ hu_ne (congrArg Subtype.val h)⟩ :
        {v : M_set // v ≠ ⟨x, hx⟩}) = u := Subtype.ext (Subtype.ext rfl)
    have hy₀' : (⟨⟨y₀.1.1, y₀.1.2⟩, fun h ↦ hy₀_ne (congrArg Subtype.val h)⟩ :
        {v : M_set // v ≠ ⟨x, hx⟩}) = y₀ := Subtype.ext (Subtype.ext rfl)
    rw [← hu', ← hy₀'] at hreach_M
    exact ⟨hu_ne, (ConnectedComponent.mem_supp_iff d _).mpr (ConnectedComponent.eq.mpr
      ((reachable_induce_deleteVertex_iff hT hM_conn hx u.1.2 y₀.1.2 hu_ne hy₀_ne).mp
        hreach_M))⟩
  refine ⟨d, hmem, fun hclong ↦ ?_, fun c' u hu hu_ne hud ↦ ?_⟩
  · let emb : c.toSimpleGraph ↪g d.toSimpleGraph :=
      { toFun := fun v ↦ ⟨⟨v.1.1.1, (hmem v.1 v.2).choose⟩, (hmem v.1 v.2).choose_spec⟩
        inj' := fun _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.ext
          (congrArg (fun w : d.supp ↦ w.1.1) h)))
        map_rel_iff' := fun {a b} ↦ by
          rw [ConnectedComponent.toSimpleGraph_adj, ConnectedComponent.toSimpleGraph_adj]; rfl }
    exact isLongComp_iff.mpr ((isLongComp_iff.mp hclong).trans (maxPathVerts_le_of_embedding emb))
  · rw [ConnectedComponent.mem_supp_iff] at hu hy₀ hud
    have hreach := (reachable_induce_deleteVertex_iff hT hM_conn hx u.1.2 y₀.1.2 hu_ne hy₀_ne).mpr
      (ConnectedComponent.eq.mp hud)
    have hu' : (⟨⟨u.1.1, u.1.2⟩, fun h ↦ hu_ne (congrArg Subtype.val h)⟩ :
        {v : M_set // v ≠ ⟨x, hx⟩}) = u := Subtype.ext (Subtype.ext rfl)
    have hy₀' : (⟨⟨y₀.1.1, y₀.1.2⟩, fun h ↦ hy₀_ne (congrArg Subtype.val h)⟩ :
        {v : M_set // v ≠ ⟨x, hx⟩}) = y₀ := Subtype.ext (Subtype.ext rfl)
    rw [hu', hy₀'] at hreach
    exact hu.symm.trans ((ConnectedComponent.eq.mpr hreach).trans hy₀)

private lemma hasTwoLongComps_of_subtree {V W : Type*} [Fintype V] [Fintype W]
    {T : SimpleGraph V} {G : SimpleGraph W} [DecidableRel G.Adj]
    (hT : T.IsTree) (hG : G.IsUnicyclic) {k : ℕ} (hk : Fintype.card V / 2 + 2 ≤ k)
    (hcomm : T.HasCommonCards G k) {v₀ : V} {w₀ : W}
    (hbnr0 : branchNonRoot G w₀ = ∅) (u₀ : {x : V // x ≠ v₀})
    (hu₀_adj : T.Adj v₀ u₀.1) (huniq : ∀ z : V, T.Adj v₀ z → z = u₀.1)
    (e₀ : T.deleteVertex v₀ ≃g G.deleteVertex w₀)
    (cycIso0 : cycleGraph (cycleLen G) ≃g G.induce (cycleSet G))
    (h0 : (cycIso0 ⟨0, cycleLen_pos hG⟩).1 = w₀)
    {M_set : Set V} (hM_conn : (T.induce M_set).Connected)
    {x : V} (hx : x ∈ M_set) (hx_two : HasTwoLongComps (T.induce M_set) ⟨x, hx⟩) :
    HasTwoLongComps T x ∧
    shortCompVerts (T.induce M_set) ⟨x, hx⟩ ≤ shortCompVerts T x := by
  classical
  obtain ⟨c₁, c₂, hc₁₂, hc₁, hc₂⟩ := hasTwoLongComps_iff.mp hx_two
  obtain ⟨d₁, _, hd₁_long, hd₁_uniq⟩ := subtree_comp_push hT hM_conn hx c₁
  obtain ⟨d₂, hd₂_mem, hd₂_long, hd₂_uniq⟩ := subtree_comp_push hT hM_conn hx c₂
  have hd₁₂ : d₁ ≠ d₂ := fun heq ↦ by
    obtain ⟨y₂, hy₂⟩ := c₂.nonempty_supp
    obtain ⟨hy₂_ne, hy₂_d₂⟩ := hd₂_mem y₂ hy₂
    exact hc₁₂ (hd₁_uniq c₂ y₂ hy₂ hy₂_ne (heq ▸ hy₂_d₂)).symm
  have hT_two : HasTwoLongComps T x :=
    hasTwoLongComps_iff.mpr ⟨d₁, d₂, hd₁₂, hd₁_long hc₁, hd₂_long hc₂⟩
  refine ⟨hT_two, ?_⟩
  obtain ⟨_, _, _, _, _, _, cL, cR, _, _, _, _, hcomp_cases⟩ := isHeavySpine_tree_sides
    hT hG hk hcomm hbnr0 u₀ hu₀_adj huniq e₀ cycIso0 h0 (K := 0)
    (isHeavySpine_iff.mpr ⟨hT_two, Nat.zero_le _⟩)
  have hlong_eq : ∀ d : (T.deleteVertex x).ConnectedComponent,
      IsLongComp T x d → d = d₁ ∨ d = d₂ := fun d hd_long ↦ by
    have h1 := hd₁_long hc₁; have h2 := hd₂_long hc₂
    rcases hcomp_cases d with rfl | rfl | ⟨_, hnl⟩ <;>
      rcases hcomp_cases d₁ with h1c | h1c | ⟨_, hnl1⟩ <;>
      rcases hcomp_cases d₂ with h2c | h2c | ⟨_, hnl2⟩ <;>
      first | exact Or.inl h1c.symm | exact Or.inr h2c.symm |
        exact absurd (h1c.trans h2c.symm) hd₁₂ | exact absurd h1 hnl1 |
        exact absurd h2 hnl2 | exact absurd hd_long hnl
  rw [shortCompVerts_def, shortCompVerts_def]
  let S_M : Set {u : M_set // u ≠ ⟨x, hx⟩} :=
    {u | ¬ IsLongComp (T.induce M_set) ⟨x, hx⟩
      (((T.induce M_set).deleteVertex ⟨x, hx⟩).connectedComponentMk u)}
  let S_T : Set {w : V // w ≠ x} :=
    {w | ¬ IsLongComp T x ((T.deleteVertex x).connectedComponentMk w)}
  let f : {u : M_set // u ≠ ⟨x, hx⟩} → {w : V // w ≠ x} :=
    fun u ↦ ⟨u.1.1, fun h ↦ u.2 (Subtype.ext h)⟩
  have hf_inj : Function.Injective f := fun _ _ h ↦
    Subtype.ext (Subtype.ext (congrArg (fun z : {w : V // w ≠ x} ↦ z.1) h))
  have hsub : f '' S_M ⊆ S_T := by
    rintro w ⟨u, hu, rfl⟩ hlong
    change ¬ IsLongComp (T.induce M_set) ⟨x, hx⟩
      (((T.induce M_set).deleteVertex ⟨x, hx⟩).connectedComponentMk u) at hu
    change IsLongComp T x ((T.deleteVertex x).connectedComponentMk (f u)) at hlong
    have hu_ne : u.1.1 ≠ x := fun h ↦ u.2 (Subtype.ext h)
    let cu := ((T.induce M_set).deleteVertex ⟨x, hx⟩).connectedComponentMk u
    have hu_cu : u ∈ cu.supp := (ConnectedComponent.mem_supp_iff cu u).mpr rfl
    rcases hlong_eq _ hlong with heq1 | heq2
    · have hmem : ⟨u.1.1, hu_ne⟩ ∈ d₁.supp := by rw [← heq1, ConnectedComponent.mem_supp_iff]
      exact hu (by
        change IsLongComp (T.induce M_set) ⟨x, hx⟩ cu
        rw [hd₁_uniq cu u hu_cu hu_ne hmem]; exact hc₁)
    · have hmem : ⟨u.1.1, hu_ne⟩ ∈ d₂.supp := by rw [← heq2, ConnectedComponent.mem_supp_iff]
      exact hu (by
        change IsLongComp (T.induce M_set) ⟨x, hx⟩ cu
        rw [hd₂_uniq cu u hu_cu hu_ne hmem]; exact hc₂)
  change S_M.ncard ≤ S_T.ncard
  rw [← Set.ncard_image_of_injective S_M hf_inj]
  exact Set.ncard_le_ncard hsub (Set.toFinite _)

private lemma not_sw_side_contra {V W : Type*} [Finite V] [Fintype W]
    {T : SimpleGraph V} {G : SimpleGraph W} [DecidableRel G.Adj]
    (hT : T.IsTree) {hG : G.IsUnicyclic} {K : ℕ} {v' : V} {w' : W} (hw' : w' ∈ cycleSet G)
    (e : T.deleteVertex v' ≃g G.deleteVertex w')
    {M_set : Set V}
    (hM_def : M_set = {x : V | ∃ hx : x ≠ v', e ⟨x, hx⟩ ∈ (cycRootNeComp hG hw').supp})
    (hM_conn : (T.induce M_set).Connected)
    (hM_short_le : ∀ x : M_set, HasTwoLongComps (T.induce M_set) x →
      shortCompVerts (T.induce M_set) x ≤ K)
    {z₁ z₂ : V} (hz₁H : IsHeavySpine T K z₁)
    (hz₂M : z₂ ∈ M_set) (hz₂_intr : IsIntrinsicGreen (T.induce M_set) K ⟨z₂, hz₂M⟩)
    (d₁ d₁_other : (T.deleteVertex z₁).ConnectedComponent)
    (d₂_outer d₂_other : (T.deleteVertex z₂).ConnectedComponent)
    (hd₁_long : IsLongComp T z₁ d₁) (hd₁_other_long : IsLongComp T z₁ d₁_other)
    (hd₁_ne : d₁ ≠ d₁_other)
    (hd₂_all : ∀ d : (T.deleteVertex z₂).ConnectedComponent,
      d = d₂_outer ∨ d = d₂_other ∨ ¬ IsLongComp T z₂ d)
    (hv'_d₂ : v' ∈ Subtype.val '' d₂_outer.supp)
    (hseg : ∃ p : T.Walk z₁ z₂, ∀ u ∈ p.support, u ∉ Subtype.val '' d₂_outer.supp)
    (hdisj_non_other : ∀ d : (T.deleteVertex z₁).ConnectedComponent,
      d ≠ d₁_other → v' ∉ Subtype.val '' d.supp)
    (h_into : ∀ y : V, (∃ hy : y ≠ z₂, ⟨y, hy⟩ ∈ d₂_outer.supp) →
      ∃ hy₁ : y ≠ z₁, ⟨y, hy₁⟩ ∈ d₁_other.supp)
    (hz₁_not_d₂ : z₁ ∉ Subtype.val '' d₂_outer.supp) :
    ∃ hz₁M : z₁ ∈ M_set, IsIntrinsicGreen (T.induce M_set) K ⟨z₁, hz₁M⟩ := by
  classical
  have hz₁M : z₁ ∈ M_set := by
    obtain ⟨p, hp⟩ := hseg
    have hv'_not_p : v' ∉ p.support := fun hm ↦ hp v' hm hv'_d₂
    have hz₁_v' : z₁ ≠ v' := fun h ↦ hv'_not_p (h ▸ p.start_mem_support)
    have hz₂_v' : z₂ ≠ v' := fun h ↦ hv'_not_p (h ▸ p.end_mem_support)
    have hz₂_supp : e ⟨z₂, hz₂_v'⟩ ∈ (cycRootNeComp hG hw').supp := by
      have hz₂M' := hz₂M; rw [hM_def] at hz₂M'
      obtain ⟨_, hs⟩ := hz₂M'; exact hs
    have hreach : (G.deleteVertex w').Reachable (e ⟨z₂, hz₂_v'⟩) (e ⟨z₁, hz₁_v'⟩) :=
      ⟨(liftWalkDeleteVertex p.reverse hz₂_v' hz₁_v'
        (fun h ↦ hv'_not_p (by rwa [Walk.support_reverse, List.mem_reverse] at h))).map e.toHom⟩
    rw [ConnectedComponent.mem_supp_iff] at hz₂_supp
    rw [hM_def]
    exact ⟨hz₁_v', (ConnectedComponent.mem_supp_iff _ _).mpr
      ((ConnectedComponent.eq.mpr hreach).symm.trans hz₂_supp)⟩
  have hd₁_sub : Subtype.val '' d₁.supp ⊆ M_set :=
    untouched_comp_subset_M_set hT hG hw' e hM_def hz₁M d₁ (hdisj_non_other d₁ hd₁_ne)
  obtain ⟨c_d₁, hc_d₁_mem, hc_d₁_long, _⟩ :=
    exists_untouched_comp_of_subtree hT hM_conn hz₁M d₁ hd₁_sub
  have hc_d₁_long' : IsLongComp (T.induce M_set) ⟨z₁, hz₁M⟩ c_d₁ := hc_d₁_long.mpr hd₁_long
  obtain ⟨c₁, c₂, hc₁₂, hc₁, hc₂⟩ := hasTwoLongComps_iff.mp (isIntrinsicGreen_iff.mp hz₂_intr).1
  obtain ⟨e₁, he₁_mem, he₁_long, he₁_uniq⟩ := subtree_comp_push hT hM_conn hz₂M c₁
  obtain ⟨e₂, he₂_mem, he₂_long, _⟩ := subtree_comp_push hT hM_conn hz₂M c₂
  have he₁₂ : e₁ ≠ e₂ := fun heq ↦ by
    obtain ⟨y₂, hy₂⟩ := c₂.nonempty_supp
    obtain ⟨hy₂_ne, hy₂_e₂⟩ := he₂_mem y₂ hy₂
    exact hc₁₂ (he₁_uniq c₂ y₂ hy₂ hy₂_ne (heq ▸ hy₂_e₂)).symm
  have hex_outer : ∃ c_out : ((T.induce M_set).deleteVertex ⟨z₂, hz₂M⟩).ConnectedComponent,
      IsLongComp (T.induce M_set) ⟨z₂, hz₂M⟩ c_out ∧
      ∀ u ∈ c_out.supp, ∃ hu : u.1.1 ≠ z₂, ⟨u.1.1, hu⟩ ∈ d₂_outer.supp := by
    rcases hd₂_all e₁ with h1 | h1 | hnl1
    · exact ⟨c₁, hc₁, fun u hu ↦ h1 ▸ he₁_mem u hu⟩
    · rcases hd₂_all e₂ with h2 | h2 | hnl2
      · exact ⟨c₂, hc₂, fun u hu ↦ h2 ▸ he₂_mem u hu⟩
      · exact absurd (h1.trans h2.symm) he₁₂
      · exact absurd (he₂_long hc₂) hnl2
    · exact absurd (he₁_long hc₁) hnl1
  obtain ⟨c_out, hc_out_long, hc_out_mem⟩ := hex_outer
  obtain ⟨y₀, hy₀⟩ := c_out.nonempty_supp
  obtain ⟨hy₀_2, hy₀_d₂⟩ := hc_out_mem y₀ hy₀
  obtain ⟨hy₀_1, hy₀_d₁o⟩ := h_into y₀.1.1 ⟨hy₀_2, hy₀_d₂⟩
  let y₀' : {u : M_set // u ≠ ⟨z₁, hz₁M⟩} := ⟨y₀.1, fun h ↦ hy₀_1 (congrArg Subtype.val h)⟩
  let c_other := ((T.induce M_set).deleteVertex ⟨z₁, hz₁M⟩).connectedComponentMk y₀'
  have hc_other_mem : ∀ u ∈ c_out.supp, ∃ hu : u.1 ≠ ⟨z₁, hz₁M⟩, ⟨u.1, hu⟩ ∈ c_other.supp := by
    intro u hu
    have hu_z₁ : u.1 ≠ ⟨z₁, hz₁M⟩ := fun h ↦ by
      obtain ⟨hu₂, hu_d₂⟩ := hc_out_mem u hu
      exact hz₁_not_d₂ ⟨⟨u.1.1, hu₂⟩, hu_d₂, congrArg Subtype.val h⟩
    rw [ConnectedComponent.mem_supp_iff] at hu hy₀
    obtain ⟨q⟩ := ConnectedComponent.eq.mp (hu.trans hy₀.symm)
    let q_M := q.map (⟨Subtype.val, fun h ↦ h⟩ :
      (T.induce M_set).deleteVertex ⟨z₂, hz₂M⟩ →g T.induce M_set)
    have hz₁_not_q : (⟨z₁, hz₁M⟩ : M_set) ∉ q_M.support := fun hm ↦ by
      rw [Walk.support_map, List.mem_map] at hm
      rcases hm with ⟨w, hw, hw_eq⟩
      have hw_in : w ∈ c_out.supp := by
        rw [ConnectedComponent.mem_supp_iff]
        exact (ConnectedComponent.eq.mpr ⟨q.dropUntil w hw⟩).trans hy₀
      obtain ⟨hw₂, hw_d₂⟩ := hc_out_mem w hw_in
      exact hz₁_not_d₂ ⟨⟨w.1.1, hw₂⟩, hw_d₂, congrArg Subtype.val hw_eq⟩
    exact ⟨hu_z₁, (ConnectedComponent.mem_supp_iff _ _).mpr (ConnectedComponent.eq.mpr
      ⟨liftWalkDeleteVertex q_M hu_z₁ y₀'.2 hz₁_not_q⟩)⟩
  have hc_other_long : IsLongComp (T.induce M_set) ⟨z₁, hz₁M⟩ c_other := by
    let emb : c_out.toSimpleGraph ↪g c_other.toSimpleGraph :=
      { toFun := fun u ↦ ⟨⟨u.1.1, (hc_other_mem u.1 u.2).choose⟩,
          (hc_other_mem u.1 u.2).choose_spec⟩
        inj' := fun _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.ext
          (congrArg (fun v : c_other.supp ↦ v.1.1.1) h)))
        map_rel_iff' := fun {a b} ↦ by
          rw [ConnectedComponent.toSimpleGraph_adj, ConnectedComponent.toSimpleGraph_adj]; rfl }
    exact isLongComp_iff.mpr
      ((isLongComp_iff.mp hc_out_long).trans (maxPathVerts_le_of_embedding emb))
  have hc_ne : c_d₁ ≠ c_other := fun h ↦ by
    have hy₀'_in : y₀' ∈ c_d₁.supp := by rw [h, ConnectedComponent.mem_supp_iff]
    obtain ⟨hy₀_1', hy₀_d₁⟩ := (hc_d₁_mem y₀').mp hy₀'_in
    have hsame : (⟨y₀.1.1, hy₀_1'⟩ : {u : V // u ≠ z₁}) = ⟨y₀.1.1, hy₀_1⟩ := Subtype.ext rfl
    rw [hsame, ConnectedComponent.mem_supp_iff] at hy₀_d₁
    rw [ConnectedComponent.mem_supp_iff] at hy₀_d₁o
    exact hd₁_ne (hy₀_d₁.symm.trans hy₀_d₁o)
  have hM_two : HasTwoLongComps (T.induce M_set) ⟨z₁, hz₁M⟩ := by
    rw [hasTwoLongComps_iff]; exact ⟨c_d₁, c_other, hc_ne, hc_d₁_long', hc_other_long⟩
  have hM_short_ge : shortCompVerts T z₁ ≤ shortCompVerts (T.induce M_set) ⟨z₁, hz₁M⟩ := by
    rw [shortCompVerts_def, shortCompVerts_def]
    let S_T : Set {u : V // u ≠ z₁} :=
      {w | ¬ IsLongComp T z₁ ((T.deleteVertex z₁).connectedComponentMk w)}
    let S_M : Set {u : M_set // u ≠ ⟨z₁, hz₁M⟩} :=
      {u | ¬ IsLongComp (T.induce M_set) ⟨z₁, hz₁M⟩
        (((T.induce M_set).deleteVertex ⟨z₁, hz₁M⟩).connectedComponentMk u)}
    let proj : {u : M_set // u ≠ ⟨z₁, hz₁M⟩} → V := fun u ↦ u.1.1
    have hproj_inj : Function.Injective proj := fun _ _ h ↦ Subtype.ext (Subtype.ext h)
    have hsub : Subtype.val '' S_T ⊆ proj '' S_M := by
      rintro y ⟨w, hw, rfl⟩
      change ¬ IsLongComp T z₁ ((T.deleteVertex z₁).connectedComponentMk w) at hw
      let d := (T.deleteVertex z₁).connectedComponentMk w
      have hd_ne : d ≠ d₁_other := fun h ↦ hw (by rw [← h] at hd₁_other_long; exact hd₁_other_long)
      have hd_sub := untouched_comp_subset_M_set hT hG hw' e hM_def hz₁M d
        (hdisj_non_other d hd_ne)
      obtain ⟨c_w, hc_w_mem, hc_w_long, _⟩ :=
        exists_untouched_comp_of_subtree hT hM_conn hz₁M d hd_sub
      have hwM : w.1 ∈ M_set := hd_sub ⟨w, (ConnectedComponent.mem_supp_iff d w).mpr rfl, rfl⟩
      let u : {v : M_set // v ≠ ⟨z₁, hz₁M⟩} := ⟨⟨w.1, hwM⟩, fun h ↦ w.2 (congrArg Subtype.val h)⟩
      have hu_cw : u ∈ c_w.supp :=
        (hc_w_mem u).mpr ⟨w.2, (ConnectedComponent.mem_supp_iff d w).mpr rfl⟩
      rw [ConnectedComponent.mem_supp_iff] at hu_cw
      refine ⟨u, ?_, rfl⟩
      change ¬ IsLongComp (T.induce M_set) ⟨z₁, hz₁M⟩ _
      rw [hu_cw, hc_w_long]; exact hw
    change S_T.ncard ≤ S_M.ncard
    rw [← Set.ncard_image_of_injective S_T Subtype.val_injective,
      ← Set.ncard_image_of_injective S_M hproj_inj]
    exact Set.ncard_le_ncard hsub (Set.toFinite _)
  have hK_le_T := (isHeavySpine_iff.mp hz₁H).2
  have hM_le_K := hM_short_le ⟨z₁, hz₁M⟩ hM_two
  exact ⟨hz₁M, isIntrinsicGreen_iff.mpr ⟨hM_two, by omega⟩⟩

private lemma untouched_depth_bounds {V W : Type*} [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) {K s i : ℕ}
    {M_set : Set V} (hM_conn : (T.induce M_set).Connected)
    {M_G : SimpleGraph W} [Finite W] (e_M : T.induce M_set ≃g M_G)
    (hMG_outer : ∀ (y : W) (c : (M_G.deleteVertex y).ConnectedComponent),
      IsIntrinsicGreen M_G K y → IsLongComp M_G y c →
      (∀ z ∈ c.supp, ¬ IsIntrinsicGreen M_G K z.1) →
      (i - 1 ≤ compDepth M_G y c ∧ compDepth M_G y c ≤ i + 4) ∨
      (s - i ≤ compDepth M_G y c ∧ compDepth M_G y c ≤ s - i + 5))
    {z : V} (hzM : z ∈ M_set) (hz_intr : IsIntrinsicGreen (T.induce M_set) K ⟨z, hzM⟩)
    (d : (T.deleteVertex z).ConnectedComponent)
    (hd_long : IsLongComp T z d) (hd_sub : Subtype.val '' d.supp ⊆ M_set)
    (hd_no_gr : ∀ u ∈ d.supp,
      ¬ (∃ hu : u.1 ∈ M_set, IsIntrinsicGreen (T.induce M_set) K ⟨u.1, hu⟩)) :
    (i - 1 ≤ compDepth T z d ∧ compDepth T z d ≤ i + 4) ∨
    (s - i ≤ compDepth T z d ∧ compDepth T z d ≤ s - i + 5) := by
  obtain ⟨c_M, hc_mem, hc_long, hc_depth⟩ :=
    exists_untouched_comp_of_subtree hT hM_conn hzM d hd_sub
  let y := e_M ⟨z, hzM⟩
  let c_G := (e_M.deleteVertex ⟨z, hzM⟩).connectedComponentEquiv c_M
  have hy_gr : IsIntrinsicGreen M_G K y := (isIntrinsicGreen_congr e_M K ⟨z, hzM⟩).mpr hz_intr
  have hcG_long : IsLongComp M_G y c_G :=
    (isLongComp_congr e_M ⟨z, hzM⟩ c_M).mpr (hc_long.mpr hd_long)
  have hcG_no_gr : ∀ w ∈ c_G.supp, ¬ IsIntrinsicGreen M_G K w.1 := fun w hw hw_gr ↦ by
    let e_del := e_M.deleteVertex ⟨z, hzM⟩
    let u := e_del.symm w
    have hu_in : u ∈ c_M.supp := by
      rw [ConnectedComponent.mem_supp_iff] at hw ⊢
      refine e_del.connectedComponentEquiv.injective ?_
      change e_del.connectedComponentEquiv
          (((T.induce M_set).deleteVertex ⟨z, hzM⟩).connectedComponentMk u) =
        e_del.connectedComponentEquiv c_M
      have hmk : ((e_del u : {v : W // v ≠ y}) = w) := e_del.apply_symm_apply w
      rw [show (e_del.connectedComponentEquiv
          (((T.induce M_set).deleteVertex ⟨z, hzM⟩).connectedComponentMk u)) =
          (M_G.deleteVertex y).connectedComponentMk w by
        change (M_G.deleteVertex y).connectedComponentMk (e_del u) = _; rw [hmk]]
      exact hw
    obtain ⟨hu_ne, hu_d⟩ := (hc_mem u).mp hu_in
    have hu_val : e_M u.1 = w.1 := congrArg Subtype.val (e_del.apply_symm_apply w)
    have hu_gr : IsIntrinsicGreen (T.induce M_set) K u.1 := by
      rw [← isIntrinsicGreen_congr e_M K u.1, hu_val]; exact hw_gr
    exact hd_no_gr ⟨u.1.1, hu_ne⟩ hu_d ⟨u.1.2, hu_gr⟩
  have hres := hMG_outer y c_G hy_gr hcG_long hcG_no_gr
  rwa [compDepth_congr e_M ⟨z, hzM⟩ c_M, hc_depth] at hres

private lemma caseAB_for_common_card {V W : Type*} [Fintype V] [Fintype W]
    {T : SimpleGraph V} {G : SimpleGraph W} [DecidableRel G.Adj]
    (hT : T.IsTree) (hG : G.IsUnicyclic) {k : ℕ} (hk : Fintype.card V / 2 + 2 ≤ k)
    (hcomm : T.HasCommonCards G k) {K : ℕ}
    (hbr_le : ∀ w ∈ cycleSet G, (branchNonRoot G w).ncard ≤ K)
    (greenFinset : Finset W)
    (hgreen : ∀ w : W, w ∈ greenFinset ↔ w ∈ cycleSet G ∧ (branchNonRoot G w).ncard = K)
    {v₀ : V} {w₀ : W} (hbnr0 : branchNonRoot G w₀ = ∅) (u₀ : {x : V // x ≠ v₀})
    (hu₀_adj : T.Adj v₀ u₀.1) (huniq : ∀ z : V, T.Adj v₀ z → z = u₀.1)
    (e₀ : T.deleteVertex v₀ ≃g G.deleteVertex w₀)
    (cycIso0 : cycleGraph (cycleLen G) ≃g G.induce (cycleSet G))
    (h0 : (cycIso0 ⟨0, cycleLen_pos hG⟩).1 = w₀)
    (cycIso : cycleGraph (cycleLen G) ≃g G.induce (cycleSet G))
    (s : ℕ) (hs119 : 119 ≤ s) (hsL : s + 1 ≤ cycleLen G)
    (hg0 : (cycIso ⟨0, cycleLen_pos hG⟩).1 ∈ greenFinset)
    (hgs : (cycIso ⟨(s + 1) % cycleLen G, Nat.mod_lt _ (cycleLen_pos hG)⟩).1 ∈ greenFinset)
    (hgap : ∀ (t : ℕ), 1 ≤ t → (hts : t ≤ s) → (cycIso ⟨t, by omega⟩).1 ∉ greenFinset)
    {THeavyFin : Finset V}
    (hTH_iff : ∀ x : V, x ∈ THeavyFin ↔ IsHeavySpine T K x)
    (hTH_le : THeavyFin.card ≤ greenFinset.card + 1)
    {z_min z_max : V} (hz_minH : z_min ∈ THeavyFin) (hz_maxH : z_max ∈ THeavyFin)
    (hz_min_le : ∀ x ∈ THeavyFin,
      (leafTRoot hG u₀ e₀ cycIso0 z_min).1 ≤ (leafTRoot hG u₀ e₀ cycIso0 x).1)
    (hz_max_ge : ∀ x ∈ THeavyFin,
      (leafTRoot hG u₀ e₀ cycIso0 x).1 ≤ (leafTRoot hG u₀ e₀ cycIso0 z_max).1)
    {j_min : Fin (cycleLen G)} (hj_min1 : 1 ≤ j_min.1)
    (hz_min_blue : z_min = leafBlueVert hG e₀ cycIso0 h0 j_min hj_min1)
    (cL_min cR_min : (T.deleteVertex z_min).ConnectedComponent)
    (hcL_min_supp : ∀ z : {u : V // u ≠ z_min},
      z ∈ cL_min.supp ↔ z.1 ∈ leafLeftSet hG u₀ e₀ cycIso0 j_min)
    (hcR_min_supp : ∀ z : {u : V // u ≠ z_min},
      z ∈ cR_min.supp ↔ z.1 ∈ leafRightSet hG u₀ e₀ cycIso0 j_min)
    (hcL_min_long : IsLongComp T z_min cL_min) (hcR_min_long : IsLongComp T z_min cR_min)
    (hcomp_min : ∀ d : (T.deleteVertex z_min).ConnectedComponent, d = cL_min ∨ d = cR_min ∨
      (Subtype.val '' d.supp ⊆ leafBranchNonRoot hG u₀ e₀ cycIso0 h0 j_min hj_min1 ∧
        ¬ IsLongComp T z_min d))
    {j_max : Fin (cycleLen G)} (hj_max1 : 1 ≤ j_max.1)
    (hz_max_blue : z_max = leafBlueVert hG e₀ cycIso0 h0 j_max hj_max1)
    (cL_max cR_max : (T.deleteVertex z_max).ConnectedComponent)
    (hcL_max_supp : ∀ z : {u : V // u ≠ z_max},
      z ∈ cL_max.supp ↔ z.1 ∈ leafLeftSet hG u₀ e₀ cycIso0 j_max)
    (hcR_max_supp : ∀ z : {u : V // u ≠ z_max},
      z ∈ cR_max.supp ↔ z.1 ∈ leafRightSet hG u₀ e₀ cycIso0 j_max)
    (hcL_max_long : IsLongComp T z_max cL_max) (hcR_max_long : IsLongComp T z_max cR_max)
    (hcomp_max : ∀ d : (T.deleteVertex z_max).ConnectedComponent, d = cL_max ∨ d = cR_max ∨
      (Subtype.val '' d.supp ⊆ leafBranchNonRoot hG u₀ e₀ cycIso0 h0 j_max hj_max1 ∧
        ¬ IsLongComp T z_max d))
    (hgr_pos : 1 ≤ greenFinset.card)
    {i : ℕ} (hi30 : 30 ≤ i) (his : i + 29 ≤ s)
    {v' : V} (he : T.deleteVertex v' ≃g G.deleteVertex (cycIso ⟨i, by omega⟩).1) :
    let A_L := compDepth T z_min cL_min
    let A_R := compDepth T z_max cR_max
    (i - 1 ≤ A_L ∧ A_L ≤ i + 4) ∨ (i - 1 ≤ A_R ∧ A_R ≤ i + 4) ∨
    (s - i ≤ A_L ∧ A_L ≤ s - i + 5) ∨ (s - i ≤ A_R ∧ A_R ≤ s - i + 5) := by
  classical
  have hmin_j : leafTRoot hG u₀ e₀ cycIso0 z_min = j_min := by
    rw [hz_min_blue, leafTRoot_leafBlueVert]
  have hmax_j : leafTRoot hG u₀ e₀ cycIso0 z_max = j_max := by
    rw [hz_max_blue, leafTRoot_leafBlueVert]
  let w' := (cycIso ⟨i, by omega⟩).1
  have hw' : w' ∈ cycleSet G := (cycIso ⟨i, by omega⟩).2
  have hw'_not_gr : w' ∉ greenFinset := hgap i (by omega) (by omega)
  obtain ⟨hMG_tree, hintr_iff, hshort_le, hMG_outer⟩ :=
    mG_intrinsic_and_outer hT hG hk hcomm hbr_le greenFinset hgreen cycIso s hs119 hsL
      hg0 hgs hgap hi30 his he
  let C_w' := cycRootNeComp hG hw'
  let M_G := (G.deleteVertex w').induce C_w'.supp
  let M_set : Set V := {x : V | ∃ hx : x ≠ v', he ⟨x, hx⟩ ∈ C_w'.supp}
  let e_M := subtreeIsoMG he C_w'
  have hM_conn : (T.induce M_set).Connected := (e_M.isTree_iff.mpr hMG_tree).connected
  have hM_short_le : ∀ x : M_set, HasTwoLongComps (T.induce M_set) x →
      shortCompVerts (T.induce M_set) x ≤ K := fun x hx ↦ by
    rw [← hasTwoLongComps_congr e_M x] at hx
    rw [← shortCompVerts_congr e_M x]
    exact hshort_le (e_M x) hx
  let SwFin := Finset.univ.filter fun x : V ↦
    ∃ hx : x ∈ M_set, IsIntrinsicGreen (T.induce M_set) K ⟨x, hx⟩
  have hSw_sub_TH : SwFin ⊆ THeavyFin := fun x hx ↦ by
    obtain ⟨hxM, hx_intr⟩ := (Finset.mem_filter.mp hx).2
    rw [isIntrinsicGreen_iff] at hx_intr
    obtain ⟨htwo, hle⟩ := hasTwoLongComps_of_subtree hT hG hk hcomm hbnr0 u₀ hu₀_adj huniq
      e₀ cycIso0 h0 hM_conn hxM hx_intr.1
    rw [hTH_iff, isHeavySpine_iff]; exact ⟨htwo, hx_intr.2 ▸ hle⟩
  have hSw_card : SwFin.card = greenFinset.card := by
    let f : ↥SwFin → ↥greenFinset := fun x ↦
      let hx := (Finset.mem_filter.mp x.2).2
      ⟨(e_M ⟨x.1, hx.choose⟩).1.1,
        (hintr_iff (e_M ⟨x.1, hx.choose⟩)).mp
          ((isIntrinsicGreen_congr e_M K ⟨x.1, hx.choose⟩).mpr hx.choose_spec)⟩
    have hbij : Function.Bijective f := by
      refine ⟨fun a b heq ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩
      · exact Subtype.ext (congrArg (Subtype.val : M_set → V)
          (e_M.injective (Subtype.ext (Subtype.ext
            (congrArg (Subtype.val : ↥greenFinset → W) heq)))))
      · have hww' : w ≠ w' := fun h ↦ hw'_not_gr (h ▸ hw)
        have hw_supp : (⟨w, hww'⟩ : {u : W // u ≠ w'}) ∈ C_w'.supp :=
          (mem_supp_cycRootNeComp_iff hG hw').mpr
            (by rw [cycRoot_of_mem_cycleSet hG ((hgreen w).mp hw).1]; exact hww')
        let y : ↥C_w'.supp := ⟨⟨w, hww'⟩, hw_supp⟩
        let xM := e_M.symm y
        have hx_intr : IsIntrinsicGreen (T.induce M_set) K xM :=
          (isIntrinsicGreen_congr e_M K xM).mp
            (by rw [e_M.apply_symm_apply]; exact (hintr_iff y).mpr hw)
        have hx_Sw : xM.1 ∈ SwFin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, xM.2, hx_intr⟩
        refine ⟨⟨xM.1, hx_Sw⟩, Subtype.ext ?_⟩
        dsimp only [f]
        have hxM' : (⟨xM.1, (Finset.mem_filter.mp hx_Sw).2.choose⟩ : M_set) = xM :=
          Subtype.ext rfl
        rw [hxM', e_M.apply_symm_apply]
    rw [← Fintype.card_coe SwFin, ← Fintype.card_coe greenFinset]
    exact Fintype.card_congr (Equiv.ofBijective f hbij)
  have hj_min_le_max : j_min.1 ≤ j_max.1 := by
    rw [← hmin_j, ← hmax_j]; exact hz_min_le z_max hz_maxH
  have hcL_min_ne : cL_min ≠ cR_min := fun h ↦ by
    obtain ⟨u, hu⟩ := cL_min.nonempty_supp
    have h1 := mem_leafLeftSet_iff.mp ((hcL_min_supp u).mp hu)
    have h2 := mem_leafRightSet_iff.mp ((hcR_min_supp u).mp (h ▸ hu))
    omega
  have hcL_max_ne : cL_max ≠ cR_max := fun h ↦ by
    obtain ⟨u, hu⟩ := cL_max.nonempty_supp
    have h1 := mem_leafLeftSet_iff.mp ((hcL_max_supp u).mp hu)
    have h2 := mem_leafRightSet_iff.mp ((hcR_max_supp u).mp (h ▸ hu))
    omega
  have hcongr_blue : ∀ {a b : Fin (cycleLen G)} {ha : 1 ≤ a.1} {hb : 1 ≤ b.1}, a = b →
      leafBlueVert hG e₀ cycIso0 h0 a ha = leafBlueVert hG e₀ cycIso0 h0 b hb := by
    rintro a _ _ _ rfl; rfl
  have er_mem : ∀ {z₁ z₂ : V}, z₁ ∈ THeavyFin → z₂ ∈ THeavyFin →
      z₁ ∉ SwFin → z₁ ≠ z₂ → z₂ ∈ SwFin := fun {z₁ z₂} hz₁H hz₂H hz₁_not hne ↦ by
    have heq : SwFin = THeavyFin.erase z₁ := Finset.eq_of_subset_of_card_le
      (Finset.subset_erase.mpr ⟨hSw_sub_TH, hz₁_not⟩)
      (by have := Finset.card_erase_of_mem hz₁H; omega)
    rw [heq]; exact Finset.mem_erase.mpr ⟨hne.symm, hz₂H⟩
  have hlt_of_not_Sw : z_min ∉ SwFin ∨ z_max ∉ SwFin → j_min.1 < j_max.1 ∧ z_min ≠ z_max := by
    intro hnot
    have hlt_j : j_min.1 < j_max.1 := by
      by_contra! hge
      obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < SwFin.card)
      have hyH := hSw_sub_TH hy
      obtain ⟨jy, hjy1, hy_blue, _⟩ := isHeavySpine_tree_sides hT hG hk hcomm hbnr0 u₀
        hu₀_adj huniq e₀ cycIso0 h0 ((hTH_iff y).mp hyH)
      have hy_r : (leafTRoot hG u₀ e₀ cycIso0 y).1 = jy.1 := by
        rw [hy_blue, leafTRoot_leafBlueVert]
      have h1 := hz_min_le y hyH; have h2 := hz_max_ge y hyH
      rw [hmin_j] at h1; rw [hmax_j] at h2
      have hj_min_eq : jy = j_min := Fin.ext (by omega)
      have hj_max_eq : jy = j_max := Fin.ext (by omega)
      rcases hnot with hnot | hnot
      · rw [hy_blue.trans ((hcongr_blue hj_min_eq).trans hz_min_blue.symm)] at hy
        exact hnot hy
      · rw [hy_blue.trans ((hcongr_blue hj_max_eq).trans hz_max_blue.symm)] at hy
        exact hnot hy
    exact ⟨hlt_j, fun h ↦ by
      have := congrArg (fun u ↦ (leafTRoot hG u₀ e₀ cycIso0 u).1) h
      rw [hmin_j, hmax_j] at this; omega⟩
  have hcaseAB : (z_min ∈ SwFin ∧ v' ∉ Subtype.val '' cL_min.supp) ∨
      (z_max ∈ SwFin ∧ v' ∉ Subtype.val '' cR_max.supp) := by
    by_cases hminS : z_min ∈ SwFin
    · by_cases hvL : v' ∈ Subtype.val '' cL_min.supp
      · right
        have hmaxS : z_max ∈ SwFin := by
          by_contra hmax_not
          obtain ⟨hlt_j, hne_z⟩ := hlt_of_not_Sw (Or.inr hmax_not)
          obtain ⟨hz_minM, hz_min_intr⟩ :=
            (Finset.mem_filter.mp (er_mem hz_maxH hz_minH hmax_not hne_z.symm)).2
          have hseg : ∃ p : T.Walk z_max z_min,
              ∀ u ∈ p.support, u ∉ Subtype.val '' cL_min.supp := by
            obtain ⟨p, hp⟩ := exists_walk_leafBlueVert_segment hG e₀ cycIso0 h0 j_min.1 j_max.1
              hj_min1 hj_min_le_max j_max.2
            refine ⟨p.reverse.copy hz_max_blue.symm hz_min_blue.symm, fun u hu ⟨w, hw, hw_eq⟩ ↦ ?_⟩
            rw [Walk.support_copy, Walk.support_reverse, List.mem_reverse] at hu
            obtain ⟨t, ht, hjt, _, rfl⟩ := hp u hu
            have := mem_leafLeftSet_iff.mp ((hcL_min_supp w).mp hw)
            rw [hw_eq, leafTRoot_leafBlueVert] at this; omega
          have hdisj : ∀ d : (T.deleteVertex z_max).ConnectedComponent,
              d ≠ cL_max → v' ∉ Subtype.val '' d.supp := fun d hd ⟨w, hw, hw_eq⟩ ↦ by
            have hv'_lt : (leafTRoot hG u₀ e₀ cycIso0 v').1 < j_min.1 := by
              obtain ⟨u, hu, hu_eq⟩ := hvL
              rw [← hu_eq]; exact mem_leafLeftSet_iff.mp ((hcL_min_supp u).mp hu)
            rcases hcomp_max d with rfl | rfl | ⟨hsub_br, _⟩
            · exact hd rfl
            · have := mem_leafRightSet_iff.mp ((hcR_max_supp w).mp hw); rw [hw_eq] at this; omega
            · have := congrArg Fin.val (mem_leafBranchNonRoot_iff.mp (hsub_br ⟨w, hw, hw_eq⟩)).1
              omega
          have h_into : ∀ y : V, (∃ hy : y ≠ z_min, ⟨y, hy⟩ ∈ cL_min.supp) →
              ∃ hy₁ : y ≠ z_max, ⟨y, hy₁⟩ ∈ cL_max.supp := fun y ⟨hy, hmem⟩ ↦ by
            have hlt := mem_leafLeftSet_iff.mp ((hcL_min_supp ⟨y, hy⟩).mp hmem)
            have hy_max : y ≠ z_max := fun h ↦ by subst h; rw [hmax_j] at hlt; omega
            exact ⟨hy_max, (hcL_max_supp ⟨y, hy_max⟩).mpr (mem_leafLeftSet_iff.mpr (by omega))⟩
          have hz_not : z_max ∉ Subtype.val '' cL_min.supp := fun ⟨w, hw, hw_eq⟩ ↦ by
            have hlt := mem_leafLeftSet_iff.mp ((hcL_min_supp w).mp hw)
            rw [hw_eq, hmax_j] at hlt; omega
          obtain ⟨hz_maxM, hz_max_intr⟩ := not_sw_side_contra hT hw' he rfl hM_conn hM_short_le
            ((hTH_iff z_max).mp hz_maxH) hz_minM hz_min_intr cR_max cL_max cL_min cR_min
            hcR_max_long hcL_max_long hcL_max_ne.symm
            (fun d ↦ by rcases hcomp_min d with rfl | rfl | ⟨_, hnl⟩ <;> tauto)
            hvL hseg hdisj h_into hz_not
          exact hmax_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz_maxM, hz_max_intr⟩)
        refine ⟨hmaxS, fun hvR ↦ ?_⟩
        obtain ⟨u₁, hu₁, hu₁_eq⟩ := hvL; obtain ⟨u₂, hu₂, hu₂_eq⟩ := hvR
        have h1 := mem_leafLeftSet_iff.mp ((hcL_min_supp u₁).mp hu₁)
        have h2 := mem_leafRightSet_iff.mp ((hcR_max_supp u₂).mp hu₂)
        rw [hu₁_eq] at h1; rw [hu₂_eq] at h2; omega
      · exact Or.inl ⟨hminS, hvL⟩
    · right
      obtain ⟨hlt_j, hne_z⟩ := hlt_of_not_Sw (Or.inl hminS)
      have hmaxS := er_mem hz_minH hz_maxH hminS hne_z
      refine ⟨hmaxS, fun hvR ↦ ?_⟩
      obtain ⟨hz_maxM, hz_max_intr⟩ := (Finset.mem_filter.mp hmaxS).2
      have hseg : ∃ p : T.Walk z_min z_max,
          ∀ u ∈ p.support, u ∉ Subtype.val '' cR_max.supp := by
        obtain ⟨p, hp⟩ := exists_walk_leafBlueVert_segment hG e₀ cycIso0 h0 j_min.1 j_max.1
          hj_min1 hj_min_le_max j_max.2
        refine ⟨p.copy hz_min_blue.symm hz_max_blue.symm, fun u hu ⟨w, hw, hw_eq⟩ ↦ ?_⟩
        rw [Walk.support_copy] at hu
        obtain ⟨t, ht, _, htj, rfl⟩ := hp u hu
        have := mem_leafRightSet_iff.mp ((hcR_max_supp w).mp hw)
        rw [hw_eq, leafTRoot_leafBlueVert] at this; omega
      have hdisj : ∀ d : (T.deleteVertex z_min).ConnectedComponent,
          d ≠ cR_min → v' ∉ Subtype.val '' d.supp := fun d hd ⟨w, hw, hw_eq⟩ ↦ by
        have hv'_gt : j_max.1 < (leafTRoot hG u₀ e₀ cycIso0 v').1 := by
          obtain ⟨u, hu, hu_eq⟩ := hvR
          rw [← hu_eq]; exact mem_leafRightSet_iff.mp ((hcR_max_supp u).mp hu)
        rcases hcomp_min d with rfl | rfl | ⟨hsub_br, _⟩
        · have := mem_leafLeftSet_iff.mp ((hcL_min_supp w).mp hw); rw [hw_eq] at this; omega
        · exact hd rfl
        · have := congrArg Fin.val (mem_leafBranchNonRoot_iff.mp (hsub_br ⟨w, hw, hw_eq⟩)).1
          omega
      have h_into : ∀ y : V, (∃ hy : y ≠ z_max, ⟨y, hy⟩ ∈ cR_max.supp) →
          ∃ hy₁ : y ≠ z_min, ⟨y, hy₁⟩ ∈ cR_min.supp := fun y ⟨hy, hmem⟩ ↦ by
        have hgt := mem_leafRightSet_iff.mp ((hcR_max_supp ⟨y, hy⟩).mp hmem)
        have hy_min : y ≠ z_min := fun h ↦ by subst h; rw [hmin_j] at hgt; omega
        exact ⟨hy_min, (hcR_min_supp ⟨y, hy_min⟩).mpr (mem_leafRightSet_iff.mpr (by omega))⟩
      have hz_not : z_min ∉ Subtype.val '' cR_max.supp := fun ⟨w, hw, hw_eq⟩ ↦ by
        have hgt := mem_leafRightSet_iff.mp ((hcR_max_supp w).mp hw)
        rw [hw_eq, hmin_j] at hgt; omega
      obtain ⟨hz_minM, hz_min_intr⟩ := not_sw_side_contra hT hw' he rfl hM_conn hM_short_le
        ((hTH_iff z_min).mp hz_minH) hz_maxM hz_max_intr cL_min cR_min cR_max cL_max
        hcL_min_long hcR_min_long hcL_min_ne
        (fun d ↦ by rcases hcomp_max d with rfl | rfl | ⟨_, hnl⟩ <;> tauto)
        hvR hseg hdisj h_into hz_not
      exact hminS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz_minM, hz_min_intr⟩)
  rcases hcaseAB with ⟨hminS, hvL⟩ | ⟨hmaxS, hvR⟩
  · obtain ⟨hz_minM, hz_min_intr⟩ := (Finset.mem_filter.mp hminS).2
    have hsub := untouched_comp_subset_M_set hT hG hw' he rfl hz_minM cL_min hvL
    have hno_gr : ∀ u ∈ cL_min.supp,
        ¬ (∃ hu : u.1 ∈ M_set, IsIntrinsicGreen (T.induce M_set) K ⟨u.1, hu⟩) := by
      rintro u hu ⟨huM, hu_intr⟩
      have hu_Sw : u.1 ∈ SwFin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huM, hu_intr⟩
      have h1 := hz_min_le u.1 (hSw_sub_TH hu_Sw)
      have h2 := mem_leafLeftSet_iff.mp ((hcL_min_supp u).mp hu)
      rw [hmin_j] at h1; omega
    rcases untouched_depth_bounds hT hM_conn e_M hMG_outer hz_minM hz_min_intr cL_min
      hcL_min_long hsub hno_gr with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
  · obtain ⟨hz_maxM, hz_max_intr⟩ := (Finset.mem_filter.mp hmaxS).2
    have hsub := untouched_comp_subset_M_set hT hG hw' he rfl hz_maxM cR_max hvR
    have hno_gr : ∀ u ∈ cR_max.supp,
        ¬ (∃ hu : u.1 ∈ M_set, IsIntrinsicGreen (T.induce M_set) K ⟨u.1, hu⟩) := by
      rintro u hu ⟨huM, hu_intr⟩
      have hu_Sw : u.1 ∈ SwFin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huM, hu_intr⟩
      have h1 := hz_max_ge u.1 (hSw_sub_TH hu_Sw)
      have h2 := mem_leafRightSet_iff.mp ((hcR_max_supp u).mp hu)
      rw [hmax_j] at h1; omega
    rcases untouched_depth_bounds hT hM_conn e_M hMG_outer hz_maxM hz_max_intr cR_max
      hcR_max_long hsub hno_gr with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))

/-! ### 5. Main Tree Recognition Theorems -/

/-- No tree `T` and unicyclic graph `G` share `k ≥ max (n / 2 + 2) 2502` common cards. -/
theorem not_hasCommonCards_isTree_isUnicyclic_of_ge {V W : Type*} [Fintype V] [Fintype W]
    {T : SimpleGraph V} {G : SimpleGraph W} [DecidableRel G.Adj]
    (hT : T.IsTree) (hG : G.IsUnicyclic) {k : ℕ}
    (hk : Fintype.card V / 2 + 2 ≤ k) (hk_large : 2502 ≤ k)
    (hcomm : T.HasCommonCards G k) : False := by
  classical
  have hcard : Fintype.card V = Fintype.card W := hcomm.card_vert_eq (by omega)
  have hk_le_L := cycleLen_ge_of_isTree_hasCommonCards hT hG hcomm
  have h2L_le := two_mul_cycleLen_le_card_add_39 hT hG hk hcomm
  have hL_ge : 2502 ≤ cycleLen G := by omega
  have hL_lt_W : cycleLen G < Fintype.card W := by omega
  have hbig : Fintype.card W + 1 < 2 * cycleLen G := by omega
  let cycFin := Finset.univ.filter fun w : W ↦ w ∈ cycleSet G
  have hcycFin_card : cycFin.card = cycleLen G := by
    rw [cycleLen_def, ← Set.ncard_coe_finset cycFin]; congr 1; ext w; simp [cycFin]
  have hcycFin_ne : cycFin.Nonempty := Finset.card_pos.mp (by omega)
  let f_br : W → ℕ := fun w ↦ (branchNonRoot G w).ncard
  let K := (cycFin.image f_br).max' (hcycFin_ne.image f_br)
  have hbr_le : ∀ w ∈ cycleSet G, (branchNonRoot G w).ncard ≤ K := fun w hw ↦
    Finset.le_max' (cycFin.image f_br) (f_br w)
      (Finset.mem_image_of_mem f_br (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩))
  obtain ⟨w_K, hw_K_mem, hw_K_eq⟩ := Finset.mem_image.mp (Finset.max'_mem _ (hcycFin_ne.image f_br))
  have hw_K_cyc : w_K ∈ cycleSet G := (Finset.mem_filter.mp hw_K_mem).2
  have hK_le : K ≤ Fintype.card W - cycleLen G := by
    have hle := ncard_branchNonRoot_le_card_sub_cycleLen hG hw_K_cyc
    change f_br w_K ≤ Fintype.card W - cycleLen G at hle
    rwa [hw_K_eq] at hle
  have h2K : 2 * K + 2 < Fintype.card V := by omega
  have hK1 : 1 ≤ K := by
    have hsub_ne : (Finset.univ \ cycFin).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
      omega
    obtain ⟨u, hu⟩ := hsub_ne
    have hu_nc : u ∉ cycleSet G := fun h ↦
      (Finset.mem_sdiff.mp hu).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hne_cr : u ≠ cycRoot G u := fun h ↦ hu_nc (h ▸ cycRoot_mem_cycleSet hG u)
    have hpos : 0 < (branchNonRoot G (cycRoot G u)).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨u, mem_branchNonRoot_iff.mpr ⟨rfl, hne_cr⟩⟩
    have hle := hbr_le (cycRoot G u) (cycRoot_mem_cycleSet hG u)
    omega
  let greenFinset : Finset W :=
    Finset.univ.filter fun w : W ↦ w ∈ cycleSet G ∧ (branchNonRoot G w).ncard = K
  have hgreen : ∀ w : W, w ∈ greenFinset ↔ w ∈ cycleSet G ∧ (branchNonRoot G w).ncard = K :=
    fun w ↦ by simp [greenFinset]
  have hgr_pos : 1 ≤ greenFinset.card :=
    Finset.card_pos.mpr ⟨w_K, (hgreen w_K).mpr ⟨hw_K_cyc, hw_K_eq⟩⟩
  obtain ⟨S, U, φ, hScard, hiso⟩ := hcomm
  have hcomm' : T.HasCommonCards G k := ⟨S, U, φ, hScard, hiso⟩
  have hgr_le : greenFinset.card ≤ 21 := by
    let G_in := greenFinset.filter fun w : W ↦ w ∈ U
    let G_out := greenFinset.filter fun w : W ↦ w ∉ U
    have hsum : G_in.card + G_out.card = greenFinset.card := by
      rw [Finset.card_filter_add_card_filter_not]
    have hGin_le : G_in.card ≤ 3 := by
      let T_A := {v : V | maxCompSize (T.deleteVertex v) = Fintype.card V - 1 - K}
      have hTA_le := card_maxCompSize_deleteVertex_tree_le_three hT hG hk hcomm' hK1 hbr_le h2K
      let f : ↥G_in → V := fun w ↦ (φ.symm ⟨w.1, (Finset.mem_filter.mp w.2).2⟩).1
      have hf_inj : Function.Injective f := fun a b heq ↦ Subtype.ext
        (congrArg (Subtype.val : ↥U → W) (φ.symm.injective (Subtype.ext heq)))
      have hsub : Set.range f ⊆ T_A := by
        rintro v ⟨w, rfl⟩
        have hw_gr := (Finset.mem_filter.mp w.2).1
        have hwU := (Finset.mem_filter.mp w.2).2
        obtain ⟨hw_cyc, hw_K⟩ := (hgreen w.1).mp hw_gr
        obtain ⟨e⟩ := hiso (φ.symm ⟨w.1, hwU⟩)
        have heq_w : (φ (φ.symm ⟨w.1, hwU⟩)).1 = w.1 :=
          congrArg Subtype.val (φ.apply_symm_apply ⟨w.1, hwU⟩)
        rw [heq_w] at e
        change maxCompSize (T.deleteVertex _) = Fintype.card V - 1 - K
        rw [maxCompSize_eq_of_iso e,
          maxCompSize_deleteVertex_eq_card_sub_ncard_branchNonRoot hG hw_cyc hbig, hw_K, hcard]
      have hle := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans hTA_le
      rwa [Set.ncard_range_of_injective hf_inj, Nat.card_eq_fintype_card, Fintype.card_coe] at hle
    have hGout_le : G_out.card ≤ 18 := by
      have hsub : (G_out : Set W) ⊆ cycleSet G \ (U : Set W) := fun w hw ↦
        ⟨((hgreen w).mp (Finset.mem_filter.mp hw).1).1, (Finset.mem_filter.mp hw).2⟩
      have hle := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
        (card_cycleSet_sdiff_commonCards_le_18 hT hG φ hScard hk hiso)
      rwa [Set.ncard_coe_finset] at hle
    omega
  obtain ⟨cycIso_base⟩ := exists_cycleGraph_iso_induce_cycleSet hG
  let G_idx := Finset.univ.filter fun j : Fin (cycleLen G) ↦ (cycIso_base j).1 ∈ greenFinset
  have hGidx_card : G_idx.card = greenFinset.card := by
    let f : ↥G_idx → ↥greenFinset := fun j ↦ ⟨(cycIso_base j.1).1, (Finset.mem_filter.mp j.2).2⟩
    have hbij : Function.Bijective f := by
      refine ⟨fun a b heq ↦ Subtype.ext (cycIso_base.injective
        (Subtype.ext (congrArg (Subtype.val : ↥greenFinset → W) heq))), fun ⟨w, hw⟩ ↦ ?_⟩
      have hw_cyc := ((hgreen w).mp hw).1
      let j := cycIso_base.symm ⟨w, hw_cyc⟩
      have hj_eq : (cycIso_base j).1 = w := Subtype.ext_iff.mp (cycIso_base.apply_symm_apply _)
      exact ⟨⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_eq ▸ hw⟩⟩, Subtype.ext hj_eq⟩
    rw [← Fintype.card_coe G_idx, ← Fintype.card_coe greenFinset]
    exact Fintype.card_congr (Equiv.ofBijective f hbij)
  obtain ⟨g₀, s, hg₀, hs119, hsL, hgap_idx, hgs_idx⟩ :=
    exists_cyclic_green_gap (cycleLen G) hL_ge G_idx (by omega) (by omega)
  have hLpos := cycleLen_pos hG
  have := neZero_cycleLen hG
  let cycIso := rotateCycleIso hG cycIso_base g₀
  have hg0 : (cycIso ⟨0, hLpos⟩).1 ∈ greenFinset := by
    rw [rotateCycleIso_apply]; change (cycIso_base (0 + g₀)).1 ∈ greenFinset
    rw [zero_add]; exact (Finset.mem_filter.mp hg₀).2
  have hgs : (cycIso ⟨(s + 1) % cycleLen G, Nat.mod_lt _ hLpos⟩).1 ∈ greenFinset := by
    rw [rotateCycleIso_apply]
    have heq : (⟨(s + 1) % cycleLen G, Nat.mod_lt _ hLpos⟩ : Fin (cycleLen G)) + g₀ =
        g₀ + finMod (cycleLen G) hLpos (s + 1) := by
      rw [add_comm]; congr 1; ext; simp [finMod_val]
    rw [heq]; exact (Finset.mem_filter.mp hgs_idx).2
  have hgap : ∀ (t : ℕ), 1 ≤ t → (hts : t ≤ s) → (cycIso ⟨t, by omega⟩).1 ∉ greenFinset := by
    intro t ht1 hts
    rw [rotateCycleIso_apply]
    have heq : (⟨t, by omega⟩ : Fin (cycleLen G)) + g₀ = g₀ + finMod (cycleLen G) hLpos t := by
      rw [add_comm]; congr 1; ext; simp [finMod_val, Nat.mod_eq_of_lt (by omega : t < cycleLen G)]
    rw [heq]; simpa [G_idx] using hgap_idx t ht1 hts
  obtain ⟨v₀, w₀, hv₀_deg, hw₀_deg, ⟨e₀⟩⟩ :=
    exists_commonCard_leaf_of_hasCommonCards hT hG hk hcomm'
  have hw₀_cyc : w₀ ∈ cycleSet G := commonCard_mem_cycleSet hT.isAcyclic hG ⟨e₀⟩
  have hbnr0 : branchNonRoot G w₀ = ∅ :=
    branchNonRoot_eq_empty_of_degree_eq_two hG hw₀_cyc hw₀_deg
  obtain ⟨cycIso0, h0⟩ := exists_cycleGraph_iso_induce_cycleSet_at hG hw₀_cyc
  obtain ⟨u₀_val, hu₀_mem⟩ : (T.neighborFinset v₀).Nonempty := by
    rw [← Finset.card_pos, T.card_neighborFinset_eq_degree, hv₀_deg]; exact Nat.one_pos
  have hu₀_adj : T.Adj v₀ u₀_val := (T.mem_neighborFinset v₀ u₀_val).mp hu₀_mem
  let u₀ : {x : V // x ≠ v₀} := ⟨u₀_val, (T.ne_of_adj hu₀_adj).symm⟩
  have huniq : ∀ z : V, T.Adj v₀ z → z = u₀.1 := fun z hz ↦
    Finset.card_le_one.mp (by rw [T.card_neighborFinset_eq_degree, hv₀_deg]) z
      ((T.mem_neighborFinset v₀ z).mpr hz) u₀_val hu₀_mem
  let THeavyFin := Finset.univ.filter fun x : V ↦ IsHeavySpine T K x
  have hTH_iff : ∀ x : V, x ∈ THeavyFin ↔ IsHeavySpine T K x := fun x ↦ by simp [THeavyFin]
  have hTH_le : THeavyFin.card ≤ greenFinset.card + 1 := by
    have hnc := card_isHeavySpine_tree_le hT hG hk hcomm' hbnr0 u₀ hu₀_adj huniq e₀ cycIso0 h0
      (fun j _ ↦ hbr_le _ (cycIso0 j).2) greenFinset hgreen
    rwa [show {x : V | IsHeavySpine T K x}.ncard = THeavyFin.card by
      rw [← Set.ncard_coe_finset THeavyFin]; congr 1; ext x; simp [THeavyFin]] at hnc
  let I := Finset.Icc 30 (s - 29)
  have hI_card : I.card = s - 58 := by rw [Nat.card_Icc]; omega
  let I_in' := I.filter fun i ↦ ∃ hi : i + 29 ≤ s, (cycIso ⟨i, by omega⟩).1 ∈ U
  let I_out' := I.filter fun i ↦ ¬ ∃ hi : i + 29 ≤ s, (cycIso ⟨i, by omega⟩).1 ∈ U
  have hI_sum : I_in'.card + I_out'.card = I.card := by
    rw [Finset.card_filter_add_card_filter_not]
  have hIout_le : I_out'.card ≤ 18 := by
    let f : ↥I_out' → W := fun j ↦
      (cycIso ⟨j.1, by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp j.2).1).2; omega⟩).1
    have hf_inj : Function.Injective f := fun a b heq ↦ Subtype.ext (by
      have := congrArg Fin.val (cycIso.injective (Subtype.ext heq)); dsimp at this; exact this)
    have hsub : Set.range f ⊆ cycleSet G \ (U : Set W) := by
      rintro w ⟨j, rfl⟩
      have hjI := Finset.mem_Icc.mp (Finset.mem_filter.mp j.2).1
      have hj_not := (Finset.mem_filter.mp j.2).2
      refine ⟨(cycIso _).2, fun hwU ↦ hj_not ⟨by omega, hwU⟩⟩
    have hle := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
      (card_cycleSet_sdiff_commonCards_le_18 hT hG φ hScard hk hiso)
    rwa [Set.ncard_range_of_injective hf_inj, Nat.card_eq_fintype_card, Fintype.card_coe] at hle
  have hIin_pos : 0 < I_in'.card := by omega
  have hTH_ne : THeavyFin.Nonempty := by
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hIin_pos
    have hi₀I := Finset.mem_Icc.mp (Finset.mem_filter.mp hi₀).1
    obtain ⟨his, hw₀U⟩ := (Finset.mem_filter.mp hi₀).2
    let w'₀ := (cycIso ⟨i₀, by omega⟩).1
    have hw'₀_cyc : w'₀ ∈ cycleSet G := (cycIso ⟨i₀, by omega⟩).2
    let v'₀ := (φ.symm ⟨w'₀, hw₀U⟩).1
    obtain ⟨e⟩ := hiso (φ.symm ⟨w'₀, hw₀U⟩)
    have heq : (φ (φ.symm ⟨w'₀, hw₀U⟩)).1 = w'₀ :=
      congrArg Subtype.val (φ.apply_symm_apply ⟨w'₀, hw₀U⟩)
    rw [heq] at e
    obtain ⟨hMG_tree, hintr_iff, _, _⟩ := mG_intrinsic_and_outer hT hG hk hcomm' hbr_le
      greenFinset hgreen cycIso s hs119 hsL hg0 hgs hgap hi₀I.1 his e
    obtain ⟨gw, hgw⟩ := Finset.card_pos.mp hgr_pos
    have hgw_ne : gw ≠ w'₀ := fun h ↦ hgap i₀ (by omega) (by omega) (h ▸ hgw)
    let C_w'₀ := cycRootNeComp hG hw'₀_cyc
    let M_set : Set V := {x : V | ∃ hx : x ≠ v'₀, e ⟨x, hx⟩ ∈ C_w'₀.supp}
    let e_M := subtreeIsoMG e C_w'₀
    have hM_conn : (T.induce M_set).Connected := (e_M.isTree_iff.mpr hMG_tree).connected
    let gw_pt : ↥C_w'₀.supp :=
      ⟨⟨gw, hgw_ne⟩, (mem_supp_cycRootNeComp_iff hG hw'₀_cyc).mpr (by
        rw [cycRoot_of_mem_cycleSet hG ((hgreen gw).mp hgw).1]; exact hgw_ne)⟩
    let xM := e_M.symm gw_pt
    have hx_intr : IsIntrinsicGreen (T.induce M_set) K xM :=
      (isIntrinsicGreen_congr e_M K xM).mp
        (by rw [e_M.apply_symm_apply]; exact (hintr_iff gw_pt).mpr hgw)
    obtain ⟨htwo, hle⟩ := hasTwoLongComps_of_subtree hT hG hk hcomm' hbnr0 u₀ hu₀_adj huniq
      e₀ cycIso0 h0 hM_conn xM.2 (isIntrinsicGreen_iff.mp hx_intr).1
    exact ⟨xM.1, (hTH_iff xM.1).mpr (isHeavySpine_iff.mpr
      ⟨htwo, (isIntrinsicGreen_iff.mp hx_intr).2 ▸ hle⟩)⟩
  obtain ⟨z_min, hz_minH, hz_min_le⟩ :=
    THeavyFin.exists_min_image (fun x ↦ (leafTRoot hG u₀ e₀ cycIso0 x).1) hTH_ne
  obtain ⟨z_max, hz_maxH, hz_max_ge⟩ :=
    THeavyFin.exists_max_image (fun x ↦ (leafTRoot hG u₀ e₀ cycIso0 x).1) hTH_ne
  obtain ⟨j_min, hj_min1, hz_min_blue, _, _, _, cL_min, cR_min, hcL_min, hcR_min,
    hcL_min_long, hcR_min_long, hcomp_min⟩ := isHeavySpine_tree_sides hT hG hk hcomm' hbnr0 u₀
      hu₀_adj huniq e₀ cycIso0 h0 ((hTH_iff z_min).mp hz_minH)
  obtain ⟨j_max, hj_max1, hz_max_blue, _, _, _, cL_max, cR_max, hcL_max, hcR_max,
    hcL_max_long, hcR_max_long, hcomp_max⟩ := isHeavySpine_tree_sides hT hG hk hcomm' hbnr0 u₀
      hu₀_adj huniq e₀ cycIso0 h0 ((hTH_iff z_max).mp hz_maxH)
  let A_L := compDepth T z_min cL_min
  let A_R := compDepth T z_max cR_max
  have hIin_sub : I_in' ⊆
      (Finset.Icc (A_L - 4) (A_L + 1)) ∪ (Finset.Icc (A_R - 4) (A_R + 1)) ∪
      ((Finset.Icc (s - A_L) (s + 5 - A_L)) ∪ (Finset.Icc (s - A_R) (s + 5 - A_R))) := by
    intro i hi
    have hiI := Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1
    obtain ⟨his, hwU⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨e⟩ := hiso (φ.symm ⟨(cycIso ⟨i, by omega⟩).1, hwU⟩)
    have heq : (φ (φ.symm ⟨(cycIso ⟨i, by omega⟩).1, hwU⟩)).1 = (cycIso ⟨i, by omega⟩).1 :=
      congrArg Subtype.val (φ.apply_symm_apply ⟨(cycIso ⟨i, by omega⟩).1, hwU⟩)
    rw [heq] at e
    have hc := caseAB_for_common_card hT hG hk hcomm' hbr_le greenFinset hgreen hbnr0 u₀ hu₀_adj
      huniq e₀ cycIso0 h0 cycIso s hs119 hsL hg0 hgs hgap hTH_iff hTH_le hz_minH hz_maxH
      hz_min_le hz_max_ge hj_min1 hz_min_blue cL_min cR_min hcL_min hcR_min hcL_min_long
      hcR_min_long (fun d ↦ hcomp_min d) hj_max1 hz_max_blue cL_max cR_max hcL_max hcR_max
      hcL_max_long hcR_max_long (fun d ↦ hcomp_max d) hgr_pos hiI.1 his e
    dsimp only [A_L, A_R] at hc ⊢
    rcases hc with h1 | h2 | h3 | h4
    · exact Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
    · exact Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
    · exact Finset.mem_union_right _
        (Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
    · exact Finset.mem_union_right _
        (Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
  have hIin_le : I_in'.card ≤ 24 := by
    have hle := (Finset.card_le_card hIin_sub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add (Finset.card_union_le _ _)
        (Finset.card_union_le _ _)))
    rw [Nat.card_Icc, Nat.card_Icc, Nat.card_Icc, Nat.card_Icc] at hle
    omega
  omega

/-- No `n`-vertex tree `T` and non-tree `G` share `k ≥ max (n / 2 + 2) 2502` common cards. -/
theorem not_hasCommonCards_isTree_not_isTree_of_ge {V W : Type*} [Fintype V]
    {T : SimpleGraph V} {G : SimpleGraph W} (hT : T.IsTree) (hG : ¬ G.IsTree) {k : ℕ}
    (hk : Fintype.card V / 2 + 2 ≤ k) (hk_large : 2502 ≤ k)
    (hcomm : T.HasCommonCards G k) : False := by
  classical
  have : Finite W := by
    obtain ⟨S, _, φ, hScard, hiso⟩ := hcomm
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    obtain ⟨e⟩ := hiso ⟨v₀, hv₀⟩
    have : Finite {u : W // u ≠ (φ ⟨v₀, hv₀⟩).1} := Finite.of_equiv _ e.toEquiv
    let f : Option {u : W // u ≠ (φ ⟨v₀, hv₀⟩).1} → W :=
      Option.elim' (φ ⟨v₀, hv₀⟩).1 Subtype.val
    refine Finite.of_surjective f fun w ↦ ?_
    by_cases hw : w = (φ ⟨v₀, hv₀⟩).1
    · exact ⟨none, hw.symm⟩
    · exact ⟨some ⟨w, hw⟩, rfl⟩
  let _ := Fintype.ofFinite W
  have hcard : Fintype.card V = Fintype.card W := hcomm.card_vert_eq (by omega)
  have hG_uni : G.IsUnicyclic := isUnicyclic_of_isTree_hasCommonCards hT hG hcard (hcomm.mono hk)
  exact not_hasCommonCards_isTree_isUnicyclic_of_ge hT hG_uni hk hk_large hcomm

/-- For `n ≥ 5000` and `k ≥ n / 2 + 2`, an `n`-vertex tree `T` and a non-tree `G` cannot share
`k` common cards. -/
theorem not_hasCommonCards_isTree_not_isTree {V W : Type*} [Fintype V]
    {T : SimpleGraph V} {G : SimpleGraph W} (hV : 5000 ≤ Fintype.card V) {k : ℕ}
    (hk : Fintype.card V / 2 + 2 ≤ k) (hT : T.IsTree) (hG : ¬ G.IsTree)
    (hcomm : T.HasCommonCards G k) : False :=
  not_hasCommonCards_isTree_not_isTree_of_ge hT hG hk (by omega) hcomm

/-- Theorem 1: for all `n ≥ 5000`, being a tree is recognizable from
any `⌊n / 2⌋ + 2` cards. -/
theorem isTree_isRecognizableFromCards.{u} {n : ℕ} (hn : 5000 ≤ n) :
    IsRecognizableFromCards.{u}
      (fun {V : Type u} [Fintype V] (G : SimpleGraph V) ↦ G.IsTree) n (n / 2 + 2) := by
  rw [isRecognizableFromCards_def]
  intro V W _ _ hV hW G H hcomm
  constructor
  · intro hG; by_contra hH
    exact not_hasCommonCards_isTree_not_isTree (hV ▸ hn) (hV ▸ le_rfl) hG hH hcomm
  · intro hH; by_contra hG
    exact not_hasCommonCards_isTree_not_isTree (hW ▸ hn) (hW ▸ le_rfl) hH hG hcomm.symm

/-! ### 5. Remark Threshold Arithmetic (`main.tex:355-357`) -/

/-- Counterexample for the Remark after Theorem 1 (`main.tex:355-357`): the claim that `n > 70000`
suffices for `n > 6000 * k^2 + 24000 * k + 24000` when `k = √n / 80` fails at `n = 78400`
(`√78400 = 280`, RHS `= 181500`). -/
theorem remark_tree_sqrt_threshold_counterexample :
    ∃ n : ℕ, 70000 < n ∧
      (n : ℝ) ≤ 6000 * (Real.sqrt n / 80) ^ 2 + 24000 * (Real.sqrt n / 80) + 24000 := by
  refine ⟨78400, by decide, ?_⟩
  have hsq : Real.sqrt ((78400 : ℕ) : ℝ) = 280 := by
    rw [show ((78400 : ℕ) : ℝ) = (280 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsq]
  norm_num

/-- Sharp integer threshold for the Remark after Theorem 1 (`main.tex:355-357`): for `n : ℕ`,
`6000 * (√n / 80)^2 + 24000 * (√n / 80) + 24000 < n` holds if and only if `23801805 ≤ n`. -/
theorem remark_tree_sqrt_threshold_sharp (n : ℕ) :
    6000 * (Real.sqrt n / 80) ^ 2 + 24000 * (Real.sqrt n / 80) + 24000 < (n : ℝ) ↔
      23801805 ≤ n := by
  have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  have hlhs :
      6000 * (Real.sqrt n / 80) ^ 2 + 24000 * (Real.sqrt n / 80) + 24000 =
        (15 / 16 : ℝ) * (n : ℝ) + 300 * Real.sqrt n + 24000 := by
    calc 6000 * (Real.sqrt n / 80) ^ 2 + 24000 * (Real.sqrt n / 80) + 24000
        = (15 / 16 : ℝ) * (Real.sqrt n ^ 2) + 300 * Real.sqrt n + 24000 := by ring
      _ = (15 / 16 : ℝ) * (n : ℝ) + 300 * Real.sqrt n + 24000 := by rw [hsq]
  have hdiff_iff :
      6000 * (Real.sqrt n / 80) ^ 2 + 24000 * (Real.sqrt n / 80) + 24000 < (n : ℝ) ↔
        4800 * Real.sqrt n < (n : ℝ) - 384000 := by
    rw [hlhs]; constructor <;> intro h <;> linarith
  have hsq_rt : (4800 * Real.sqrt n) ^ 2 = 23040000 * (n : ℝ) := by
    calc (4800 * Real.sqrt n) ^ 2 = 23040000 * Real.sqrt n ^ 2 := by ring
      _ = 23040000 * (n : ℝ) := by rw [hsq]
  rw [hdiff_iff]
  constructor
  · intro hlt
    by_contra! hle
    by_cases hn0 : n ≤ 384000
    · have hnr : (n : ℝ) ≤ 384000 := by exact_mod_cast hn0
      linarith [Real.sqrt_nonneg (n : ℝ)]
    · have hnr1 : (6196 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 6196 ≤ n)
      have hnr2 : (n : ℝ) ≤ 23801804 := by exact_mod_cast (by omega : n ≤ 23801804)
      have hsq_lt : (4800 * Real.sqrt n) ^ 2 < ((n : ℝ) - 384000) ^ 2 := by
        nlinarith [Real.sqrt_nonneg (n : ℝ)]
      have hfact :
          ((n : ℝ) - 384000) ^ 2 - 23040000 * (n : ℝ) =
            ((n : ℝ) - 6196) * ((n : ℝ) - 23801804) - 19977584 := by ring
      nlinarith
  · intro hge
    have hnr : (23801805 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hge
    have hfact :
        ((n : ℝ) - 384000) ^ 2 - 23040000 * (n : ℝ) =
          ((n : ℝ) - 6195) * ((n : ℝ) - 23801805) + 3818025 := by ring
    have hsq_lt : (4800 * Real.sqrt n) ^ 2 < ((n : ℝ) - 384000) ^ 2 := by nlinarith
    by_contra! hle
    nlinarith [Real.sqrt_nonneg (n : ℝ)]

end Papers.arxiv_2311_16665
