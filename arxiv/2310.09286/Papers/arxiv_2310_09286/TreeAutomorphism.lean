module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillaume Blanc, "Percolation with
   invariant Poisson processes of lines in the $3$-regular tree", arXiv:2310.09286 (v1),
   https://arxiv.org/abs/2310.09286. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_09286.SpaceOfLines

/-!
# Automorphism Extension on the $3$-Regular Tree

This module constructs graph automorphisms $\varphi : \mathbb{T} \simeq_g \mathbb{T}$ of the
$3$-regular tree `tree3` by inductive extension from local neighborhood bijections, establishing:

- Pair transitivity (`exists_aut_pair_of_dist_eq`): whenever $d(x, y) = d(x', y')$, there exists
  $\varphi : \mathbb{T} \simeq_g \mathbb{T}$ with $\varphi(x) = x'$ and $\varphi(y) = y'$.
- Bi-infinite geodesic transitivity (`exists_aut_biInfiniteGeodesic`): any two bi-infinite
  geodesics $(a_m)_{m \in \mathbb{Z}}$ and $(b_m)_{m \in \mathbb{Z}}$ are related by a graph
  automorphism $\varphi$ with $\varphi(a_m) = b_m$ for all $m \in \mathbb{Z}$.
- Line-vertex transitivity (`exists_aut_line_vertex`) and line-end reflection
  (`exists_aut_flip_line`), used in Section 1 (`\label{prop:mu}`), Section 2
  (`\label{thm:visibility}`), and Section 3 (`\label{prop:noexplosion}`).

## Main declarations

- `Papers.«arxiv-2310.09286».extendTreeIso`: inductive extension of a root neighborhood bijection
  and child-set bijections to a graph automorphism of `tree3`.
- `Papers.«arxiv-2310.09286».exists_aut_pair_of_dist_eq`: existence of
  $\varphi \in \mathrm{Aut}(\mathbb{T})$ mapping $(x, y) \mapsto (x', y')$ whenever
  $d(x, y) = d(x', y')$.
- `Papers.«arxiv-2310.09286».exists_aut_biInfiniteGeodesic`,
  `Papers.«arxiv-2310.09286».exists_aut_line_vertex`,
  `Papers.«arxiv-2310.09286».exists_aut_flip_line`: transitivity on lines and marked vertices.

## Source correspondence

- `3_1.tex`, Sections 1–3:
  - Automorphism invariance arguments in Proposition 1 (`\label{prop:mu}`),
    Theorem 1 (`\label{thm:visibility}`), Lemma 1, and Proposition 3 (`\label{prop:noexplosion}`).

-/

@[expose] public section

open SimpleGraph

namespace Papers.arxiv_2310_09286

/-! ### 1. Finite-Set Bijection Helpers for $2$- and $3$-Element Neighborhoods -/

section FinsetBijections

private lemma card_neighborFinset_tree3 (v : Tree3) : (tree3.neighborFinset v).card = 3 := by
  rw [tree3.card_neighborFinset_eq_degree]
  exact isRegularOfDegree_tree3 v

private lemma card_childrenFinset_tree3_ne_root {r u : Tree3} (hu : u ≠ r) :
    (isTree_tree3.childrenFinset r u).card = 2 := by
  simpa using isTree_tree3.card_childrenFinset_ne_root isRegularOfDegree_tree3 (q := 2) (o := r) hu

private noncomputable def canonicalChildEquiv {r u r' v : Tree3} (hu : u ≠ r) (hv : v ≠ r') :
    isTree_tree3.childrenFinset r u ≃ isTree_tree3.childrenFinset r' v := by
  classical
  by_cases hsame : r = r' ∧ u = v
  · exact Equiv.cast (by rw [hsame.1, hsame.2])
  · refine Fintype.equivOfCardEq ?_
    simp only [Fintype.card_coe, card_childrenFinset_tree3_ne_root hu,
      card_childrenFinset_tree3_ne_root hv]

private lemma canonicalChildEquiv_self {r u : Tree3} (hu : u ≠ r)
    (c : isTree_tree3.childrenFinset r u) :
    canonicalChildEquiv hu hu c = c := by
  dsimp only [canonicalChildEquiv]
  rw [dite_eq_left ⟨rfl, rfl⟩]
  rfl

private noncomputable def equivSendingOne {α β : Type*} [DecidableEq β]
    {s : Finset α} {t : Finset β} (hcard : s.card = t.card)
    {a : α} (ha : a ∈ s) {b : β} (hb : b ∈ t) : s ≃ t := by
  let e0 : s ≃ t := Fintype.equivOfCardEq (by simpa using hcard)
  let b0 : t := e0 ⟨a, ha⟩
  exact e0.trans (Equiv.swap b0 ⟨b, hb⟩)

private lemma equivSendingOne_apply {α β : Type*} [DecidableEq β]
    {s : Finset α} {t : Finset β} (hcard : s.card = t.card)
    {a : α} (ha : a ∈ s) {b : β} (hb : b ∈ t) :
    (equivSendingOne hcard ha hb ⟨a, ha⟩).1 = b := by
  dsimp only [equivSendingOne]
  simp

private noncomputable def equivSendingTwo {α β : Type*} [DecidableEq β]
    {s : Finset α} {t : Finset β} (hcard : s.card = t.card)
    {a₁ a₂ : α} (ha₁ : a₁ ∈ s) (ha₂ : a₂ ∈ s) (ha12 : a₁ ≠ a₂)
    {b₁ b₂ : β} (hb₁ : b₁ ∈ t) (hb₂ : b₂ ∈ t) (hb12 : b₁ ≠ b₂) : s ≃ t := by
  let e1 : s ≃ t := equivSendingOne hcard ha₁ hb₁
  have ha₂_ne : (⟨a₂, ha₂⟩ : s) ≠ ⟨a₁, ha₁⟩ := fun h ↦ ha12.symm (congrArg Subtype.val h)
  let c₂ : t := e1 ⟨a₂, ha₂⟩
  have hc₂_ne : c₂ ≠ ⟨b₁, hb₁⟩ := by
    intro h
    change e1 ⟨a₂, ha₂⟩ = ⟨b₁, hb₁⟩ at h
    have h' : e1 ⟨a₂, ha₂⟩ = e1 ⟨a₁, ha₁⟩ := by
      rw [h]
      ext
      exact (equivSendingOne_apply hcard ha₁ hb₁).symm
    exact ha₂_ne (e1.injective h')
  have hb₂_ne : (⟨b₂, hb₂⟩ : t) ≠ ⟨b₁, hb₁⟩ := fun h ↦ hb12.symm (congrArg Subtype.val h)
  exact e1.trans (Equiv.swap c₂ ⟨b₂, hb₂⟩)

private lemma equivSendingTwo_apply_first {α β : Type*} [DecidableEq β]
    {s : Finset α} {t : Finset β} (hcard : s.card = t.card)
    {a₁ a₂ : α} (ha₁ : a₁ ∈ s) (ha₂ : a₂ ∈ s) (ha12 : a₁ ≠ a₂)
    {b₁ b₂ : β} (hb₁ : b₁ ∈ t) (hb₂ : b₂ ∈ t) (hb12 : b₁ ≠ b₂) :
    (equivSendingTwo hcard ha₁ ha₂ ha12 hb₁ hb₂ hb12 ⟨a₁, ha₁⟩).1 = b₁ := by
  dsimp only [equivSendingTwo]
  have ha₂_ne : (⟨a₂, ha₂⟩ : s) ≠ ⟨a₁, ha₁⟩ := fun h ↦ ha12.symm (congrArg Subtype.val h)
  have h1 : equivSendingOne hcard ha₁ hb₁ ⟨a₁, ha₁⟩ = ⟨b₁, hb₁⟩ :=
    Subtype.ext (equivSendingOne_apply hcard ha₁ hb₁)
  have hc₂_ne : equivSendingOne hcard ha₁ hb₁ ⟨a₂, ha₂⟩ ≠ ⟨b₁, hb₁⟩ := by
    intro h
    exact ha₂_ne ((equivSendingOne hcard ha₁ hb₁).injective (h.trans h1.symm))
  have hb₂_ne : (⟨b₂, hb₂⟩ : t) ≠ ⟨b₁, hb₁⟩ := fun h ↦ hb12.symm (congrArg Subtype.val h)
  simp only [Equiv.trans_apply, h1]
  rw [Equiv.swap_apply_of_ne_of_ne hc₂_ne.symm hb₂_ne.symm]

private lemma equivSendingTwo_apply_second {α β : Type*} [DecidableEq β]
    {s : Finset α} {t : Finset β} (hcard : s.card = t.card)
    {a₁ a₂ : α} (ha₁ : a₁ ∈ s) (ha₂ : a₂ ∈ s) (ha12 : a₁ ≠ a₂)
    {b₁ b₂ : β} (hb₁ : b₁ ∈ t) (hb₂ : b₂ ∈ t) (hb12 : b₁ ≠ b₂) :
    (equivSendingTwo hcard ha₁ ha₂ ha12 hb₁ hb₂ hb12 ⟨a₂, ha₂⟩).1 = b₂ := by
  dsimp only [equivSendingTwo]
  simp

end FinsetBijections

/-! ### 2. Inductive Extension of Local Neighborhood Bijections -/

section InductiveExtension

/-- Well-founded inductive extension of a root neighborhood bijection `σ₀` and a family of
child-set bijections `σ` to a distance-preserving map `Tree3 → Tree3`. -/
noncomputable def extendTreeSub (r r' : Tree3)
    (σ₀ : tree3.neighborFinset r ≃ tree3.neighborFinset r')
    (σ : ∀ (u : Tree3), u ≠ r → ∀ (v : Tree3), v ≠ r' →
      isTree_tree3.childrenFinset r u ≃ isTree_tree3.childrenFinset r' v) :
    ∀ (u : Tree3), {v : Tree3 // tree3.dist r' v = tree3.dist r u} :=
  WellFounded.fix (InvImage.wf (fun u ↦ tree3.dist r u) wellFounded_lt) fun u rec ↦
    if hu : u = r then
      ⟨r', by rw [hu, SimpleGraph.dist_self, SimpleGraph.dist_self]⟩
    else
      if hp : isTree_tree3.treeParent r u = r then
        let hu_nbr : u ∈ tree3.neighborFinset r :=
          (tree3.mem_neighborFinset r u).mpr (hp ▸ isTree_tree3.adj_treeParent hu)
        let w := σ₀ ⟨u, hu_nbr⟩
        have hw_adj : tree3.Adj r' w.1 := (tree3.mem_neighborFinset r' w.1).mp w.2
        have hdist_u : tree3.dist r u = 1 :=
          tree3.dist_eq_one_iff_adj.mpr (hp ▸ isTree_tree3.adj_treeParent hu)
        ⟨w.1, by rw [tree3.dist_eq_one_iff_adj.mpr hw_adj, hdist_u]⟩
      else
        let p := isTree_tree3.treeParent r u
        have hlt : tree3.dist r p < tree3.dist r u := by
          have hv := isTree_tree3.vertexLength_treeParent_add_one hu
          simp only [SimpleGraph.vertexLength_def] at hv
          change tree3.dist r p + 1 = tree3.dist r u at hv
          omega
        let res := rec p hlt
        have hres_ne : res.1 ≠ r' := by
          intro heq
          have h0 : tree3.dist r p = 0 := by
            rw [← res.2, heq, SimpleGraph.dist_self]
          exact hp ((isTree_tree3.connected.dist_eq_zero_iff.mp h0).symm)
        let hu_child : u ∈ isTree_tree3.childrenFinset r p :=
          (isTree_tree3.mem_childrenFinset_iff).mpr (isTree_tree3.isChild_treeParent hu)
        let w := σ p hp res.1 hres_ne ⟨u, hu_child⟩
        have hw_child : isTree_tree3.IsChild r' res.1 w.1 :=
          (isTree_tree3.mem_childrenFinset_iff).mp w.2
        have hw_dist : tree3.dist r' w.1 = tree3.dist r' res.1 + 1 := by
          have hv := hw_child.vertexLength_eq
          simp only [SimpleGraph.vertexLength_def] at hv
          exact hv
        have hu_dist : tree3.dist r u = tree3.dist r p + 1 := by
          have hv := (isTree_tree3.isChild_treeParent hu).vertexLength_eq
          simp only [SimpleGraph.vertexLength_def] at hv
          exact hv
        ⟨w.1, by rw [hw_dist, res.2, hu_dist]⟩

/-- The underlying vertex map of `extendTreeSub`. -/
noncomputable def extendTreeFun (r r' : Tree3)
    (σ₀ : tree3.neighborFinset r ≃ tree3.neighborFinset r')
    (σ : ∀ (u : Tree3), u ≠ r → ∀ (v : Tree3), v ≠ r' →
      isTree_tree3.childrenFinset r u ≃ isTree_tree3.childrenFinset r' v)
    (u : Tree3) : Tree3 :=
  (extendTreeSub r r' σ₀ σ u).1

@[simp]
theorem extendTreeFun_root (r r' : Tree3)
    (σ₀ : tree3.neighborFinset r ≃ tree3.neighborFinset r')
    (σ : ∀ (u : Tree3), u ≠ r → ∀ (v : Tree3), v ≠ r' →
      isTree_tree3.childrenFinset r u ≃ isTree_tree3.childrenFinset r' v) :
    extendTreeFun r r' σ₀ σ r = r' := by
  dsimp only [extendTreeFun, extendTreeSub]
  rw [WellFounded.fix_eq, dite_eq_left rfl]

theorem dist_extendTreeFun (r r' : Tree3)
    (σ₀ : tree3.neighborFinset r ≃ tree3.neighborFinset r')
    (σ : ∀ (u : Tree3), u ≠ r → ∀ (v : Tree3), v ≠ r' →
      isTree_tree3.childrenFinset r u ≃ isTree_tree3.childrenFinset r' v)
    (u : Tree3) :
    tree3.dist r' (extendTreeFun r r' σ₀ σ u) = tree3.dist r u :=
  (extendTreeSub r r' σ₀ σ u).2

theorem extendTreeFun_ne_root {r r' : Tree3}
    (σ₀ : tree3.neighborFinset r ≃ tree3.neighborFinset r')
    (σ : ∀ (u : Tree3), u ≠ r → ∀ (v : Tree3), v ≠ r' →
      isTree_tree3.childrenFinset r u ≃ isTree_tree3.childrenFinset r' v)
    {u : Tree3} (hu : u ≠ r) :
    extendTreeFun r r' σ₀ σ u ≠ r' := by
  intro h
  have hd := dist_extendTreeFun r r' σ₀ σ u
  rw [h, SimpleGraph.dist_self] at hd
  exact hu ((isTree_tree3.connected.dist_eq_zero_iff.mp hd.symm).symm)

theorem extendTreeFun_of_treeParent_eq_root {r r' : Tree3}
    (σ₀ : tree3.neighborFinset r ≃ tree3.neighborFinset r')
    (σ : ∀ (u : Tree3), u ≠ r → ∀ (v : Tree3), v ≠ r' →
      isTree_tree3.childrenFinset r u ≃ isTree_tree3.childrenFinset r' v)
    {u : Tree3} (hu : u ≠ r) (hp : isTree_tree3.treeParent r u = r) :
    extendTreeFun r r' σ₀ σ u =
      (σ₀ ⟨u, (tree3.mem_neighborFinset r u).mpr (hp ▸ isTree_tree3.adj_treeParent hu)⟩).1 := by
  dsimp only [extendTreeFun, extendTreeSub]
  rw [WellFounded.fix_eq, dite_eq_right (fun h ↦ False.elim (hu h)),
    dite_eq_left hp]

theorem extendTreeFun_of_treeParent_ne_root {r r' : Tree3}
    (σ₀ : tree3.neighborFinset r ≃ tree3.neighborFinset r')
    (σ : ∀ (u : Tree3), u ≠ r → ∀ (v : Tree3), v ≠ r' →
      isTree_tree3.childrenFinset r u ≃ isTree_tree3.childrenFinset r' v)
    {u : Tree3} (hu : u ≠ r) (hp : isTree_tree3.treeParent r u ≠ r) :
    extendTreeFun r r' σ₀ σ u =
      (σ (isTree_tree3.treeParent r u) hp
        (extendTreeFun r r' σ₀ σ (isTree_tree3.treeParent r u))
        (extendTreeFun_ne_root σ₀ σ hp)
        ⟨u, (isTree_tree3.mem_childrenFinset_iff).mpr (isTree_tree3.isChild_treeParent hu)⟩).1 := by
  dsimp only [extendTreeFun, extendTreeSub]
  rw [WellFounded.fix_eq, dite_eq_right (fun h ↦ False.elim (hu h)),
    dite_eq_right (fun h ↦ False.elim (hp h))]
  rfl

theorem treeParent_extendTreeFun {r r' : Tree3}
    (σ₀ : tree3.neighborFinset r ≃ tree3.neighborFinset r')
    (σ : ∀ (u : Tree3), u ≠ r → ∀ (v : Tree3), v ≠ r' →
      isTree_tree3.childrenFinset r u ≃ isTree_tree3.childrenFinset r' v)
    {u : Tree3} (hu : u ≠ r) :
    isTree_tree3.treeParent r' (extendTreeFun r r' σ₀ σ u) =
      extendTreeFun r r' σ₀ σ (isTree_tree3.treeParent r u) := by
  have hfu_ne : extendTreeFun r r' σ₀ σ u ≠ r' := extendTreeFun_ne_root σ₀ σ hu
  rw [isTree_tree3.treeParent_eq_iff hfu_ne]
  by_cases hp : isTree_tree3.treeParent r u = r
  · rw [extendTreeFun_of_treeParent_eq_root σ₀ σ hu hp]
    have hpar_eq : extendTreeFun r r' σ₀ σ (isTree_tree3.treeParent r u) = r' := by
      rw [hp, extendTreeFun_root]
    rw [hpar_eq]
    let w := σ₀ ⟨u, (tree3.mem_neighborFinset r u).mpr (hp ▸ isTree_tree3.adj_treeParent hu)⟩
    have hadj : tree3.Adj r' w.1 := (tree3.mem_neighborFinset r' w.1).mp w.2
    exact isTree_tree3.isChild_iff_adj_and_dist_eq.mpr
      ⟨hadj, by rw [SimpleGraph.dist_self, zero_add, tree3.dist_eq_one_iff_adj.mpr hadj]⟩
  · rw [extendTreeFun_of_treeParent_ne_root σ₀ σ hu hp]
    exact (isTree_tree3.mem_childrenFinset_iff).mp (Subtype.prop _)

theorem extendTreeFun_left_inv (r r' : Tree3)
    (σ₀ : tree3.neighborFinset r ≃ tree3.neighborFinset r')
    (σ : ∀ (u : Tree3), u ≠ r → ∀ (v : Tree3), v ≠ r' →
      isTree_tree3.childrenFinset r u ≃ isTree_tree3.childrenFinset r' v)
    (u : Tree3) :
    extendTreeFun r' r σ₀.symm (fun v hv u' hu' ↦ (σ u' hu' v hv).symm)
      (extendTreeFun r r' σ₀ σ u) = u := by
  induction h : tree3.dist r u using Nat.strong_induction_on generalizing u with
  | ind n ih =>
    by_cases hu : u = r
    · rw [hu, extendTreeFun_root, extendTreeFun_root]
    · have hfu_ne : extendTreeFun r r' σ₀ σ u ≠ r' := extendTreeFun_ne_root σ₀ σ hu
      by_cases hp : isTree_tree3.treeParent r u = r
      · have hpfu : isTree_tree3.treeParent r' (extendTreeFun r r' σ₀ σ u) = r' := by
          rw [treeParent_extendTreeFun σ₀ σ hu, hp, extendTreeFun_root]
        rw [extendTreeFun_of_treeParent_eq_root _ _ hfu_ne hpfu]
        have hfu_eq := extendTreeFun_of_treeParent_eq_root σ₀ σ hu hp
        have hadj_r' : tree3.Adj r' (extendTreeFun r r' σ₀ σ u) := by
          have h1 := isTree_tree3.adj_treeParent hfu_ne
          rw [hpfu] at h1
          exact h1
        have hadj_r : tree3.Adj r u := by
          have h1 := isTree_tree3.adj_treeParent hu
          rw [hp] at h1
          exact h1
        have hsub :
            (⟨extendTreeFun r r' σ₀ σ u,
              (tree3.mem_neighborFinset r' _).mpr hadj_r'⟩ : tree3.neighborFinset r') =
            σ₀ ⟨u, (tree3.mem_neighborFinset r u).mpr hadj_r⟩ := by
          ext
          exact hfu_eq
        rw [hsub, Equiv.symm_apply_apply]
      · have hpfu_eq : isTree_tree3.treeParent r' (extendTreeFun r r' σ₀ σ u) =
            extendTreeFun r r' σ₀ σ (isTree_tree3.treeParent r u) :=
          treeParent_extendTreeFun σ₀ σ hu
        have hpfu_ne : isTree_tree3.treeParent r' (extendTreeFun r r' σ₀ σ u) ≠ r' := by
          rw [hpfu_eq]
          exact extendTreeFun_ne_root σ₀ σ hp
        rw [extendTreeFun_of_treeParent_ne_root _ _ hfu_ne hpfu_ne]
        have hlt : tree3.dist r (isTree_tree3.treeParent r u) < n := by
          have hv := isTree_tree3.vertexLength_treeParent_add_one hu
          simp only [SimpleGraph.vertexLength_def] at hv
          change tree3.dist r (isTree_tree3.treeParent r u) + 1 = tree3.dist r u at hv
          omega
        have ih_p := ih (tree3.dist r (isTree_tree3.treeParent r u)) hlt
          (isTree_tree3.treeParent r u) rfl
        have hgp_eq : extendTreeFun r' r σ₀.symm (fun v hv u' hu' ↦ (σ u' hu' v hv).symm)
            (isTree_tree3.treeParent r' (extendTreeFun r r' σ₀ σ u)) =
            isTree_tree3.treeParent r u := by
          rw [hpfu_eq]
          exact ih_p
        have hfu_eq := extendTreeFun_of_treeParent_ne_root σ₀ σ hu hp
        have h1 : ∀ (v : Tree3) (hv : v ≠ r') (w : Tree3) (hw : w ≠ r)
            (hvw : v = extendTreeFun r r' σ₀ σ (isTree_tree3.treeParent r u))
            (hwu : w = isTree_tree3.treeParent r u)
            (hchild_v : isTree_tree3.IsChild r' v (extendTreeFun r r' σ₀ σ u)),
            ((σ w hw v hv).symm ⟨extendTreeFun r r' σ₀ σ u,
              (isTree_tree3.mem_childrenFinset_iff).mpr hchild_v⟩).1 = u := by
          intro v hv w hw hvw hwu hchild_v
          subst hvw; subst hwu
          have hsub :
              (⟨extendTreeFun r r' σ₀ σ u,
                (isTree_tree3.mem_childrenFinset_iff).mpr hchild_v⟩ :
                  isTree_tree3.childrenFinset r' _) =
              σ _ hw _ hv ⟨u, (isTree_tree3.mem_childrenFinset_iff).mpr
                (isTree_tree3.isChild_treeParent hu)⟩ := by
            ext
            exact hfu_eq
          rw [hsub, Equiv.symm_apply_apply]
        exact h1 (isTree_tree3.treeParent r' (extendTreeFun r r' σ₀ σ u)) hpfu_ne
          (extendTreeFun r' r σ₀.symm (fun v hv u' hu' ↦ (σ u' hu' v hv).symm)
            (isTree_tree3.treeParent r' (extendTreeFun r r' σ₀ σ u)))
          (hgp_eq ▸ hp) hpfu_eq hgp_eq (isTree_tree3.isChild_treeParent hfu_ne)

theorem adj_extendTreeFun {r r' : Tree3}
    (σ₀ : tree3.neighborFinset r ≃ tree3.neighborFinset r')
    (σ : ∀ (u : Tree3), u ≠ r → ∀ (v : Tree3), v ≠ r' →
      isTree_tree3.childrenFinset r u ≃ isTree_tree3.childrenFinset r' v)
    {u₁ u₂ : Tree3} (hadj : tree3.Adj u₁ u₂) :
    tree3.Adj (extendTreeFun r r' σ₀ σ u₁) (extendTreeFun r r' σ₀ σ u₂) := by
  rcases (isTree_tree3.adj_iff_isChild_or_isChild (o := r)).mp hadj with hc | hc
  · have hu₂_ne : u₂ ≠ r := hc.ne_root
    have hp : isTree_tree3.treeParent r u₂ = u₁ := isTree_tree3.isAncestor_treeParent_of_isChild hc
    have hp' := treeParent_extendTreeFun σ₀ σ hu₂_ne
    rw [hp] at hp'
    have hadj' := isTree_tree3.adj_treeParent (extendTreeFun_ne_root σ₀ σ hu₂_ne)
    rwa [hp'] at hadj'
  · have hu₁_ne : u₁ ≠ r := hc.ne_root
    have hp : isTree_tree3.treeParent r u₁ = u₂ := isTree_tree3.isAncestor_treeParent_of_isChild hc
    have hp' := treeParent_extendTreeFun σ₀ σ hu₁_ne
    rw [hp] at hp'
    have hadj' := isTree_tree3.adj_treeParent (extendTreeFun_ne_root σ₀ σ hu₁_ne)
    rw [hp'] at hadj'
    exact hadj'.symm

/-- Inductive extension of `σ₀` and `σ` to a graph automorphism `tree3 ≃g tree3`. -/
noncomputable def extendTreeIso (r r' : Tree3)
    (σ₀ : tree3.neighborFinset r ≃ tree3.neighborFinset r')
    (σ : ∀ (u : Tree3), u ≠ r → ∀ (v : Tree3), v ≠ r' →
      isTree_tree3.childrenFinset r u ≃ isTree_tree3.childrenFinset r' v) :
    tree3 ≃g tree3 where
  toFun := extendTreeFun r r' σ₀ σ
  invFun := extendTreeFun r' r σ₀.symm (fun v hv u hu ↦ (σ u hu v hv).symm)
  left_inv := extendTreeFun_left_inv r r' σ₀ σ
  right_inv := extendTreeFun_left_inv r' r σ₀.symm (fun v hv u hu ↦ (σ u hu v hv).symm)
  map_rel_iff' := by
    intro u₁ u₂
    constructor
    · intro hadj'
      have h1 := adj_extendTreeFun σ₀.symm (fun v hv u hu ↦ (σ u hu v hv).symm) hadj'
      change tree3.Adj
        (extendTreeFun r' r σ₀.symm (fun v hv u hu ↦ (σ u hu v hv).symm)
          (extendTreeFun r r' σ₀ σ u₁))
        (extendTreeFun r' r σ₀.symm (fun v hv u hu ↦ (σ u hu v hv).symm)
          (extendTreeFun r r' σ₀ σ u₂)) at h1
      rw [extendTreeFun_left_inv, extendTreeFun_left_inv] at h1
      exact h1
    · exact adj_extendTreeFun σ₀ σ

end InductiveExtension

/-! ### 3. Pair Transitivity and Bi-Infinite Geodesic Transitivity -/

section Transitivity

/-- Whenever $d(x, y) = d(x', y')$ in $\mathbb{T}$, there exists a graph automorphism
$\varphi : \mathbb{T} \simeq_g \mathbb{T}$ with $\varphi(x) = x'$ and $\varphi(y) = y'$. -/
theorem exists_aut_pair_of_dist_eq {x y x' y' : Tree3}
    (hd : tree3.dist x y = tree3.dist x' y') :
    ∃ φ : tree3 ≃g tree3, φ x = x' ∧ φ y = y' := by
  classical
  induction n : tree3.dist x y generalizing x y x' y' with
  | zero =>
    have hyx : y = x := (isTree_tree3.connected.dist_eq_zero_iff.mp n).symm
    have hy'x' : y' = x' :=
      (isTree_tree3.connected.dist_eq_zero_iff.mp (hd.symm.trans n)).symm
    let σ₀ : tree3.neighborFinset x ≃ tree3.neighborFinset x' :=
      Fintype.equivOfCardEq (by
        rw [Fintype.card_coe, Fintype.card_coe, card_neighborFinset_tree3,
          card_neighborFinset_tree3])
    refine ⟨extendTreeIso x x' σ₀ (fun _ hu _ hv ↦ canonicalChildEquiv hu hv), ?_, ?_⟩
    · exact extendTreeFun_root x x' _ _
    · rw [hyx, hy'x']
      exact extendTreeFun_root x x' _ _
  | succ k ih =>
    have hxy_ne : y ≠ x := by
      intro h
      rw [h, SimpleGraph.dist_self] at n
      omega
    have hx'y'_ne : y' ≠ x' := by
      intro h
      rw [h, SimpleGraph.dist_self] at hd
      omega
    let p := isTree_tree3.treeParent x y
    let p' := isTree_tree3.treeParent x' y'
    have hdp : tree3.dist x p = k := by
      have hv := isTree_tree3.vertexLength_treeParent_add_one hxy_ne
      simp only [SimpleGraph.vertexLength_def] at hv
      change tree3.dist x p + 1 = tree3.dist x y at hv
      omega
    have hdp' : tree3.dist x' p' = k := by
      have hv := isTree_tree3.vertexLength_treeParent_add_one hx'y'_ne
      simp only [SimpleGraph.vertexLength_def] at hv
      change tree3.dist x' p' + 1 = tree3.dist x' y' at hv
      omega
    obtain ⟨φ₁, hφ₁x, hφ₁p⟩ := ih (x := x) (y := p) (x' := x') (y' := p')
      (hdp.trans hdp'.symm) hdp
    have hφ₁y_adj : tree3.Adj p' (φ₁ y) := by
      rw [← hφ₁p]
      exact φ₁.map_rel_iff.mpr (isTree_tree3.adj_treeParent hxy_ne)
    have hy'_adj : tree3.Adj p' y' := isTree_tree3.adj_treeParent hx'y'_ne
    have hφ₁y_dist : tree3.dist x' (φ₁ y) = k + 1 := by
      rw [← hφ₁x, φ₁.dist_eq, n]
    have hy'_dist : tree3.dist x' y' = k + 1 := hd.symm.trans n
    let a : tree3.neighborFinset p' := ⟨φ₁ y, (tree3.mem_neighborFinset p' (φ₁ y)).mpr hφ₁y_adj⟩
    let b : tree3.neighborFinset p' := ⟨y', (tree3.mem_neighborFinset p' y').mpr hy'_adj⟩
    let φ₂ : tree3 ≃g tree3 :=
      extendTreeIso p' p' (Equiv.swap a b) (fun _ hu _ hv ↦ canonicalChildEquiv hu hv)
    have hφ₂_p' : φ₂ p' = p' := extendTreeFun_root p' p' _ _
    have hφ₂_a : φ₂ (φ₁ y) = y' := by
      have hpar_a : isTree_tree3.treeParent p' (φ₁ y) = p' := by
        rw [isTree_tree3.treeParent_eq_iff hφ₁y_adj.ne.symm]
        exact isTree_tree3.isChild_iff_adj_and_dist_eq.mpr
          ⟨hφ₁y_adj, by
            rw [SimpleGraph.dist_self, zero_add, tree3.dist_eq_one_iff_adj.mpr hφ₁y_adj]⟩
      change extendTreeFun p' p' _ _ (φ₁ y) = y'
      rw [extendTreeFun_of_treeParent_eq_root _ _ hφ₁y_adj.ne.symm hpar_a]
      have hsub :
          (⟨φ₁ y, (tree3.mem_neighborFinset p' (φ₁ y)).mpr
            (hpar_a ▸ isTree_tree3.adj_treeParent hφ₁y_adj.ne.symm)⟩ :
              tree3.neighborFinset p') = a := rfl
      rw [hsub]
      change ((Equiv.swap a b) a).1 = y'
      rw [Equiv.swap_apply_left]
    have hφ₂_x' : φ₂ x' = x' := by
      by_cases hpx : p' = x'
      · rw [← hpx, hφ₂_p']
      · have hfix_on_path : ∀ z : Tree3,
            z ∈ (isTree_tree3.uniquePath p' x').support → φ₂ z = z := by
          intro z hz
          induction m : tree3.dist p' z using Nat.strong_induction_on generalizing z with
          | ind d ih_z =>
            by_cases hzp : z = p'
            · rw [hzp, hφ₂_p']
            · have hz_child_p : isTree_tree3.IsChild p' (isTree_tree3.treeParent p' z) z :=
                isTree_tree3.isChild_treeParent hzp
              have hpar_in_path : isTree_tree3.treeParent p' z ∈
                  (isTree_tree3.uniquePath p' x').support := by
                have hsub := isTree_tree3.uniquePath_append_of_mem_support hz
                have hanc : isTree_tree3.IsAncestor p' (isTree_tree3.treeParent p' z) z :=
                  hz_child_p.isAncestor
                rw [← hsub, Walk.support_append, List.mem_append]
                exact Or.inl hanc
              have hlt_z : tree3.dist p' (isTree_tree3.treeParent p' z) < d := by
                have hv := isTree_tree3.vertexLength_treeParent_add_one hzp
                simp only [SimpleGraph.vertexLength_def] at hv
                change tree3.dist p' (isTree_tree3.treeParent p' z) + 1 = tree3.dist p' z at hv
                omega
              have ih_par := ih_z (tree3.dist p' (isTree_tree3.treeParent p' z))
                hlt_z (isTree_tree3.treeParent p' z) hpar_in_path rfl
              by_cases hpar_eq_p : isTree_tree3.treeParent p' z = p'
              · have hz_adj_p : tree3.Adj p' z := hpar_eq_p ▸ isTree_tree3.adj_treeParent hzp
                have hdz1 : tree3.dist p' z = 1 := tree3.dist_eq_one_iff_adj.mpr hz_adj_p
                have hdist_xz : tree3.dist x' z + 1 = k := by
                  have hsum := isTree_tree3.dist_add_dist_eq_of_mem_uniquePath_support hz
                  rw [hdz1, SimpleGraph.dist_comm (G := tree3) (u := z) (v := x'),
                    SimpleGraph.dist_comm (G := tree3) (u := p') (v := x'), hdp'] at hsum
                  omega
                have hz_ne_φ₁y : z ≠ φ₁ y := fun h ↦ by rw [h, hφ₁y_dist] at hdist_xz; omega
                have hz_ne_y' : z ≠ y' := fun h ↦ by rw [h, hy'_dist] at hdist_xz; omega
                change extendTreeFun p' p' _ _ z = z
                rw [extendTreeFun_of_treeParent_eq_root _ _ hzp hpar_eq_p]
                let cz : tree3.neighborFinset p' :=
                  ⟨z, (tree3.mem_neighborFinset p' z).mpr hz_adj_p⟩
                have hca : cz ≠ a := fun h ↦ hz_ne_φ₁y (congrArg Subtype.val h)
                have hcb : cz ≠ b := fun h ↦ hz_ne_y' (congrArg Subtype.val h)
                change ((Equiv.swap a b) cz).1 = z
                rw [Equiv.swap_apply_of_ne_of_ne hca hcb]
              · change extendTreeFun p' p' _ _ z = z
                rw [extendTreeFun_of_treeParent_ne_root _ _ hzp hpar_eq_p]
                have h_id : ∀ (u : Tree3) (hu : u ≠ p') (v : Tree3) (hv : v ≠ p')
                    (huv : v = u) (c : isTree_tree3.childrenFinset p' u),
                    (canonicalChildEquiv hu hv c).1 = c.1 := by
                  intro u hu v hv huv c
                  subst huv
                  rw [canonicalChildEquiv_self]
                exact h_id (isTree_tree3.treeParent p' z) hpar_eq_p
                  (extendTreeFun p' p' _ _ (isTree_tree3.treeParent p' z))
                  (by
                    have h1 : extendTreeFun p' p' (Equiv.swap a b)
                        (fun _ hu _ hv ↦ canonicalChildEquiv hu hv)
                        (isTree_tree3.treeParent p' z) =
                        isTree_tree3.treeParent p' z := ih_par
                    rw [h1]
                    exact hpar_eq_p)
                  ih_par _
        exact hfix_on_path x' (isTree_tree3.isAncestor_refl p' x')
    refine ⟨φ₁.trans φ₂, ?_, ?_⟩
    · change φ₂ (φ₁ x) = x'
      rw [hφ₁x, hφ₂_x']
    · exact hφ₂_a

/-- Given two bi-infinite geodesics `(a_m)_{m ∈ ℤ}` and `(b_m)_{m ∈ ℤ}` in `tree3`, there exists
a graph automorphism `φ : tree3 ≃g tree3` such that `φ (a m) = b m` for all `m : ℤ`. -/
theorem exists_aut_biInfiniteGeodesic {a b : ℤ → Tree3}
    (ha : IsBiInfiniteGeodesic a) (hb : IsBiInfiniteGeodesic b) :
    ∃ φ : tree3 ≃g tree3, ∀ m : ℤ, φ (a m) = b m := by
  classical
  let r := a 0
  let r' := b 0
  have ha_dist : ∀ m : ℤ, tree3.dist r (a m) = m.natAbs := fun m ↦ by
    simpa [r] using ha 0 m
  have hb_dist : ∀ m : ℤ, tree3.dist r' (b m) = m.natAbs := fun m ↦ by
    simpa [r'] using hb 0 m
  have ha_adj : ∀ m : ℤ, tree3.Adj (a m) (a (m + 1)) := fun m ↦
    tree3.dist_eq_one_iff_adj.mp (by rw [ha m (m + 1)]; omega)
  have hb_adj : ∀ m : ℤ, tree3.Adj (b m) (b (m + 1)) := fun m ↦
    tree3.dist_eq_one_iff_adj.mp (by rw [hb m (m + 1)]; omega)
  have ha_pos_child : ∀ k : ℕ, isTree_tree3.IsChild r (a k) (a (k + 1)) := fun k ↦
    isTree_tree3.isChild_iff_adj_and_dist_eq.mpr ⟨by
      simpa [Nat.cast_add, Nat.cast_one] using ha_adj k, by
      simp only [ha_dist]
      omega⟩
  have ha_neg_child : ∀ k : ℕ, isTree_tree3.IsChild r (a (-(k : ℤ))) (a (-((k + 1 : ℕ) : ℤ))) :=
    fun k ↦ isTree_tree3.isChild_iff_adj_and_dist_eq.mpr ⟨by
      have h := (ha_adj (-((k + 1 : ℕ) : ℤ))).symm
      have hidx : -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) := by push_cast; ring
      rwa [hidx] at h, by
      simp only [ha_dist]
      omega⟩
  have hb_pos_child : ∀ k : ℕ, isTree_tree3.IsChild r' (b k) (b (k + 1)) := fun k ↦
    isTree_tree3.isChild_iff_adj_and_dist_eq.mpr ⟨by
      simpa [Nat.cast_add, Nat.cast_one] using hb_adj k, by
      simp only [hb_dist]
      omega⟩
  have hb_neg_child : ∀ k : ℕ, isTree_tree3.IsChild r' (b (-(k : ℤ))) (b (-((k + 1 : ℕ) : ℤ))) :=
    fun k ↦ isTree_tree3.isChild_iff_adj_and_dist_eq.mpr ⟨by
      have h := (hb_adj (-((k + 1 : ℕ) : ℤ))).symm
      have hidx : -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) := by push_cast; ring
      rwa [hidx] at h, by
      simp only [hb_dist]
      omega⟩
  have ha_ne : ∀ (m₁ m₂ : ℤ), m₁ ≠ m₂ → a m₁ ≠ a m₂ := fun m₁ m₂ hne h ↦ by
    have hd := ha m₁ m₂
    rw [h, SimpleGraph.dist_self] at hd
    omega
  have hb_ne : ∀ (m₁ m₂ : ℤ), m₁ ≠ m₂ → b m₁ ≠ b m₂ := fun m₁ m₂ hne h ↦ by
    have hd := hb m₁ m₂
    rw [h, SimpleGraph.dist_self] at hd
    omega
  let σ₀ : tree3.neighborFinset r ≃ tree3.neighborFinset r' :=
    equivSendingTwo
      (by rw [card_neighborFinset_tree3, card_neighborFinset_tree3])
      ((tree3.mem_neighborFinset r (a 1)).mpr (by simpa [r] using ha_adj 0))
      ((tree3.mem_neighborFinset r (a (-1))).mpr (by
        have h := (ha_adj (-1)).symm
        simpa [r] using h))
      (ha_ne 1 (-1) (by omega))
      ((tree3.mem_neighborFinset r' (b 1)).mpr (by simpa [r'] using hb_adj 0))
      ((tree3.mem_neighborFinset r' (b (-1))).mpr (by
        have h := (hb_adj (-1)).symm
        simpa [r'] using h))
      (hb_ne 1 (-1) (by omega))
  let σ : ∀ (u : Tree3), u ≠ r → ∀ (v : Tree3), v ≠ r' →
      isTree_tree3.childrenFinset r u ≃ isTree_tree3.childrenFinset r' v :=
    fun u hu v hv ↦
      let d := tree3.dist r u
      if hpos : 1 ≤ d ∧ u = a d ∧ v = b d then
        equivSendingOne
          (by rw [card_childrenFinset_tree3_ne_root hu, card_childrenFinset_tree3_ne_root hv])
          ((isTree_tree3.mem_childrenFinset_iff).mpr (hpos.2.1 ▸ ha_pos_child d))
          ((isTree_tree3.mem_childrenFinset_iff).mpr (hpos.2.2 ▸ hb_pos_child d))
      else if hneg : 1 ≤ d ∧ u = a (-(d : ℤ)) ∧ v = b (-(d : ℤ)) then
        equivSendingOne
          (by rw [card_childrenFinset_tree3_ne_root hu, card_childrenFinset_tree3_ne_root hv])
          ((isTree_tree3.mem_childrenFinset_iff).mpr (hneg.2.1 ▸ ha_neg_child d))
          ((isTree_tree3.mem_childrenFinset_iff).mpr (hneg.2.2 ▸ hb_neg_child d))
      else
        canonicalChildEquiv hu hv
  let φ := extendTreeIso r r' σ₀ σ
  have hpos_eq : ∀ k : ℕ, φ (a k) = b k := by
    intro k
    induction k with
    | zero =>
      change extendTreeFun r r' σ₀ σ r = r'
      exact extendTreeFun_root r r' σ₀ σ
    | succ k ih =>
      rcases eq_or_ne k 0 with rfl | hk0
      · have ha1_ne : a 1 ≠ r := ha_ne 1 0 (by omega)
        have hpar : isTree_tree3.treeParent r (a 1) = r :=
          isTree_tree3.isAncestor_treeParent_of_isChild (by simpa [r] using ha_pos_child 0)
        change extendTreeFun r r' σ₀ σ (a 1) = b 1
        rw [extendTreeFun_of_treeParent_eq_root σ₀ σ ha1_ne hpar]
        exact equivSendingTwo_apply_first _ _ _ _ _ _ _
      · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
        have hak_ne : a k ≠ r := ha_ne k 0 (by omega)
        have ha_succ_ne : a (k + 1) ≠ r := ha_ne (k + 1) 0 (by omega)
        have hpar : isTree_tree3.treeParent r (a (k + 1)) = a k :=
          isTree_tree3.isAncestor_treeParent_of_isChild (by
            simpa [Nat.cast_add, Nat.cast_one] using ha_pos_child k)
        have hpu_ne : isTree_tree3.treeParent r (a (k + 1)) ≠ r := hpar ▸ hak_ne
        change extendTreeFun r r' σ₀ σ (a (k + 1)) = b (k + 1)
        rw [extendTreeFun_of_treeParent_ne_root σ₀ σ ha_succ_ne hpu_ne]
        let pu := isTree_tree3.treeParent r (a (k + 1))
        let dpu := tree3.dist r pu
        have hd_par : dpu = k := by
          change tree3.dist r (isTree_tree3.treeParent r (a (k + 1))) = k
          rw [hpar, ha_dist]
          exact Int.natAbs_natCast k
        have hpos_cond : 1 ≤ dpu ∧ pu = a dpu ∧ extendTreeFun r r' σ₀ σ pu = b dpu := by
          change 1 ≤ dpu ∧ isTree_tree3.treeParent r (a (k + 1)) = a dpu ∧
            extendTreeFun r r' σ₀ σ (isTree_tree3.treeParent r (a (k + 1))) = b dpu
          rw [hd_par, hpar]
          exact ⟨hk1, rfl, ih⟩
        have hσ_val : σ pu hpu_ne
            (extendTreeFun r r' σ₀ σ pu)
            (extendTreeFun_ne_root σ₀ σ hpu_ne) =
            equivSendingOne
              (by rw [card_childrenFinset_tree3_ne_root hpu_ne,
                card_childrenFinset_tree3_ne_root (extendTreeFun_ne_root σ₀ σ hpu_ne)])
              ((isTree_tree3.mem_childrenFinset_iff).mpr (hpos_cond.2.1 ▸ ha_pos_child dpu))
              ((isTree_tree3.mem_childrenFinset_iff).mpr (hpos_cond.2.2 ▸ hb_pos_child dpu)) := by
          dsimp only [σ]
          exact dite_eq_left hpos_cond
        rw [hσ_val]
        have ha_cast : a ((k + 1 : ℕ) : ℤ) = a ((dpu : ℤ) + 1) := by
          rw [hd_par, Nat.cast_add, Nat.cast_one]
        have hb_cast : b ((k + 1 : ℕ) : ℤ) = b ((dpu : ℤ) + 1) := by
          rw [hd_par, Nat.cast_add, Nat.cast_one]
        have hsub :
            (⟨a ((k + 1 : ℕ) : ℤ), (isTree_tree3.mem_childrenFinset_iff).mpr
              (isTree_tree3.isChild_treeParent ha_succ_ne)⟩ :
                isTree_tree3.childrenFinset r pu) =
            ⟨a ((dpu : ℤ) + 1),
              (isTree_tree3.mem_childrenFinset_iff).mpr (hpos_cond.2.1 ▸ ha_pos_child dpu)⟩ := by
          ext
          exact ha_cast
        have happ := equivSendingOne_apply
          (by rw [card_childrenFinset_tree3_ne_root hpu_ne,
            card_childrenFinset_tree3_ne_root (extendTreeFun_ne_root σ₀ σ hpu_ne)])
          ((isTree_tree3.mem_childrenFinset_iff).mpr (hpos_cond.2.1 ▸ ha_pos_child dpu))
          ((isTree_tree3.mem_childrenFinset_iff).mpr (hpos_cond.2.2 ▸ hb_pos_child dpu))
        rw [← hsub] at happ
        exact happ.trans hb_cast.symm
  have hneg_eq : ∀ k : ℕ, φ (a (-(k : ℤ))) = b (-(k : ℤ)) := by
    intro k
    induction k with
    | zero =>
      change extendTreeFun r r' σ₀ σ (a 0) = b 0
      exact extendTreeFun_root r r' σ₀ σ
    | succ k ih =>
      rcases eq_or_ne k 0 with rfl | hk0
      · have ha1_ne : a (-1) ≠ r := ha_ne (-1) 0 (by omega)
        have hpar : isTree_tree3.treeParent r (a (-1)) = r :=
          isTree_tree3.isAncestor_treeParent_of_isChild (by simpa [r] using ha_neg_child 0)
        change extendTreeFun r r' σ₀ σ (a (-1)) = b (-1)
        rw [extendTreeFun_of_treeParent_eq_root σ₀ σ ha1_ne hpar]
        exact equivSendingTwo_apply_second _ _ _ _ _ _ _
      · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
        have hak_ne : a (-(k : ℤ)) ≠ r := ha_ne (-(k : ℤ)) 0 (by omega)
        have ha_succ_ne : a (-((k + 1 : ℕ) : ℤ)) ≠ r := ha_ne (-((k + 1 : ℕ) : ℤ)) 0 (by omega)
        have hpar : isTree_tree3.treeParent r (a (-((k + 1 : ℕ) : ℤ))) = a (-(k : ℤ)) :=
          isTree_tree3.isAncestor_treeParent_of_isChild (ha_neg_child k)
        have hpu_ne : isTree_tree3.treeParent r (a (-((k + 1 : ℕ) : ℤ))) ≠ r := hpar ▸ hak_ne
        change extendTreeFun r r' σ₀ σ (a (-((k + 1 : ℕ) : ℤ))) = b (-((k + 1 : ℕ) : ℤ))
        rw [extendTreeFun_of_treeParent_ne_root σ₀ σ ha_succ_ne hpu_ne]
        let pu := isTree_tree3.treeParent r (a (-((k + 1 : ℕ) : ℤ)))
        let dpu := tree3.dist r pu
        have hd_par : dpu = k := by
          change tree3.dist r (isTree_tree3.treeParent r (a (-((k + 1 : ℕ) : ℤ)))) = k
          rw [hpar, ha_dist]
          simp
        have hnot_pos : ¬ (1 ≤ dpu ∧ pu = a dpu ∧ extendTreeFun r r' σ₀ σ pu = b dpu) := by
          change ¬ (1 ≤ dpu ∧ isTree_tree3.treeParent r (a (-((k + 1 : ℕ) : ℤ))) = a dpu ∧
            extendTreeFun r r' σ₀ σ (isTree_tree3.treeParent r (a (-((k + 1 : ℕ) : ℤ)))) = b dpu)
          rw [hd_par, hpar]
          rintro ⟨_, heq, _⟩
          exact ha_ne (-(k : ℤ)) k (by omega) heq
        have hneg_cond : 1 ≤ dpu ∧ pu = a (-(dpu : ℤ)) ∧
            extendTreeFun r r' σ₀ σ pu = b (-(dpu : ℤ)) := by
          change 1 ≤ dpu ∧ isTree_tree3.treeParent r (a (-((k + 1 : ℕ) : ℤ))) = a (-(dpu : ℤ)) ∧
            extendTreeFun r r' σ₀ σ (isTree_tree3.treeParent r (a (-((k + 1 : ℕ) : ℤ)))) =
              b (-(dpu : ℤ))
          rw [hd_par, hpar]
          exact ⟨hk1, rfl, ih⟩
        have hσ_val : σ pu hpu_ne
            (extendTreeFun r r' σ₀ σ pu)
            (extendTreeFun_ne_root σ₀ σ hpu_ne) =
            equivSendingOne
              (by rw [card_childrenFinset_tree3_ne_root hpu_ne,
                card_childrenFinset_tree3_ne_root (extendTreeFun_ne_root σ₀ σ hpu_ne)])
              ((isTree_tree3.mem_childrenFinset_iff).mpr (hneg_cond.2.1 ▸ ha_neg_child dpu))
              ((isTree_tree3.mem_childrenFinset_iff).mpr (hneg_cond.2.2 ▸ hb_neg_child dpu)) := by
          dsimp only [σ]
          rw [dite_eq_right (fun h ↦ False.elim (hnot_pos h)),
            dite_eq_left hneg_cond]
        rw [hσ_val]
        have ha_cast : a (-((k + 1 : ℕ) : ℤ)) = a (-((dpu + 1 : ℕ) : ℤ)) := by
          rw [hd_par]
        have hb_cast : b (-((k + 1 : ℕ) : ℤ)) = b (-((dpu + 1 : ℕ) : ℤ)) := by
          rw [hd_par]
        have hsub :
            (⟨a (-((k + 1 : ℕ) : ℤ)), (isTree_tree3.mem_childrenFinset_iff).mpr
              (isTree_tree3.isChild_treeParent ha_succ_ne)⟩ :
                isTree_tree3.childrenFinset r pu) =
            ⟨a (-((dpu + 1 : ℕ) : ℤ)),
              (isTree_tree3.mem_childrenFinset_iff).mpr (hneg_cond.2.1 ▸ ha_neg_child dpu)⟩ := by
          ext
          exact ha_cast
        have happ := equivSendingOne_apply
          (by rw [card_childrenFinset_tree3_ne_root hpu_ne,
            card_childrenFinset_tree3_ne_root (extendTreeFun_ne_root σ₀ σ hpu_ne)])
          ((isTree_tree3.mem_childrenFinset_iff).mpr (hneg_cond.2.1 ▸ ha_neg_child dpu))
          ((isTree_tree3.mem_childrenFinset_iff).mpr (hneg_cond.2.2 ▸ hb_neg_child dpu))
        rw [← hsub] at happ
        exact happ.trans hb_cast.symm
  refine ⟨φ, fun m ↦ ?_⟩
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · exact hpos_eq k
  · exact hneg_eq k

/-- Given two lines `ℓ, ℓ' ∈ 𝕃` and vertices `x ∈ ℓ`, `x' ∈ ℓ'`, there exists a graph
automorphism `φ : tree3 ≃g tree3` with `φ x = x'` and `autLine φ ℓ = ℓ'`. -/
theorem exists_aut_line_vertex {ℓ ℓ' : Line3} {x x' : Tree3}
    (hx : x ∈ lineVerts ℓ) (hx' : x' ∈ lineVerts ℓ') :
    ∃ φ : tree3 ≃g tree3, φ x = x' ∧ autLine φ ℓ = ℓ' := by
  obtain ⟨a, ha_geo, ha_range⟩ := exists_biInfiniteGeodesic_lineVerts ℓ
  obtain ⟨b, hb_geo, hb_range⟩ := exists_biInfiniteGeodesic_lineVerts ℓ'
  rw [ha_range] at hx
  rw [hb_range] at hx'
  obtain ⟨m₀, rfl⟩ := hx
  obtain ⟨n₀, rfl⟩ := hx'
  let a' : ℤ → Tree3 := fun m ↦ a (m + m₀)
  let b' : ℤ → Tree3 := fun m ↦ b (m + n₀)
  have ha'_geo : IsBiInfiniteGeodesic a' := fun m n ↦ by
    dsimp only [a']
    rw [ha_geo]
    omega
  have hb'_geo : IsBiInfiniteGeodesic b' := fun m n ↦ by
    dsimp only [b']
    rw [hb_geo]
    omega
  obtain ⟨φ, hφ⟩ := exists_aut_biInfiniteGeodesic ha'_geo hb'_geo
  refine ⟨φ, ?_, ?_⟩
  · simpa [a', b'] using hφ 0
  · apply line_ext_of_lineVerts
    rw [autLine_lineVerts, ha_range, hb_range]
    ext v
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
    constructor
    · rintro ⟨m, rfl⟩
      refine ⟨m - m₀ + n₀, ?_⟩
      have h1 := hφ (m - m₀)
      dsimp only [a', b'] at h1
      simpa [sub_add_cancel] using h1.symm
    · rintro ⟨n, rfl⟩
      refine ⟨n - n₀ + m₀, ?_⟩
      have h1 := hφ (n - n₀)
      dsimp only [a', b'] at h1
      simpa [sub_add_cancel] using h1

/-- For any line `ℓ ∈ 𝕃` through `x`, there exists an automorphism `φ : tree3 ≃g tree3`
fixing `x`, preserving `ℓ`, and swapping the two neighbors of `x` on `ℓ`. -/
theorem exists_aut_flip_line {ℓ : Line3} {x u₁ u₂ : Tree3}
    (hx : x ∈ lineVerts ℓ) (hu₁ : u₁ ∈ lineVerts ℓ) (hu₂ : u₂ ∈ lineVerts ℓ)
    (hadj₁ : tree3.Adj x u₁) (hadj₂ : tree3.Adj x u₂) (hu12 : u₁ ≠ u₂) :
    ∃ φ : tree3 ≃g tree3, φ x = x ∧ autLine φ ℓ = ℓ ∧ φ u₁ = u₂ := by
  obtain ⟨a, ha_geo, ha_range⟩ := exists_biInfiniteGeodesic_lineVerts ℓ
  have hx' := hx; have hu₁' := hu₁; have hu₂' := hu₂
  rw [ha_range] at hx' hu₁' hu₂'
  obtain ⟨m₀, rfl⟩ := hx'
  obtain ⟨m₁, hm₁⟩ := hu₁'
  obtain ⟨m₂, hm₂⟩ := hu₂'
  let a' : ℤ → Tree3 := fun m ↦ a (m + m₀)
  have ha'_geo : IsBiInfiniteGeodesic a' := fun m n ↦ by
    dsimp only [a']; rw [ha_geo]; omega
  let b' : ℤ → Tree3 := fun m ↦ a' (-m)
  have hb'_geo : IsBiInfiniteGeodesic b' := fun m n ↦ by
    dsimp only [b']; rw [ha'_geo]; omega
  obtain ⟨φ, hφ⟩ := exists_aut_biInfiniteGeodesic ha'_geo hb'_geo
  have hd1 : (m₀ - m₁).natAbs = 1 := by
    rw [← ha_geo, hm₁, tree3.dist_eq_one_iff_adj.mpr hadj₁]
  have hd2 : (m₀ - m₂).natAbs = 1 := by
    rw [← ha_geo, hm₂, tree3.dist_eq_one_iff_adj.mpr hadj₂]
  have hm12 : m₁ ≠ m₂ := fun h ↦ hu12 (hm₁.symm.trans ((congrArg a h).trans hm₂))
  refine ⟨φ, by simpa [a', b'] using hφ 0, ?_, ?_⟩
  · apply line_ext_of_lineVerts
    rw [autLine_lineVerts, ha_range]
    ext v
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
    constructor
    · rintro ⟨m, rfl⟩
      refine ⟨-(m - m₀) + m₀, ?_⟩
      have h1 := hφ (m - m₀)
      dsimp only [a', b'] at h1
      simpa [sub_add_cancel] using h1.symm
    · rintro ⟨n, rfl⟩
      refine ⟨-(n - m₀) + m₀, ?_⟩
      have h1 := hφ (-(n - m₀))
      dsimp only [a', b'] at h1
      simpa [neg_neg, sub_add_cancel] using h1
  · rcases (by omega : m₁ = m₀ + 1 ∨ m₁ = m₀ - 1) with rfl | rfl
    · have hm₂_eq : m₂ = m₀ - 1 := by omega
      have h1 := hφ 1
      dsimp only [a', b'] at h1
      have hlhs : 1 + m₀ = m₀ + 1 := by ring
      have hrhs : -1 + m₀ = m₂ := by omega
      rw [hlhs, hrhs, hm₁, hm₂] at h1
      exact h1
    · have hm₂_eq : m₂ = m₀ + 1 := by omega
      have h1 := hφ (-1)
      dsimp only [a', b'] at h1
      have hlhs : -1 + m₀ = m₀ - 1 := by ring
      have hrhs : -(-1 : ℤ) + m₀ = m₂ := by omega
      rw [hlhs, hrhs, hm₁, hm₂] at h1
      exact h1

end Transitivity

end Papers.arxiv_2310_09286
