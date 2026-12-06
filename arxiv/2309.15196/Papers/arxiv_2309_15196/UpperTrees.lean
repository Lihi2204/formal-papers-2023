module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Michael A. Henning, Sandi Klavžar, and
Ismael G. Yero, "Resolvability and convexity properties in the Sierpiński product of graphs",
arXiv:2309.15196 (v1), https://arxiv.org/abs/2309.15196. Original paper copyright (c) 2023 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.TreeMetricDimension
public import Papers.arxiv_2309_15196.MetricProperties

/-!
# Tree Metric Dimension and Upper Sierpiński Metric Dimension of Trees

This module formalizes Theorems 2.1, Corollary 2.2, and Theorem 2.3 of Section 2 of Henning,
Klavžar, and Yero (`arXiv:2309.15196v1`) under standard Lean axioms:

1. **Metric dimension of finite trees via path-graph isomorphism**: paper-aligned formulations of
   the Harary--Melter (1976) / Slater (1975) tree metric dimension formula and path dichotomy in
   terms of `Nonempty (T ≃g pathGraph (Fintype.card V))`
   (`metricDim_eq_of_isTree_not_iso_pathGraph`, `metricDim_eq_one_of_iso_pathGraph`,
   `two_le_metricDim_of_isTree_not_iso_pathGraph`).
2. **Upper Sierpiński metric dimension of trees**: the general product upper bound
   `metricDim_sierpinskiProd_le_mul` for any finite tree first factor and nontrivial finite
   connected second factor, and the exact closed formula `upperSierpinskiMetricDim_of_isTree`
   ($\mathrm{Dim}_{\mathrm{S}}(T_1, T_2) = n(T_1)\dim(T_2)$ for finite trees $T_1, T_2$ with
   $n(T_2) \ge 3$).
3. **Sharpness and intended-domain witnesses**: sharpness of $n(T_2) \ge 3$ on $(P_2, P_2)$
   (`upperSierpinskiMetricDim_pathGraph_two_two`) and evaluation on $(P_3, K_{1,3})$
   (`upperSierpinskiMetricDim_pathGraph_three_starGraph_fin_four`).

## Main declarations

* `Papers.arxiv_2309_15196.metricDim_eq_of_isTree_not_iso_pathGraph`,
  `Papers.arxiv_2309_15196.metricDim_eq_one_of_iso_pathGraph`,
  `Papers.arxiv_2309_15196.two_le_metricDim_of_isTree_not_iso_pathGraph`,
  `Papers.arxiv_2309_15196.not_metricDim_pathGraph_one_eq_one`,
  `Papers.arxiv_2309_15196.nonemptyMetricDim_eq_one_of_iso_pathGraph`,
  `Papers.arxiv_2309_15196.nonemptyMetricDim_eq_one_of_isTree_iso_pathGraph`,
  `Papers.arxiv_2309_15196.two_le_nonemptyMetricDim_of_isTree_not_iso_pathGraph`.
* `Papers.arxiv_2309_15196.metricDim_sierpinskiProd_le_mul`,
  `Papers.arxiv_2309_15196.upperSierpinskiMetricDim_of_isTree`.
* `Papers.arxiv_2309_15196.upperSierpinskiMetricDim_pathGraph_two_two`,
  `Papers.arxiv_2309_15196.upperSierpinskiMetricDim_pathGraph_three_starGraph_fin_four`.

## Source correspondence

* Section 2:
  * Theorem 2.1 (`main.tex:158-165`):
    `metricDim_eq_of_isTree_not_iso_pathGraph`.
  * Corollary 2.2 (`main.tex:169-172`): `nonemptyMetricDim_eq_one_of_isTree_iso_pathGraph`,
    `two_le_nonemptyMetricDim_of_isTree_not_iso_pathGraph` (Slater nonempty-resolving-set
    convention), and `metricDim_eq_one_of_iso_pathGraph`,
    `two_le_metricDim_of_isTree_not_iso_pathGraph` (unrestricted `SimpleGraph.metricDim`, with
    $P_1$ given by `SimpleGraph.metricDim_pathGraph_one` and
    `not_metricDim_pathGraph_one_eq_one`).
  * Theorem 2.3 (`main.tex:191-197`): `metricDim_sierpinskiProd_le_mul`,
    `upperSierpinskiMetricDim_of_isTree`.

## Formalization Notes

* In Corollary 2.2 (`main.tex:169-172`), the source states $\dim(T) = 1$ when $T$ is a path.
  Under Slater's nonempty-resolving-set convention (`nonemptyMetricDim`),
  `nonemptyMetricDim_eq_one_of_isTree_iso_pathGraph` holds for every finite tree path including
  $P_1$ with no `[Nontrivial V]` guard. Under `SimpleGraph.metricDim` (allowing $S = \emptyset$),
  $\dim(P_1) = 0 \ne 1$ (`not_metricDim_pathGraph_one_eq_one`), while
  `metricDim_eq_one_of_iso_pathGraph` holds for every nontrivial path (`[Nontrivial V]`). See
  `README.md#formalization-notes`.
* In the lower-bound paragraph of Theorem 2.3 (`main.tex:198-211`), the proof text selects a
  branch vertex $w$ of $T_2$, which does not exist when $T_2 \cong P_m$ ($m \ge 3$); the theorem
  statement holds unconditionally for all $n(T_2) \ge 3$ by choosing an internal non-leaf vertex $w$
  of $T_2$ when $T_2$ has no branch vertices (`upperSierpinskiMetricDim_of_isTree`), while the
  bound $n(T_2) \ge 3$ is sharp (`upperSierpinskiMetricDim_pathGraph_two_two`).
-/

public section

namespace Papers.arxiv_2309_15196

open SimpleGraph
open scoped Papers.arxiv_2309_15196

/-! ### 1. Tree Metric Dimension Formulations via Path-Graph Isomorphism -/

section TreeMetricDimensionIso

variable {V : Type*}

/-- For any finite tree `T` that is not isomorphic to `pathGraph (Fintype.card V)`, its metric
dimension equals the number of leaves minus the number of exterior branch vertices:
`T.metricDim = T.leafSet.ncard - T.exteriorBranchSet.ncard`. -/
theorem metricDim_eq_of_isTree_not_iso_pathGraph [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hpath : ¬ Nonempty (T ≃g pathGraph (Fintype.card V))) :
    T.metricDim = T.leafSet.ncard - T.exteriorBranchSet.ncard := by
  classical
  have hb : ∃ v : V, T.IsBranchVertex v := by
    by_contra hnb
    exact hpath (hT.not_exists_isBranchVertex_iff_nonempty_iso_pathGraph.mp hnb)
  exact hT.metricDim_eq_ncard_leafSet_sub_exteriorBranchSet hb

/-- Every graph on a nontrivial finite vertex type `V` that is isomorphic to
`pathGraph (Fintype.card V)` has metric dimension `1`. -/
theorem metricDim_eq_one_of_iso_pathGraph [Fintype V] [Nontrivial V] {T : SimpleGraph V}
    (hp : Nonempty (T ≃g pathGraph (Fintype.card V))) :
    T.metricDim = 1 := by
  obtain ⟨e⟩ := hp
  exact e.metricDim_eq.trans (metricDim_pathGraph (Fintype.one_lt_card_iff_nontrivial.mpr ‹_›))

/-- Counterexample on `pathGraph 1` showing why `[Nontrivial V]` is required in
`metricDim_eq_one_of_iso_pathGraph` under the `S = ∅`-permitting `SimpleGraph.metricDim`:
`(pathGraph 1).metricDim = 0 ≠ 1`. -/
theorem not_metricDim_pathGraph_one_eq_one : (pathGraph 1).metricDim ≠ 1 := by
  rw [metricDim_pathGraph_one]
  decide

/-- Under Slater's nonempty-resolving-set convention, every nonempty finite graph isomorphic to
`pathGraph (Fintype.card V)` (including `P_1`) has `nonemptyMetricDim T = 1`. -/
theorem nonemptyMetricDim_eq_one_of_iso_pathGraph [Fintype V] [Nonempty V] {T : SimpleGraph V}
    (hp : Nonempty (T ≃g pathGraph (Fintype.card V))) :
    nonemptyMetricDim T = 1 := by
  by_cases hnt : Nontrivial V
  · rw [nonemptyMetricDim_eq_metricDim T]
    exact metricDim_eq_one_of_iso_pathGraph hp
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact nonemptyMetricDim_eq_one_of_subsingleton T

/-- Corollary 2.2 (path clause, nonempty-resolving-set convention): every finite tree `T`
isomorphic to `pathGraph (Fintype.card V)` (including `P_1`) satisfies
`nonemptyMetricDim T = 1`. -/
theorem nonemptyMetricDim_eq_one_of_isTree_iso_pathGraph [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hp : Nonempty (T ≃g pathGraph (Fintype.card V))) :
    nonemptyMetricDim T = 1 := by
  have : Nonempty V := hT.connected.nonempty
  exact nonemptyMetricDim_eq_one_of_iso_pathGraph hp

/-- Every finite tree `T` that is not isomorphic to `pathGraph (Fintype.card V)` has metric
dimension at least `2`. -/
theorem two_le_metricDim_of_isTree_not_iso_pathGraph [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hpath : ¬ Nonempty (T ≃g pathGraph (Fintype.card V))) :
    2 ≤ T.metricDim := by
  classical
  have hb : ∃ v : V, T.IsBranchVertex v := by
    by_contra hnb
    exact hpath (hT.not_exists_isBranchVertex_iff_nonempty_iso_pathGraph.mp hnb)
  exact hT.two_le_metricDim_of_exists_isBranchVertex hb

/-- Corollary 2.2 (non-path clause, nonempty-resolving-set convention): every finite tree `T` not
isomorphic to `pathGraph (Fintype.card V)` satisfies `2 ≤ nonemptyMetricDim T`. -/
theorem two_le_nonemptyMetricDim_of_isTree_not_iso_pathGraph [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hpath : ¬ Nonempty (T ≃g pathGraph (Fintype.card V))) :
    2 ≤ nonemptyMetricDim T := by
  have : Nonempty V := hT.connected.nonempty
  rw [nonemptyMetricDim_eq_max_one T]
  exact le_max_of_le_right (two_le_metricDim_of_isTree_not_iso_pathGraph hT hpath)

end TreeMetricDimensionIso

/-! ### 2. Upper Sierpiński Metric Dimension of Trees -/

section UpperSierpinskiMetricDim

variable {V₁ V₂ : Type*}

/-- In `sierpinskiProd T₁ H (fun _ ↦ w)` with `T₁` a tree and `H` connected, the distance from
any vertex `s` outside layer `v` (`s.1 ≠ v`) to `(v, y)` decomposes through the root `(v, w)` as
`dist s (v, w) + H.dist w y`. -/
private lemma dist_sierpinskiProd_const_of_ne_fst {T₁ : SimpleGraph V₁}
    {H : SimpleGraph V₂} (hT₁ : T₁.IsTree) (hH : H.Connected) (w : V₂)
    {s : V₁ × V₂} {v : V₁} (hne : s.1 ≠ v) (y : V₂) :
    (sierpinskiProd T₁ H (fun _ ↦ w)).dist s (v, y) =
      (sierpinskiProd T₁ H (fun _ ↦ w)).dist s (v, w) + H.dist w y := by
  rcases s with ⟨s₁, s₂⟩
  dsimp only at hne ⊢
  obtain ⟨_, _, L, -, -, -, hgate⟩ :=
    exists_gate_dist_sierpinskiProd_of_ne hT₁ hH (fun _ ↦ w) hne
  have h1 := hgate s₂ y
  have h2 := hgate s₂ w
  rw [dist_self, add_zero] at h2
  omega

/-- **Product metric-generator upper bound over a tree**: for any finite tree `T₁`, nontrivial
finite connected graph `H`, and function `f : V₁ → V₂`,
`(sierpinskiProd T₁ H f).metricDim ≤ Fintype.card V₁ * H.metricDim`. -/
theorem metricDim_sierpinskiProd_le_mul [Fintype V₁] [Finite V₂] [Nontrivial V₂]
    {T₁ : SimpleGraph V₁} {H : SimpleGraph V₂} (hT₁ : T₁.IsTree) (hH : H.Connected)
    (f : V₁ → V₂) :
    (sierpinskiProd T₁ H f).metricDim ≤ Fintype.card V₁ * H.metricDim := by
  classical
  obtain ⟨B, hB_card, hB_gen⟩ := H.exists_finset_card_eq_metricDim
  have hB_pos : 1 ≤ B.card := hB_card ▸ one_le_metricDim_of_nontrivial H
  obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp hB_pos
  let S : Finset (V₁ × V₂) := Finset.univ ×ˢ B
  have hS_card : S.card = Fintype.card V₁ * H.metricDim := by
    rw [Finset.card_product, Finset.card_univ, hB_card]
  rw [← hS_card]
  apply metricDim_le_of_isMetricGenerator
  rw [(connected_sierpinskiProd hT₁.connected hH f).isMetricGenerator_iff_dist]
  rintro ⟨v₁, x₁⟩ ⟨v₂, x₂⟩ hne
  by_cases hv : v₁ = v₂
  · subst hv
    have hx : x₁ ≠ x₂ := fun h ↦ hne (Prod.ext rfl h)
    obtain ⟨b, hbB, hdist⟩ := (hH.isMetricGenerator_iff_dist _).mp hB_gen hx
    refine ⟨(v₁, b), Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_univ v₁, hbB⟩), ?_⟩
    simpa only [dist_sierpinskiProd_same_fst] using hdist
  · by_contra hnot
    push Not at hnot
    have hs₁ : (v₁, b₀) ∈ (S : Set (V₁ × V₂)) :=
      Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_univ v₁, hb₀⟩)
    have hs₂ : (v₂, b₀) ∈ (S : Set (V₁ × V₂)) :=
      Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_univ v₂, hb₀⟩)
    have h₁ := hnot (v₁, b₀) hs₁
    have h₂ := hnot (v₂, b₀) hs₂
    obtain ⟨u₁, u₂, L, -, -, hL, hgate⟩ :=
      exists_gate_dist_sierpinskiProd_of_ne hT₁ hH f hv
    rw [dist_sierpinskiProd_same_fst, hgate b₀ x₂] at h₁
    rw [SimpleGraph.dist_comm (G := sierpinskiProd T₁ H f) (u := (v₂, b₀)) (v := (v₁, x₁)),
      hgate x₁ b₀, dist_sierpinskiProd_same_fst, H.dist_comm (u := x₁) (v := f u₁),
      H.dist_comm (u := f u₂) (v := b₀)] at h₂
    have ht₁ := hH.dist_triangle (u := b₀) (v := f u₁) (w := x₁)
    have ht₂ := hH.dist_triangle (u := b₀) (v := f u₂) (w := x₂)
    omega

/-- In `sierpinskiProd T₁ T₂ (fun _ ↦ w)` where `w` is a branch vertex of a finite tree `T₂`,
the metric dimension equals `Fintype.card V₁ * T₂.metricDim`. -/
private lemma metricDim_sierpinskiProd_const_of_isBranchVertex [Fintype V₁] [Finite V₂]
    {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂} (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree)
    {w : V₂} (hw : T₂.IsBranchVertex w) :
    (sierpinskiProd T₁ T₂ (fun _ ↦ w)).metricDim = Fintype.card V₁ * T₂.metricDim := by
  let X := sierpinskiProd T₁ T₂ (fun _ ↦ w)
  have hX : X.IsTree := isTree_sierpinskiProd hT₁ hT₂ (fun _ ↦ w)
  have hsub_nb : ∀ (v : V₁) (z : V₂),
      {v} ×ˢ T₂.neighborSet z ⊆ X.neighborSet (v, z) := by
    intro v z
    rw [neighborSet_sierpinskiProd]
    exact Set.subset_union_left
  have heq_nb_of_ne : ∀ (v : V₁) {z : V₂}, z ≠ w →
      X.neighborSet (v, z) = {v} ×ˢ T₂.neighborSet z := by
    intro v z hzw
    rw [neighborSet_sierpinskiProd]
    dsimp only
    have hempty : {g' ∈ T₁.neighborSet v | w = z} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ h ↦ hzw h.2.symm
    rw [hempty, Set.image_empty, Set.union_empty]
  have hleaf_iff : ∀ (v : V₁) (z : V₂), X.IsLeaf (v, z) ↔ T₂.IsLeaf z := by
    intro v z
    by_cases hzw : z = w
    · subst hzw
      refine iff_of_false (fun hl ↦ ?_) hw.not_isLeaf
      obtain ⟨a, b, _, ha, hb, _, hab, -, -⟩ := isBranchVertex_iff.mp hw
      have haX : X.Adj (v, z) (v, a) := sierpinskiProd_adj_same_fst.mpr ha
      have hbX : X.Adj (v, z) (v, b) := sierpinskiProd_adj_same_fst.mpr hb
      exact hab (Prod.mk.inj (hl.eq_of_adj haX hbX)).2
    · rw [isLeaf_iff_ncard_neighborSet_eq_one, isLeaf_iff_ncard_neighborSet_eq_one,
        heq_nb_of_ne v hzw, Set.ncard_prod, Set.ncard_singleton, one_mul]
  have hbr_iff : ∀ (v : V₁) (z : V₂), X.IsBranchVertex (v, z) ↔ T₂.IsBranchVertex z := by
    intro v z
    rw [isBranchVertex_iff_three_le_ncard_neighborSet (Set.toFinite _),
      isBranchVertex_iff_three_le_ncard_neighborSet (Set.toFinite _)]
    by_cases hzw : z = w
    · subst hzw
      have hw3 : 3 ≤ (T₂.neighborSet z).ncard :=
        (isBranchVertex_iff_three_le_ncard_neighborSet (Set.toFinite _)).mp hw
      refine iff_of_true ?_ hw3
      have hle := Set.ncard_le_ncard (hsub_nb v z) (Set.toFinite _)
      rw [Set.ncard_prod, Set.ncard_singleton, one_mul] at hle
      exact hw3.trans hle
    · rw [heq_nb_of_ne v hzw, Set.ncard_prod, Set.ncard_singleton, one_mul]
  have hterm_of : ∀ (v : V₁) {b₀ u : V₂}, T₂.IsTerminalLeafOf b₀ u →
      X.IsTerminalLeafOf (v, b₀) (v, u) := by
    intro v b₀ u hbu
    rw [isTerminalLeafOf_iff]
    refine ⟨(hbr_iff v b₀).mpr hbu.isBranchVertex, (hleaf_iff v u).mpr hbu.isLeaf, ?_⟩
    rintro ⟨v', b'⟩ hb' hne
    have hb'₂ : T₂.IsBranchVertex b' := (hbr_iff v' b').mp hb'
    rw [dist_sierpinskiProd_same_fst]
    by_cases hv' : v' = v
    · subst hv'
      have hne_b : b' ≠ b₀ := fun h ↦ hne (Prod.ext rfl h)
      rw [dist_sierpinskiProd_same_fst]
      exact hbu.dist_lt hb'₂ hne_b
    · have hd : X.dist (v, u) (v', b') = X.dist (v', b') (v, w) + T₂.dist w u := by
        rw [X.dist_comm (u := (v, u)) (v := (v', b')),
          dist_sierpinskiProd_const_of_ne_fst hT₁ hT₂.connected w hv' u]
      have hpos : 0 < X.dist (v', b') (v, w) :=
        hX.connected.pos_dist_of_ne (fun h ↦ hv' (Prod.mk.inj h).1)
      have hle_wu : T₂.dist u b₀ ≤ T₂.dist w u := by
        rw [T₂.dist_comm (u := w) (v := u)]
        by_cases hwb : w = b₀
        · subst hwb; exact le_rfl
        · exact (hbu.dist_lt hw hwb).le
      omega
  have hext_eq : X.exteriorBranchSet = Set.univ ×ˢ T₂.exteriorBranchSet := by
    ext ⟨v, b⟩
    simp only [mem_exteriorBranchSet_iff, isExteriorBranchVertex_iff_nonempty_terminalLeafSet,
      Set.mem_prod, Set.mem_univ, true_and]
    constructor
    · rintro ⟨⟨v', u⟩, hterm⟩
      have hu₂ : T₂.IsLeaf u := (hleaf_iff v' u).mp hterm.isLeaf
      obtain ⟨b₀, hb₀, -⟩ := hT₂.existsUnique_isTerminalLeafOf ⟨w, hw⟩ hu₂
      have heq := hterm.eq_of_isTerminalLeafOf (hterm_of v' hb₀)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨u, hb₀⟩
    · rintro ⟨u, hbu⟩
      exact ⟨(v, u), hterm_of v hbu⟩
  have hleaf_eq : X.leafSet = Set.univ ×ˢ T₂.leafSet := by
    ext ⟨v, z⟩
    rw [mem_leafSet_iff, Set.mem_prod]
    simp only [Set.mem_univ, true_and, mem_leafSet_iff]
    exact hleaf_iff v z
  obtain ⟨v₀⟩ := hT₁.connected.nonempty
  have hbX : ∃ p : V₁ × V₂, X.IsBranchVertex p := ⟨(v₀, w), (hbr_iff v₀ w).mpr hw⟩
  rw [hX.metricDim_eq_ncard_leafSet_sub_exteriorBranchSet hbX,
    hT₂.metricDim_eq_ncard_leafSet_sub_exteriorBranchSet ⟨w, hw⟩,
    hleaf_eq, hext_eq, Set.ncard_prod, Set.ncard_prod, Set.ncard_univ,
    Nat.card_eq_fintype_card, ← Nat.mul_sub_left_distrib]

/-- For finite trees `T₁` and `T₂` with `3 ≤ Fintype.card V₂`, the upper Sierpiński metric
dimension satisfies `upperSierpinskiMetricDim T₁ T₂ = Fintype.card V₁ * T₂.metricDim`. -/
theorem upperSierpinskiMetricDim_of_isTree [Fintype V₁] [Fintype V₂]
    {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}
    (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree) (hcard : 3 ≤ Fintype.card V₂) :
    upperSierpinskiMetricDim T₁ T₂ = Fintype.card V₁ * T₂.metricDim := by
  classical
  have : Nontrivial V₂ := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have : Nonempty (V₁ → V₂) := inferInstance
  refine le_antisymm ?_ ?_
  · exact upperSierpinskiMetricDim_le_iff.mpr fun f ↦
      metricDim_sierpinskiProd_le_mul hT₁ hT₂.connected f
  · by_cases hb : ∃ w : V₂, T₂.IsBranchVertex w
    · obtain ⟨w, hw⟩ := hb
      exact (metricDim_sierpinskiProd_const_of_isBranchVertex hT₁ hT₂ hw).symm.trans_le
        (le_upperSierpinskiMetricDim T₁ T₂ (fun _ ↦ w))
    · have hdim1 : T₂.metricDim = 1 := hT₂.metricDim_eq_one_of_not_exists_isBranchVertex hb
      rw [hdim1, mul_one]
      have hcard_nat : 3 ≤ Nat.card V₂ := by rwa [Nat.card_eq_fintype_card]
      obtain ⟨w, hw_nl⟩ := hT₂.connected.exists_isNonLeaf hcard_nat
      obtain ⟨a, ha, b, hb_adj, hab⟩ := isNonLeaf_iff.mp hw_nl
      let X := sierpinskiProd T₁ T₂ (fun _ ↦ w)
      obtain ⟨S, hS_card, hS_gen⟩ := X.exists_finset_card_eq_metricDim
      have hX_conn : X.Connected := connected_sierpinskiProd hT₁.connected hT₂.connected (fun _ ↦ w)
      have hfib_pos : ∀ v : V₁, 1 ≤ (S.filter fun p ↦ p.1 = v).card := by
        intro v
        have hne_ab : (v, a) ≠ (v, b) := fun h ↦ hab (Prod.mk.inj h).2
        obtain ⟨s, hsS, hdiff⟩ := (hX_conn.isMetricGenerator_iff_dist _).mp hS_gen hne_ab
        have hsv : s.1 = v := by
          by_contra hsv
          have hd1 := dist_sierpinskiProd_const_of_ne_fst hT₁ hT₂.connected w hsv a
          have hd2 := dist_sierpinskiProd_const_of_ne_fst hT₁ hT₂.connected w hsv b
          rw [dist_eq_one_iff_adj.mpr ha] at hd1
          rw [dist_eq_one_iff_adj.mpr hb_adj] at hd2
          exact hdiff (hd1.trans hd2.symm)
        exact Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨hsS, hsv⟩⟩
      have hsum_S : S.card = ∑ v : V₁, (S.filter fun p ↦ p.1 = v).card :=
        Finset.card_eq_sum_card_fiberwise fun p _ ↦ Finset.mem_univ p.1
      have hle_S : Fintype.card V₁ ≤ S.card := by
        rw [hsum_S, ← Finset.card_univ]
        calc (Finset.univ : Finset V₁).card
            = ∑ _v : V₁, 1 := by simp
          _ ≤ ∑ v : V₁, (S.filter fun p ↦ p.1 = v).card :=
              Finset.sum_le_sum fun v _ ↦ hfib_pos v
      exact (hle_S.trans_eq hS_card).trans (le_upperSierpinskiMetricDim T₁ T₂ (fun _ ↦ w))

end UpperSierpinskiMetricDim

/-! ### 3. Sharpness and Concrete Intended-Domain Witnesses -/

section Witnesses

/-- Hypothesis-sharpness witness on `(pathGraph 2, pathGraph 2)`: when `Fintype.card V₂ = 2 < 3`,
`upperSierpinskiMetricDim (pathGraph 2) (pathGraph 2) = 1`, whereas
`Fintype.card (Fin 2) * (pathGraph 2).metricDim = 2`. -/
theorem upperSierpinskiMetricDim_pathGraph_two_two :
    upperSierpinskiMetricDim (pathGraph 2) (pathGraph 2) = 1 ∧
      Fintype.card (Fin 2) * (pathGraph 2).metricDim = 2 := by
  have hdeg2 : ∀ x : Fin 2, (pathGraph 2).degree x ≤ 1 := fun x ↦ by
    rw [← (pathGraph 2).card_neighborFinset_eq_degree x]
    refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
    rw [mem_neighborFinset, pathGraph_adj] at ha hb
    have := a.isLt
    have := b.isLt
    have := x.isLt
    exact Fin.ext (by omega)
  have hall : ∀ f : Fin 2 → Fin 2,
      (sierpinskiProd (pathGraph 2) (pathGraph 2) f).metricDim = 1 := by
    intro f
    have htree : (sierpinskiProd (pathGraph 2) (pathGraph 2) f).IsTree :=
      isTree_sierpinskiProd (isTree_pathGraph.mpr (by decide)) (isTree_pathGraph.mpr (by decide)) f
    have hdeg : ∀ p : Fin 2 × Fin 2,
        (sierpinskiProd (pathGraph 2) (pathGraph 2) f).degree p ≤ 2 := by
      rintro ⟨i, j⟩
      rw [degree_sierpinskiProd]
      dsimp only
      have hd1 : (pathGraph 2).degree j ≤ 1 := hdeg2 j
      have hc1 : (((pathGraph 2).neighborFinset i).filter fun i' ↦ f i' = j).card ≤ 1 := by
        calc (((pathGraph 2).neighborFinset i).filter fun i' ↦ f i' = j).card
            ≤ ((pathGraph 2).neighborFinset i).card := Finset.card_filter_le _ _
          _ = (pathGraph 2).degree i := (pathGraph 2).card_neighborFinset_eq_degree i
          _ ≤ 1 := hdeg2 i
      omega
    exact htree.metricDim_eq_one_of_forall_degree_le_two hdeg
  have hup : upperSierpinskiMetricDim (pathGraph 2) (pathGraph 2) = 1 := by
    refine le_antisymm (upperSierpinskiMetricDim_le_iff.mpr fun f ↦ (hall f).le) ?_
    exact (hall id).symm.trans_le (le_upperSierpinskiMetricDim _ _ id)
  refine ⟨hup, ?_⟩
  rw [Fintype.card_fin, metricDim_pathGraph (by decide)]

/-- Concrete intended-domain witness for `upperSierpinskiMetricDim_of_isTree` on the path
`pathGraph 3` and the non-path claw `starGraph (0 : Fin 4)` ($K_{1,3}$):
`upperSierpinskiMetricDim (pathGraph 3) (starGraph (0 : Fin 4)) = 6`. -/
theorem upperSierpinskiMetricDim_pathGraph_three_starGraph_fin_four :
    upperSierpinskiMetricDim (pathGraph 3) (starGraph (0 : Fin 4)) = 6 := by
  rw [upperSierpinskiMetricDim_of_isTree (isTree_pathGraph.mpr (by decide)) (isTree_starGraph 0)
    (by decide), Fintype.card_fin, isTree_and_metricDim_starGraph_fin_four.2.2]

/-- Concrete evaluation of Corollary 2.2 (Slater nonempty-resolving-set convention) on the
`1`-vertex path `pathGraph 1`: `nonemptyMetricDim (pathGraph 1) = 1`. -/
theorem nonemptyMetricDim_pathGraph_one : nonemptyMetricDim (pathGraph 1) = 1 :=
  nonemptyMetricDim_eq_one_of_isTree_iso_pathGraph (isTree_pathGraph.mpr (by decide))
    ⟨SimpleGraph.Iso.refl⟩

/-- Concrete evaluation of Corollary 2.2 (Slater nonempty-resolving-set convention) on the non-path
claw `starGraph (0 : Fin 4)` ($K_{1,3}$): `nonemptyMetricDim (starGraph (0 : Fin 4)) = 2`. -/
theorem nonemptyMetricDim_starGraph_fin_four : nonemptyMetricDim (starGraph (0 : Fin 4)) = 2 := by
  rw [nonemptyMetricDim_eq_metricDim]
  exact isTree_and_metricDim_starGraph_fin_four.2.2

end Witnesses

end Papers.arxiv_2309_15196
