module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xueyi Huang, Kinkar Chandra Das, Shunlai
   Zhu, "Toughness and normalized Laplacian eigenvalues of graphs", arXiv:2301.02981,
   https://arxiv.org/abs/2301.02981v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Density
public import Papers.arxiv_2301_02981.Defs
public import Papers.arxiv_2301_02981.LaplacianJoin

import PaperLib.Combinatorics.SpectralGraph.HypercubeLaplacian

/-!
# Join Characterizations, Disjoint Cut Bounds, and Gu–Haemers Toughness Bounds

This module formalizes Fiedler's vertex-connectivity inequality, the
Kirkland–Molitierno–Neumann–Shader complete-join characterization of graphs attaining
$\mu_{n-1}^G = \kappa_G$, the spectral cardinality bounds for separated vertex-cut bipartitions,
the component-bipartition lemma above $\omega_{G - S} / 2$, and the two Gu–Haemers Laplacian
toughness lower bounds together with their equality-case structural extractions for
`arXiv:2301.02981v1` under standard Lean axioms.

## Main declarations

- **Fiedler's vertex-connectivity inequality**:
  `algebraicConnectivity_le_card_of_isDisconnectCut`,
  `exists_isDisconnectCut_card_eq_vertexConnectivity`,
  `algebraicConnectivity_le_of_vertexConnectivity_eq`, `vertexConnectivity_le_minDegree`.
- **Kirkland–Molitierno–Neumann–Shader join characterization**: `joinInduceComplIso`,
  `kmns_join_of_algebraicConnectivity_eq_card`,
  `kmns_join_of_algebraicConnectivity_eq_vertexConnectivity`,
  `kmns_exists_join_of_algebraicConnectivity_eq_vertexConnectivity`,
  `kmns_algebraicConnectivity_and_vertexConnectivity_of_join`.
- **Separated cut-bipartition cardinality bounds**: `disjoint_cut_card_bounds`,
  `disjoint_cut_card_eq_first_imp_card_eq`, `disjoint_cut_card_eq_second_imp_card_eq`,
  `exists_component_bipartition_ge_half_of_card_compl_gt`.
- **Gu–Haemers toughness bounds and equality extractions**:
  `realToughness_ge_gu_haemers_first`, `toughness_ge_gu_haemers_first`,
  `realToughness_eq_gu_haemers_first_imp`, `eq_gu_haemers_first_imp`,
  `realToughness_ge_gu_haemers_second`, `toughness_ge_gu_haemers_second`,
  `eq_gu_haemers_second_imp_compl_card_eq_compCount`, `eq_gu_haemers_second_imp`.
- **Extremal witness and sharpness counterexample**:
  `splitGraph_fin_two_fin_two_toughness_and_vertexConnectivity`,
  `not_disjoint_cut_card_bounds_without_interedges_empty`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2301.02981v1`):
- Section 1, Theorem 1.2 (Equations (1) and (2), lines 137–146): `toughness_ge_gu_haemers_first`,
  `realToughness_ge_gu_haemers_first`, `toughness_ge_gu_haemers_second`,
  `realToughness_ge_gu_haemers_second`.
- Section 2, Fiedler's bound (line 226) and Lemma 2.6 (lines 228–230):
  `algebraicConnectivity_le_of_vertexConnectivity_eq`, `joinInduceComplIso`,
  `kmns_join_of_algebraicConnectivity_eq_vertexConnectivity`,
  `kmns_exists_join_of_algebraicConnectivity_eq_vertexConnectivity`,
  `kmns_algebraicConnectivity_and_vertexConnectivity_of_join`.
- Section 2, Lemma 2.8 (lines 236–242): `disjoint_cut_card_bounds`,
  `disjoint_cut_card_eq_first_imp_card_eq`, `disjoint_cut_card_eq_second_imp_card_eq`.
- Section 3, Proof of Theorem 1.3 (lines 375–396):
  `exists_component_bipartition_ge_half_of_card_compl_gt`, `eq_gu_haemers_first_imp`,
  `eq_gu_haemers_second_imp_compl_card_eq_compCount`, `eq_gu_haemers_second_imp`.

## Formalization notes

- **Section 2, Lemma 2.8 (lines 236–242 of `arXiv:2301.02981v1`)**:
  omits the separation hypothesis $e_{X, Y} = 0$ (`G.interedges X Y = ∅`) requiring that no edges
  of $G$ cross between $X$ and $Y$ (which holds in Section 3, line 381, where $X$ and $Y$ partition
  the connected components of $G - S$) as well as connectedness `G.Connected` (without which, even
  when `G.interedges X Y = ∅`, the first bound fails on edgeless graphs and the second bound's
  $|X| = |Y|$ equality implication fails on disconnected graphs with $\mu_{n-1}^G = 0$). Without
  `G.interedges X Y = ∅`, both inequalities fail on connected non-complete graphs
  (`disjointSets_literal_counterexample` and
  `not_disjoint_cut_card_bounds_without_interedges_empty`); `disjoint_cut_card_bounds` proves the
  repaired statement.
- **Section 1, Theorem 1.2 (Equation (2), lines 143–145 of `arXiv:2301.02981v1`)**: omits
  $G \not\cong K_n$ (`G ≠ ⊤`); on complete graphs $K_n$ ($n \ge 2$), $\mu_1^{K_n} = \mu_{n-1}^{K_n}
  = n$ so $\mu_1^G - \mu_{n-1}^G = 0$. `realToughness_ge_gu_haemers_second` and
  `toughness_ge_gu_haemers_second` prove the bound for all non-complete connected graphs.
-/

public section

namespace Papers.arxiv_2301_02981

open Finset Matrix SimpleGraph
open scoped BigOperators InnerProductSpace

/-! ### 1. Component Vertex Finsets and Fiedler's Vertex-Connectivity Inequality -/

private lemma ne_bot_of_connected_nontrivial {V : Type*} [Nontrivial V] {G : SimpleGraph V}
    (hconn : G.Connected) : G ≠ ⊥ := by
  intro hbot
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  obtain ⟨p⟩ := hconn u v
  cases p with
  | nil => exact huv rfl
  | @cons _ _ _ hadj _ =>
      rw [hbot] at hadj
      exact hadj

private lemma card_compl_coe_finset {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    Fintype.card ↑((S : Set V)ᶜ) = Fintype.card V - S.card := by
  have heq : Fintype.card ↑((S : Set V)ᶜ) = Fintype.card {v : V // v ∉ S} :=
    Fintype.card_congr (Equiv.refl _)
  rw [heq, Fintype.card_subtype_compl]
  simp

private lemma biUnion_compVerts_partition {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (I J : Finset (G.induce ((S : Set V)ᶜ)).ConnectedComponent)
    (hIJ : Disjoint I J) (hall : ∀ c, c ∈ I ∨ c ∈ J) :
    let X := I.biUnion (compVerts G S)
    let Y := J.biUnion (compVerts G S)
    X ∪ Y = Sᶜ ∧ Disjoint X Y ∧ G.interedges X Y = ∅ ∧
      X.card = ∑ c ∈ I, (compVerts G S c).card ∧
      Y.card = ∑ c ∈ J, (compVerts G S c).card := by
  intro X Y
  refine ⟨?_, ?_, ?_,
    Finset.card_biUnion fun c₁ _ c₂ _ hne ↦ disjoint_compVerts_of_ne hne,
    Finset.card_biUnion fun c₁ _ c₂ _ hne ↦ disjoint_compVerts_of_ne hne⟩
  · ext v
    simp only [X, Y, Finset.mem_union, Finset.mem_biUnion, mem_compVerts_iff, Finset.mem_compl]
    refine ⟨fun h ↦ h.elim (fun ⟨_, _, hv, _⟩ ↦ by simpa using hv)
      (fun ⟨_, _, hv, _⟩ ↦ by simpa using hv), fun hv ↦ ?_⟩
    have hvS : v ∈ ((S : Set V)ᶜ) := by simpa using hv
    let c := (G.induce ((S : Set V)ᶜ)).connectedComponentMk ⟨v, hvS⟩
    exact (hall c).imp (fun hc ↦ ⟨c, hc, hvS, rfl⟩) (fun hc ↦ ⟨c, hc, hvS, rfl⟩)
  · rw [Finset.disjoint_biUnion_left]
    intro c₁ hc₁
    rw [Finset.disjoint_biUnion_right]
    intro c₂ hc₂
    exact disjoint_compVerts_of_ne fun heq ↦ Finset.disjoint_left.mp hIJ hc₁ (heq ▸ hc₂)
  · ext ⟨u, w⟩
    simp only [G.mk_mem_interedges_iff, Finset.notMem_empty, iff_false, not_and]
    intro hu hw hadj
    obtain ⟨c₁, hc₁I, hu_c₁⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨c₂, hc₂J, hw_c₂⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨huS, hcu⟩ := mem_compVerts_iff.mp hu_c₁
    obtain ⟨hwS, hcw⟩ := mem_compVerts_iff.mp hw_c₂
    have hadj_ind : (G.induce ((S : Set V)ᶜ)).Adj ⟨u, huS⟩ ⟨w, hwS⟩ := hadj
    have heq : c₁ = c₂ := hcu.symm.trans ((ConnectedComponent.sound hadj_ind.reachable).trans hcw)
    exact Finset.disjoint_left.mp hIJ hc₁I (heq ▸ hc₂J)

/-- Every disconnecting vertex cut `S` of a finite simple graph `G` satisfies Fiedler's cut
inequality `G.algebraicConnectivity ≤ S.card`. -/
theorem algebraicConnectivity_le_card_of_isDisconnectCut {V : Type*} [Fintype V]
    {G : SimpleGraph V} {S : Finset V} (hS : IsDisconnectCut G S) :
    G.algebraicConnectivity ≤ (S.card : ℝ) :=
  PaperLib.SimpleGraph.algebraicConnectivity_le_card_of_not_connected_induce_compl G S
    hS.card_add_two_le hS.not_connected_induce_compl

/-- Every non-complete finite simple graph `G ≠ ⊤` with `G.vertexConnectivity = κ` admits a
disconnecting vertex cut `S : Finset V` of cardinality `κ`. -/
theorem exists_isDisconnectCut_card_eq_vertexConnectivity {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G ≠ ⊤) {κ : ℕ} (hκ : G.vertexConnectivity = (κ : ℕ∞)) :
    ∃ S : Finset V, IsDisconnectCut G S ∧ S.card = κ := by
  classical
  obtain ⟨T, hT_encard, hT_np⟩ := G.exists_isVertexCut_encard_eq_vertexConnectivity hG
  let S : Finset V := T.toFinset
  have hST : (S : Set V) = T := Set.coe_toFinset T
  have hScard : S.card = κ := Nat.cast_injective <| by
    rw [← Set.encard_coe_eq_coe_finsetCard, hST, hT_encard, hκ]
  have hnontriv : Nontrivial ↑((S : Set V)ᶜ) := not_subsingleton_iff_nontrivial.mp <| by
    rw [hST]; exact fun hsub ↦ hT_np fun x y ↦ by rw [Subsingleton.elim x y]
  have hcompl_card : 2 ≤ Fintype.card ↑((S : Set V)ᶜ) := Fintype.one_lt_card
  have hcard_eq := card_compl_coe_finset S
  have hS_le := S.card_le_univ
  have hS_add : S.card + 2 ≤ Fintype.card V := by omega
  exact ⟨S, (isDisconnectCut_iff_not_connected_induce_compl hS_add).mpr
    (hST ▸ fun hc ↦ hT_np hc.preconnected), hScard⟩

/-- **Fiedler's vertex-connectivity inequality**: for every non-complete finite simple graph
`G ≠ ⊤` with `G.vertexConnectivity = κ`, `G.algebraicConnectivity ≤ κ`. -/
theorem algebraicConnectivity_le_of_vertexConnectivity_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G ≠ ⊤) {κ : ℕ} (hκ : G.vertexConnectivity = (κ : ℕ∞)) :
    G.algebraicConnectivity ≤ (κ : ℝ) := by
  obtain ⟨S, hS, hScard⟩ := exists_isDisconnectCut_card_eq_vertexConnectivity hG hκ
  exact hScard ▸ algebraicConnectivity_le_card_of_isDisconnectCut hS

/-- For every non-complete finite simple graph `G ≠ ⊤`, `G.vertexConnectivity ≤ G.minDegree`. -/
theorem vertexConnectivity_le_minDegree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G ≠ ⊤) :
    G.vertexConnectivity ≤ (G.minDegree : ℕ∞) := by
  have : Nontrivial V := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    exact hG (by ext a b; simp [Subsingleton.elim a b])
  exact G.vertexConnectivity_le_edgeConnectivity.trans G.edgeConnectivity_le_minDegree

/-! ### 2. Kirkland–Molitierno–Neumann–Shader Join Characterization -/

/-- Canonical graph isomorphism `G ≃g (G.induce S).join (G.induce Sᶜ)` when every vertex in
`S` is adjacent in `G` to every vertex outside `S`. -/
@[nolint defsWithUnderscore]
noncomputable def joinInduceComplIso {V : Type*} {G : SimpleGraph V} {S : Finset V}
    (hadj : ∀ s ∈ S, ∀ u ∉ S, G.Adj s u) :
    G ≃g (G.induce (S : Set V)).join (G.induce ((S : Set V)ᶜ)) :=
  let _ : DecidablePred (· ∈ S) := Classical.decPred (· ∈ S)
  { toFun := fun v ↦
      if hv : v ∈ S then Sum.inl (⟨v, hv⟩ : ↑(S : Set V))
      else Sum.inr (⟨v, hv⟩ : ↑((S : Set V)ᶜ))
    invFun
      | Sum.inl x => x.1
      | Sum.inr y => y.1
    left_inv := fun v ↦ by by_cases hv : v ∈ S <;> simp [hv]
    right_inv
      | Sum.inl x => by simp [show x.1 ∈ S from x.2]
      | Sum.inr y => by simp [show y.1 ∉ S from y.2]
    map_rel_iff' := fun {a b} ↦ by
      by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
      · simp [ha, hb]
      · simp [ha, hb, hadj a ha b hb]
      · simp [ha, hb, (hadj b hb a ha).symm]
      · simp [ha, hb] }

/-- Inverse of `joinInduceComplIso` on a left summand vertex. -/
theorem joinInduceComplIso_symm_inl {V : Type*} {G : SimpleGraph V} {S : Finset V}
    (hadj : ∀ s ∈ S, ∀ u ∉ S, G.Adj s u) (x : ↑(S : Set V)) :
    (joinInduceComplIso hadj).symm (Sum.inl x) = x.1 := by
  simp [joinInduceComplIso]

/-- Inverse of `joinInduceComplIso` on a right summand vertex. -/
theorem joinInduceComplIso_symm_inr {V : Type*} {G : SimpleGraph V} {S : Finset V}
    (hadj : ∀ s ∈ S, ∀ u ∉ S, G.Adj s u) (y : ↑((S : Set V)ᶜ)) :
    (joinInduceComplIso hadj).symm (Sum.inr y) = y.1 := by
  simp [joinInduceComplIso]

/-- Evaluation of `joinInduceComplIso` on a vertex belonging to `S`. -/
theorem joinInduceComplIso_apply_of_mem {V : Type*} {G : SimpleGraph V} {S : Finset V}
    (hadj : ∀ s ∈ S, ∀ u ∉ S, G.Adj s u) {v : V} (hv : v ∈ S) :
    joinInduceComplIso hadj v = Sum.inl ⟨v, hv⟩ := by
  classical
  simp [joinInduceComplIso, hv]

/-- Evaluation of `joinInduceComplIso` on a vertex outside `S`. -/
theorem joinInduceComplIso_apply_of_notMem {V : Type*} {G : SimpleGraph V} {S : Finset V}
    (hadj : ∀ s ∈ S, ∀ u ∉ S, G.Adj s u) {v : V} (hv : v ∉ S) :
    joinInduceComplIso hadj v = Sum.inr ⟨v, hv⟩ := by
  classical
  simp [joinInduceComplIso, hv]

/-- **Kirkland–Molitierno–Neumann–Shader forward join decomposition (cut-cardinality form)**:
if `G` is connected and `S` is a disconnecting vertex cut attaining
`G.algebraicConnectivity = S.card`, then every vertex of `S` is adjacent to every vertex outside
`S`, `G` decomposes as `(G.induce S).join (G.induce Sᶜ)`, `G.vertexConnectivity = S.card`, and
`2 * S.card - |V| ≤ (G.induce S).algebraicConnectivity`. -/
theorem kmns_join_of_algebraicConnectivity_eq_card {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) {S : Finset V}
    (hS : IsDisconnectCut G S) (hμ : G.algebraicConnectivity = (S.card : ℝ)) :
    (∀ s ∈ S, ∀ u ∉ S, G.Adj s u) ∧
      Nonempty (G ≃g (G.induce (S : Set V)).join (G.induce ((S : Set V)ᶜ))) ∧
      (1 ≤ S.card ∧ S.card + 2 ≤ Fintype.card V) ∧
      G.vertexConnectivity = (S.card : ℕ∞) ∧
      2 * (S.card : ℝ) - (Fintype.card V : ℝ) ≤
        (G.induce (S : Set V)).algebraicConnectivity := by
  classical
  have hS_pos : 0 < S.card := hS.card_pos_of_connected hconn
  have hS_add : S.card + 2 ≤ Fintype.card V := hS.card_add_two_le
  have hG_ne_top : G ≠ ⊤ := exists_isDisconnectCut_iff_ne_top.mp ⟨S, hS⟩
  have hcc_two : 2 ≤ Fintype.card (G.induce ((S : Set V)ᶜ)).ConnectedComponent := by
    rw [← compCount_eq_fintype_card]
    exact isDisconnectCut_iff.mp hS
  have : Nontrivial (G.induce ((S : Set V)ᶜ)).ConnectedComponent :=
    Fintype.one_lt_card_iff_nontrivial.mp hcc_two
  obtain ⟨c₁, c₂, hc₁₂⟩ := exists_pair_ne (G.induce ((S : Set V)ᶜ)).ConnectedComponent
  let A : Finset V := ({c₁} : Finset _).biUnion (compVerts G S)
  let B : Finset V := (({c₁} : Finset _)ᶜ).biUnion (compVerts G S)
  obtain ⟨hAB_union, hAB_disj, hAB_sep, hA_card, hB_card⟩ :=
    biUnion_compVerts_partition G S ({c₁} : Finset _) (({c₁} : Finset _)ᶜ)
      disjoint_compl_right (fun c ↦ by by_cases hc : c = c₁ <;> simp [hc])
  change A ∪ B = Sᶜ at hAB_union
  change Disjoint A B at hAB_disj
  change G.interedges A B = ∅ at hAB_sep
  change A.card = _ at hA_card
  change B.card = _ at hB_card
  have hA_pos_nat : 0 < A.card := by
    rw [hA_card, Finset.sum_singleton]; exact card_compVerts_pos G S c₁
  have hB_pos_nat : 0 < B.card := by
    have hc₂_mem : c₂ ∈ (({c₁} : Finset _)ᶜ) := by simp [hc₁₂.symm]
    rw [hB_card]
    exact lt_of_lt_of_le (card_compVerts_pos G S c₂)
      (Finset.single_le_sum (f := fun c ↦ (compVerts G S c).card)
        (fun _ _ ↦ Nat.zero_le _) hc₂_mem)
  have hAS_disj : Disjoint A S := Finset.disjoint_left.mpr fun v hvA hvS ↦
    Finset.mem_compl.mp (hAB_union ▸ Finset.mem_union_left B hvA) hvS
  have hBS_disj : Disjoint B S := Finset.disjoint_left.mpr fun v hvB hvS ↦
    Finset.mem_compl.mp (hAB_union ▸ Finset.mem_union_right A hvB) hvS
  let a : ℝ := (A.card : ℝ)
  let b : ℝ := (B.card : ℝ)
  let κr : ℝ := (S.card : ℝ)
  have ha_pos : 0 < a := Nat.cast_pos.mpr hA_pos_nat
  have hb_pos : 0 < b := Nat.cast_pos.mpr hB_pos_nat
  let x : V → ℝ := fun v ↦ if v ∈ A then b else if v ∈ B then -a else 0
  have hx_A : ∀ v ∈ A, x v = b := fun v hv ↦ by simp [x, hv]
  have hx_B : ∀ v ∈ B, x v = -a := fun v hv ↦ by
    simp [x, Finset.disjoint_right.mp hAB_disj hv, hv]
  have hx_S : ∀ v ∈ S, x v = 0 := fun v hv ↦ by
    simp [x, Finset.disjoint_right.mp hAS_disj hv, Finset.disjoint_right.mp hBS_disj hv]
  have hsum_split : ∀ f : V → ℝ,
      ∑ v : V, f v = (∑ v ∈ S, f v) + (∑ v ∈ A, f v) + (∑ v ∈ B, f v) := fun f ↦ by
    rw [← Finset.sum_add_sum_compl S f, ← hAB_union, Finset.sum_union hAB_disj, ← add_assoc]
  have hx_sum : ∑ v : V, x v = 0 := by
    rw [hsum_split, Finset.sum_eq_zero hx_S, Finset.sum_congr rfl hx_A,
      Finset.sum_congr rfl hx_B, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    ring
  have hx_sq : ∑ v : V, x v ^ 2 = a * b * (a + b) := by
    have h1 : ∑ v ∈ S, x v ^ 2 = 0 := Finset.sum_eq_zero fun v hv ↦ by simp [hx_S v hv]
    have h2 : ∑ v ∈ A, x v ^ 2 = a * b ^ 2 := by
      rw [Finset.sum_congr rfl (g := fun _ ↦ b ^ 2) fun v hv ↦ by rw [hx_A v hv],
        Finset.sum_const, nsmul_eq_mul]
    have h3 : ∑ v ∈ B, x v ^ 2 = b * a ^ 2 := by
      rw [Finset.sum_congr rfl (g := fun _ ↦ a ^ 2) fun v hv ↦ by rw [hx_B v hv, neg_sq],
        Finset.sum_const, nsmul_eq_mul]
    rw [hsum_split, h1, h2, h3]
    ring
  let F : V → V → ℝ := fun u v ↦ if G.Adj u v then (x u - x v) ^ 2 else 0
  let U : V → V → ℝ := fun u v ↦
    if (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A) then 0 else (x u - x v) ^ 2
  have hFU_le : ∀ u v : V, F u v ≤ U u v := fun u v ↦ by
    by_cases hcross : (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)
    · have hnadj : ¬ G.Adj u v := fun hadj ↦ by
        rcases hcross with ⟨huA, hvB⟩ | ⟨huB, hvA⟩
        · exact Finset.notMem_empty _ (hAB_sep ▸ G.mk_mem_interedges_iff.mpr ⟨huA, hvB, hadj⟩)
        · exact Finset.notMem_empty _
            (hAB_sep ▸ G.mk_mem_interedges_iff.mpr ⟨hvA, huB, hadj.symm⟩)
      simp [F, U, hcross, hnadj]
    · simp only [F, U, hcross, ↓reduceIte]
      split_ifs
      · exact le_rfl
      · exact sq_nonneg _
  have hall_sq :
      ∑ u : V, ∑ v : V, (x u - x v) ^ 2 = 2 * (Fintype.card V : ℝ) * (a * b * (a + b)) := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : ∑ u : V, ∑ _v : V, x u ^ 2 = (Fintype.card V : ℝ) * (a * b * (a + b)) := by
      simp [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hx_sq]
    have h2 : ∑ u : V, ∑ v : V, 2 * x u * x v = 0 := by
      have hrow : ∀ u : V, ∑ v : V, 2 * x u * x v = (2 * x u) * ∑ v : V, x v := fun u ↦ by
        simp_rw [mul_assoc, ← Finset.mul_sum]
      simp_rw [hrow, hx_sum, mul_zero, Finset.sum_const_zero]
    have h3 : ∑ _u : V, ∑ v : V, x v ^ 2 = (Fintype.card V : ℝ) * (a * b * (a + b)) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hx_sq]
    rw [h1, h2, h3]; ring
  have hcard_part : (Fintype.card V : ℝ) = κr + a + b := by
    have hnat : Fintype.card V = S.card + A.card + B.card := by
      have h1 := Finset.card_compl S
      have h2 : (Sᶜ : Finset V).card = A.card + B.card := by
        rw [← hAB_union, Finset.card_union_of_disjoint hAB_disj]
      have h3 := S.card_le_univ
      omega
    dsimp [κr, a, b]
    exact_mod_cast hnat
  have hrect_const : ∀ (P Q : Finset V) (c : ℝ),
      (∑ u : V, ∑ v : V, if u ∈ P ∧ v ∈ Q then c else 0) = (P.card : ℝ) * (Q.card : ℝ) * c := by
    intro P Q c
    have hinner : ∀ u : V,
        (∑ v : V, if u ∈ P ∧ v ∈ Q then c else 0) = if u ∈ P then (Q.card : ℝ) * c else 0 := by
      intro u
      by_cases hu : u ∈ P <;> simp [hu, Finset.sum_ite_mem]
    simp_rw [hinner]
    simp [Finset.sum_ite_mem, mul_assoc]
  have hcross_sq :
      (∑ u : V, ∑ v : V,
        if (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A) then (x u - x v) ^ 2 else 0) =
        2 * a * b * (a + b) ^ 2 := by
    have hpt : ∀ u v : V,
        (if (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A) then (x u - x v) ^ 2 else 0) =
          (if u ∈ A ∧ v ∈ B then (a + b) ^ 2 else 0) +
            (if u ∈ B ∧ v ∈ A then (a + b) ^ 2 else 0) := fun u v ↦ by
      by_cases h1 : u ∈ A ∧ v ∈ B
      · have h2 : ¬ (u ∈ B ∧ v ∈ A) := fun h ↦ Finset.disjoint_left.mp hAB_disj h1.1 h.1
        rw [hx_A u h1.1, hx_B v h1.2]; simp [h1, h2]; ring
      · by_cases h2 : u ∈ B ∧ v ∈ A
        · rw [hx_B u h2.1, hx_A v h2.2]; simp [h1, h2]; ring
        · simp [h1, h2]
    simp_rw [hpt, Finset.sum_add_distrib, hrect_const]
    dsimp [a, b]; ring
  have hU_sum : ∑ u : V, ∑ v : V, U u v = 2 * κr * a * b * (a + b) := by
    have hU_eq : ∀ u v : V,
        U u v = (x u - x v) ^ 2 -
          if (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A) then (x u - x v) ^ 2 else 0 := fun u v ↦ by
      dsimp [U]; split_ifs <;> ring
    simp_rw [hU_eq, Finset.sum_sub_distrib]
    rw [hall_sq, hcross_sq, hcard_part]; ring
  have hray := G.algebraicConnectivity_mul_sum_sq_le hx_sum
  rw [hμ, hx_sq] at hray
  have hF_ge : 2 * κr * a * b * (a + b) ≤ ∑ u : V, ∑ v : V, F u v := by dsimp [κr]; linarith
  have hF_le : ∑ u : V, ∑ v : V, F u v ≤ ∑ u : V, ∑ v : V, U u v :=
    Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ hFU_le u v
  have hFU_sum_eq : ∑ u : V, ∑ v : V, F u v = ∑ u : V, ∑ v : V, U u v :=
    le_antisymm hF_le (hU_sum.symm ▸ hF_ge)
  have hFU_eq : ∀ u v : V, F u v = U u v := fun u v ↦ by
    have hrow := (Finset.sum_eq_sum_iff_of_le
      (fun w _ ↦ Finset.sum_le_sum fun z _ ↦ hFU_le w z)).mp hFU_sum_eq u (Finset.mem_univ u)
    exact (Finset.sum_eq_sum_iff_of_le (fun z _ ↦ hFU_le u z)).mp hrow v (Finset.mem_univ v)
  have hadj : ∀ s ∈ S, ∀ u ∉ S, G.Adj s u := by
    intro s hs u hu
    have hsA : s ∉ A := fun h ↦ Finset.disjoint_left.mp hAS_disj h hs
    have hsB : s ∉ B := fun h ↦ Finset.disjoint_left.mp hBS_disj h hs
    have hncross : ¬ ((s ∈ A ∧ u ∈ B) ∨ (s ∈ B ∧ u ∈ A)) := by simp [hsA, hsB]
    have heq := hFU_eq s u
    simp only [F, U, hncross, ↓reduceIte, hx_S s hs, zero_sub, neg_sq] at heq
    have hxu_pos : 0 < x u ^ 2 := by
      have hu_compl : u ∈ (Sᶜ : Finset V) := Finset.mem_compl.mpr hu
      rw [← hAB_union, Finset.mem_union] at hu_compl
      rcases hu_compl with huA | huB
      · rw [hx_A u huA]; exact sq_pos_of_pos hb_pos
      · rw [hx_B u huB, neg_sq]; exact sq_pos_of_pos ha_pos
    by_contra hnadj
    simp only [hnadj, ↓reduceIte] at heq
    linarith
  let e := joinInduceComplIso hadj
  have hκ_eq : G.vertexConnectivity = (S.card : ℕ∞) := by
    refine le_antisymm hS.vertexConnectivity_le ?_
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp G.vertexConnectivity_ne_top
    have hle_k := algebraicConnectivity_le_of_vertexConnectivity_eq hG_ne_top hk.symm
    rw [hμ] at hle_k
    rw [← hk]
    exact_mod_cast Nat.cast_le.mp hle_k
  have hcard_S : Fintype.card ↑(S : Set V) = S.card := Fintype.card_coe S
  have hcard_Sc := card_compl_coe_finset S
  have : Nonempty ↑(S : Set V) := Fintype.card_pos_iff.mp (hcard_S ▸ hS_pos)
  have : Nontrivial ↑((S : Set V)ᶜ) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hjoin_alg :
      ((G.induce (S : Set V)).join (G.induce ((S : Set V)ᶜ))).algebraicConnectivity =
        (Fintype.card ↑(S : Set V) : ℝ) := by
    rw [← SimpleGraph.Iso.algebraicConnectivity_eq e, hμ, hcard_S]
  have hcond :=
    (algebraicConnectivity_join_eq_card_iff_of_not_connected
      (G.induce (S : Set V)) (G.induce ((S : Set V)ᶜ)) hS.not_connected_induce_compl).mp hjoin_alg
  have hsum_cards :
      (Fintype.card ↑(S : Set V) + Fintype.card ↑((S : Set V)ᶜ) : ℝ) = (Fintype.card V : ℝ) := by
    have hnat : Fintype.card ↑(S : Set V) + Fintype.card ↑((S : Set V)ᶜ) = Fintype.card V := by
      omega
    exact_mod_cast hnat
  rw [hsum_cards, hcard_S] at hcond
  exact ⟨hadj, ⟨e⟩, ⟨hS_pos, hS_add⟩, hκ_eq, hcond⟩

/-- **Kirkland–Molitierno–Neumann–Shader forward join decomposition (`IsDisconnectCut` form)**:
if `G` is connected, `G.algebraicConnectivity = κ`, and `S` is a disconnecting vertex cut of
cardinality `κ`, then every vertex of `S` is adjacent to every vertex outside `S`, `G` decomposes
as `(G.induce S).join (G.induce Sᶜ)`, `1 ≤ κ`, `κ + 2 ≤ |V|`, and
`2 * κ - |V| ≤ (G.induce S).algebraicConnectivity`. -/
theorem kmns_join_of_algebraicConnectivity_eq_vertexConnectivity {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) {κ : ℕ}
    (hμ : G.algebraicConnectivity = (κ : ℝ)) {S : Finset V}
    (hS : IsDisconnectCut G S) (hScard : S.card = κ) :
    (∀ s ∈ S, ∀ u ∉ S, G.Adj s u) ∧
      Nonempty (G ≃g (G.induce (S : Set V)).join (G.induce ((S : Set V)ᶜ))) ∧
      (1 ≤ κ ∧ κ + 2 ≤ Fintype.card V) ∧
      2 * (κ : ℝ) - (Fintype.card V : ℝ) ≤
        (G.induce (S : Set V)).algebraicConnectivity := by
  obtain ⟨hadj, hiso, hbounds, _, hind⟩ :=
    kmns_join_of_algebraicConnectivity_eq_card hconn hS (hScard.symm ▸ hμ)
  rw [hScard] at hbounds hind
  exact ⟨hadj, hiso, hbounds, hind⟩

/-- **Kirkland–Molitierno–Neumann–Shader existential join decomposition**: if `G` is a
non-complete connected graph with `G.vertexConnectivity = κ` and `G.algebraicConnectivity = κ`,
then `G` admits a disconnecting vertex cut `S` of cardinality `κ` decomposing `G` as
`(G.induce S).join (G.induce Sᶜ)` with `G.maxLapEigenvalue = |V|` and
`2 * κ - |V| ≤ (G.induce S).algebraicConnectivity`. -/
theorem kmns_exists_join_of_algebraicConnectivity_eq_vertexConnectivity {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (hG : G ≠ ⊤) {κ : ℕ}
    (hκ : G.vertexConnectivity = (κ : ℕ∞)) (hμ : G.algebraicConnectivity = (κ : ℝ)) :
    1 ≤ κ ∧ κ + 2 ≤ Fintype.card V ∧ G.maxLapEigenvalue = (Fintype.card V : ℝ) ∧
      ∃ S : Finset V, IsDisconnectCut G S ∧ S.card = κ ∧
        (∀ s ∈ S, ∀ u ∉ S, G.Adj s u) ∧
        Nonempty (G ≃g (G.induce (S : Set V)).join (G.induce ((S : Set V)ᶜ))) ∧
        2 * (κ : ℝ) - (Fintype.card V : ℝ) ≤
          (G.induce (S : Set V)).algebraicConnectivity := by
  classical
  obtain ⟨S, hS, hScard⟩ := exists_isDisconnectCut_card_eq_vertexConnectivity hG hκ
  obtain ⟨hadj, ⟨e⟩, ⟨hκ1, hκ2⟩, hind⟩ :=
    kmns_join_of_algebraicConnectivity_eq_vertexConnectivity hconn hμ hS hScard
  have hcard_S : Fintype.card ↑(S : Set V) = S.card := Fintype.card_coe S
  have hcard_Sc := card_compl_coe_finset S
  have : Nonempty ↑(S : Set V) := Fintype.card_pos_iff.mp (by omega)
  have : Nonempty ↑((S : Set V)ᶜ) := Fintype.card_pos_iff.mp (by omega)
  let J := (G.induce (S : Set V)).join (G.induce ((S : Set V)ᶜ))
  have hmax_join : J.maxLapEigenvalue = (Fintype.card V : ℝ) := by
    dsimp [J]
    rw [maxLapEigenvalue_join, Fintype.card_coe, hcard_Sc]
    have hnat : S.card + (Fintype.card V - S.card) = Fintype.card V := by omega
    exact_mod_cast hnat
  have hmax_G : G.maxLapEigenvalue = (Fintype.card V : ℝ) := by
    have heig := Iso.lapMatrixEigenvalues_eq e
    have : Nonempty V := hconn.nonempty
    have : Nonempty (↑(S : Set V) ⊕ ↑((S : Set V)ᶜ)) := ⟨Sum.inl ‹Nonempty ↑(S : Set V)›.some⟩
    rw [J.maxLapEigenvalue_def] at hmax_join
    rw [G.maxLapEigenvalue_def]
    simp only [Fintype.card_pos, ↓reduceDIte] at hmax_join ⊢
    have h0 := congr_fun heig ⟨0, Fintype.card_pos⟩
    rw [lapMatrixEigenvalues_def, lapMatrixEigenvalues_def] at h0
    exact h0.trans hmax_join
  exact ⟨hκ1, hκ2, hmax_G, S, hS, hScard, hadj, ⟨e⟩, hind⟩

/-- **Kirkland–Molitierno–Neumann–Shader converse join characterization**: if `G ≃g G₁.join G₂`
where `W₁` is nonempty, `W₂` is nontrivial, `G₂` is disconnected, and
`2 * |W₁| - |V| ≤ G₁.algebraicConnectivity`, then `G` is connected and non-complete,
`G.algebraicConnectivity = |W₁|`, and `G.vertexConnectivity = |W₁|`. -/
theorem kmns_algebraicConnectivity_and_vertexConnectivity_of_join {V W₁ W₂ : Type*}
    [Fintype V] [Fintype W₁] [Nonempty W₁] [Nontrivial W₂]
    {G : SimpleGraph V} (G₁ : SimpleGraph W₁) (G₂ : SimpleGraph W₂)
    (hdisc : ¬ G₂.Connected)
    (hG₁ : 2 * (Fintype.card W₁ : ℝ) - (Fintype.card V : ℝ) ≤ G₁.algebraicConnectivity)
    (e : G ≃g G₁.join G₂) :
    G.Connected ∧ G ≠ ⊤ ∧
      G.algebraicConnectivity = (Fintype.card W₁ : ℝ) ∧
      G.vertexConnectivity = (Fintype.card W₁ : ℕ∞) := by
  have : Finite W₂ :=
    Finite.of_injective (fun w : W₂ ↦ e.symm (Sum.inr w))
      (e.symm.injective.comp Sum.inr_injective)
  let _ : Fintype W₂ := Fintype.ofFinite W₂
  have hcardV : Fintype.card V = Fintype.card W₁ + Fintype.card W₂ := by
    rw [Fintype.card_congr e.toEquiv, Fintype.card_sum]
  have hconn : G.Connected := e.symm.connected_iff.mp (connected_join G₁ G₂)
  have hne_top : G ≠ ⊤ := by
    intro htop
    have hnpre : ¬ G₂.Preconnected := fun hp ↦ hdisc ⟨hp⟩
    obtain ⟨w₁, w₂, hnreach⟩ : ∃ w₁ w₂ : W₂, ¬ G₂.Reachable w₁ w₂ := by
      by_contra hall; push Not at hall; exact hnpre hall
    have hw_ne : w₁ ≠ w₂ := fun heq ↦ hnreach (heq ▸ Reachable.refl w₁)
    have hnadj : ¬ G₂.Adj w₁ w₂ := fun hadj ↦ hnreach hadj.reachable
    have hv_ne : e.symm (Sum.inr w₁) ≠ e.symm (Sum.inr w₂) :=
      e.symm.injective.ne (Sum.inr_injective.ne hw_ne)
    have hG_top_adj : ∀ a b : V, G.Adj a b ↔ a ≠ b := fun a b ↦ by rw [htop]; rfl
    have hadj_G : G.Adj (e.symm (Sum.inr w₁)) (e.symm (Sum.inr w₂)) :=
      (hG_top_adj _ _).mpr hv_ne
    have hadj_join : (G₁.join G₂).Adj (Sum.inr w₁) (Sum.inr w₂) := by
      simpa using e.symm.map_adj_iff.mp hadj_G
    exact hnadj (join_adj_inr.mp hadj_join)
  have halg : G.algebraicConnectivity = (Fintype.card W₁ : ℝ) := by
    rw [SimpleGraph.Iso.algebraicConnectivity_eq e]
    refine (algebraicConnectivity_join_eq_card_iff_of_not_connected G₁ G₂ hdisc).mpr ?_
    have hsum_cast : (Fintype.card W₁ + Fintype.card W₂ : ℝ) = (Fintype.card V : ℝ) := by
      rw [hcardV, Nat.cast_add]
    rwa [hsum_cast]
  let S_inl : Finset (W₁ ⊕ W₂) := Finset.univ.map Function.Embedding.inl
  have hS_inl_card : S_inl.card = Fintype.card W₁ := by simp [S_inl]
  have hS_inl_add : S_inl.card + 2 ≤ Fintype.card (W₁ ⊕ W₂) := by
    rw [hS_inl_card, Fintype.card_sum]
    have hW₂ : 2 ≤ Fintype.card W₂ := Fintype.one_lt_card
    omega
  have hS_inl_disc : ¬ ((G₁.join G₂).induce ((S_inl : Set (W₁ ⊕ W₂))ᶜ)).Connected :=
    fun hc ↦ hdisc ((induceComplInlJoinIso G₁ G₂).connected_iff.mp hc)
  have hS_inl_cut : IsDisconnectCut (G₁.join G₂) S_inl :=
    (isDisconnectCut_iff_not_connected_induce_compl hS_inl_add).mpr hS_inl_disc
  have hvconn_le : G.vertexConnectivity ≤ (Fintype.card W₁ : ℕ∞) := by
    rw [← e.vertexConnectivity_eq, ← hS_inl_card]
    exact hS_inl_cut.vertexConnectivity_le
  have hvconn_ge : (Fintype.card W₁ : ℕ∞) ≤ G.vertexConnectivity := by
    obtain ⟨κ, hκ⟩ := ENat.ne_top_iff_exists.mp G.vertexConnectivity_ne_top
    have hle := algebraicConnectivity_le_of_vertexConnectivity_eq hne_top hκ.symm
    rw [halg] at hle
    rw [← hκ]
    exact_mod_cast Nat.cast_le.mp hle
  exact ⟨hconn, hne_top, halg, le_antisymm hvconn_le hvconn_ge⟩

/-! ### 3. Disjoint Cut-Set Cardinality Bounds -/

private lemma sum_sq_lapMatrix_sub_shift_le_of_sum_eq_zero {V : Type*} [Fintype V]
    [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {y : V → ℝ} (hy : ∑ v : V, y v = 0) :
    let m := (G.maxLapEigenvalue + G.algebraicConnectivity) / 2
    let r := (G.maxLapEigenvalue - G.algebraicConnectivity) / 2
    ∑ v : V, ((G.lapMatrix ℝ *ᵥ y) v - m * y v) ^ 2 ≤ r ^ 2 * ∑ v : V, y v ^ 2 := by
  intro m r
  let hH := G.isHermitian_lapMatrix ℝ
  let q := hH.eigenvectorBasis
  let x : EuclideanSpace ℝ V := WithLp.toLp 2 y
  let w : EuclideanSpace ℝ V := WithLp.toLp 2 (G.lapMatrix ℝ *ᵥ y) - m • x
  have hpos_card : 0 < Fintype.card V := Fintype.card_pos
  have hrepr_L : ∀ i : V,
      q.repr (WithLp.toLp 2 (G.lapMatrix ℝ *ᵥ y)) i = hH.eigenvalues i * q.repr x i := fun i ↦ by
    rw [q.repr_apply_apply, q.repr_apply_apply]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, x]
    rw [dotProduct_comm, ← (G.isSymm_lapMatrix ℝ).dotProduct_mulVec_comm,
      hH.mulVec_eigenvectorBasis, dotProduct_smul, smul_eq_mul]
  have hx_norm : ∑ v : V, y v ^ 2 = ∑ i : V, (q.repr x i) ^ 2 := by
    calc ∑ v : V, y v ^ 2 = ‖x‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]; simp [x, Real.norm_eq_abs, sq_abs]
      _ = ‖q.repr x‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map]
      _ = ∑ i : V, (q.repr x i) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  have hw_norm :
      ∑ v : V, ((G.lapMatrix ℝ *ᵥ y) v - m * y v) ^ 2 =
        ∑ i : V, (hH.eigenvalues i - m) ^ 2 * (q.repr x i) ^ 2 := by
    have hw_sq : ∑ v : V, ((G.lapMatrix ℝ *ᵥ y) v - m * y v) ^ 2 = ‖w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [w, x, Real.norm_eq_abs, sq_abs]
    rw [hw_sq, ← LinearIsometryEquiv.norm_map q.repr, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, w, map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, hrepr_L]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hw_norm, hx_norm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hlam0 : hH.eigenvalues i = 0
  · have heig0 : G.lapMatrix ℝ *ᵥ ⇑(q i) = 0 := by
      rw [hH.mulVec_eigenvectorBasis i, hlam0, zero_smul]
    have hconst := (G.lapMatrix_mulVec_eq_zero_iff_forall_reachable).mp heig0
    obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
    have hall : ∀ v : V, (q i) v = (q i) v₀ := fun v ↦ hconst v v₀ (hconn v v₀)
    have hrepr0 : q.repr x i = 0 := by
      rw [q.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      simp only [dotProduct, x, hall, ← Finset.sum_mul, hy, zero_mul]
    simp [hrepr0]
  · have hqi_sum : ∑ v : V, (q i) v = 0 := by
      have h1 : (1 : V → ℝ) ⬝ᵥ (G.lapMatrix ℝ *ᵥ ⇑(q i)) = 0 := by
        rw [← (G.isSymm_lapMatrix ℝ).dotProduct_mulVec_comm, G.lapMatrix_mulVec_one_eq_zero ℝ,
          dotProduct_zero]
      rw [hH.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul] at h1
      have hsum_eq : (1 : V → ℝ) ⬝ᵥ ⇑(q i) = ∑ v : V, (q i) v := by simp [dotProduct]
      rw [hsum_eq] at h1
      exact (mul_eq_zero.mp h1).resolve_left hlam0
    have hqi_ne : (⇑(q i) : V → ℝ) ≠ 0 := fun h0 ↦ by
      have hnorm : ‖q i‖ = 1 := q.orthonormal.1 i
      have h0' : q i = 0 := PiLp.ext fun v ↦ congr_fun h0 v
      simp [h0'] at hnorm
    have hge_alg : G.algebraicConnectivity ≤ hH.eigenvalues i :=
      G.algebraicConnectivity_le_of_eigenvector hqi_ne hqi_sum (hH.mulVec_eigenvectorBasis i)
    have hle_max : hH.eigenvalues i ≤ G.maxLapEigenvalue := by
      rw [G.maxLapEigenvalue_def, dite_eq_left_of_eq_true (eq_true hpos_card)]
      exact hH.eigenvalues₀_antitone (Nat.zero_le _)
    have habs : |hH.eigenvalues i - m| ≤ r := by
      rw [abs_le]; dsimp [m, r]; exact ⟨by linarith, by linarith⟩
    have hsq_le : (hH.eigenvalues i - m) ^ 2 ≤ r ^ 2 := by
      rw [← sq_abs (hH.eigenvalues i - m)]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    exact mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)

private lemma prod_bound_and_eq_of_le {m r x y u v : ℝ}
    (hm : 0 < m) (hr : 0 < r) (hx : 0 < x) (hy : 0 < y) (hu : 0 < u)
    (hcore : m ^ 2 * (x * y) ≤ r ^ 2 * (u * v))
    (hxv_le_yu : x * v ≤ y * u) :
    m * x ≤ r * u ∧ (m * x = r * u → x * v = y * u) := by
  have hc : 0 < r ^ 2 * u := mul_pos (sq_pos_of_pos hr) hu
  have hmid : m ^ 2 * x ^ 2 * y ≤ (r ^ 2 * u) * (x * v) := by
    have h := mul_le_mul_of_nonneg_right hcore hx.le
    linarith
  have htop : (r ^ 2 * u) * (x * v) ≤ (r ^ 2 * u) * (y * u) :=
    mul_le_mul_of_nonneg_left hxv_le_yu hc.le
  have hsq : (m * x) ^ 2 ≤ (r * u) ^ 2 := by
    have hcomb : y * (m * x) ^ 2 ≤ y * (r * u) ^ 2 := by linarith
    exact le_of_mul_le_mul_left hcomb hy
  refine ⟨by nlinarith [mul_pos hm hx, mul_pos hr hu], fun hmx ↦ ?_⟩
  have hsq_eq : m ^ 2 * x ^ 2 * y = (r ^ 2 * u) * (y * u) := by
    linear_combination (m * x + r * u) * y * hmx
  exact mul_left_cancel₀ hc.ne' (by linarith)

/-- **Spectral cardinality bounds for separated disconnecting cuts**: if `G` is connected, `S` is a
disconnecting vertex cut of `G`, and `Sᶜ` partitions into disjoint vertex finsets `X` and `Y`
with `X.card ≤ Y.card` and no edges crossing between `X` and `Y` (`G.interedges X Y = ∅`), then:
1. `X.card ≤ (μ₁ - μ_{n-1}) / (2 * μ₁) * |V|`, with equality only if `X.card = Y.card`;
2. `2 * μ_{n-1} / (μ₁ - μ_{n-1}) * X.card ≤ S.card`, with equality only if `X.card = Y.card`. -/
theorem disjoint_cut_card_bounds {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    {S X Y : Finset V} (hS : IsDisconnectCut G S) (hunion : X ∪ Y = Sᶜ)
    (hdisj : Disjoint X Y) (hXY : X.card ≤ Y.card) (hsep : G.interedges X Y = ∅) :
    (X.card : ℝ) ≤
        (G.maxLapEigenvalue - G.algebraicConnectivity) / (2 * G.maxLapEigenvalue) *
          (Fintype.card V : ℝ) ∧
      ((G.maxLapEigenvalue - G.algebraicConnectivity) / (2 * G.maxLapEigenvalue) *
          (Fintype.card V : ℝ) = (X.card : ℝ) → X.card = Y.card) ∧
      2 * G.algebraicConnectivity / (G.maxLapEigenvalue - G.algebraicConnectivity) *
          (X.card : ℝ) ≤ (S.card : ℝ) ∧
      ((S.card : ℝ) =
          2 * G.algebraicConnectivity / (G.maxLapEigenvalue - G.algebraicConnectivity) *
            (X.card : ℝ) → X.card = Y.card) := by
  have hS_add : S.card + 2 ≤ Fintype.card V := hS.card_add_two_le
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hG_ne_top : G ≠ ⊤ := exists_isDisconnectCut_iff_ne_top.mp ⟨S, hS⟩
  have hμ_pos : 0 < G.algebraicConnectivity := (G.algebraicConnectivity_pos_iff_connected).mpr hconn
  have hlt : G.algebraicConnectivity < G.maxLapEigenvalue :=
    algebraicConnectivity_lt_maxLapEigenvalue hconn hG_ne_top
  set μ₁ : ℝ := G.maxLapEigenvalue
  set μ₂ : ℝ := G.algebraicConnectivity
  have hmax_pos : 0 < μ₁ := hμ_pos.trans hlt
  have hgap_pos : 0 < μ₁ - μ₂ := sub_pos.mpr hlt
  have hs_pos : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (hS.card_pos_of_connected hconn)
  have hn_pos : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rcases X.eq_empty_or_nonempty with rfl | hX_ne
  · have hb1_pos : 0 < (μ₁ - μ₂) / (2 * μ₁) * (Fintype.card V : ℝ) := by positivity
    simp only [Finset.card_empty, Nat.cast_zero, mul_zero]
    exact ⟨hb1_pos.le, fun heq ↦ absurd heq hb1_pos.ne', hs_pos.le, fun heq ↦ absurd heq hs_pos.ne'⟩
  · set n : ℝ := (Fintype.card V : ℝ)
    set x : ℝ := (X.card : ℝ)
    set y : ℝ := (Y.card : ℝ)
    set s : ℝ := (S.card : ℝ)
    have hx_pos : 0 < x := Nat.cast_pos.mpr hX_ne.card_pos
    have hxy_le : x ≤ y := Nat.cast_le.mpr hXY
    have hy_pos : 0 < y := hx_pos.trans_le hxy_le
    have hsum_real : x + y + s = n := by
      have hsum_nat : X.card + Y.card + S.card = Fintype.card V := by
        have hc1 : X.card + Y.card = (Sᶜ : Finset V).card := by
          rw [← hunion, Finset.card_union_of_disjoint hdisj]
        have hc2 := Finset.card_compl S
        omega
      dsimp [x, y, s, n]
      exact_mod_cast hsum_nat
    let indX : V → ℝ := fun v ↦ if v ∈ X then 1 else 0
    let indY : V → ℝ := fun v ↦ if v ∈ Y then 1 else 0
    let gX : V → ℝ := fun v ↦ n * indX v - x
    let gY : V → ℝ := fun v ↦ n * indY v - y
    have hindX_sum : ∑ v : V, indX v = x := by simp [indX, x, Finset.sum_ite_mem]
    have hindY_sum : ∑ v : V, indY v = y := by simp [indY, y, Finset.sum_ite_mem]
    have hgY_sum : ∑ v : V, gY v = 0 := by
      simp only [gY, Finset.sum_sub_distrib, ← Finset.mul_sum, hindY_sum, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      ring
    have hgX_sq : ∑ v : V, gX v ^ 2 = n * x * (n - x) := by
      have hindX_sq : ∀ v : V, indX v ^ 2 = indX v := fun v ↦ by
        by_cases hv : v ∈ X <;> simp [indX, hv]
      have hterm : ∀ v : V, gX v ^ 2 = (n ^ 2 - 2 * n * x) * indX v + x ^ 2 := fun v ↦ by
        dsimp [gX]; linear_combination n ^ 2 * hindX_sq v
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hindX_sum, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      ring
    have hgY_sq : ∑ v : V, gY v ^ 2 = n * y * (n - y) := by
      have hindY_sq : ∀ v : V, indY v ^ 2 = indY v := fun v ↦ by
        by_cases hv : v ∈ Y <;> simp [indY, hv]
      have hterm : ∀ v : V, gY v ^ 2 = (n ^ 2 - 2 * n * y) * indY v + y ^ 2 := fun v ↦ by
        dsimp [gY]; linear_combination n ^ 2 * hindY_sq v
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hindY_sum, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      ring
    have hgXY_dot : gX ⬝ᵥ gY = -(n * x * y) := by
      have hind_orth : ∀ v : V, indX v * indY v = 0 := fun v ↦ by
        by_cases hv : v ∈ X
        · simp [indX, indY, hv, Finset.disjoint_left.mp hdisj hv]
        · simp [indX, hv]
      have hterm : ∀ v : V, gX v * gY v = -(n * y) * indX v - (n * x) * indY v + x * y := fun v ↦ by
        dsimp [gX, gY]; linear_combination n ^ 2 * hind_orth v
      simp only [dotProduct]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hindX_sum, hindY_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    have hL_const : ∀ c : ℝ, G.lapMatrix ℝ *ᵥ Function.const V c = 0 := fun c ↦ by
      have hc : Function.const V c = c • (1 : V → ℝ) := funext fun _ ↦ by simp
      rw [hc, Matrix.mulVec_smul, G.lapMatrix_mulVec_one_eq_zero ℝ, smul_zero]
    have hgX_L_gY : gX ⬝ᵥ (G.lapMatrix ℝ *ᵥ gY) = 0 := by
      have hgY_eq : gY = n • indY - Function.const V y := funext fun _ ↦ rfl
      have hgX_eq : gX = n • indX - Function.const V x := funext fun _ ↦ rfl
      have hconst_L : Function.const V x ⬝ᵥ (G.lapMatrix ℝ *ᵥ (n • indY)) = 0 := by
        rw [← (G.isSymm_lapMatrix ℝ).dotProduct_mulVec_comm, hL_const, dotProduct_zero]
      rw [hgY_eq, Matrix.mulVec_sub, hL_const, sub_zero, hgX_eq, sub_dotProduct, hconst_L, sub_zero,
        Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      suffices hind_zero : indX ⬝ᵥ (G.lapMatrix ℝ *ᵥ indY) = 0 by rw [hind_zero]; ring
      simp only [dotProduct]
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      by_cases hu : u ∈ X
      · have huY : u ∉ Y := Finset.disjoint_left.mp hdisj hu
        rw [G.lapMatrix_mulVec_apply]
        have hnb0 : ∑ w ∈ G.neighborFinset u, indY w = 0 := Finset.sum_eq_zero fun w hw ↦ by
          have hadj : G.Adj u w := (G.mem_neighborFinset u w).mp hw
          have hwY : w ∉ Y := fun hwY ↦ Finset.notMem_empty _
            (hsep ▸ G.mk_mem_interedges_iff.mpr ⟨hu, hwY, hadj⟩)
          simp [indY, hwY]
        simp [indY, huY, hnb0]
      · simp [indX, hu]
    let m : ℝ := (μ₁ + μ₂) / 2
    let r : ℝ := (μ₁ - μ₂) / 2
    have hm_pos : 0 < m := by dsimp [m]; positivity
    have hr_pos : 0 < r := by dsimp [r]; positivity
    let z : V → ℝ := fun v ↦ (G.lapMatrix ℝ *ᵥ gY) v - m * gY v
    have hxz_dot : ∑ v : V, gX v * z v = m * n * x * y := by
      have hpt : ∀ v : V, gX v * z v = gX v * (G.lapMatrix ℝ *ᵥ gY) v - m * (gX v * gY v) :=
        fun _ ↦ by dsimp [z]; ring
      simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
      change gX ⬝ᵥ (G.lapMatrix ℝ *ᵥ gY) - m * (gX ⬝ᵥ gY) = m * n * x * y
      rw [hgX_L_gY, hgXY_dot]; ring
    have hz_sq : ∑ v : V, z v ^ 2 ≤ r ^ 2 * (n * y * (n - y)) := by
      have hshift := sum_sq_lapMatrix_sub_shift_le_of_sum_eq_zero hconn hgY_sum
      rwa [hgY_sq] at hshift
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ gX z
    rw [hxz_dot, hgX_sq] at hcs
    have hnx_pos : 0 < n - x := by linarith
    have hcs_le : (m * n * x * y) ^ 2 ≤ (n * x * (n - x)) * (r ^ 2 * (n * y * (n - y))) :=
      hcs.trans (mul_le_mul_of_nonneg_left hz_sq (by positivity))
    have hcore : m ^ 2 * (x * y) ≤ r ^ 2 * ((n - x) * (n - y)) := by
      have hfac : (n ^ 2 * x * y) * (m ^ 2 * (x * y)) ≤
          (n ^ 2 * x * y) * (r ^ 2 * ((n - x) * (n - y))) := by linarith
      exact le_of_mul_le_mul_left hfac (by positivity)
    obtain ⟨hlin1, himp1⟩ :=
      prod_bound_and_eq_of_le hm_pos hr_pos hx_pos hy_pos hnx_pos hcore (by nlinarith)
    have hcore2 : m ^ 2 * (x * y) ≤ r ^ 2 * ((x + s) * (y + s)) := by
      have hnx_eq : n - x = y + s := by linarith
      have hny_eq : n - y = x + s := by linarith
      rw [hnx_eq, hny_eq] at hcore; linarith
    obtain ⟨hlin2, himp2⟩ :=
      prod_bound_and_eq_of_le hm_pos hr_pos hx_pos hy_pos (by positivity : 0 < x + s) hcore2
        (by nlinarith)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      dsimp [m, r] at hlin1; linarith
    · intro heq
      have h2max : 0 < 2 * μ₁ := by positivity
      have hmul_eq : (μ₁ - μ₂) * n = x * (2 * μ₁) :=
        (div_eq_iff h2max.ne').mp (by rwa [div_mul_eq_mul_div] at heq)
      have hprod := himp1 (by dsimp [m, r]; linarith)
      have hnx_ny : n * x = n * y := by linear_combination hprod
      have hxy_real : x = y := mul_left_cancel₀ hn_pos.ne' hnx_ny
      exact Nat.cast_injective hxy_real
    · rw [div_mul_eq_mul_div, div_le_iff₀ hgap_pos]
      dsimp [m, r] at hlin2; linarith
    · intro heq
      have hmul_eq : 2 * μ₂ * x = s * (μ₁ - μ₂) :=
        (div_eq_iff hgap_pos.ne').mp (by rw [div_mul_eq_mul_div] at heq; exact heq.symm)
      have hprod := himp2 (by dsimp [m, r]; linarith)
      have hsx_sy : s * x = s * y := by linear_combination hprod
      have hxy_real : x = y := mul_left_cancel₀ hs_pos.ne' hsx_sy
      exact Nat.cast_injective hxy_real

/-- Equality in the first bound of `disjoint_cut_card_bounds` (oriented with `X.card` on the left)
forces `X.card = Y.card`. -/
theorem disjoint_cut_card_eq_first_imp_card_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    {S X Y : Finset V} (hS : IsDisconnectCut G S) (hunion : X ∪ Y = Sᶜ)
    (hdisj : Disjoint X Y) (hXY : X.card ≤ Y.card) (hsep : G.interedges X Y = ∅)
    (heq : (X.card : ℝ) =
      (G.maxLapEigenvalue - G.algebraicConnectivity) / (2 * G.maxLapEigenvalue) *
        (Fintype.card V : ℝ)) :
    X.card = Y.card :=
  (disjoint_cut_card_bounds hconn hS hunion hdisj hXY hsep).2.1 heq.symm

/-- Equality in the second bound of `disjoint_cut_card_bounds` (oriented with `S.card` on the
right) forces `X.card = Y.card`. -/
theorem disjoint_cut_card_eq_second_imp_card_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    {S X Y : Finset V} (hS : IsDisconnectCut G S) (hunion : X ∪ Y = Sᶜ)
    (hdisj : Disjoint X Y) (hXY : X.card ≤ Y.card) (hsep : G.interedges X Y = ∅)
    (heq : 2 * G.algebraicConnectivity / (G.maxLapEigenvalue - G.algebraicConnectivity) *
      (X.card : ℝ) = (S.card : ℝ)) :
    X.card = Y.card :=
  (disjoint_cut_card_bounds hconn hS hunion hdisj hXY hsep).2.2.2 heq.symm

/-! ### 4. Component-Partition Helper Above Half the Component Count -/

private lemma exists_finset_sum_ge_half_and_le_compl {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c : ι → ℕ} (hω : 2 ≤ Fintype.card ι) (hpos : ∀ i, 0 < c i)
    (hgt : Fintype.card ι + 1 ≤ ∑ i, c i) :
    ∃ I : Finset ι, Fintype.card ι ≤ 2 * ∑ i ∈ I, c i ∧ ∑ i ∈ I, c i ≤ ∑ i ∈ Iᶜ, c i := by
  let ω := Fintype.card ι
  let total := ∑ i, c i
  have hle_iff : ∀ I : Finset ι, ∑ i ∈ I, c i ≤ ∑ i ∈ Iᶜ, c i ↔ 2 * ∑ i ∈ I, c i ≤ total := by
    intro I
    have hsplit : ∑ i ∈ I, c i + ∑ i ∈ Iᶜ, c i = total := Finset.sum_add_sum_compl I c
    omega
  by_cases hlt2 : total < 2 * ω
  · let ℓ : ℕ := (ω + 1) / 2
    obtain ⟨I, hI_sum⟩ := exists_subset_sum_eq hpos hlt2 (by omega : ℓ ≤ total)
    refine ⟨I, ?_, (hle_iff I).mpr ?_⟩ <;> omega
  · by_cases hbig : ∃ i₀ : ι, total ≤ 2 * c i₀
    · obtain ⟨i₀, hi₀⟩ := hbig
      let I : Finset ι := ({i₀} : Finset ι)ᶜ
      have hIc : Iᶜ = {i₀} := compl_compl _
      have hI_card : I.card = ω - 1 := by
        dsimp [I, ω]; rw [Finset.card_compl, Finset.card_singleton]
      have hI_ge : ω - 1 ≤ ∑ i ∈ I, c i := by
        calc ω - 1 = ∑ _i ∈ I, 1 := by simp [hI_card]
          _ ≤ ∑ i ∈ I, c i := Finset.sum_le_sum fun i _ ↦ hpos i
      have hsum_split : ∑ i ∈ I, c i + c i₀ = total := by
        have h := Finset.sum_add_sum_compl I c
        rwa [hIc, Finset.sum_singleton] at h
      exact ⟨I, by omega, (hle_iff I).mpr (by omega)⟩
    · push Not at hbig
      let valid : Finset (Finset ι) := Finset.univ.filter fun J ↦ 2 * ∑ i ∈ J, c i ≤ total
      obtain ⟨I, hI_mem, hI_max⟩ := valid.exists_max_image Finset.card ⟨∅, by simp [valid]⟩
      have hI_le : 2 * ∑ i ∈ I, c i ≤ total := (Finset.mem_filter.mp hI_mem).2
      have hI_ne_univ : I ≠ Finset.univ := fun huniv ↦ by
        rw [huniv] at hI_le; change 2 * total ≤ total at hI_le; omega
      obtain ⟨k, hk_notMem⟩ : ∃ k : ι, k ∉ I := by
        by_contra hall; push Not at hall
        exact hI_ne_univ (Finset.eq_univ_iff_forall.mpr hall)
      have hins_notMem : insert k I ∉ valid := fun hins ↦ by
        have hcard_le := hI_max (insert k I) hins
        rw [Finset.card_insert_of_notMem hk_notMem] at hcard_le; omega
      have hins_gt : total < 2 * (c k + ∑ i ∈ I, c i) := by
        simp only [valid, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hins_notMem
        rwa [Finset.sum_insert hk_notMem] at hins_notMem
      by_cases hI_half : ω ≤ 2 * ∑ i ∈ I, c i
      · exact ⟨I, hI_half, (hle_iff I).mpr hI_le⟩
      · have hk_half : ω ≤ 2 * c k := by omega
        have hk_lt : 2 * c k < total := hbig k
        exact ⟨{k}, by simpa using hk_half,
          (hle_iff {k}).mpr (by simp only [Finset.sum_singleton]; omega)⟩

/-- If `S` is a disconnecting vertex cut of `G` and `compCount G S + 1 ≤ (Sᶜ).card` (so at least
one connected component of `G - S` has size at least `2`), then `Sᶜ` can be partitioned into
disjoint vertex finsets `X` and `Y` with no crossing edges (`G.interedges X Y = ∅`),
`compCount G S / 2 ≤ X.card`, and `X.card ≤ Y.card`. -/
theorem exists_component_bipartition_ge_half_of_card_compl_gt {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    (hS : IsDisconnectCut G S) (hgt : compCount G S + 1 ≤ (Sᶜ : Finset V).card) :
    ∃ X Y : Finset V,
      X ∪ Y = Sᶜ ∧
      Disjoint X Y ∧
      G.interedges X Y = ∅ ∧
      (compCount G S : ℝ) / 2 ≤ (X.card : ℝ) ∧
      X.card ≤ Y.card := by
  classical
  have hω_eq : compCount G S = Fintype.card (G.induce ((S : Set V)ᶜ)).ConnectedComponent :=
    compCount_eq_fintype_card G S
  have hω2 : 2 ≤ Fintype.card (G.induce ((S : Set V)ᶜ)).ConnectedComponent :=
    hω_eq ▸ isDisconnectCut_iff.mp hS
  have hsum_gt :
      Fintype.card (G.induce ((S : Set V)ᶜ)).ConnectedComponent + 1 ≤
        ∑ c : (G.induce ((S : Set V)ᶜ)).ConnectedComponent, (compVerts G S c).card := by
    rwa [sum_card_compVerts_eq_card_compl, ← hω_eq]
  obtain ⟨I, hI_half, hI_le⟩ :=
    exists_finset_sum_ge_half_and_le_compl hω2 (card_compVerts_pos G S) hsum_gt
  obtain ⟨hunion, hdisj, hsep, hX_card, hY_card⟩ :=
    biUnion_compVerts_partition G S I (Iᶜ) disjoint_compl_right
      (fun c ↦ by by_cases hc : c ∈ I <;> simp [hc])
  refine ⟨I.biUnion (compVerts G S), (Iᶜ : Finset _).biUnion (compVerts G S),
    hunion, hdisj, hsep, ?_, hX_card.symm ▸ hY_card.symm ▸ hI_le⟩
  have hnat : compCount G S ≤ 2 * (I.biUnion (compVerts G S)).card := by rwa [hω_eq, hX_card]
  have hreal : (compCount G S : ℝ) ≤ 2 * ((I.biUnion (compVerts G S)).card : ℝ) := by
    exact_mod_cast hnat
  linarith

/-! ### 5. Gu–Haemers Toughness Bounds and Equality-Case Extractions -/

/-- **Gu–Haemers first Laplacian toughness bound (`realToughness` form)**: for every nontrivial
connected non-complete finite simple graph `G`,
`μ₁ * μ_{n-1} / (|V| * (μ₁ - δ)) ≤ realToughness G`. -/
theorem realToughness_ge_gu_haemers_first {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hG : G ≠ ⊤) :
    G.maxLapEigenvalue * G.algebraicConnectivity /
        ((Fintype.card V : ℝ) * (G.maxLapEigenvalue - (G.minDegree : ℝ))) ≤
      realToughness G := by
  have hbot : G ≠ ⊥ := ne_bot_of_connected_nontrivial hconn
  obtain ⟨hmax_pos, hgn⟩ := G.indepNum_le_godsil_newman_bound hbot
  have hgap_pos : 0 < G.maxLapEigenvalue - (G.minDegree : ℝ) :=
    sub_pos.mpr (minDegree_lt_maxLapEigenvalue hbot)
  have hn_pos : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let D : ℝ := (Fintype.card V : ℝ) * (G.maxLapEigenvalue - (G.minDegree : ℝ)) / G.maxLapEigenvalue
  have hD_pos : 0 < D := by positivity
  refine (le_realToughness_iff hG).mpr fun S hS ↦ ?_
  have hω_pos : 0 < (compCount G S : ℝ) := Nat.cast_pos.mpr hS.compCount_pos
  have hω_le_D : (compCount G S : ℝ) ≤ D :=
    (Nat.cast_le.mpr (compCount_le_indepNum G S)).trans hgn
  have halg_le : G.algebraicConnectivity ≤ (S.card : ℝ) :=
    algebraicConnectivity_le_card_of_isDisconnectCut hS
  have hrewrite :
      G.maxLapEigenvalue * G.algebraicConnectivity /
          ((Fintype.card V : ℝ) * (G.maxLapEigenvalue - (G.minDegree : ℝ))) =
        G.algebraicConnectivity / D := by
    dsimp [D]; field_simp [hmax_pos.ne', hn_pos.ne', hgap_pos.ne']
  rw [hrewrite]
  exact (div_le_div_of_nonneg_right halg_le hD_pos.le).trans
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hω_pos hω_le_D)

/-- **Gu–Haemers first Laplacian toughness bound (`toughness` form)**: for every nontrivial
connected finite simple graph `G` (including complete graphs where `G.toughness = ⊤`),
`((μ₁ * μ_{n-1} / (|V| * (μ₁ - δ)) : ℝ) : EReal) ≤ G.toughness`. -/
theorem toughness_ge_gu_haemers_first {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) :
    ((G.maxLapEigenvalue * G.algebraicConnectivity /
        ((Fintype.card V : ℝ) * (G.maxLapEigenvalue - (G.minDegree : ℝ))) : ℝ) : EReal) ≤
      G.toughness := by
  by_cases hG : G = ⊤
  · have ht : G.toughness = ⊤ := hG ▸ toughness_top
    rw [ht]; exact le_top
  · rw [toughness_eq_coe_realToughness hG, EReal.coe_le_coe_iff]
    exact realToughness_ge_gu_haemers_first hconn hG

/-- Equality extraction for the first Gu–Haemers bound on `realToughness`: if `G ≠ ⊤` attains
`realToughness G = μ₁ * μ_{n-1} / (|V| * (μ₁ - δ))` and `S` is any disconnecting vertex cut
attaining `realToughness G`, then `S.card = G.algebraicConnectivity`,
`G.vertexConnectivity = S.card`, `compCount G S = G.indepNum`, and
`G.indepNum = |V| * (μ₁ - δ) / μ₁`. -/
theorem realToughness_eq_gu_haemers_first_imp {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hG : G ≠ ⊤)
    (hr : realToughness G =
      G.maxLapEigenvalue * G.algebraicConnectivity /
        ((Fintype.card V : ℝ) * (G.maxLapEigenvalue - (G.minDegree : ℝ))))
    {S : Finset V} (hS : IsDisconnectCut G S)
    (hS_eq : realToughness G = (S.card : ℝ) / (compCount G S : ℝ)) :
    (S.card : ℝ) = G.algebraicConnectivity ∧
      G.vertexConnectivity = (S.card : ℕ∞) ∧
      (compCount G S : ℝ) = (G.indepNum : ℝ) ∧
      (G.indepNum : ℝ) =
        (Fintype.card V : ℝ) * (G.maxLapEigenvalue - (G.minDegree : ℝ)) / G.maxLapEigenvalue := by
  have hbot : G ≠ ⊥ := ne_bot_of_connected_nontrivial hconn
  obtain ⟨hmax_pos, hgn⟩ := G.indepNum_le_godsil_newman_bound hbot
  have hgap_pos : 0 < G.maxLapEigenvalue - (G.minDegree : ℝ) :=
    sub_pos.mpr (minDegree_lt_maxLapEigenvalue hbot)
  have hn_pos : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have halg_pos : 0 < G.algebraicConnectivity :=
    (G.algebraicConnectivity_pos_iff_connected).mpr hconn
  let D : ℝ := (Fintype.card V : ℝ) * (G.maxLapEigenvalue - (G.minDegree : ℝ)) / G.maxLapEigenvalue
  have hD_pos : 0 < D := by positivity
  have hω_pos : 0 < (compCount G S : ℝ) := Nat.cast_pos.mpr hS.compCount_pos
  obtain ⟨κ, hκ⟩ := ENat.ne_top_iff_exists.mp G.vertexConnectivity_ne_top
  have halg_le_κ : G.algebraicConnectivity ≤ (κ : ℝ) :=
    algebraicConnectivity_le_of_vertexConnectivity_eq hG hκ.symm
  have hκ_le_S : (κ : ℝ) ≤ (S.card : ℝ) := Nat.cast_le.mpr <| by
    have hle := hS.vertexConnectivity_le; rw [← hκ] at hle; exact_mod_cast hle
  have halg_le_S : G.algebraicConnectivity ≤ (S.card : ℝ) := halg_le_κ.trans hκ_le_S
  have hω_le_indep : (compCount G S : ℝ) ≤ (G.indepNum : ℝ) :=
    Nat.cast_le.mpr (compCount_le_indepNum G S)
  have hω_le_D : (compCount G S : ℝ) ≤ D := hω_le_indep.trans hgn
  have hdiv_eq : G.algebraicConnectivity / D = (S.card : ℝ) / (compCount G S : ℝ) := by
    have hrew :
        G.maxLapEigenvalue * G.algebraicConnectivity /
            ((Fintype.card V : ℝ) * (G.maxLapEigenvalue - (G.minDegree : ℝ))) =
          G.algebraicConnectivity / D := by
      dsimp [D]; field_simp [hmax_pos.ne', hn_pos.ne', hgap_pos.ne']
    rw [← hrew, ← hr, hS_eq]
  have hcross : G.algebraicConnectivity * (compCount G S : ℝ) = (S.card : ℝ) * D :=
    (div_eq_div_iff hD_pos.ne' hω_pos.ne').mp hdiv_eq
  have hstep1 := mul_le_mul_of_nonneg_right halg_le_S hω_pos.le
  have hstep2 := mul_le_mul_of_nonneg_left hω_le_D (Nat.cast_nonneg (α := ℝ) S.card)
  have hScard_alg : (S.card : ℝ) = G.algebraicConnectivity :=
    (mul_right_cancel₀ hω_pos.ne' (by linarith)).symm
  have hS_pos_real : 0 < (S.card : ℝ) := hScard_alg ▸ halg_pos
  have hω_eq_D : (compCount G S : ℝ) = D := mul_left_cancel₀ hS_pos_real.ne' (by linarith)
  have hκ_eq_S : κ = S.card := by
    have hreal : (κ : ℝ) = (S.card : ℝ) := by linarith
    exact_mod_cast hreal
  exact ⟨hScard_alg, hκ ▸ hκ_eq_S ▸ rfl, by linarith, by linarith⟩

/-- **Equality extraction for the first Gu–Haemers bound (`toughness` form)**: if
`G.toughness = ((μ₁ * μ_{n-1} / (|V| * (μ₁ - δ)) : ℝ) : EReal)` on a nontrivial connected graph
`G`, then `G ≠ ⊤` and every disconnecting cut `S` attaining `realToughness G` satisfies
`S.card = G.algebraicConnectivity`, `G.vertexConnectivity = S.card`,
`compCount G S = G.indepNum`, and `G.indepNum = |V| * (μ₁ - δ) / μ₁`. -/
theorem eq_gu_haemers_first_imp {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (htough : G.toughness =
      ((G.maxLapEigenvalue * G.algebraicConnectivity /
          ((Fintype.card V : ℝ) * (G.maxLapEigenvalue - (G.minDegree : ℝ))) : ℝ) : EReal)) :
    G ≠ ⊤ ∧
      ∀ S : Finset V, IsDisconnectCut G S →
        realToughness G = (S.card : ℝ) / (compCount G S : ℝ) →
        (S.card : ℝ) = G.algebraicConnectivity ∧
          G.vertexConnectivity = (S.card : ℕ∞) ∧
          (compCount G S : ℝ) = (G.indepNum : ℝ) ∧
          (G.indepNum : ℝ) =
            (Fintype.card V : ℝ) * (G.maxLapEigenvalue - (G.minDegree : ℝ)) /
              G.maxLapEigenvalue := by
  have hG : G ≠ ⊤ := fun htop ↦ by
    have ht : G.toughness = ⊤ := htop ▸ toughness_top
    exact EReal.coe_ne_top _ (htough.symm.trans ht)
  have hr : realToughness G =
      G.maxLapEigenvalue * G.algebraicConnectivity /
        ((Fintype.card V : ℝ) * (G.maxLapEigenvalue - (G.minDegree : ℝ))) := by
    rwa [toughness_eq_coe_realToughness hG, EReal.coe_eq_coe_iff] at htough
  exact ⟨hG, fun S hS hS_eq ↦ realToughness_eq_gu_haemers_first_imp hconn hG hr hS hS_eq⟩

/-- **Gu–Haemers second Laplacian toughness bound (`realToughness` form)**: for every nontrivial
connected non-complete finite simple graph `G`,
`μ_{n-1} / (μ₁ - μ_{n-1}) ≤ realToughness G`. -/
theorem realToughness_ge_gu_haemers_second {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (hconn : G.Connected) (hG : G ≠ ⊤) :
    G.algebraicConnectivity / (G.maxLapEigenvalue - G.algebraicConnectivity) ≤
      realToughness G := by
  classical
  have hbot : G ≠ ⊥ := ne_bot_of_connected_nontrivial hconn
  obtain ⟨hmax_pos, hgn⟩ := G.indepNum_le_godsil_newman_bound hbot
  have hgap_pos : 0 < G.maxLapEigenvalue - G.algebraicConnectivity :=
    sub_pos.mpr (algebraicConnectivity_lt_maxLapEigenvalue hconn hG)
  have halg_pos : 0 < G.algebraicConnectivity :=
    (G.algebraicConnectivity_pos_iff_connected).mpr hconn
  have halg_le_min : G.algebraicConnectivity ≤ (G.minDegree : ℝ) :=
    algebraicConnectivity_le_minDegree hG
  refine (le_realToughness_iff hG).mpr fun S hS ↦ ?_
  have hω_pos : 0 < (compCount G S : ℝ) := Nat.cast_pos.mpr hS.compCount_pos
  have hω_le_compl : compCount G S ≤ (Sᶜ : Finset V).card := compCount_le_card_compl G S
  by_cases hgt : compCount G S + 1 ≤ (Sᶜ : Finset V).card
  · obtain ⟨X, Y, hunion, hdisj, hsep, hX_half, hXY⟩ :=
      exists_component_bipartition_ge_half_of_card_compl_gt hS hgt
    have hS_ge := (disjoint_cut_card_bounds hconn hS hunion hdisj hXY hsep).2.2.1
    rw [div_le_div_iff₀ hgap_pos hω_pos]
    have hmul :
        2 * G.algebraicConnectivity * (X.card : ℝ) ≤
          (S.card : ℝ) * (G.maxLapEigenvalue - G.algebraicConnectivity) := by
      rwa [div_mul_eq_mul_div, div_le_iff₀ hgap_pos] at hS_ge
    nlinarith
  · have hS_add_ω : S.card + compCount G S = Fintype.card V := by
      have h1 := Finset.card_compl S; have h2 := S.card_le_univ; omega
    have hS_real : (S.card : ℝ) = (Fintype.card V : ℝ) - (compCount G S : ℝ) := by
      have hcast : (S.card : ℝ) + (compCount G S : ℝ) = (Fintype.card V : ℝ) := by
        exact_mod_cast hS_add_ω
      linarith
    have hω_le_bound :
        (compCount G S : ℝ) ≤
          (Fintype.card V : ℝ) * (G.maxLapEigenvalue - G.algebraicConnectivity) /
            G.maxLapEigenvalue :=
      (Nat.cast_le.mpr (compCount_le_indepNum G S)).trans <| hgn.trans <|
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)) hmax_pos.le
    have hω_mul := (le_div_iff₀ hmax_pos).mp hω_le_bound
    rw [div_le_div_iff₀ hgap_pos hω_pos, hS_real]
    nlinarith

/-- **Gu–Haemers second Laplacian toughness bound (`toughness` form)**: for every nontrivial
connected non-complete finite simple graph `G`,
`((μ_{n-1} / (μ₁ - μ_{n-1}) : ℝ) : EReal) ≤ G.toughness`. -/
theorem toughness_ge_gu_haemers_second {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (hconn : G.Connected) (hG : G ≠ ⊤) :
    ((G.algebraicConnectivity / (G.maxLapEigenvalue - G.algebraicConnectivity) : ℝ) : EReal) ≤
      G.toughness := by
  rw [toughness_eq_coe_realToughness hG, EReal.coe_le_coe_iff]
  exact realToughness_ge_gu_haemers_second hconn hG

/-- **Singleton-component extraction for equality in the second Gu–Haemers bound**: if `G` is
connected, `realToughness G = μ_{n-1} / (μ₁ - μ_{n-1})`, and `S` is a disconnecting cut attaining
`realToughness G`, then `|V| - S.card = compCount G S` (every connected component of `G - S` is a
singleton). -/
theorem eq_gu_haemers_second_imp_compl_card_eq_compCount {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected)
    (hr : realToughness G =
      G.algebraicConnectivity / (G.maxLapEigenvalue - G.algebraicConnectivity))
    {S : Finset V} (hS : IsDisconnectCut G S)
    (hS_eq : realToughness G = (S.card : ℝ) / (compCount G S : ℝ)) :
    Fintype.card V - S.card = compCount G S := by
  classical
  have hS_add : S.card + 2 ≤ Fintype.card V := hS.card_add_two_le
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hG : G ≠ ⊤ := exists_isDisconnectCut_iff_ne_top.mp ⟨S, hS⟩
  have halg_pos : 0 < G.algebraicConnectivity :=
    (G.algebraicConnectivity_pos_iff_connected).mpr hconn
  have hgap_pos : 0 < G.maxLapEigenvalue - G.algebraicConnectivity :=
    sub_pos.mpr (algebraicConnectivity_lt_maxLapEigenvalue hconn hG)
  have hω_le_compl : compCount G S ≤ (Sᶜ : Finset V).card := compCount_le_card_compl G S
  have hcompl_card : (Sᶜ : Finset V).card = Fintype.card V - S.card := Finset.card_compl S
  by_contra hne
  obtain ⟨X, Y, hunion, hdisj, hsep, hX_half, hXY⟩ :=
    exists_component_bipartition_ge_half_of_card_compl_gt hS (by omega)
  obtain ⟨_, _, hS_ge, hS_eq_imp⟩ := disjoint_cut_card_bounds hconn hS hunion hdisj hXY hsep
  let c : ℝ := G.algebraicConnectivity / (G.maxLapEigenvalue - G.algebraicConnectivity)
  have hc_pos : 0 < c := div_pos halg_pos hgap_pos
  have hω_pos : 0 < (compCount G S : ℝ) := Nat.cast_pos.mpr hS.compCount_pos
  have hS_val : (S.card : ℝ) = c * (compCount G S : ℝ) :=
    (div_eq_iff hω_pos.ne').mp (hS_eq.symm.trans hr)
  have h2c :
      2 * G.algebraicConnectivity / (G.maxLapEigenvalue - G.algebraicConnectivity) *
          (X.card : ℝ) = c * (2 * (X.card : ℝ)) := by dsimp [c]; ring
  have hle1 : c * (compCount G S : ℝ) ≤ c * (2 * (X.card : ℝ)) :=
    mul_le_mul_of_nonneg_left (by linarith) hc_pos.le
  have hle2 : c * (2 * (X.card : ℝ)) ≤ (S.card : ℝ) := h2c ▸ hS_ge
  have h2X_eq_ω : 2 * X.card = compCount G S := by
    have hreal : 2 * (X.card : ℝ) = (compCount G S : ℝ) :=
      mul_left_cancel₀ hc_pos.ne' (by linarith)
    exact_mod_cast hreal
  have hXY_eq : X.card = Y.card := hS_eq_imp (by linarith)
  have hXY_sum : X.card + Y.card = (Sᶜ : Finset V).card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  omega

/-- **Complete equality extraction for the second Gu–Haemers bound**: if `G ≠ ⊤` is a nontrivial
connected graph attaining `realToughness G = μ_{n-1} / (μ₁ - μ_{n-1})` and `S` is a disconnecting
vertex cut attaining `realToughness G`, then `|V| - S.card = compCount G S`,
`compCount G S = G.indepNum`, `G.algebraicConnectivity = G.minDegree`,
`G.vertexConnectivity = G.minDegree`, and `S.card = G.minDegree`. -/
theorem eq_gu_haemers_second_imp {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hG : G ≠ ⊤)
    (hr : realToughness G =
      G.algebraicConnectivity / (G.maxLapEigenvalue - G.algebraicConnectivity))
    {S : Finset V} (hS : IsDisconnectCut G S)
    (hS_eq : realToughness G = (S.card : ℝ) / (compCount G S : ℝ)) :
    Fintype.card V - S.card = compCount G S ∧
      compCount G S = G.indepNum ∧
      G.algebraicConnectivity = (G.minDegree : ℝ) ∧
      G.vertexConnectivity = (G.minDegree : ℕ∞) ∧
      S.card = G.minDegree := by
  have hsing : Fintype.card V - S.card = compCount G S :=
    eq_gu_haemers_second_imp_compl_card_eq_compCount hconn hr hS hS_eq
  have hbot : G ≠ ⊥ := ne_bot_of_connected_nontrivial hconn
  obtain ⟨hmax_pos, hgn⟩ := G.indepNum_le_godsil_newman_bound hbot
  have hgap_pos : 0 < G.maxLapEigenvalue - G.algebraicConnectivity :=
    sub_pos.mpr (algebraicConnectivity_lt_maxLapEigenvalue hconn hG)
  have hn_pos : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hω_pos : 0 < (compCount G S : ℝ) := Nat.cast_pos.mpr hS.compCount_pos
  have hS_le : S.card ≤ Fintype.card V := S.card_le_univ
  have hS_real : (S.card : ℝ) = (Fintype.card V : ℝ) - (compCount G S : ℝ) := by
    have hcast : (S.card : ℝ) + (compCount G S : ℝ) = (Fintype.card V : ℝ) := by
      exact_mod_cast (by omega : S.card + compCount G S = Fintype.card V)
    linarith
  have hcross_raw := (div_eq_div_iff hω_pos.ne' hgap_pos.ne').mp (hS_eq.symm.trans hr)
  have hω_eq_alg :
      (compCount G S : ℝ) =
        (Fintype.card V : ℝ) * (G.maxLapEigenvalue - G.algebraicConnectivity) /
          G.maxLapEigenvalue := by
    rw [eq_div_iff hmax_pos.ne']; rw [hS_real] at hcross_raw; linarith
  have halg_le_min : G.algebraicConnectivity ≤ (G.minDegree : ℝ) :=
    algebraicConnectivity_le_minDegree hG
  have hω_le_indep : (compCount G S : ℝ) ≤ (G.indepNum : ℝ) :=
    Nat.cast_le.mpr (compCount_le_indepNum G S)
  have hgn_le_alg :
      (Fintype.card V : ℝ) * (G.maxLapEigenvalue - (G.minDegree : ℝ)) / G.maxLapEigenvalue ≤
        (Fintype.card V : ℝ) * (G.maxLapEigenvalue - G.algebraicConnectivity) /
          G.maxLapEigenvalue :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith) hn_pos.le) hmax_pos.le
  have hω_eq_indep : compCount G S = G.indepNum :=
    Nat.cast_injective (by linarith : (compCount G S : ℝ) = (G.indepNum : ℝ))
  have halg_eq_min : G.algebraicConnectivity = (G.minDegree : ℝ) := by
    have hfrac_eq :
        (Fintype.card V : ℝ) * (G.maxLapEigenvalue - (G.minDegree : ℝ)) / G.maxLapEigenvalue =
          (Fintype.card V : ℝ) * (G.maxLapEigenvalue - G.algebraicConnectivity) /
            G.maxLapEigenvalue := by linarith
    have h1 := mul_right_cancel₀ (inv_ne_zero hmax_pos.ne') hfrac_eq
    have h2 := mul_left_cancel₀ hn_pos.ne' h1
    linarith
  obtain ⟨κ, hκ⟩ := ENat.ne_top_iff_exists.mp G.vertexConnectivity_ne_top
  have halg_le_κ : G.algebraicConnectivity ≤ (κ : ℝ) :=
    algebraicConnectivity_le_of_vertexConnectivity_eq hG hκ.symm
  have hκ_le_min : (κ : ℝ) ≤ (G.minDegree : ℝ) := Nat.cast_le.mpr <| by
    have hle := vertexConnectivity_le_minDegree hG; rw [← hκ] at hle; exact_mod_cast hle
  have hκ_eq_min : κ = G.minDegree := by
    have hreal : (κ : ℝ) = (G.minDegree : ℝ) := by linarith
    exact_mod_cast hreal
  have hvconn_eq : G.vertexConnectivity = (G.minDegree : ℕ∞) := hκ ▸ hκ_eq_min ▸ rfl
  obtain ⟨_, _, hmax_eq_n, _⟩ :=
    kmns_exists_join_of_algebraicConnectivity_eq_vertexConnectivity hconn hG hvconn_eq halg_eq_min
  have hω_eq_sub : (compCount G S : ℝ) = (Fintype.card V : ℝ) - (G.minDegree : ℝ) := by
    rw [hω_eq_alg, halg_eq_min, hmax_eq_n, mul_div_cancel_left₀ _ hn_pos.ne']
  have hScard_eq_min : S.card = G.minDegree := by
    have hreal : (S.card : ℝ) = (G.minDegree : ℝ) := by linarith
    exact_mod_cast hreal
  exact ⟨hsing, hω_eq_indep, halg_eq_min, hvconn_eq, hScard_eq_min⟩

/-! ### 6. Extremal Witness and Sharpness Counterexample -/

/-- Non-degenerate extremal witness on the 4-vertex split graph `K₂ ∨ 2K₁`: it is connected and
non-complete, has `vertexConnectivity = 2`, `realToughness = 1`, and `K.toughness = 1`, and
attains equality simultaneously in both Gu–Haemers Laplacian toughness bounds. -/
theorem splitGraph_fin_two_fin_two_toughness_and_vertexConnectivity :
    let K : SimpleGraph (Fin 2 ⊕ Fin 2) :=
      (⊤ : SimpleGraph (Fin 2)).join (⊥ : SimpleGraph (Fin 2))
    K.Connected ∧
      K ≠ ⊤ ∧
      K.vertexConnectivity = 2 ∧
      realToughness K = 1 ∧
      K.toughness = 1 ∧
      realToughness K =
        K.maxLapEigenvalue * K.algebraicConnectivity /
          ((Fintype.card (Fin 2 ⊕ Fin 2) : ℝ) * (K.maxLapEigenvalue - (K.minDegree : ℝ))) ∧
      realToughness K =
        K.algebraicConnectivity / (K.maxLapEigenvalue - K.algebraicConnectivity) := by
  intro K
  obtain ⟨hconn, hmax, halg, hmin⟩ := splitGraph_fin_two_fin_two_spectral_and_minDegree
  have hcond :
      2 * (Fintype.card (Fin 2) : ℝ) - (Fintype.card (Fin 2 ⊕ Fin 2) : ℝ) ≤
        (⊤ : SimpleGraph (Fin 2)).algebraicConnectivity := by
    rw [SimpleGraph.algebraicConnectivity_top_fin_two]; norm_num
  have hdisc_bot : ¬ (⊥ : SimpleGraph (Fin 2)).Connected := fun hc ↦ by
    obtain ⟨p⟩ := hc 0 1; cases p with | cons hadj _ => exact hadj
  obtain ⟨_, hne_top, _, hvconn⟩ :=
    kmns_algebraicConnectivity_and_vertexConnectivity_of_join
      (⊤ : SimpleGraph (Fin 2)) (⊥ : SimpleGraph (Fin 2)) hdisc_bot hcond SimpleGraph.Iso.refl
  have hvconn2 : K.vertexConnectivity = 2 := by simpa [K] using hvconn
  let S : Finset (Fin 2 ⊕ Fin 2) := Finset.univ.map Function.Embedding.inl
  have hS_card : S.card = 2 := by simp [S]
  have hiso : K.induce ((S : Set (Fin 2 ⊕ Fin 2))ᶜ) ≃g (⊥ : SimpleGraph (Fin 2)) :=
    induceComplInlJoinIso (⊤ : SimpleGraph (Fin 2)) (⊥ : SimpleGraph (Fin 2))
  have hcomp_bot : Fintype.card (⊥ : SimpleGraph (Fin 2)).ConnectedComponent = 2 := by
    let eqv : (⊥ : SimpleGraph (Fin 2)).ConnectedComponent ≃ Fin 2 :=
      { toFun := Quot.lift id fun a b h ↦ by
          obtain ⟨p⟩ := h
          cases p with
          | nil => rfl
          | cons hadj _ => exact False.elim hadj
        invFun := (⊥ : SimpleGraph (Fin 2)).connectedComponentMk
        left_inv := ConnectedComponent.ind fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact Fintype.card_congr eqv
  have hcomp_S : compCount K S = 2 := by
    rw [compCount_eq_fintype_card]
    exact (Fintype.card_congr hiso.connectedComponentEquiv).trans hcomp_bot
  have hS_cut : IsDisconnectCut K S := by rw [isDisconnectCut_def, hcomp_S]
  have hreal_le : realToughness K ≤ 1 := by
    have hle := realToughness_le_of_isDisconnectCut hS_cut
    rw [hS_card, hcomp_S] at hle; norm_num at hle; exact hle
  have hreal_ge : 1 ≤ realToughness K := by
    have hge := realToughness_ge_gu_haemers_second hconn hne_top
    rw [halg, hmax] at hge; norm_num at hge; exact hge
  have hreal_eq : realToughness K = 1 := le_antisymm hreal_le hreal_ge
  have htough_eq : K.toughness = 1 := by
    rw [toughness_eq_coe_realToughness hne_top, hreal_eq, EReal.coe_one]
  exact ⟨hconn, hne_top, hvconn2, hreal_eq, htough_eq,
    by rw [hreal_eq, hmax, halg, hmin]; norm_num,
    by rw [hreal_eq, hmax, halg]; norm_num⟩

/-- Counterexample on the 32-vertex connected $5$-dimensional hypercube
$Q_5 = P_2^{\Box 5}$ (`boxPower 5 (pathGraph 2)`) showing that without the separation hypothesis
`G.interedges X Y = ∅`, a disconnecting cut `S` (`|S| = 5`) and a disjoint partition `X ∪ Y = Sᶜ`
with `|X| = 13 ≤ 14 = |Y|` violate both inequalities of `disjoint_cut_card_bounds`. -/
theorem not_disjoint_cut_card_bounds_without_interedges_empty :
    let G : SimpleGraph (Fin 5 → Fin 2) := boxPower 5 (pathGraph 2)
    G.Connected ∧
      ∃ S X Y : Finset (Fin 5 → Fin 2),
        IsDisconnectCut G S ∧
        X ∪ Y = Sᶜ ∧
        Disjoint X Y ∧
        X.card ≤ Y.card ∧
        ¬ ((X.card : ℝ) ≤
            (G.maxLapEigenvalue - G.algebraicConnectivity) / (2 * G.maxLapEigenvalue) *
              (Fintype.card (Fin 5 → Fin 2) : ℝ)) ∧
        ¬ (2 * G.algebraicConnectivity / (G.maxLapEigenvalue - G.algebraicConnectivity) *
            (X.card : ℝ) ≤ (S.card : ℝ)) := by
  intro G
  have hp2_conn : (pathGraph 2).Connected := by
    refine ⟨fun a b ↦ ?_⟩
    fin_cases a <;> fin_cases b
    · exact Reachable.refl _
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact Reachable.refl _
  have hconn : G.Connected := boxPower_connected hp2_conn
  have halg : G.algebraicConnectivity = 2 := by
    have h := algebraicConnectivity_boxPower_pathGraph_eq_two_sub_two_cos (d := 5) (n := 2)
      (by omega) le_rfl
    simpa [G, Real.cos_pi_div_two] using h
  have hdeg_le : ∀ u : Fin 5 → Fin 2, G.degree u ≤ 5 := fun u ↦ by
    have hsub : G.neighborFinset u ⊆
        Finset.univ.image (fun i : Fin 5 ↦ Function.update u i (if u i = 0 then 1 else 0)) := by
      intro v hv
      rw [G.mem_neighborFinset, boxPower_adj] at hv
      obtain ⟨i, hadj, hj⟩ := hv
      refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, funext fun j ↦ ?_⟩
      by_cases hji : j = i
      · subst hji; simp only [Function.update_self]
        have hne_val : (u j).val ≠ (v j).val := Fin.val_ne_of_ne ((pathGraph 2).ne_of_adj hadj)
        have hu2 := (u j).isLt; have hv2 := (v j).isLt
        split_ifs with h0
        · have hu0 : (u j).val = 0 := congrArg Fin.val h0
          exact Fin.ext (by dsimp; omega)
        · have hu0 : (u j).val ≠ 0 := fun h ↦ h0 (Fin.ext h)
          exact Fin.ext (by dsimp; omega)
      · simp [hji, hj j hji]
    rw [← G.card_neighborFinset_eq_degree]
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  have hmax_le : G.maxLapEigenvalue ≤ 10 := by
    have h := G.maxLapEigenvalue_le_two_mul_of_forall_degree_le hdeg_le
    norm_num at h; exact h
  let origin : Fin 5 → Fin 2 := 0
  let antipode : Fin 5 → Fin 2 := fun _ ↦ 1
  let S : Finset (Fin 5 → Fin 2) := G.neighborFinset origin
  have hS_card : S.card = 5 := by decide
  have hcard_V : Fintype.card (Fin 5 → Fin 2) = 32 := by decide
  have hS_disc : ¬ (G.induce ((S : Set (Fin 5 → Fin 2))ᶜ)).Connected := by
    intro hc
    have ho : origin ∈ ((S : Set (Fin 5 → Fin 2))ᶜ) := by simp [S]
    have ha : antipode ∈ ((S : Set (Fin 5 → Fin 2))ᶜ) := by
      change antipode ∉ G.neighborFinset origin; decide
    have hreach : (G.induce ((S : Set (Fin 5 → Fin 2))ᶜ)).Reachable ⟨origin, ho⟩ ⟨antipode, ha⟩ :=
      hc _ _
    generalize hq : (⟨antipode, ha⟩ : ↑((S : Set (Fin 5 → Fin 2))ᶜ)) = q at hreach
    obtain ⟨w⟩ := hreach
    cases w with
    | nil =>
        have hbad : (1 : Fin 2) = 0 := congrArg (fun p ↦ p.1 0) hq
        exact (by decide : (1 : Fin 2) ≠ 0) hbad
    | @cons _ z _ hadj _ =>
        exact z.2 ((G.mem_neighborFinset origin z.1).mpr hadj)
  have hS_cut : IsDisconnectCut G S :=
    (isDisconnectCut_iff_not_connected_induce_compl (by omega)).mpr hS_disc
  have hcompl_card : (Sᶜ : Finset (Fin 5 → Fin 2)).card = 27 := by
    rw [Finset.card_compl, hcard_V, hS_card]
  obtain ⟨X, hX_sub, hX_card⟩ :=
    Finset.exists_subset_card_eq (s := Sᶜ) (n := 13) (by rw [hcompl_card]; omega)
  let Y : Finset (Fin 5 → Fin 2) := Sᶜ \ X
  have hunion : X ∪ Y = Sᶜ := Finset.union_sdiff_of_subset hX_sub
  have hdisj : Disjoint X Y := disjoint_sdiff_self_right
  have hY_card : Y.card = 14 := by
    have h := Finset.card_union_of_disjoint hdisj
    rw [hunion, hcompl_card, hX_card] at h; omega
  have hG_ne_top : G ≠ ⊤ := exists_isDisconnectCut_iff_ne_top.mp ⟨S, hS_cut⟩
  have hlt : G.algebraicConnectivity < G.maxLapEigenvalue :=
    algebraicConnectivity_lt_maxLapEigenvalue hconn hG_ne_top
  have hmax_pos : 0 < G.maxLapEigenvalue := (by linarith : 0 < G.algebraicConnectivity).trans hlt
  have hgap2_pos : 0 < G.maxLapEigenvalue - 2 := by rw [← halg]; exact sub_pos.mpr hlt
  refine ⟨hconn, S, X, Y, hS_cut, hunion, hdisj, by omega, ?_, ?_⟩
  · rw [hX_card, hcard_V, halg]
    intro hle
    have h1 : (13 : ℝ) ≤ (G.maxLapEigenvalue - 2) * 32 / (2 * G.maxLapEigenvalue) := by
      rwa [← div_mul_eq_mul_div]
    have hmul := (le_div_iff₀ (by positivity : 0 < 2 * G.maxLapEigenvalue)).mp h1
    linarith
  · rw [hX_card, hS_card, halg]
    intro hle
    have h1 : (2 * (2 : ℝ) * 13) / (G.maxLapEigenvalue - 2) ≤ (5 : ℝ) := by
      rwa [← div_mul_eq_mul_div]
    have hmul := (div_le_iff₀ hgap2_pos).mp h1
    linarith

end Papers.arxiv_2301_02981

end
