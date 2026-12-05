module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Fabian, Patrick Morris, Tibor Szabó,
   "Slow graph bootstrap percolation II: Accelerating properties", arXiv:2311.18786,
   https://arxiv.org/abs/2311.18786. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.BootstrapPercolation.Structural
public import Mathlib.Analysis.Asymptotics.Defs
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

/-!
# Linear Bootstrap Running Time Under Low Vertex Connectivity

This module formalizes the linear upper bound on the maximum `H`-bootstrap percolation running time
for self-percolating graphs `H` possessing an edge `e` with `κ(H - e) ≤ 2`, together with the
family of glued-clique graphs `H'_k` exhibiting linear running time at arbitrarily large minimum
degree:

1. **Vertex-cut extraction and clique merging**:
   `SimpleGraph.exists_vertexCut_card_le_two_of_deleteEdge` extracts a vertex cut of size at most
   `2` in `H - e`, and `SimpleGraph.isClique_union_bootstrapIter_of_vertexConnectivity_le_two`
   merges any two sufficiently large cliques sharing at least two vertices within
   `(Fintype.card W) ^ 2` steps.
2. **Linear extremal bound**:
   `SimpleGraph.bootstrapTime_le_of_vertexConnectivity_le_two`,
   `SimpleGraph.maxBootstrapTime_le_of_vertexConnectivity_le_two`, and
   `SimpleGraph.isBigO_maxBootstrapTime_id_of_vertexConnectivity_le_two` prove that
   `maxBootstrapTime H n ≤ (Fintype.card W) ^ 2 + 2 * (Fintype.card W) ^ 2 * n`, hence
   `maxBootstrapTime H n = O(n)`.
3. **Glued-clique family `H'_k`**:
   `SimpleGraph.gluedCliquesGraph` constructs the `(2k - 2)`-vertex graph formed by gluing two
   `k`-cliques along an edge and adding a cross-edge, establishes its connectivity, minimum and
   maximum degree bounds, self-percolation, edge-deletion connectivity bound `≤ 2`, and linear
   upper bound `SimpleGraph.isBigO_maxBootstrapTime_gluedCliquesGraph`.

## Main declarations

- `SimpleGraph.exists_vertexCut_card_le_two_of_deleteEdge`
- `SimpleGraph.isClique_union_bootstrapIter_of_vertexConnectivity_le_two`
- `SimpleGraph.bootstrapTime_le_of_vertexConnectivity_le_two`
- `SimpleGraph.maxBootstrapTime_le_of_vertexConnectivity_le_two`
- `SimpleGraph.isBigO_maxBootstrapTime_id_of_vertexConnectivity_le_two`
- `SimpleGraph.gluedCliquesGraph`, `SimpleGraph.gluedCliquesGraph_def`,
  `SimpleGraph.gluedCliquesGraph_adj`, `SimpleGraph.instDecidableRelGluedCliquesGraphAdj`
- `SimpleGraph.gluedCliquesGraph_connected`, `SimpleGraph.gluedCliquesGraph_two_le_minDegree`,
  `SimpleGraph.gluedCliquesGraph_three_le_maxDegree`, `SimpleGraph.gluedCliquesGraph_minDegree_eq`,
  `SimpleGraph.gluedCliquesGraph_three_minDegree`
- `SimpleGraph.gluedCliquesGraph_bootstrapClosure_eq_top`,
  `SimpleGraph.gluedCliquesGraph_deleteEdge_vertexConnectivity_le_two`,
  `SimpleGraph.isBigO_maxBootstrapTime_gluedCliquesGraph`

## Source correspondence

Corresponds to `Paper_II.tex` (§1.3 `sec:connect`, Theorem
`thm:girth_construction`, Example `ex:H'k`; §7 `sec:girth`, Claim `clm:superlinear_3connected`,
Claim `clm:index upper bd`, and the proof of `thm:girth_construction`).

## Formalization Notes

- In `Paper_II.tex` (after Example `ex:H'k`, line 373), the prose
  remarks that `\delta(H'_k) = k - 1` for `k ≥ 3`. For `k = 3`, however, `H'_3` has `2 * 3 - 2 = 4`
  vertices consisting of two triangles `{0, 1, 2}` and `{0, 1, 3}` glued along `{0, 1}` together
  with the cross-edge `{2, 3}`, which is the complete graph `K_4`, so `\delta(H'_3) = 3 ≠ 3 - 1`.
  This counterexample is formalized as `SimpleGraph.gluedCliquesGraph_three_minDegree`, while the
  sharp identity `\delta(H'_k) = k - 1` holds for all `k ≥ 4`
  (`SimpleGraph.gluedCliquesGraph_minDegree_eq`), and `2 ≤ \delta(H'_k)` holds for all `k ≥ 3`
  (`SimpleGraph.gluedCliquesGraph_two_le_minDegree`).
-/

@[expose] public section

open Filter

namespace SimpleGraph

/-! ### 1. Vertex-Cut Extraction and Clique Merging -/

section ConnectivityUpperBound

private lemma one_add_choose_two_le_sq {m : ℕ} (hm : 2 ≤ m) : 1 + m.choose 2 ≤ m ^ 2 := by
  rw [Nat.choose_two_right, sq]
  have hmul : m * (m - 1) ≤ m * m := Nat.mul_le_mul_left m (Nat.sub_le m 1)
  have hsq : 4 ≤ m * m := by nlinarith
  omega

private lemma adj_bootstrapIter_of_copy {V W : Type*} [Fintype W]
    {H : SimpleGraph W} {a b : W} (hab : H.Adj a b) (hself : H.bootstrapClosure H = ⊤)
    {G : SimpleGraph V} {t : ℕ} (ψ : H.Copy (G.bootstrapIter H (t + 1)))
    {u v : W} (huv : u ≠ v) :
    (G.bootstrapIter H (t + (Fintype.card W) ^ 2)).Adj (ψ u) (ψ v) := by
  classical
  let q : ℕ := (Fintype.card W).choose 2
  have htop : H.bootstrapIter H q = ⊤ := by
    have hq : q = (Nat.card W).choose 2 := by simp [q, Nat.card_eq_fintype_card]
    rw [hq]
    exact bootstrapIter_choose_two_eq_top_of_self hself le_rfl
  have hadj_H : (H.bootstrapIter H q).Adj u v := by rw [htop]; exact huv
  have hadj_add : ((G.bootstrapIter H (t + 1)).bootstrapIter H q).Adj (ψ u) (ψ v) := by
    have hmap : ((G.bootstrapIter H (t + 1)).bootstrapIter H q).Adj
        (ψ.bootstrapIter H q u) (ψ.bootstrapIter H q v) :=
      (ψ.bootstrapIter H q).toHom.map_adj hadj_H
    rwa [Copy.coe_bootstrapIter] at hmap
  rw [← bootstrapIter_add] at hadj_add
  have h2W : 2 ≤ Fintype.card W := by
    rw [← Finset.card_univ]
    simpa [Finset.card_pair hab.ne] using
      Finset.card_le_card (Finset.subset_univ ({a, b} : Finset W))
  have htime : t + 1 + q ≤ t + (Fintype.card W) ^ 2 := by
    have := one_add_choose_two_le_sq h2W; omega
  exact G.bootstrapIter_mono_nat H htime hadj_add

/-- If deleting an edge `s(a, b)` from a finite graph `H` yields vertex connectivity at most `2`,
then `H.deleteEdges {s(a, b)}` admits a vertex cut `Z₀` of cardinality at most `2` whose removal
leaves a non-preconnected induced subgraph. -/
theorem exists_vertexCut_card_le_two_of_deleteEdge {W : Type*} [Finite W] {H : SimpleGraph W}
    {a b : W} (hab : H.Adj a b) (hκ : (H.deleteEdges {s(a, b)}).vertexConnectivity ≤ 2) :
    ∃ Z₀ : Finset W, Z₀.card ≤ 2 ∧
      ¬ ((H.deleteEdges {s(a, b)}).induce (Z₀ : Set W)ᶜ).Preconnected := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  set H' := H.deleteEdges {s(a, b)}
  by_cases hcard : 4 ≤ Fintype.card W
  · have hnonempty : Nonempty W := ⟨a⟩
    have hnot3 : ¬ H'.IsVertexConnected 3 := by
      intro h3
      have hle : ((3 : ℕ) : ℕ∞) ≤ 2 :=
        ((isVertexConnected_iff_le_vertexConnectivity 3).mp h3).trans hκ
      exact absurd (ENat.natCast_le_natCast.mp hle) (by decide)
    rw [isVertexConnected_iff] at hnot3
    have h4 : (3 : ℕ∞) + 1 ≤ ENat.card W := by
      rw [ENat.card_eq_coe_fintype_card]
      exact_mod_cast hcard
    push Not at hnot3
    obtain ⟨s, hs_card, hs_disc⟩ := hnot3 h4
    refine ⟨s.toFinset, ?_, by rwa [Set.coe_toFinset]⟩
    have hcoe : ((s.toFinset : Set W)).encard = (s.toFinset.card : ℕ∞) :=
      Set.encard_coe_eq_coe_finsetCard s.toFinset
    rw [Set.coe_toFinset] at hcoe
    rw [hcoe] at hs_card
    have hlt : s.toFinset.card < 3 := by exact_mod_cast hs_card
    omega
  · let Z₀ : Finset W := (Finset.univ.erase a).erase b
    have hZ₀_card : Z₀.card ≤ 2 := by
      have ha_mem : a ∈ (Finset.univ : Finset W) := Finset.mem_univ a
      have hb_mem : b ∈ (Finset.univ : Finset W).erase a :=
        Finset.mem_erase.mpr ⟨hab.ne', Finset.mem_univ b⟩
      rw [Finset.card_erase_of_mem hb_mem, Finset.card_erase_of_mem ha_mem, Finset.card_univ]
      omega
    refine ⟨Z₀, hZ₀_card, fun hpre ↦ ?_⟩
    have ha_not : a ∉ (Z₀ : Set W) := by simp [Z₀]
    have hb_not : b ∉ (Z₀ : Set W) := by simp [Z₀]
    obtain ⟨p⟩ := hpre ⟨a, ha_not⟩ ⟨b, hb_not⟩
    cases p with
    | nil => exact hab.ne rfl
    | @cons _ w _ hadj _ =>
      have hw_not : w.1 ∉ Z₀ := w.2
      have hw_ab : w.1 = a ∨ w.1 = b := by
        by_contra! hne
        exact hw_not (Finset.mem_erase.mpr ⟨hne.2, Finset.mem_erase.mpr ⟨hne.1, Finset.mem_univ _⟩⟩)
      have hH'_adj : H'.Adj a w.1 := hadj
      rcases hw_ab with hwa | hwb
      · exact hH'_adj.ne hwa.symm
      · rw [deleteEdges_adj, Set.mem_singleton_iff] at hH'_adj
        exact hH'_adj.2 (by simp [hwb])

private lemma exists_partition_of_vertexCut {W : Type*} [Fintype W]
    {H' : SimpleGraph W} {Z₀ : Finset W}
    (hdisc : ¬ (H'.induce (Z₀ : Set W)ᶜ).Preconnected) :
    ∃ Z₁ Z₂ : Finset W,
      Disjoint Z₀ Z₁ ∧ Disjoint Z₀ Z₂ ∧ Disjoint Z₁ Z₂ ∧
      Z₀.card + Z₁.card + Z₂.card = Fintype.card W ∧
      1 ≤ Z₁.card ∧ 1 ≤ Z₂.card ∧
      (∀ w : W, w ∈ Z₀ ∨ w ∈ Z₁ ∨ w ∈ Z₂) ∧
      ∀ ⦃u v : W⦄, u ∈ Z₁ → v ∈ Z₂ → ¬ H'.Adj u v := by
  classical
  have hnot : ∃ w₁ w₂ : ↑((Z₀ : Set W)ᶜ), ¬ (H'.induce (Z₀ : Set W)ᶜ).Reachable w₁ w₂ := by
    by_contra! h; exact hdisc h
  obtain ⟨w₁, w₂, hnot_reach⟩ := hnot
  let Z₁ : Finset W := Finset.univ.filter fun w ↦
    ∃ hw : w ∉ (Z₀ : Set W), (H'.induce (Z₀ : Set W)ᶜ).Reachable w₁ ⟨w, hw⟩
  let Z₂ : Finset W := (Finset.univ \ Z₀) \ Z₁
  have h01 : Disjoint Z₀ Z₁ := Finset.disjoint_left.mpr fun w hw0 hw1 ↦
    let ⟨hnot0, _⟩ := (Finset.mem_filter.mp hw1).2; hnot0 hw0
  have h02 : Disjoint Z₀ Z₂ := Finset.disjoint_left.mpr fun w hw0 hw2 ↦
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hw2).1).2 hw0
  have h12 : Disjoint Z₁ Z₂ := Finset.disjoint_left.mpr fun w hw1 hw2 ↦
    (Finset.mem_sdiff.mp hw2).2 hw1
  have hcov : ∀ w : W, w ∈ Z₀ ∨ w ∈ Z₁ ∨ w ∈ Z₂ := fun w ↦ by
    by_cases h0 : w ∈ Z₀
    · exact .inl h0
    · by_cases h1 : w ∈ Z₁
      · exact .inr (.inl h1)
      · exact .inr (.inr (Finset.mem_sdiff.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, h0⟩, h1⟩))
  have hunion : Z₀ ∪ Z₁ ∪ Z₂ = Finset.univ := by
    ext w; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    rcases hcov w with h | h | h
    · exact .inl (.inl h)
    · exact .inl (.inr h)
    · exact .inr h
  have hcard : Z₀.card + Z₁.card + Z₂.card = Fintype.card W := by
    rw [← Finset.card_union_of_disjoint h01,
      ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h02, h12⟩),
      hunion, Finset.card_univ]
  have hw₁_mem : w₁.1 ∈ Z₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, w₁.2, .rfl⟩
  have hw₂_mem : w₂.1 ∈ Z₂ := Finset.mem_sdiff.mpr
    ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, w₂.2⟩, fun h ↦ by
      obtain ⟨hw₂, hreach⟩ := (Finset.mem_filter.mp h).2; exact hnot_reach hreach⟩
  refine ⟨Z₁, Z₂, h01, h02, h12, hcard, Finset.one_le_card.mpr ⟨_, hw₁_mem⟩,
    Finset.one_le_card.mpr ⟨_, hw₂_mem⟩, hcov, fun u v hu hv hadj ↦ ?_⟩
  obtain ⟨hu0, hreach_u⟩ := (Finset.mem_filter.mp hu).2
  have hv0 : v ∉ (Z₀ : Set W) := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hv).1).2
  have hv1 : v ∉ Z₁ := (Finset.mem_sdiff.mp hv).2
  have hadj_ind : (H'.induce (Z₀ : Set W)ᶜ).Adj ⟨u, hu0⟩ ⟨v, hv0⟩ := hadj
  exact hv1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0, hreach_u.trans hadj_ind.reachable⟩)

private lemma adj_between_cliques_of_vertexCut {V W : Type*} [Fintype W] [DecidableEq V]
    {H : SimpleGraph W} {a b : W} (hab : H.Adj a b)
    (hκ : (H.deleteEdges {s(a, b)}).vertexConnectivity ≤ 2)
    (hself : H.bootstrapClosure H = ⊤)
    {G : SimpleGraph V} {i : ℕ} {U W₀ : Finset V}
    (hUcard : Fintype.card W ≤ U.card) (hW₀card : Fintype.card W ≤ W₀.card)
    (hinter : 2 ≤ (U ∩ W₀).card)
    (hU : (G.bootstrapIter H i).IsClique (U : Set V))
    (hW₀ : (G.bootstrapIter H i).IsClique (W₀ : Set V))
    {x y : V} (hxU : x ∈ U) (hxW₀ : x ∉ W₀) (hyW₀ : y ∈ W₀) (hyU : y ∉ U) :
    (G.bootstrapIter H (i + (Fintype.card W) ^ 2)).Adj x y := by
  classical
  set H' := H.deleteEdges {s(a, b)}
  obtain ⟨Z₀, hZ₀_le, hdisc⟩ := exists_vertexCut_card_le_two_of_deleteEdge hab hκ
  obtain ⟨Z₁, Z₂, h01, h02, h12, hZcard, hZ₁_pos, hZ₂_pos, hZcov, hno_edge⟩ :=
    exists_partition_of_vertexCut hdisc
  obtain ⟨S₀, hS₀_sub, hS₀_card⟩ := Finset.exists_subset_card_eq (hZ₀_le.trans hinter)
  have hS₀_U : S₀ ⊆ U := hS₀_sub.trans Finset.inter_subset_left
  have hS₀_W₀ : S₀ ⊆ W₀ := hS₀_sub.trans Finset.inter_subset_right
  have hx_not_S₀ : x ∉ S₀ := fun h ↦ hxW₀ (hS₀_W₀ h)
  have hx_U_sdiff : x ∈ U \ S₀ := Finset.mem_sdiff.mpr ⟨hxU, hx_not_S₀⟩
  have hS₁'_le : Z₁.card - 1 ≤ ((U \ S₀).erase x).card := by
    rw [Finset.card_erase_of_mem hx_U_sdiff, Finset.card_sdiff_of_subset hS₀_U, hS₀_card]
    omega
  obtain ⟨S₁', hS₁'_sub, hS₁'_card⟩ := Finset.exists_subset_card_eq hS₁'_le
  let S₁ : Finset V := insert x S₁'
  have hx_not_S₁' : x ∉ S₁' := fun h ↦ (Finset.mem_erase.mp (hS₁'_sub h)).1 rfl
  have hS₁_sub : S₁ ⊆ U \ S₀ := Finset.insert_subset_iff.mpr
    ⟨hx_U_sdiff, hS₁'_sub.trans (Finset.erase_subset _ _)⟩
  have hS₁_card : S₁.card = Z₁.card := by
    rw [Finset.card_insert_of_notMem hx_not_S₁', hS₁'_card]; omega
  have hS₁_U : S₁ ⊆ U := hS₁_sub.trans Finset.sdiff_subset
  have hy_not_S₀ : y ∉ S₀ := fun h ↦ hyU (hS₀_U h)
  have hy_not_S₁ : y ∉ S₁ := fun h ↦ hyU (hS₁_U h)
  have hy_rem : y ∈ (W₀ \ S₀) \ S₁ :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hyW₀, hy_not_S₀⟩, hy_not_S₁⟩
  have hS₂'_le : Z₂.card - 1 ≤ (((W₀ \ S₀) \ S₁).erase y).card := by
    have hsdiff_card : (W₀ \ S₀).card ≤ ((W₀ \ S₀) \ S₁).card + S₁.card :=
      Finset.card_le_card_sdiff_add_card
    rw [Finset.card_sdiff_of_subset hS₀_W₀, hS₀_card, hS₁_card] at hsdiff_card
    rw [Finset.card_erase_of_mem hy_rem]
    omega
  obtain ⟨S₂', hS₂'_sub, hS₂'_card⟩ := Finset.exists_subset_card_eq hS₂'_le
  let S₂ : Finset V := insert y S₂'
  have hy_not_S₂' : y ∉ S₂' := fun h ↦ (Finset.mem_erase.mp (hS₂'_sub h)).1 rfl
  have hS₂_sub : S₂ ⊆ (W₀ \ S₀) \ S₁ := Finset.insert_subset_iff.mpr
    ⟨hy_rem, hS₂'_sub.trans (Finset.erase_subset _ _)⟩
  have hS₂_card : S₂.card = Z₂.card := by
    rw [Finset.card_insert_of_notMem hy_not_S₂', hS₂'_card]; omega
  have hS₂_W₀ : S₂ ⊆ W₀ := hS₂_sub.trans (Finset.sdiff_subset.trans Finset.sdiff_subset)
  have hS01 : Disjoint S₀ S₁ := Finset.disjoint_left.mpr fun v hv0 hv1 ↦
    (Finset.mem_sdiff.mp (hS₁_sub hv1)).2 hv0
  have hS02 : Disjoint S₀ S₂ := Finset.disjoint_left.mpr fun v hv0 hv2 ↦
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hS₂_sub hv2)).1).2 hv0
  have hS12 : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun v hv1 hv2 ↦
    (Finset.mem_sdiff.mp (hS₂_sub hv2)).2 hv1
  let e₀ : Z₀ ≃ S₀ := Fintype.equivOfCardEq (by simp [hS₀_card])
  let e₁ : Z₁ ≃ S₁ := Fintype.equivOfCardEq (by simp [hS₁_card])
  let e₂ : Z₂ ≃ S₂ := Fintype.equivOfCardEq (by simp [hS₂_card])
  let φFun : W → V := fun w ↦
    if h0 : w ∈ Z₀ then (e₀ ⟨w, h0⟩).1
    else if h1 : w ∈ Z₁ then (e₁ ⟨w, h1⟩).1
    else (e₂ ⟨w, (hZcov w).resolve_left h0 |>.resolve_left h1⟩).1
  have hφ0 : ∀ {w : W} (hw : w ∈ Z₀), φFun w = (e₀ ⟨w, hw⟩).1 := fun hw ↦ by simp [φFun, hw]
  have hφ1 : ∀ {w : W} (hw : w ∈ Z₁), φFun w = (e₁ ⟨w, hw⟩).1 := fun {w} hw ↦ by
    have h0 : w ∉ Z₀ := Finset.disjoint_right.mp h01 hw
    change (if h : w ∈ Z₀ then _ else if h' : w ∈ Z₁ then (e₁ ⟨w, h'⟩).1 else _) = _
    simp only [h0, hw, ↓reduceDIte]
  have hφ2 : ∀ {w : W} (hw : w ∈ Z₂), φFun w = (e₂ ⟨w, hw⟩).1 := fun {w} hw ↦ by
    have h0 : w ∉ Z₀ := Finset.disjoint_right.mp h02 hw
    have h1 : w ∉ Z₁ := Finset.disjoint_right.mp h12 hw
    change (if h : w ∈ Z₀ then _ else if h' : w ∈ Z₁ then _ else (e₂ ⟨w, _⟩).1) = _
    simp only [h0, h1, ↓reduceDIte]
  have hφ_mem0 : ∀ {w : W}, w ∈ Z₀ → φFun w ∈ S₀ := fun {w} hw ↦ hφ0 hw ▸ (e₀ ⟨w, hw⟩).2
  have hφ_mem1 : ∀ {w : W}, w ∈ Z₁ → φFun w ∈ S₁ := fun {w} hw ↦ hφ1 hw ▸ (e₁ ⟨w, hw⟩).2
  have hφ_mem2 : ∀ {w : W}, w ∈ Z₂ → φFun w ∈ S₂ := fun {w} hw ↦ hφ2 hw ▸ (e₂ ⟨w, hw⟩).2
  have hφ_inj : Function.Injective φFun := fun w₁ w₂ heq ↦ by
    rcases hZcov w₁ with h1 | h1 | h1 <;> rcases hZcov w₂ with h2 | h2 | h2
    · rw [hφ0 h1, hφ0 h2] at heq
      exact congrArg Subtype.val (e₀.injective (Subtype.ext heq))
    · exact absurd (heq ▸ hφ_mem0 h1) (Finset.disjoint_right.mp hS01 (hφ_mem1 h2))
    · exact absurd (heq ▸ hφ_mem0 h1) (Finset.disjoint_right.mp hS02 (hφ_mem2 h2))
    · exact absurd (heq.symm ▸ hφ_mem0 h2) (Finset.disjoint_right.mp hS01 (hφ_mem1 h1))
    · rw [hφ1 h1, hφ1 h2] at heq
      exact congrArg Subtype.val (e₁.injective (Subtype.ext heq))
    · exact absurd (heq ▸ hφ_mem1 h1) (Finset.disjoint_right.mp hS12 (hφ_mem2 h2))
    · exact absurd (heq.symm ▸ hφ_mem0 h2) (Finset.disjoint_right.mp hS02 (hφ_mem2 h1))
    · exact absurd (heq.symm ▸ hφ_mem1 h2) (Finset.disjoint_right.mp hS12 (hφ_mem2 h1))
    · rw [hφ2 h1, hφ2 h2] at heq
      exact congrArg Subtype.val (e₂.injective (Subtype.ext heq))
  let φ : W ↪ V := ⟨φFun, hφ_inj⟩
  have hφ_H' : ∀ ⦃u v : W⦄, H.Adj u v → s(u, v) ≠ s(a, b) →
      (G.bootstrapIter H i).Adj (φ u) (φ v) := fun u v huv hne ↦ by
    have hH'uv : H'.Adj u v := deleteEdges_adj.mpr ⟨huv, hne⟩
    have hne_φ : φ u ≠ φ v := φ.injective.ne huv.ne
    rcases hZcov u with hu | hu | hu <;> rcases hZcov v with hv | hv | hv
    · exact hU (hS₀_U (hφ_mem0 hu)) (hS₀_U (hφ_mem0 hv)) hne_φ
    · exact hU (hS₀_U (hφ_mem0 hu)) (hS₁_U (hφ_mem1 hv)) hne_φ
    · exact hW₀ (hS₀_W₀ (hφ_mem0 hu)) (hS₂_W₀ (hφ_mem2 hv)) hne_φ
    · exact hU (hS₁_U (hφ_mem1 hu)) (hS₀_U (hφ_mem0 hv)) hne_φ
    · exact hU (hS₁_U (hφ_mem1 hu)) (hS₁_U (hφ_mem1 hv)) hne_φ
    · exact absurd hH'uv (hno_edge hu hv)
    · exact hW₀ (hS₂_W₀ (hφ_mem2 hu)) (hS₀_W₀ (hφ_mem0 hv)) hne_φ
    · exact absurd hH'uv.symm (hno_edge hv hu)
    · exact hW₀ (hS₂_W₀ (hφ_mem2 hu)) (hS₂_W₀ (hφ_mem2 hv)) hne_φ
  let ψ : H.Copy (G.bootstrapIter H (i + 1)) := ⟨⟨φ, fun {u v} huv ↦ by
    by_cases hne : s(u, v) = s(a, b)
    · rw [bootstrapIter_succ, bootstrapStep_adj]
      rcases Sym2.eq_iff.mp hne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inr ⟨u, v, hab, φ, rfl, rfl, hφ_H'⟩
      · exact .inr ⟨u, v, hab.symm, φ, rfl, rfl,
          fun p q hpq hne' ↦ hφ_H' hpq (by simpa [Sym2.eq_swap] using hne')⟩
    · exact le_bootstrapStep _ _ (hφ_H' huv hne)⟩, φ.injective⟩
  let u₀ : W := (e₁.symm ⟨x, Finset.mem_insert_self x S₁'⟩).1
  let v₀ : W := (e₂.symm ⟨y, Finset.mem_insert_self y S₂'⟩).1
  have hφ_u₀ : ψ u₀ = x := by
    change φFun u₀ = x
    rw [hφ1 (e₁.symm ⟨x, Finset.mem_insert_self x S₁'⟩).2]
    simp
  have hφ_v₀ : ψ v₀ = y := by
    change φFun v₀ = y
    rw [hφ2 (e₂.symm ⟨y, Finset.mem_insert_self y S₂'⟩).2]
    simp
  have huv_ne : u₀ ≠ v₀ := fun h ↦ hxW₀ (by rw [← hφ_u₀, h, hφ_v₀]; exact hyW₀)
  rw [← hφ_u₀, ← hφ_v₀]
  exact adj_bootstrapIter_of_copy hab hself ψ huv_ne

/-- If `H` is a finite self-percolating graph with an edge `s(a, b)` whose deletion leaves vertex
connectivity at most `2`, then any two cliques `U` and `W₀` of size at least `Fintype.card W`
sharing at least `2` vertices in `G.bootstrapIter H i` merge into a single clique on `U ∪ W₀` by
time `i + (Fintype.card W) ^ 2`. -/
theorem isClique_union_bootstrapIter_of_vertexConnectivity_le_two {V W : Type*} [Fintype W]
    [DecidableEq V] {H : SimpleGraph W} {a b : W} (hab : H.Adj a b)
    (hκ : (H.deleteEdges {s(a, b)}).vertexConnectivity ≤ 2)
    (hself : H.bootstrapClosure H = ⊤)
    {G : SimpleGraph V} {i : ℕ} {U W₀ : Finset V}
    (hUcard : Fintype.card W ≤ U.card) (hW₀card : Fintype.card W ≤ W₀.card)
    (hinter : 2 ≤ (U ∩ W₀).card)
    (hU : (G.bootstrapIter H i).IsClique (U : Set V))
    (hW₀ : (G.bootstrapIter H i).IsClique (W₀ : Set V)) :
    (G.bootstrapIter H (i + (Fintype.card W) ^ 2)).IsClique ((U ∪ W₀ : Finset V) : Set V) := by
  intro x hx y hy hxy
  have hx' : x ∈ U ∨ x ∈ W₀ := Finset.mem_union.mp (Finset.mem_coe.mp hx)
  have hy' : y ∈ U ∨ y ∈ W₀ := Finset.mem_union.mp (Finset.mem_coe.mp hy)
  have hmono := G.bootstrapIter_mono_nat H (Nat.le_add_right i ((Fintype.card W) ^ 2))
  by_cases hxU : x ∈ U
  · by_cases hyU : y ∈ U
    · exact hmono (hU hxU hyU hxy)
    · have hyW₀ : y ∈ W₀ := hy'.resolve_left hyU
      by_cases hxW₀ : x ∈ W₀
      · exact hmono (hW₀ hxW₀ hyW₀ hxy)
      · exact adj_between_cliques_of_vertexCut hab hκ hself hUcard hW₀card hinter hU hW₀
          hxU hxW₀ hyW₀ hyU
  · have hxW₀ : x ∈ W₀ := hx'.resolve_left hxU
    by_cases hyW₀ : y ∈ W₀
    · exact hmono (hW₀ hxW₀ hyW₀ hxy)
    · have hyU : y ∈ U := hy'.resolve_right hyW₀
      exact (adj_between_cliques_of_vertexCut hab hκ hself hUcard hW₀card hinter hU hW₀
        hyU hyW₀ hxW₀ hxU).symm

/-! ### 2. Linear Upper Bound on Bootstrap Running Time -/

/-- If `H` is a finite self-percolating graph with an edge `s(a, b)` whose deletion leaves vertex
connectivity at most `2`, then for every finite graph `G` on `V`,
`G.bootstrapTime H ≤ (Fintype.card W) ^ 2 + 2 * (Fintype.card W) ^ 2 * Fintype.card V`. -/
theorem bootstrapTime_le_of_vertexConnectivity_le_two {V W : Type*} [Fintype V] [Fintype W]
    {H : SimpleGraph W} {a b : W} (hab : H.Adj a b)
    (hκ : (H.deleteEdges {s(a, b)}).vertexConnectivity ≤ 2)
    (hself : H.bootstrapClosure H = ⊤) (G : SimpleGraph V) :
    G.bootstrapTime H ≤ (Fintype.card W) ^ 2 + 2 * (Fintype.card W) ^ 2 * Fintype.card V := by
  classical
  set τ : ℕ := G.bootstrapTime H
  set c : ℕ := (Fintype.card W) ^ 2
  rcases Nat.eq_zero_or_pos τ with hτ0 | hτpos
  · omega
  obtain ⟨copies, hcopies_step, hcopies_inter⟩ := exists_bootstrap_copy_seq G H
  let R : Fin τ → Finset V := fun k ↦ Finset.univ.image (copies k)
  let Vset : ℕ → Finset V := fun m ↦ (Finset.univ.filter fun k : Fin τ ↦ k.1 ≤ m).biUnion R
  have hR_card : ∀ k : Fin τ, (R k).card = Fintype.card W := fun k ↦ by
    have hinj : Function.Injective (copies k) := (copies k).injective
    dsimp only [R]
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
  have hR_sub_Vset : ∀ (k : Fin τ) {m : ℕ}, k.1 ≤ m → R k ⊆ Vset m := fun k _ hkm ↦
    Finset.subset_biUnion_of_mem R (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkm⟩)
  have hVset_mono : ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ → Vset m₁ ⊆ Vset m₂ := fun hle ↦
    Finset.biUnion_subset_biUnion_of_subset_left R fun k hk ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ k, (Finset.mem_filter.mp hk).2.trans hle⟩
  have hR_clique : ∀ k : Fin τ, (G.bootstrapIter H (k.1 + c)).IsClique (R k : Set V) := fun k ↦ by
    obtain ⟨c', hc'_eq, _⟩ := hcopies_step k
    have hcoe : ∀ w : W, copies k w = c' w := fun w ↦ by rw [hc'_eq]; rfl
    intro u hu v hv huv
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
    rw [hcoe x, hcoe y]
    exact adj_bootstrapIter_of_copy hab hself c' fun h ↦ huv (congrArg (copies k) h)
  have hle_of_sub_clique : ∀ {S : Finset V} {t : ℕ} (k : Fin τ),
      R k ⊆ S → (G.bootstrapIter H t).IsClique (S : Set V) → k.1 < t := fun {S t} k hsub hcl ↦ by
    obtain ⟨_, _, x₀, y₀, hx₀y₀, hnot, _⟩ := hcopies_step k
    have hne : copies k x₀ ≠ copies k y₀ := (copies k).injective.ne hx₀y₀.ne
    have hadj_t : (G.bootstrapIter H t).Adj (copies k x₀) (copies k y₀) :=
      hcl (hsub (Finset.mem_image_of_mem _ (Finset.mem_univ x₀)))
        (hsub (Finset.mem_image_of_mem _ (Finset.mem_univ y₀))) hne
    by_contra! htk
    exact hnot (G.bootstrapIter_mono_nat H htk hadj_t)
  have hR_inter : ∀ (k : ℕ) (hk : k + 1 < τ),
      2 ≤ (R ⟨k, Nat.lt_of_succ_lt hk⟩ ∩ R ⟨k + 1, hk⟩).card := fun k hk ↦ by
    have h := hcopies_inter k hk
    have hcoe : ((R ⟨k, Nat.lt_of_succ_lt hk⟩ ∩ R ⟨k + 1, hk⟩ : Finset V) : Set V) =
        Set.range (copies ⟨k, Nat.lt_of_succ_lt hk⟩) ∩ Set.range (copies ⟨k + 1, hk⟩) := by
      ext v; simp [R]
    rwa [← hcoe, Set.ncard_coe_finset] at h
  have hind : ∀ d : ℕ, ∀ (m : ℕ) (hm : m < τ) (t : ℕ),
      Fintype.card V - (Vset m).card ≤ d →
      (G.bootstrapIter H t).IsClique (Vset m : Set V) →
      τ ≤ t + 2 * c * d := by
    intro d
    induction d with
    | zero =>
      intro m _ t hd hcl
      have huniv : Vset m = Finset.univ := Finset.eq_univ_of_card (Vset m) (by
        have hle := Finset.card_le_univ (Vset m); omega)
      have hlast : R ⟨τ - 1, by omega⟩ ⊆ Vset m := by rw [huniv]; exact Finset.subset_univ _
      have hlt : τ - 1 < t := hle_of_sub_clique ⟨τ - 1, by omega⟩ hlast hcl
      omega
    | succ d ih =>
      intro m hm t hd hcl
      by_cases hex : ∃ k : ℕ, ∃ hk : k < τ, ¬ R ⟨k, hk⟩ ⊆ Vset m
      · let k₀ : ℕ := Nat.find hex
        obtain ⟨hk₀, hnot_sub⟩ := Nat.find_spec hex
        have hmin : ∀ j < k₀, ∀ hj : j < τ, R ⟨j, hj⟩ ⊆ Vset m := fun j hj hjt ↦ by
          by_contra hnotj
          exact Nat.find_min hex hj ⟨hjt, hnotj⟩
        have hm_lt : m < k₀ := by
          by_contra! hk₀_le
          exact hnot_sub (hR_sub_Vset ⟨k₀, hk₀⟩ hk₀_le)
        have hk₀_le_t : k₀ ≤ t := by
          by_contra! ht_lt
          have hsub_t : R ⟨t, ht_lt.trans hk₀⟩ ⊆ Vset m := hmin t ht_lt (ht_lt.trans hk₀)
          have hlt : t < t := hle_of_sub_clique ⟨t, ht_lt.trans hk₀⟩ hsub_t hcl
          omega
        have hVset_k₀ : Vset k₀ = Vset m ∪ R ⟨k₀, hk₀⟩ := by
          ext v
          rw [Finset.mem_union]
          constructor
          · intro hv
            obtain ⟨j, hj, hvj⟩ := Finset.mem_biUnion.mp hv
            have hj_le : j.1 ≤ k₀ := (Finset.mem_filter.mp hj).2
            rcases Nat.lt_or_eq_of_le hj_le with hj_lt | hj_eq
            · exact .inl (hmin j.1 hj_lt j.2 hvj)
            · right; rwa [show (⟨k₀, hk₀⟩ : Fin τ) = j from Fin.ext hj_eq.symm]
          · rintro (hvm | hvk₀)
            · exact hVset_mono hm_lt.le hvm
            · exact hR_sub_Vset ⟨k₀, hk₀⟩ le_rfl hvk₀
        have hVset_m_card : Fintype.card W ≤ (Vset m).card := by
          rw [← hR_card ⟨m, hm⟩]
          exact Finset.card_le_card (hR_sub_Vset ⟨m, hm⟩ le_rfl)
        have hR_k₀_card : Fintype.card W ≤ (R ⟨k₀, hk₀⟩).card := (hR_card ⟨k₀, hk₀⟩).ge
        have hinter_k₀ : 2 ≤ (Vset m ∩ R ⟨k₀, hk₀⟩).card := by
          have hk₀_pos : 0 < k₀ := by omega
          have hprev_lt : k₀ - 1 < k₀ := by omega
          have hprev_sub : R ⟨k₀ - 1, by omega⟩ ⊆ Vset m := hmin (k₀ - 1) hprev_lt (by omega)
          have heq_fin : (⟨k₀ - 1 + 1, by omega⟩ : Fin τ) = ⟨k₀, hk₀⟩ :=
            Fin.ext (by dsimp only; omega)
          have h2 : 2 ≤ (R ⟨k₀ - 1, by omega⟩ ∩ R ⟨k₀, hk₀⟩).card := by
            rw [← heq_fin]; exact hR_inter (k₀ - 1) (by omega)
          exact h2.trans (Finset.card_le_card (Finset.inter_subset_inter_right hprev_sub))
        have hcl_m_tc : (G.bootstrapIter H (t + c)).IsClique (Vset m : Set V) :=
          hcl.mono (G.bootstrapIter_mono_nat H (Nat.le_add_right t c))
        have hcl_k₀_tc : (G.bootstrapIter H (t + c)).IsClique (R ⟨k₀, hk₀⟩ : Set V) :=
          (hR_clique ⟨k₀, hk₀⟩).mono
            (G.bootstrapIter_mono_nat H (by change k₀ + c ≤ t + c; omega))
        have hcl_union := isClique_union_bootstrapIter_of_vertexConnectivity_le_two hab hκ hself
          hVset_m_card hR_k₀_card hinter_k₀ hcl_m_tc hcl_k₀_tc
        have hcl_k₀ : (G.bootstrapIter H (t + 2 * c)).IsClique (Vset k₀ : Set V) := by
          rw [hVset_k₀]
          convert hcl_union using 2
          omega
        have hlt_card : (Vset m).card < (Vset k₀).card := by
          obtain ⟨v, hvR, hv_not⟩ := Finset.not_subset.mp hnot_sub
          have hsub : Vset m ⊆ Vset k₀ := hVset_mono hm_lt.le
          have hv_k₀ : v ∈ Vset k₀ := by rw [hVset_k₀]; exact Finset.mem_union_right _ hvR
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨hsub, fun heq ↦ hv_not (heq ▸ hv_k₀)⟩)
        have hle_univ : (Vset k₀).card ≤ Fintype.card V := Finset.card_le_univ _
        have hih := ih k₀ hk₀ (t + 2 * c) (by omega) hcl_k₀
        linarith
      · push Not at hex
        have hlast : R ⟨τ - 1, by omega⟩ ⊆ Vset m := hex (τ - 1) (by omega)
        have hlt : τ - 1 < t := hle_of_sub_clique ⟨τ - 1, by omega⟩ hlast hcl
        omega
  have hVset0 : Vset 0 = R ⟨0, hτpos⟩ := by
    ext v
    simp only [Vset, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, hk0, hvk⟩
      rwa [show (⟨0, hτpos⟩ : Fin τ) = k from Fin.ext (Nat.le_zero.mp hk0).symm]
    · intro hv0
      exact ⟨⟨0, hτpos⟩, le_rfl, hv0⟩
  have hcl0 : (G.bootstrapIter H c).IsClique (Vset 0 : Set V) := by
    rw [hVset0]
    simpa using hR_clique ⟨0, hτpos⟩
  exact hind (Fintype.card V) 0 hτpos c (Nat.sub_le _ _) hcl0

/-- Explicit linear upper bound on the extremal `H`-bootstrap running time `maxBootstrapTime H n`
when `H` is self-percolating and has an edge `s(a, b)` with `(H - e).vertexConnectivity ≤ 2`. -/
theorem maxBootstrapTime_le_of_vertexConnectivity_le_two {W : Type*} [Fintype W]
    {H : SimpleGraph W} {a b : W} (hab : H.Adj a b)
    (hκ : (H.deleteEdges {s(a, b)}).vertexConnectivity ≤ 2)
    (hself : H.bootstrapClosure H = ⊤) (n : ℕ) :
    maxBootstrapTime H n ≤ (Fintype.card W) ^ 2 + 2 * (Fintype.card W) ^ 2 * n :=
  maxBootstrapTime_le_iff.mpr fun G ↦ by
    simpa using bootstrapTime_le_of_vertexConnectivity_le_two hab hκ hself G

/-- Asymptotic linear upper bound: if `H` is a finite self-percolating graph with an edge `s(a, b)`
whose deletion leaves vertex connectivity at most `2`, then `maxBootstrapTime H n = O(n)`. -/
theorem isBigO_maxBootstrapTime_id_of_vertexConnectivity_le_two {W : Type*} [Finite W]
    {H : SimpleGraph W} {a b : W} (hab : H.Adj a b)
    (hκ : (H.deleteEdges {s(a, b)}).vertexConnectivity ≤ 2)
    (hself : H.bootstrapClosure H = ⊤) :
    (fun n : ℕ ↦ (maxBootstrapTime H n : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  let _ : Fintype W := Fintype.ofFinite W
  let c : ℕ := (Fintype.card W) ^ 2
  refine Asymptotics.IsBigO.of_bound ((3 * c : ℕ) : ℝ)
    (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hnat : maxBootstrapTime H n ≤ (3 * c) * n := by
    have h1 := maxBootstrapTime_le_of_vertexConnectivity_le_two hab hκ hself n
    have hcn : c ≤ c * n := Nat.le_mul_of_pos_right c hn
    have hmul : c + 2 * c * n ≤ (3 * c) * n := by nlinarith
    exact h1.trans hmul
  exact_mod_cast hnat

end ConnectivityUpperBound

/-! ### 3. Glued-Clique Family `H'_k` -/

section GluedCliquesGraph

/-- The `(2k - 2)`-vertex graph `H'_k` formed by gluing two `k`-cliques `{i | i.1 < k}` and
`{i | i.1 < 2 ∨ k ≤ i.1}` along `{0, 1}` and adding the cross-edge `{2, k}` (intended for
`k ≥ 3`). -/
def gluedCliquesGraph (k : ℕ) : SimpleGraph (Fin (2 * k - 2)) where
  Adj u v := u ≠ v ∧
    ((u.1 < k ∧ v.1 < k) ∨
      ((u.1 < 2 ∨ k ≤ u.1) ∧ (v.1 < 2 ∨ k ≤ v.1)) ∨
      (u.1 = 2 ∧ v.1 = k) ∨ (u.1 = k ∧ v.1 = 2))
  symm := ⟨by
    rintro u v ⟨hne, h⟩
    refine ⟨hne.symm, ?_⟩
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inl ⟨h2, h1⟩
    · exact .inr (.inl ⟨h2, h1⟩)
    · exact .inr (.inr (.inr ⟨h2, h1⟩))
    · exact .inr (.inr (.inl ⟨h2, h1⟩))⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `SimpleGraph.gluedCliquesGraph`. -/
lemma gluedCliquesGraph_def (k : ℕ) :
    gluedCliquesGraph k =
      { Adj := fun u v ↦ u ≠ v ∧
          ((u.1 < k ∧ v.1 < k) ∨
            ((u.1 < 2 ∨ k ≤ u.1) ∧ (v.1 < 2 ∨ k ≤ v.1)) ∨
            (u.1 = 2 ∧ v.1 = k) ∨ (u.1 = k ∧ v.1 = 2))
        symm := (gluedCliquesGraph k).symm
        loopless := (gluedCliquesGraph k).loopless } := rfl

/-- Adjacency characterization of `SimpleGraph.gluedCliquesGraph`. -/
@[simp, grind =]
theorem gluedCliquesGraph_adj {k : ℕ} {u v : Fin (2 * k - 2)} :
    (gluedCliquesGraph k).Adj u v ↔ u ≠ v ∧
      ((u.1 < k ∧ v.1 < k) ∨
        ((u.1 < 2 ∨ k ≤ u.1) ∧ (v.1 < 2 ∨ k ≤ v.1)) ∨
        (u.1 = 2 ∧ v.1 = k) ∨ (u.1 = k ∧ v.1 = 2)) := Iff.rfl

/-- Decidability of adjacency in `SimpleGraph.gluedCliquesGraph`. -/
instance instDecidableRelGluedCliquesGraphAdj (k : ℕ) :
    DecidableRel (gluedCliquesGraph k).Adj :=
  fun u v ↦ inferInstanceAs <| Decidable (u ≠ v ∧
    ((u.1 < k ∧ v.1 < k) ∨
      ((u.1 < 2 ∨ k ≤ u.1) ∧ (v.1 < 2 ∨ k ≤ v.1)) ∨
      (u.1 = 2 ∧ v.1 = k) ∨ (u.1 = k ∧ v.1 = 2)))

private lemma gluedCliquesGraph_adj_zero {k : ℕ} (hk : 3 ≤ k) {v : Fin (2 * k - 2)}
    (hv : v ≠ ⟨0, by omega⟩) : (gluedCliquesGraph k).Adj ⟨0, by omega⟩ v := by
  rw [gluedCliquesGraph_adj]
  refine ⟨hv.symm, ?_⟩
  by_cases hvk : v.1 < k
  · exact .inl ⟨by dsimp only; omega, hvk⟩
  · exact .inr (.inl ⟨.inl (by dsimp only; omega), .inr (by omega)⟩)

/-- For `k ≥ 3`, `gluedCliquesGraph k` is connected (vertex `0` is adjacent to every other
vertex). -/
theorem gluedCliquesGraph_connected {k : ℕ} (hk : 3 ≤ k) : (gluedCliquesGraph k).Connected := by
  let z : Fin (2 * k - 2) := ⟨0, by omega⟩
  have hnonempty : Nonempty (Fin (2 * k - 2)) := ⟨z⟩
  have hreach : ∀ v : Fin (2 * k - 2), (gluedCliquesGraph k).Reachable z v := fun v ↦ by
    by_cases hv : v = z
    · exact hv ▸ .rfl
    · exact (gluedCliquesGraph_adj_zero hk hv).reachable
  exact ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩

private lemma card_filter_val_lt {N m : ℕ} (hm : m ≤ N) :
    (Finset.univ.filter fun v : Fin N ↦ v.1 < m).card = m := by
  refine (Finset.card_bij (fun v _ ↦ v.1)
    (fun _ hv ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hv).2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    fun j hj ↦ ⟨⟨j, (Finset.mem_range.mp hj).trans_le hm⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩, rfl⟩).trans
    (Finset.card_range m)

private lemma card_filter_lt_two_or_ge_k {k : ℕ} (hk : 3 ≤ k) :
    (Finset.univ.filter fun v : Fin (2 * k - 2) ↦ v.1 < 2 ∨ k ≤ v.1).card = k := by
  let S₁ : Finset (Fin (2 * k - 2)) := Finset.univ.filter fun v ↦ v.1 < 2
  let S₂ : Finset (Fin (2 * k - 2)) := Finset.univ.filter fun v ↦ k ≤ v.1
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun v hv1 hv2 ↦ by
    have h1 := (Finset.mem_filter.mp hv1).2
    have h2 := (Finset.mem_filter.mp hv2).2
    omega
  have hunion : (Finset.univ.filter fun v : Fin (2 * k - 2) ↦ v.1 < 2 ∨ k ≤ v.1) = S₁ ∪ S₂ := by
    ext v; simp [S₁, S₂]
  have hS₁ : S₁.card = 2 := card_filter_val_lt (by omega)
  have hS₂ : S₂.card = k - 2 := by
    refine (Finset.card_bij (fun v _ ↦ v.1 - k)
      (fun v hv ↦ Finset.mem_range.mpr (by have := v.2; have := (Finset.mem_filter.mp hv).2; omega))
      (fun v₁ hv₁ v₂ hv₂ h ↦ Fin.ext (by
        have := (Finset.mem_filter.mp hv₁).2; have := (Finset.mem_filter.mp hv₂).2; omega))
      fun m hm ↦ ⟨⟨m + k, by have := Finset.mem_range.mp hm; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
        by dsimp only; omega⟩).trans
      (Finset.card_range (k - 2))
  rw [hunion, Finset.card_union_of_disjoint hdisj, hS₁, hS₂]
  omega

private lemma sub_one_le_degree_gluedCliquesGraph {k : ℕ} (hk : 3 ≤ k) (u : Fin (2 * k - 2)) :
    k - 1 ≤ (gluedCliquesGraph k).degree u := by
  rw [← card_neighborFinset_eq_degree]
  by_cases huk : u.1 < k
  · let C₁ : Finset (Fin (2 * k - 2)) := Finset.univ.filter fun v ↦ v.1 < k
    have huC₁ : u ∈ C₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ u, huk⟩
    have hsub : C₁.erase u ⊆ (gluedCliquesGraph k).neighborFinset u := fun v hv ↦ by
      obtain ⟨hne, hvC₁⟩ := Finset.mem_erase.mp hv
      rw [mem_neighborFinset, gluedCliquesGraph_adj]
      exact ⟨hne.symm, .inl ⟨huk, (Finset.mem_filter.mp hvC₁).2⟩⟩
    have hcard : (C₁.erase u).card = k - 1 := by
      rw [Finset.card_erase_of_mem huC₁, card_filter_val_lt (by omega)]
    exact hcard ▸ Finset.card_le_card hsub
  · let C₂ : Finset (Fin (2 * k - 2)) := Finset.univ.filter fun v ↦ v.1 < 2 ∨ k ≤ v.1
    have huC₂ : u ∈ C₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ u, .inr (by omega)⟩
    have hsub : C₂.erase u ⊆ (gluedCliquesGraph k).neighborFinset u := fun v hv ↦ by
      obtain ⟨hne, hvC₂⟩ := Finset.mem_erase.mp hv
      rw [mem_neighborFinset, gluedCliquesGraph_adj]
      exact ⟨hne.symm, .inr (.inl ⟨.inr (by omega), (Finset.mem_filter.mp hvC₂).2⟩)⟩
    have hcard : (C₂.erase u).card = k - 1 := by
      rw [Finset.card_erase_of_mem huC₂, card_filter_lt_two_or_ge_k hk]
    exact hcard ▸ Finset.card_le_card hsub

/-- For `k ≥ 3`, `gluedCliquesGraph k` has minimum degree at least `2`. -/
theorem gluedCliquesGraph_two_le_minDegree {k : ℕ} (hk : 3 ≤ k) :
    2 ≤ (gluedCliquesGraph k).minDegree := by
  have hnonempty : Nonempty (Fin (2 * k - 2)) := ⟨⟨0, by omega⟩⟩
  exact le_minDegree_of_forall_le_degree _ 2 fun u ↦ by
    have := sub_one_le_degree_gluedCliquesGraph hk u; omega

/-- For `k ≥ 3`, `gluedCliquesGraph k` has maximum degree at least `3`. -/
theorem gluedCliquesGraph_three_le_maxDegree {k : ℕ} (hk : 3 ≤ k) :
    3 ≤ (gluedCliquesGraph k).maxDegree := by
  let z : Fin (2 * k - 2) := ⟨0, by omega⟩
  have hnbr : (gluedCliquesGraph k).neighborFinset z = Finset.univ.erase z := by
    ext v
    simp only [mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun h ↦ h.ne', fun hv ↦ gluedCliquesGraph_adj_zero hk hv⟩
  have hdeg : (gluedCliquesGraph k).degree z = 2 * k - 3 := by
    rw [← card_neighborFinset_eq_degree, hnbr, Finset.card_erase_of_mem (Finset.mem_univ z),
      Finset.card_univ, Fintype.card_fin]
    omega
  exact (by omega : 3 ≤ 2 * k - 3).trans (hdeg ▸ (gluedCliquesGraph k).degree_le_maxDegree z)

/-- For `k ≥ 4`, `gluedCliquesGraph k` has minimum degree exactly `k - 1`. -/
theorem gluedCliquesGraph_minDegree_eq {k : ℕ} (hk : 4 ≤ k) :
    (gluedCliquesGraph k).minDegree = k - 1 := by
  have hk3 : 3 ≤ k := by omega
  have hnonempty : Nonempty (Fin (2 * k - 2)) := ⟨⟨0, by omega⟩⟩
  refine le_antisymm ?_ (le_minDegree_of_forall_le_degree _ (k - 1)
    (sub_one_le_degree_gluedCliquesGraph hk3))
  let u₀ : Fin (2 * k - 2) := ⟨3, by omega⟩
  let C₁ : Finset (Fin (2 * k - 2)) := Finset.univ.filter fun v ↦ v.1 < k
  have hnbr : (gluedCliquesGraph k).neighborFinset u₀ = C₁.erase u₀ := by
    ext v
    simp only [mem_neighborFinset, gluedCliquesGraph_adj, Finset.mem_erase, C₁,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hne, h⟩
      refine ⟨hne.symm, ?_⟩
      rcases h with ⟨_, hv⟩ | ⟨hu, _⟩ | ⟨hu, _⟩ | ⟨hu, _⟩
      · exact hv
      · simp [u₀] at hu; omega
      · simp [u₀] at hu
      · simp [u₀] at hu; omega
    · rintro ⟨hne, hv⟩
      exact ⟨hne.symm, .inl ⟨by simp [u₀]; omega, hv⟩⟩
  have hu₀C₁ : u₀ ∈ C₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, by simp [u₀]; omega⟩
  have hdeg : (gluedCliquesGraph k).degree u₀ = k - 1 := by
    rw [← card_neighborFinset_eq_degree, hnbr, Finset.card_erase_of_mem hu₀C₁,
      card_filter_val_lt (by omega)]
  exact hdeg ▸ (gluedCliquesGraph k).minDegree_le_degree u₀

/-- At `k = 3`, `gluedCliquesGraph 3` is complete on `4` vertices and therefore has minimum degree
`3` (rather than `3 - 1 = 2`). -/
theorem gluedCliquesGraph_three_minDegree : (gluedCliquesGraph 3).minDegree = 3 := by
  decide

private lemma gluedCliquesGraph_bootstrapStep_adj_of_lt_ge {k : ℕ} (hk : 3 ≤ k)
    {u v : Fin (2 * k - 2)} (hu2 : 2 ≤ u.1) (huk : u.1 < k) (hvk : k ≤ v.1) :
    ((gluedCliquesGraph k).bootstrapStep (gluedCliquesGraph k)).Adj u v := by
  let a₀ : Fin (2 * k - 2) := ⟨2, by omega⟩
  let b₀ : Fin (2 * k - 2) := ⟨k, by omega⟩
  let σ : Equiv.Perm (Fin (2 * k - 2)) := (Equiv.swap a₀ u).trans (Equiv.swap b₀ v)
  have hu_ne_b₀ : u ≠ b₀ := fun h ↦ by have := congrArg Fin.val h; simp [b₀] at this; omega
  have hu_ne_v : u ≠ v := fun h ↦ by have := congrArg Fin.val h; omega
  have hb₀_ne_a₀ : b₀ ≠ a₀ := fun h ↦ by have := congrArg Fin.val h; simp [a₀, b₀] at this; omega
  have hσ_a₀ : σ a₀ = u := by
    simp [σ, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hu_ne_b₀ hu_ne_v]
  have hσ_b₀ : σ b₀ = v := by
    simp [σ, Equiv.swap_apply_of_ne_of_ne hb₀_ne_a₀ hu_ne_b₀.symm, Equiv.swap_apply_left]
  have hσ_lt_k : ∀ x : Fin (2 * k - 2), x.1 < k → (σ x).1 < k := fun x hx ↦ by
    have hx_ne_b₀ : x ≠ b₀ := fun h ↦ by have := congrArg Fin.val h; simp [b₀] at this; omega
    have hx_ne_v : x ≠ v := fun h ↦ by have := congrArg Fin.val h; omega
    have h1 : (Equiv.swap a₀ u x).1 < k := by
      by_cases hxa : x = a₀
      · subst hxa; simpa [Equiv.swap_apply_left] using huk
      · by_cases hxu : x = u
        · subst hxu; simpa [Equiv.swap_apply_right, a₀] using (by omega : 2 < k)
        · simpa [Equiv.swap_apply_of_ne_of_ne hxa hxu] using hx
    have h1_ne_b₀ : Equiv.swap a₀ u x ≠ b₀ := fun h ↦ by
      have := congrArg Fin.val h; simp [b₀] at this; omega
    have h1_ne_v : Equiv.swap a₀ u x ≠ v := fun h ↦ by
      have := congrArg Fin.val h; omega
    simpa [σ, Equiv.swap_apply_of_ne_of_ne h1_ne_b₀ h1_ne_v] using h1
  have hσ_lt2_or_ge : ∀ x : Fin (2 * k - 2), x.1 < 2 ∨ k ≤ x.1 →
      (σ x).1 < 2 ∨ k ≤ (σ x).1 := fun x hx ↦ by
    rcases hx with hx2 | hxk
    · have hxa : x ≠ a₀ := fun h ↦ by have := congrArg Fin.val h; simp [a₀] at this; omega
      have hxu : x ≠ u := fun h ↦ by have := congrArg Fin.val h; omega
      have hxb : x ≠ b₀ := fun h ↦ by have := congrArg Fin.val h; simp [b₀] at this; omega
      have hxv : x ≠ v := fun h ↦ by have := congrArg Fin.val h; omega
      left
      simpa [σ, Equiv.swap_apply_of_ne_of_ne hxa hxu, Equiv.swap_apply_of_ne_of_ne hxb hxv]
        using hx2
    · have hxa : x ≠ a₀ := fun h ↦ by have := congrArg Fin.val h; simp [a₀] at this; omega
      have hxu : x ≠ u := fun h ↦ by have := congrArg Fin.val h; omega
      right
      have hstep : σ x = Equiv.swap b₀ v x := by
        simp [σ, Equiv.swap_apply_of_ne_of_ne hxa hxu]
      rw [hstep]
      by_cases hxb : x = b₀
      · subst hxb; simpa [Equiv.swap_apply_left] using hvk
      · by_cases hxv : x = v
        · subst hxv; simp [Equiv.swap_apply_right, b₀]
        · simpa [Equiv.swap_apply_of_ne_of_ne hxb hxv] using hxk
  have ha₀b₀ : (gluedCliquesGraph k).Adj a₀ b₀ := by
    rw [gluedCliquesGraph_adj]
    exact ⟨hb₀_ne_a₀.symm, .inr (.inr (.inl ⟨rfl, rfl⟩))⟩
  rw [bootstrapStep_adj]
  refine .inr ⟨a₀, b₀, ha₀b₀, σ.toEmbedding, hσ_a₀, hσ_b₀, fun x y hxy hne ↦ ?_⟩
  rw [gluedCliquesGraph_adj] at hxy ⊢
  refine ⟨σ.injective.ne hxy.1, ?_⟩
  rcases hxy.2 with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact .inl ⟨hσ_lt_k x hx, hσ_lt_k y hy⟩
  · exact .inr (.inl ⟨hσ_lt2_or_ge x hx, hσ_lt2_or_ge y hy⟩)
  · exfalso; exact hne (by
      have hx' : x = a₀ := Fin.ext hx
      have hy' : y = b₀ := Fin.ext hy
      simp [hx', hy'])
  · exfalso; exact hne (by
      have hx' : x = b₀ := Fin.ext hx
      have hy' : y = a₀ := Fin.ext hy
      simp [hx', hy', Sym2.eq_swap])

/-- For `k ≥ 3`, `gluedCliquesGraph k` is self-percolating (its closure equals `⊤` after one
step). -/
theorem gluedCliquesGraph_bootstrapClosure_eq_top {k : ℕ} (hk : 3 ≤ k) :
    (gluedCliquesGraph k).bootstrapClosure (gluedCliquesGraph k) = ⊤ := by
  have hstep : (gluedCliquesGraph k).bootstrapStep (gluedCliquesGraph k) = ⊤ := by
    refine le_antisymm le_top fun u v huv ↦ ?_
    by_cases hadj : (gluedCliquesGraph k).Adj u v
    · exact le_bootstrapStep _ _ hadj
    · have hu2 : 2 ≤ u.1 := by
        by_contra! hu_lt
        refine hadj (gluedCliquesGraph_adj.mpr ⟨huv, ?_⟩)
        by_cases hvk : v.1 < k
        · exact .inl ⟨by omega, hvk⟩
        · exact .inr (.inl ⟨.inl hu_lt, .inr (by omega)⟩)
      have hv2 : 2 ≤ v.1 := by
        by_contra! hv_lt
        refine hadj (gluedCliquesGraph_adj.mpr ⟨huv, ?_⟩)
        by_cases huk : u.1 < k
        · exact .inl ⟨huk, by omega⟩
        · exact .inr (.inl ⟨.inr (by omega), .inl hv_lt⟩)
      by_cases huk : u.1 < k
      · have hvk : k ≤ v.1 := by
          by_contra! hv_lt
          exact hadj (gluedCliquesGraph_adj.mpr ⟨huv, .inl ⟨huk, hv_lt⟩⟩)
        exact gluedCliquesGraph_bootstrapStep_adj_of_lt_ge hk hu2 huk hvk
      · have hvk : v.1 < k := by
          by_contra! hv_ge
          exact hadj (gluedCliquesGraph_adj.mpr ⟨huv, .inr (.inl ⟨.inr (by omega), .inr hv_ge⟩)⟩)
        exact (gluedCliquesGraph_bootstrapStep_adj_of_lt_ge hk hv2 hvk (by omega)).symm
  have h1 : (gluedCliquesGraph k).bootstrapIter (gluedCliquesGraph k) 1 = ⊤ := by
    rw [bootstrapIter_succ, bootstrapIter_zero, hstep]
  have hle := bootstrapIter_le_of_isBootstrapStable
    (le_bootstrapClosure (gluedCliquesGraph k) (gluedCliquesGraph k))
    (isBootstrapStable_bootstrapClosure (gluedCliquesGraph k) (gluedCliquesGraph k)) 1
  rw [h1] at hle
  exact le_antisymm le_top hle

/-- For `k ≥ 3`, deleting the cross-edge `s(⟨2, _⟩, ⟨k, _⟩)` from `gluedCliquesGraph k` yields a
graph of vertex connectivity at most `2` (removing `{0, 1}` disconnects `2` from `k`). -/
theorem gluedCliquesGraph_deleteEdge_vertexConnectivity_le_two {k : ℕ} (hk : 3 ≤ k) :
    ((gluedCliquesGraph k).deleteEdges
      {s((⟨2, by omega⟩ : Fin (2 * k - 2)), ⟨k, by omega⟩)}).vertexConnectivity ≤ 2 := by
  let a₀ : Fin (2 * k - 2) := ⟨2, by omega⟩
  let b₀ : Fin (2 * k - 2) := ⟨k, by omega⟩
  set H' := (gluedCliquesGraph k).deleteEdges {s(a₀, b₀)}
  let z₀ : Fin (2 * k - 2) := ⟨0, by omega⟩
  let z₁ : Fin (2 * k - 2) := ⟨1, by omega⟩
  let S : Set (Fin (2 * k - 2)) := {z₀, z₁}
  have hS_card : S.encard < 3 := by
    have h01 : z₀ ≠ z₁ := fun h ↦ by have := congrArg Fin.val h; simp [z₀, z₁] at this
    rw [Set.encard_pair h01]
    exact ENat.natCast_lt_natCast.mpr (by decide)
  have ha₀_not : a₀ ∉ S := by
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨fun h ↦ by have := congrArg Fin.val h; simp [a₀, z₀] at this,
      fun h ↦ by have := congrArg Fin.val h; simp [a₀, z₁] at this⟩
  have hb₀_not : b₀ ∉ S := by
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨fun h ↦ by have := congrArg Fin.val h; simp [b₀, z₀] at this; omega,
      fun h ↦ by have := congrArg Fin.val h; simp [b₀, z₁] at this; omega⟩
  have hstep_pres : ∀ {x y : (Sᶜ : Set (Fin (2 * k - 2)))},
      (H'.induce Sᶜ).Adj x y → x.1.1 < k → y.1.1 < k := fun {x y} hadj hxk ↦ by
    have hx_not : x.1 ∉ S := x.2
    have hx2 : 2 ≤ x.1.1 := by
      by_contra! hlt
      rcases (by omega : x.1.1 = 0 ∨ x.1.1 = 1) with h0 | h1
      · exact hx_not (.inl (Fin.ext h0))
      · exact hx_not (.inr (Fin.ext h1))
    have hadj' : H'.Adj x.1 y.1 := hadj
    obtain ⟨hGadj, hne_e⟩ := deleteEdges_adj.mp hadj'
    rw [gluedCliquesGraph_adj] at hGadj
    rcases hGadj.2 with ⟨_, hyk⟩ | ⟨hx_alt, _⟩ | ⟨hx2', hyk'⟩ | ⟨hxk', _⟩
    · exact hyk
    · omega
    · exfalso
      apply hne_e
      rw [Set.mem_singleton_iff]
      have hx' : x.1 = a₀ := Fin.ext hx2'
      have hy' : y.1 = b₀ := Fin.ext hyk'
      simp [hx', hy']
    · omega
  have hnot_pre : ¬ (H'.induce Sᶜ).Preconnected := by
    intro hpre
    obtain ⟨p⟩ := hpre ⟨a₀, ha₀_not⟩ ⟨b₀, hb₀_not⟩
    have hwalk_pres : ∀ {u v : (Sᶜ : Set (Fin (2 * k - 2)))},
        (H'.induce Sᶜ).Walk u v → u.1.1 < k → v.1.1 < k := fun q ↦ by
      induction q with
      | nil => exact id
      | cons hadj _ ih => exact fun hu ↦ ih (hstep_pres hadj hu)
    have hlt : b₀.1 < k := hwalk_pres p (by simp [a₀]; omega)
    simp [b₀] at hlt
  have hnot3 : ¬ H'.IsVertexConnected 3 := fun h3 ↦
    hnot_pre ((isVertexConnected_iff.mp h3).2 hS_card)
  have hnonempty : Nonempty (Fin (2 * k - 2)) := ⟨z₀⟩
  have hnot_le : ¬ ((3 : ℕ) : ℕ∞) ≤ H'.vertexConnectivity := fun hle ↦
    hnot3 ((isVertexConnected_iff_le_vertexConnectivity 3).mpr hle)
  have hlt3 : H'.vertexConnectivity < 3 := not_le.mp hnot_le
  exact Order.le_of_lt_add_one hlt3

/-- For `k ≥ 3`, the extremal running time of `gluedCliquesGraph k` satisfies
`maxBootstrapTime (gluedCliquesGraph k) n = O(n)`. -/
theorem isBigO_maxBootstrapTime_gluedCliquesGraph {k : ℕ} (hk : 3 ≤ k) :
    (fun n : ℕ ↦ (maxBootstrapTime (gluedCliquesGraph k) n : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ)) :=
  isBigO_maxBootstrapTime_id_of_vertexConnectivity_le_two
    (a := ⟨2, by omega⟩) (b := ⟨k, by omega⟩)
    (gluedCliquesGraph_adj.mpr ⟨fun h ↦ by have := congrArg Fin.val h; simp at this; omega,
      .inr (.inr (.inl ⟨rfl, rfl⟩))⟩)
    (gluedCliquesGraph_deleteEdge_vertexConnectivity_le_two hk)
    (gluedCliquesGraph_bootstrapClosure_eq_top hk)

end GluedCliquesGraph

end SimpleGraph
