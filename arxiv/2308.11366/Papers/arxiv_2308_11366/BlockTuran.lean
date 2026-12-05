module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Axenovich, "A class of graphs of zero
   Turán density in a hypercube", arXiv:2308.11366 (v1), https://arxiv.org/abs/2308.11366v1 (DOI:
   https://doi.org/10.1017/s0963548324000063; Combinatorics, Probability and Computing, 2024).
   Original paper copyright (c) 2023-2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2308_11366.AxenovichGraph

import Papers.arxiv_2308_11366.BinomialBounds
import Papers.arxiv_2308_11366.LayerEmbedding
import Papers.arxiv_2308_11366.LeafBlock
import Papers.arxiv_2308_11366.PartiteGluing

/-!
# Blockwise Partite Representations, Hypercube Turán Density, and $H(q)$

This module completes the formalization of Maria Axenovich, *"A class of graphs of zero Turán
density in a hypercube"* (`arXiv:2308.11366v1`), establishing the inductive central-layer
embedding theorem for graphs whose blocks admit partite representations, the resulting zero
hypercube Turán density criterion, and the main theorem on the glued theta-graph family $H(q)$:

1. **Top-endpoint subgraph filtering in hypercube edge layers**: `topFilterGraph` retaining
   edges of `G ≤ cubeEdgeLayer n j` incident to a subset `U ⊆ cubeVertexLayer n j`, degree-sum
   edge identity, and top-layer membership forcing along incident edges.
2. **Inductive central-layer embedding of multi-block graphs**: strong induction on
   `ℓ = H.blockCount` combining single-block partite representations, leaf-block decomposition
   `H = H' ∪ H''` at a cut vertex `v'`, conflict-free subset thinning, $q$-fold bouquet layer
   embeddings, pigeonhole petal selection, and complement reflection `j' = n + 1 - j` to prove
   `exists_copies_in_central_cubeEdgeLayer_of_blocks` and
   `exists_copies_in_central_cubeEdgeLayer_of_blocks_eq`.
3. **Zero hypercube Turán density from blockwise partite representations**: combining the empty
   case, bridge-path connected bipartite supergraph completion, central-layer concentration,
   and monotonicity of `HasZeroHypercubeTuranDensity` under subgraph containment to prove
   `hasZeroHypercubeTuranDensity_of_forall_isBlock_hasPartiteRep`.
4. **Main theorem on $H(q)$ ($q \ge 3$) and $H(3)$ joint witness**: `blockCount_axenovichGraph`,
   `hasZeroHypercubeTuranDensity_axenovichGraph`, `axenovichGraph_main` (resolving Conlon's
   characterization question negatively), and `axenovichGraph_three_witness` on $H(3)$.

## Main declarations

- `Papers.arxiv_2308_11366.exists_copies_in_central_cubeEdgeLayer_of_blocks`,
  `Papers.arxiv_2308_11366.exists_copies_in_central_cubeEdgeLayer_of_blocks_eq`.
- `Papers.arxiv_2308_11366.hasZeroHypercubeTuranDensity_of_forall_isBlock_hasPartiteRep`,
  `Papers.arxiv_2308_11366.hasZeroHypercubeTuranDensity_iff_of_axenovichQuestion`.
- `Papers.arxiv_2308_11366.blockCount_axenovichGraph`,
  `Papers.arxiv_2308_11366.hasZeroHypercubeTuranDensity_axenovichGraph`,
  `Papers.arxiv_2308_11366.axenovichGraph_main`,
  `Papers.arxiv_2308_11366.exists_cubical_not_hasPartiteRep_hasZeroHypercubeTuranDensity`,
  `Papers.arxiv_2308_11366.axenovichGraph_three_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2308.11366v1`):
- Section 1, , lines 198–200, and proof in Section 2, lines 321–328:
  `hasZeroHypercubeTuranDensity_of_forall_isBlock_hasPartiteRep`.
- Section 1, , lines 203–205, and proof in Section 2, lines 334–356:
  `axenovichGraph_main`, `hasZeroHypercubeTuranDensity_axenovichGraph`,
  `exists_cubical_not_hasPartiteRep_hasZeroHypercubeTuranDensity`,
  `axenovichGraph_three_witness`.
- Section 2, , lines 266–316:
  `exists_copies_in_central_cubeEdgeLayer_of_blocks`,
  `exists_copies_in_central_cubeEdgeLayer_of_blocks_eq`.
- Conclusions & Open Question, lines 364–368:
  `hasZeroHypercubeTuranDensity_iff_of_axenovichQuestion`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_11366

open Finset SimpleGraph

/-! ### 1. Top-Endpoint Layer Filtering and Structural Helpers -/

section LayerFiltering

private def copyOfLe {α β : Type*} {K : SimpleGraph α} {G₁ G₂ : SimpleGraph β}
    (hle : G₁ ≤ G₂) (f : K.Copy G₁) : K.Copy G₂ where
  toHom := (Hom.ofLE hle).comp f.toHom
  injective' := f.injective

private def topFilterGraph {n : ℕ} (G : SimpleGraph (Finset (Fin n)))
    (U : Finset (Finset (Fin n))) : SimpleGraph (Finset (Fin n)) where
  Adj x y := G.Adj x y ∧ (x ∈ U ∨ y ∈ U)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun x h ↦ G.loopless.irrefl x h.1⟩

private lemma topFilterGraph_le {n : ℕ} (G : SimpleGraph (Finset (Fin n)))
    (U : Finset (Finset (Fin n))) : topFilterGraph G U ≤ G :=
  fun _ _ h ↦ h.1

private lemma topFilterGraph_le_cubeEdgeLayer {n j : ℕ} {G : SimpleGraph (Finset (Fin n))}
    (hG : G ≤ cubeEdgeLayer n j) (U : Finset (Finset (Fin n))) :
    topFilterGraph G U ≤ cubeEdgeLayer n j :=
  (topFilterGraph_le G U).trans hG

private lemma mem_of_topFilterGraph_adj {n j : ℕ} (hj : 1 ≤ j)
    {G : SimpleGraph (Finset (Fin n))} (hG : G ≤ cubeEdgeLayer n j)
    {U : Finset (Finset (Fin n))} (hU : U ⊆ cubeVertexLayer n j)
    {x y : Finset (Fin n)} (hadj : (topFilterGraph G U).Adj x y)
    (hx : x ∈ cubeVertexLayer n j) : x ∈ U := by
  rcases hadj.2 with hxU | hyU
  · exact hxU
  · have hx_card : #x = j := mem_cubeVertexLayer_iff.mp hx
    have hy_card : #y = j := mem_cubeVertexLayer_iff.mp (hU hyU)
    rcases (cubeEdgeLayer_adj.mp (hG hadj.1)).2.2 with ⟨h1, _⟩ | ⟨_, h2⟩ <;> omega

private lemma neighborSet_topFilterGraph_of_mem_top {n j : ℕ} (hj : 1 ≤ j)
    {G : SimpleGraph (Finset (Fin n))} (hG : G ≤ cubeEdgeLayer n j)
    {U : Finset (Finset (Fin n))} (hU : U ⊆ cubeVertexLayer n j)
    {y : Finset (Fin n)} (hy : y ∈ cubeVertexLayer n j) :
    (topFilterGraph G U).neighborSet y = if y ∈ U then G.neighborSet y else ∅ := by
  split_ifs with hyU
  · ext z; simp only [mem_neighborSet, topFilterGraph]
    exact ⟨And.left, fun h ↦ ⟨h, Or.inl hyU⟩⟩
  · ext z; simp only [mem_neighborSet, Set.mem_empty_iff_false, iff_false]
    exact fun hadj ↦ hyU (mem_of_topFilterGraph_adj hj hG hU hadj hy)

private lemma natCard_edgeSet_topFilterGraph {n j : ℕ} (hj : 1 ≤ j)
    {G : SimpleGraph (Finset (Fin n))} (hG : G ≤ cubeEdgeLayer n j)
    {U : Finset (Finset (Fin n))} (hU : U ⊆ cubeVertexLayer n j) :
    Nat.card (topFilterGraph G U).edgeSet = ∑ y ∈ U, Nat.card (G.neighborSet y) := by
  rw [← sum_natCard_neighborSet_cubeVertexLayer hj (topFilterGraph_le_cubeEdgeLayer hG U)]
  have hcongr :
      ∑ y ∈ cubeVertexLayer n j, Nat.card ((topFilterGraph G U).neighborSet y) =
        ∑ y ∈ cubeVertexLayer n j, if y ∈ U then Nat.card (G.neighborSet y) else 0 := by
    refine sum_congr rfl fun y hy ↦ ?_
    rw [neighborSet_topFilterGraph_of_mem_top hj hG hU hy]; split_ifs <;> simp
  have hfilt : (cubeVertexLayer n j).filter (· ∈ U) = U := by
    ext y; simp only [mem_filter]; exact ⟨And.right, fun hy ↦ ⟨hU hy, hy⟩⟩
  rw [hcongr, ← sum_filter, hfilt]

private lemma natCard_neighborSet_le_of_mem_cubeVertexLayer {n j : ℕ}
    {G : SimpleGraph (Finset (Fin n))} (hG : G ≤ cubeEdgeLayer n j)
    {y : Finset (Fin n)} (hy : y ∈ cubeVertexLayer n j) :
    Nat.card (G.neighborSet y) ≤ j := by
  classical
  rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
  calc
    #(G.neighborSet y).toFinset
      ≤ #((cubeEdgeLayer n j).neighborSet y).toFinset :=
        card_le_card (Set.toFinset_mono (G.neighborSet_mono hG y))
    _ = (cubeEdgeLayer n j).degree y := by
        rw [← neighborFinset_def, card_neighborFinset_eq_degree]
    _ = j := degree_cubeEdgeLayer_top hy

private lemma exists_adj_of_connected_nontrivial {α : Type*} [Nontrivial α]
    {K : SimpleGraph α} (hconn : K.Connected) (x : α) : ∃ y : α, K.Adj x y := by
  obtain ⟨z, hxz⟩ := exists_ne x
  obtain ⟨p⟩ := hconn.preconnected x z
  cases p with
  | nil => exact (hxz rfl).elim
  | @cons _ b _ hadj _ => exact ⟨b, hadj⟩

private lemma isBipartiteWith_symm_aux {α : Type*} {K : SimpleGraph α} {s t : Set α}
    (h : K.IsBipartiteWith s t) : K.IsBipartiteWith t s where
  disjoint := h.disjoint.symm
  mem_of_adj _ _ hadj := (h.mem_of_adj hadj).symm

end LayerFiltering

/-! ### 2. Inductive Central-Layer Embedding of Multi-Block Graphs -/

section InductiveBlockEmbedding

private lemma exists_copy_in_band_of_blockCount (ℓ : ℕ) :
    ∀ {W : Type*} [Finite W] {H : SimpleGraph W},
      H.Connected → H.blockCount = ℓ →
      (∀ B : Set W, H.IsBlock B → (H.induce B).HasPartiteRep) →
      ∀ {γ : ℝ}, 0 < γ →
      ∃ n₀ : ℕ, 512 ≤ n₀ ∧ ∀ ⦃n j : ℕ⦄, n₀ < n →
        n + 3 ≤ 3 * j → 3 * j ≤ 2 * n →
        ∀ ⦃G : SimpleGraph (Finset (Fin n))⦄, G ≤ cubeEdgeLayer n j →
          γ * (Nat.card (cubeEdgeLayer n j).edgeSet : ℝ) ≤ (Nat.card G.edgeSet : ℝ) →
          ∀ ⦃odd even : Set W⦄, H.IsBipartiteWith odd even →
            ∃ f : H.Copy G,
              (∀ z ∈ odd, f z ∈ cubeVertexLayer n j) ∧
              (∀ z ∈ even, f z ∈ cubeVertexLayer n (j - 1)) := by
  induction ℓ using Nat.strong_induction_on with
  | ind m ih =>
    intro W _ H hconn hcount hblocks γ hγ
    have h1le : 1 ≤ m := hcount ▸ one_le_blockCount_of_connected hconn
    rcases eq_or_lt_of_le h1le with rfl | h1lt
    · have hrep : H.HasPartiteRep := hasPartiteRep_of_blockCount_eq_one hconn hcount hblocks
      obtain ⟨n₁, hn₁, hband⟩ := exists_copy_cubeEdgeLayer_band hconn hrep hγ
      exact ⟨n₁, hn₁, fun {_ _} hn hlo hhi {_} hG hG_dense {_ _} hbip ↦
        (hband hn hlo hhi hG hG_dense hbip).1⟩
    · have h2 : 2 ≤ H.blockCount := by omega
      obtain ⟨B₀, v', S', -, hB₀, hv'B₀, hv'S', hunion, hinter, hadjS, hadjB, hS'nt, -,
        hedgeSep, hS'conn, hS'count, hS'blocks⟩ := exists_leaf_block_decomposition hconn h2
      have hS'lt : (H.induce S').blockCount < m := by omega
      have hS'_rep : ∀ D : Set S', (H.induce S').IsBlock D →
          ((H.induce S').induce D).HasPartiteRep :=
        fun D hD ↦ hasPartiteRep_induce_of_isBlock_image hblocks (hS'blocks D hD).1
      obtain ⟨n₁, hn₁_512, hn₁⟩ :=
        ih (H.induce S').blockCount hS'lt hS'conn rfl hS'_rep (by positivity : 0 < γ / 4)
      let H' := H.induce S'
      let H'' := H.induce B₀
      let v₀S : S' := ⟨v', hv'S'⟩
      let v₀B : B₀ := ⟨v', hv'B₀⟩
      let t : ℕ := Nat.card W
      let q : ℕ := t + 1
      let F := bouquetGraph H'' v₀B q
      have hF_conn : F.Connected := connected_bouquetGraph v₀B q hB₀.connected
      have hF_rep : F.HasPartiteRep :=
        hasPartiteRep_bouquetGraph v₀B q hB₀.connected (hblocks B₀ hB₀)
      obtain ⟨n₂, hn₂_512, hn₂⟩ := exists_copy_cubeEdgeLayer_band hF_conn hF_rep
        (by positivity : 0 < γ ^ 2 / (2 : ℝ) ^ (t + 3))
      let n₀ := max n₁ n₂
      have hn₀_512 : 512 ≤ n₀ := hn₁_512.trans (le_max_left n₁ n₂)
      -- Case A: `v' ∈ odd` (rooting copies of `H'` and the bouquet `F` in `V_j`).
      have hodd_case : ∀ ⦃n j : ℕ⦄, n₀ < n → n + 3 ≤ 3 * j → 3 * j ≤ 2 * n →
          ∀ ⦃G : SimpleGraph (Finset (Fin n))⦄, G ≤ cubeEdgeLayer n j →
            γ * (Nat.card (cubeEdgeLayer n j).edgeSet : ℝ) ≤ (Nat.card G.edgeSet : ℝ) →
            ∀ ⦃odd even : Set W⦄, H.IsBipartiteWith odd even → v' ∈ odd →
              ∃ f : H.Copy G,
                (∀ z ∈ odd, f z ∈ cubeVertexLayer n j) ∧
                (∀ z ∈ even, f z ∈ cubeVertexLayer n (j - 1)) := by
        intro n j hn hlo hhi G hG hG_dense odd even hbip hv'_odd
        classical
        cases nonempty_fintype W
        cases nonempty_fintype S'
        have hn512 : 512 ≤ n := hn₀_512.trans hn.le
        have hlt₁ : n₁ < n := (le_max_left n₁ n₂).trans_lt hn
        have hlt₂ : n₂ < n := (le_max_right n₁ n₂).trans_lt hn
        have hj1 : 1 ≤ j := by omega
        have hjn : j ≤ n := by omega
        let V_top := cubeVertexLayer n j
        let V_bot := cubeVertexLayer n (j - 1)
        let L_edges : ℝ := (Nat.card (cubeEdgeLayer n j).edgeSet : ℝ)
        have hV_top_pos : (0 : ℝ) < (#V_top : ℝ) := by
          rw [card_cubeVertexLayer]; exact_mod_cast Nat.choose_pos hjn
        have hL_eq : L_edges = (j : ℝ) * (#V_top : ℝ) := by
          dsimp only [L_edges, V_top]
          rw [natCard_edgeSet_cubeEdgeLayer, card_cubeVertexLayer, Nat.cast_mul]
        have hcard_S'_le : Fintype.card S' ≤ t := by
          dsimp only [t]; rw [Nat.card_eq_fintype_card]
          exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective
        have hbip_S' : H'.IsBipartiteWith (Subtype.val ⁻¹' odd) (Subtype.val ⁻¹' even) :=
          ⟨hbip.disjoint.preimage Subtype.val, fun _ _ hadj ↦ hbip.mem_of_adj hadj⟩
        have hbip_B₀ : H''.IsBipartiteWith (Subtype.val ⁻¹' odd) (Subtype.val ⁻¹' even) :=
          ⟨hbip.disjoint.preimage Subtype.val, fun _ _ hadj ↦ hbip.mem_of_adj hadj⟩
        have hbip_F := isBipartiteWith_bouquetGraph v₀B q hbip_B₀
        -- Step 1: Collect `V_tilde ⊆ V_j` of vertices rooting a copy of `H'` in `G`.
        let GoodCopy : Finset (Fin n) → Prop := fun v ↦
          ∃ f : H'.Copy G, f v₀S = v ∧
            (∀ x : S', x.1 ∈ odd → f x ∈ V_top) ∧ (∀ x : S', x.1 ∈ even → f x ∈ V_bot)
        let V_tilde := V_top.filter GoodCopy
        have hV_tilde_sub : V_tilde ⊆ V_top := filter_subset _ _
        let U_rem := V_top \ V_tilde
        let G_rem := topFilterGraph G U_rem
        have hG_rem_lt : (Nat.card G_rem.edgeSet : ℝ) < (γ / 4) * L_edges := by
          by_contra! hge
          obtain ⟨f_rem, hf_odd, hf_even⟩ :=
            hn₁ hlt₁ hlo hhi (topFilterGraph_le_cubeEdgeLayer hG U_rem) hge hbip_S'
          obtain ⟨uS, huSS', hadj_uS⟩ := hadjS
          have hfv_top : f_rem v₀S ∈ V_top := hf_odd v₀S hv'_odd
          have hadj_rem : G_rem.Adj (f_rem v₀S) (f_rem ⟨uS, huSS'⟩) :=
            f_rem.toHom.map_adj hadj_uS
          have hmem_rem : f_rem v₀S ∈ U_rem :=
            mem_of_topFilterGraph_adj hj1 hG sdiff_subset hadj_rem hfv_top
          exact (mem_sdiff.mp hmem_rem).2 (mem_filter.mpr
            ⟨hfv_top, copyOfLe (topFilterGraph_le G U_rem) f_rem, rfl, hf_odd, hf_even⟩)
        -- Step 2: Filter high-degree vertices `V_set ⊆ V_tilde` and bound `|V_set|`.
        let degG : Finset (Fin n) → ℝ := fun y ↦ (Nat.card (G.neighborSet y) : ℝ)
        let thresh : ℝ := (γ / 2) * L_edges / (#V_top : ℝ)
        have hthresh_nonneg : 0 ≤ thresh := by dsimp only [thresh, L_edges]; positivity
        let V_set := V_tilde.filter (fun y ↦ thresh ≤ degG y)
        let V_low := V_tilde.filter (fun y ↦ ¬(thresh ≤ degG y))
        have hV_set_sub_tilde : V_set ⊆ V_tilde := filter_subset _ _
        have hV_set_sub_top : V_set ⊆ V_top := hV_set_sub_tilde.trans hV_tilde_sub
        have hG_sum : (Nat.card G.edgeSet : ℝ) = ∑ y ∈ V_top, degG y := by
          dsimp only [V_top, degG]
          exact_mod_cast (sum_natCard_neighborSet_cubeVertexLayer hj1 hG).symm
        have hrem_sum : (Nat.card G_rem.edgeSet : ℝ) = ∑ y ∈ U_rem, degG y := by
          dsimp only [G_rem, U_rem, degG]
          exact_mod_cast natCard_edgeSet_topFilterGraph hj1 hG (sdiff_subset : U_rem ⊆ V_top)
        have hpart_top : ∑ y ∈ V_top, degG y =
            (∑ y ∈ U_rem, degG y) + (∑ y ∈ V_set, degG y) + ∑ y ∈ V_low, degG y := by
          rw [← sum_sdiff hV_tilde_sub,
            ← sum_filter_add_sum_filter_not V_tilde (fun y ↦ thresh ≤ degG y)]; ring
        have hlow_le : ∑ y ∈ V_low, degG y ≤ (γ / 2) * L_edges := by
          have hcard_low : (#V_low : ℝ) ≤ (#V_top : ℝ) := by
            exact_mod_cast card_le_card ((filter_subset _ _).trans hV_tilde_sub)
          calc
            ∑ y ∈ V_low, degG y ≤ ∑ _y ∈ V_low, thresh :=
              sum_le_sum fun y hy ↦ (lt_of_not_ge (mem_filter.mp hy).2).le
            _ = (#V_low : ℝ) * thresh := by rw [sum_const, nsmul_eq_mul]
            _ ≤ (#V_top : ℝ) * thresh := mul_le_mul_of_nonneg_right hcard_low hthresh_nonneg
            _ = (γ / 2) * L_edges := mul_div_cancel₀ _ hV_top_pos.ne'
        have hV_set_edges : (γ / 4) * L_edges ≤ ∑ y ∈ V_set, degG y := by
          linarith [hG_dense, hG_sum, hpart_top, hrem_sum, hG_rem_lt, hlow_le]
        have hV_set_card : (γ / 4) * (#V_top : ℝ) ≤ (#V_set : ℝ) := by
          have hsum_ub : ∑ y ∈ V_set, degG y ≤ (#V_set : ℝ) * (j : ℝ) := calc
            ∑ y ∈ V_set, degG y ≤ ∑ _y ∈ V_set, (j : ℝ) := sum_le_sum fun y hy ↦ by
              dsimp only [degG]
              exact_mod_cast natCard_neighborSet_le_of_mem_cubeVertexLayer hG
                (hV_set_sub_top hy)
            _ = (#V_set : ℝ) * (j : ℝ) := by rw [sum_const, nsmul_eq_mul]
          have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
          refine le_of_mul_le_mul_right ?_ hj_pos
          have h1 : (γ / 4) * ((j : ℝ) * (#V_top : ℝ)) ≤ (#V_set : ℝ) * (j : ℝ) := by
            rw [← hL_eq]; exact hV_set_edges.trans hsum_ub
          linarith
        -- Step 3: Thin `V_set` to conflict-free `V' ⊆ V_set` of size `≥ |V_set| / 2^t`.
        let f_v : ∀ {v : Finset (Fin n)}, v ∈ V_set → H'.Copy G :=
          fun hv ↦ (mem_filter.mp (hV_set_sub_tilde hv)).2.choose
        have hf_v_spec : ∀ {v : Finset (Fin n)} (hv : v ∈ V_set),
            f_v hv v₀S = v ∧ (∀ x : S', x.1 ∈ odd → f_v hv x ∈ V_top) ∧
              (∀ x : S', x.1 ∈ even → f_v hv x ∈ V_bot) :=
          fun hv ↦ (mem_filter.mp (hV_set_sub_tilde hv)).2.choose_spec
        let A : Finset (Fin n) → Finset (Finset (Fin n)) := fun v ↦
          if hv : v ∈ V_set then ((univ : Finset S').image (f_v hv) ∩ V_top).erase v else ∅
        have hA_notMem : ∀ v ∈ V_set, v ∉ A v := fun v _ ↦ by
          dsimp only [A]; split_ifs; exact notMem_erase v _
        have hA_card : ∀ v ∈ V_set, #(A v) < t := fun v hv ↦ by
          dsimp only [A]; split_ifs
          let I := (univ : Finset S').image (f_v hv) ∩ V_top
          have hvI : v ∈ I := mem_inter.mpr
            ⟨mem_image.mpr ⟨v₀S, mem_univ _, (hf_v_spec hv).1⟩, hV_set_sub_top hv⟩
          have hI_le : #I ≤ t := (card_le_card inter_subset_left).trans
            (card_image_le.trans (card_univ.trans_le hcard_S'_le))
          exact (card_erase_lt_of_mem hvI).trans_le hI_le
        obtain ⟨V', hV'_sub, hV'_card, hV'_disj⟩ :=
          exists_subset_disjoint_of_card_lt V_set A hA_notMem hA_card
        have hV'_top : V' ⊆ V_top := hV'_sub.trans hV_set_sub_top
        -- Step 4: Form `G' = topFilterGraph G V'` and bound its relative edge density.
        let G' := topFilterGraph G V'
        have hG'_dense : (γ ^ 2 / (2 : ℝ) ^ (t + 3)) * L_edges ≤ (Nat.card G'.edgeSet : ℝ) := by
          have hG'_sum : (Nat.card G'.edgeSet : ℝ) = ∑ y ∈ V', degG y := by
            dsimp only [G', degG]; exact_mod_cast natCard_edgeSet_topFilterGraph hj1 hG hV'_top
          have hV'_lb : (#V' : ℝ) ≥ (γ / 4) * (#V_top : ℝ) / (2 : ℝ) ^ t := by
            linarith [hV'_card,
              div_le_div_of_nonneg_right hV_set_card (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ t)]
          have hpow_eq : (2 : ℝ) ^ (t + 3) = (2 : ℝ) ^ t * 8 := by rw [pow_add]; norm_num
          calc
            (γ ^ 2 / (2 : ℝ) ^ (t + 3)) * L_edges
              = ((γ / 4) * (#V_top : ℝ) / (2 : ℝ) ^ t) * thresh := by
                  dsimp only [thresh]; rw [hpow_eq]
                  have : (#V_top : ℝ) ≠ 0 := hV_top_pos.ne'
                  have : (2 : ℝ) ^ t ≠ 0 := by positivity
                  field_simp; ring
            _ ≤ (#V' : ℝ) * thresh := mul_le_mul_of_nonneg_right hV'_lb hthresh_nonneg
            _ = ∑ _y ∈ V', thresh := by rw [sum_const, nsmul_eq_mul]
            _ ≤ ∑ y ∈ V', degG y := sum_le_sum fun y hy ↦ (mem_filter.mp (hV'_sub hy)).2
            _ = (Nat.card G'.edgeSet : ℝ) := hG'_sum.symm
        -- Step 5: Embed the bouquet `F` into `G'`, select a disjoint petal, and glue at `v'`.
        obtain ⟨⟨f_F, hfF_odd, hfF_even⟩, -⟩ :=
          hn₂ hlt₂ hlo hhi (topFilterGraph_le_cubeEdgeLayer hG V') hG'_dense hbip_F
        obtain ⟨uB, huBB₀, hadj_uB⟩ := hadjB
        have hF_nt : Nontrivial (BouquetVertex B₀ v₀B q) :=
          ⟨.inl (), .inr (⟨0, Nat.succ_pos t⟩,
            ⟨⟨uB, huBB₀⟩, Subtype.coe_ne_coe.mp hadj_uB.ne.symm⟩), fun h ↦ nomatch h⟩
        have hfF_mem_V' : ∀ w : BouquetVertex B₀ v₀B q, f_F w ∈ V_top → f_F w ∈ V' := fun w hw ↦
          let ⟨_, hadj_w⟩ := exists_adj_of_connected_nontrivial hF_conn w
          mem_of_topFilterGraph_adj hj1 hG hV'_top (f_F.toHom.map_adj hadj_w) hw
        let v := f_F (bouquetCenter v₀B q)
        have hv_V' : v ∈ V' := hfF_mem_V' (bouquetCenter v₀B q)
          (hfF_odd (bouquetCenter v₀B q) (by simpa using hv'_odd))
        have hv_set : v ∈ V_set := hV'_sub hv_V'
        let f_H' : H'.Copy G := f_v hv_set
        obtain ⟨hfH'_v, hfH'_odd, hfH'_even⟩ := hf_v_spec hv_set
        let B_v : Finset (Finset (Fin n)) := (univ : Finset S').image f_H' ∩ V_bot
        have hBv_lt : #B_v < q := Nat.lt_succ_of_le ((card_le_card inter_subset_left).trans
          (card_image_le.trans (card_univ.trans_le hcard_S'_le)))
        obtain ⟨i, hpetal_disj⟩ := exists_petal_disjoint_finset_of_card_lt f_F B_v hBv_lt
        let f_H'' : H''.Copy G :=
          copyOfLe (topFilterGraph_le G V') (f_F.comp (bouquetPetalEmb H'' v₀B q i).toCopy)
        have hagree : f_H' v₀S = f_H'' v₀B := by
          change f_H' v₀S = f_F (bouquetPetalEmb H'' v₀B q i v₀B)
          rw [bouquetPetalEmb_apply, bouquetPetal_self]; exact hfH'_v
        have hS'_nt_sort : Nontrivial S' := Set.nontrivial_coe_sort.mpr hS'nt
        have hdisj : ∀ x (hx : x ∈ S'), x ≠ v' → ∀ y (hy : y ∈ B₀), y ≠ v' →
            f_H' ⟨x, hx⟩ ≠ f_H'' ⟨y, hy⟩ := by
          intro x hx hxv y hy hyv heq
          obtain ⟨_, hadj_xz⟩ := exists_adj_of_connected_nontrivial hS'conn ⟨x, hx⟩
          rcases (hbip.mem_of_adj hadj_xz).imp And.left And.left with hx_odd | hx_even
          · have hfx_top : f_H' ⟨x, hx⟩ ∈ V_top := hfH'_odd ⟨x, hx⟩ hx_odd
            have hfx_ne_v : f_H' ⟨x, hx⟩ ≠ v :=
              hfH'_v ▸ f_H'.injective.ne (Subtype.coe_ne_coe.mp hxv)
            have hfx_A : f_H' ⟨x, hx⟩ ∈ A v := by
              dsimp only [A]; split_ifs
              exact mem_erase.mpr ⟨hfx_ne_v,
                mem_inter.mpr ⟨mem_image.mpr ⟨⟨x, hx⟩, mem_univ _, rfl⟩, hfx_top⟩⟩
            have hfy_top : f_F (bouquetPetalEmb H'' v₀B q i ⟨y, hy⟩) ∈ V_top := by
              change f_H'' ⟨y, hy⟩ ∈ V_top; rwa [← heq]
            exact Finset.disjoint_left.mp (hV'_disj v hv_V') hfx_A
              (heq ▸ hfF_mem_V' (bouquetPetalEmb H'' v₀B q i ⟨y, hy⟩) hfy_top)
          · have hfx_Bv : f_H' ⟨x, hx⟩ ∈ B_v := mem_inter.mpr
              ⟨mem_image.mpr ⟨⟨x, hx⟩, mem_univ _, rfl⟩, hfH'_even ⟨x, hx⟩ hx_even⟩
            rw [heq] at hfx_Bv
            exact hpetal_disj ⟨y, hy⟩ (Subtype.coe_ne_coe.mp hyv) hfx_Bv
        let f_glued :=
          glueCopyOfEdgeSep hv'S' hv'B₀ hunion hinter hedgeSep f_H' f_H'' hagree hdisj
        refine ⟨f_glued, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
        · by_cases hzS : z ∈ S'
          · rw [glueCopyOfEdgeSep_apply_of_mem_left hv'S' hv'B₀ hunion hinter hedgeSep
              f_H' f_H'' hagree hdisj hzS]; exact hfH'_odd ⟨z, hzS⟩ hz
          · have hzB : z ∈ B₀ := (hunion ▸ Set.mem_univ z).resolve_left hzS
            rw [glueCopyOfEdgeSep_apply_of_mem_right hv'S' hv'B₀ hunion hinter hedgeSep
              f_H' f_H'' hagree hdisj hzB]
            exact hfF_odd (bouquetPetalEmb H'' v₀B q i ⟨z, hzB⟩) (by simpa using hz)
        · by_cases hzS : z ∈ S'
          · rw [glueCopyOfEdgeSep_apply_of_mem_left hv'S' hv'B₀ hunion hinter hedgeSep
              f_H' f_H'' hagree hdisj hzS]; exact hfH'_even ⟨z, hzS⟩ hz
          · have hzB : z ∈ B₀ := (hunion ▸ Set.mem_univ z).resolve_left hzS
            rw [glueCopyOfEdgeSep_apply_of_mem_right hv'S' hv'B₀ hunion hinter hedgeSep
              f_H' f_H'' hagree hdisj hzB]
            exact hfF_even (bouquetPetalEmb H'' v₀B q i ⟨z, hzB⟩) (by simpa using hz)
      -- Case B: reduce `v' ∉ odd` (`v' ∈ even`) to Case A via reflection `j' = n + 1 - j`.
      refine ⟨n₀, hn₀_512, fun {n j} hn hlo hhi {G} hG hG_dense {odd even} hbip ↦ ?_⟩
      by_cases hv'_odd : v' ∈ odd
      · exact hodd_case hn hlo hhi hG hG_dense hbip hv'_odd
      · obtain ⟨uS, -, hadj_uS⟩ := hadjS
        have hv'_even : v' ∈ even :=
          (hbip.mem_of_adj hadj_uS).elim (fun h ↦ (hv'_odd h.1).elim) And.left
        have hj1 : 1 ≤ j := by omega
        have hjn : j ≤ n := by omega
        let j' := n + 1 - j
        let G' := G.comap Compl.compl
        let eCompl : G' ≃g G :=
          { toFun := Compl.compl, invFun := Compl.compl
            left_inv := compl_compl, right_inv := compl_compl, map_rel_iff' := Iff.rfl }
        have hG'_le : G' ≤ cubeEdgeLayer n j' := fun A B hadj ↦
          ((cubeEdgeLayerComplIso hj1 hjn).symm.map_rel_iff (a := A) (b := B)).mp (hG hadj)
        have hG'_card : Nat.card G'.edgeSet = Nat.card G.edgeSet := by
          classical
          rw [natCard_edgeSet_eq_card_edgeFinset, natCard_edgeSet_eq_card_edgeFinset]
          exact eCompl.card_edgeFinset_eq
        have hL'_card :
            Nat.card (cubeEdgeLayer n j').edgeSet = Nat.card (cubeEdgeLayer n j).edgeSet := by
          rw [natCard_edgeSet_eq_card_edgeFinset, natCard_edgeSet_eq_card_edgeFinset]
          exact (cubeEdgeLayerComplIso hj1 hjn).symm.card_edgeFinset_eq
        have hG'_dense :
            γ * (Nat.card (cubeEdgeLayer n j').edgeSet : ℝ) ≤ (Nat.card G'.edgeSet : ℝ) := by
          rwa [hL'_card, hG'_card]
        obtain ⟨f', hf'_even, hf'_odd⟩ := hodd_case hn
          (by omega : n + 3 ≤ 3 * j') (by omega : 3 * j' ≤ 2 * n)
          hG'_le hG'_dense (isBipartiteWith_symm_aux hbip) hv'_even
        refine ⟨eCompl.toCopy.comp f', fun z hz ↦ ?_, fun z hz ↦ ?_⟩
        · have hc := mem_cubeVertexLayer_iff.mp (hf'_odd z hz)
          change (f' z)ᶜ ∈ cubeVertexLayer n j
          rw [mem_cubeVertexLayer_iff, Finset.card_compl, Fintype.card_fin, hc]; omega
        · have hc := mem_cubeVertexLayer_iff.mp (hf'_even z hz)
          change (f' z)ᶜ ∈ cubeVertexLayer n (j - 1)
          rw [mem_cubeVertexLayer_iff, Finset.card_compl, Fintype.card_fin, hc]; omega

/-- **Dual-orientation embedding of multi-block bipartite graphs in dense central hypercube edge
layers**: for any finite connected graph `H` with `ℓ` blocks whose blocks all admit partite
representations and any `γ > 0`, there exists `n₀ : ℕ` such that for all `n > n₀`, all `j` in
`[n / 2 - n ^ (2 / 3), n / 2 + n ^ (2 / 3)]`, all `G ≤ cubeEdgeLayer n j` with
`γ * |E(L_j)| ≤ |E(G)|`, and any bipartition `(odd, even)` of `H`, `G` contains both a copy of
`H` placing `odd` in `V_j` (and `even` in `V_{j - 1}`) and a copy placing `odd` in `V_{j - 1}`
(and `even` in `V_j`). -/
theorem exists_copies_in_central_cubeEdgeLayer_of_blocks
    {W : Type*} [Finite W] {H : SimpleGraph W} {ℓ : ℕ}
    (hconn : H.Connected) (hcount : H.blockCount = ℓ)
    (hblocks : ∀ B : Set W, H.IsBlock B → (H.induce B).HasPartiteRep)
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ n₀ : ℕ, ∀ ⦃n j : ℕ⦄, n₀ < n →
      (n : ℝ) / 2 - (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (j : ℝ) →
      (j : ℝ) ≤ (n : ℝ) / 2 + (n : ℝ) ^ ((2 : ℝ) / 3) →
      ∀ ⦃G : SimpleGraph (Finset (Fin n))⦄, G ≤ cubeEdgeLayer n j →
        γ * (Nat.card (cubeEdgeLayer n j).edgeSet : ℝ) ≤ (Nat.card G.edgeSet : ℝ) →
        ∀ ⦃odd even : Set W⦄, H.IsBipartiteWith odd even →
          (∃ f₁ : H.Copy G,
            (∀ z ∈ odd, f₁ z ∈ cubeVertexLayer n j) ∧
            (∀ z ∈ even, f₁ z ∈ cubeVertexLayer n (j - 1))) ∧
          (∃ f₂ : H.Copy G,
            (∀ z ∈ odd, f₂ z ∈ cubeVertexLayer n (j - 1)) ∧
            (∀ z ∈ even, f₂ z ∈ cubeVertexLayer n j)) := by
  obtain ⟨n₀, hn₀, hband⟩ := exists_copy_in_band_of_blockCount ℓ hconn hcount hblocks hγ
  refine ⟨n₀, fun {_ _} hn hlo hhi {_} hG hG_dense {_ _} hbip ↦ ?_⟩
  obtain ⟨hband_lo, hband_hi⟩ := central_band_strict_bounds (hn₀.trans hn.le) hlo hhi
  obtain ⟨f₂, hf₂_even, hf₂_odd⟩ :=
    hband hn hband_lo hband_hi hG hG_dense (isBipartiteWith_symm_aux hbip)
  exact ⟨hband hn hband_lo hband_hi hG hG_dense hbip, ⟨f₂, hf₂_odd, hf₂_even⟩⟩

/-- Exact-density specialization (`|E(G)| = γ * |E(L_j)|`) of
`exists_copies_in_central_cubeEdgeLayer_of_blocks`. -/
theorem exists_copies_in_central_cubeEdgeLayer_of_blocks_eq
    {W : Type*} [Finite W] {H : SimpleGraph W} {ℓ : ℕ}
    (hconn : H.Connected) (hcount : H.blockCount = ℓ)
    (hblocks : ∀ B : Set W, H.IsBlock B → (H.induce B).HasPartiteRep)
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ n₀ : ℕ, ∀ ⦃n j : ℕ⦄, n₀ < n →
      (n : ℝ) / 2 - (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (j : ℝ) →
      (j : ℝ) ≤ (n : ℝ) / 2 + (n : ℝ) ^ ((2 : ℝ) / 3) →
      ∀ ⦃G : SimpleGraph (Finset (Fin n))⦄, G ≤ cubeEdgeLayer n j →
        (Nat.card G.edgeSet : ℝ) = γ * (Nat.card (cubeEdgeLayer n j).edgeSet : ℝ) →
        ∀ ⦃odd even : Set W⦄, H.IsBipartiteWith odd even →
          (∃ f₁ : H.Copy G,
            (∀ z ∈ odd, f₁ z ∈ cubeVertexLayer n j) ∧
            (∀ z ∈ even, f₁ z ∈ cubeVertexLayer n (j - 1))) ∧
          (∃ f₂ : H.Copy G,
            (∀ z ∈ odd, f₂ z ∈ cubeVertexLayer n (j - 1)) ∧
            (∀ z ∈ even, f₂ z ∈ cubeVertexLayer n j)) := by
  obtain ⟨n₀, hmain⟩ := exists_copies_in_central_cubeEdgeLayer_of_blocks hconn hcount hblocks hγ
  exact ⟨n₀, fun {_ _} hn hlo hhi {_} hG heq {_ _} hbip ↦
    hmain hn hlo hhi hG heq.symm.le hbip⟩

end InductiveBlockEmbedding

/-! ### 3. Zero Hypercube Turán Density of Blockwise Partite Graphs -/

section BlockTuranTheorem

private lemma exists_isBipartiteWith_of_isBipartite {W : Type*} {K : SimpleGraph W}
    (hbip : K.IsBipartite) : ∃ odd even : Set W, K.IsBipartiteWith odd even := by
  obtain ⟨c⟩ := hbip
  refine ⟨{w : W | c w = 0}, {w : W | c w = 1},
    Set.disjoint_left.mpr fun w h0 h1 ↦ absurd (h0.symm.trans h1) (by decide),
    fun u v hadj ↦ ?_⟩
  have hne : c u ≠ c v := c.valid hadj
  have hu : c u = 0 ∨ c u = 1 := by rcases c u with ⟨_, _⟩; omega
  have hv : c v = 0 ∨ c v = 1 := by rcases c v with ⟨_, _⟩; omega
  rcases hu with hu0 | hu1 <;> rcases hv with hv0 | hv1
  exacts [(hne (hu0.trans hv0.symm)).elim, Or.inl ⟨hu0, hv1⟩,
    Or.inr ⟨hu1, hv0⟩, (hne (hu1.trans hv1.symm)).elim]

/-- **Blockwise partite-representation Turán theorem**: every finite simple graph `H` whose
blocks all admit partite representations has zero Turán density in a hypercube
($\mathrm{ex}(Q_n, H) = o(\|Q_n\|)$). -/
theorem hasZeroHypercubeTuranDensity_of_forall_isBlock_hasPartiteRep
    {W : Type*} [Finite W] (H : SimpleGraph W)
    (hblocks : ∀ B : Set W, H.IsBlock B → (H.induce B).HasPartiteRep) :
    H.HasZeroHypercubeTuranDensity := by
  rcases isEmpty_or_nonempty W with _ | _
  · exact hasZeroHypercubeTuranDensity_of_isEmpty H
  · obtain ⟨H', hle, hconn', hbip', hblocks'⟩ :=
      exists_connected_bipartite_supergraph_of_forall_isBlock_hasPartiteRep hblocks
    obtain ⟨odd, even, hbipWith⟩ := exists_isBipartiteWith_of_isBipartite hbip'
    have hzero' : H'.HasZeroHypercubeTuranDensity := by
      refine hasZeroHypercubeTuranDensity_of_central_cubeEdgeLayer fun γ hγ ↦ ?_
      obtain ⟨n₀, hlay⟩ :=
        exists_copies_in_central_cubeEdgeLayer_of_blocks hconn' rfl hblocks' hγ
      refine ⟨n₀, fun {_ _} hn hlo hhi {_} hG hG_dense ↦ ?_⟩
      obtain ⟨⟨f₁, -, -⟩, -⟩ := hlay hn hlo hhi hG hG_dense hbipWith
      exact ⟨f₁⟩
    exact (IsContained.of_le hle).hasZeroHypercubeTuranDensity hzero'

/-- Conditional characterization under `AxenovichBlockPartiteQuestion`: if Axenovich's open
question holds, then a cubical graph has zero hypercube Turán density if and only if every block
admits a partite representation. -/
theorem hasZeroHypercubeTuranDensity_iff_of_axenovichQuestion
    (hQ : AxenovichBlockPartiteQuestion) {W : Type*} (H : SimpleGraph W) (hcub : H.IsCubical) :
    H.HasZeroHypercubeTuranDensity ↔
      ∀ B : Set W, H.IsBlock B → (H.induce B).HasPartiteRep := by
  have : Finite W := hcub.finite
  exact ⟨fun hzero _ hB ↦ hQ.hasPartiteRep_induce_of_isBlock hcub hzero hB,
    hasZeroHypercubeTuranDensity_of_forall_isBlock_hasPartiteRep H⟩

end BlockTuranTheorem

/-! ### 4. Main Theorem on $H(q)$, Refutation of Conlon's Question, and $H(3)$ Witness -/

section MainTheoremAndWitness

/-- For `2 ≤ q`, `axenovichGraph q hq` has exactly `2` blocks. -/
theorem blockCount_axenovichGraph {q : ℕ} (hq : 2 ≤ q) (hq1 : 1 ≤ q := by omega) :
    (axenovichGraph q hq1).blockCount = 2 := by
  let B₁ := Set.range (axenovichInl q hq1)
  let B₂ := Set.range (axenovichInr q hq1)
  have hblocks_eq :
      {B : Set (GluingVertex (axenovichGluingIso q hq1)) |
        (axenovichGraph q hq1).IsBlock B} = {B₁, B₂} := by
    ext B; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact isBlock_axenovichGraph_iff hq hq1
  have hle : (axenovichGraph q hq1).blockCount ≤ 2 := by
    rw [blockCount_def, hblocks_eq]; exact (Set.ncard_insert_le B₁ {B₂}).trans (by simp)
  have hge : 2 ≤ (axenovichGraph q hq1).blockCount := by
    by_contra! hlt
    exact not_isCutVertex_of_blockCount_le_one (by omega)
      (axenovichSharedVertex q hq1) (isCutVertex_axenovichSharedVertex q hq1)
  omega

/-- For `2 ≤ q`, `axenovichGraph q hq` has zero Turán density in a hypercube. -/
theorem hasZeroHypercubeTuranDensity_axenovichGraph {q : ℕ} (hq : 2 ≤ q)
    (hq1 : 1 ≤ q := by omega) :
    (axenovichGraph q hq1).HasZeroHypercubeTuranDensity :=
  hasZeroHypercubeTuranDensity_of_forall_isBlock_hasPartiteRep (axenovichGraph q hq1)
    fun _ hB ↦ hasPartiteRep_induce_of_isBlock_axenovichGraph hq hq1 hB

/-- **Axenovich's main theorem**: for every `q ≥ 3`, the glued theta-graph `axenovichGraph q` is
cubical, admits no partite representation, and has zero Turán density in a hypercube. -/
theorem axenovichGraph_main (q : ℕ) (hq : 3 ≤ q) :
    (axenovichGraph q (le_trans (by decide : 1 ≤ 3) hq)).IsCubical ∧
      ¬(axenovichGraph q (le_trans (by decide : 1 ≤ 3) hq)).HasPartiteRep ∧
      (axenovichGraph q (le_trans (by decide : 1 ≤ 3) hq)).HasZeroHypercubeTuranDensity :=
  let hq1 : 1 ≤ q := le_trans (by decide : 1 ≤ 3) hq
  let hq2 : 2 ≤ q := le_trans (by decide : 2 ≤ 3) hq
  ⟨isCubical_axenovichGraph q hq1,
   not_hasPartiteRep_axenovichGraph hq hq1,
   hasZeroHypercubeTuranDensity_axenovichGraph hq2 hq1⟩

/-- Negative resolution of Conlon's characterization question: there exists a finite cubical
graph that admits no partite representation yet has zero Turán density in a hypercube. -/
theorem exists_cubical_not_hasPartiteRep_hasZeroHypercubeTuranDensity :
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W),
      H.IsCubical ∧ ¬H.HasPartiteRep ∧ H.HasZeroHypercubeTuranDensity :=
  ⟨GluingVertex (axenovichGluingIso 3 (by decide)), inferInstance,
    axenovichGraph 3 (by decide), axenovichGraph_main 3 le_rfl⟩

/-- Concrete intended-domain joint witness on $H(3)$ (`axenovichGraph 3`) verifying
simultaneously its vertex count `21`, connectedness, bipartiteness, two-block decomposition,
blockwise partite representability, cubicality, absence of a global partite representation, and
zero hypercube Turán density. -/
theorem axenovichGraph_three_witness :
    Fintype.card (GluingVertex (axenovichGluingIso 3 (by decide))) = 21 ∧
      (axenovichGraph 3 (by decide)).Connected ∧
      (axenovichGraph 3 (by decide)).IsBipartite ∧
      (axenovichGraph 3 (by decide)).blockCount = 2 ∧
      (∀ B, (axenovichGraph 3 (by decide)).IsBlock B →
        ((axenovichGraph 3 (by decide)).induce B).HasPartiteRep) ∧
      (axenovichGraph 3 (by decide)).IsCubical ∧
      ¬(axenovichGraph 3 (by decide)).HasPartiteRep ∧
      (axenovichGraph 3 (by decide)).HasZeroHypercubeTuranDensity := by
  have hcard : Fintype.card (GluingVertex (axenovichGluingIso 3 (by decide))) = 21 := by
    simpa using card_axenovichVertex 3 (by decide)
  obtain ⟨hcub, hnrep, hzero⟩ := axenovichGraph_main 3 le_rfl
  exact ⟨hcard,
    connected_axenovichGraph 3 (by decide),
    isBipartite_axenovichGraph 3 (by decide),
    blockCount_axenovichGraph (by decide : 2 ≤ 3) (by decide),
    fun _ hB ↦
      hasPartiteRep_induce_of_isBlock_axenovichGraph (by decide : 2 ≤ 3) (by decide) hB,
    hcub, hnrep, hzero⟩

end MainTheoremAndWitness

end Papers.arxiv_2308_11366
