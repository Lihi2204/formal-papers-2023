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

public import PaperLib.Combinatorics.StructuralDecomposition.TreeLength
public import Papers.arxiv_2306_13282.Basic

import Mathlib.Combinatorics.SimpleGraph.Star
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Outer/Inner Diameter-Width Bound and Cycle Decomposition Theorem

This module proves the bounded-diameter tree-decomposition inequalities and the cycle decomposition
lemma from Section 2 of Eli Berger and Paul Seymour's
*Bounded-diameter tree-decompositions* (`arXiv:2306.13282`):

1. **Path interception and outer vs. inner diameter-width**:
   - `Papers.arxiv_2306_13282.exists_mem_bag_of_walk_of_mem_path`: if `(T, X)` is a tree
     decomposition of `G` and `s` lies on the unique `T`-path between `r` and `t`, then every
     `G`-walk from `X r` to `X t` meets `X s`.
   - `Papers.arxiv_2306_13282.hasInnerDiameterWidthLe_two_mul_of_hasOuterDiameterWidthLe`:
     replacing every bag `X t` of a tree decomposition of outer diameter at most `d` with the union
     `X⁺ t` of supports of all walks of length at most `d` with both endpoints in `X t` preserves
     tree decomposition axioms via path interception and yields inner diameter at most `2 * d`.
   - `Papers.arxiv_2306_13282.idw_le_two_mul_odw` and
     `Papers.arxiv_2306_13282.odw_le_idw_and_idw_le_two_mul_odw`:
     for every simple graph `G`, `G.odw ≤ G.idw ∧ G.idw ≤ 2 * G.odw`.
2. **Cycle decomposition lemma**:
   - `Papers.arxiv_2306_13282.exists_mem_bag_three_mul_loadedCycleDist`: for any tree
     decomposition `(T, X)` of `G`, simple cycle `C` of `G`, and `F ⊆ C.edges` with `2 ≤ F.card`,
     some bag `X t` contains vertices `u, v ∈ cycleVerts C` with
     `F.card ≤ 3 * loadedCycleDist C F u v`.
   - `Papers.arxiv_2306_13282.exists_mem_bag_three_mul_cycleDist`: taking `F = C.edges`
     yields `C.length ≤ 3 * cycleDist C u v` for some `t` and `u, v ∈ cycleVerts C ∩ X t`.
3. **Geodesic loaded cycle upper bound**:
   - `Papers.arxiv_2306_13282.glc_le_three_mul_odw` and
     `Papers.arxiv_2306_13282.IsGeodesicCycle.length_le_three_mul_odw`:
     `glc G ≤ 3 * G.odw` for every simple graph `G`, and every geodesic cycle `C` has length at most
     `3 * G.odw`.
4. **Concrete `[Nontrivial]` witnesses**:
   - `Papers.arxiv_2306_13282.isGeodesicCycle_cycleGraph_cycle`,
     `Papers.arxiv_2306_13282.idw_cycleGraph_four`,
     `Papers.arxiv_2306_13282.glc_cycleGraph_four`,
     `Papers.arxiv_2306_13282.cycleGraph_four_odw_idw_glc`,
     `Papers.arxiv_2306_13282.glc_cycleGraph_six`, and
     `Papers.arxiv_2306_13282.cycleGraph_six_odw_idw_glc` on
     `cycleGraph 4` and `cycleGraph 6`, exhibiting both strict inequality (`glc = 4 < 6 = 3 * odw`)
     and sharp equality (`glc = 6 = 3 * odw`) alongside `2 = odw < idw = 3 < 4 = 2 * odw`.

## Main declarations

- `Papers.arxiv_2306_13282.exists_mem_bag_of_walk_of_mem_path`
- `Papers.arxiv_2306_13282.hasInnerDiameterWidthLe_two_mul_of_hasOuterDiameterWidthLe`,
  `Papers.arxiv_2306_13282.idw_le_two_mul_odw`,
  `Papers.arxiv_2306_13282.odw_le_idw_and_idw_le_two_mul_odw`
- `Papers.arxiv_2306_13282.exists_mem_bag_three_mul_loadedCycleDist`,
  `Papers.arxiv_2306_13282.exists_mem_bag_three_mul_cycleDist`
- `Papers.arxiv_2306_13282.glc_le_three_mul_odw`,
  `Papers.arxiv_2306_13282.IsGeodesicCycle.length_le_three_mul_odw`
- `Papers.arxiv_2306_13282.isGeodesicCycle_cycleGraph_cycle`,
  `Papers.arxiv_2306_13282.idw_cycleGraph_four`,
  `Papers.arxiv_2306_13282.glc_cycleGraph_four`,
  `Papers.arxiv_2306_13282.cycleGraph_four_odw_idw_glc`,
  `Papers.arxiv_2306_13282.glc_cycleGraph_six`,
  `Papers.arxiv_2306_13282.cycleGraph_six_odw_idw_glc`

## Source correspondence

- `main.tex` (`\label{intercept}` lines 274–280; `\label{onetotwo0}`
  lines 198–200; `\label{onetotwo}` lines 284–318):
  `Papers.arxiv_2306_13282.exists_mem_bag_of_walk_of_mem_path`,
  `Papers.arxiv_2306_13282.hasInnerDiameterWidthLe_two_mul_of_hasOuterDiameterWidthLe`,
  `Papers.arxiv_2306_13282.idw_le_two_mul_odw`,
  `Papers.arxiv_2306_13282.odw_le_idw_and_idw_le_two_mul_odw`.
- `main.tex` (`\label{cycledecomp}` lines 322–362, and line 125):
  `Papers.arxiv_2306_13282.exists_mem_bag_three_mul_loadedCycleDist`,
  `Papers.arxiv_2306_13282.exists_mem_bag_three_mul_cycleDist`.
- `main.tex` (`\label{mainthm1}` lines 367–376):
  `Papers.arxiv_2306_13282.glc_le_three_mul_odw`,
  `Papers.arxiv_2306_13282.IsGeodesicCycle.length_le_three_mul_odw`.

## Formalization notes

- In `main.tex:350–360`, the proof introduces a maximal path `P` such that `P = P_t` for some `t`
  and then deduces `P_{t'} = P`, which presupposes a canonical choice of `P_t`. We avoid this
  uniqueness ambiguity completely by maximizing `P.length` directly over arcs with endpoints in a
  bag `X t` covering `cycleVerts C ∩ X t`, extracting a `u`–`v` subarc of `P'` (which must equal `P`
  by load bounds), and deducing `P'.support = P.support` from maximality of `P.length`.
- The case `|F| = 2` or `3` in `main.tex:326, 344` only assumes `|F| ≥ 2`; our contradiction proof
  requires no separate `|F| ≥ 4` step because `3 * a < |F|`, `a + b = |F|`, and `2 ≤ |F|` already
  imply `2 ≤ b` in `ℕ`.
- `cycledecomp` in `main.tex:330` states Claim (1) for all `t`, whereas the proof only applies it
  when `|V(C) ∩ B_t| ≥ 2`; our formalization proves Claim (1) for every `t` with
  `(cycleVerts C ∩ X t).Nontrivial`, which covers all applications in the proof.
- For `cycledecomp`, `main.tex:353–358` uses an edge `uu'` of `C \ E(P)` and a bag `s` covering
  `{u, u'}`, whereas `main.tex:351` takes an arbitrary vertex `w ∈ V(C) \ V(P)` in bag `r`. Taking
  `s₁` covering `{u, Q.snd}` and `s₂` covering `{v, Q.penultimate}` (valid since `Q.length ≥ 2`)
  and minimizing `T.dist s₁ t` directly places `t'` on `uniquePath t s₂` via `hTD.isTree.median`.
- For `mainthm1`, `main.tex:370` assumes `glc(G) > 3` after checking `glc(G) ≥ 1 ⇒ odw(G) ≥ 1`. We
  handle `F.card ≤ 1` directly (`0 ≤ 3 * d` for `F = ∅`, and `G ≠ ⊥ ⇒ 1 ≤ d` via `odw_eq_zero_iff`
  for `F.card = 1`), and apply `cycledecomp` whenever `2 ≤ F.card`.
- Note on `IsTree.median`: already formalized in
  `PaperLib/Combinatorics/StructuralDecomposition/TreeMedian.lean`; no new median infrastructure
  is needed here.
- Note on `X⁺`: defined via arbitrary walks `p : G.Walk u v` of length at most `d` rather than
  simple paths; this produces the same set `X⁺ t` and simplifies path-interception splicing.
-/

public section

universe u

namespace Papers.arxiv_2306_13282

open SimpleGraph

/-! ### 1. Path Interception and Outer vs. Inner Diameter-Width (`odw ≤ idw ≤ 2 * odw`) -/

section OdwToIdw

/-- **Tree-Decomposition Path Interception (`\label{intercept}`, `main.tex:274–280`)**:
If `(T, X)` is a tree decomposition of `G` and `s` lies on the unique `T`-path between `r` and
`t`, then every `G`-walk (in particular every path) from `X r` to `X t` meets `X s`. -/
theorem exists_mem_bag_of_walk_of_mem_path {V I : Type*} {G : SimpleGraph V}
    {T : SimpleGraph I} {X : I → Set V} (hTD : G.IsTreeDecomposition T X)
    {r s t : I} (hs : s ∈ (hTD.isTree.uniquePath r t).support)
    {u v : V} (hu : u ∈ X r) (hv : v ∈ X t) (p : G.Walk u v) :
    ∃ z ∈ p.support, z ∈ X s :=
  hTD.exists_mem_bag_of_walk_of_mem_path hs hu hv p

private lemma exists_walk_to_bag_half {V : Type u} {G : SimpleGraph V} {I : Type*}
    {X : I → Set V} {d : ℕ} {t : I}
    (Xplus : I → Set V)
    (hXplus_def : ∀ s w, w ∈ Xplus s ↔
      ∃ u ∈ X s, ∃ v ∈ X s, ∃ p : G.Walk u v, p.length ≤ d ∧ w ∈ p.support)
    {x : V} (hx : x ∈ Xplus t) :
    ∃ u' ∈ X t, ∃ q : G.Walk x u', q.length ≤ d / 2 ∧ ∀ z ∈ q.support, z ∈ Xplus t := by
  classical
  obtain ⟨u₁, hu₁, u₂, hu₂, p, hplen, hxp⟩ := (hXplus_def t x).mp hx
  let p₁ : G.Walk u₁ x := p.takeUntil x hxp
  let p₂ : G.Walk x u₂ := p.dropUntil x hxp
  have hsum : p₁.length + p₂.length = p.length := by
    rw [← Walk.length_append, p.take_spec hxp]
  by_cases h1 : p₁.length ≤ d / 2
  · refine ⟨u₁, hu₁, p₁.reverse, by simpa using h1, fun z hz ↦ (hXplus_def t z).mpr ?_⟩
    rw [Walk.support_reverse, List.mem_reverse] at hz
    exact ⟨u₁, hu₁, u₂, hu₂, p, hplen, p.support_takeUntil_subset_support hxp hz⟩
  · have h2 : p₂.length ≤ d / 2 := by omega
    refine ⟨u₂, hu₂, p₂, h2, fun z hz ↦ (hXplus_def t z).mpr ?_⟩
    exact ⟨u₁, hu₁, u₂, hu₂, p, hplen, p.support_dropUntil_subset_support hxp hz⟩

/-- If `G` admits a tree decomposition of outer diameter at most `d`, then replacing each bag
`X t` with the union of supports of all `G`-walks of length at most `d` between vertices of `X t`
yields a tree decomposition of `G` with inner diameter at most `2 * d`. -/
theorem hasInnerDiameterWidthLe_two_mul_of_hasOuterDiameterWidthLe {V : Type u}
    {G : SimpleGraph V} {d : ℕ∞} (h : G.HasOuterDiameterWidthLe d) :
    G.HasInnerDiameterWidthLe (2 * d) := by
  cases d with
  | top =>
    rw [show (2 : ℕ∞) * ⊤ = ⊤ by decide]
    exact G.hasInnerDiameterWidthLe_top
  | coe n =>
    classical
    obtain ⟨I, T, X, hTD, hd⟩ := hasOuterDiameterWidthLe_iff.mp h
    let Xplus : I → Set V := fun t ↦
      {w : V | ∃ u ∈ X t, ∃ v ∈ X t, ∃ p : G.Walk u v, p.length ≤ n ∧ w ∈ p.support}
    have hXplus_iff (s : I) (w : V) : w ∈ Xplus s ↔
        ∃ u ∈ X s, ∃ v ∈ X s, ∃ p : G.Walk u v, p.length ≤ n ∧ w ∈ p.support := Iff.rfl
    have hsub (t : I) : X t ⊆ Xplus t := fun w hw ↦
      (hXplus_iff t w).mpr ⟨w, hw, w, hw, .nil, Nat.zero_le n, Walk.start_mem_support _⟩
    have hTD_plus : G.IsTreeDecomposition T Xplus := by
      refine (isTreeDecomposition_iff).mpr ⟨hTD.isTree, ?_, ?_, ?_⟩
      · ext w
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        obtain ⟨t, hwt⟩ := hTD.exists_mem_of_vertex w
        exact ⟨t, hsub t hwt⟩
      · intro u v hadj
        obtain ⟨t, hu, hv⟩ := hTD.exists_bag_of_adj hadj
        exact ⟨t, hsub t hu, hsub t hv⟩
      · intro w
        rw [hTD.isTree.preconnected_induce_iff_forall_isPath_subset]
        intro r t hr ht pT hpT s hs
        rw [hTD.isTree.uniquePath_eq_of_isPath hpT] at hs
        obtain ⟨q, hwq⟩ := hTD.exists_mem_of_vertex w
        have hstep : ∀ b : I, w ∈ Xplus b →
            s ∈ (hTD.isTree.uniquePath q b).support → w ∈ Xplus s := by
          intro b hwb hsqb
          obtain ⟨p₁, hp₁b, p₂, hp₂b, p, hplen, hwp⟩ := (hXplus_iff b w).mp hwb
          let q₁ : G.Walk p₁ w := p.takeUntil w hwp
          let q₂ : G.Walk w p₂ := p.dropUntil w hwp
          obtain ⟨s₁, hs₁q₁, hs₁s⟩ :=
            exists_mem_bag_of_walk_of_mem_path hTD hsqb hwq hp₁b q₁.reverse
          rw [Walk.support_reverse, List.mem_reverse] at hs₁q₁
          obtain ⟨s₂, hs₂q₂, hs₂s⟩ :=
            exists_mem_bag_of_walk_of_mem_path hTD hsqb hwq hp₂b q₂
          let p' : G.Walk s₁ s₂ := (q₁.dropUntil s₁ hs₁q₁).append (q₂.takeUntil s₂ hs₂q₂)
          refine (hXplus_iff s w).mpr ⟨s₁, hs₁s, s₂, hs₂s, p', ?_, ?_⟩
          · have hq₁₂ : q₁.length + q₂.length = p.length := by
              rw [← Walk.length_append, p.take_spec hwp]
            have hlen1 := q₁.length_dropUntil_le_length hs₁q₁
            have hlen2 := q₂.length_takeUntil_le_length hs₂q₂
            dsimp only [p']
            rw [Walk.length_append]
            omega
          · exact (Walk.mem_support_append_iff _ _).mpr (Or.inr (Walk.start_mem_support _))
        have hsub_u := hTD.isTree.verts_pathSubgraph_subset_union r q t
        rcases hsub_u ((hTD.isTree.mem_verts_pathSubgraph_iff).mpr hs) with hsr | hst
        · have hsqr : s ∈ (hTD.isTree.uniquePath q r).support := by
            rw [← hTD.isTree.uniquePath_reverse r q, Walk.support_reverse, List.mem_reverse]
            exact (hTD.isTree.mem_verts_pathSubgraph_iff).mp hsr
          exact hstep r hr hsqr
        · exact hstep t ht ((hTD.isTree.mem_verts_pathSubgraph_iff).mp hst)
    refine ⟨I, T, Xplus, hTD_plus, ?_⟩
    rw [innerDiameter_le_iff]
    intro t
    rw [ediam_le_iff]
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    obtain ⟨u', hu', q₁, hq₁len, hq₁sub⟩ := exists_walk_to_bag_half Xplus hXplus_iff hx
    obtain ⟨v', hv', q₂, hq₂len, hq₂sub⟩ := exists_walk_to_bag_half Xplus hXplus_iff hy
    have hedist : G.edist u' v' ≤ (n : ℕ∞) := (outerDiameter_le_iff.mp hd) t u' hu' v' hv'
    have hreach : G.Reachable u' v' :=
      edist_ne_top_iff_reachable.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top n) hedist)
    obtain ⟨r, hr_ed⟩ := hreach.exists_walk_length_eq_edist
    have hrlen : r.length ≤ n := by
      rw [← hr_ed] at hedist
      exact Nat.cast_le.mp hedist
    have hrsub : ∀ z ∈ r.support, z ∈ Xplus t := fun z hz ↦
      (hXplus_iff t z).mpr ⟨u', hu', v', hv', r, hrlen, hz⟩
    let w : G.Walk x y := (q₁.append r).append q₂.reverse
    have hwsub : ∀ z ∈ w.support, z ∈ Xplus t := by
      intro z hz
      simp only [w, Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hz
      rcases hz with (hz | hz) | hz
      · exact hq₁sub z hz
      · exact hrsub z hz
      · exact hq₂sub z hz
    let w_ind : (G.induce (Xplus t)).Walk ⟨x, hx⟩ ⟨y, hy⟩ := w.induce (Xplus t) hwsub
    have hw_ind_len : w_ind.length = w.length := by
      rw [← Walk.length_map _ w_ind]
      exact congrArg Walk.length (Walk.map_induce w hwsub)
    have hw_len : w.length ≤ 2 * n := by
      simp only [w, Walk.length_append, Walk.length_reverse]
      omega
    calc (G.induce (Xplus t)).edist ⟨x, hx⟩ ⟨y, hy⟩
        ≤ (w_ind.length : ℕ∞) := edist_le w_ind
      _ = (w.length : ℕ∞) := by rw [hw_ind_len]
      _ ≤ ((2 * n : ℕ) : ℕ∞) := Nat.cast_le.mpr hw_len
      _ = 2 * (n : ℕ∞) := by norm_cast

/-- For every simple graph `G`, inner diameter-width is at most twice outer diameter-width:
`G.idw ≤ 2 * G.odw`. -/
theorem idw_le_two_mul_odw {V : Type u} (G : SimpleGraph V) : G.idw ≤ 2 * G.odw :=
  idw_le_iff.mpr
    (hasInnerDiameterWidthLe_two_mul_of_hasOuterDiameterWidthLe G.hasOuterDiameterWidthLe_odw)

/-- Combined comparison between outer and inner diameter-width: `G.odw ≤ G.idw ∧ G.idw ≤ 2 *
G.odw` for every simple graph `G`. -/
theorem odw_le_idw_and_idw_le_two_mul_odw {V : Type u} (G : SimpleGraph V) :
    G.odw ≤ G.idw ∧ G.idw ≤ 2 * G.odw :=
  ⟨G.odw_le_idw, idw_le_two_mul_odw G⟩

end OdwToIdw

/-! ### 2. Cycle Decomposition Lemma -/

section CycleDecomposition

private lemma isPath_edge_getVert_step {V : Type*} {G : SimpleGraph V} {a b : V} {H : G.Walk a b}
    (hH : H.IsPath) {i l : ℕ} (hi : i ≤ H.length) (hl : l ≤ H.length)
    (hedge : s(H.getVert i, H.getVert l) ∈ H.edges) : l = i + 1 ∨ i = l + 1 := by
  obtain ⟨k, hk_lt, hk_eq⟩ := (Walk.mk_mem_edges_iff_exists H).mp hedge
  rcases Sym2.eq_iff.mp hk_eq with ⟨hki, hkl⟩ | ⟨hkl, hki⟩
  · have h1 : k = i := hH.getVert_injOn (by rw [Set.mem_ofPred_eq]; omega) hi hki
    have h2 : k + 1 = l := hH.getVert_injOn (by rw [Set.mem_ofPred_eq]; omega) hl hkl
    exact Or.inl (by omega)
  · have h1 : k = l := hH.getVert_injOn (by rw [Set.mem_ofPred_eq]; omega) hl hkl
    have h2 : k + 1 = i := hH.getVert_injOn (by rw [Set.mem_ofPred_eq]; omega) hi hki
    exact Or.inr (by omega)

private lemma support_subset_getVert_interval_of_edges_subset {V : Type*} {G : SimpleGraph V}
    {a b : V} {H : G.Walk a b} (hH : H.IsPath) :
    ∀ {u v : V} {A : G.Walk u v}, A.IsPath → (∀ e ∈ A.edges, e ∈ H.edges) →
      u ∈ H.support → v ∈ H.support →
      ∃ i j : ℕ, i ≤ H.length ∧ j ≤ H.length ∧ H.getVert i = u ∧ H.getVert j = v ∧
        (∀ k : ℕ, (i ≤ k ∧ k ≤ j) ∨ (j ≤ k ∧ k ≤ i) → H.getVert k ∈ A.support) ∧
        (∀ w ∈ A.support, ∃ k : ℕ, k ≤ H.length ∧ H.getVert k = w ∧
          ((i ≤ k ∧ k ≤ j) ∨ (j ≤ k ∧ k ≤ i))) := by
  intro u v A hA hAe hu hv
  induction A with
  | @nil u =>
    obtain ⟨i, hgi, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hu
    refine ⟨i, i, hi, hi, hgi, hgi, fun k hk ↦ ?_, fun w hw ↦ ?_⟩
    · have hki : k = i := by omega
      rw [hki, hgi]
      exact Walk.start_mem_support _
    · rw [Walk.support_nil, List.mem_singleton] at hw
      exact ⟨i, hi, hgi.trans hw.symm, Or.inl ⟨le_rfl, le_rfl⟩⟩
  | @cons u x v hadj A' ih =>
    rcases (Walk.cons_isPath_iff hadj A').mp hA with ⟨hA', hu_not_A'⟩
    have hxH : x ∈ H.support :=
      H.snd_mem_support_of_mem_edges (hAe s(u, x) (by simp))
    have hA'e : ∀ e ∈ A'.edges, e ∈ H.edges := fun e he ↦ hAe e (List.mem_cons_of_mem _ he)
    obtain ⟨l, j, hl, hj, hgl, hgj, hcovA', hmemA'⟩ := ih hA' hA'e hxH hv
    obtain ⟨i, hgi, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hu
    have hedge : s(H.getVert i, H.getVert l) ∈ H.edges := by
      rw [hgi, hgl]
      exact hAe s(u, x) (by simp)
    have hstep := isPath_edge_getVert_step hH hi hl hedge
    have hnot_int : ¬ ((l ≤ i ∧ i ≤ j) ∨ (j ≤ i ∧ i ≤ l)) := fun h ↦
      hu_not_A' (hgi ▸ hcovA' i h)
    rcases hstep with rfl | rfl
    · have hij : i + 1 ≤ j := by omega
      refine ⟨i, j, hi, hj, hgi, hgj, fun k hk ↦ ?_, fun w hw ↦ ?_⟩
      · by_cases hki : k = i
        · rw [hki, hgi]; exact Walk.start_mem_support _
        · have hk' : i + 1 ≤ k ∧ k ≤ j := by omega
          exact List.mem_cons_of_mem u (hcovA' k (Or.inl hk'))
      · rw [Walk.support_cons, List.mem_cons] at hw
        rcases hw with rfl | hwA'
        · exact ⟨i, hi, hgi, Or.inl ⟨le_rfl, by omega⟩⟩
        · obtain ⟨k, hk, hgk, hrange⟩ := hmemA' w hwA'
          exact ⟨k, hk, hgk, Or.inl (by omega)⟩
    · have hji : j ≤ l := by omega
      refine ⟨l + 1, j, hi, hj, hgi, hgj, fun k hk ↦ ?_, fun w hw ↦ ?_⟩
      · by_cases hki : k = l + 1
        · rw [hki, hgi]; exact Walk.start_mem_support _
        · have hk' : j ≤ k ∧ k ≤ l := by omega
          exact List.mem_cons_of_mem u (hcovA' k (Or.inr hk'))
      · rw [Walk.support_cons, List.mem_cons] at hw
        rcases hw with rfl | hwA'
        · exact ⟨l + 1, hi, hgi, Or.inr ⟨by omega, le_rfl⟩⟩
        · obtain ⟨k, hk, hgk, hrange⟩ := hmemA' w hwA'
          exact ⟨k, hk, hgk, Or.inr (by omega)⟩

private lemma exists_hamiltonian_arc_avoiding_edge {V : Type*} {G : SimpleGraph V}
    {C : SimpleCycle G} {e : Sym2 V} (he : e ∈ C.edges) :
    ∃ (a b : V) (H : G.Walk a b), IsCycleArc C H ∧ e ∉ H.edges ∧
      (∀ e' ∈ C.edges, e' ≠ e → e' ∈ H.edges) ∧
      (∀ w : V, w ∈ cycleVerts C ↔ w ∈ H.support) := by
  induction e using Sym2.ind with
  | _ a b =>
    have hadj : G.Adj a b := C.edges_subset_edgeSet he
    let E : G.Walk a b := Walk.cons hadj .nil
    have hE : IsCycleArc C E := by
      rw [isCycleArc_iff]
      refine ⟨Walk.IsPath.of_adj hadj, hadj.ne, fun e' he' ↦ ?_⟩
      simp only [E, Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at he'
      exact he' ▸ he
    obtain ⟨H, hH_arc, _, hdisj, hunionE, _, hunionV, _⟩ := hE.exists_compl
    refine ⟨a, b, H, hH_arc, ?_, ?_, ?_⟩
    · intro heH
      exact Set.disjoint_left.mp hdisj (by simp [E]) heH
    · intro e' he' hne
      have hmem : e' ∈ {e : Sym2 V | e ∈ E.edges} ∪ {e : Sym2 V | e ∈ H.edges} := by
        rw [hunionE]
        exact Finset.mem_coe.mpr he'
      rcases hmem with heE | heH
      · simp only [Set.mem_ofPred_eq, E, Walk.edges_cons, Walk.edges_nil,
          List.mem_singleton] at heE
        exact (hne heE).elim
      · exact heH
    · intro w
      refine ⟨fun hwC ↦ ?_, fun hwH ↦ hH_arc.support_subset_cycleVerts hwH⟩
      have hmem : w ∈ {x : V | x ∈ E.support} ∪ {x : V | x ∈ H.support} := by
        rw [hunionV]; exact hwC
      rcases hmem with hwE | hwH
      · simp only [Set.mem_ofPred_eq, E, Walk.support_cons, Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hwE
        rcases hwE with rfl | rfl
        · exact H.start_mem_support
        · exact H.end_mem_support
      · exact hwH

private lemma isArc_interval_inclusion {V : Type*} {G : SimpleGraph V}
    {C : SimpleCycle G} {u v w : V} {P : G.Walk u v} {Q : G.Walk u w} {R : G.Walk v w}
    (hP : IsCycleArc C P) (hQ : IsCycleArc C Q) (hR : IsCycleArc C R) (hwP : w ∉ P.support)
    (he_exists : ∃ e ∈ C.edges, e ∉ P.edges ∧ e ∉ Q.edges ∧ e ∉ R.edges) :
    (∀ x ∈ P.support, x ∈ Q.support) ∨ (∀ x ∈ P.support, x ∈ R.support) := by
  obtain ⟨e, heC, heP, heQ, heR⟩ := he_exists
  obtain ⟨a, b, H, hH, _, hH_edges, hH_verts⟩ := exists_hamiltonian_arc_avoiding_edge heC
  have huH : u ∈ H.support := (hH_verts u).mp hP.start_mem_cycleVerts
  have hvH : v ∈ H.support := (hH_verts v).mp hP.end_mem_cycleVerts
  have hwH : w ∈ H.support := (hH_verts w).mp hQ.end_mem_cycleVerts
  obtain ⟨i₁, j₁, hi₁, hj₁, hgi₁, hgj₁, hcovP, hmemP⟩ :=
    support_subset_getVert_interval_of_edges_subset hH.isPath hP.isPath
      (fun e' he' ↦ hH_edges e' (hP.mem_edges he') (fun h ↦ heP (h ▸ he'))) huH hvH
  obtain ⟨i₂, j₂, hi₂, hj₂, hgi₂, hgj₂, hcovQ, _⟩ :=
    support_subset_getVert_interval_of_edges_subset hH.isPath hQ.isPath
      (fun e' he' ↦ hH_edges e' (hQ.mem_edges he') (fun h ↦ heQ (h ▸ he'))) huH hwH
  obtain ⟨i₃, j₃, hi₃, hj₃, hgi₃, hgj₃, hcovR, _⟩ :=
    support_subset_getVert_interval_of_edges_subset hH.isPath hR.isPath
      (fun e' he' ↦ hH_edges e' (hR.mem_edges he') (fun h ↦ heR (h ▸ he'))) hvH hwH
  have hi₁₂ : i₁ = i₂ := hH.isPath.getVert_injOn hi₁ hi₂ (hgi₁.trans hgi₂.symm)
  have hj₁₃ : j₁ = i₃ := hH.isPath.getVert_injOn hj₁ hi₃ (hgj₁.trans hgi₃.symm)
  have hj₂₃ : j₂ = j₃ := hH.isPath.getVert_injOn hj₂ hj₃ (hgj₂.trans hgj₃.symm)
  subst hi₁₂ hj₁₃ hj₂₃
  have hnot : ¬ ((i₁ ≤ j₂ ∧ j₂ ≤ j₁) ∨ (j₁ ≤ j₂ ∧ j₂ ≤ i₁)) :=
    fun hrange ↦ hwP (hgj₂ ▸ hcovP j₂ hrange)
  rcases lt_or_gt_of_ne (show j₂ ≠ i₁ by intro h; exact hnot (Or.inl ⟨h.ge, by
    by_contra! hlt
    exact hnot (Or.inr ⟨hlt.le, h.le⟩)⟩)) with hji | hij
  · have hj₂_lt : j₂ < i₁ ∧ j₂ < j₁ := by omega
    rcases le_total i₁ j₁ with h1 | h1
    · right
      intro x hxP
      obtain ⟨k, _, rfl, hkP⟩ := hmemP x hxP
      exact hcovR k (Or.inr (by omega))
    · left
      intro x hxP
      obtain ⟨k, _, rfl, hkP⟩ := hmemP x hxP
      exact hcovQ k (Or.inr (by omega))
  · have hj₂_gt : i₁ < j₂ ∧ j₁ < j₂ := by omega
    rcases le_total i₁ j₁ with h1 | h1
    · left
      intro x hxP
      obtain ⟨k, _, rfl, hkP⟩ := hmemP x hxP
      exact hcovQ k (Or.inl (by omega))
    · right
      intro x hxP
      obtain ⟨k, _, rfl, hkP⟩ := hmemP x hxP
      exact hcovR k (Or.inl (by omega))

private lemma exists_arc_of_three_mul_lt {V : Type*} {G : SimpleGraph V}
    {C : SimpleCycle G} {F : Finset (Sym2 V)} {u v : V}
    (hu : u ∈ cycleVerts C) (hv : v ∈ cycleVerts C) (huv : u ≠ v)
    (hlt : 3 * loadedCycleDist C F u v < F.card) :
    ∃ P : G.Walk u v, IsCycleArc C P ∧
      3 * ({e : Sym2 V | e ∈ P.edges} ∩ (F : Set (Sym2 V))).ncard < F.card := by
  obtain ⟨P, Q, hP, hQ, _, _, _, _, _, huniq⟩ := exists_compl_arc C hu hv huv
  rw [loadedCycleDist_eq_min_of_arcs C F hP hQ huniq] at hlt
  rcases min_cases ({e : Sym2 V | e ∈ P.edges} ∩ (F : Set (Sym2 V))).ncard
      ({e : Sym2 V | e ∈ Q.edges} ∩ (F : Set (Sym2 V))).ncard with ⟨hmin, _⟩ | ⟨hmin, _⟩
  · exact ⟨P, hP, by omega⟩
  · exact ⟨Q, hQ, by omega⟩

private lemma exists_isArc_subwalk_edges_subset {V : Type*} {G : SimpleGraph V}
    {C : SimpleCycle G} {a b u v : V} {P' : G.Walk a b} (hP' : IsCycleArc C P')
    (hu : u ∈ P'.support) (hv : v ∈ P'.support) (huv : u ≠ v) :
    ∃ R : G.Walk u v, IsCycleArc C R ∧ ∀ e ∈ R.edges, e ∈ P'.edges := by
  classical
  by_cases hv_drop : v ∈ (P'.dropUntil u hu).support
  · let R : G.Walk u v := (P'.dropUntil u hu).takeUntil v hv_drop
    have hRe : ∀ e ∈ R.edges, e ∈ P'.edges := fun e he ↦ by
      have hdrop := (P'.dropUntil u hu).edges_takeUntil_subset_edges hv_drop he
      exact P'.edges_dropUntil_subset_edges hu hdrop
    exact ⟨R, isCycleArc_iff.mpr
      ⟨(hP'.isPath.dropUntil hu).takeUntil hv_drop, huv, fun e he ↦ hP'.mem_edges (hRe e he)⟩,
      hRe⟩
  · have hv_take : v ∈ (P'.takeUntil u hu).support := by
      have hv_app : v ∈ ((P'.takeUntil u hu).append (P'.dropUntil u hu)).support := by
        rw [P'.take_spec hu]; exact hv
      exact ((Walk.mem_support_append_iff _ _).mp hv_app).resolve_right hv_drop
    let R₀ : G.Walk v u := (P'.takeUntil u hu).dropUntil v hv_take
    let R : G.Walk u v := R₀.reverse
    have hRe : ∀ e ∈ R.edges, e ∈ P'.edges := fun e he ↦ by
      rw [Walk.edges_reverse, List.mem_reverse] at he
      exact P'.edges_takeUntil_subset_edges hu ((P'.takeUntil u hu).edges_dropUntil_subset_edges
        hv_take he)
    exact ⟨R, isCycleArc_iff.mpr
      ⟨((hP'.isPath.takeUntil hu).dropUntil hv_take).reverse, huv,
        fun e he ↦ hP'.mem_edges (hRe e he)⟩, hRe⟩

private lemma support_eq_of_isPath_edges_subset_same_length {V : Type*} {G : SimpleGraph V}
    {u₁ v₁ u₂ v₂ : V} {P₁ : G.Walk u₁ v₁} {P₂ : G.Walk u₂ v₂}
    (hP₁ : P₁.IsPath) (hP₂ : P₂.IsPath) (hne₂ : u₂ ≠ v₂)
    (hsub : ∀ e ∈ P₁.edges, e ∈ P₂.edges) (hlen : P₂.length ≤ P₁.length) :
    ∀ w : V, w ∈ P₂.support → w ∈ P₁.support := by
  classical
  let E₁ : Finset (Sym2 V) := P₁.edges.toFinset
  let E₂ : Finset (Sym2 V) := P₂.edges.toFinset
  have hE_sub : E₁ ⊆ E₂ := fun e he ↦
    List.mem_toFinset.mpr (hsub e (List.mem_toFinset.mp he))
  have hcard1 : E₁.card = P₁.length := by
    rw [← P₁.length_edges, List.toFinset_card_of_nodup hP₁.isTrail.edges_nodup]
  have hcard2 : E₂.card = P₂.length := by
    rw [← P₂.length_edges, List.toFinset_card_of_nodup hP₂.isTrail.edges_nodup]
  have hE_eq : E₁ = E₂ := Finset.eq_of_subset_of_card_le hE_sub (by omega)
  intro w hw
  have hnil₂ : ¬ P₂.Nil := fun h ↦ hne₂ h.eq
  obtain ⟨e, he₂, hwe⟩ := Walk.mem_support_iff_exists_mem_edges_of_not_nil hnil₂ |>.mp hw
  have he₁ : e ∈ P₁.edges := by
    rw [← List.mem_toFinset]
    change e ∈ E₁
    rw [hE_eq]
    exact List.mem_toFinset.mpr he₂
  induction e using Sym2.ind with
  | _ x y =>
    rcases Sym2.mem_iff.mp hwe with rfl | rfl
    · exact P₁.fst_mem_support_of_mem_edges he₁
    · exact P₁.snd_mem_support_of_mem_edges he₁

private lemma ncard_inter_finset_eq_filter_card {α : Type*} [DecidableEq α]
    (s : List α) (F : Finset α) :
    ({x : α | x ∈ s} ∩ (F : Set α)).ncard = (F.filter (· ∈ s)).card := by
  have heq : {x : α | x ∈ s} ∩ (F : Set α) = ((F.filter (· ∈ s) : Finset α) : Set α) := by
    ext x
    simp [and_comm]
  rw [heq, Set.ncard_coe_finset]

private lemma cycledecomp_claim1 {V I : Type*} {G : SimpleGraph V}
    {X : I → Set V} {C : SimpleCycle G} {F : Finset (Sym2 V)}
    (hF : F ⊆ C.edges)
    (hlt : ∀ (t : I), ∀ u ∈ cycleVerts C ∩ X t, ∀ v ∈ cycleVerts C ∩ X t,
      3 * loadedCycleDist C F u v < F.card)
    {t : I} (ht : (cycleVerts C ∩ X t).Nontrivial) :
    ∃ (u v : V) (P : G.Walk u v), IsCycleArc C P ∧
      u ∈ cycleVerts C ∩ X t ∧ v ∈ cycleVerts C ∩ X t ∧
      cycleVerts C ∩ X t ⊆ {w : V | w ∈ P.support} ∧
      3 * ({e : Sym2 V | e ∈ P.edges} ∩ (F : Set (Sym2 V))).ncard < F.card := by
  classical
  let T_t : Finset V := ((cycleVerts_finite C).inter_of_left (X t)).toFinset
  have hT_t_mem (w : V) : w ∈ T_t ↔ w ∈ cycleVerts C ∩ X t := by
    simp [T_t]
  obtain ⟨u₀, hu₀, v₀, hv₀, huv₀⟩ := ht
  obtain ⟨P₀, hP₀_arc, hP₀_load⟩ :=
    exists_arc_of_three_mul_lt hu₀.1 hv₀.1 huv₀ (hlt t u₀ hu₀ v₀ hv₀)
  let S_cards : Finset ℕ := (Finset.range (T_t.card + 1)).filter (fun n ↦
    ∃ u ∈ T_t, ∃ v ∈ T_t, ∃ P : G.Walk u v, IsCycleArc C P ∧
      3 * ({e : Sym2 V | e ∈ P.edges} ∩ (F : Set (Sym2 V))).ncard < F.card ∧
      (T_t.filter (· ∈ P.support)).card = n)
  have hS_ne : S_cards.Nonempty := by
    refine ⟨(T_t.filter (· ∈ P₀.support)).card, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_filter_le _ _))
    · exact ⟨u₀, (hT_t_mem u₀).mpr hu₀, v₀, (hT_t_mem v₀).mpr hv₀, P₀, hP₀_arc, hP₀_load, rfl⟩
  let m : ℕ := S_cards.max' hS_ne
  obtain ⟨_, u, hu, v, hv, P, hP_arc, hP_load, hP_cov⟩ :=
    Finset.mem_filter.mp (S_cards.max'_mem hS_ne)
  have huC : u ∈ cycleVerts C ∩ X t := (hT_t_mem u).mp hu
  have hvC : v ∈ cycleVerts C ∩ X t := (hT_t_mem v).mp hv
  refine ⟨u, v, P, hP_arc, huC, hvC, ?_, hP_load⟩
  intro w hwC
  by_contra hwP
  have hwu : w ≠ u := fun h ↦ hwP (h ▸ P.start_mem_support)
  have hwv : w ≠ v := fun h ↦ hwP (h ▸ P.end_mem_support)
  obtain ⟨Q, hQ_arc, hQ_load⟩ :=
    exists_arc_of_three_mul_lt huC.1 hwC.1 hwu.symm (hlt t u huC w hwC)
  obtain ⟨R, hR_arc, hR_load⟩ :=
    exists_arc_of_three_mul_lt hvC.1 hwC.1 hwv.symm (hlt t v hvC w hwC)
  let EP := F.filter (· ∈ P.edges)
  let EQ := F.filter (· ∈ Q.edges)
  let ER := F.filter (· ∈ R.edges)
  have hcP : EP.card = ({e : Sym2 V | e ∈ P.edges} ∩ (F : Set (Sym2 V))).ncard :=
    (ncard_inter_finset_eq_filter_card P.edges F).symm
  have hcQ : EQ.card = ({e : Sym2 V | e ∈ Q.edges} ∩ (F : Set (Sym2 V))).ncard :=
    (ncard_inter_finset_eq_filter_card Q.edges F).symm
  have hcR : ER.card = ({e : Sym2 V | e ∈ R.edges} ∩ (F : Set (Sym2 V))).ncard :=
    (ncard_inter_finset_eq_filter_card R.edges F).symm
  have hcard_lt : (EP ∪ EQ ∪ ER).card < F.card := by
    have h1 : (EP ∪ EQ ∪ ER).card ≤ EP.card + EQ.card + ER.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    omega
  have he_exists : ∃ e ∈ C.edges, e ∉ P.edges ∧ e ∉ Q.edges ∧ e ∉ R.edges := by
    have hnot_sub : ¬ F ⊆ EP ∪ EQ ∪ ER := fun hsub ↦
      (Nat.not_lt_of_ge (Finset.card_le_card hsub)) hcard_lt
    obtain ⟨e, heF, he_not⟩ := Finset.not_subset.mp hnot_sub
    simp only [Finset.mem_union, not_or] at he_not
    refine ⟨e, hF heF, ?_, ?_, ?_⟩
    · exact fun h ↦ he_not.1.1 (Finset.mem_filter.mpr ⟨heF, h⟩)
    · exact fun h ↦ he_not.1.2 (Finset.mem_filter.mpr ⟨heF, h⟩)
    · exact fun h ↦ he_not.2 (Finset.mem_filter.mpr ⟨heF, h⟩)
  have hcov_or := isArc_interval_inclusion hP_arc hQ_arc hR_arc hwP he_exists
  have hlt_max : ∀ {a b : V} {A : G.Walk a b}, a ∈ T_t → b ∈ T_t → IsCycleArc C A →
      3 * ({e : Sym2 V | e ∈ A.edges} ∩ (F : Set (Sym2 V))).ncard < F.card →
      (∀ x ∈ P.support, x ∈ A.support) → w ∈ A.support → False := by
    intro a b A ha hb hA_arc hA_load hPA hwA
    have hsub_f : T_t.filter (· ∈ P.support) ⊂ T_t.filter (· ∈ A.support) := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx ↦ ?_, fun heq ↦ ?_⟩
      · simp only [Finset.mem_filter] at hx ⊢
        exact ⟨hx.1, hPA x hx.2⟩
      · have hw_in : w ∈ T_t.filter (· ∈ P.support) := by
          rw [heq]
          exact Finset.mem_filter.mpr ⟨(hT_t_mem w).mpr hwC, hwA⟩
        exact hwP (Finset.mem_filter.mp hw_in).2
    have hcard_gt : m < (T_t.filter (· ∈ A.support)).card := by
      change S_cards.max' hS_ne < (T_t.filter (· ∈ A.support)).card
      rw [← hP_cov]
      exact Finset.card_lt_card hsub_f
    have hmemS : (T_t.filter (· ∈ A.support)).card ∈ S_cards := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_filter_le _ _)),
        a, ha, b, hb, A, hA_arc, hA_load, rfl⟩
    exact (Nat.not_lt_of_ge (Finset.le_max' S_cards _ hmemS)) hcard_gt
  rcases hcov_or with hPQ | hPR
  · exact hlt_max hu ((hT_t_mem w).mpr hwC) hQ_arc hQ_load hPQ Q.end_mem_support
  · exact hlt_max hv ((hT_t_mem w).mpr hwC) hR_arc hR_load hPR R.end_mem_support

private lemma compl_subarc_avoid {V : Type*} {G : SimpleGraph V} {C : SimpleCycle G}
    {u v : V} {P Q : G.Walk u v} (hQ : IsCycleArc C Q) (hQ_len : 2 ≤ Q.length)
    (hinterV : {w : V | w ∈ P.support} ∩ {w : V | w ∈ Q.support} = {u, v}) :
    ∃ Q_sub : G.Walk Q.snd Q.penultimate,
      ∀ z ∈ Q_sub.support, z ∈ cycleVerts C ∧ z ∉ P.support := by
  let Q_sub : G.Walk Q.snd Q.penultimate :=
    (Q.dropLast.tail).copy (Walk.snd_dropLast_eq_snd (by omega)) rfl
  refine ⟨Q_sub, fun z hz ↦ ?_⟩
  have hz_tail : z ∈ Q.dropLast.tail.support := by simpa [Q_sub] using hz
  have hdl_not_nil : ¬ Q.dropLast.Nil := by
    rw [← Walk.length_eq_zero_iff, Walk.length_dropLast]; omega
  rw [Walk.support_tail_of_not_nil Q.dropLast hdl_not_nil] at hz_tail
  have hz_dl : z ∈ Q.dropLast.support := List.mem_of_mem_tail hz_tail
  have hzQ : z ∈ Q.support := by
    rw [Walk.support_dropLast hQ.not_nil] at hz_dl
    exact List.mem_of_mem_dropLast hz_dl
  have hzu : z ≠ u := by
    intro rfl
    have hnd_dl : Q.dropLast.support.Nodup := (hQ.isPath.take (Q.length - 1)).support_nodup
    rw [← Q.dropLast.cons_support_tail hdl_not_nil, List.nodup_cons] at hnd_dl
    rw [← Walk.support_tail_of_not_nil Q.dropLast hdl_not_nil] at hz_tail
    exact hnd_dl.1 hz_tail
  have hzv : z ≠ v := by
    intro rfl
    have hnd := hQ.isPath.support_nodup
    rw [← Q.support_dropLast_concat hQ.not_nil, List.nodup_append] at hnd
    exact hnd.2.2 z hz_dl z (List.mem_singleton.mpr rfl) rfl
  refine ⟨hQ.support_subset_cycleVerts hzQ, fun hzP ↦ ?_⟩
  have hmem : z ∈ {w : V | w ∈ P.support} ∩ {w : V | w ∈ Q.support} := ⟨hzP, hzQ⟩
  rw [hinterV] at hmem
  rcases hmem with rfl | rfl
  · exact hzu rfl
  · exact hzv rfl

private lemma uniquePath_snd_mem_of_median_ne {I : Type*} {T : SimpleGraph I}
    (hT : T.IsTree) {t s₁ s₂ : I} (hm_ne : hT.median t s₁ s₂ ≠ t) :
    (hT.uniquePath t s₁).snd ∈ (hT.uniquePath t s₂).support := by
  classical
  have hm_t1 : hT.median t s₁ s₂ ∈ (hT.uniquePath t s₁).support :=
    hT.median_mem_uniquePath_left t s₁ s₂
  have hm_t2 : hT.median t s₁ s₂ ∈ (hT.uniquePath t s₂).support :=
    hT.median_mem_uniquePath_right t s₁ s₂
  have htake1 : (hT.uniquePath t s₁).takeUntil (hT.median t s₁ s₂) hm_t1 =
      hT.uniquePath t (hT.median t s₁ s₂) :=
    hT.uniquePath_eq_of_isPath ((hT.uniquePath_isPath t s₁).takeUntil hm_t1)
  have htake2 : (hT.uniquePath t s₂).takeUntil (hT.median t s₁ s₂) hm_t2 =
      hT.uniquePath t (hT.median t s₁ s₂) :=
    hT.uniquePath_eq_of_isPath ((hT.uniquePath_isPath t s₂).takeUntil hm_t2)
  have ht'_eq : (hT.uniquePath t s₁).snd = (hT.uniquePath t (hT.median t s₁ s₂)).snd := by
    rw [← htake1]
    exact (Walk.snd_takeUntil hm_ne (hT.uniquePath t s₁) hm_t1).symm
  have ht'_in_tm : (hT.uniquePath t s₁).snd ∈ (hT.uniquePath t (hT.median t s₁ s₂)).support := by
    rw [ht'_eq]
    exact (hT.uniquePath t (hT.median t s₁ s₂)).getVert_mem_support 1
  rw [← htake2] at ht'_in_tm
  exact (hT.uniquePath t s₂).support_takeUntil_subset_support hm_t2 ht'_in_tm

/-- **Cycle Decomposition Lemma**: for any tree decomposition `(T, X)` of
`G`, unoriented simple cycle `C` of `G`, and edge subset `F ⊆ C.edges` with `2 ≤ F.card`, there
exist a bag `t : I` and vertices `u, v ∈ cycleVerts C ∩ X t` such that
`F.card ≤ 3 * loadedCycleDist C F u v`. -/
theorem exists_mem_bag_three_mul_loadedCycleDist {V I : Type*}
    {G : SimpleGraph V} {T : SimpleGraph I} {X : I → Set V} (hTD : G.IsTreeDecomposition T X)
    (C : SimpleCycle G) {F : Finset (Sym2 V)} (hF : F ⊆ C.edges) (hF2 : 2 ≤ F.card) :
    ∃ t : I, ∃ u ∈ cycleVerts C ∩ X t, ∃ v ∈ cycleVerts C ∩ X t,
      F.card ≤ 3 * loadedCycleDist C F u v := by
  classical
  by_contra hcontra
  push Not at hcontra
  have hclaim1 := fun t ht ↦ cycledecomp_claim1 hF hcontra (t := t) ht
  have hex_seed : ∃ (n : ℕ), n < C.length ∧ ∃ (t : I) (u v : V) (P : G.Walk u v),
      IsCycleArc C P ∧ u ∈ X t ∧ v ∈ X t ∧ cycleVerts C ∩ X t ⊆ {w : V | w ∈ P.support} ∧
      3 * ({e : Sym2 V | e ∈ P.edges} ∩ (F : Set (Sym2 V))).ncard < F.card ∧ P.length = n := by
    have hF_ne : F.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨e₀, he₀F⟩ := hF_ne
    have he₀C : e₀ ∈ C.edges := hF he₀F
    induction e₀ using Sym2.ind with
    | _ u₀ v₀ =>
      have hadj₀ : G.Adj u₀ v₀ := C.edges_subset_edgeSet he₀C
      obtain ⟨t₀, hu₀t, hv₀t⟩ := hTD.exists_bag_of_adj hadj₀
      have hnt₀ : (cycleVerts C ∩ X t₀).Nontrivial :=
        ⟨u₀, ⟨fst_mem_cycleVerts_of_mem_edges C he₀C, hu₀t⟩,
          v₀, ⟨snd_mem_cycleVerts_of_mem_edges C he₀C, hv₀t⟩, hadj₀.ne⟩
      obtain ⟨u, v, P, hP_arc, huC, hvC, hP_cov, hP_load⟩ := hclaim1 t₀ hnt₀
      exact ⟨P.length, hP_arc.length_lt, t₀, u, v, P, hP_arc, huC.2, hvC.2, hP_cov, hP_load, rfl⟩
  let L_set : Finset ℕ := (Finset.range C.length).filter (fun n ↦
    ∃ (t : I) (u v : V) (P : G.Walk u v), IsCycleArc C P ∧ u ∈ X t ∧ v ∈ X t ∧
      cycleVerts C ∩ X t ⊆ {w : V | w ∈ P.support} ∧
      3 * ({e : Sym2 V | e ∈ P.edges} ∩ (F : Set (Sym2 V))).ncard < F.card ∧ P.length = n)
  have hL_ne : L_set.Nonempty := by
    obtain ⟨n, hltC, rest⟩ := hex_seed
    exact ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hltC, rest⟩⟩
  let n_max : ℕ := L_set.max' hL_ne
  obtain ⟨_, t₀, u, v, P, hP_arc, hut₀, hvt₀, hcov₀, hP_load, hP_len⟩ :=
    Finset.mem_filter.mp (L_set.max'_mem hL_ne)
  obtain ⟨Q, hQ_arc, _, hdisjPQ, hunionE, hinterV, _, huniq⟩ := hP_arc.exists_compl
  have hsum_load : ({e : Sym2 V | e ∈ P.edges} ∩ (F : Set (Sym2 V))).ncard +
      ({e : Sym2 V | e ∈ Q.edges} ∩ (F : Set (Sym2 V))).ncard = F.card :=
    add_ncard_inter_of_compl_arcs C hF hdisjPQ hunionE
  have hQ_load_ge2 : 2 ≤ ({e : Sym2 V | e ∈ Q.edges} ∩ (F : Set (Sym2 V))).ncard := by omega
  have hQ_len_ge2 : 2 ≤ Q.length := by
    have hle1 : ({e : Sym2 V | e ∈ Q.edges} ∩ (F : Set (Sym2 V))).ncard ≤
        {e : Sym2 V | e ∈ Q.edges}.ncard :=
      Set.ncard_le_ncard Set.inter_subset_left Q.edges.finite_toSet
    have heq : {e : Sym2 V | e ∈ Q.edges} = (Q.edges.toFinset : Set (Sym2 V)) := by
      ext e; simp
    have hcardQ : {e : Sym2 V | e ∈ Q.edges}.ncard = Q.length := by
      rw [heq, Set.ncard_coe_finset, List.toFinset_card_of_nodup hQ_arc.isPath.isTrail.edges_nodup,
        Q.length_edges]
    omega
  let u' : V := Q.snd
  let v' : V := Q.penultimate
  have hu'_adj : G.Adj u u' := Q.adj_snd hQ_arc.not_nil
  have hv'_adj : G.Adj v' v := Q.adj_penultimate hQ_arc.not_nil
  obtain ⟨s₁, hus₁, hu's₁⟩ := hTD.exists_bag_of_adj hu'_adj
  obtain ⟨s₂, hv's₂, hvs₂⟩ := hTD.exists_bag_of_adj hv'_adj
  obtain ⟨Q_sub, hQ_sub_avoid⟩ := compl_subarc_avoid hQ_arc hQ_len_ge2 hinterV
  have hex_d : ∃ d : ℕ, ∃ t : I, u ∈ X t ∧ v ∈ X t ∧
      cycleVerts C ∩ X t ⊆ {w : V | w ∈ P.support} ∧ T.dist s₁ t = d :=
    ⟨T.dist s₁ t₀, t₀, hut₀, hvt₀, hcov₀, rfl⟩
  let d_min : ℕ := Nat.find hex_d
  obtain ⟨t, hut, hvt, hcov_t, hdist_t⟩ := Nat.find_spec hex_d
  have hts₁ : t ≠ s₁ := by
    rintro rfl
    have hu'_mem : u' ∈ cycleVerts C ∧ u' ∉ P.support :=
      hQ_sub_avoid u' Q_sub.start_mem_support
    exact hu'_mem.2 (hcov_t ⟨hu'_mem.1, hu's₁⟩)
  let p_ts₁ : T.Walk t s₁ := hTD.isTree.uniquePath t s₁
  have hp_ts₁_not_nil : ¬ p_ts₁.Nil := fun h ↦ hts₁ h.eq
  let t' : I := p_ts₁.snd
  have hadj_tt' : T.Adj t t' := p_ts₁.adj_snd hp_ts₁_not_nil
  have ht'_mem1 : t' ∈ (hTD.isTree.uniquePath t s₁).support := p_ts₁.getVert_mem_support 1
  have hu_t' : u ∈ X t' := hTD.mem_bag_of_mem_uniquePath hut hus₁ ht'_mem1
  let m : I := hTD.isTree.median t s₁ s₂
  have hm_12 : m ∈ (hTD.isTree.uniquePath s₁ s₂).support :=
    hTD.isTree.median_mem_uniquePath_mid t s₁ s₂
  have hm_ne : m ≠ t := by
    intro hm_eq
    rw [hm_eq] at hm_12
    obtain ⟨z, hzQ, hzm⟩ := exists_mem_bag_of_walk_of_mem_path hTD hm_12 hu's₁ hv's₂ Q_sub
    have hz := hQ_sub_avoid z hzQ
    exact hz.2 (hcov_t ⟨hz.1, hzm⟩)
  have ht'_mem2 : t' ∈ (hTD.isTree.uniquePath t s₂).support :=
    uniquePath_snd_mem_of_median_ne hTD.isTree hm_ne
  have hv_t' : v ∈ X t' := hTD.mem_bag_of_mem_uniquePath hvt hvs₂ ht'_mem2
  have hnt_t' : (cycleVerts C ∩ X t').Nontrivial :=
    ⟨u, ⟨hP_arc.start_mem_cycleVerts, hu_t'⟩, v, ⟨hP_arc.end_mem_cycleVerts, hv_t'⟩, hP_arc.ne⟩
  obtain ⟨u'', v'', P', hP'_arc, hu''_t', hv''_t', hcov_t', hP'_load⟩ := hclaim1 t' hnt_t'
  have hu_P' : u ∈ P'.support := hcov_t' ⟨hP_arc.start_mem_cycleVerts, hu_t'⟩
  have hv_P' : v ∈ P'.support := hcov_t' ⟨hP_arc.end_mem_cycleVerts, hv_t'⟩
  obtain ⟨R, hR_arc, hRe_sub⟩ :=
    exists_isArc_subwalk_edges_subset hP'_arc hu_P' hv_P' hP_arc.ne
  have hR_load : 3 * ({e : Sym2 V | e ∈ R.edges} ∩ (F : Set (Sym2 V))).ncard < F.card := by
    have hsub_inter : {e : Sym2 V | e ∈ R.edges} ∩ (F : Set (Sym2 V)) ⊆
        {e : Sym2 V | e ∈ P'.edges} ∩ (F : Set (Sym2 V)) :=
      Set.inter_subset_inter_left _ (fun e he ↦ hRe_sub e he)
    have hle := Set.ncard_le_ncard hsub_inter (F.finite_toSet.subset Set.inter_subset_right)
    omega
  have hRP_eq : R = P := by
    rcases huniq R hR_arc with rfl | rfl
    · rfl
    · exfalso
      omega
  have hPe_sub : ∀ e ∈ P.edges, e ∈ P'.edges := fun e he ↦ hRe_sub e (hRP_eq ▸ he)
  have hP'_len_le : P'.length ≤ P.length := by
    have hmemL : P'.length ∈ L_set := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hP'_arc.length_lt,
        t', u'', v'', P', hP'_arc, hu''_t'.2, hv''_t'.2, hcov_t', hP'_load, rfl⟩
    have hle := Finset.le_max' L_set P'.length hmemL
    change P'.length ≤ n_max at hle
    omega
  have hP'_supp_sub : ∀ w : V, w ∈ P'.support → w ∈ P.support :=
    support_eq_of_isPath_edges_subset_same_length hP_arc.isPath hP'_arc.isPath hP'_arc.ne
      hPe_sub hP'_len_le
  have hcov_t'_P : cycleVerts C ∩ X t' ⊆ {w : V | w ∈ P.support} := fun w hw ↦
    hP'_supp_sub w (hcov_t' hw)
  have hdist_lt : T.dist s₁ t' < d_min := by
    have hd1 : T.dist t t' = 1 := dist_eq_one_iff_adj.mpr hadj_tt'
    have hadd := hTD.isTree.dist_add_dist_eq_of_mem_uniquePath_support ht'_mem1
    rw [hd1, SimpleGraph.dist_comm (G := T) (u := t) (v := s₁),
      SimpleGraph.dist_comm (G := T) (u := t') (v := s₁)] at hadd
    omega
  have hle_min := Nat.find_min' hex_d ⟨t', hu_t', hv_t', hcov_t'_P, rfl⟩
  omega

/-- **Unloaded Cycle Decomposition Corollary (`\label{cycledecomp}` with `F = C.edges`)**: for
every tree decomposition `(T, X)` of `G` and every simple cycle `C` of `G`, some bag `X t`
contains vertices `u, v ∈ cycleVerts C` with `C.length ≤ 3 * cycleDist C u v`. -/
theorem exists_mem_bag_three_mul_cycleDist {V I : Type*}
    {G : SimpleGraph V} {T : SimpleGraph I} {X : I → Set V} (hTD : G.IsTreeDecomposition T X)
    (C : SimpleCycle G) :
    ∃ t : I, ∃ u ∈ cycleVerts C ∩ X t, ∃ v ∈ cycleVerts C ∩ X t,
      C.length ≤ 3 * cycleDist C u v := by
  have hF2 : 2 ≤ C.edges.card := by
    rw [← SimpleCycle.length_def]
    exact (by omega : 2 ≤ 3).trans C.three_le_length
  obtain ⟨t, u, hu, v, hv, hle⟩ :=
    exists_mem_bag_three_mul_loadedCycleDist hTD C Finset.Subset.rfl hF2
  rw [SimpleCycle.length_def]
  rw [loadedCycleDist_edges_eq_cycleDist] at hle
  exact ⟨t, u, hu, v, hv, hle⟩

end CycleDecomposition

/-! ### 3. Geodesic Loaded Cycle Upper Bound -/

section GlcUpperBound

/-- Upper bound on geodesic loaded cycle load: `glc G ≤ 3 * G.odw` for every
simple graph `G`. -/
theorem glc_le_three_mul_odw {V : Type u} (G : SimpleGraph V) : glc G ≤ 3 * G.odw := by
  cases hd : G.odw with
  | top =>
    rw [show (3 : ℕ∞) * ⊤ = ⊤ by decide]
    exact le_top
  | coe d =>
    rw [glc_le_iff]
    intro C F hCF
    by_cases hF2 : 2 ≤ F.card
    · obtain ⟨I, T, X, hTD, hd_le⟩ := hasOuterDiameterWidthLe_iff.mp (odw_le_iff.mp hd.le)
      obtain ⟨t, u, hu, v, hv, hle⟩ :=
        exists_mem_bag_three_mul_loadedCycleDist hTD C hCF.subset_edges hF2
      have hgeo : (loadedCycleDist C F u v : ℕ∞) ≤ G.edist u v :=
        (isGeodesicLoadedCycle_iff.mp hCF).2 u hu.1 v hv.1
      have hed : G.edist u v ≤ (d : ℕ∞) := (outerDiameter_le_iff.mp hd_le) t u hu.2 v hv.2
      have hdist_le : loadedCycleDist C F u v ≤ d := Nat.cast_le.mp (hgeo.trans hed)
      calc (F.card : ℕ∞)
          ≤ ((3 * d : ℕ) : ℕ∞) := Nat.cast_le.mpr (hle.trans (Nat.mul_le_mul_left 3 hdist_le))
        _ = 3 * (d : ℕ∞) := by norm_cast
    · by_cases hF0 : F.card = 0
      · simp [hF0]
      · have hF1 : F.card = 1 := by omega
        obtain ⟨e, heF⟩ := Finset.card_pos.mp (by omega : 0 < F.card)
        have hG_ne_bot : G ≠ ⊥ := by
          intro hbot
          have heG := C.edges_subset_edgeSet (hCF.subset_edges heF)
          rw [hbot, edgeSet_bot] at heG
          exact heG
        have hd_ne_zero : d ≠ 0 := by
          intro hd0
          apply hG_ne_bot
          rw [← odw_eq_zero_iff, hd, hd0]
          rfl
        have hle1 : F.card ≤ 3 * d := by omega
        calc (F.card : ℕ∞)
            ≤ ((3 * d : ℕ) : ℕ∞) := Nat.cast_le.mpr hle1
          _ = 3 * (d : ℕ∞) := by norm_cast

/-- Every geodesic simple cycle `C` in `G` has length at most `3 * G.odw`. -/
theorem IsGeodesicCycle.length_le_three_mul_odw {V : Type u} {G : SimpleGraph V}
    {C : SimpleCycle G} (hC : IsGeodesicCycle C) : (C.length : ℕ∞) ≤ 3 * G.odw := by
  have hCF : IsGeodesicLoadedCycle G C C.edges := (isGeodesicLoadedCycle_edges_iff C).mpr hC
  rw [SimpleCycle.length_def]
  exact (le_glc_of_isGeodesicLoadedCycle hCF).trans (glc_le_three_mul_odw G)

end GlcUpperBound

/-! ### 4. Concrete `[Nontrivial]` Witnesses on `cycleGraph 4` and `cycleGraph 6` -/

section CycleDecompositionWitnesses

/-- The canonical cycle `SimpleCycle.ofWalk (cycleGraph.cycle n) cycleGraph.isCycle_cycle` of
`cycleGraph (n + 3)` is geodesic in `cycleGraph (n + 3)`. -/
theorem isGeodesicCycle_cycleGraph_cycle (n : ℕ) :
    IsGeodesicCycle (SimpleCycle.ofWalk (cycleGraph.cycle n) cycleGraph.isCycle_cycle) := by
  let C : SimpleCycle (cycleGraph (n + 3)) :=
    SimpleCycle.ofWalk (cycleGraph.cycle n) cycleGraph.isCycle_cycle
  have hadj_mem : ∀ x y : Fin (n + 3), (cycleGraph (n + 3)).Adj x y → s(x, y) ∈ C.edges := by
    have h1val : (1 : Fin (n + 3)).val = 1 := by
      rw [Fin.val_one']
      exact Nat.mod_eq_of_lt (by omega)
    have hsucc : ∀ x : Fin (n + 3), s(x, x + 1) ∈ (cycleGraph.cycle n).edges := by
      intro x
      by_cases hx : x.val = n + 2
      · have hx_last : x = Fin.last (n + 2) := Fin.ext hx
        have hx1 : x + 1 = 0 := by
          apply Fin.ext
          rw [Fin.val_add, hx, h1val, Fin.val_zero]
          have hmod : (n + 2 + 1) % (n + 3) = 0 := by
            rw [show n + 2 + 1 = n + 3 by omega, Nat.mod_self]
          exact hmod
        rw [hx_last]
        rw [show Fin.last (n + 2) + 1 = 0 from hx_last ▸ hx1, Sym2.eq_swap]
        have he := Walk.toSubgraph_adj_getVert (cycleGraph.cycle n) (i := 0)
          (by rw [cycleGraph.length_cycle]; omega)
        rw [Walk.adj_toSubgraph_iff_mem_edges, cycleGraph.getVert_cycle (by omega),
          cycleGraph.getVert_cycle (by omega)] at he
        simpa [Fin.last] using he
      · have hx_lt : x.val < n + 2 := by omega
        let m : ℕ := n + 2 - x.val
        have hm_lt : m < (cycleGraph.cycle n).length := by
          rw [cycleGraph.length_cycle]; omega
        have he := Walk.toSubgraph_adj_getVert (cycleGraph.cycle n) (i := m) hm_lt
        rw [Walk.adj_toSubgraph_iff_mem_edges] at he
        have hm1 : (cycleGraph.cycle n).getVert m = x + 1 := by
          rw [cycleGraph.getVert_cycle (by omega)]
          apply Fin.ext
          rw [Fin.val_add, h1val]
          dsimp only
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          dsimp [m]; omega
        have hm2 : (cycleGraph.cycle n).getVert (m + 1) = x := by
          rw [cycleGraph.getVert_cycle (by omega)]
          apply Fin.ext
          dsimp only
          rw [Nat.mod_eq_of_lt (by omega)]
          dsimp [m]; omega
        rw [hm1, hm2, Sym2.eq_swap] at he
        exact he
    intro x y hadj
    rw [SimpleCycle.mem_edges_ofWalk_iff]
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | rfl
    · exact hsucc x
    · rw [Sym2.eq_swap]; exact hsucc y
  rw [isGeodesicCycle_iff]
  intro u hu v hv
  apply le_antisymm (dist_le_cycleDist hu hv)
  obtain ⟨p, hp_path, hp_len⟩ :=
    (connected_cycleGraph_add_one (n := n + 2)).exists_path_of_dist u v
  rcases eq_or_ne u v with rfl | huv
  · simp
  · have hp_arc : IsCycleArc C p := isCycleArc_iff.mpr ⟨hp_path, huv, fun e he ↦ by
      induction e using Sym2.ind with
      | _ x y => exact hadj_mem x y (p.edges_subset_edgeSet he)⟩
    exact (cycleDist_le_length_of_isCycleArc hp_arc).trans hp_len.le

private lemma edist_le_two_of_induce_step {V : Type*} {G : SimpleGraph V} {s : Set V}
    {u v : s} (h : u.1 = v.1 ∨ G.Adj u.1 v.1 ∨ ∃ w ∈ s, G.Adj u.1 w ∧ G.Adj w v.1) :
    (G.induce s).edist u v ≤ 2 := by
  rcases h with heq | hadj | ⟨w, hw, h1, h2⟩
  · rw [Subtype.ext heq]; simp
  · have hadj' : (G.induce s).Adj u v := hadj
    exact (edist_eq_one_iff_adj.mpr hadj').le.trans one_le_two
  · have hadj1 : (G.induce s).Adj u ⟨w, hw⟩ := h1
    have hadj2 : (G.induce s).Adj ⟨w, hw⟩ v := h2
    exact edist_le (Walk.cons hadj1 (Walk.cons hadj2 .nil))

/-- Exact inner diameter-width of `cycleGraph 4`: `(cycleGraph 4).idw = 2`. -/
theorem idw_cycleGraph_four : (cycleGraph 4).idw = 2 := by
  apply le_antisymm _ (odw_cycleGraph_four ▸ (cycleGraph 4).odw_le_idw)
  rw [idw_le_iff]
  let bags : Fin 2 → Finset (Fin 4)
    | 0 => {0, 1, 2}
    | 1 => {2, 3, 0}
  let X : Fin 2 → Set (Fin 4) := fun i ↦ (bags i : Set (Fin 4))
  have hcov : ∀ v : Fin 4, ∃ t : Fin 2, v ∈ bags t := by decide
  have hedges : ∀ u v : Fin 4, (cycleGraph 4).Adj u v → ∃ t : Fin 2, u ∈ bags t ∧ v ∈ bags t := by
    decide
  have htwo : ∀ (t : Fin 2) (u v : Fin 4), u ∈ bags t → v ∈ bags t →
      u = v ∨ (cycleGraph 4).Adj u v ∨
        ∃ w ∈ bags t, (cycleGraph 4).Adj u w ∧ (cycleGraph 4).Adj w v := by
    decide
  have hTD : (cycleGraph 4).IsTreeDecomposition (starGraph (0 : Fin 2)) X := by
    refine isTreeDecomposition_iff.mpr ⟨isTree_starGraph 0, ?_, ?_, ?_⟩
    · ext v; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, X, Finset.mem_coe]
      exact hcov v
    · intro u v hadj; exact hedges u v hadj
    · intro v ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
      rcases eq_or_ne t₁ t₂ with rfl | hne
      · exact .refl _
      · exact ⟨Walk.cons (v := (⟨t₂, ht₂⟩ : {t : Fin 2 | v ∈ X t}))
          (show ((starGraph (0 : Fin 2)).induce {t | v ∈ X t}).Adj ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ from by
            fin_cases t₁ <;> fin_cases t₂ <;> simp_all) .nil⟩
  refine HasInnerDiameterWidthLe.of_any_universe hTD ?_
  rw [innerDiameter_le_iff]; intro t; rw [ediam_le_iff]; intro ⟨u, hu⟩ ⟨v, hv⟩
  exact edist_le_two_of_induce_step (htwo t u v hu hv)

/-- Exact geodesic loaded cycle number of `cycleGraph 4`: `glc (cycleGraph 4) = 4`. -/
theorem glc_cycleGraph_four : glc (cycleGraph 4) = 4 := by
  apply le_antisymm
  · rw [glc_le_iff]
    intro C F hCF
    have hcard : F.card ≤ C.length := by
      rw [SimpleCycle.length_def]
      exact Finset.card_le_card hCF.subset_edges
    have hlen : C.length ≤ 4 := C.length_le_card
    exact Nat.cast_le.mpr (hcard.trans hlen)
  · let C₄ : SimpleCycle (cycleGraph 4) :=
      SimpleCycle.ofWalk (cycleGraph.cycle 1) cycleGraph.isCycle_cycle
    have hgeo : IsGeodesicCycle C₄ := isGeodesicCycle_cycleGraph_cycle 1
    have hCF : IsGeodesicLoadedCycle (cycleGraph 4) C₄ C₄.edges :=
      (isGeodesicLoadedCycle_edges_iff C₄).mpr hgeo
    have hle := le_glc_of_isGeodesicLoadedCycle hCF
    have hlen : C₄.edges.card = 4 := by
      rw [← SimpleCycle.length_def]
      dsimp only [C₄]
      rw [SimpleCycle.length_ofWalk, cycleGraph.length_cycle]
    rwa [hlen] at hle

/-- Concrete `[Nontrivial]` witness on `cycleGraph 4` demonstrating `HasOuterDiameterWidthLe 2 →
HasInnerDiameterWidthLe 4`, `odw = idw = 2 ≤ 2 * odw`, and strict inequality
`glc = 4 < 6 = 3 * odw`. -/
theorem cycleGraph_four_odw_idw_glc :
    (cycleGraph 4).HasOuterDiameterWidthLe 2 ∧ (cycleGraph 4).HasInnerDiameterWidthLe 4 ∧
      (cycleGraph 4).odw ≤ (cycleGraph 4).idw ∧ (cycleGraph 4).idw ≤ 2 * (cycleGraph 4).odw ∧
      glc (cycleGraph 4) ≤ 3 * (cycleGraph 4).odw ∧
      glc (cycleGraph 4) = 4 ∧ 3 * (cycleGraph 4).odw = 6 := by
  have hodw2 : (cycleGraph 4).HasOuterDiameterWidthLe 2 :=
    odw_le_iff.mp odw_cycleGraph_four.le
  have hidw4 : (cycleGraph 4).HasInnerDiameterWidthLe 4 :=
    hasInnerDiameterWidthLe_two_mul_of_hasOuterDiameterWidthLe hodw2
  refine ⟨hodw2, hidw4, (odw_le_idw_and_idw_le_two_mul_odw (cycleGraph 4)).1,
    (odw_le_idw_and_idw_le_two_mul_odw (cycleGraph 4)).2, glc_le_three_mul_odw (cycleGraph 4),
    glc_cycleGraph_four, ?_⟩
  rw [odw_cycleGraph_four]
  decide

/-- Exact geodesic loaded cycle number of `cycleGraph 6`: `glc (cycleGraph 6) = 6`, matching the
upper bound `3 * (cycleGraph 6).odw = 6`. -/
theorem glc_cycleGraph_six : glc (cycleGraph 6) = 6 := by
  apply le_antisymm
  · calc glc (cycleGraph 6) ≤ 3 * (cycleGraph 6).odw := glc_le_three_mul_odw (cycleGraph 6)
      _ = 6 := by rw [odw_cycleGraph_six]; decide
  · let C₆ : SimpleCycle (cycleGraph 6) :=
      SimpleCycle.ofWalk (cycleGraph.cycle 3) cycleGraph.isCycle_cycle
    have hgeo : IsGeodesicCycle C₆ := isGeodesicCycle_cycleGraph_cycle 3
    have hCF : IsGeodesicLoadedCycle (cycleGraph 6) C₆ C₆.edges :=
      (isGeodesicLoadedCycle_edges_iff C₆).mpr hgeo
    have hle := le_glc_of_isGeodesicLoadedCycle hCF
    have hlen : C₆.edges.card = 6 := by
      rw [← SimpleCycle.length_def]
      dsimp only [C₆]
      rw [SimpleCycle.length_ofWalk, cycleGraph.length_cycle]
    rwa [hlen] at hle

/-- Concrete `[Nontrivial]` witness on `cycleGraph 6` demonstrating `HasOuterDiameterWidthLe 2 →
HasInnerDiameterWidthLe 4`, strict separation `2 = odw < idw = 3 < 4 = 2 * odw`, and sharp equality
`glc = 6 = 3 * odw`. -/
theorem cycleGraph_six_odw_idw_glc :
    (cycleGraph 6).HasOuterDiameterWidthLe 2 ∧ (cycleGraph 6).HasInnerDiameterWidthLe 4 ∧
      (cycleGraph 6).odw = 2 ∧ (cycleGraph 6).idw = 3 ∧ 2 * (cycleGraph 6).odw = 4 ∧
      glc (cycleGraph 6) = 6 ∧ 3 * (cycleGraph 6).odw = 6 := by
  have hodw2 : (cycleGraph 6).HasOuterDiameterWidthLe 2 :=
    odw_le_iff.mp odw_cycleGraph_six.le
  have hidw4 : (cycleGraph 6).HasInnerDiameterWidthLe 4 :=
    hasInnerDiameterWidthLe_two_mul_of_hasOuterDiameterWidthLe hodw2
  refine ⟨hodw2, hidw4, odw_cycleGraph_six, idw_cycleGraph_six, ?_, glc_cycleGraph_six, ?_⟩
  · rw [odw_cycleGraph_six]; decide
  · rw [odw_cycleGraph_six]; decide

end CycleDecompositionWitnesses

end Papers.arxiv_2306_13282
