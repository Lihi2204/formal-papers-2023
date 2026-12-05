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

public import Papers.arxiv_2306_13282.Basic
public import Papers.arxiv_2306_13282.BFSTreeDecomposition
public import Papers.arxiv_2306_13282.CycleDecomposition

import TauCeti.Combinatorics.SimpleGraph.Paths

/-!
# Main Theorem: Outer Diameter-Width and Geodesic Loaded Cycles

This module formalizes `\label{mainthm3}` and the full `\label{mainthm}` sandwich inequality
($\mathrm{odw}(G) - 1 \le \mathrm{glc}(G) \le 3\,\mathrm{odw}(G)$) from Eli Berger and Paul
Seymour's *Bounded diameter tree-decompositions* (`arXiv:2306.13282`), together with concrete
`[Nontrivial]` witnesses:

1. **Core `\label{mainthm3}` construction (`main.tex:416–503`)**:
   - `Papers.arxiv_2306_13282.exists_isGeodesicLoadedCycle_of_le_odw_of_connected`: for any
     connected graph `H` and `2 ≤ d` with `(d : ℕ∞) ≤ H.odw`, setting $k = \lfloor d / 2 \rfloor
     \ge 1$ and using the refined BFS tree decomposition `(bfsTree H r, bfsBag H r)` from
     `BFSTreeDecomposition.lean`, constructs a simple cycle `C`, edge-disjoint geodesic paths
     `P : H.Walk u p` and `Q : H.Walk v q` of length `k` along `C`, and `F = E(P) ∪ E(Q)` with
     `F.card = 2 * k` such that `(C, F)` is a geodesic loaded cycle.
   - `Papers.arxiv_2306_13282.exists_isGeodesicLoadedCycle_of_le_odw`,
     `Papers.arxiv_2306_13282.two_mul_div_two_le_glc_of_le_odw`,
     `Papers.arxiv_2306_13282.glc_eq_top_of_odw_eq_top`,
     `Papers.arxiv_2306_13282.two_mul_odw_toNat_div_two_le_glc`, and
     `Papers.arxiv_2306_13282.exists_isGeodesicLoadedCycle_odw_div_two`: full `mainthm3` over
     arbitrary (possibly disconnected or infinite-`odw`) graphs.
2. **Main theorem `\label{mainthm}` (`main.tex:201–203`)**:
   - `Papers.arxiv_2306_13282.odw_le_glc_add_one` and
     `Papers.arxiv_2306_13282.odw_sub_one_le_glc`: lower bound
     $\mathrm{odw}(G) \le \mathrm{glc}(G) + 1$ and
     $\mathrm{odw}(G) - 1 \le \mathrm{glc}(G)$ in `ℕ∞`.
   - `Papers.arxiv_2306_13282.odw_le_glc_add_one_and_glc_le_three_mul_odw`,
     `Papers.arxiv_2306_13282.odw_sub_one_le_glc_and_glc_le_three_mul_odw`, and
     `Papers.arxiv_2306_13282.odw_ne_top_iff_glc_ne_top`: full `\label{mainthm}` combining
     `\label{mainthm3}` and `\label{mainthm1}` (`Papers.arxiv_2306_13282.glc_le_three_mul_odw`),
     plus the finiteness equivalence $\mathrm{odw}(G) \ne \top \leftrightarrow \mathrm{glc}(G) \ne
     \top$.
3. **Concrete `[Nontrivial]` witnesses**:
   - Tight equality witness `Papers.arxiv_2306_13282.mainthm_tight_pathGraph_three` on
     `pathGraph 3`, positive separation witness
     `Papers.arxiv_2306_13282.mainthm_witness_cycleGraph_four` on `cycleGraph 4`, and negative
     acyclic witness `Papers.arxiv_2306_13282.mainthm_witness_bot_fin_three` on `⊥ : Fin 3`.

## Main declarations

- `Papers.arxiv_2306_13282.exists_isGeodesicLoadedCycle_of_le_odw_of_connected`,
  `Papers.arxiv_2306_13282.exists_isGeodesicLoadedCycle_of_le_odw`,
  `Papers.arxiv_2306_13282.two_mul_div_two_le_glc_of_le_odw`,
  `Papers.arxiv_2306_13282.glc_eq_top_of_odw_eq_top`,
  `Papers.arxiv_2306_13282.two_mul_odw_toNat_div_two_le_glc`,
  `Papers.arxiv_2306_13282.exists_isGeodesicLoadedCycle_odw_div_two`
- `Papers.arxiv_2306_13282.odw_le_glc_add_one`, `Papers.arxiv_2306_13282.odw_sub_one_le_glc`,
  `Papers.arxiv_2306_13282.odw_le_glc_add_one_and_glc_le_three_mul_odw`,
  `Papers.arxiv_2306_13282.odw_sub_one_le_glc_and_glc_le_three_mul_odw`,
  `Papers.arxiv_2306_13282.odw_ne_top_iff_glc_ne_top`
- `Papers.arxiv_2306_13282.mainthm_tight_pathGraph_three`,
  `Papers.arxiv_2306_13282.mainthm_witness_cycleGraph_four`,
  `Papers.arxiv_2306_13282.mainthm_witness_bot_fin_three`

## Source correspondence

- `main.tex` (Section 4, lines 416–503):
  `Papers.arxiv_2306_13282.exists_isGeodesicLoadedCycle_of_le_odw_of_connected`,
  `Papers.arxiv_2306_13282.exists_isGeodesicLoadedCycle_of_le_odw`,
  `Papers.arxiv_2306_13282.two_mul_div_two_le_glc_of_le_odw`,
  `Papers.arxiv_2306_13282.glc_eq_top_of_odw_eq_top`,
  `Papers.arxiv_2306_13282.two_mul_odw_toNat_div_two_le_glc`,
  `Papers.arxiv_2306_13282.exists_isGeodesicLoadedCycle_odw_div_two`.
- `main.tex` (Section 1, lines 201–203):
  `Papers.arxiv_2306_13282.odw_le_glc_add_one`, `Papers.arxiv_2306_13282.odw_sub_one_le_glc`,
  `Papers.arxiv_2306_13282.odw_le_glc_add_one_and_glc_le_three_mul_odw`,
  `Papers.arxiv_2306_13282.odw_sub_one_le_glc_and_glc_le_three_mul_odw`,
  `Papers.arxiv_2306_13282.odw_ne_top_iff_glc_ne_top`.

## Formalization notes

- In `main.tex` (lines 456–498, proof of `\label{mainthm3}`),
  Claim (2) only establishes `d_G(u, v) ≥ d - 1` for `u, v` in a single BFS class `A ∈ ℳ`. When
  `d = 2 * k` is even and `k ≥ 2`, `d - 1 = 2 * k - 1`, whereas line 496 asserts
  `d_G(u, v) ≥ 2 * k` (which fails for the resulting cycle if `d_G(u, v) = 2 * k - 1` and
  vertices at distance `1` from `u, v` along `P, Q` are adjacent). We close this gap cleanly by
  using the refined bags `bfsBag` (`A ∪ {u ∈ parent A | ∃ w ∈ A, H.Adj u w}`) and handling
  cross-level pairs `u₀ ∈ parent A₀`, `v₀ ∈ A₀` with `d_H(u₀, v₀) ≥ 2 * k` directly via a
  connecting path `R` whose interior lies strictly in `{w | i ≤ d_H(r, w)}`.
- In `main.tex` lines 418–420, the constructive clause ("there is a cycle `C` ... and two
  edge-disjoint paths `P, Q` ... of length `⌊odw(G) / 2⌋`") requires `G.odw ≠ ⊤` so that
  `⌊odw(G) / 2⌋` is finite (when `G.odw = ⊤`, `glc G = ⊤` still holds and arbitrarily long
  geodesic loaded cycles exist for all finite `d`), and when `¬ G.IsAcyclic` and `G.odw ≤ 1`,
  `⌊odw(G) / 2⌋ = 0` so `P, Q` are length-`0` (single-vertex) geodesic walks on `C` rather than
  non-nil `IsCycleArc C` paths (`IsCycleArc C` requires distinct endpoints).
-/

public section

universe u

namespace Papers.arxiv_2306_13282

open SimpleGraph

/-! ### 1. Core `\label{mainthm3}` Geodesic Loaded Cycle Construction -/

section MainTheoremThreeCore

private lemma ncard_edges_inter_le {V : Type*} {G : SimpleGraph V} {a b c d e₀ f₀ : V}
    {T : G.Walk a b} {A : G.Walk c d} {B : G.Walk e₀ f₀} {F : Finset (Sym2 V)}
    (hsub : ∀ e ∈ T.edges, e ∈ F → e ∈ A.edges ∨ e ∈ B.edges) :
    ({e : Sym2 V | e ∈ T.edges} ∩ (F : Set (Sym2 V))).ncard ≤ A.length + B.length := by
  classical
  have hset : {e : Sym2 V | e ∈ T.edges} ∩ (F : Set (Sym2 V)) ⊆
      ({e : Sym2 V | e ∈ A.edges} : Set (Sym2 V)) ∪ {e : Sym2 V | e ∈ B.edges} := by
    rintro e ⟨heT, heF⟩
    exact hsub e heT (Finset.mem_coe.mp heF)
  have hA_eq : ({e : Sym2 V | e ∈ A.edges} : Set (Sym2 V)) = (A.edges.toFinset : Set (Sym2 V)) := by
    ext e; simp
  have hB_eq : ({e : Sym2 V | e ∈ B.edges} : Set (Sym2 V)) = (B.edges.toFinset : Set (Sym2 V)) := by
    ext e; simp
  have hfin : (({e : Sym2 V | e ∈ A.edges} : Set (Sym2 V)) ∪
      {e : Sym2 V | e ∈ B.edges}).Finite := by
    rw [hA_eq, hB_eq]
    exact A.edges.toFinset.finite_toSet.union B.edges.toFinset.finite_toSet
  have hle1 : ({e : Sym2 V | e ∈ T.edges} ∩ (F : Set (Sym2 V))).ncard ≤
      ({e : Sym2 V | e ∈ A.edges} ∪ {e : Sym2 V | e ∈ B.edges}).ncard :=
    Set.ncard_le_ncard hset hfin
  have hle2 : ({e : Sym2 V | e ∈ A.edges} ∪ {e : Sym2 V | e ∈ B.edges}).ncard ≤
      {e : Sym2 V | e ∈ A.edges}.ncard + {e : Sym2 V | e ∈ B.edges}.ncard :=
    Set.ncard_union_le _ _
  have hA_le : {e : Sym2 V | e ∈ A.edges}.ncard ≤ A.length := by
    rw [hA_eq, Set.ncard_coe_finset, ← A.length_edges]
    exact List.toFinset_card_le _
  have hB_le : {e : Sym2 V | e ∈ B.edges}.ncard ≤ B.length := by
    rw [hB_eq, Set.ncard_coe_finset, ← B.length_edges]
    exact List.toFinset_card_le _
  omega

private lemma isArc_of_subwalk_edges {V : Type*} {G : SimpleGraph V} {w₀ a b : V}
    {W : G.Walk w₀ w₀} (hW : W.IsCycle) {T : G.Walk a b} (hT : T.IsPath) (hab : a ≠ b)
    (hTW : ∀ e ∈ T.edges, e ∈ W.edges) :
    IsCycleArc (SimpleCycle.ofWalk W hW) T :=
  isCycleArc_iff.mpr ⟨hT, hab, fun e he ↦ (SimpleCycle.mem_edges_ofWalk_iff W hW e).mpr (hTW e he)⟩

private lemma disjoint_edges_of_inter_eq {V : Type*} {G : SimpleGraph V}
    {a b c d : V} {A : G.Walk a b} {B : G.Walk c d} {x : V}
    (hinter : ∀ z ∈ A.support, z ∈ B.support → z = x) :
    List.Disjoint A.edges B.edges := by
  intro e heA heB
  induction e using Sym2.ind with
  | _ u v =>
    exact G.ne_of_adj (A.adj_of_mem_edges heA)
      ((hinter u (A.fst_mem_support_of_mem_edges heA)
        (B.fst_mem_support_of_mem_edges heB)).trans
        (hinter v (A.snd_mem_support_of_mem_edges heA)
          (B.snd_mem_support_of_mem_edges heB)).symm)

private lemma loadedCycleDist_le_of_path {V : Type*} {G : SimpleGraph V} {w₀ a b : V}
    {W : G.Walk w₀ w₀} (hW : W.IsCycle) (C : SimpleCycle G) (hC : C = SimpleCycle.ofWalk W hW)
    {F : Finset (Sym2 V)} {T : G.Walk a b} (hT : T.IsPath) (hab : a ≠ b)
    (hTW : ∀ e ∈ T.edges, e ∈ W.edges) {c d e₀ f₀ : V} {A : G.Walk c d} {B : G.Walk e₀ f₀}
    (hsub : ∀ e ∈ T.edges, e ∈ F → e ∈ A.edges ∨ e ∈ B.edges) :
    loadedCycleDist C F a b ≤ A.length + B.length := by
  subst hC
  exact (loadedCycleDist_le_ncard_of_isCycleArc F (isArc_of_subwalk_edges hW hT hab hTW)).trans
    (ncard_edges_inter_le hsub)

private lemma dist_triangle_right_comm {U : Type u} {H : SimpleGraph U}
    (hconn : H.Connected) (a b c : U) : H.dist a c ≤ H.dist a b + H.dist c b :=
  hconn.dist_triangle.trans_eq (congrArg (H.dist a b + ·) H.dist_comm)

private lemma bridge_take_dist {U : Type u} {H : SimpleGraph U} {r a₀ : U} {k len₀ : ℕ}
    {Z' : H.Walk a₀ r} (hZ'_geo : Z'.IsGeodesic) (hZ'_len : Z'.length = len₀)
    (hk_le : k ≤ len₀) :
    ∀ z ∈ (Z'.take k).support,
      H.dist a₀ z + H.dist r z = len₀ ∧
        H.dist a₀ z + H.dist z (Z'.getVert k) = k ∧ H.dist a₀ z ≤ k := by
  classical
  intro z hz
  have hsub : (Z'.take k).IsSubwalk Z' := Z'.isSubwalk_take k
  have hgeo : (Z'.take k).IsGeodesic := hZ'_geo.subwalk hsub
  have hlen : (Z'.take k).length = k := by rw [Walk.take_length, hZ'_len]; exact min_eq_left hk_le
  have hz' : z ∈ Z'.support := hsub.support_subset hz
  have h1 : H.dist a₀ z + H.dist r z = len₀ := by
    rw [H.dist_comm (u := r) (v := z), ← hZ'_geo.subwalk (Z'.isSubwalk_takeUntil hz'),
      ← hZ'_geo.subwalk (Z'.isSubwalk_dropUntil hz'), ← Walk.length_append,
      Z'.take_spec hz', hZ'_len]
  have h2 : H.dist a₀ z + H.dist z (Z'.getVert k) = k := by
    rw [← hgeo.subwalk ((Z'.take k).isSubwalk_takeUntil hz),
      ← hgeo.subwalk ((Z'.take k).isSubwalk_dropUntil hz), ← Walk.length_append,
      (Z'.take k).take_spec hz, hlen]
  exact ⟨h1, h2, by omega⟩

private lemma bridge_S_dist {U : Type u} [DecidableEq U] {H : SimpleGraph U} {r u₀ v₀ : U}
    (k : ℕ) {i₁ i₂ : ℕ} (hi₁₂ : i₁ ≤ i₂) (hi₂₁ : i₂ ≤ i₁ + 1) {P' : H.Walk u₀ r} {Q' : H.Walk v₀ r}
    (hP'_geo : P'.IsGeodesic) (hP'_len : P'.length = i₁)
    (hQ'_geo : Q'.IsGeodesic) (hQ'_len : Q'.length = i₂) :
    ∀ z ∈ ((P'.drop k).append (Q'.drop k).reverse).bypass.support,
      H.dist r z ≤ i₂ - k ∧ (z ≠ Q'.getVert k → H.dist r z ≤ i₁ - k) := by
  classical
  let S₀ : H.Walk (P'.getVert k) (Q'.getVert k) := (P'.drop k).append (Q'.drop k).reverse
  have hS_supp : ∀ z ∈ S₀.bypass.support,
      z ∈ (P'.drop k).support ∨ z ∈ (Q'.drop k).support := by
    intro z hz
    have hz0 := S₀.support_bypass_subset_support hz
    rwa [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hz0
  have hPdrop_dist : ∀ z ∈ (P'.drop k).support, H.dist r z ≤ i₁ - k := by
    intro z hz
    have hgeoPdrop : (P'.drop k).IsGeodesic := hP'_geo.subwalk (P'.isSubwalk_drop k)
    have hgeo_tail : ((P'.drop k).dropUntil z hz).IsGeodesic :=
      hgeoPdrop.subwalk ((P'.drop k).isSubwalk_dropUntil hz)
    rw [H.dist_comm, ← hgeo_tail]
    have hle := Walk.length_dropUntil_le_length (P'.drop k) hz
    rwa [Walk.drop_length, hP'_len] at hle
  have hQdrop_dist : ∀ z ∈ (Q'.drop k).support,
      H.dist r z ≤ i₂ - k ∧ (z ≠ Q'.getVert k → H.dist r z ≤ i₁ - k) := by
    intro z hz
    have hgeoQdrop : (Q'.drop k).IsGeodesic := hQ'_geo.subwalk (Q'.isSubwalk_drop k)
    have hgeo_tail : ((Q'.drop k).dropUntil z hz).IsGeodesic :=
      hgeoQdrop.subwalk ((Q'.drop k).isSubwalk_dropUntil hz)
    have hsplit : (Q'.drop k).length =
        ((Q'.drop k).takeUntil z hz).length + ((Q'.drop k).dropUntil z hz).length := by
      rw [← Walk.length_append, (Q'.drop k).take_spec hz]
    have hq_len : (Q'.drop k).length = i₂ - k := by rw [Walk.drop_length, hQ'_len]
    have hrz : H.dist r z = ((Q'.drop k).dropUntil z hz).length := by rw [H.dist_comm, ← hgeo_tail]
    refine ⟨by omega, fun hzq ↦ ?_⟩
    have hpos : 0 < ((Q'.drop k).takeUntil z hz).length := by
      rw [← Walk.not_nil_iff_lt_length]
      intro hnil
      exact hzq hnil.eq.symm
    omega
  intro z hz
  rcases hS_supp z hz with hzP | hzQ
  · have h1 := hPdrop_dist z hzP
    exact ⟨by omega, fun _ ↦ h1⟩
  · exact hQdrop_dist z hzQ

private lemma bridge_intersections {U : Type u} {H : SimpleGraph U}
    (hconn : H.Connected) {r u₀ v₀ p q : U} {k i₁ i₂ : ℕ} (hk : 1 ≤ k) (hk_le : k ≤ i₁)
    (hi₁₂ : i₁ ≤ i₂) (hdist : 2 * k ≤ H.dist u₀ v₀)
    {P : H.Walk u₀ p} {Q : H.Walk v₀ q} {R : H.Walk u₀ v₀} {S : H.Walk p q}
    (hP_geo : P.IsGeodesic) (hP_len : P.length = k) (hQ_geo : Q.IsGeodesic) (hQ_len : Q.length = k)
    (hR_layer : ∀ z ∈ R.support, z ≠ u₀ → i₂ ≤ H.dist r z)
    (hP_dist : ∀ z ∈ P.support, H.dist u₀ z + H.dist r z = i₁ ∧ H.dist u₀ z + H.dist z p = k ∧
      H.dist u₀ z ≤ k)
    (hQ_dist : ∀ z ∈ Q.support, H.dist v₀ z + H.dist r z = i₂ ∧ H.dist v₀ z + H.dist z q = k ∧
      H.dist v₀ z ≤ k)
    (hS_dist : ∀ z ∈ S.support, H.dist r z ≤ i₂ - k ∧ (z ≠ q → H.dist r z ≤ i₁ - k)) :
    (∀ z ∈ P.support, z ∈ Q.support → z = p ∧ z = q) ∧
      (∀ z ∈ P.support, z ∈ S.support → z = p) ∧
      (∀ z ∈ S.support, z ∈ Q.support → z = q) ∧
      (∀ z ∈ R.support, z ∈ P.support → z = u₀) ∧
      (∀ z ∈ R.support, z ∈ Q.support → z = v₀) ∧
      (∀ z ∈ R.support, z ∈ S.support → False) := by
  have hPQ : ∀ z ∈ P.support, z ∈ Q.support → z = p ∧ z = q := by
    intro z hzP hzQ
    obtain ⟨_, hzp, hzu⟩ := hP_dist z hzP
    obtain ⟨_, hzq, hzv⟩ := hQ_dist z hzQ
    have htri := dist_triangle_right_comm hconn u₀ z v₀
    have hz_eq_p : H.dist z p = 0 := by omega
    have hz_eq_q : H.dist z q = 0 := by omega
    exact ⟨hconn.dist_eq_zero_iff.mp hz_eq_p, hconn.dist_eq_zero_iff.mp hz_eq_q⟩
  have hPS : ∀ z ∈ P.support, z ∈ S.support → z = p := by
    intro z hzP hzS
    by_cases hzq : z = q
    · exact (hPQ z hzP (hzq ▸ Q.end_mem_support)).1
    · have h1 := (hS_dist z hzS).2 hzq
      obtain ⟨hPz1, hPz2, _⟩ := hP_dist z hzP
      exact hconn.dist_eq_zero_iff.mp (by omega : H.dist z p = 0)
  have hSQ : ∀ z ∈ S.support, z ∈ Q.support → z = q := by
    intro z hzS hzQ
    have h1 := (hS_dist z hzS).1
    obtain ⟨hQz1, hQz2, _⟩ := hQ_dist z hzQ
    exact hconn.dist_eq_zero_iff.mp (by omega : H.dist z q = 0)
  have hRP : ∀ z ∈ R.support, z ∈ P.support → z = u₀ := by
    intro z hzR hzP
    by_contra hzu
    have hi2_le := hR_layer z hzR hzu
    obtain ⟨hPz1, _, _⟩ := hP_dist z hzP
    exact hzu (hconn.dist_eq_zero_iff.mp (by omega : H.dist u₀ z = 0)).symm
  have hRQ : ∀ z ∈ R.support, z ∈ Q.support → z = v₀ := by
    intro z hzR hzQ
    have hzu : z ≠ u₀ := by
      intro h
      rw [h] at hzQ
      obtain ⟨_, _, hle⟩ := hQ_dist u₀ hzQ
      rw [H.dist_comm] at hle
      omega
    have hi2_le := hR_layer z hzR hzu
    obtain ⟨hQz1, _, _⟩ := hQ_dist z hzQ
    exact (hconn.dist_eq_zero_iff.mp (by omega : H.dist v₀ z = 0)).symm
  have hRS : ∀ z ∈ R.support, z ∈ S.support → False := by
    intro z hzR hzS
    have hzu : z ≠ u₀ := by
      intro h
      rw [h] at hzS
      have hup : u₀ = p := hPS u₀ P.start_mem_support hzS
      have hdist_up : H.dist u₀ p = k := by rw [← hP_geo, hP_len]
      rw [hup, H.dist_self] at hdist_up
      omega
    have hi2_le := hR_layer z hzR hzu
    have h1 := (hS_dist z hzS).1
    omega
  exact ⟨hPQ, hPS, hSQ, hRP, hRQ, hRS⟩

private lemma bridge_same_zero {U : Type u} {H : SimpleGraph U} {w₀ u₀ p v₀ q : U}
    {W : H.Walk w₀ w₀} (hW_cyc : W.IsCycle) {F : Finset (Sym2 U)}
    {P : H.Walk u₀ p} {Q : H.Walk v₀ q} (hF_mem : ∀ e : Sym2 U, e ∈ F ↔ e ∈ P.edges ∨ e ∈ Q.edges)
    {c d : U} {Z : H.Walk c d} (hZ : Z.IsPath) (hZW : ∀ e ∈ Z.edges, e ∈ W.edges)
    (hZP : List.Disjoint Z.edges P.edges) (hZQ : List.Disjoint Z.edges Q.edges)
    {x y : U} (hxZ : x ∈ Z.support) (hyZ : y ∈ Z.support) (hxy : x ≠ y) :
    loadedCycleDist (SimpleCycle.ofWalk W hW_cyc) F x y ≤ H.dist x y := by
  have hdisj_F : ∀ {a' b' : U} {T : H.Walk a' b'}, T.IsSubwalk Z →
      ∀ e ∈ T.edges, e ∈ F →
        e ∈ (Walk.nil : H.Walk x x).edges ∨ e ∈ (Walk.nil : H.Walk x x).edges := by
    intro _ _ T hTZ e heT heF
    rcases (hF_mem e).mp heF with heP | heQ
    · exact (hZP (hTZ.edges_subset heT) heP).elim
    · exact (hZQ (hTZ.edges_subset heT) heQ).elim
  rcases walk_isPath_exists_subwalk_of_mem_support hZ hxZ hyZ with ⟨T, hT, hTZ⟩ | ⟨T, hT, hTZ⟩
  · have hle := loadedCycleDist_le_of_path hW_cyc (SimpleCycle.ofWalk W hW_cyc) rfl hT hxy
      (fun e he ↦ hZW e (hTZ.edges_subset he)) (hdisj_F hTZ)
    rw [Walk.length_nil] at hle
    omega
  · have hle := loadedCycleDist_le_of_path hW_cyc (SimpleCycle.ofWalk W hW_cyc) rfl hT (Ne.symm hxy)
      (fun e he ↦ hZW e (hTZ.edges_subset he)) (hdisj_F hTZ)
    rw [Walk.length_nil, loadedCycleDist_comm] at hle
    omega

private lemma bridge_same_geo {U : Type u} {H : SimpleGraph U} {w₀ : U}
    {W : H.Walk w₀ w₀} (hW_cyc : W.IsCycle) {F : Finset (Sym2 U)}
    {c d : U} {Z : H.Walk c d} (hZ : Z.IsGeodesic) (hZW : ∀ e ∈ Z.edges, e ∈ W.edges)
    {x y : U} (hxZ : x ∈ Z.support) (hyZ : y ∈ Z.support) (hxy : x ≠ y) :
    loadedCycleDist (SimpleCycle.ofWalk W hW_cyc) F x y ≤ H.dist x y := by
  rcases walk_isPath_exists_subwalk_of_mem_support hZ.isPath hxZ hyZ with ⟨T, hT, hTZ⟩ | ⟨T, hT,
    hTZ⟩
  · have hle := loadedCycleDist_le_of_path hW_cyc (SimpleCycle.ofWalk W hW_cyc) rfl (F := F) hT
      hxy (fun e he ↦ hZW e (hTZ.edges_subset he))
      (A := T) (B := (Walk.nil : H.Walk x x)) (fun _ he _ ↦ Or.inl he)
    have hT_geo : T.IsGeodesic := hZ.subwalk hTZ
    rw [Walk.length_nil, add_zero, hT_geo] at hle
    exact hle
  · have hle := loadedCycleDist_le_of_path hW_cyc (SimpleCycle.ofWalk W hW_cyc) rfl (F := F) hT
      (Ne.symm hxy) (fun e he ↦ hZW e (hTZ.edges_subset he))
      (A := T) (B := (Walk.nil : H.Walk x x)) (fun _ he _ ↦ Or.inl he)
    have hT_geo : T.IsGeodesic := hZ.subwalk hTZ
    rw [Walk.length_nil, add_zero, hT_geo, H.dist_comm, loadedCycleDist_comm] at hle
    exact hle

private lemma bridge_RP_case {U : Type u} {H : SimpleGraph U}
    (hconn : H.Connected) {r u₀ p v₀ q w₀ : U} {k i₁ i₂ : ℕ} (hi₁₂ : i₁ ≤ i₂)
    {W : H.Walk w₀ w₀} (hW_cyc : W.IsCycle) {F : Finset (Sym2 U)}
    {P : H.Walk u₀ p} {Q : H.Walk v₀ q} {R : H.Walk u₀ v₀}
    (hP_geo : P.IsGeodesic) (hR_path : R.IsPath)
    (hR_layer : ∀ z ∈ R.support, z ≠ u₀ → i₂ ≤ H.dist r z)
    (hP_dist : ∀ z ∈ P.support, H.dist u₀ z + H.dist r z = i₁ ∧ H.dist u₀ z + H.dist z p = k ∧
      H.dist u₀ z ≤ k)
    (hRP_inter : ∀ z ∈ R.support, z ∈ P.support → z = u₀)
    (hW_edges_P : ∀ e ∈ P.edges, e ∈ W.edges) (hW_edges_R : ∀ e ∈ R.edges, e ∈ W.edges)
    (hF_mem : ∀ e : Sym2 U, e ∈ F ↔ e ∈ P.edges ∨ e ∈ Q.edges)
    (hRP_disj : List.Disjoint R.edges P.edges) (hRQ_disj : List.Disjoint R.edges Q.edges)
    {x y : U} (hxR : x ∈ R.support) (hyP : y ∈ P.support) (hxy : x ≠ y) :
    loadedCycleDist (SimpleCycle.ofWalk W hW_cyc) F x y ≤ H.dist x y := by
  classical
  let T := (R.takeUntil x hxR).reverse.append (P.takeUntil y hyP)
  have hT_path : T.IsPath := walk_isPath_append_of_inter_eq
    (hR_path.takeUntil hxR).reverse (hP_geo.isPath.takeUntil hyP) fun w hwR hwP ↦
      hRP_inter w (R.support_takeUntil_subset_support hxR (by simpa using hwR))
        (P.support_takeUntil_subset_support hyP hwP)
  have hle := loadedCycleDist_le_of_path hW_cyc (SimpleCycle.ofWalk W hW_cyc) rfl hT_path hxy
    (fun e he ↦ by
      rw [Walk.edges_append, List.mem_append, Walk.edges_reverse, List.mem_reverse] at he
      exact he.elim (fun h ↦ hW_edges_R e (R.edges_takeUntil_subset_edges hxR h))
        (fun h ↦ hW_edges_P e (P.edges_takeUntil_subset_edges hyP h)))
    (A := P.takeUntil y hyP) (B := (Walk.nil : H.Walk x x))
    (fun e heT heF ↦ by
      rw [Walk.edges_append, List.mem_append, Walk.edges_reverse, List.mem_reverse] at heT
      rcases heT with heR | heP
      · rcases (hF_mem e).mp heF with heP' | heQ'
        · exact (hRP_disj (R.edges_takeUntil_subset_edges hxR heR) heP').elim
        · exact (hRQ_disj (R.edges_takeUntil_subset_edges hxR heR) heQ').elim
      · exact Or.inl heP)
  have hPy_len : (P.takeUntil y hyP).length = H.dist u₀ y :=
    hP_geo.subwalk (P.isSubwalk_takeUntil hyP)
  have hdist_xy : H.dist u₀ y ≤ H.dist x y := by
    by_cases hxu : x = u₀
    · subst hxu; exact le_rfl
    · have hi2_le := hR_layer x hxR hxu
      obtain ⟨hPy1, _, _⟩ := hP_dist y hyP
      have htri := dist_triangle_right_comm hconn r y x
      omega
  rw [Walk.length_nil, add_zero] at hle
  omega

private lemma bridge_RS_case {U : Type u} {H : SimpleGraph U}
    (hconn : H.Connected) {r u₀ p v₀ q w₀ : U} {k i₁ i₂ : ℕ}
    (hk_le : k ≤ i₁) (hi₁₂ : i₁ ≤ i₂) (hu₀ : H.dist r u₀ = i₁) (hdist : 2 * k ≤ H.dist u₀ v₀)
    {W : H.Walk w₀ w₀} (hW_cyc : W.IsCycle) {F : Finset (Sym2 U)}
    {P : H.Walk u₀ p} {Q : H.Walk v₀ q} {R : H.Walk u₀ v₀} {S : H.Walk p q}
    (hP_geo : P.IsGeodesic) (hP_len : P.length = k) (hQ_geo : Q.IsGeodesic) (hQ_len : Q.length = k)
    (hR_path : R.IsPath) (hS_path : S.IsPath)
    (hR_layer : ∀ z ∈ R.support, z ≠ u₀ → i₂ ≤ H.dist r z)
    (hS_dist : ∀ z ∈ S.support, H.dist r z ≤ i₂ - k ∧ (z ≠ q → H.dist r z ≤ i₁ - k))
    (hRP_inter : ∀ z ∈ R.support, z ∈ P.support → z = u₀)
    (hRS_inter : ∀ z ∈ R.support, z ∈ S.support → False)
    (hPS_inter : ∀ z ∈ P.support, z ∈ S.support → z = p)
    (hW_edges_P : ∀ e ∈ P.edges, e ∈ W.edges) (hW_edges_S : ∀ e ∈ S.edges, e ∈ W.edges)
    (hW_edges_R : ∀ e ∈ R.edges, e ∈ W.edges)
    (hF_mem : ∀ e : Sym2 U, e ∈ F ↔ e ∈ P.edges ∨ e ∈ Q.edges)
    (hRP_disj : List.Disjoint R.edges P.edges) (hRQ_disj : List.Disjoint R.edges Q.edges)
    (hSP_disj : List.Disjoint S.edges P.edges) (hSQ_disj : List.Disjoint S.edges Q.edges)
    {x y : U} (hxR : x ∈ R.support) (hyS : y ∈ S.support) (hxy : x ≠ y) :
    loadedCycleDist (SimpleCycle.ofWalk W hW_cyc) F x y ≤ H.dist x y := by
  classical
  let T₁ := (R.takeUntil x hxR).reverse.append P
  have hT1_path : T₁.IsPath := walk_isPath_append_of_inter_eq
    (hR_path.takeUntil hxR).reverse hP_geo.isPath fun w hwR hwP ↦
      hRP_inter w (R.support_takeUntil_subset_support hxR (by simpa using hwR)) hwP
  let T := T₁.append (S.takeUntil y hyS)
  have hT_path : T.IsPath := walk_isPath_append_of_inter_eq hT1_path (hS_path.takeUntil hyS)
    fun w hw1 hwS ↦ by
      have hwS' := S.support_takeUntil_subset_support hyS hwS
      rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hw1
      exact hw1.elim (fun hwR ↦
        (hRS_inter w (R.support_takeUntil_subset_support hxR hwR) hwS').elim)
        (fun hwP ↦ hPS_inter w hwP hwS')
  have hle := loadedCycleDist_le_of_path hW_cyc (SimpleCycle.ofWalk W hW_cyc) rfl hT_path hxy
    (fun e he ↦ by
      rw [Walk.edges_append, List.mem_append, Walk.edges_append, List.mem_append,
        Walk.edges_reverse, List.mem_reverse] at he
      rcases he with (heR | heP) | heS
      · exact hW_edges_R e (R.edges_takeUntil_subset_edges hxR heR)
      · exact hW_edges_P e heP
      · exact hW_edges_S e (S.edges_takeUntil_subset_edges hyS heS))
    (A := P) (B := (Walk.nil : H.Walk x x))
    (fun e heT heF ↦ by
      rw [Walk.edges_append, List.mem_append, Walk.edges_append, List.mem_append,
        Walk.edges_reverse, List.mem_reverse] at heT
      rcases heT with (heR | heP) | heS
      · rcases (hF_mem e).mp heF with heP' | heQ'
        · exact (hRP_disj (R.edges_takeUntil_subset_edges hxR heR) heP').elim
        · exact (hRQ_disj (R.edges_takeUntil_subset_edges hxR heR) heQ').elim
      · exact Or.inl heP
      · rcases (hF_mem e).mp heF with heP' | heQ'
        · exact (hSP_disj (S.edges_takeUntil_subset_edges hyS heS) heP').elim
        · exact (hSQ_disj (S.edges_takeUntil_subset_edges hyS heS) heQ').elim)
  have hk_le_dist : k ≤ H.dist x y := by
    by_cases hyq : y = q
    · rw [hyq]
      by_cases hxu : x = u₀
      · have htri : H.dist u₀ v₀ ≤ H.dist u₀ q + H.dist q v₀ := hconn.dist_triangle
        have hqv : H.dist q v₀ = k := by rw [H.dist_comm, ← hQ_geo, hQ_len]
        rw [hxu]; omega
      · have hi2_le := hR_layer x hxR hxu
        have hqr : H.dist r q ≤ i₂ - k := (hS_dist q (hyq ▸ hyS)).1
        have htri := dist_triangle_right_comm hconn r q x
        omega
    · have hy_le := (hS_dist y hyS).2 hyq
      have hx_ge : i₁ ≤ H.dist r x := by
        by_cases hxu : x = u₀
        · rw [hxu, hu₀]
        · exact hi₁₂.trans (hR_layer x hxR hxu)
      have htri := dist_triangle_right_comm hconn r y x
      omega
  rw [Walk.length_nil, add_zero] at hle
  omega

private lemma bridge_PS_case {U : Type u} {H : SimpleGraph U}
    (hconn : H.Connected) {r u₀ p v₀ q w₀ : U} {k i₁ i₂ : ℕ} (hk_le : k ≤ i₁)
    (hdist : 2 * k ≤ H.dist u₀ v₀) {W : H.Walk w₀ w₀} (hW_cyc : W.IsCycle) {F : Finset (Sym2 U)}
    {P : H.Walk u₀ p} {Q : H.Walk v₀ q} {S : H.Walk p q}
    (hP_geo : P.IsGeodesic) (hQ_geo : Q.IsGeodesic) (hQ_len : Q.length = k) (hS_path : S.IsPath)
    (hP_dist : ∀ z ∈ P.support, H.dist u₀ z + H.dist r z = i₁ ∧ H.dist u₀ z + H.dist z p = k ∧
      H.dist u₀ z ≤ k)
    (hS_dist : ∀ z ∈ S.support, H.dist r z ≤ i₂ - k ∧ (z ≠ q → H.dist r z ≤ i₁ - k))
    (hPS_inter : ∀ z ∈ P.support, z ∈ S.support → z = p)
    (hW_edges_P : ∀ e ∈ P.edges, e ∈ W.edges) (hW_edges_S : ∀ e ∈ S.edges, e ∈ W.edges)
    (hF_mem : ∀ e : Sym2 U, e ∈ F ↔ e ∈ P.edges ∨ e ∈ Q.edges)
    (hSP_disj : List.Disjoint S.edges P.edges) (hSQ_disj : List.Disjoint S.edges Q.edges)
    {x y : U} (hxP : x ∈ P.support) (hyS : y ∈ S.support) (hxy : x ≠ y) :
    loadedCycleDist (SimpleCycle.ofWalk W hW_cyc) F x y ≤ H.dist x y := by
  classical
  let T := (P.dropUntil x hxP).append (S.takeUntil y hyS)
  have hT_path : T.IsPath := walk_isPath_append_of_inter_eq
    (hP_geo.isPath.dropUntil hxP) (hS_path.takeUntil hyS) fun w hwP hwS ↦
      hPS_inter w (P.support_dropUntil_subset_support hxP hwP)
        (S.support_takeUntil_subset_support hyS hwS)
  have hle := loadedCycleDist_le_of_path hW_cyc (SimpleCycle.ofWalk W hW_cyc) rfl hT_path hxy
    (fun e he ↦ by
      rw [Walk.edges_append, List.mem_append] at he
      exact he.elim (fun h ↦ hW_edges_P e (P.edges_dropUntil_subset_edges hxP h))
        (fun h ↦ hW_edges_S e (S.edges_takeUntil_subset_edges hyS h)))
    (A := P.dropUntil x hxP) (B := (Walk.nil : H.Walk x x))
    (fun e heT heF ↦ by
      rw [Walk.edges_append, List.mem_append] at heT
      rcases heT with heP | heS
      · exact Or.inl heP
      · rcases (hF_mem e).mp heF with heP' | heQ'
        · exact (hSP_disj (S.edges_takeUntil_subset_edges hyS heS) heP').elim
        · exact (hSQ_disj (S.edges_takeUntil_subset_edges hyS heS) heQ').elim)
  have hPx_len : (P.dropUntil x hxP).length = H.dist x p :=
    hP_geo.subwalk (P.isSubwalk_dropUntil hxP)
  obtain ⟨hPx1, hPx2, _⟩ := hP_dist x hxP
  have hle_dist : H.dist x p ≤ H.dist x y := by
    by_cases hyq : y = q
    · rw [hyq]
      have htri : H.dist u₀ v₀ ≤ H.dist u₀ x + (H.dist x q + H.dist q v₀) :=
        hconn.dist_triangle.trans (Nat.add_le_add_left hconn.dist_triangle _)
      have hqv : H.dist q v₀ = k := by rw [H.dist_comm, ← hQ_geo, hQ_len]
      omega
    · have hy_le := (hS_dist y hyS).2 hyq
      have htri := dist_triangle_right_comm hconn r y x
      omega
  rw [Walk.length_nil, add_zero] at hle
  omega

private lemma bridge_SQ_case {U : Type u} {H : SimpleGraph U}
    (hconn : H.Connected) {r u₀ p v₀ q w₀ : U} {k i₂ : ℕ} (hk_le : k ≤ i₂)
    {W : H.Walk w₀ w₀} (hW_cyc : W.IsCycle) {F : Finset (Sym2 U)}
    {P : H.Walk u₀ p} {Q : H.Walk v₀ q} {S : H.Walk p q}
    (hQ_geo : Q.IsGeodesic) (hS_path : S.IsPath)
    (hQ_dist : ∀ z ∈ Q.support, H.dist v₀ z + H.dist r z = i₂ ∧ H.dist v₀ z + H.dist z q = k ∧
      H.dist v₀ z ≤ k)
    (hS_dist : ∀ z ∈ S.support, H.dist r z ≤ i₂ - k)
    (hSQ_inter : ∀ z ∈ S.support, z ∈ Q.support → z = q)
    (hW_edges_S : ∀ e ∈ S.edges, e ∈ W.edges) (hW_edges_Q : ∀ e ∈ Q.edges, e ∈ W.edges)
    (hF_mem : ∀ e : Sym2 U, e ∈ F ↔ e ∈ P.edges ∨ e ∈ Q.edges)
    (hSP_disj : List.Disjoint S.edges P.edges) (hSQ_disj : List.Disjoint S.edges Q.edges)
    {x y : U} (hxS : x ∈ S.support) (hyQ : y ∈ Q.support) (hxy : x ≠ y) :
    loadedCycleDist (SimpleCycle.ofWalk W hW_cyc) F x y ≤ H.dist x y := by
  classical
  let T := (S.dropUntil x hxS).append (Q.dropUntil y hyQ).reverse
  have hT_path : T.IsPath := walk_isPath_append_of_inter_eq
    (hS_path.dropUntil hxS) (hQ_geo.isPath.dropUntil hyQ).reverse fun w hwS hwQ ↦
      hSQ_inter w (S.support_dropUntil_subset_support hxS hwS)
        (Q.support_dropUntil_subset_support hyQ (by simpa using hwQ))
  have hle := loadedCycleDist_le_of_path hW_cyc (SimpleCycle.ofWalk W hW_cyc) rfl hT_path hxy
    (fun e he ↦ by
      rw [Walk.edges_append, List.mem_append, Walk.edges_reverse, List.mem_reverse] at he
      exact he.elim (fun h ↦ hW_edges_S e (S.edges_dropUntil_subset_edges hxS h))
        (fun h ↦ hW_edges_Q e (Q.edges_dropUntil_subset_edges hyQ h)))
    (A := Q.dropUntil y hyQ) (B := (Walk.nil : H.Walk x x))
    (fun e heT heF ↦ by
      rw [Walk.edges_append, List.mem_append, Walk.edges_reverse, List.mem_reverse] at heT
      rcases heT with heS | heQ
      · rcases (hF_mem e).mp heF with heP' | heQ'
        · exact (hSP_disj (S.edges_dropUntil_subset_edges hxS heS) heP').elim
        · exact (hSQ_disj (S.edges_dropUntil_subset_edges hxS heS) heQ').elim
      · exact Or.inl heQ)
  have hQy_len : (Q.dropUntil y hyQ).length = H.dist y q :=
    hQ_geo.subwalk (Q.isSubwalk_dropUntil hyQ)
  obtain ⟨hQy1, hQy2, _⟩ := hQ_dist y hyQ
  have hx_le := hS_dist x hxS
  have htri : H.dist r y ≤ H.dist r x + H.dist x y := hconn.dist_triangle
  rw [Walk.length_nil, add_zero] at hle
  omega

private lemma bridge_RQ_case {U : Type u} {H : SimpleGraph U}
    (hconn : H.Connected) {r u₀ p v₀ q w₀ : U} {k i₂ : ℕ}
    (hdist : 2 * k ≤ H.dist u₀ v₀) {W : H.Walk w₀ w₀} (hW_cyc : W.IsCycle) {F : Finset (Sym2 U)}
    {P : H.Walk u₀ p} {Q : H.Walk v₀ q} {R : H.Walk u₀ v₀} {S : H.Walk p q}
    (hP_geo : P.IsGeodesic) (hP_len : P.length = k) (hQ_geo : Q.IsGeodesic)
    (hR_path : R.IsPath) (hS_path : S.IsPath)
    (hR_layer : ∀ z ∈ R.support, z ≠ u₀ → i₂ ≤ H.dist r z)
    (hQ_dist : ∀ z ∈ Q.support, H.dist v₀ z + H.dist r z = i₂ ∧ H.dist v₀ z + H.dist z q = k ∧
      H.dist v₀ z ≤ k)
    (hPQ_inter : ∀ z ∈ P.support, z ∈ Q.support → z = p ∧ z = q)
    (hPS_inter : ∀ z ∈ P.support, z ∈ S.support → z = p)
    (hSQ_inter : ∀ z ∈ S.support, z ∈ Q.support → z = q)
    (hRQ_inter : ∀ z ∈ R.support, z ∈ Q.support → z = v₀)
    (hW_edges_P : ∀ e ∈ P.edges, e ∈ W.edges) (hW_edges_S : ∀ e ∈ S.edges, e ∈ W.edges)
    (hW_edges_Q : ∀ e ∈ Q.edges, e ∈ W.edges) (hW_edges_R : ∀ e ∈ R.edges, e ∈ W.edges)
    (hF_mem : ∀ e : Sym2 U, e ∈ F ↔ e ∈ P.edges ∨ e ∈ Q.edges)
    (hRP_disj : List.Disjoint R.edges P.edges) (hRQ_disj : List.Disjoint R.edges Q.edges)
    (hSP_disj : List.Disjoint S.edges P.edges) (hSQ_disj : List.Disjoint S.edges Q.edges)
    {x y : U} (hxR : x ∈ R.support) (hyQ : y ∈ Q.support) (hxy : x ≠ y) :
    loadedCycleDist (SimpleCycle.ofWalk W hW_cyc) F x y ≤ H.dist x y := by
  classical
  by_cases hxu : x = u₀
  · subst hxu
    let T := (P.append S).append (Q.dropUntil y hyQ).reverse
    have hPS_path : (P.append S).IsPath :=
      walk_isPath_append_of_inter_eq hP_geo.isPath hS_path hPS_inter
    have hT_path : T.IsPath := walk_isPath_append_of_inter_eq hPS_path
      (hQ_geo.isPath.dropUntil hyQ).reverse fun w hwPS hwQ ↦ by
        have hwQ' := Q.support_dropUntil_subset_support hyQ (by simpa using hwQ)
        rw [Walk.mem_support_append_iff] at hwPS
        exact hwPS.elim (fun hwP ↦ (hPQ_inter w hwP hwQ').2) (fun hwS ↦ hSQ_inter w hwS hwQ')
    have hle := loadedCycleDist_le_of_path hW_cyc (SimpleCycle.ofWalk W hW_cyc) rfl hT_path hxy
      (fun e he ↦ by
        rw [Walk.edges_append, List.mem_append, Walk.edges_append, List.mem_append,
          Walk.edges_reverse, List.mem_reverse] at he
        rcases he with (heP | heS) | heQ
        · exact hW_edges_P e heP
        · exact hW_edges_S e heS
        · exact hW_edges_Q e (Q.edges_dropUntil_subset_edges hyQ heQ))
      (A := P) (B := Q.dropUntil y hyQ)
      (fun e heT heF ↦ by
        rw [Walk.edges_append, List.mem_append, Walk.edges_append, List.mem_append,
          Walk.edges_reverse, List.mem_reverse] at heT
        rcases heT with (heP | heS) | heQ
        · exact Or.inl heP
        · rcases (hF_mem e).mp heF with heP' | heQ'
          · exact (hSP_disj heS heP').elim
          · exact (hSQ_disj heS heQ').elim
        · exact Or.inr heQ)
    have hQy_len : (Q.dropUntil y hyQ).length = H.dist y q :=
      hQ_geo.subwalk (Q.isSubwalk_dropUntil hyQ)
    obtain ⟨_, hQy2, _⟩ := hQ_dist y hyQ
    have htri := dist_triangle_right_comm hconn x y v₀
    omega
  · let T := (Q.takeUntil y hyQ).reverse.append (R.dropUntil x hxR).reverse
    have hT_path : T.IsPath := walk_isPath_append_of_inter_eq
      (hQ_geo.isPath.takeUntil hyQ).reverse (hR_path.dropUntil hxR).reverse fun w hwQ hwR ↦
        hRQ_inter w (R.support_dropUntil_subset_support hxR (by simpa using hwR))
          (Q.support_takeUntil_subset_support hyQ (by simpa using hwQ))
    have hle := loadedCycleDist_le_of_path hW_cyc (SimpleCycle.ofWalk W hW_cyc) rfl hT_path
      (Ne.symm hxy) (fun e he ↦ by
        rw [Walk.edges_append, List.mem_append, Walk.edges_reverse, List.mem_reverse,
          Walk.edges_reverse, List.mem_reverse] at he
        exact he.elim (fun h ↦ hW_edges_Q e (Q.edges_takeUntil_subset_edges hyQ h))
          (fun h ↦ hW_edges_R e (R.edges_dropUntil_subset_edges hxR h)))
      (A := Q.takeUntil y hyQ) (B := (Walk.nil : H.Walk x x))
      (fun e heT heF ↦ by
        rw [Walk.edges_append, List.mem_append, Walk.edges_reverse, List.mem_reverse,
          Walk.edges_reverse, List.mem_reverse] at heT
        rcases heT with heQ | heR
        · exact Or.inl heQ
        · rcases (hF_mem e).mp heF with heP' | heQ'
          · exact (hRP_disj (R.edges_dropUntil_subset_edges hxR heR) heP').elim
          · exact (hRQ_disj (R.edges_dropUntil_subset_edges hxR heR) heQ').elim)
    have hQy_len : (Q.takeUntil y hyQ).length = H.dist v₀ y :=
      hQ_geo.subwalk (Q.isSubwalk_takeUntil hyQ)
    have hi2_le := hR_layer x hxR hxu
    obtain ⟨hQy1, _, _⟩ := hQ_dist y hyQ
    have htri := dist_triangle_right_comm hconn r y x
    rw [Walk.length_nil, add_zero, loadedCycleDist_comm] at hle
    omega

private lemma bridge_PQ_case {U : Type u} {H : SimpleGraph U}
    (hconn : H.Connected) {r u₀ p v₀ q w₀ : U} {k i₁ i₂ : ℕ}
    (hdist : 2 * k ≤ H.dist u₀ v₀) {W : H.Walk w₀ w₀} (hW_cyc : W.IsCycle) {F : Finset (Sym2 U)}
    {P : H.Walk u₀ p} {Q : H.Walk v₀ q} {S : H.Walk p q}
    (hP_geo : P.IsGeodesic) (hQ_geo : Q.IsGeodesic) (hS_path : S.IsPath)
    (hP_dist : ∀ z ∈ P.support, H.dist u₀ z + H.dist r z = i₁ ∧ H.dist u₀ z + H.dist z p = k ∧
      H.dist u₀ z ≤ k)
    (hQ_dist : ∀ z ∈ Q.support, H.dist v₀ z + H.dist r z = i₂ ∧ H.dist v₀ z + H.dist z q = k ∧
      H.dist v₀ z ≤ k)
    (hPQ_inter : ∀ z ∈ P.support, z ∈ Q.support → z = p ∧ z = q)
    (hPS_inter : ∀ z ∈ P.support, z ∈ S.support → z = p)
    (hSQ_inter : ∀ z ∈ S.support, z ∈ Q.support → z = q)
    (hW_edges_P : ∀ e ∈ P.edges, e ∈ W.edges) (hW_edges_S : ∀ e ∈ S.edges, e ∈ W.edges)
    (hW_edges_Q : ∀ e ∈ Q.edges, e ∈ W.edges)
    (hF_mem : ∀ e : Sym2 U, e ∈ F ↔ e ∈ P.edges ∨ e ∈ Q.edges)
    (hSP_disj : List.Disjoint S.edges P.edges) (hSQ_disj : List.Disjoint S.edges Q.edges)
    {x y : U} (hxP : x ∈ P.support) (hyQ : y ∈ Q.support) (hxy : x ≠ y) :
    loadedCycleDist (SimpleCycle.ofWalk W hW_cyc) F x y ≤ H.dist x y := by
  classical
  let T := (P.dropUntil x hxP).append (S.append (Q.dropUntil y hyQ).reverse)
  have hSQ_sub_path : (S.append (Q.dropUntil y hyQ).reverse).IsPath :=
    walk_isPath_append_of_inter_eq hS_path (hQ_geo.isPath.dropUntil hyQ).reverse fun w hwS hwQ ↦
      hSQ_inter w hwS (Q.support_dropUntil_subset_support hyQ (by simpa using hwQ))
  have hT_path : T.IsPath :=
    walk_isPath_append_of_inter_eq (hP_geo.isPath.dropUntil hxP) hSQ_sub_path
      fun w hwP hwSQ ↦ by
      have hwP' := P.support_dropUntil_subset_support hxP hwP
      rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hwSQ
      exact hwSQ.elim (fun hwS ↦ hPS_inter w hwP' hwS)
        (fun hwQ ↦ (hPQ_inter w hwP' (Q.support_dropUntil_subset_support hyQ hwQ)).1)
  have hle := loadedCycleDist_le_of_path hW_cyc (SimpleCycle.ofWalk W hW_cyc) rfl hT_path hxy
    (fun e he ↦ by
      rw [Walk.edges_append, List.mem_append, Walk.edges_append, List.mem_append,
        Walk.edges_reverse, List.mem_reverse] at he
      rcases he with heP | heS | heQ
      · exact hW_edges_P e (P.edges_dropUntil_subset_edges hxP heP)
      · exact hW_edges_S e heS
      · exact hW_edges_Q e (Q.edges_dropUntil_subset_edges hyQ heQ))
    (A := P.dropUntil x hxP) (B := Q.dropUntil y hyQ)
    (fun e heT heF ↦ by
      rw [Walk.edges_append, List.mem_append, Walk.edges_append, List.mem_append,
        Walk.edges_reverse, List.mem_reverse] at heT
      rcases heT with heP | heS | heQ
      · exact Or.inl heP
      · rcases (hF_mem e).mp heF with heP' | heQ'
        · exact (hSP_disj heS heP').elim
        · exact (hSQ_disj heS heQ').elim
      · exact Or.inr heQ)
  have hPx_len : (P.dropUntil x hxP).length = H.dist x p :=
    hP_geo.subwalk (P.isSubwalk_dropUntil hxP)
  have hQy_len : (Q.dropUntil y hyQ).length = H.dist y q :=
    hQ_geo.subwalk (Q.isSubwalk_dropUntil hyQ)
  obtain ⟨_, hPx2, _⟩ := hP_dist x hxP
  obtain ⟨_, hQy2, _⟩ := hQ_dist y hyQ
  have htri : H.dist u₀ v₀ ≤ H.dist u₀ x + (H.dist x y + H.dist y v₀) :=
    hconn.dist_triangle.trans (Nat.add_le_add_left hconn.dist_triangle _)
  rw [H.dist_comm (u := y) (v := v₀)] at htri
  omega

private lemma bridge_isGeodesicLoadedCycle {U : Type u} {H : SimpleGraph U}
    (hconn : H.Connected) {r u₀ p v₀ q : U} {k i₁ i₂ : ℕ}
    (hk_le1 : k ≤ i₁) (hk_le2 : k ≤ i₂) (hi₁₂ : i₁ ≤ i₂)
    (hu₀ : H.dist r u₀ = i₁) (hdist : 2 * k ≤ H.dist u₀ v₀)
    {P : H.Walk u₀ p} {Q : H.Walk v₀ q} {R : H.Walk u₀ v₀} {S : H.Walk p q}
    (hW_cyc : (P.append (S.append Q.reverse) |>.append R.reverse).IsCycle)
    {F : Finset (Sym2 U)} (hF_mem : ∀ e : Sym2 U, e ∈ F ↔ e ∈ P.edges ∨ e ∈ Q.edges)
    (hP_arc : IsCycleArc (SimpleCycle.ofWalk _ hW_cyc) P)
    (hQ_arc : IsCycleArc (SimpleCycle.ofWalk _ hW_cyc) Q)
    (hP_geo : P.IsGeodesic) (hP_len : P.length = k)
    (hQ_geo : Q.IsGeodesic) (hQ_len : Q.length = k)
    (hR_path : R.IsPath) (hS_path : S.IsPath)
    (hR_layer : ∀ z ∈ R.support, z ≠ u₀ → i₂ ≤ H.dist r z)
    (hP_dist : ∀ z ∈ P.support, H.dist u₀ z + H.dist r z = i₁ ∧ H.dist u₀ z + H.dist z p = k ∧
      H.dist u₀ z ≤ k)
    (hQ_dist : ∀ z ∈ Q.support, H.dist v₀ z + H.dist r z = i₂ ∧ H.dist v₀ z + H.dist z q = k ∧
      H.dist v₀ z ≤ k)
    (hS_dist : ∀ z ∈ S.support, H.dist r z ≤ i₂ - k ∧ (z ≠ q → H.dist r z ≤ i₁ - k))
    (hPQ_inter : ∀ z ∈ P.support, z ∈ Q.support → z = p ∧ z = q)
    (hPS_inter : ∀ z ∈ P.support, z ∈ S.support → z = p)
    (hSQ_inter : ∀ z ∈ S.support, z ∈ Q.support → z = q)
    (hRP_inter : ∀ z ∈ R.support, z ∈ P.support → z = u₀)
    (hRQ_inter : ∀ z ∈ R.support, z ∈ Q.support → z = v₀)
    (hRS_inter : ∀ z ∈ R.support, z ∈ S.support → False) :
    IsGeodesicLoadedCycle H (SimpleCycle.ofWalk _ hW_cyc) F := by
  let W := (P.append (S.append Q.reverse)).append R.reverse
  have hWP : ∀ e ∈ P.edges, e ∈ W.edges := fun e he ↦ by simp [W, he]
  have hWQ : ∀ e ∈ Q.edges, e ∈ W.edges := fun e he ↦ by simp [W, he]
  have hWS : ∀ e ∈ S.edges, e ∈ W.edges := fun e he ↦ by simp [W, he]
  have hWR : ∀ e ∈ R.edges, e ∈ W.edges := fun e he ↦ by simp [W, he]
  have hRP_d := disjoint_edges_of_inter_eq hRP_inter
  have hRQ_d := disjoint_edges_of_inter_eq hRQ_inter
  have hSP_d := disjoint_edges_of_inter_eq (fun z hzS hzP ↦ hPS_inter z hzP hzS)
  have hSQ_d := disjoint_edges_of_inter_eq hSQ_inter
  rw [isGeodesicLoadedCycle_iff_dist]
  refine ⟨fun e he ↦ ((hF_mem e).mp he).elim hP_arc.mem_edges hQ_arc.mem_edges, fun a ha b hb ↦ ?_⟩
  by_cases hab : a = b
  · subst hab; simp
  · have haW : a ∈ W.support := (mem_cycleVerts_ofWalk_iff W hW_cyc).mp ha
    have hbW : b ∈ W.support := (mem_cycleVerts_ofWalk_iff W hW_cyc).mp hb
    simp only [W, Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at haW hbW
    rcases haW with ((haP | (haS | haQ)) | haR) <;> rcases hbW with ((hbP | (hbS | hbQ)) | hbR)
    · exact bridge_same_geo hW_cyc hP_geo hWP haP hbP hab
    · exact bridge_PS_case hconn hk_le1 hdist hW_cyc hP_geo hQ_geo hQ_len hS_path hP_dist hS_dist
        hPS_inter hWP hWS hF_mem hSP_d hSQ_d haP hbS hab
    · exact bridge_PQ_case hconn hdist hW_cyc hP_geo hQ_geo hS_path hP_dist hQ_dist hPQ_inter
        hPS_inter hSQ_inter hWP hWS hWQ hF_mem hSP_d hSQ_d haP hbQ hab
    · rw [loadedCycleDist_comm, H.dist_comm]
      exact bridge_RP_case hconn hi₁₂ hW_cyc hP_geo hR_path hR_layer hP_dist hRP_inter hWP hWR
        hF_mem hRP_d hRQ_d hbR haP (Ne.symm hab)
    · rw [loadedCycleDist_comm, H.dist_comm]
      exact bridge_PS_case hconn hk_le1 hdist hW_cyc hP_geo hQ_geo hQ_len hS_path hP_dist hS_dist
        hPS_inter hWP hWS hF_mem hSP_d hSQ_d hbP haS (Ne.symm hab)
    · exact bridge_same_zero hW_cyc hF_mem hS_path hWS hSP_d hSQ_d haS hbS hab
    · exact bridge_SQ_case hconn hk_le2 hW_cyc hQ_geo hS_path hQ_dist (fun z hz ↦ (hS_dist z hz).1)
        hSQ_inter hWS hWQ hF_mem hSP_d hSQ_d haS hbQ hab
    · rw [loadedCycleDist_comm, H.dist_comm]
      exact bridge_RS_case hconn hk_le1 hi₁₂ hu₀ hdist hW_cyc hP_geo hP_len hQ_geo hQ_len hR_path
        hS_path hR_layer hS_dist hRP_inter hRS_inter hPS_inter hWP hWS hWR hF_mem hRP_d hRQ_d
        hSP_d hSQ_d hbR haS (Ne.symm hab)
    · rw [loadedCycleDist_comm, H.dist_comm]
      exact bridge_PQ_case hconn hdist hW_cyc hP_geo hQ_geo hS_path hP_dist hQ_dist hPQ_inter
        hPS_inter hSQ_inter hWP hWS hWQ hF_mem hSP_d hSQ_d hbP haQ (Ne.symm hab)
    · rw [loadedCycleDist_comm, H.dist_comm]
      exact bridge_SQ_case hconn hk_le2 hW_cyc hQ_geo hS_path hQ_dist (fun z hz ↦ (hS_dist z hz).1)
        hSQ_inter hWS hWQ hF_mem hSP_d hSQ_d hbS haQ (Ne.symm hab)
    · exact bridge_same_geo hW_cyc hQ_geo hWQ haQ hbQ hab
    · rw [loadedCycleDist_comm, H.dist_comm]
      exact bridge_RQ_case hconn hdist hW_cyc hP_geo hP_len hQ_geo hR_path hS_path hR_layer hQ_dist
        hPQ_inter hPS_inter hSQ_inter hRQ_inter hWP hWS hWQ hWR hF_mem hRP_d hRQ_d hSP_d hSQ_d
        hbR haQ (Ne.symm hab)
    · exact bridge_RP_case hconn hi₁₂ hW_cyc hP_geo hR_path hR_layer hP_dist hRP_inter hWP hWR
        hF_mem hRP_d hRQ_d haR hbP hab
    · exact bridge_RS_case hconn hk_le1 hi₁₂ hu₀ hdist hW_cyc hP_geo hP_len hQ_geo hQ_len hR_path
        hS_path hR_layer hS_dist hRP_inter hRS_inter hPS_inter hWP hWS hWR hF_mem hRP_d hRQ_d
        hSP_d hSQ_d haR hbS hab
    · exact bridge_RQ_case hconn hdist hW_cyc hP_geo hP_len hQ_geo hR_path hS_path hR_layer hQ_dist
        hPQ_inter hPS_inter hSQ_inter hRQ_inter hWP hWS hWQ hWR hF_mem hRP_d hRQ_d hSP_d hSQ_d
        haR hbQ hab
    · exact bridge_same_zero hW_cyc hF_mem hR_path hWR hRP_d hRQ_d haR hbR hab

private lemma exists_isGeodesicLoadedCycle_of_bridge {U : Type u} {H : SimpleGraph U}
    (hconn : H.Connected) (r : U) {k i₁ i₂ : ℕ} (hk : 1 ≤ k) (hi₁₂ : i₁ ≤ i₂)
    (hi₂₁ : i₂ ≤ i₁ + 1) {u₀ v₀ : U} (hu₀ : H.dist r u₀ = i₁) (hv₀ : H.dist r v₀ = i₂)
    (hdist : 2 * k ≤ H.dist u₀ v₀) (R : H.Walk u₀ v₀) (hR_path : R.IsPath)
    (hR_layer : ∀ z ∈ R.support, z ≠ u₀ → i₂ ≤ H.dist r z) :
    ∃ (C : SimpleCycle H) (F : Finset (Sym2 U)) (u p v q : U) (P : H.Walk u p)
      (Q : H.Walk v q),
      P.IsGeodesic ∧ Q.IsGeodesic ∧ P.length = k ∧ Q.length = k ∧
        IsCycleArc C P ∧ IsCycleArc C Q ∧ List.Disjoint P.edges Q.edges ∧
        (∀ e : Sym2 U, e ∈ F ↔ e ∈ P.edges ∨ e ∈ Q.edges) ∧ F.card = 2 * k ∧
        IsGeodesicLoadedCycle H C F := by
  classical
  have hk_le_i1 : k ≤ i₁ := by
    have htri := dist_triangle_right_comm hconn u₀ r v₀
    rw [H.dist_comm (u := u₀) (v := r), H.dist_comm (u := v₀) (v := r), hu₀, hv₀] at htri
    omega
  have hk_le_i2 : k ≤ i₂ := hk_le_i1.trans hi₁₂
  let P' : H.Walk u₀ r := hconn.geodesicWalk u₀ r
  have hP'_geo : P'.IsGeodesic := hconn.isGeodesic_geodesicWalk u₀ r
  have hP'_len : P'.length = i₁ := by
    change (hconn.geodesicWalk u₀ r).length = i₁
    rw [hconn.geodesicWalk_length, H.dist_comm, hu₀]
  let Q' : H.Walk v₀ r := hconn.geodesicWalk v₀ r
  have hQ'_geo : Q'.IsGeodesic := hconn.isGeodesic_geodesicWalk v₀ r
  have hQ'_len : Q'.length = i₂ := by
    change (hconn.geodesicWalk v₀ r).length = i₂
    rw [hconn.geodesicWalk_length, H.dist_comm, hv₀]
  let p : U := P'.getVert k
  let P : H.Walk u₀ p := P'.take k
  have hP_geo : P.IsGeodesic := hP'_geo.subwalk (P'.isSubwalk_take k)
  have hP_len : P.length = k := by rw [Walk.take_length, hP'_len]; exact min_eq_left hk_le_i1
  let q : U := Q'.getVert k
  let Q : H.Walk v₀ q := Q'.take k
  have hQ_geo : Q.IsGeodesic := hQ'_geo.subwalk (Q'.isSubwalk_take k)
  have hQ_len : Q.length = k := by rw [Walk.take_length, hQ'_len]; exact min_eq_left hk_le_i2
  have hP_dist := bridge_take_dist hP'_geo hP'_len hk_le_i1
  have hQ_dist := bridge_take_dist hQ'_geo hQ'_len hk_le_i2
  let S₀ : H.Walk p q := (P'.drop k).append (Q'.drop k).reverse
  let S : H.Walk p q := S₀.bypass
  have hS_path : S.IsPath := S₀.bypass_isPath
  have hS_dist := bridge_S_dist k hi₁₂ hi₂₁ hP'_geo hP'_len hQ'_geo hQ'_len
  obtain ⟨hPQ_inter, hPS_inter, hSQ_inter, hRP_inter, hRQ_inter, hRS_inter⟩ :=
    bridge_intersections hconn hk hk_le_i1 hi₁₂ hdist hP_geo hP_len hQ_geo hQ_len
      hR_layer hP_dist hQ_dist hS_dist
  let SQ : H.Walk p v₀ := S.append Q.reverse
  have hSQ_path : SQ.IsPath := walk_isPath_append_of_inter_eq hS_path hQ_geo.isPath.reverse
    (fun z hzS hzQ ↦ hSQ_inter z hzS (by simpa using hzQ))
  let W₁ : H.Walk u₀ v₀ := P.append SQ
  have hW1_path : W₁.IsPath := by
    refine walk_isPath_append_of_inter_eq hP_geo.isPath hSQ_path fun z hzP hzSQ ↦ ?_
    rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hzSQ
    exact hzSQ.elim (hPS_inter z hzP) (fun hzQ ↦ (hPQ_inter z hzP hzQ).1)
  let W : H.Walk u₀ u₀ := W₁.append R.reverse
  have hW_cyc : W.IsCycle := by
    refine hW1_path.isCycle_append hR_path.reverse (fun z hzW1 hzR ↦ ?_) (Or.inl ?_)
    · have hzu : z ≠ u₀ := fun h ↦ hW1_path.start_notMem_tail_support (h ▸ hzW1)
      have hzv : z ≠ v₀ := fun h ↦ hR_path.reverse.start_notMem_tail_support (h ▸ hzR)
      have hzR' : z ∈ R.support := by simpa using List.mem_of_mem_tail hzR
      have hzW1' : z ∈ W₁.support := List.mem_of_mem_tail hzW1
      rw [Walk.mem_support_append_iff, Walk.mem_support_append_iff,
        Walk.support_reverse, List.mem_reverse] at hzW1'
      rcases hzW1' with hzP | hzS | hzQ
      · exact hzu (hRP_inter z hzR' hzP)
      · exact hRS_inter z hzR' hzS
      · exact hzv (hRQ_inter z hzR' hzQ)
    · rw [Walk.length_append, Walk.length_append, Walk.length_reverse, hP_len, hQ_len]
      omega
  let C : SimpleCycle H := SimpleCycle.ofWalk W hW_cyc
  let F : Finset (Sym2 U) := (P.edges ++ Q.edges).toFinset
  have hu_ne_p : u₀ ≠ p := fun h ↦ by
    have h0 : H.dist u₀ p = 0 := h ▸ H.dist_self
    have hk0 : H.dist u₀ p = k := by rw [← hP_geo, hP_len]
    omega
  have hv_ne_q : v₀ ≠ q := fun h ↦ by
    have h0 : H.dist v₀ q = 0 := h ▸ H.dist_self
    have hk0 : H.dist v₀ q = k := by rw [← hQ_geo, hQ_len]
    omega
  have hP_arc : IsCycleArc C P :=
    isArc_of_subwalk_edges hW_cyc hP_geo.isPath hu_ne_p fun e he ↦ by simp [W, W₁, he]
  have hQ_arc : IsCycleArc C Q :=
    isArc_of_subwalk_edges hW_cyc hQ_geo.isPath hv_ne_q fun e he ↦ by simp [W, W₁, SQ, he]
  have hPQ_disj : List.Disjoint P.edges Q.edges :=
    disjoint_edges_of_inter_eq (fun z hzP hzQ ↦ (hPQ_inter z hzP hzQ).1)
  have hF_mem : ∀ e : Sym2 U, e ∈ F ↔ e ∈ P.edges ∨ e ∈ Q.edges := fun e ↦ by simp [F]
  have hF_card : F.card = 2 * k := by
    have hnd : (P.edges ++ Q.edges).Nodup :=
      List.nodup_append.mpr ⟨hP_geo.isPath.isTrail.edges_nodup, hQ_geo.isPath.isTrail.edges_nodup,
        fun e heP e' heQ heq ↦ hPQ_disj heP (heq ▸ heQ)⟩
    rw [show F = (P.edges ++ Q.edges).toFinset from rfl, List.toFinset_card_of_nodup hnd,
      List.length_append, P.length_edges, Q.length_edges, hP_len, hQ_len]
    omega
  have hgeo_cyc : IsGeodesicLoadedCycle H C F :=
    bridge_isGeodesicLoadedCycle hconn hk_le_i1 hk_le_i2 hi₁₂ hu₀ hdist hW_cyc hF_mem hP_arc hQ_arc
      hP_geo hP_len hQ_geo hQ_len hR_path hS_path hR_layer hP_dist hQ_dist hS_dist hPQ_inter
      hPS_inter hSQ_inter hRP_inter hRQ_inter hRS_inter
  exact ⟨C, F, u₀, p, v₀, q, P, Q, hP_geo, hQ_geo, hP_len, hQ_len,
    hP_arc, hQ_arc, hPQ_disj, hF_mem, hF_card, hgeo_cyc⟩

private lemma exists_isGeodesicLoadedCycle_of_isometric_embedding {U : Type*} {V : Type*}
    {H : SimpleGraph U} {G : SimpleGraph V} (f : H ↪g G)
    (hiso : ∀ x y : U, H.edist x y = G.edist (f x) (f y)) {k : ℕ}
    (hH : ∃ (C : SimpleCycle H) (F : Finset (Sym2 U)) (u p v q : U) (P : H.Walk u p)
      (Q : H.Walk v q),
      P.IsGeodesic ∧ Q.IsGeodesic ∧ P.length = k ∧ Q.length = k ∧
        IsCycleArc C P ∧ IsCycleArc C Q ∧ List.Disjoint P.edges Q.edges ∧
        (∀ e : Sym2 U, e ∈ F ↔ e ∈ P.edges ∨ e ∈ Q.edges) ∧ F.card = 2 * k ∧
        IsGeodesicLoadedCycle H C F) :
    ∃ (C : SimpleCycle G) (F : Finset (Sym2 V)) (u p v q : V) (P : G.Walk u p)
      (Q : G.Walk v q),
      P.IsGeodesic ∧ Q.IsGeodesic ∧ P.length = k ∧ Q.length = k ∧
        IsCycleArc C P ∧ IsCycleArc C Q ∧ List.Disjoint P.edges Q.edges ∧
        (∀ e : Sym2 V, e ∈ F ↔ e ∈ P.edges ∨ e ∈ Q.edges) ∧ F.card = 2 * k ∧
        IsGeodesicLoadedCycle G C F := by
  classical
  obtain ⟨C', F', u', p', v', q', P', Q', hP'_geo, hQ'_geo, hP'_len, hQ'_len,
    hP'_arc, hQ'_arc, hPQ'_disj, hF'_mem, hF'_card, hgeo'⟩ := hH
  obtain ⟨a', w', hw', hC'_eq⟩ := C'.exists_ofWalk_eq
  subst hC'_eq
  let W : G.Walk (f a') (f a') := w'.map f.toHom
  have hW : W.IsCycle := hw'.map f.injective
  let C : SimpleCycle G := SimpleCycle.ofWalk W hW
  let P : G.Walk (f u') (f p') := P'.map f.toHom
  let Q : G.Walk (f v') (f q') := Q'.map f.toHom
  let F : Finset (Sym2 V) := F'.image (Sym2.map f)
  have hdist_eq : ∀ {x' y' : U}, H.Reachable x' y' → H.dist x' y' = G.dist (f x') (f y') := by
    intro x' y' hr
    have hrG : G.Reachable (f x') (f y') := hr.map f.toHom
    have hed : (H.dist x' y' : ℕ∞) = (G.dist (f x') (f y') : ℕ∞) := by
      rw [hr.coe_dist_eq_edist, hiso, hrG.coe_dist_eq_edist]
    exact Nat.cast_injective hed
  have hP_geo : P.IsGeodesic := by
    rw [Walk.isGeodesic_iff, Walk.length_map, hP'_geo]
    exact hdist_eq ⟨P'⟩
  have hQ_geo : Q.IsGeodesic := by
    rw [Walk.isGeodesic_iff, Walk.length_map, hQ'_geo]
    exact hdist_eq ⟨Q'⟩
  have hP_len : P.length = k := by rw [Walk.length_map, hP'_len]
  have hQ_len : Q.length = k := by rw [Walk.length_map, hQ'_len]
  have hmap_arc : ∀ {x' y' : U} {T' : H.Walk x' y'},
      IsCycleArc (SimpleCycle.ofWalk w' hw') T' → IsCycleArc C (T'.map f.toHom) := by
    intro x' y' T' hT'
    refine isCycleArc_iff.mpr ⟨hT'.isPath.map f.injective, f.injective.ne hT'.ne, fun e he ↦ ?_⟩
    rw [Walk.edges_map, List.mem_map] at he
    obtain ⟨e', he', rfl⟩ := he
    rw [SimpleCycle.mem_edges_ofWalk_iff, Walk.edges_map, List.mem_map]
    exact ⟨e', (SimpleCycle.mem_edges_ofWalk_iff w' hw' e').mp (hT'.mem_edges he'), rfl⟩
  have hP_arc : IsCycleArc C P := hmap_arc hP'_arc
  have hQ_arc : IsCycleArc C Q := hmap_arc hQ'_arc
  have hPQ_disj : List.Disjoint P.edges Q.edges := by
    intro e heP heQ
    rw [Walk.edges_map, List.mem_map] at heP heQ
    obtain ⟨e₁, he₁, rfl⟩ := heP
    obtain ⟨e₂, he₂, heq⟩ := heQ
    exact hPQ'_disj he₁ ((Sym2.map.injective f.injective heq) ▸ he₂)
  have hF_mem : ∀ e : Sym2 V, e ∈ F ↔ e ∈ P.edges ∨ e ∈ Q.edges := by
    intro e
    simp only [F, Finset.mem_image, hF'_mem, P, Q, Walk.edges_map, List.mem_map]
    refine ⟨?_, ?_⟩
    · rintro ⟨e', heP | heQ, rfl⟩
      · exact Or.inl ⟨e', heP, rfl⟩
      · exact Or.inr ⟨e', heQ, rfl⟩
    · rintro (⟨e', heP, rfl⟩ | ⟨e', heQ, rfl⟩)
      · exact ⟨e', Or.inl heP, rfl⟩
      · exact ⟨e', Or.inr heQ, rfl⟩
  have hF_card : F.card = 2 * k := by
    rw [Finset.card_image_of_injective F' (Sym2.map.injective f.injective), hF'_card]
  have hgeo_cyc : IsGeodesicLoadedCycle G C F := by
    rw [isGeodesicLoadedCycle_iff_dist]
    refine ⟨fun e he ↦ ?_, fun x hx y hy ↦ ?_⟩
    · rcases (hF_mem e).mp he with heP | heQ
      · exact hP_arc.mem_edges heP
      · exact hQ_arc.mem_edges heQ
    · by_cases hxy : x = y
      · subst hxy; simp
      · have hxW : x ∈ W.support := (mem_cycleVerts_ofWalk_iff W hW).mp hx
        have hyW : y ∈ W.support := (mem_cycleVerts_ofWalk_iff W hW).mp hy
        rw [Walk.support_map, List.mem_map] at hxW hyW
        obtain ⟨x', hx', rfl⟩ := hxW
        obtain ⟨y', hy', rfl⟩ := hyW
        have hxy' : x' ≠ y' := fun h ↦ hxy (congrArg f h)
        have hx'C : x' ∈ cycleVerts (SimpleCycle.ofWalk w' hw') :=
          (mem_cycleVerts_ofWalk_iff w' hw').mpr hx'
        have hy'C : y' ∈ cycleVerts (SimpleCycle.ofWalk w' hw') :=
          (mem_cycleVerts_ofWalk_iff w' hw').mpr hy'
        have hle' := (isGeodesicLoadedCycle_iff_dist.mp hgeo').2 x' hx'C y' hy'C
        obtain ⟨T₁', T₂', hT₁', hT₂', _, _, _, _, _, huniq⟩ :=
          exists_compl_arc (SimpleCycle.ofWalk w' hw') hx'C hy'C hxy'
        rw [loadedCycleDist_eq_min_of_arcs _ F' hT₁' hT₂' huniq] at hle'
        have hex_arc : ∃ T' : H.Walk x' y', IsCycleArc (SimpleCycle.ofWalk w' hw') T' ∧
            ({e : Sym2 U | e ∈ T'.edges} ∩ (F' : Set (Sym2 U))).ncard ≤ H.dist x' y' := by
          by_cases h1 : ({e : Sym2 U | e ∈ T₁'.edges} ∩ (F' : Set (Sym2 U))).ncard ≤
              ({e : Sym2 U | e ∈ T₂'.edges} ∩ (F' : Set (Sym2 U))).ncard
          · exact ⟨T₁', hT₁', by omega⟩
          · exact ⟨T₂', hT₂', by omega⟩
        obtain ⟨T', hT'_arc, hT'_le⟩ := hex_arc
        let T : G.Walk (f x') (f y') := T'.map f.toHom
        have hT_arc : IsCycleArc C T := hmap_arc hT'_arc
        have hle_G := loadedCycleDist_le_ncard_of_isCycleArc F hT_arc
        have himg : {e : Sym2 V | e ∈ T.edges} ∩ (F : Set (Sym2 V)) =
            Sym2.map f '' ({e : Sym2 U | e ∈ T'.edges} ∩ (F' : Set (Sym2 U))) := by
          ext e
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_coe, Set.mem_image,
            T, F, Walk.edges_map, List.mem_map, Finset.mem_image]
          refine ⟨?_, ?_⟩
          · rintro ⟨⟨e₁, he₁, rfl⟩, ⟨e₂, he₂, heq⟩⟩
            exact ⟨e₁, ⟨he₁, (Sym2.map.injective f.injective heq) ▸ he₂⟩, rfl⟩
          · rintro ⟨e', ⟨he', heF'⟩, rfl⟩
            exact ⟨⟨e', he', rfl⟩, ⟨e', heF', rfl⟩⟩
        rw [himg, Set.ncard_image_of_injective _ (Sym2.map.injective f.injective)] at hle_G
        exact hle_G.trans (hT'_le.trans (hdist_eq ⟨T'⟩).le)
  exact ⟨C, F, f u', f p', f v', f q', P, Q, hP_geo, hQ_geo, hP_len, hQ_len,
    hP_arc, hQ_arc, hPQ_disj, hF_mem, hF_card, hgeo_cyc⟩

/-- Core `\label{mainthm3}` construction on any connected graph `H : SimpleGraph U` (`U : Type u`):
for every `d : ℕ` with `2 ≤ d` and `(d : ℕ∞) ≤ H.odw`, setting `k = d / 2 ≥ 1`, there exist a
simple cycle `C`, edge-disjoint geodesic paths `P : H.Walk u p` and `Q : H.Walk v q` of length `k`
along `C`, and load `F = E(P) ∪ E(Q)` with `F.card = 2 * k` such that `(C, F)` is a geodesic
loaded cycle in `H`. -/
theorem exists_isGeodesicLoadedCycle_of_le_odw_of_connected {U : Type u} {H : SimpleGraph U}
    (hconn : H.Connected) {d : ℕ} (hd2 : 2 ≤ d) (hodw : (d : ℕ∞) ≤ H.odw) :
    ∃ (C : SimpleCycle H) (F : Finset (Sym2 U)) (u p v q : U) (P : H.Walk u p)
      (Q : H.Walk v q),
      P.IsGeodesic ∧ Q.IsGeodesic ∧ P.length = d / 2 ∧ Q.length = d / 2 ∧
        IsCycleArc C P ∧ IsCycleArc C Q ∧ List.Disjoint P.edges Q.edges ∧
        (∀ e : Sym2 U, e ∈ F ↔ e ∈ P.edges ∨ e ∈ Q.edges) ∧ F.card = 2 * (d / 2) ∧
        IsGeodesicLoadedCycle H C F := by
  classical
  let k : ℕ := d / 2
  have hk : 1 ≤ k := by omega
  have h2k_le : (2 * k : ℕ) ≤ d := by omega
  obtain ⟨r⟩ := hconn.nonempty
  have hTD := isTreeDecomposition_bfsBag hconn r
  have hodw_le : H.odw ≤ H.outerDiameter (bfsBag H r) :=
    odw_le_iff.mpr ⟨BFSLayerComponent H r, bfsTree H r, bfsBag H r, hTD, le_rfl⟩
  have h2k_outer : ((2 * k : ℕ) : ℕ∞) ≤ H.outerDiameter (bfsBag H r) :=
    (Nat.cast_le.mpr h2k_le).trans (hodw.trans hodw_le)
  have hlt_outer : ((2 * k - 1 : ℕ) : ℕ∞) <
      ⨆ (t : BFSLayerComponent H r) (u : bfsBag H r t) (v : bfsBag H r t), H.edist u.1 v.1 := by
    have hlt_nat : (2 * k - 1 : ℕ) < 2 * k := by omega
    exact (Nat.cast_lt.mpr hlt_nat).trans_le (h2k_outer.trans_eq (H.outerDiameter_def (bfsBag H r)))
  obtain ⟨t, hlt1⟩ := lt_iSup_iff.mp hlt_outer
  obtain ⟨⟨u, hu⟩, hlt2⟩ := lt_iSup_iff.mp hlt1
  obtain ⟨⟨v, hv⟩, hed⟩ := lt_iSup_iff.mp hlt2
  have hdist_uv : 2 * k ≤ H.dist u v := by
    rw [← (hconn u v).coe_dist_eq_edist, Nat.cast_lt] at hed
    omega
  have walk_same_layer : ∀ {s : BFSLayerComponent H r} {a b : U},
      a ∈ s.layerSet → b ∈ s.layerSet → 2 * k ≤ H.dist a b →
      ∃ (C : SimpleCycle H) (F : Finset (Sym2 U)) (u₀ p₀ v₀ q₀ : U) (P : H.Walk u₀ p₀)
        (Q : H.Walk v₀ q₀),
        P.IsGeodesic ∧ Q.IsGeodesic ∧ P.length = k ∧ Q.length = k ∧
          IsCycleArc C P ∧ IsCycleArc C Q ∧ List.Disjoint P.edges Q.edges ∧
          (∀ e : Sym2 U, e ∈ F ↔ e ∈ P.edges ∨ e ∈ Q.edges) ∧ F.card = 2 * k ∧
          IsGeodesicLoadedCycle H C F := by
    intro s a b ha hb hdist_ab
    obtain ⟨ha_ge, hb_ge, ⟨w⟩⟩ := BFSLayerComponent.reachable_induce_of_mem_layerSet ha hb
    let ι : H.induce {x : U | s.level ≤ H.dist r x} →g H :=
      { toFun := Subtype.val, map_rel' := id }
    let R : H.Walk a b := w.toPath.val.map ι
    have hR_path : R.IsPath := w.toPath.property.map Subtype.coe_injective
    have hR_layer : ∀ z ∈ R.support, z ≠ a → s.level ≤ H.dist r z := by
      intro z hz _
      rw [Walk.support_map, List.mem_map] at hz
      obtain ⟨z', _, rfl⟩ := hz
      exact z'.2
    exact exists_isGeodesicLoadedCycle_of_bridge hconn r hk le_rfl (Nat.le_succ _)
      (BFSLayerComponent.dist_eq_of_mem_layerSet ha)
      (BFSLayerComponent.dist_eq_of_mem_layerSet hb) hdist_ab R hR_path hR_layer
  have walk_cross_layer : ∀ {s : BFSLayerComponent H r} (hs : 0 < s.level) {a b w₀ : U},
      a ∈ s.parent.layerSet → w₀ ∈ s.layerSet → H.Adj a w₀ → b ∈ s.layerSet →
      2 * k ≤ H.dist a b →
      ∃ (C : SimpleCycle H) (F : Finset (Sym2 U)) (u₀ p₀ v₀ q₀ : U) (P : H.Walk u₀ p₀)
        (Q : H.Walk v₀ q₀),
        P.IsGeodesic ∧ Q.IsGeodesic ∧ P.length = k ∧ Q.length = k ∧
          IsCycleArc C P ∧ IsCycleArc C Q ∧ List.Disjoint P.edges Q.edges ∧
          (∀ e : Sym2 U, e ∈ F ↔ e ∈ P.edges ∨ e ∈ Q.edges) ∧ F.card = 2 * k ∧
          IsGeodesicLoadedCycle H C F := by
    intro s hs a b w₀ ha hw₀ hadj hb hdist_ab
    obtain ⟨hw₀_ge, hb_ge, ⟨w⟩⟩ := BFSLayerComponent.reachable_induce_of_mem_layerSet hw₀ hb
    let ι : H.induce {x : U | s.level ≤ H.dist r x} →g H :=
      { toFun := Subtype.val, map_rel' := id }
    let R' : H.Walk w₀ b := w.toPath.val.map ι
    have hR'_path : R'.IsPath := w.toPath.property.map Subtype.coe_injective
    have hR'_layer : ∀ z ∈ R'.support, s.level ≤ H.dist r z := by
      intro z hz
      rw [Walk.support_map, List.mem_map] at hz
      obtain ⟨z', _, rfl⟩ := hz
      exact z'.2
    have ha_notMem : a ∉ R'.support := by
      intro hm
      have hge := hR'_layer a hm
      have ha_dist : H.dist r a = s.level - 1 :=
        (BFSLayerComponent.dist_eq_of_mem_layerSet ha).trans s.parent_level
      omega
    let R : H.Walk a b := Walk.cons hadj R'
    have hR_path : R.IsPath := (Walk.cons_isPath_iff hadj R').mpr ⟨hR'_path, ha_notMem⟩
    have hR_layer : ∀ z ∈ R.support, z ≠ a → s.level ≤ H.dist r z := by
      intro z hz hza
      rw [Walk.support_cons, List.mem_cons] at hz
      exact hR'_layer z (hz.resolve_left hza)
    exact exists_isGeodesicLoadedCycle_of_bridge hconn r hk (Nat.sub_le s.level 1) (by omega)
      ((BFSLayerComponent.dist_eq_of_mem_layerSet ha).trans s.parent_level)
      (BFSLayerComponent.dist_eq_of_mem_layerSet hb) hdist_ab R hR_path hR_layer
  rcases mem_bfsBag_iff.mp hu with hu_layer | ⟨ht_pos, hu_par, w₁, hw₁, hadj₁⟩ <;>
    rcases mem_bfsBag_iff.mp hv with hv_layer | ⟨ht_pos', hv_par, w₂, hw₂, hadj₂⟩
  · exact walk_same_layer hu_layer hv_layer hdist_uv
  · rw [H.dist_comm] at hdist_uv
    exact walk_cross_layer ht_pos' hv_par hw₂ hadj₂ hu_layer hdist_uv
  · exact walk_cross_layer ht_pos hu_par hw₁ hadj₁ hv_layer hdist_uv
  · exact walk_same_layer hu_par hv_par hdist_uv

/-- General `\label{mainthm3}` construction on an arbitrary simple graph `G : SimpleGraph V`
(`V : Type u`): for every `d : ℕ` with `2 ≤ d` and `(d : ℕ∞) ≤ G.odw`, setting `k = d / 2 ≥ 1`,
there exist a simple cycle `C`, edge-disjoint geodesic paths `P : G.Walk u p` and
`Q : G.Walk v q` of length `k` along `C`, and load `F = E(P) ∪ E(Q)` with `F.card = 2 * k` such
that `(C, F)` is a geodesic loaded cycle in `G`. -/
theorem exists_isGeodesicLoadedCycle_of_le_odw {V : Type u} {G : SimpleGraph V} {d : ℕ}
    (hd2 : 2 ≤ d) (hodw : (d : ℕ∞) ≤ G.odw) :
    ∃ (C : SimpleCycle G) (F : Finset (Sym2 V)) (u p v q : V) (P : G.Walk u p)
      (Q : G.Walk v q),
      P.IsGeodesic ∧ Q.IsGeodesic ∧ P.length = d / 2 ∧ Q.length = d / 2 ∧
        IsCycleArc C P ∧ IsCycleArc C Q ∧ List.Disjoint P.edges Q.edges ∧
        (∀ e : Sym2 V, e ∈ F ↔ e ∈ P.edges ∨ e ∈ Q.edges) ∧ F.card = 2 * (d / 2) ∧
        IsGeodesicLoadedCycle G C F := by
  have hlt : ((d - 1 : ℕ) : ℕ∞) <
      ⨆ C : G.ConnectedComponent, C.toSimpleGraph.odw := by
    have hlt_nat : (d - 1 : ℕ) < d := by omega
    exact (Nat.cast_lt.mpr hlt_nat).trans_le
      (hodw.trans_eq G.odw_eq_iSup_connectedComponent)
  obtain ⟨C, hC_lt⟩ := lt_iSup_iff.mp hlt
  have hC_le : (d : ℕ∞) ≤ C.toSimpleGraph.odw := by
    cases h : C.toSimpleGraph.odw with
    | top => exact le_top
    | coe m =>
      rw [h, Nat.cast_lt] at hC_lt
      exact Nat.cast_le.mpr (by omega)
  exact exists_isGeodesicLoadedCycle_of_isometric_embedding
    (Embedding.induce C.supp) C.edist_toSimpleGraph
    (exists_isGeodesicLoadedCycle_of_le_odw_of_connected C.connected_toSimpleGraph hd2 hC_le)

/-- For every simple graph `G` and natural number `d : ℕ` with `(d : ℕ∞) ≤ G.odw`, we have
`2 * (d / 2) ≤ glc G`. -/
theorem two_mul_div_two_le_glc_of_le_odw {V : Type u} {G : SimpleGraph V} {d : ℕ}
    (hodw : (d : ℕ∞) ≤ G.odw) :
    ((2 * (d / 2) : ℕ) : ℕ∞) ≤ glc G := by
  by_cases hd2 : 2 ≤ d
  · obtain ⟨C, F, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcard, hgeo⟩ :=
      exists_isGeodesicLoadedCycle_of_le_odw hd2 hodw
    have hle := le_glc_of_isGeodesicLoadedCycle hgeo
    rwa [hcard] at hle
  · have h0 : d / 2 = 0 := by omega
    rw [h0, mul_zero, Nat.cast_zero]
    exact bot_le

/-- If `G.odw = ⊤`, then `glc G = ⊤`. -/
theorem glc_eq_top_of_odw_eq_top {V : Type u} {G : SimpleGraph V} (h : G.odw = ⊤) :
    glc G = ⊤ := by
  by_contra hne
  have hle := two_mul_div_two_le_glc_of_le_odw (G := G) (d := 2 * ((glc G).toNat + 1)) (h ▸ le_top)
  have hcoe : (((glc G).toNat : ℕ) : ℕ∞) = glc G := ENat.natCast_toNat hne
  have hle' : ((2 * ((glc G).toNat + 1) : ℕ) : ℕ∞) ≤ glc G := by
    simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using hle
  have hnat : 2 * ((glc G).toNat + 1) ≤ (glc G).toNat :=
    Nat.cast_le.mp (hle'.trans_eq hcoe.symm)
  omega

/-- For any graph `G` with finite outer diameter-width `G.odw ≠ ⊤`,
`2 * (G.odw.toNat / 2) ≤ glc G`. -/
theorem two_mul_odw_toNat_div_two_le_glc {V : Type u} {G : SimpleGraph V} (h : G.odw ≠ ⊤) :
    ((2 * (G.odw.toNat / 2) : ℕ) : ℕ∞) ≤ glc G :=
  two_mul_div_two_le_glc_of_le_odw (ENat.natCast_toNat h).le

/-- Full constructive statement of `\label{mainthm3}`: if `G` contains a cycle and has finite
outer diameter-width `G.odw ≠ ⊤`, then there exist a cycle `C` of `G` and two edge-disjoint
geodesic paths `P, Q` along `C` of length `G.odw.toNat / 2` such that `(C, E(P) ∪ E(Q))` is a
geodesic loaded cycle in `G`. -/
theorem exists_isGeodesicLoadedCycle_odw_div_two {V : Type u} {G : SimpleGraph V}
    (hcyc : ¬ G.IsAcyclic) (hfin : G.odw ≠ ⊤) :
    ∃ (C : SimpleCycle G) (F : Finset (Sym2 V)) (u p v q : V) (P : G.Walk u p)
      (Q : G.Walk v q),
      P.IsGeodesic ∧ Q.IsGeodesic ∧
        P.length = G.odw.toNat / 2 ∧ Q.length = G.odw.toNat / 2 ∧
        (∀ w ∈ P.support, w ∈ cycleVerts C) ∧ (∀ w ∈ Q.support, w ∈ cycleVerts C) ∧
        (∀ e ∈ P.edges, e ∈ C.edges) ∧ (∀ e ∈ Q.edges, e ∈ C.edges) ∧
        List.Disjoint P.edges Q.edges ∧
        (∀ e : Sym2 V, e ∈ F ↔ e ∈ P.edges ∨ e ∈ Q.edges) ∧
        F.card = 2 * (G.odw.toNat / 2) ∧ IsGeodesicLoadedCycle G C F := by
  by_cases hd2 : 2 ≤ G.odw.toNat
  · obtain ⟨C, F, u, p, v, q, P, Q, hP_geo, hQ_geo, hP_len, hQ_len, hP_arc, hQ_arc,
      hPQ_disj, hF_mem, hF_card, hgeo⟩ :=
      exists_isGeodesicLoadedCycle_of_le_odw hd2 (ENat.natCast_toNat hfin).le
    exact ⟨C, F, u, p, v, q, P, Q, hP_geo, hQ_geo, hP_len, hQ_len,
      fun _ hw ↦ hP_arc.support_subset_cycleVerts hw,
      fun _ hw ↦ hQ_arc.support_subset_cycleVerts hw,
      fun _ h ↦ hP_arc.mem_edges h, fun _ h ↦ hQ_arc.mem_edges h,
      hPQ_disj, hF_mem, hF_card, hgeo⟩
  · have hdiv : G.odw.toNat / 2 = 0 := by omega
    rw [IsAcyclic] at hcyc
    push Not at hcyc
    obtain ⟨u, w, hw⟩ := hcyc
    let C : SimpleCycle G := SimpleCycle.ofWalk w hw
    have huC : u ∈ cycleVerts C := (mem_cycleVerts_ofWalk_iff w hw).mpr w.start_mem_support
    refine ⟨C, ∅, u, u, u, u, Walk.nil, Walk.nil, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Walk.isGeodesic_iff]
    · simp [Walk.isGeodesic_iff]
    · simp [hdiv]
    · simp [hdiv]
    · intro x hx; simp only [Walk.support_nil, List.mem_singleton] at hx; exact hx ▸ huC
    · intro x hx; simp only [Walk.support_nil, List.mem_singleton] at hx; exact hx ▸ huC
    · intro e he; simp at he
    · intro e he; simp at he
    · simp
    · intro e; simp
    · simp [hdiv]
    · exact isGeodesicLoadedCycle_empty C

/-- Lower-bound half of `\label{mainthm}`: `G.odw ≤ glc G + 1` for every simple graph `G`. -/
theorem odw_le_glc_add_one {V : Type u} (G : SimpleGraph V) : G.odw ≤ glc G + 1 := by
  by_cases htop : G.odw = ⊤
  · rw [glc_eq_top_of_odw_eq_top htop]
    exact le_top
  · have hle := two_mul_odw_toNat_div_two_le_glc htop
    have hcoe : ((G.odw.toNat : ℕ) : ℕ∞) = G.odw := ENat.natCast_toNat htop
    calc G.odw = ((G.odw.toNat : ℕ) : ℕ∞) := hcoe.symm
      _ ≤ ((2 * (G.odw.toNat / 2) + 1 : ℕ) : ℕ∞) := Nat.cast_le.mpr (by omega)
      _ = ((2 * (G.odw.toNat / 2) : ℕ) : ℕ∞) + 1 := by simp
      _ ≤ glc G + 1 := add_le_add_left hle 1

/-- Lower-bound half of `\label{mainthm}` in subtracted form: `G.odw - 1 ≤ glc G` in `ℕ∞`. -/
theorem odw_sub_one_le_glc {V : Type u} (G : SimpleGraph V) : G.odw - 1 ≤ glc G :=
  tsub_le_iff_right.mpr (odw_le_glc_add_one G)

end MainTheoremThreeCore

/-! ### 2. Full Main Theorem -/

section MainTheoremCombined

/-- Full `\label{mainthm}` additive form: for every simple graph `G`,
`G.odw ≤ glc G + 1 ∧ glc G ≤ 3 * G.odw`. -/
theorem odw_le_glc_add_one_and_glc_le_three_mul_odw {V : Type u} (G : SimpleGraph V) :
    G.odw ≤ glc G + 1 ∧ glc G ≤ 3 * G.odw :=
  ⟨odw_le_glc_add_one G, glc_le_three_mul_odw G⟩

/-- Full `\label{mainthm}` subtracted form: for every simple graph `G`,
`G.odw - 1 ≤ glc G ∧ glc G ≤ 3 * G.odw`. -/
theorem odw_sub_one_le_glc_and_glc_le_three_mul_odw {V : Type u} (G : SimpleGraph V) :
    G.odw - 1 ≤ glc G ∧ glc G ≤ 3 * G.odw :=
  ⟨odw_sub_one_le_glc G, glc_le_three_mul_odw G⟩

/-- Qualitative finiteness equivalence from `\label{mainthm}`: `G` has finite outer diameter-width
iff `glc G` is finite. -/
theorem odw_ne_top_iff_glc_ne_top {V : Type u} (G : SimpleGraph V) :
    G.odw ≠ ⊤ ↔ glc G ≠ ⊤ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have htop : (3 : ℕ∞) * G.odw ≠ ⊤ := WithTop.mul_ne_top WithTop.coe_ne_top h
    exact ne_top_of_le_ne_top htop (glc_le_three_mul_odw G)
  · have htop : glc G + 1 ≠ ⊤ := WithTop.add_ne_top.mpr ⟨h, WithTop.coe_ne_top⟩
    exact ne_top_of_le_ne_top htop (odw_le_glc_add_one G)

end MainTheoremCombined

/-! ### 3. Concrete `[Nontrivial]` Witnesses -/

section MainTheoremWitnesses

/-- Positive tight-equality witness on `Fin 3`: the path graph `pathGraph 3` is a nontrivial tree,
so `(pathGraph 3).odw = 1`, `glc (pathGraph 3) = 0`, and `(pathGraph 3).odw = glc (pathGraph 3) + 1`
realizes equality in `Papers.arxiv_2306_13282.odw_le_glc_add_one`. -/
theorem mainthm_tight_pathGraph_three :
    (pathGraph 3).odw = 1 ∧ glc (pathGraph 3) = 0 ∧
      (pathGraph 3).odw = glc (pathGraph 3) + 1 := by
  have htree : (pathGraph 3).IsTree := isTree_pathGraph.mpr (by omega)
  have hodw : (pathGraph 3).odw = 1 := htree.odw_eq_one
  have hglc : glc (pathGraph 3) = 0 := glc_eq_zero_of_isAcyclic htree.isAcyclic
  exact ⟨hodw, hglc, by rw [hodw, hglc]; simp⟩

/-- Positive nontrivial witness on `Fin 4`: `cycleGraph 4` has `(cycleGraph 4).odw = 2`,
`2 ≤ glc (cycleGraph 4)`, `¬ (cycleGraph 4).IsAcyclic`, and
`¬ (cycleGraph 4).HasOuterDiameterWidthLe 1`. -/
theorem mainthm_witness_cycleGraph_four :
    (cycleGraph 4).odw = 2 ∧ (2 : ℕ∞) ≤ glc (cycleGraph 4) ∧
      ¬ (cycleGraph 4).IsAcyclic ∧ ¬ (cycleGraph 4).HasOuterDiameterWidthLe 1 := by
  have hodw : (cycleGraph 4).odw = 2 := odw_cycleGraph_four
  have hglc : (2 : ℕ∞) ≤ glc (cycleGraph 4) := by
    have h := two_mul_div_two_le_glc_of_le_odw (G := cycleGraph 4) (d := 2)
      (by rw [hodw]; norm_num)
    simpa using h
  have hnot_acyc : ¬ (cycleGraph 4).IsAcyclic := by
    intro hacyc
    have h0 := glc_eq_zero_of_isAcyclic hacyc
    rw [h0] at hglc
    exact absurd hglc (by decide)
  exact ⟨hodw, hglc, hnot_acyc, exists_nontrivial_hasOuterDiameterWidthLe_and_not.2⟩

/-- Negative witness on `Fin 3`: the edgeless graph `(⊥ : SimpleGraph (Fin 3))` is acyclic and
satisfies `(⊥ : SimpleGraph (Fin 3)).odw = 0` and `glc (⊥ : SimpleGraph (Fin 3)) = 0`. -/
theorem mainthm_witness_bot_fin_three :
    (⊥ : SimpleGraph (Fin 3)).odw = 0 ∧ glc (⊥ : SimpleGraph (Fin 3)) = 0 ∧
      (⊥ : SimpleGraph (Fin 3)).IsAcyclic :=
  ⟨odw_eq_zero_iff.mpr rfl, glc_eq_zero_of_isAcyclic isAcyclic_bot, isAcyclic_bot⟩

end MainTheoremWitnesses

end Papers.arxiv_2306_13282
