module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akihiro Munemasa, Yuuho Tanaka, "Convex
   subgraphs and spanning trees of the square cycles", arXiv:2302.09283 (v1),
   https://arxiv.org/abs/2302.09283. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09283.StripTailsProperties

import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Window-Chain Frame Propagation and Frame-Free Convex Subgraphs

This module formalizes window-chain frame propagation, the predicate
`Papers.arxiv_2302_09283.IsNontrivialConnectedConvexSubgraph`, frame-set extremes, and the
classification of frame-free nontrivial connected spanning convex subgraphs of $C_n^2$ from
Section 3 of Akihiro Munemasa and Yuuho Tanaka, *Convex subgraphs and spanning trees of the
square cycles* (`arXiv:2302.09283v1`).

## Main declarations

- `Papers.arxiv_2302_09283.frameEdge_mem_of_windowEdge_chain`,
  `Papers.arxiv_2302_09283.image_frameEdge_subset_edgeSet_of_windowEdge_chain`: propagation of
  frame edges along alternating window chains bounded by two frame edges.
- `Papers.arxiv_2302_09283.eq_squareCycleGraph_of_frameFinset_subset`,
  `Papers.arxiv_2302_09283.isTriangleConvex_of_disjoint_frameFinset`: frame-set extremes for
  spanning subgraphs of $C_n^2$.
- `Papers.arxiv_2302_09283.IsNontrivialConnectedConvexSubgraph`,
  `Papers.arxiv_2302_09283.isNontrivialConnectedConvexSubgraph_stripGraphWithTails`: nontrivial
  connected spanning triangle-convex subgraphs of $C_n^2$ and translation invariance.
- `Papers.arxiv_2302_09283.eq_stripGraphWithTails_of_disjoint_frameFinset`: every frame-free
  nontrivial connected spanning convex subgraph of $C_n^2$ has odd $n$ and equals
  $S_{n, (n-1)/2, j}$.
- `Papers.arxiv_2302_09283.exists_frame_run`,
  `Papers.arxiv_2302_09283.forward_no_frame_of_window_chain`,
  `Papers.arxiv_2302_09283.backward_no_frame_of_window_chain`: maximal frame-run and
  no-frame-along-window-chain helpers used in the frame-containing case.

## Source correspondence

- `arXiv:2302.09283v1`, Section 3 (`\label{sec:3}`, Spanning convex subgraphs, lines 254–370):
  - Window-chain frame propagation (`\label{lem:pn}` and `\eqref{lemeq:k}`, lines 258–299):
    `frameEdge_mem_of_windowEdge_chain`, `image_frameEdge_subset_edgeSet_of_windowEdge_chain`.
  - Frame-free case (`\label{lem:2-3}`, lines 301–317):
    `eq_stripGraphWithTails_of_disjoint_frameFinset`.
  - Full frame set forces $G = C_n^2$ (line 325):
    `eq_squareCycleGraph_of_frameFinset_subset`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_09283

open SimpleGraph

/-! ### Private translation helpers and connectivity/adjacency utilities -/

private def comap_squareCycleTranslateIso_iso (n : ℕ) (G : SimpleGraph (ZMod n)) (d : ℤ) :
    G.comap (squareCycleTranslateIso n d) ≃g G where
  toEquiv := (squareCycleTranslateIso n d).toEquiv
  map_rel_iff' := Iff.rfl

private lemma comap_squareCycleTranslateIso_cancel (n : ℕ) (G : SimpleGraph (ZMod n)) (d : ℤ) :
    (G.comap (squareCycleTranslateIso n d)).comap (squareCycleTranslateIso n (-d)) = G := by
  ext u v; simp

/-- A connected graph `G` cannot have a proper nonempty vertex subset `S` closed under
adjacency. -/
theorem not_connected_of_closed_cut {V : Type*} {G : SimpleGraph V} {S : Set V}
    {u v : V} (hu : u ∈ S) (hv : v ∉ S)
    (hclosed : ∀ ⦃x y : V⦄, x ∈ S → G.Adj x y → y ∈ S) (hconn : G.Connected) : False := by
  have hwalk : ∀ {x y : V}, G.Walk x y → x ∈ S → y ∈ S := by
    intro x y p hx
    induction p with
    | nil => exact hx
    | cons hadj _ ih => exact ih (hclosed hx hadj)
  obtain ⟨p⟩ := hconn.preconnected u v
  exact hv (hwalk p hu)

/-- Any neighbor `y` of `(i : ZMod n)` in a spanning subgraph `G ≤ squareCycleGraph n` differs
from `i` by `± 1` or `± 2`, yielding the corresponding frame or window edge in `G.edgeSet`. -/
theorem adj_intCast_cases {n : ℕ} {G : SimpleGraph (ZMod n)} (hG_le : G ≤ squareCycleGraph n)
    {i : ℤ} {y : ZMod n} (hadj : G.Adj (i : ZMod n) y) :
    (y = ((i - 1 : ℤ) : ZMod n) ∧ frameEdge n (i - 1) ∈ G.edgeSet) ∨
      (y = ((i + 1 : ℤ) : ZMod n) ∧ frameEdge n i ∈ G.edgeSet) ∨
      (y = ((i - 2 : ℤ) : ZMod n) ∧ windowEdge n (i - 2) ∈ G.edgeSet) ∨
      (y = ((i + 2 : ℤ) : ZMod n) ∧ windowEdge n i ∈ G.edgeSet) := by
  have heG : s((i : ZMod n), y) ∈ G.edgeSet := by rwa [mem_edgeSet]
  rcases (squareCycleGraph_adj.mp (hG_le hadj)).2 with h | h | h | h
  · refine Or.inl ?_
    have hy : y = ((i - 1 : ℤ) : ZMod n) := by push_cast; linear_combination -h
    refine ⟨hy, ?_⟩
    rwa [frameEdge_def, sub_add_cancel, Sym2.eq_swap, ← hy]
  · refine Or.inr (Or.inr (Or.inl ?_))
    have hy : y = ((i - 2 : ℤ) : ZMod n) := by push_cast; linear_combination -h
    refine ⟨hy, ?_⟩
    rwa [windowEdge_def, sub_add_cancel, Sym2.eq_swap, ← hy]
  · refine Or.inr (Or.inl ?_)
    have hy : y = ((i + 1 : ℤ) : ZMod n) := by push_cast; linear_combination h
    refine ⟨hy, ?_⟩
    rwa [frameEdge_def, ← hy]
  · refine Or.inr (Or.inr (Or.inr ?_))
    have hy : y = ((i + 2 : ℤ) : ZMod n) := by push_cast; linear_combination h
    refine ⟨hy, ?_⟩
    rwa [windowEdge_def, ← hy]

/-! ### Window-chain frame propagation -/

private lemma frameEdge_mem_of_windowEdge_chain_nat {n : ℕ} (hn : 5 ≤ n)
    {G : SimpleGraph (ZMod n)} (hG_le : G ≤ squareCycleGraph n)
    (hG_conn : G.Connected) (hG_conv : IsTriangleConvex n G) :
    ∀ (P : ℕ) (k : ℤ), (P : ℤ) < n →
      frameEdge n (k - 1) ∈ G.edgeSet →
      (∀ m : ℤ, 0 ≤ m → m < (P : ℤ) → windowEdge n (k + 2 * m) ∈ G.edgeSet) →
      frameEdge n (k + 2 * (P : ℤ)) ∈ G.edgeSet →
      ∀ i : ℤ, 0 ≤ i → i < 2 * (P : ℤ) → frameEdge n (k + i) ∈ G.edgeSet := by
  intro P
  induction P using Nat.strong_induction_on with
  | ind P ih =>
    intro k hPn hleft hwin hright
    rcases eq_or_ne P 0 with rfl | hP0
    · intro i hi₀ hi₁; omega
    · have hP_pos : 1 ≤ P := by omega
      have h_of_even : ∀ q : ℤ, 0 ≤ q → q < (P : ℤ) →
          frameEdge n (k + 2 * q) ∈ G.edgeSet →
          ∀ i : ℤ, 0 ≤ i → i < 2 * (P : ℤ) → frameEdge n (k + i) ∈ G.edgeSet := by
        intro q hq₀ hqP he_even
        have hf_q : windowEdge n (k + 2 * q) ∈ G.edgeSet := hwin q hq₀ hqP
        have he_odd : frameEdge n (k + 2 * q + 1) ∈ G.edgeSet :=
          hG_conv.frameEdge_add_one_mem_of_frameEdge_mem_of_windowEdge_mem hn he_even hf_q
        let P₁ : ℕ := q.toNat
        have hP₁_eq : (P₁ : ℤ) = q := Int.toNat_of_nonneg hq₀
        have hleft_ih := ih P₁ (by omega) k (by omega) hleft
          (fun m hm₀ hm₁ ↦ hwin m hm₀ (by omega))
          (by rwa [hP₁_eq])
        let P₂ : ℕ := ((P : ℤ) - q - 1).toNat
        have hP₂_eq : (P₂ : ℤ) = (P : ℤ) - q - 1 := Int.toNat_of_nonneg (by omega)
        have hright_ih := ih P₂ (by omega) (k + 2 * q + 2) (by omega)
          (by simpa [show k + 2 * q + 2 - 1 = k + 2 * q + 1 by ring] using he_odd)
          (fun m hm₀ hm₁ ↦ by
            have h := hwin (q + 1 + m) (by omega) (by omega)
            simpa [show k + 2 * (q + 1 + m) = k + 2 * q + 2 + 2 * m by ring] using h)
          (by
            rw [hP₂_eq, show k + 2 * q + 2 + 2 * ((P : ℤ) - q - 1) = k + 2 * (P : ℤ) by ring]
            exact hright)
        intro i hi₀ hi₁
        rcases lt_or_ge i (2 * q) with hilt | hige
        · exact hleft_ih i hi₀ (by omega)
        · rcases eq_or_lt_of_le hige with rfl | higt
          · exact he_even
          · rcases eq_or_lt_of_le (show 2 * q + 1 ≤ i by omega) with rfl | higt2
            · rw [show k + (2 * q + 1) = k + 2 * q + 1 by ring]; exact he_odd
            · have h := hright_ih (i - (2 * q + 2)) (by omega) (by omega)
              rwa [show k + 2 * q + 2 + (i - (2 * q + 2)) = k + i by ring] at h
      classical
      by_cases hex : ∃ j : ℤ, (0 ≤ j ∧ j < 2 * (P : ℤ)) ∧ frameEdge n (k + j) ∈ G.edgeSet
      · obtain ⟨j, ⟨hj₀, hj₁⟩, hj_mem⟩ := hex
        rcases Int.even_or_odd j with ⟨q, rfl⟩ | ⟨q, rfl⟩
        · rw [show q + q = 2 * q by ring] at hj_mem
          exact h_of_even q (by omega) (by omega) hj_mem
        · have hq₀ : 0 ≤ q := by omega
          have hqP : q < (P : ℤ) := by omega
          have he_odd : frameEdge n ((k + 2 * q) + 1) ∈ G.edgeSet := by
            rwa [show (k + 2 * q) + 1 = k + (2 * q + 1) by ring]
          have he_even : frameEdge n (k + 2 * q) ∈ G.edgeSet :=
            hG_conv.frameEdge_mem_of_frameEdge_add_one_mem_of_windowEdge_mem hn
              he_odd (hwin q hq₀ hqP)
          exact h_of_even q hq₀ hqP he_even
      · exfalso
        have hno_frame : ∀ j : ℤ, 0 ≤ j → j < 2 * (P : ℤ) → frameEdge n (k + j) ∉ G.edgeSet :=
          fun j hj₀ hj₁ hmem ↦ hex ⟨j, ⟨hj₀, hj₁⟩, hmem⟩
        have hf_left : windowEdge n (k - 1) ∉ G.edgeSet := fun hf ↦ by
          have he0 := hG_conv.frameEdge_add_one_mem_of_frameEdge_mem_of_windowEdge_mem hn hleft hf
          rw [show k - 1 + 1 = k + 0 by ring] at he0
          exact hno_frame 0 (le_refl 0) (by omega) he0
        have hf_right : windowEdge n (k + 2 * (P : ℤ) - 1) ∉ G.edgeSet := fun hf ↦ by
          have hright' : frameEdge n ((k + 2 * (P : ℤ) - 1) + 1) ∈ G.edgeSet := by
            simpa [show k + 2 * (P : ℤ) - 1 + 1 = k + 2 * (P : ℤ) by ring] using hright
          have he_end := hG_conv.frameEdge_mem_of_frameEdge_add_one_mem_of_windowEdge_mem hn
            hright' hf
          rw [show k + 2 * (P : ℤ) - 1 = k + (2 * (P : ℤ) - 1) by ring] at he_end
          exact hno_frame (2 * (P : ℤ) - 1) (by omega) (by omega) he_end
        let S : Set (ZMod n) :=
          { v | ∃ m : ℤ, 0 ≤ m ∧ m < (P : ℤ) ∧ v = ((k + 2 * m + 1 : ℤ) : ZMod n) }
        have hu : ((k + 1 : ℤ) : ZMod n) ∈ S :=
          ⟨0, le_refl 0, by omega, by congr 1; ring⟩
        have hv : (k : ZMod n) ∉ S := by
          rintro ⟨m, hm₀, hmP, hkm⟩
          have hzero : ((2 * m + 1 : ℤ) : ZMod n) = 0 := by
            have hkm' : (k : ZMod n) = (k : ZMod n) + ((2 * m + 1 : ℤ) : ZMod n) := by
              simpa [Int.cast_add, add_assoc] using hkm
            linear_combination -hkm'
          rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hzero
          obtain ⟨q, hq⟩ := hzero
          have hq_eq : q = 1 := by
            rcases lt_trichotomy q 1 with hqlt | rfl | hqgt
            · nlinarith
            · rfl
            · nlinarith
          subst hq_eq
          have hfm := hwin m hm₀ hmP
          rw [show k + 2 * m = (k - 1) + (n : ℤ) by omega, windowEdge_add_natCast] at hfm
          exact hf_left hfm
        have hclosed : ∀ ⦃x y : ZMod n⦄, x ∈ S → G.Adj x y → y ∈ S := by
          rintro x y ⟨m, hm₀, hmP, rfl⟩ hadj
          rcases adj_intCast_cases hG_le hadj with
            ⟨rfl, he⟩ | ⟨rfl, he⟩ | ⟨rfl, he⟩ | ⟨rfl, he⟩
          · rw [show k + 2 * m + 1 - 1 = k + 2 * m by ring] at he
            exact False.elim (hno_frame (2 * m) (by omega) (by omega) he)
          · rw [show k + 2 * m + 1 = k + (2 * m + 1) by ring] at he
            exact False.elim (hno_frame (2 * m + 1) (by omega) (by omega) he)
          · rcases eq_or_lt_of_le hm₀ with rfl | hm_pos
            · rw [show k + 2 * 0 + 1 - 2 = k - 1 by ring] at he
              exact False.elim (hf_left he)
            · exact ⟨m - 1, by omega, by omega, by congr 1; ring⟩
          · rcases eq_or_lt_of_le (show m + 1 ≤ (P : ℤ) by omega) with hm_top | hm_lt
            · rw [show k + 2 * m + 1 = k + 2 * (P : ℤ) - 1 by omega] at he
              exact False.elim (hf_right he)
            · exact ⟨m + 1, by omega, hm_lt, by congr 1; ring⟩
        exact not_connected_of_closed_cut hu hv hclosed hG_conn

/-- For $n \ge 5$, if $G$ is a connected spanning triangle-convex subgraph of $C_n^2$ and
$0 \le p < n$ satisfies $e_{k-1}, e_{k+2p} \in E(G)$ together with $f_{k+2m} \in E(G)$ for all
$0 \le m < p$, then $e_{k+i} \in E(G)$ for all $0 \le i < 2p$. -/
theorem frameEdge_mem_of_windowEdge_chain {n : ℕ} (hn : 5 ≤ n)
    {G : SimpleGraph (ZMod n)} (hG_le : G ≤ squareCycleGraph n)
    (hG_conn : G.Connected) (hG_conv : IsTriangleConvex n G)
    {k p : ℤ} (hp₀ : 0 ≤ p) (hpn : p < n)
    (hleft : frameEdge n (k - 1) ∈ G.edgeSet)
    (hwin : ∀ m : ℤ, 0 ≤ m → m < p → windowEdge n (k + 2 * m) ∈ G.edgeSet)
    (hright : frameEdge n (k + 2 * p) ∈ G.edgeSet) :
    ∀ i : ℤ, 0 ≤ i → i < 2 * p → frameEdge n (k + i) ∈ G.edgeSet := by
  have hp_eq : ((p.toNat : ℕ) : ℤ) = p := Int.toNat_of_nonneg hp₀
  rw [← hp_eq] at hpn hwin hright ⊢
  exact frameEdge_mem_of_windowEdge_chain_nat hn hG_le hG_conn hG_conv p.toNat k
    hpn hleft hwin hright

/-- Set-inclusion formulation of frame propagation along a window chain: for $n \ge 5$ and
$0 \le p < n$, if $\{e_{k-1}, f_k, f_{k+2}, \dots, f_{k+2p-2}, e_{k+2p}\} \subseteq E(G)$ for a
connected spanning triangle-convex subgraph $G \le C_n^2$, then
$\{e_k, e_{k+1}, \dots, e_{k+2p-1}\} \subseteq E(G)$. -/
theorem image_frameEdge_subset_edgeSet_of_windowEdge_chain {n : ℕ} (hn : 5 ≤ n)
    {G : SimpleGraph (ZMod n)} (hG_le : G ≤ squareCycleGraph n)
    (hG_conn : G.Connected) (hG_conv : IsTriangleConvex n G)
    {k p : ℤ} (hp₀ : 0 ≤ p) (hpn : p < n)
    (hsub : (({frameEdge n (k - 1), frameEdge n (k + 2 * p)} ∪
      (Finset.Ico (0 : ℤ) p).image (fun m ↦ windowEdge n (k + 2 * m)) :
        Finset (Sym2 (ZMod n))) : Set (Sym2 (ZMod n))) ⊆ G.edgeSet) :
    ((Finset.Icc k (k + 2 * p - 1)).image (frameEdge n) : Set (Sym2 (ZMod n))) ⊆ G.edgeSet := by
  have hleft : frameEdge n (k - 1) ∈ G.edgeSet := hsub (by simp)
  have hright : frameEdge n (k + 2 * p) ∈ G.edgeSet := hsub (by simp)
  have hwin : ∀ m : ℤ, 0 ≤ m → m < p → windowEdge n (k + 2 * m) ∈ G.edgeSet := by
    intro m hm₀ hm₁
    refine hsub ?_
    simp only [Finset.coe_union, Finset.coe_insert, Finset.coe_singleton, Finset.coe_image,
      Set.mem_union, Set.mem_image, Finset.mem_coe, Finset.mem_Ico]
    exact Or.inr ⟨m, ⟨hm₀, hm₁⟩, rfl⟩
  have hchain := frameEdge_mem_of_windowEdge_chain hn hG_le hG_conn hG_conv hp₀ hpn
    hleft hwin hright
  rintro e he
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_Icc] at he
  obtain ⟨j, ⟨hj₀, hj₁⟩, rfl⟩ := he
  have hmem := hchain (j - k) (by omega) (by omega)
  rwa [show k + (j - k) = j by ring] at hmem

/-! ### Frame-set extremes and nontrivial connected spanning convex subgraphs -/

/-- For $n \ge 5$, if a spanning triangle-convex subgraph $G \le C_n^2$ contains all frame edges
$\mathcal{F}(n)$, then $G = C_n^2$. -/
theorem eq_squareCycleGraph_of_frameFinset_subset {n : ℕ} (hn : 5 ≤ n)
    {G : SimpleGraph (ZMod n)} (hG_le : G ≤ squareCycleGraph n)
    (hG_conv : IsTriangleConvex n G)
    (hframes : (frameFinset n : Set (Sym2 (ZMod n))) ⊆ G.edgeSet) :
    G = squareCycleGraph n := by
  refine le_antisymm hG_le (edgeSet_subset_edgeSet.mp ?_)
  rw [edgeSet_squareCycleGraph_eq_union hn]
  rintro e (hf | hw)
  · exact hframes hf
  · obtain ⟨i, rfl⟩ := (mem_windowFinset_iff hn).mp hw
    have he₀ : frameEdge n i ∈ G.edgeSet :=
      hframes ((mem_frameFinset_iff hn).mpr ⟨i, rfl⟩)
    have he₁ : frameEdge n (i + 1) ∈ G.edgeSet :=
      hframes ((mem_frameFinset_iff hn).mpr ⟨i + 1, rfl⟩)
    exact hG_conv.windowEdge_mem_of_frameEdge_mem hn he₀ he₁

/-- For $n \ge 5$, any spanning subgraph $G \le C_n^2$ whose edge set is disjoint from
$\mathcal{F}(n)$ is automatically triangle-convex. -/
theorem isTriangleConvex_of_disjoint_frameFinset {n : ℕ} (hn : 5 ≤ n)
    {G : SimpleGraph (ZMod n)} (hG_le : G ≤ squareCycleGraph n)
    (hno_frame : Disjoint (frameFinset n : Set (Sym2 (ZMod n))) G.edgeSet) :
    IsTriangleConvex n G := by
  rw [isTriangleConvex_def]
  intro i
  rw [isConvexAtTriangle_def]
  left
  have hsub : (squareCycleTriangle n i : Set (Sym2 (ZMod n))) ∩ G.edgeSet ⊆ {windowEdge n i} := by
    rintro e ⟨heT, heG⟩
    have he_sq : e ∈ (squareCycleGraph n).edgeSet := edgeSet_mono hG_le heG
    rw [edgeSet_squareCycleGraph_eq_union hn] at he_sq
    rcases he_sq with hf | _
    · exact False.elim (Set.disjoint_left.mp hno_frame hf heG)
    · simp only [Finset.mem_coe, squareCycleTriangle_def, Finset.mem_insert,
        Finset.mem_singleton] at heT
      rcases heT with rfl | rfl | rfl
      · exact False.elim (Set.disjoint_left.mp hno_frame ((mem_frameFinset_iff hn).mpr ⟨i, rfl⟩)
          heG)
      · exact False.elim (Set.disjoint_left.mp hno_frame
          ((mem_frameFinset_iff hn).mpr ⟨i + 1, rfl⟩) heG)
      · rfl
  exact (Set.ncard_le_ncard hsub (Set.finite_singleton _)).trans_eq (Set.ncard_singleton _)

/-- A graph $G$ on `ZMod n` is a nontrivial connected spanning convex subgraph of $C_n^2$ if
$G \le C_n^2$ is connected, triangle-convex, and not one of the trivial convex subgraphs ($C_n^2$,
or the window circulant graph when $n$ is odd). -/
def IsNontrivialConnectedConvexSubgraph (n : ℕ) (G : SimpleGraph (ZMod n)) : Prop :=
  G ≤ squareCycleGraph n ∧ G.Connected ∧ IsTriangleConvex n G ∧ ¬IsTrivialConvexSubgraph n G

/-- Definitional unfolding of `IsNontrivialConnectedConvexSubgraph`. -/
theorem isNontrivialConnectedConvexSubgraph_def (n : ℕ) (G : SimpleGraph (ZMod n)) :
    IsNontrivialConnectedConvexSubgraph n G ↔
      G ≤ squareCycleGraph n ∧ G.Connected ∧ IsTriangleConvex n G ∧
        ¬IsTrivialConvexSubgraph n G := by
  exact Iff.rfl

/-- Every nontrivial connected spanning convex subgraph of $C_n^2$ is a spanning subgraph of
`squareCycleGraph n`. -/
theorem IsNontrivialConnectedConvexSubgraph.le {n : ℕ} {G : SimpleGraph (ZMod n)}
    (hG : IsNontrivialConnectedConvexSubgraph n G) : G ≤ squareCycleGraph n := by
  exact hG.1

/-- Every nontrivial connected spanning convex subgraph of $C_n^2$ is connected. -/
theorem IsNontrivialConnectedConvexSubgraph.connected {n : ℕ} {G : SimpleGraph (ZMod n)}
    (hG : IsNontrivialConnectedConvexSubgraph n G) : G.Connected := by
  exact hG.2.1

/-- Every nontrivial connected spanning convex subgraph of $C_n^2$ is triangle-convex. -/
theorem IsNontrivialConnectedConvexSubgraph.isTriangleConvex {n : ℕ} {G : SimpleGraph (ZMod n)}
    (hG : IsNontrivialConnectedConvexSubgraph n G) : IsTriangleConvex n G := by
  exact hG.2.2.1

/-- No nontrivial connected spanning convex subgraph of $C_n^2$ is a trivial convex subgraph. -/
theorem IsNontrivialConnectedConvexSubgraph.not_isTrivialConvexSubgraph {n : ℕ}
    {G : SimpleGraph (ZMod n)} (hG : IsNontrivialConnectedConvexSubgraph n G) :
    ¬IsTrivialConvexSubgraph n G := by
  exact hG.2.2.2

/-- Pulling back along `squareCycleTranslateIso n d` preserves
`IsNontrivialConnectedConvexSubgraph`. -/
@[simp, grind =]
theorem isNontrivialConnectedConvexSubgraph_comap_squareCycleTranslateIso (n : ℕ)
    (G : SimpleGraph (ZMod n)) (d : ℤ) :
    IsNontrivialConnectedConvexSubgraph n (G.comap (squareCycleTranslateIso n d)) ↔
      IsNontrivialConnectedConvexSubgraph n G := by
  have hle : G.comap (squareCycleTranslateIso n d) ≤ squareCycleGraph n ↔
      G ≤ squareCycleGraph n := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h' : (G.comap (squareCycleTranslateIso n d)).comap (squareCycleTranslateIso n (-d)) ≤
          (squareCycleGraph n).comap (squareCycleTranslateIso n (-d)) := fun _ _ hadj ↦ h hadj
      rwa [comap_squareCycleTranslateIso_cancel, comap_squareCycleTranslateIso_squareCycleGraph]
        at h'
    · have h' : G.comap (squareCycleTranslateIso n d) ≤
          (squareCycleGraph n).comap (squareCycleTranslateIso n d) := fun _ _ hadj ↦ h hadj
      rwa [comap_squareCycleTranslateIso_squareCycleGraph] at h'
  have hconn : (G.comap (squareCycleTranslateIso n d)).Connected ↔ G.Connected :=
    (comap_squareCycleTranslateIso_iso n G d).connected_iff
  simp only [isNontrivialConnectedConvexSubgraph_def, hle, hconn,
    isTriangleConvex_comap_squareCycleTranslateIso,
    isTrivialConvexSubgraph_comap_squareCycleTranslateIso]

/-- Pushing forward along `squareCycleTranslateIso n d` preserves
`IsNontrivialConnectedConvexSubgraph`. -/
@[simp, grind =]
theorem isNontrivialConnectedConvexSubgraph_map_squareCycleTranslateIso (n : ℕ)
    (G : SimpleGraph (ZMod n)) (d : ℤ) :
    IsNontrivialConnectedConvexSubgraph n (G.map (squareCycleTranslateIso n d)) ↔
      IsNontrivialConnectedConvexSubgraph n G := by
  rw [map_squareCycleTranslateIso_eq_comap,
    isNontrivialConnectedConvexSubgraph_comap_squareCycleTranslateIso]

/-- For $n \ge 5$, no spanning subgraph $H \le S_{n, k, j}$ is a trivial convex subgraph of
$C_n^2$. -/
theorem not_isTrivialConvexSubgraph_of_le_stripGraphWithTails {n : ℕ} (hn : 5 ≤ n) {k j : ℤ}
    {H : SimpleGraph (ZMod n)} (hH : H ≤ stripGraphWithTails n k j) :
    ¬IsTrivialConvexSubgraph n H := by
  have hnotmem : windowEdge n j ∉ H.edgeSet := by
    intro hmem
    have hmem' : windowEdge n j ∈ (stripGraphWithTails n k j).edgeSet := edgeSet_mono hH hmem
    rw [edgeSet_stripGraphWithTails, Set.mem_sdiff, Finset.mem_coe] at hmem'
    exact hmem'.2 (by simp [escapeRoute_def])
  rw [isTrivialConvexSubgraph_def]
  rintro (hsq | ⟨_, hwin⟩)
  · exact hnotmem (hsq ▸ windowEdge_mem_edgeSet hn j)
  · rw [hwin, edgeSet_windowCycleGraph hn, Finset.mem_coe, mem_windowFinset_iff hn] at hnotmem
    exact hnotmem ⟨j, rfl⟩

/-- For $n \ge 5$ and $0 \le k \le \lceil (n - 2) / 2 \rceil$, every strip graph with tails
$S_{n, k, j}$ is a nontrivial connected spanning convex subgraph of $C_n^2$. -/
theorem isNontrivialConnectedConvexSubgraph_stripGraphWithTails {n : ℕ} (hn : 5 ≤ n) {k : ℤ}
    (hk₀ : 0 ≤ k) (hk₁ : k ≤ ⌈((n : ℚ) - 2) / 2⌉) (j : ℤ) :
    IsNontrivialConnectedConvexSubgraph n (stripGraphWithTails n k j) := by
  exact ⟨stripGraphWithTails_le n k j, connected_stripGraphWithTails hn hk₀ hk₁ j,
    isTriangleConvex_stripGraphWithTails hn hk₀ hk₁ j,
    not_isTrivialConvexSubgraph_stripGraphWithTails hn k j⟩

/-! ### Classification when $E(G)$ contains no frame edge -/

/-- For $n \ge 5$, if $G$ is a nontrivial connected spanning convex subgraph of $C_n^2$ whose edge
set contains no frame edge, then $n$ is odd and $G = S_{n, (n - 1) / 2, j}$ for some integer $j$
with $0 \le j \le n - 1$. -/
theorem eq_stripGraphWithTails_of_disjoint_frameFinset {n : ℕ} (hn : 5 ≤ n)
    {G : SimpleGraph (ZMod n)} (hG : IsNontrivialConnectedConvexSubgraph n G)
    (hno_frame : Disjoint (frameFinset n : Set (Sym2 (ZMod n))) G.edgeSet) :
    Odd n ∧ ∃ j : ℤ, 0 ≤ j ∧ j ≤ (n : ℤ) - 1 ∧
      G = stripGraphWithTails n (((n - 1) / 2 : ℕ) : ℤ) j := by
  have hne0 : NeZero n := ⟨by omega⟩
  have hsub_win_set : G.edgeSet ⊆ (windowFinset n : Set (Sym2 (ZMod n))) := by
    intro e he
    have he_sq : e ∈ (squareCycleGraph n).edgeSet := edgeSet_mono hG.le he
    rw [edgeSet_squareCycleGraph_eq_union hn] at he_sq
    rcases he_sq with hf | hw
    · exact False.elim (Set.disjoint_left.mp hno_frame hf he)
    · exact hw
  have hG_le_win : G ≤ windowCycleGraph n := by
    rw [← edgeSet_subset_edgeSet, edgeSet_windowCycleGraph hn]
    exact hsub_win_set
  have hodd : Odd n := (connected_windowCycleGraph_iff_odd hn).mp (hG.connected.mono hG_le_win)
  refine ⟨hodd, ?_⟩
  classical
  have hsub_fin : G.edgeFinset ⊆ windowFinset n := by
    rw [← Finset.coe_subset, coe_edgeFinset]
    exact hsub_win_set
  have hne_fin : G.edgeFinset ≠ windowFinset n := by
    intro heq
    apply hG.not_isTrivialConvexSubgraph
    rw [isTrivialConvexSubgraph_def]
    refine Or.inr ⟨hodd, edgeSet_inj.mp ?_⟩
    rw [← coe_edgeFinset, heq, edgeSet_windowCycleGraph hn]
  have hcard_lt : G.edgeFinset.card < n := by
    simpa only [card_windowFinset hn] using Finset.card_lt_card (ssubset_iff_subset_ne.mpr
      ⟨hsub_fin, hne_fin⟩)
  have hcard_ge : n ≤ G.edgeFinset.card + 1 := by
    have h := hG.connected.card_vert_le_card_edgeSet_add_one
    rwa [Nat.card_zmod, Nat.card_eq_fintype_card, ← edgeFinset_card] at h
  have hcard_eq : G.edgeFinset.card = n - 1 := by omega
  have hsdiff_card : (windowFinset n \ G.edgeFinset).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub_fin, card_windowFinset hn, hcard_eq]
    omega
  obtain ⟨e₀, he₀_eq⟩ := Finset.card_eq_one.mp hsdiff_card
  have he₀_mem : e₀ ∈ windowFinset n :=
    (Finset.mem_sdiff.mp (he₀_eq ▸ Finset.mem_singleton_self e₀)).1
  rw [windowFinset_def, Finset.mem_image] at he₀_mem
  obtain ⟨j, hj_mem, rfl⟩ := he₀_mem
  rw [Finset.mem_Icc] at hj_mem
  refine ⟨j, hj_mem.1, hj_mem.2, ?_⟩
  set k : ℤ := (((n - 1) / 2 : ℕ) : ℤ)
  have h2k1 : 2 * k + 1 = (n : ℤ) := by
    obtain ⟨m, hm⟩ := hodd
    omega
  have hesc_eq : (escapeRoute n k j : Set (Sym2 (ZMod n))) =
      {windowEdge n j} ∪ (frameFinset n : Set (Sym2 (ZMod n))) := by
    ext e
    simp only [escapeRoute_def, Finset.coe_union, Finset.coe_insert, Finset.coe_singleton,
      Finset.coe_image, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image,
      Finset.mem_coe, Finset.mem_Icc, mem_frameFinset_iff hn]
    have hwin_eq : windowEdge n (j + 2 * k + 1) = windowEdge n j := by
      rw [show j + 2 * k + 1 = j + (n : ℤ) by omega, windowEdge_add_natCast]
    rw [hwin_eq, or_self]
    refine or_congr_right ⟨fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩, fun ⟨i, hi⟩ ↦ ?_⟩
    have hn₀ : (0 : ℤ) < n := by omega
    refine ⟨(i - (j + 1)) % (n : ℤ) + (j + 1), ⟨?_, ?_⟩, ?_⟩
    · have := Int.emod_nonneg (i - (j + 1)) hn₀.ne'; omega
    · have := Int.emod_lt_of_pos (i - (j + 1)) hn₀; omega
    · rw [← hi]
      apply frameEdge_congr
      calc
        (((i - (j + 1)) % (n : ℤ) + (j + 1) : ℤ) : ZMod n)
            = (((i - (j + 1)) % (n : ℤ) : ℤ) : ZMod n) + ((j + 1 : ℤ) : ZMod n) := by
          push_cast; rfl
        _ = ((i - (j + 1) : ℤ) : ZMod n) + ((j + 1 : ℤ) : ZMod n) := by simp
        _ = (i : ZMod n) := by push_cast; ring
  have hG_edgeSet : G.edgeSet =
      (windowFinset n : Set (Sym2 (ZMod n))) \ {windowEdge n j} := by
    have hfin_eq : G.edgeFinset = windowFinset n \ {windowEdge n j} := by
      ext e
      have hiff : e ∈ windowFinset n \ G.edgeFinset ↔ e = windowEdge n j := by
        rw [he₀_eq, Finset.mem_singleton]
      simp only [Finset.mem_sdiff, Finset.mem_singleton] at hiff ⊢
      exact ⟨fun heG ↦ ⟨hsub_fin heG, fun heq ↦ (hiff.mpr heq).2 heG⟩,
        fun ⟨hew, hne⟩ ↦ Classical.byContradiction fun hnG ↦ hne (hiff.mp ⟨hew, hnG⟩)⟩
    simpa only [coe_edgeFinset, Finset.coe_sdiff, Finset.coe_singleton] using
      congrArg (fun s : Finset (Sym2 (ZMod n)) ↦ (s : Set (Sym2 (ZMod n)))) hfin_eq
  refine edgeSet_inj.mp ?_
  rw [hG_edgeSet, edgeSet_stripGraphWithTails, edgeSet_squareCycleGraph_eq_union hn, hesc_eq]
  have hdisj_fw := Finset.disjoint_coe.mpr (disjoint_frameFinset_windowFinset hn)
  ext e
  simp only [Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff]
  exact ⟨fun ⟨hw, hnej⟩ ↦ ⟨Or.inr hw, fun h ↦ h.elim hnej
      (fun hf ↦ Set.disjoint_left.mp hdisj_fw hf hw)⟩,
    fun ⟨hfw, hnot⟩ ↦ ⟨hfw.resolve_left (fun hf ↦ hnot (Or.inr hf)),
      fun hej ↦ hnot (Or.inl hej)⟩⟩

/-! ### Frame-run and window-chain exclusion helpers -/

/-- If `G` contains at least one frame edge but not all of `frameFinset n`, then there exists a
maximal contiguous run of `l` frame edges (`1 ≤ l ≤ n - 1`) in `G.edgeSet` bounded outside by
missing frame edges. -/
theorem exists_frame_run {n : ℕ} (hn : 5 ≤ n) {G : SimpleGraph (ZMod n)}
    (hframe : ¬Disjoint (frameFinset n : Set (Sym2 (ZMod n))) G.edgeSet)
    (hnotall : ¬(frameFinset n : Set (Sym2 (ZMod n))) ⊆ G.edgeSet) :
    ∃ (i₀ : ℤ) (l : ℕ), 1 ≤ l ∧ l ≤ n - 1 ∧
      (∀ r : ℤ, 0 ≤ r → r < (l : ℤ) → frameEdge n (i₀ + r) ∈ G.edgeSet) ∧
      frameEdge n (i₀ - 1) ∉ G.edgeSet ∧
      frameEdge n (i₀ + l) ∉ G.edgeSet := by
  obtain ⟨e_out, he_out_f, he_out_G⟩ := Set.not_subset.mp hnotall
  obtain ⟨a, rfl⟩ := (mem_frameFinset_iff hn).mp he_out_f
  obtain ⟨e_in, he_in_f, he_in_G⟩ := Set.not_disjoint_iff.mp hframe
  obtain ⟨b, rfl⟩ := (mem_frameFinset_iff hn).mp he_in_f
  have hn₀ : (0 : ℤ) < n := by omega
  let d : ℕ := ((b - a) % (n : ℤ)).toNat
  have hd_eq : (d : ℤ) = (b - a) % (n : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg (b - a) hn₀.ne')
  have had_mem : frameEdge n (a + d) ∈ G.edgeSet := by
    have hcongr : frameEdge n (a + d) = frameEdge n b := by
      apply frameEdge_congr
      calc
        ((a + (d : ℤ) : ℤ) : ZMod n) = (a : ZMod n) + (((b - a) % (n : ℤ) : ℤ) : ZMod n) := by
          rw [hd_eq]; push_cast; rfl
        _ = (a : ZMod n) + ((b - a : ℤ) : ZMod n) := by simp
        _ = (b : ZMod n) := by push_cast; ring
    rwa [hcongr]
  classical
  have hex_in : ∃ r : ℕ, frameEdge n (a + r) ∈ G.edgeSet := ⟨d, had_mem⟩
  let r₁ : ℕ := Nat.find hex_in
  have hr₁_spec : frameEdge n (a + r₁) ∈ G.edgeSet := Nat.find_spec hex_in
  have hr₁_pos : 1 ≤ r₁ := by
    rcases eq_or_ne r₁ 0 with hr0 | hr0
    · exfalso; rw [hr0, Nat.cast_zero, add_zero] at hr₁_spec; exact he_out_G hr₁_spec
    · omega
  have hr₁_prev : frameEdge n (a + (r₁ : ℤ) - 1) ∉ G.edgeSet := by
    have h := Nat.find_min hex_in (m := r₁ - 1) (by omega)
    rwa [show ((r₁ - 1 : ℕ) : ℤ) = (r₁ : ℤ) - 1 by omega, ← add_sub_assoc] at h
  let i₀ : ℤ := a + r₁
  have hex_out : ∃ l : ℕ, frameEdge n (i₀ + l) ∉ G.edgeSet := by
    refine ⟨n - 1, ?_⟩
    have hcongr : frameEdge n (i₀ + ((n - 1 : ℕ) : ℤ)) = frameEdge n (i₀ - 1) := by
      rw [show i₀ + ((n - 1 : ℕ) : ℤ) = (i₀ - 1) + (n : ℤ) by omega, frameEdge_add_natCast]
    rwa [hcongr]
  let l : ℕ := Nat.find hex_out
  have hl_spec : frameEdge n (i₀ + l) ∉ G.edgeSet := Nat.find_spec hex_out
  have hl_le : l ≤ n - 1 := by
    refine Nat.find_min' hex_out ?_
    have hcongr : frameEdge n (i₀ + ((n - 1 : ℕ) : ℤ)) = frameEdge n (i₀ - 1) := by
      rw [show i₀ + ((n - 1 : ℕ) : ℤ) = (i₀ - 1) + (n : ℤ) by omega, frameEdge_add_natCast]
    rwa [hcongr]
  have hl_pos : 1 ≤ l := by
    rcases eq_or_ne l 0 with hl0 | hl0
    · exfalso; rw [hl0, Nat.cast_zero, add_zero] at hl_spec; exact hl_spec hr₁_spec
    · omega
  refine ⟨i₀, l, hl_pos, hl_le, ?_, hr₁_prev, hl_spec⟩
  intro r hr₀ hrl
  have hm := of_not_not (Nat.find_min hex_out (m := r.toNat) (by omega))
  rwa [Int.toNat_of_nonneg hr₀] at hm

/-- Forward frame exclusion along a window chain: if $e_{l-1} \in E(G)$, $e_l \notin E(G)$, and
$f_{l+2c} \in E(G)$ for all $c < t'$ with $t' < n$, then $e_{l+m} \notin E(G)$ for all
$m \le 2 t'$. -/
theorem forward_no_frame_of_window_chain {n l t' : ℕ} (hn : 5 ≤ n)
    (ht'n : t' < n) {G : SimpleGraph (ZMod n)} (hG_le : G ≤ squareCycleGraph n)
    (hG_conn : G.Connected) (hG_conv : IsTriangleConvex n G)
    (he_lm1 : frameEdge n ((l : ℤ) - 1) ∈ G.edgeSet)
    (he_l : frameEdge n l ∉ G.edgeSet)
    (hwin : ∀ c : ℕ, c < t' → windowEdge n ((l : ℤ) + 2 * (c : ℤ)) ∈ G.edgeSet) :
    ∀ m : ℕ, m ≤ 2 * t' → frameEdge n ((l : ℤ) + (m : ℤ)) ∉ G.edgeSet := by
  classical
  by_contra hnot
  push Not at hnot
  let m : ℕ := Nat.find hnot
  obtain ⟨hm_le, hm_mem⟩ := Nat.find_spec hnot
  have hm_pos : 1 ≤ m := by
    rcases eq_or_ne m 0 with hm0 | hm0
    · exfalso; rw [show Nat.find hnot = 0 from hm0, Nat.cast_zero, add_zero] at hm_mem
      exact he_l hm_mem
    · omega
  rcases Nat.even_or_odd m with ⟨q, hq⟩ | ⟨q, hq⟩
  · have hq_pos : 1 ≤ q := by omega
    have hq_le : q ≤ t' := by omega
    have hm_eq : (l : ℤ) + (Nat.find hnot : ℤ) = (l : ℤ) + 2 * (q : ℤ) := by omega
    rw [hm_eq] at hm_mem
    have hchain := frameEdge_mem_of_windowEdge_chain hn hG_le hG_conn hG_conv
      (k := (l : ℤ)) (p := (q : ℤ)) (by positivity) (by omega) he_lm1
      (fun r hr₀ hrq ↦ by
        have h := hwin r.toNat (by omega)
        rwa [Int.toNat_of_nonneg hr₀] at h)
      hm_mem
    have he0 := hchain 0 (le_refl 0) (by omega)
    rw [add_zero] at he0
    exact he_l he0
  · have hq_lt : q < t' := by omega
    have he_odd : frameEdge n (((l : ℤ) + 2 * (q : ℤ)) + 1) ∈ G.edgeSet := by
      rwa [show ((l : ℤ) + 2 * (q : ℤ)) + 1 = (l : ℤ) + (Nat.find hnot : ℤ) by omega]
    have he_even : frameEdge n ((l : ℤ) + 2 * (q : ℤ)) ∈ G.edgeSet :=
      hG_conv.frameEdge_mem_of_frameEdge_add_one_mem_of_windowEdge_mem hn he_odd (hwin q hq_lt)
    have hmin := Nat.find_min hnot (m := 2 * q) (by omega)
    exact hmin ⟨by omega, by simpa only [Nat.cast_mul, Nat.cast_ofNat] using he_even⟩

/-- Backward frame exclusion along a window chain: if $e_0 \in E(G)$, $e_{-1} \notin E(G)$, and
$f_{-2(a+1)} \in E(G)$ for all $a < s'$ with $s' < n$, then $e_{-1-m} \notin E(G)$ for all
$m \le 2 s'$. -/
theorem backward_no_frame_of_window_chain {n s' : ℕ} (hn : 5 ≤ n)
    (hs'n : s' < n) {G : SimpleGraph (ZMod n)} (hG_le : G ≤ squareCycleGraph n)
    (hG_conn : G.Connected) (hG_conv : IsTriangleConvex n G)
    (he_0 : frameEdge n 0 ∈ G.edgeSet)
    (he_neg1 : frameEdge n (-1) ∉ G.edgeSet)
    (hwin : ∀ a : ℕ, a < s' → windowEdge n (-2 * ((a + 1 : ℕ) : ℤ)) ∈ G.edgeSet) :
    ∀ m : ℕ, m ≤ 2 * s' → frameEdge n (-1 - (m : ℤ)) ∉ G.edgeSet := by
  classical
  by_contra hnot
  push Not at hnot
  let m : ℕ := Nat.find hnot
  obtain ⟨hm_le, hm_mem⟩ := Nat.find_spec hnot
  have hm_pos : 1 ≤ m := by
    rcases eq_or_ne m 0 with hm0 | hm0
    · exfalso; rw [show Nat.find hnot = 0 from hm0, Nat.cast_zero, sub_zero] at hm_mem
      exact he_neg1 hm_mem
    · omega
  rcases Nat.even_or_odd m with ⟨q, hq⟩ | ⟨q, hq⟩
  · have hq_pos : 1 ≤ q := by omega
    have hq_le : q ≤ s' := by omega
    have hleft : frameEdge n ((-2 * (q : ℤ)) - 1) ∈ G.edgeSet := by
      rwa [show (-2 * (q : ℤ)) - 1 = -1 - (Nat.find hnot : ℤ) by omega]
    have hright : frameEdge n ((-2 * (q : ℤ)) + 2 * (q : ℤ)) ∈ G.edgeSet := by
      rwa [show (-2 * (q : ℤ)) + 2 * (q : ℤ) = 0 by ring]
    have hchain := frameEdge_mem_of_windowEdge_chain hn hG_le hG_conn hG_conv
      (k := -2 * (q : ℤ)) (p := (q : ℤ)) (by positivity) (by omega) hleft
      (fun r hr₀ hrq ↦ by
        let a : ℕ := ((q : ℤ) - 1 - r).toNat
        have ha_lt : a < s' := by omega
        have h := hwin a ha_lt
        rwa [show -2 * ((a + 1 : ℕ) : ℤ) = -2 * (q : ℤ) + 2 * r by omega] at h)
      hright
    have he_end := hchain (2 * (q : ℤ) - 1) (by omega) (by omega)
    rw [show -2 * (q : ℤ) + (2 * (q : ℤ) - 1) = -1 by ring] at he_end
    exact he_neg1 he_end
  · have hq_lt : q < s' := by omega
    have he_odd : frameEdge n (-2 * ((q + 1 : ℕ) : ℤ)) ∈ G.edgeSet := by
      rwa [show -2 * ((q + 1 : ℕ) : ℤ) = -1 - (Nat.find hnot : ℤ) by omega]
    have he_even : frameEdge n (-2 * ((q + 1 : ℕ) : ℤ) + 1) ∈ G.edgeSet :=
      hG_conv.frameEdge_add_one_mem_of_frameEdge_mem_of_windowEdge_mem hn he_odd (hwin q hq_lt)
    have hmin := Nat.find_min hnot (m := 2 * q) (by omega)
    refine hmin ⟨by omega, ?_⟩
    rwa [show -1 - ((2 * q : ℕ) : ℤ) = -2 * ((q + 1 : ℕ) : ℤ) + 1 by omega]

end Papers.arxiv_2302_09283

end
