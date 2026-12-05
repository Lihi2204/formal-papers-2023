module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akihiro Higashitani, Akane Kanno, Ryota
   Ueji, "Behaviors of pairs of dimensions and depths of edge ideals", arXiv:2301.04763,
   https://arxiv.org/abs/2301.04763, DOI: https://doi.org/10.1080/00927872.2023.2186698.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.StanleyReisner.EdgeRingDepth
public import Papers.arxiv_2301_04763.Defs

/-!
# Graphs with Large Independence Number (`arXiv:2301.04763v1`, Sections 1–3)

This module formalizes the homological and combinatorial results on depth–dimension pairs of edge
rings of connected graphs with large independence number from Akihiro Higashitani, Akane Kanno, and
Ryota Ueji, *Behaviors of pairs of dimensions and depths of edge ideals* (`arXiv:2301.04763v1`).

1. **Homological bridges, single-vertex boundary, and standing coordinate bounds**:
   Characterizations `mem_graphDepthDim_iff_edgeRing` and `mem_chordalGraphDepthDim_iff_edgeRing`
   expressing membership in `graphDepthDim` and `chordalGraphDepthDim` via the `ℕ`-valued
   invariants `SimpleGraph.edgeRingDepth` and `SimpleGraph.edgeRingDim`, singleton evaluations
   `graphDepthDim k 1 = {(1, 1)}` and `chordalGraphDepthDim k 1 = {(1, 1)}` (contrasting with
   `cStar 1 = ∅`), and the standing bounds `1 ≤ a ≤ b ≤ n - 1` for `(a, b) ∈ graphDepthDim k n`
   when `2 ≤ n`.
2. **Star-graph structure at independence number `n - 1`**:
   Every connected graph `G : SimpleGraph (Fin n)` (`2 ≤ n`) with `G.indepNum = n - 1` has a center
   vertex adjacent to all other vertices and no edges outside that star, hence is acyclic and
   chordal with `G.edgeRingProjDim k = n - 1` and `G.edgeRingDepth k = 1`. Consequently,
   `(a, n - 1) ∈ graphDepthDim k n` forces `a = 1`, while `(1, n - 1) ∈ cMinus n ⊆ cStar n` for
   `2 ≤ n`.
3. **Cohen–Macaulay diagonal pairs and large-dimension exclusions (`n - 2` and `n - 3`)**:
   For `2 ≤ n`, `(b, b) ∈ graphDepthDim k n` implies `(b, b) ∈ cStar n` via the connected
   Cohen–Macaulay bound `2 * G.indepNum ≤ Fintype.card (Fin n)`. For `4 ≤ n` (respectively `8 ≤ n`),
   no connected graph on `Fin n` realizes a pair `(a, n - 2) ∉ cStar n` (respectively
   `(a, n - 3) ∉ cStar n`), proved via vertex-degree and minimal-vertex-cover lower bounds on
   `G.edgeRingProjDim k` applied to the complement of a maximum independent set.
4. **Main inclusion for `b ≥ n - 3`**:
   Combining the diagonal, `n - 1`, `n - 2`, and `n - 3` cases with the small-`n` evaluations of
   `cPrime n` establishes `(a, b) ∈ cStar n` for every `2 ≤ n` and `(a, b) ∈ graphDepthDim k n`
   satisfying `n - 3 ≤ b`.

## Main declarations

- `mem_graphDepthDim_iff_edgeRing`, `mem_chordalGraphDepthDim_iff_edgeRing`, `graphDepthDim_one`,
  `chordalGraphDepthDim_one`, `bounds_of_mem_graphDepthDim`
- `Connected.exists_center_of_indepNum_eq_sub_one`, `Connected.isAcyclic_of_indepNum_eq_sub_one`,
  `Connected.isChordal_of_indepNum_eq_sub_one`,
  `Connected.edgeRingProjDim_eq_sub_one_of_indepNum_eq_sub_one`,
  `Connected.edgeRingDepth_eq_one_of_indepNum_eq_sub_one`, `eq_one_of_sub_one_mem_graphDepthDim`,
  `one_sub_one_mem_cMinus`, `one_sub_one_mem_cStar`
- `mem_cStar_of_diag_mem_graphDepthDim`, `sub_two_notMem_graphDepthDim_of_notMem_cStar`,
  `sub_three_notMem_graphDepthDim_of_notMem_cStar`,
  `mem_cStar_of_mem_graphDepthDim_of_sub_three_le`

## Source correspondence

- Source document: `main.tex` (`arXiv:2301.04763v1`).
- Section 1 (`\label{main1}`, lines 153–186): `mem_graphDepthDim_iff_edgeRing`,
  `mem_chordalGraphDepthDim_iff_edgeRing`, `graphDepthDim_one`, `chordalGraphDepthDim_one`,
  `bounds_of_mem_graphDepthDim`, `mem_cStar_of_mem_graphDepthDim_of_sub_three_le`.
- Section 2.1, Section 2.3 & Section 2.4 (`\label{subsec:AB}`, lines 219–246,
  291–307): `Connected.exists_center_of_indepNum_eq_sub_one`,
  `Connected.isAcyclic_of_indepNum_eq_sub_one`, `Connected.isChordal_of_indepNum_eq_sub_one`,
  `Connected.edgeRingProjDim_eq_sub_one_of_indepNum_eq_sub_one`,
  `Connected.edgeRingDepth_eq_one_of_indepNum_eq_sub_one`, `eq_one_of_sub_one_mem_graphDepthDim`,
  `one_sub_one_mem_cMinus`, `one_sub_one_mem_cStar`.
- Section 3 (`\label{sec:main1}`,
  lines 316–635): `mem_cStar_of_diag_mem_graphDepthDim`,
  `sub_two_notMem_graphDepthDim_of_notMem_cStar`,
  `sub_three_notMem_graphDepthDim_of_notMem_cStar`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_04763

open SimpleGraph

/-! ### 1. Bridges to `edgeRingDepth` / `edgeRingDim`, Boundary Case `n = 1`, and Bounds -/

section BridgesAndBounds

/-- Membership in `graphDepthDim` in terms of the `ℕ`-valued invariants
`SimpleGraph.edgeRingDepth` and `SimpleGraph.edgeRingDim`. -/
theorem mem_graphDepthDim_iff_edgeRing {k : Type*} [Field k] {n : ℕ} {p : ℤ × ℤ} :
    p ∈ graphDepthDim k n ↔
      ∃ G : SimpleGraph (Fin n), G.Connected ∧
        p = ((G.edgeRingDepth k : ℤ), (G.edgeRingDim k : ℤ)) := by
  rw [mem_graphDepthDim_iff]
  refine exists_congr fun G ↦ and_congr_right fun _ ↦ ?_
  rw [← G.coe_edgeRingDepth k, ← G.coe_edgeRingDim k]
  constructor
  · rintro ⟨a, b, rfl, hdep, hdim⟩
    have ha : G.edgeRingDepth k = a := Nat.cast_injective hdep
    have hb : G.edgeRingDim k = b := by exact_mod_cast hdim
    rw [ha, hb]
  · rintro rfl
    exact ⟨G.edgeRingDepth k, G.edgeRingDim k, rfl, rfl, rfl⟩

/-- Membership in `chordalGraphDepthDim` in terms of `SimpleGraph.edgeRingDepth` and
`SimpleGraph.edgeRingDim`. -/
theorem mem_chordalGraphDepthDim_iff_edgeRing {k : Type*} [Field k] {n : ℕ} {p : ℤ × ℤ} :
    p ∈ chordalGraphDepthDim k n ↔
      ∃ G : SimpleGraph (Fin n), G.Connected ∧ G.IsChordal ∧
        p = ((G.edgeRingDepth k : ℤ), (G.edgeRingDim k : ℤ)) := by
  rw [mem_chordalGraphDepthDim_iff]
  refine exists_congr fun G ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [← G.coe_edgeRingDepth k, ← G.coe_edgeRingDim k]
  constructor
  · rintro ⟨a, b, rfl, hdep, hdim⟩
    have ha : G.edgeRingDepth k = a := Nat.cast_injective hdep
    have hb : G.edgeRingDim k = b := by exact_mod_cast hdim
    rw [ha, hb]
  · rintro rfl
    exact ⟨G.edgeRingDepth k, G.edgeRingDim k, rfl, rfl, rfl⟩

private lemma eq_bot_fin_one (G : SimpleGraph (Fin 1)) : G = ⊥ := by
  ext u v
  simp only [bot_adj, iff_false]
  intro hadj
  exact hadj.ne (Subsingleton.elim u v)

private lemma connected_bot_fin_one : (⊥ : SimpleGraph (Fin 1)).Connected where
  preconnected u v := by rw [Subsingleton.elim u v]
  nonempty := ⟨0⟩

private lemma edgeRingDim_bot_fin_one_eq (k : Type*) [Field k] :
    (⊥ : SimpleGraph (Fin 1)).edgeRingDim k = 1 := by
  have h := (⊥ : SimpleGraph (Fin 1)).coe_edgeRingDim k
  rw [ringKrullDim_edgeRing_bot, Nat.card_fin] at h
  exact_mod_cast h

/-- On a single vertex `Fin 1`, the unique simple graph `⊥` is connected and chordal with depth and
dimension both equal to `1`, so `chordalGraphDepthDim k 1 = {(1, 1)}`. -/
@[simp]
theorem chordalGraphDepthDim_one (k : Type*) [Field k] :
    chordalGraphDepthDim k 1 = {(1, 1)} := by
  ext p
  rw [mem_chordalGraphDepthDim_iff_edgeRing, Set.mem_singleton_iff]
  constructor
  · rintro ⟨G, _, _, rfl⟩
    rw [eq_bot_fin_one G, edgeRingDepth_bot, edgeRingDim_bot_fin_one_eq, Nat.card_fin]
    rfl
  · rintro rfl
    refine ⟨⊥, connected_bot_fin_one, isChordal_bot, ?_⟩
    rw [edgeRingDepth_bot, edgeRingDim_bot_fin_one_eq, Nat.card_fin]
    rfl

/-- On a single vertex `Fin 1`, `graphDepthDim k 1 = {(1, 1)}`. -/
@[simp]
theorem graphDepthDim_one (k : Type*) [Field k] :
    graphDepthDim k 1 = {(1, 1)} := by
  ext p
  rw [mem_graphDepthDim_iff_edgeRing, Set.mem_singleton_iff]
  constructor
  · rintro ⟨G, _, rfl⟩
    rw [eq_bot_fin_one G, edgeRingDepth_bot, edgeRingDim_bot_fin_one_eq, Nat.card_fin]
    rfl
  · rintro rfl
    refine ⟨⊥, connected_bot_fin_one, ?_⟩
    rw [edgeRingDepth_bot, edgeRingDim_bot_fin_one_eq, Nat.card_fin]
    rfl

private lemma exists_adj_of_connected_fin {n : ℕ} (hn : 2 ≤ n) {G : SimpleGraph (Fin n)}
    (hconn : G.Connected) (v : Fin n) :
    ∃ w : Fin n, G.Adj v w := by
  obtain ⟨u, hvu⟩ : ∃ u : Fin n, v ≠ u := by
    refine ⟨if v.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩, fun heq ↦ ?_⟩
    have hval := congrArg Fin.val heq
    by_cases hv0 : v.val = 0 <;> simp [hv0] at hval
  obtain ⟨p⟩ := hconn v u
  cases p with
  | nil => exact (hvu rfl).elim
  | @cons _ w _ hadj _ => exact ⟨w, hadj⟩

/-- For `2 ≤ n`, every pair `(a, b) ∈ graphDepthDim k n` satisfies the standing inequalities
`1 ≤ a`, `a ≤ b`, and `b ≤ n - 1`. -/
theorem bounds_of_mem_graphDepthDim {k : Type*} [Field k] {n : ℕ} {a b : ℤ}
    (hn : 2 ≤ n) (hmem : (a, b) ∈ graphDepthDim k n) :
    1 ≤ a ∧ a ≤ b ∧ b ≤ (n : ℤ) - 1 := by
  obtain ⟨G, hconn, hp⟩ := mem_graphDepthDim_iff_edgeRing.mp hmem
  rw [Prod.mk.injEq] at hp
  rcases hp with ⟨rfl, rfl⟩
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have h1 : 1 ≤ G.edgeRingDepth k := G.one_le_edgeRingDepth k
  have h2 : G.edgeRingDepth k ≤ G.edgeRingDim k := G.edgeRingDepth_le_edgeRingDim k
  have h3 : G.edgeRingDim k ≤ n - 1 := by
    rw [edgeRingDim_eq_indepNum]
    obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
    obtain ⟨w, hadj⟩ := exists_adj_of_connected_fin hn hconn ⟨0, by omega⟩
    have hne_univ : s ≠ Finset.univ := fun huniv ↦
      hs.isIndepSet (huniv ▸ Finset.mem_univ _) (huniv ▸ Finset.mem_univ _) hadj.ne hadj
    have hlt : s.card < (Finset.univ : Finset (Fin n)).card :=
      Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne_univ)
    rw [hs.card_eq, Finset.card_univ, Fintype.card_fin] at hlt
    omega
  refine ⟨by exact_mod_cast h1, by exact_mod_cast h2, by omega⟩

end BridgesAndBounds

/-! ### 2. Star-Graph Characterization at Independence Number `n - 1` -/

section StarGraph

/-- Every connected graph `G : SimpleGraph (Fin n)` (`2 ≤ n`) of independence number `n - 1` is a
star graph centered at some vertex `r : Fin n`. -/
theorem Connected.exists_center_of_indepNum_eq_sub_one {n : ℕ} (hn : 2 ≤ n)
    {G : SimpleGraph (Fin n)} (hconn : G.Connected) (hind : G.indepNum = n - 1) :
    ∃ r : Fin n, ∀ u v : Fin n, G.Adj u v ↔ (u = r ∧ v ≠ r) ∨ (v = r ∧ u ≠ r) := by
  obtain ⟨W₀, hW₀⟩ := G.exists_isNIndepSet_indepNum
  let W : Set (Fin n) := (W₀ : Set (Fin n))
  have hW_ind : G.IsIndepSet W := hW₀.isIndepSet
  have hWc_card : Wᶜ.ncard = 1 := by
    have hsum := Set.ncard_add_ncard_compl W
    rw [Set.ncard_coe_finset, hW₀.card_eq, hind, Nat.card_fin] at hsum
    omega
  obtain ⟨r, hr⟩ := Set.ncard_eq_one.mp hWc_card
  have hmemW : ∀ x : Fin n, x ∈ W ↔ x ≠ r := fun x ↦ by
    have hxc : x ∈ Wᶜ ↔ x = r := by rw [hr, Set.mem_singleton_iff]
    rw [Set.mem_compl_iff] at hxc
    exact (not_iff_comm.mp hxc).symm
  have hadj_only : ∀ {u v : Fin n}, G.Adj u v → u = r ∨ v = r := fun {u v} hadj ↦ by
    by_contra hnor
    push Not at hnor
    exact hW_ind ((hmemW u).mpr hnor.1) ((hmemW v).mpr hnor.2) hadj.ne hadj
  have hadj_center : ∀ {x : Fin n}, x ≠ r → G.Adj r x := fun {x} hxr ↦ by
    obtain ⟨y, hxy⟩ := exists_adj_of_connected_fin hn hconn x
    rcases hadj_only hxy with rfl | rfl
    · exact (hxr rfl).elim
    · exact hxy.symm
  refine ⟨r, fun u v ↦ ⟨fun hadj ↦ ?_, fun h ↦ ?_⟩⟩
  · rcases hadj_only hadj with rfl | rfl
    · exact Or.inl ⟨rfl, hadj.ne.symm⟩
    · exact Or.inr ⟨rfl, hadj.ne⟩
  · rcases h with ⟨rfl, hvr⟩ | ⟨rfl, hur⟩
    · exact hadj_center hvr
    · exact (hadj_center hur).symm

/-- Every connected graph `G : SimpleGraph (Fin n)` (`2 ≤ n`) of independence number `n - 1` is
acyclic. -/
theorem Connected.isAcyclic_of_indepNum_eq_sub_one {n : ℕ} (hn : 2 ≤ n)
    {G : SimpleGraph (Fin n)} (hconn : G.Connected) (hind : G.indepNum = n - 1) :
    G.IsAcyclic := by
  obtain ⟨r, hr⟩ := Connected.exists_center_of_indepNum_eq_sub_one hn hconn hind
  intro u c hc
  have hlen : 3 ≤ c.length := hc.three_le_length
  have h01 : G.Adj (c.getVert 0) (c.getVert 1) := c.adj_getVert_succ (by omega)
  have h12 : G.Adj (c.getVert 1) (c.getVert 2) := c.adj_getVert_succ (by omega)
  have h23 : G.Adj (c.getVert 2) (c.getVert 3) := c.adj_getVert_succ (by omega)
  have h02 : c.getVert 0 ≠ c.getVert 2 := fun heq ↦ by
    have : (0 : ℕ) = 2 :=
      hc.getVert_injOn' (by rw [Set.mem_ofPred_eq]; omega)
        (by rw [Set.mem_ofPred_eq]; omega) heq
    omega
  by_cases h1r : c.getVert 1 = r
  · have h2r : c.getVert 2 ≠ r := ((hr _ _).mp h12).elim (fun h ↦ h.2) (fun h ↦ (h.2 h1r).elim)
    have h3r : c.getVert 3 = r := ((hr _ _).mp h23).elim (fun h ↦ (h2r h.1).elim) (fun h ↦ h.1)
    by_cases hlen3 : c.length = 3
    · have h30 : c.getVert 3 = c.getVert 0 := by
        rw [← hlen3, Walk.getVert_length, Walk.getVert_zero]
      exact h01.ne (by rw [h1r, ← h3r, h30])
    · have : (1 : ℕ) = 3 :=
        hc.getVert_injOn' (by rw [Set.mem_ofPred_eq]; omega)
          (by rw [Set.mem_ofPred_eq]; omega) (h1r.trans h3r.symm)
      omega
  · have h0r : c.getVert 0 = r := ((hr _ _).mp h01).elim (fun h ↦ h.1) (fun h ↦ (h1r h.1).elim)
    have h2r : c.getVert 2 = r := ((hr _ _).mp h12).elim (fun h ↦ (h1r h.1).elim) (fun h ↦ h.1)
    exact h02 (h0r.trans h2r.symm)

/-- Every connected graph `G : SimpleGraph (Fin n)` (`2 ≤ n`) of independence number `n - 1` is
chordal. -/
theorem Connected.isChordal_of_indepNum_eq_sub_one {n : ℕ} (hn : 2 ≤ n)
    {G : SimpleGraph (Fin n)} (hconn : G.Connected) (hind : G.indepNum = n - 1) :
    G.IsChordal :=
  (Connected.isAcyclic_of_indepNum_eq_sub_one hn hconn hind).isChordal

/-- Over any field `k`, a connected graph `G : SimpleGraph (Fin n)` (`2 ≤ n`) of independence
number `n - 1` has projective dimension `n - 1`. -/
theorem Connected.edgeRingProjDim_eq_sub_one_of_indepNum_eq_sub_one (k : Type*) [Field k]
    {n : ℕ} (hn : 2 ≤ n) {G : SimpleGraph (Fin n)} (hconn : G.Connected)
    (hind : G.indepNum = n - 1) :
    G.edgeRingProjDim k = n - 1 := by
  obtain ⟨r, hr⟩ := Connected.exists_center_of_indepNum_eq_sub_one hn hconn hind
  have hnbhd : G.neighborSet r = ({r} : Set (Fin n))ᶜ := by
    ext v
    by_cases hvr : v = r <;> simp [hr, hvr]
  have hle : n - 1 ≤ G.edgeRingProjDim k := by
    have hcard : (G.neighborSet r).ncard = n - 1 := by
      rw [hnbhd, Set.ncard_compl, Set.ncard_singleton, Nat.card_fin]
    rw [← hcard]
    exact G.ncard_neighborSet_le_edgeRingProjDim k r
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hlt : G.edgeRingProjDim k < n := by
    simpa using G.edgeRingProjDim_lt_natCard k
  omega

/-- Over any field `k`, a connected graph `G : SimpleGraph (Fin n)` (`2 ≤ n`) of independence
number `n - 1` has edge-ring depth `1`. -/
theorem Connected.edgeRingDepth_eq_one_of_indepNum_eq_sub_one (k : Type*) [Field k]
    {n : ℕ} (hn : 2 ≤ n) {G : SimpleGraph (Fin n)} (hconn : G.Connected)
    (hind : G.indepNum = n - 1) :
    G.edgeRingDepth k = 1 := by
  have hab := G.edgeRingProjDim_add_edgeRingDepth k
  rw [Connected.edgeRingProjDim_eq_sub_one_of_indepNum_eq_sub_one k hn hconn hind,
    Nat.card_fin] at hab
  omega

/-- If `(a, n - 1) ∈ graphDepthDim k n`, then `a = 1`. -/
theorem eq_one_of_sub_one_mem_graphDepthDim {k : Type*} [Field k] {n : ℕ} {a : ℤ}
    (hmem : (a, (n : ℤ) - 1) ∈ graphDepthDim k n) :
    a = 1 := by
  rcases n with _ | _ | m
  · rw [graphDepthDim_zero] at hmem
    exact hmem.elim
  · rw [graphDepthDim_one, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    omega
  · have hn : 2 ≤ m + 2 := by omega
    obtain ⟨G, hconn, hp⟩ := mem_graphDepthDim_iff_edgeRing.mp hmem
    rw [Prod.mk.injEq, edgeRingDim_eq_indepNum] at hp
    rcases hp with ⟨rfl, hb⟩
    have hind : G.indepNum = m + 2 - 1 := by omega
    rw [Connected.edgeRingDepth_eq_one_of_indepNum_eq_sub_one k hn hconn hind]
    rfl

/-- The extreme pair `(1, n - 1)` belongs to `cMinus n`. -/
theorem one_sub_one_mem_cMinus {n : ℕ} :
    ((1 : ℤ), (n : ℤ) - 1) ∈ cMinus n :=
  mem_cMinus_iff.mpr (Or.inl rfl)

/-- For `2 ≤ n`, the extreme pair `(1, n - 1)` belongs to `cStar n`. -/
theorem one_sub_one_mem_cStar {n : ℕ} (hn : 2 ≤ n) :
    ((1 : ℤ), (n : ℤ) - 1) ∈ cStar n :=
  cMinus_subset_cStar hn one_sub_one_mem_cMinus

end StarGraph

/-! ### 3. Cohen–Macaulay Diagonal Pairs and High-Dimension Exclusions (`n - 2` and `n - 3`) -/

section LargeIndependenceExclusions

/-- For `2 ≤ n`, every Cohen–Macaulay pair `(b, b) ∈ graphDepthDim k n` belongs to `cStar n`. -/
theorem mem_cStar_of_diag_mem_graphDepthDim {k : Type*} [Field k] {n : ℕ} {b : ℤ}
    (hn : 2 ≤ n) (hmem : (b, b) ∈ graphDepthDim k n) :
    (b, b) ∈ cStar n := by
  have hbounds := bounds_of_mem_graphDepthDim hn hmem
  rw [mem_cStar_self_iff_of_bounds ⟨hbounds.1, hbounds.2.2⟩]
  obtain ⟨G, hconn, hp⟩ := mem_graphDepthDim_iff_edgeRing.mp hmem
  rw [Prod.mk.injEq] at hp
  rcases hp with ⟨hdep, hdim⟩
  have hcm : G.edgeRingDepth k = G.edgeRingDim k := by omega
  have h2le : 2 ≤ Fintype.card (Fin n) := by simpa using hn
  have hle := hconn.two_mul_indepNum_le_card_of_edgeRingDepth_eq_edgeRingDim h2le hcm
  rw [Fintype.card_fin] at hle
  rw [edgeRingDim_eq_indepNum] at hdim
  omega

private lemma exists_maximal_isIndepSet {V : Type*} [Finite V] {G : SimpleGraph V}
    {S : Set V} (hS : G.IsIndepSet S) :
    ∃ I : Set V, S ⊆ I ∧ Maximal G.IsIndepSet I := by
  obtain ⟨I, hSI, hIfacet⟩ := LowerSet.exists_subset_isFacet (mem_indepLowerSet_iff.mpr hS)
  obtain ⟨h1, h2⟩ := LowerSet.isFacet_iff.mp hIfacet
  exact ⟨I, hSI, ⟨mem_indepLowerSet_iff.mp h1, fun T hT ↦ h2 (mem_indepLowerSet_iff.mpr hT)⟩⟩

private lemma exists_adj_compl_of_isIndepSet {n : ℕ} (hn : 2 ≤ n) {G : SimpleGraph (Fin n)}
    (hconn : G.Connected) {W : Set (Fin n)} (hW : G.IsIndepSet W) {w : Fin n} (hw : w ∈ W) :
    ∃ v ∈ Wᶜ, G.Adj v w := by
  obtain ⟨v, hvw⟩ := exists_adj_of_connected_fin hn hconn w
  refine ⟨v, fun hvW ↦ hW hw hvW hvw.ne hvw, hvw.symm⟩

private lemma ncard_le_edgeRingProjDim_of_isIndepSet_compl (k : Type*) [Field k] {n : ℕ}
    (hn : 2 ≤ n) {G : SimpleGraph (Fin n)} (hconn : G.Connected) {W : Set (Fin n)}
    (hW : G.IsIndepSet W) (hWc : G.IsIndepSet Wᶜ) :
    W.ncard ≤ G.edgeRingProjDim k := by
  have hmax : Maximal G.IsIndepSet Wᶜ := by
    refine ⟨hWc, fun T hT hWcT u huT ↦ ?_⟩
    by_contra huWc
    have huW : u ∈ W := Set.notMem_compl_iff.mp huWc
    obtain ⟨v, hvWc, hvu⟩ := exists_adj_compl_of_isIndepSet hn hconn hW huW
    exact hT (hWcT hvWc) huT hvu.ne hvu
  have hcov : G.IsMinimalVertexCover W := by
    simpa using isMinimalVertexCover_compl_iff.mpr hmax
  exact ncard_le_edgeRingProjDim_of_isMinimalVertexCover k hcov

private lemma ncard_neighborSet_inter_add_one_le {V : Type*} [Finite V] {G : SimpleGraph V}
    {W : Set V} {v u : V} (hadj : G.Adj v u) (huW : u ∉ W) :
    (G.neighborSet v ∩ W).ncard + 1 ≤ (G.neighborSet v).ncard := by
  have hu_not : u ∉ G.neighborSet v ∩ W := fun h ↦ huW h.2
  have hsub : insert u (G.neighborSet v ∩ W) ⊆ G.neighborSet v :=
    Set.insert_subset hadj Set.inter_subset_left
  rw [← Set.ncard_insert_of_notMem hu_not]
  exact Set.ncard_le_ncard hsub

private lemma ncard_neighborSet_inter_add_two_le {V : Type*} [Finite V] {G : SimpleGraph V}
    {W : Set V} {v u₁ u₂ : V} (hne : u₁ ≠ u₂) (h1 : G.Adj v u₁) (h2 : G.Adj v u₂)
    (hu1 : u₁ ∉ W) (hu2 : u₂ ∉ W) :
    (G.neighborSet v ∩ W).ncard + 2 ≤ (G.neighborSet v).ncard := by
  have hu2_not : u₂ ∉ G.neighborSet v ∩ W := fun h ↦ hu2 h.2
  have hu1_not : u₁ ∉ insert u₂ (G.neighborSet v ∩ W) :=
    fun h ↦ (Set.mem_insert_iff.mp h).elim hne (fun hw ↦ hu1 hw.2)
  have hsub : insert u₁ (insert u₂ (G.neighborSet v ∩ W)) ⊆ G.neighborSet v :=
    Set.insert_subset h1 (Set.insert_subset h2 Set.inter_subset_left)
  have hcard : (insert u₁ (insert u₂ (G.neighborSet v ∩ W))).ncard =
      (G.neighborSet v ∩ W).ncard + 2 := by
    rw [Set.ncard_insert_of_notMem hu1_not, Set.ncard_insert_of_notMem hu2_not]
  rw [← hcard]
  exact Set.ncard_le_ncard hsub

/-- For `4 ≤ n`, if `(a, n - 2) ∉ cStar n`, then `(a, n - 2) ∉ graphDepthDim k n`. -/
theorem sub_two_notMem_graphDepthDim_of_notMem_cStar (k : Type*) [Field k] {n : ℕ} {a : ℤ}
    (hn : 4 ≤ n) (hnot : (a, (n : ℤ) - 2) ∉ cStar n) :
    (a, (n : ℤ) - 2) ∉ graphDepthDim k n := by
  intro hmem
  have hbounds := bounds_of_mem_graphDepthDim (by omega) hmem
  have ha_gt : ¬ a ≤ ((n / 2 : ℕ) : ℤ) :=
    fun hle ↦ hnot ((mem_cStar_sub_two_iff hbounds.1 hbounds.2.1).mpr hle)
  obtain ⟨G, hconn, hp⟩ := mem_graphDepthDim_iff_edgeRing.mp hmem
  rw [Prod.mk.injEq, edgeRingDim_eq_indepNum] at hp
  rcases hp with ⟨rfl, hb⟩
  have hind : G.indepNum = n - 2 := by omega
  have hab := G.edgeRingProjDim_add_edgeRingDepth k
  rw [Nat.card_fin] at hab
  have hp_le : G.edgeRingProjDim k ≤ (n - 1) / 2 := by omega
  obtain ⟨W₀, hW₀⟩ := G.exists_isNIndepSet_indepNum
  let W : Set (Fin n) := (W₀ : Set (Fin n))
  have hW_ind : G.IsIndepSet W := hW₀.isIndepSet
  have hW_card : W.ncard = n - 2 := by rw [Set.ncard_coe_finset, hW₀.card_eq, hind]
  have hWc_card : Wᶜ.ncard = 2 := by
    have hsum := Set.ncard_add_ncard_compl W
    rw [hW_card, Nat.card_fin] at hsum
    omega
  obtain ⟨v₁, v₂, h12, hWc⟩ := Set.ncard_eq_two.mp hWc_card
  by_cases hadj : G.Adj v₁ v₂
  · have hv₁W : v₁ ∉ W := by
      have : v₁ ∈ Wᶜ := by rw [hWc]; simp
      exact this
    have hv₂W : v₂ ∉ W := by
      have : v₂ ∈ Wᶜ := by rw [hWc]; simp
      exact this
    have hW_sub : W ⊆ (G.neighborSet v₁ ∩ W) ∪ (G.neighborSet v₂ ∩ W) := fun w hw ↦ by
      obtain ⟨v, hvWc, hvw⟩ := exists_adj_compl_of_isIndepSet (by omega) hconn hW_ind hw
      rw [hWc, Set.mem_insert_iff, Set.mem_singleton_iff] at hvWc
      rcases hvWc with rfl | rfl
      · exact Or.inl ⟨hvw, hw⟩
      · exact Or.inr ⟨hvw, hw⟩
    have hcov_card : W.ncard ≤ (G.neighborSet v₁ ∩ W).ncard + (G.neighborSet v₂ ∩ W).ncard :=
      (Set.ncard_le_ncard hW_sub).trans (Set.ncard_union_le _ _)
    have hd1 : (G.neighborSet v₁ ∩ W).ncard + 1 ≤ G.edgeRingProjDim k :=
      (ncard_neighborSet_inter_add_one_le hadj hv₂W).trans
        (G.ncard_neighborSet_le_edgeRingProjDim k v₁)
    have hd2 : (G.neighborSet v₂ ∩ W).ncard + 1 ≤ G.edgeRingProjDim k :=
      (ncard_neighborSet_inter_add_one_le hadj.symm hv₁W).trans
        (G.ncard_neighborSet_le_edgeRingProjDim k v₂)
    omega
  · have hWc_ind : G.IsIndepSet Wᶜ := by
      rw [hWc]
      rintro x (rfl | hx) y (rfl | hy) hxy
      · exact (hxy rfl).elim
      · rw [Set.mem_singleton_iff.mp hy]
        exact hadj
      · rw [Set.mem_singleton_iff.mp hx]
        exact fun h ↦ hadj h.symm
      · rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy] at hxy
        exact (hxy rfl).elim
    have hW_le := ncard_le_edgeRingProjDim_of_isIndepSet_compl k (by omega) hconn hW_ind hWc_ind
    omega

private lemma natCard_le_two_mul_projDim_add_one_of_compl_three (k : Type*) [Field k] {n : ℕ}
    (hn : 2 ≤ n) {G : SimpleGraph (Fin n)} (hconn : G.Connected) {W : Set (Fin n)}
    (hW : G.IsIndepSet W) {x y z : Fin n}
    (hWc : ∀ u : Fin n, u ∈ Wᶜ ↔ u = x ∨ u = y ∨ u = z)
    (hnadj : ¬ G.Adj x y) (hadj : G.Adj z x) :
    n ≤ 2 * G.edgeRingProjDim k + 1 := by
  have hxy_ind : G.IsIndepSet ({x, y} : Set (Fin n)) := by
    rintro u (rfl | hu) v (rfl | hv) huv
    · exact (huv rfl).elim
    · rw [Set.mem_singleton_iff.mp hv]
      exact hnadj
    · rw [Set.mem_singleton_iff.mp hu]
      exact fun h ↦ hnadj h.symm
    · rw [Set.mem_singleton_iff.mp hu, Set.mem_singleton_iff.mp hv] at huv
      exact (huv rfl).elim
  obtain ⟨Imax, hsub, hmax⟩ := exists_maximal_isIndepSet hxy_ind
  have hxI : x ∈ Imax := hsub (Set.mem_insert x {y})
  have hyI : y ∈ Imax := hsub (Set.mem_insert_of_mem x (Set.mem_singleton y))
  have hzI : z ∉ Imax := fun hz ↦ hmax.1 hz hxI hadj.ne hadj
  have hI_sub : Imax ⊆ ({x, y} : Set (Fin n)) ∪ (G.neighborSet z ∩ W) := fun u huI ↦ by
    by_cases huW : u ∈ W
    · obtain ⟨v, hvWc, hvu⟩ := exists_adj_compl_of_isIndepSet hn hconn hW huW
      rcases (hWc v).mp hvWc with rfl | rfl | rfl
      · exact (hmax.1 hxI huI hvu.ne hvu).elim
      · exact (hmax.1 hyI huI hvu.ne hvu).elim
      · exact Or.inr ⟨hvu, huW⟩
    · have huWc : u ∈ Wᶜ := huW
      rcases (hWc u).mp huWc with rfl | rfl | rfl
      · exact Or.inl (Set.mem_insert u {y})
      · exact Or.inl (Set.mem_insert_of_mem x (Set.mem_singleton u))
      · exact (hzI huI).elim
  have hxy_le : ({x, y} : Set (Fin n)).ncard ≤ 2 := by
    refine (Set.ncard_insert_le x {y}).trans ?_
    rw [Set.ncard_singleton]
  have hI_card : Imax.ncard ≤ 2 + (G.neighborSet z ∩ W).ncard := by
    have h1 := (Set.ncard_le_ncard hI_sub).trans (Set.ncard_union_le _ _)
    omega
  have hx_not_W : x ∉ W := (hWc x).mpr (Or.inl rfl)
  have hdeg_z : (G.neighborSet z ∩ W).ncard + 1 ≤ G.edgeRingProjDim k :=
    (ncard_neighborSet_inter_add_one_le hadj hx_not_W).trans
      (G.ncard_neighborSet_le_edgeRingProjDim k z)
  have hcov : Imaxᶜ.ncard ≤ G.edgeRingProjDim k :=
    ncard_le_edgeRingProjDim_of_isMinimalVertexCover k (isMinimalVertexCover_compl_iff.mpr hmax)
  have hcompl := Set.ncard_add_ncard_compl Imax
  rw [Nat.card_fin] at hcompl
  omega

/-- For `8 ≤ n`, if `(a, n - 3) ∉ cStar n`, then `(a, n - 3) ∉ graphDepthDim k n`. -/
theorem sub_three_notMem_graphDepthDim_of_notMem_cStar (k : Type*) [Field k] {n : ℕ} {a : ℤ}
    (hn : 8 ≤ n) (hnot : (a, (n : ℤ) - 3) ∉ cStar n) :
    (a, (n : ℤ) - 3) ∉ graphDepthDim k n := by
  intro hmem
  have hbounds := bounds_of_mem_graphDepthDim (by omega) hmem
  have ha_gt : ¬ a ≤ (((2 * n) / 3 : ℕ) : ℤ) - 1 :=
    fun hle ↦ hnot ((mem_cStar_sub_three_iff hbounds.1 hbounds.2.1).mpr hle)
  obtain ⟨G, hconn, hp⟩ := mem_graphDepthDim_iff_edgeRing.mp hmem
  rw [Prod.mk.injEq, edgeRingDim_eq_indepNum] at hp
  rcases hp with ⟨rfl, hb⟩
  have hind : G.indepNum = n - 3 := by omega
  have hab := G.edgeRingProjDim_add_edgeRingDepth k
  rw [Nat.card_fin] at hab
  have hp_le : G.edgeRingProjDim k ≤ (n + 2) / 3 := by omega
  obtain ⟨W₀, hW₀⟩ := G.exists_isNIndepSet_indepNum
  let W : Set (Fin n) := (W₀ : Set (Fin n))
  have hW_ind : G.IsIndepSet W := hW₀.isIndepSet
  have hW_card : W.ncard = n - 3 := by rw [Set.ncard_coe_finset, hW₀.card_eq, hind]
  have hWc_card : Wᶜ.ncard = 3 := by
    have hsum := Set.ncard_add_ncard_compl W
    rw [hW_card, Nat.card_fin] at hsum
    omega
  obtain ⟨v₁, v₂, v₃, hne12, hne13, hne23, hWc⟩ := Set.ncard_eq_three.mp hWc_card
  have hWc_iff : ∀ u : Fin n, u ∈ Wᶜ ↔ u = v₁ ∨ u = v₂ ∨ u = v₃ := fun u ↦ by
    rw [hWc, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  by_cases h12 : G.Adj v₁ v₂ <;> by_cases h13 : G.Adj v₁ v₃ <;> by_cases h23 : G.Adj v₂ v₃
  · have hv₁W : v₁ ∉ W := (hWc_iff v₁).mpr (Or.inl rfl)
    have hv₂W : v₂ ∉ W := (hWc_iff v₂).mpr (Or.inr (Or.inl rfl))
    have hv₃W : v₃ ∉ W := (hWc_iff v₃).mpr (Or.inr (Or.inr rfl))
    have hW_sub :
        W ⊆ (G.neighborSet v₁ ∩ W) ∪ (G.neighborSet v₂ ∩ W) ∪ (G.neighborSet v₃ ∩ W) :=
      fun w hw ↦ by
        obtain ⟨v, hvWc, hvw⟩ := exists_adj_compl_of_isIndepSet (by omega) hconn hW_ind hw
        rcases (hWc_iff v).mp hvWc with rfl | rfl | rfl
        · exact Or.inl (Or.inl ⟨hvw, hw⟩)
        · exact Or.inl (Or.inr ⟨hvw, hw⟩)
        · exact Or.inr ⟨hvw, hw⟩
    have hcov_card : W.ncard ≤
        (G.neighborSet v₁ ∩ W).ncard + (G.neighborSet v₂ ∩ W).ncard +
          (G.neighborSet v₃ ∩ W).ncard := by
      have h1 := (Set.ncard_le_ncard hW_sub).trans (Set.ncard_union_le _ _)
      have h2 := Set.ncard_union_le (G.neighborSet v₁ ∩ W) (G.neighborSet v₂ ∩ W)
      omega
    have hd1 : (G.neighborSet v₁ ∩ W).ncard + 2 ≤ G.edgeRingProjDim k :=
      (ncard_neighborSet_inter_add_two_le hne23 h12 h13 hv₂W hv₃W).trans
        (G.ncard_neighborSet_le_edgeRingProjDim k v₁)
    have hd2 : (G.neighborSet v₂ ∩ W).ncard + 2 ≤ G.edgeRingProjDim k :=
      (ncard_neighborSet_inter_add_two_le hne13 h12.symm h23 hv₁W hv₃W).trans
        (G.ncard_neighborSet_le_edgeRingProjDim k v₂)
    have hd3 : (G.neighborSet v₃ ∩ W).ncard + 2 ≤ G.edgeRingProjDim k :=
      (ncard_neighborSet_inter_add_two_le hne12 h13.symm h23.symm hv₁W hv₂W).trans
        (G.ncard_neighborSet_le_edgeRingProjDim k v₃)
    omega
  · exact absurd (natCard_le_two_mul_projDim_add_one_of_compl_three k (by omega) hconn hW_ind
      (x := v₂) (y := v₃) (z := v₁) (fun u ↦ by rw [hWc_iff]; tauto) h23 h12) (by omega)
  · exact absurd (natCard_le_two_mul_projDim_add_one_of_compl_three k (by omega) hconn hW_ind
      (x := v₁) (y := v₃) (z := v₂) (fun u ↦ by rw [hWc_iff]; tauto) h13 h12.symm) (by omega)
  · exact absurd (natCard_le_two_mul_projDim_add_one_of_compl_three k (by omega) hconn hW_ind
      (x := v₂) (y := v₃) (z := v₁) (fun u ↦ by rw [hWc_iff]; tauto) h23 h12) (by omega)
  · exact absurd (natCard_le_two_mul_projDim_add_one_of_compl_three k (by omega) hconn hW_ind
      (x := v₁) (y := v₂) (z := v₃) hWc_iff h12 h13.symm) (by omega)
  · exact absurd (natCard_le_two_mul_projDim_add_one_of_compl_three k (by omega) hconn hW_ind
      (x := v₃) (y := v₂) (z := v₁) (fun u ↦ by rw [hWc_iff]; tauto)
      (fun h ↦ h23 h.symm) h13) (by omega)
  · exact absurd (natCard_le_two_mul_projDim_add_one_of_compl_three k (by omega) hconn hW_ind
      (x := v₂) (y := v₁) (z := v₃) (fun u ↦ by rw [hWc_iff]; tauto)
      (fun h ↦ h12 h.symm) h23.symm) (by omega)
  · have hWc_ind : G.IsIndepSet Wᶜ := by
      intro x hx y hy hxy hadj
      rcases (hWc_iff x).mp hx with hx_eq | hx_eq | hx_eq <;>
        rcases (hWc_iff y).mp hy with hy_eq | hy_eq | hy_eq <;>
        subst hx_eq hy_eq
      · exact hxy rfl
      · exact h12 hadj
      · exact h13 hadj
      · exact h12 hadj.symm
      · exact hxy rfl
      · exact h23 hadj
      · exact h13 hadj.symm
      · exact h23 hadj.symm
      · exact hxy rfl
    have hW_le := ncard_le_edgeRingProjDim_of_isIndepSet_compl k (by omega) hconn hW_ind hWc_ind
    omega

/-! ### 4. Main Inclusion for Depth–Dimension Pairs with `b ≥ n - 3` -/

/-- For `2 ≤ n`, every pair `(a, b) ∈ graphDepthDim k n` with `n - 3 ≤ b` belongs to `cStar n`. -/
theorem mem_cStar_of_mem_graphDepthDim_of_sub_three_le {k : Type*} [Field k] {n : ℕ} {a b : ℤ}
    (hn : 2 ≤ n) (hmem : (a, b) ∈ graphDepthDim k n) (hb : (n : ℤ) - 3 ≤ b) :
    (a, b) ∈ cStar n := by
  have ⟨ha1, hab, hbn1⟩ := bounds_of_mem_graphDepthDim hn hmem
  by_cases heq : a = b
  · subst heq
    exact mem_cStar_of_diag_mem_graphDepthDim hn hmem
  · by_cases hbn1_eq : b = (n : ℤ) - 1
    · subst hbn1_eq
      have ha_eq := eq_one_of_sub_one_mem_graphDepthDim hmem
      rw [ha_eq]
      exact one_sub_one_mem_cStar hn
    · by_contra hnot
      have hc' : (a, b) ∈ cPrime n := mem_cPrime_iff.mpr ⟨⟨ha1, by omega, by omega⟩, hnot⟩
      rcases (by omega : b = (n : ℤ) - 2 ∨ b = (n : ℤ) - 3) with rfl | rfl
      · exact sub_two_notMem_graphDepthDim_of_notMem_cStar k (by omega) hnot hmem
      · by_cases hn6 : n ≤ 6
        · rw [cPrime_eq_empty_of_le_six hn6] at hc'
          exact hc'
        · by_cases hn7 : n = 7
          · subst hn7
            rw [cPrime_seven, Set.mem_singleton_iff, Prod.mk.injEq] at hc'
            omega
          · exact sub_three_notMem_graphDepthDim_of_notMem_cStar k (by omega) hnot hmem

end LargeIndependenceExclusions

end Papers.arxiv_2301_04763

end
