module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qianfen Liao, Weijun Liu, "The group vertex
   magicness of unicyclic and bicyclic graphs", arXiv:2303.04588,
   https://arxiv.org/abs/2303.04588. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_04588.BicyclicProps
public import Papers.arxiv_2303_04588.UnicyclicSmallDiam

import PaperLib.Combinatorics.SimpleGraph.ChainDecomposition
import PaperLib.Combinatorics.SimpleGraph.TricyclicBase.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Classification of Group Vertex Magic Bicyclic Graphs of Diameter `3` (`arXiv:2303.04588v2`)

Formalizes the classification theorem (Theorem 4.15) in Section 4 of Qianfen Liao and Weijun Liu,
*The group vertex magicness of unicyclic graphs and bicyclic graphs* (`arXiv:2303.04588v2`): a
finite bicyclic simple graph `G` of diameter `3` is group vertex magic if and only if it is
isomorphic to `bicyclicM11 0 0` (equivalently `m11Core`). All results are proved under standard
Lean axioms.

## Main declarations

- `exists_twoCore_of_isBicyclic`: iterated `deletePendants` projection onto a pendant-free
  bicyclic `2`-core with exact metric and witness invariants.
- `not_isGroupVertexMagic_of_isBicyclic_diam_three_exists_isPendant`: no group vertex magic
  bicyclic graph of diameter `3` contains a pendant vertex.
- `thm_4_15_bicyclic_diam_three_isGroupVertexMagic_core_iff`: `G.IsGroupVertexMagic ↔ Nonempty
  (G ≃g m11Core)` for bicyclic `G` of diameter `3`.
- `thm_4_15_bicyclic_diam_three_isGroupVertexMagic_iff`: Theorem 4.15 of `arXiv:2303.04588v2`,
  `G.IsGroupVertexMagic ↔ Nonempty (G ≃g bicyclicM11 0 0)`.

## Source correspondence

Section 4, Theorem 4.15 (lines 721–725) of
`The-group-vertex-magicness-of-unicyclic-and-bicyclic-graphs.tex`
(`arXiv:2303.04588v2`).

## Formalization Notes

None for Theorem 4.15.
-/

public section

open scoped Finset

namespace Papers.arxiv_2303_04588

open SimpleGraph

/-! ### 1. Bicyclic Degree Bounds and Iterated 2-Core Projection -/

private lemma four_le_card_of_isBicyclic {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hBi : G.IsBicyclic) : 4 ≤ Fintype.card V := by
  classical
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hdeg_le : ∀ v : V, G.degree v ≤ Fintype.card V - 1 := fun v ↦ by
    rw [← card_neighborFinset_eq_degree]
    have hsub : G.neighborFinset v ⊆ Finset.univ.erase v := fun w hw ↦
      Finset.mem_erase.mpr
        ⟨(G.ne_of_adj ((mem_neighborFinset G v w).mp hw)).symm, Finset.mem_univ _⟩
    simpa using Finset.card_le_card hsub
  have hle : ∑ v : V, G.degree v ≤ ∑ _v : V, (Fintype.card V - 1) :=
    Finset.sum_le_sum fun v _ ↦ hdeg_le v
  have hconst : ∑ _v : V, (Fintype.card V - 1) = Fintype.card V * (Fintype.card V - 1) := by simp
  rw [hBi.2] at hsum
  have hcard : 2 * (Fintype.card V + 1) ≤ Fintype.card V * (Fintype.card V - 1) := by omega
  by_contra hlt
  have hlt' : Fintype.card V < 4 := by omega
  interval_cases h : Fintype.card V <;> simp_all

private lemma two_le_degree_of_isBicyclic_not_isPendant {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hBi : G.IsBicyclic)
    (hNoPend : ∀ v : V, ¬ G.IsPendant v) (v : V) : 2 ≤ G.degree v :=
  G.two_le_degree_of_mem_nonPendantSet hBi.1 hBi.not_isAcyclic
    (mem_nonPendantSet_iff.mpr (hNoPend v))

private lemma sum_degree_sub_two_eq_two_of_isBicyclic {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hBi : G.IsBicyclic)
    (hNoPend : ∀ v : V, ¬ G.IsPendant v) :
    ∑ v : V, (G.degree v - 2) = 2 := by
  have hmin := two_le_degree_of_isBicyclic_not_isPendant hBi hNoPend
  have hsum : ∑ v : V, (G.degree v - 2) + ∑ _v : V, 2 = ∑ v : V, G.degree v := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ by have := hmin v; omega
  have hconst : ∑ _v : V, (2 : ℕ) = 2 * Fintype.card V := by simp [mul_comm]
  have hhand := G.sum_degrees_eq_twice_card_edges
  rw [hBi.2] at hhand
  omega

private lemma degree_le_of_emb_adj_iff {S V : Type*} [Fintype S] [Fintype V]
    {H : SimpleGraph S} {G : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel G.Adj]
    (ι : S ↪ V) (hAdj : ∀ u v : S, H.Adj u v ↔ G.Adj (ι u) (ι v)) (u : S) :
    H.degree u ≤ G.degree (ι u) := by
  classical
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
    ← Finset.card_map ι]
  refine Finset.card_le_card fun w hw ↦ ?_
  simp only [Finset.mem_map, mem_neighborFinset] at hw ⊢
  obtain ⟨v, huv, rfl⟩ := hw
  exact (hAdj u v).mp huv

private noncomputable def stepProj {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hConn : G.Connected) (hCyc : ¬ G.IsAcyclic) (x : V) :
    G.nonPendantSet :=
  if hp : G.IsPendant x then
    ⟨hp.existsUnique_adj.choose,
      G.not_adj_of_isPendant_of_not_isAcyclic hConn hCyc hp hp.existsUnique_adj.choose_spec.1⟩
  else ⟨x, mem_nonPendantSet_iff.mpr hp⟩

private lemma stepProj_of_nonPendant {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hConn : G.Connected) (hCyc : ¬ G.IsAcyclic)
    (w : G.nonPendantSet) : stepProj hConn hCyc w.1 = w := by
  dsimp only [stepProj]
  split_ifs with hp
  · exact False.elim (mem_nonPendantSet_iff.mp w.2 hp)
  · rfl

private lemma stepProj_of_isPendant {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hConn : G.Connected) (hCyc : ¬ G.IsAcyclic)
    {x : V} (hx : G.IsPendant x) (w : G.nonPendantSet) (hxw : G.Adj x w.1) :
    stepProj hConn hCyc x = w := by
  dsimp only [stepProj]
  split_ifs
  exact Subtype.ext (hx.existsUnique_adj.unique hx.existsUnique_adj.choose_spec.1 hxw)

private lemma stepProj_adj_of_isPendant {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hConn : G.Connected) (hCyc : ¬ G.IsAcyclic)
    {x : V} (hx : G.IsPendant x) : G.Adj x (stepProj hConn hCyc x).1 := by
  dsimp only [stepProj]
  split_ifs
  exact hx.existsUnique_adj.choose_spec.1

private lemma stepProj_val_of_not_isPendant {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hConn : G.Connected) (hCyc : ¬ G.IsAcyclic)
    {x : V} (hx : ¬ G.IsPendant x) : (stepProj hConn hCyc x).1 = x := by
  dsimp only [stepProj]
  split_ifs
  rfl

private lemma dist_stepProj_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hConn : G.Connected) (hCyc : ¬ G.IsAcyclic) (x y : V) :
    (G.deletePendants).dist (stepProj hConn hCyc x) (stepProj hConn hCyc y) ≤ G.dist x y := by
  by_cases hx : G.IsPendant x <;> by_cases hy : G.IsPendant y
  · by_cases hxy : x = y
    · subst hxy; simp
    · have h1 : G.dist x y = 1 + G.dist (stepProj hConn hCyc x).1 y :=
        dist_eq_one_add_of_isPendant hConn hx (stepProj_adj_of_isPendant hConn hCyc hx)
          (Ne.symm hxy)
      have hne : (stepProj hConn hCyc x).1 ≠ y := fun h ↦
        (mem_nonPendantSet_iff.mp (stepProj hConn hCyc x).2) (h ▸ hy)
      have h2 : G.dist y (stepProj hConn hCyc x).1 =
          1 + G.dist (stepProj hConn hCyc y).1 (stepProj hConn hCyc x).1 :=
        dist_eq_one_add_of_isPendant hConn hy (stepProj_adj_of_isPendant hConn hCyc hy) hne
      calc (G.deletePendants).dist (stepProj hConn hCyc x) (stepProj hConn hCyc y)
          = G.dist (stepProj hConn hCyc y).1 (stepProj hConn hCyc x).1 :=
            (dist_deletePendants_eq hConn hCyc _ _).trans G.dist_comm
        _ ≤ G.dist y (stepProj hConn hCyc x).1 := by rw [h2]; omega
        _ ≤ G.dist x y := by rw [h1, G.dist_comm (u := (stepProj hConn hCyc x).1)]; omega
  · let wy : G.nonPendantSet := ⟨y, mem_nonPendantSet_iff.mpr hy⟩
    have hwy : stepProj hConn hCyc y = wy := stepProj_of_nonPendant hConn hCyc wy
    have hne : y ≠ x := fun h ↦ hy (h ▸ hx)
    have h1 := dist_eq_one_add_of_isPendant hConn hx (stepProj_adj_of_isPendant hConn hCyc hx) hne
    rw [hwy]
    calc (G.deletePendants).dist (stepProj hConn hCyc x) wy
        = G.dist (stepProj hConn hCyc x).1 y := dist_deletePendants_eq hConn hCyc _ wy
      _ ≤ G.dist x y := by rw [h1]; omega
  · let wx : G.nonPendantSet := ⟨x, mem_nonPendantSet_iff.mpr hx⟩
    have hwx : stepProj hConn hCyc x = wx := stepProj_of_nonPendant hConn hCyc wx
    have hne : x ≠ y := fun h ↦ hx (h ▸ hy)
    have h1 := dist_eq_one_add_of_isPendant hConn hy (stepProj_adj_of_isPendant hConn hCyc hy) hne
    rw [hwx]
    calc (G.deletePendants).dist wx (stepProj hConn hCyc y)
        = G.dist (stepProj hConn hCyc y).1 x :=
          (dist_deletePendants_eq hConn hCyc wx _).trans G.dist_comm
      _ ≤ G.dist y x := by rw [h1]; omega
      _ = G.dist x y := G.dist_comm
  · let wx : G.nonPendantSet := ⟨x, mem_nonPendantSet_iff.mpr hx⟩
    let wy : G.nonPendantSet := ⟨y, mem_nonPendantSet_iff.mpr hy⟩
    rw [stepProj_of_nonPendant hConn hCyc wx, stepProj_of_nonPendant hConn hCyc wy,
      dist_deletePendants_eq hConn hCyc wx wy]

private lemma one_add_dist_stepProj_of_isPendant {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hConn : G.Connected) (hCyc : ¬ G.IsAcyclic)
    {x : V} (hx : G.IsPendant x) (u : G.nonPendantSet) :
    1 + (G.deletePendants).dist (stepProj hConn hCyc x) u = G.dist x u.1 := by
  have hne : u.1 ≠ x := fun h ↦ (mem_nonPendantSet_iff.mp u.2) (h ▸ hx)
  rw [dist_eq_one_add_of_isPendant hConn hx (stepProj_adj_of_isPendant hConn hCyc hx) hne,
    dist_deletePendants_eq hConn hCyc]

private lemma exists_twoCore_of_isBicyclic_aux.{u} :
    ∀ (n : ℕ) {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj],
      Fintype.card V = n → G.IsBicyclic →
      (∀ v : V, ¬ G.IsPendant v) ∨
      ∃ (S : Type u) (_ : Fintype S) (H : SimpleGraph S) (_ : DecidableRel H.Adj)
        (ι : S ↪ V) (π : V → S),
        H.IsBicyclic ∧ (∀ u : S, ¬ H.IsPendant u) ∧
        (∀ u : S, π (ι u) = u) ∧ (∀ u v : S, H.Adj u v ↔ G.Adj (ι u) (ι v)) ∧
        (∀ x y : V, H.dist (π x) (π y) ≤ G.dist x y) ∧
        (∀ x : V, x ∉ Set.range ι → ∀ u : S, 1 + H.dist (π x) u ≤ G.dist x (ι u)) ∧
        (∀ x y : V, x ∉ Set.range ι → y ∉ Set.range ι → π x ≠ π y →
          2 + H.dist (π x) (π y) ≤ G.dist x y) ∧
        (∀ u : S, H.degree u < G.degree (ι u) → ∃ x : V, x ∉ Set.range ι ∧ π x = u) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G _ hcard hBi
    by_cases hp : ∀ v : V, ¬ G.IsPendant v
    · exact Or.inl hp
    · right
      push Not at hp
      obtain ⟨v₀, hv₀⟩ := hp
      have hConn : G.Connected := hBi.1
      have hCyc : ¬ G.IsAcyclic := hBi.not_isAcyclic
      have hBiDel : (G.deletePendants).IsBicyclic := hBi.deletePendants
      have hlt : Fintype.card G.nonPendantSet < n := by
        subst hcard
        exact Fintype.card_subtype_lt fun hmem ↦ (mem_nonPendantSet_iff.mp hmem) hv₀
      let p₁ : V → G.nonPendantSet := stepProj hConn hCyc
      let emb₁ : G.nonPendantSet ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
      rcases ih (Fintype.card G.nonPendantSet) hlt rfl hBiDel with hNoPend₁ |
        ⟨S, hFinS, H, hDecH, ι₁, π₁, hBiH, hNoPendH, hπ₁_ι₁, hAdj₁, hdist₁, hdist1₁, hdist2₁,
          hwit₁⟩
      · refine ⟨G.nonPendantSet, inferInstance, G.deletePendants, inferInstance, emb₁, p₁,
          hBiDel, hNoPend₁, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · exact fun w ↦ stepProj_of_nonPendant hConn hCyc w
        · exact fun u v ↦ deletePendants_adj
        · exact fun x y ↦ dist_stepProj_le hConn hCyc x y
        · intro x hx u
          have hpx : G.IsPendant x := by
            by_contra hnp
            exact hx ⟨⟨x, mem_nonPendantSet_iff.mpr hnp⟩, rfl⟩
          exact (one_add_dist_stepProj_of_isPendant hConn hCyc hpx u).le
        · intro x y hx hy hne
          have hpx : G.IsPendant x := by
            by_contra hnp
            exact hx ⟨⟨x, mem_nonPendantSet_iff.mpr hnp⟩, rfl⟩
          have hpy : G.IsPendant y := by
            by_contra hnp
            exact hy ⟨⟨y, mem_nonPendantSet_iff.mpr hnp⟩, rfl⟩
          have hxy : y ≠ x := fun h ↦ hne (congrArg p₁ h.symm)
          have hne' : (p₁ x).1 ≠ y := fun h ↦ (mem_nonPendantSet_iff.mp (p₁ x).2) (h ▸ hpy)
          rw [dist_eq_one_add_of_isPendant hConn hpx
              (stepProj_adj_of_isPendant hConn hCyc hpx) hxy,
            G.dist_comm (u := (p₁ x).1),
            dist_eq_one_add_of_isPendant hConn hpy
              (stepProj_adj_of_isPendant hConn hCyc hpy) hne',
            G.dist_comm (u := (p₁ y).1),
            ← dist_deletePendants_eq hConn hCyc (p₁ x) (p₁ y)]
          omega
        · intro u hlt_deg
          have hnot :=
            (G.degree_eq_degree_deletePendants_iff u).not.mp (Nat.ne_of_lt hlt_deg).symm
          push Not at hnot
          obtain ⟨x, hux, hpx⟩ := hnot
          refine ⟨x, ?_, stepProj_of_isPendant hConn hCyc hpx u hux.symm⟩
          rintro ⟨w, rfl⟩
          exact (mem_nonPendantSet_iff.mp w.2) hpx
      · let ι : S ↪ V := ι₁.trans emb₁
        let π : V → S := π₁ ∘ p₁
        have hp₁_not_range : ∀ {x : V}, x ∉ Set.range ι → ¬ G.IsPendant x →
            p₁ x ∉ Set.range ι₁ := by
          intro x hx hnpx ⟨s, hs⟩
          apply hx
          refine ⟨s, ?_⟩
          have hval := congrArg Subtype.val hs
          rwa [stepProj_val_of_not_isPendant hConn hCyc hnpx] at hval
        refine ⟨S, hFinS, H, hDecH, ι, π, hBiH, hNoPendH, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro s
          change π₁ (stepProj hConn hCyc (ι₁ s).1) = s
          rw [stepProj_of_nonPendant hConn hCyc (ι₁ s), hπ₁_ι₁ s]
        · intro u v
          exact (hAdj₁ u v).trans deletePendants_adj
        · intro x y
          exact (hdist₁ (p₁ x) (p₁ y)).trans (dist_stepProj_le hConn hCyc x y)
        · intro x hx u
          change 1 + H.dist (π₁ (p₁ x)) u ≤ G.dist x (ι₁ u).1
          by_cases hpx : G.IsPendant x
          · have h1 := one_add_dist_stepProj_of_isPendant hConn hCyc hpx (ι₁ u)
            have h2 := hdist₁ (p₁ x) (ι₁ u)
            rw [hπ₁_ι₁ u] at h2
            change H.dist (π₁ (p₁ x)) u ≤ (G.deletePendants).dist (p₁ x) (ι₁ u) at h2
            change 1 + (G.deletePendants).dist (p₁ x) (ι₁ u) = G.dist x (ι₁ u).1 at h1
            omega
          · have h1 := hdist1₁ (p₁ x) (hp₁_not_range hx hpx) u
            have hv := stepProj_val_of_not_isPendant hConn hCyc hpx
            have hdeq : (G.deletePendants).dist (p₁ x) (ι₁ u) = G.dist x (ι₁ u).1 := by
              rw [dist_deletePendants_eq hConn hCyc, hv]
            omega
        · intro x y hx hy hne
          have h1step : ∀ {a b : V}, G.IsPendant a → ¬ G.IsPendant b →
              b ∉ Set.range ι → π₁ (p₁ a) ≠ π₁ (p₁ b) →
              2 + H.dist (π₁ (p₁ a)) (π₁ (p₁ b)) ≤ G.dist a b := by
            intro a b hpa hnpb hb hne'
            have hab : b ≠ a := fun h ↦ hnpb (h ▸ hpa)
            have hda : G.dist a b = 1 + (G.deletePendants).dist (p₁ a) (p₁ b) := by
              rw [dist_eq_one_add_of_isPendant hConn hpa
                  (stepProj_adj_of_isPendant hConn hCyc hpa) hab,
                dist_deletePendants_eq hConn hCyc,
                stepProj_val_of_not_isPendant hConn hCyc hnpb]
            have hpb_nr : p₁ b ∉ Set.range ι₁ := hp₁_not_range hb hnpb
            by_cases hpa_r : p₁ a ∈ Set.range ι₁
            · obtain ⟨u, hu⟩ := hpa_r
              have h1 := hdist1₁ (p₁ b) hpb_nr u
              rw [hu, H.dist_comm, (G.deletePendants).dist_comm] at h1
              have hu' : π₁ (p₁ a) = u := by rw [← hu, hπ₁_ι₁ u]
              rw [← hu'] at h1
              omega
            · have h2 := hdist2₁ (p₁ a) (p₁ b) hpa_r hpb_nr hne'
              omega
          by_cases hpx : G.IsPendant x <;> by_cases hpy : G.IsPendant y
          · have hxy : y ≠ x := fun h ↦ hne (congrArg π h.symm)
            have hne' : (p₁ x).1 ≠ y := fun h ↦ (mem_nonPendantSet_iff.mp (p₁ x).2) (h ▸ hpy)
            have hd : G.dist x y = 2 + (G.deletePendants).dist (p₁ x) (p₁ y) := by
              rw [dist_eq_one_add_of_isPendant hConn hpx
                  (stepProj_adj_of_isPendant hConn hCyc hpx) hxy,
                G.dist_comm (u := (p₁ x).1),
                dist_eq_one_add_of_isPendant hConn hpy
                  (stepProj_adj_of_isPendant hConn hCyc hpy) hne',
                G.dist_comm (u := (p₁ y).1), ← dist_deletePendants_eq hConn hCyc (p₁ x) (p₁ y)]
              omega
            have h2 := hdist₁ (p₁ x) (p₁ y)
            dsimp only [π, Function.comp_apply] at *
            omega
          · exact h1step hpx hpy hy hne
          · rw [H.dist_comm, G.dist_comm]
            exact h1step hpy hpx hx hne.symm
          · have h2 := hdist2₁ (p₁ x) (p₁ y) (hp₁_not_range hx hpx) (hp₁_not_range hy hpy) hne
            have hvx := stepProj_val_of_not_isPendant hConn hCyc hpx
            have hvy := stepProj_val_of_not_isPendant hConn hCyc hpy
            rwa [dist_deletePendants_eq hConn hCyc, hvx, hvy] at h2
        · intro u hlt_deg
          have hle1 : H.degree u ≤ (G.deletePendants).degree (ι₁ u) :=
            degree_le_of_emb_adj_iff ι₁ hAdj₁ u
          have hle2 : (G.deletePendants).degree (ι₁ u) ≤ G.degree (ι₁ u).1 :=
            G.degree_deletePendants_le (ι₁ u)
          change H.degree u < G.degree (ι₁ u).1 at hlt_deg
          by_cases hlt1 : H.degree u < (G.deletePendants).degree (ι₁ u)
          · obtain ⟨z, hz_nr, hπz⟩ := hwit₁ u hlt1
            refine ⟨z.1, ?_, ?_⟩
            · rintro ⟨s, hs⟩
              exact hz_nr ⟨s, Subtype.ext hs⟩
            · dsimp only [π, p₁, Function.comp_apply]
              rw [stepProj_of_nonPendant hConn hCyc z, hπz]
          · have hlt2 : (G.deletePendants).degree (ι₁ u) < G.degree (ι₁ u).1 := by omega
            have hnot := (G.degree_eq_degree_deletePendants_iff (ι₁ u)).not.mp
              (Nat.ne_of_lt hlt2).symm
            push Not at hnot
            obtain ⟨x, hux, hpx⟩ := hnot
            refine ⟨x, ?_, ?_⟩
            · rintro ⟨s, hs⟩
              change (ι₁ s).1 = x at hs
              exact (mem_nonPendantSet_iff.mp (ι₁ s).2) (hs ▸ hpx)
            · dsimp only [π, p₁, Function.comp_apply]
              rw [stepProj_of_isPendant hConn hCyc hpx (ι₁ u) hux.symm, hπ₁_ι₁ u]

/-- Every finite bicyclic simple graph `G` is either pendant-free or projects onto a finite
pendant-free bicyclic `2`-core `(S, H, ι, π)` with exact distance and witness properties. -/
theorem exists_twoCore_of_isBicyclic.{u} {V : Type u} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hBi : G.IsBicyclic) :
    (∀ v : V, ¬ G.IsPendant v) ∨
    ∃ (S : Type u) (_ : Fintype S) (H : SimpleGraph S) (_ : DecidableRel H.Adj)
      (ι : S ↪ V) (π : V → S),
      H.IsBicyclic ∧ (∀ u : S, ¬ H.IsPendant u) ∧
      (∀ u : S, π (ι u) = u) ∧ (∀ u v : S, H.Adj u v ↔ G.Adj (ι u) (ι v)) ∧
      (∀ x y : V, H.dist (π x) (π y) ≤ G.dist x y) ∧
      (∀ x : V, x ∉ Set.range ι → ∀ u : S, 1 + H.dist (π x) u ≤ G.dist x (ι u)) ∧
      (∀ x y : V, x ∉ Set.range ι → y ∉ Set.range ι → π x ≠ π y →
        2 + H.dist (π x) (π y) ≤ G.dist x y) ∧
      (∀ u : S, H.degree u < G.degree (ι u) → ∃ x : V, x ∉ Set.range ι ∧ π x = u) :=
  exists_twoCore_of_isBicyclic_aux (Fintype.card V) rfl hBi

/-! ### 2. Eliminating Graphs with Pendant Vertices -/

private lemma card_degTwo_le_two_of_clique {S : Type*} [Fintype S]
    {H : SimpleGraph S} [DecidableRel H.Adj] (hConn : H.Connected) (hcard : 4 ≤ Fintype.card S)
    {S₂ : Finset S} (hdeg : ∀ u ∈ S₂, H.degree u = 2)
    (hclique : ∀ u ∈ S₂, ∀ v ∈ S₂, u ≠ v → H.Adj u v) :
    S₂.card ≤ 2 := by
  classical
  by_contra hgt
  have h3 : 3 ≤ S₂.card := by omega
  obtain ⟨u₁, hu₁, u₂, hu₂, u₃, hu₃, h12, h13, h23⟩ :
      ∃ u₁ ∈ S₂, ∃ u₂ ∈ S₂, ∃ u₃ ∈ S₂, u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ := by
    obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp (by omega : 0 < S₂.card)
    have hcard1 : 2 ≤ (S₂.erase u₁).card := by rw [Finset.card_erase_of_mem hu₁]; omega
    obtain ⟨u₂, hu₂'⟩ := Finset.card_pos.mp (by omega : 0 < (S₂.erase u₁).card)
    have h21 : u₂ ≠ u₁ := (Finset.mem_erase.mp hu₂').1
    have hu₂ : u₂ ∈ S₂ := (Finset.mem_erase.mp hu₂').2
    have hcard2 : 1 ≤ ((S₂.erase u₁).erase u₂).card := by
      rw [Finset.card_erase_of_mem hu₂']; omega
    obtain ⟨u₃, hu₃'⟩ := Finset.card_pos.mp hcard2
    have h32 : u₃ ≠ u₂ := (Finset.mem_erase.mp hu₃').1
    have hu₃'' := Finset.mem_erase.mp (Finset.mem_erase.mp hu₃').2
    exact ⟨u₁, hu₁, u₂, hu₂, u₃, hu₃''.2, h21.symm, hu₃''.1.symm, h32.symm⟩
  have hnb : ∀ a ∈ ({u₁, u₂, u₃} : Finset S),
      H.neighborFinset a ⊆ ({u₁, u₂, u₃} : Finset S) := by
    have hsub_eq : ∀ {a b c : S}, a ∈ S₂ → b ∈ S₂ → c ∈ S₂ →
        a ≠ b → a ≠ c → b ≠ c → H.neighborFinset a = {b, c} :=
      fun {a b c} ha hb hc hab hac hbc ↦ by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rw [mem_neighborFinset]
        rcases hw with hwb | hwc
        · rw [hwb]; exact hclique a ha b hb hab
        · rw [hwc]; exact hclique a ha c hc hac
      · rw [Finset.card_pair hbc, card_neighborFinset_eq_degree, hdeg a ha]
    intro a ha w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · rw [hsub_eq hu₁ hu₂ hu₃ h12 h13 h23] at hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢
      rcases hw with rfl | rfl <;> simp
    · rw [hsub_eq hu₂ hu₁ hu₃ h12.symm h23 h13] at hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢
      rcases hw with rfl | rfl <;> simp
    · rw [hsub_eq hu₃ hu₁ hu₂ h13.symm h23.symm h12] at hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢
      rcases hw with rfl | rfl <;> simp
  have hclosed : ∀ {a b : S}, H.Walk a b →
      a ∈ ({u₁, u₂, u₃} : Finset S) → b ∈ ({u₁, u₂, u₃} : Finset S) := by
    intro a b w
    induction w with
    | nil => exact id
    | @cons x y _ hxy _ ih =>
      intro hx
      exact ih (hnb x hx ((mem_neighborFinset H x y).mpr hxy))
  have hnot_sub : ¬ (Finset.univ : Finset S) ⊆ {u₁, u₂, u₃} := fun hsub ↦ by
    have hle := Finset.card_le_card hsub
    have h3c : ({u₁, u₂, u₃} : Finset S).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)
    rw [Finset.card_univ] at hle
    omega
  obtain ⟨w, _, hw⟩ := Finset.not_subset.mp hnot_sub
  obtain ⟨p⟩ := hConn u₁ w
  exact hw (hclosed p (Finset.mem_insert_self u₁ _))

/-- No group vertex magic bicyclic graph of diameter `3` contains a pendant vertex. -/
theorem not_isGroupVertexMagic_of_isBicyclic_diam_three_exists_isPendant {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hBi : G.IsBicyclic) (hdiam : G.diam = 3)
    (hp : ∃ v : V, G.IsPendant v) : ¬ G.IsGroupVertexMagic := by
  classical
  intro hMagic
  obtain ⟨v₀, hv₀⟩ := hp
  have hodd : ∀ x : V, G.degree x % 2 = 1 := fun x ↦ by
    have hpar := isVertexMagic_zmod_two_iff.mp (hMagic.isVertexMagic (ZMod 2)) x v₀
    rwa [isPendant_iff.mp hv₀] at hpar
  rcases exists_twoCore_of_isBicyclic hBi with hNo |
    ⟨S, _, H, _, ι, π, hBiH, hNoPendH, _, hAdj, _, _, hdist2, hWit⟩
  · exact hNo v₀ hv₀
  · have hminH := two_le_degree_of_isBicyclic_not_isPendant hBiH hNoPendH
    have hcardS : 4 ≤ Fintype.card S := four_le_card_of_isBicyclic hBiH
    have hed : G.ediam ≠ ⊤ := connected_ediam_ne_top hBi.1
    let S₂ : Finset S := Finset.univ.filter fun u : S ↦ H.degree u = 2
    have hwitS₂ : ∀ u ∈ S₂, ∃ x : V, x ∉ Set.range ι ∧ π x = u := fun u hu ↦ by
      have hdeg2 : H.degree u = 2 := (Finset.mem_filter.mp hu).2
      have hle : H.degree u ≤ G.degree (ι u) := degree_le_of_emb_adj_iff ι hAdj u
      have hne2 : G.degree (ι u) ≠ 2 := fun h ↦ by have := hodd (ι u); omega
      exact hWit u (by omega)
    have hclique : ∀ u ∈ S₂, ∀ v ∈ S₂, u ≠ v → H.Adj u v := by
      intro u hu v hv huv
      obtain ⟨xu, hxu_nr, hπu⟩ := hwitS₂ u hu
      obtain ⟨xv, hxv_nr, hπv⟩ := hwitS₂ v hv
      have hπne : π xu ≠ π xv := by rw [hπu, hπv]; exact huv
      have h2 := hdist2 xu xv hxu_nr hxv_nr hπne
      have hdiam_le := G.dist_le_diam hed (u := xu) (v := xv)
      have hpos : 0 < H.dist u v := hBiH.1.pos_dist_of_ne huv
      rw [hπu, hπv] at h2
      have hd1 : H.dist u v = 1 := by omega
      exact H.dist_eq_one_iff_adj.mp hd1
    have hS2_le : S₂.card ≤ 2 :=
      card_degTwo_le_two_of_clique hBiH.1 hcardS (fun u hu ↦ (Finset.mem_filter.mp hu).2) hclique
    let S₃ : Finset S := Finset.univ.filter fun u : S ↦ H.degree u ≠ 2
    have hpart : S₂.card + S₃.card = Fintype.card S := by
      rw [← Finset.card_univ]
      exact Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (p := fun u : S ↦ H.degree u = 2)
    have hexcess := sum_degree_sub_two_eq_two_of_isBicyclic hBiH hNoPendH
    have hS3_sum : ∑ u ∈ S₃, (H.degree u - 2) = 2 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u : S ↦ H.degree u = 2)
        (fun u : S ↦ H.degree u - 2)] at hexcess
      have hzero : ∑ u ∈ S₂, (H.degree u - 2) = 0 :=
        Finset.sum_eq_zero fun u hu ↦ by have := (Finset.mem_filter.mp hu).2; omega
      change (Finset.univ.filter fun u : S ↦ H.degree u = 2).sum (fun u ↦ H.degree u - 2) +
          (Finset.univ.filter fun u : S ↦ ¬ H.degree u = 2).sum (fun u ↦ H.degree u - 2) =
        2 at hexcess
      rw [hzero, zero_add] at hexcess
      exact hexcess
    have hS3_le : S₃.card ≤ 2 := by
      calc S₃.card = ∑ _u ∈ S₃, 1 := by simp
        _ ≤ ∑ u ∈ S₃, (H.degree u - 2) := Finset.sum_le_sum fun u hu ↦ by
            have := hminH u; have := (Finset.mem_filter.mp hu).2; omega
        _ = 2 := hS3_sum
    have hcard_eq : Fintype.card S = 4 := by omega
    have hS2_eq : S₂.card = 2 := by omega
    have hS3_eq : S₃.card = 2 := by omega
    obtain ⟨u, v, huv, hS2_pair⟩ := Finset.card_eq_two.mp hS2_eq
    obtain ⟨a, b, hab, hS3_pair⟩ := Finset.card_eq_two.mp hS3_eq
    have hS3_deg : ∀ z ∈ S₃, H.degree z = 3 := fun z hz ↦ by
      by_contra hne3
      have hz4 : 2 ≤ H.degree z - 2 := by
        have := hminH z; have := (Finset.mem_filter.mp hz).2; omega
      have hge3 : 3 ≤ ∑ w ∈ S₃, (H.degree w - 2) := by
        rw [← Finset.add_sum_erase _ _ hz]
        have hpos_erase : 1 ≤ ∑ w ∈ S₃.erase z, (H.degree w - 2) := by
          have hcard_er : (S₃.erase z).card = 1 := by rw [Finset.card_erase_of_mem hz, hS3_eq]
          obtain ⟨w₀, hw₀⟩ := Finset.card_eq_one.mp hcard_er
          rw [hw₀, Finset.sum_singleton]
          have hw₀' : w₀ ∈ S₃ := (Finset.mem_erase.mp (hw₀ ▸ Finset.mem_singleton_self w₀)).2
          have := hminH w₀; have := (Finset.mem_filter.mp hw₀').2; omega
        omega
      omega
    have hadj_all : ∀ z ∈ S₃, ∀ w : S, z ≠ w → H.Adj z w := fun z hz w hzw ↦ by
      have hsub : H.neighborFinset z ⊆ Finset.univ.erase z := fun y hy ↦
        Finset.mem_erase.mpr
          ⟨(H.ne_of_adj ((mem_neighborFinset H z y).mp hy)).symm, Finset.mem_univ _⟩
      have heq : H.neighborFinset z = Finset.univ.erase z :=
        Finset.eq_of_subset_of_card_le hsub (by
          rw [Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ,
            card_neighborFinset_eq_degree, hS3_deg z hz, hcard_eq])
      exact (mem_neighborFinset H z w).mp
        (heq ▸ Finset.mem_erase.mpr ⟨hzw.symm, Finset.mem_univ _⟩)
    have hu_mem : u ∈ S₂ := hS2_pair ▸ Finset.mem_insert_self u {v}
    have hv_mem : v ∈ S₂ := hS2_pair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
    have ha_mem : a ∈ S₃ := hS3_pair ▸ Finset.mem_insert_self a {b}
    have hb_mem : b ∈ S₃ := hS3_pair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    have hua : a ≠ u := fun h ↦ by
      have h1 := (Finset.mem_filter.mp hu_mem).2
      have h2 := (Finset.mem_filter.mp ha_mem).2
      exact h2 (h ▸ h1)
    have hub : b ≠ u := fun h ↦ by
      have h1 := (Finset.mem_filter.mp hu_mem).2
      have h2 := (Finset.mem_filter.mp hb_mem).2
      exact h2 (h ▸ h1)
    have hva : a ≠ v := fun h ↦ by
      have h1 := (Finset.mem_filter.mp hv_mem).2
      have h2 := (Finset.mem_filter.mp ha_mem).2
      exact h2 (h ▸ h1)
    have hvb : b ≠ v := fun h ↦ by
      have h1 := (Finset.mem_filter.mp hv_mem).2
      have h2 := (Finset.mem_filter.mp hb_mem).2
      exact h2 (h ▸ h1)
    have hsub3 : ({a, b, v} : Finset S) ⊆ H.neighborFinset u := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [mem_neighborFinset]
      rcases hw with hwa | hwb | hwv
      · rw [hwa]; exact (hadj_all a ha_mem u hua).symm
      · rw [hwb]; exact (hadj_all b hb_mem u hub).symm
      · rw [hwv]; exact hclique u hu_mem v hv_mem huv
    have hcard3 : ({a, b, v} : Finset S).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hva]), Finset.card_pair hvb]
    have hdeg_ge : 3 ≤ H.degree u := by
      rw [← card_neighborFinset_eq_degree, ← hcard3]
      exact Finset.card_le_card hsub3
    have hdeg_u := (Finset.mem_filter.mp hu_mem).2
    omega

/-! ### 3. Bowtie Chain Diameter and Core Isomorphisms -/

private abbrev bowtieChainLen (len : Fin 2 → ℕ) :
    SimpleGraph (Fin 1 ⊕ Σ e : Fin 2, Fin (len e - 1)) :=
  chainGraph (fun _ : Fin 2 ↦ (0 : Fin 1)) (fun _ ↦ (0 : Fin 1)) len

private abbrev bowtieChain (l₀ l₁ : ℕ) :
    SimpleGraph (Fin 1 ⊕ Σ e : Fin 2, Fin (![l₀, l₁] e - 1)) :=
  bowtieChainLen ![l₀, l₁]

private def bowtieWalkUp {len : Fin 2 → ℕ} (h3 : ∀ e : Fin 2, 3 ≤ len e) (e : Fin 2) :
    ∀ (k : ℕ) (hk : k < len e - 1),
      (bowtieChainLen len).Walk (Sum.inr ⟨e, ⟨k, hk⟩⟩) (Sum.inl 0)
  | 0, hk =>
    Walk.cons (show (bowtieChainLen len).Adj (Sum.inr ⟨e, ⟨0, hk⟩⟩) (Sum.inl 0) from
      Or.inl ⟨rfl, rfl⟩) Walk.nil
  | k + 1, hk =>
    have hk' : k < len e - 1 := by omega
    Walk.cons (show (bowtieChainLen len).Adj (Sum.inr ⟨e, ⟨k + 1, hk⟩⟩)
        (Sum.inr ⟨e, ⟨k, hk'⟩⟩) from ⟨rfl, Or.inr rfl⟩) (bowtieWalkUp h3 e k hk')

private lemma bowtieWalkUp_length {len : Fin 2 → ℕ} (h3 : ∀ e : Fin 2, 3 ≤ len e) (e : Fin 2) :
    ∀ (k : ℕ) (hk : k < len e - 1), (bowtieWalkUp h3 e k hk).length = k + 1
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [bowtieWalkUp, Walk.length_cons]
    rw [bowtieWalkUp_length h3 e k (by omega)]

private def bowtieWalkDown {len : Fin 2 → ℕ} (h3 : ∀ e : Fin 2, 3 ≤ len e) (e : Fin 2) :
    ∀ (r k : ℕ) (_hk : k + r = len e - 1) (hlt : k < len e - 1),
      (bowtieChainLen len).Walk (Sum.inr ⟨e, ⟨k, hlt⟩⟩) (Sum.inl 0)
  | 0, _, hk, hlt => by omega
  | 1, k, hk, hlt =>
    Walk.cons (show (bowtieChainLen len).Adj (Sum.inr ⟨e, ⟨k, hlt⟩⟩) (Sum.inl 0) from
      Or.inr ⟨rfl, by dsimp only; omega⟩) Walk.nil
  | r + 2, k, hk, hlt =>
    have hlt' : k + 1 < len e - 1 := by omega
    Walk.cons (show (bowtieChainLen len).Adj (Sum.inr ⟨e, ⟨k, hlt⟩⟩)
        (Sum.inr ⟨e, ⟨k + 1, hlt'⟩⟩) from ⟨rfl, Or.inl rfl⟩)
      (bowtieWalkDown h3 e (r + 1) (k + 1) (by omega) hlt')

private lemma bowtieWalkDown_length {len : Fin 2 → ℕ} (h3 : ∀ e : Fin 2, 3 ≤ len e) (e : Fin 2) :
    ∀ (r k : ℕ) (hk : k + r = len e - 1) (hlt : k < len e - 1),
      (bowtieWalkDown h3 e r k hk hlt).length = r
  | 0, _, hk, hlt => by omega
  | 1, _, _, _ => rfl
  | r + 2, k, hk, hlt => by
    simp only [bowtieWalkDown, Walk.length_cons]
    rw [bowtieWalkDown_length h3 e (r + 1) (k + 1) (by omega) (by omega)]

private def bowtieWalkSeg {len : Fin 2 → ℕ} (e : Fin 2) :
    ∀ (d k j : ℕ) (_hd : k + d = j) (hk : k < len e - 1) (hj : j < len e - 1),
      (bowtieChainLen len).Walk (Sum.inr ⟨e, ⟨k, hk⟩⟩) (Sum.inr ⟨e, ⟨j, hj⟩⟩)
  | 0, k, j, hd, hk, hj =>
    Walk.nil.copy rfl (by
      congr 1
      exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega))))
  | d + 1, k, j, hd, hk, hj =>
    have hk' : k + 1 < len e - 1 := by omega
    Walk.cons (show (bowtieChainLen len).Adj (Sum.inr ⟨e, ⟨k, hk⟩⟩)
        (Sum.inr ⟨e, ⟨k + 1, hk'⟩⟩) from ⟨rfl, Or.inl rfl⟩)
      (bowtieWalkSeg e d (k + 1) j (by omega) hk' hj)

private lemma bowtieWalkSeg_length {len : Fin 2 → ℕ} (e : Fin 2) :
    ∀ (d k j : ℕ) (hd : k + d = j) (hk : k < len e - 1) (hj : j < len e - 1),
      (bowtieWalkSeg (len := len) e d k j hd hk hj).length = d
  | 0, _, _, _, _, _ => by simp [bowtieWalkSeg]
  | d + 1, k, j, hd, hk, hj => by
    simp only [bowtieWalkSeg, Walk.length_cons]
    rw [bowtieWalkSeg_length e d (k + 1) j (by omega) (by omega) hj]

private def dHub (len : Fin 2 → ℕ) : (Fin 1 ⊕ Σ e : Fin 2, Fin (len e - 1)) → ℕ
  | Sum.inl _ => 0
  | Sum.inr ⟨e, i⟩ => min (i.1 + 1) (len e - 1 - i.1)

private lemma dHub_adj {len : Fin 2 → ℕ} (h3 : ∀ e : Fin 2, 3 ≤ len e)
    {x y : Fin 1 ⊕ Σ e : Fin 2, Fin (len e - 1)} (hadj : (bowtieChainLen len).Adj x y) :
    dHub len x ≤ dHub len y + 1 := by
  rcases x with u | ⟨e₁, i₁⟩ <;> rcases y with v | ⟨e₂, i₂⟩
  · exact absurd (Subsingleton.elim u v) hadj.1
  · dsimp only [dHub]; omega
  · rw [chainGraph_adj_inr_inl] at hadj
    dsimp only at hadj
    have := h3 e₁
    have := i₁.2
    dsimp only [dHub]
    rcases hadj with ⟨_, h0⟩ | ⟨_, h1⟩ <;> omega
  · rw [chainGraph_adj_inr_inr] at hadj
    dsimp only at hadj
    obtain ⟨rfl, h | h⟩ := hadj <;>
      · have := h3 e₁; have := i₁.2; have := i₂.2; dsimp only [dHub]; omega

private lemma dHub_le_add_length {len : Fin 2 → ℕ} (h3 : ∀ e : Fin 2, 3 ≤ len e)
    {x y : Fin 1 ⊕ Σ e : Fin 2, Fin (len e - 1)} (w : (bowtieChainLen len).Walk x y) :
    dHub len x ≤ dHub len y + w.length := by
  induction w with
  | nil => simp
  | cons hadj _ ih =>
    have := dHub_adj h3 hadj
    rw [Walk.length_cons]; omega

private lemma dHub_diff_cycle_le_length {len : Fin 2 → ℕ} (h3 : ∀ e : Fin 2, 3 ≤ len e) :
    ∀ {x y : Fin 1 ⊕ Σ e : Fin 2, Fin (len e - 1)} (w : (bowtieChainLen len).Walk x y)
      (e₁ : Fin 2) (i₁ : Fin (len e₁ - 1)) (e₂ : Fin 2) (i₂ : Fin (len e₂ - 1)),
      x = Sum.inr ⟨e₁, i₁⟩ → y = Sum.inr ⟨e₂, i₂⟩ → e₁ ≠ e₂ →
      dHub len x + dHub len y ≤ w.length := by
  intro x y w
  induction w with
  | nil =>
    intro e₁ i₁ e₂ i₂ hx hy hne
    rw [hx] at hy
    obtain ⟨rfl, _⟩ := Sigma.mk.inj_iff.mp (Sum.inr.inj hy)
    exact absurd rfl hne
  | @cons a b c hadj w' ih =>
    intro e₁ i₁ e₂ i₂ ha hc hne
    subst ha; subst hc
    rcases b with u | ⟨e', j⟩
    · rw [chainGraph_adj_inr_inl] at hadj
      dsimp only at hadj
      have := h3 e₁
      have := i₁.2
      have h1 : dHub len (Sum.inr ⟨e₁, i₁⟩) = 1 := by
        dsimp only [dHub]; rcases hadj with ⟨_, h0⟩ | ⟨_, h1⟩ <;> omega
      have h2 := dHub_le_add_length h3 w'.reverse
      have h0 : dHub len (Sum.inl u) = 0 := rfl
      rw [h0, zero_add, Walk.length_reverse] at h2
      rw [Walk.length_cons]
      omega
    · rw [chainGraph_adj_inr_inr] at hadj
      dsimp only at hadj
      obtain ⟨rfl, _⟩ := hadj
      have hih := ih e₁ j e₂ i₂ rfl rfl hne
      have had := dHub_adj h3 (show (bowtieChainLen len).Adj (Sum.inr ⟨e₁, i₁⟩)
        (Sum.inr ⟨e₁, j⟩) from ⟨rfl, by assumption⟩)
      rw [Walk.length_cons]
      omega

private lemma edist_bowtie_inl_le {len : Fin 2 → ℕ} (h3 : ∀ e : Fin 2, 3 ≤ len e)
    (e : Fin 2) (i : Fin (len e - 1)) :
    (bowtieChainLen len).edist (Sum.inr ⟨e, i⟩) (Sum.inl 0) ≤ ↑(dHub len (Sum.inr ⟨e, i⟩)) := by
  have hup := (edist_le (bowtieWalkUp h3 e i.1 i.2)).trans_eq
    (congrArg Nat.cast (bowtieWalkUp_length h3 e i.1 i.2))
  have hdn := (edist_le (bowtieWalkDown h3 e (len e - 1 - i.1) i.1 (by omega) i.2)).trans_eq
    (congrArg Nat.cast (bowtieWalkDown_length h3 e (len e - 1 - i.1) i.1 (by omega) i.2))
  dsimp only [dHub]
  by_cases h : i.1 + 1 ≤ len e - 1 - i.1
  · rw [min_eq_left h]; exact hup
  · rw [min_eq_right (by omega)]; exact hdn

private lemma edist_bowtie_same_cycle_le {len : Fin 2 → ℕ} (h3 : ∀ e : Fin 2, 3 ≤ len e)
    (e : Fin 2) (i j : Fin (len e - 1)) :
    (bowtieChainLen len).edist (Sum.inr ⟨e, i⟩) (Sum.inr ⟨e, j⟩) ≤ ↑(len e / 2) := by
  by_cases hij : i.1 ≤ j.1
  · by_cases hhalf : j.1 - i.1 ≤ len e / 2
    · have hw := (edist_le (bowtieWalkSeg (len := len) e (j.1 - i.1) i.1 j.1
        (by omega) i.2 j.2)).trans_eq
        (congrArg Nat.cast (bowtieWalkSeg_length (len := len) e (j.1 - i.1) i.1 j.1
          (by omega) i.2 j.2))
      exact hw.trans (Nat.cast_le.mpr hhalf)
    · have htri := (bowtieChainLen len).edist_triangle (u := Sum.inr ⟨e, i⟩)
        (v := Sum.inl 0) (w := Sum.inr ⟨e, j⟩)
      have h1 := edist_bowtie_inl_le h3 e i
      have h2 := (bowtieChainLen len).edist_comm.trans_le (edist_bowtie_inl_le h3 e j)
      have hle : dHub len (Sum.inr ⟨e, i⟩) + dHub len (Sum.inr ⟨e, j⟩) ≤ len e / 2 := by
        dsimp only [dHub]; omega
      exact htri.trans ((add_le_add h1 h2).trans (by exact_mod_cast hle))
  · have hji : j.1 ≤ i.1 := by omega
    by_cases hhalf : i.1 - j.1 ≤ len e / 2
    · have hw : (bowtieChainLen len).edist (Sum.inr ⟨e, j⟩) (Sum.inr ⟨e, i⟩) ≤
          ↑(i.1 - j.1) := by
        simpa using (edist_le (bowtieWalkSeg (len := len) e (i.1 - j.1) j.1 i.1
          (by omega) j.2 i.2)).trans_eq
          (congrArg Nat.cast (bowtieWalkSeg_length (len := len) e (i.1 - j.1) j.1 i.1
            (by omega) j.2 i.2))
      exact (bowtieChainLen len).edist_comm.trans_le (hw.trans (Nat.cast_le.mpr hhalf))
    · have htri := (bowtieChainLen len).edist_triangle (u := Sum.inr ⟨e, i⟩)
        (v := Sum.inl 0) (w := Sum.inr ⟨e, j⟩)
      have h1 := edist_bowtie_inl_le h3 e i
      have h2 := (bowtieChainLen len).edist_comm.trans_le (edist_bowtie_inl_le h3 e j)
      have hle : dHub len (Sum.inr ⟨e, i⟩) + dHub len (Sum.inr ⟨e, j⟩) ≤ len e / 2 := by
        dsimp only [dHub]; omega
      exact htri.trans ((add_le_add h1 h2).trans (by exact_mod_cast hle))

private lemma diam_bowtieChainLen {len : Fin 2 → ℕ} (h3 : ∀ e : Fin 2, 3 ≤ len e) :
    (bowtieChainLen len).diam = len 0 / 2 + len 1 / 2 := by
  have h30 := h3 0
  have h31 := h3 1
  have hdHub_half : ∀ (e : Fin 2) (i : Fin (len e - 1)),
      dHub len (Sum.inr ⟨e, i⟩) ≤ len e / 2 := fun e i ↦ by
    dsimp only [dHub]; omega
  have hlen_le : ∀ e : Fin 2, len e / 2 ≤ len 0 / 2 + len 1 / 2 := fun e ↦ by
    fin_cases e
    · exact Nat.le_add_right _ _
    · exact Nat.le_add_left _ _
  have hlen_pair : ∀ e₁ e₂ : Fin 2, e₁ ≠ e₂ →
      len e₁ / 2 + len e₂ / 2 ≤ len 0 / 2 + len 1 / 2 := by
    intro e₁ e₂ hne
    fin_cases e₁ <;> fin_cases e₂
    · exact absurd rfl hne
    · dsimp only; exact le_rfl
    · dsimp only; rw [add_comm]; exact le_rfl
    · exact absurd rfl hne
  have hupper : ∀ x y : Fin 1 ⊕ Σ e : Fin 2, Fin (len e - 1),
      (bowtieChainLen len).edist x y ≤ ↑(len 0 / 2 + len 1 / 2) := by
    rintro (u | ⟨e₁, i₁⟩) (v | ⟨e₂, i₂⟩)
    · obtain rfl : u = v := Subsingleton.elim u v
      simp
    · obtain rfl : u = 0 := Subsingleton.elim u 0
      have h1 := (bowtieChainLen len).edist_comm.trans_le (edist_bowtie_inl_le h3 e₂ i₂)
      exact h1.trans (Nat.cast_le.mpr ((hdHub_half e₂ i₂).trans (hlen_le e₂)))
    · obtain rfl : v = 0 := Subsingleton.elim v 0
      have h1 := edist_bowtie_inl_le h3 e₁ i₁
      exact h1.trans (Nat.cast_le.mpr ((hdHub_half e₁ i₁).trans (hlen_le e₁)))
    · by_cases he : e₁ = e₂
      · subst he
        exact (edist_bowtie_same_cycle_le h3 e₁ i₁ i₂).trans (Nat.cast_le.mpr (hlen_le e₁))
      · have htri := (bowtieChainLen len).edist_triangle (u := Sum.inr ⟨e₁, i₁⟩)
          (v := Sum.inl 0) (w := Sum.inr ⟨e₂, i₂⟩)
        have h1 := edist_bowtie_inl_le h3 e₁ i₁
        have h2 := (bowtieChainLen len).edist_comm.trans_le (edist_bowtie_inl_le h3 e₂ i₂)
        have hsum := (add_le_add (hdHub_half e₁ i₁) (hdHub_half e₂ i₂)).trans (hlen_pair e₁ e₂ he)
        exact htri.trans ((add_le_add h1 h2).trans (by exact_mod_cast hsum))
  let x₀ : Fin 1 ⊕ Σ e : Fin 2, Fin (len e - 1) := Sum.inr ⟨0, ⟨len 0 / 2 - 1, by omega⟩⟩
  let x₁ : Fin 1 ⊕ Σ e : Fin 2, Fin (len e - 1) := Sum.inr ⟨1, ⟨len 1 / 2 - 1, by omega⟩⟩
  have hlower : ↑(len 0 / 2 + len 1 / 2) ≤ (bowtieChainLen len).edist x₀ x₁ := by
    refine le_iInf fun w ↦ Nat.cast_le.mpr ?_
    have hlow := dHub_diff_cycle_le_length h3 w 0 ⟨len 0 / 2 - 1, by omega⟩ 1
      ⟨len 1 / 2 - 1, by omega⟩ rfl rfl (by decide)
    have hx0 : dHub len x₀ = len 0 / 2 := by dsimp only [dHub, x₀]; omega
    have hx1 : dHub len x₁ = len 1 / 2 := by dsimp only [dHub, x₁]; omega
    omega
  have hed : (bowtieChainLen len).ediam = ↑(len 0 / 2 + len 1 / 2) :=
    le_antisymm (ediam_le_of_edist_le hupper) (hlower.trans edist_le_ediam)
  have htop : (bowtieChainLen len).ediam ≠ ⊤ := by simp [hed]
  exact Nat.cast_injective (((bowtieChainLen len).natCast_diam_eq_ediam_iff.mpr htop).trans hed)

private lemma diam_bowtieChain {l₀ l₁ : ℕ} (hl₀ : 3 ≤ l₀) (hl₁ : 3 ≤ l₁) :
    (bowtieChain l₀ l₁).diam = l₀ / 2 + l₁ / 2 :=
  diam_bowtieChainLen fun e ↦ by fin_cases e <;> assumption

private def bowtieChainSwapIso (l₀ l₁ : ℕ) : bowtieChain l₀ l₁ ≃g bowtieChain l₁ l₀ :=
  chainGraphReindexIso (Equiv.refl (Fin 1)) (Equiv.swap (0 : Fin 2) 1) (fun _ ↦ false)
    (fun e ↦ by fin_cases e <;> rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

private def bowtie34IsoM10Core : bowtieChain 3 4 ≃g m10Core := by
  let toF : (Fin 1 ⊕ Σ e : Fin 2, Fin (![3, 4] e - 1)) → Fin 6
    | Sum.inl _ => 0
    | Sum.inr ⟨0, i⟩ => ⟨i.1 + 4, by have hi : i.1 < 2 := i.2; omega⟩
    | Sum.inr ⟨1, i⟩ => ⟨i.1 + 1, by have hi : i.1 < 3 := i.2; omega⟩
  let invF : Fin 6 → (Fin 1 ⊕ Σ e : Fin 2, Fin (![3, 4] e - 1))
    | 0 => Sum.inl 0
    | 1 => Sum.inr ⟨1, ⟨0, by decide⟩⟩
    | 2 => Sum.inr ⟨1, ⟨1, by decide⟩⟩
    | 3 => Sum.inr ⟨1, ⟨2, by decide⟩⟩
    | 4 => Sum.inr ⟨0, ⟨0, by decide⟩⟩
    | 5 => Sum.inr ⟨0, ⟨1, by decide⟩⟩
  refine { toFun := toF, invFun := invF, left_inv := ?_, right_inv := ?_, map_rel_iff' := ?_ }
  · rintro (u | ⟨e, i⟩)
    · fin_cases u; rfl
    · fin_cases e <;> fin_cases i <;> rfl
  · intro x; fin_cases x <;> rfl
  · rintro (u | ⟨e₁, i₁⟩) (v | ⟨e₂, i₂⟩)
    · fin_cases u; fin_cases v; decide
    · fin_cases u; fin_cases e₂ <;> fin_cases i₂ <;> decide
    · fin_cases v; fin_cases e₁ <;> fin_cases i₁ <;> decide
    · fin_cases e₁ <;> fin_cases i₁ <;> fin_cases e₂ <;> fin_cases i₂ <;> decide

private def bowtie35IsoM11Core : bowtieChain 3 5 ≃g m11Core := by
  let toF : (Fin 1 ⊕ Σ e : Fin 2, Fin (![3, 5] e - 1)) → Fin 7
    | Sum.inl _ => 0
    | Sum.inr ⟨0, i⟩ => ⟨i.1 + 5, by have hi : i.1 < 2 := i.2; omega⟩
    | Sum.inr ⟨1, i⟩ => ⟨i.1 + 1, by have hi : i.1 < 4 := i.2; omega⟩
  let invF : Fin 7 → (Fin 1 ⊕ Σ e : Fin 2, Fin (![3, 5] e - 1))
    | 0 => Sum.inl 0
    | 1 => Sum.inr ⟨1, ⟨0, by decide⟩⟩
    | 2 => Sum.inr ⟨1, ⟨1, by decide⟩⟩
    | 3 => Sum.inr ⟨1, ⟨2, by decide⟩⟩
    | 4 => Sum.inr ⟨1, ⟨3, by decide⟩⟩
    | 5 => Sum.inr ⟨0, ⟨0, by decide⟩⟩
    | 6 => Sum.inr ⟨0, ⟨1, by decide⟩⟩
  refine { toFun := toF, invFun := invF, left_inv := ?_, right_inv := ?_, map_rel_iff' := ?_ }
  · rintro (u | ⟨e, i⟩)
    · fin_cases u; rfl
    · fin_cases e <;> fin_cases i <;> rfl
  · intro x; fin_cases x <;> rfl
  · rintro (u | ⟨e₁, i₁⟩) (v | ⟨e₂, i₂⟩)
    · fin_cases u; fin_cases v; decide
    · fin_cases u; fin_cases e₂ <;> fin_cases i₂ <;> decide
    · fin_cases v; fin_cases e₁ <;> fin_cases i₁ <;> decide
    · fin_cases e₁ <;> fin_cases i₁ <;> fin_cases e₂ <;> fin_cases i₂ <;> decide

private def m11CoreIsoBicyclicM11Zero : m11Core ≃g bicyclicM11 0 0 :=
  ((attachPendantsCongr (Iso.refl (G := m11Core)) fun w ↦ by
    fin_cases w <;> rfl).trans m11Core.attachPendantsZeroIso).symm

/-! ### 4. Main Classification Theorem (Theorem 4.15) -/

/-- Theorem 4.15 (core form): a finite bicyclic simple graph `G` of diameter `3` is group vertex
magic if and only if it is isomorphic to `m11Core`. -/
theorem thm_4_15_bicyclic_diam_three_isGroupVertexMagic_core_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hBi : G.IsBicyclic) (hdiam : G.diam = 3) :
    G.IsGroupVertexMagic ↔ Nonempty (G ≃g m11Core) := by
  classical
  refine ⟨fun hMagic ↦ ?_,
    fun ⟨iso⟩ ↦ (SimpleGraph.Iso.isGroupVertexMagic_iff iso).mpr isGroupVertexMagic_m11Core⟩
  have hNoPend : ∀ v : V, ¬ G.IsPendant v := fun v hv ↦
    not_isGroupVertexMagic_of_isBicyclic_diam_three_exists_isPendant hBi hdiam ⟨v, hv⟩ hMagic
  have hcard : 4 ≤ Fintype.card V := four_le_card_of_isBicyclic hBi
  have hmin : ∀ v : V, 2 ≤ G.degree v := two_le_degree_of_isBicyclic_not_isPendant hBi hNoPend
  have hexcess := sum_degree_sub_two_eq_two_of_isBicyclic hBi hNoPend
  have hpar := isVertexMagic_zmod_two_iff.mp (hMagic.isVertexMagic (ZMod 2))
  have hne3 : ∀ v : V, G.degree v ≠ 3 := by
    intro u hdeg3
    have hsum_er : ∑ v ∈ Finset.univ.erase u, (G.degree v - 2) = 1 := by
      have := Finset.add_sum_erase Finset.univ (fun v : V ↦ G.degree v - 2) (Finset.mem_univ u)
      omega
    have hcard_er : 3 ≤ (Finset.univ.erase u).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]; omega
    have hzero : ∃ w ∈ Finset.univ.erase u, G.degree w = 2 := by
      by_contra hno
      push Not at hno
      have hge3 : 3 ≤ ∑ v ∈ Finset.univ.erase u, (G.degree v - 2) := by
        calc 3 ≤ (Finset.univ.erase u).card := hcard_er
          _ = ∑ _v ∈ Finset.univ.erase u, 1 := by simp
          _ ≤ ∑ v ∈ Finset.univ.erase u, (G.degree v - 2) := Finset.sum_le_sum fun v hv ↦ by
              have := hmin v; have := hno v hv; omega
      omega
    obtain ⟨w, _, hw⟩ := hzero
    have := hpar u w
    rw [hdeg3, hw] at this
    omega
  obtain ⟨b₀, hb₀4, hother2⟩ : ∃ b₀ : V, G.degree b₀ = 4 ∧ ∀ v : V, v ≠ b₀ → G.degree v = 2 := by
    have hpos : ∃ b₀ : V, 0 < G.degree b₀ - 2 := by
      by_contra hno
      push Not at hno
      have hsum0 : ∑ v : V, (G.degree v - 2) = 0 :=
        Finset.sum_eq_zero fun v _ ↦ by have := hno v; omega
      omega
    obtain ⟨b₀, hb₀⟩ := hpos
    have hb₀_ge : 2 ≤ G.degree b₀ - 2 := by
      have := hmin b₀; have := hne3 b₀; omega
    have hsum_er := Finset.add_sum_erase Finset.univ (fun v : V ↦ G.degree v - 2)
      (Finset.mem_univ b₀)
    have hsum0 : ∑ v ∈ Finset.univ.erase b₀, (G.degree v - 2) = 0 := by omega
    refine ⟨b₀, by omega, fun v hv ↦ ?_⟩
    have hv0 := Finset.sum_eq_zero_iff.mp hsum0 v
      (Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩)
    have := hmin v
    omega
  obtain ⟨m, src, dst, len, hValid, hdeg, _, ⟨iso⟩⟩ :=
    exists_iso_chainGraph hBi.1 hmin ⟨b₀, by omega⟩
  have hB_uniq : ∀ b : {v : V // 3 ≤ G.degree v}, b.1 = b₀ := fun b ↦ by
    by_contra hne
    have := hother2 b.1 hne
    have := b.2
    omega
  let b₀' : {v : V // 3 ≤ G.degree v} := ⟨b₀, by omega⟩
  have hm_eq : m = 2 := by
    have hb := hdeg b₀'
    have hsrc_u : (Finset.univ.filter fun e : Fin m ↦ src e = b₀') = Finset.univ :=
      Finset.filter_eq_self.mpr fun e _ ↦ Subtype.ext (hB_uniq (src e))
    have hdst_u : (Finset.univ.filter fun e : Fin m ↦ dst e = b₀') = Finset.univ :=
      Finset.filter_eq_self.mpr fun e _ ↦ Subtype.ext (hB_uniq (dst e))
    rw [hsrc_u, hdst_u, Finset.card_univ, Fintype.card_fin, hb₀4] at hb
    omega
  subst hm_eq
  have hl₀3 : 3 ≤ len 0 :=
    hValid.2.1 0 (Subtype.ext ((hB_uniq (src 0)).trans (hB_uniq (dst 0)).symm))
  have hl₁3 : 3 ≤ len 1 :=
    hValid.2.1 1 (Subtype.ext ((hB_uniq (src 1)).trans (hB_uniq (dst 1)).symm))
  let eB : {v : V // 3 ≤ G.degree v} ≃ Fin 1 :=
    { toFun := fun _ ↦ 0
      invFun := fun _ ↦ b₀'
      left_inv := fun b ↦ Subtype.ext (hB_uniq b).symm
      right_inv := fun i ↦ Fin.ext (by omega) }
  let isoRaw : chainGraph src dst len ≃g bowtieChain (len 0) (len 1) :=
    chainGraphReindexIso eB (Equiv.refl (Fin 2)) (fun _ ↦ false)
      (fun e ↦ by fin_cases e <;> rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hordered : ∃ l₀ l₁ : ℕ, 3 ≤ l₀ ∧ l₀ ≤ l₁ ∧ Nonempty (G ≃g bowtieChain l₀ l₁) := by
    by_cases hle : len 0 ≤ len 1
    · exact ⟨len 0, len 1, hl₀3, hle, ⟨iso.trans isoRaw⟩⟩
    · exact ⟨len 1, len 0, hl₁3, by omega, ⟨(iso.trans isoRaw).trans (bowtieChainSwapIso _ _)⟩⟩
  obtain ⟨l₀, l₁, hl₀, hl₀₁, ⟨isoBow⟩⟩ := hordered
  have hdiam_bow : l₀ / 2 + l₁ / 2 = 3 := by
    rw [← diam_bowtieChain hl₀ (hl₀.trans hl₀₁), iso_diam_eq isoBow, hdiam]
  have hcases : (l₀ = 3 ∧ l₁ = 4) ∨ (l₀ = 3 ∧ l₁ = 5) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exfalso
    exact not_isGroupVertexMagic_m10Core
      ((SimpleGraph.Iso.isGroupVertexMagic_iff (isoBow.trans bowtie34IsoM10Core)).mp hMagic)
  · exact ⟨isoBow.trans bowtie35IsoM11Core⟩

/-- Theorem 4.15 of `arXiv:2303.04588v2`: a finite bicyclic simple graph `G` of diameter `3` is
group vertex magic if and only if `G` is isomorphic to `bicyclicM11 0 0`. -/
theorem thm_4_15_bicyclic_diam_three_isGroupVertexMagic_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hBi : G.IsBicyclic) (hdiam : G.diam = 3) :
    G.IsGroupVertexMagic ↔ Nonempty (G ≃g bicyclicM11 0 0) :=
  (thm_4_15_bicyclic_diam_three_isGroupVertexMagic_core_iff hBi hdiam).trans
    ⟨fun ⟨iso⟩ ↦ ⟨iso.trans m11CoreIsoBicyclicM11Zero⟩,
      fun ⟨iso⟩ ↦ ⟨iso.trans m11CoreIsoBicyclicM11Zero.symm⟩⟩

end Papers.arxiv_2303_04588
