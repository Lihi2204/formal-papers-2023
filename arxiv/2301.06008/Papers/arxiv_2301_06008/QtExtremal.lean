module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xiaocong He, Yongtao Li, Lihua Feng, "Spectral extremal graphs without intersecting triangles as a
minor", arXiv:2301.06008, https://arxiv.org/abs/2301.06008 (published in The Electronic Journal of
Combinatorics, 2024, https://doi.org/10.37236/11808). Original paper copyright (c) 2023-2024 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2301_06008.Defs

import Mathlib.Combinatorics.SimpleGraph.Density
import Papers.arxiv_2301_06008.Preliminaries
import Papers.arxiv_2301_06008.QtClaims
import Papers.arxiv_2301_06008.QtStructure

/-!
# Spectral Extremal Graphs Without Intersecting Quadrilaterals as a Minor (`arXiv:2301.06008`)

This module formalizes Theorem 1.5 and Section 7's $Q_t$-free subgraph spectral
extremal problem of Xiaocong He, Yongtao Li, and Lihua Feng, *Spectral extremal
graphs without intersecting triangles as a minor* (`arXiv:2301.06008`, EJC 2024), together with
non-vacuity and small-order threshold-sharpness witnesses, under standard Lean axioms.

## Main declarations

All declarations live in `namespace Papers.arxiv_2301_06008`:

* `nonempty_iso_joinMatchingGraph_of_max_intersectingC4MinorFree`
* `adjSpectralRadius_le_joinMatchingGraph_of_not_isMinor_intersectingC4Graph`
* `IntersectingC4SubgraphSpectralProblem`,
  `intersectingC4SubgraphSpectralProblem_def`,
  `intersectingC4SubgraphSpectralProblem_iff`
* `not_intersectingC4Graph_isContained_joinMatchingGraph`
* `exists_intersectingC4MinorFree_eq_and_lt_joinMatchingGraph`
* `exists_not_isMinor_intersectingC4Graph_two_lt_adjSpectralRadius_six`

## Source correspondence

* Section 1, Theorem 1.5 & Section 6:
  `nonempty_iso_joinMatchingGraph_of_max_intersectingC4MinorFree`,
  `adjSpectralRadius_le_joinMatchingGraph_of_not_isMinor_intersectingC4Graph`.
* Section 7, Problem 7.1:
  `IntersectingC4SubgraphSpectralProblem` (`_def`, `_iff`),
  `not_intersectingC4Graph_isContained_joinMatchingGraph`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_06008

open SimpleGraph
open scoped Finset Matrix

universe u

/-! ### 1. Neighborhood and Matching-Homomorphism Helpers -/

section Helpers

private lemma card_common_neighbors_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A : Finset V} {t : ℕ} (hA : #A = t)
    {c : ℝ} (hdeg : ∀ v ∈ A, (1 - c) * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ)) :
    let B := Finset.univ.filter fun u ↦ ∀ v ∈ A, G.Adj v u
    Disjoint A B ∧ (1 - (t : ℝ) * c) * (Fintype.card V : ℝ) ≤ (#B : ℝ) ∧
      (#(Finset.univ \ (A ∪ B)) : ℝ) ≤ (t : ℝ) * c * (Fintype.card V : ℝ) := by
  intro B
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun a haA haB ↦
    G.loopless.irrefl a ((Finset.mem_filter.mp haB).2 a haA)
  let nonB : Finset V := Finset.univ \ B
  have hcov_nonB : nonB ⊆ A.biUnion fun v ↦ Finset.univ \ G.neighborFinset v := fun u hu ↦ by
    have hnot : ¬ ∀ v ∈ A, G.Adj v u := fun hall ↦
      (Finset.mem_sdiff.mp hu).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hall⟩)
    push Not at hnot; obtain ⟨v, hvA, hnadj⟩ := hnot
    exact Finset.mem_biUnion.mpr ⟨v, hvA,
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun hm ↦ hnadj ((G.mem_neighborFinset v u).mp hm)⟩⟩
  have hnonB_le : (#nonB : ℝ) ≤ (t : ℝ) * c * (Fintype.card V : ℝ) := by
    have hcard_R : (#nonB : ℝ) ≤ ∑ v ∈ A, (#(Finset.univ \ G.neighborFinset v) : ℝ) := by
      exact_mod_cast (Finset.card_le_card hcov_nonB).trans Finset.card_biUnion_le
    refine hcard_R.trans ((Finset.sum_le_sum (g := fun _ ↦ c * (Fintype.card V : ℝ)) fun v hv ↦
      ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul, hA, mul_assoc]))
    have h1 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset V) (G.neighborFinset v)
    rw [Finset.univ_inter, card_neighborFinset_eq_degree, Finset.card_univ] at h1
    have h1R : (#(Finset.univ \ G.neighborFinset v) : ℝ) + (G.degree v : ℝ) =
        (Fintype.card V : ℝ) := by exact_mod_cast h1
    linarith [hdeg v hv]
  have h1 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset V) B
  rw [Finset.univ_inter, Finset.card_univ] at h1
  have hB_add : (#nonB : ℝ) + (#B : ℝ) = (Fintype.card V : ℝ) := by exact_mod_cast h1
  have hR_le_nonB : (#(Finset.univ \ (A ∪ B)) : ℝ) ≤ (#nonB : ℝ) := by
    exact_mod_cast Finset.card_le_card fun u hu ↦ Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hu).1,
      fun huB ↦ (Finset.mem_sdiff.mp hu).2 (Finset.mem_union_right A huB)⟩
  exact ⟨hdisj, by linarith, hR_le_nonB.trans hnonB_le⟩


private lemma exists_hom_joinMatchingGraph_of_degree_le_one {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} {t : ℕ} {A : Finset V} (hA : #A = t)
    (hdeg_compl : ∀ u : ((Finset.univ \ A : Finset V) : Set V),
      ∀ [Fintype ((Finset.univ \ A : Finset V) : Set V)]
        [DecidableRel (G.induce ((Finset.univ \ A : Finset V) : Set V)).Adj],
        (G.induce ((Finset.univ \ A : Finset V) : Set V)).degree u ≤ 1) :
    ∃ e : V ≃ Fin t ⊕ Fin (Fintype.card V - t),
      ∀ u v : V, G.Adj u v → (joinMatchingGraph t (Fintype.card V - t)).Adj (e u) (e v) := by
  classical
  let Ac : Finset V := Finset.univ \ A
  have hcard_Ac : Fintype.card (Ac : Set V) = Fintype.card V - t :=
    (Fintype.card_coe Ac).trans
      (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, hA])
  let eA : (A : Set V) ≃ Fin t :=
    Fintype.equivFinOfCardEq ((Fintype.card_coe A).trans hA)
  obtain ⟨eM, heM⟩ := exists_equiv_hom_maxMatchingGraph_of_degree_le_one
    (G.induce (Ac : Set V)) hcard_Ac fun u ↦ hdeg_compl u
  let splitEquiv : V ≃ (A : Set V) ⊕ (Ac : Set V) :=
    { toFun := fun v ↦ if hv : v ∈ A then .inl ⟨v, hv⟩
        else .inr ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩
      invFun := Sum.elim Subtype.val Subtype.val
      left_inv := fun v ↦ by by_cases hv : v ∈ A <;> simp [hv]
      right_inv := by
        rintro (⟨v, hv⟩ | ⟨v, hv⟩)
        · have hv' : v ∈ A := hv; simp [hv']
        · simp [(Finset.mem_sdiff.mp hv).2] }
  let e : V ≃ Fin t ⊕ Fin (Fintype.card V - t) := splitEquiv.trans (Equiv.sumCongr eA eM)
  refine ⟨e, fun u v huv ↦ ?_⟩
  by_cases hu : u ∈ A <;> by_cases hv : v ∈ A
  · simp only [e, splitEquiv, hu, hv, ↓reduceDIte, Equiv.trans_apply, Equiv.coe_fn_mk,
      Equiv.sumCongr_apply, Sum.map_inl, joinMatchingGraph_adj_inl]
    exact fun heq ↦ huv.ne (Subtype.ext_iff.mp (eA.injective heq))
  · simp [e, splitEquiv, hu, hv]
  · simp [e, splitEquiv, hu, hv]
  · simp only [e, splitEquiv, hu, hv, ↓reduceDIte, Equiv.trans_apply, Equiv.coe_fn_mk,
      Equiv.sumCongr_apply, Sum.map_inr, joinMatchingGraph_adj_inr]
    exact heM ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩⟩
      ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩ huv

end Helpers

/-! ### 2. Spectral-Extremal Characterization and Main Theorem 1.5 -/

section MainTheorem

/-- For `1 ≤ t`, there exists `N` such that on any finite vertex type `V` with
`N ≤ Fintype.card V`, every $Q_t$-minor-free graph `G` maximizing `adjSpectralRadius` among all
$Q_t$-minor-free graphs on `V` is isomorphic to `joinMatchingGraph t (Fintype.card V - t)`. -/
theorem nonempty_iso_joinMatchingGraph_of_max_intersectingC4MinorFree {t : ℕ} (ht : 1 ≤ t) :
    ∃ N : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N ≤ Fintype.card V → ¬ IsMinor (intersectingC4Graph t) G →
      (∀ (G' : SimpleGraph V) [DecidableRel G'.Adj],
        ¬ IsMinor (intersectingC4Graph t) G' → G'.adjSpectralRadius ≤ G.adjSpectralRadius) →
      Nonempty (G ≃g joinMatchingGraph t (Fintype.card V - t)) := by
  obtain ⟨C₄', hC₄'_pos, hclaim3_all⟩ :=
    intersectingC4MinorFree_claim3_exists_high_degree_set.{u} ht
  let C₁ : ℝ := 2 * (2 : ℝ) ^ (3 * t + 1)
  let denom : ℝ := max (2 * (C₄' + 1))
    (max (8 * (C₁ + (t : ℝ) + 1) * C₄' * (C₁ + 3)) (6 * (t : ℝ) * C₄'))
  have hdenom_pos : 0 < denom := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let ε : ℝ := 1 / denom
  have hε0 : 0 < ε := by positivity
  have hε_c3 : (C₄' + 1) * ε < 1 := by
    dsimp [ε]; rw [mul_one_div, div_lt_one hdenom_pos]
    linarith [le_max_left (2 * (C₄' + 1))
      (max (8 * (C₁ + (t : ℝ) + 1) * C₄' * (C₁ + 3)) (6 * (t : ℝ) * C₄'))]
  obtain ⟨N₃, hN₃⟩ := hclaim3_all hε0 hε_c3
  let K5 : ℝ := 4 * ((t : ℝ) + 1) ^ 2 * (C₁ + 3) ^ 2 + (t : ℝ)
  refine ⟨max N₃ (max (6 * t + 2) ⌈K5⌉₊), fun {V} _ G _ hN hfree hmax ↦ ?_⟩
  classical
  let n : ℕ := Fintype.card V
  have hn_N₃ : N₃ ≤ n := (le_max_left _ _).trans hN
  have hn_6t : 6 * t + 2 ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hn_K5 : K5 ≤ (n : ℝ) := (Nat.le_ceil K5).trans
    (by exact_mod_cast ((le_max_right _ _).trans ((le_max_right _ _).trans hN)))
  have _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hconn := connected_of_max_adjSpectralRadius_of_not_isMinor
    (two_le_degree_intersectingC4Graph ht) hfree hmax
  obtain ⟨x, hx_pos, hx_le, hx_max, heig⟩ := exists_pos_max_one_eigenvector_adjSpectralRadius hconn
  obtain ⟨A, hA_card, _, hA_prop⟩ := hN₃ G hn_N₃ hfree hmax x hx_pos hx_le hx_max heig
  let δ₀ : ℝ := C₄' * ε
  have hδ₀_pos : 0 < δ₀ := mul_pos hC₄'_pos hε0
  have hdegA : ∀ v ∈ A, (1 - δ₀) * (n : ℝ) ≤ (G.degree v : ℝ) := fun v hv ↦ (hA_prop v hv).2
  have h3t_δ₀ : 3 * (t : ℝ) * δ₀ ≤ 1 / 2 := by
    have hle : 6 * (t : ℝ) * C₄' ≤ denom := (le_max_right _ _).trans (le_max_right _ _)
    dsimp [δ₀, ε]; rw [show 3 * (t : ℝ) * (C₄' * (1 / denom)) = (3 * (t : ℝ) * C₄') / denom by ring,
      div_le_div_iff₀ hdenom_pos two_pos]; linarith
  have h_ge_claim4 : ((3 * t + 1 : ℕ) : ℝ) ≤ (1 - 3 * (t : ℝ) * δ₀) * (n : ℝ) := by
    have hcast : (2 : ℝ) * ((3 * t + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (by omega : 2 * (3 * t + 1) ≤ n)
    exact (by linarith : ((3 * t + 1 : ℕ) : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n))
  have hclique := intersectingC4MinorFree_claim4_isClique ht hfree hmax hA_card hdegA h_ge_claim4
  have hle_mid : 8 * (C₁ + (t : ℝ) + 1) * C₄' * (C₁ + 3) ≤ denom :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hδ_claim5 : (C₁ + (t : ℝ) + 1) * δ₀ * (C₁ + 3) ≤ 1 / 4 := by
    dsimp [δ₀, ε]
    rw [show (C₁ + (t : ℝ) + 1) * (C₄' * (1 / denom)) * (C₁ + 3) =
        ((C₁ + (t : ℝ) + 1) * C₄' * (C₁ + 3)) / denom by ring,
      div_le_div_iff₀ hdenom_pos (by norm_num)]; linarith
  have hN_claim5 : 4 * ((t : ℝ) + 1) ^ 2 * (C₁ + 3) ^ 2 ≤ (t : ℝ) * ((n : ℝ) - (t : ℝ)) ∧
      2 * (t : ℝ) ≤ (n : ℝ) ∧ ((2 * t + 1 : ℕ) : ℝ) ≤ (1 - (t : ℝ) * δ₀) * (n : ℝ) := by
    refine ⟨?_, by exact_mod_cast (by omega : 2 * t ≤ n), ?_⟩
    · have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
      have hsub : 4 * ((t : ℝ) + 1) ^ 2 * (C₁ + 3) ^ 2 ≤ (n : ℝ) - (t : ℝ) := by
        dsimp [K5] at hn_K5; linarith
      have hpos_lhs : 0 ≤ 4 * ((t : ℝ) + 1) ^ 2 * (C₁ + 3) ^ 2 := by dsimp [C₁]; positivity
      exact hsub.trans (le_mul_of_one_le_left (hpos_lhs.trans hsub) ht1)
    · exact (by exact_mod_cast (by omega : 2 * t + 1 ≤ 3 * t + 1) :
          ((2 * t + 1 : ℕ) : ℝ) ≤ ((3 * t + 1 : ℕ) : ℝ)).trans
        (h_ge_claim4.trans (mul_le_mul_of_nonneg_right
          (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) t) hδ₀_pos.le]) (Nat.cast_nonneg n)))
  have hx_notA := intersectingC4MinorFree_claim5_eigenvector_le ht hfree hmax hx_pos hx_le heig
    hA_card hdegA hδ_claim5 hN_claim5
  let B : Finset V := Finset.univ.filter fun u ↦ ∀ a ∈ A, G.Adj a u
  obtain ⟨hdisj_AB, hB_lo, _⟩ := card_common_neighbors_ge G hA_card hdegA
  have hB_ge : 2 * t + 1 ≤ #B := by exact_mod_cast hN_claim5.2.2.trans hB_lo
  have hα_claim7 : δ₀ + (C₁ + 2) / (C₁ + 3) < 1 := by
    have hC₁_pos : 0 < C₁ := by dsimp [C₁]; positivity
    have hδ_lt : δ₀ < 1 / (C₁ + 3) := by
      dsimp [δ₀, ε]; rw [mul_one_div, div_lt_div_iff₀ hdenom_pos (by positivity)]
      linarith [lt_mul_of_one_lt_left (mul_pos hC₄'_pos (by positivity : 0 < C₁ + 3))
        (by linarith [Nat.cast_nonneg (α := ℝ) t] : 1 < 8 * (C₁ + (t : ℝ) + 1))]
    linarith [show 1 / (C₁ + 3) + (C₁ + 2) / (C₁ + 3) = 1 by
      rw [← add_div, div_eq_one_iff_eq (by positivity)]; ring]
  obtain ⟨hR_empty, _⟩ := intersectingC4MinorFree_claim7_sdiff_eq_empty_and_degree_eq ht hfree
    hmax hx_pos heig hA_card hclique (fun v hv ↦ (hA_prop v hv).1) hx_notA hB_ge hα_claim7
  have hAc_sub_B : ∀ u ∈ Finset.univ \ A, u ∈ B := fun u hu ↦ by
    by_contra huB
    exact Finset.notMem_empty u (hR_empty ▸ Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ u, fun hm ↦ (Finset.mem_union.mp hm).elim (Finset.mem_sdiff.mp hu).2 huB⟩)
  have hdeg_Ac : ∀ u : ((Finset.univ \ A : Finset V) : Set V),
      ∀ [Fintype ((Finset.univ \ A : Finset V) : Set V)]
        [DecidableRel (G.induce ((Finset.univ \ A : Finset V) : Set V)).Adj],
        (G.induce ((Finset.univ \ A : Finset V) : Set V)).degree u ≤ 1 := by
    intro u _ _; rw [← card_neighborFinset_eq_degree]
    refine Finset.card_le_one.mpr fun w₁ hw₁ w₂ hw₂ ↦ Subtype.ext ?_
    rw [mem_neighborFinset] at hw₁ hw₂
    exact eq_of_adj_of_adj_mem_of_not_isMinor_intersectingC4Graph ht hdisj_AB hA_card
      (fun a ha b hb ↦ (Finset.mem_filter.mp hb).2 a ha) hB_ge hfree
      (hAc_sub_B w₁.1 w₁.2) (hAc_sub_B u.1 u.2) (hAc_sub_B w₂.1 w₂.2) hw₁.symm hw₂
  obtain ⟨e, he_hom⟩ := exists_hom_joinMatchingGraph_of_degree_le_one hA_card hdeg_Ac
  let H : SimpleGraph V := (joinMatchingGraph t (n - t)).comap e
  let φ : H ≃g joinMatchingGraph t (n - t) := Iso.comap e (joinMatchingGraph t (n - t))
  have hH_free : ¬ IsMinor (intersectingC4Graph t) H :=
    φ.isMinor_congr_right.not.mpr (not_isMinor_intersectingC4Graph_joinMatchingGraph ht)
  have hGH_eq : G = H := by
    by_contra hne
    linarith [hconn.adjSpectralRadius_lt_of_lt_left (lt_of_le_of_ne (fun u v h ↦ he_hom u v h) hne),
      hmax H hH_free]
  exact ⟨hGH_eq ▸ φ⟩

/-- For every integer `1 ≤ t`, there exists `N` such that for every finite vertex type `V` with
`N ≤ Fintype.card V` and every $Q_t$-minor-free graph `G : SimpleGraph V`,
`G.adjSpectralRadius ≤ (joinMatchingGraph t (Fintype.card V - t)).adjSpectralRadius`, with equality
if and only if `G` is isomorphic to `joinMatchingGraph t (Fintype.card V - t)`. -/
theorem adjSpectralRadius_le_joinMatchingGraph_of_not_isMinor_intersectingC4Graph {t : ℕ}
    (ht : 1 ≤ t) :
    ∃ N : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N ≤ Fintype.card V → ¬ IsMinor (intersectingC4Graph t) G →
      G.adjSpectralRadius ≤ (joinMatchingGraph t (Fintype.card V - t)).adjSpectralRadius ∧
        (G.adjSpectralRadius = (joinMatchingGraph t (Fintype.card V - t)).adjSpectralRadius ↔
          Nonempty (G ≃g joinMatchingGraph t (Fintype.card V - t))) := by
  obtain ⟨N₀, hN₀⟩ := nonempty_iso_joinMatchingGraph_of_max_intersectingC4MinorFree.{u} ht
  refine ⟨max N₀ t, fun {V} _ G _ hN hfree ↦ ?_⟩
  classical
  have hn_N₀ : N₀ ≤ Fintype.card V := (le_max_left _ _).trans hN
  have hn_t : t ≤ Fintype.card V := (le_max_right _ _).trans hN
  let J := joinMatchingGraph t (Fintype.card V - t)
  have hcard : Fintype.card V = Fintype.card (Fin t ⊕ Fin (Fintype.card V - t)) := by
    rw [card_joinMatchingGraph_verts]; omega
  let φ_J : J.comap (Fintype.equivOfCardEq hcard) ≃g J :=
    Iso.comap (Fintype.equivOfCardEq hcard) J
  have hJV_free := φ_J.isMinor_congr_right.not.mpr
    (not_isMinor_intersectingC4Graph_joinMatchingGraph ht)
  obtain ⟨G_max, hG_max_mem, hG_max_ge⟩ := Finset.exists_max_image
    (Finset.univ.filter fun H : SimpleGraph V ↦ ¬ IsMinor (intersectingC4Graph t) H)
    (fun H ↦ H.adjSpectralRadius) ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJV_free⟩⟩
  have hG_max_opt : ∀ (G' : SimpleGraph V) [DecidableRel G'.Adj],
      ¬ IsMinor (intersectingC4Graph t) G' → G'.adjSpectralRadius ≤ G_max.adjSpectralRadius := by
    intro G' dG' hfree'; rw [adjSpectralRadius_congr dG' (Classical.decRel G'.Adj)]
    exact hG_max_ge G' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfree'⟩)
  obtain ⟨iso_max⟩ := hN₀ G_max hn_N₀ (Finset.mem_filter.mp hG_max_mem).2 hG_max_opt
  have hρ_max : G_max.adjSpectralRadius = J.adjSpectralRadius := iso_max.adjSpectralRadius_eq
  refine ⟨(hG_max_opt G hfree).trans_eq hρ_max,
    ⟨fun heq ↦ hN₀ G hn_N₀ hfree fun G' _ hfree' ↦
      (hG_max_opt G' hfree').trans_eq (hρ_max.trans heq.symm),
     fun ⟨iso⟩ ↦ iso.adjSpectralRadius_eq⟩⟩

end MainTheorem

/-! ### 3. Section 7 Open Problem, Non-Vacuity, and Small-$n$ Sharpness -/

section ProblemAndWitnesses

/-- Open problem on $Q_t$-subgraph-free spectral extremal graphs (Xiaocong He, Yongtao Li, and
Lihua Feng, *Electron. J. Combin.* 31(3), 2024, `arXiv:2301.06008`): for every `1 ≤ t`, on all
sufficiently large finite vertex sets `V`, every graph `G : SimpleGraph V` containing no subgraph
copy of `intersectingC4Graph t` (`¬ (intersectingC4Graph t ⊑ G)`) satisfies
`G.adjSpectralRadius ≤ (joinMatchingGraph t (Fintype.card V - t)).adjSpectralRadius`, with equality
if and only if `G` is isomorphic to `joinMatchingGraph t (Fintype.card V - t)`. -/
def IntersectingC4SubgraphSpectralProblem : Prop :=
  ∀ ⦃t : ℕ⦄, 1 ≤ t → ∃ N : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    N ≤ Fintype.card V → ¬ (intersectingC4Graph t ⊑ G) →
    G.adjSpectralRadius ≤ (joinMatchingGraph t (Fintype.card V - t)).adjSpectralRadius ∧
      (G.adjSpectralRadius = (joinMatchingGraph t (Fintype.card V - t)).adjSpectralRadius ↔
        Nonempty (G ≃g joinMatchingGraph t (Fintype.card V - t)))

/-- Definitional unfolding of `Papers.arxiv_2301_06008.IntersectingC4SubgraphSpectralProblem`. -/
theorem intersectingC4SubgraphSpectralProblem_def :
    IntersectingC4SubgraphSpectralProblem.{u} =
      ∀ ⦃t : ℕ⦄, 1 ≤ t → ∃ N : ℕ,
        ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
          N ≤ Fintype.card V → ¬ (intersectingC4Graph t ⊑ G) →
          G.adjSpectralRadius ≤ (joinMatchingGraph t (Fintype.card V - t)).adjSpectralRadius ∧
            (G.adjSpectralRadius = (joinMatchingGraph t (Fintype.card V - t)).adjSpectralRadius ↔
              Nonempty (G ≃g joinMatchingGraph t (Fintype.card V - t))) := rfl

@[simp, grind =]
theorem intersectingC4SubgraphSpectralProblem_iff :
    IntersectingC4SubgraphSpectralProblem.{u} ↔
      ∀ ⦃t : ℕ⦄, 1 ≤ t → ∃ N : ℕ,
        ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
          N ≤ Fintype.card V → ¬ (intersectingC4Graph t ⊑ G) →
          G.adjSpectralRadius ≤ (joinMatchingGraph t (Fintype.card V - t)).adjSpectralRadius ∧
            (G.adjSpectralRadius = (joinMatchingGraph t (Fintype.card V - t)).adjSpectralRadius ↔
              Nonempty (G ≃g joinMatchingGraph t (Fintype.card V - t))) := Iff.rfl

/-- For `1 ≤ t`, the candidate extremal graph `joinMatchingGraph t m` ($K_t \vee M_m$) contains no
subgraph copy of `intersectingC4Graph t` ($Q_t$). -/
theorem not_intersectingC4Graph_isContained_joinMatchingGraph {t m : ℕ} (ht : 1 ≤ t) :
    ¬ (intersectingC4Graph t ⊑ joinMatchingGraph t m) := fun hsub ↦
  not_isMinor_intersectingC4Graph_joinMatchingGraph ht hsub.isMinor

/-- Intended-domain witness exercising both the equality case (`joinMatchingGraph t m`) and the
connected strict-inequality case (`splitExtremalGraph t m`) of
`adjSpectralRadius_le_joinMatchingGraph_of_not_isMinor_intersectingC4Graph` above the extremal
threshold `N`. -/
theorem exists_intersectingC4MinorFree_eq_and_lt_joinMatchingGraph {t : ℕ} (ht : 1 ≤ t) :
    ∃ m : ℕ, 2 ≤ m ∧ ¬ IsMinor (intersectingC4Graph t) (joinMatchingGraph t m) ∧
      ¬ IsMinor (intersectingC4Graph t) (splitExtremalGraph t m) ∧
      (splitExtremalGraph t m).Connected ∧
      (splitExtremalGraph t m).adjSpectralRadius < (joinMatchingGraph t m).adjSpectralRadius ∧
      ¬ Nonempty (splitExtremalGraph t m ≃g joinMatchingGraph t m) := by
  obtain ⟨N, hN⟩ := adjSpectralRadius_le_joinMatchingGraph_of_not_isMinor_intersectingC4Graph.{0} ht
  let m : ℕ := max N (t + 2) - t
  have hcard := card_joinMatchingGraph_verts t m
  have hsub : Fintype.card (Fin t ⊕ Fin m) - t = m := by omega
  have htm : N ≤ Fintype.card (Fin t ⊕ Fin m) := by omega
  have hle : splitExtremalGraph t m < joinMatchingGraph t m := lt_of_le_of_ne
    (by rintro (a | b) (a' | b') hadj
        · exact joinMatchingGraph_adj_inl.mpr (splitExtremalGraph_adj_inl.mp hadj)
        · exact joinMatchingGraph_adj_inl_inr a b'
        · exact joinMatchingGraph_adj_inr_inl b a'
        · exact False.elim (splitExtremalGraph_adj_inr.mp hadj))
    fun heq ↦ splitExtremalGraph_adj_inr.mp (heq ▸ (joinMatchingGraph_adj_inr.mpr
      (maxMatchingGraph_adj.mpr (Or.inl ⟨rfl, rfl⟩))) :
        (splitExtremalGraph t m).Adj (.inr ⟨0, by omega⟩) (.inr ⟨1, by omega⟩))
  have hsplit_free : ¬ IsMinor (intersectingC4Graph t) (splitExtremalGraph t m) := fun hm_min ↦
    not_isMinor_intersectingC4Graph_joinMatchingGraph ht (hm_min.trans (IsMinor.of_le hle.le))
  have hlt_rad := (connected_splitExtremalGraph ht).adjSpectralRadius_lt_of_lt_left hle
  obtain ⟨_, hiff⟩ := hN (splitExtremalGraph t m) htm hsplit_free
  refine ⟨m, by omega, not_isMinor_intersectingC4Graph_joinMatchingGraph ht, hsplit_free,
    connected_splitExtremalGraph ht, hlt_rad, fun hiso ↦ ?_⟩
  have heq := hiff.mpr (hsub.symm ▸ hiso)
  rw [hsub] at heq; exact hlt_rad.ne heq

/-- The complete graph `completeGraph (Fin 6)` is $Q_2$-minor-free (since `intersectingC4Graph 2`
has `7 > 6` vertices) and satisfies
`(joinMatchingGraph 2 4).adjSpectralRadius < (completeGraph (Fin 6)).adjSpectralRadius`, showing
that the large-cardinality threshold in
`adjSpectralRadius_le_joinMatchingGraph_of_not_isMinor_intersectingC4Graph` cannot be dropped. -/
theorem exists_not_isMinor_intersectingC4Graph_two_lt_adjSpectralRadius_six :
    ¬ IsMinor (intersectingC4Graph 2) (completeGraph (Fin 6)) ∧
      (joinMatchingGraph 2 4).adjSpectralRadius < (completeGraph (Fin 6)).adjSpectralRadius := by
  refine ⟨fun ⟨B, hB⟩ ↦ ?_, ?_⟩
  · classical
    let S : (Fin 1 ⊕ (Fin 2 × Fin 3)) → Finset (Fin 6) := fun w ↦ Finset.univ.filter (· ∈ B w)
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 1 ⊕ (Fin 2 × Fin 3))) S :=
      fun _ _ _ _ huv ↦ Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
        Set.disjoint_left.mp (hB.disjoint huv) (Finset.mem_filter.mp hx₁).2
          (Finset.mem_filter.mp hx₂).2
    have hsum_ge : 7 ≤ ∑ w : Fin 1 ⊕ (Fin 2 × Fin 3), #(S w) :=
      (by rw [Finset.sum_const, Finset.card_univ, card_intersectingC4Graph_verts]; rfl :
          7 = ∑ _w : Fin 1 ⊕ (Fin 2 × Fin 3), 1).trans_le (Finset.sum_le_sum fun w _ ↦
        let ⟨x, hx⟩ := hB.nonempty w
        Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩)
    have hsum_le : ∑ w : Fin 1 ⊕ (Fin 2 × Fin 3), #(S w) ≤ 6 :=
      (Finset.card_biUnion hdisj).symm.trans_le
        ((Finset.card_le_univ _).trans_eq (Fintype.card_fin 6))
    omega
  · let eqv6 : Fin 2 ⊕ Fin 4 ≃ Fin 6 := finSumFinEquiv (m := 2) (n := 4)
    let H6 : SimpleGraph (Fin 6) := (joinMatchingGraph 2 4).comap eqv6.symm
    let iso6 : H6 ≃g joinMatchingGraph 2 4 := Iso.comap eqv6.symm (joinMatchingGraph 2 4)
    have hlt_top : H6 < completeGraph (Fin 6) := lt_of_le_of_ne le_top fun heq ↦ by
      have hadj_top : (completeGraph (Fin 6)).Adj (eqv6 (.inr 0)) (eqv6 (.inr 2)) :=
        (top_adj _ _).mpr (eqv6.injective.ne (show (Sum.inr 0 : Fin 2 ⊕ Fin 4) ≠ .inr 2 by decide))
      rw [← heq] at hadj_top
      have hadj_jm : (joinMatchingGraph 2 4).Adj (eqv6.symm (eqv6 (.inr 0)))
          (eqv6.symm (eqv6 (.inr 2))) := hadj_top
      rw [eqv6.symm_apply_apply, eqv6.symm_apply_apply, joinMatchingGraph_adj_inr,
        maxMatchingGraph_adj] at hadj_jm
      omega
    rw [← iso6.adjSpectralRadius_eq]
    exact (iso6.symm.connected_iff.mp
      (connected_joinMatchingGraph (by decide))).adjSpectralRadius_lt_of_lt_left hlt_top

end ProblemAndWitnesses


end Papers.arxiv_2301_06008
