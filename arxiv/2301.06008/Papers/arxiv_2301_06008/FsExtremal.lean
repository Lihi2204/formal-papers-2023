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
import Papers.arxiv_2301_06008.FsClaims
import Papers.arxiv_2301_06008.Preliminaries

/-!
# Spectral Extremal Graphs without an Intersecting-Triangle Minor $F_s$ (`arXiv:2301.06008`)

This module formalizes Theorem 1.4 of Xiaocong He, Yongtao Li, and Lihua Feng,
*Spectral extremal graphs without intersecting triangles as a minor* (`arXiv:2301.06008`, EJC 2024),
together with non-vacuity and small-order threshold-sharpness witnesses, under standard Lean axioms.

## Main declarations

All declarations live in `namespace Papers.arxiv_2301_06008`:

* `nonempty_iso_splitExtremalGraph_of_max_friendshipMinorFree`
* `adjSpectralRadius_le_splitExtremalGraph_of_not_isMinor_friendshipGraph`
* `splitExtremalGraph_and_completeBipartite_friendshipMinorFree_witness`
* `completeGraph_four_not_isMinor_friendshipGraph_two_and_lt`
* `exists_not_isMinor_friendshipGraph_two_lt_adjSpectralRadius_four`

## Source correspondence

* Section 1, Theorem 1.4:
  `nonempty_iso_splitExtremalGraph_of_max_friendshipMinorFree`,
  `adjSpectralRadius_le_splitExtremalGraph_of_not_isMinor_friendshipGraph`,
  `splitExtremalGraph_and_completeBipartite_friendshipMinorFree_witness`,
  `completeGraph_four_not_isMinor_friendshipGraph_two_and_lt`,
  `exists_not_isMinor_friendshipGraph_two_lt_adjSpectralRadius_four`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_06008

open SimpleGraph
open scoped Finset Matrix

universe u

/-! ### 1. Split-Model and Constant Helpers -/

section Helpers

private def fsMaderConst (s : ℕ) : ℝ := 2 * (2 : ℝ) ^ (2 * s + 1)

private lemma fsMaderConst_eq (s : ℕ) : fsMaderConst s = 2 * (2 : ℝ) ^ (2 * s + 1) := rfl

private lemma eight_le_fsMaderConst {s : ℕ} (hs : 1 ≤ s) : 8 ≤ fsMaderConst s := by
  have h : (4 : ℝ) ≤ (2 : ℝ) ^ (2 * s + 1) :=
    (by norm_num : (4 : ℝ) = (2 : ℝ) ^ 2).trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
  rw [fsMaderConst_eq]; linarith

private lemma mem_filter_univ_of_forall {V : Type*} [Fintype V] {p : V → Prop}
    {dp : DecidablePred p} {x : V} (hx : p x) : x ∈ @Finset.filter V p dp Finset.univ :=
  (@Finset.mem_filter V p dp Finset.univ x).mpr ⟨Finset.mem_univ x, hx⟩

private lemma eta_bounds_of_prod_le {s : ℕ} (hs : 1 ≤ s) {η : ℝ}
    (hη : (2 * (2 : ℝ) ^ (2 * s + 1) + (s : ℝ)) * η *
      (2 * (2 : ℝ) ^ (2 * s + 1) + 3) ≤ 1 / 4) :
    2 * (s : ℝ) * η < 1 ∧ (s : ℝ) * η < 1 ∧ η < 2 / (fsMaderConst s + 3) := by
  have hC₁ : 8 ≤ fsMaderConst s := eight_le_fsMaderConst hs
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hη' : (fsMaderConst s + (s : ℝ)) * η * (fsMaderConst s + 3) ≤ 1 / 4 := by
    rwa [fsMaderConst_eq]
  have h1 : 2 * (s : ℝ) * η < 1 := by
    by_cases h0 : η ≤ 0
    · nlinarith
    · push Not at h0
      have : 2 * (s : ℝ) ≤ 2 * (fsMaderConst s + (s : ℝ)) * (fsMaderConst s + 3) := by nlinarith
      nlinarith
  refine ⟨h1, by by_cases h0 : η ≤ 0 <;> nlinarith, (lt_div_iff₀ (by linarith)).mpr ?_⟩
  by_cases h0 : η ≤ 0 <;> nlinarith

private def splitModel {V : Type*} (A : Finset V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (u ∈ A ∨ v ∈ A)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

@[simp] private lemma splitModel_adj {V : Type*} {A : Finset V} {u v : V} :
    (splitModel A).Adj u v ↔ u ≠ v ∧ (u ∈ A ∨ v ∈ A) := Iff.rfl

private instance instDecidableRelSplitModelAdj {V : Type*} [DecidableEq V] (A : Finset V) :
    DecidableRel (splitModel A).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ (_ ∨ _)))

private noncomputable def splitModelIso {V : Type*} [Fintype V] [DecidableEq V]
    (A : Finset V) {s : ℕ} (hA : #A = s) :
    splitModel A ≃g splitExtremalGraph s (Fintype.card V - s) := by
  let eA : (A : Set V) ≃ Fin s := Fintype.equivOfCardEq (by simp [hA])
  let eAc : ((Finset.univ \ A : Finset V) : Set V) ≃ Fin (Fintype.card V - s) :=
    Fintype.equivOfCardEq (by simp [hA])
  let φ : V ≃ Fin s ⊕ Fin (Fintype.card V - s) :=
    { toFun := fun v ↦ if hv : v ∈ A then .inl (eA ⟨v, hv⟩)
        else .inr (eAc ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩)
      invFun := Sum.elim (fun i ↦ (eA.symm i).1) (fun j ↦ (eAc.symm j).1)
      left_inv := fun v ↦ by by_cases hv : v ∈ A <;> simp [hv]
      right_inv := Sum.rec (fun _ ↦ by simp)
        fun j ↦ by simp [(Finset.mem_sdiff.mp (eAc.symm j).2).2] }
  refine ⟨φ, fun {u v} ↦ ?_⟩
  change (splitExtremalGraph s (Fintype.card V - s)).Adj (φ u) (φ v) ↔ (splitModel A).Adj u v
  by_cases hu : u ∈ A <;> by_cases hv : v ∈ A
  · simp only [φ, Equiv.coe_fn_mk, hu, hv, ↓reduceDIte, splitExtremalGraph_adj_inl, splitModel_adj,
      or_self, and_true, ne_eq, eA.injective.eq_iff, Subtype.mk.injEq]
  · have hne : u ≠ v := fun h ↦ hv (h ▸ hu); simp [φ, hu, hv, hne]
  · have hne : u ≠ v := fun h ↦ hu (h.symm ▸ hv); simp [φ, hu, hv, hne]
  · simp [φ, hu, hv]

end Helpers

/-! ### 6. Spectral-Extremal Characterization, Main Theorem 1.4, and Witnesses -/

section MainTheorem

/-- For `1 ≤ s`, there exists `N : ℕ` such that every finite $F_s$-minor-free graph `G` on at least
`N` vertices maximizing `adjSpectralRadius` among all $F_s$-minor-free graphs on `V` is isomorphic
to `splitExtremalGraph s (|V| - s)`. -/
theorem nonempty_iso_splitExtremalGraph_of_max_friendshipMinorFree {s : ℕ} (hs : 1 ≤ s) :
    ∃ N : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N ≤ Fintype.card V → ¬ IsMinor (friendshipGraph s) G →
      (∀ (G' : SimpleGraph V) [DecidableRel G'.Adj],
        ¬ IsMinor (friendshipGraph s) G' → G'.adjSpectralRadius ≤ G.adjSpectralRadius) →
      Nonempty (G ≃g splitExtremalGraph s (Fintype.card V - s)) := by
  let C₁ : ℝ := fsMaderConst s
  have hC₁_ge : 8 ≤ C₁ := eight_le_fsMaderConst hs
  obtain ⟨C₄, hC₄_pos, hClaim3⟩ := friendshipMinorFree_claim3_exists_high_degree_set.{u} hs
  have hs_nn : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hprod_ge : 88 ≤ (C₁ + (s : ℝ) + 3) * (C₁ + 3) := by nlinarith
  let D : ℝ := 8 * ((C₁ + (s : ℝ) + 3) * (C₁ + 3)) * (C₄ + 1)
  have hD_gt : 1 < D := by dsimp [D]; nlinarith
  let ε : ℝ := 1 / D
  have hε_pos : 0 < ε := div_pos zero_lt_one (zero_lt_one.trans hD_gt)
  have hC₄ε_lt : (C₄ + 1) * ε < 1 := by
    dsimp [ε]; rw [mul_one_div, div_lt_one (zero_lt_one.trans hD_gt)]; dsimp [D]; nlinarith
  let η : ℝ := C₄ * ε
  have hη_cond : (2 * (2 : ℝ) ^ (2 * s + 1) + (s : ℝ)) * η *
      (2 * (2 : ℝ) ^ (2 * s + 1) + 3) ≤ 1 / 4 := by
    rw [← fsMaderConst_eq]
    have h1 : (C₁ + (s : ℝ)) * (C₁ + 3) ≤ (C₁ + (s : ℝ) + 3) * (C₁ + 3) := by nlinarith
    have hdiv : (C₁ + (s : ℝ)) * (C₄ * (1 / D)) * (C₁ + 3) =
        ((C₁ + (s : ℝ)) * (C₁ + 3) * C₄) / D := by ring
    dsimp [η, ε]; rw [hdiv, div_le_div_iff₀ (zero_lt_one.trans hD_gt) (by norm_num)]
    dsimp [D]; nlinarith
  obtain ⟨hη_lt4, hη_lt6, _⟩ := eta_bounds_of_prod_le hs hη_cond
  obtain ⟨N₃, hN₃⟩ := hClaim3 hε_pos hC₄ε_lt
  obtain ⟨N₄, hN₄⟩ := friendshipMinorFree_claim4_isClique.{u} hs hη_lt4
  obtain ⟨N₆, hN₆⟩ := friendshipMinorFree_claim6_common_neighbors_indep.{u} hs hη_lt6
  obtain ⟨N₇, hN₇⟩ := friendshipMinorFree_claim7_remainder_empty_and_degree_eq.{u} hs hη_cond
  refine ⟨max (max 1 N₃) (max N₄ (max N₆ N₇)), fun {V} _ G _ hN hfree hmax ↦ ?_⟩
  classical
  have _ : Nonempty V := Fintype.card_pos_iff.mp
    (((le_max_left _ _).trans (le_max_left _ _)).trans hN)
  obtain ⟨x, hx_pos, hx_le, hx_max, heig⟩ := exists_pos_max_one_eigenvector_adjSpectralRadius
    (connected_of_max_adjSpectralRadius_of_not_isMinor (two_le_degree_friendshipGraph hs)
      hfree hmax)
  obtain ⟨A, hA, _, hA_bounds⟩ := hN₃ G x (((le_max_right _ _).trans (le_max_left _ _)).trans hN)
    hfree hmax hx_pos hx_le hx_max heig
  have hdeg : ∀ a ∈ A, (1 - η) * (Fintype.card V : ℝ) ≤ (G.degree a : ℝ) :=
    fun a ha ↦ (hA_bounds a ha).2
  have hclique := hN₄ G A (((le_max_left _ _).trans (le_max_right _ _)).trans hN) hfree hmax hA hdeg
  have hindep_raw :=
    hN₆ G A (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hN)
      hfree hA hdeg
  obtain ⟨hR_empty, _⟩ :=
    hN₇ G x A (((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hN)
      hfree hmax hx_pos hx_le heig hA hA_bounds
  have hall_or : ∀ w : V, w ∈ A ∨ ∀ a ∈ A, G.Adj a w := fun w ↦
    (Finset.mem_union.mp (Finset.sdiff_eq_empty_iff_subset.mp hR_empty (Finset.mem_univ w))).elim
      Or.inl fun hwB ↦ Or.inr (Finset.mem_filter.mp hwB).2
  have hG_eq : G = splitModel A := by
    ext u v; rw [splitModel_adj]
    refine ⟨fun huv ↦ ⟨huv.ne, ?_⟩, fun ⟨hne, hor⟩ ↦ hor.elim
      (fun huA ↦ (hall_or v).elim (fun hvA ↦ hclique huA hvA hne) fun hvB ↦ hvB u huA)
      fun hvA ↦ (hall_or u).elim (fun huA ↦ hclique huA hvA hne) fun huB ↦ (huB v hvA).symm⟩
    by_contra hnot; rw [not_or] at hnot
    exact hindep_raw u (mem_filter_univ_of_forall ((hall_or u).resolve_left hnot.1))
      v (mem_filter_univ_of_forall ((hall_or v).resolve_left hnot.2)) huv
  exact ⟨hG_eq ▸ splitModelIso A hA⟩

/-- For `1 ≤ s`, there exists `N : ℕ` such that every finite $F_s$-minor-free graph `G` on at least
`N` vertices satisfies `G.adjSpectralRadius ≤ (splitExtremalGraph s (|V| - s)).adjSpectralRadius`,
with equality if and only if `G` is isomorphic to `splitExtremalGraph s (|V| - s)`. -/
theorem adjSpectralRadius_le_splitExtremalGraph_of_not_isMinor_friendshipGraph {s : ℕ}
    (hs : 1 ≤ s) :
    ∃ N : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N ≤ Fintype.card V → ¬ IsMinor (friendshipGraph s) G →
      G.adjSpectralRadius ≤
          (splitExtremalGraph s (Fintype.card V - s)).adjSpectralRadius ∧
        (G.adjSpectralRadius =
            (splitExtremalGraph s (Fintype.card V - s)).adjSpectralRadius ↔
          Nonempty (G ≃g splitExtremalGraph s (Fintype.card V - s))) := by
  obtain ⟨N₀, hN₀⟩ := nonempty_iso_splitExtremalGraph_of_max_friendshipMinorFree.{u} hs
  refine ⟨max s N₀, fun {V} _ G _ hN hfree ↦ ?_⟩
  classical
  have hN₀_le : N₀ ≤ Fintype.card V := (le_max_right _ _).trans hN
  let F : Finset (SimpleGraph V) := Finset.univ.filter fun H ↦ ¬ IsMinor (friendshipGraph s) H
  let rad : SimpleGraph V → ℝ := fun H ↦ @adjSpectralRadius V _ H (Classical.decRel H.Adj)
  obtain ⟨Gmax, hGmax_mem, hGmax_le⟩ :=
    Finset.exists_max_image F rad ⟨G, Finset.mem_filter.mpr ⟨Finset.mem_univ G, hfree⟩⟩
  have hGmax_opt : ∀ (G' : SimpleGraph V) [d' : DecidableRel G'.Adj],
      ¬ IsMinor (friendshipGraph s) G' →
        @adjSpectralRadius V _ G' d' ≤
          @adjSpectralRadius V _ Gmax (Classical.decRel Gmax.Adj) := fun G' d' hfree' ↦ by
    rw [adjSpectralRadius_congr d' (Classical.decRel G'.Adj)]
    exact hGmax_le G' (Finset.mem_filter.mpr ⟨Finset.mem_univ G', hfree'⟩)
  obtain ⟨φmax⟩ := @hN₀ V _ Gmax (Classical.decRel Gmax.Adj) hN₀_le
    (Finset.mem_filter.mp hGmax_mem).2 hGmax_opt
  have hrad_max : @adjSpectralRadius V _ Gmax (Classical.decRel Gmax.Adj) =
      (splitExtremalGraph s (Fintype.card V - s)).adjSpectralRadius :=
    @Iso.adjSpectralRadius_eq V _ _ _ Gmax _ (Classical.decRel Gmax.Adj) _ φmax
  refine ⟨hrad_max ▸ hGmax_opt G hfree, ⟨fun heq ↦ ?_, fun ⟨φ⟩ ↦ φ.adjSpectralRadius_eq⟩⟩
  exact hN₀ G hN₀_le hfree fun G' _ hfree' ↦
    (hGmax_opt G' hfree').trans_eq (hrad_max.trans heq.symm)

/-- Intended-domain witness exercising both the equality case (`splitExtremalGraph s m`) and the
strict-inequality case (`completeBipartiteGraph (Fin s) (Fin m)`) of
`adjSpectralRadius_le_splitExtremalGraph_of_not_isMinor_friendshipGraph` for every `2 ≤ s` and
sufficiently large vertex count `s + m`. -/
theorem splitExtremalGraph_and_completeBipartite_friendshipMinorFree_witness {s : ℕ}
    (hs : 2 ≤ s) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ s + m →
      ∃ (dBip : DecidableRel (completeBipartiteGraph (Fin s) (Fin m)).Adj),
        N ≤ Fintype.card (Fin s ⊕ Fin m) ∧
        ¬ IsMinor (friendshipGraph s) (splitExtremalGraph s m) ∧
        (splitExtremalGraph s m).adjSpectralRadius =
          (splitExtremalGraph s (Fintype.card (Fin s ⊕ Fin m) - s)).adjSpectralRadius ∧
        ¬ IsMinor (friendshipGraph s) (completeBipartiteGraph (Fin s) (Fin m)) ∧
        @adjSpectralRadius _ _ (completeBipartiteGraph (Fin s) (Fin m)) dBip <
          (splitExtremalGraph s (Fintype.card (Fin s ⊕ Fin m) - s)).adjSpectralRadius ∧
        ¬ Nonempty (completeBipartiteGraph (Fin s) (Fin m) ≃g
            splitExtremalGraph s (Fintype.card (Fin s ⊕ Fin m) - s)) := by
  have hs1 : 1 ≤ s := by omega
  obtain ⟨N, hN⟩ := adjSpectralRadius_le_splitExtremalGraph_of_not_isMinor_friendshipGraph.{0} hs1
  refine ⟨N, fun m hm ↦ ?_⟩
  classical
  let dBip : DecidableRel (completeBipartiteGraph (Fin s) (Fin m)).Adj := inferInstance
  refine ⟨dBip, ?_⟩
  have hcard := card_splitExtremalGraph_verts s m
  have hsub : Fintype.card (Fin s ⊕ Fin m) - s = m := by omega
  have hN_card : N ≤ Fintype.card (Fin s ⊕ Fin m) := hcard ▸ hm
  have hsplit_free := not_isMinor_friendshipGraph_splitExtremalGraph (m := m) hs1
  have hbip_le : completeBipartiteGraph (Fin s) (Fin m) ≤ splitExtremalGraph s m := by
    rintro (a | b) (a' | b') <;> simp
  have hbip_lt : completeBipartiteGraph (Fin s) (Fin m) < splitExtremalGraph s m :=
    lt_of_le_of_ne hbip_le fun heq ↦ by
      have hadj : (splitExtremalGraph s m).Adj (.inl ⟨0, by omega⟩) (.inl ⟨1, by omega⟩) :=
        splitExtremalGraph_adj_inl.mpr (by simp [Fin.ext_iff])
      rw [← heq] at hadj; simp at hadj
  have hbip_free : ¬ IsMinor (friendshipGraph s) (completeBipartiteGraph (Fin s) (Fin m)) :=
    fun h ↦ hsplit_free (h.trans (IsMinor.of_le hbip_le))
  have hlt_rad : @adjSpectralRadius _ _ (completeBipartiteGraph (Fin s) (Fin m)) dBip <
      (splitExtremalGraph s m).adjSpectralRadius :=
    (connected_splitExtremalGraph hs1).adjSpectralRadius_lt_of_lt_right hbip_lt
  obtain ⟨_, hiff_bip⟩ := @hN _ _ (completeBipartiteGraph (Fin s) (Fin m)) dBip hN_card hbip_free
  refine ⟨hN_card, hsplit_free, by rw [hsub], hbip_free, by rwa [hsub], fun hiso ↦ ?_⟩
  have heq := hiff_bip.mpr hiso; rw [hsub] at heq; exact hlt_rad.ne heq

/-- Small-$n$ sharpness on `Fin 4` at `s = 2`: `completeGraph (Fin 4)` is $F_2$-minor-free (since
`friendshipGraph 2` has `5` vertices) and strictly exceeds
`(splitExtremalGraph 2 2).adjSpectralRadius`. -/
theorem completeGraph_four_not_isMinor_friendshipGraph_two_and_lt :
    ¬ IsMinor (friendshipGraph 2) (completeGraph (Fin 4)) ∧
      (splitExtremalGraph 2 2).adjSpectralRadius < (completeGraph (Fin 4)).adjSpectralRadius := by
  have hfree : ¬ IsMinor (friendshipGraph 2) (completeGraph (Fin 4)) := fun h ↦ by
    have hcard := h.card_le; rw [card_friendshipGraph_verts, Fintype.card_fin] at hcard; omega
  let e : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv (m := 2) (n := 2)
  let H : SimpleGraph (Fin 4) := (splitExtremalGraph 2 2).comap e.symm
  have hH_lt : H < completeGraph (Fin 4) := lt_of_le_of_ne le_top fun heq ↦ by
    have hadj : (completeGraph (Fin 4)).Adj (e (.inr 0)) (e (.inr 1)) := e.injective.ne (by simp)
    rw [← heq] at hadj
    change (splitExtremalGraph 2 2).Adj (e.symm (e (.inr 0))) (e.symm (e (.inr 1))) at hadj
    simp at hadj
  exact ⟨hfree, (Iso.comap e.symm (splitExtremalGraph 2 2)).adjSpectralRadius_eq.symm.trans_lt
    (connected_top.adjSpectralRadius_lt_of_lt_right hH_lt)⟩

/-- Small-$n$ sharpness witness showing that the large-$n$ hypothesis in
`adjSpectralRadius_le_splitExtremalGraph_of_not_isMinor_friendshipGraph` cannot be omitted: at
`s = 2` and `n = 4`, there exists an $F_2$-minor-free graph on `Fin 4` whose adjacency spectral
radius is strictly larger than `(splitExtremalGraph 2 2).adjSpectralRadius`. -/
theorem exists_not_isMinor_friendshipGraph_two_lt_adjSpectralRadius_four :
    ∃ (G : SimpleGraph (Fin 4)) (dG : DecidableRel G.Adj),
      ¬ IsMinor (friendshipGraph 2) G ∧
        (splitExtremalGraph 2 2).adjSpectralRadius < @adjSpectralRadius (Fin 4) _ G dG :=
  ⟨completeGraph (Fin 4), inferInstance,
    completeGraph_four_not_isMinor_friendshipGraph_two_and_lt.1,
    completeGraph_four_not_isMinor_friendshipGraph_two_and_lt.2⟩

end MainTheorem


end Papers.arxiv_2301_06008
