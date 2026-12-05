module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xiaocong He, Yongtao Li, Lihua Feng, "Spectral extremal graphs without intersecting triangles as a
minor", arXiv:2301.06008, https://arxiv.org/abs/2301.06008 (published in The Electronic Journal of
Combinatorics, 2024, https://doi.org/10.37236/11808). Original paper copyright (c) 2023-2024 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Density
public import Papers.arxiv_2301_06008.Defs

import PaperLib.Combinatorics.SpectralGraph.SpectralOperations
import Papers.arxiv_2301_06008.Preliminaries
import Papers.arxiv_2301_06008.QtStructure

/-!
# Section 6 Claims 1–7 for $Q_t$-Minor-Free Spectral Maximizers (`arXiv:2301.06008`)

This module formalizes all seven progressive refinement claims in Section 6 of Xiaocong He,
Yongtao Li, and Lihua Feng, *Spectral extremal graphs without intersecting triangles as a minor*
(`arXiv:2301.06008`, EJC 2024), under standard Lean axioms.

## Main declarations

All declarations live in `namespace Papers.arxiv_2301_06008`:

* `intersectingC4MinorFree_claim1_bounds`
* `intersectingC4MinorFree_claim2_degree_ge`
* `intersectingC4MinorFree_claim3_exists_high_degree_set`
* `intersectingC4MinorFree_claim4_isClique`
* `intersectingC4MinorFree_claim5_eigenvector_le`
* `intersectingC4MinorFree_claim6_degree_induce_le_one`
* `intersectingC4MinorFree_claim7_sdiff_eq_empty_and_degree_eq`

## Source correspondence

* Section 6, Claims 1–7: `intersectingC4MinorFree_claim1_bounds` through
  `intersectingC4MinorFree_claim7_sdiff_eq_empty_and_degree_eq`.

## Formalization Notes

* Formalization note on Section 6, Claim 2 and Claim 3: Claim 2 is generalized from `α ∈ (0, 1)`
  to `0 ≤ α` so that Claim 3's base step (`x_{v_1} = 1`, `α = 0`) applies directly; in Claim 3's
  statement, the typo `i = 1, ..., s` in `main.tex` line 1069 is `i = 1, ..., t`.
* Formalization note on Section 6, Claim 5 (`main.tex` line 1126): the displayed threshold
  `n ≥ 4(1 + 1/t)^2(C'_1 + 3)^2 + t` omits a factor of `t` from `(t + 1)/√(t(n - t))`; choosing
  `N` with `4 * (t + 1)^2 * (C'_1 + 3)^2 ≤ t * (n - t)` yields the stated bound
  `x_v ≤ 1 / (C'_1 + 3)`.
-/

@[expose] public section

namespace Papers.arxiv_2301_06008

open SimpleGraph
open scoped Finset Matrix

universe u

/-! ### 1. Internal Counting and Eigenvector Helpers -/

section Helpers

private lemma natCard_intersectingC4Graph_verts (t : ℕ) :
    Nat.card (Fin 1 ⊕ (Fin t × Fin 3)) = 3 * t + 1 := by
  rw [Nat.card_eq_fintype_card, card_intersectingC4Graph_verts]

private lemma card_edgeFinset_le_mader_intersectingC4Graph {V : Type*} [Fintype V] {t : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] (hfree : ¬ IsMinor (intersectingC4Graph t) G) :
    (#G.edgeFinset : ℝ) ≤ (2 : ℝ) ^ (3 * t + 1) * (Fintype.card V : ℝ) := by
  have hnat := card_edgeFinset_le_of_not_isMinor hfree
  rw [natCard_intersectingC4Graph_verts] at hnat; exact_mod_cast hnat

private lemma row_sum_eq_adjSpectralRadius_mul {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {x : V → ℝ} (heig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    (u : V) : ∑ v ∈ G.neighborFinset u, x v = G.adjSpectralRadius * x u := by
  simpa [adjMatrix_mulVec_apply] using congrFun heig u

private lemma sum_degree_mul_eq_adjSpectralRadius_mul_sum {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x : V → ℝ}
    (heig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x) :
    ∑ v : V, (G.degree v : ℝ) * x v = G.adjSpectralRadius * ∑ v : V, x v := by
  rw [Finset.mul_sum, Finset.sum_congr rfl fun v _ ↦
    (row_sum_eq_adjSpectralRadius_mul heig v).symm]
  calc ∑ z : V, (G.degree z : ℝ) * x z
      = ∑ z : V, ∑ _u ∈ G.neighborFinset z, x z := Finset.sum_congr rfl fun z _ ↦ by
          rw [Finset.sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul]
    _ = ∑ u : V, ∑ z ∈ G.neighborFinset u, x z := by
          simp_rw [neighborFinset_eq_filter, Finset.sum_filter]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ by simp only [adj_comm]

private lemma card_interedges_eq_card_bipartite_edgeFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V} (hdisj : Disjoint A B) :
    #(G.interedges A B) =
      #(SimpleGraph.mk (fun u v ↦ G.Adj u v ∧ ((u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)))
        ⟨fun _ _ ⟨h, hm⟩ ↦ ⟨h.symm, hm.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩)
          fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩⟩⟩
        ⟨fun _ ⟨h, _⟩ ↦ G.loopless.irrefl _ h⟩).edgeFinset := by
  classical
  let H : SimpleGraph V := ⟨fun u v ↦ G.Adj u v ∧ ((u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)),
    ⟨fun _ _ ⟨h, hm⟩ ↦ ⟨h.symm, hm.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩)
      fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩⟩⟩, ⟨fun _ ⟨h, _⟩ ↦ G.loopless.irrefl _ h⟩⟩
  refine Finset.card_bij (fun p _ ↦ s(p.1, p.2))
    (fun _ hp ↦ let ⟨ha, hb, hadj⟩ := G.mem_interedges_iff.mp hp
      H.mem_edgeFinset.mpr (H.mem_edgeSet.mpr ⟨hadj, Or.inl ⟨ha, hb⟩⟩))
    (fun _ hp₁ _ hp₂ heq ↦ ?_) fun e he ↦ ?_
  · rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨_, h2⟩
    · exact Prod.ext h1 h2
    · exact False.elim (Finset.disjoint_left.mp hdisj
        (G.mem_interedges_iff.mp hp₂).1 (h2 ▸ (G.mem_interedges_iff.mp hp₁).2.1))
  · induction e using Sym2.ind with | _ u v =>
    rcases (H.mem_edgeSet.mp (H.mem_edgeFinset.mp he)).2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact ⟨(u, v), G.mk_mem_interedges_iff.mpr
        ⟨hu, hv, (H.mem_edgeSet.mp (H.mem_edgeFinset.mp he)).1⟩, rfl⟩
    · exact ⟨(v, u), G.mk_mem_interedges_iff.mpr
        ⟨hv, hu, (H.mem_edgeSet.mp (H.mem_edgeFinset.mp he)).1.symm⟩, Sym2.eq_swap⟩

private lemma two_mul_card_induce_edgeFinset_eq_card_interedges {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) [DecidableRel (G.induce (S : Set V)).Adj] :
    2 * #((G.induce (S : Set V)).edgeFinset) = #(G.interedges S S) := by
  classical
  let GS := G.induce (S : Set V)
  have hdeg : ∀ u : (S : Set V), GS.degree u = #(S.filter fun v ↦ G.Adj u.1 v) := fun u ↦ by
    rw [← card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun v _ ↦ v.1)
      (fun v hv ↦ Finset.mem_filter.mpr ⟨v.2, (mem_neighborFinset GS u v).mp hv⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h) fun v hv ↦
        let ⟨hvS, hadj⟩ := Finset.mem_filter.mp hv
        ⟨⟨v, hvS⟩, (mem_neighborFinset GS u ⟨v, hvS⟩).mpr hadj, rfl⟩
  have hsum : ∑ u : (S : Set V), GS.degree u = ∑ u ∈ S, #(S.filter fun v ↦ G.Adj u v) := by
    rw [Finset.sum_congr rfl fun u _ ↦ hdeg u]
    exact Finset.sum_coe_sort S fun u ↦ #(S.filter fun v ↦ G.Adj u v)
  have hinter : #(G.interedges S S) = ∑ u ∈ S, #(S.filter fun v ↦ G.Adj u v) := by
    rw [interedges_def, Finset.card_filter, Finset.sum_product]
    exact Finset.sum_congr rfl fun _ _ ↦ (Finset.card_filter _ S).symm
  linarith [GS.sum_degrees_eq_twice_card_edges]

private lemma card_interedges_self_le_mader_intersectingC4Graph {V : Type*} {t : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] (hfree : ¬ IsMinor (intersectingC4Graph t) G)
    (S : Finset V) : (#(G.interedges S S) : ℝ) ≤ 2 * (2 : ℝ) ^ (3 * t + 1) * (#S : ℝ) := by
  classical
  have heq : (#(G.interedges S S) : ℝ) = 2 * (#((G.induce (S : Set V)).edgeFinset) : ℝ) := by
    exact_mod_cast (two_mul_card_induce_edgeFinset_eq_card_interedges G S).symm
  have hmS := card_edgeFinset_le_mader_intersectingC4Graph fun hm ↦
    hfree (hm.trans (isMinor_induce G (S : Set V)))
  have hcard : Fintype.card (S : Set V) = #S := Fintype.card_coe S
  rw [hcard] at hmS; linarith

private lemma degree_eq_card_filter_add_of_partition {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {X Y : Finset V} (hdisj : Disjoint X Y)
    (hcov : X ∪ Y = Finset.univ) (u : V) :
    G.degree u = #(X.filter fun v ↦ G.Adj u v) + #(Y.filter fun v ↦ G.Adj u v) := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
  have hunion : (X.filter fun v ↦ G.Adj u v) ∪ (Y.filter fun v ↦ G.Adj u v) =
      G.neighborFinset u := by
    ext v; simp only [Finset.mem_union, Finset.mem_filter, mem_neighborFinset]
    exact ⟨fun h ↦ h.elim And.right And.right, fun hadj ↦
      (Finset.mem_union.mp (hcov.symm ▸ Finset.mem_univ v)).elim
        (fun hx ↦ Or.inl ⟨hx, hadj⟩) fun hy ↦ Or.inr ⟨hy, hadj⟩⟩
  rw [hunion, card_neighborFinset_eq_degree]

private lemma sum_degree_mem_eq_interedges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {U X Y : Finset V} (hdisj : Disjoint X Y)
    (hcov : X ∪ Y = Finset.univ) :
    ∑ u ∈ U, G.degree u = #(G.interedges U X) + #(G.interedges U Y) := by
  have h1 : ∀ Z : Finset V, #(G.interedges U Z) = ∑ u ∈ U, #(Z.filter fun v ↦ G.Adj u v) :=
    fun Z ↦ by
      rw [interedges_def, Finset.card_filter, Finset.sum_product]
      exact Finset.sum_congr rfl fun _ _ ↦ (Finset.card_filter _ Z).symm
  rw [Finset.sum_congr rfl fun u _ ↦ degree_eq_card_filter_add_of_partition G hdisj hcov u,
    Finset.sum_add_distrib, ← h1 X, ← h1 Y]

private lemma card_interedges_comm_graph {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (X Y : Finset V) : #(G.interedges X Y) = #(G.interedges Y X) :=
  let _ := G.symm; Rel.card_interedges_comm X Y

private lemma sum_union_le_of_nonneg {β : Type*} [DecidableEq β] (s₁ s₂ : Finset β) {f : β → ℝ}
    (hf : ∀ b, 0 ≤ f b) : ∑ b ∈ s₁ ∪ s₂, f b ≤ ∑ b ∈ s₁, f b + ∑ b ∈ s₂, f b := by
  rw [← Finset.sdiff_union_of_subset (Finset.subset_union_right (s₁ := s₁)),
    Finset.sum_union Finset.sdiff_disjoint]
  have hsub : (s₁ ∪ s₂) \ s₂ ⊆ s₁ := fun x hx ↦
    (Finset.mem_union.mp (Finset.mem_sdiff.mp hx).1).resolve_right (Finset.mem_sdiff.mp hx).2
  linarith [Finset.sum_le_sum_of_subset_of_nonneg hsub fun b _ _ ↦ hf b]

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : α → Finset β) {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    linarith [sum_union_le_of_nonneg (t a) (s.biUnion t) hf]

private lemma filter_gt_disjoint_filter_le {V : Type*} [Fintype V] [DecidableEq V] (x : V → ℝ)
    (ε : ℝ) [DecidablePred fun v ↦ ε < x v] [DecidablePred fun v ↦ x v ≤ ε] :
    Disjoint (Finset.univ.filter fun v ↦ ε < x v) (Finset.univ.filter fun v ↦ x v ≤ ε) ∧
      (Finset.univ.filter fun v ↦ ε < x v) ∪ (Finset.univ.filter fun v ↦ x v ≤ ε) = Finset.univ :=
  ⟨Finset.disjoint_left.mpr fun _ hL hS ↦
      not_lt_of_ge (Finset.mem_filter.mp hS).2 (Finset.mem_filter.mp hL).2,
    by ext v; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
       exact ⟨fun _ ↦ trivial, fun _ ↦ lt_or_ge ε (x v)⟩⟩

private lemma mul_sqrt_div_le_of_sq_le {M ε : ℝ} {t n : ℕ} (hM : 0 ≤ M) (hε : 0 < ε)
    (ht : 1 ≤ t) (hn : 1 ≤ n) (hK : (M / (ε ^ 2 * Real.sqrt t)) ^ 2 ≤ (n : ℝ)) :
    M * Real.sqrt (n : ℝ) / (ε * Real.sqrt t) ≤ ε * (n : ℝ) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hden : 0 < ε * Real.sqrt t := mul_pos hε (Real.sqrt_pos.mpr ht_pos)
  have hden2 : 0 < ε ^ 2 * Real.sqrt t := by positivity
  have hsqrt : M / (ε ^ 2 * Real.sqrt t) ≤ Real.sqrt (n : ℝ) :=
    (Real.sqrt_sq (by positivity)).symm.le.trans (Real.sqrt_le_sqrt hK)
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsqrt hden2.le)
    (Real.sqrt_nonneg (n : ℝ))
  rw [div_mul_cancel₀ _ hden2.ne'] at h1
  have h2 : Real.sqrt (n : ℝ) * (ε ^ 2 * Real.sqrt t) * Real.sqrt (n : ℝ) =
      ε * (n : ℝ) * (ε * Real.sqrt t) := by
    rw [show Real.sqrt (n : ℝ) * (ε ^ 2 * Real.sqrt t) * Real.sqrt (n : ℝ) =
        (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * (ε ^ 2 * Real.sqrt t) by ring,
      Real.mul_self_sqrt hn_pos.le]; ring
  exact (div_le_iff₀ hden).mpr (by linarith)

end Helpers

/-! ### 2. Section 6 Claims 1–3: Large-Entry Set Bounds and High-Degree Core -/

section Claims1To3

/-- For `1 ≤ t` and `0 < ε < 1`, on sufficiently large vertex sets `V`, any graph `G` maximizing
`adjSpectralRadius` among $Q_t$-minor-free graphs on `V` with unit-max Perron eigenvector `x`
(`L = {v | ε < x v}`, `S = {v | x v ≤ ε}`) satisfies `L.Nonempty`,
`#L ≤ 2 * (2 * 2^(3t + 1)) * √|V| / (ε * √t)`, `#(G.interedges L S) ≤ (t + ε) * |V|`, and
`2 * #(G[L].edgeFinset) ≤ ε * |V|`. -/
theorem intersectingC4MinorFree_claim1_bounds {t : ℕ} (ht : 1 ≤ t) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1) :
    ∃ N₁ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N₁ ≤ Fintype.card V → ¬ IsMinor (intersectingC4Graph t) G →
      (∀ (G' : SimpleGraph V) [DecidableRel G'.Adj],
        ¬ IsMinor (intersectingC4Graph t) G' → G'.adjSpectralRadius ≤ G.adjSpectralRadius) →
      ∀ (x : V → ℝ), (∀ v, x v ≤ 1) → (∃ w, x w = 1) →
        G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x →
        ∀ [DecidablePred fun v : V ↦ ε < x v] [DecidablePred fun v : V ↦ x v ≤ ε]
          [DecidableRel (G.induce ((Finset.univ.filter fun v ↦ ε < x v : Finset V) : Set V)).Adj],
          (Finset.univ.filter fun v ↦ ε < x v).Nonempty ∧
            (#(Finset.univ.filter fun v ↦ ε < x v) : ℝ) ≤
              2 * (2 * (2 : ℝ) ^ (3 * t + 1)) * Real.sqrt (Fintype.card V) /
                (ε * Real.sqrt t) ∧
            (#(G.interedges (Finset.univ.filter fun v ↦ ε < x v)
                (Finset.univ.filter fun v ↦ x v ≤ ε)) : ℝ) ≤
              ((t : ℝ) + ε) * (Fintype.card V : ℝ) ∧
            2 * (#((G.induce ((Finset.univ.filter fun v ↦ ε < x v : Finset V) : Set V)).edgeFinset)
                : ℝ) ≤
              ε * (Fintype.card V : ℝ) := by
  obtain ⟨C₂, hC₂_pos, hC₂⟩ :=
    exists_const_bipartite_card_edgeFinset_le_of_not_isMinor_intersectingC4Graph.{u} ht
  let C₁ : ℝ := 2 * (2 : ℝ) ^ (3 * t + 1)
  have hC₁_pos : 0 < C₁ := by positivity
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hden_pos : 0 < ε * Real.sqrt t := mul_pos hε0 (Real.sqrt_pos.mpr ht_pos)
  let K_LS : ℝ := (2 * C₁ * C₂ / (ε ^ 2 * Real.sqrt t)) ^ 2
  let K_L : ℝ := (2 * C₁ ^ 2 / (ε ^ 2 * Real.sqrt t)) ^ 2
  refine ⟨max (2 * t) (max ⌈K_LS⌉₊ ⌈K_L⌉₊),
    fun {V} _ _ G _ hN hfree hmax x hx_le hx_max heig _ _ _ ↦ ?_⟩
  let n : ℕ := Fintype.card V
  have hn_2t : 2 * t ≤ n := (le_max_left _ _).trans hN
  have hn_LS : K_LS ≤ (n : ℝ) := (Nat.le_ceil K_LS).trans
    (by exact_mod_cast ((le_max_left _ _).trans ((le_max_right _ _).trans hN)))
  have hn_L : K_L ≤ (n : ℝ) := (Nat.le_ceil K_L).trans
    (by exact_mod_cast ((le_max_right _ _).trans ((le_max_right _ _).trans hN)))
  have hn_1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_1
  let L : Finset V := Finset.univ.filter fun v ↦ ε < x v
  let S : Finset V := Finset.univ.filter fun v ↦ x v ≤ ε
  have hL_ne : L.Nonempty :=
    let ⟨w, hw⟩ := hx_max; ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw.symm ▸ hε1⟩⟩
  obtain ⟨hdisj_LS, hcov_LS⟩ := filter_gt_disjoint_filter_le x ε
  have hρ_ge : Real.sqrt ((t : ℝ) * ((n - t : ℕ) : ℝ)) ≤ G.adjSpectralRadius :=
    sqrt_mul_le_adjSpectralRadius_of_max_intersectingC4MinorFree ht (by omega)
      fun G' _ _ hfree' ↦ hmax G' hfree'
  have hρ_ge' : Real.sqrt ((t : ℝ) * (n : ℝ) / 2) ≤ G.adjSpectralRadius :=
    (Real.sqrt_le_sqrt (by
      have hcast : (n : ℝ) ≤ 2 * ((n - t : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * (n - t))
      nlinarith)).trans hρ_ge
  have hρ_pos : 0 < G.adjSpectralRadius :=
    lt_of_lt_of_le (Real.sqrt_pos.mpr (by positivity)) hρ_ge'
  have h2eG : 2 * (#G.edgeFinset : ℝ) ≤ C₁ * (n : ℝ) := by
    have hm := card_edgeFinset_le_mader_intersectingC4Graph hfree; dsimp [C₁, n] at hm ⊢; linarith
  have hL_sum : G.adjSpectralRadius * ε * (#L : ℝ) ≤ 2 * (#G.edgeFinset : ℝ) := by
    calc G.adjSpectralRadius * ε * (#L : ℝ)
        = ∑ _v ∈ L, G.adjSpectralRadius * ε := by simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ v ∈ L, ∑ z ∈ G.neighborFinset v, x z := Finset.sum_le_sum fun v hv ↦
          (mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hv).2.le hρ_pos.le).trans_eq
            (row_sum_eq_adjSpectralRadius_mul heig v).symm
      _ ≤ ∑ v ∈ L, (G.degree v : ℝ) := Finset.sum_le_sum fun v _ ↦
          (Finset.sum_le_sum fun z _ ↦ hx_le z).trans_eq (by simp [card_neighborFinset_eq_degree])
      _ ≤ 2 * (#G.edgeFinset : ℝ) :=
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ L)
            fun _ _ _ ↦ Nat.cast_nonneg _).trans_eq
            (by exact_mod_cast G.sum_degrees_eq_twice_card_edges)
  have hL_bound : (#L : ℝ) ≤ 2 * C₁ * Real.sqrt (n : ℝ) / (ε * Real.sqrt t) := by
    have h2 : Real.sqrt ((t : ℝ) * (n : ℝ) / 2) * (ε * (#L : ℝ)) ≤ C₁ * (n : ℝ) := by
      linarith [hL_sum.trans h2eG,
        mul_le_mul_of_nonneg_right hρ_ge' (mul_nonneg hε0.le (Nat.cast_nonneg #L))]
    have hsq_lhs : ((t : ℝ) * (n : ℝ) / 2) * (ε * (#L : ℝ)) ^ 2 ≤ (C₁ * (n : ℝ)) ^ 2 := by
      have hpow := pow_le_pow_left₀ (by positivity) h2 2
      rwa [mul_pow, Real.sq_sqrt (by positivity)] at hpow
    have hsq_cancel : (#L : ℝ) ^ 2 * (ε * Real.sqrt t) ^ 2 ≤
        (2 * C₁ * Real.sqrt (n : ℝ)) ^ 2 := by
      rw [mul_pow (ε : ℝ), Real.sq_sqrt ht_pos.le, mul_pow (2 * C₁), Real.sq_sqrt hn_pos.le]
      refine le_of_mul_le_mul_right ?_ hn_pos
      linarith [(by ring : ((#L : ℝ) ^ 2 * (ε ^ 2 * (t : ℝ))) * (n : ℝ) =
          2 * (((t : ℝ) * (n : ℝ) / 2) * (ε * (#L : ℝ)) ^ 2)),
        (by ring : ((2 * C₁) ^ 2 * (n : ℝ)) * (n : ℝ) = 4 * (C₁ * (n : ℝ)) ^ 2),
        sq_nonneg (C₁ * (n : ℝ))]
    rw [← mul_pow] at hsq_cancel
    exact (le_div_iff₀ hden_pos).mpr
      (le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq_cancel)
  have hLS_bound : (#(G.interedges L S) : ℝ) ≤ ((t : ℝ) + ε) * (n : ℝ) := by
    classical
    let H : SimpleGraph V :=
      ⟨fun u v ↦ G.Adj u v ∧ ((u ∈ L ∧ v ∈ S) ∨ (u ∈ S ∧ v ∈ L)),
        ⟨fun _ _ ⟨h, hm⟩ ↦ ⟨h.symm, hm.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩)
          fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩⟩⟩,
        ⟨fun _ ⟨h, _⟩ ↦ G.loopless.irrefl _ h⟩⟩
    have hbip := hC₂ H L S hdisj_LS hcov_LS (fun _ _ ⟨_, hm⟩ ↦ hm)
      fun hm ↦ hfree (hm.trans (IsMinor.of_le fun _ _ ⟨h, _⟩ ↦ h))
    rw [← card_interedges_eq_card_bipartite_edgeFinset G hdisj_LS] at hbip
    have hCL : C₂ * (#L : ℝ) ≤ ε * (n : ℝ) :=
      (mul_le_mul_of_nonneg_left hL_bound hC₂_pos.le).trans
        ((by ring : C₂ * (2 * C₁ * Real.sqrt (n : ℝ) / (ε * Real.sqrt t)) =
            (2 * C₁ * C₂) * Real.sqrt (n : ℝ) / (ε * Real.sqrt t)).trans_le
          (mul_sqrt_div_le_of_sq_le (by positivity) hε0 ht hn_1 hn_LS))
    dsimp [n] at hCL ⊢; linarith
  have h2eL_bound : 2 * (#((G.induce (L : Set V)).edgeFinset) : ℝ) ≤ ε * (n : ℝ) := by
    have hmL : 2 * (#((G.induce (L : Set V)).edgeFinset) : ℝ) ≤ C₁ * (#L : ℝ) :=
      (by exact_mod_cast two_mul_card_induce_edgeFinset_eq_card_interedges G L :
        2 * (#((G.induce (L : Set V)).edgeFinset) : ℝ) = (#(G.interedges L L) : ℝ)).trans_le
        (card_interedges_self_le_mader_intersectingC4Graph hfree L)
    exact hmL.trans ((mul_le_mul_of_nonneg_left hL_bound hC₁_pos.le).trans
      ((by ring : C₁ * (2 * C₁ * Real.sqrt (n : ℝ) / (ε * Real.sqrt t)) =
          (2 * C₁ ^ 2) * Real.sqrt (n : ℝ) / (ε * Real.sqrt t)).trans_le
        (mul_sqrt_div_le_of_sq_le (by positivity) hε0 ht hn_1 hn_L)))
  exact ⟨hL_ne, hL_bound, hLS_bound, h2eL_bound⟩

/-- For `1 ≤ t`, there exists `C₃' > 1` independent of `α`, `ε`, and `|V|` such that for every
`0 < ε < 1`, on sufficiently large vertex sets `V`, any spectral-extremal $Q_t$-minor-free graph
`G` with normalized positive Perron eigenvector `x` satisfies
`(1 - C₃' * (α + ε)) * |V| ≤ G.degree u` whenever `0 ≤ α` and `1 - α ≤ x u`. -/
theorem intersectingC4MinorFree_claim2_degree_ge {t : ℕ} (ht : 1 ≤ t) :
    ∃ C₃' : ℝ, 1 < C₃' ∧ ∀ {ε : ℝ}, 0 < ε → ε < 1 →
      ∃ N₂ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        N₂ ≤ Fintype.card V → ¬ IsMinor (intersectingC4Graph t) G →
        (∀ (G' : SimpleGraph V) [DecidableRel G'.Adj],
          ¬ IsMinor (intersectingC4Graph t) G' → G'.adjSpectralRadius ≤ G.adjSpectralRadius) →
        ∀ (x : V → ℝ), (∀ v, 0 < x v) → (∀ v, x v ≤ 1) → (∃ w, x w = 1) →
          G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x →
          ∀ {α : ℝ}, 0 ≤ α → ∀ u : V, 1 - α ≤ x u →
            (1 - C₃' * (α + ε)) * (Fintype.card V : ℝ) ≤ (G.degree u : ℝ) := by
  let C₁ : ℝ := 2 * (2 : ℝ) ^ (3 * t + 1)
  have hC₁_pos : 0 < C₁ := by positivity
  refine ⟨C₁ + (t : ℝ) + 4, by linarith [Nat.cast_nonneg (α := ℝ) t], fun {ε} hε0 hε1 ↦ ?_⟩
  obtain ⟨N₁, hN₁⟩ := intersectingC4MinorFree_claim1_bounds.{u} ht hε0 hε1
  refine ⟨max N₁ (max (t + 2) ⌈(t : ℝ) ^ 2 / ε⌉₊),
    fun {V} _ G _ hN hfree hmax x hx_pos hx_le hx_max heig {α} hα0 u hxu ↦ ?_⟩
  classical
  let n : ℕ := Fintype.card V
  have hn_N₁ : N₁ ≤ n := (le_max_left _ _).trans hN
  have hn_t2 : t + 2 ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hn_t2ε : (t : ℝ) ^ 2 / ε ≤ (n : ℝ) := (Nat.le_ceil _).trans
    (by exact_mod_cast ((le_max_right _ _).trans ((le_max_right _ _).trans hN)))
  have _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hconn := connected_of_max_adjSpectralRadius_of_not_isMinor
    (two_le_degree_intersectingC4Graph ht) hfree hmax
  have hinv_le := inv_adjSpectralRadius_le_of_max_not_isMinor
    (two_le_degree_intersectingC4Graph ht) hconn hfree hmax hx_pos hx_max heig
  obtain ⟨_, _, hLS_le, h2eL_le⟩ := hN₁ G hn_N₁ hfree hmax x hx_le hx_max heig
  let L : Finset V := Finset.univ.filter fun v ↦ ε < x v
  let S : Finset V := Finset.univ.filter fun v ↦ x v ≤ ε
  obtain ⟨hdisj_LS, hcov_LS⟩ := filter_gt_disjoint_filter_le x ε
  have hρ_ge : Real.sqrt ((t : ℝ) * ((n - t : ℕ) : ℝ)) ≤ G.adjSpectralRadius :=
    sqrt_mul_le_adjSpectralRadius_of_max_intersectingC4MinorFree ht (by omega)
      fun G' _ _ hfree' ↦ hmax G' hfree'
  have hρ_sq : (t : ℝ) * ((n : ℝ) - (t : ℝ)) ≤ G.adjSpectralRadius ^ 2 := by
    have hsq := (Real.sq_sqrt (by positivity)).symm.le.trans
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) hρ_ge 2)
    rwa [Nat.cast_sub (by omega : t ≤ n)] at hsq
  have hρ_pos : 0 < G.adjSpectralRadius :=
    lt_of_lt_of_le zero_lt_one (one_le_adjSpectralRadius_of_connected_nontrivial hconn)
  have h2eS_le : (#(G.interedges S S) : ℝ) ≤ C₁ * (n : ℝ) :=
    (card_interedges_self_le_mader_intersectingC4Graph hfree S).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_univ S) hC₁_pos.le)
  have h2eL_inter : (#(G.interedges L L) : ℝ) ≤ ε * (n : ℝ) :=
    (by exact_mod_cast (two_mul_card_induce_edgeFinset_eq_card_interedges G L).symm :
      (#(G.interedges L L) : ℝ) = 2 * (#((G.induce (L : Set V)).edgeFinset) : ℝ)).trans_le h2eL_le
  have hsum_x : G.adjSpectralRadius * ∑ v : V, x v ≤
      (#(G.interedges L L) : ℝ) + ε * (#(G.interedges S S) : ℝ) +
        (1 + ε) * (#(G.interedges L S) : ℝ) := by
    rw [← sum_degree_mul_eq_adjSpectralRadius_mul_sum heig, ← hcov_LS, Finset.sum_union hdisj_LS]
    have hL_deg : ∑ v ∈ L, (G.degree v : ℝ) * x v ≤ ∑ v ∈ L, (G.degree v : ℝ) :=
      Finset.sum_le_sum fun v _ ↦ mul_le_of_le_one_right (Nat.cast_nonneg _) (hx_le v)
    have hS_deg : ∑ v ∈ S, (G.degree v : ℝ) * x v ≤ ε * ∑ v ∈ S, (G.degree v : ℝ) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun v hv ↦ by
        linarith [mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hv).2
          (Nat.cast_nonneg (G.degree v))]
    have hdegL : (∑ v ∈ L, (G.degree v : ℝ)) =
        (#(G.interedges L L) : ℝ) + (#(G.interedges L S) : ℝ) := by
      exact_mod_cast sum_degree_mem_eq_interedges G hdisj_LS hcov_LS
    have hd := sum_degree_mem_eq_interedges (U := S) G hdisj_LS.symm
      (by rw [Finset.union_comm, hcov_LS])
    rw [card_interedges_comm_graph G S L] at hd
    have hdegS : (∑ v ∈ S, (G.degree v : ℝ)) =
        (#(G.interedges S S) : ℝ) + (#(G.interedges L S) : ℝ) := by exact_mod_cast hd
    rw [hdegS] at hS_deg; linarith
  change (1 - (C₁ + (t : ℝ) + 4) * (α + ε)) * (n : ℝ) ≤ (G.degree u : ℝ)
  by_cases hxu_pos : 0 ≤ 1 - α
  · let Nc : Finset V := Finset.univ \ G.neighborFinset u
    have hNc_card : (#Nc : ℝ) = (n : ℝ) - (G.degree u : ℝ) := by
      have h1 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset V) (G.neighborFinset u)
      rw [Finset.univ_inter, card_neighborFinset_eq_degree, Finset.card_univ] at h1
      have h1R : (#Nc : ℝ) + (G.degree u : ℝ) = (n : ℝ) := by exact_mod_cast h1
      linarith
    have hNc_x : (#Nc : ℝ) * G.adjSpectralRadius⁻¹ ≤
        (∑ v : V, x v) - G.adjSpectralRadius * x u := by
      have h1 := (by simp [Finset.sum_const, nsmul_eq_mul] :
          (#Nc : ℝ) * G.adjSpectralRadius⁻¹ = ∑ _v ∈ Nc, G.adjSpectralRadius⁻¹).trans_le
        (Finset.sum_le_sum fun v _ ↦ hinv_le v)
      have hsplit := Finset.sum_sdiff (G.neighborFinset u).subset_univ (f := x)
      rw [row_sum_eq_adjSpectralRadius_mul heig u] at hsplit; linarith
    have hm := mul_le_mul_of_nonneg_right hNc_x hρ_pos.le
    rw [mul_assoc, inv_mul_cancel₀ hρ_pos.ne', mul_one] at hm
    have hρ2_xu : (t : ℝ) * ((n : ℝ) - (t : ℝ)) * (1 - α) ≤ G.adjSpectralRadius ^ 2 * x u :=
      (mul_le_mul_of_nonneg_right hρ_sq hxu_pos).trans
        (mul_le_mul_of_nonneg_left hxu (sq_nonneg _))
    have ht2_n : (t : ℝ) ^ 2 ≤ ε * (n : ℝ) :=
      (div_le_iff₀ hε0).mp hn_t2ε |>.trans_eq (mul_comm _ _)
    have hNc_le : (#Nc : ℝ) ≤ (C₁ + (t : ℝ) + 4) * (α + ε) * (n : ℝ) := by
      have hS_b := mul_le_mul_of_nonneg_left h2eS_le hε0.le
      have hLS_b := mul_le_mul_of_nonneg_left hLS_le (by positivity : 0 ≤ 1 + ε)
      have h2 : (t : ℝ) ^ 2 * (1 - α) ≤ ε * (n : ℝ) :=
        (mul_le_of_le_one_right (sq_nonneg _) (by linarith)).trans ht2_n
      have h3 : (#Nc : ℝ) ≤
          (ε + ε * C₁ + (1 + ε) * ((t : ℝ) + ε) - (t : ℝ) * (1 - α) + ε) * (n : ℝ) := by
        dsimp [L, S, n] at hLS_b ⊢; linarith
      have hcoeff : ε + ε * C₁ + (1 + ε) * ((t : ℝ) + ε) - (t : ℝ) * (1 - α) + ε ≤
          (C₁ + (t : ℝ) + 4) * (α + ε) := by
        have hε_sq : ε ^ 2 ≤ ε := by nlinarith
        linarith [mul_nonneg hC₁_pos.le hα0]
      exact h3.trans (mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg n))
    linarith
  · push Not at hxu_pos
    have hcoeff_neg : 1 - (C₁ + (t : ℝ) + 4) * (α + ε) ≤ 0 := by
      have : 1 < α + ε := by linarith
      have : 4 ≤ C₁ + (t : ℝ) + 4 := by linarith [hC₁_pos, Nat.cast_nonneg (α := ℝ) t]
      nlinarith
    exact (mul_nonpos_of_nonpos_of_nonneg hcoeff_neg (Nat.cast_nonneg _)).trans
      (Nat.cast_nonneg _)

private lemma claim3_inductive_step {t k : ℕ} (ht : 1 ≤ t) (hkt : k < t) {C₁ C₃' ck ck1 : ℝ}
    (hC₁ : 0 < C₁) (hC₃' : 1 < C₃') (hck : 2 ≤ ck)
    (hck1 : ck1 = C₃' * (C₁ + 2 * (t : ℝ) + 3) * (ck + 1)) :
    ck < ck1 ∧ ∀ {ε : ℝ}, 0 < ε → (ck1 + 1) * ε < 1 →
      ∀ {n : ℕ}, (t : ℝ) ^ 2 / ε ≤ (n : ℝ) →
        ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
          Fintype.card V = n →
          ¬ IsMinor (intersectingC4Graph t) G →
          (∀ (G' : SimpleGraph V) [DecidableRel G'.Adj],
            ¬ IsMinor (intersectingC4Graph t) G' → G'.adjSpectralRadius ≤ G.adjSpectralRadius) →
          ∀ (x : V → ℝ), (∀ v, 0 < x v) → (∀ v, x v ≤ 1) → (∃ w, x w = 1) →
            G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x →
            (∀ {α : ℝ}, 0 ≤ α → ∀ u : V, 1 - α ≤ x u →
              (1 - C₃' * (α + ε)) * (n : ℝ) ≤ (G.degree u : ℝ)) →
            ∀ [DecidablePred fun v : V ↦ ε < x v] [DecidablePred fun v : V ↦ x v ≤ ε]
              [DecidableRel
                (G.induce ((Finset.univ.filter fun v ↦ ε < x v : Finset V) : Set V)).Adj],
              (#(Finset.univ.filter fun v ↦ ε < x v) : ℝ) ≤ ε * (n : ℝ) →
              (#(G.interedges (Finset.univ.filter fun v ↦ ε < x v)
                  (Finset.univ.filter fun v ↦ x v ≤ ε)) : ℝ) ≤ ((t : ℝ) + ε) * (n : ℝ) →
              2 * (#((G.induce
                  ((Finset.univ.filter fun v ↦ ε < x v : Finset V) : Set V)).edgeFinset) : ℝ) ≤
                ε * (n : ℝ) →
              (#(G.interedges (Finset.univ.filter fun v ↦ x v ≤ ε)
                  (Finset.univ.filter fun v ↦ x v ≤ ε)) : ℝ) ≤ C₁ * (n : ℝ) →
              ∀ U : Finset V, #U = k → U ⊆ Finset.univ.filter (fun v ↦ ε < x v) →
                (∀ v ∈ U, 1 - ck * ε ≤ x v ∧ (1 - ck * ε) * (n : ℝ) ≤ (G.degree v : ℝ)) →
                ∃ v ∉ U, v ∈ Finset.univ.filter (fun v ↦ ε < x v) ∧
                  1 - ck1 * ε ≤ x v ∧ (1 - ck1 * ε) * (n : ℝ) ≤ (G.degree v : ℝ) := by
  have hck_lt : ck < ck1 := by
    rw [hck1]
    have h1 : 1 * 3 * (ck + 1) ≤ C₃' * (C₁ + 2 * (t : ℝ) + 3) * (ck + 1) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hC₃'.le (by linarith [Nat.cast_nonneg (α := ℝ) t]) (by norm_num) (by linarith))
        (by linarith)
    linarith
  refine ⟨hck_lt, fun {ε} hε0 hε_small {n} hn_t2 {V} _ _ G _ hn_eq hfree hmax
    x hx_pos hx_le hx_max heig hclaim2 _ _ _ hL_eps hLS_le h2eL_le h2eS_le U hU_card hU_sub hU ↦ ?_⟩
  let L : Finset V := Finset.univ.filter fun v ↦ ε < x v
  let S : Finset V := Finset.univ.filter fun v ↦ x v ≤ ε
  obtain ⟨hdisj_LS, hcov_LS⟩ := filter_gt_disjoint_filter_le x ε
  have hε1 : ε < 1 := by
    have : 2 * ε ≤ (ck1 + 1) * ε := mul_le_mul_of_nonneg_right (by linarith) hε0.le
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hn_t2
  have ht2_eps : (t : ℝ) ^ 2 ≤ ε * (n : ℝ) :=
    (div_le_iff₀ hε0).mp hn_t2 |>.trans_eq (mul_comm _ _)
  obtain ⟨w, hw1⟩ := hx_max
  have hn_ge_t : t ≤ n := by
    have ht1 : (t : ℝ) * 1 ≤ (t : ℝ) ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast ht) (by positivity)
    have hlt : (t : ℝ) < (n : ℝ) := by have := mul_lt_mul_of_pos_right hε1 hn_pos; linarith
    exact_mod_cast hlt.le
  have hρ_sq : (t : ℝ) * (n : ℝ) - (t : ℝ) ^ 2 ≤ G.adjSpectralRadius ^ 2 := by
    have hρ_ge : Real.sqrt ((t : ℝ) * ((n - t : ℕ) : ℝ)) ≤ G.adjSpectralRadius := by
      subst hn_eq
      exact sqrt_mul_le_adjSpectralRadius_of_max_intersectingC4MinorFree ht hn_ge_t
        fun G' _ _ hfree' ↦ hmax G' hfree'
    have hsq := (Real.sq_sqrt (by positivity)).symm.le.trans
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) hρ_ge 2)
    rw [Nat.cast_sub hn_ge_t] at hsq; linarith
  have hρ2_sum : G.adjSpectralRadius ^ 2 * x w ≤ ∑ v : V, (G.degree v : ℝ) * x v := by
    rw [sum_degree_mul_eq_adjSpectralRadius_mul_sum heig]
    have h1 : G.adjSpectralRadius ^ 2 * x w =
        G.adjSpectralRadius * ∑ u ∈ G.neighborFinset w, x u := by
      rw [row_sum_eq_adjSpectralRadius_mul heig w]; ring
    rw [h1]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun u _ _ ↦ (hx_pos u).le)
      G.adjSpectralRadius_nonneg
  let LU : Finset V := L \ U
  have hU_LU : U ∪ LU = L := Finset.union_sdiff_of_subset hU_sub
  have hdisj_U_LU : Disjoint U LU := Finset.disjoint_sdiff
  have hsum_deg_split : ∑ v : V, (G.degree v : ℝ) * x v ≤
      ε * (#(G.interedges S S) : ℝ) + (#(G.interedges L L) : ℝ) +
        ε * (#(G.interedges L S) : ℝ) + (k : ℝ) * (n : ℝ) +
        ∑ p ∈ G.interedges LU S, x p.1 := by
    rw [← hcov_LS, Finset.sum_union hdisj_LS]
    have hS_part : ∑ v ∈ S, (G.degree v : ℝ) * x v ≤
        ε * (#(G.interedges S S) : ℝ) + ε * (#(G.interedges L S) : ℝ) := by
      have hc : S ∪ L = Finset.univ := by rw [Finset.union_comm, hcov_LS]
      have hd := sum_degree_mem_eq_interedges (U := S) G hdisj_LS.symm hc
      rw [card_interedges_comm_graph G S L] at hd
      have hdegS : (∑ v ∈ S, (G.degree v : ℝ)) =
          (#(G.interedges S S) : ℝ) + (#(G.interedges L S) : ℝ) := by exact_mod_cast hd
      calc ∑ v ∈ S, (G.degree v : ℝ) * x v
          ≤ ∑ v ∈ S, (G.degree v : ℝ) * ε := Finset.sum_le_sum fun v hv ↦
            mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hv).2 (Nat.cast_nonneg _)
        _ = ε * (#(G.interedges S S) : ℝ) + ε * (#(G.interedges L S) : ℝ) := by
            rw [← Finset.sum_mul, hdegS]; ring
    have hL_part : ∑ v ∈ L, (G.degree v : ℝ) * x v ≤
        (#(G.interedges L L) : ℝ) + (k : ℝ) * (n : ℝ) + ∑ p ∈ G.interedges LU S, x p.1 := by
      have hdeg_v : ∀ v ∈ L, (G.degree v : ℝ) =
          (#(L.filter fun z ↦ G.Adj v z) : ℝ) + (#(S.filter fun z ↦ G.Adj v z) : ℝ) :=
        fun v _ ↦ by exact_mod_cast degree_eq_card_filter_add_of_partition G hdisj_LS hcov_LS v
      rw [Finset.sum_congr rfl fun v hv ↦ by rw [hdeg_v v hv, add_mul], Finset.sum_add_distrib]
      have hLL : ∑ v ∈ L, (#(L.filter fun z ↦ G.Adj v z) : ℝ) * x v ≤
          (#(G.interedges L L) : ℝ) := by
        have heq : (#(G.interedges L L) : ℝ) =
            ∑ v ∈ L, (#(L.filter fun z ↦ G.Adj v z) : ℝ) := by
          rw [interedges_def, Finset.card_filter, Finset.sum_product]; push_cast
          exact Finset.sum_congr rfl fun v _ ↦ by rw [Finset.card_filter]; push_cast; rfl
        rw [heq]
        exact Finset.sum_le_sum fun v _ ↦ mul_le_of_le_one_right (Nat.cast_nonneg _) (hx_le v)
      have hLS_sum : ∑ v ∈ L, (#(S.filter fun z ↦ G.Adj v z) : ℝ) * x v ≤
          (k : ℝ) * (n : ℝ) + ∑ p ∈ G.interedges LU S, x p.1 := by
        rw [← hU_LU, Finset.sum_union hdisj_U_LU]
        have hUS : ∑ v ∈ U, (#(S.filter fun z ↦ G.Adj v z) : ℝ) * x v ≤ (k : ℝ) * (n : ℝ) := by
          calc ∑ v ∈ U, (#(S.filter fun z ↦ G.Adj v z) : ℝ) * x v
              ≤ ∑ _v ∈ U, (n : ℝ) := Finset.sum_le_sum fun v _ ↦ by
                have hc : (#(S.filter fun z ↦ G.Adj v z) : ℝ) ≤ (n : ℝ) := by
                  exact_mod_cast (Finset.card_le_univ _).trans_eq hn_eq
                exact (mul_le_of_le_one_right (Nat.cast_nonneg _) (hx_le v)).trans hc
            _ = (k : ℝ) * (n : ℝ) := by simp [hU_card]
        have hLUS : ∑ v ∈ LU, (#(S.filter fun z ↦ G.Adj v z) : ℝ) * x v =
            ∑ p ∈ G.interedges LU S, x p.1 := by
          rw [interedges_def, Finset.sum_filter, Finset.sum_product]
          exact Finset.sum_congr rfl fun v _ ↦ by
            change (#(S.filter fun z ↦ G.Adj v z) : ℝ) * x v =
              ∑ z ∈ S, if G.Adj v z then x v else 0
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        linarith
      linarith
    linarith
  have h2eL_inter : (#(G.interedges L L) : ℝ) ≤ ε * (n : ℝ) :=
    (by exact_mod_cast (two_mul_card_induce_edgeFinset_eq_card_interedges G L).symm :
      (#(G.interedges L L) : ℝ) = 2 * (#((G.induce (L : Set V)).edgeFinset) : ℝ)).trans_le h2eL_le
  have hsum_LUS_ge : ((t : ℝ) - (k : ℝ) - ε * (C₁ + (t : ℝ) + 2 + ε)) * (n : ℝ) ≤
      ∑ p ∈ G.interedges LU S, x p.1 := by
    rw [hw1, mul_one] at hρ2_sum
    have hS_b := mul_le_mul_of_nonneg_left h2eS_le hε0.le
    have hLS_b := mul_le_mul_of_nonneg_left hLS_le hε0.le
    dsimp [L, S] at hS_b hLS_b ⊢; linarith
  have heUS_ge : (k : ℝ) * (1 - ck * ε - ε) * (n : ℝ) ≤ (#(G.interedges U S) : ℝ) := by
    have hdegU : ∑ v ∈ U, (G.degree v : ℝ) =
        (#(G.interedges U L) : ℝ) + (#(G.interedges U S) : ℝ) := by
      exact_mod_cast sum_degree_mem_eq_interedges G hdisj_LS hcov_LS
    have hU_sum_lo : (k : ℝ) * (1 - ck * ε) * (n : ℝ) ≤ ∑ v ∈ U, (G.degree v : ℝ) :=
      (by simp [hU_card, mul_assoc] :
          (k : ℝ) * (1 - ck * ε) * (n : ℝ) = ∑ _v ∈ U, (1 - ck * ε) * (n : ℝ)).trans_le
        (Finset.sum_le_sum fun v hv ↦ (hU v hv).2)
    have hc : (#(G.interedges U L) : ℝ) ≤ (#U : ℝ) * (#L : ℝ) := by
      exact_mod_cast G.card_interedges_le_mul U L
    rw [hU_card] at hc
    have hUL_le : (#(G.interedges U L) : ℝ) ≤ (k : ℝ) * ε * (n : ℝ) :=
      hc.trans ((mul_le_mul_of_nonneg_left hL_eps (Nat.cast_nonneg k)).trans_eq (by ring))
    linarith
  have heLUS_le : (#(G.interedges LU S) : ℝ) ≤
      ((t : ℝ) + ε - (k : ℝ) * (1 - ck * ε - ε)) * (n : ℝ) := by
    have hpart : #(G.interedges L S) = #(G.interedges U S) + #(G.interedges LU S) := by
      rw [← hU_LU, ← Finset.card_union_of_disjoint (G.interedges_disjoint_left hdisj_U_LU S)]
      congr 1; ext p; simp [mem_interedges_iff, or_and_right]
    have hpartR : (#(G.interedges L S) : ℝ) =
        (#(G.interedges U S) : ℝ) + (#(G.interedges LU S) : ℝ) := by exact_mod_cast hpart
    dsimp [L, S] at hLS_le hpartR; linarith
  have hk_le : (k : ℝ) ≤ (t : ℝ) - 1 := by
    have hcast : (k : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ t)
    linarith
  have hck1_ge_factor : (C₁ + 2 * (t : ℝ) + 3) * (ck + 1) ≤ ck1 := by
    rw [hck1, mul_assoc]
    exact le_mul_of_one_le_left (mul_nonneg (by positivity) (by linarith)) hC₃'.le
  have hnum_pos : 0 < (t : ℝ) - (k : ℝ) - ε * (C₁ + (t : ℝ) + 2 + ε) := by
    have h2 : C₁ + (t : ℝ) + 2 + ε ≤ ck1 + 1 := by
      have h4 : (C₁ + 2 * (t : ℝ) + 3) * 1 ≤ (C₁ + 2 * (t : ℝ) + 3) * (ck + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith [Nat.cast_nonneg (α := ℝ) t]
    have h3 := mul_le_mul_of_nonneg_right h2 hε0.le
    linarith
  have hLUS_ne : (G.interedges LU S).Nonempty := by
    by_contra hmt; rw [Finset.not_nonempty_iff_eq_empty] at hmt
    rw [hmt, Finset.sum_empty] at hsum_LUS_ge; linarith [mul_pos hnum_pos hn_pos]
  let α1 : ℝ := (C₁ + 2 * (t : ℝ) + 2) * (ck + 1) * ε
  have hα1_le_ck1_eps : α1 ≤ ck1 * ε :=
    mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (by linarith) (by linarith)).trans hck1_ge_factor) hε0.le
  have havg : (1 - α1) * (#(G.interedges LU S) : ℝ) ≤ ∑ p ∈ G.interedges LU S, x p.1 := by
    have h1_α1 : 0 ≤ 1 - α1 := by linarith
    suffices hstep : (1 - α1) * ((t : ℝ) + ε - (k : ℝ) * (1 - ck * ε - ε)) ≤
        (t : ℝ) - (k : ℝ) - ε * (C₁ + (t : ℝ) + 2 + ε) by
      exact ((mul_le_mul_of_nonneg_left heLUS_le h1_α1).trans_eq (by ring)).trans
        ((mul_le_mul_of_nonneg_right hstep hn_pos.le).trans hsum_LUS_ge)
    set δ : ℝ := (ck + 1) * ε
    have hδ_pos : 0 < δ := mul_pos (by linarith) hε0
    rw [show α1 = (C₁ + 2 * (t : ℝ) + 2) * δ by dsimp [α1, δ]; ring,
      show 1 - ck * ε - ε = 1 - δ by dsimp [δ]; ring]
    have hid : ((t : ℝ) - (k : ℝ) - ε * (C₁ + (t : ℝ) + 2 + ε)) -
        (1 - (C₁ + 2 * (t : ℝ) + 2) * δ) * ((t : ℝ) + ε - (k : ℝ) * (1 - δ)) =
        (C₁ + 2 * (t : ℝ) + 2) * ((t : ℝ) - (k : ℝ) - 1) * δ +
          ((C₁ + (t : ℝ) + 1) * (δ - ε) + ((t : ℝ) - 1 - (k : ℝ)) * δ +
            (2 * δ - 2 * ε - ε ^ 2)) +
          (C₁ + 2 * (t : ℝ) + 2) * δ * (ε + (k : ℝ) * δ) := by ring
    have hδ_ge_3ε : 3 * ε ≤ δ := mul_le_mul_of_nonneg_right (by linarith) hε0.le
    have hε_sq : ε ^ 2 ≤ ε := by nlinarith
    have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hpos1 := mul_nonneg (mul_nonneg (by positivity : 0 ≤ C₁ + 2 * (t : ℝ) + 2)
      (by linarith : 0 ≤ (t : ℝ) - (k : ℝ) - 1)) hδ_pos.le
    have hpos2 := add_nonneg (add_nonneg (mul_nonneg (by positivity : 0 ≤ C₁ + (t : ℝ) + 1)
      (by linarith : 0 ≤ δ - ε)) (mul_nonneg (by linarith : 0 ≤ (t : ℝ) - 1 - (k : ℝ)) hδ_pos.le))
      (by linarith : 0 ≤ 2 * δ - 2 * ε - ε ^ 2)
    have hpos3 := mul_nonneg (mul_nonneg (by positivity : 0 ≤ C₁ + 2 * (t : ℝ) + 2) hδ_pos.le)
      (by positivity : 0 ≤ ε + (k : ℝ) * δ)
    linarith
  have hex_edge : ∃ p ∈ G.interedges LU S, 1 - α1 ≤ x p.1 := by
    by_contra! hall
    have hlt := Finset.sum_lt_sum_of_nonempty hLUS_ne hall
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm] at hlt; linarith
  obtain ⟨⟨v, _⟩, hp_mem, hv_x⟩ := hex_edge
  obtain ⟨_, hv_notU⟩ := Finset.mem_sdiff.mp (G.mk_mem_interedges_iff.mp hp_mem).1
  have hv_deg := hclaim2 (by dsimp [α1]; positivity) v hv_x
  have hα1_le_ck1 : C₃' * (α1 + ε) ≤ ck1 * ε := by
    rw [hck1]; dsimp [α1]
    have hle : (C₁ + 2 * (t : ℝ) + 2) * (ck + 1) + 1 ≤ (C₁ + 2 * (t : ℝ) + 3) * (ck + 1) := by
      linarith
    exact (by ring : C₃' * ((C₁ + 2 * (t : ℝ) + 2) * (ck + 1) * ε + ε) =
        C₃' * ((C₁ + 2 * (t : ℝ) + 2) * (ck + 1) + 1) * ε).trans_le
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by linarith)) hε0.le).trans_eq
        (by ring))
  refine ⟨v, hv_notU, Finset.mem_filter.mpr ⟨Finset.mem_univ v, by linarith⟩, by linarith,
    (mul_le_mul_of_nonneg_right (by linarith) hn_pos.le).trans hv_deg⟩

/-- For `1 ≤ t`, there exists `C₄' > 0` independent of `ε` and `|V|` such that for every `0 < ε`
with `(C₄' + 1) * ε < 1`, on sufficiently large vertex sets `V`, any spectral-extremal
$Q_t$-minor-free graph `G` with normalized positive Perron eigenvector `x` admits a subset
`A ⊆ {v | ε < x v}` of cardinality `t` with `1 - C₄' * ε ≤ x v` and
`(1 - C₄' * ε) * |V| ≤ G.degree v` for every `v ∈ A`. -/
theorem intersectingC4MinorFree_claim3_exists_high_degree_set {t : ℕ} (ht : 1 ≤ t) :
    ∃ C₄' : ℝ, 0 < C₄' ∧ ∀ {ε : ℝ}, 0 < ε → (C₄' + 1) * ε < 1 →
      ∃ N₃ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        N₃ ≤ Fintype.card V → ¬ IsMinor (intersectingC4Graph t) G →
        (∀ (G' : SimpleGraph V) [DecidableRel G'.Adj],
          ¬ IsMinor (intersectingC4Graph t) G' → G'.adjSpectralRadius ≤ G.adjSpectralRadius) →
        ∀ (x : V → ℝ), (∀ v, 0 < x v) → (∀ v, x v ≤ 1) → (∃ w, x w = 1) →
          G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x →
          ∀ [DecidablePred fun v : V ↦ ε < x v],
            ∃ A : Finset V, #A = t ∧ A ⊆ Finset.univ.filter (fun v ↦ ε < x v) ∧
              ∀ v ∈ A, 1 - C₄' * ε ≤ x v ∧
                (1 - C₄' * ε) * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ) := by
  obtain ⟨C₃'_raw, _, hclaim2_raw⟩ := intersectingC4MinorFree_claim2_degree_ge.{u} ht
  let C₃' : ℝ := max C₃'_raw 2
  have hC₃' : 1 < C₃' := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  let C₁ : ℝ := 2 * (2 : ℝ) ^ (3 * t + 1)
  have hC₁_pos : 0 < C₁ := by positivity
  let stepFn : ℝ → ℝ := fun c ↦ C₃' * (C₁ + 2 * (t : ℝ) + 3) * (c + 1)
  let cSeq : ℕ → ℝ := fun k ↦ stepFn^[k] C₃'
  have hcSeq_succ : ∀ k, cSeq (k + 1) = C₃' * (C₁ + 2 * (t : ℝ) + 3) * (cSeq k + 1) :=
    fun k ↦ Function.iterate_succ_apply' stepFn k C₃'
  have hcSeq_ge2 : ∀ k, 2 ≤ cSeq k := fun k ↦ by
    induction k with
    | zero => exact le_max_right _ _
    | succ k ih =>
      rw [hcSeq_succ k]
      linarith [mul_le_mul (mul_le_mul hC₃'.le
        (by linarith [Nat.cast_nonneg (α := ℝ) t] : (3 : ℝ) ≤ C₁ + 2 * (t : ℝ) + 3)
        (by norm_num) (by linarith)) (by linarith : (3 : ℝ) ≤ cSeq k + 1) (by norm_num)
        (by positivity)]
  have hcSeq_mono : ∀ {i j}, i ≤ j → cSeq i ≤ cSeq j := fun {i j} hij ↦ by
    induction hij with
    | refl => exact le_rfl
    | @step m _ ih =>
      refine ih.trans ?_; change cSeq m ≤ cSeq (m + 1); rw [hcSeq_succ m]
      have hm := hcSeq_ge2 m
      linarith [mul_le_mul_of_nonneg_right (mul_le_mul hC₃'.le
        (by linarith [Nat.cast_nonneg (α := ℝ) t] : (3 : ℝ) ≤ C₁ + 2 * (t : ℝ) + 3)
        (by norm_num) (by linarith)) (by linarith : 0 ≤ cSeq m + 1)]
  let C₄' : ℝ := cSeq (t - 1)
  refine ⟨C₄', lt_of_lt_of_le (by norm_num) (hcSeq_ge2 (t - 1)), fun {ε} hε0 hε_small ↦ ?_⟩
  have hε1 : ε < 1 := by
    have := hcSeq_ge2 (t - 1)
    linarith [mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ C₄' + 1) hε0.le]
  obtain ⟨N₁, hN₁⟩ := intersectingC4MinorFree_claim1_bounds.{u} ht hε0 hε1
  obtain ⟨N₂, hN₂⟩ := hclaim2_raw hε0 hε1
  let K_L_eps : ℝ := (2 * C₁ / (ε ^ 2 * Real.sqrt t)) ^ 2
  refine ⟨max (max N₁ N₂) (max ⌈(t : ℝ) ^ 2 / ε⌉₊ ⌈K_L_eps⌉₊),
    fun {V} _ _ G _ hN hfree hmax x hx_pos hx_le hx_max heig _ ↦ ?_⟩
  classical
  let n : ℕ := Fintype.card V
  have hn_N₁ : N₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hn_N₂ : N₂ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hn_t2 : (t : ℝ) ^ 2 / ε ≤ (n : ℝ) := (Nat.le_ceil _).trans
    (by exact_mod_cast ((le_max_left _ _).trans ((le_max_right _ _).trans hN)))
  have hn_KL : K_L_eps ≤ (n : ℝ) := (Nat.le_ceil _).trans
    (by exact_mod_cast ((le_max_right _ _).trans ((le_max_right _ _).trans hN)))
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hn_t2
  have hn_1 : 1 ≤ n := by
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    have htn := ((div_le_iff₀ hε0).mp hn_t2).trans_eq (mul_comm _ _)
    exact_mod_cast (by nlinarith [mul_lt_mul_of_pos_right hε1 hn_pos] : (1 : ℝ) < (n : ℝ)).le
  obtain ⟨_, hL_bound, hLS_le, h2eL_le⟩ := hN₁ G hn_N₁ hfree hmax x hx_le hx_max heig
  have hL_eps := hL_bound.trans (mul_sqrt_div_le_of_sq_le (by positivity) hε0 ht hn_1 hn_KL)
  let S : Finset V := Finset.univ.filter fun v ↦ x v ≤ ε
  have h2eS_le : (#(G.interedges S S) : ℝ) ≤ C₁ * (n : ℝ) :=
    (card_interedges_self_le_mader_intersectingC4Graph hfree S).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_univ S) hC₁_pos.le)
  have hclaim2_G : ∀ {α : ℝ}, 0 ≤ α → ∀ u : V, 1 - α ≤ x u →
      (1 - C₃' * (α + ε)) * (n : ℝ) ≤ (G.degree u : ℝ) := fun {α} hα u hxu ↦
    (mul_le_mul_of_nonneg_right
      (by linarith [mul_le_mul_of_nonneg_right (le_max_left C₃'_raw 2) (by positivity : 0 ≤ α + ε)])
      hn_pos.le).trans (hN₂ G hn_N₂ hfree hmax x hx_pos hx_le hx_max heig hα u hxu)
  have hind : ∀ m : ℕ, m < t →
      ∃ U : Finset V, #U = m + 1 ∧ U ⊆ Finset.univ.filter (fun v ↦ ε < x v) ∧
        ∀ v ∈ U, 1 - cSeq m * ε ≤ x v ∧ (1 - cSeq m * ε) * (n : ℝ) ≤ (G.degree v : ℝ) := by
    intro m hm; induction m with
    | zero =>
      obtain ⟨w, hw1⟩ := hx_max
      have hw_deg := hclaim2_G le_rfl w (by linarith)
      refine ⟨{w}, Finset.card_singleton w, fun v hv ↦ ?_, fun v hv ↦ ?_⟩
      · rw [Finset.mem_singleton.mp hv]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, by linarith⟩
      · rw [Finset.mem_singleton.mp hv]
        change 1 - C₃' * ε ≤ x w ∧ (1 - C₃' * ε) * (n : ℝ) ≤ (G.degree w : ℝ)
        exact ⟨by linarith [mul_pos (zero_lt_one.trans hC₃') hε0], by simpa using hw_deg⟩
    | succ m ih =>
      obtain ⟨U, hU_card, hU_sub, hU_prop⟩ := ih (Nat.lt_of_succ_lt hm)
      have hm1_le : cSeq (m + 1) ≤ C₄' := hcSeq_mono (by omega : m + 1 ≤ t - 1)
      have hε_m1 : (cSeq (m + 1) + 1) * ε < 1 :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith) hε0.le) hε_small
      obtain ⟨v, hv_notU, hv_L, hv_x, hv_deg⟩ :=
        (claim3_inductive_step.{u} ht (k := m + 1) hm hC₁_pos hC₃' (hcSeq_ge2 m)
          (hcSeq_succ m)).2 hε0 hε_m1 hn_t2 G rfl hfree hmax x hx_pos hx_le hx_max heig
          hclaim2_G hL_eps hLS_le h2eL_le h2eS_le U hU_card hU_sub hU_prop
      have hm_eps : cSeq m * ε ≤ cSeq (m + 1) * ε :=
        mul_le_mul_of_nonneg_right (hcSeq_mono (Nat.le_succ m)) hε0.le
      refine ⟨insert v U, by rw [Finset.card_insert_of_notMem hv_notU, hU_card],
        Finset.insert_subset hv_L hU_sub, fun z hz ↦ (Finset.mem_insert.mp hz).elim
          (fun h ↦ h ▸ ⟨hv_x, hv_deg⟩) fun hzU ↦ ⟨by linarith [(hU_prop z hzU).1],
            (mul_le_mul_of_nonneg_right (by linarith) hn_pos.le).trans (hU_prop z hzU).2⟩⟩
  obtain ⟨A, hA_card, hA_sub, hA_prop⟩ := hind (t - 1) (by omega)
  rw [Nat.sub_add_cancel ht] at hA_card
  exact ⟨A, hA_card, fun v hv ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ v, (Finset.mem_filter.mp (hA_sub hv)).2⟩, hA_prop⟩

end Claims1To3

/-! ### 3. Section 6 Claims 4–7: Clique Core, Eigenvector Decay, and Matching Complement -/

section Claims4To7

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

/-- If `G` maximizes `adjSpectralRadius` among $Q_t$-minor-free graphs (`1 ≤ t`), `A` has
cardinality `t`, every `v ∈ A` has degree at least `(1 - δ₀) * |V|`, and
`3 * t + 1 ≤ (1 - 3 * t * δ₀) * |V|`, then `A` is a clique in `G`. -/
theorem intersectingC4MinorFree_claim4_isClique {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t) (hfree : ¬ IsMinor (intersectingC4Graph t) G)
    (hmax : ∀ (G' : SimpleGraph V) [DecidableRel G'.Adj],
      ¬ IsMinor (intersectingC4Graph t) G' → G'.adjSpectralRadius ≤ G.adjSpectralRadius)
    {A : Finset V} (hA : #A = t) {δ₀ : ℝ}
    (hdeg : ∀ v ∈ A, (1 - δ₀) * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ))
    (h_ge : ((3 * t + 1 : ℕ) : ℝ) ≤ (1 - 3 * (t : ℝ) * δ₀) * (Fintype.card V : ℝ)) :
    G.IsClique (A : Set V) := by
  classical
  obtain ⟨hdisj, hB_lo, _⟩ := card_common_neighbors_ge G hA hdeg
  have hsup_free := not_isMinor_intersectingC4Graph_sup_cliqueOn ht hdisj hA
    (fun a ha b hb ↦ (Finset.mem_filter.mp hb).2 a ha) hB_lo (by simpa [mul_assoc] using h_ge) hfree
  have _ : Nonempty V := by
    by_contra hE; rw [not_nonempty_iff] at hE
    rw [Fintype.card_eq_zero, Nat.cast_zero, mul_zero] at h_ge
    linarith [show (0 : ℝ) < ((3 * t + 1 : ℕ) : ℝ) by positivity]
  have hconn := connected_of_max_adjSpectralRadius_of_not_isMinor
    (two_le_degree_intersectingC4Graph ht) hfree hmax
  intro u hu v hv huv; by_contra hnadj
  have hlt : G < G ⊔ cliqueOn (A : Set V) := lt_of_le_of_ne le_sup_left fun heq ↦
    hnadj (heq.symm ▸ (sup_adj G _ u v).mpr (Or.inr ⟨huv, hu, hv⟩))
  linarith [hconn.adjSpectralRadius_lt_of_lt_left hlt, hmax (G ⊔ cliqueOn (A : Set V)) hsup_free]

/-- For `1 ≤ t`, `C₁ = 2 * 2^(3t + 1)`, and `A` of cardinality `t` with
`(1 - δ₀) * |V| ≤ G.degree v` for all `v ∈ A`, if `δ₀` is sufficiently small and `|V|` is
sufficiently large, then every vertex `v ∉ A` of a spectral-extremal $Q_t$-minor-free graph `G`
satisfies `x v ≤ 1 / (C₁ + 3)`. -/
theorem intersectingC4MinorFree_claim5_eigenvector_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t)
    (hfree : ¬ IsMinor (intersectingC4Graph t) G)
    (hmax : ∀ (G' : SimpleGraph V) [DecidableRel G'.Adj],
      ¬ IsMinor (intersectingC4Graph t) G' → G'.adjSpectralRadius ≤ G.adjSpectralRadius)
    {x : V → ℝ} (hx_pos : ∀ v, 0 < x v) (hx_le : ∀ v, x v ≤ 1)
    (heig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    {A : Finset V} (hA : #A = t) {δ₀ : ℝ}
    (hdeg : ∀ v ∈ A, (1 - δ₀) * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ))
    (hδ_small : (2 * (2 : ℝ) ^ (3 * t + 1) + (t : ℝ) + 1) * δ₀ *
        (2 * (2 : ℝ) ^ (3 * t + 1) + 3) ≤ 1 / 4)
    (hN_large : 4 * ((t : ℝ) + 1) ^ 2 * (2 * (2 : ℝ) ^ (3 * t + 1) + 3) ^ 2 ≤
        (t : ℝ) * ((Fintype.card V : ℝ) - (t : ℝ)) ∧
      2 * (t : ℝ) ≤ (Fintype.card V : ℝ) ∧
      ((2 * t + 1 : ℕ) : ℝ) ≤ (1 - (t : ℝ) * δ₀) * (Fintype.card V : ℝ)) :
    ∀ v ∉ A, x v ≤ 1 / (2 * (2 : ℝ) ^ (3 * t + 1) + 3) := by
  classical
  let C₁ : ℝ := 2 * (2 : ℝ) ^ (3 * t + 1)
  let n : ℕ := Fintype.card V
  have hn_2t : 2 * t ≤ n := by exact_mod_cast hN_large.2.1
  let B : Finset V := Finset.univ.filter fun u ↦ ∀ a ∈ A, G.Adj a u
  let R : Finset V := Finset.univ \ (A ∪ B)
  obtain ⟨hdisj_AB, hB_lo, hR_le⟩ := card_common_neighbors_ge G hA hdeg
  have hK : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b := fun a ha b hb ↦ (Finset.mem_filter.mp hb).2 a ha
  have hB_ge : 2 * t + 1 ≤ #B := by exact_mod_cast hN_large.2.2.trans hB_lo
  have hAB_R_disj : Disjoint (A ∪ B) R := Finset.disjoint_sdiff
  have hAB_R_cov : (A ∪ B) ∪ R = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
  have hnbr_AB : ∀ v ∉ A, #((A ∪ B).filter fun u ↦ G.Adj v u) ≤ t + 1 := fun v hvA ↦ by
    rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj_AB)]
    by_cases hvB : v ∈ B
    · have hA_le : #(A.filter fun u ↦ G.Adj v u) ≤ t := (Finset.card_filter_le _ _).trans_eq hA
      have hB_le := card_filter_adj_le_one_of_not_isMinor_intersectingC4Graph ht hdisj_AB hA hK
        hB_ge hfree hvB
      omega
    · have hvR : v ∈ R := Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ v, fun hm ↦ (Finset.mem_union.mp hm).elim hvA hvB⟩
      have hA_lt : #(A.filter fun u ↦ G.Adj v u) < t := by
        rw [← hA]; refine Finset.card_lt_card ⟨Finset.filter_subset _ A, fun hsub ↦ hvB ?_⟩
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ v, fun a ha ↦ (Finset.mem_filter.mp (hsub ha)).2.symm⟩
      have hB_le := card_filter_adj_le_two_of_not_isMinor_intersectingC4Graph ht hdisj_AB hA hK
        hB_ge hfree hvR
      omega
  have hρ_ge : Real.sqrt ((t : ℝ) * ((n - t : ℕ) : ℝ)) ≤ G.adjSpectralRadius :=
    sqrt_mul_le_adjSpectralRadius_of_max_intersectingC4MinorFree ht (by omega)
      fun G' _ _ hfree' ↦ hmax G' hfree'
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hnt_pos : (0 : ℝ) < ((n - t : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - t)
  have hρ_pos : 0 < G.adjSpectralRadius :=
    lt_of_lt_of_le (Real.sqrt_pos.mpr (mul_pos ht_pos hnt_pos)) hρ_ge
  have hsum_R : ∑ v ∈ R, x v ≤ (C₁ + (t : ℝ) + 1) * (#R : ℝ) / G.adjSpectralRadius := by
    rw [le_div_iff₀ hρ_pos, mul_comm _ G.adjSpectralRadius, Finset.mul_sum]
    have hlhs : ∑ v ∈ R, G.adjSpectralRadius * x v ≤ ∑ v ∈ R, (G.degree v : ℝ) :=
      Finset.sum_le_sum fun v _ ↦ by
        rw [← row_sum_eq_adjSpectralRadius_mul heig v]
        exact (Finset.sum_le_sum fun u _ ↦ hx_le u).trans_eq
          (by simp [card_neighborFinset_eq_degree])
    have hdegR : (∑ v ∈ R, (G.degree v : ℝ)) =
        (#(G.interedges R (A ∪ B)) : ℝ) + (#(G.interedges R R) : ℝ) := by
      exact_mod_cast sum_degree_mem_eq_interedges G hAB_R_disj hAB_R_cov
    have hRR : (#(G.interedges R R) : ℝ) ≤ C₁ * (#R : ℝ) :=
      card_interedges_self_le_mader_intersectingC4Graph hfree R
    have hRAB : (#(G.interedges R (A ∪ B)) : ℝ) ≤ ((t : ℝ) + 1) * (#R : ℝ) := by
      have heq : #(G.interedges R (A ∪ B)) = ∑ v ∈ R, #((A ∪ B).filter fun u ↦ G.Adj v u) := by
        rw [interedges_def, Finset.card_filter, Finset.sum_product]
        exact Finset.sum_congr rfl fun _ _ ↦ (Finset.card_filter _ (A ∪ B)).symm
      have hle : #(G.interedges R (A ∪ B)) ≤ ∑ _v ∈ R, (t + 1) := by
        rw [heq]; exact Finset.sum_le_sum fun v hvR ↦
          hnbr_AB v fun hvA ↦ (Finset.mem_sdiff.mp hvR).2 (Finset.mem_union_left B hvA)
      rw [Finset.sum_const, smul_eq_mul, mul_comm] at hle; exact_mod_cast hle
    linarith
  intro v hvA
  have hrow_v : G.adjSpectralRadius * x v ≤ ((t : ℝ) + 1) + ∑ u ∈ R, x u := by
    rw [← row_sum_eq_adjSpectralRadius_mul heig v]
    have hpart : G.neighborFinset v =
        ((A ∪ B).filter fun u ↦ G.Adj v u) ∪ (R.filter fun u ↦ G.Adj v u) := by
      ext u; simp only [mem_neighborFinset, Finset.mem_union, Finset.mem_filter]
      refine ⟨fun hadj ↦ ?_, fun h ↦ h.elim And.right And.right⟩
      rcases Finset.mem_union.mp (hAB_R_cov.symm ▸ Finset.mem_univ u) with h1 | h2
      · exact Or.inl ⟨Finset.mem_union.mp h1, hadj⟩
      · exact Or.inr ⟨h2, hadj⟩
    rw [hpart, Finset.sum_union (Finset.disjoint_filter_filter hAB_R_disj)]
    have h1a : ∑ u ∈ (A ∪ B).filter (fun u ↦ G.Adj v u), x u ≤
        (#((A ∪ B).filter fun u ↦ G.Adj v u) : ℝ) :=
      (Finset.sum_le_sum fun u _ ↦ hx_le u).trans_eq (by simp)
    have h1b : (#((A ∪ B).filter fun u ↦ G.Adj v u) : ℝ) ≤ (t : ℝ) + 1 := by
      exact_mod_cast hnbr_AB v hvA
    linarith [Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset (fun u ↦ G.Adj v u) R)
      fun u _ _ ↦ (hx_pos u).le]
  have hxv_bound : x v ≤ ((t : ℝ) + 1) / G.adjSpectralRadius +
      (C₁ + (t : ℝ) + 1) * (#R : ℝ) / G.adjSpectralRadius ^ 2 := by
    have h2 := (le_div_iff₀ hρ_pos).mpr
      (by linarith : x v * G.adjSpectralRadius ≤
        ((t : ℝ) + 1) + (C₁ + (t : ℝ) + 1) * (#R : ℝ) / G.adjSpectralRadius)
    rwa [add_div, div_div, ← sq] at h2
  have hterm1 : ((t : ℝ) + 1) / G.adjSpectralRadius ≤ 1 / (2 * (C₁ + 3)) := by
    have hsq : (2 * ((t : ℝ) + 1) * (C₁ + 3)) ^ 2 ≤ (t : ℝ) * ((n - t : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : t ≤ n)]
      exact (by ring : (2 * ((t : ℝ) + 1) * (C₁ + 3)) ^ 2 =
        4 * ((t : ℝ) + 1) ^ 2 * (C₁ + 3) ^ 2).trans_le hN_large.1
    rw [div_le_div_iff₀ hρ_pos (by positivity)]
    linarith [((Real.sqrt_sq (by positivity)).symm.le.trans (Real.sqrt_le_sqrt hsq)).trans hρ_ge]
  have hterm2 : (C₁ + (t : ℝ) + 1) * (#R : ℝ) / G.adjSpectralRadius ^ 2 ≤ 1 / (2 * (C₁ + 3)) := by
    have hρ_sq : (t : ℝ) * ((n - t : ℕ) : ℝ) ≤ G.adjSpectralRadius ^ 2 :=
      (Real.sq_sqrt (by positivity)).symm.le.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) hρ_ge 2)
    have hn_le_2nt : (n : ℝ) ≤ 2 * ((n - t : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n ≤ 2 * (n - t))
    rw [div_le_div_iff₀ (sq_pos_of_pos hρ_pos) (by positivity), one_mul]
    exact ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR_le (by positivity))
        (by positivity)).trans_eq (by ring :
          (C₁ + (t : ℝ) + 1) * ((t : ℝ) * δ₀ * (n : ℝ)) * (2 * (C₁ + 3)) =
            2 * ((C₁ + (t : ℝ) + 1) * δ₀ * (C₁ + 3)) * ((t : ℝ) * (n : ℝ)))).trans
      (((mul_le_mul (mul_le_mul_of_nonneg_left hδ_small zero_le_two)
          (mul_le_mul_of_nonneg_left hn_le_2nt ht_pos.le) (by positivity) (by norm_num)).trans_eq
        (by ring : 2 * (1 / 4) * ((t : ℝ) * (2 * ((n - t : ℕ) : ℝ))) =
          (t : ℝ) * ((n - t : ℕ) : ℝ))).trans hρ_sq)
  have hsum_halves : 1 / (2 * (C₁ + 3)) + 1 / (2 * (C₁ + 3)) = 1 / (C₁ + 3) := by
    have : C₁ + 3 ≠ 0 := by dsimp [C₁]; positivity
    field_simp; ring
  exact (hxv_bound.trans (add_le_add hterm1 hterm2)).trans_eq hsum_halves

/-- If `G` is $Q_t$-minor-free (`1 ≤ t`), `#A = t`, and `B = {u | ∀ a ∈ A, G.Adj a u}` has
cardinality at least `2 * t + 1`, then every vertex in `G.induce (B : Set V)` has degree `≤ 1`. -/
theorem intersectingC4MinorFree_claim6_degree_induce_le_one {V : Type*} {G : SimpleGraph V}
    {t : ℕ} (ht : 1 ≤ t) (hfree : ¬ IsMinor (intersectingC4Graph t) G)
    {A B : Finset V} (hA : #A = t)
    (hB_def : ∀ u, u ∈ B ↔ ∀ a ∈ A, G.Adj a u) (hB : 2 * t + 1 ≤ #B)
    [Fintype (B : Set V)] [DecidableRel (G.induce (B : Set V)).Adj] (v : (B : Set V)) :
    (G.induce (B : Set V)).degree v ≤ 1 := by
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun a haA haB ↦
    G.loopless.irrefl a ((hB_def a).mp haB a haA)
  exact degree_induce_le_one_of_not_isMinor_intersectingC4Graph ht hdisj hA
    (fun a ha b hb ↦ (hB_def b).mp hb a ha) hB hfree v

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

/-- For a spectral-extremal $Q_t$-minor-free graph `G` (`1 ≤ t`) with positive Perron eigenvector
`x`, clique `A` (`#A = t`), and common neighborhood `B` (`2 * t + 1 ≤ #B`), if `1 - α_A ≤ x a` on
`A`, `x v ≤ 1 / (C₁ + 3)` outside `A`, and `α_A + (C₁ + 2) / (C₁ + 3) < 1` (`C₁ = 2 * 2^(3t + 1)`),
then `Finset.univ \ (A ∪ B) = ∅` and every `v ∈ A` has degree `Fintype.card V - 1`. -/
theorem intersectingC4MinorFree_claim7_sdiff_eq_empty_and_degree_eq {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t)
    (hfree : ¬ IsMinor (intersectingC4Graph t) G)
    (hmax : ∀ (G' : SimpleGraph V) [DecidableRel G'.Adj],
      ¬ IsMinor (intersectingC4Graph t) G' → G'.adjSpectralRadius ≤ G.adjSpectralRadius)
    {x : V → ℝ} (hx_pos : ∀ v, 0 < x v)
    (heig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    {A : Finset V} (hA : #A = t) (hclique : G.IsClique (A : Set V))
    {α_A : ℝ} (hxA : ∀ a ∈ A, 1 - α_A ≤ x a)
    (hx_notA : ∀ v ∉ A, x v ≤ 1 / (2 * (2 : ℝ) ^ (3 * t + 1) + 3))
    (hB_ge : 2 * t + 1 ≤ #(Finset.univ.filter fun u ↦ ∀ a ∈ A, G.Adj a u))
    (hα_small : α_A + (2 * (2 : ℝ) ^ (3 * t + 1) + 2) / (2 * (2 : ℝ) ^ (3 * t + 1) + 3) < 1) :
    Finset.univ \ (A ∪ Finset.univ.filter (fun u ↦ ∀ a ∈ A, G.Adj a u)) = ∅ ∧
      ∀ v ∈ A, G.degree v = Fintype.card V - 1 := by
  classical
  let B : Finset V := Finset.univ.filter fun u ↦ ∀ a ∈ A, G.Adj a u
  let R : Finset V := Finset.univ \ (A ∪ B)
  let C₁_nat : ℕ := 2 * 2 ^ (3 * t + 1)
  let C₁ : ℝ := 2 * (2 : ℝ) ^ (3 * t + 1)
  have hC₁_eq : (C₁_nat : ℝ) = C₁ := by push_cast [C₁_nat, C₁]; rfl
  have hdisj_AB : Disjoint A B := Finset.disjoint_left.mpr fun a haA haB ↦
    G.loopless.irrefl a ((Finset.mem_filter.mp haB).2 a haA)
  have hK : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b := fun a ha b hb ↦ (Finset.mem_filter.mp hb).2 a ha
  have hR_empty : R = ∅ := by
    by_contra hR_ne
    obtain ⟨ord, hinj, hord_lt⟩ := exists_ordering_forward_neighbors_lt_of_not_isMinor hfree R
    rw [natCard_intersectingC4Graph_verts] at hord_lt
    let G_star : SimpleGraph V :=
      ⟨fun u v ↦ u ≠ v ∧ ((G.Adj u v ∧ u ∉ R ∧ v ∉ R) ∨ (u ∈ R ∧ v ∈ A) ∨ (v ∈ R ∧ u ∈ A)),
        ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by tauto⟩⟩, ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩⟩
    have hAc_eq : Finset.univ \ A = B ∪ R := by
      ext u; simp only [R, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
      exact ⟨fun huA ↦ if huB : u ∈ B then Or.inl huB else Or.inr fun hm ↦ hm.elim huA huB,
        fun h huA ↦ h.elim (Finset.disjoint_left.mp hdisj_AB huA) fun huR ↦ huR (Or.inl huA)⟩
    have hG_star_deg : ∀ u : ((Finset.univ \ A : Finset V) : Set V),
        ∀ [Fintype ((Finset.univ \ A : Finset V) : Set V)]
          [DecidableRel (G_star.induce ((Finset.univ \ A : Finset V) : Set V)).Adj],
          (G_star.induce ((Finset.univ \ A : Finset V) : Set V)).degree u ≤ 1 := by
      intro u _ _; rw [← card_neighborFinset_eq_degree]
      refine Finset.card_le_one.mpr fun w₁ hw₁ w₂ hw₂ ↦ Subtype.ext ?_
      rw [mem_neighborFinset] at hw₁ hw₂
      rcases hw₁.2 with ⟨hg₁, huR, hw₁R⟩ | ⟨_, hw₁A⟩ | ⟨_, huA⟩
      · rcases hw₂.2 with ⟨hg₂, _, hw₂R⟩ | ⟨_, hw₂A⟩ | ⟨_, huA⟩
        · exact eq_of_adj_of_adj_mem_of_not_isMinor_intersectingC4Graph ht hdisj_AB hA hK
            hB_ge hfree ((Finset.mem_union.mp (hAc_eq ▸ w₁.2)).resolve_right hw₁R)
            ((Finset.mem_union.mp (hAc_eq ▸ u.2)).resolve_right huR)
            ((Finset.mem_union.mp (hAc_eq ▸ w₂.2)).resolve_right hw₂R) hg₁.symm hg₂
        · exact False.elim ((Finset.mem_sdiff.mp w₂.2).2 hw₂A)
        · exact False.elim ((Finset.mem_sdiff.mp u.2).2 huA)
      · exact False.elim ((Finset.mem_sdiff.mp w₁.2).2 hw₁A)
      · exact False.elim ((Finset.mem_sdiff.mp u.2).2 huA)
    obtain ⟨e, he_hom⟩ := exists_hom_joinMatchingGraph_of_degree_le_one hA hG_star_deg
    have hG_star_free : ¬ IsMinor (intersectingC4Graph t) G_star := fun hm ↦
      not_isMinor_intersectingC4Graph_joinMatchingGraph ht
        (hm.trans (IsMinor.of_injective_of_adj e.injective fun u v huv ↦ he_hom u v huv))
    let f : Sym2 V → ℝ := Sym2.lift ⟨fun a b ↦ x a * x b, fun _ _ ↦ mul_comm _ _⟩
    have hf_nn : ∀ e₀ : Sym2 V, 0 ≤ f e₀ := fun e₀ ↦ by
      induction e₀ using Sym2.ind with | _ a b => exact mul_nonneg (hx_pos a).le (hx_pos b).le
    have hmiss : ∀ z ∈ R, ∃ a ∈ A, ¬ G.Adj z a := fun z hzR ↦ by
      by_contra! hall
      exact (Finset.mem_sdiff.mp hzR).2 (Finset.mem_union_right A
        (Finset.mem_filter.mpr ⟨Finset.mem_univ z, fun a ha ↦ (hall a ha).symm⟩))
    let pickA : V → V := fun z ↦ if hz : z ∈ R then (hmiss z hz).choose else z
    have hpickA : ∀ z (hz : z ∈ R), pickA z ∈ A ∧ ¬ G.Adj z (pickA z) := fun z hz ↦ by
      simp only [pickA, hz, ↓reduceDIte]; exact (hmiss z hz).choose_spec
    have hadd_ge : (1 - α_A) * (∑ z ∈ R, x z) ≤
        ∑ e₀ ∈ G_star.edgeFinset \ G.edgeFinset, f e₀ := by
      let imgA : Finset (Sym2 V) := R.image fun z ↦ s(z, pickA z)
      have himg_sub : imgA ⊆ G_star.edgeFinset \ G.edgeFinset := fun e₀ he₀ ↦ by
        obtain ⟨z, hzR, rfl⟩ := Finset.mem_image.mp he₀
        obtain ⟨haA, hnadj⟩ := hpickA z hzR
        have hza_ne : z ≠ pickA z := fun heq ↦
          (Finset.mem_sdiff.mp hzR).2 (Finset.mem_union_left B (heq ▸ haA))
        exact Finset.mem_sdiff.mpr ⟨G_star.mem_edgeFinset.mpr
          (G_star.mem_edgeSet.mpr ⟨hza_ne, Or.inr (Or.inl ⟨hzR, haA⟩)⟩),
          by rw [G.mem_edgeFinset, G.mem_edgeSet]; exact hnadj⟩
      have hinj_img : Set.InjOn (fun z ↦ s(z, pickA z)) (R : Set V) := fun z₁ hz₁ z₂ hz₂ heq ↦ by
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact h1
        · exact False.elim ((Finset.mem_sdiff.mp hz₁).2
            (Finset.mem_union_left B (h1 ▸ (hpickA z₂ hz₂).1)))
      refine (Finset.mul_sum _ _ _).trans_le ((Finset.sum_le_sum fun z hzR ↦ ?_).trans
        ((Finset.sum_image hinj_img).symm.trans_le
          (Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun e₀ _ _ ↦ hf_nn e₀)))
      change (1 - α_A) * x z ≤ x z * x (pickA z); rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (hxA _ (hpickA z hzR).1) (hx_pos z).le
    let delRR : Finset (Sym2 V) := R.biUnion fun z ↦
      (R.filter fun u ↦ G.Adj z u ∧ ord z < ord u).image fun u ↦ s(z, u)
    let delRB : Finset (Sym2 V) := R.biUnion fun z ↦
      (B.filter fun b ↦ G.Adj z b).image fun b ↦ s(z, b)
    have hdel_sub : G.edgeFinset \ G_star.edgeFinset ⊆ delRR ∪ delRB := fun e₀ he₀ ↦ by
      induction e₀ using Sym2.ind with | _ u v =>
      obtain ⟨hG_mem, hnG_star⟩ := Finset.mem_sdiff.mp he₀
      have hadj : G.Adj u v := G.mem_edgeSet.mp (G.mem_edgeFinset.mp hG_mem)
      have hhitR : u ∈ R ∨ v ∈ R := by
        by_contra! hnoR
        exact hnG_star (G_star.mem_edgeFinset.mpr
          (G_star.mem_edgeSet.mpr ⟨hadj.ne, Or.inl ⟨hadj, hnoR.1, hnoR.2⟩⟩))
      have hnotA : ¬ (u ∈ R ∧ v ∈ A) ∧ ¬ (v ∈ R ∧ u ∈ A) :=
        ⟨fun h ↦ hnG_star (G_star.mem_edgeFinset.mpr
          (G_star.mem_edgeSet.mpr ⟨hadj.ne, Or.inr (Or.inl h)⟩)),
         fun h ↦ hnG_star (G_star.mem_edgeFinset.mpr
          (G_star.mem_edgeSet.mpr ⟨hadj.ne, Or.inr (Or.inr h)⟩))⟩
      have htri : ∀ w : V, w ∈ A ∨ w ∈ B ∨ w ∈ R := fun w ↦
        if hwAB : w ∈ A ∪ B then (Finset.mem_union.mp hwAB).elim Or.inl (Or.inr ∘ Or.inl)
        else Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwAB⟩))
      have hRR_mem : ∀ {a b}, a ∈ R → b ∈ R → G.Adj a b → s(a, b) ∈ delRR ∪ delRB :=
        fun {a b} haR hbR hab ↦ (lt_or_gt_of_ne (hinj.ne hab.ne)).elim
          (fun hlt ↦ Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨a, haR,
            Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hbR, hab, hlt⟩, rfl⟩⟩))
          (fun hgt ↦ Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨b, hbR,
            Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨haR, hab.symm, hgt⟩, Sym2.eq_swap⟩⟩))
      rcases hhitR with huR | hvR
      · rcases htri v with hvA | hvB | hvR
        · exact False.elim (hnotA.1 ⟨huR, hvA⟩)
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, huR,
            Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hvB, hadj⟩, rfl⟩⟩)
        · exact hRR_mem huR hvR hadj
      · rcases htri u with huA | huB | huR
        · exact False.elim (hnotA.2 ⟨hvR, huA⟩)
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v, hvR,
            Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨huB, hadj.symm⟩, Sym2.eq_swap⟩⟩)
        · exact hRR_mem huR hvR hadj
    have hdelRR_le : ∑ e₀ ∈ delRR, f e₀ ≤ (C₁ / (C₁ + 3)) * ∑ z ∈ R, x z := by
      refine (sum_biUnion_le_of_nonneg R _ hf_nn).trans
        ((Finset.sum_le_sum fun z hzR ↦ ?_).trans_eq (Finset.mul_sum _ _ _).symm)
      refine (Finset.sum_image_le_of_nonneg fun _ _ ↦ hf_nn _).trans
        ((Finset.sum_le_sum (g := fun _ ↦ x z * (1 / (C₁ + 3))) fun u hu ↦
          mul_le_mul_of_nonneg_left (hx_notA u fun ha ↦
            (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).2 (Finset.mem_union_left B ha))
            (hx_pos z).le).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul]
      have hord_R : (#(R.filter fun u ↦ G.Adj z u ∧ ord z < ord u) : ℝ) ≤ (C₁_nat : ℝ) := by
        exact_mod_cast (hord_lt z hzR).le
      exact (mul_le_mul_of_nonneg_right hord_R
        (mul_nonneg (hx_pos z).le (by dsimp [C₁]; positivity))).trans_eq (by rw [hC₁_eq]; ring)
    have hdelRB_le : ∑ e₀ ∈ delRB, f e₀ ≤ (2 / (C₁ + 3)) * ∑ z ∈ R, x z := by
      refine (sum_biUnion_le_of_nonneg R _ hf_nn).trans
        ((Finset.sum_le_sum fun z hzR ↦ ?_).trans_eq (Finset.mul_sum _ _ _).symm)
      have hc2 : (#(B.filter fun b ↦ G.Adj z b) : ℝ) ≤ 2 := by
        exact_mod_cast card_filter_adj_le_two_of_not_isMinor_intersectingC4Graph ht hdisj_AB hA hK
          hB_ge hfree hzR
      refine (Finset.sum_image_le_of_nonneg fun _ _ ↦ hf_nn _).trans
        ((Finset.sum_le_sum (g := fun _ ↦ x z * (1 / (C₁ + 3))) fun b hb ↦
          mul_le_mul_of_nonneg_left (hx_notA b fun ha ↦
            Finset.disjoint_left.mp hdisj_AB ha (Finset.mem_filter.mp hb).1)
            (hx_pos z).le).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right hc2
        (mul_nonneg (hx_pos z).le (by dsimp [C₁]; positivity))).trans_eq (by ring)
    have hdel_le : ∑ e₀ ∈ G.edgeFinset \ G_star.edgeFinset, f e₀ ≤
        ((C₁ + 2) / (C₁ + 3)) * ∑ z ∈ R, x z :=
      (Finset.sum_le_sum_of_subset_of_nonneg hdel_sub fun e₀ _ _ ↦ hf_nn e₀).trans
        ((sum_union_le_of_nonneg _ _ hf_nn).trans ((add_le_add hdelRR_le hdelRB_le).trans_eq
          (by ring)))
    obtain ⟨z₀, hz₀R⟩ := Finset.nonempty_iff_ne_empty.mpr hR_ne
    have hsumR_pos : 0 < ∑ z ∈ R, x z :=
      lt_of_lt_of_le (hx_pos z₀) (Finset.single_le_sum (fun z _ ↦ (hx_pos z).le) hz₀R)
    have hquad_pos : 0 < x ⬝ᵥ ((G_star.adjMatrix ℝ - G.adjMatrix ℝ) *ᵥ x) := by
      rw [dotProduct_adjMatrix_sub_mulVec_self_eq_two_mul_sum_sdiff_edgeFinset]
      linarith [hadd_ge, hdel_le,
        mul_pos (by dsimp [C₁] at *; linarith : 0 < 1 - α_A - (C₁ + 2) / (C₁ + 3)) hsumR_pos]
    linarith [adjSpectralRadius_lt_of_quad_sub_pos
      (Function.ne_iff.mpr ⟨z₀, (hx_pos z₀).ne'⟩) heig hquad_pos, hmax G_star hG_star_free]
  refine ⟨hR_empty, fun v hvA ↦ (G.degree_eq_card_sub_one v).mpr fun u huv ↦ ?_⟩
  by_cases huA : u ∈ A
  · exact hclique hvA huA huv
  · refine hK v hvA u ?_; by_contra huB
    exact Finset.notMem_empty u (hR_empty ▸ Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ u, fun hm ↦ (Finset.mem_union.mp hm).elim huA huB⟩)

end Claims4To7

end Papers.arxiv_2301_06008
