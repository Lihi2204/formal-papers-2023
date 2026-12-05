module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xiaocong He, Yongtao Li, Lihua Feng, "Spectral extremal graphs without intersecting triangles as a
minor", arXiv:2301.06008, https://arxiv.org/abs/2301.06008 (published in The Electronic Journal of
Combinatorics, 2024, https://doi.org/10.37236/11808). Original paper copyright (c) 2023-2024 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Combinatorics.GraphMinor.Contraction
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius

import PaperLib.Combinatorics.GraphMinor.GridForcing.GridDegeneracy
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Preliminaries: Minor-Free Edge Bounds, Asymmetric Bipartite Minors, and Perron Entry Bounds

This module formalizes Section 2 of
Xiaocong He, Yongtao Li, and Lihua Feng, *Spectral extremal graphs without intersecting triangles
as a minor* (`arXiv:2301.06008`, EJC 2024), under standard Lean axioms:

1. **Mader's theorem for general excluded minors**: edge-count linear upper
   bound `#G.edgeFinset ≤ 2 ^ (Nat.card W) * Fintype.card V`, the real-valued existential form,
   and bounded-outdegree vertex orderings on any finset.
2. **Asymmetric $K_{s,t}$-minor-free bipartite edge bound**: explicit natural
   number and real-valued existential bounds `#G.edgeFinset ≤ C * #A + (s - 1) * Fintype.card V`
   for bipartite graphs `G` on `(A, B)` excluding `completeBipartiteGraph (Fin s) (Fin t)`.
3. **Pendant reattachment and Perron eigenvector entry lower bound**:
   reattaching a vertex `u` as a pendant leaf at `w` (`reattachAsPendant SimpleGraph`), preservation
   of `H`-minor-freeness when `2 ≤ H.degree a` for all `a`, Perron scaling to maximum entry `1`,
   the lower bound `1 ≤ ρ(G)`, the repaired Perron entry bound `ρ(G)⁻¹ ≤ x u` under pendant
   reattachment or spectral-extremal optimality, and the explicit `pathGraph 5` counterexample
   showing that the literal unguarded statement of `\label{lem-27}` fails without an extremal
   or reattachment hypothesis.

## Main declarations

* `Papers.arxiv_2301_06008.card_edgeFinset_le_of_not_isMinor`
* `Papers.arxiv_2301_06008.exists_const_card_edgeFinset_le_of_not_isMinor`
* `Papers.arxiv_2301_06008.exists_ordering_forward_neighbors_lt_of_not_isMinor`
* `bipartite_card_edgeFinset_le_of_not_isMinor_completeBipartiteGraph`
* `exists_const_bipartite_card_edgeFinset_le_of_not_isMinor_completeBipartiteGraph`
* `reattachAsPendant`, `reattachAsPendant_def`,
  `instDecidableRelReattachAsPendantAdj`, `reattachAsPendant_adj`
* `not_isMinor_reattachAsPendant`
* `exists_pos_max_one_eigenvector_adjSpectralRadius`
* `one_le_adjSpectralRadius_of_connected_nontrivial`
* `inv_adjSpectralRadius_le_of_reattachAsPendant`
* `inv_adjSpectralRadius_le_of_max_not_isMinor`
* `pathGraph_five_perron_entry_lt_inv_adjSpectralRadius`

## Source correspondence

* Section 2, Lemma 2.1:
  `card_edgeFinset_le_of_not_isMinor`,
  `exists_const_card_edgeFinset_le_of_not_isMinor`,
  `exists_ordering_forward_neighbors_lt_of_not_isMinor`.
* Section 2, Lemma 2.2:
  `bipartite_card_edgeFinset_le_of_not_isMinor_completeBipartiteGraph`,
  `exists_const_bipartite_card_edgeFinset_le_of_not_isMinor_completeBipartiteGraph`.
* Section 2, Lemma 2.3:
  `reattachAsPendant`, `not_isMinor_reattachAsPendant`,
  `exists_pos_max_one_eigenvector_adjSpectralRadius`,
  `one_le_adjSpectralRadius_of_connected_nontrivial`,
  `inv_adjSpectralRadius_le_of_reattachAsPendant`,
  `inv_adjSpectralRadius_le_of_max_not_isMinor`,
  `pathGraph_five_perron_entry_lt_inv_adjSpectralRadius`.

## Formalization Notes

* Formalization note on Section 2, Lemma 2.3: in `main.tex`, the lemma is
  stated for an arbitrary graph `G` with a positive Perron eigenvector normalized to maximum entry
  `1`, while Case 2 of its proof silently invokes spectral-radius maximality under reattaching `u`
  as a pendant neighbor of `w` (`G'` remaining minor-free, hence `ρ(G') ≤ ρ(G)`). Without such an
  assumption, the inequality `x_u ≥ 1 / ρ(G)` does not hold in general, as witnessed by
  `pathGraph 5` (`ρ(P_5) = √3`, `x = (1/2, √3/2, 1, √3/2, 1/2)`, where `x 0 = 1/2 < 1/√3`) in
  `pathGraph_five_perron_entry_lt_inv_adjSpectralRadius`. Both the reattachment-guarded form
  (`inv_adjSpectralRadius_le_of_reattachAsPendant`) and the spectral-extremal corollary for
  `H`-minor-free graphs with `∀ a, 2 ≤ H.degree a` (`inv_adjSpectralRadius_le_of_max_not_isMinor`)
  are formalized here (inside `namespace Papers.arxiv_2301_06008`).
-/

@[expose] public section

namespace Papers.arxiv_2301_06008

open SimpleGraph
open scoped Finset Matrix

universe u

/-! ### 1. Mader's Edge-Density and Degeneracy Bounds -/

section MaderGeneral

private lemma not_isMinor_completeGraph_natCard {W V : Type*} [Finite W] {H : SimpleGraph W}
    {G : SimpleGraph V} (hfree : ¬ IsMinor H G) :
    Nonempty W ∧ ¬ IsMinor (completeGraph (Fin (Nat.card W))) G := by
  rcases isEmpty_or_nonempty W with hE | hNE
  · exact (hfree (IsMinor.of_injective_of_adj (f := isEmptyElim)
      (fun w ↦ isEmptyElim w) fun w ↦ isEmptyElim w)).elim
  · refine ⟨hNE, fun hK ↦ hfree ?_⟩
    let e : W ≃ Fin (Nat.card W) := Finite.equivFin W
    exact (IsMinor.of_injective_of_adj e.injective
      fun _ _ hadj ↦ e.injective.ne hadj.ne).trans hK

/-- Mader's edge-density bound for arbitrary excluded finite minors: if `W` is finite and
`¬ IsMinor H G`, then `#G.edgeFinset ≤ 2 ^ (Nat.card W) * Fintype.card V`. -/
theorem card_edgeFinset_le_of_not_isMinor {W V : Type*} [Finite W] [Fintype V]
    {H : SimpleGraph W} {G : SimpleGraph V} [DecidableRel G.Adj] (hfree : ¬ IsMinor H G) :
    #G.edgeFinset ≤ 2 ^ (Nat.card W) * Fintype.card V := by
  obtain ⟨hW, hK⟩ := not_isMinor_completeGraph_natCard hfree
  exact card_edgeFinset_le_of_not_isMinor_completeGraph (@Nat.card_pos W hW _) hK

/-- Real-valued existential form of Mader's theorem: for every graph `H` on a finite vertex type
`W`, there exists a constant `C > 0` such that every finite `H`-minor-free graph `G` satisfies
`(#G.edgeFinset : ℝ) ≤ C * (Fintype.card V : ℝ)`. -/
theorem exists_const_card_edgeFinset_le_of_not_isMinor {W : Type*} [Finite W] (H : SimpleGraph W) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      ¬ IsMinor H G → (#G.edgeFinset : ℝ) ≤ C * (Fintype.card V : ℝ) := by
  refine ⟨(2 ^ (Nat.card W) : ℝ), by positivity, fun {V} _ G _ hfree ↦ ?_⟩
  exact_mod_cast card_edgeFinset_le_of_not_isMinor hfree

/-- Bounded-outdegree vertex ordering on any subset `R : Finset V` of an `H`-minor-free finite
graph `G`: there exists an injective `ord : V → ℕ` such that every `v ∈ R` has fewer than
`2 * 2 ^ (Nat.card W)` neighbors `u ∈ R` with `ord v < ord u`. -/
theorem exists_ordering_forward_neighbors_lt_of_not_isMinor {W V : Type*} [Finite W] [Finite V]
    {H : SimpleGraph W} {G : SimpleGraph V} [DecidableRel G.Adj] (hfree : ¬ IsMinor H G)
    (R : Finset V) :
    ∃ ord : V → ℕ, Function.Injective ord ∧
      ∀ v ∈ R, #(R.filter fun u ↦ G.Adj v u ∧ ord v < ord u) < 2 * 2 ^ (Nat.card W) := by
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨hW, hK⟩ := not_isMinor_completeGraph_natCard hfree
  obtain ⟨ord, hinj, hout⟩ := exists_acyclic_order_outDegree_lt
    (fun S hS ↦ exists_low_degree_in_finset_of_not_isMinor_completeGraph
      (@Nat.card_pos W hW _) hK hS)
  refine ⟨ord, hinj, fun v _ ↦ lt_of_le_of_lt ?_ (hout v)⟩
  exact Finset.card_le_card fun u hu ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; exact hu.2

end MaderGeneral

/-! ### 2. Asymmetric $K_{s,t}$-Minor-Free Bipartite Edge Bound -/

section BipartiteMinor

private lemma isMinor_completeBipartiteGraph_completeGraph_add (s t : ℕ) :
    IsMinor (completeBipartiteGraph (Fin s) (Fin t)) (completeGraph (Fin (s + t))) :=
  IsMinor.of_injective_of_adj finSumFinEquiv.injective fun _ _ hadj ↦
    finSumFinEquiv.injective.ne hadj.ne

private lemma bipartite_card_edgeFinset_eq_sum_degree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V} (hdisj : Disjoint A B)
    (hcov : A ∪ B = Finset.univ)
    (hbip : ∀ u v, G.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) :
    #G.edgeFinset = ∑ b ∈ B, G.degree b := by
  have hdeg_side : ∀ {X Y : Finset V}, Disjoint X Y →
      (∀ u ∈ X, ∀ v, G.Adj u v → v ∈ Y) →
      ∀ u ∈ X, G.degree u = ∑ v ∈ Y, if G.Adj u v then 1 else 0 := by
    intro X Y _ hXY u hu
    rw [← card_neighborFinset_eq_degree, Finset.card_eq_sum_ones, ← Finset.sum_filter]
    refine Finset.sum_bij (fun v _ ↦ v)
      (fun v hv ↦ Finset.mem_filter.mpr
        ⟨hXY u hu v ((mem_neighborFinset G u v).mp hv), (mem_neighborFinset G u v).mp hv⟩)
      (fun _ _ _ _ h ↦ h)
      (fun v hv ↦ ⟨v, (mem_neighborFinset G u v).mpr (Finset.mem_filter.mp hv).2, rfl⟩)
      fun _ _ ↦ rfl
  have hdegA := hdeg_side hdisj fun a ha b hab ↦ (hbip a b hab).elim
    (fun h ↦ h.2) fun h ↦ (Finset.disjoint_left.mp hdisj ha h.1).elim
  have hdegB := hdeg_side hdisj.symm fun b hb a hba ↦ (hbip b a hba).elim
    (fun h ↦ (Finset.disjoint_left.mp hdisj h.1 hb).elim) fun h ↦ h.2
  have hsum_eq : ∑ a ∈ A, G.degree a = ∑ b ∈ B, G.degree b := by
    rw [Finset.sum_congr rfl hdegA, Finset.sum_comm]
    exact (Finset.sum_congr rfl fun b hb ↦ by
      rw [hdegB b hb]; exact Finset.sum_congr rfl fun a _ ↦ by simp [G.adj_comm]).symm
  have htotal : ∑ a ∈ A, G.degree a + ∑ b ∈ B, G.degree b = 2 * #G.edgeFinset := by
    rw [← Finset.sum_union hdisj, hcov]; exact G.sum_degrees_eq_twice_card_edges
  omega

private lemma isMinor_of_edgeSet_injection {V : Type*} {G : SimpleGraph V} {A B₁ : Finset V}
    (hdisj : Disjoint A B₁) {H : SimpleGraph A} (ϕ : H.edgeSet → B₁)
    (hϕ_inj : Function.Injective ϕ) (hϕ_adj : ∀ e : H.edgeSet, ∀ u ∈ e.1, G.Adj u.1 (ϕ e).1) :
    IsMinor H G := by
  classical
  let pick : H.edgeSet → A := fun e ↦ e.1.out.1
  have hpick_mem : ∀ e : H.edgeSet, pick e ∈ e.1 := fun e ↦ Sym2.out_fst_mem e.1
  let M : A → Set V := fun a ↦ {a.1} ∪ { v : V | ∃ e : H.edgeSet, pick e = a ∧ (ϕ e).1 = v }
  refine ⟨M, fun a ↦ ⟨a.1, Or.inl rfl⟩, fun a ↦ ?_, fun a₁ a₂ hne ↦ ?_, fun a₁ a₂ hadj ↦ ?_⟩
  · rw [connected_iff_exists_forall_reachable]
    refine ⟨⟨a.1, Or.inl rfl⟩, fun ⟨x, hx⟩ ↦ ?_⟩
    rcases hx with rfl | ⟨e, rfl, rfl⟩
    · exact Reachable.refl _
    · exact Adj.reachable (show (G.induce (M (pick e))).Adj
        ⟨(pick e).1, Or.inl rfl⟩ ⟨(ϕ e).1, Or.inr ⟨e, rfl, rfl⟩⟩ from
          hϕ_adj e (pick e) (hpick_mem e))
  · dsimp only
    rw [Set.disjoint_left]
    rintro v (rfl | ⟨e₁, rfl, rfl⟩) (hv₂ | ⟨e₂, hpick₂, heq⟩)
    · exact hne (Subtype.ext hv₂)
    · exact Finset.disjoint_left.mp hdisj a₁.2 (heq ▸ (ϕ e₂).2)
    · exact Finset.disjoint_left.mp hdisj (hv₂ ▸ a₂.2) (ϕ e₁).2
    · have he : e₁ = e₂ := hϕ_inj (Subtype.ext heq.symm)
      subst he; exact hne hpick₂
  · let e : H.edgeSet := ⟨s(a₁, a₂), H.mem_edgeSet.mpr hadj⟩
    rcases Sym2.mem_iff.mp (hpick_mem e) with h1 | h2
    · exact ⟨(ϕ e).1, Or.inr ⟨e, h1, rfl⟩, a₂.1, Or.inl rfl,
        (hϕ_adj e a₂ (Sym2.mem_mk_right _ _)).symm⟩
    · exact ⟨a₁.1, Or.inl rfl, (ϕ e).1, Or.inr ⟨e, h2, rfl⟩,
        hϕ_adj e a₁ (Sym2.mem_mk_left _ _)⟩

private lemma card_nClique_le_of_not_isMinor_completeGraph {A : Type*} [Fintype A] [DecidableEq A]
    {H : SimpleGraph A} [DecidableRel H.Adj] {s k : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k)
    (hfree : ¬ IsMinor (completeGraph (Fin k)) H) :
    #(Finset.univ.filter fun T : Finset A ↦ H.IsClique (T : Set A) ∧ #T = s) ≤
      Fintype.card A * (2 * 2 ^ k).choose (s - 1) := by
  have hdeg : ∀ S : Finset A, S.Nonempty → ∃ v ∈ S, #(S.filter fun u ↦ H.Adj v u) < 2 * 2 ^ k :=
    fun S hS ↦ exists_low_degree_in_finset_of_not_isMinor_completeGraph hk hfree hS
  obtain ⟨ord, hinj, hout⟩ := exists_acyclic_order_outDegree_lt hdeg
  let fwd : A → Finset A := fun a ↦ Finset.univ.filter fun u ↦ H.Adj a u ∧ ord a < ord u
  let Cliques := Finset.univ.filter fun T : Finset A ↦ H.IsClique (T : Set A) ∧ #T = s
  have hcov : Cliques ⊆ Finset.univ.biUnion fun a : A ↦ ((fwd a).powersetCard (s - 1)).image
      (insert a) := by
    intro T hT
    obtain ⟨hTc, hTcard⟩ := (Finset.mem_filter.mp hT).2
    have hT_ne : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a, haT, ha_min⟩ := Finset.exists_min_image T ord hT_ne
    refine Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, Finset.mem_image.mpr ⟨T.erase a, ?_, ?_⟩⟩
    · rw [Finset.mem_powersetCard]
      refine ⟨fun u hu ↦ ?_, by rw [Finset.card_erase_of_mem haT, hTcard]⟩
      obtain ⟨hne, huT⟩ := Finset.mem_erase.mp hu
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, hTc haT huT hne.symm, ?_⟩
      exact lt_of_le_of_ne (ha_min u huT) fun heq ↦ hne.symm (hinj heq)
    · exact Finset.insert_erase haT
  have hsum_le :
      ∑ a : A, #((fwd a).powersetCard (s - 1)) ≤ Fintype.card A * (2 * 2 ^ k).choose (s - 1) := by
    rw [Finset.sum_congr rfl fun a _ ↦ Finset.card_powersetCard (s - 1) (fwd a)]
    refine (Finset.sum_le_sum fun a _ ↦ Nat.choose_le_choose (s - 1) (hout a).le).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  exact (Finset.card_le_card hcov).trans
    (Finset.card_biUnion_le.trans
      ((Finset.sum_le_sum fun a _ ↦ Finset.card_image_le).trans hsum_le))

private lemma bipartite_highDegree_card_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {A B B₁ : Finset V} {s t : ℕ} (hs : 1 ≤ s)
    (ht : 1 ≤ t) (hdisj : Disjoint A B)
    (hbip : ∀ u v, G.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
    (hfree : ¬ IsMinor (completeBipartiteGraph (Fin s) (Fin t)) G)
    (hB₁_sub : B₁ ⊆ B) (hB₁_deg : ∀ b ∈ B₁, s ≤ G.degree b) :
    #B₁ ≤ (2 ^ (s + t) + (t - 1) * (2 * 2 ^ (s + t)).choose (s - 1)) * #A := by
  classical
  let IsValid : SimpleGraph A → Prop := fun H ↦
    ∃ ϕ : H.edgeSet → B₁, Function.Injective ϕ ∧ ∀ e : H.edgeSet, ∀ u ∈ e.1, G.Adj u.1 (ϕ e).1
  let sizes := (Finset.range (Fintype.card (Sym2 A) + 1)).filter fun m ↦
    ∃ H : SimpleGraph A, IsValid H ∧ H.edgeSet.ncard = m
  have h0_mem : 0 ∈ sizes := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _), ⊥, ?_, by simp⟩
    exact ⟨fun e ↦ False.elim (by have h := e.2; simp at h),
      fun e ↦ False.elim (by have h := e.2; simp at h),
      fun e ↦ False.elim (by have h := e.2; simp at h)⟩
  obtain ⟨H, hH_valid, hH_card⟩ :=
    (Finset.mem_filter.mp (Finset.max'_mem sizes ⟨0, h0_mem⟩)).2
  have hH_max : ∀ H' : SimpleGraph A, IsValid H' → H'.edgeSet.ncard ≤ H.edgeSet.ncard := by
    intro H' hH'
    have hle_univ : H'.edgeSet.ncard ≤ Fintype.card (Sym2 A) := by
      rw [← H'.coe_edgeFinset, Set.ncard_coe_finset]
      exact Finset.card_le_univ _
    exact hH_card ▸ Finset.le_max' sizes _
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle_univ), H', hH', rfl⟩)
  obtain ⟨ϕ, hϕ_inj, hϕ_adj⟩ := hH_valid
  have hdisj₁ : Disjoint A B₁ := hdisj.mono_right hB₁_sub
  have hHG : IsMinor H G := isMinor_of_edgeSet_injection hdisj₁ ϕ hϕ_inj hϕ_adj
  have hK_H : ¬ IsMinor (completeGraph (Fin (s + t))) H := fun h ↦
    hfree (((isMinor_completeBipartiteGraph_completeGraph_add s t).trans h).trans hHG)
  have hH_ncard : H.edgeSet.ncard = #H.edgeFinset := by rw [← coe_edgeFinset, Set.ncard_coe_finset]
  have hH_edges : H.edgeSet.ncard ≤ 2 ^ (s + t) * #A := by
    rw [hH_ncard]
    simpa [Fintype.card_coe] using
      card_edgeFinset_le_of_not_isMinor_completeGraph (G := H) (Nat.add_pos_left hs t) hK_H
  let used : Finset V := Finset.univ.image fun e : H.edgeSet ↦ (ϕ e).1
  let B' : Finset V := B₁ \ used
  have hB₁_split : #B₁ ≤ H.edgeSet.ncard + #B' := by
    have hsub : B₁ ⊆ used ∪ B' := fun b hb ↦ by
      by_cases hbu : b ∈ used <;> [exact Finset.mem_union_left _ hbu;
        exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hb, hbu⟩)]
    have hused_le : #used ≤ H.edgeSet.ncard := by
      calc #used = (used : Set V).ncard := (Set.ncard_coe_finset used).symm
        _ = ((fun e : H.edgeSet ↦ (ϕ e).1) '' Set.univ).ncard := by simp [used]
        _ ≤ (Set.univ : Set H.edgeSet).ncard := Set.ncard_image_le (Set.toFinite _)
        _ = H.edgeSet.ncard := by rw [Set.ncard_univ, Nat.card_coe_set_eq]
    have := Finset.card_union_le used B'; have := Finset.card_le_card hsub; omega
  let NA : V → Finset A := fun b ↦ Finset.univ.filter fun a : A ↦ G.Adj a.1 b
  have hNA_clique : ∀ b ∈ B', H.IsClique (NA b : Set A) := by
    intro b hb u hu v hv huv
    simp only [Finset.mem_coe, NA, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    by_contra hnH
    let H' : SimpleGraph A :=
      { Adj := fun x y ↦ H.Adj x y ∨ s(x, y) = s(u, v)
        symm := ⟨fun x y h ↦ h.elim (fun hxy ↦ Or.inl hxy.symm)
          fun hxy ↦ Or.inr (Sym2.eq_swap.trans hxy)⟩
        loopless := ⟨fun x h ↦ h.elim (fun hxx ↦ H.loopless.irrefl x hxx) fun hxx ↦ by
          rcases Sym2.eq_iff.mp hxx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact huv rfl⟩ }
    have hb_B₁ : b ∈ B₁ := (Finset.mem_sdiff.mp hb).1
    have hb_used : b ∉ used := (Finset.mem_sdiff.mp hb).2
    have hH'_set : H'.edgeSet = insert s(u, v) H.edgeSet := by
      ext e; induction e with | h x y =>
        simp only [mem_edgeSet, Set.mem_insert_iff, Sym2.eq_iff, H', or_comm]
    have hH'_card : H'.edgeSet.ncard = H.edgeSet.ncard + 1 := by
      rw [hH'_set, Set.ncard_insert_of_notMem hnH (Set.toFinite _)]
    have hH'_valid : IsValid H' := by
      have hmem : ∀ e : H'.edgeSet, e.1 ≠ s(u, v) → e.1 ∈ H.edgeSet := fun e he ↦
        (Set.mem_insert_iff.mp (by rw [← hH'_set]; exact e.2)).resolve_left he
      let ϕ' : H'.edgeSet → B₁ := fun e ↦
        if he : e.1 = s(u, v) then ⟨b, hb_B₁⟩ else ϕ ⟨e.1, hmem e he⟩
      refine ⟨ϕ', fun e₁ e₂ heq ↦ ?_, fun e z hz ↦ ?_⟩
      · by_cases he₁ : e₁.1 = s(u, v) <;> by_cases he₂ : e₂.1 = s(u, v)
        · exact Subtype.ext (he₁.trans he₂.symm)
        · simp only [ϕ', he₁, ↓reduceDIte, he₂] at heq
          exact (hb_used (Finset.mem_image.mpr
            ⟨⟨e₂.1, hmem e₂ he₂⟩, Finset.mem_univ _, congrArg Subtype.val heq.symm⟩)).elim
        · simp only [ϕ', he₁, ↓reduceDIte, he₂] at heq
          exact (hb_used (Finset.mem_image.mpr
            ⟨⟨e₁.1, hmem e₁ he₁⟩, Finset.mem_univ _, congrArg Subtype.val heq⟩)).elim
        · simp only [ϕ', he₁, ↓reduceDIte, he₂] at heq
          exact Subtype.ext (congrArg (Subtype.val : H.edgeSet → Sym2 A) (hϕ_inj heq))
      · by_cases he : e.1 = s(u, v)
        · simp only [ϕ', he, ↓reduceDIte]
          rw [he, Sym2.mem_iff] at hz; rcases hz with rfl | rfl <;> assumption
        · simp only [ϕ', he, ↓reduceDIte]; exact hϕ_adj ⟨e.1, hmem e he⟩ z hz
    have := hH_max H' hH'_valid; omega
  have hNA_card : ∀ b ∈ B', s ≤ #(NA b) := fun b hb ↦ by
    have hb_B₁ : b ∈ B₁ := (Finset.mem_sdiff.mp hb).1
    have heq : #(NA b) = G.degree b := by
      rw [← card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun a _ ↦ a.1)
        (fun a ha ↦ (mem_neighborFinset G b a.1).mpr
          ((Finset.mem_filter.mp ha).2.symm))
        (fun _ _ _ _ h ↦ Subtype.ext h) fun a ha ↦ ?_
      have haA : a ∈ A := by
        rcases hbip b a ((mem_neighborFinset G b a).mp ha) with ⟨hbA, _⟩ | ⟨_, haA⟩
        · exact (Finset.disjoint_left.mp hdisj₁ hbA hb_B₁).elim
        · exact haA
      exact ⟨⟨a, haA⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ((mem_neighborFinset G b a).mp ha).symm⟩, rfl⟩
    exact heq ▸ hB₁_deg b hb_B₁
  have hex_S : ∀ b : B', ∃ T : Finset A, T ⊆ NA b.1 ∧ #T = s :=
    fun b ↦ Finset.exists_subset_card_eq (hNA_card b.1 b.2)
  let S : B' → Finset A := fun b ↦ (hex_S b).choose
  have hS_sub : ∀ b : B', S b ⊆ NA b.1 := fun b ↦ (hex_S b).choose_spec.1
  let Cliques := Finset.univ.filter fun T : Finset A ↦ H.IsClique (T : Set A) ∧ #T = s
  have hS_mem : ∀ b : B', S b ∈ Cliques := fun b ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (hNA_clique b.1 b.2).subset (hS_sub b), (hex_S b).choose_spec.2⟩
  have hfib_lt : ∀ T ∈ Cliques, #(Finset.univ.filter fun b : B' ↦ S b = T) < t := by
    intro T hT
    obtain ⟨_, hTcard⟩ := (Finset.mem_filter.mp hT).2
    by_contra! ht_le
    obtain ⟨U, hU_sub, hU_card⟩ := Finset.exists_subset_card_eq ht_le
    let e_s : Fin s ≃ T := (Fintype.equivFinOfCardEq (by simp [hTcard])).symm
    let e_t : Fin t ≃ U := (Fintype.equivFinOfCardEq (by simp [hU_card])).symm
    let f : Fin s ⊕ Fin t → V := Sum.elim (fun i ↦ (e_s i).1.1) (fun j ↦ (e_t j).1.1)
    have hf_inj : Function.Injective f := by
      rintro (i₁ | j₁) (i₂ | j₂) heq <;> dsimp [f] at heq
      · exact congrArg Sum.inl (e_s.injective (Subtype.ext (Subtype.ext heq)))
      · exact (Finset.disjoint_left.mp hdisj₁ (e_s i₁).1.2
          (heq ▸ (Finset.mem_sdiff.mp (e_t j₂).1.2).1)).elim
      · exact (Finset.disjoint_left.mp hdisj₁ (e_s i₂).1.2
          (heq.symm ▸ (Finset.mem_sdiff.mp (e_t j₁).1.2).1)).elim
      · exact congrArg Sum.inr (e_t.injective (Subtype.ext (Subtype.ext heq)))
    have hf_adj : ∀ ⦃x y : Fin s ⊕ Fin t⦄,
        (completeBipartiteGraph (Fin s) (Fin t)).Adj x y → G.Adj (f x) (f y) := by
      rintro (i | j) (i' | j') hxy <;> [simp at hxy; skip; skip; simp at hxy]
      · have hjfib : S (e_t j').1 = T := (Finset.mem_filter.mp (hU_sub (e_t j').2)).2
        exact (Finset.mem_filter.mp (hS_sub _ (hjfib ▸ (e_s i).2))).2
      · have hjfib : S (e_t j).1 = T := (Finset.mem_filter.mp (hU_sub (e_t j).2)).2
        exact (Finset.mem_filter.mp (hS_sub _ (hjfib ▸ (e_s i').2))).2.symm
    exact hfree (IsMinor.of_injective_of_adj hf_inj hf_adj)
  have hB'_le : #B' ≤ (t - 1) * #Cliques := by
    rw [← Fintype.card_coe B', ← Finset.card_univ,
      Finset.card_eq_sum_card_fiberwise (f := S) (t := Cliques) fun b _ ↦ hS_mem b]
    refine (Finset.sum_le_sum fun T hT ↦ (by have := hfib_lt T hT; omega :
      #(Finset.univ.filter fun b : B' ↦ S b = T) ≤ t - 1)).trans_eq (by simp [mul_comm])
  have hCliques_le : #Cliques ≤ #A * (2 * 2 ^ (s + t)).choose (s - 1) := by
    simpa [Fintype.card_coe, Cliques] using
      card_nClique_le_of_not_isMinor_completeGraph hs (Nat.add_pos_left hs t) hK_H
  nlinarith

private lemma bipartite_highDegree_sum_degree_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {A B B₁ : Finset V} {s t : ℕ} (hs : 1 ≤ s) (hdisj : Disjoint A B)
    (hbip : ∀ u v, G.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
    (hfree : ¬ IsMinor (completeBipartiteGraph (Fin s) (Fin t)) G) (hB₁_sub : B₁ ⊆ B) :
    ∑ b ∈ B₁, G.degree b ≤ 2 ^ (s + t) * (#A + #B₁) := by
  classical
  let S : Finset V := A ∪ B₁
  let G₁ := G.induce (S : Set V)
  let A' : Finset (S : Set V) := Finset.univ.filter fun v ↦ v.1 ∈ A
  let B' : Finset (S : Set V) := Finset.univ.filter fun v ↦ v.1 ∈ B₁
  have hdisj₁ : Disjoint A B₁ := hdisj.mono_right hB₁_sub
  have hdisj' : Disjoint A' B' := Finset.disjoint_left.mpr fun v hvA hvB ↦
    Finset.disjoint_left.mp hdisj₁ (Finset.mem_filter.mp hvA).2 (Finset.mem_filter.mp hvB).2
  have hcov' : A' ∪ B' = Finset.univ := by
    ext v; simpa [A', B'] using Finset.mem_union.mp (Finset.mem_coe.mp v.2)
  have hbip' : ∀ u v : (S : Set V),
      G₁.Adj u v → (u ∈ A' ∧ v ∈ B') ∨ (u ∈ B' ∧ v ∈ A') := fun u v huv ↦ by
    simp only [A', B', Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hbip u.1 v.1 huv with ⟨huA, hvB⟩ | ⟨huB, hvA⟩
    · exact Or.inl ⟨huA, (Finset.mem_union.mp (Finset.mem_coe.mp v.2)).resolve_left fun hvA ↦
        Finset.disjoint_left.mp hdisj hvA hvB⟩
    · exact Or.inr ⟨(Finset.mem_union.mp (Finset.mem_coe.mp u.2)).resolve_left fun huA ↦
        Finset.disjoint_left.mp hdisj huA huB, hvA⟩
  have hG₁_edges : #G₁.edgeFinset = ∑ b ∈ B', G₁.degree b :=
    bipartite_card_edgeFinset_eq_sum_degree hdisj' hcov' hbip'
  have hsum_eq : ∑ b ∈ B', G₁.degree b = ∑ b ∈ B₁, G.degree b := by
    refine Finset.sum_bij (fun b _ ↦ b.1) (fun b hb ↦ (Finset.mem_filter.mp hb).2)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun b hb ↦ ⟨⟨b, Finset.mem_union_right A hb⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, rfl⟩) fun b hb ↦ ?_
    have hbB : b.1 ∈ B := hB₁_sub (Finset.mem_filter.mp hb).2
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun x _ ↦ x.1)
      (fun x hx ↦ (mem_neighborFinset G b.1 x.1).mpr ((mem_neighborFinset G₁ b x).mp hx))
      (fun _ _ _ _ h ↦ Subtype.ext h) fun x hx ↦ ?_
    have hxA : x ∈ A := by
      rcases hbip b.1 x ((mem_neighborFinset G b.1 x).mp hx) with ⟨hbA, _⟩ | ⟨_, hxA⟩
      · exact (Finset.disjoint_left.mp hdisj hbA hbB).elim
      · exact hxA
    exact ⟨⟨x, Finset.mem_union_left B₁ hxA⟩, (mem_neighborFinset G₁ b _).mpr
      ((mem_neighborFinset G b.1 x).mp hx), rfl⟩
  have hfree₁ : ¬ IsMinor (completeGraph (Fin (s + t))) G₁ := fun h ↦
    hfree (((isMinor_completeBipartiteGraph_completeGraph_add s t).trans h).trans
      (isMinor_induce G _))
  have hbound := card_edgeFinset_le_of_not_isMinor_completeGraph (G := G₁)
    (Nat.add_pos_left hs t) hfree₁
  have hcardS : Fintype.card (S : Set V) = #A + #B₁ := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    exact Finset.card_union_of_disjoint hdisj₁
  rw [hG₁_edges, hsum_eq, hcardS] at hbound; exact hbound

/-- Explicit natural-number asymmetric edge bound for $K_{s,t}$-minor-free bipartite graphs
(`1 ≤ s`, `1 ≤ t`): `#G.edgeFinset ≤ C * #A + (s - 1) * #B` where
`C = 2 ^ (s + t) * (1 + 2 ^ (s + t) + (t - 1) * (2 * 2 ^ (s + t)).choose (s - 1))`. -/
theorem bipartite_card_edgeFinset_le_of_not_isMinor_completeBipartiteGraph {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (A B : Finset V) {s t : ℕ}
    (hs : 1 ≤ s) (ht : 1 ≤ t) (hdisj : Disjoint A B) (hcov : A ∪ B = Finset.univ)
    (hbip : ∀ u v, G.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
    (hfree : ¬ IsMinor (completeBipartiteGraph (Fin s) (Fin t)) G) :
    #G.edgeFinset ≤
      2 ^ (s + t) * (1 + 2 ^ (s + t) + (t - 1) * (2 * 2 ^ (s + t)).choose (s - 1)) * #A +
        (s - 1) * #B := by
  let B₁ := B.filter fun b ↦ s ≤ G.degree b
  let B₀ := B.filter fun b ↦ ¬ (s ≤ G.degree b)
  have hsplit : ∑ b ∈ B, G.degree b = ∑ b ∈ B₁, G.degree b + ∑ b ∈ B₀, G.degree b :=
    (Finset.sum_filter_add_sum_filter_not B (fun b ↦ s ≤ G.degree b) (fun b ↦ G.degree b)).symm
  have hB₀_le : ∑ b ∈ B₀, G.degree b ≤ (s - 1) * #B := by
    calc ∑ b ∈ B₀, G.degree b
        ≤ ∑ _b ∈ B₀, (s - 1) := Finset.sum_le_sum fun b hb ↦ by
          have := (Finset.mem_filter.mp hb).2; omega
      _ = (s - 1) * #B₀ := by simp [mul_comm]
      _ ≤ (s - 1) * #B :=
          Nat.mul_le_mul_left _ (Finset.card_filter_le B (fun b ↦ ¬ (s ≤ G.degree b)))
  have hB₁_card := bipartite_highDegree_card_le hs ht hdisj hbip hfree
    (Finset.filter_subset (fun b ↦ s ≤ G.degree b) B) fun b hb ↦ (Finset.mem_filter.mp hb).2
  have hB₁_sum := bipartite_highDegree_sum_degree_le hs hdisj hbip hfree
    (Finset.filter_subset (fun b ↦ s ≤ G.degree b) B) (s := s) (t := t)
  have hedge := bipartite_card_edgeFinset_eq_sum_degree hdisj hcov hbip
  have h1 : #G.edgeFinset ≤ 2 ^ (s + t) * (#A + #B₁) + (s - 1) * #B := by
    rw [hedge, hsplit]
    exact Nat.add_le_add hB₁_sum hB₀_le
  have h2 : 2 ^ (s + t) * (#A + #B₁) + (s - 1) * #B ≤
      2 ^ (s + t) * (#A + (2 ^ (s + t) + (t - 1) * (2 * 2 ^ (s + t)).choose (s - 1)) * #A) +
        (s - 1) * #B := by gcongr
  exact (h1.trans h2).trans_eq (by ring)

/-- Real-valued asymmetric edge bound for $K_{s,t}$-minor-free bipartite graphs (`1 ≤ s`, `1 ≤ t`):
there exists `C > 0` depending only on `s` and `t` such that every finite bipartite graph `G` with
parts `A, B` excluding `completeBipartiteGraph (Fin s) (Fin t)` as a minor satisfies
`(#G.edgeFinset : ℝ) ≤ C * (#A : ℝ) + ((s - 1 : ℕ) : ℝ) * (Fintype.card V : ℝ)`. -/
theorem exists_const_bipartite_card_edgeFinset_le_of_not_isMinor_completeBipartiteGraph
    {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (A B : Finset V), Disjoint A B → A ∪ B = Finset.univ →
      (∀ u v, G.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) →
      ¬ IsMinor (completeBipartiteGraph (Fin s) (Fin t)) G →
      (#G.edgeFinset : ℝ) ≤ C * (#A : ℝ) + ((s - 1 : ℕ) : ℝ) * (Fintype.card V : ℝ) := by
  let C_nat : ℕ :=
    2 ^ (s + t) * (1 + 2 ^ (s + t) + (t - 1) * (2 * 2 ^ (s + t)).choose (s - 1))
  refine ⟨(C_nat : ℝ), by positivity, fun {V} _ _ G _ A B hdisj hcov hbip hfree ↦ ?_⟩
  have hnat := bipartite_card_edgeFinset_le_of_not_isMinor_completeBipartiteGraph
    A B hs ht hdisj hcov hbip hfree
  exact_mod_cast hnat.trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Finset.card_le_univ B)) _)

end BipartiteMinor

/-! ### 3. Pendant Reattachment, Perron Bound, and $P_5$ Counterexample -/

section PendantAndPerron

section Reattach

variable {V : Type*}

/-- Reattach vertex `u` as a pendant leaf adjacent solely to `w` (or isolate `u` if `u = w`):
deletes all edges incident to `u` in `G` and adds the edge `s(u, w)` whenever `u ≠ w`. -/
def reattachAsPendant (G : SimpleGraph V) (u w : V) : SimpleGraph V where
  Adj x y := (x ≠ u ∧ y ≠ u ∧ G.Adj x y) ∨ (u ≠ w ∧ ((x = u ∧ y = w) ∨ (x = w ∧ y = u)))
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hx, hy, hxy⟩ | ⟨huw, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl ⟨hy, hx, hxy.symm⟩
    · exact Or.inr ⟨huw, Or.inr ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨huw, Or.inl ⟨rfl, rfl⟩⟩⟩
  loopless := ⟨fun x h ↦ by
    rcases h with ⟨_, _, hxx⟩ | ⟨huw, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩
    · exact G.loopless.irrefl x hxx
    · exact huw h
    · exact huw h.symm⟩

/-- Definitional expansion of `reattachAsPendant SimpleGraph`. -/
lemma reattachAsPendant_def (G : SimpleGraph V) (u w : V) :
    reattachAsPendant G u w =
      { Adj := fun x y ↦
          (x ≠ u ∧ y ≠ u ∧ G.Adj x y) ∨ (u ≠ w ∧ ((x = u ∧ y = w) ∨ (x = w ∧ y = u)))
        symm := ⟨fun _ _ h ↦ by
          rcases h with ⟨hx, hy, hxy⟩ | ⟨huw, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact Or.inl ⟨hy, hx, hxy.symm⟩
          · exact Or.inr ⟨huw, Or.inr ⟨rfl, rfl⟩⟩
          · exact Or.inr ⟨huw, Or.inl ⟨rfl, rfl⟩⟩⟩
        loopless := ⟨fun x h ↦ by
          rcases h with ⟨_, _, hxx⟩ | ⟨huw, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩
          · exact G.loopless.irrefl x hxx
          · exact huw h
          · exact huw h.symm⟩ } := rfl

/-- Decidable adjacency instance for `reattachAsPendant SimpleGraph`. -/
instance instDecidableRelReattachAsPendantAdj (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] (u w : V) : DecidableRel (reattachAsPendant G u w).Adj :=
  fun x y ↦ inferInstanceAs (Decidable
    ((x ≠ u ∧ y ≠ u ∧ G.Adj x y) ∨ (u ≠ w ∧ ((x = u ∧ y = w) ∨ (x = w ∧ y = u)))))

/-- Adjacency characterization for `reattachAsPendant SimpleGraph`. -/
@[simp, grind =]
lemma reattachAsPendant_adj (G : SimpleGraph V) (u w x y : V) :
    (reattachAsPendant G u w).Adj x y ↔
      (x ≠ u ∧ y ≠ u ∧ G.Adj x y) ∨ (u ≠ w ∧ ((x = u ∧ y = w) ∨ (x = w ∧ y = u))) := Iff.rfl

private lemma reattachAsPendant_adj_left_eq {G : SimpleGraph V} {u w y : V}
    (h : (reattachAsPendant G u w).Adj u y) : u ≠ w ∧ y = w := by
  rcases (reattachAsPendant_adj G u w u y).mp h with ⟨hne, _, _⟩ | ⟨huw, ⟨_, rfl⟩ | ⟨rfl, _⟩⟩
  · exact (hne rfl).elim
  · exact ⟨huw, rfl⟩
  · exact (huw rfl).elim

private lemma reattachAsPendant_adj_right_eq {G : SimpleGraph V} {u w x : V}
    (h : (reattachAsPendant G u w).Adj x u) : u ≠ w ∧ x = w :=
  reattachAsPendant_adj_left_eq h.symm

private lemma reattachAsPendant_reachable_sdiff_singleton {G : SimpleGraph V} {u w : V}
    {S : Set V} {x y : S} (hx : x.1 ≠ u) (hy : y.1 ≠ u)
    (hreach : ((reattachAsPendant G u w).induce S).Reachable x y) :
    (G.induce (S \ {u})).Reachable ⟨x.1, x.2, hx⟩ ⟨y.1, y.2, hy⟩ := by
  obtain ⟨p⟩ := hreach
  have hmain : ∀ (n : ℕ) {a b : S} (q : ((reattachAsPendant G u w).induce S).Walk a b),
      q.length = n → ∀ (ha : a.1 ≠ u) (hb : b.1 ≠ u),
      (G.induce (S \ {u})).Reachable ⟨a.1, a.2, ha⟩ ⟨b.1, b.2, hb⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro a b q hlen ha hb
      cases q with
      | nil => exact Reachable.refl _
      | @cons _ z _ h₁ q₁ =>
        classical
        by_cases hzu : z.1 = u
        · have haxw : a.1 = w := (reattachAsPendant_adj_right_eq (hzu ▸ h₁)).2
          cases q₁ with
          | nil => exact (hb hzu).elim
          | @cons _ z' _ h₂ q₂ =>
            have hz'w : z'.1 = w := (reattachAsPendant_adj_left_eq (hzu ▸ h₂)).2
            have hz'a : z' = a := Subtype.ext (hz'w.trans haxw.symm)
            subst hz'a
            exact ih q₂.length (by simp only [Walk.length_cons] at hlen; omega) q₂ rfl ha hb
        · have hadjG : (G.induce (S \ {u})).Adj ⟨a.1, a.2, ha⟩ ⟨z.1, z.2, hzu⟩ := by
            rcases (reattachAsPendant_adj G u w a.1 z.1).mp h₁ with
              ⟨_, _, hG⟩ | ⟨_, ⟨h, _⟩ | ⟨_, h⟩⟩
            · exact hG
            · exact (ha h).elim
            · exact (hzu h).elim
          exact hadjG.reachable.trans
            (ih q₁.length (by simp only [Walk.length_cons] at hlen; omega) q₁ rfl hzu hb)
  exact hmain p.length p rfl hx hy

private lemma reattachAsPendant_connected_of_notMem {G : SimpleGraph V} {u w : V} {S : Set V}
    (huS : u ∉ S) (hconn : ((reattachAsPendant G u w).induce S).Connected) :
    (G.induce S).Connected := by
  rw [connected_iff_exists_forall_reachable]
  obtain ⟨x₀⟩ := hconn.nonempty
  have hx₀ : x₀.1 ≠ u := fun h ↦ huS (h ▸ x₀.2)
  refine ⟨x₀, fun y ↦ ?_⟩
  have hy : y.1 ≠ u := fun h ↦ huS (h ▸ y.2)
  exact (reattachAsPendant_reachable_sdiff_singleton hx₀ hy
    (hconn.preconnected x₀ y)).map (G.induceHomOfLE Set.sdiff_subset).toHom

/-- If every vertex of a finite graph `H` has degree at least `2` and `G` is `H`-minor-free, then
reattaching any vertex `u` as a pendant at `w` preserves `H`-minor-freeness. -/
theorem not_isMinor_reattachAsPendant {W : Type*} [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] (hdeg : ∀ a : W, 2 ≤ H.degree a) {G : SimpleGraph V} {u w : V}
    (hfree : ¬ IsMinor H G) :
    ¬ IsMinor H (reattachAsPendant G u w) := by
  classical
  rintro ⟨B, hB⟩
  apply hfree
  by_cases hu_mem : ∃ a₀ : W, u ∈ B a₀
  · obtain ⟨a₀, ha₀⟩ := hu_mem
    have hnot_sub : ¬ B a₀ ⊆ {u} := by
      intro hsub
      have hcard : 2 ≤ #(H.neighborFinset a₀) := by
        simpa [card_neighborFinset_eq_degree] using hdeg a₀
      obtain ⟨b₁, hb₁, b₂, hb₂, hne⟩ :=
        Finset.one_lt_card.mp (by omega : 1 < #(H.neighborFinset a₀))
      rw [mem_neighborFinset] at hb₁ hb₂
      obtain ⟨x₁, hx₁, y₁, hy₁, hadj₁⟩ := hB.exists_adj hb₁
      obtain ⟨x₂, hx₂, y₂, hy₂, hadj₂⟩ := hB.exists_adj hb₂
      have hy₁w : y₁ = w :=
        (reattachAsPendant_adj_left_eq ((Set.mem_singleton_iff.mp (hsub hx₁)) ▸ hadj₁)).2
      have hy₂w : y₂ = w :=
        (reattachAsPendant_adj_left_eq ((Set.mem_singleton_iff.mp (hsub hx₂)) ▸ hadj₂)).2
      exact Set.disjoint_left.mp (hB.disjoint hne) (hy₁w ▸ hy₁) (hy₂w ▸ hy₂)
    obtain ⟨z, hzB, hzu⟩ := Set.not_subset.mp hnot_sub
    obtain ⟨p⟩ := (hB.connected a₀).preconnected ⟨u, ha₀⟩ ⟨z, hzB⟩
    obtain ⟨v, hvB, huv⟩ : ∃ v ∈ B a₀, (reattachAsPendant G u w).Adj u v := by
      cases p with | nil => exact (hzu rfl).elim | @cons _ v _ hadj _ => exact ⟨v.1, v.2, hadj⟩
    have huw : u ≠ w := (reattachAsPendant_adj_left_eq huv).1
    have hwB : w ∈ B a₀ := (reattachAsPendant_adj_left_eq huv).2 ▸ hvB
    let B₀ : W → Set V := fun a ↦ if a = a₀ then B a₀ \ {u} else B a
    refine ⟨B₀, fun a ↦ ?_, fun a ↦ ?_, fun a₁ a₂ hne ↦ ?_, fun a₁ a₂ hadj ↦ ?_⟩
    · by_cases ha : a = a₀
      · subst ha; exact ⟨w, by simp [B₀, hwB, huw.symm]⟩
      · simpa [B₀, ha] using hB.nonempty a
    · by_cases ha : a = a₀
      · rw [show B₀ a = B a₀ \ {u} by simp [B₀, ha], connected_iff_exists_forall_reachable]
        exact ⟨⟨w, hwB, huw.symm⟩, fun ⟨y, hyB, hyu⟩ ↦
          reattachAsPendant_reachable_sdiff_singleton huw.symm
            (Set.notMem_singleton_iff.mp hyu) ((hB.connected a₀).preconnected ⟨w, hwB⟩ ⟨y, hyB⟩)⟩
      · rw [show B₀ a = B a by simp [B₀, ha]]
        exact reattachAsPendant_connected_of_notMem
          (fun h ↦ Set.disjoint_left.mp (hB.disjoint ha) h ha₀) (hB.connected a)
    · refine (hB.disjoint hne).mono ?_ ?_
      · by_cases h : a₁ = a₀ <;> simp [B₀, h, Set.sdiff_subset]
      · by_cases h : a₂ = a₀ <;> simp [B₀, h, Set.sdiff_subset]
    · obtain ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj hadj
      have hne : a₁ ≠ a₂ := hadj.ne
      have hxu : x ≠ u := by
        rintro rfl
        obtain rfl : a₁ = a₀ := by
          by_contra hne₁; exact Set.disjoint_left.mp (hB.disjoint hne₁) hx ha₀
        exact Set.disjoint_left.mp (hB.disjoint hne) hwB
          ((reattachAsPendant_adj_left_eq hxy).2 ▸ hy)
      have hyu : y ≠ u := by
        rintro rfl
        obtain rfl : a₂ = a₀ := by
          by_contra hne₂; exact Set.disjoint_left.mp (hB.disjoint hne₂) hy ha₀
        exact Set.disjoint_left.mp (hB.disjoint hne)
          ((reattachAsPendant_adj_right_eq hxy).2 ▸ hx) hwB
      have hxyG : G.Adj x y := by
        rcases (reattachAsPendant_adj G u w x y).mp hxy with
          ⟨_, _, hG⟩ | ⟨_, ⟨h, _⟩ | ⟨_, h⟩⟩
        · exact hG
        · exact (hxu h).elim
        · exact (hyu h).elim
      refine ⟨x, ?_, y, ?_, hxyG⟩
      · by_cases h : a₁ = a₀
        · subst h; simp only [B₀, ↓reduceIte]; exact ⟨hx, hxu⟩
        · simp [B₀, h, hx]
      · by_cases h : a₂ = a₀
        · subst h; simp only [B₀, ↓reduceIte]; exact ⟨hy, hyu⟩
        · simp [B₀, h, hy]
  · push Not at hu_mem
    refine ⟨B, hB.nonempty, fun a ↦ reattachAsPendant_connected_of_notMem (hu_mem a)
      (hB.connected a), fun _ _ hne ↦ hB.disjoint hne, fun a₁ a₂ hadj ↦ ?_⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj hadj
    rcases (reattachAsPendant_adj G u w x y).mp hxy with ⟨_, _, hG⟩ | ⟨_, ⟨h, _⟩ | ⟨_, h⟩⟩
    · exact ⟨x, hx, y, hy, hG⟩
    · exact (hu_mem a₁ (h ▸ hx)).elim
    · exact (hu_mem a₂ (h ▸ hy)).elim

end Reattach

section PerronBounds

variable {V : Type*} [Fintype V]

/-- Every connected finite simple graph `G` admits a strictly positive Perron eigenvector for
`G.adjSpectralRadius` normalized so that all entries are at most `1` and some entry equals `1`. -/
theorem exists_pos_max_one_eigenvector_adjSpectralRadius {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) :
    ∃ x : V → ℝ, (∀ v, 0 < x v) ∧ (∀ v, x v ≤ 1) ∧ (∃ w, x w = 1) ∧
      G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x := by
  have : Nonempty V := hG.nonempty
  obtain ⟨y, hy_pos, _, heig⟩ := hG.exists_pos_unit_eigenvector_adjSpectralRadius
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty y
  obtain ⟨w, _, hwM⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty y
  have hM_pos : 0 < M := lt_of_lt_of_le (hy_pos w) (Finset.le_sup' y (Finset.mem_univ w))
  refine ⟨M⁻¹ • y, fun v ↦ mul_pos (inv_pos.mpr hM_pos) (hy_pos v), fun v ↦ ?_, ⟨w, ?_⟩, ?_⟩
  · exact (mul_le_mul_of_nonneg_left (Finset.le_sup' y (Finset.mem_univ v))
      (inv_nonneg.mpr hM_pos.le)).trans_eq (inv_mul_cancel₀ hM_pos.ne')
  · change M⁻¹ * y w = 1; rw [← hwM, inv_mul_cancel₀ hM_pos.ne']
  · rw [Matrix.mulVec_smul, heig, smul_comm]

/-- Every connected finite simple graph on a nontrivial vertex type has adjacency spectral radius
at least `1`. -/
theorem one_le_adjSpectralRadius_of_connected_nontrivial [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    1 ≤ G.adjSpectralRadius := by
  classical
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  obtain ⟨z, hzN⟩ := (hG u v).nonempty_neighborSet_left huv
  have hadj : G.Adj u z := hzN
  have hzu : z ≠ u := hadj.ne'
  let c : V → ℝ := fun a ↦ if a = u ∨ a = z then 1 else 0
  have hc : c ≠ 0 := fun h0 ↦ by have := congrFun h0 u; simp [c] at this
  have hcc : c ⬝ᵥ c = 2 := by
    have heq : (fun a : V ↦ c a * c a) = fun a ↦ if a ∈ ({u, z} : Finset V) then 1 else 0 := by
      ext a; by_cases h : a = u ∨ a = z <;> simp [c, h]
    rw [dotProduct, heq, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
      mul_one, Finset.card_pair hzu.symm]
    norm_num
  have hray : 2 ≤ c ⬝ᵥ (G.adjMatrix ℝ *ᵥ c) := by
    rw [dotProduct_mulVec_adjMatrix]
    let f : V × V → ℝ := fun p ↦ if G.Adj p.1 p.2 then c p.1 * c p.2 else 0
    have hnonneg : ∀ p ∈ Finset.univ ×ˢ Finset.univ, p ∉ ({(u, z), (z, u)} : Finset (V × V)) →
        0 ≤ f p := fun p _ _ ↦ by
      dsimp [f]; split_ifs
      · simp [c]; split_ifs <;> norm_num
      · exact le_rfl
    have hsub : ({(u, z), (z, u)} : Finset (V × V)) ⊆ Finset.univ ×ˢ Finset.univ := fun p _ ↦ by
      simp
    calc (2 : ℝ) = f (u, z) + f (z, u) := by simp [f, c, hadj, hadj.symm]; norm_num
      _ = ∑ p ∈ ({(u, z), (z, u)} : Finset (V × V)), f p :=
          (Finset.sum_pair fun h ↦ hzu.symm (congrArg Prod.fst h)).symm
      _ ≤ ∑ p ∈ Finset.univ ×ˢ Finset.univ, f p :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub hnonneg
      _ = ∑ i : V, ∑ j : V, f (i, j) := Finset.sum_product' Finset.univ Finset.univ
            fun i j ↦ f (i, j)
  refine G.le_adjSpectralRadius_of_dotProduct_mulVec hc ?_
  rw [hcc, one_mul]; exact hray

private lemma dotProduct_mulVec_reattachAsPendant_sub (G : SimpleGraph V)
    [DecidableRel G.Adj] {u w : V} (huw : u ≠ w)
    [DecidableRel (reattachAsPendant G u w).Adj] (x : V → ℝ) :
    x ⬝ᵥ ((reattachAsPendant G u w).adjMatrix ℝ *ᵥ x) - x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) =
      2 * x u * (x w - ∑ v ∈ G.neighborFinset u, x v) := by
  rw [dotProduct_mulVec_adjMatrix, dotProduct_mulVec_adjMatrix, ← Finset.sum_sub_distrib]
  classical
  let d : V → V → ℝ := fun a b ↦
    (if (reattachAsPendant G u w).Adj a b then x a * x b else 0) -
      (if G.Adj a b then x a * x b else 0)
  have hinner : ∀ a : V,
      (∑ b : V, (if (reattachAsPendant G u w).Adj a b then x a * x b else 0)) -
        (∑ b : V, (if G.Adj a b then x a * x b else 0)) = ∑ b : V, d a b :=
    fun a ↦ (Finset.sum_sub_distrib _ _).symm
  simp_rw [hinner]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]
  have hrow_u : ∑ b : V, d u b = x u * x w - x u * ∑ v ∈ G.neighborFinset u, x v := by
    simp only [d, Finset.sum_sub_distrib]
    have h1 :
        ∑ b : V, (if (reattachAsPendant G u w).Adj u b then x u * x b else 0) = x u * x w := by
      have heq : ∀ b : V, (if (reattachAsPendant G u w).Adj u b then x u * x b else 0) =
          if b = w then x u * x b else 0 := fun b ↦ by
        by_cases hbw : b = w
        · subst hbw; simp [reattachAsPendant_adj, huw]
        · have hnG' : ¬ (reattachAsPendant G u w).Adj u b :=
            fun h ↦ hbw (reattachAsPendant_adj_left_eq h).2
          simp only [hnG', ↓reduceIte, hbw]
      simp only [heq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have h2 : ∑ b : V, (if G.Adj u b then x u * x b else 0) =
        x u * ∑ v ∈ G.neighborFinset u, x v := by
      rw [← Finset.sum_filter, Finset.mul_sum]
      exact Finset.sum_congr (by ext b; simp [mem_neighborFinset]) fun _ _ ↦ rfl
    rw [h1, h2]
  have hrow_ne : ∀ a ∈ Finset.univ.erase u,
      ∑ b : V, d a b = (if a = w then x a * x u else 0) - (if G.Adj a u then x a * x u else 0) := by
    intro a ha
    have hau : a ≠ u := (Finset.mem_erase.mp ha).1
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]
    have htail : ∑ b ∈ Finset.univ.erase u, d a b = 0 := Finset.sum_eq_zero fun b hb ↦ by
      have hbu : b ≠ u := (Finset.mem_erase.mp hb).1
      have heqv : (reattachAsPendant G u w).Adj a b ↔ G.Adj a b := by
        simp only [reattachAsPendant_adj]
        exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.2.2) fun ⟨_, h2⟩ ↦
          h2.elim (fun ⟨h, _⟩ ↦ (hau h).elim) fun ⟨_, h⟩ ↦ (hbu h).elim,
          fun h ↦ Or.inl ⟨hau, hbu, h⟩⟩
      by_cases hG : G.Adj a b
      · simp only [d, hG, heqv.mpr hG, ↓reduceIte, sub_self]
      · simp only [d, hG, mt heqv.mp hG, ↓reduceIte, sub_self]
    have hhead : d a u =
        (if a = w then x a * x u else 0) - (if G.Adj a u then x a * x u else 0) := by
      by_cases haw : a = w
      · subst haw; simp [d, reattachAsPendant_adj, huw]
      · have hnG' : ¬ (reattachAsPendant G u w).Adj a u :=
          fun h ↦ haw (reattachAsPendant_adj_right_eq h).2
        simp only [d, hnG', ↓reduceIte, haw]
    rw [htail, add_zero, hhead]
  have hsum_ne : ∑ a ∈ Finset.univ.erase u, ∑ b : V, d a b =
      x w * x u - (∑ v ∈ G.neighborFinset u, x v) * x u := by
    rw [Finset.sum_congr rfl hrow_ne, Finset.sum_sub_distrib]
    rw [show ∑ a ∈ Finset.univ.erase u, (if a = w then x a * x u else 0) = x w * x u by
      simp [Finset.mem_erase, huw.symm]]
    rw [← Finset.sum_filter, Finset.sum_mul]
    congr 1; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext a; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
      mem_neighborFinset]
    exact ⟨fun ⟨_, ha⟩ ↦ ha.symm, fun ha ↦ ⟨ha.ne', ha.symm⟩⟩
  rw [hrow_u, hsum_ne]; ring

/-- Perron eigenvector entry lower bound under pendant reattachment: for a connected finite
simple graph `G` on a nontrivial vertex type `V`, if `x` is a strictly positive Perron eigenvector
for `G.adjSpectralRadius` achieving entry `1` at some vertex `w`, and reattaching any non-edge
vertex pair `u, w` as a pendant does not increase `adjSpectralRadius`, then
`G.adjSpectralRadius⁻¹ ≤ x u` for all `u`. -/
theorem inv_adjSpectralRadius_le_of_reattachAsPendant [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {x : V → ℝ}
    (hx_pos : ∀ v, 0 < x v) (hx_max : ∃ w, x w = 1)
    (heig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    (hreattach : ∀ u w : V, u ≠ w → ¬ G.Adj u w →
      (reattachAsPendant G u w).adjSpectralRadius ≤ G.adjSpectralRadius) :
    ∀ u : V, G.adjSpectralRadius⁻¹ ≤ x u := by
  have hρ_ge : 1 ≤ G.adjSpectralRadius := one_le_adjSpectralRadius_of_connected_nontrivial hG
  have hρ_pos : 0 < G.adjSpectralRadius := lt_of_lt_of_le zero_lt_one hρ_ge
  obtain ⟨w, hw⟩ := hx_max
  intro u
  by_cases huw : u = w
  · subst huw; rw [hw]; exact inv_le_one_of_one_le₀ hρ_ge
  · have hrow : G.adjSpectralRadius * x u = ∑ v ∈ G.neighborFinset u, x v := by
      have h := congrFun heig u
      simp only [adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at h; exact h.symm
    have hmul_ge : 1 ≤ x u * G.adjSpectralRadius := by
      by_cases hadj : G.Adj u w
      · have hle := Finset.single_le_sum (fun v _ ↦ (hx_pos v).le)
          ((mem_neighborFinset G u w).mpr hadj)
        linarith
      · have hray' := (reattachAsPendant G u w).adjSpectralRadius_dotProduct_mulVec_le x
        have hle_rho : x ⬝ᵥ ((reattachAsPendant G u w).adjMatrix ℝ *ᵥ x) ≤
            G.adjSpectralRadius * (x ⬝ᵥ x) := hray'.trans (mul_le_mul_of_nonneg_right
          (hreattach u w huw hadj) (Finset.sum_nonneg fun v _ ↦ mul_self_nonneg (x v)))
        have heq_rho : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = G.adjSpectralRadius * (x ⬝ᵥ x) := by
          rw [heig, dotProduct_smul, smul_eq_mul]
        have hdiff : x ⬝ᵥ ((reattachAsPendant G u w).adjMatrix ℝ *ᵥ x) -
            x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) ≤ 0 := by linarith
        rw [dotProduct_mulVec_reattachAsPendant_sub G huw x, hw] at hdiff
        have h1_le : 1 ≤ ∑ v ∈ G.neighborFinset u, x v := by nlinarith [hx_pos u]
        linarith
    exact (inv_le_iff_one_le_mul₀ hρ_pos).mpr hmul_ge

/-- Corollary of `Papers.arxiv_2301_06008.inv_adjSpectralRadius_le_of_reattachAsPendant` for
spectral-extremal `H`-minor-free graphs where `∀ a, 2 ≤ H.degree a`. -/
theorem inv_adjSpectralRadius_le_of_max_not_isMinor {W : Type*} [Fintype W] [Nontrivial V]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hdeg : ∀ a : W, 2 ≤ H.degree a)
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hfree : ¬ IsMinor H G)
    (hmax : ∀ (G' : SimpleGraph V) [DecidableRel G'.Adj],
      ¬ IsMinor H G' → G'.adjSpectralRadius ≤ G.adjSpectralRadius)
    {x : V → ℝ} (hx_pos : ∀ v, 0 < x v) (hx_max : ∃ w, x w = 1)
    (heig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x) :
    ∀ u : V, G.adjSpectralRadius⁻¹ ≤ x u := by
  classical
  exact inv_adjSpectralRadius_le_of_reattachAsPendant hG hx_pos hx_max heig
    fun u w _ _ ↦ hmax (reattachAsPendant G u w) (not_isMinor_reattachAsPendant hdeg hfree)

/-- Counterexample showing the necessity of an extremal or reattachment hypothesis for the Perron
entry lower bound: on `pathGraph 5` (connected with `ρ(P_5) = √3`), the normalized positive Perron
eigenvector `x = ![1 / 2, √3 / 2, 1, √3 / 2, 1 / 2]` has maximum entry `x 2 = 1`, yet
`x 0 = 1 / 2 < 1 / √3`. -/
theorem pathGraph_five_perron_entry_lt_inv_adjSpectralRadius :
    (pathGraph 5).Connected ∧
      ∃ x : Fin 5 → ℝ, (∀ v, 0 < x v) ∧ (∀ v, x v ≤ 1) ∧ (∃ w, x w = 1) ∧
        (pathGraph 5).adjMatrix ℝ *ᵥ x = (pathGraph 5).adjSpectralRadius • x ∧
        x 0 < (pathGraph 5).adjSpectralRadius⁻¹ := by
  have hconn : (pathGraph 5).Connected := connected_pathGraph_add_one 4
  let x : Fin 5 → ℝ := ![1 / 2, √3 / 2, 1, √3 / 2, 1 / 2]
  have hx_pos : ∀ v, 0 < x v := fun v ↦ by fin_cases v <;> simp [x]
  have hsq3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hx_le : ∀ v, x v ≤ 1 := fun v ↦ by
    fin_cases v <;> simp [x] <;> nlinarith [Real.sqrt_nonneg 3]
  have heig_sqrt3 : (pathGraph 5).adjMatrix ℝ *ᵥ x = √3 • x := by
    ext i
    fin_cases i <;>
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, adjMatrix_apply, pathGraph_adj,
        Pi.smul_apply, smul_eq_mul, x] <;> norm_num <;> nlinarith
  have hrho : (pathGraph 5).adjSpectralRadius = √3 := by
    have hne : x ≠ 0 := fun h0 ↦ by have := congrFun h0 2; norm_num [x] at this
    exact (hconn.eq_adjSpectralRadius_of_nonneg_mulVec_eq_smul
      (fun v ↦ (hx_pos v).le) hne heig_sqrt3).symm
  refine ⟨hconn, x, hx_pos, hx_le, ⟨2, by norm_num [x]⟩, hrho ▸ heig_sqrt3, ?_⟩
  rw [hrho, show x 0 = (2 : ℝ)⁻¹ by norm_num [x]]
  exact inv_strictAnti₀ (by positivity) (by nlinarith [Real.sqrt_nonneg 3])

end PerronBounds
end PendantAndPerron
end Papers.arxiv_2301_06008
