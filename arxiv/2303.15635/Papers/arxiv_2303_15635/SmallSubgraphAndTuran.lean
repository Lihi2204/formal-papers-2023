module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dheer Noal Desai, "Spectral Turán problems
   for intersecting even cycles", arXiv:2303.15635, https://arxiv.org/abs/2303.15635, DOI:
   https://doi.org/10.1016/j.laa.2023.11.018. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.NonnegMatrixBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2303_15635.Definitions

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2303_15635.TemplatePathLemmas

/-!
# Small-Subgraph Swap Engine, Spectral-to-Turán Bridge, and Section 1 Remarks

This module establishes three independent building blocks for Dheer Noal Desai, *Spectral Turán
problems for intersecting even cycles* (`main.tex`,
`arXiv:2303.15635`), under standard Lean axioms:

1. **Small-subgraph swap and zero-edge-in-`R` engine** (for
   `\label{theorem small subgraph of intersecting even cycle}`): every subgraph
   `H ⊑ intersectingEvenCycle k` that also embeds into `snkPlusGraph n₀ (kappaVal k)` admits an
   independent set `A` of size at most `kappaVal k` whose complement spans at most one edge in `H`;
   consequently, in any `H`-free graph with a complete bipartite join `(L', R)` of sizes `|L'| = κ`
   and `|R| ≥ 2κ + t + 1`, the induced subgraph `G[R]` is edgeless.
2. **Spectral upper bounds for `fnkGraph` / `snkPlusGraph` and the Turán corollary bridge**
   (`main.tex:141`): explicit upper bounds on `(fnkGraph n κ).adjSpectralRadius` and
   `(snkPlusGraph n κ).adjSpectralRadius`, the Rayleigh average-degree bridge
   `extremalNumber n H ≤ n * spexRadius n H / 2`, and the resulting asymptotic Turán bounds
   `(1 / 2) * (√κ + ε) * n ^ (3 / 2)` and `(1 / 2) * (κ + ε) * n ^ (3 / 2)`.
3. **Section 1 remarks** (`\label{remark one on intersecting cycles and paths}` and
   `\label{remark two on intersecting cycles and paths}`): spectral-extremality transfer to
   subgraphs `H ⊑ C` excluded by the extremal template `T`, minimum color-class size `κ + 1` for
   connected subgraphs excluded by `snkGraph`/`snkPlusGraph`/`fnkGraph`, and the packaged summary
   for `iecDeleteNoncenterEdges`.

## Main declarations

- `exists_indep_subset_card_edgeFinset_sdiff_le_one`
- `card_edgeFinset_induce_eq_zero_of_free_of_isContained_snkPlusGraph`
- `adjSpectralRadius_fnkGraph_le`, `adjSpectralRadius_fnkGraph_le_sqrt_add`,
  `adjSpectralRadius_snkPlusGraph_le_sqrt_add`
- `two_mul_card_edgeFinset_le_card_mul_adjSpectralRadius`,
  `extremalNumber_le_half_mul_spexRadius`
- `eventually_extremalNumber_le_half_sqrt_add_eps`,
  `eventually_extremalNumber_le_half_kappa_add_eps`,
  `eventually_extremalNumber_le_of_spexRadius_le_fnkGraph`,
  `eventually_extremalNumber_le_of_spexRadius_le_snkPlusGraph`
- `isSpexExtremal_iff_iso_of_isContained_of_spectral_unique`,
  `isSpexExtremal_iff_of_isContained_of_spex_unique`
- `le_min_card_bipartition_of_free_snkGraph`,
  `min_card_bipartition_eq_kappaVal_add_one_of_connected_free_snkGraph`,
  `min_card_bipartition_eq_kappaVal_add_one_of_connected_free_snkPlusGraph`,
  `min_card_bipartition_eq_kappaVal_add_one_of_connected_free_fnkGraph`
- `remark_two_iecDeleteNoncenterEdges`

## Source correspondence

Corresponds to `main.tex`, Section 1:
- Turán corollary (`line 141`): `adjSpectralRadius_fnkGraph_le`,
  `adjSpectralRadius_fnkGraph_le_sqrt_add`, `adjSpectralRadius_snkPlusGraph_le_sqrt_add`,
  `extremalNumber_le_half_mul_spexRadius`, `eventually_extremalNumber_le_half_sqrt_add_eps`,
  `eventually_extremalNumber_le_half_kappa_add_eps`,
  `eventually_extremalNumber_le_of_spexRadius_le_fnkGraph`,
  `eventually_extremalNumber_le_of_spexRadius_le_snkPlusGraph`.
- Remark 1 (`lines 147–150`):
  `isSpexExtremal_iff_iso_of_isContained_of_spectral_unique`,
  `isSpexExtremal_iff_of_isContained_of_spex_unique`,
  `le_min_card_bipartition_of_free_snkGraph`,
  `min_card_bipartition_eq_kappaVal_add_one_of_connected_free_snkGraph`,
  `min_card_bipartition_eq_kappaVal_add_one_of_connected_free_snkPlusGraph`,
  `min_card_bipartition_eq_kappaVal_add_one_of_connected_free_fnkGraph`.
- Remark 2 (`lines 167–170`):
  `remark_two_iecDeleteNoncenterEdges`.
- Theorem (`lines 181–184`,
  combinatorial swap and zero-edge-in-`R` step):
  `exists_indep_subset_card_edgeFinset_sdiff_le_one`,
  `card_edgeFinset_induce_eq_zero_of_free_of_isContained_snkPlusGraph`.

## Formalization Notes

None in this module; source statement notes are documented in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2303_15635

open Finset SimpleGraph
open scoped Matrix

/-! ### 1. Small-Subgraph Swap Lemma and Zero-Edge-in-`R` Engine -/

section SmallSubgraphSwap

private lemma card_edgeFinset_induce_sdiff_eq {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (A : Finset W) :
    (H.induce ((Finset.univ \ A : Finset W) : Set W)).edgeFinset.card =
      #(H.edgeFinset.filter fun e ↦ ∀ w ∈ e, w ∉ A) := by
  refine Finset.card_bij (fun e _ ↦ e.map Subtype.val)
    (fun e he ↦ ?_)
    (fun _ _ _ _ h ↦ Sym2.map.injective Subtype.val_injective h)
    (fun e he ↦ ?_)
  · rcases e with ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    have hxy : H.Adj x y := (H.induce ((Finset.univ \ A : Finset W) : Set W)).mem_edgeFinset.mp he
    refine Finset.mem_filter.mpr ⟨H.mem_edgeFinset.mpr hxy, fun w hw ↦ ?_⟩
    rcases Sym2.mem_iff.mp hw with rfl | rfl
    · exact (Finset.mem_sdiff.mp (Finset.mem_coe.mp hx)).2
    · exact (Finset.mem_sdiff.mp (Finset.mem_coe.mp hy)).2
  · rcases e with ⟨x, y⟩
    obtain ⟨heH, hnotA⟩ := Finset.mem_filter.mp he
    have hx : x ∈ ((Finset.univ \ A : Finset W) : Set W) :=
      Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hnotA x (by simp)⟩)
    have hy : y ∈ ((Finset.univ \ A : Finset W) : Set W) :=
      Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hnotA y (by simp)⟩)
    exact ⟨s(⟨x, hx⟩, ⟨y, hy⟩),
      (H.induce ((Finset.univ \ A : Finset W) : Set W)).mem_edgeFinset.mpr
        (H.mem_edgeFinset.mp heH),
      rfl⟩

private lemma card_filter_isLeft_le_fin {W β : Type*} [Fintype W] {m : ℕ}
    (g : W → Fin m ⊕ β) (hg : Function.Injective g) :
    #(Finset.univ.filter fun w : W ↦ (g w).isLeft) ≤ m := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hemp : Finset.univ.filter (fun w : W ↦ (g w).isLeft) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro w hw
      have h1 := (Finset.mem_filter.mp hw).2
      cases hg1 : g w with
      | inl a => exact a.elim0
      | inr _ => simp [hg1] at h1
    simp [hemp]
  · have hle : #(Finset.univ.filter fun w : W ↦ (g w).isLeft) ≤
        #(Finset.univ : Finset (Fin m)) := by
      refine Finset.card_le_card_of_injOn
        (fun w ↦ match g w with | .inl a => a | .inr _ => ⟨0, hm⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun w₁ hw₁ w₂ hw₂ hEq ↦ ?_)
      have h1 := (Finset.mem_filter.mp hw₁).2
      have h2 := (Finset.mem_filter.mp hw₂).2
      cases hg1 : g w₁ with
      | inr _ => simp [hg1] at h1
      | inl a₁ =>
        cases hg2 : g w₂ with
        | inr _ => simp [hg2] at h2
        | inl a₂ =>
          simp only [hg1, hg2] at hEq
          exact hg (by rw [hg1, hg2, hEq])
    simpa using hle

private noncomputable def embedding_finset_of_card_le {α β : Type*}
    {S : Finset α} {T : Finset β} (h : #S ≤ #T) : S ↪ T := by
  let eS : S ≃ Fin #S := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  let eT : T ≃ Fin #T := Fintype.equivFinOfCardEq (Fintype.card_coe T)
  exact (eS.toEmbedding.trans (Fin.castLEEmb h)).trans eT.symm.toEmbedding

/-- **Small-subgraph swap lemma**: if `H ⊑ intersectingEvenCycle k` (`∀ i, 2 ≤ k i`) and
`H ⊑ snkPlusGraph n₀ (kappaVal k)`, then `H` has an independent set `A` of size at most
`kappaVal k` whose complement spans at most one edge in `H`. -/
theorem exists_indep_subset_card_edgeFinset_sdiff_le_one {t n₀ : ℕ}
    {k : Fin t → ℕ} (hk : ∀ i, 2 ≤ k i) {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (hsub : H ⊑ intersectingEvenCycle k)
    (hplus : H ⊑ snkPlusGraph n₀ (kappaVal k)) :
    ∃ A : Finset W, #A ≤ kappaVal k ∧
      (∀ u ∈ A, ∀ v ∈ A, ¬ H.Adj u v) ∧
      (H.induce ((Finset.univ \ A : Finset W) : Set W)).edgeFinset.card ≤ 1 := by
  obtain ⟨ψ⟩ := hsub
  obtain ⟨φ⟩ := hplus
  let X : Finset W := Finset.univ.filter fun w ↦ ψ w ∈ iecEvenPart k
  let Y : Finset W := Finset.univ.filter fun w ↦ ψ w ∈ iecOddPart k
  have hiec_bip := isBipartiteWith_intersectingEvenCycle k
  have hXY_disj : Disjoint X Y := by
    rw [Finset.disjoint_left]
    intro w hwX hwY
    exact Set.disjoint_left.mp hiec_bip.1.disjoint
      (Finset.mem_coe.mpr (Finset.mem_filter.mp hwX).2)
      (Finset.mem_coe.mpr (Finset.mem_filter.mp hwY).2)
  have hXY_adj : ∀ {u v : W}, H.Adj u v → (u ∈ X ∧ v ∈ Y) ∨ (u ∈ Y ∧ v ∈ X) := by
    intro u v huv
    rcases hiec_bip.1.mem_of_adj (ψ.toHom.map_adj huv) with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact Or.inl ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
    · exact Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
  have hdeg_Y : ∀ y ∈ Y, H.degree y ≤ 2 := by
    intro y hy
    have hψy : ψ y ∈ iecOddPart k := (Finset.mem_filter.mp hy).2
    calc H.degree y
        = #(H.neighborFinset y) := (H.card_neighborFinset_eq_degree y).symm
      _ ≤ #((intersectingEvenCycle k).neighborFinset (ψ y)) :=
          Finset.card_le_card_of_injOn ψ
            (fun z hz ↦ ((intersectingEvenCycle k).mem_neighborFinset _ _).mpr
              (ψ.toHom.map_adj ((H.mem_neighborFinset _ _).mp hz)))
            (fun _ _ _ _ h ↦ ψ.injective h)
      _ = (intersectingEvenCycle k).degree (ψ y) :=
          (intersectingEvenCycle k).card_neighborFinset_eq_degree (ψ y)
      _ = 2 := degree_intersectingEvenCycle_oddPart hk hψy
  let edgesOut : Finset W → Finset (Sym2 W) :=
    fun A ↦ H.edgeFinset.filter fun e ↦ ∀ w ∈ e, w ∉ A
  let A₀ : Finset W := Finset.univ.filter fun w ↦ (φ w).isLeft
  have hA₀_card : #A₀ ≤ kappaVal k := card_filter_isLeft_le_fin φ φ.injective
  have hA₀_edge : #(edgesOut A₀) ≤ 1 := by
    refine Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ ↦ ?_
    have hmap : ∀ e ∈ edgesOut A₀,
        ∃ h2 : 2 ≤ n₀ - kappaVal k,
          e.map φ = s(.inr ⟨0, by omega⟩, .inr ⟨1, by omega⟩) := by
      intro e he
      rcases e with ⟨x, y⟩
      obtain ⟨heH, hnotA₀⟩ := Finset.mem_filter.mp he
      have hxy : (snkPlusGraph n₀ (kappaVal k)).Adj (φ x) (φ y) :=
        φ.toHom.map_adj (H.mem_edgeFinset.mp heH)
      cases hfx : φ x with
      | inl a =>
        exact False.elim (hnotA₀ x (by simp)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hfx]⟩))
      | inr b₁ =>
        cases hfy : φ y with
        | inl a =>
          exact False.elim (hnotA₀ y (by simp)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hfy]⟩))
        | inr b₂ =>
          rw [hfx, hfy, snkPlusGraph_adj_inr_inr] at hxy
          have hb₁ : b₁.1 < n₀ - kappaVal k := b₁.2
          have hb₂ : b₂.1 < n₀ - kappaVal k := b₂.2
          have h2 : 2 ≤ n₀ - kappaVal k := by omega
          refine ⟨h2, ?_⟩
          change s(φ x, φ y) = s(.inr ⟨0, by omega⟩, .inr ⟨1, by omega⟩)
          rw [hfx, hfy]
          simp only [Sym2.eq_iff, Sum.inr.injEq, Fin.ext_iff]
          exact hxy
    obtain ⟨h2, hm₁⟩ := hmap e₁ he₁
    obtain ⟨_, hm₂⟩ := hmap e₂ he₂
    exact Sym2.map.injective φ.injective (hm₁.trans hm₂.symm)
  let valid : Finset (Finset W) :=
    Finset.univ.powerset.filter fun A ↦ #A ≤ kappaVal k ∧ #(edgesOut A) ≤ 1
  have hA₀_valid : A₀ ∈ valid :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hA₀_card, hA₀_edge⟩
  obtain ⟨A, hA_valid, hA_min⟩ :=
    valid.exists_min_image (fun S ↦ #(S ∩ Y)) ⟨A₀, hA₀_valid⟩
  obtain ⟨_, hA_card, hA_edge⟩ := Finset.mem_filter.mp hA_valid
  have hA_ind : ∀ u ∈ A, ∀ v ∈ A, ¬ H.Adj u v := by
    intro u hu v hv huv
    have hcontra : ∀ x ∈ A, ∀ y ∈ A, x ∈ X → y ∈ Y → H.Adj x y → False := by
      intro x hx y hy _ hyY hxy
      let S : Finset W := H.neighborFinset y \ A
      have hx_inter : x ∈ H.neighborFinset y ∩ A :=
        Finset.mem_inter.mpr ⟨(H.mem_neighborFinset y x).mpr hxy.symm, hx⟩
      have hcard_inter : 1 ≤ #(H.neighborFinset y ∩ A) := Finset.card_pos.mpr ⟨x, hx_inter⟩
      have hcard_sum : #S + #(H.neighborFinset y ∩ A) = #(H.neighborFinset y) :=
        Finset.card_sdiff_add_card_inter (H.neighborFinset y) A
      have hdeg_y : #(H.neighborFinset y) ≤ 2 := by
        rw [H.card_neighborFinset_eq_degree y]; exact hdeg_Y y hyY
      have hS_le : #S ≤ 1 := by omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hS_le with hS0 | hS1
      · have hS_empty : S = ∅ := Finset.card_eq_zero.mp hS0
        let A' : Finset W := A.erase y
        have hA'_card : #A' ≤ kappaVal k := (Finset.card_erase_le).trans hA_card
        have hA'_edge : #(edgesOut A') ≤ 1 := by
          refine (Finset.card_le_card fun e he ↦ ?_).trans hA_edge
          rcases e with ⟨a, b⟩
          obtain ⟨heH, hnotA'⟩ := Finset.mem_filter.mp he
          have hab : H.Adj a b := H.mem_edgeFinset.mp heH
          have ha_notA' : a ∉ A' := hnotA' a (by simp)
          have hb_notA' : b ∉ A' := hnotA' b (by simp)
          have hne_y : ∀ {p q : W}, H.Adj p q → p ∉ A' → q ∉ A' → p ≠ y := by
            intro p q hpq _ hq hp
            subst hp
            have hq_mem : q ∈ A := by
              by_contra hqA
              have hqS : q ∈ S :=
                Finset.mem_sdiff.mpr ⟨(H.mem_neighborFinset p q).mpr hpq, hqA⟩
              rw [hS_empty] at hqS
              exact Finset.notMem_empty q hqS
            exact hq (Finset.mem_erase.mpr ⟨(H.ne_of_adj hpq).symm, hq_mem⟩)
          have ha_ne : a ≠ y := hne_y hab ha_notA' hb_notA'
          have hb_ne : b ≠ y := hne_y hab.symm hb_notA' ha_notA'
          refine Finset.mem_filter.mpr ⟨heH, fun w hw ↦ ?_⟩
          rcases Sym2.mem_iff.mp hw with rfl | rfl
          · exact fun hwa ↦ ha_notA' (Finset.mem_erase.mpr ⟨ha_ne, hwa⟩)
          · exact fun hwb ↦ hb_notA' (Finset.mem_erase.mpr ⟨hb_ne, hwb⟩)
        have hA'_valid : A' ∈ valid :=
          Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hA'_card, hA'_edge⟩
        have hlt : #(A' ∩ Y) < #(A ∩ Y) := by
          have heq : A' ∩ Y = (A ∩ Y).erase y := by
            ext w; simp [A', Finset.mem_erase]
          rw [heq]
          exact Finset.card_erase_lt_of_mem (Finset.mem_inter.mpr ⟨hy, hyY⟩)
        exact absurd (hA_min A' hA'_valid) (not_le_of_gt hlt)
      · obtain ⟨x', hx'S⟩ := Finset.card_eq_one.mp hS1
        have hx'_mem : x' ∈ S := by rw [hx'S]; exact Finset.mem_singleton_self x'
        obtain ⟨hx'_nb, hx'_notA⟩ := Finset.mem_sdiff.mp hx'_mem
        have hyx' : H.Adj y x' := (H.mem_neighborFinset y x').mp hx'_nb
        have hx'_X : x' ∈ X := by
          rcases hXY_adj hyx' with ⟨hyX, _⟩ | ⟨_, hx'X⟩
          · exact False.elim (Finset.disjoint_left.mp hXY_disj hyX hyY)
          · exact hx'X
        have hx'_notY : x' ∉ Y := Finset.disjoint_left.mp hXY_disj hx'_X
        let A' : Finset W := insert x' (A.erase y)
        have hx'_not_erase : x' ∉ A.erase y := fun h ↦ hx'_notA (Finset.mem_erase.mp h).2
        have hA'_card : #A' ≤ kappaVal k := by
          have hcard_eq : #A' = #A := by
            rw [Finset.card_insert_of_notMem hx'_not_erase, Finset.card_erase_of_mem hy]
            have hpos : 1 ≤ #A := Finset.card_pos.mpr ⟨y, hy⟩
            omega
          omega
        have hA'_edge : #(edgesOut A') ≤ 1 := by
          refine (Finset.card_le_card fun e he ↦ ?_).trans hA_edge
          rcases e with ⟨a, b⟩
          obtain ⟨heH, hnotA'⟩ := Finset.mem_filter.mp he
          have hab : H.Adj a b := H.mem_edgeFinset.mp heH
          have ha_notA' : a ∉ A' := hnotA' a (by simp)
          have hb_notA' : b ∉ A' := hnotA' b (by simp)
          have hne_y : ∀ {p q : W}, H.Adj p q → p ∉ A' → q ∉ A' → p ≠ y := by
            intro p q hpq _ hq hp
            subst hp
            by_cases hqA : q ∈ A
            · exact hq (Finset.mem_insert_of_mem
                (Finset.mem_erase.mpr ⟨(H.ne_of_adj hpq).symm, hqA⟩))
            · have hqS : q ∈ S :=
                Finset.mem_sdiff.mpr ⟨(H.mem_neighborFinset p q).mpr hpq, hqA⟩
              rw [hx'S, Finset.mem_singleton] at hqS
              exact hq (hqS ▸ Finset.mem_insert_self x' _)
          have ha_ne : a ≠ y := hne_y hab ha_notA' hb_notA'
          have hb_ne : b ≠ y := hne_y hab.symm hb_notA' ha_notA'
          refine Finset.mem_filter.mpr ⟨heH, fun w hw ↦ ?_⟩
          rcases Sym2.mem_iff.mp hw with rfl | rfl
          · exact fun hwa ↦
              ha_notA' (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨ha_ne, hwa⟩))
          · exact fun hwb ↦
              hb_notA' (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hb_ne, hwb⟩))
        have hA'_valid : A' ∈ valid :=
          Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hA'_card, hA'_edge⟩
        have hlt : #(A' ∩ Y) < #(A ∩ Y) := by
          have heq : A' ∩ Y = (A ∩ Y).erase y := by
            ext w
            simp only [A', Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
            constructor
            · rintro ⟨rfl | ⟨hne, hwA⟩, hwY⟩
              · exact False.elim (hx'_notY hwY)
              · exact ⟨hne, hwA, hwY⟩
            · rintro ⟨hne, hwA, hwY⟩
              exact ⟨Or.inr ⟨hne, hwA⟩, hwY⟩
          rw [heq]
          exact Finset.card_erase_lt_of_mem (Finset.mem_inter.mpr ⟨hy, hyY⟩)
        exact absurd (hA_min A' hA'_valid) (not_le_of_gt hlt)
    rcases hXY_adj huv with ⟨huX, hvY⟩ | ⟨huY, hvX⟩
    · exact hcontra u hu v hv huX hvY huv
    · exact hcontra v hv u hu hvX huY huv.symm
  refine ⟨A, hA_card, hA_ind, ?_⟩
  rw [card_edgeFinset_induce_sdiff_eq]
  exact hA_edge

/-- **Zero-edge-in-`R` engine**: if `H ⊑ intersectingEvenCycle k` (`∀ i, 2 ≤ k i`),
`H ⊑ snkPlusGraph n₀ (kappaVal k)`, and `G` is `H`-free with disjoint vertex sets `L', R` such that
`#L' = kappaVal k`, `2 * kappaVal k + t + 1 ≤ #R`, and every vertex of `L'` is adjacent to every
vertex of `R`, then `G[R]` has no edges. -/
theorem card_edgeFinset_induce_eq_zero_of_free_of_isContained_snkPlusGraph {t n₀ : ℕ}
    {k : Fin t → ℕ} (hk : ∀ i, 2 ≤ k i)
    {W : Type*} {H : SimpleGraph W}
    (hsub : H ⊑ intersectingEvenCycle k)
    (hplus : H ⊑ snkPlusGraph n₀ (kappaVal k))
    {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {L' R : Finset V} (hfree : H.Free G)
    (hdisj : Disjoint L' R) (hL' : #L' = kappaVal k)
    (hR : 2 * kappaVal k + t + 1 ≤ #R)
    (hLR : ∀ u ∈ L', ∀ r ∈ R, G.Adj u r) :
    (G.induce (R : Set V)).edgeFinset.card = 0 := by
  classical
  obtain ⟨ψ⟩ := hsub
  have : Finite W := Finite.of_injective ψ ψ.injective
  let _ : Fintype W := Fintype.ofFinite W
  have hW_card : Fintype.card W ≤ 2 * kappaVal k + t + 1 := by
    rw [← card_intersectingEvenCycle hk]
    exact Fintype.card_le_of_injective ψ ψ.injective
  by_contra hne0
  have hGR_ne : (G.induce (R : Set V)).edgeFinset.Nonempty :=
    Finset.card_pos.mp (Nat.pos_of_ne_zero hne0)
  obtain ⟨eR, heR⟩ := hGR_ne
  rcases eR with ⟨⟨r₁, hr₁⟩, ⟨r₂, hr₂⟩⟩
  have hr₁₂ : G.Adj r₁ r₂ := (G.induce (R : Set V)).mem_edgeFinset.mp heR
  have hr₁_ne_r₂ : r₁ ≠ r₂ := G.ne_of_adj hr₁₂
  obtain ⟨A, hA_card, hA_ind, hB_edge⟩ :=
    exists_indep_subset_card_edgeFinset_sdiff_le_one hk ⟨ψ⟩ hplus
  let B : Finset W := Finset.univ \ A
  have hB_card : #B ≤ #R := by
    calc #B ≤ #(Finset.univ : Finset W) := Finset.card_le_card (Finset.subset_univ _)
      _ = Fintype.card W := Finset.card_univ
      _ ≤ 2 * kappaVal k + t + 1 := hW_card
      _ ≤ #R := hR
  let fA : A ↪ L' := embedding_finset_of_card_le (hL' ▸ hA_card)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hB_edge with hB0 | hB1
  · let fB : B ↪ R := embedding_finset_of_card_le hB_card
    let f : W → V := fun w ↦
      if hw : w ∈ A then (fA ⟨w, hw⟩).1
      else (fB ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw⟩⟩).1
    have hf_inj : Function.Injective f := by
      intro u v huv
      by_cases hu : u ∈ A <;> by_cases hv : v ∈ A
      · simp only [f, hu, hv, ↓reduceDIte] at huv
        exact congrArg Subtype.val (fA.injective (Subtype.ext huv))
      · simp only [f, hu, hv, ↓reduceDIte] at huv
        exact False.elim (Finset.disjoint_left.mp hdisj (fA ⟨u, hu⟩).2
          (huv ▸ (fB ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩).2))
      · simp only [f, hu, hv, ↓reduceDIte] at huv
        exact False.elim (Finset.disjoint_left.mp hdisj (fA ⟨v, hv⟩).2
          (huv.symm ▸ (fB ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩⟩).2))
      · simp only [f, hu, hv, ↓reduceDIte] at huv
        exact congrArg Subtype.val (fB.injective (Subtype.ext huv))
    apply hfree
    refine ⟨⟨f, fun {u v} huv ↦ ?_⟩, hf_inj⟩
    by_cases hu : u ∈ A <;> by_cases hv : v ∈ A
    · exact False.elim (hA_ind u hu v hv huv)
    · simp only [f, hu, hv, ↓reduceDIte]
      exact hLR _ (fA ⟨u, hu⟩).2 _
        (fB ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩).2
    · simp only [f, hu, hv, ↓reduceDIte]
      exact (hLR _ (fA ⟨v, hv⟩).2 _
        (fB ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩⟩).2).symm
    · have heB : s((⟨u, Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩)⟩ :
          (B : Set W)),
          ⟨v, Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩)⟩) ∈
          (H.induce (B : Set W)).edgeFinset :=
        (H.induce (B : Set W)).mem_edgeFinset.mpr huv
      rw [Finset.card_eq_zero.mp hB0] at heB
      exact False.elim (Finset.notMem_empty _ heB)
  · obtain ⟨eB, heB_eq⟩ := Finset.card_eq_one.mp hB1
    rcases eB with ⟨⟨b₁, hb₁_coe⟩, ⟨b₂, hb₂_coe⟩⟩
    have hb₁B : b₁ ∈ B := Finset.mem_coe.mp hb₁_coe
    have hb₂B : b₂ ∈ B := Finset.mem_coe.mp hb₂_coe
    have hb₁₂ : H.Adj b₁ b₂ := by
      have hmem : s((⟨b₁, hb₁_coe⟩ : (B : Set W)), ⟨b₂, hb₂_coe⟩) ∈
          (H.induce (B : Set W)).edgeFinset := by
        rw [heB_eq]; exact Finset.mem_singleton_self _
      exact (H.induce (B : Set W)).mem_edgeFinset.mp hmem
    have hb₁_ne_b₂ : b₁ ≠ b₂ := H.ne_of_adj hb₁₂
    let B' : Finset W := (B.erase b₁).erase b₂
    let R' : Finset V := (R.erase r₁).erase r₂
    have hB'_card : #B' ≤ #R' := by
      have h1 : #B' = #B - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hb₁_ne_b₂.symm, hb₂B⟩),
          Finset.card_erase_of_mem hb₁B]
        omega
      have h2 : #R' = #R - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hr₁_ne_r₂.symm, Finset.mem_coe.mp hr₂⟩),
          Finset.card_erase_of_mem (Finset.mem_coe.mp hr₁)]
        omega
      omega
    let fB' : B' ↪ R' := embedding_finset_of_card_le hB'_card
    let f : W → V := fun w ↦
      if hw : w ∈ A then (fA ⟨w, hw⟩).1
      else if h1 : w = b₁ then r₁
      else if h2 : w = b₂ then r₂
      else (fB' ⟨w, Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr
        ⟨h1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw⟩⟩⟩⟩).1
    have hf_mem_R : ∀ w (hw : w ∉ A), f w ∈ R := by
      intro w hw
      simp only [f, hw, ↓reduceDIte]
      split_ifs with h1 h2
      · exact Finset.mem_coe.mp hr₁
      · exact Finset.mem_coe.mp hr₂
      · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase
          (fB' ⟨w, Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr
            ⟨h1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw⟩⟩⟩⟩).2)
    have hf_inj : Function.Injective f := by
      intro u v huv
      by_cases hu : u ∈ A <;> by_cases hv : v ∈ A
      · simp only [f, hu, hv, ↓reduceDIte] at huv
        exact congrArg Subtype.val (fA.injective (Subtype.ext huv))
      · have hfu : f u ∈ L' := by simp only [f, hu, ↓reduceDIte]; exact (fA ⟨u, hu⟩).2
        exact False.elim (Finset.disjoint_left.mp hdisj hfu (huv ▸ hf_mem_R v hv))
      · have hfv : f v ∈ L' := by simp only [f, hv, ↓reduceDIte]; exact (fA ⟨v, hv⟩).2
        exact False.elim (Finset.disjoint_left.mp hdisj hfv (huv.symm ▸ hf_mem_R u hu))
      · have hB'_ne : ∀ y : B', (fB' y).1 ≠ r₁ ∧ (fB' y).1 ≠ r₂ := fun y ↦
          ⟨(Finset.mem_erase.mp (Finset.mem_of_mem_erase (fB' y).2)).1,
            (Finset.mem_erase.mp (fB' y).2).1⟩
        simp only [f, hu, hv, ↓reduceDIte] at huv
        split_ifs at huv with hu1 hv1 hv2 hu2 hv1' hv2' hu2'
        · exact hu1.trans hv1.symm
        · exact False.elim (hr₁_ne_r₂ huv)
        · exact False.elim ((hB'_ne _).1 huv.symm)
        · exact False.elim (hr₁_ne_r₂ huv.symm)
        · exact hu2.trans hv2'.symm
        · exact False.elim ((hB'_ne _).2 huv.symm)
        · exact False.elim ((hB'_ne _).1 huv)
        · exact False.elim ((hB'_ne _).2 huv)
        · exact congrArg Subtype.val (fB'.injective (Subtype.ext huv))
    apply hfree
    refine ⟨⟨f, fun {u v} huv ↦ ?_⟩, hf_inj⟩
    by_cases hu : u ∈ A <;> by_cases hv : v ∈ A
    · exact False.elim (hA_ind u hu v hv huv)
    · have hfu : f u ∈ L' := by simp only [f, hu, ↓reduceDIte]; exact (fA ⟨u, hu⟩).2
      exact hLR _ hfu _ (hf_mem_R v hv)
    · have hfv : f v ∈ L' := by simp only [f, hv, ↓reduceDIte]; exact (fA ⟨v, hv⟩).2
      exact (hLR _ hfv _ (hf_mem_R u hu)).symm
    · have he_mem : s((⟨u, Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩)⟩ :
          (B : Set W)),
          ⟨v, Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩)⟩) ∈
          (H.induce (B : Set W)).edgeFinset :=
        (H.induce (B : Set W)).mem_edgeFinset.mpr huv
      rw [heB_eq, Finset.mem_singleton, Sym2.eq_iff] at he_mem
      rcases he_mem with ⟨hu1, hv2⟩ | ⟨hu2, hv1⟩
      · have hu_eq : u = b₁ := congrArg Subtype.val hu1
        have hv_eq : v = b₂ := congrArg Subtype.val hv2
        subst hu_eq hv_eq
        simp only [f, hu, hv, hb₁_ne_b₂.symm, ↓reduceDIte]
        exact hr₁₂
      · have hu_eq : u = b₂ := congrArg Subtype.val hu2
        have hv_eq : v = b₁ := congrArg Subtype.val hv1
        subst hu_eq hv_eq
        simp only [f, hu, hv, hb₁_ne_b₂.symm, ↓reduceDIte]
        exact hr₁₂.symm

end SmallSubgraphSwap

/-! ### 2. Spectral Radius Upper Bounds for `fnkGraph`/`snkPlusGraph` and Turán Bridge -/

section SpectralUpperAndTuran

/-- Explicit spectral radius upper bound for `fnkGraph n κ` when `1 ≤ κ` and `κ ≤ n`:
`λ(F_{n,κ}) ≤ (κ + √(κ² + 4κ(n - κ))) / 2`. -/
theorem adjSpectralRadius_fnkGraph_le {n κ : ℕ} (hκ : 1 ≤ κ) (hκn : κ ≤ n) :
    (fnkGraph n κ).adjSpectralRadius ≤
      ((κ : ℝ) + Real.sqrt ((κ : ℝ) ^ 2 + 4 * (κ : ℝ) * ((n : ℝ) - (κ : ℝ)))) / 2 := by
  have hκR : (1 : ℝ) ≤ (κ : ℝ) := Nat.one_le_cast.mpr hκ
  have hκnR : (κ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hκn
  rcases eq_or_lt_of_le hκn with rfl | hlt
  · have hnn : ∀ i j : Fin κ ⊕ Fin (κ - κ), 0 ≤ (fnkGraph κ κ).adjMatrix ℝ i j := fun i j ↦ by
      simp only [adjMatrix_apply]; split_ifs <;> norm_num
    have : Nonempty (Fin κ ⊕ Fin (κ - κ)) := ⟨.inl ⟨0, hκ⟩⟩
    have hrow : ∀ v : Fin κ ⊕ Fin (κ - κ), ∑ u, (fnkGraph κ κ).adjMatrix ℝ v u ≤ (κ : ℝ) := by
      intro v
      have hsum : ∑ u, (fnkGraph κ κ).adjMatrix ℝ v u = ((fnkGraph κ κ).degree v : ℝ) := by
        simp [adjMatrix_apply, ← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
      rw [hsum]
      have hdeg_le : (fnkGraph κ κ).degree v ≤ κ := by
        calc (fnkGraph κ κ).degree v
            = #((fnkGraph κ κ).neighborFinset v) :=
              ((fnkGraph κ κ).card_neighborFinset_eq_degree v).symm
          _ ≤ #(Finset.univ : Finset (Fin κ ⊕ Fin (κ - κ))) :=
              Finset.card_le_card (Finset.subset_univ _)
          _ = κ := by simp
      exact_mod_cast hdeg_le
    have hbound : (fnkGraph κ κ).adjSpectralRadius ≤ (κ : ℝ) :=
      Matrix.realSpectralRadius_le_of_rowSum_le hnn hrow
    have hrhs : ((κ : ℝ) + Real.sqrt ((κ : ℝ) ^ 2 + 4 * (κ : ℝ) * ((κ : ℝ) - (κ : ℝ)))) / 2 =
        (κ : ℝ) := by
      rw [sub_self, mul_zero, add_zero, Real.sqrt_sq (by linarith)]
      ring
    rwa [hrhs]
  · have hdiff_pos : (0 : ℝ) < (n : ℝ) - (κ : ℝ) := by
      have : (κ : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hlt
      linarith
    have hrad_gt : (κ : ℝ) ^ 2 < (κ : ℝ) ^ 2 + 4 * (κ : ℝ) * ((n : ℝ) - (κ : ℝ)) := by nlinarith
    have hsqrt_gt : (κ : ℝ) < Real.sqrt ((κ : ℝ) ^ 2 + 4 * (κ : ℝ) * ((n : ℝ) - (κ : ℝ))) := calc
      (κ : ℝ) = Real.sqrt ((κ : ℝ) ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ < Real.sqrt ((κ : ℝ) ^ 2 + 4 * (κ : ℝ) * ((n : ℝ) - (κ : ℝ))) :=
          Real.sqrt_lt_sqrt (sq_nonneg _) hrad_gt
    let μ : ℝ := ((κ : ℝ) + Real.sqrt ((κ : ℝ) ^ 2 + 4 * (κ : ℝ) * ((n : ℝ) - (κ : ℝ)))) / 2
    have hμ_gt : (κ : ℝ) < μ := by dsimp [μ]; linarith
    have hμ_sq : μ * (μ - (κ : ℝ)) = (κ : ℝ) * ((n : ℝ) - (κ : ℝ)) := by
      have hsq : Real.sqrt ((κ : ℝ) ^ 2 + 4 * (κ : ℝ) * ((n : ℝ) - (κ : ℝ))) ^ 2 =
          (κ : ℝ) ^ 2 + 4 * (κ : ℝ) * ((n : ℝ) - (κ : ℝ)) :=
        Real.sq_sqrt (by nlinarith)
      dsimp [μ]
      nlinarith
    let w : Fin κ ⊕ Fin (n - κ) → ℝ := Sum.elim (fun _ ↦ μ - 1) (fun _ ↦ (κ : ℝ))
    have hw_pos : ∀ v, 0 < w v := fun v ↦ by
      cases v <;> simp only [w, Sum.elim_inl, Sum.elim_inr] <;> linarith
    have hAw : ∀ v, ((fnkGraph n κ).adjMatrix ℝ *ᵥ w) v ≤ μ * w v := by
      intro v
      rw [adjMatrix_mulVec_apply]
      cases v with
      | inl a =>
        have hnb : (fnkGraph n κ).neighborFinset (.inl a) =
            ((Finset.univ.erase a).map ⟨Sum.inl, Sum.inl_injective⟩) ∪
              ((Finset.univ : Finset (Fin (n - κ))).map ⟨Sum.inr, Sum.inr_injective⟩) := by
          ext x
          cases x with
          | inl a' => simp [mem_neighborFinset, ne_comm]
          | inr b => simp [mem_neighborFinset]
        rw [hnb, Finset.sum_union (Finset.disjoint_left.mpr (by simp)), Finset.sum_map,
          Finset.sum_map]
        simp only [Function.Embedding.coeFn_mk, w, Sum.elim_inl, Sum.elim_inr, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        rw [Nat.cast_sub hκ, Nat.cast_one, Nat.cast_sub hκn]
        nlinarith
      | inr b =>
        have hnb : (fnkGraph n κ).neighborFinset (.inr b) =
            ((Finset.univ : Finset (Fin κ)).map ⟨Sum.inl, Sum.inl_injective⟩) ∪
              (((maxMatchingGraph (n - κ)).neighborFinset b).map ⟨Sum.inr, Sum.inr_injective⟩) := by
          ext x
          cases x with
          | inl a => simp [mem_neighborFinset]
          | inr b' => simp [mem_neighborFinset]
        rw [hnb, Finset.sum_union (Finset.disjoint_left.mpr (by simp)), Finset.sum_map,
          Finset.sum_map]
        simp only [Function.Embedding.coeFn_mk, w, Sum.elim_inl, Sum.elim_inr, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, card_neighborFinset_eq_degree, nsmul_eq_mul]
        have hdeg : ((maxMatchingGraph (n - κ)).degree b : ℝ) ≤ 1 := by
          exact_mod_cast degree_maxMatchingGraph_le_one (n - κ) b
        nlinarith
    have : Nonempty (Fin κ ⊕ Fin (n - κ)) := ⟨.inl ⟨0, hκ⟩⟩
    obtain ⟨x, hx_nn, hx1, hx_eig⟩ :=
      (fnkGraph n κ).exists_unit_nonneg_eigenvector_adjSpectralRadius
    have hx_ne : x ≠ 0 := fun h0 ↦ by rw [h0] at hx1; simp at hx1
    obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hx_ne
    have hxw_pos : 0 < x ⬝ᵥ w := Finset.sum_pos'
      (fun v _ ↦ mul_nonneg (hx_nn v) (hw_pos v).le)
      ⟨v₀, Finset.mem_univ v₀, mul_pos ((hx_nn v₀).lt_of_ne' hv₀) (hw_pos v₀)⟩
    have hdot_le : (fnkGraph n κ).adjSpectralRadius * (x ⬝ᵥ w) ≤ μ * (x ⬝ᵥ w) := calc
      (fnkGraph n κ).adjSpectralRadius * (x ⬝ᵥ w)
          = ((fnkGraph n κ).adjSpectralRadius • x) ⬝ᵥ w := by rw [smul_dotProduct, smul_eq_mul]
      _ = ((fnkGraph n κ).adjMatrix ℝ *ᵥ x) ⬝ᵥ w := by rw [hx_eig]
      _ = x ⬝ᵥ ((fnkGraph n κ).adjMatrix ℝ *ᵥ w) := by
          rw [← (fnkGraph n κ).isSymm_adjMatrix.dotProduct_mulVec_comm, dotProduct_comm]
      _ ≤ x ⬝ᵥ (μ • w) :=
          Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (hAw v) (hx_nn v)
      _ = μ * (x ⬝ᵥ w) := by rw [dotProduct_smul, smul_eq_mul]
    exact le_of_mul_le_mul_right hdot_le hxw_pos

/-- Coarse spectral radius upper bound `λ(F_{n,κ}) ≤ √(κ n) + κ` for `1 ≤ κ ≤ n`. -/
theorem adjSpectralRadius_fnkGraph_le_sqrt_add {n κ : ℕ} (hκ : 1 ≤ κ) (hκn : κ ≤ n) :
    (fnkGraph n κ).adjSpectralRadius ≤ Real.sqrt ((κ : ℝ) * (n : ℝ)) + (κ : ℝ) := by
  have h1 := adjSpectralRadius_fnkGraph_le hκ hκn
  have hsqrt_le : Real.sqrt ((κ : ℝ) ^ 2 + 4 * (κ : ℝ) * ((n : ℝ) - (κ : ℝ))) ≤
      2 * Real.sqrt ((κ : ℝ) * (n : ℝ)) := by
    have h4 : (2 : ℝ) * Real.sqrt ((κ : ℝ) * (n : ℝ)) = Real.sqrt (4 * ((κ : ℝ) * (n : ℝ))) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    rw [h4]
    exact Real.sqrt_le_sqrt (by nlinarith)
  linarith [Nat.cast_nonneg (α := ℝ) κ]

/-- Coarse spectral radius upper bound `λ(S_{n,κ}^+) ≤ √(κ n) + κ` for `1 ≤ κ ≤ n`. -/
theorem adjSpectralRadius_snkPlusGraph_le_sqrt_add {n κ : ℕ} (hκ : 1 ≤ κ) (hκn : κ ≤ n) :
    (snkPlusGraph n κ).adjSpectralRadius ≤ Real.sqrt ((κ : ℝ) * (n : ℝ)) + (κ : ℝ) :=
  (adjSpectralRadius_mono (snkPlusGraph_le_fnkGraph n κ)).trans
    (adjSpectralRadius_fnkGraph_le_sqrt_add hκ hκn)

/-- Average-degree spectral bound `2 * e(G) ≤ |V| * λ(G)` for every finite simple graph `G`. -/
theorem two_mul_card_edgeFinset_le_card_mul_adjSpectralRadius {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * (G.edgeFinset.card : ℝ) ≤ (Fintype.card V : ℝ) * G.adjSpectralRadius := by
  have hray := G.adjSpectralRadius_dotProduct_mulVec_le (fun _ : V ↦ (1 : ℝ))
  have hlhs : (fun _ : V ↦ (1 : ℝ)) ⬝ᵥ (G.adjMatrix ℝ *ᵥ (fun _ : V ↦ (1 : ℝ))) =
      2 * (G.edgeFinset.card : ℝ) := by
    have hsum : (fun _ : V ↦ (1 : ℝ)) ⬝ᵥ (G.adjMatrix ℝ *ᵥ (fun _ : V ↦ (1 : ℝ))) =
        ∑ v : V, (G.degree v : ℝ) := by
      simp only [dotProduct, one_mul, adjMatrix_mulVec_apply, Finset.sum_const,
        card_neighborFinset_eq_degree, nsmul_eq_mul, mul_one]
    rw [hsum, ← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges, Nat.cast_mul, Nat.cast_ofNat]
  have hrhs : (fun _ : V ↦ (1 : ℝ)) ⬝ᵥ (fun _ : V ↦ (1 : ℝ)) = (Fintype.card V : ℝ) := by
    simp [dotProduct]
  rw [hlhs, hrhs] at hray
  linarith

/-- **Spectral-to-Turán bridge**: for every `n : ℕ` and graph `H`,
`ex(n, H) ≤ n * spex(n, H) / 2`. -/
theorem extremalNumber_le_half_mul_spexRadius (n : ℕ) {W : Type*} (H : SimpleGraph W) :
    (extremalNumber n H : ℝ) ≤ (n : ℝ) * spexRadius n H / 2 := by
  have hm_nn : 0 ≤ (n : ℝ) * spexRadius n H / 2 :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg n) (spexRadius_nonneg n H)) zero_le_two
  have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
  have hex : (extremalNumber n H : ℝ) = (extremalNumber (Fintype.card (Fin n)) H : ℝ) := by
    rw [hcard]
  rw [hex, extremalNumber_le_iff_of_nonneg (V := Fin n) H hm_nn]
  intro G _ hfree
  have h2 := two_mul_card_edgeFinset_le_card_mul_adjSpectralRadius G
  rw [hcard] at h2
  have hsp := adjSpectralRadius_le_spexRadius hfree hcard
  have hmul : (n : ℝ) * G.adjSpectralRadius ≤ (n : ℝ) * spexRadius n H :=
    mul_le_mul_of_nonneg_left hsp (Nat.cast_nonneg n)
  linarith

/-- From an eventual bound `spex(n, H) ≤ √(κ n) + κ`, for every `ε > 0` eventually
`ex(n, H) ≤ (1 / 2) * (√κ + ε) * n ^ (3 / 2)`. -/
theorem eventually_extremalNumber_le_half_sqrt_add_eps {W : Type*} {H : SimpleGraph W} {κ : ℕ}
    (hspex : ∀ᶠ n : ℕ in Filter.atTop,
      spexRadius n H ≤ Real.sqrt ((κ : ℝ) * (n : ℝ)) + (κ : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (extremalNumber n H : ℝ) ≤ (1 / 2) * (Real.sqrt (κ : ℝ) + ε) * (n : ℝ) ^ ((3 : ℝ) / 2) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (((κ : ℝ) / ε) ^ 2)
  filter_upwards [hspex, Filter.eventually_ge_atTop (max N 1)] with n hn_spex hn_ge
  have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn_ge
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_le : ((κ : ℝ) / ε) ^ 2 ≤ (n : ℝ) :=
    hN.trans (Nat.cast_le.mpr (le_trans (le_max_left N 1) hn_ge))
  have hκ_le : (κ : ℝ) ≤ ε * Real.sqrt (n : ℝ) := by
    have hdiv : (κ : ℝ) / ε ≤ Real.sqrt (n : ℝ) := by
      have := Real.sqrt_le_sqrt hN_le
      rwa [Real.sqrt_sq (div_nonneg (Nat.cast_nonneg κ) hε.le)] at this
    exact (div_le_iff₀ hε).mp hdiv |>.trans_eq (mul_comm _ _)
  have hpow : (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) * Real.sqrt (n : ℝ) := by
    have h32 : (3 : ℝ) / 2 = (1 : ℝ) + (1 : ℝ) / 2 := by norm_num
    rw [h32, Real.rpow_add hn_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hsqrt_mul : Real.sqrt ((κ : ℝ) * (n : ℝ)) = Real.sqrt (κ : ℝ) * Real.sqrt (n : ℝ) :=
    Real.sqrt_mul (Nat.cast_nonneg κ) (n : ℝ)
  have hex := extremalNumber_le_half_mul_spexRadius n H
  rw [hpow]
  have hsp : spexRadius n H ≤ (Real.sqrt (κ : ℝ) + ε) * Real.sqrt (n : ℝ) := by
    rw [add_mul, ← hsqrt_mul]
    linarith
  have hmul : (n : ℝ) * spexRadius n H ≤
      (n : ℝ) * ((Real.sqrt (κ : ℝ) + ε) * Real.sqrt (n : ℝ)) :=
    mul_le_mul_of_nonneg_left hsp hn_pos.le
  linarith

/-- From an eventual bound `spex(n, H) ≤ √(κ n) + κ`, for every `ε > 0` eventually
`ex(n, H) ≤ (1 / 2) * (κ + ε) * n ^ (3 / 2)`. -/
theorem eventually_extremalNumber_le_half_kappa_add_eps {W : Type*} {H : SimpleGraph W} {κ : ℕ}
    (hspex : ∀ᶠ n : ℕ in Filter.atTop,
      spexRadius n H ≤ Real.sqrt ((κ : ℝ) * (n : ℝ)) + (κ : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (extremalNumber n H : ℝ) ≤ (1 / 2) * ((κ : ℝ) + ε) * (n : ℝ) ^ ((3 : ℝ) / 2) := by
  have hsqrt_le_κ : Real.sqrt (κ : ℝ) ≤ (κ : ℝ) := by
    rcases eq_or_ne κ 0 with rfl | hκ0
    · simp
    · have hκ1 : (1 : ℝ) ≤ (κ : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hκ0)
      calc Real.sqrt (κ : ℝ) ≤ Real.sqrt ((κ : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = (κ : ℝ) := Real.sqrt_sq (by linarith)
  filter_upwards [eventually_extremalNumber_le_half_sqrt_add_eps hspex hε] with n hn
  have hrpow_nn : 0 ≤ (n : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  exact hn.trans (by gcongr)

/-- Turán corollary bridge when `spex(n, H) ≤ λ(F_{n,κ})` for all large `n` (`1 ≤ κ`). -/
theorem eventually_extremalNumber_le_of_spexRadius_le_fnkGraph {W : Type*} {H : SimpleGraph W}
    {κ : ℕ} (hκ : 1 ≤ κ)
    (hspex : ∃ N₀ : ℕ, ∀ n ≥ N₀, spexRadius n H ≤ (fnkGraph n κ).adjSpectralRadius)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (extremalNumber n H : ℝ) ≤ (1 / 2) * (Real.sqrt (κ : ℝ) + ε) * (n : ℝ) ^ ((3 : ℝ) / 2) ∧
        (extremalNumber n H : ℝ) ≤ (1 / 2) * ((κ : ℝ) + ε) * (n : ℝ) ^ ((3 : ℝ) / 2) := by
  obtain ⟨N₀, hN₀⟩ := hspex
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      spexRadius n H ≤ Real.sqrt ((κ : ℝ) * (n : ℝ)) + (κ : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop (max N₀ κ)] with n hn
    exact (hN₀ n (le_trans (le_max_left _ _) hn)).trans
      (adjSpectralRadius_fnkGraph_le_sqrt_add hκ (le_trans (le_max_right _ _) hn))
  exact (eventually_extremalNumber_le_half_sqrt_add_eps hev hε).and
    (eventually_extremalNumber_le_half_kappa_add_eps hev hε)

/-- Turán corollary bridge when `spex(n, H) ≤ λ(S_{n,κ}^+)` for all large `n` (`1 ≤ κ`). -/
theorem eventually_extremalNumber_le_of_spexRadius_le_snkPlusGraph {W : Type*} {H : SimpleGraph W}
    {κ : ℕ} (hκ : 1 ≤ κ)
    (hspex : ∃ N₀ : ℕ, ∀ n ≥ N₀, spexRadius n H ≤ (snkPlusGraph n κ).adjSpectralRadius)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (extremalNumber n H : ℝ) ≤ (1 / 2) * (Real.sqrt (κ : ℝ) + ε) * (n : ℝ) ^ ((3 : ℝ) / 2) ∧
        (extremalNumber n H : ℝ) ≤ (1 / 2) * ((κ : ℝ) + ε) * (n : ℝ) ^ ((3 : ℝ) / 2) := by
  obtain ⟨N₀, hN₀⟩ := hspex
  refine eventually_extremalNumber_le_of_spexRadius_le_fnkGraph hκ ⟨N₀, fun n hn ↦ ?_⟩ hε
  exact (hN₀ n hn).trans (adjSpectralRadius_mono (snkPlusGraph_le_fnkGraph n κ))

end SpectralUpperAndTuran

/-! ### 3. Section 1 Remarks -/

section SectionOneRemarks

/-- **Spectral-extremality transfer (spectral uniqueness form)**: if `H ⊑ C`, `H.Free T`, and
every `C`-free graph `G` on `V` (with `|V| = |V_T|`) satisfying `λ(T) ≤ λ(G)` is isomorphic to
`T`, then `G.IsSpexExtremal H ↔ Nonempty (G ≃g T)` and `G.IsSpexExtremal H ↔ G.IsSpexExtremal C`.
-/
theorem isSpexExtremal_iff_iso_of_isContained_of_spectral_unique
    {W₁ W₂ V V_T : Type*} [Fintype V] [Fintype V_T]
    {H : SimpleGraph W₁} {C : SimpleGraph W₂} {T : SimpleGraph V_T} [DecidableRel T.Adj]
    (hsub : H ⊑ C) (hfreeT : H.Free T) (hcard : Fintype.card V = Fintype.card V_T)
    (huniq : ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
      C.Free G → T.adjSpectralRadius ≤ G.adjSpectralRadius → Nonempty (G ≃g T))
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.IsSpexExtremal H ↔ Nonempty (G ≃g T)) ∧ (G.IsSpexExtremal H ↔ G.IsSpexExtremal C) := by
  classical
  let e : V ≃ V_T := Fintype.equivOfCardEq hcard
  let T_V : SimpleGraph V := T.comap e.toEmbedding
  let isoTV : T_V ≃g T := { toEquiv := e, map_rel_iff' := Iff.rfl }
  have hfreeH_TV : H.Free T_V := (free_congr_right isoTV).mpr hfreeT
  have hfreeC_of_H : ∀ {G' : SimpleGraph V}, H.Free G' → C.Free G' :=
    fun hG' hC' ↦ hG' (hsub.trans hC')
  have hfreeC_TV : C.Free T_V := hfreeC_of_H hfreeH_TV
  have hle_T : ∀ (G' : SimpleGraph V) [DecidableRel G'.Adj],
      C.Free G' → G'.adjSpectralRadius ≤ T.adjSpectralRadius := by
    intro G' _ hC'
    by_contra! hgt
    obtain ⟨isoG'⟩ := huniq G' hC' hgt.le
    exact hgt.ne' isoG'.adjSpectralRadius_eq
  have hTV_H : T_V.IsSpexExtremal H :=
    ⟨hfreeH_TV, fun G' _ hG' ↦
      (hle_T G' (hfreeC_of_H hG')).trans_eq isoTV.adjSpectralRadius_eq.symm⟩
  have hTV_C : T_V.IsSpexExtremal C :=
    ⟨hfreeC_TV, fun G' _ hG' ↦ (hle_T G' hG').trans_eq isoTV.adjSpectralRadius_eq.symm⟩
  have hiff_H : G.IsSpexExtremal H ↔ Nonempty (G ≃g T) := by
    constructor
    · intro hG
      have hge : T.adjSpectralRadius ≤ G.adjSpectralRadius :=
        isoTV.adjSpectralRadius_eq.symm.trans_le (hG.adjSpectralRadius_le hfreeH_TV)
      exact huniq G (hfreeC_of_H hG.free) hge
    · rintro ⟨isoG⟩
      exact (SimpleGraph.Iso.isSpexExtremal_iff (isoG.trans isoTV.symm) H).mpr hTV_H
  have hiff_C : G.IsSpexExtremal C ↔ Nonempty (G ≃g T) := by
    constructor
    · intro hG
      have hge : T.adjSpectralRadius ≤ G.adjSpectralRadius :=
        isoTV.adjSpectralRadius_eq.symm.trans_le (hG.adjSpectralRadius_le hfreeC_TV)
      exact huniq G hG.free hge
    · rintro ⟨isoG⟩
      exact (SimpleGraph.Iso.isSpexExtremal_iff (isoG.trans isoTV.symm) C).mpr hTV_C
  exact ⟨hiff_H, hiff_H.trans hiff_C.symm⟩

/-- **Spectral-extremality transfer (`IsSpexExtremal` uniqueness form)**: if `H ⊑ C`, `H.Free T`,
and `T` is the unique `C`-extremal graph on `V` (with `|V| = |V_T|`), then `T` is also the unique
`H`-extremal graph on `V` and `G.IsSpexExtremal H ↔ G.IsSpexExtremal C`. -/
theorem isSpexExtremal_iff_of_isContained_of_spex_unique
    {W₁ W₂ V V_T : Type*} [Fintype V] [Fintype V_T]
    {H : SimpleGraph W₁} {C : SimpleGraph W₂} {T : SimpleGraph V_T}
    (hsub : H ⊑ C) (hfreeT : H.Free T) (hcard : Fintype.card V = Fintype.card V_T)
    (hC : ∀ (G : SimpleGraph V) [DecidableRel G.Adj], G.IsSpexExtremal C ↔ Nonempty (G ≃g T))
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.IsSpexExtremal H ↔ Nonempty (G ≃g T)) ∧ (G.IsSpexExtremal H ↔ G.IsSpexExtremal C) := by
  classical
  let e : V ≃ V_T := Fintype.equivOfCardEq hcard
  let T_V : SimpleGraph V := T.comap e.toEmbedding
  let isoTV : T_V ≃g T := { toEquiv := e, map_rel_iff' := Iff.rfl }
  have hTV_C : T_V.IsSpexExtremal C := (hC T_V).mpr ⟨isoTV⟩
  refine isSpexExtremal_iff_iso_of_isContained_of_spectral_unique hsub hfreeT hcard ?_ G
  intro G' _ hC' hge
  refine (hC G').mp ⟨hC', fun G'' _ hC'' ↦ ?_⟩
  exact (hTV_C.adjSpectralRadius_le hC'').trans (isoTV.adjSpectralRadius_eq.trans_le hge)

/-- Any bipartite graph `H` on a finite type `W` with covering bipartition `(X, Y)` that is
`snkGraph n κ`-free for some `n ≥ |W| + κ` must have `κ + 1 ≤ min #X #Y`. -/
theorem le_min_card_bipartition_of_free_snkGraph {W : Type*} [Fintype W] {H : SimpleGraph W}
    {X Y : Finset W} (hbip : H.IsBipartiteWith (X : Set W) (Y : Set W))
    (hcov : (X : Set W) ∪ (Y : Set W) = Set.univ)
    {n κ : ℕ} (hn : Fintype.card W + κ ≤ n) (hfree : H.Free (snkGraph n κ)) :
    κ + 1 ≤ min #X #Y := by
  have hle_left : ∀ {A B : Finset W}, H.IsBipartiteWith (A : Set W) (B : Set W) →
      (A : Set W) ∪ (B : Set W) = Set.univ → κ + 1 ≤ #A := by
    intro A B hAB hAB_cov
    by_contra! hA
    have hA_le : #A ≤ κ := by omega
    have hB_le : #B ≤ n - κ := by
      have hB_card : #B ≤ Fintype.card W := Finset.card_le_univ B
      omega
    have hkb : H ⊑ completeBipartiteGraph (Fin #A) (Fin #B) :=
      isContained_completeBipartiteGraph_of_isBipartiteWith hAB hAB_cov
    let f : Fin #A ⊕ Fin #B → Fin κ ⊕ Fin (n - κ) :=
      Sum.map (Fin.castLE hA_le) (Fin.castLE hB_le)
    have hf_inj : Function.Injective f :=
      Sum.map_injective.mpr ⟨Fin.castLE_injective hA_le, Fin.castLE_injective hB_le⟩
    have hkb_snk : completeBipartiteGraph (Fin #A) (Fin #B) ⊑ snkGraph n κ := by
      refine ⟨⟨f, fun {u v} huv ↦ ?_⟩, hf_inj⟩
      cases u <;> cases v <;> simp_all [f, completeBipartiteGraph_adj]
    exact hfree (hkb.trans hkb_snk)
  exact le_min (hle_left hbip hcov)
    (hle_left hbip.symm (by rw [Set.union_comm]; exact hcov))

/-- Any connected subgraph `H ⊑ intersectingEvenCycle k` (`∀ i, 2 ≤ k i`) with covering
bipartition `(X, Y)` that is `snkGraph n (kappaVal k)`-free for some `n ≥ |W| + kappaVal k` has
`min #X #Y = kappaVal k + 1`. -/
theorem min_card_bipartition_eq_kappaVal_add_one_of_connected_free_snkGraph {t : ℕ}
    {k : Fin t → ℕ} (hk : ∀ i, 2 ≤ k i) {W : Type*} [Fintype W] {H : SimpleGraph W}
    (hconn : H.Connected) (hsub : H ⊑ intersectingEvenCycle k)
    {X Y : Finset W} (hbip : H.IsBipartiteWith (X : Set W) (Y : Set W))
    (hcov : (X : Set W) ∪ (Y : Set W) = Set.univ)
    {n : ℕ} (hn : Fintype.card W + kappaVal k ≤ n)
    (hfree : H.Free (snkGraph n (kappaVal k))) :
    min #X #Y = kappaVal k + 1 := by
  classical
  have hge := le_min_card_bipartition_of_free_snkGraph hbip hcov hn hfree
  obtain ⟨ψ⟩ := hsub
  let A_H : Finset W := Finset.univ.filter fun w ↦ ψ w ∈ iecEvenPart k
  let B_H : Finset W := Finset.univ.filter fun w ↦ ψ w ∈ iecOddPart k
  have hiec := isBipartiteWith_intersectingEvenCycle k
  have hAB_disj : Disjoint A_H B_H := by
    rw [Finset.disjoint_left]
    intro w hwA hwB
    exact Set.disjoint_left.mp hiec.1.disjoint
      (Finset.mem_coe.mpr (Finset.mem_filter.mp hwA).2)
      (Finset.mem_coe.mpr (Finset.mem_filter.mp hwB).2)
  have hAB_bip : H.IsBipartiteWith (A_H : Set W) (B_H : Set W) := by
    refine ⟨Finset.disjoint_coe.mpr hAB_disj, fun u v huv ↦ ?_⟩
    rcases hiec.1.mem_of_adj (ψ.toHom.map_adj huv) with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact Or.inl ⟨Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩),
        Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)⟩
    · exact Or.inr ⟨Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩),
        Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)⟩
  have hAB_cov : (A_H : Set W) ∪ (B_H : Set W) = Set.univ := by
    ext w
    have hw := hiec.2.symm ▸ Set.mem_univ (ψ w)
    simpa [A_H, B_H] using hw
  have hA_le : #A_H ≤ kappaVal k + 1 := by
    rw [← card_iecEvenPart hk]
    exact Finset.card_le_card_of_injOn ψ
      (fun w hw ↦ (Finset.mem_filter.mp hw).2)
      (fun _ _ _ _ h ↦ ψ.injective h)
  have hle : min #X #Y ≤ kappaVal k + 1 := by
    rcases isBipartiteWith_eq_or_eq_swap_of_connected hconn hAB_bip hAB_cov hbip hcov with
        ⟨hX, hY⟩ | ⟨hX, hY⟩
    · rw [Finset.coe_inj.mp hX, Finset.coe_inj.mp hY]
      exact (min_le_left _ _).trans hA_le
    · rw [Finset.coe_inj.mp hX, Finset.coe_inj.mp hY]
      exact (min_le_right _ _).trans hA_le
  exact le_antisymm hle hge

/-- Any connected subgraph `H ⊑ intersectingEvenCycle k` (`∀ i, 2 ≤ k i`) with covering
bipartition `(X, Y)` that is `snkPlusGraph n (kappaVal k)`-free for some `n ≥ |W| + kappaVal k`
has `min #X #Y = kappaVal k + 1`. -/
theorem min_card_bipartition_eq_kappaVal_add_one_of_connected_free_snkPlusGraph {t : ℕ}
    {k : Fin t → ℕ} (hk : ∀ i, 2 ≤ k i) {W : Type*} [Fintype W] {H : SimpleGraph W}
    (hconn : H.Connected) (hsub : H ⊑ intersectingEvenCycle k)
    {X Y : Finset W} (hbip : H.IsBipartiteWith (X : Set W) (Y : Set W))
    (hcov : (X : Set W) ∪ (Y : Set W) = Set.univ)
    {n : ℕ} (hn : Fintype.card W + kappaVal k ≤ n)
    (hfree : H.Free (snkPlusGraph n (kappaVal k))) :
    min #X #Y = kappaVal k + 1 :=
  min_card_bipartition_eq_kappaVal_add_one_of_connected_free_snkGraph hk hconn hsub hbip hcov hn
    (fun h ↦ hfree (h.trans ⟨Hom.ofLE (snkGraph_le_snkPlusGraph n (kappaVal k)),
      Function.injective_id⟩))

/-- Any connected subgraph `H ⊑ intersectingEvenCycle k` (`∀ i, 2 ≤ k i`) with covering
bipartition `(X, Y)` that is `fnkGraph n (kappaVal k)`-free for some `n ≥ |W| + kappaVal k` has
`min #X #Y = kappaVal k + 1`. -/
theorem min_card_bipartition_eq_kappaVal_add_one_of_connected_free_fnkGraph {t : ℕ}
    {k : Fin t → ℕ} (hk : ∀ i, 2 ≤ k i) {W : Type*} [Fintype W] {H : SimpleGraph W}
    (hconn : H.Connected) (hsub : H ⊑ intersectingEvenCycle k)
    {X Y : Finset W} (hbip : H.IsBipartiteWith (X : Set W) (Y : Set W))
    (hcov : (X : Set W) ∪ (Y : Set W) = Set.univ)
    {n : ℕ} (hn : Fintype.card W + kappaVal k ≤ n)
    (hfree : H.Free (fnkGraph n (kappaVal k))) :
    min #X #Y = kappaVal k + 1 :=
  min_card_bipartition_eq_kappaVal_add_one_of_connected_free_snkPlusGraph hk hconn hsub hbip hcov hn
    (fun h ↦ hfree (h.trans ⟨Hom.ofLE (snkPlusGraph_le_fnkGraph n (kappaVal k)),
      Function.injective_id⟩))

/-- Deleting at most one non-central edge from each constituent cycle of `intersectingEvenCycle k`
(`1 ≤ t`, `∀ i, 2 ≤ k i`), with at least one edge deleted, produces a connected bipartite subgraph
whose smallest color class has size `kappaVal k + 1`, which is `snkGraph n (kappaVal k)`-free yet
embeds into both `snkPlusGraph n (kappaVal k)` and `fnkGraph n (kappaVal k)` whenever
`2 * kappaVal k + t + 1 ≤ n`. -/
theorem remark_two_iecDeleteNoncenterEdges {t : ℕ} (ht : 1 ≤ t) {k : Fin t → ℕ}
    (hk : ∀ i, 2 ≤ k i) {del : ∀ i : Fin t, Option (Fin (2 * k i - 2))}
    (hdel : ∃ i₀, (del i₀).isSome) {n : ℕ} (hn : 2 * kappaVal k + t + 1 ≤ n) :
    iecDeleteNoncenterEdges k del ⊑ intersectingEvenCycle k ∧
      (iecDeleteNoncenterEdges k del).Connected ∧
      (∀ X Y : Finset (Option (Σ i : Fin t, Fin (2 * k i - 1))),
        (iecDeleteNoncenterEdges k del).IsBipartiteWith (X : Set _) (Y : Set _) →
        (X : Set (Option (Σ i : Fin t, Fin (2 * k i - 1)))) ∪ (Y : Set _) = Set.univ →
        min #X #Y = kappaVal k + 1) ∧
      (iecDeleteNoncenterEdges k del).Free (snkGraph n (kappaVal k)) ∧
      iecDeleteNoncenterEdges k del ⊑ snkPlusGraph n (kappaVal k) ∧
      iecDeleteNoncenterEdges k del ⊑ fnkGraph n (kappaVal k) :=
  ⟨iecDeleteNoncenterEdges_isContained_intersectingEvenCycle k del,
    connected_iecDeleteNoncenterEdges hk del,
    min_card_bipartition_iecDeleteNoncenterEdges ht hk del,
    free_iecDeleteNoncenterEdges_snkGraph ht hk del n,
    iecDeleteNoncenterEdges_isContained_snkPlusGraph hk hdel hn,
    iecDeleteNoncenterEdges_isContained_fnkGraph hk hdel hn⟩

end SectionOneRemarks

end Papers.arxiv_2303_15635
