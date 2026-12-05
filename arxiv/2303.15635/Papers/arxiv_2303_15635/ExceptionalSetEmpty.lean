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
public import Papers.arxiv_2303_15635.Definitions

import PaperLib.Combinatorics.SpectralGraph.SpectralOperations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2303_15635.AlmostBipartiteAndMinors
import Papers.arxiv_2303_15635.SpectralAndConnectedLemmas
import Papers.arxiv_2303_15635.StructuralWeightLemmas
import Papers.arxiv_2303_15635.TemplatePathLemmas

/-!
# Neighborhood Eigenweight Lower Bound and Emptiness of the Exceptional Set (`arXiv:2303.15635`)

This module formalizes the uniform neighborhood Perron-weight lower bound and the emptiness of the
exceptional vertex set $\mathcal{E}$—together with the resulting complete bipartite spanning
subgraph $K_{\kappa, n - \kappa}$—from Section 4 of Dheer Noal Desai, *Spectral Turán problems for
intersecting even cycles* (`main.tex`, `arXiv:2303.15635`), under
standard Lean axioms.

## Main declarations

- `sum_neighborFinset_ge_of_isContained_iec`, `sum_neighborFinset_ge_of_isSpexExtremal`:
  uniform lower bound `κ - 1 / (16 * κ ^ 2) ≤ ∑ w ∈ G.neighborFinset v, x w` on the Perron
  eigenweight in the neighborhood of every vertex `v`.
- `exceptionalSet_eq_empty_of_isContained_iec`, `exceptionalSet_eq_empty_of_isSpexExtremal`:
  emptiness `exceptionalSet G x η = ∅`, covering partition `L' ∪ R = Finset.univ` with `#L' = κ`,
  and containment `completeBipartiteGraph (Fin κ) (Fin (|V| - κ)) ⊑ G`.

## Source correspondence

Corresponds to `main.tex`, Section 4:
- Lemma 4.5 (`lines 683–692`):
  `sum_neighborFinset_ge_of_isContained_iec`, `sum_neighborFinset_ge_of_isSpexExtremal`.
- Lemma 4.7 (`lines 705–724`):
  `exceptionalSet_eq_empty_of_isContained_iec`, `exceptionalSet_eq_empty_of_isSpexExtremal`.

## Formalization Notes

None in this module; source statement notes are documented in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2303_15635

open Finset SimpleGraph
open scoped Matrix

/-! ### 1. Vertex-Rewiring Helpers for the Neighborhood Eigenweight Bound -/

section RewiringHelpers

/-- Graph obtained from `G` by removing all edges incident to `v` and making `v` adjacent precisely
to the vertices in `S` (where `v ∉ S`). -/
private def rewireVertexToSet {V : Type*} (G : SimpleGraph V) (S : Finset V) {v : V}
    (hv : v ∉ S) : SimpleGraph V where
  Adj a b := (a ≠ v ∧ b ≠ v ∧ G.Adj a b) ∨ (a = v ∧ b ∈ S) ∨ (a ∈ S ∧ b = v)
  symm := ⟨fun _ _ hab ↦ by
    rcases hab with ⟨ha, hb, h⟩ | ⟨rfl, hb⟩ | ⟨ha, rfl⟩
    · exact Or.inl ⟨hb, ha, h.symm⟩
    · exact Or.inr (Or.inr ⟨hb, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, ha⟩)⟩
  loopless := ⟨fun a ha ↦ by
    rcases ha with ⟨_, _, h⟩ | ⟨rfl, h⟩ | ⟨h, rfl⟩
    · exact G.loopless.irrefl a h
    · exact hv h
    · exact hv h⟩

private instance instDecidableRelRewireVertexToSetAdj {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {v : V} (hv : v ∉ S) :
    DecidableRel (rewireVertexToSet G S hv).Adj := fun a b ↦
  inferInstanceAs (Decidable ((a ≠ v ∧ b ≠ v ∧ G.Adj a b) ∨ (a = v ∧ b ∈ S) ∨ (a ∈ S ∧ b = v)))

private lemma rewireVertexToSet_adj_left {V : Type*} {G : SimpleGraph V} {S : Finset V} {v : V}
    (hv : v ∉ S) (b : V) :
    (rewireVertexToSet G S hv).Adj v b ↔ b ∈ S := by
  constructor
  · rintro (⟨hvv, _, _⟩ | ⟨_, hb⟩ | ⟨hvS, _⟩)
    · exact False.elim (hvv rfl)
    · exact hb
    · exact False.elim (hv hvS)
  · intro hb
    exact Or.inr (Or.inl ⟨rfl, hb⟩)

private lemma dotProduct_rewireVertexToSet_sub {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {v : V} (hv : v ∉ S) (x : V → ℝ) :
    x ⬝ᵥ (((rewireVertexToSet G S hv).adjMatrix ℝ - G.adjMatrix ℝ) *ᵥ x) =
      2 * x v * ((∑ u ∈ S, x u) - ∑ w ∈ G.neighborFinset v, x w) := by
  let G' := rewireVertexToSet G S hv
  rw [dotProduct_adjMatrix_sub_mulVec G G' x x]
  let f : V → V → ℝ := fun a b ↦
    ((if G'.Adj a b then (1 : ℝ) else 0) - (if G.Adj a b then 1 else 0)) * (x a * x b)
  change ∑ a : V, ∑ b : V, f a b = 2 * x v * ((∑ u ∈ S, x u) - ∑ w ∈ G.neighborFinset v, x w)
  have hsymm : ∀ a b : V, f a b = f b a := fun a b ↦ by
    simp only [f, G'.adj_comm, G.adj_comm, mul_comm (x a) (x b)]
  have hdiag : f v v = 0 := by
    simp [f]
  have hzero_off : ∀ a b : V, a ≠ v → b ≠ v → f a b = 0 := fun a b ha hb ↦ by
    have hiff : G'.Adj a b ↔ G.Adj a b := by
      constructor
      · rintro (⟨_, _, h⟩ | ⟨hav, _⟩ | ⟨_, hbv⟩)
        · exact h
        · exact False.elim (ha hav)
        · exact False.elim (hb hbv)
      · intro h
        exact Or.inl ⟨ha, hb, h⟩
    simp [f, hiff]
  have hsplit : ∑ a : V, ∑ b : V, f a b =
      (∑ b : V, f v b) + ∑ a ∈ Finset.univ.erase v, ∑ b : V, f a b := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
  have herase : ∑ a ∈ Finset.univ.erase v, ∑ b : V, f a b = ∑ a ∈ Finset.univ.erase v, f a v := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hav : a ≠ v := (Finset.mem_erase.mp ha).1
    exact Finset.sum_eq_single v (fun b _ hbv ↦ hzero_off a b hav hbv)
      (fun hv_not ↦ False.elim (hv_not (Finset.mem_univ v)))
  have herase_full : ∑ a ∈ Finset.univ.erase v, f a v = ∑ b : V, f v b := by
    have hadd : f v v + ∑ a ∈ Finset.univ.erase v, f a v = ∑ a : V, f a v :=
      Finset.add_sum_erase Finset.univ (fun a ↦ f a v) (Finset.mem_univ v)
    rw [hdiag, zero_add] at hadd
    rw [hadd]
    exact Finset.sum_congr rfl fun a _ ↦ hsymm a v
  have hrow : ∑ b : V, f v b = x v * ((∑ u ∈ S, x u) - ∑ w ∈ G.neighborFinset v, x w) := by
    have h1 : ∀ b : V, f v b =
        (if b ∈ S then x v * x b else 0) - (if b ∈ G.neighborFinset v then x v * x b else 0) := by
      intro b
      simp only [f, G', rewireVertexToSet_adj_left hv b, ← G.mem_neighborFinset v b]
      split_ifs <;> ring
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter, ← Finset.mul_sum]
    ring
  rw [hsplit, herase, herase_full, hrow]
  ring

private lemma adjSpectralRadius_lt_rewireVertexToSet {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {v : V} (hv : v ∉ S) {x : V → ℝ}
    (hx_v : 0 < x v) (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    (hlt : ∑ w ∈ G.neighborFinset v, x w < ∑ u ∈ S, x u) :
    G.adjSpectralRadius < (rewireVertexToSet G S hv).adjSpectralRadius := by
  have hx_ne : x ≠ 0 := Function.ne_iff.mpr ⟨v, hx_v.ne'⟩
  refine adjSpectralRadius_lt_of_quad_sub_pos hx_ne hx_eig ?_
  rw [dotProduct_rewireVertexToSet_sub G S hv x]
  have hdiff : 0 < (∑ u ∈ S, x u) - ∑ w ∈ G.neighborFinset v, x w := sub_pos.mpr hlt
  positivity

private lemma free_rewireVertexToSet_of_card_lt_commonRSet {V W_H : Type*} [Fintype V]
    [Fintype W_H] {G : SimpleGraph V} {H : SimpleGraph W_H} {S : Finset V}
    {v : V} (hv : v ∉ S) (hfree : H.Free G) (hcard : Fintype.card W_H < #(commonRSet G S)) :
    H.Free (rewireVertexToSet G S hv) := by
  classical
  let G' := rewireVertexToSet G S hv
  rintro ⟨f⟩
  by_cases hhit : ∃ w₀ : W_H, f w₀ = v
  · obtain ⟨w₀, hw₀⟩ := hhit
    let used : Finset V := Finset.univ.image f
    have hused_le : #used ≤ Fintype.card W_H := by
      calc #used ≤ #(Finset.univ : Finset W_H) := Finset.card_image_le
        _ = Fintype.card W_H := Finset.card_univ
    have hdiff_pos : 0 < #(commonRSet G S \ used) := by
      have hsub := Finset.card_le_card_sdiff_add_card (s := commonRSet G S) (t := used)
      omega
    obtain ⟨r, hr⟩ := Finset.card_pos.mp hdiff_pos
    have hrR : r ∈ commonRSet G S := (Finset.mem_sdiff.mp hr).1
    have hr_unused : r ∉ used := (Finset.mem_sdiff.mp hr).2
    let g : W_H → V := fun w ↦ if w = w₀ then r else f w
    have hg_inj : Function.Injective g := by
      intro w₁ w₂ heq
      dsimp only [g] at heq
      split_ifs at heq with h1 h2
      · exact h1.trans h2.symm
      · exact False.elim (hr_unused (Finset.mem_image.mpr ⟨w₂, Finset.mem_univ _, heq.symm⟩))
      · exact False.elim (hr_unused (Finset.mem_image.mpr ⟨w₁, Finset.mem_univ _, heq⟩))
      · exact f.injective heq
    refine hfree ⟨⟨g, fun {a b} hab ↦ ?_⟩, hg_inj⟩
    have hadj' : G'.Adj (f a) (f b) := f.toHom.map_adj hab
    dsimp only [g]
    by_cases ha : a = w₀
    · have hb : b ≠ w₀ := fun h ↦ H.ne_of_adj hab (ha.trans h.symm)
      simp only [ha, hb, ↓reduceIte]
      rw [ha, hw₀] at hadj'
      have hfbS : f b ∈ S := (rewireVertexToSet_adj_left hv (f b)).mp hadj'
      exact (mem_commonRSet.mp hrR (f b) hfbS).symm
    · by_cases hb : b = w₀
      · simp only [ha, hb, ↓reduceIte]
        rw [hb, hw₀] at hadj'
        have hfaS : f a ∈ S := (rewireVertexToSet_adj_left hv (f a)).mp hadj'.symm
        exact mem_commonRSet.mp hrR (f a) hfaS
      · simp only [ha, hb, ↓reduceIte]
        have hfa_ne : f a ≠ v := fun h ↦ ha (f.injective (h.trans hw₀.symm))
        have hfb_ne : f b ≠ v := fun h ↦ hb (f.injective (h.trans hw₀.symm))
        rcases hadj' with ⟨_, _, hGadj⟩ | ⟨hfav, _⟩ | ⟨_, hfbv⟩
        · exact hGadj
        · exact False.elim (hfa_ne hfav)
        · exact False.elim (hfb_ne hfbv)
  · push Not at hhit
    refine hfree ⟨⟨⇑f, fun {a b} hab ↦ ?_⟩, f.injective⟩
    rcases f.toHom.map_adj hab with ⟨_, _, hGadj⟩ | ⟨hfav, _⟩ | ⟨_, hfbv⟩
    · exact hGadj
    · exact False.elim (hhit a hfav)
    · exact False.elim (hhit b hfbv)

private lemma sum_veryLarge_ge_kappa_sub {V : Type*} {x : V → ℝ} {L' : Finset V}
    {κ : ℕ} (hκ : 1 ≤ κ) (hL' : #L' = κ)
    (hx_ge : ∀ u ∈ L', 1 - 1 / (16 * (κ : ℝ) ^ 3) ≤ x u) :
    (κ : ℝ) - 1 / (16 * (κ : ℝ) ^ 2) ≤ ∑ u ∈ L', x u := by
  have hκR_pos : (0 : ℝ) < (κ : ℝ) := by exact_mod_cast (by omega : 0 < κ)
  calc (κ : ℝ) - 1 / (16 * (κ : ℝ) ^ 2)
      = (κ : ℝ) * (1 - 1 / (16 * (κ : ℝ) ^ 3)) := by field_simp [hκR_pos.ne']
    _ = ∑ _u ∈ L', (1 - 1 / (16 * (κ : ℝ) ^ 3)) := by
        rw [Finset.sum_const, nsmul_eq_mul, hL']
    _ ≤ ∑ u ∈ L', x u := Finset.sum_le_sum hx_ge

end RewiringHelpers

/-! ### 2. Uniform Neighborhood Eigenweight Lower Bound -/

section NeighborhoodEigenweight

/-- Uniform lower bound on the Perron eigenweight in the neighborhood of every vertex for any
`H`-extremal graph with `H ⊑ intersectingEvenCycle k` and `H.Free (snkGraph n κ)`. -/
theorem sum_neighborFinset_ge_of_isContained_iec {t : ℕ} (ht : 1 ≤ t)
    {k : Fin t → ℕ} (hk : ∀ i, 2 ≤ k i) (hκ2 : 2 ≤ kappaVal k)
    {W_H : Type*} {H : SimpleGraph W_H} (hsub : H ⊑ intersectingEvenCycle k)
    (hfree_snk : ∀ n : ℕ, 4 * kappaVal k ≤ n → H.Free (snkGraph n (kappaVal k)))
    {η ε α : ℝ} (hbds : sectionTwoBounds (kappaVal k) t η ε α) :
    ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N₀ ≤ Fintype.card V → G.IsSpexExtremal H →
      ∀ {x : V → ℝ}, (∀ u, 0 ≤ x u ∧ x u ≤ 1) → (∃ z, x z = 1) →
        G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x →
        ∀ v : V, (kappaVal k : ℝ) - 1 / (16 * (kappaVal k : ℝ) ^ 2) ≤
          ∑ w ∈ G.neighborFinset v, x w := by
  classical
  let κ := kappaVal k
  have hκ1 : 1 ≤ κ := le_trans (by decide) hκ2
  have hκR2 : (2 : ℝ) ≤ (κ : ℝ) := Nat.cast_le.mpr hκ2
  have hκR_pos : (0 : ℝ) < (κ : ℝ) := by linarith
  obtain ⟨f_sub⟩ := hsub
  have : Finite W_H := Finite.of_injective f_sub f_sub.injective
  let _ : Fintype W_H := Fintype.ofFinite W_H
  have hcard_WH : Fintype.card W_H ≤ 2 * κ + t + 1 := by
    calc Fintype.card W_H
        ≤ Fintype.card (Option (Σ i : Fin t, Fin (2 * k i - 1))) :=
          Fintype.card_le_of_injective f_sub f_sub.injective
      _ = 2 * κ + t + 1 := card_intersectingEvenCycle hk
  obtain ⟨N₁, hN₁⟩ := veryLargeWeightSet_bounds_and_card_eq_of_isContained_iec ht hk hκ2 ⟨f_sub⟩
    hfree_snk hbds
  let N₂ : ℕ := max (4 * κ) ((2 * κ + t + 2) ^ 2)
  refine ⟨max N₁ N₂, fun {V} _ _ G _ hn hG {x} hx_prop hx_z hx_eig v ↦ ?_⟩
  let n := Fintype.card V
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) hn
  have hn4 : 4 * κ ≤ n := le_trans (le_max_left _ _) hn2
  have hn_sq : (2 * κ + t + 2) ^ 2 ≤ n := le_trans (le_max_right _ _) hn2
  have hn_pos : 0 < n := by
    have : 1 ≤ (2 * κ + t + 2) ^ 2 := by nlinarith
    omega
  have : Nonempty V := Fintype.card_pos_iff.mp hn_pos
  obtain ⟨hx_ge, _, hL'_card, hR_ge, _⟩ := hN₁ G hn1 hG hx_prop hx_z hx_eig
  have htmpl : if kappaVal k = 1 then H.Free (fnkGraph n 1)
      else H.Free (snkGraph n (kappaVal k)) := by
    split_ifs <;> first | omega | exact hfree_snk n hn4
  have hlam : Real.sqrt ((κ : ℝ) * (n : ℝ)) ≤ G.adjSpectralRadius :=
    sqrt_kappa_mul_le_adjSpectralRadius_of_free_templates ht hk hn4 hG htmpl
  have hbound_lt_lam : ((2 * κ + t + 1 : ℕ) : ℝ) < G.adjSpectralRadius := by
    have hsq_lt : (((2 * κ + t + 1 : ℕ) : ℝ)) ^ 2 < (κ : ℝ) * (n : ℝ) := by
      have h1 : (2 * κ + t + 1) ^ 2 < (2 * κ + t + 2) ^ 2 := by nlinarith
      have h2 : (2 * κ + t + 1) ^ 2 < n := lt_of_lt_of_le h1 hn_sq
      have h2R : (((2 * κ + t + 1 : ℕ) : ℝ)) ^ 2 < (n : ℝ) := by exact_mod_cast h2
      have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
      nlinarith
    exact (Real.lt_sqrt_of_sq_lt hsq_lt).trans_le hlam
  have hcard_lt_lam : (Fintype.card W_H : ℝ) < G.adjSpectralRadius :=
    lt_of_le_of_lt (Nat.cast_le.mpr hcard_WH) hbound_lt_lam
  have hκ_le_lam : (κ : ℝ) ≤ G.adjSpectralRadius := by
    have h1 : (κ : ℝ) ≤ ((2 * κ + t + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : κ ≤ 2 * κ + t + 1)
    exact h1.trans hbound_lt_lam.le
  have hlam_pos : 0 < G.adjSpectralRadius := lt_of_lt_of_le hκR_pos hκ_le_lam
  have ⟨_, hinv_le⟩ := connected_and_inv_adjSpectralRadius_le_of_isSpexExtremal_card_lt hG
    hcard_lt_lam (fun u ↦ (hx_prop u).1) (fun u ↦ (hx_prop u).2) hx_z hx_eig
  let L' := veryLargeWeightSet x η
  let R := commonRSet G L'
  let E := exceptionalSet G x η
  have hsum_L' : (κ : ℝ) - 1 / (16 * (κ : ℝ) ^ 2) ≤ ∑ u ∈ L', x u :=
    sum_veryLarge_ge_kappa_sub hκ1 hL'_card hx_ge
  have hv_mem : v ∈ L' ∪ R ∪ E := by
    rw [veryLarge_union_commonR_union_exceptional_eq_univ G x η]
    exact Finset.mem_univ v
  rcases Finset.mem_union.mp hv_mem with hvLR | hvE
  · rcases Finset.mem_union.mp hvLR with hvL' | hvR
    · rw [← adjSpectralRadius_mul_apply_eq_sum_neighborFinset hx_eig v]
      have h16_pos : (0 : ℝ) < 1 - 1 / (16 * (κ : ℝ) ^ 3) := by
        have hpow : (2 : ℝ) ≤ 16 * (κ : ℝ) ^ 3 := by
          have : (8 : ℝ) ≤ (κ : ℝ) ^ 3 := by nlinarith
          linarith
        have hdiv : 1 / (16 * (κ : ℝ) ^ 3) < 1 := by
          rw [div_lt_one (by positivity)]
          linarith
        linarith
      calc (κ : ℝ) - 1 / (16 * (κ : ℝ) ^ 2)
          = (κ : ℝ) * (1 - 1 / (16 * (κ : ℝ) ^ 3)) := by field_simp [hκR_pos.ne']
        _ ≤ G.adjSpectralRadius * (1 - 1 / (16 * (κ : ℝ) ^ 3)) :=
            mul_le_mul_of_nonneg_right hκ_le_lam h16_pos.le
        _ ≤ G.adjSpectralRadius * x v :=
            mul_le_mul_of_nonneg_left (hx_ge v hvL') hlam_pos.le
    · have hsub_nb : L' ⊆ G.neighborFinset v := fun u hu ↦
        (G.mem_neighborFinset v u).mpr (mem_commonRSet.mp hvR u hu).symm
      exact hsum_L'.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub_nb fun w _ _ ↦ (hx_prop w).1)
  · by_contra! hlt
    have hv_not_L' : v ∉ L' :=
      Finset.disjoint_right.mp (pairwise_disjoint_veryLarge_commonR_exceptional G x η).2.1 hvE
    have hx_v_pos : 0 < x v := lt_of_lt_of_le (div_pos one_pos hlam_pos) (hinv_le v)
    have hlt_spec : G.adjSpectralRadius < (rewireVertexToSet G L' hv_not_L').adjSpectralRadius :=
      adjSpectralRadius_lt_rewireVertexToSet hv_not_L' hx_v_pos hx_eig (lt_of_lt_of_le hlt hsum_L')
    have hcard_lt_R : Fintype.card W_H < #R := by
      have hhalf : (1 / 2 : ℝ) ≤ 1 - 1 / (8 * (κ : ℝ) ^ 2) := by
        have h32 : (32 : ℝ) ≤ 8 * (κ : ℝ) ^ 2 := by nlinarith
        have hdiv : 1 / (8 * (κ : ℝ) ^ 2) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        linarith
      have h2m : 2 * (2 * κ + t + 1) < n := by
        have : 2 * (2 * κ + t + 1) < (2 * κ + t + 2) ^ 2 := by nlinarith
        omega
      have h2mR : (2 * ((2 * κ + t + 1 : ℕ) : ℝ)) < (n : ℝ) := by exact_mod_cast h2m
      have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
      have hR_gt : ((2 * κ + t + 1 : ℕ) : ℝ) < (#R : ℝ) := by
        have h1 : ((2 * κ + t + 1 : ℕ) : ℝ) < (1 / 2 : ℝ) * (n : ℝ) := by linarith
        have h2 : (1 / 2 : ℝ) * (n : ℝ) ≤ (1 - 1 / (8 * (κ : ℝ) ^ 2)) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right hhalf hnR_pos.le
        exact lt_of_lt_of_le (lt_of_lt_of_le h1 h2) hR_ge
      have hR_gt_nat : 2 * κ + t + 1 < #R := by exact_mod_cast hR_gt
      omega
    have hfree' : H.Free (rewireVertexToSet G L' hv_not_L') :=
      free_rewireVertexToSet_of_card_lt_commonRSet hv_not_L' hG.free hcard_lt_R
    exact absurd (hlt_spec.trans_le (hG.adjSpectralRadius_le hfree')) (lt_irrefl _)

/-- Specialization of `sum_neighborFinset_ge_of_isContained_iec` to `intersectingEvenCycle k`. -/
theorem sum_neighborFinset_ge_of_isSpexExtremal {t : ℕ} (ht : 1 ≤ t)
    {k : Fin t → ℕ} (hk : ∀ i, 2 ≤ k i)
    {η ε α : ℝ} (hbds : sectionTwoBounds (kappaVal k) t η ε α) :
    ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N₀ ≤ Fintype.card V → G.IsSpexExtremal (intersectingEvenCycle k) →
      ∀ {x : V → ℝ}, (∀ u, 0 ≤ x u ∧ x u ≤ 1) → (∃ z, x z = 1) →
        G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x →
        ∀ v : V, (kappaVal k : ℝ) - 1 / (16 * (kappaVal k : ℝ) ^ 2) ≤
          ∑ w ∈ G.neighborFinset v, x w := by
  by_cases hκ2 : 2 ≤ kappaVal k
  · exact sum_neighborFinset_ge_of_isContained_iec ht hk hκ2
      (IsContained.refl (intersectingEvenCycle k))
      (fun n _ ↦ free_intersectingEvenCycle_snkGraph n ht hk) hbds
  · have hκ1 : kappaVal k = 1 := by have := le_kappaVal_of_two_le hk; omega
    obtain ⟨hη_pos, _⟩ := sectionTwoBounds_iff.mp hbds
    obtain ⟨N₁, hN₁_10k, hN₁⟩ := isSpexExtremal_iec_const_two_one_perron_hub ht hk hκ1 hη_pos
    refine ⟨N₁, fun {V} _ _ G _ hn hG {x} hx_prop hx_z hx_eig v ↦ ?_⟩
    obtain ⟨h, hadj, _, _, hsqrt_lt, _, _, _, hhub⟩ := hN₁ G hn hG hx_prop hx_eig
    obtain ⟨hxh, _⟩ := hhub hx_z
    rw [hκ1]; simp only [Nat.cast_one, one_pow, mul_one]
    by_cases hvh : v = h
    · rw [hvh, ← adjSpectralRadius_mul_apply_eq_sum_neighborFinset hx_eig h, hxh, mul_one]
      have h1_le : (1 : ℝ) ≤ Real.sqrt (Fintype.card V : ℝ) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ Fintype.card V))
      linarith
    · have hh_mem : h ∈ G.neighborFinset v := (G.mem_neighborFinset v h).mpr (hadj v hvh).symm
      have hle := Finset.single_le_sum (fun w _ ↦ (hx_prop w).1) hh_mem
      linarith

end NeighborhoodEigenweight

/-! ### 3. Emptiness of the Exceptional Set and Spanning Complete Bipartite Subgraph -/

section ExceptionalSetEmptySection

private lemma adjSpectralRadius_le_card_of_nonempty {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.adjSpectralRadius ≤ (Fintype.card V : ℝ) := by
  rw [adjSpectralRadius_def]
  refine Matrix.realSpectralRadius_le_of_rowSum_le ?_ ?_
  · intro i j
    simp only [adjMatrix_apply]
    split_ifs <;> norm_num
  · intro i
    calc ∑ j : V, G.adjMatrix ℝ i j
        ≤ ∑ _j : V, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
          simp only [adjMatrix_apply]
          split_ifs <;> norm_num
      _ = (Fintype.card V : ℝ) := by simp

private lemma free_induce {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hfree : H.Free G) (S : Set V) : H.Free (G.induce S) := fun hcont ↦
  hfree (hcont.trans ⟨⟨Subtype.val, fun hab ↦ hab⟩, Subtype.val_injective⟩)

private lemma sum_neighborFinset_partition_LRE {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) (η : ℝ) (v : V) :
    ∑ w ∈ G.neighborFinset v, x w =
      (∑ w ∈ veryLargeWeightSet x η ∩ G.neighborFinset v, x w) +
      (∑ w ∈ commonRSet G (veryLargeWeightSet x η) ∩ G.neighborFinset v, x w) +
      (∑ w ∈ exceptionalSet G x η ∩ G.neighborFinset v, x w) := by
  let L' := veryLargeWeightSet x η
  let R := commonRSet G L'
  let E := exceptionalSet G x η
  obtain ⟨hdLR, hdLE, hdRE⟩ := pairwise_disjoint_veryLarge_commonR_exceptional G x η
  have hcov : G.neighborFinset v =
      (L' ∩ G.neighborFinset v) ∪ (R ∩ G.neighborFinset v) ∪ (E ∩ G.neighborFinset v) := by
    rw [← Finset.union_inter_distrib_right, ← Finset.union_inter_distrib_right,
      veryLarge_union_commonR_union_exceptional_eq_univ G x η, Finset.univ_inter]
  have hd1 : Disjoint (L' ∩ G.neighborFinset v) (R ∩ G.neighborFinset v) :=
    hdLR.mono Finset.inter_subset_left Finset.inter_subset_left
  have hd2 : Disjoint ((L' ∩ G.neighborFinset v) ∪ (R ∩ G.neighborFinset v))
      (E ∩ G.neighborFinset v) := by
    refine Finset.disjoint_union_left.mpr ⟨?_, ?_⟩
    · exact hdLE.mono Finset.inter_subset_left Finset.inter_subset_left
    · exact hdRE.mono Finset.inter_subset_left Finset.inter_subset_left
  conv_lhs => rw [hcov]
  rw [Finset.sum_union hd2, Finset.sum_union hd1]

private lemma card_inter_veryLarge_le_sub_one_of_mem_exceptional {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {x : V → ℝ} {η : ℝ} {κ : ℕ}
    (hL'_card : #(veryLargeWeightSet x η) = κ) {v : V} (hv : v ∈ exceptionalSet G x η) :
    #(veryLargeWeightSet x η ∩ G.neighborFinset v) ≤ κ - 1 := by
  let L' := veryLargeWeightSet x η
  have hv_not_R : v ∉ commonRSet G L' :=
    Finset.disjoint_right.mp (pairwise_disjoint_veryLarge_commonR_exceptional G x η).2.2 hv
  have hex : ∃ u ∈ L', ¬ G.Adj u v := by
    by_contra! hall
    exact hv_not_R (mem_commonRSet.mpr hall)
  obtain ⟨u, huL', huv⟩ := hex
  have hssub : L' ∩ G.neighborFinset v ⊂ L' := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, fun heq ↦ ?_⟩
    have hu_in : u ∈ L' ∩ G.neighborFinset v := heq.symm ▸ huL'
    exact huv ((G.mem_neighborFinset v u).mp (Finset.mem_inter.mp hu_in).2).symm
  have hlt : #(L' ∩ G.neighborFinset v) < #L' := Finset.card_lt_card hssub
  dsimp only [L'] at hlt
  omega

/-- Emptiness of the exceptional set `exceptionalSet G x η` and existence of a complete bipartite
subgraph `K_{κ, n - κ}` for any `H`-extremal graph with `H ⊑ intersectingEvenCycle k` and
`H.Free (snkGraph n κ)`. -/
theorem exceptionalSet_eq_empty_of_isContained_iec {t : ℕ} (ht : 1 ≤ t)
    {k : Fin t → ℕ} (hk : ∀ i, 2 ≤ k i) (hκ2 : 2 ≤ kappaVal k)
    {W_H : Type*} {H : SimpleGraph W_H} (hsub : H ⊑ intersectingEvenCycle k)
    (hfree_snk : ∀ n : ℕ, 4 * kappaVal k ≤ n → H.Free (snkGraph n (kappaVal k)))
    {η ε α : ℝ} (hbds : sectionTwoBounds (kappaVal k) t η ε α) :
    ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N₀ ≤ Fintype.card V → G.IsSpexExtremal H →
      ∀ {x : V → ℝ}, (∀ u, 0 ≤ x u ∧ x u ≤ 1) → (∃ z, x z = 1) →
        G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x →
        exceptionalSet G x η = ∅ ∧
        #(veryLargeWeightSet x η) = kappaVal k ∧
        Disjoint (veryLargeWeightSet x η) (commonRSet G (veryLargeWeightSet x η)) ∧
        veryLargeWeightSet x η ∪ commonRSet G (veryLargeWeightSet x η) = Finset.univ ∧
        (∀ u ∈ veryLargeWeightSet x η, ∀ r ∈ commonRSet G (veryLargeWeightSet x η),
          G.Adj u r) ∧
        completeBipartiteGraph (Fin (kappaVal k)) (Fin (Fintype.card V - kappaVal k)) ⊑ G := by
  classical
  let κ := kappaVal k
  have hκ1 : 1 ≤ κ := le_trans (by decide) hκ2
  have hκR2 : (2 : ℝ) ≤ (κ : ℝ) := Nat.cast_le.mpr hκ2
  have hκR_pos : (0 : ℝ) < (κ : ℝ) := by linarith
  obtain ⟨hη_pos, _, _, _, hη_bound, _⟩ := sectionTwoBounds_iff.mp hbds
  obtain ⟨f_sub⟩ := hsub
  have : Finite W_H := Finite.of_injective f_sub f_sub.injective
  let _ : Fintype W_H := Fintype.ofFinite W_H
  have hcard_WH : Fintype.card W_H ≤ 2 * κ + t + 1 := by
    calc Fintype.card W_H
        ≤ Fintype.card (Option (Σ i : Fin t, Fin (2 * k i - 1))) :=
          Fintype.card_le_of_injective f_sub f_sub.injective
      _ = 2 * κ + t + 1 := card_intersectingEvenCycle hk
  obtain ⟨N₁, hN₁⟩ := veryLargeWeightSet_bounds_and_card_eq_of_isContained_iec ht hk hκ2 ⟨f_sub⟩
    hfree_snk hbds
  obtain ⟨N₂, hN₂⟩ := sum_neighborFinset_ge_of_isContained_iec ht hk hκ2 ⟨f_sub⟩ hfree_snk hbds
  let N₃ : ℕ := max (8 * κ) ((2 * κ + t + 2) ^ 2)
  refine ⟨max (max N₁ N₂) N₃, fun {V} _ _ G _ hn hG {x} hx_prop hx_z hx_eig ↦ ?_⟩
  let n := Fintype.card V
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  have hn3 : N₃ ≤ n := le_trans (le_max_right _ _) hn
  have hn8 : 8 * κ ≤ n := le_trans (le_max_left _ _) hn3
  have hn4 : 4 * κ ≤ n := by omega
  have hn_sq : (2 * κ + t + 2) ^ 2 ≤ n := le_trans (le_max_right _ _) hn3
  have hn_pos : 0 < n := by omega
  have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have : Nonempty V := Fintype.card_pos_iff.mp hn_pos
  obtain ⟨_, _, hL'_card, _, hE_le⟩ := hN₁ G hn1 hG hx_prop hx_z hx_eig
  have hnb_ge := hN₂ G hn2 hG hx_prop hx_z hx_eig
  let L' := veryLargeWeightSet x η
  let R := commonRSet G L'
  let E := exceptionalSet G x η
  have hdisj_LR : Disjoint L' R := disjoint_commonRSet G L'
  have hLR : ∀ u ∈ L', ∀ r ∈ R, G.Adj u r := fun u hu r hr ↦ mem_commonRSet.mp hr u hu
  have hfree_iec : (intersectingEvenCycle k).Free G := fun hcont ↦
    hG.free (IsContained.trans ⟨f_sub⟩ hcont)
  have htmpl : if kappaVal k = 1 then H.Free (fnkGraph n 1)
      else H.Free (snkGraph n (kappaVal k)) := by
    split_ifs <;> first | omega | exact hfree_snk n hn4
  have hlam : Real.sqrt ((κ : ℝ) * (n : ℝ)) ≤ G.adjSpectralRadius :=
    sqrt_kappa_mul_le_adjSpectralRadius_of_free_templates ht hk hn4 hG htmpl
  have hcard_lt_lam : (Fintype.card W_H : ℝ) < G.adjSpectralRadius := by
    have hsq_lt : (((2 * κ + t + 1 : ℕ) : ℝ)) ^ 2 < (κ : ℝ) * (n : ℝ) := by
      have h1 : (2 * κ + t + 1) ^ 2 < (2 * κ + t + 2) ^ 2 := by nlinarith
      have h2R : (((2 * κ + t + 1 : ℕ) : ℝ)) ^ 2 < (n : ℝ) := by
        exact_mod_cast (lt_of_lt_of_le h1 hn_sq)
      nlinarith
    exact lt_of_le_of_lt (Nat.cast_le.mpr hcard_WH)
      ((Real.lt_sqrt_of_sq_lt hsq_lt).trans_le hlam)
  have hlam_pos : 0 < G.adjSpectralRadius :=
    lt_of_le_of_lt (Nat.cast_nonneg _) hcard_lt_lam
  have ⟨_, hinv_le⟩ := connected_and_inv_adjSpectralRadius_le_of_isSpexExtremal_card_lt hG
    hcard_lt_lam (fun u ↦ (hx_prop u).1) (fun u ↦ (hx_prop u).2) hx_z hx_eig
  have hE_empty : E = ∅ := by
    by_contra hE_ne_empty
    have hE_ne : E.Nonempty := Finset.nonempty_iff_ne_empty.mpr hE_ne_empty
    have hkt_pos : (0 : ℝ) < ((κ + t : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < κ + t)
    have hη_mul : ((κ + t : ℕ) : ℝ) * η <
        (1 - 4 / (5 * (κ : ℝ))) * ((κ : ℝ) - 1 / (16 * (κ : ℝ) ^ 2)) - ((κ : ℝ) - 1) := by
      have h := (lt_div_iff₀ hkt_pos).mp hη_bound
      linarith
    have hfac_nonneg : 0 ≤ 1 - 4 / (5 * (κ : ℝ)) := by
      have h45 : 4 / (5 * (κ : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      linarith
    have hE_mulVec : ∀ v ∈ E, ((4 / (5 * (κ : ℝ))) * G.adjSpectralRadius) * x v ≤
        ∑ u ∈ E ∩ G.neighborFinset v, x u := by
      intro v hvE
      have hv_not_LR : v ∉ L' ∪ R := Finset.notMem_union.mpr
        ⟨Finset.disjoint_right.mp (pairwise_disjoint_veryLarge_commonR_exceptional G x η).2.1 hvE,
         Finset.disjoint_right.mp (pairwise_disjoint_veryLarge_commonR_exceptional G x η).2.2 hvE⟩
      have hpart := sum_neighborFinset_partition_LRE G x η v
      rw [← adjSpectralRadius_mul_apply_eq_sum_neighborFinset hx_eig v] at hpart
      have hL'_sum : ∑ w ∈ L' ∩ G.neighborFinset v, x w ≤ (κ : ℝ) - 1 := by
        have h1 : ∑ w ∈ L' ∩ G.neighborFinset v, x w ≤ (#(L' ∩ G.neighborFinset v) : ℝ) :=
          (Finset.sum_le_sum fun w _ ↦ (hx_prop w).2).trans_eq (by simp)
        have h2 : (#(L' ∩ G.neighborFinset v) : ℝ) ≤ ((κ - 1 : ℕ) : ℝ) :=
          Nat.cast_le.mpr (card_inter_veryLarge_le_sub_one_of_mem_exceptional hL'_card hvE)
        rw [Nat.cast_sub hκ1, Nat.cast_one] at h2
        exact h1.trans h2
      have hR_sum : ∑ w ∈ R ∩ G.neighborFinset v, x w ≤ ((κ + t : ℕ) : ℝ) * η := by
        have hdegR : #(R ∩ G.neighborFinset v) ≤ κ + t - 1 := by
          rw [← degIn_def]
          exact degIn_le_of_notMem_of_free_intersectingEvenCycle hk hL'_card hdisj_LR hLR
            hv_not_LR hfree_iec
        have h1 : ∑ w ∈ R ∩ G.neighborFinset v, x w ≤ ∑ _w ∈ R ∩ G.neighborFinset v, η := by
          refine Finset.sum_le_sum fun r hr ↦ ?_
          have hrR : r ∈ R := (Finset.mem_inter.mp hr).1
          have hr_not_L' : r ∉ L' := Finset.disjoint_right.mp hdisj_LR hrR
          exact le_of_not_ge fun hge ↦ hr_not_L' (mem_veryLargeWeightSet.mpr hge)
        rw [Finset.sum_const, nsmul_eq_mul] at h1
        have h2 : (#(R ∩ G.neighborFinset v) : ℝ) ≤ ((κ + t : ℕ) : ℝ) := by
          exact_mod_cast (le_trans hdegR (Nat.sub_le _ _))
        exact h1.trans (mul_le_mul_of_nonneg_right h2 hη_pos.le)
      have hlam_xv : (κ : ℝ) - 1 / (16 * (κ : ℝ) ^ 2) ≤ G.adjSpectralRadius * x v := by
        rw [adjSpectralRadius_mul_apply_eq_sum_neighborFinset hx_eig v]
        exact hnb_ge v
      have hcomb : (κ : ℝ) - 1 + ((κ + t : ℕ) : ℝ) * η ≤
          (1 - 4 / (5 * (κ : ℝ))) * (G.adjSpectralRadius * x v) := by
        have hm := mul_le_mul_of_nonneg_left hlam_xv hfac_nonneg
        linarith
      linarith
    obtain ⟨v₀, hv₀E⟩ := hE_ne
    have hv₀_ne : x v₀ ≠ 0 := (lt_of_lt_of_le (div_pos one_pos hlam_pos) (hinv_le v₀)).ne'
    let B := G.induce (E : Set V)
    have hB_ge : (4 / (5 * (κ : ℝ))) * G.adjSpectralRadius ≤ B.adjSpectralRadius :=
      le_adjSpectralRadius_induce_of_le_mulVec G E (fun u _ ↦ (hx_prop u).1) ⟨v₀, hv₀E, hv₀_ne⟩
        hE_mulVec
    have hB_lower : (4 / (5 * (κ : ℝ))) * Real.sqrt ((κ : ℝ) * (n : ℝ)) ≤ B.adjSpectralRadius :=
      (mul_le_mul_of_nonneg_left hlam (by positivity)).trans hB_ge
    have hB_sq_lower : (16 / 25 : ℝ) * ((n : ℝ) / (κ : ℝ)) ≤ B.adjSpectralRadius ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hB_lower 2
      have hid : ((4 / (5 * (κ : ℝ))) * Real.sqrt ((κ : ℝ) * (n : ℝ))) ^ 2 =
          (16 / 25 : ℝ) * ((n : ℝ) / (κ : ℝ)) := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        field_simp [hκR_pos.ne']
        ring
      rwa [hid] at hsq
    have : Nonempty (E : Set V) := ⟨⟨v₀, hv₀E⟩⟩
    have hcardE : Fintype.card (E : Set V) = #E := by simp
    have hB_le_card : B.adjSpectralRadius ≤ (#E : ℝ) := by
      have h := adjSpectralRadius_le_card_of_nonempty B
      rwa [hcardE] at h
    have hE_ge2 : 2 ≤ Fintype.card (E : Set V) := by
      rw [hcardE]
      have hn_div : (8 : ℝ) ≤ (n : ℝ) / (κ : ℝ) := by
        rw [le_div_iff₀ hκR_pos]
        exact_mod_cast hn8
      have hB_gt2 : (2 : ℝ) < B.adjSpectralRadius := by
        have h4 : (2 : ℝ) ^ 2 < B.adjSpectralRadius ^ 2 := by linarith
        nlinarith [B.adjSpectralRadius_nonneg]
      have hE_gt2 : (2 : ℝ) < (#E : ℝ) := lt_of_lt_of_le hB_gt2 hB_le_card
      exact_mod_cast hE_gt2.le
    have hB_free : (intersectingEvenCycle k).Free B := free_induce hfree_iec (E : Set V)
    have hB_lt := adjSpectralRadius_lt_sqrt_mul_of_free_intersectingEvenCycle ht hk hB_free hE_ge2
    have hB_lt_sqrt : B.adjSpectralRadius < Real.sqrt (5 * (κ : ℝ) * (#E : ℝ)) := by
      have h := hB_lt.1.trans hB_lt.2
      rwa [hcardE] at h
    have hB_sq_lt : B.adjSpectralRadius ^ 2 < 5 * (κ : ℝ) * (#E : ℝ) := by
      have h := pow_lt_pow_left₀ hB_lt_sqrt B.adjSpectralRadius_nonneg (by decide : 2 ≠ 0)
      rwa [Real.sq_sqrt (by positivity)] at h
    have hB_sq_ub : 5 * (κ : ℝ) * (#E : ℝ) ≤ (5 / 8 : ℝ) * ((n : ℝ) / (κ : ℝ)) := by
      have hm := mul_le_mul_of_nonneg_left hE_le (by positivity : (0 : ℝ) ≤ 5 * (κ : ℝ))
      have hid : 5 * (κ : ℝ) * ((n : ℝ) / (8 * (κ : ℝ) ^ 2)) =
          (5 / 8 : ℝ) * ((n : ℝ) / (κ : ℝ)) := by
        field_simp [hκR_pos.ne']
      rwa [hid] at hm
    have hnk_pos : (0 : ℝ) < (n : ℝ) / (κ : ℝ) := div_pos hnR_pos hκR_pos
    linarith
  have hcov : L' ∪ R = Finset.univ := by
    have h := veryLarge_union_commonR_union_exceptional_eq_univ G x η
    change L' ∪ R ∪ E = Finset.univ at h
    simpa [hE_empty] using h
  have hR_card : #R = n - κ := by
    have h := card_veryLarge_add_card_commonR_add_card_exceptional G x η
    change #L' + #R + #E = n at h
    rw [hL'_card, hE_empty, Finset.card_empty] at h
    omega
  exact ⟨hE_empty, hL'_card, hdisj_LR, hcov, hLR,
    completeBipartiteGraph_isContained_of_disjoint hdisj_LR hL'_card hR_card hLR⟩

/-- Specialization of `exceptionalSet_eq_empty_of_isContained_iec` to
`intersectingEvenCycle k`. -/
theorem exceptionalSet_eq_empty_of_isSpexExtremal {t : ℕ} (ht : 1 ≤ t)
    {k : Fin t → ℕ} (hk : ∀ i, 2 ≤ k i)
    {η ε α : ℝ} (hbds : sectionTwoBounds (kappaVal k) t η ε α) :
    ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N₀ ≤ Fintype.card V → G.IsSpexExtremal (intersectingEvenCycle k) →
      ∀ {x : V → ℝ}, (∀ u, 0 ≤ x u ∧ x u ≤ 1) → (∃ z, x z = 1) →
        G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x →
        exceptionalSet G x η = ∅ ∧
        #(veryLargeWeightSet x η) = kappaVal k ∧
        Disjoint (veryLargeWeightSet x η) (commonRSet G (veryLargeWeightSet x η)) ∧
        veryLargeWeightSet x η ∪ commonRSet G (veryLargeWeightSet x η) = Finset.univ ∧
        (∀ u ∈ veryLargeWeightSet x η, ∀ r ∈ commonRSet G (veryLargeWeightSet x η),
          G.Adj u r) ∧
        completeBipartiteGraph (Fin (kappaVal k)) (Fin (Fintype.card V - kappaVal k)) ⊑ G := by
  by_cases hκ2 : 2 ≤ kappaVal k
  · exact exceptionalSet_eq_empty_of_isContained_iec ht hk hκ2
      (IsContained.refl (intersectingEvenCycle k))
      (fun n _ ↦ free_intersectingEvenCycle_snkGraph n ht hk) hbds
  · have hκ1 : kappaVal k = 1 := by have := le_kappaVal_of_two_le hk; omega
    obtain ⟨hη_pos, _, _, hη_lt, _⟩ := sectionTwoBounds_iff.mp hbds
    obtain ⟨N₁, _, hN₁⟩ := isSpexExtremal_iec_const_two_one_perron_hub ht hk hκ1 hη_pos
    refine ⟨N₁, fun {V} _ _ G _ hn hG {x} hx_prop hx_z hx_eig ↦ ?_⟩
    obtain ⟨h, hadj, _, _, _, _, _, hR_eq, hhub⟩ := hN₁ G hn hG hx_prop hx_eig
    obtain ⟨_, hL'E⟩ := hhub hx_z
    rw [hκ1, Nat.cast_one, mul_one] at hη_lt
    obtain ⟨hL'_eq, hE_eq⟩ := hL'E (by linarith)
    have hdisj : Disjoint ({h} : Finset V) (Finset.univ.erase h) :=
      Finset.disjoint_singleton_left.mpr (Finset.notMem_erase h _)
    have hcov : ({h} : Finset V) ∪ Finset.univ.erase h = Finset.univ := by
      ext u; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_erase, Finset.mem_univ,
        and_true, iff_true]; exact em (u = h)
    have hLR : ∀ u ∈ ({h} : Finset V), ∀ r ∈ Finset.univ.erase h, G.Adj u r := by
      intro u hu r hr; rw [Finset.mem_singleton.mp hu]
      exact hadj r (Finset.mem_erase.mp hr).1
    have hcardR : #(Finset.univ.erase h) = Fintype.card V - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ h), Finset.card_univ]
    rw [hκ1, hE_eq, hL'_eq, hR_eq]
    exact ⟨rfl, Finset.card_singleton h, hdisj, hcov, hLR,
      completeBipartiteGraph_isContained_of_disjoint hdisj (Finset.card_singleton h) hcardR hLR⟩

end ExceptionalSetEmptySection

end Papers.arxiv_2303_15635
