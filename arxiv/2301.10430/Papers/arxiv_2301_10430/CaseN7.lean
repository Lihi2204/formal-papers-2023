module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ran Gu, Shuaichao Wang, "On extremal
   problems on multigraphs", arXiv:2301.10430, https://arxiv.org/abs/2301.10430, DOI:
   https://doi.org/10.1007/s00373-024-02850-0. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_10430.PartitionOpt
public import Mathlib.Combinatorics.SimpleGraph.Basic

import Mathlib.Tactic.Positivity

/-!
# Extremal Multiplicity Products for `n = 7` and Theorem 1(ii)

This module proves the `n = 7` case of Theorem 1(ii) of Ran Gu and Shuaichao Wang ("On extremal
problems on multigraphs", `arXiv:2301.10430`) under standard Lean axioms, establishing
`(a - 2) * (a + 1) ^ 10 * a ^ 10 ≤ ex_Π(7, 5, 10a + 4) < (a - 1) * a ^ 11 * (a + 1) ^ 9`
for all `a ≥ 3` and the limit `ex_Π(7, 5, 10a + 4) / Π_{2,2}(a, 7) → 1` as `a → ∞`.

## Source correspondence

- `MULTIGRAPH.tex`:
  - Lines 305–316: `seven_uniformTotalWeight_le`, `seven_prod_le_of_weight_le_21a_add_7`.
  - Lines 318, 409–413: `seven_prod_lt_of_exists_weight_le_pred` (via direct double counting).
  - Claim 1 (`\label{qq}`, L324–344) and Case I (L321–348): `heavySimpleGraph`, `HasC4`,
    `claim_one_hasC4`, `case_one_impossible`.
  - Cases II–IV (L350–400): `seven_weight_le_add_four`, `seven_case_two_bound`,
    `seven_case_three_bound`, `seven_case_four_bound`.
  - Theorem 1(ii) (L144–146, L413–424): `seven_prod_lt_upper`, `theorem_one_part_ii_bounds`,
    `theorem_one_part_ii_tendsto`.

## Formalization Notes

- At `MULTIGRAPH.tex:374` (Case II, Subcase 3(b)(ii)), the source evaluates the remaining 4-vertex
  set `{4, 5, 6, 7}` as having size 3 and states at most 3 edges of multiplicity `a + 1` (`P(G) ≤
  a ^ 17 * (a + 1) ^ 3 * (a + 2)`). In fact `{4, 5, 6, 7}` can carry a `C_4` of weight `a + 1`
  (4 edges), yielding the sharp bound `a ^ 15 * (a + 1) ^ 5 * (a + 2)`, proved here in
  `seven_case_two_bound`.
- At `MULTIGRAPH.tex:409`, the source invokes Claim 1 (`8` edges, weights in `{a, a + 1}`) on a
  graph with `9` edges of weight `a + 1` and an edge of weight `a - 1`. Claim 1 does not apply to
  9 edges (`erratum_nine_edge_no_c4`), so `seven_prod_lt_of_exists_weight_le_pred` uses a direct
  double-counting argument avoiding Claim 1.
-/

namespace Papers.arxiv_2301_10430

public section

open Finset Filter Topology ExtremalMultigraph TauCeti.UniformHypergraph

/-! ### 1. Heavy-Edge Graph `G^{a+1}`, Claim 1, and Case I -/

/-- Simple graph on `Fin 7` whose edges are the pairs `{u, v}` of multiplicity `a + 1`. -/
def heavySimpleGraph (a : ℕ) (w : Finset (Fin 7) → ℕ) : SimpleGraph (Fin 7) where
  Adj u v := u ≠ v ∧ w {u, v} = a + 1
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [Finset.pair_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `heavySimpleGraph`. -/
lemma heavySimpleGraph_def (a : ℕ) (w : Finset (Fin 7) → ℕ) :
    heavySimpleGraph a w =
      ⟨fun u v ↦ u ≠ v ∧ w {u, v} = a + 1,
        ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [Finset.pair_comm]; exact h.2⟩⟩,
        ⟨fun _ h ↦ h.1 rfl⟩⟩ := by rfl

/-- Adjacency characterization for `heavySimpleGraph`. -/
@[simp] lemma heavySimpleGraph_adj (a : ℕ) (w : Finset (Fin 7) → ℕ) (u v : Fin 7) :
    (heavySimpleGraph a w).Adj u v ↔ u ≠ v ∧ w {u, v} = a + 1 := Iff.rfl

/-- Presence of a 4-cycle in a simple graph `G`. -/
def HasC4 {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ v₁ v₂ v₃ v₄ : V,
    v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₁ ≠ v₄ ∧ v₂ ≠ v₃ ∧ v₂ ≠ v₄ ∧ v₃ ≠ v₄ ∧
      G.Adj v₁ v₂ ∧ G.Adj v₂ v₃ ∧ G.Adj v₃ v₄ ∧ G.Adj v₄ v₁

/-- Definitional unfolding of `HasC4`. -/
lemma hasC4_def {V : Type*} (G : SimpleGraph V) :
    HasC4 G =
      (∃ v₁ v₂ v₃ v₄ : V,
        v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₁ ≠ v₄ ∧ v₂ ≠ v₃ ∧ v₂ ≠ v₄ ∧ v₃ ≠ v₄ ∧
          G.Adj v₁ v₂ ∧ G.Adj v₂ v₃ ∧ G.Adj v₃ v₄ ∧ G.Adj v₄ v₁) := by rfl

/-- Characterization of `HasC4 G`. -/
@[simp] lemma hasC4_iff {V : Type*} (G : SimpleGraph V) :
    HasC4 G ↔
      ∃ v₁ v₂ v₃ v₄ : V,
        v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₁ ≠ v₄ ∧ v₂ ≠ v₃ ∧ v₂ ≠ v₄ ∧ v₃ ≠ v₄ ∧
          G.Adj v₁ v₂ ∧ G.Adj v₂ v₃ ∧ G.Adj v₃ v₄ ∧ G.Adj v₄ v₁ := Iff.rfl

private noncomputable def pairEdges7 : Finset (Finset (Fin 7)) :=
  (Finset.univ : Finset (Fin 7)).powersetCard 2

private lemma card_pairEdges7 : #pairEdges7 = 21 := by
  rw [pairEdges7, card_powersetCard, card_univ, Fintype.card_fin]
  decide

private lemma mem_pairEdges7 {e : Finset (Fin 7)} : e ∈ pairEdges7 ↔ #e = 2 := by
  simp [pairEdges7]

private lemma pair_ne_left {a b c d : Fin 7} (hac : a ≠ c) (had : a ≠ d) :
    ({a, b} : Finset (Fin 7)) ≠ {c, d} := fun h ↦
  (mem_insert.mp (h ▸ mem_insert_self a {b})).elim hac fun h' ↦ had (mem_singleton.mp h')

private lemma pair_ne_right {a b c d : Fin 7} (hbc : b ≠ c) (hbd : b ≠ d) :
    ({a, b} : Finset (Fin 7)) ≠ {c, d} := by
  rw [pair_comm a b]
  exact pair_ne_left hbc hbd

private lemma pair_subset_of_mem {a b : Fin 7} {X : Finset (Fin 7)} (ha : a ∈ X) (hb : b ∈ X) :
    ({a, b} : Finset (Fin 7)) ⊆ X :=
  insert_subset ha (singleton_subset_iff.mpr hb)

private lemma sum_eq_base_add_count {a : ℕ} {s : Finset (Finset (Fin 7))} {w : Finset (Fin 7) → ℕ}
    (hs : ∀ e ∈ s, w e = a ∨ w e = a + 1) :
    ∑ e ∈ s, w e = #s * a + #(s.filter (fun e ↦ w e = a + 1)) := by
  classical
  have hpart : ∑ e ∈ s, w e = ∑ e ∈ s, (a + if w e = a + 1 then 1 else 0) :=
    sum_congr rfl fun e he ↦ by rcases hs e he with h | h <;> simp [h]
  rw [hpart, sum_add_distrib, sum_const, smul_eq_mul, ← sum_filter, sum_const, smul_eq_mul,
    mul_one]

private lemma card_heavy_edges_eq_eight {a : ℕ} {w : Finset (Fin 7) → ℕ}
    (hrange : ∀ e : Finset (Fin 7), #e = 2 → w e = a ∨ w e = a + 1)
    (hsum : uniformTotalWeight 2 w = 21 * a + 8) :
    #(pairEdges7.filter (fun e ↦ w e = a + 1)) = 8 := by
  rw [uniformTotalWeight_def] at hsum
  have h1 := sum_eq_base_add_count (a := a) (s := pairEdges7) (w := w) fun e he ↦
    hrange e (mem_pairEdges7.mp he)
  change ∑ e ∈ pairEdges7, w e = 21 * a + 8 at hsum
  rw [hsum, card_pairEdges7] at h1
  omega

private lemma heavy_edges_five_subset_le_four {a : ℕ} {w : Finset (Fin 7) → ℕ}
    (hw : IsSQMultigraph 5 (10 * a + 4) w)
    (hrange : ∀ e : Finset (Fin 7), #e = 2 → w e = a ∨ w e = a + 1)
    {X : Finset (Fin 7)} (hX : #X = 5) :
    #((pairEdges7.filter (fun e ↦ w e = a + 1)).filter (· ⊆ X)) ≤ 4 := by
  classical
  have hsumX := (isSQMultigraph_iff _ _ _).mp hw X hX
  have h1 := sum_eq_base_add_count (a := a) (s := X.powersetCard 2) (w := w) fun e he ↦
    hrange e (mem_powersetCard.mp he).2
  have hcardX : #(X.powersetCard 2) = 10 := by rw [card_powersetCard, hX]; decide
  have hfilt : (X.powersetCard 2).filter (fun e ↦ w e = a + 1) =
      (pairEdges7.filter (fun e ↦ w e = a + 1)).filter (· ⊆ X) := by
    ext e
    simp only [mem_filter, mem_powersetCard, mem_pairEdges7]
    exact ⟨fun ⟨⟨heX, hc⟩, hw1⟩ ↦ ⟨⟨hc, hw1⟩, heX⟩,
      fun ⟨⟨hc, hw1⟩, heX⟩ ↦ ⟨⟨heX, hc⟩, hw1⟩⟩
  rw [hcardX, hfilt] at h1
  omega

private lemma deg_sum_eq_two_mul_edges (E : Finset (Finset (Fin 7)))
    (hE : ∀ e ∈ E, #e = 2) :
    ∑ v : Fin 7, #(E.filter (v ∈ ·)) = 2 * #E := by
  calc ∑ v : Fin 7, #(E.filter (v ∈ ·))
      = ∑ v : Fin 7, ∑ e ∈ E, if v ∈ e then 1 else 0 :=
        sum_congr rfl fun v _ ↦ by rw [card_filter]
    _ = ∑ e ∈ E, ∑ v : Fin 7, if v ∈ e then 1 else 0 := sum_comm
    _ = ∑ e ∈ E, #e :=
        sum_congr rfl fun e _ ↦ by rw [← card_filter]; congr 1; ext v; simp
    _ = ∑ _e ∈ E, 2 := sum_congr rfl hE
    _ = 2 * #E := by rw [sum_const, smul_eq_mul, mul_comm]

private lemma five_edges_contradiction {E : Finset (Finset (Fin 7))}
    (h5 : ∀ X : Finset (Fin 7), #X = 5 → #(E.filter (· ⊆ X)) ≤ 4)
    {X : Finset (Fin 7)} (hX : #X = 5)
    {S : Finset (Finset (Fin 7))} (hSE : S ⊆ E) (hSX : ∀ e ∈ S, e ⊆ X) (hSc : 5 ≤ #S) :
    False := by
  have hsub : S ⊆ E.filter (· ⊆ X) := fun e he ↦ mem_filter.mpr ⟨hSE he, hSX e he⟩
  have := h5 X hX
  have := card_le_card hsub
  omega

private lemma eight_edges_five_subset_impossible {E : Finset (Finset (Fin 7))}
    (hEsub : E ⊆ pairEdges7) (hEcard : #E = 8)
    (h5 : ∀ X : Finset (Fin 7), #X = 5 → #(E.filter (· ⊆ X)) ≤ 4) : False := by
  classical
  have hE2 : ∀ e ∈ E, #e = 2 := fun e he ↦ mem_pairEdges7.mp (hEsub he)
  let d : Fin 7 → ℕ := fun v ↦ #(E.filter (v ∈ ·))
  have hdeg_sum : ∑ v : Fin 7, d v = 16 := by
    change ∑ v : Fin 7, #(E.filter (v ∈ ·)) = 16
    rw [deg_sum_eq_two_mul_edges E hE2, hEcard]
  have hpair_deg : ∀ {u v : Fin 7}, u ≠ v →
      4 + (if ({u, v} : Finset (Fin 7)) ∈ E then 1 else 0) ≤ d u + d v := by
    intro u v huv
    let X : Finset (Fin 7) := Finset.univ \ {u, v}
    have hX5 : #X = 5 := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair huv]
    let EX := E.filter (· ⊆ X)
    let Eu := E.filter (u ∈ ·)
    let Ev := E.filter (v ∈ ·)
    have hcov : E ⊆ EX ∪ (Eu ∪ Ev) := fun e he ↦ by
      by_cases hu : u ∈ e
      · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨he, hu⟩))
      · by_cases hv : v ∈ e
        · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨he, hv⟩))
        · refine mem_union_left _ (mem_filter.mpr ⟨he, fun z hz ↦
            Finset.mem_sdiff.mpr ⟨mem_univ z, fun hze ↦ ?_⟩⟩)
          rcases mem_insert.mp hze with rfl | hzv
          · exact hu hz
          · exact hv (mem_singleton.mp hzv ▸ hz)
    have hinter_le : #(Eu ∩ Ev) = if ({u, v} : Finset (Fin 7)) ∈ E then 1 else 0 := by
      by_cases huvE : ({u, v} : Finset (Fin 7)) ∈ E
      · simp only [huvE, ↓reduceIte]
        have heq : Eu ∩ Ev = {{u, v}} := by
          ext e; simp only [mem_inter, mem_filter, mem_singleton, Eu, Ev]
          refine ⟨fun ⟨⟨heE, hue⟩, ⟨_, hve⟩⟩ ↦ (eq_of_subset_of_card_le
              (pair_subset_of_mem hue hve) (by rw [card_pair huv, hE2 e heE])).symm,
            fun h ↦ by subst h; exact ⟨⟨huvE, mem_insert_self _ _⟩,
              ⟨huvE, mem_insert_of_mem (mem_singleton_self _)⟩⟩⟩
        rw [heq, card_singleton]
      · simp only [huvE, ↓reduceIte]
        have heq : Eu ∩ Ev = ∅ := eq_empty_iff_forall_notMem.mpr fun e he ↦ by
          obtain ⟨heEu, heEv⟩ := mem_inter.mp he
          obtain ⟨heE, hue⟩ := mem_filter.mp heEu
          have hve := (mem_filter.mp heEv).2
          have := (eq_of_subset_of_card_le (pair_subset_of_mem hue hve)
            (by rw [card_pair huv, hE2 e heE])).symm
          exact huvE (this ▸ heE)
        rw [heq, card_empty]
    have hle8 : #E ≤ #EX + (#Eu + #Ev - #(Eu ∩ Ev)) := by
      calc #E ≤ #(EX ∪ (Eu ∪ Ev)) := card_le_card hcov
        _ ≤ #EX + #(Eu ∪ Ev) := card_union_le _ _
        _ = #EX + (#Eu + #Ev - #(Eu ∩ Ev)) := by
            have := card_union_add_card_inter Eu Ev; omega
    have hEX4 : #EX ≤ 4 := h5 X hX5
    have hdu : d u = #Eu := rfl
    have hdv : d v = #Ev := rfl
    by_cases h0 : ({u, v} : Finset (Fin 7)) ∈ E
    · have hinter1 : #(Eu ∩ Ev) = 1 := by rw [hinter_le]; simp only [h0, ↓reduceIte]
      have hle_eu : #(Eu ∩ Ev) ≤ #Eu := card_le_card inter_subset_left
      simp only [hdu, hdv, h0, ↓reduceIte]
      omega
    · have hinter0 : #(Eu ∩ Ev) = 0 := by rw [hinter_le]; simp only [h0, ↓reduceIte]
      simp only [hdu, hdv, h0, ↓reduceIte]
      omega
  have hdeg_ge2 : ∀ v : Fin 7, 2 ≤ d v := fun u ↦ by
    by_contra hlt
    have hu1 : d u ≤ 1 := by omega
    have hother : ∀ v ∈ Finset.univ.erase u, 3 ≤ d v := fun v hv ↦ by
      have := hpair_deg (mem_erase.mp hv).1.symm
      omega
    have hsum_ge : 18 ≤ ∑ v : Fin 7, d v := by
      rw [← add_sum_erase Finset.univ d (mem_univ u)]
      have hs : 18 ≤ ∑ v ∈ Finset.univ.erase u, d v := by
        calc 18 = ∑ _v ∈ Finset.univ.erase u, 3 := by
              rw [sum_const, card_erase_of_mem (mem_univ u), card_univ, Fintype.card_fin,
                smul_eq_mul]
          _ ≤ ∑ v ∈ Finset.univ.erase u, d v := sum_le_sum hother
      omega
    omega
  let I : Finset (Fin 7) := Finset.univ.filter (fun v ↦ d v = 2)
  have hI5 : 5 ≤ #I := by
    have hcomp : ∀ v ∈ Finset.univ \ I, 3 ≤ d v := fun v hv ↦ by
      have hne : d v ≠ 2 := fun h ↦ (Finset.mem_sdiff.mp hv).2 (mem_filter.mpr ⟨mem_univ v, h⟩)
      have := hdeg_ge2 v
      omega
    have hsplit : ∑ v : Fin 7, d v = ∑ v ∈ I, d v + ∑ v ∈ Finset.univ \ I, d v := by
      rw [← sum_sdiff (filter_subset (fun v ↦ d v = 2) Finset.univ), add_comm]
    have h1 : ∑ v ∈ I, d v = 2 * #I := by
      calc ∑ v ∈ I, d v = ∑ _v ∈ I, 2 := sum_congr rfl fun v hv ↦ (mem_filter.mp hv).2
        _ = 2 * #I := by rw [sum_const, smul_eq_mul, mul_comm]
    have h2 : 3 * (7 - #I) ≤ ∑ v ∈ Finset.univ \ I, d v := by
      calc 3 * (7 - #I) = ∑ _v ∈ Finset.univ \ I, 3 := by
            rw [sum_const, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
              smul_eq_mul, mul_comm]
        _ ≤ ∑ v ∈ Finset.univ \ I, d v := sum_le_sum hcomp
    have hI7 : #I ≤ 7 := by simpa using card_le_univ I
    omega
  have hno_in_I : ∀ e ∈ E, #(e ∩ I) ≤ 1 := fun e he ↦ by
    by_contra h2
    have hle2 : #(e ∩ I) ≤ 2 := (card_le_card inter_subset_left).trans (hE2 e he).le
    have hsub : e ⊆ I := inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left
      (by rw [hE2 e he]; omega))
    obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp (hE2 e he)
    have hu2 : d u = 2 := (mem_filter.mp (hsub (mem_insert_self _ _))).2
    have hv2 : d v = 2 := (mem_filter.mp (hsub (mem_insert_of_mem (mem_singleton_self _)))).2
    have := hpair_deg huv
    simp only [he, ↓reduceIte] at this
    omega
  have hdc1 : 10 ≤ ∑ v ∈ I, d v := by
    calc 10 ≤ 2 * #I := by omega
      _ = ∑ _v ∈ I, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ = ∑ v ∈ I, d v := sum_congr rfl fun v hv ↦ (mem_filter.mp hv).2.symm
  have hdc2 : ∑ v ∈ I, d v ≤ 8 := by
    calc ∑ v ∈ I, d v = ∑ v ∈ I, ∑ e ∈ E, (if v ∈ e then 1 else 0) :=
          sum_congr rfl fun v _ ↦ by dsimp only [d]; rw [card_filter]
      _ = ∑ e ∈ E, ∑ v ∈ I, (if v ∈ e then 1 else 0) := sum_comm
      _ = ∑ e ∈ E, #(e ∩ I) := sum_congr rfl fun e _ ↦ by
          rw [← card_filter]; congr 1; ext v; simp [mem_inter, and_comm]
      _ ≤ ∑ _e ∈ E, 1 := sum_le_sum hno_in_I
      _ = 8 := by rw [sum_const, hEcard, smul_eq_mul, mul_one]
  omega

/-- In a `(5, 10a + 4)`-multigraph on `Fin 7` with edge weights in `{a, a + 1}` and total weight
`21a + 8`, the simple graph spanned by edges of multiplicity `a + 1` contains a 4-cycle. -/
theorem claim_one_hasC4 {a : ℕ} {w : Finset (Fin 7) → ℕ}
    (hw : IsSQMultigraph 5 (10 * a + 4) w)
    (hrange : ∀ e : Finset (Fin 7), #e = 2 → w e = a ∨ w e = a + 1)
    (hsum : uniformTotalWeight 2 w = 21 * a + 8) :
    HasC4 (heavySimpleGraph a w) :=
  False.elim (eight_edges_five_subset_impossible (filter_subset _ _)
    (card_heavy_edges_eq_eight hrange hsum)
    (fun _ hX ↦ heavy_edges_five_subset_le_four hw hrange hX))

/-- No `(5, 10a + 4)`-multigraph on `Fin 7` can have all edge weights in `{a, a + 1}` and total
weight `21a + 8`. -/
theorem case_one_impossible {a : ℕ} {w : Finset (Fin 7) → ℕ}
    (hw : IsSQMultigraph 5 (10 * a + 4) w)
    (hrange : ∀ e : Finset (Fin 7), #e = 2 → w e = a ∨ w e = a + 1)
    (hsum : uniformTotalWeight 2 w = 21 * a + 8) :
    False := by
  classical
  obtain ⟨v₁, v₂, v₃, v₄, h12, h13, h14, h23, h24, h34, e12, e23, e34, e41⟩ :=
    claim_one_hasC4 hw hrange hsum
  let E := pairEdges7.filter (fun e ↦ w e = a + 1)
  have hEcard : #E = 8 := card_heavy_edges_eq_eight hrange hsum
  have h5 : ∀ X : Finset (Fin 7), #X = 5 → #(E.filter (· ⊆ X)) ≤ 4 :=
    fun X hX ↦ heavy_edges_five_subset_le_four hw hrange hX
  let C : Finset (Fin 7) := {v₁, v₂, v₃, v₄}
  let R : Finset (Fin 7) := Finset.univ \ C
  have hCcard : #C = 4 := by
    rw [card_insert_of_notMem (by simp [h12, h13, h14]),
      card_insert_of_notMem (by simp [h23, h24]),
      card_insert_of_notMem (by simp [h34]), card_singleton]
  have hRcard : #R = 3 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hCcard]
  have hv₁C : v₁ ∈ C := mem_insert_self _ _
  have hv₂C : v₂ ∈ C := mem_insert_of_mem (mem_insert_self _ _)
  have hv₃C : v₃ ∈ C := mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
  have hv₄C : v₄ ∈ C := mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
    (mem_singleton_self _)))
  let EC : Finset (Finset (Fin 7)) := {{v₁, v₂}, {v₂, v₃}, {v₃, v₄}, {v₄, v₁}}
  have hECcard : #EC = 4 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · exact mem_singleton.not.mpr (pair_ne_left h34 h13.symm)
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨pair_ne_left h23 h24, pair_ne_left h24 h12.symm⟩
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨pair_ne_left h12 h13, pair_ne_left h13 h14, pair_ne_right h24 h12.symm⟩
  have hECsub : EC ⊆ E := fun e he ↦ by
    simp only [EC, mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact mem_filter.mpr ⟨mem_pairEdges7.mpr (card_pair h12), e12.2⟩
    · exact mem_filter.mpr ⟨mem_pairEdges7.mpr (card_pair h23), e23.2⟩
    · exact mem_filter.mpr ⟨mem_pairEdges7.mpr (card_pair h34), e34.2⟩
    · exact mem_filter.mpr ⟨mem_pairEdges7.mpr (card_pair h14.symm), e41.2⟩
  have hEC_sub_C : ∀ e ∈ EC, e ⊆ C := fun e he ↦ by
    simp only [EC, mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact pair_subset_of_mem hv₁C hv₂C
    · exact pair_subset_of_mem hv₂C hv₃C
    · exact pair_subset_of_mem hv₃C hv₄C
    · exact pair_subset_of_mem hv₄C hv₁C
  have hEcov : E ⊆ EC ∪ R.powersetCard 2 := fun e he ↦ by
    by_cases hsub : e ⊆ R
    · exact mem_union_right _ (mem_powersetCard.mpr ⟨hsub, mem_pairEdges7.mp (mem_filter.mp he).1⟩)
    · by_cases heEC : e ∈ EC
      · exact mem_union_left _ heEC
      · exfalso
        have he2 := mem_pairEdges7.mp (mem_filter.mp he).1
        obtain ⟨u, huC, heu⟩ : ∃ u ∉ C, e ⊆ insert u C := by
          obtain ⟨x, y, _, rfl⟩ := card_eq_two.mp he2
          by_cases hxC : x ∈ C <;> by_cases hyC : y ∈ C
          · obtain ⟨u, huR⟩ := card_pos.mp (by rw [hRcard]; decide : 0 < #R)
            exact ⟨u, (mem_sdiff.mp huR).2, (pair_subset_of_mem hxC hyC).trans (subset_insert u C)⟩
          · exact ⟨y, hyC, pair_subset_of_mem (mem_insert_of_mem hxC) (mem_insert_self y C)⟩
          · exact ⟨x, hxC, pair_subset_of_mem (mem_insert_self x C) (mem_insert_of_mem hyC)⟩
          · exact absurd (pair_subset_of_mem (mem_sdiff.mpr ⟨mem_univ x, hxC⟩)
              (mem_sdiff.mpr ⟨mem_univ y, hyC⟩)) hsub
        exact five_edges_contradiction h5 (by rw [card_insert_of_notMem huC, hCcard])
          (S := insert e EC) (insert_subset he hECsub)
          (fun e' he' ↦ (mem_insert.mp he').elim (· ▸ heu)
            (fun h ↦ (hEC_sub_C e' h).trans (subset_insert u C)))
          (by rw [card_insert_of_notMem heEC, hECcard])
  have hle7 : #E ≤ 7 := by
    calc #E ≤ #(EC ∪ R.powersetCard 2) := card_le_card hEcov
      _ ≤ #EC + #(R.powersetCard 2) := card_union_le _ _
      _ = 7 := by rw [hECcard, card_powersetCard, hRcard]; decide
  omega

/-- Witness of three triangles sharing vertex `0` on `Fin 7`: a 9-edge simple graph with no
4-cycle, demonstrating that the 8-edge `C_4` lemma cannot be applied to 9 edges. -/
theorem erratum_nine_edge_no_c4 :
    ∃ (E : Finset (Finset (Fin 7))) (H : SimpleGraph (Fin 7)),
      (∀ e ∈ E, #e = 2) ∧ #E = 9 ∧
      (∀ u v : Fin 7, H.Adj u v ↔ u ≠ v ∧ {u, v} ∈ E) ∧ ¬ HasC4 H := by
  let E : Finset (Finset (Fin 7)) :=
    {{0, 1}, {0, 2}, {1, 2}, {0, 3}, {0, 4}, {3, 4}, {0, 5}, {0, 6}, {5, 6}}
  let H : SimpleGraph (Fin 7) :=
    { Adj := fun u v ↦ u ≠ v ∧ {u, v} ∈ E
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [Finset.pair_comm]; exact h.2⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  refine ⟨E, H, ?_, ?_, fun _ _ ↦ Iff.rfl, ?_⟩
  · intro e he
    simp only [E, mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · decide
  · rintro ⟨v₁, v₂, v₃, v₄, h12, h13, h14, h23, h24, h34, e12, e23, e34, e41⟩
    let partner : Fin 7 → Fin 7 := ![0, 2, 1, 4, 3, 6, 5]
    have hnbr_all : ∀ x y : Fin 7, ({x, y} ∈ E) → x ≠ 0 → y = 0 ∨ y = partner x := by decide
    have hnbr : ∀ {x y : Fin 7}, H.Adj x y → x ≠ 0 → y = 0 ∨ y = partner x :=
      fun hxy hx0 ↦ hnbr_all _ _ hxy.2 hx0
    have hpartner_nz : ∀ x : Fin 7, x ≠ 0 → partner x ≠ 0 := by decide
    have hpartner_idem : ∀ x : Fin 7, partner (partner x) = x := by decide
    by_cases hv1 : v₁ = 0
    · subst hv1
      have h32 := (hnbr e23.symm h13.symm).resolve_left h12.symm
      have h34' := (hnbr e34 h13.symm).resolve_left h14.symm
      exact h24 (h32.trans h34'.symm)
    · by_cases hv3 : v₃ = 0
      · subst hv3
        have h12' := (hnbr e12 hv1).resolve_left h23
        have h14' := (hnbr e41.symm hv1).resolve_left h34.symm
        exact h24 (h12'.trans h14'.symm)
      · rcases hnbr e12 hv1 with rfl | rfl
        · have h14' := (hnbr e41.symm hv1).resolve_left h24.symm
          rcases hnbr e34 hv3 with h40 | h4p
          · exact h24 h40.symm
          · have hp : partner v₁ = partner v₃ := h14'.symm.trans h4p
            have hv3_eq : partner (partner v₁) = partner (partner v₃) := congrArg partner hp
            rw [hpartner_idem, hpartner_idem] at hv3_eq
            exact h13 hv3_eq
        · rcases hnbr e23 (hpartner_nz v₁ hv1) with rfl | h31
          · exact hv3 rfl
          · exact h13 (h31.trans (hpartner_idem v₁)).symm

/-! ### 2. Averaging Weight Bound and Strict Exclusion of `w e₀ ≤ a - 1` -/

/-- Any `(5, 10a + 4)`-multigraph on `7` vertices has total edge multiplicity at most
`21a + 8`. -/
theorem seven_uniformTotalWeight_le {a : ℕ} {w : Finset (Fin 7) → ℕ}
    (hw : IsSQMultigraph 5 (10 * a + 4) w) :
    uniformTotalWeight 2 w ≤ 21 * a + 8 := by
  have hle := uniformTotalWeight_le_of_isSQMultigraph (V := Fin 7) (s := 5)
    (q := 10 * a + 4) (by decide) (by decide) hw
  rw [Fintype.card_fin, show Nat.choose 7 5 = 21 by decide,
    show Nat.choose (7 - 2) (5 - 2) = 10 by decide] at hle
  omega

private lemma prod_le_pow_mul_pow_of_sum_le {ι : Type*} (s : Finset ι) (ω : ι → ℕ) {a t : ℕ}
    (ht : t ≤ #s) (hsum : ∑ i ∈ s, ω i ≤ a * #s + t) :
    ∏ i ∈ s, ω i ≤ a ^ (#s - t) * (a + 1) ^ t := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · simp at ht; simp [ht]
  · set gap := a * #s + t - ∑ i ∈ s, ω i
    let ω' := Function.update ω i₀ (ω i₀ + gap)
    have hle : ∀ i ∈ s, ω i ≤ ω' i := fun i _ ↦ by
      by_cases hi : i = i₀
      · subst hi; simp [ω']
      · simp [ω', hi]
    have hsum' : ∑ i ∈ s, ω' i = a * #s + t := by
      rw [← add_sum_erase s ω' hi₀]
      have hrest : ∑ i ∈ s.erase i₀, ω' i = ∑ i ∈ s.erase i₀, ω i :=
        sum_congr rfl fun i hi ↦ by simp [ω', (mem_erase.mp hi).1]
      have hi₀' : ω' i₀ = ω i₀ + gap := by simp [ω']
      have hsume := add_sum_erase s ω hi₀
      rw [hrest, hi₀']
      dsimp only [gap]
      omega
    exact (prod_le_prod hle).trans (Finset.prod_le_pow_mul_pow_of_sum_eq s ω' ht hsum')

/-- If the total edge weight on `7` vertices is at most `21a + 7`, then the multiplicity product
is at most `a ^ 14 * (a + 1) ^ 7`. -/
theorem seven_prod_le_of_weight_le_21a_add_7 {a : ℕ} {w : Finset (Fin 7) → ℕ}
    (hle : uniformTotalWeight 2 w ≤ 21 * a + 7) :
    uniformTotalProd 2 w ≤ a ^ 14 * (a + 1) ^ 7 := by
  rw [uniformTotalWeight_def] at hle
  rw [uniformTotalProd_def]
  change ∑ e ∈ pairEdges7, w e ≤ 21 * a + 7 at hle
  change ∏ e ∈ pairEdges7, w e ≤ a ^ 14 * (a + 1) ^ 7
  have h := prod_le_pow_mul_pow_of_sum_le pairEdges7 w
    (by rw [card_pairEdges7]; omega : 7 ≤ #pairEdges7)
    (by rw [card_pairEdges7]; linarith)
  rw [card_pairEdges7] at h
  simpa using h

private lemma prod_eq_pow_mul_pow_of_two_values {s : Finset (Finset (Fin 7))}
    {w : Finset (Fin 7) → ℕ} {a : ℕ} (hs : ∀ e ∈ s, w e = a ∨ w e = a + 1) :
    ∏ e ∈ s, w e = a ^ (#s - #(s.filter (fun e ↦ w e = a + 1))) *
      (a + 1) ^ #(s.filter (fun e ↦ w e = a + 1)) := by
  classical
  let s₁ := s.filter (fun e ↦ w e = a + 1)
  let s₀ := s.filter (fun e ↦ w e ≠ a + 1)
  have hdisj : Disjoint s₀ s₁ := Finset.disjoint_filter.mpr fun e _ h0 h1 ↦ h0 h1
  have hunion : s₀ ∪ s₁ = s := by
    ext e; simp only [mem_union, mem_filter, s₀, s₁]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun he ↦ by by_cases h : w e = a + 1 <;> [exact Or.inr ⟨he, h⟩; exact Or.inl ⟨he, h⟩]⟩
  have hcard : #s₀ + #s₁ = #s := by rw [← card_union_of_disjoint hdisj, hunion]
  have h0 : ∏ e ∈ s₀, w e = a ^ #s₀ := by
    rw [← prod_const]
    exact prod_congr rfl fun e he ↦ (hs e (mem_filter.mp he).1).resolve_right
      (mem_filter.mp he).2
  have h1 : ∏ e ∈ s₁, w e = (a + 1) ^ #s₁ := by
    rw [← prod_const]
    exact prod_congr rfl fun e he ↦ (mem_filter.mp he).2
  conv_lhs => rw [← hunion, prod_union hdisj, h0, h1, show #s₀ = #s - #s₁ by omega]

private lemma pow_mul_pow_le_of_count_le {a m k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (hk2 : k₂ ≤ m) :
    a ^ (m - k₁) * (a + 1) ^ k₁ ≤ a ^ (m - k₂) * (a + 1) ^ k₂ := by
  have h1 : m - k₁ = (m - k₂) + (k₂ - k₁) := by omega
  have h2 : k₂ = k₁ + (k₂ - k₁) := by omega
  conv_lhs => rw [h1, pow_add]
  conv_rhs => rhs; rw [h2, pow_add]
  have hpow : a ^ (k₂ - k₁) ≤ (a + 1) ^ (k₂ - k₁) := Nat.pow_le_pow_left (Nat.le_succ a) _
  calc a ^ (m - k₂) * a ^ (k₂ - k₁) * (a + 1) ^ k₁
      = a ^ (m - k₂) * (a + 1) ^ k₁ * a ^ (k₂ - k₁) := by ring
    _ ≤ a ^ (m - k₂) * (a + 1) ^ k₁ * (a + 1) ^ (k₂ - k₁) := Nat.mul_le_mul_left _ hpow
    _ = a ^ (m - k₂) * ((a + 1) ^ k₁ * (a + 1) ^ (k₂ - k₁)) := by ring

private lemma injOn_pair_left {p : Fin 7} {A : Finset (Fin 7)} (hp : p ∉ A) :
    Set.InjOn (fun y ↦ ({p, y} : Finset (Fin 7))) A := fun y₁ hy₁ y₂ _ hEq ↦ by
  dsimp only at hEq
  have hy₁p : y₁ ≠ p := fun h ↦ hp (h ▸ hy₁)
  have hm : y₁ ∈ ({p, y₂} : Finset (Fin 7)) := hEq ▸ mem_insert_of_mem (mem_singleton_self _)
  exact (mem_insert.mp hm).elim (fun h ↦ absurd h hy₁p) mem_singleton.mp

private lemma card_nbr_filter {e₀ : Finset (Fin 7)} {H : Finset (Finset (Fin 7))}
    {A : Finset (Fin 7)} (hA : A = Finset.univ \ e₀)
    (hH2 : ∀ e ∈ H, #e = 2) (hHne : ∀ e ∈ H, e ≠ e₀) (he₀2 : #e₀ = 2)
    {p q : Fin 7} (hpe₀ : p ∈ e₀) (hqe₀ : q ∈ e₀) (hpq : p ≠ q) :
    #(A.filter (fun y ↦ {p, y} ∈ H)) = #(H.filter (p ∈ ·)) := by
  classical
  have hpA : p ∉ A := fun h ↦ by rw [hA] at h; exact (Finset.mem_sdiff.mp h).2 hpe₀
  have he₀pq : e₀ = {p, q} :=
    (eq_of_subset_of_card_le (pair_subset_of_mem hpe₀ hqe₀) (by rw [card_pair hpq, he₀2])).symm
  refine card_bij (fun y _ ↦ ({p, y} : Finset (Fin 7)))
    (fun y hy ↦ mem_filter.mpr ⟨(mem_filter.mp hy).2, mem_insert_self p _⟩)
    (fun y₁ hy₁ y₂ hy₂ ↦ injOn_pair_left hpA (mem_filter.mp hy₁).1 (mem_filter.mp hy₂).1)
    (fun e he ↦ by
      obtain ⟨heH, hpe⟩ := mem_filter.mp he
      have he2 : #e = 2 := hH2 e heH
      obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp he2
      have hqe : q ∉ ({x, y} : Finset (Fin 7)) := fun hq ↦ hHne _ heH (eq_of_subset_of_card_le
        (by rw [he₀pq]; exact pair_subset_of_mem hpe hq) (by rw [he2, he₀2])).symm
      have mem_A : ∀ z ∈ ({x, y} : Finset (Fin 7)), z ≠ p → z ∈ A := fun z hz hzp ↦ by
        refine hA ▸ Finset.mem_sdiff.mpr ⟨mem_univ z, fun hze₀ ↦ ?_⟩
        rw [he₀pq] at hze₀
        exact (mem_insert.mp hze₀).elim hzp fun hzq ↦ hqe (mem_singleton.mp hzq ▸ hz)
      rcases mem_insert.mp hpe with rfl | hy
      · exact ⟨y, mem_filter.mpr ⟨mem_A y (mem_insert_of_mem (mem_singleton_self _))
          hxy.symm, heH⟩, rfl⟩
      · obtain rfl := mem_singleton.mp hy
        exact ⟨x, mem_filter.mpr ⟨mem_A x (mem_insert_self _ _) hxy,
          pair_comm x p ▸ heH⟩, pair_comm p x⟩)

private lemma seven_pred_double_count {a : ℕ} {w : Finset (Fin 7) → ℕ}
    {e₀ : Finset (Fin 7)} {H : Finset (Finset (Fin 7))} {A : Finset (Fin 7)}
    (hw : IsSQMultigraph 5 (10 * a + 4) w)
    (he₀2 : #e₀ = 2) (hA_eq : A = Finset.univ \ e₀)
    (hH_sub : ∀ e ∈ H, #e = 2 ∧ e ≠ e₀ ∧ w e = a + 1)
    (hrange' : ∀ e : Finset (Fin 7), #e = 2 → e ≠ e₀ → w e = a ∨ w e = a + 1)
    {p q : Fin 7} (hpe₀ : p ∈ e₀) (hqe₀ : q ∈ e₀) (hpq : p ≠ q) :
    3 * #(H.filter (· ⊆ A)) + 4 * #(H.filter (p ∈ ·)) ≤ 20 := by
  classical
  have hA5 : #A = 5 := by
    rw [hA_eq, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, he₀2]
  have hpA : p ∉ A := fun h ↦ by rw [hA_eq] at h; exact (Finset.mem_sdiff.mp h).2 hpe₀
  have hqA : q ∉ A := fun h ↦ by rw [hA_eq] at h; exact (Finset.mem_sdiff.mp h).2 hqe₀
  have he₀pq : e₀ = {p, q} :=
    (eq_of_subset_of_card_le (pair_subset_of_mem hpe₀ hqe₀) (by rw [card_pair hpq, he₀2])).symm
  have hX_bound : ∀ x ∈ A, #(H.filter (· ⊆ insert p (A.erase x))) ≤ 4 := fun x hx ↦ by
    let X := insert p (A.erase x)
    have hp_er : p ∉ A.erase x := fun h ↦ hpA (mem_of_mem_erase h)
    have hX5 : #X = 5 := by rw [card_insert_of_notMem hp_er, card_erase_of_mem hx, hA5]
    have hqX : q ∉ X := fun h ↦ (mem_insert.mp h).elim hpq.symm
      (fun h' ↦ hqA (mem_of_mem_erase h'))
    have hsumX := (isSQMultigraph_iff _ _ _).mp hw X hX5
    have hsbX := sum_eq_base_add_count (a := a) (s := X.powersetCard 2) (w := w) fun e he ↦ by
      have he2 : #e = 2 := (mem_powersetCard.mp he).2
      have hne : e ≠ e₀ := fun hEq ↦ hqX ((mem_powersetCard.mp he).1 (hEq ▸ hqe₀))
      exact hrange' e he2 hne
    have hcardX : #(X.powersetCard 2) = 10 := by rw [card_powersetCard, hX5]; decide
    rw [hcardX] at hsbX; rw [hsbX] at hsumX
    have hsub_f : H.filter (· ⊆ X) ⊆ (X.powersetCard 2).filter (fun e ↦ w e = a + 1) :=
      fun e he ↦ by
        obtain ⟨heH, heX⟩ := mem_filter.mp he
        exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨heX, (hH_sub e heH).1⟩, (hH_sub e heH).2.2⟩
    have hle_c := card_le_card hsub_f
    change #(H.filter (· ⊆ insert p (A.erase x))) ≤
      #((X.powersetCard 2).filter (fun e ↦ w e = a + 1)) at hle_c
    omega
  let HA := H.filter (· ⊆ A)
  let Hp := H.filter (p ∈ ·)
  have hdisj_Ap : Disjoint HA Hp := disjoint_filter.mpr fun e _ heA hep ↦ hpA (heA hep)
  have h_other_A : ∀ e ∈ Hp, ∀ z ∈ e, z ≠ p → z ∈ A := fun e he z hz hzp ↦ by
    obtain ⟨he2, hne_e₀, _⟩ := hH_sub e (mem_filter.mp he).1
    have hqp : q ∉ e := fun hq ↦ hne_e₀ (eq_of_subset_of_card_le
      (by rw [he₀pq]; exact pair_subset_of_mem (mem_filter.mp he).2 hq) (by rw [he2, he₀2])).symm
    refine hA_eq ▸ Finset.mem_sdiff.mpr ⟨mem_univ z, fun hze₀ ↦ ?_⟩
    rw [he₀pq] at hze₀
    rcases mem_insert.mp hze₀ with rfl | hzq
    · exact hzp rfl
    · exact hqp ((mem_singleton.mp hzq) ▸ hz)
  have hfilt_eq : ∀ e ∈ HA ∪ Hp,
      A.filter (fun x ↦ e ⊆ insert p (A.erase x)) = A \ e := fun e he ↦ by
    have he_sub : e ⊆ insert p A := by
      rcases mem_union.mp he with heA | hep
      · exact (mem_filter.mp heA).2.trans (subset_insert p A)
      · exact fun z hz ↦ (eq_or_ne z p).elim (· ▸ mem_insert_self _ _)
          (fun hzp ↦ mem_insert_of_mem (h_other_A e hep z hz hzp))
    ext x; simp only [mem_filter, Finset.mem_sdiff]
    refine ⟨fun ⟨hxA, hsub⟩ ↦ ⟨hxA, fun hxe ↦ ?_⟩, fun ⟨hxA, hxe⟩ ↦ ⟨hxA, fun z hz ↦ ?_⟩⟩
    · rcases mem_insert.mp (hsub hxe) with rfl | hxer
      · exact hpA hxA
      · exact (mem_erase.mp hxer).1 rfl
    · rcases mem_insert.mp (he_sub hz) with rfl | hzA
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_erase.mpr ⟨fun hzx ↦ hxe (hzx ▸ hz), hzA⟩)
  have hcard_A : ∀ e ∈ HA, #(A.filter (fun x ↦ e ⊆ insert p (A.erase x))) = 3 := fun e he ↦ by
    rw [hfilt_eq e (mem_union_left _ he), card_sdiff_of_subset (mem_filter.mp he).2,
      hA5, (hH_sub e (mem_filter.mp he).1).1]
  have hcard_p : ∀ e ∈ Hp, #(A.filter (fun x ↦ e ⊆ insert p (A.erase x))) = 4 := fun e he ↦ by
    rw [hfilt_eq e (mem_union_right _ he)]
    have he2 : #e = 2 := (hH_sub e (mem_filter.mp he).1).1
    have hins : insert p (e ∩ A) = e := by
      ext z; simp only [mem_insert, mem_inter]
      exact ⟨by rintro (rfl | ⟨hze, _⟩) <;> [exact (mem_filter.mp he).2; exact hze],
        fun hze ↦ (eq_or_ne z p).elim Or.inl fun hzp ↦ Or.inr ⟨hze, h_other_A e he z hze hzp⟩⟩
    have hc := congrArg Finset.card hins
    rw [card_insert_of_notMem (fun h ↦ hpA (mem_inter.mp h).2), he2] at hc
    have hsdiff := card_sdiff_add_card_inter A e
    rw [hA5, inter_comm] at hsdiff
    omega
  have hAs : ∑ e ∈ HA, #(A.filter (fun x ↦ e ⊆ insert p (A.erase x))) = 3 * #HA := by
    rw [sum_congr rfl hcard_A, sum_const, smul_eq_mul, mul_comm]
  have hps : ∑ e ∈ Hp, #(A.filter (fun x ↦ e ⊆ insert p (A.erase x))) = 4 * #Hp := by
    rw [sum_congr rfl hcard_p, sum_const, smul_eq_mul, mul_comm]
  have hle : ∑ e ∈ HA ∪ Hp, #(A.filter (fun x ↦ e ⊆ insert p (A.erase x))) ≤
      ∑ e ∈ H, #(A.filter (fun x ↦ e ⊆ insert p (A.erase x))) :=
    sum_le_sum_of_subset (union_subset (filter_subset _ _) (filter_subset _ _))
  have hcomm : ∑ e ∈ H, #(A.filter (fun x ↦ e ⊆ insert p (A.erase x))) =
      ∑ x ∈ A, #(H.filter (· ⊆ insert p (A.erase x))) := by
    simp_rw [card_filter]; exact sum_comm
  have hsum_rhs : ∑ x ∈ A, #(H.filter (· ⊆ insert p (A.erase x))) ≤ 20 := by
    calc ∑ x ∈ A, #(H.filter (· ⊆ insert p (A.erase x))) ≤ ∑ _x ∈ A, 4 := sum_le_sum hX_bound
      _ = 20 := by rw [sum_const, hA5, smul_eq_mul]
  rw [sum_union hdisj_Ap, hAs, hps] at hle
  change 3 * #HA + 4 * #Hp ≤ 20
  omega

/-- If a `(5, 10a + 4)`-multigraph on `7` vertices (`a ≥ 3`) has total weight `21a + 8` and at
least one edge of multiplicity `≤ a - 1`, then its multiplicity product is strictly less than
`(a - 1) * a ^ 11 * (a + 1) ^ 9`. -/
theorem seven_prod_lt_of_exists_weight_le_pred {a : ℕ} {w : Finset (Fin 7) → ℕ}
    (ha : 3 ≤ a) (hw : IsSQMultigraph 5 (10 * a + 4) w)
    (hsum : uniformTotalWeight 2 w = 21 * a + 8)
    (hsmall : ∃ e₀ : Finset (Fin 7), #e₀ = 2 ∧ w e₀ ≤ a - 1) :
    uniformTotalProd 2 w < (a - 1) * a ^ 11 * (a + 1) ^ 9 := by
  classical
  obtain ⟨e₀, he₀2, he₀le⟩ := hsmall
  have he₀mem : e₀ ∈ pairEdges7 := mem_pairEdges7.mpr he₀2
  rw [uniformTotalWeight_def] at hsum; rw [uniformTotalProd_def]
  change ∑ e ∈ pairEdges7, w e = 21 * a + 8 at hsum
  change ∏ e ∈ pairEdges7, w e < (a - 1) * a ^ 11 * (a + 1) ^ 9
  rcases lt_or_eq_of_le he₀le with hlt | he₀eq
  · have h := Finset.prod_lt_mul_pow_mul_pow_of_lt_pred pairEdges7 w (a := a) (t := 8)
      (by omega) (by rw [card_pairEdges7]; omega) he₀mem hlt (by rw [card_pairEdges7]; linarith)
    rw [card_pairEdges7] at h; exact h
  · have hle := Finset.prod_le_mul_pow_mul_pow_of_le_pred pairEdges7 w (a := a) (t := 8)
      (by omega) (by rw [card_pairEdges7]; omega) he₀mem he₀le (by rw [card_pairEdges7]; linarith)
    rw [card_pairEdges7] at hle
    simp only [show 21 - 8 - 2 = 11 by decide, show 8 + 1 = 9 by decide] at hle
    by_contra hnot
    have heq : ∏ e ∈ pairEdges7, w e = (a - 1) * a ^ 11 * (a + 1) ^ 9 := by omega
    let E' := pairEdges7.erase e₀
    have hE'c : #E' = 20 := by rw [card_erase_of_mem he₀mem, card_pairEdges7]
    have hsum' : ∑ e ∈ E', w e = a * #E' + 9 := by
      have hadd := add_sum_erase pairEdges7 w he₀mem
      change w e₀ + ∑ e ∈ E', w e = ∑ e ∈ pairEdges7, w e at hadd
      rw [he₀eq, hsum] at hadd; rw [hE'c]; omega
    have hprod' : ∏ e ∈ E', w e = a ^ (#E' - 9) * (a + 1) ^ 9 := by
      have hp := mul_prod_erase pairEdges7 w he₀mem
      rw [he₀eq] at hp
      have hmul : (a - 1) * ∏ e ∈ E', w e = (a - 1) * (a ^ 11 * (a + 1) ^ 9) := by
        rw [hp, heq]; ring
      rw [hE'c, show 20 - 9 = 11 by decide]
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < a - 1) hmul
    have hrange' := Finset.eq_or_eq_succ_of_prod_eq_pow_mul_pow E' w (by omega)
      (by rw [hE'c]; decide) hsum' hprod'
    let H := E'.filter (fun e ↦ w e = a + 1)
    have hH9 : #H = 9 := by
      have hsb := sum_eq_base_add_count (a := a) hrange'
      change ∑ e ∈ E', w e = #E' * a + #H at hsb; rw [hsum', hE'c] at hsb; omega
    obtain ⟨u, v, huv, he₀uv⟩ := card_eq_two.mp he₀2
    have hu_e₀ : u ∈ e₀ := he₀uv ▸ mem_insert_self _ _
    have hv_e₀ : v ∈ e₀ := he₀uv ▸ mem_insert_of_mem (mem_singleton_self _)
    let A : Finset (Fin 7) := Finset.univ \ e₀
    have hA5 : #A = 5 := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, he₀2]
    let HA := H.filter (· ⊆ A); let Hu := H.filter (u ∈ ·); let Hv := H.filter (v ∈ ·)
    have huA : u ∉ A := fun h ↦ (Finset.mem_sdiff.mp h).2 hu_e₀
    have hvA : v ∉ A := fun h ↦ (Finset.mem_sdiff.mp h).2 hv_e₀
    have hno_uv : ∀ e ∈ H, ¬ (u ∈ e ∧ v ∈ e) := fun e he ⟨hue, hve⟩ ↦ by
      have heE' := (mem_filter.mp he).1
      have he2 : #e = 2 := mem_pairEdges7.mp (mem_of_mem_erase heE')
      exact (mem_erase.mp heE').1 (eq_of_subset_of_card_le
        (by rw [he₀uv]; exact pair_subset_of_mem hue hve) (by rw [he2, he₀2])).symm
    have hdisj_Au : Disjoint HA Hu := disjoint_filter.mpr fun e _ heA heu ↦ huA (heA heu)
    have hdisj_Auv : Disjoint (HA ∪ Hu) Hv := disjoint_left.mpr fun e h1 hv ↦ by
      rcases mem_union.mp h1 with heA | heu
      · exact hvA ((mem_filter.mp heA).2 (mem_filter.mp hv).2)
      · exact hno_uv e (mem_filter.mp heu).1 ⟨(mem_filter.mp heu).2, (mem_filter.mp hv).2⟩
    have hunion_H : HA ∪ Hu ∪ Hv = H := by
      ext e; simp only [mem_union, mem_filter, HA, Hu, Hv]
      refine ⟨by rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h, fun he ↦ ?_⟩
      by_cases hu : u ∈ e
      · exact Or.inl (Or.inr ⟨he, hu⟩)
      · by_cases hv : v ∈ e
        · exact Or.inr ⟨he, hv⟩
        · refine Or.inl (Or.inl ⟨he, fun z hz ↦ Finset.mem_sdiff.mpr ⟨mem_univ z, fun hze ↦ ?_⟩⟩)
          rw [he₀uv] at hze
          exact (mem_insert.mp hze).elim (fun h ↦ hu (h ▸ hz))
            (fun h ↦ hv (mem_singleton.mp h ▸ hz))
    have hsplit_H : #HA + #Hu + #Hv = 9 := by
      rw [← card_union_of_disjoint hdisj_Au, ← card_union_of_disjoint hdisj_Auv, hunion_H, hH9]
    have hH_sub : ∀ e ∈ H, #e = 2 ∧ e ≠ e₀ ∧ w e = a + 1 := fun e he ↦ by
      obtain ⟨heE', hw1⟩ := mem_filter.mp he
      exact ⟨mem_pairEdges7.mp (mem_of_mem_erase heE'), (mem_erase.mp heE').1, hw1⟩
    have hrange_all : ∀ e : Finset (Fin 7), #e = 2 → e ≠ e₀ → w e = a ∨ w e = a + 1 :=
      fun e he2 hne ↦ hrange' e (mem_erase.mpr ⟨hne, mem_pairEdges7.mpr he2⟩)
    have hbu := seven_pred_double_count hw he₀2 rfl hH_sub hrange_all hu_e₀ hv_e₀ huv
    have hbv := seven_pred_double_count hw he₀2 rfl hH_sub hrange_all hv_e₀ hu_e₀ huv.symm
    change 3 * #HA + 4 * #Hu ≤ 20 at hbu; change 3 * #HA + 4 * #Hv ≤ 20 at hbv
    let Nu := A.filter (fun y ↦ {u, y} ∈ H); let Nv := A.filter (fun y ↦ {v, y} ∈ H)
    have hNu_card : #Nu = #Hu :=
      card_nbr_filter rfl (fun e he ↦ (hH_sub e he).1) (fun e he ↦ (hH_sub e he).2.1)
        he₀2 hu_e₀ hv_e₀ huv
    have hNv_card : #Nv = #Hv :=
      card_nbr_filter rfl (fun e he ↦ (hH_sub e he).1) (fun e he ↦ (hH_sub e he).2.1)
        he₀2 hv_e₀ hu_e₀ huv.symm
    have hN_inter : 3 ≤ #(Nu ∩ Nv) := by
      have hle5 : #(Nu ∪ Nv) ≤ 5 :=
        hA5 ▸ card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
      have := card_union_add_card_inter Nu Nv; omega
    obtain ⟨T, hTsub, hT3⟩ := Finset.exists_subset_card_eq hN_inter
    have hTA : T ⊆ A := hTsub.trans (inter_subset_left.trans (filter_subset _ _))
    have hdisj_eT : Disjoint e₀ T := disjoint_left.mpr fun z hze hzt ↦
      (Finset.mem_sdiff.mp (hTA hzt)).2 hze
    let X := e₀ ∪ T
    have hX5 : #X = 5 := by rw [card_union_of_disjoint hdisj_eT, he₀2, hT3]
    let Su := T.image (fun y ↦ ({u, y} : Finset (Fin 7)))
    let Sv := T.image (fun y ↦ ({v, y} : Finset (Fin 7)))
    have hSu3 : #Su = 3 := hT3 ▸ card_image_of_injOn (injOn_pair_left fun h ↦ huA (hTA h))
    have hSv3 : #Sv = 3 := hT3 ▸ card_image_of_injOn (injOn_pair_left fun h ↦ hvA (hTA h))
    have hSuv_disj : Disjoint Su Sv := disjoint_left.mpr fun e heu hev ↦ by
      rcases mem_image.mp heu with ⟨y₁, _, rfl⟩
      rcases mem_image.mp hev with ⟨y₂, hy₂, hEq⟩
      rcases mem_insert.mp (hEq ▸ mem_insert_self _ _ : u ∈ ({v, y₂} : Finset (Fin 7))) with
        h | h
      · exact huv h
      · exact huA (mem_singleton.mp h ▸ hTA hy₂)
    let S₆ := Su ∪ Sv
    have hS₆6 : #S₆ = 6 := by rw [card_union_of_disjoint hSuv_disj, hSu3, hSv3]
    have hS₆_sub : S₆ ⊆ (X.powersetCard 2).erase e₀ := fun e he ↦ by
      rcases mem_union.mp he with heu | hev <;> rcases mem_image.mp ‹_› with ⟨y, hy, rfl⟩ <;>
        have hyu : y ≠ u := (fun h ↦ huA (h ▸ hTA hy)) <;>
        have hyv : y ≠ v := (fun h ↦ hvA (h ▸ hTA hy))
      · exact mem_erase.mpr ⟨he₀uv.symm ▸ pair_ne_right hyu hyv, mem_powersetCard.mpr
          ⟨pair_subset_of_mem (mem_union_left _ hu_e₀) (mem_union_right _ hy), card_pair hyu.symm⟩⟩
      · exact mem_erase.mpr ⟨he₀uv.symm ▸ pair_ne_right hyu hyv, mem_powersetCard.mpr
          ⟨pair_subset_of_mem (mem_union_left _ hv_e₀) (mem_union_right _ hy), card_pair hyv.symm⟩⟩
    have hS₆_w : ∀ e ∈ S₆, w e = a + 1 := fun e he ↦ by
      rcases mem_union.mp he with heu | hev <;> rcases mem_image.mp ‹_› with ⟨y, hy, rfl⟩
      · exact (mem_filter.mp (mem_filter.mp (mem_inter.mp (hTsub hy)).1).2).2
      · exact (mem_filter.mp (mem_filter.mp (mem_inter.mp (hTsub hy)).2).2).2
    have he₀X : e₀ ∈ X.powersetCard 2 := mem_powersetCard.mpr ⟨subset_union_left, he₀2⟩
    have hX_sum := (isSQMultigraph_iff _ _ _).mp hw X hX5
    have hX_card : #(X.powersetCard 2) = 10 := by rw [card_powersetCard, hX5]; decide
    have hrest_ge : 9 * a + 6 ≤ ∑ e ∈ (X.powersetCard 2).erase e₀, w e := by
      rw [← sum_sdiff hS₆_sub]
      have h1 : ∑ e ∈ S₆, w e = 6 * (a + 1) := by
        rw [sum_congr rfl hS₆_w, sum_const, hS₆6, smul_eq_mul]
      have hcard_rem : #((X.powersetCard 2).erase e₀ \ S₆) = 3 := by
        rw [card_sdiff_of_subset hS₆_sub, card_erase_of_mem he₀X, hX_card, hS₆6]
      have h2 : 3 * a ≤ ∑ e ∈ (X.powersetCard 2).erase e₀ \ S₆, w e := by
        calc 3 * a = ∑ _e ∈ (X.powersetCard 2).erase e₀ \ S₆, a := by
              rw [sum_const, hcard_rem, smul_eq_mul]
          _ ≤ ∑ e ∈ (X.powersetCard 2).erase e₀ \ S₆, w e := sum_le_sum fun e he ↦ by
              have he' := (mem_sdiff.mp he).1
              have he2 : #e = 2 := (mem_powersetCard.mp (mem_of_mem_erase he')).2
              rcases hrange' e (mem_erase.mpr ⟨(mem_erase.mp he').1,
                mem_pairEdges7.mpr he2⟩) with h | h <;> omega
      omega
    have := add_sum_erase (X.powersetCard 2) w he₀X
    omega

/-! ### 3. Cases II–IV: Weights `a + 2`, `a + 3`, and `a + 4` -/

private lemma five_set_edges_sum_le {a : ℕ} {w : Finset (Fin 7) → ℕ}
    (hw : IsSQMultigraph 5 (10 * a + 4) w) (hmin : ∀ e : Finset (Fin 7), #e = 2 → a ≤ w e)
    {U : Finset (Fin 7)} (hU : #U ≤ 5) {S : Finset (Finset (Fin 7))}
    (hSU : ∀ e ∈ S, e ⊆ U ∧ #e = 2) :
    ∑ e ∈ S, w e ≤ #S * a + 4 := by
  classical
  obtain ⟨X, hUX, hX5⟩ := Finset.exists_superset_card_eq hU (by simp : 5 ≤ Fintype.card (Fin 7))
  have hSX : S ⊆ X.powersetCard 2 := fun e he ↦
    mem_powersetCard.mpr ⟨(hSU e he).1.trans hUX, (hSU e he).2⟩
  have hX_sum := (isSQMultigraph_iff _ _ _).mp hw X hX5
  have hX_card : #(X.powersetCard 2) = 10 := by rw [card_powersetCard, hX5]; decide
  have hS_le10 : #S ≤ 10 := hX_card ▸ card_le_card hSX
  have hrem : (10 - #S) * a ≤ ∑ e ∈ X.powersetCard 2 \ S, w e := by
    calc (10 - #S) * a
        = ∑ _e ∈ X.powersetCard 2 \ S, a := by
          rw [sum_const, card_sdiff_of_subset hSX, hX_card, smul_eq_mul]
      _ ≤ ∑ e ∈ X.powersetCard 2 \ S, w e :=
          sum_le_sum fun e he ↦ hmin e (mem_powersetCard.mp (Finset.mem_sdiff.mp he).1).2
  rw [← sum_sdiff hSX] at hX_sum
  have h10 : #S * a + (10 - #S) * a = 10 * a := by rw [← add_mul, Nat.add_sub_of_le hS_le10]
  omega

private lemma five_set_pair_sum_le {a : ℕ} {w : Finset (Fin 7) → ℕ}
    (hw : IsSQMultigraph 5 (10 * a + 4) w) (hmin : ∀ e : Finset (Fin 7), #e = 2 → a ≤ w e)
    {e₁ e₂ : Finset (Fin 7)} (hne : e₁ ≠ e₂) (he₁ : #e₁ = 2) (he₂ : #e₂ = 2) :
    w e₁ + w e₂ ≤ 2 * a + 4 := by
  have hU : #(e₁ ∪ e₂) ≤ 5 := (card_union_le _ _).trans (by omega)
  have hs := five_set_edges_sum_le hw hmin hU (S := {e₁, e₂}) fun e he ↦ by
    rcases mem_insert.mp he with rfl | he'
    · exact ⟨subset_union_left, he₁⟩
    · rw [mem_singleton.mp he']; exact ⟨subset_union_right, he₂⟩
  rw [sum_insert (mem_singleton.not.mpr hne), sum_singleton,
    card_insert_of_notMem (mem_singleton.not.mpr hne), card_singleton] at hs
  omega

private lemma five_set_triple_sum_le {a : ℕ} {w : Finset (Fin 7) → ℕ}
    (hw : IsSQMultigraph 5 (10 * a + 4) w) (hmin : ∀ e : Finset (Fin 7), #e = 2 → a ≤ w e)
    {U e₁ e₂ e₃ : Finset (Fin 7)} (hU : #U ≤ 5) (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃)
    (he₁U : e₁ ⊆ U) (he₂U : e₂ ⊆ U) (he₃U : e₃ ⊆ U)
    (he₁ : #e₁ = 2) (he₂ : #e₂ = 2) (he₃ : #e₃ = 2) :
    w e₁ + w e₂ + w e₃ ≤ 3 * a + 4 := by
  have hs := five_set_edges_sum_le hw hmin hU (S := {e₁, e₂, e₃}) fun e he ↦ by
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact ⟨he₁U, he₁⟩
    · exact ⟨he₂U, he₂⟩
    · exact ⟨he₃U, he₃⟩
  rw [sum_insert (by simp [h12, h13]), sum_insert (mem_singleton.not.mpr h23), sum_singleton,
    card_insert_of_notMem (by simp [h12, h13]),
    card_insert_of_notMem (mem_singleton.not.mpr h23), card_singleton] at hs
  linarith

private lemma five_set_heavy_extra_le {a c : ℕ} {w : Finset (Fin 7) → ℕ}
    (hw : IsSQMultigraph 5 (10 * a + 4) w) (hmin : ∀ e : Finset (Fin 7), #e = 2 → a ≤ w e)
    {U : Finset (Fin 7)} (hU : #U ≤ 5) {S₀ F : Finset (Finset (Fin 7))}
    (hdisj : Disjoint S₀ F) (hS₀ : ∀ e ∈ S₀, e ⊆ U ∧ #e = 2)
    (hS₀sum : ∑ e ∈ S₀, w e = #S₀ * a + c)
    (hF : ∀ e ∈ F, e ⊆ U ∧ #e = 2 ∧ w e = a + 1) : c + #F ≤ 4 := by
  have hs := five_set_edges_sum_le hw hmin hU (S := S₀ ∪ F) fun e he ↦
    (mem_union.mp he).elim (hS₀ e) fun h ↦ ⟨(hF e h).1, (hF e h).2.1⟩
  have hFs : ∑ e ∈ F, w e = #F * (a + 1) := by
    calc ∑ e ∈ F, w e = ∑ _e ∈ F, (a + 1) := sum_congr rfl fun e he ↦ (hF e he).2.2
      _ = #F * (a + 1) := by rw [sum_const, smul_eq_mul]
  rw [sum_union hdisj, card_union_of_disjoint hdisj, hS₀sum, hFs] at hs
  have hring : (#S₀ + #F) * a + (c + #F) = #S₀ * a + c + #F * (a + 1) := by ring
  omega

/-- If every pair of vertices has multiplicity at least `a`, then no pair has multiplicity
exceeding `a + 4`. -/
theorem seven_weight_le_add_four {a : ℕ} {w : Finset (Fin 7) → ℕ}
    (hw : IsSQMultigraph 5 (10 * a + 4) w) (hmin : ∀ e : Finset (Fin 7), #e = 2 → a ≤ w e)
    {e : Finset (Fin 7)} (he : #e = 2) :
    w e ≤ a + 4 := by
  have h := five_set_edges_sum_le hw hmin (U := e) (by omega) (S := {e})
    (fun e' he' ↦ by rw [mem_singleton.mp he']; exact ⟨Subset.rfl, he⟩)
  simp only [sum_singleton, card_singleton, one_mul] at h
  exact h

/-- If every pair has weight in `[a, a + 2]` and some pair has weight `a + 2`, then
`P(G) ≤ a ^ 15 * (a + 1) ^ 5 * (a + 2)`. -/
theorem seven_case_two_bound {a : ℕ} {w : Finset (Fin 7) → ℕ}
    (hw : IsSQMultigraph 5 (10 * a + 4) w)
    (hmin : ∀ e : Finset (Fin 7), #e = 2 → a ≤ w e)
    (hmax : ∀ e : Finset (Fin 7), #e = 2 → w e ≤ a + 2)
    (hex : ∃ e₀ : Finset (Fin 7), #e₀ = 2 ∧ w e₀ = a + 2) :
    uniformTotalProd 2 w ≤ a ^ 15 * (a + 1) ^ 5 * (a + 2) := by
  classical
  obtain ⟨e₀, he₀2, he₀w⟩ := hex
  have he₀mem : e₀ ∈ pairEdges7 := mem_pairEdges7.mpr he₀2
  rw [uniformTotalProd_def]
  change ∏ e ∈ pairEdges7, w e ≤ a ^ 15 * (a + 1) ^ 5 * (a + 2)
  let E' := pairEdges7.erase e₀
  have hE'c : #E' = 20 := by rw [card_erase_of_mem he₀mem, card_pairEdges7]
  let R := Finset.univ \ e₀
  have hR5 : #R = 5 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, he₀2]
  let Inc := E'.filter (fun e ↦ ¬ Disjoint e e₀)
  have hInc_disj : Disjoint Inc (R.powersetCard 2) := disjoint_left.mpr fun e h1 h2 ↦ by
    refine (mem_filter.mp h1).2 (disjoint_left.mpr fun z hze hze₀ ↦ ?_)
    exact (Finset.mem_sdiff.mp ((mem_powersetCard.mp h2).1 hze)).2 hze₀
  have hInc_union : Inc ∪ R.powersetCard 2 = E' := by
    ext e; simp only [mem_union, mem_filter, mem_powersetCard, Inc, E']
    constructor
    · rintro (⟨h, _⟩ | ⟨hsub, he2⟩)
      · exact h
      · exact mem_erase.mpr ⟨fun hEq ↦ by
          obtain ⟨z, hz⟩ := card_pos.mp (by rw [he₀2]; decide : 0 < #e₀)
          exact (Finset.mem_sdiff.mp (hsub (hEq ▸ hz))).2 hz, mem_pairEdges7.mpr he2⟩
    · intro heE'
      have he2 : #e = 2 := mem_pairEdges7.mp (mem_of_mem_erase heE')
      by_cases hsub : e ⊆ R
      · exact Or.inr ⟨hsub, he2⟩
      · refine Or.inl ⟨heE', fun hd ↦ hsub fun z hz ↦ Finset.mem_sdiff.mpr ⟨mem_univ z, ?_⟩⟩
        exact fun hze₀ ↦ disjoint_left.mp hd hz hze₀
  have hInc10 : #Inc = 10 := by
    have hc := congrArg Finset.card hInc_union
    rw [card_union_of_disjoint hInc_disj, hE'c, card_powersetCard, hR5,
      show (5 : ℕ).choose 2 = 10 by decide] at hc
    omega
  have hprod_split : ∏ e ∈ pairEdges7, w e = w e₀ * ∏ e ∈ E', w e :=
    (mul_prod_erase pairEdges7 w he₀mem).symm
  have hpow_le : a ^ 16 * (a + 1) ^ 4 * (a + 2) ≤ a ^ 15 * (a + 1) ^ 5 * (a + 2) := by
    rw [show a ^ 16 * (a + 1) ^ 4 * (a + 2) = (a ^ 15 * (a + 1) ^ 4 * (a + 2)) * a by ring,
      show a ^ 15 * (a + 1) ^ 5 * (a + 2) = (a ^ 15 * (a + 1) ^ 4 * (a + 2)) * (a + 1) by ring]
    exact Nat.mul_le_mul_left _ (Nat.le_succ a)
  by_cases hInc_a : ∀ e ∈ Inc, w e = a
  · have hInc_prod : ∏ e ∈ Inc, w e = a ^ 10 := by
      rw [prod_congr rfl hInc_a, prod_const, hInc10]
    have hR_sum : ∑ e ∈ R.powersetCard 2, w e ≤ a * #(R.powersetCard 2) + 4 := by
      rw [card_powersetCard, hR5, show (5 : ℕ).choose 2 = 10 by decide, mul_comm a 10]
      exact (isSQMultigraph_iff _ _ _).mp hw R hR5
    have hR_prod := prod_le_pow_mul_pow_of_sum_le (R.powersetCard 2) w
      (by rw [card_powersetCard, hR5]; decide : 4 ≤ #(R.powersetCard 2)) hR_sum
    rw [card_powersetCard, hR5, show (5 : ℕ).choose 2 = 10 by decide] at hR_prod
    rw [hprod_split, ← hInc_union, prod_union hInc_disj, hInc_prod, he₀w]
    calc (a + 2) * (a ^ 10 * ∏ e ∈ R.powersetCard 2, w e)
        ≤ (a + 2) * (a ^ 10 * (a ^ 6 * (a + 1) ^ 4)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hR_prod)
      _ = a ^ 16 * (a + 1) ^ 4 * (a + 2) := by ring
      _ ≤ a ^ 15 * (a + 1) ^ 5 * (a + 2) := hpow_le
  · have hInc_u : ∀ e ∈ Inc, #(e₀ ∪ e) ≤ 3 := fun e he ↦ by
      have he2 : #e = 2 := mem_pairEdges7.mp (mem_of_mem_erase (mem_filter.mp he).1)
      obtain ⟨z, hze, hze₀⟩ := not_disjoint_iff.mp (mem_filter.mp he).2
      have hpos : 1 ≤ #(e₀ ∩ e) := card_pos.mpr ⟨z, mem_inter.mpr ⟨hze₀, hze⟩⟩
      have := card_union_add_card_inter e₀ e; omega
    by_cases hInc2 : ∃ e₁ ∈ Inc, w e₁ = a + 2
    · obtain ⟨e₁, he₁Inc, he₁w⟩ := hInc2
      have he₁E' : e₁ ∈ E' := (mem_filter.mp he₁Inc).1
      have he₁_ne : e₁ ≠ e₀ := (mem_erase.mp he₁E').1
      have he₁2 : #e₁ = 2 := mem_pairEdges7.mp (mem_of_mem_erase he₁E')
      have he₁_u : #(e₀ ∪ e₁) ≤ 3 := hInc_u e₁ he₁Inc
      have hrest_a : ∀ e ∈ E'.erase e₁, w e = a := fun e he ↦ by
        have hne1 : e ≠ e₁ := (mem_erase.mp he).1
        have heE' := mem_of_mem_erase he
        have he2 : #e = 2 := mem_pairEdges7.mp (mem_of_mem_erase heE')
        have hs := five_set_triple_sum_le hw hmin ((card_union_le (e₀ ∪ e₁) e).trans (by omega))
          he₁_ne.symm (mem_erase.mp heE').1.symm hne1.symm
          (subset_union_left.trans subset_union_left) (subset_union_right.trans subset_union_left)
          subset_union_right he₀2 he₁2 he2
        have := hmin e he2; omega
      have hE'_prod : ∏ e ∈ E', w e = (a + 2) * a ^ 19 := by
        rw [← mul_prod_erase E' w he₁E', he₁w, prod_congr rfl hrest_a, prod_const,
          card_erase_of_mem he₁E', hE'c]
      rw [hprod_split, hE'_prod, he₀w]
      have hpow5 : a ^ 4 * (a + 2) ≤ (a + 1) ^ 5 := by
        have : a ^ 4 * (a + 2) = a ^ 5 + 2 * a ^ 4 := by ring
        have : (a + 1) ^ 5 = a ^ 5 + 5 * a ^ 4 + 10 * a ^ 3 + 10 * a ^ 2 + 5 * a + 1 := by ring
        omega
      calc (a + 2) * ((a + 2) * a ^ 19) = a ^ 15 * (a ^ 4 * (a + 2)) * (a + 2) := by ring
        _ ≤ a ^ 15 * (a + 1) ^ 5 * (a + 2) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow5)
    · push Not at hInc_a hInc2
      obtain ⟨e₁, he₁Inc, he₁_ne_a⟩ := hInc_a
      have he₁E' : e₁ ∈ E' := (mem_filter.mp he₁Inc).1
      have he₁_ne0 : e₁ ≠ e₀ := (mem_erase.mp he₁E').1
      have he₁2 : #e₁ = 2 := mem_pairEdges7.mp (mem_of_mem_erase he₁E')
      have he₁w : w e₁ = a + 1 := by
        have := hmin e₁ he₁2; have := hmax e₁ he₁2; have := hInc2 e₁ he₁Inc; omega
      obtain ⟨q, hqe₁, hqe₀⟩ := not_disjoint_iff.mp (mem_filter.mp he₁Inc).2
      obtain ⟨p, hpe₀, hpq⟩ := exists_mem_ne (by rw [he₀2]; decide : 1 < #e₀) q
      obtain ⟨x, hxe₁, hxq⟩ := exists_mem_ne (by rw [he₁2]; decide : 1 < #e₁) q
      have he₀_eq : e₀ = {p, q} :=
        (eq_of_subset_of_card_le (pair_subset_of_mem hpe₀ hqe₀) (by rw [card_pair hpq, he₀2])).symm
      have he₁_eq : e₁ = {q, x} :=
        (eq_of_subset_of_card_le (pair_subset_of_mem hqe₁ hxe₁)
          (by rw [card_pair hxq.symm, he₁2])).symm
      have hpx : p ≠ x := fun h ↦ he₁_ne0 (by rw [he₁_eq, he₀_eq, ← h, pair_comm])
      let T : Finset (Fin 7) := {p, q, x}
      have hT3 : #T = 3 := by
        rw [card_insert_of_notMem (by simp [hpq, hpx]), card_insert_of_notMem (by simp [hxq.symm]),
          card_singleton]
      have hT_sub : e₀ ⊆ T ∧ e₁ ⊆ T := by
        refine ⟨?_, ?_⟩
        · rw [he₀_eq]; exact pair_subset_of_mem (mem_insert_self _ _)
            (mem_insert_of_mem (mem_insert_self _ _))
        · rw [he₁_eq]; exact pair_subset_of_mem (mem_insert_of_mem (mem_insert_self _ _))
            (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
      let e₂ : Finset (Fin 7) := {p, x}
      have he₂2 : #e₂ = 2 := card_pair hpx
      have he₂_sub : e₂ ⊆ T := pair_subset_of_mem (mem_insert_self _ _)
        (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
      have he₂_ne0 : e₂ ≠ e₀ := by rw [he₀_eq]; exact pair_ne_right hpx.symm hxq
      have he₂_ne1 : e₂ ≠ e₁ := by rw [he₁_eq]; exact pair_ne_left hpq hpx
      have he₂_Inc : e₂ ∈ Inc := mem_filter.mpr ⟨mem_erase.mpr ⟨he₂_ne0, mem_pairEdges7.mpr he₂2⟩,
        not_disjoint_iff.mpr ⟨p, mem_insert_self _ _, hpe₀⟩⟩
      have he₂_le : w e₂ ≤ a + 1 := by
        have := hmax e₂ he₂2; have := hInc2 e₂ he₂_Inc; omega
      have hE'_le : ∀ e ∈ E', w e = a ∨ w e = a + 1 := fun e he ↦ by
        have he2 : #e = 2 := mem_pairEdges7.mp (mem_of_mem_erase he)
        have hge : a ≤ w e := hmin e he2
        by_cases h1 : e = e₁
        · right; rw [h1, he₁w]
        · have hs := five_set_triple_sum_le hw hmin ((card_union_le T e).trans (by omega))
            he₁_ne0.symm (mem_erase.mp he).1.symm (Ne.symm h1)
            (hT_sub.1.trans subset_union_left) (hT_sub.2.trans subset_union_left)
            subset_union_right he₀2 he₁2 he2
          omega
      let H := E'.filter (fun e ↦ w e = a + 1)
      have hH_le5 : #H ≤ 5 := by
        by_cases he₂w : w e₂ = a + 1
        · have hH_sub : H ⊆ {e₁, e₂} := fun e he ↦ by
            have heE' := (mem_filter.mp he).1; have hew := (mem_filter.mp he).2
            have he2 : #e = 2 := mem_pairEdges7.mp (mem_of_mem_erase heE')
            by_cases h1 : e = e₁
            · exact h1 ▸ mem_insert_self _ _
            · by_cases h2 : e = e₂
              · exact h2 ▸ mem_insert_of_mem (mem_singleton_self _)
              · exfalso
                have hne0 : e ≠ e₀ := (mem_erase.mp heE').1
                have hU5 : #(T ∪ e) ≤ 5 := (card_union_le _ _).trans (by omega)
                have hdisj : Disjoint ({e₀, e₁, e₂} : Finset (Finset (Fin 7))) {e} :=
                  disjoint_singleton_right.mpr (by simp [hne0, h1, h2])
                have hsum0 : ∑ e' ∈ ({e₀, e₁, e₂} : Finset (Finset (Fin 7))), w e' =
                    #({e₀, e₁, e₂} : Finset (Finset (Fin 7))) * a + 4 := by
                  rw [sum_insert (by simp [he₁_ne0.symm, he₂_ne0.symm]),
                    sum_insert (mem_singleton.not.mpr he₂_ne1.symm), sum_singleton,
                    card_insert_of_notMem (by simp [he₁_ne0.symm, he₂_ne0.symm]),
                    card_insert_of_notMem (mem_singleton.not.mpr he₂_ne1.symm), card_singleton,
                    he₀w, he₁w, he₂w]; ring
                have h4 := five_set_heavy_extra_le hw hmin hU5 hdisj
                  (fun e' he' ↦ by
                    simp only [mem_insert, mem_singleton] at he'
                    rcases he' with rfl | rfl | rfl
                    · exact ⟨hT_sub.1.trans subset_union_left, he₀2⟩
                    · exact ⟨hT_sub.2.trans subset_union_left, he₁2⟩
                    · exact ⟨he₂_sub.trans subset_union_left, he₂2⟩)
                  hsum0 (F := {e}) fun e' he' ↦ by
                    rw [mem_singleton.mp he']; exact ⟨subset_union_right, he2, hew⟩
                rw [card_singleton] at h4; omega
          exact (card_le_card hH_sub).trans (by
            have h2 := card_insert_le e₁ {e₂}; rw [card_singleton] at h2; omega)
        · have he₂_a : w e₂ = a := by have := hmin e₂ he₂2; omega
          have he₁H : e₁ ∈ H := mem_filter.mpr ⟨he₁E', he₁w⟩
          let H' := H.erase e₁; let B := Finset.univ \ T
          have hB4 : #B = 4 := by
            rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hT3]
          have hH'_sub : ∀ e ∈ H', #e = 2 ∧ e ≠ e₀ ∧ e ≠ e₁ ∧ e ≠ e₂ ∧ w e = a + 1 :=
            fun e he ↦ by
              obtain ⟨heE', hew⟩ := mem_filter.mp (mem_of_mem_erase he)
              exact ⟨mem_pairEdges7.mp (mem_of_mem_erase heE'), (mem_erase.mp heE').1,
                (mem_erase.mp he).1, fun h ↦ by rw [h, he₂_a] at hew; omega, hew⟩
          have h_not_subT : ∀ e ∈ H', ¬ e ⊆ T := fun e he hsub ↦ by
            obtain ⟨he2, hne0, hne1, hne2, _⟩ := hH'_sub e he
            obtain ⟨y, z, hyz, rfl⟩ := card_eq_two.mp he2
            have hyT := hsub (mem_insert_self _ _)
            have hzT := hsub (mem_insert_of_mem (mem_singleton_self _))
            simp only [T, mem_insert, mem_singleton] at hyT hzT
            rcases hyT with rfl | rfl | rfl <;> rcases hzT with rfl | rfl | rfl
            · exact hyz rfl
            · exact hne0 he₀_eq.symm
            · exact hne2 rfl
            · exact hne0 (by rw [he₀_eq, pair_comm])
            · exact hyz rfl
            · exact hne1 he₁_eq.symm
            · exact hne2 (pair_comm _ _)
            · exact hne1 (by rw [he₁_eq, pair_comm])
            · exact hyz rfl
          have h_pair_B : ∀ {z₁ z₂ : Fin 7}, z₁ ∈ B → z₂ ∈ B → z₁ ≠ z₂ →
              #(H'.filter (· ⊆ insert z₁ (insert z₂ T))) ≤ 1 := fun {z₁ z₂} hz1 hz2 h12 ↦ by
            let U := insert z₁ (insert z₂ T)
            have hU5 : #U = 5 := by
              rw [card_insert_of_notMem (by simp [h12, (Finset.mem_sdiff.mp hz1).2]),
                card_insert_of_notMem (Finset.mem_sdiff.mp hz2).2, hT3]
            have hdisj : Disjoint ({e₀, e₁} : Finset (Finset (Fin 7))) (H'.filter (· ⊆ U)) :=
              disjoint_left.mpr fun e h1 h2 ↦ by
                have heH' := (mem_filter.mp h2).1
                rcases mem_insert.mp h1 with rfl | h1'
                · exact (hH'_sub _ heH').2.1 rfl
                · exact (hH'_sub _ heH').2.2.1 (mem_singleton.mp h1')
            have hsum0 : ∑ e ∈ ({e₀, e₁} : Finset (Finset (Fin 7))), w e =
                #({e₀, e₁} : Finset (Finset (Fin 7))) * a + 3 := by
              rw [sum_insert (mem_singleton.not.mpr he₁_ne0.symm), sum_singleton,
                card_insert_of_notMem (mem_singleton.not.mpr he₁_ne0.symm), card_singleton,
                he₀w, he₁w]; ring
            have h3 := five_set_heavy_extra_le hw hmin hU5.le hdisj
              (fun e he ↦ (mem_insert.mp he).elim
                (fun h ↦ ⟨h ▸ hT_sub.1.trans ((subset_insert z₂ T).trans (subset_insert z₁ _)),
                  h ▸ he₀2⟩)
                (fun h ↦ ⟨(mem_singleton.mp h) ▸
                  hT_sub.2.trans ((subset_insert z₂ T).trans (subset_insert z₁ _)),
                  (mem_singleton.mp h) ▸ he₁2⟩))
              hsum0 fun e he ↦ ⟨(mem_filter.mp he).2,
                (hH'_sub e (mem_filter.mp he).1).1, (hH'_sub e (mem_filter.mp he).1).2.2.2.2⟩
            change #(H'.filter (· ⊆ U)) ≤ 1; omega
          have h_erase_B : ∀ z ∈ B, ∀ F : Finset (Finset (Fin 7)),
              (∀ e ∈ F, e ⊆ B.erase z ∧ #e = 2 ∧ w e = a + 1) → #F ≤ 2 := fun z hz F hF ↦ by
            let U := e₀ ∪ B.erase z
            have hdisj_eB : Disjoint e₀ (B.erase z) := disjoint_left.mpr fun w hwe hwB ↦
              (Finset.mem_sdiff.mp (mem_of_mem_erase hwB)).2 (hT_sub.1 hwe)
            have hU5 : #U = 5 := by
              rw [card_union_of_disjoint hdisj_eB, he₀2, card_erase_of_mem hz, hB4]
            have he₀F : e₀ ∉ F := fun h ↦ by
              obtain ⟨z', hz'⟩ := card_pos.mp (by rw [he₀2]; decide : 0 < #e₀)
              exact (Finset.mem_sdiff.mp (mem_of_mem_erase ((hF e₀ h).1 hz'))).2 (hT_sub.1 hz')
            have h2 := five_set_heavy_extra_le (c := 2) hw hmin hU5.le
              (disjoint_singleton_left.mpr he₀F)
              (fun e he ↦ by rw [mem_singleton.mp he]; exact ⟨subset_union_left, he₀2⟩)
              (by simp [he₀w]) fun e he ↦
              ⟨(hF e he).1.trans subset_union_right, (hF e he).2.1, (hF e he).2.2⟩
            omega
          have hH'4 : #H' ≤ 4 := by
            by_cases hexB : ∃ eStar ∈ H', ¬ eStar ⊆ B
            · obtain ⟨eStar, heStarH', heStar_nB⟩ := hexB
              have heStar2 : #eStar = 2 := (hH'_sub eStar heStarH').1
              obtain ⟨z₀, hz₀_in, hz₀_B⟩ : ∃ z₀ ∈ B, z₀ ∈ eStar := by
                by_contra hnone; push Not at hnone
                exact h_not_subT eStar heStarH' fun z hz ↦ by
                  by_contra hzT; exact hnone z (Finset.mem_sdiff.mpr ⟨mem_univ z, hzT⟩) hz
              have heStar_sub : eStar ⊆ insert z₀ T := by
                obtain ⟨y₀, hy₀_in, hy₀_nB⟩ := not_subset.mp heStar_nB
                have hy₀_T : y₀ ∈ T := by
                  by_contra hy₀_nT; exact hy₀_nB (Finset.mem_sdiff.mpr ⟨mem_univ y₀, hy₀_nT⟩)
                have hne : y₀ ≠ z₀ := fun h ↦ hy₀_nB (h ▸ hz₀_in)
                have heq : eStar = {y₀, z₀} :=
                  (eq_of_subset_of_card_le (pair_subset_of_mem hy₀_in hz₀_B)
                    (by rw [card_pair hne, heStar2])).symm
                rw [heq]; exact pair_subset_of_mem (mem_insert_of_mem hy₀_T) (mem_insert_self _ _)
              have hrest_sub : ∀ e ∈ H'.erase eStar, e ⊆ B.erase z₀ := fun e he ↦ by
                have hne_star : e ≠ eStar := (mem_erase.mp he).1
                have heH' := mem_of_mem_erase he
                have he2 : #e = 2 := (hH'_sub e heH').1
                have hcontra2 : ∀ z₁ ∈ B.erase z₀, ¬ e ⊆ insert z₁ (insert z₀ T) :=
                  fun z₁ hz₁ hsub ↦ by
                    have hle1 := h_pair_B (mem_of_mem_erase hz₁) hz₀_in (mem_erase.mp hz₁).1
                    let S₂ : Finset (Finset (Fin 7)) := {eStar, e}
                    have hS₂c : #S₂ = 2 := by
                      rw [card_insert_of_notMem (mem_singleton.not.mpr hne_star.symm),
                        card_singleton]
                    have hS₂_sub : S₂ ⊆ H'.filter (· ⊆ insert z₁ (insert z₀ T)) := fun e' he' ↦ by
                      rcases mem_insert.mp he' with rfl | he''
                      · exact mem_filter.mpr ⟨heStarH', heStar_sub.trans (subset_insert z₁ _)⟩
                      · rw [mem_singleton.mp he'']; exact mem_filter.mpr ⟨heH', hsub⟩
                    have := card_le_card hS₂_sub; omega
                have hz₀_not : z₀ ∉ e := fun hz₀e ↦ by
                  obtain ⟨y₁, hy₁_in, hy₁_ne⟩ := exists_mem_ne (by rw [he2]; decide : 1 < #e) z₀
                  have heq : e = {z₀, y₁} :=
                    (eq_of_subset_of_card_le (pair_subset_of_mem hz₀e hy₁_in)
                      (by rw [card_pair hy₁_ne.symm, he2])).symm
                  by_cases hy₁T : y₁ ∈ T
                  · have hposB : 0 < #(B.erase z₀) := by
                      rw [card_erase_of_mem hz₀_in, hB4]; decide
                    obtain ⟨z₁, hz₁⟩ := card_pos.mp hposB
                    exact hcontra2 z₁ hz₁ <| by
                      rw [heq]
                      exact pair_subset_of_mem (mem_insert_of_mem (mem_insert_self _ _))
                        (mem_insert_of_mem (mem_insert_of_mem hy₁T))
                  · have hy₁B : y₁ ∈ B.erase z₀ :=
                      mem_erase.mpr ⟨hy₁_ne, Finset.mem_sdiff.mpr ⟨mem_univ y₁, hy₁T⟩⟩
                    exact hcontra2 y₁ hy₁B <| by
                      rw [heq]
                      exact pair_subset_of_mem (mem_insert_of_mem (mem_insert_self _ _))
                        (mem_insert_self _ _)
                intro w hw
                refine mem_erase.mpr ⟨fun h ↦ hz₀_not (h ▸ hw), Finset.mem_sdiff.mpr
                  ⟨mem_univ w, fun hwT ↦ ?_⟩⟩
                obtain ⟨z₁, hz₁_in, hz₁_nT⟩ : ∃ z₁ ∈ e, z₁ ∉ T := by
                  by_contra hnone; push Not at hnone; exact h_not_subT e heH' hnone
                have hz₁_B : z₁ ∈ B.erase z₀ :=
                  mem_erase.mpr ⟨fun h ↦ hz₀_not (h ▸ hz₁_in),
                    Finset.mem_sdiff.mpr ⟨mem_univ z₁, hz₁_nT⟩⟩
                have hne_wz : w ≠ z₁ := fun h ↦ hz₁_nT (h ▸ hwT)
                have heq : e = {w, z₁} :=
                  (eq_of_subset_of_card_le (pair_subset_of_mem hw hz₁_in)
                    (by rw [card_pair hne_wz, he2])).symm
                exact hcontra2 z₁ hz₁_B <| by
                  rw [heq]
                  exact pair_subset_of_mem (mem_insert_of_mem (mem_insert_of_mem hwT))
                    (mem_insert_self _ _)
              have hF₀_le2 := h_erase_B z₀ hz₀_in (H'.erase eStar) fun e he ↦
                ⟨hrest_sub e he, (hH'_sub e (mem_of_mem_erase he)).1,
                  (hH'_sub e (mem_of_mem_erase he)).2.2.2.2⟩
              have := card_erase_add_one heStarH'; omega
            · push Not at hexB
              have hB_er : ∀ z ∈ B, #(H'.filter (· ⊆ B.erase z)) ≤ 2 := fun z hz ↦
                h_erase_B z hz _ fun e he ↦ ⟨(mem_filter.mp he).2,
                  (hH'_sub e (mem_filter.mp he).1).1, (hH'_sub e (mem_filter.mp he).1).2.2.2.2⟩
              have hsum_dc : ∑ z ∈ B, #(H'.filter (· ⊆ B.erase z)) = 2 * #H' := by
                calc ∑ z ∈ B, #(H'.filter (· ⊆ B.erase z))
                    = ∑ z ∈ B, ∑ e ∈ H', (if e ⊆ B.erase z then 1 else 0) :=
                      sum_congr rfl fun z _ ↦ by rw [card_filter]
                  _ = ∑ e ∈ H', #(B.filter (fun z ↦ e ⊆ B.erase z)) := by
                      rw [sum_comm]; exact sum_congr rfl fun e _ ↦ by rw [card_filter]
                  _ = ∑ _e ∈ H', 2 := sum_congr rfl fun e he ↦ by
                      have hfilt : B.filter (fun z ↦ e ⊆ B.erase z) = B \ e := by
                        ext z; simp only [mem_filter, Finset.mem_sdiff]
                        exact ⟨fun ⟨hzB, hsub⟩ ↦ ⟨hzB, fun hze ↦ (mem_erase.mp (hsub hze)).1
                          rfl⟩, fun ⟨hzB, hze⟩ ↦ ⟨hzB, fun w hw ↦
                          mem_erase.mpr ⟨fun hwz ↦ hze (hwz ▸ hw), hexB e he hw⟩⟩⟩
                      rw [hfilt, card_sdiff_of_subset (hexB e he), hB4, (hH'_sub e he).1]
                  _ = 2 * #H' := by rw [sum_const, smul_eq_mul, mul_comm]
              have hrhs : ∑ z ∈ B, #(H'.filter (· ⊆ B.erase z)) ≤ 8 := by
                calc ∑ z ∈ B, #(H'.filter (· ⊆ B.erase z)) ≤ ∑ _z ∈ B, 2 := sum_le_sum hB_er
                  _ = 8 := by rw [sum_const, hB4, smul_eq_mul]
              omega
          have hcard_H : #H = #H' + 1 := (card_erase_add_one he₁H).symm
          omega
      have hE'_prod : ∏ e ∈ E', w e ≤ a ^ 15 * (a + 1) ^ 5 := by
        rw [prod_eq_pow_mul_pow_of_two_values (fun e he ↦ hE'_le e he)]
        change a ^ (#E' - #H) * (a + 1) ^ #H ≤ a ^ 15 * (a + 1) ^ 5
        rw [show (15 : ℕ) = #E' - 5 by rw [hE'c]]
        exact pow_mul_pow_le_of_count_le hH_le5 (by rw [hE'c]; decide)
      rw [hprod_split, he₀w]
      calc (a + 2) * ∏ e ∈ E', w e ≤ (a + 2) * (a ^ 15 * (a + 1) ^ 5) :=
            Nat.mul_le_mul_left _ hE'_prod
        _ = a ^ 15 * (a + 1) ^ 5 * (a + 2) := by ring

/-- If every pair has weight at least `a` and some pair has weight `a + 3`, then
`P(G) ≤ a ^ 18 * (a + 1) ^ 2 * (a + 3)`. -/
theorem seven_case_three_bound {a : ℕ} {w : Finset (Fin 7) → ℕ}
    (hw : IsSQMultigraph 5 (10 * a + 4) w)
    (hmin : ∀ e : Finset (Fin 7), #e = 2 → a ≤ w e)
    (hex : ∃ e₀ : Finset (Fin 7), #e₀ = 2 ∧ w e₀ = a + 3) :
    uniformTotalProd 2 w ≤ a ^ 18 * (a + 1) ^ 2 * (a + 3) := by
  classical
  obtain ⟨e₀, he₀2, he₀w⟩ := hex
  have he₀mem : e₀ ∈ pairEdges7 := mem_pairEdges7.mpr he₀2
  rw [uniformTotalProd_def]
  change ∏ e ∈ pairEdges7, w e ≤ a ^ 18 * (a + 1) ^ 2 * (a + 3)
  let E' := pairEdges7.erase e₀
  have hE'c : #E' = 20 := by rw [card_erase_of_mem he₀mem, card_pairEdges7]
  have hE'_range : ∀ e ∈ E', w e = a ∨ w e = a + 1 := fun e he ↦ by
    have he2 : #e = 2 := mem_pairEdges7.mp (mem_of_mem_erase he)
    have hs := five_set_pair_sum_le hw hmin (mem_erase.mp he).1.symm he₀2 he2
    have := hmin e he2; omega
  let H := E'.filter (fun e ↦ w e = a + 1)
  have hH_le2 : #H ≤ 2 := by
    by_cases hInc : ∃ e₁ ∈ H, ¬ Disjoint e₁ e₀
    · obtain ⟨e₁, he₁H, hnd⟩ := hInc
      have he₁E' := (mem_filter.mp he₁H).1; have he₁w := (mem_filter.mp he₁H).2
      have he₁_ne : e₁ ≠ e₀ := (mem_erase.mp he₁E').1
      have he₁2 : #e₁ = 2 := mem_pairEdges7.mp (mem_of_mem_erase he₁E')
      obtain ⟨z, hze₁, hze₀⟩ := not_disjoint_iff.mp hnd
      have hpos : 1 ≤ #(e₀ ∩ e₁) := card_pos.mpr ⟨z, mem_inter.mpr ⟨hze₀, hze₁⟩⟩
      have hu3 : #(e₀ ∪ e₁) ≤ 3 := by have := card_union_add_card_inter e₀ e₁; omega
      have hH_sub : H ⊆ {e₁} := fun e he ↦ by
        by_contra hne1
        rw [mem_singleton] at hne1
        have heE' := (mem_filter.mp he).1; have hew := (mem_filter.mp he).2
        have he2 : #e = 2 := mem_pairEdges7.mp (mem_of_mem_erase heE')
        have hs := five_set_triple_sum_le hw hmin ((card_union_le (e₀ ∪ e₁) e).trans (by omega))
          he₁_ne.symm (mem_erase.mp heE').1.symm (Ne.symm hne1)
          (subset_union_left.trans subset_union_left) (subset_union_right.trans subset_union_left)
          subset_union_right he₀2 he₁2 he2
        omega
      exact (card_le_card hH_sub).trans (by simp)
    · push Not at hInc
      have hH_disj : Set.PairwiseDisjoint (H : Set (Finset (Fin 7))) id :=
        fun e₁ he₁ e₂ he₂ h12 ↦ by
          by_contra hnd
          have h1E := (mem_filter.mp he₁).1; have h2E := (mem_filter.mp he₂).1
          have h1c := mem_pairEdges7.mp (mem_of_mem_erase h1E)
          have h2c := mem_pairEdges7.mp (mem_of_mem_erase h2E)
          have h12' : #(e₁ ∪ e₂) ≤ 3 := by
            obtain ⟨z, hz1, hz2⟩ := not_disjoint_iff.mp (by simpa [Function.id_def] using hnd)
            have hpos : 1 ≤ #(e₁ ∩ e₂) := card_pos.mpr ⟨z, mem_inter.mpr ⟨hz1, hz2⟩⟩
            have := card_union_add_card_inter e₁ e₂; omega
          have hs := five_set_triple_sum_le hw hmin ((card_union_le e₀ (e₁ ∪ e₂)).trans (by omega))
            (mem_erase.mp h1E).1.symm (mem_erase.mp h2E).1.symm h12 subset_union_left
            (subset_union_left.trans subset_union_right)
            (subset_union_right.trans subset_union_right) he₀2 h1c h2c
          rw [he₀w, (mem_filter.mp he₁).2, (mem_filter.mp he₂).2] at hs; omega
      let R := Finset.univ \ e₀
      have hR5 : #R = 5 := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, he₀2]
      have hbi_sub : H.biUnion id ⊆ R := fun z hz ↦ by
        rcases mem_biUnion.mp hz with ⟨e, heH, hze⟩
        exact Finset.mem_sdiff.mpr ⟨mem_univ z, fun hze₀ ↦ disjoint_left.mp (hInc e heH) hze hze₀⟩
      have hbi_c : #(H.biUnion id) = 2 * #H := by
        have hs : ∑ u ∈ H, #(id u) = ∑ _u ∈ H, 2 := sum_congr rfl fun e he ↦
          mem_pairEdges7.mp (mem_of_mem_erase (mem_filter.mp he).1)
        rw [card_biUnion hH_disj, hs, sum_const, smul_eq_mul, mul_comm]
      have := hR5 ▸ hbi_c ▸ card_le_card hbi_sub; omega
  have hE'_prod : ∏ e ∈ E', w e ≤ a ^ 18 * (a + 1) ^ 2 := by
    rw [prod_eq_pow_mul_pow_of_two_values hE'_range]
    change a ^ (#E' - #H) * (a + 1) ^ #H ≤ a ^ 18 * (a + 1) ^ 2
    rw [show (18 : ℕ) = #E' - 2 by rw [hE'c]]
    exact pow_mul_pow_le_of_count_le hH_le2 (by rw [hE'c]; decide)
  rw [← mul_prod_erase pairEdges7 w he₀mem, he₀w]
  calc (a + 3) * ∏ e ∈ E', w e ≤ (a + 3) * (a ^ 18 * (a + 1) ^ 2) :=
        Nat.mul_le_mul_left _ hE'_prod
    _ = a ^ 18 * (a + 1) ^ 2 * (a + 3) := by ring

/-- If every pair has weight at least `a` and some pair has weight `a + 4`, then
`P(G) ≤ a ^ 20 * (a + 4)`. -/
theorem seven_case_four_bound {a : ℕ} {w : Finset (Fin 7) → ℕ}
    (hw : IsSQMultigraph 5 (10 * a + 4) w) (hmin : ∀ e : Finset (Fin 7), #e = 2 → a ≤ w e)
    (hex : ∃ e₀ : Finset (Fin 7), #e₀ = 2 ∧ w e₀ = a + 4) :
    uniformTotalProd 2 w ≤ a ^ 20 * (a + 4) := by
  classical
  obtain ⟨e₀, he₀2, he₀w⟩ := hex
  have he₀mem : e₀ ∈ pairEdges7 := mem_pairEdges7.mpr he₀2
  rw [uniformTotalProd_def]
  change ∏ e ∈ pairEdges7, w e ≤ a ^ 20 * (a + 4)
  let E' := pairEdges7.erase e₀
  have hE'c : #E' = 20 := by rw [card_erase_of_mem he₀mem, card_pairEdges7]
  have hrest : ∀ e ∈ E', w e = a := fun e he ↦ by
    have he2 : #e = 2 := mem_pairEdges7.mp (mem_of_mem_erase he)
    have hs := five_set_pair_sum_le hw hmin (mem_erase.mp he).1.symm he₀2 he2
    have := hmin e he2; omega
  rw [← mul_prod_erase pairEdges7 w he₀mem, he₀w, prod_congr rfl hrest, prod_const, hE'c]
  ring_nf; rfl

/-! ### 4. Bound Comparisons and `n = 7` Extremal Bounds -/

/-- Every `(5, 10a + 4)`-multigraph on `7` vertices (`a ≥ 3`) satisfies
`P(G) < (a - 1) * a ^ 11 * (a + 1) ^ 9`. -/
theorem seven_prod_lt_upper {a : ℕ} {w : Finset (Fin 7) → ℕ}
    (ha : 3 ≤ a) (hw : IsSQMultigraph 5 (10 * a + 4) w) :
    uniformTotalProd 2 w < (a - 1) * a ^ 11 * (a + 1) ^ 9 := by
  have ha0 : 0 < a ^ 11 := pow_pos (by omega) 11
  have ha1_0 : 0 < (a + 1) ^ 5 := pow_pos (by omega) 5
  have hcmp_14 : a ^ 14 * (a + 1) ^ 7 < (a - 1) * a ^ 11 * (a + 1) ^ 9 := by
    have hcore : a ^ 3 < (a - 1) * (a + 1) ^ 2 := by zify [show 1 ≤ a by omega]; nlinarith
    calc a ^ 14 * (a + 1) ^ 7 = a ^ 3 * (a ^ 11 * (a + 1) ^ 7) := by ring
      _ < (a - 1) * (a + 1) ^ 2 * (a ^ 11 * (a + 1) ^ 7) :=
        Nat.mul_lt_mul_of_pos_right hcore (Nat.mul_pos ha0 (pow_pos (by omega) 7))
      _ = (a - 1) * a ^ 11 * (a + 1) ^ 9 := by ring
  have hcmp_15 : a ^ 15 * (a + 1) ^ 5 * (a + 2) < (a - 1) * a ^ 11 * (a + 1) ^ 9 := by
    have hcore : a ^ 4 * (a + 2) < (a - 1) * (a + 1) ^ 4 := by
      obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' ha
      have hexp : (b + 2) * (b + 4) ^ 4 =
          (b + 3) ^ 4 * (b + 5) + (b ^ 4 + 14 * b ^ 3 + 70 * b ^ 2 + 147 * b + 107) := by ring
      rw [show b + 3 - 1 = b + 2 by omega, show b + 3 + 1 = b + 4 by omega,
        show b + 3 + 2 = b + 5 by omega, hexp]; omega
    calc a ^ 15 * (a + 1) ^ 5 * (a + 2) = a ^ 4 * (a + 2) * (a ^ 11 * (a + 1) ^ 5) := by ring
      _ < (a - 1) * (a + 1) ^ 4 * (a ^ 11 * (a + 1) ^ 5) :=
        Nat.mul_lt_mul_of_pos_right hcore (Nat.mul_pos ha0 ha1_0)
      _ = (a - 1) * a ^ 11 * (a + 1) ^ 9 := by ring
  have hcmp_18 : a ^ 18 * (a + 1) ^ 2 * (a + 3) < (a - 1) * a ^ 11 * (a + 1) ^ 9 := by
    have hstep : a ^ 3 * (a + 3) ≤ (a + 1) ^ 3 * (a + 2) := by
      have : a ^ 3 * (a + 3) = a ^ 4 + 3 * a ^ 3 := by ring
      have : (a + 1) ^ 3 * (a + 2) = a ^ 4 + 5 * a ^ 3 + 9 * a ^ 2 + 7 * a + 2 := by ring
      omega
    calc a ^ 18 * (a + 1) ^ 2 * (a + 3) = (a ^ 3 * (a + 3)) * (a ^ 15 * (a + 1) ^ 2) := by ring
      _ ≤ ((a + 1) ^ 3 * (a + 2)) * (a ^ 15 * (a + 1) ^ 2) := Nat.mul_le_mul_right _ hstep
      _ = a ^ 15 * (a + 1) ^ 5 * (a + 2) := by ring
      _ < (a - 1) * a ^ 11 * (a + 1) ^ 9 := hcmp_15
  have hcmp_20 : a ^ 20 * (a + 4) < (a - 1) * a ^ 11 * (a + 1) ^ 9 := by
    have hstep : a ^ 2 * (a + 4) ≤ (a + 1) ^ 2 * (a + 3) := by
      have : a ^ 2 * (a + 4) = a ^ 3 + 4 * a ^ 2 := by ring
      have : (a + 1) ^ 2 * (a + 3) = a ^ 3 + 5 * a ^ 2 + 7 * a + 3 := by ring
      omega
    calc a ^ 20 * (a + 4) = (a ^ 2 * (a + 4)) * a ^ 18 := by ring
      _ ≤ ((a + 1) ^ 2 * (a + 3)) * a ^ 18 := Nat.mul_le_mul_right _ hstep
      _ = a ^ 18 * (a + 1) ^ 2 * (a + 3) := by ring
      _ < (a - 1) * a ^ 11 * (a + 1) ^ 9 := hcmp_18
  have hsum_le := seven_uniformTotalWeight_le hw
  rcases Nat.lt_or_eq_of_le hsum_le with hlt | hsum
  · exact (seven_prod_le_of_weight_le_21a_add_7 (Nat.le_of_lt_succ hlt)).trans_lt hcmp_14
  · by_cases hsmall : ∃ e₀ : Finset (Fin 7), #e₀ = 2 ∧ w e₀ ≤ a - 1
    · exact seven_prod_lt_of_exists_weight_le_pred ha hw hsum hsmall
    · push Not at hsmall
      have hmin : ∀ e : Finset (Fin 7), #e = 2 → a ≤ w e := fun e he ↦ by
        have := hsmall e he; omega
      have hne : pairEdges7.Nonempty := ⟨{0, 1}, mem_pairEdges7.mpr (by decide)⟩
      obtain ⟨eM, heM_mem, heM_max⟩ := pairEdges7.exists_max_image w hne
      have heM2 : #eM = 2 := mem_pairEdges7.mp heM_mem
      have hM_ge : a ≤ w eM := hmin eM heM2
      have hM_le : w eM ≤ a + 4 := seven_weight_le_add_four hw hmin heM2
      have hmax_all : ∀ e : Finset (Fin 7), #e = 2 → w e ≤ w eM := fun e he ↦
        heM_max e (mem_pairEdges7.mpr he)
      rcases (by omega : w eM ≤ a + 1 ∨ w eM = a + 2 ∨ w eM = a + 3 ∨ w eM = a + 4) with
          h1 | h2 | h3 | h4
      · exact False.elim (case_one_impossible hw (fun e he ↦ by
          have := hmin e he; have := hmax_all e he; omega) hsum)
      · exact (seven_case_two_bound hw hmin (fun e he ↦ by
          have := hmax_all e he; omega) ⟨eM, heM2, h2⟩).trans_lt hcmp_15
      · exact (seven_case_three_bound hw hmin ⟨eM, heM2, h3⟩).trans_lt hcmp_18
      · exact (seven_case_four_bound hw hmin ⟨eM, heM2, h4⟩).trans_lt hcmp_20

/-- Non-asymptotic bounds at `n = 7`: for `a ≥ 3`,
`(a - 2) * (a + 1) ^ 10 * a ^ 10 ≤ ex_Π(7, 5, 10a + 4) < (a - 1) * a ^ 11 * (a + 1) ^ 9`. -/
theorem theorem_one_part_ii_bounds {a : ℕ} (ha : 3 ≤ a) :
    (a - 2) * (a + 1) ^ 10 * a ^ 10 ≤ prodExtremal 7 5 (10 * a + 4) ∧
      prodExtremal 7 5 (10 * a + 4) < (a - 1) * a ^ 11 * (a + 1) ^ 9 := by
  refine ⟨?_, ?_⟩
  · have hlow := turanMaxProd_le_prodExtremal (r := 2) (d := 2) (a := a) (s := 5) (n := 7)
      (by decide) (by decide) (by decide)
    rw [sigma_two_two_five (by omega), pi_two_two_seven ha] at hlow
    linarith
  · obtain ⟨w, hw, hprod⟩ :=
      exists_isSQMultigraph_edgeTotalProd_eq (n := 7) (s := 5) (q := 10 * a + 4)
        (by decide) (by decide)
    rw [← hprod]
    exact seven_prod_lt_upper ha hw

/-- Asymptotic limit at `n = 7`: `ex_Π(7, 5, 10a + 4) / Π_{2,2}(a, 7) → 1` as `a → ∞`. -/
theorem theorem_one_part_ii_tendsto :
    Tendsto (fun a : ℕ ↦ (prodExtremal 7 5 (10 * a + 4) : ℝ) / (turanMaxProd 2 2 a 7 : ℝ))
      atTop (𝓝 1) := by
  have hden_pos : ∀ {a : ℕ}, 3 ≤ a → (0 : ℝ) < ((a - 2) * a ^ 10 * (a + 1) ^ 10 : ℕ) :=
    fun {a} ha ↦ by
      have hp : 0 < (a - 2) * a ^ 10 * (a + 1) ^ 10 :=
        Nat.mul_pos (Nat.mul_pos (by omega) (pow_pos (by omega) 10)) (pow_pos (by omega) 10)
      exact_mod_cast hp
  have hlow : ∀ᶠ a : ℕ in atTop,
      (1 : ℝ) ≤ (prodExtremal 7 5 (10 * a + 4) : ℝ) / (turanMaxProd 2 2 a 7 : ℝ) := by
    refine eventually_atTop.mpr ⟨3, fun a ha ↦ ?_⟩
    have hbounds := theorem_one_part_ii_bounds ha
    rw [pi_two_two_seven ha]
    refine (one_le_div (hden_pos ha)).mpr ?_
    exact_mod_cast show (a - 2) * a ^ 10 * (a + 1) ^ 10 ≤ prodExtremal 7 5 (10 * a + 4) by
      linarith [hbounds.1]
  have hup_le : ∀ᶠ a : ℕ in atTop,
      (prodExtremal 7 5 (10 * a + 4) : ℝ) / (turanMaxProd 2 2 a 7 : ℝ) ≤
        (((a : ℝ) - 1) / ((a : ℝ) - 2)) * ((a : ℝ) / ((a : ℝ) + 1)) := by
    refine eventually_atTop.mpr ⟨3, fun a ha ↦ ?_⟩
    have hbounds := theorem_one_part_ii_bounds ha
    rw [pi_two_two_seven ha]
    have hltR : (prodExtremal 7 5 (10 * a + 4) : ℝ) ≤
        (((a - 1) * a ^ 11 * (a + 1) ^ 9 : ℕ) : ℝ) := by exact_mod_cast hbounds.2.le
    calc (prodExtremal 7 5 (10 * a + 4) : ℝ) / (((a - 2) * a ^ 10 * (a + 1) ^ 10 : ℕ) : ℝ)
        ≤ (((a - 1) * a ^ 11 * (a + 1) ^ 9 : ℕ) : ℝ) /
            (((a - 2) * a ^ 10 * (a + 1) ^ 10 : ℕ) : ℝ) := by gcongr
      _ = (((a : ℝ) - 1) / ((a : ℝ) - 2)) * ((a : ℝ) / ((a : ℝ) + 1)) := by
          push_cast [Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_sub (by omega : 2 ≤ a)]
          have h3a : (3 : ℝ) ≤ a := by exact_mod_cast ha
          have h1 : (a : ℝ) - 2 ≠ 0 := by linarith
          have h2 : (a : ℝ) ≠ 0 := by linarith
          have h3 : (a : ℝ) + 1 ≠ 0 := by linarith
          field_simp
  have ht1 : Tendsto (fun a : ℕ ↦ ((a : ℝ) - 1) / ((a : ℝ) - 2)) atTop (𝓝 1) := by
    have hadd : Tendsto (fun a : ℕ ↦ 1 + (1 : ℝ) / ((a : ℝ) - 2)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
        tendsto_const_nhds).const_div_atTop 1)
    rw [add_zero] at hadd
    refine hadd.congr' (eventually_atTop.mpr ⟨3, fun a ha ↦ ?_⟩)
    have hne : (a : ℝ) - 2 ≠ 0 := by linarith [show (3 : ℝ) ≤ a by exact_mod_cast ha]
    field_simp; ring
  have ht2 : Tendsto (fun a : ℕ ↦ (a : ℝ) / ((a : ℝ) + 1)) atTop (𝓝 1) := by
    have hsub : Tendsto (fun a : ℕ ↦ 1 - (1 : ℝ) / ((a : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
        tendsto_const_nhds).const_div_atTop 1)
    rw [sub_zero] at hsub
    refine hsub.congr' (eventually_atTop.mpr ⟨1, fun a _ ↦ ?_⟩)
    have hne : (a : ℝ) + 1 ≠ 0 := by positivity
    field_simp; ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [mul_one] using ht1.mul ht2) hlow hup_le

end

end Papers.arxiv_2301_10430
