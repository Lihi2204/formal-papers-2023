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
public import Papers.arxiv_2303_15635.FourCycleSpex
public import Papers.arxiv_2303_15635.SpectralAndConnectedLemmas
public import Papers.arxiv_2303_15635.TemplatePathLemmas

import PaperLib.Combinatorics.ExtremalGraphTheory.BondySimonovits
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preliminary Extremal and Spectral Lemmas (`arXiv:2303.15635`, Section 3)

This module formalizes the Section 3 Perron weight-set bounds of Dheer Noal
Desai, *Spectral Turán problems for intersecting even cycles*
(`main.tex`, `lines 217–513`), and re-exports the full Section 3
suite via `Papers.arxiv_2303_15635.TemplatePathLemmas`,
`Papers.arxiv_2303_15635.FourCycleSpex`, and
`Papers.arxiv_2303_15635.SpectralAndConnectedLemmas`, under standard Lean axioms.

## Main declarations

- **Spectral lower bound & degree squares**:
  `le_adjSpectralRadius_of_le_mulVec`,
  `le_adjSpectralRadius_induce_of_le_mulVec`,
  `sum_sq_degree_le_of_free_intersectingEvenCycle`,
  `sum_sq_degree_lt_of_free_intersectingEvenCycle`.
- **Extremal template spectra**:
  `adjSpectralRadius_snkGraph_eq`,
  `sqrt_mul_le_adjSpectralRadius_snkGraph`,
  `adjSpectralRadius_snkGraph_lt_snkPlusGraph`,
  `adjSpectralRadius_snkGraph_lt_fnkGraph`.
- **Section 3 spectral bounds & Turán bounds**:
  `adjSpectralRadius_lt_sqrt_mul_of_free_intersectingEvenCycle`,
  `sqrt_kappa_mul_le_adjSpectralRadius_of_free_templates`,
  `sqrt_kappa_mul_le_adjSpectralRadius_of_isSpexExtremal`,
  `adjSpectralRadius_snkGraph_le_of_isSpexExtremal`,
  `extremalNumber_le_const_rpow_of_isContained_iec`,
  `extremalNumber_intersectingEvenCycle_le_const_rpow`,
  `exists_const_delta_extremalNumber_le_of_isContained_iec_free_c4`,
  `exists_const_delta_extremalNumber_intersectingEvenCycle_le`.
- **Perron weight-set bounds**:
  `card_largeWeightSet_and_midWeightSet_le_of_isContained_iec`,
  `card_largeWeightSet_and_midWeightSet_le_of_isSpexExtremal`.
- **Connectedness and minimum eigenvector entry**:
  `connected_and_inv_adjSpectralRadius_le_of_isSpexExtremal_intersectingEvenCycle`,
  `connected_and_inv_adjSpectralRadius_le_of_isSpexExtremal_card_lt`.

## Source correspondence

Corresponds to `main.tex`, Section 3 (`lines 217–513`):
- `\label{lower bound for spectral radius of nonnegative matrices}`:
  `le_adjSpectralRadius_of_le_mulVec`, `le_adjSpectralRadius_induce_of_le_mulVec`.
- `\label{theorem degree squares}`:
  `sum_sq_degree_le_of_free_intersectingEvenCycle`,
  `sum_sq_degree_lt_of_free_intersectingEvenCycle`.
- `\label{extremal containing C4}`:
  `extremalNumber_intersectingEvenCycle_le_const_rpow`.
- `\label{bounds on turan number for 1-subdivisions}`, `\label{extremal not containing C4}`:
  `exists_const_delta_extremalNumber_intersectingEvenCycle_le`.
- `\label{bounds on lambda}`:
  `adjSpectralRadius_lt_sqrt_mul_of_free_intersectingEvenCycle`,
  `sqrt_kappa_mul_le_adjSpectralRadius_of_isSpexExtremal`.
- `\label{lemma:LM}`:
  `card_largeWeightSet_and_midWeightSet_le_of_isSpexExtremal`.
- `\label{G is connected}`, `\label{remark for G is connected}`:
  `connected_and_inv_adjSpectralRadius_le_of_isSpexExtremal_intersectingEvenCycle`,
  `connected_and_inv_adjSpectralRadius_le_of_isSpexExtremal_card_lt`.

## Formalization Notes

Source statement notes for Section 3 are documented in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2303_15635

open Finset SimpleGraph
open scoped Matrix

section WeightSetBounds

private lemma exists_rpow_ge {M δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, 1 ≤ N ∧ M ≤ (N : ℝ) ^ δ := by
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  have hk_mul : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * δ := by
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h1 : 1 ≤ δ * ((k : ℝ) + 1) := (div_lt_iff₀ hk_pos).mp hk |>.le
    push_cast; linarith
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt M (by norm_num : (1 : ℝ) < 2)
  refine ⟨2 ^ (m * (k + 1)), Nat.one_le_pow _ _ (by decide), ?_⟩
  have hcast : ((2 ^ (m * (k + 1)) : ℕ) : ℝ) = (2 : ℝ) ^ (m * (k + 1)) := by push_cast; rfl
  rw [hcast, ← Real.rpow_natCast (2 : ℝ) (m * (k + 1)), ← Real.rpow_mul (by norm_num)]
  have hexp : (m : ℝ) ≤ ((m * (k + 1) : ℕ) : ℝ) * δ := by
    rw [Nat.cast_mul, mul_assoc]
    exact le_mul_of_one_le_right (Nat.cast_nonneg m) hk_mul
  calc M ≤ (2 : ℝ) ^ m := hm.le
    _ = (2 : ℝ) ^ (m : ℝ) := (Real.rpow_natCast 2 m).symm
    _ ≤ (2 : ℝ) ^ (((m * (k + 1) : ℕ) : ℝ) * δ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp

private lemma exists_disjoint_bipartite_paths_of_large_edge_sum {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {U₁ U₂ : Finset V}
    (hdisj : Disjoint U₁ U₂) {t : ℕ} {k : Fin t → ℕ}
    (hκ : 2 ≤ kappaVal k)
    (hk_le : ∀ i, k i - 1 ≤ kappaVal k - 1)
    (hlarge : ∀ W : Finset V, #W ≤ 2 * kappaVal k + t →
      (2 * kappaVal k - 1) * (#(U₁ \ W) + #(U₂ \ W)) <
        2 * (G.between ((U₁ \ W : Finset V) : Set V)
          ((U₂ \ W : Finset V) : Set V)).edgeFinset.card) :
    ∀ j (hj : j ≤ t), ∃ (a b : Fin j → V) (p : ∀ i, G.Walk (a i) (b i)),
      (∀ i, (p i).IsPath) ∧ (∀ i, (p i).length = 2 * (k ⟨i.1, by omega⟩ - 1)) ∧
      (∀ i, a i ∈ U₁) ∧ (∀ i, b i ∈ U₁) ∧
      (∀ i, ∀ w ∈ (p i).support, w ∈ U₁ ∪ U₂) ∧
      Pairwise fun i₁ i₂ ↦ List.Disjoint (p i₁).support (p i₂).support := by
  classical
  set κ := kappaVal k
  intro j hj
  induction j with
  | zero =>
    exact ⟨Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
      fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
      fun i ↦ Fin.elim0 i, fun i₁ ↦ Fin.elim0 i₁⟩
  | succ j ih =>
    obtain ⟨a₀, b₀, p₀, hp₀_path, hp₀_len, ha₀, hb₀, hsupp₀, hp₀_disj⟩ := ih (by omega)
    let W : Finset V := (Finset.univ : Finset (Fin j)).biUnion fun i ↦ (p₀ i).support.toFinset
    have hW_card : #W ≤ 2 * κ + t := by
      have h1 : #W ≤ ∑ i : Fin j, ((p₀ i).support.toFinset).card := Finset.card_biUnion_le
      have h2 : ∑ i : Fin j, ((p₀ i).support.toFinset).card ≤
          ∑ i : Fin j, (2 * (k ⟨i.1, by omega⟩ - 1) + 1) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        calc ((p₀ i).support.toFinset).card
            ≤ (p₀ i).support.length := List.toFinset_card_le _
          _ = (p₀ i).length + 1 := (p₀ i).length_support
          _ = 2 * (k ⟨i.1, by omega⟩ - 1) + 1 := by rw [hp₀_len i]
      have h3 : ∑ i : Fin j, (2 * (k ⟨i.1, by omega⟩ - 1) + 1) ≤
          ∑ i : Fin t, (2 * (k i - 1) + 1) := by
        let g : Fin j ↪ Fin t := ⟨fun i ↦ ⟨i.1, by omega⟩, fun i₁ i₂ h ↦
          Fin.ext (by simp only [Fin.ext_iff] at h; exact h)⟩
        have hsum_map := Finset.sum_map (Finset.univ : Finset (Fin j)) g
          (fun i : Fin t ↦ 2 * (k i - 1) + 1)
        have hle_univ : ∑ i ∈ (Finset.univ : Finset (Fin j)).map g, (2 * (k i - 1) + 1) ≤
            ∑ i : Fin t, (2 * (k i - 1) + 1) :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        exact hsum_map.symm.le.trans hle_univ
      have h4 : ∑ i : Fin t, (2 * (k i - 1) + 1) = 2 * κ + t := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← kappaVal_def, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      exact h1.trans (h2.trans (h3.trans h4.le))
    let U₁' := U₁ \ W
    let U₂' := U₂ \ W
    let S := U₁' ∪ U₂'
    let G_rem := (G.between (U₁' : Set V) (U₂' : Set V)).induce (S : Set V)
    have hdisj' : Disjoint U₁' U₂' := Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset hdisj
    have hcard_S : Fintype.card (S : Set V) = #U₁' + #U₂' := by
      rw [← Finset.card_union_of_disjoint hdisj']
      exact Fintype.card_coe S
    have hedge_eq : G_rem.edgeFinset.card =
        (G.between (U₁' : Set V) (U₂' : Set V)).edgeFinset.card := by
      refine Finset.card_bij (fun e _ ↦ e.map Subtype.val)
        (fun e he ↦ ?_) (fun _ _ _ _ h ↦ Sym2.map.injective Subtype.val_injective h)
        (fun e he ↦ ?_)
      · rcases e with ⟨x, y⟩
        simp only [mem_edgeFinset, mem_edgeSet, G_rem, comap_adj,
          Function.Embedding.coe_subtype] at he
        simpa [Sym2.map_mk, mem_edgeFinset] using he
      · rcases e with ⟨x, y⟩
        rw [mem_edgeFinset, mem_edgeSet] at he
        have hxS : x ∈ S := by
          rcases he.2 with ⟨hx, _⟩ | ⟨hx, _⟩
          · exact Finset.mem_union_left U₂' hx
          · exact Finset.mem_union_right U₁' hx
        have hyS : y ∈ S := by
          rcases he.2 with ⟨_, hy⟩ | ⟨_, hy⟩
          · exact Finset.mem_union_right U₁' hy
          · exact Finset.mem_union_left U₂' hy
        exact ⟨s(⟨x, hxS⟩, ⟨y, hyS⟩), mem_edgeFinset.mpr he, rfl⟩
    have hnot_free : ¬ (pathGraph (2 * κ + 1)).Free G_rem := by
      intro hfree
      have hle := two_mul_card_edgeFinset_le_of_free_pathGraph (by omega : 2 ≤ 2 * κ + 1) hfree
      rw [hcard_S, hedge_eq] at hle
      have hlt := hlarge W hW_card
      dsimp only [κ, U₁', U₂'] at hle hlt
      rw [show 2 * kappaVal k + 1 - 2 = 2 * kappaVal k - 1 by omega] at hle
      omega
    rw [Free, not_not] at hnot_free
    obtain ⟨u, v, P, hP_path, hP_len⟩ := (pathGraph_isContained_iff (by omega : 1 ≤ 2 * κ + 1)).mp
      hnot_free
    have hparity : ∀ {m : ℕ}, m ≤ P.length →
        ((P.getVert m).1 ∈ U₁' ↔ ((P.getVert 0).1 ∈ U₁' ↔ m % 2 = 0)) := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih_m =>
        have hadj : (G.between (U₁' : Set V) (U₂' : Set V)).Adj
            (P.getVert m).1 (P.getVert (m + 1)).1 := P.adj_getVert_succ hm
        have hstep : ((P.getVert (m + 1)).1 ∈ U₁') ↔ ¬ ((P.getVert m).1 ∈ U₁') := by
          rcases hadj.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hm1 : (P.getVert m).1 ∈ U₁' := h1
            have hm2 : (P.getVert (m + 1)).1 ∈ U₂' := h2
            exact ⟨fun h ↦ False.elim (Finset.disjoint_left.mp hdisj' h hm2),
              fun hn ↦ False.elim (hn hm1)⟩
          · have hm1 : (P.getVert m).1 ∈ U₂' := h1
            have hm2 : (P.getVert (m + 1)).1 ∈ U₁' := h2
            exact ⟨fun _ ↦ Finset.disjoint_right.mp hdisj' hm1, fun _ ↦ hm2⟩
        have ih' := ih_m (by omega)
        have hm2 : (m + 1) % 2 = 0 ↔ ¬ m % 2 = 0 := by omega
        by_cases h0 : (P.getVert 0).1 ∈ U₁' <;> by_cases hm_ev : m % 2 = 0 <;>
          simp [hstep, ih', hm2, hm_ev]
    let len_j := 2 * (k ⟨j, hj⟩ - 1)
    have hlen_le : len_j ≤ 2 * κ - 2 := by
      have := hk_le ⟨j, hj⟩
      omega
    let f : G_rem →g G :=
      ⟨Subtype.val, fun {x y} hab ↦ between_le hab⟩
    have hf_inj : Function.Injective f := Subtype.val_injective
    obtain ⟨aq, bq, q, hq_path, hq_len, haq, hbq, hq_supp⟩ :
        ∃ (aq bq : V) (q : G.Walk aq bq), q.IsPath ∧ q.length = len_j ∧
          aq ∈ U₁' ∧ bq ∈ U₁' ∧ ∀ w ∈ q.support, w ∈ S := by
      by_cases hu1 : u.1 ∈ U₁'
      · let q₀ := P.take len_j
        refine ⟨u.1, (P.getVert len_j).1, q₀.map f, (hP_path.take len_j).map hf_inj,
          ?_, hu1, ?_, ?_⟩
        · rw [Walk.length_map, Walk.take_length, hP_len]
          omega
        · have h0 : (P.getVert 0).1 ∈ U₁' := by simpa using hu1
          have hpar := hparity (by omega : len_j ≤ P.length)
          exact hpar.mpr ⟨fun _ ↦ by simp [len_j], fun _ ↦ h0⟩
        · intro w hw
          rw [Walk.support_map, List.mem_map] at hw
          obtain ⟨y, _, rfl⟩ := hw
          exact y.2
      · let q₀ := (P.drop 1).take len_j
        have hlen1 : 1 + len_j ≤ P.length := by omega
        refine ⟨(P.getVert 1).1, ((P.drop 1).getVert len_j).1, q₀.map f,
          ((hP_path.drop 1).take len_j).map hf_inj, ?_, ?_, ?_, ?_⟩
        · rw [Walk.length_map, Walk.take_length, Walk.drop_length, hP_len]
          omega
        · have h0 : (P.getVert 0).1 ∉ U₁' := by simpa using hu1
          have hpar := hparity (by omega : 1 ≤ P.length)
          exact hpar.mpr ⟨fun h ↦ absurd h h0, fun h ↦ by simp at h⟩
        · have h0 : (P.getVert 0).1 ∉ U₁' := by simpa using hu1
          have hpar := hparity hlen1
          rw [Walk.drop_getVert]
          exact hpar.mpr ⟨fun h ↦ absurd h h0, fun h ↦ by simp [len_j] at h⟩
        · intro w hw
          rw [Walk.support_map, List.mem_map] at hw
          obtain ⟨y, _, rfl⟩ := hw
          exact y.2
    let a : Fin (j + 1) → V := fun i ↦ if hi : i.1 < j then a₀ ⟨i.1, hi⟩ else aq
    let b : Fin (j + 1) → V := fun i ↦ if hi : i.1 < j then b₀ ⟨i.1, hi⟩ else bq
    let p : ∀ i : Fin (j + 1), G.Walk (a i) (b i) := fun i ↦
      if hi : i.1 < j then
        (p₀ ⟨i.1, hi⟩).copy (by simp only [a, hi, ↓reduceDIte]) (by simp only [b, hi, ↓reduceDIte])
      else
        q.copy (by simp only [a, hi, ↓reduceDIte]) (by simp only [b, hi, ↓reduceDIte])
    refine ⟨a, b, p, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i w hw ↦ ?_,
      fun i₁ i₂ hne w hw₁ hw₂ ↦ ?_⟩
    · by_cases hi : i.1 < j
      · simpa only [p, hi, ↓reduceDIte, Walk.isPath_copy] using hp₀_path ⟨i.1, hi⟩
      · simpa only [p, hi, ↓reduceDIte, Walk.isPath_copy] using hq_path
    · by_cases hi : i.1 < j
      · simp only [p, hi, ↓reduceDIte, Walk.length_copy]; exact hp₀_len ⟨i.1, hi⟩
      · have hij : i.1 = j := by omega
        dsimp only [p]
        split_ifs
        rw [Walk.length_copy, hq_len]; simp [len_j, hij]
    · dsimp only [a]; split_ifs with hi
      · exact ha₀ ⟨i.1, hi⟩
      · exact (Finset.mem_sdiff.mp haq).1
    · dsimp only [b]; split_ifs with hi
      · exact hb₀ ⟨i.1, hi⟩
      · exact (Finset.mem_sdiff.mp hbq).1
    · by_cases hi : i.1 < j
      · simp only [p, hi, ↓reduceDIte, Walk.support_copy] at hw
        exact hsupp₀ ⟨i.1, hi⟩ w hw
      · simp only [p, hi, ↓reduceDIte, Walk.support_copy] at hw
        have hwS := hq_supp w hw
        rcases Finset.mem_union.mp hwS with h1 | h2
        · exact Finset.mem_union_left U₂ (Finset.mem_sdiff.mp h1).1
        · exact Finset.mem_union_right U₁ (Finset.mem_sdiff.mp h2).1
    · by_cases h1 : i₁.1 < j <;> by_cases h2 : i₂.1 < j
      · simp only [p, h1, h2, ↓reduceDIte, Walk.support_copy] at hw₁ hw₂
        exact hp₀_disj (fun heq ↦ hne (Fin.ext (by
          have := congrArg Fin.val heq; simpa using this))) hw₁ hw₂
      · simp only [p, h1, h2, ↓reduceDIte, Walk.support_copy] at hw₁ hw₂
        have hw₁W : w ∈ W := Finset.mem_biUnion.mpr ⟨⟨i₁.1, h1⟩, Finset.mem_univ _,
          List.mem_toFinset.mpr hw₁⟩
        have hw₂S := hq_supp w hw₂
        rcases Finset.mem_union.mp hw₂S with hU1 | hU2
        · exact (Finset.mem_sdiff.mp hU1).2 hw₁W
        · exact (Finset.mem_sdiff.mp hU2).2 hw₁W
      · simp only [p, h1, h2, ↓reduceDIte, Walk.support_copy] at hw₁ hw₂
        have hw₂W : w ∈ W := Finset.mem_biUnion.mpr ⟨⟨i₂.1, h2⟩, Finset.mem_univ _,
          List.mem_toFinset.mpr hw₂⟩
        have hw₁S := hq_supp w hw₁
        rcases Finset.mem_union.mp hw₁S with hU1 | hU2
        · exact (Finset.mem_sdiff.mp hU1).2 hw₂W
        · exact (Finset.mem_sdiff.mp hU2).2 hw₂W
      · exact hne (Fin.ext (by omega))

private lemma lm_case_c4_free {t : ℕ} (ht : 1 ≤ t) {k : Fin t → ℕ} (hk : ∀ i, 2 ≤ k i)
    {W_H : Type*} {H : SimpleGraph W_H} (hsub : H ⊑ intersectingEvenCycle k)
    (hc4 : (cycleGraph 4).Free H) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {α : ℝ}, 0 < α → ∃ N₀ : ℕ,
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        N₀ ≤ Fintype.card V → H.Free G →
        Real.sqrt ((kappaVal k : ℝ) * (Fintype.card V : ℝ)) ≤ G.adjSpectralRadius →
        ∀ {x : V → ℝ}, (∀ v, 0 ≤ x v ∧ x v ≤ 1) →
          G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x →
          (#(largeWeightSet x α) : ℝ) ≤ (Fintype.card V : ℝ) ^ (1 - δ) / α ∧
          (#(midWeightSet x α) : ℝ) ≤ 4 * (Fintype.card V : ℝ) ^ (1 - δ) / α := by
  classical
  obtain ⟨C, hC, δ_CL, hδ_CL, hbound⟩ :=
    exists_const_delta_extremalNumber_le_of_isContained_iec_free_c4 hk hsub hc4
  refine ⟨δ_CL / 2, by linarith, fun {α} hα ↦ ?_⟩
  have hκ : 1 ≤ kappaVal k := le_trans ht (le_kappaVal_of_two_le hk)
  have hκ_pos : (0 : ℝ) < Real.sqrt (kappaVal k : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < kappaVal k))
  obtain ⟨N₁, _, hN₁_ge⟩ := exists_rpow_ge (M := 2 * C / Real.sqrt (kappaVal k : ℝ))
    (by linarith : 0 < δ_CL / 2)
  refine ⟨max 1 N₁, fun {V} _ G _ hn hfree hlam {x} hx_prop hx_eig ↦ ?_⟩
  set n := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hN1_le_n : (N₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans (le_max_right 1 N₁) hn)
  have hrpow_ge : 2 * C / Real.sqrt (kappaVal k : ℝ) ≤ (n : ℝ) ^ (δ_CL / 2) :=
    hN₁_ge.trans (Real.rpow_le_rpow (Nat.cast_nonneg N₁) hN1_le_n (by linarith))
  have h2C_le : 2 * C * (n : ℝ) ^ (-(δ_CL / 2)) ≤ Real.sqrt (kappaVal k : ℝ) := by
    rw [Real.rpow_neg hn_pos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos hn_pos _)]
    calc 2 * C = Real.sqrt (kappaVal k : ℝ) * (2 * C / Real.sqrt (kappaVal k : ℝ)) := by
          field_simp [hκ_pos.ne']
      _ ≤ Real.sqrt (kappaVal k : ℝ) * (n : ℝ) ^ (δ_CL / 2) :=
          mul_le_mul_of_nonneg_left hrpow_ge hκ_pos.le
  have hex : (G.edgeFinset.card : ℝ) ≤ C * (n : ℝ) ^ ((3 : ℝ) / 2 - δ_CL) := by
    have h1 : G.edgeFinset.card ≤ extremalNumber n H := by
      have he : G ≃g G.map (Fintype.equivFin V).toEmbedding :=
        Iso.map (Fintype.equivFin V) G
      have he_free : H.Free (G.map (Fintype.equivFin V).toEmbedding) := fun ⟨c⟩ ↦
        hfree ⟨⟨he.symm ∘ c, fun hab ↦ he.symm.map_rel_iff.mpr (c.toHom.map_adj hab)⟩,
          he.symm.injective.comp c.injective⟩
      rw [he.card_edgeFinset_eq]
      simpa only [Fintype.card_fin] using card_edgeFinset_le_extremalNumber he_free
    exact (Nat.cast_le.mpr h1).trans (hbound n)
  have h2e : 2 * (G.edgeFinset.card : ℝ) ≤
      Real.sqrt (kappaVal k : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2 - δ_CL / 2) := by
    have hexp : (n : ℝ) ^ ((3 : ℝ) / 2 - δ_CL) =
        (n : ℝ) ^ (-(δ_CL / 2)) * (n : ℝ) ^ ((3 : ℝ) / 2 - δ_CL / 2) := by
      rw [← Real.rpow_add hn_pos]; ring_nf
    calc 2 * (G.edgeFinset.card : ℝ) ≤ 2 * (C * (n : ℝ) ^ ((3 : ℝ) / 2 - δ_CL)) := by linarith
      _ = (2 * C * (n : ℝ) ^ (-(δ_CL / 2))) * (n : ℝ) ^ ((3 : ℝ) / 2 - δ_CL / 2) := by
          rw [hexp]; ring
      _ ≤ Real.sqrt (kappaVal k : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2 - δ_CL / 2) :=
          mul_le_mul_of_nonneg_right h2C_le (Real.rpow_nonneg hn_pos.le _)
  have h_gamma : ∀ {γ : ℝ}, 0 < γ →
      (#(aboveWeightSet Finset.univ x γ) : ℝ) ≤ (n : ℝ) ^ (1 - δ_CL / 2) / γ := fun {γ} hγ ↦ by
    let S := aboveWeightSet Finset.univ x γ
    have hsum_deg : ∑ v ∈ S, (G.degree v : ℝ) ≤ 2 * (G.edgeFinset.card : ℝ) := by
      have hsub := Finset.sum_le_sum_of_subset (Finset.subset_univ S : S ⊆ Finset.univ)
        (f := fun v : V ↦ G.degree v)
      rw [G.sum_degrees_eq_twice_card_edges] at hsub
      exact_mod_cast hsub
    have hterm : ∀ v ∈ S, Real.sqrt ((kappaVal k : ℝ) * (n : ℝ)) * γ ≤ (G.degree v : ℝ) :=
      fun v hv ↦ by
        have hv_ge : γ ≤ x v := by
          simp only [S, mem_aboveWeightSet, Finset.mem_univ, true_and] at hv
          exact hv
        have hlam_pos : 0 < G.adjSpectralRadius :=
          lt_of_lt_of_le (Real.sqrt_pos.mpr (by positivity)) hlam
        have h1 : Real.sqrt ((kappaVal k : ℝ) * (n : ℝ)) * γ ≤ G.adjSpectralRadius * x v :=
          mul_le_mul hlam hv_ge hγ.le hlam_pos.le
        have h2 := adjSpectralRadius_mul_apply_le_degree (fun w ↦ (hx_prop w).2) hx_eig v
        linarith
    have hmul_le : (#S : ℝ) * (Real.sqrt ((kappaVal k : ℝ) * (n : ℝ)) * γ) ≤
        Real.sqrt (kappaVal k : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2 - δ_CL / 2) := by
      calc (#S : ℝ) * (Real.sqrt ((kappaVal k : ℝ) * (n : ℝ)) * γ)
          = ∑ _v ∈ S, (Real.sqrt ((kappaVal k : ℝ) * (n : ℝ)) * γ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ v ∈ S, (G.degree v : ℝ) := Finset.sum_le_sum hterm
        _ ≤ 2 * (G.edgeFinset.card : ℝ) := hsum_deg
        _ ≤ Real.sqrt (kappaVal k : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2 - δ_CL / 2) := h2e
    have hsqrt_split : Real.sqrt ((kappaVal k : ℝ) * (n : ℝ)) =
        Real.sqrt (kappaVal k : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_eq_rpow (n : ℝ)]
    have hrpow_split : (n : ℝ) ^ ((3 : ℝ) / 2 - δ_CL / 2) =
        (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ (1 - δ_CL / 2) := by
      rw [← Real.rpow_add hn_pos]; ring_nf
    rw [hsqrt_split] at hmul_le
    rw [hrpow_split] at hmul_le
    rw [le_div_iff₀ hγ]
    have hmul_le' : (#S : ℝ) * γ * (Real.sqrt (kappaVal k : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2)) ≤
        (n : ℝ) ^ (1 - δ_CL / 2) * (Real.sqrt (kappaVal k : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2)) := by
      linarith
    exact le_of_mul_le_mul_right hmul_le' (mul_pos hκ_pos (Real.rpow_pos_of_pos hn_pos _))
  have hL_eq : largeWeightSet x α = aboveWeightSet Finset.univ x α := by
    ext v; simp
  have hM_eq : midWeightSet x α = aboveWeightSet Finset.univ x (α / 4) := by
    ext v; simp
  refine ⟨?_, ?_⟩
  · rw [hL_eq]; exact h_gamma hα
  · rw [hM_eq]
    calc (#(aboveWeightSet Finset.univ x (α / 4)) : ℝ)
        ≤ (n : ℝ) ^ (1 - δ_CL / 2) / (α / 4) := h_gamma (by linarith)
      _ = 4 * (n : ℝ) ^ (1 - δ_CL / 2) / α := by ring

private lemma lm_case_c4_t1 {W_H : Type*} {H : SimpleGraph W_H}
    (hH_le_c4 : H ⊑ cycleGraph 4) {α : ℝ} (hα : 0 < α) :
    ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N₀ ≤ Fintype.card V → H.Free G →
      (fnkGraph (Fintype.card V) 1).adjSpectralRadius ≤ G.adjSpectralRadius →
      ∀ {x : V → ℝ}, (∀ v, 0 ≤ x v ∧ x v ≤ 1) →
        G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x →
        (#(largeWeightSet x α) : ℝ) ≤ (Fintype.card V : ℝ) ^ (1 - (1 / 4 : ℝ)) / α ∧
        (#(midWeightSet x α) : ℝ) ≤ 4 * (Fintype.card V : ℝ) ^ (1 - (1 / 4 : ℝ)) / α := by
  classical
  obtain ⟨N_a, _, hNa_ge⟩ :=
    exists_rpow_ge (M := max α 1) (by norm_num : (0 : ℝ) < 3 / 4)
  let N₀ := max 10000 (max N_a (Nat.ceil ((8 / α) ^ 2) + 1))
  refine ⟨N₀, fun {V} _ G _ hn hfree hfnk_ge {x} hx_prop hx_eig ↦ ?_⟩
  set n := Fintype.card V
  have hc4_free_G : (cycleGraph 4).Free G := fun hc ↦ hfree (hH_le_c4.trans hc)
  have hn10k : 10000 ≤ n := le_trans (le_max_left _ _) hn
  obtain ⟨φ⟩ := nonempty_iso_fnkGraph_one_of_free_cycleGraph_four hn10k hc4_free_G hfnk_ge
  let z₀ : V := φ.symm (.inl 0)
  have hsqrt_lt : Real.sqrt (n : ℝ) < G.adjSpectralRadius :=
    (sqrt_lt_adjSpectralRadius_fnkGraph_one (by omega)).trans_le hfnk_ge
  have hdeg_le2 : ∀ v : V, v ≠ z₀ → G.degree v ≤ 2 := fun v hv ↦ by
    have hne_inl : φ v ≠ .inl 0 := fun heq ↦ hv (φ.symm_apply_eq.mpr heq.symm).symm
    rcases hφv : φ v with a | b
    · exact absurd (hφv.trans (congrArg Sum.inl (Subsingleton.elim a 0))) hne_inl
    · rw [← φ.degree_eq v, hφv, ← (fnkGraph n 1).card_neighborFinset_eq_degree]
      let partner : ℕ := if b.1 % 2 = 0 then min (b.1 + 1) (n - 1 - 1) else b.1 - 1
      have hpartner : partner < n - 1 := by
        dsimp [partner]; split_ifs
        · exact min_lt_of_right_lt (Nat.sub_lt b.pos one_pos)
        · omega
      have hsub : (fnkGraph n 1).neighborFinset (.inr b) ⊆
          ({.inl 0, .inr ⟨partner, hpartner⟩} : Finset (Fin 1 ⊕ Fin (n - 1))) := by
        intro w hw; rw [mem_neighborFinset] at hw
        rcases w with a' | b'
        · have ha0 : a' = 0 := Subsingleton.elim a' 0
          subst ha0; exact Finset.mem_insert_self _ _
        · rw [fnkGraph_adj_inr_inr] at hw
          refine Finset.mem_insert_of_mem (Finset.mem_singleton.mpr ?_)
          congr 1; apply Fin.ext
          dsimp [partner]; split_ifs <;> omega
      exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  have hM_sub : midWeightSet x α ⊆ {z₀} := fun v hv ↦ by
    rw [Finset.mem_singleton]
    by_contra hne
    have hx_ge : α / 4 ≤ x v := by simpa using hv
    have hlam_pos : 0 < G.adjSpectralRadius :=
      lt_of_le_of_lt (Real.sqrt_nonneg _) hsqrt_lt
    have hle_deg := adjSpectralRadius_mul_apply_le_degree (fun w ↦ (hx_prop w).2) hx_eig v
    have hdeg2 : (G.degree v : ℝ) ≤ 2 := by exact_mod_cast hdeg_le2 v hne
    have hlt_n : (8 / α) ^ 2 < (n : ℝ) := by
      have h1 : Nat.ceil ((8 / α) ^ 2) + 1 ≤ n :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
      have h2 : (8 / α) ^ 2 ≤ (Nat.ceil ((8 / α) ^ 2) : ℝ) := Nat.le_ceil _
      have h3 : (Nat.ceil ((8 / α) ^ 2) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
      linarith
    have h8_lt : 8 / α < Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 8 / α)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt_n
    have hprod : Real.sqrt (n : ℝ) * (α / 4) ≤ 2 := by
      have : Real.sqrt (n : ℝ) * (α / 4) ≤ G.adjSpectralRadius * x v :=
        mul_le_mul hsqrt_lt.le hx_ge (by positivity) hlam_pos.le
      linarith
    have : 2 < Real.sqrt (n : ℝ) * (α / 4) := by
      have hmul := mul_lt_mul_of_pos_right h8_lt (by linarith : 0 < α / 4)
      have hid : (8 / α) * (α / 4) = 2 := by field_simp [hα.ne']; ring
      linarith
    linarith
  have hM_le1 : (#(midWeightSet x α) : ℝ) ≤ 1 := by exact_mod_cast (Finset.card_le_card hM_sub)
  have hL_le_M : #(largeWeightSet x α) ≤ #(midWeightSet x α) := Finset.card_le_card fun v hv ↦ by
    simp only [mem_largeWeightSet] at hv
    simp only [mem_midWeightSet]; linarith
  have hL_le1 : (#(largeWeightSet x α) : ℝ) ≤ 1 := (Nat.cast_le.mpr hL_le_M).trans hM_le1
  have hn_rpow : max α 1 ≤ (n : ℝ) ^ (1 - (1 / 4 : ℝ)) := by
    have hna : (N_a : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn))
    rw [show (1 - (1 / 4 : ℝ)) = (3 / 4 : ℝ) by norm_num]
    exact hNa_ge.trans (Real.rpow_le_rpow (Nat.cast_nonneg N_a) hna (by norm_num))
  have h1_le_div : 1 ≤ (n : ℝ) ^ (1 - (1 / 4 : ℝ)) / α := by
    rw [one_le_div hα]
    exact (le_max_left α 1).trans hn_rpow
  have h4_le_div : 1 ≤ 4 * (n : ℝ) ^ (1 - (1 / 4 : ℝ)) / α := by
    rw [show 4 * (n : ℝ) ^ (1 - (1 / 4 : ℝ)) / α = 4 * ((n : ℝ) ^ (1 - (1 / 4 : ℝ)) / α) by ring]
    linarith
  exact ⟨hL_le1.trans h1_le_div, hM_le1.trans h4_le_div⟩

private lemma lm_case_c4_t2_hlarge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t) {k : Fin t → ℕ}
    (hk : ∀ i, 2 ≤ k i) (hiec_free : (intersectingEvenCycle k).Free G)
    (hlam : Real.sqrt ((kappaVal k : ℝ) * (Fintype.card V : ℝ)) ≤ G.adjSpectralRadius)
    (hlam_ub : G.adjSpectralRadius < Real.sqrt (5 * (kappaVal k : ℝ) * (Fintype.card V : ℝ)))
    {x : V → ℝ} (hx_prop : ∀ v, 0 ≤ x v ∧ x v ≤ 1)
    (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    {C α : ℝ} (hα : 0 < α)
    (h2e : 2 * (G.edgeFinset.card : ℝ) ≤ 2 * C * (Fintype.card V : ℝ) ^ ((3 : ℝ) / 2))
    (hκ2 : 2 ≤ kappaVal k)
    (hB0 : max 1 (4 * (2 * C + (4 * (kappaVal k : ℝ) + (t : ℝ)) * (4 * C + 1) +
        (2 * (kappaVal k : ℝ) + (t : ℝ)) * (2 * C + Real.sqrt (5 * (kappaVal k : ℝ)))) /
      α * 2 + 1) ≤ (Fintype.card V : ℝ) ^ ((1 : ℝ) / 4))
    (hM_gt : (Fintype.card V : ℝ) ^ ((3 : ℝ) / 4) < (#(midWeightSet x α) : ℝ)) :
    ∃ (v : V) (H_hi2 : Finset V),
      let N₁ := G.neighborFinset v
      let N₂ := distLayer G v 2
      let N₂_lo := N₂ \ H_hi2
      Disjoint N₁ N₂ ∧
      (∀ W : Finset V, #W ≤ 2 * kappaVal k + t →
        (2 * kappaVal k - 1) * (#(N₁ \ W) + #(N₂_lo \ W)) <
          2 * (G.between ((N₁ \ W : Finset V) : Set V)
            ((N₂_lo \ W : Finset V) : Set V)).edgeFinset.card) := by
  set n := Fintype.card V
  set κ := kappaVal k
  have hn1 : 1 ≤ n := by
    by_contra hlt
    have hn0 : n = 0 := by omega
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := le_trans (le_max_left _ _) hB0
    rw [hn0, Nat.cast_zero, Real.zero_rpow (by norm_num)] at h1
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hC : 0 < C := by
    have hlam_pos : 0 < G.adjSpectralRadius :=
      lt_of_lt_of_le (Real.sqrt_pos.mpr (by positivity)) hlam
    have he_pos : 0 < G.edgeFinset.card := by
      by_contra h0
      have he0 : G.edgeFinset = ∅ := Finset.card_eq_zero.mp (by omega)
      have hbot : G = ⊥ := by
        ext u v; simp only [bot_adj, iff_false]
        intro hadj
        have : s(u, v) ∈ G.edgeFinset := G.mem_edgeFinset.mpr hadj
        rw [he0] at this; exact Finset.notMem_empty _ this
      have hiso : G ≃g (⊥ : SimpleGraph V) :=
        { toEquiv := Equiv.refl _
          map_rel_iff' := @fun a b ↦ by
            change (⊥ : SimpleGraph V).Adj a b ↔ G.Adj a b; rw [← hbot] }
      rw [hiso.adjSpectralRadius_eq, adjSpectralRadius_bot] at hlam_pos
      exact lt_irrefl 0 hlam_pos
    have hpos_rhs : (0 : ℝ) < 2 * C * (n : ℝ) ^ ((3 : ℝ) / 2) :=
      lt_of_lt_of_le (by positivity) h2e
    by_contra! hle
    have : 2 * C * (n : ℝ) ^ ((3 : ℝ) / 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    linarith
  let C_err : ℝ := 2 * C + (4 * (κ : ℝ) + (t : ℝ)) * (4 * C + 1) +
    (2 * (κ : ℝ) + (t : ℝ)) * (2 * C + Real.sqrt (5 * (κ : ℝ)))
  have hCerr_pos : 0 < C_err := by positivity
  have hC2_pos : 0 < 2 * C := by positivity
  have hnr34 : 0 < (n : ℝ) ^ ((3 : ℝ) / 4) := Real.rpow_pos_of_pos hn_pos _
  have hn_split32 : (n : ℝ) ^ ((3 : ℝ) / 2) =
      (n : ℝ) ^ ((3 : ℝ) / 4) * (n : ℝ) ^ ((3 : ℝ) / 4) := by
    rw [← Real.rpow_add hn_pos]; norm_num
  have hn_split34 : (n : ℝ) = (n : ℝ) ^ ((3 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4) := by
    conv_lhs => rw [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn_pos]; norm_num
  have hsqrt_rpow : Real.sqrt (n : ℝ) = (n : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow n
  have hrpow_12_34 : (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (n : ℝ) ^ ((3 : ℝ) / 4) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
  let H_hi := (midWeightSet x α).filter fun w ↦ 2 * C * (n : ℝ) ^ ((3 : ℝ) / 4) ≤ G.degree w
  let H_lo := midWeightSet x α \ H_hi
  have hHhi_le : (#H_hi : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 4) := by
    have hsum_deg : (#H_hi : ℝ) * (2 * C * (n : ℝ) ^ ((3 : ℝ) / 4)) ≤
        2 * (G.edgeFinset.card : ℝ) := by
      calc (#H_hi : ℝ) * (2 * C * (n : ℝ) ^ ((3 : ℝ) / 4))
          = ∑ _w ∈ H_hi, (2 * C * (n : ℝ) ^ ((3 : ℝ) / 4)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ w ∈ H_hi, (G.degree w : ℝ) :=
            Finset.sum_le_sum fun w hw ↦ (Finset.mem_filter.mp hw).2
        _ ≤ ∑ w : V, (G.degree w : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun _ _ _ ↦ Nat.cast_nonneg _
        _ = 2 * (G.edgeFinset.card : ℝ) := by exact_mod_cast G.sum_degrees_eq_twice_card_edges
    have h2e' : 2 * (G.edgeFinset.card : ℝ) ≤
        (n : ℝ) ^ ((3 : ℝ) / 4) * (2 * C * (n : ℝ) ^ ((3 : ℝ) / 4)) := by
      calc 2 * (G.edgeFinset.card : ℝ) ≤ 2 * C * (n : ℝ) ^ ((3 : ℝ) / 2) := h2e
        _ = (n : ℝ) ^ ((3 : ℝ) / 4) * (2 * C * (n : ℝ) ^ ((3 : ℝ) / 4)) := by
            rw [hn_split32]; ring
    exact le_of_mul_le_mul_right (hsum_deg.trans h2e') (mul_pos hC2_pos hnr34)
  have hHlo_ne : H_lo.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub_hi : midWeightSet x α ⊆ H_hi := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle : (#(midWeightSet x α) : ℝ) ≤ (#H_hi : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub_hi)
    linarith
  obtain ⟨v, hv_lo, hv_max⟩ := Finset.exists_max_image H_lo x hHlo_ne
  set γ : ℝ := x v
  have hvM : v ∈ midWeightSet x α := (Finset.mem_sdiff.mp hv_lo).1
  have hγ_ge : α / 4 ≤ γ := by simpa using hvM
  have hγ_le : γ ≤ 1 := (hx_prop v).2
  have hv_deg : (G.degree v : ℝ) < 2 * C * (n : ℝ) ^ ((3 : ℝ) / 4) := by
    by_contra! hle
    exact (Finset.mem_sdiff.mp hv_lo).2 (Finset.mem_filter.mpr ⟨hvM, hle⟩)
  set N₁ := G.neighborFinset v
  set N₂ := distLayer G v 2
  have hdisj : Disjoint N₁ N₂ := by
    dsimp only [N₁, N₂]
    rw [← distLayer_one_eq_neighborFinset]
    exact pairwise_disjoint_distLayer G v (by decide : 1 ≠ 2)
  let H_hi2 := H_hi ∩ N₂
  let N₂_lo := N₂ \ H_hi2
  have hN2_lo_le : ∀ w ∈ N₂_lo, x w ≤ γ := fun w hw ↦ by
    have hwN₂ : w ∈ N₂ := (Finset.mem_sdiff.mp hw).1
    have hw_not_hi2 : w ∉ H_hi2 := (Finset.mem_sdiff.mp hw).2
    have hw_not_hi : w ∉ H_hi := fun h ↦ hw_not_hi2 (Finset.mem_inter.mpr ⟨h, hwN₂⟩)
    by_cases hwM : w ∈ midWeightSet x α
    · exact hv_max w (Finset.mem_sdiff.mpr ⟨hwM, hw_not_hi⟩)
    · simp only [mem_midWeightSet, not_le] at hwM
      linarith
  refine ⟨v, H_hi2, hdisj, fun W hW ↦ ?_⟩
  have hlam_sq : (κ : ℝ) * (n : ℝ) * γ ≤ G.adjSpectralRadius ^ 2 * γ := by
    have hsq : (κ : ℝ) * (n : ℝ) ≤ G.adjSpectralRadius ^ 2 := by
      rw [← Real.sq_sqrt (by positivity : 0 ≤ (κ : ℝ) * (n : ℝ))]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hlam 2
    exact mul_le_mul_of_nonneg_right hsq (by linarith)
  have hrow : ∀ u : V, G.adjSpectralRadius * x u = ∑ w ∈ G.neighborFinset u, x w :=
    fun u ↦ adjSpectralRadius_mul_apply_eq_sum_neighborFinset hx_eig u
  have hlam2_eq : G.adjSpectralRadius ^ 2 * γ =
      ∑ u ∈ N₁, ∑ w ∈ G.neighborFinset u, x w := by
    rw [sq, mul_assoc, hrow v, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ ↦ hrow u
  have hsplit_u : ∀ u ∈ N₁, ∑ w ∈ G.neighborFinset u, x w =
      γ + ∑ w ∈ N₁ ∩ G.neighborFinset u, x w +
        ∑ w ∈ H_hi2 ∩ G.neighborFinset u, x w +
        ∑ w ∈ N₂_lo ∩ G.neighborFinset u, x w := fun u hu ↦ by
    have hvu : G.Adj v u := (G.mem_neighborFinset v u).mp hu
    have hdisj_hi_lo : Disjoint H_hi2 N₂_lo := disjoint_sdiff_self_right
    have hdisj_2 : Disjoint (H_hi2 ∩ G.neighborFinset u) (N₂_lo ∩ G.neighborFinset u) :=
      Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hdisj_hi_lo
    have hsplit : G.neighborFinset u =
        insert v ((N₁ ∩ G.neighborFinset u) ∪
          ((H_hi2 ∩ G.neighborFinset u) ∪ (N₂_lo ∩ G.neighborFinset u))) := by
      ext w
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_inter,
        G.mem_neighborFinset, N₁, N₂, N₂_lo, Finset.mem_sdiff, mem_distLayer]
      constructor
      · intro huw
        by_cases hwv : w = v
        · exact Or.inl hwv
        · by_cases hvw : G.Adj v w
          · exact Or.inr (Or.inl ⟨hvw, huw⟩)
          · refine Or.inr (Or.inr ?_)
            have hed2 : G.edist v w = 2 := by
              have hle : G.edist v w ≤ 2 := by
                have := (Walk.cons hvu (Walk.cons huw .nil)).edist_le; simpa using this
              have h0 : G.edist v w ≠ 0 := by rwa [ne_eq, edist_eq_zero_iff, eq_comm]
              have h1 : G.edist v w ≠ 1 := by rwa [ne_eq, edist_eq_one_iff_adj]
              cases hed : G.edist v w with
              | top => rw [hed] at hle; simp at hle
              | coe d =>
                have hd : d ≤ 2 := by simpa [hed] using hle
                have hd0 : d ≠ 0 := fun h ↦ h0 (by simp [hed, h])
                have hd1 : d ≠ 1 := fun h ↦ h1 (by simp [hed, h])
                exact congrArg Nat.cast (by omega : d = 2)
            by_cases hwH : w ∈ H_hi2
            · exact Or.inl ⟨hwH, huw⟩
            · exact Or.inr ⟨⟨hed2, hwH⟩, huw⟩
      · rintro (rfl | ⟨_, huw⟩ | ⟨_, huw⟩ | ⟨_, huw⟩) <;>
          [exact hvu.symm; exact huw; exact huw; exact huw]
    have hv_not : v ∉ (N₁ ∩ G.neighborFinset u) ∪
        ((H_hi2 ∩ G.neighborFinset u) ∪ (N₂_lo ∩ G.neighborFinset u)) := by
      have hvN₁ : v ∉ N₁ := by simp [N₁]
      have hvN₂ : v ∉ N₂ := by simp [N₂]
      have hvH : v ∉ H_hi2 := fun h ↦ hvN₂ (Finset.mem_inter.mp h).2
      have hvL : v ∉ N₂_lo := fun h ↦ hvN₂ (Finset.mem_sdiff.mp h).1
      simp [hvN₁, hvH, hvL]
    have hdisj_all : Disjoint (N₁ ∩ G.neighborFinset u)
        ((H_hi2 ∩ G.neighborFinset u) ∪ (N₂_lo ∩ G.neighborFinset u)) := by
      rw [Finset.disjoint_union_right]
      refine ⟨Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left ?_,
        Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left ?_⟩
      · exact Disjoint.mono_right Finset.inter_subset_right hdisj
      · exact Disjoint.mono_right Finset.sdiff_subset hdisj
    conv_lhs => rw [hsplit]
    rw [Finset.sum_insert hv_not, Finset.sum_union hdisj_all, Finset.sum_union hdisj_2]
    ring
  rw [Finset.sum_congr rfl hsplit_u, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_const, G.card_neighborFinset_eq_degree v,
    nsmul_eq_mul] at hlam2_eq
  have hterm1 : (G.degree v : ℝ) * γ ≤ 2 * C * (n : ℝ) ^ ((3 : ℝ) / 4) := by
    calc (G.degree v : ℝ) * γ ≤ (G.degree v : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hγ_le (Nat.cast_nonneg _)
      _ = (G.degree v : ℝ) := mul_one _
      _ ≤ 2 * C * (n : ℝ) ^ ((3 : ℝ) / 4) := hv_deg.le
  have hterm2 : ∑ u ∈ N₁, ∑ w ∈ N₁ ∩ G.neighborFinset u, x w ≤
      ((4 * κ + t - 2 : ℕ) : ℝ) * (2 * C * (n : ℝ) ^ ((3 : ℝ) / 4)) := by
    have hle1 : ∑ u ∈ N₁, ∑ w ∈ N₁ ∩ G.neighborFinset u, x w ≤
        ∑ u ∈ N₁, (#(N₁ ∩ G.neighborFinset u) : ℝ) := by
      refine Finset.sum_le_sum fun u _ ↦ ?_
      calc ∑ w ∈ N₁ ∩ G.neighborFinset u, x w
          ≤ ∑ _w ∈ N₁ ∩ G.neighborFinset u, (1 : ℝ) :=
            Finset.sum_le_sum fun w _ ↦ (hx_prop w).2
        _ = (#(N₁ ∩ G.neighborFinset u) : ℝ) := by simp
    have hsum_ind : ∑ u ∈ N₁, #(N₁ ∩ G.neighborFinset u) =
        2 * (G.induce (N₁ : Set V)).edgeFinset.card := by
      rw [← (G.induce (N₁ : Set V)).sum_degrees_eq_twice_card_edges]
      calc ∑ u ∈ N₁, #(N₁ ∩ G.neighborFinset u)
          = ∑ u : N₁, #(N₁ ∩ G.neighborFinset u.1) :=
            (Finset.sum_coe_sort N₁ (fun u ↦ #(N₁ ∩ G.neighborFinset u))).symm
        _ = ∑ u : N₁, (G.induce (N₁ : Set V)).degree u :=
            Finset.sum_congr rfl fun u _ ↦ by
              rw [← card_neighborFinset_eq_degree]
              refine Finset.card_bij (fun y _ ↦ ⟨y, ?_⟩) (fun y hy ↦ ?_)
                (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun y hy ↦ ⟨y.1, ?_, Subtype.ext rfl⟩)
              · exact (Finset.mem_inter.mp ‹_›).1
              · rw [mem_neighborFinset]
                exact (G.mem_neighborFinset u.1 y).mp (Finset.mem_inter.mp hy).2
              · rw [mem_neighborFinset] at hy
                exact Finset.mem_inter.mpr ⟨y.2, (G.mem_neighborFinset u.1 y.1).mpr hy⟩
    have h2e_ind :=
      two_mul_card_edgeFinset_induce_neighborFinset_le_of_free_intersectingEvenCycle
        ht hk hiec_free v
    have hle2 : (∑ u ∈ N₁, (#(N₁ ∩ G.neighborFinset u) : ℝ)) ≤
        ((4 * κ + t - 2 : ℕ) : ℝ) * (G.degree v : ℝ) := by
      have hnat : ∑ u ∈ N₁, #(N₁ ∩ G.neighborFinset u) ≤
          (4 * κ + t - 2) * G.degree v := hsum_ind.symm ▸ h2e_ind
      exact_mod_cast hnat
    calc ∑ u ∈ N₁, ∑ w ∈ N₁ ∩ G.neighborFinset u, x w
        ≤ ((4 * κ + t - 2 : ℕ) : ℝ) * (G.degree v : ℝ) := hle1.trans hle2
      _ ≤ ((4 * κ + t - 2 : ℕ) : ℝ) * (2 * C * (n : ℝ) ^ ((3 : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_left hv_deg.le (Nat.cast_nonneg _)
  have hterm3 : ∑ u ∈ N₁, ∑ w ∈ H_hi2 ∩ G.neighborFinset u, x w ≤
      ((4 * κ + t - 2 : ℕ) : ℝ) * (2 * C * (n : ℝ) ^ ((3 : ℝ) / 4) +
        (n : ℝ) ^ ((3 : ℝ) / 4)) := by
    have hle1 : ∑ u ∈ N₁, ∑ w ∈ H_hi2 ∩ G.neighborFinset u, x w ≤
        ∑ u ∈ N₁, (#(H_hi2 ∩ G.neighborFinset u) : ℝ) := by
      refine Finset.sum_le_sum fun u _ ↦ ?_
      calc ∑ w ∈ H_hi2 ∩ G.neighborFinset u, x w
          ≤ ∑ _w ∈ H_hi2 ∩ G.neighborFinset u, (1 : ℝ) :=
            Finset.sum_le_sum fun w _ ↦ (hx_prop w).2
        _ = (#(H_hi2 ∩ G.neighborFinset u) : ℝ) := by simp
    have hdisj_hi : Disjoint N₁ H_hi2 :=
      Disjoint.mono_right Finset.inter_subset_right hdisj
    have hsum_bet : ∑ u ∈ N₁, #(H_hi2 ∩ G.neighborFinset u) =
        (G.between (N₁ : Set V) (H_hi2 : Set V)).edgeFinset.card := by
      have hbip : (G.between (N₁ : Set V) (H_hi2 : Set V)).IsBipartiteWith
          (N₁ : Set V) (H_hi2 : Set V) :=
        ⟨Finset.disjoint_coe.mpr hdisj_hi, fun a b hab ↦ hab.2⟩
      rw [← isBipartiteWith_sum_degrees_eq_card_edges hbip]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [← card_neighborFinset_eq_degree]
      congr 1; ext w
      simp only [Finset.mem_inter, mem_neighborFinset, between_adj, mem_coe]
      exact ⟨fun ⟨hw, huw⟩ ↦ ⟨huw, Or.inl ⟨hu, hw⟩⟩, fun ⟨huw, hside⟩ ↦ by
        rcases hside with ⟨_, hw⟩ | ⟨hu', _⟩
        · exact ⟨hw, huw⟩
        · exact absurd hu (Finset.disjoint_right.mp hdisj_hi hu')⟩
    have hv_not_hi : v ∉ H_hi2 := fun h ↦ (by simp [N₂] : v ∉ N₂) (Finset.mem_inter.mp h).2
    have hbet_le :=
      two_mul_card_edgeFinset_induce_add_between_le_of_free_intersectingEvenCycle
        ht hk hiec_free v (U' := N₁) (W' := H_hi2) Subset.rfl hv_not_hi hdisj_hi
    have h2bet_le : 2 * (G.between (N₁ : Set V) (H_hi2 : Set V)).edgeFinset.card ≤
        (4 * kappaVal k + t - 2) * (2 * G.degree v + #H_hi2) := by
      rw [G.card_neighborFinset_eq_degree v] at hbet_le
      omega
    have hbet_R : ((G.between (N₁ : Set V) (H_hi2 : Set V)).edgeFinset.card : ℝ) ≤
        ((4 * κ + t - 2 : ℕ) : ℝ) * ((G.degree v : ℝ) + (#H_hi2 : ℝ) / 2) := by
      have : (2 : ℝ) * ((G.between (N₁ : Set V) (H_hi2 : Set V)).edgeFinset.card : ℝ) ≤
          ((4 * κ + t - 2 : ℕ) : ℝ) * (2 * (G.degree v : ℝ) + (#H_hi2 : ℝ)) := by
        exact_mod_cast h2bet_le
      linarith
    have hHhi2_le : (#H_hi2 : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 4) :=
      (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)).trans hHhi_le
    have hsum_R : ∑ u ∈ N₁, (#(H_hi2 ∩ G.neighborFinset u) : ℝ) ≤
        ((4 * κ + t - 2 : ℕ) : ℝ) * (2 * C * (n : ℝ) ^ ((3 : ℝ) / 4) +
          (n : ℝ) ^ ((3 : ℝ) / 4)) := by
      rw [show ∑ u ∈ N₁, (#(H_hi2 ∩ G.neighborFinset u) : ℝ) =
          ((G.between (N₁ : Set V) (H_hi2 : Set V)).edgeFinset.card : ℝ) from by
            exact_mod_cast hsum_bet]
      calc ((G.between (N₁ : Set V) (H_hi2 : Set V)).edgeFinset.card : ℝ)
          ≤ ((4 * κ + t - 2 : ℕ) : ℝ) * ((G.degree v : ℝ) + (#H_hi2 : ℝ) / 2) := hbet_R
        _ ≤ ((4 * κ + t - 2 : ℕ) : ℝ) * (2 * C * (n : ℝ) ^ ((3 : ℝ) / 4) +
              (n : ℝ) ^ ((3 : ℝ) / 4)) := by
            gcongr; linarith [hnr34]
    exact hle1.trans hsum_R
  have hterm4 : ∑ u ∈ N₁, ∑ w ∈ N₂_lo ∩ G.neighborFinset u, x w ≤
      (2 * (κ : ℝ) + (t : ℝ)) * Real.sqrt (5 * (κ : ℝ) * (n : ℝ)) +
      (2 * (κ : ℝ) + (t : ℝ)) * (2 * C * (n : ℝ) ^ ((3 : ℝ) / 4)) +
      ((G.between ((N₁ \ W : Finset V) : Set V)
        ((N₂_lo \ W : Finset V) : Set V)).edgeFinset.card : ℝ) * γ := by
    have hsplit_N1 : ∑ u ∈ N₁, ∑ w ∈ N₂_lo ∩ G.neighborFinset u, x w =
        ∑ u ∈ N₁ ∩ W, ∑ w ∈ N₂_lo ∩ G.neighborFinset u, x w +
        ∑ u ∈ N₁ \ W, ∑ w ∈ N₂_lo ∩ G.neighborFinset u, x w := by
      have hdj : Disjoint (N₁ ∩ W) (N₁ \ W) := Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
        (Finset.mem_sdiff.mp hx₂).2 (Finset.mem_inter.mp hx₁).2
      have hpart : (N₁ ∩ W) ∪ (N₁ \ W) = N₁ := by
        ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        by_cases hx : x ∈ W <;> simp [hx]
      rw [← Finset.sum_union hdj, hpart]
    have h1_part : ∑ u ∈ N₁ ∩ W, ∑ w ∈ N₂_lo ∩ G.neighborFinset u, x w ≤
        (2 * (κ : ℝ) + (t : ℝ)) * Real.sqrt (5 * (κ : ℝ) * (n : ℝ)) := by
      have hle_each : ∀ u ∈ N₁ ∩ W, ∑ w ∈ N₂_lo ∩ G.neighborFinset u, x w ≤
          Real.sqrt (5 * (κ : ℝ) * (n : ℝ)) := fun u _ ↦ by
        have hsub_u : N₂_lo ∩ G.neighborFinset u ⊆ G.neighborFinset u :=
          Finset.inter_subset_right
        calc ∑ w ∈ N₂_lo ∩ G.neighborFinset u, x w
            ≤ ∑ w ∈ G.neighborFinset u, x w :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_u fun w _ _ ↦ (hx_prop w).1
          _ = G.adjSpectralRadius * x u := (hrow u).symm
          _ ≤ G.adjSpectralRadius * 1 :=
              mul_le_mul_of_nonneg_left (hx_prop u).2 G.adjSpectralRadius_nonneg
          _ ≤ Real.sqrt (5 * (κ : ℝ) * (n : ℝ)) := by rw [mul_one]; exact hlam_ub.le
      calc ∑ u ∈ N₁ ∩ W, ∑ w ∈ N₂_lo ∩ G.neighborFinset u, x w
          ≤ ∑ _u ∈ N₁ ∩ W, Real.sqrt (5 * (κ : ℝ) * (n : ℝ)) :=
            Finset.sum_le_sum hle_each
        _ = (#(N₁ ∩ W) : ℝ) * Real.sqrt (5 * (κ : ℝ) * (n : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * (κ : ℝ) + (t : ℝ)) * Real.sqrt (5 * (κ : ℝ) * (n : ℝ)) := by
            gcongr
            exact_mod_cast (Finset.card_le_card Finset.inter_subset_right).trans hW
    have h2_part : ∑ u ∈ N₁ \ W, ∑ w ∈ N₂_lo ∩ G.neighborFinset u, x w =
        ∑ u ∈ N₁ \ W, ∑ w ∈ (N₂_lo ∩ W) ∩ G.neighborFinset u, x w +
        ∑ u ∈ N₁ \ W, ∑ w ∈ (N₂_lo \ W) ∩ G.neighborFinset u, x w := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hpart : (N₂_lo ∩ W) ∩ G.neighborFinset u ∪ (N₂_lo \ W) ∩ G.neighborFinset u =
          N₂_lo ∩ G.neighborFinset u := by
        ext w; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      have hdj : Disjoint ((N₂_lo ∩ W) ∩ G.neighborFinset u)
          ((N₂_lo \ W) ∩ G.neighborFinset u) :=
        Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left
          (Finset.disjoint_left.mpr fun w hw1 hw2 ↦
            (Finset.mem_sdiff.mp hw2).2 (Finset.mem_inter.mp hw1).2)
      rw [← Finset.sum_union hdj, hpart]
    have h2a_part : ∑ u ∈ N₁ \ W, ∑ w ∈ (N₂_lo ∩ W) ∩ G.neighborFinset u, x w ≤
        (2 * (κ : ℝ) + (t : ℝ)) * (2 * C * (n : ℝ) ^ ((3 : ℝ) / 4)) := by
      calc ∑ u ∈ N₁ \ W, ∑ w ∈ (N₂_lo ∩ W) ∩ G.neighborFinset u, x w
          ≤ ∑ _u ∈ N₁ \ W, (#(N₂_lo ∩ W) : ℝ) := Finset.sum_le_sum fun u _ ↦ by
            calc ∑ w ∈ (N₂_lo ∩ W) ∩ G.neighborFinset u, x w
                ≤ ∑ _w ∈ (N₂_lo ∩ W) ∩ G.neighborFinset u, (1 : ℝ) :=
                  Finset.sum_le_sum fun w _ ↦ (hx_prop w).2
              _ = (#((N₂_lo ∩ W) ∩ G.neighborFinset u) : ℝ) := by
                  rw [Finset.sum_const, nsmul_eq_mul, mul_one]
              _ ≤ (#(N₂_lo ∩ W) : ℝ) :=
                  Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)
        _ = (#(N₁ \ W) : ℝ) * (#(N₂_lo ∩ W) : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * C * (n : ℝ) ^ ((3 : ℝ) / 4)) * (2 * (κ : ℝ) + (t : ℝ)) := by
            refine mul_le_mul ?_ ?_ (Nat.cast_nonneg _) (by positivity)
            · exact (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)).trans
                (G.card_neighborFinset_eq_degree v ▸ hv_deg.le)
            · exact_mod_cast (Finset.card_le_card Finset.inter_subset_right).trans hW
        _ = (2 * (κ : ℝ) + (t : ℝ)) * (2 * C * (n : ℝ) ^ ((3 : ℝ) / 4)) := by ring
    have h2b_part : ∑ u ∈ N₁ \ W, ∑ w ∈ (N₂_lo \ W) ∩ G.neighborFinset u, x w ≤
        ((G.between ((N₁ \ W : Finset V) : Set V)
          ((N₂_lo \ W : Finset V) : Set V)).edgeFinset.card : ℝ) * γ := by
      have hdisj_rem : Disjoint (N₁ \ W) (N₂_lo \ W) :=
        Disjoint.mono Finset.sdiff_subset (Finset.sdiff_subset.trans Finset.sdiff_subset) hdisj
      have hbip_rem : (G.between ((N₁ \ W : Finset V) : Set V)
          ((N₂_lo \ W : Finset V) : Set V)).IsBipartiteWith
          ((N₁ \ W : Finset V) : Set V) ((N₂_lo \ W : Finset V) : Set V) :=
        ⟨Finset.disjoint_coe.mpr hdisj_rem, fun a b hab ↦ hab.2⟩
      have hsum_bet : ∑ u ∈ N₁ \ W, #((N₂_lo \ W) ∩ G.neighborFinset u) =
          (G.between ((N₁ \ W : Finset V) : Set V)
            ((N₂_lo \ W : Finset V) : Set V)).edgeFinset.card := by
        rw [← isBipartiteWith_sum_degrees_eq_card_edges hbip_rem]
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        rw [← card_neighborFinset_eq_degree]
        congr 1; ext w
        simp only [Finset.mem_inter, mem_neighborFinset, between_adj, mem_coe]
        exact ⟨fun ⟨hw, huw⟩ ↦ ⟨huw, Or.inl ⟨hu, hw⟩⟩, fun ⟨huw, hside⟩ ↦ by
          rcases hside with ⟨_, hw⟩ | ⟨hu', _⟩
          · exact ⟨hw, huw⟩
          · exact absurd hu (Finset.disjoint_right.mp hdisj_rem hu')⟩
      calc ∑ u ∈ N₁ \ W, ∑ w ∈ (N₂_lo \ W) ∩ G.neighborFinset u, x w
          ≤ ∑ u ∈ N₁ \ W, ∑ _w ∈ (N₂_lo \ W) ∩ G.neighborFinset u, γ :=
            Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun w hw ↦
              hN2_lo_le w (Finset.mem_sdiff.mp (Finset.mem_inter.mp hw).1).1
        _ = (∑ u ∈ N₁ \ W, (#((N₂_lo \ W) ∩ G.neighborFinset u) : ℝ)) * γ := by
            simp_rw [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul]
        _ = ((G.between ((N₁ \ W : Finset V) : Set V)
              ((N₂_lo \ W : Finset V) : Set V)).edgeFinset.card : ℝ) * γ := by
            rw [show ∑ u ∈ N₁ \ W, (#((N₂_lo \ W) ∩ G.neighborFinset u) : ℝ) =
                ((G.between ((N₁ \ W : Finset V) : Set V)
                  ((N₂_lo \ W : Finset V) : Set V)).edgeFinset.card : ℝ) from by
                  exact_mod_cast hsum_bet]
    rw [hsplit_N1, h2_part]
    linarith
  have hκ_comb : (κ : ℝ) * (n : ℝ) * γ ≤
      C_err * (n : ℝ) ^ ((3 : ℝ) / 4) +
        ((G.between ((N₁ \ W : Finset V) : Set V)
          ((N₂_lo \ W : Finset V) : Set V)).edgeFinset.card : ℝ) * γ := by
    have h4kt : ((4 * κ + t - 2 : ℕ) : ℝ) ≤ 4 * (κ : ℝ) + (t : ℝ) := by
      exact_mod_cast (by omega : 4 * κ + t - 2 ≤ 4 * κ + t)
    have hsqrt_le : Real.sqrt (5 * (κ : ℝ) * (n : ℝ)) ≤
        Real.sqrt (5 * (κ : ℝ)) * (n : ℝ) ^ ((3 : ℝ) / 4) := by
      rw [Real.sqrt_mul (by positivity), hsqrt_rpow]
      exact mul_le_mul_of_nonneg_left hrpow_12_34 (Real.sqrt_nonneg _)
    have hterm2' : ∑ u ∈ N₁, ∑ w ∈ N₁ ∩ G.neighborFinset u, x w ≤
        (4 * (κ : ℝ) + (t : ℝ)) * (2 * C * (n : ℝ) ^ ((3 : ℝ) / 4)) :=
      hterm2.trans (mul_le_mul_of_nonneg_right h4kt (by positivity))
    have hterm3' : ∑ u ∈ N₁, ∑ w ∈ H_hi2 ∩ G.neighborFinset u, x w ≤
        (4 * (κ : ℝ) + (t : ℝ)) * (2 * C * (n : ℝ) ^ ((3 : ℝ) / 4) +
          (n : ℝ) ^ ((3 : ℝ) / 4)) :=
      hterm3.trans (mul_le_mul_of_nonneg_right h4kt (by positivity))
    have hterm4' : ∑ u ∈ N₁, ∑ w ∈ N₂_lo ∩ G.neighborFinset u, x w ≤
        (2 * (κ : ℝ) + (t : ℝ)) * (Real.sqrt (5 * (κ : ℝ)) * (n : ℝ) ^ ((3 : ℝ) / 4)) +
        (2 * (κ : ℝ) + (t : ℝ)) * (2 * C * (n : ℝ) ^ ((3 : ℝ) / 4)) +
        ((G.between ((N₁ \ W : Finset V) : Set V)
          ((N₂_lo \ W : Finset V) : Set V)).edgeFinset.card : ℝ) * γ := by
      have hmul := mul_le_mul_of_nonneg_left hsqrt_le (by positivity : 0 ≤ 2 * (κ : ℝ) + (t : ℝ))
      linarith [hterm4]
    have hCerr_exp : C_err * (n : ℝ) ^ ((3 : ℝ) / 4) =
        2 * C * (n : ℝ) ^ ((3 : ℝ) / 4) +
        (4 * (κ : ℝ) + (t : ℝ)) * (2 * C * (n : ℝ) ^ ((3 : ℝ) / 4)) +
        (4 * (κ : ℝ) + (t : ℝ)) * (2 * C * (n : ℝ) ^ ((3 : ℝ) / 4) + (n : ℝ) ^ ((3 : ℝ) / 4)) +
        ((2 * (κ : ℝ) + (t : ℝ)) * (Real.sqrt (5 * (κ : ℝ)) * (n : ℝ) ^ ((3 : ℝ) / 4)) +
          (2 * (κ : ℝ) + (t : ℝ)) * (2 * C * (n : ℝ) ^ ((3 : ℝ) / 4))) := by
      dsimp [C_err]; ring
    linarith [hlam_sq, hlam2_eq, hterm1, hterm2', hterm3', hterm4']
  have hB0_le : 4 * C_err / α * 2 + 1 ≤ (n : ℝ) ^ ((1 : ℝ) / 4) :=
    (le_max_right _ _).trans hB0
  have hErr_lt : C_err * (n : ℝ) ^ ((3 : ℝ) / 4) < (n : ℝ) / 2 * γ := by
    have hCerr_le : C_err / γ ≤ 4 * C_err / α := by
      calc C_err / γ ≤ C_err / (α / 4) :=
            div_le_div_of_nonneg_left hCerr_pos.le (by linarith) hγ_ge
        _ = 4 * C_err / α := by ring
    have hCerr_lt : C_err / γ < (n : ℝ) ^ ((1 : ℝ) / 4) / 2 := by linarith
    have hmul := mul_lt_mul_of_pos_right hCerr_lt (mul_pos hnr34 (by linarith : 0 < γ))
    have hidL : C_err / γ * ((n : ℝ) ^ ((3 : ℝ) / 4) * γ) =
        C_err * (n : ℝ) ^ ((3 : ℝ) / 4) := by
      field_simp [(by linarith : γ ≠ 0)]
    have hidR : (n : ℝ) ^ ((1 : ℝ) / 4) / 2 * ((n : ℝ) ^ ((3 : ℝ) / 4) * γ) =
        (n : ℝ) / 2 * γ := by
      rw [show (n : ℝ) ^ ((1 : ℝ) / 4) / 2 * ((n : ℝ) ^ ((3 : ℝ) / 4) * γ) =
          ((n : ℝ) ^ ((3 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4)) / 2 * γ by ring,
        ← hn_split34]
    linarith
  have hbet_gt : ((κ : ℝ) - 1 / 2) * (n : ℝ) <
      ((G.between ((N₁ \ W : Finset V) : Set V)
        ((N₂_lo \ W : Finset V) : Set V)).edgeFinset.card : ℝ) := by
    have h1 : ((κ : ℝ) - 1 / 2) * (n : ℝ) * γ <
        ((G.between ((N₁ \ W : Finset V) : Set V)
          ((N₂_lo \ W : Finset V) : Set V)).edgeFinset.card : ℝ) * γ := by
      linarith [hκ_comb, hErr_lt]
    exact lt_of_mul_lt_mul_right h1 (by linarith : 0 ≤ γ)
  have hcard_disj : #(N₁ \ W) + #(N₂_lo \ W) ≤ n := by
    have hdisj_rem : Disjoint (N₁ \ W) (N₂_lo \ W) := Disjoint.mono Finset.sdiff_subset
      (Finset.sdiff_subset.trans Finset.sdiff_subset) hdisj
    rw [← Finset.card_union_of_disjoint hdisj_rem]
    exact Finset.card_le_univ _
  have h2bet_gtR : ((2 * κ - 1 : ℕ) : ℝ) * ((#(N₁ \ W) + #(N₂_lo \ W) : ℕ) : ℝ) <
      2 * ((G.between ((N₁ \ W : Finset V) : Set V)
        ((N₂_lo \ W : Finset V) : Set V)).edgeFinset.card : ℝ) := by
    have hcast1 : ((2 * κ - 1 : ℕ) : ℝ) = 2 * (κ : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    have hle_n : ((#(N₁ \ W) + #(N₂_lo \ W) : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast hcard_disj
    have hnonneg : (0 : ℝ) ≤ 2 * (κ : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (κ : ℝ) := by exact_mod_cast hκ2
      linarith
    rw [hcast1]
    have hmul : (2 * (κ : ℝ) - 1) * ((#(N₁ \ W) + #(N₂_lo \ W) : ℕ) : ℝ) ≤
        (2 * (κ : ℝ) - 1) * (n : ℝ) := mul_le_mul_of_nonneg_left hle_n hnonneg
    linarith
  exact_mod_cast h2bet_gtR

private lemma lm_case_c4_t2 {t : ℕ} (ht : 1 ≤ t) {k : Fin t → ℕ} (hk : ∀ i, 2 ≤ k i)
    {W_H : Type*} {H : SimpleGraph W_H} (hsub : H ⊑ intersectingEvenCycle k)
    (hκ2 : 2 ≤ kappaVal k) (hk_le : ∀ i, k i - 1 ≤ kappaVal k - 1) :
    ∀ {α : ℝ}, 0 < α → ∃ N₀ : ℕ,
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        N₀ ≤ Fintype.card V → H.Free G →
        Real.sqrt ((kappaVal k : ℝ) * (Fintype.card V : ℝ)) ≤ G.adjSpectralRadius →
        ∀ {x : V → ℝ}, (∀ v, 0 ≤ x v ∧ x v ≤ 1) →
          G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x →
          (#(largeWeightSet x α) : ℝ) ≤ (Fintype.card V : ℝ) ^ (1 - (1 / 4 : ℝ)) / α ∧
          (#(midWeightSet x α) : ℝ) ≤ 4 * (Fintype.card V : ℝ) ^ (1 - (1 / 4 : ℝ)) / α := by
  classical
  intro α hα
  set κ := kappaVal k
  obtain ⟨C, hC, htur⟩ := extremalNumber_le_const_rpow_of_isContained_iec hk hsub
  let C_err : ℝ := 2 * C + (4 * (κ : ℝ) + (t : ℝ)) * (4 * C + 1) +
    (2 * (κ : ℝ) + (t : ℝ)) * (2 * C + Real.sqrt (5 * (κ : ℝ)))
  let B₀ : ℝ := max 1 (4 * C_err / α * 2 + 1)
  let N₀ : ℕ := max (4 * κ) (Nat.ceil (B₀ ^ 4) + 1)
  refine ⟨N₀, fun {V} _ G _ hn hfree hlam {x} hx_prop hx_eig ↦ ?_⟩
  set n := Fintype.card V
  have hn4 : 4 * κ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := by omega
  have hiec_free : (intersectingEvenCycle k).Free G := fun hc ↦ hfree (hsub.trans hc)
  have hlam_ub : G.adjSpectralRadius < Real.sqrt (5 * (κ : ℝ) * (n : ℝ)) :=
    (adjSpectralRadius_lt_sqrt_mul_of_free_intersectingEvenCycle ht hk hiec_free hn2).1.trans
      (adjSpectralRadius_lt_sqrt_mul_of_free_intersectingEvenCycle ht hk hiec_free hn2).2
  have hM_le_rpow : (#(midWeightSet x α) : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 4) := by
    by_cases hα4 : 1 < α / 4
    · have hemp : midWeightSet x α = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro v hv; simp only [mem_midWeightSet] at hv; linarith [(hx_prop v).2]
      rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
    · have hα4_le : α / 4 ≤ 1 := le_of_not_gt hα4
      by_contra! hM_gt
      have h2e : 2 * (G.edgeFinset.card : ℝ) ≤ 2 * C * (n : ℝ) ^ ((3 : ℝ) / 2) := by
        have he : G ≃g G.map (Fintype.equivFin V).toEmbedding := Iso.map (Fintype.equivFin V) G
        have he_free : H.Free (G.map (Fintype.equivFin V).toEmbedding) := fun ⟨c⟩ ↦
          hfree ⟨⟨he.symm ∘ c, fun hab ↦ he.symm.map_rel_iff.mpr (c.toHom.map_adj hab)⟩,
            he.symm.injective.comp c.injective⟩
        have h1 : G.edgeFinset.card ≤ extremalNumber n H := by
          rw [he.card_edgeFinset_eq]
          simpa only [Fintype.card_fin] using card_edgeFinset_le_extremalNumber he_free
        have h1R : (G.edgeFinset.card : ℝ) ≤ C * (n : ℝ) ^ ((3 : ℝ) / 2) :=
          (Nat.cast_le.mpr h1).trans (htur n)
        linarith
      have hB0_le : B₀ ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have h1 : B₀ ^ 4 < (n : ℝ) := by
          have h1' : Nat.ceil (B₀ ^ 4) + 1 ≤ n := le_trans (le_max_right _ _) hn
          have h2' : B₀ ^ 4 ≤ (Nat.ceil (B₀ ^ 4) : ℝ) := Nat.le_ceil _
          have h3' : (Nat.ceil (B₀ ^ 4) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1'
          linarith
        have h2 : B₀ ^ 4 ≤ ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 4)) 4, ← Real.rpow_mul hn_pos.le]
          norm_num; exact h1.le
        exact le_of_pow_le_pow_left₀ (by decide) (Real.rpow_nonneg hn_pos.le _) h2
      obtain ⟨v, H_hi2, hdisj, hlarge_rem⟩ := lm_case_c4_t2_hlarge G ht hk hiec_free hlam hlam_ub
        hx_prop hx_eig hα h2e hκ2 hB0_le hM_gt
      have hdisj' : Disjoint (G.neighborFinset v) (distLayer G v 2 \ H_hi2) :=
        Disjoint.mono_right Finset.sdiff_subset hdisj
      obtain ⟨a, b, p, hp_path, hp_len, ha, hb, hsupp, hp_disj⟩ :=
        exists_disjoint_bipartite_paths_of_large_edge_sum G hdisj' hκ2 hk_le hlarge_rem t le_rfl
      have hv_not_supp : ∀ i : Fin t, v ∉ (p i).support := fun i hv_mem ↦ by
        have hvU := hsupp i v hv_mem
        have hvN₁ : v ∉ G.neighborFinset v := by simp
        have hvN₂ : v ∉ distLayer G v 2 := by simp
        rcases Finset.mem_union.mp hvU with h1 | h2
        · exact hvN₁ h1
        · exact hvN₂ (Finset.mem_sdiff.mp h2).1
      exact hiec_free (intersectingEvenCycle_isContained_of_center_disjoint_paths hk v a b p
        hp_path hp_len (fun i ↦ (G.mem_neighborFinset v (a i)).mp (ha i))
        (fun i ↦ (G.mem_neighborFinset v (b i)).mp (hb i)) hv_not_supp hp_disj)
  have hM_out : (#(midWeightSet x α) : ℝ) ≤ 4 * (n : ℝ) ^ (1 - (1 / 4 : ℝ)) / α := by
    rw [show (1 - (1 / 4 : ℝ)) = (3 / 4 : ℝ) by norm_num]
    by_cases hα4 : α ≤ 4
    · have h1_le : 1 ≤ 4 / α := (one_le_div hα).mpr hα4
      calc (#(midWeightSet x α) : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 4) := hM_le_rpow
        _ ≤ (n : ℝ) ^ ((3 : ℝ) / 4) * (4 / α) :=
            le_mul_of_one_le_right (Real.rpow_nonneg (Nat.cast_nonneg n) _) h1_le
        _ = 4 * (n : ℝ) ^ ((3 : ℝ) / 4) / α := by ring
    · have hemp : midWeightSet x α = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro v hv; simp only [mem_midWeightSet] at hv; linarith [(hx_prop v).2]
      rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
  have hL_out : (#(largeWeightSet x α) : ℝ) ≤ (n : ℝ) ^ (1 - (1 / 4 : ℝ)) / α := by
    rw [show (1 - (1 / 4 : ℝ)) = (3 / 4 : ℝ) by norm_num]
    by_cases hα1 : α ≤ 1
    · have h1_le : 1 ≤ 1 / α := (one_le_div hα).mpr hα1
      have hL_le_M : #(largeWeightSet x α) ≤ #(midWeightSet x α) :=
        Finset.card_le_card fun v hv ↦ by
          simp only [mem_largeWeightSet] at hv; simp only [mem_midWeightSet]; linarith
      calc (#(largeWeightSet x α) : ℝ) ≤ (#(midWeightSet x α) : ℝ) := Nat.cast_le.mpr hL_le_M
        _ ≤ (n : ℝ) ^ ((3 : ℝ) / 4) := hM_le_rpow
        _ ≤ (n : ℝ) ^ ((3 : ℝ) / 4) * (1 / α) :=
            le_mul_of_one_le_right (Real.rpow_nonneg (Nat.cast_nonneg n) _) h1_le
        _ = (n : ℝ) ^ ((3 : ℝ) / 4) / α := by ring
    · have hemp : largeWeightSet x α = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro v hv; simp only [mem_largeWeightSet] at hv; linarith [(hx_prop v).2]
      rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
  exact ⟨hL_out, hM_out⟩

private lemma iec_one_two_isContained_cycleGraph_four :
    intersectingEvenCycle (fun _ : Fin 1 ↦ 2) ⊑ cycleGraph 4 := by
  let f : Option (Σ _ : Fin 1, Fin (2 * 2 - 1)) → Fin 4
    | none => 0
    | some ⟨_, j⟩ => ⟨j.1 + 1, by have := j.2; omega⟩
  have hf_inj : Function.Injective f := by
    intro a b hab
    rcases a with _ | ⟨i₁, j₁⟩ <;> rcases b with _ | ⟨i₂, j₂⟩
    · rfl
    · simp only [f, Fin.ext_iff] at hab; omega
    · simp only [f, Fin.ext_iff] at hab; omega
    · have hi : i₁ = i₂ := Subsingleton.elim i₁ i₂
      subst hi
      simp only [f, Fin.ext_iff] at hab
      exact congrArg some (congrArg (Sigma.mk i₁) (Fin.ext (by omega)))
  refine ⟨⟨f, fun {u v} huv ↦ ?_⟩, hf_inj⟩
  rcases u with _ | ⟨i₁, j₁⟩ <;> rcases v with _ | ⟨i₂, j₂⟩
  · exact False.elim huv
  · rw [intersectingEvenCycle_adj_none_some] at huv
    rcases huv.2 with h0 | h2
    · have hj : j₂ = 0 := Fin.ext h0; subst hj; simp only [f]; decide
    · have hj : j₂ = 2 := Fin.ext (by dsimp; omega); subst hj; simp only [f]; decide
  · rw [intersectingEvenCycle_adj_some_none] at huv
    rcases huv.2 with h0 | h2
    · have hj : j₁ = 0 := Fin.ext h0; subst hj; simp only [f]; decide
    · have hj : j₁ = 2 := Fin.ext (by dsimp; omega); subst hj; simp only [f]; decide
  · rw [intersectingEvenCycle_adj_some_some] at huv
    rcases huv with ⟨_, _, h1 | h1⟩ <;> fin_cases j₁ <;> fin_cases j₂ <;>
      (dsimp at h1; try omega) <;> simp only [f] <;> decide

/-- Weight-set size bounds for any `H ⊑ intersectingEvenCycle k` whose template graphs are
`H`-free: there exists `δ > 0` (independent of `α` and `G`) such that for every `α > 0`,
sufficiently large `H`-extremal graphs satisfy `|L| ≤ |V| ^ (1 - δ) / α` and
`|M| ≤ 4 * |V| ^ (1 - δ) / α`. -/
theorem card_largeWeightSet_and_midWeightSet_le_of_isContained_iec {t : ℕ} (ht : 1 ≤ t)
    {k : Fin t → ℕ} (hk : ∀ i, 2 ≤ k i) {W_H : Type*} {H : SimpleGraph W_H}
    (hsub : H ⊑ intersectingEvenCycle k)
    (hfree_tmpl : ∀ n : ℕ, 4 * kappaVal k ≤ n →
      if kappaVal k = 1 then H.Free (fnkGraph n 1) else H.Free (snkGraph n (kappaVal k))) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {α : ℝ}, 0 < α → ∃ N₀ : ℕ,
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        N₀ ≤ Fintype.card V → G.IsSpexExtremal H →
        ∀ {x : V → ℝ}, (∀ v, 0 ≤ x v ∧ x v ≤ 1) →
          G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x →
          (#(largeWeightSet x α) : ℝ) ≤ (Fintype.card V : ℝ) ^ (1 - δ) / α ∧
          (#(midWeightSet x α) : ℝ) ≤ 4 * (Fintype.card V : ℝ) ^ (1 - δ) / α := by
  classical
  by_cases hc4 : (cycleGraph 4).Free H
  · obtain ⟨δ, hδ, hmain⟩ := lm_case_c4_free ht hk hsub hc4
    refine ⟨δ, hδ, fun {α} hα ↦ ?_⟩
    obtain ⟨N₁, hN₁⟩ := hmain hα
    refine ⟨max N₁ (4 * kappaVal k), fun {V} _ G _ hn hG {x} hx_prop hx_eig ↦ ?_⟩
    have hn4 : 4 * kappaVal k ≤ Fintype.card V := le_trans (le_max_right _ _) hn
    have hlam := sqrt_kappa_mul_le_adjSpectralRadius_of_free_templates ht hk hn4 hG
      (hfree_tmpl (Fintype.card V) hn4)
    exact hN₁ G (le_trans (le_max_left _ _) hn) hG.free hlam hx_prop hx_eig
  · refine ⟨1 / 4, by norm_num, fun {α} hα ↦ ?_⟩
    by_cases ht1 : t = 1 ∧ k ⟨0, by omega⟩ = 2
    · rcases ht1 with ⟨ht1_eq, hk0⟩
      subst ht1_eq
      have hk_eq : k = fun _ : Fin 1 ↦ 2 := by
        ext i; rw [Subsingleton.elim i ⟨0, by omega⟩, hk0]
      have h_iec_c4 : intersectingEvenCycle k ⊑ cycleGraph 4 := by
        rw [hk_eq]
        exact iec_one_two_isContained_cycleGraph_four
      obtain ⟨N₁, hN₁⟩ := lm_case_c4_t1 (hsub.trans h_iec_c4) hα
      refine ⟨max N₁ (4 * kappaVal k), fun {V} _ G _ hn hG {x} hx_prop hx_eig ↦ ?_⟩
      have hn4 : 4 * kappaVal k ≤ Fintype.card V := le_trans (le_max_right _ _) hn
      have hκ1 : kappaVal k = 1 := by
        rw [kappaVal_def]
        have : (Finset.univ : Finset (Fin 1)) = {⟨0, by omega⟩} := by
          ext i; simp [Subsingleton.elim i ⟨0, by omega⟩]
        rw [this, Finset.sum_singleton, hk0]
      have hfree_f := hfree_tmpl (Fintype.card V) hn4
      split_ifs at hfree_f
      have hcard_eq : Fintype.card (Fin 1 ⊕ Fin (Fintype.card V - 1)) = Fintype.card V := by
        simp only [Fintype.card_sum, Fintype.card_fin]; omega
      let e : V ≃ Fin 1 ⊕ Fin (Fintype.card V - 1) := (Fintype.equivOfCardEq hcard_eq).symm
      let G' : SimpleGraph V := (fnkGraph (Fintype.card V) 1).comap e.toEmbedding
      have hiso : G' ≃g fnkGraph (Fintype.card V) 1 := { toEquiv := e, map_rel_iff' := Iff.rfl }
      have hfree' : H.Free G' := fun ⟨c⟩ ↦
        hfree_f ⟨⟨hiso ∘ c, fun hab ↦ hiso.map_rel_iff.mpr (c.toHom.map_adj hab)⟩,
          hiso.injective.comp c.injective⟩
      have hfnk := hG.adjSpectralRadius_le (G' := G') hfree'
      rw [hiso.adjSpectralRadius_eq] at hfnk
      exact hN₁ G (le_trans (le_max_left _ _) hn) hG.free hfnk hx_prop hx_eig
    · have hex2 : ∃ i₀ : Fin t, k i₀ = 2 := by
        by_contra! hall
        have hk3 : ∀ i, 3 ≤ k i := fun i ↦ by have := hk i; have := hall i; omega
        exact hc4 (fun hc ↦ free_cycleGraph_four_intersectingEvenCycle hk3 (hc.trans hsub))
      obtain ⟨i₀, hi₀⟩ := hex2
      have ht2 : 2 ≤ t := by
        by_contra hlt
        have ht1' : t = 1 := by omega
        subst ht1'
        have : i₀ = ⟨0, by omega⟩ := Subsingleton.elim _ _
        exact ht1 ⟨rfl, this ▸ hi₀⟩
      have hκ2 : 2 ≤ kappaVal k := le_trans ht2 (le_kappaVal_of_two_le hk)
      have hk_le : ∀ i, k i - 1 ≤ kappaVal k - 1 := fun i ↦ by
        by_cases hi : i = i₀
        · rw [hi, hi₀]; omega
        · have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin t)) (fun j ↦ k j - 1)
            (Finset.mem_univ i₀)
          have hmem : i ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
          have hle := Finset.single_le_sum (f := fun j ↦ k j - 1) (fun j _ ↦ Nat.zero_le _) hmem
          have hk_i0 : k i₀ - 1 = 1 := by rw [hi₀]
          rw [← kappaVal_def, hk_i0] at hsplit
          omega
      obtain ⟨N₁, hN₁⟩ := lm_case_c4_t2 ht hk hsub hκ2 hk_le hα
      refine ⟨max N₁ (4 * kappaVal k), fun {V} _ G _ hn hG {x} hx_prop hx_eig ↦ ?_⟩
      have hn4 : 4 * kappaVal k ≤ Fintype.card V := le_trans (le_max_right _ _) hn
      have hlam := sqrt_kappa_mul_le_adjSpectralRadius_of_free_templates ht hk hn4 hG
        (hfree_tmpl (Fintype.card V) hn4)
      exact hN₁ G (le_trans (le_max_left _ _) hn) hG.free hlam hx_prop hx_eig

/-- Weight-set size bounds for `1 ≤ t` and `∀ i, 2 ≤ k i`: there exists `δ > 0` such that for
every `α > 0`, sufficiently large `(intersectingEvenCycle k)`-extremal graphs satisfy
`|L| ≤ |V| ^ (1 - δ) / α` and `|M| ≤ 4 * |V| ^ (1 - δ) / α`. -/
theorem card_largeWeightSet_and_midWeightSet_le_of_isSpexExtremal {t : ℕ} (ht : 1 ≤ t)
    {k : Fin t → ℕ} (hk : ∀ i, 2 ≤ k i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {α : ℝ}, 0 < α → ∃ N₀ : ℕ,
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        N₀ ≤ Fintype.card V → G.IsSpexExtremal (intersectingEvenCycle k) →
        ∀ {x : V → ℝ}, (∀ v, 0 ≤ x v ∧ x v ≤ 1) →
          G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x →
          (#(largeWeightSet x α) : ℝ) ≤ (Fintype.card V : ℝ) ^ (1 - δ) / α ∧
          (#(midWeightSet x α) : ℝ) ≤ 4 * (Fintype.card V : ℝ) ^ (1 - δ) / α := by
  refine card_largeWeightSet_and_midWeightSet_le_of_isContained_iec ht hk (IsContained.refl _)
    fun n _ ↦ ?_
  split_ifs with hκ1
  · have ht1 : t = 1 := by have := le_kappaVal_of_two_le hk; omega
    subst ht1
    have hk0 : k = fun _ : Fin 1 ↦ 2 := by
      ext i; have hi : i = 0 := Subsingleton.elim i 0; subst hi
      have hk0' : k 0 - 1 = 1 := by simpa [kappaVal_def] using hκ1
      have := hk 0; omega
    rw [hk0]
    exact free_intersectingEvenCycle_fnkGraph_const_two n (le_refl 1)
  · exact free_intersectingEvenCycle_snkGraph n ht hk

end WeightSetBounds

end Papers.arxiv_2303_15635
