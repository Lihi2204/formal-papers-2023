module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anindya Bijoy Das, Aditya Ramamoorthy,
   David J. Love, Christopher G. Brinton, "Distributed Matrix Computations with Low-weight
   Encodings", arXiv:2301.12685 (v3), https://arxiv.org/abs/2301.12685v3. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_12685.CoveringClaims
public import Papers.arxiv_2301_12685.RearrangedClasses

import Mathlib.Tactic.Ring

/-!
# Appendix B Case Analysis for the Rearranged Unknown-Count Bound

This module formalizes the main exhaustive case analysis of Appendix B
(`\label{App:proof_no_of_unknowns}`, Figure 4 `\label{fig:case2}`) establishing Equation
`\label{eq:provehallfull}`, together with its weight-two specialization Equation
`\label{eq:provehall}` for Corollary 2, of Anindya Bijoy Das, Aditya
Ramamoorthy, David J. Love, and Christopher G. Brinton, *"Distributed Matrix Computations with
Low-weight Encodings"* (`arXiv:2301.12685v3`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2301_12685.sum_delta_le_sum_rhoSeq`: the rearranged unknown-count lower bound
  `∑ i : Fin k_A, δ i ≤ ∑ i ∈ {i | i.val ≤ k_A - ω_A}, rhoSeq ω_A ω_B k_B δ c i` proved across
  Case 1 (`\tilde{\delta}_0 ≤ k_B`) and Case 2 (`\tilde{\delta}_0 = k_B + 1`, Subcases 2a, 2b(i),
  2b(ii), 2c(i), 2c(ii), 2c(iii), and 2d).
* `Papers.arxiv_2301_12685.sum_delta_le_sum_rhoSeq_two`: specialization to `ω_A = 2`, `ω_B = 2`,
  and `s ≤ 3` (`3 ≤ k_B ≤ k_A`).

## Source correspondence

* `\label{App:proof_no_of_unknowns}`, `\label{fig:case2}` ->
  `Papers.arxiv_2301_12685.sum_delta_le_sum_rhoSeq`
* `\label{eq:provehall}`, `\label{cor:toy_example}` ->
  `Papers.arxiv_2301_12685.sum_delta_le_sum_rhoSeq_two`

## Formalization Notes

* In Appendix B (`\label{App:proof_no_of_unknowns}`, `appendix_new.tex`, lines 62--93,
  `arXiv:2301.12685v3`), Claim 3 is applied only to active indices outside
  `A_set = {i : Fin k_A | δ i = k_B + 1}` where `\tilde{\delta}_i ≤ k_B` (`claim_cover_itself`),
  while all classes with `\tilde{\delta}_i = k_B + 1` belong to `A_set` and are covered jointly via
  `CoversDisjoint`.
-/

public section

namespace Papers.arxiv_2301_12685

/-! ### Covering-Budget Reductions -/

private theorem val_lt_sub_of_eq_succ {k_A ω_A ω_B k_B : ℕ}
    (hω_A_gt : 1 < ω_A) (hω_A_lt : ω_A < k_A) (hω_B_gt : 1 < ω_B) (hω_B_lt : ω_B < k_B)
    (δ : Fin k_A → ℕ) (hδ_anti : ∀ i j : Fin k_A, i ≤ j → δ j ≤ δ i)
    (hlast_le : δ ⟨k_A - ω_A, by omega⟩ ≤ k_B - ω_B + 1)
    {i : Fin k_A} (hi : δ i = k_B + 1) : i.val < k_A - ω_A := by
  by_contra h_ge
  have h_le : (⟨k_A - ω_A, by omega⟩ : Fin k_A) ≤ i := Nat.le_of_not_lt h_ge
  have h_anti := hδ_anti ⟨k_A - ω_A, by omega⟩ i h_le
  omega

private theorem filter_eq_succ_subset {k_A k_B : ℕ} (δ c : Fin k_A → ℕ)
    (hc_val : ∀ i : Fin k_A, c i = k_B ∨ c i = k_B + 1)
    (hδ_le_c : ∀ i : Fin k_A, δ i ≤ c i) :
    Finset.univ.filter (fun i : Fin k_A ↦ δ i = k_B + 1) ⊆
      Finset.univ.filter (fun i : Fin k_A ↦ c i = k_B + 1) := by
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  have := hδ_le_c i; have := hc_val i; omega

-- Budget reduction for `U = A_set = {i | δ i = k_B + 1}` when `δ (k_A - ω_A) ≤ k_B - ω_B + 1`:
-- if `∑_{j ∈ V} δ j + A_set.card ≤ (ω_A - 1) * k_B`, then `A_set` covers itself and `V`, while
-- every remaining active index in `W \ A_set` satisfies `δ i ≤ k_B` and covers itself.
private theorem sum_delta_le_sum_rhoSeq_of_A_set_budget {k_A ω_A ω_B k_B : ℕ}
    (hω_A_gt : 1 < ω_A) (hω_A_lt : ω_A < k_A)
    (hω_B_gt : 1 < ω_B) (hω_B_lt : ω_B < k_B)
    (δ c : Fin k_A → ℕ)
    (hc_val : ∀ i : Fin k_A, c i = k_B ∨ c i = k_B + 1)
    (hδ_le_c : ∀ i : Fin k_A, δ i ≤ c i)
    (hδ_anti : ∀ i j : Fin k_A, i ≤ j → δ j ≤ δ i)
    (hδ0 : δ ⟨0, by omega⟩ = k_B + 1)
    (hlast_le : δ ⟨k_A - ω_A, by omega⟩ ≤ k_B - ω_B + 1)
    (hbudget :
      ∑ j ∈ Finset.univ.filter (fun i : Fin k_A ↦ k_A - ω_A < i.val), δ j +
        (Finset.univ.filter (fun i : Fin k_A ↦ δ i = k_B + 1)).card ≤
          (ω_A - 1) * k_B) :
    ∑ i : Fin k_A, δ i ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin k_A ↦ i.val ≤ k_A - ω_A),
        rhoSeq ω_A ω_B k_B δ c i := by
  have hk_A_pos : 0 < k_A := by omega
  set i0 : Fin k_A := ⟨0, hk_A_pos⟩
  set W := Finset.univ.filter (fun i : Fin k_A ↦ i.val ≤ k_A - ω_A)
  set V := Finset.univ.filter (fun i : Fin k_A ↦ k_A - ω_A < i.val)
  set A_set := Finset.univ.filter (fun i : Fin k_A ↦ δ i = k_B + 1)
  have hA_lt_last : ∀ i ∈ A_set, i.val < k_A - ω_A := fun i hi ↦
    val_lt_sub_of_eq_succ hω_A_gt hω_A_lt hω_B_gt hω_B_lt δ hδ_anti hlast_le
      (Finset.mem_filter.mp hi).2
  have hA_sub_W : A_set ⊆ W := fun i hi ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt (hA_lt_last i hi)⟩
  have h_disj : Disjoint A_set V := by
    rw [Finset.disjoint_left]; intro i hiA hiV
    have h1 := hA_lt_last i hiA; have h2 := (Finset.mem_filter.mp hiV).2; omega
  have h0_mem : i0 ∈ A_set := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hδ0⟩
  have hδ_A : ∀ i ∈ A_set, δ i = k_B + 1 := fun i hi ↦ (Finset.mem_filter.mp hi).2
  have h_id :=
    sum_rhoSeq_add_card_of_eq_succ (by omega) (by omega) hω_B_lt δ c A_set hA_sub_W rfl h0_mem hδ_A
  apply sum_delta_le_sum_rhoSeq_of_coversDisjoint δ c A_set V hA_sub_W rfl
  · rw [coversDisjoint_iff]; exact ⟨h_disj, by omega⟩
  · intro i hi
    simp only [A_set, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hci := hc_val i; have hδi := hδ_le_c i
    exact claim_cover_itself (by omega) (by omega) δ c hi.1 (by omega)

-- Budget reduction for `U = insert i_last A_set` (`i_last = k_A - ω_A`) when
-- `δ i_last ≤ k_B - ω_B + 1` and `δ i_last + ∑_{j ∈ V} δ j + A_set.card ≤
-- perBlockBound ω_B k_B (δ i_last) (c i_last) + (ω_A - 1) * k_B`.
private theorem sum_delta_le_sum_rhoSeq_of_insert_last_budget {k_A ω_A ω_B k_B : ℕ}
    (hω_A_gt : 1 < ω_A) (hω_A_lt : ω_A < k_A)
    (hω_B_gt : 1 < ω_B) (hω_B_lt : ω_B < k_B)
    (δ c : Fin k_A → ℕ)
    (hc_val : ∀ i : Fin k_A, c i = k_B ∨ c i = k_B + 1)
    (hδ_le_c : ∀ i : Fin k_A, δ i ≤ c i)
    (hδ_anti : ∀ i j : Fin k_A, i ≤ j → δ j ≤ δ i)
    (hδ0 : δ ⟨0, by omega⟩ = k_B + 1)
    (hlast_le : δ ⟨k_A - ω_A, by omega⟩ ≤ k_B - ω_B + 1)
    (hbudget :
      δ ⟨k_A - ω_A, by omega⟩ +
        ∑ j ∈ Finset.univ.filter (fun i : Fin k_A ↦ k_A - ω_A < i.val), δ j +
          (Finset.univ.filter (fun i : Fin k_A ↦ δ i = k_B + 1)).card ≤
            perBlockBound ω_B k_B (δ ⟨k_A - ω_A, by omega⟩) (c ⟨k_A - ω_A, by omega⟩) +
              (ω_A - 1) * k_B) :
    ∑ i : Fin k_A, δ i ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin k_A ↦ i.val ≤ k_A - ω_A),
        rhoSeq ω_A ω_B k_B δ c i := by
  have hk_A_pos : 0 < k_A := by omega
  set i0 : Fin k_A := ⟨0, hk_A_pos⟩
  set W := Finset.univ.filter (fun i : Fin k_A ↦ i.val ≤ k_A - ω_A)
  set V := Finset.univ.filter (fun i : Fin k_A ↦ k_A - ω_A < i.val)
  set A_set := Finset.univ.filter (fun i : Fin k_A ↦ δ i = k_B + 1)
  set i_last : Fin k_A := ⟨k_A - ω_A, by omega⟩
  have hA_lt_last : ∀ i ∈ A_set, i.val < k_A - ω_A := fun i hi ↦
    val_lt_sub_of_eq_succ hω_A_gt hω_A_lt hω_B_gt hω_B_lt δ hδ_anti hlast_le
      (Finset.mem_filter.mp hi).2
  have hA_sub_W : A_set ⊆ W := fun i hi ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt (hA_lt_last i hi)⟩
  have hlast_not_mem_A : i_last ∉ A_set := fun hmem ↦ by
    have := hA_lt_last i_last hmem; simp [i_last] at this
  have hU_sub_W : insert i_last A_set ⊆ W := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hiA
    · simp [W, i_last]
    · exact hA_sub_W hiA
  have h_disj : Disjoint (insert i_last A_set) V := by
    rw [Finset.disjoint_left]; intro i hiU hiV
    have hiW := (Finset.mem_filter.mp (hU_sub_W hiU)).2
    have hiV' := (Finset.mem_filter.mp hiV).2
    omega
  have h0_mem : i0 ∈ A_set := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hδ0⟩
  have hδ_A : ∀ i ∈ A_set, δ i = k_B + 1 := fun i hi ↦ (Finset.mem_filter.mp hi).2
  have h_id :=
    sum_rhoSeq_add_card_of_eq_succ (by omega) (by omega) hω_B_lt δ c A_set hA_sub_W rfl h0_mem hδ_A
  have h_rho_last :
      rhoSeq ω_A ω_B k_B δ c i_last = perBlockBound ω_B k_B (δ i_last) (c i_last) := by
    rw [rhoSeq_of_pos_of_le ω_A ω_B k_B δ c (by simp [i_last]; omega) (by simp [i_last]),
      rhoStep_def]
  apply sum_delta_le_sum_rhoSeq_of_coversDisjoint δ c (insert i_last A_set) V hU_sub_W rfl
  · rw [coversDisjoint_iff]
    refine ⟨h_disj, ?_⟩
    rw [Finset.sum_insert hlast_not_mem_A, Finset.sum_insert hlast_not_mem_A, h_rho_last]; omega
  · intro i hi
    simp only [A_set, Finset.mem_sdiff, Finset.mem_insert, not_or, Finset.mem_filter,
      Finset.mem_univ, true_and] at hi
    have hci := hc_val i; have hδi := hδ_le_c i
    exact claim_cover_itself (by omega) (by omega) δ c hi.1 (by omega)

/-! ### Case 1 and Case 2 Subcases -/

-- Case 1 of Appendix B: `δ 0 ≤ k_B`. Singleton `{0}` covers itself and `V`, while every remaining
-- active index in `W \ {0}` satisfies `δ i ≤ δ 0 ≤ k_B` and covers itself.
private theorem sum_delta_le_sum_rhoSeq_case1 {k_A ω_A ω_B k_B : ℕ}
    (hω_A_gt : 1 < ω_A) (hω_A_lt : ω_A < k_A) (hω_B_gt : 1 < ω_B)
    (δ c : Fin k_A → ℕ)
    (hδ_anti : ∀ i j : Fin k_A, i ≤ j → δ j ≤ δ i)
    {i0 : Fin k_A} (hi0 : i0.val = 0) (hCase1 : δ i0 ≤ k_B) :
    ∑ i : Fin k_A, δ i ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin k_A ↦ i.val ≤ k_A - ω_A),
        rhoSeq ω_A ω_B k_B δ c i := by
  set V := Finset.univ.filter (fun i : Fin k_A ↦ k_A - ω_A < i.val)
  have hω_A_le_kA : ω_A ≤ k_A := le_of_lt hω_A_lt
  apply sum_delta_le_sum_rhoSeq_of_coversDisjoint δ c {i0} V
  · intro i hi
    rw [Finset.mem_singleton] at hi
    subst hi
    simp [hi0]
  · rfl
  · rw [coversDisjoint_iff]
    refine ⟨?_, ?_⟩
    · simp [V, hi0]
    · rw [Finset.sum_singleton, Finset.sum_singleton, rhoSeq_zero ω_A ω_B k_B δ c hi0, rhoZero_def]
      have hV_le : ∑ j ∈ V, δ j ≤ (ω_A - 1) * δ i0 := by
        apply sum_filter_gt_sub_le_mul (by omega) hω_A_le_kA δ
        intro j _
        exact hδ_anti i0 j (by simp [Fin.le_iff_val_le_val, hi0])
      have hpb : δ i0 ≤ perBlockBound ω_B k_B (δ i0) (c i0) :=
        le_perBlockBound_of_le (by omega) hCase1
      have h_mul : δ i0 + (ω_A - 1) * δ i0 = ω_A * δ i0 := by
        have h1 : 1 + (ω_A - 1) = ω_A := by omega
        calc
          δ i0 + (ω_A - 1) * δ i0 = (1 + (ω_A - 1)) * δ i0 := by ring
          _ = ω_A * δ i0 := by rw [h1]
      have h_mono : ω_A * δ i0 ≤ ω_A * perBlockBound ω_B k_B (δ i0) (c i0) :=
        Nat.mul_le_mul_left ω_A hpb
      omega
  · intro i hi
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton] at hi
    have hδi : δ i ≤ k_B :=
      le_trans (hδ_anti i0 i (by simp [Fin.le_iff_val_le_val, hi0])) hCase1
    exact claim_cover_itself (by omega) (by omega) δ c hi.1 hδi

-- Case 2a of Appendix B: `δ (k_A - ω_A + 1) ≤ k_B - ω_B - 1` with
-- `δ (k_A - ω_A) ≤ k_B - ω_B + 1`.
private theorem sum_delta_le_sum_rhoSeq_case2a {k_A ω_A ω_B k_B : ℕ}
    (hω_A_gt : 1 < ω_A) (hω_A_lt : ω_A < k_A)
    (hω_B_gt : 1 < ω_B) (hω_B_lt : ω_B < k_B) (hω_AB : ω_B ≤ ω_A)
    (δ c : Fin k_A → ℕ)
    (hc_val : ∀ i : Fin k_A, c i = k_B ∨ c i = k_B + 1)
    (hδ_le_c : ∀ i : Fin k_A, δ i ≤ c i)
    (hδ_anti : ∀ i j : Fin k_A, i ≤ j → δ j ≤ δ i)
    (hδ0 : δ ⟨0, by omega⟩ = k_B + 1)
    (hlast_le : δ ⟨k_A - ω_A, by omega⟩ ≤ k_B - ω_B + 1)
    (hα_le_ω : (Finset.univ.filter (fun i : Fin k_A ↦ δ i = k_B + 1)).card ≤ ω_A * ω_B - 1)
    (hV_le_next :
      ∑ j ∈ Finset.univ.filter (fun i : Fin k_A ↦ k_A - ω_A < i.val), δ j ≤
        (ω_A - 1) * δ ⟨k_A - ω_A + 1, by omega⟩)
    (h2a : δ ⟨k_A - ω_A + 1, by omega⟩ ≤ k_B - ω_B - 1) :
    ∑ i : Fin k_A, δ i ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin k_A ↦ i.val ≤ k_A - ω_A),
        rhoSeq ω_A ω_B k_B δ c i := by
  apply sum_delta_le_sum_rhoSeq_of_A_set_budget hω_A_gt hω_A_lt hω_B_gt hω_B_lt
    δ c hc_val hδ_le_c hδ_anti hδ0 hlast_le
  have hV_2a :
      ∑ j ∈ Finset.univ.filter (fun i : Fin k_A ↦ k_A - ω_A < i.val), δ j ≤
        (ω_A - 1) * (k_B - ω_B - 1) :=
    le_trans hV_le_next (Nat.mul_le_mul_left (ω_A - 1) h2a)
  have h_alg :
      (ω_A - 1) * (k_B - ω_B - 1) + (ω_A - 1) * (ω_B + 1) = (ω_A - 1) * k_B := by
    rw [← Nat.mul_add, show (k_B - ω_B - 1) + (ω_B + 1) = k_B by omega]
  have h_prod : ω_A * ω_B ≤ (ω_A - 1) * (ω_B + 1) + 1 := by
    have h1 : (ω_A - 1) * ω_B + ω_B = ω_A * ω_B := by
      calc
        (ω_A - 1) * ω_B + ω_B = ((ω_A - 1) + 1) * ω_B := by ring
        _ = ω_A * ω_B := by rw [show (ω_A - 1) + 1 = ω_A by omega]
    have h2 : (ω_A - 1) * (ω_B + 1) = (ω_A - 1) * ω_B + (ω_A - 1) := by ring
    omega
  omega

-- Case 2b(ii) of Appendix B: `δ (k_A - ω_A + 1) = k_B - ω_B` and
-- `δ (k_A - ω_A) ≤ k_B - ω_B + 1`. Splits on whether `c (k_A - ω_A) = k_B` or `k_B + 1`.
private theorem sum_delta_le_sum_rhoSeq_case2b_ii {k_A s ω_A ω_B k_B : ℕ}
    (hs_ω : s < ω_A * ω_B)
    (hω_A_gt : 1 < ω_A) (hω_A_lt : ω_A < k_A)
    (hω_B_gt : 1 < ω_B) (hω_B_lt : ω_B < k_B)
    (δ c : Fin k_A → ℕ)
    (hc_val : ∀ i : Fin k_A, c i = k_B ∨ c i = k_B + 1)
    (hc_card : (Finset.univ.filter (fun i : Fin k_A ↦ c i = k_B + 1)).card ≤ s)
    (hδ_le_c : ∀ i : Fin k_A, δ i ≤ c i)
    (hδ_anti : ∀ i j : Fin k_A, i ≤ j → δ j ≤ δ i)
    (hδ0 : δ ⟨0, by omega⟩ = k_B + 1)
    (hlast_le : δ ⟨k_A - ω_A, by omega⟩ ≤ k_B - ω_B + 1)
    (hα_le_ω : (Finset.univ.filter (fun i : Fin k_A ↦ δ i = k_B + 1)).card ≤ ω_A * ω_B - 1)
    (hV_le_next :
      ∑ j ∈ Finset.univ.filter (fun i : Fin k_A ↦ k_A - ω_A < i.val), δ j ≤
        (ω_A - 1) * δ ⟨k_A - ω_A + 1, by omega⟩)
    (h2b : δ ⟨k_A - ω_A + 1, by omega⟩ = k_B - ω_B) :
    ∑ i : Fin k_A, δ i ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin k_A ↦ i.val ≤ k_A - ω_A),
        rhoSeq ω_A ω_B k_B δ c i := by
  set i_last : Fin k_A := ⟨k_A - ω_A, by omega⟩
  set i_next : Fin k_A := ⟨k_A - ω_A + 1, by omega⟩
  set V := Finset.univ.filter (fun i : Fin k_A ↦ k_A - ω_A < i.val)
  set A_set := Finset.univ.filter (fun i : Fin k_A ↦ δ i = k_B + 1)
  set C_set := Finset.univ.filter (fun i : Fin k_A ↦ c i = k_B + 1)
  apply sum_delta_le_sum_rhoSeq_of_insert_last_budget hω_A_gt hω_A_lt hω_B_gt hω_B_lt
    δ c hc_val hδ_le_c hδ_anti hδ0 hlast_le
  change δ i_last + ∑ j ∈ V, δ j + A_set.card ≤
    perBlockBound ω_B k_B (δ i_last) (c i_last) + (ω_A - 1) * k_B
  have hnext_le_last : δ i_next ≤ δ i_last := hδ_anti i_last i_next (by simp [i_last, i_next])
  have hV_2b : ∑ j ∈ V, δ j ≤ (ω_A - 1) * (k_B - ω_B) := by
    rw [← h2b]
    exact hV_le_next
  have hlast_pos : 1 ≤ δ i_last := by omega
  have hk_split : (ω_A - 1) * (k_B - ω_B) + (ω_A - 1) * ω_B = (ω_A - 1) * k_B := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
  have h_prod_split : (ω_A - 1) * ω_B + ω_B = ω_A * ω_B := by
    calc
      (ω_A - 1) * ω_B + ω_B = ((ω_A - 1) + 1) * ω_B := by ring
      _ = ω_A * ω_B := by rw [show (ω_A - 1) + 1 = ω_A by omega]
  rcases hc_val i_last with hcl_kB | hcl_succ
  · have hpb :=
      perBlockBound_sub_ge_of_le (c_val := c i_last) (by omega) hlast_pos hlast_le (by omega)
    omega
  · have hpb :=
      perBlockBound_sub_ge_of_gt (c_val := c i_last) (by omega) hlast_pos hlast_le
    have hA_sub_C : A_set ⊆ C_set := filter_eq_succ_subset δ c hc_val hδ_le_c
    have hlast_not_A : i_last ∉ A_set := by
      simp only [A_set, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have h_ins_C : insert i_last A_set ⊆ C_set := by
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hiA
      · simp [C_set, hcl_succ]
      · exact hA_sub_C hiA
    have hα_succ_le_s : A_set.card + 1 ≤ s := by
      rw [← Finset.card_insert_of_notMem hlast_not_A]
      exact le_trans (Finset.card_le_card h_ins_C) hc_card
    omega

-- Saturation step in Case 2c(iii) of Appendix B (Equations `\label{eq:2crho_3}`,
-- `\label{eq:2crho_2}`): when `δ (k_A - ω_A) = δ (k_A - ω_A + 1) =
-- k_B - ω_B + 1` and `ω_A * ω_B - ω_A + lam2 ≤ A_set.card`, tie-breaking forces `c i = k_B` on
-- every active index with `δ i = k_B - ω_B + 1`, so `perBlockBound` saturates at `k_B` throughout
-- `{i | i.val ≤ k_A - ω_A}`.
private theorem perBlockBound_eq_kB_of_case2c_iii {k_A s ω_A ω_B k_B : ℕ}
    (hs_ω : s < ω_A * ω_B)
    (hω_A_gt : 1 < ω_A) (hω_A_lt : ω_A < k_A)
    (hω_B_gt : 1 < ω_B) (hω_B_lt : ω_B < k_B)
    (δ c : Fin k_A → ℕ)
    (hc_val : ∀ i : Fin k_A, c i = k_B ∨ c i = k_B + 1)
    (hc_card : (Finset.univ.filter (fun i : Fin k_A ↦ c i = k_B + 1)).card ≤ s)
    (hδ_le_c : ∀ i : Fin k_A, δ i ≤ c i)
    (hδ_anti : ∀ i j : Fin k_A, i ≤ j → δ j ≤ δ i)
    (hc_tie : ∀ i j : Fin k_A, i ≤ j → δ i = δ j → c i ≤ c j)
    (h2c_next : δ ⟨k_A - ω_A + 1, by omega⟩ = k_B - ω_B + 1)
    (h2c_last : δ ⟨k_A - ω_A, by omega⟩ = k_B - ω_B + 1)
    (h2ciii :
      ω_A * ω_B - ω_A +
        ((ω_A - 1) * (k_B - ω_B + 1) -
          ∑ j ∈ Finset.univ.filter (fun i : Fin k_A ↦ k_A - ω_A < i.val), δ j) ≤
        (Finset.univ.filter (fun i : Fin k_A ↦ δ i = k_B + 1)).card)
    {i : Fin k_A} (hi : i.val ≤ k_A - ω_A) :
    perBlockBound ω_B k_B (δ i) (c i) = k_B := by
  set i_last : Fin k_A := ⟨k_A - ω_A, by omega⟩
  set i_next : Fin k_A := ⟨k_A - ω_A + 1, by omega⟩
  set V := Finset.univ.filter (fun j : Fin k_A ↦ k_A - ω_A < j.val)
  set A_set := Finset.univ.filter (fun j : Fin k_A ↦ δ j = k_B + 1)
  set C_set := Finset.univ.filter (fun j : Fin k_A ↦ c j = k_B + 1)
  set lam2 := (ω_A - 1) * (k_B - ω_B + 1) - ∑ j ∈ V, δ j
  have hi_ge : k_B - ω_B + 1 ≤ δ i := by
    rw [← h2c_last]
    exact hδ_anti i i_last hi
  by_cases hi_gt : k_B - ω_B + 2 ≤ δ i
  · exact perBlockBound_eq_of_ge (by omega) hω_B_lt hi_gt
  · have hδi_eq : δ i = k_B - ω_B + 1 := by omega
    rcases hc_val i with hci_kB | hci_succ
    · exact perBlockBound_eq_of_eq_sub_add_one (by omega) hω_B_lt hδi_eq (by omega)
    · exfalso
      have hV_2c : ∑ j ∈ V, δ j ≤ (ω_A - 1) * (k_B - ω_B + 1) := by
        rw [← h2c_next]
        apply sum_filter_gt_sub_le_mul (by omega) (by omega) δ
        intro j hj
        exact hδ_anti i_next j (by simp only [Fin.le_iff_val_le_val, i_next]; omega)
      have hlam2_eq : ∑ j ∈ V, δ j + lam2 = (ω_A - 1) * (k_B - ω_B + 1) :=
        Nat.add_sub_of_le hV_2c
      set V_eq := V.filter (fun j : Fin k_A ↦ δ j = k_B - ω_B + 1)
      have hV_eq_sub_V : V_eq ⊆ V := Finset.filter_subset _ V
      have hV_card : V.card = ω_A - 1 := card_filter_val_gt_sub k_A ω_A (by omega) (by omega)
      have h_sum_V_eq : ∑ j ∈ V_eq, δ j = V_eq.card * (k_B - ω_B + 1) := by
        rw [Finset.sum_congr rfl (g := fun _ ↦ k_B - ω_B + 1) fun j hj ↦
          (Finset.mem_filter.mp hj).2, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
      have h_sum_V_sdiff : ∑ j ∈ V \ V_eq, δ j ≤ (ω_A - 1 - V_eq.card) * (k_B - ω_B) := by
        calc
          ∑ j ∈ V \ V_eq, δ j
            ≤ (V \ V_eq).card • (k_B - ω_B) := by
              refine Finset.sum_le_card_nsmul _ _ (k_B - ω_B) fun j hj ↦ ?_
              simp only [V_eq, Finset.mem_sdiff, Finset.mem_filter, not_and] at hj
              have hjV := (Finset.mem_filter.mp hj.1).2
              have h_le_next : i_next ≤ j := by
                simp only [Fin.le_iff_val_le_val, i_next]; omega
              have h_le_val : δ j ≤ k_B - ω_B + 1 := by
                rw [← h2c_next]; exact hδ_anti i_next j h_le_next
              have h_ne := hj.2 hj.1
              omega
          _ = (ω_A - 1 - V_eq.card) * (k_B - ω_B) := by
              have h_sdiff_eq := Finset.card_sdiff_add_card_eq_card hV_eq_sub_V
              rw [nsmul_eq_mul, Nat.cast_id, show (V \ V_eq).card = ω_A - 1 - V_eq.card by omega]
      have h_split_V : ∑ j ∈ V \ V_eq, δ j + ∑ j ∈ V_eq, δ j = ∑ j ∈ V, δ j :=
        Finset.sum_sdiff hV_eq_sub_V
      have hV_eq_le : V_eq.card ≤ ω_A - 1 := by
        rw [← hV_card]; exact Finset.card_le_card hV_eq_sub_V
      have h_alg_V :
          (ω_A - 1 - V_eq.card) * (k_B - ω_B) +
            V_eq.card * (k_B - ω_B + 1) + (ω_A - 1 - V_eq.card) =
              (ω_A - 1) * (k_B - ω_B + 1) := by
        have h1 : (ω_A - 1 - V_eq.card) + V_eq.card = ω_A - 1 := by omega
        calc
          (ω_A - 1 - V_eq.card) * (k_B - ω_B) +
              V_eq.card * (k_B - ω_B + 1) + (ω_A - 1 - V_eq.card)
            = ((ω_A - 1 - V_eq.card) + V_eq.card) * (k_B - ω_B + 1) := by ring
          _ = (ω_A - 1) * (k_B - ω_B + 1) := by rw [h1]
      have h_lambda_lower : ω_A - 1 - V_eq.card ≤ lam2 := by omega
      have hA_sub_C : A_set ⊆ C_set := filter_eq_succ_subset δ c hc_val hδ_le_c
      have hV_eq_sub_C : V_eq ⊆ C_set := by
        intro j hj
        simp only [V_eq, V, C_set, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        have hij : i ≤ j := by simp only [Fin.le_iff_val_le_val]; omega
        have h_tie := hc_tie i j hij (by omega)
        have hcj := hc_val j
        omega
      have hi_not_A : i ∉ A_set := by
        simp only [A_set, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      have hi_not_V_eq : i ∉ V_eq := by
        simp only [V_eq, V, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      have h_disj_A_V_eq : Disjoint A_set V_eq := by
        rw [Finset.disjoint_left]
        intro j hjA hjV
        simp only [A_set, V_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hjA hjV
        omega
      have h_disj_ins_V_eq : Disjoint (insert i A_set) V_eq :=
        Finset.disjoint_insert_left.mpr ⟨hi_not_V_eq, h_disj_A_V_eq⟩
      have h_union_sub_C : (insert i A_set) ∪ V_eq ⊆ C_set := by
        intro j hj
        rw [Finset.mem_union, Finset.mem_insert] at hj
        rcases hj with (rfl | hjA) | hjV
        · simp [C_set, hci_succ]
        · exact hA_sub_C hjA
        · exact hV_eq_sub_C hjV
      have h_union_card : A_set.card + 1 + V_eq.card ≤ s := by
        have h_c1 : ((insert i A_set) ∪ V_eq).card = A_set.card + 1 + V_eq.card := by
          rw [Finset.card_union_of_disjoint h_disj_ins_V_eq, Finset.card_insert_of_notMem hi_not_A]
        rw [← h_c1]
        exact le_trans (Finset.card_le_card h_union_sub_C) hc_card
      have h_prod_pos : ω_A ≤ ω_A * ω_B := by
        simpa only [mul_one] using Nat.mul_le_mul_left ω_A (by omega : 1 ≤ ω_B)
      omega

-- Case 2c of Appendix B (`\label{fig:case2}`, Subcases 2c(i), 2c(ii), and 2c(iii)):
-- `δ (k_A - ω_A) = δ (k_A - ω_A + 1) = k_B - ω_B + 1`.
private theorem sum_delta_le_sum_rhoSeq_case2c {k_A s ω_A ω_B k_B : ℕ}
    (hs_ω : s < ω_A * ω_B)
    (hω_A_gt : 1 < ω_A) (hω_A_lt : ω_A < k_A)
    (hω_B_gt : 1 < ω_B) (hω_B_lt : ω_B < k_B)
    (δ c : Fin k_A → ℕ)
    (hc_val : ∀ i : Fin k_A, c i = k_B ∨ c i = k_B + 1)
    (hc_card : (Finset.univ.filter (fun i : Fin k_A ↦ c i = k_B + 1)).card ≤ s)
    (hδ_le_c : ∀ i : Fin k_A, δ i ≤ c i)
    (hδ_anti : ∀ i j : Fin k_A, i ≤ j → δ j ≤ δ i)
    (hc_tie : ∀ i j : Fin k_A, i ≤ j → δ i = δ j → c i ≤ c j)
    (hsum_le : ∑ i : Fin k_A, δ i ≤ k_A * k_B)
    (hδ0 : δ ⟨0, by omega⟩ = k_B + 1)
    (hlast_le : δ ⟨k_A - ω_A, by omega⟩ ≤ k_B - ω_B + 1)
    (hV_le_next :
      ∑ j ∈ Finset.univ.filter (fun i : Fin k_A ↦ k_A - ω_A < i.val), δ j ≤
        (ω_A - 1) * δ ⟨k_A - ω_A + 1, by omega⟩)
    (h2c_next : δ ⟨k_A - ω_A + 1, by omega⟩ = k_B - ω_B + 1)
    (h2c_last : δ ⟨k_A - ω_A, by omega⟩ = k_B - ω_B + 1) :
    ∑ i : Fin k_A, δ i ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin k_A ↦ i.val ≤ k_A - ω_A),
        rhoSeq ω_A ω_B k_B δ c i := by
  set i_last : Fin k_A := ⟨k_A - ω_A, by omega⟩
  set V := Finset.univ.filter (fun i : Fin k_A ↦ k_A - ω_A < i.val)
  set A_set := Finset.univ.filter (fun i : Fin k_A ↦ δ i = k_B + 1)
  have hV_2c : ∑ j ∈ V, δ j ≤ (ω_A - 1) * (k_B - ω_B + 1) := by
    rw [← h2c_next]
    exact hV_le_next
  set lam2 := (ω_A - 1) * (k_B - ω_B + 1) - ∑ j ∈ V, δ j
  have hlam2_eq : ∑ j ∈ V, δ j + lam2 = (ω_A - 1) * (k_B - ω_B + 1) := Nat.add_sub_of_le hV_2c
  have hk_split_2c :
      (ω_A - 1) * (k_B - ω_B + 1) + (ω_A - 1) * (ω_B - 1) = (ω_A - 1) * k_B := by
    rw [← Nat.mul_add, show (k_B - ω_B + 1) + (ω_B - 1) = k_B by omega]
  have h_prod_split_2 : (ω_A - 1) * (ω_B - 1) + (ω_B - 1) + ω_A = ω_A * ω_B := by
    have h1 : (ω_A - 1) * (ω_B - 1) + (ω_B - 1) = ω_A * (ω_B - 1) := by
      calc
        (ω_A - 1) * (ω_B - 1) + (ω_B - 1) = (ω_A - 1 + 1) * (ω_B - 1) := by ring
        _ = ω_A * (ω_B - 1) := by rw [Nat.sub_add_cancel (by omega)]
    have h2 : ω_A * (ω_B - 1) + ω_A = ω_A * ω_B := by
      calc
        ω_A * (ω_B - 1) + ω_A = ω_A * (ω_B - 1 + 1) := by ring
        _ = ω_A * ω_B := by rw [Nat.sub_add_cancel (by omega)]
    rw [h1, h2]
  -- Subcase 2c(i): A_set.card ≤ (ω_A - 1) * (ω_B - 1) + lam2
  by_cases h2ci : A_set.card ≤ (ω_A - 1) * (ω_B - 1) + lam2
  · apply sum_delta_le_sum_rhoSeq_of_A_set_budget hω_A_gt hω_A_lt hω_B_gt hω_B_lt
      δ c hc_val hδ_le_c hδ_anti hδ0 hlast_le
    change ∑ j ∈ V, δ j + A_set.card ≤ (ω_A - 1) * k_B
    omega
  · -- Subcase 2c(ii): A_set.card + 1 ≤ ω_A * ω_B - ω_A + lam2
    by_cases h2cii : A_set.card + 1 ≤ ω_A * ω_B - ω_A + lam2
    · apply sum_delta_le_sum_rhoSeq_of_insert_last_budget hω_A_gt hω_A_lt hω_B_gt hω_B_lt
        δ c hc_val hδ_le_c hδ_anti hδ0 hlast_le
      change δ i_last + ∑ j ∈ V, δ j + A_set.card ≤
        perBlockBound ω_B k_B (δ i_last) (c i_last) + (ω_A - 1) * k_B
      have hlast_pos : 1 ≤ δ i_last := by omega
      have hpb := perBlockBound_sub_ge_of_gt (c_val := c i_last) (by omega) hlast_pos hlast_le
      omega
    · -- Subcase 2c(iii): ω_A * ω_B - ω_A + lam2 ≤ A_set.card
      have h2ciii : ω_A * ω_B - ω_A + lam2 ≤ A_set.card := by omega
      have h_sat_all :
          ∀ i : Fin k_A, i.val ≤ k_A - ω_A → perBlockBound ω_B k_B (δ i) (c i) = k_B :=
        fun i hi ↦ perBlockBound_eq_kB_of_case2c_iii hs_ω hω_A_gt hω_A_lt hω_B_gt hω_B_lt
          δ c hc_val hc_card hδ_le_c hδ_anti hc_tie h2c_next h2c_last h2ciii hi
      rw [sum_rhoSeq_eq_mul_of_perBlockBound_eq (by omega) (by omega) δ c h_sat_all]
      exact hsum_le

/-! ### Main Unknown-Count Bounds -/

/-- For rearranged worker-class counts `(δ, c)` on `Fin k_A` with class sizes `k_B` or `k_B + 1`,
at most `s` classes of size `k_B + 1` (`k_B ≤ k_A`, `s ≤ k_A`, `1 < ω_A < k_A`, `1 < ω_B < k_B`,
`ω_B ≤ ω_A`, `s < ω_A * ω_B`), non-increasing `δ`, tie-breaking placing smaller classes first, and
total count `∑ i, δ i ≤ k_A * k_B`, the active lower-bound sum over `i.val ≤ k_A - ω_A` satisfies
`∑ i : Fin k_A, δ i ≤ ∑ i ∈ {i | i.val ≤ k_A - ω_A}, rhoSeq ω_A ω_B k_B δ c i`. -/
theorem sum_delta_le_sum_rhoSeq {k_A k_B s ω_A ω_B : ℕ}
    (hk_AB : k_B ≤ k_A) (hs : s ≤ k_A)
    (hω_A_gt : 1 < ω_A) (hω_A_lt : ω_A < k_A)
    (hω_B_gt : 1 < ω_B) (hω_B_lt : ω_B < k_B)
    (hω_AB : ω_B ≤ ω_A) (hs_ω : s < ω_A * ω_B)
    (δ c : Fin k_A → ℕ)
    (hc_val : ∀ i : Fin k_A, c i = k_B ∨ c i = k_B + 1)
    (hc_card : (Finset.univ.filter (fun i : Fin k_A ↦ c i = k_B + 1)).card ≤ s)
    (hδ_le_c : ∀ i : Fin k_A, δ i ≤ c i)
    (hδ_anti : ∀ i j : Fin k_A, i ≤ j → δ j ≤ δ i)
    (hc_tie : ∀ i j : Fin k_A, i ≤ j → δ i = δ j → c i ≤ c j)
    (hsum_le : ∑ i : Fin k_A, δ i ≤ k_A * k_B) :
    ∑ i : Fin k_A, δ i ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin k_A ↦ i.val ≤ k_A - ω_A),
        rhoSeq ω_A ω_B k_B δ c i := by
  have hk_B : 3 ≤ k_B := by omega
  have hk_A : 3 ≤ k_A := le_trans hk_B hk_AB
  have hk_A_pos : 0 < k_A := Nat.lt_of_lt_of_le (by decide : 0 < 3) hk_A
  set i0 : Fin k_A := ⟨0, hk_A_pos⟩
  by_cases hCase1 : δ i0 ≤ k_B
  · exact sum_delta_le_sum_rhoSeq_case1 hω_A_gt hω_A_lt hω_B_gt δ c hδ_anti rfl hCase1
  · have hδ0 : δ i0 = k_B + 1 := by
      have h1 := hδ_le_c i0; have h2 := hc_val i0; omega
    set i_last : Fin k_A := ⟨k_A - ω_A, by omega⟩
    set i_next : Fin k_A := ⟨k_A - ω_A + 1, by omega⟩
    -- Saturation branch covering Case 2b(i), the `δ i_last ≥ k_B - ω_B + 2` branch of Case 2c,
    -- and Case 2d via `claim_difference_cover_b`.
    by_cases hlast_sat : k_B - ω_B + 2 ≤ δ i_last
    · refine claim_difference_cover_b (by omega) (le_of_lt hω_A_lt) (by omega) hω_B_lt δ c
        (fun i hi ↦ ?_) hsum_le
      exact le_trans hlast_sat (hδ_anti i i_last hi)
    · have hlast_le : δ i_last ≤ k_B - ω_B + 1 := by omega
      have hnext_le_last : δ i_next ≤ δ i_last :=
        hδ_anti i_last i_next (by simp [i_last, i_next])
      set A_set := Finset.univ.filter (fun i : Fin k_A ↦ δ i = k_B + 1)
      have hA_sub_C := filter_eq_succ_subset δ c hc_val hδ_le_c
      have hs_min : s ≤ min (ω_A * ω_B - 1) k_A := le_min (Nat.le_sub_one_of_lt hs_ω) hs
      have hα_le_min : A_set.card ≤ min (ω_A * ω_B - 1) k_A :=
        le_trans (le_trans (Finset.card_le_card hA_sub_C) hc_card) hs_min
      have hα_le_ω : A_set.card ≤ ω_A * ω_B - 1 := le_trans hα_le_min (min_le_left _ _)
      have hV_le_next :
          ∑ j ∈ Finset.univ.filter (fun i : Fin k_A ↦ k_A - ω_A < i.val), δ j ≤
            (ω_A - 1) * δ i_next := by
        apply sum_filter_gt_sub_le_mul (by omega) (le_of_lt hω_A_lt) δ
        intro j hj
        exact hδ_anti i_next j (by simp only [Fin.le_iff_val_le_val, i_next]; omega)
      by_cases h2a : δ i_next ≤ k_B - ω_B - 1
      · exact sum_delta_le_sum_rhoSeq_case2a hω_A_gt hω_A_lt hω_B_gt hω_B_lt hω_AB
          δ c hc_val hδ_le_c hδ_anti hδ0 hlast_le hα_le_ω hV_le_next h2a
      · by_cases h2b : δ i_next = k_B - ω_B
        · exact sum_delta_le_sum_rhoSeq_case2b_ii hs_ω hω_A_gt hω_A_lt hω_B_gt hω_B_lt
            δ c hc_val hc_card hδ_le_c hδ_anti hδ0 hlast_le hα_le_ω hV_le_next h2b
        · have h2c_next : δ i_next = k_B - ω_B + 1 := by omega
          have h2c_last : δ i_last = k_B - ω_B + 1 := by omega
          exact sum_delta_le_sum_rhoSeq_case2c hs_ω hω_A_gt hω_A_lt hω_B_gt hω_B_lt
            δ c hc_val hc_card hδ_le_c hδ_anti hc_tie hsum_le hδ0 hlast_le hV_le_next
            h2c_next h2c_last

/-- Weight-two rearranged unknown-count lower bound: for `3 ≤ k_B ≤ k_A`, `s ≤ 3`, and rearranged
worker-class counts `(δ, c)` on `Fin k_A` with class sizes `k_B` or `k_B + 1`, at most `s` classes
of size `k_B + 1`, and `∑ i, δ i ≤ k_A * k_B`, the active sum over `i.val ≤ k_A - 2` satisfies
`∑ i : Fin k_A, δ i ≤ ∑ i ∈ {i | i.val ≤ k_A - 2}, rhoSeq 2 2 k_B δ c i`. -/
theorem sum_delta_le_sum_rhoSeq_two {k_A k_B s : ℕ}
    (hk_B : 3 ≤ k_B) (hk_AB : k_B ≤ k_A) (hs : s ≤ 3)
    (δ c : Fin k_A → ℕ)
    (hc_val : ∀ i : Fin k_A, c i = k_B ∨ c i = k_B + 1)
    (hc_card : (Finset.univ.filter (fun i : Fin k_A ↦ c i = k_B + 1)).card ≤ s)
    (hδ_le_c : ∀ i : Fin k_A, δ i ≤ c i)
    (hδ_anti : ∀ i j : Fin k_A, i ≤ j → δ j ≤ δ i)
    (hc_tie : ∀ i j : Fin k_A, i ≤ j → δ i = δ j → c i ≤ c j)
    (hsum_le : ∑ i : Fin k_A, δ i ≤ k_A * k_B) :
    ∑ i : Fin k_A, δ i ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin k_A ↦ i.val ≤ k_A - 2),
        rhoSeq 2 2 k_B δ c i :=
  sum_delta_le_sum_rhoSeq hk_AB (by omega) (by decide) (by omega) (by decide) (by omega)
    (by decide) (by omega) δ c hc_val hc_card hδ_le_c hδ_anti hc_tie hsum_le

end Papers.arxiv_2301_12685
