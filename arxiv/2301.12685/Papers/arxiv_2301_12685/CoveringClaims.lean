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

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2301_12685.RearrangedClasses

import Mathlib.Tactic.Linarith

/-!
# Appendix B Covering Predicates, Claims 3--5, and Sharpness Counterexamples

This module formalizes Definition 2 and Claims 3, 4, and 5 of Appendix B of Anindya Bijoy Das,
Aditya Ramamoorthy, David J. Love, and Christopher G. Brinton, *"Distributed Matrix Computations
with Low-weight Encodings"* (`arXiv:2301.12685v3`), proved under standard Lean axioms.

## Main declarations

* `CoversItself`, `CoversDisjoint`, `coversDisjoint_strict_gt_witness`,
  `sum_delta_le_sum_rhoSeq_of_coversDisjoint`: self-covering and disjoint covering predicates,
  strict-inequality witness, and total-sum reduction.
* `claim_cover_itself`, `claim_cover_itself_zero`, `not_coversItself_of_pos_of_eq_succ`,
  `claim_cover_counterexample_n27`: Claim 3 and its counterexample when
  `δ_j = k_B + 1` at `1 ≤ j ≤ k_A - ω_A`.
* `claim_excess_nonneg`, `not_claim_excess_nonneg_of_lt`, `claim_excess_cover`, `claim_excess_eq6`:
  Claim 4, Remark 6 sharpness witness showing `ω_B ≤ ω_A` is sharp, and
  capped-prefix unconditional repair.
* `claim_difference_cover_a`, `claim_difference_cover_a_eq6`, `not_coversDisjoint_of_gt`,
  `claim_excess_difference_counterexample_n35`, `claim_difference_cover_b_coversDisjoint`,
  `claim_difference_cover_b`: Claim 5 and overlap counterexample.
* `alphaPrefixCount`, `kappaThreshold`, `claim_difference_cover_a_of_kappa`,
  `claim_difference_cover_a_eq6_of_kappa`, `claim_difference_cover_b_of_kappa`: canonical `α` and
  `κ` threshold definitions directly from `δ` (`appendix_new.tex`, lines 79, 105) and derived
  Claim 5(a)/(b) theorems.

## Source correspondence

* `\label{App:proof_no_of_unknowns}` (Definition 2) -> `CoversItself`, `CoversDisjoint`,
  `coversDisjoint_strict_gt_witness`, `sum_delta_le_sum_rhoSeq_of_coversDisjoint`.
* `\label{cl:cover}` (Claim 3) -> `claim_cover_itself`, `claim_cover_itself_zero`,
  `not_coversItself_of_pos_of_eq_succ`, `claim_cover_counterexample_n27`.
* `\label{cl:excess}` (Claim 4) -> `sum_rhoSeq_add_card_of_eq_succ`, `claim_excess_nonneg`,
  `not_claim_excess_nonneg_of_lt`, `claim_excess_cover`, `claim_excess_eq6`,
  `not_coversDisjoint_of_gt`, `claim_excess_difference_counterexample_n35`.
* `\label{cl:difference}` (Claim 5) -> `sum_rhoSeq_eq_mul_of_perBlockBound_eq`,
  `sum_rhoSeq_eq_mul_of_ge`, `claim_difference_cover_a`, `claim_difference_cover_a_eq6`,
  `claim_difference_cover_b_coversDisjoint`, `claim_difference_cover_b`,
  `alphaPrefixCount`, `kappaThreshold`, `claim_difference_cover_a_of_kappa`,
  `claim_difference_cover_a_eq6_of_kappa`, `claim_difference_cover_b_of_kappa`.

## Formalization Notes

* Claim 3 (`\label{cl:cover}`, `appendix_new.tex`, lines 62--68, `arXiv:2301.12685v3`) states
  without qualification on `\tilde{\delta}_j` that every `\tilde{\calM}_j` (`0 ≤ j ≤ k_A - ω_A`)
  covers itself (`\rho_j ≥ \tilde{\delta}_j`). At `j = 0`, `\rho_0 = \omega_A k_B ≥ k_B + 1` holds
  up to `k_B + 1` (`claim_cover_itself_zero`), whereas for `1 ≤ j ≤ k_A - ω_A` Equation
  `\label{eq:rhobigger}` caps `\rho_j` at `k_B`, giving `\rho_j = k_B < k_B + 1` whenever
  `\tilde{\delta}_j = k_B + 1` (`not_coversItself_of_pos_of_eq_succ`,
  `claim_cover_counterexample_n27`). Appendix B invokes Claim 3 only when `\tilde{\delta}_j ≤ k_B`
  (`claim_cover_itself`), so Lemma 1 and Theorem 2 hold unchanged.
* Claims 4 and 5(a) (`\label{cl:excess}` and `\label{cl:difference}`, `appendix_new.tex`, lines
  83--93 and 103--115, `arXiv:2301.12685v3`) set `\calU = \calU_{\alpha - 1}` without stating
  `\alpha ≤ k_A - \omega_A + 1`. When `k_A - \omega_A + 1 < \alpha ≤ k_A` (e.g.
  `(k_A, k_B, s, \omega_A, \omega_B) = (6, 5, 5, 4, 2)`, `\tilde{\delta} = [6, 6, 6, 6, 5, 0]`,
  `\alpha = 4 > 3`, `\kappa = 5 > 2`), `\calU_{\alpha - 1}` overlaps `\calV` at `k_A - \omega_A + 1`
  (`not_coversDisjoint_of_gt`, `claim_excess_difference_counterexample_n35`), whereas capping
  `\calU` to `\calU_{\min(\alpha - 1, k_A - \omega_A)}` establishes both `CoversDisjoint` and
  Equation `\label{eq:provehallfull}` unconditionally (`claim_excess_eq6`,
  `claim_difference_cover_a_eq6`).
* Definition 2 (`appendix_new.tex`, line 58, `arXiv:2301.12685v3`) displays `=` rather than `\geq`
  (`≤` in reversed order) in the disjoint-covering condition (`CoversDisjoint`; strict inequality
  `4 < 6` witnessed on Example 3 parameters in `coversDisjoint_strict_gt_witness`).
-/

public section

namespace Papers.arxiv_2301_12685

/-! ### Covering Predicates -/

/-- Rearranged class `i` covers itself when `δ i ≤ rhoSeq ω_A ω_B k_B δ c i`. -/
def CoversItself {k_A : ℕ} (ω_A ω_B k_B : ℕ) (δ c : Fin k_A → ℕ) (i : Fin k_A) : Prop :=
  δ i ≤ rhoSeq ω_A ω_B k_B δ c i

/-- Propositional equality expanding `CoversItself`. -/
theorem coversItself_def {k_A : ℕ} (ω_A ω_B k_B : ℕ) (δ c : Fin k_A → ℕ) (i : Fin k_A) :
    CoversItself ω_A ω_B k_B δ c i = (δ i ≤ rhoSeq ω_A ω_B k_B δ c i) := by rfl

/-- Equivalence characterizing `CoversItself` as `δ i ≤ rhoSeq ω_A ω_B k_B δ c i`. -/
@[simp, grind =]
theorem coversItself_iff {k_A ω_A ω_B k_B : ℕ} {δ c : Fin k_A → ℕ} {i : Fin k_A} :
    CoversItself ω_A ω_B k_B δ c i ↔ δ i ≤ rhoSeq ω_A ω_B k_B δ c i := by rfl

/-- Disjoint covering: `Disjoint U V` and `∑ i ∈ U, δ i + ∑ j ∈ V, δ j ≤ ∑ i ∈ U, rhoSeq`. -/
def CoversDisjoint {k_A : ℕ} (ω_A ω_B k_B : ℕ) (δ c : Fin k_A → ℕ)
    (U V : Finset (Fin k_A)) : Prop :=
  Disjoint U V ∧ ∑ i ∈ U, δ i + ∑ j ∈ V, δ j ≤ ∑ i ∈ U, rhoSeq ω_A ω_B k_B δ c i

/-- Propositional equality expanding `CoversDisjoint`. -/
theorem coversDisjoint_def {k_A : ℕ} (ω_A ω_B k_B : ℕ) (δ c : Fin k_A → ℕ)
    (U V : Finset (Fin k_A)) :
    CoversDisjoint ω_A ω_B k_B δ c U V =
      (Disjoint U V ∧ ∑ i ∈ U, δ i + ∑ j ∈ V, δ j ≤ ∑ i ∈ U, rhoSeq ω_A ω_B k_B δ c i) := by rfl

/-- Equivalence characterizing `CoversDisjoint` via disjointness and the sum inequality. -/
@[simp, grind =]
theorem coversDisjoint_iff {k_A ω_A ω_B k_B : ℕ} {δ c : Fin k_A → ℕ}
    {U V : Finset (Fin k_A)} : CoversDisjoint ω_A ω_B k_B δ c U V ↔
      Disjoint U V ∧ ∑ i ∈ U, δ i + ∑ j ∈ V, δ j ≤ ∑ i ∈ U, rhoSeq ω_A ω_B k_B δ c i := by rfl

/-- Rearranged witness on `(k_A, k_B, ω_A, ω_B) = (6, 4, 2, 2)` (`δ = ![2, 2, 2, 2, 2, 2]`,
`c = ![4, 4, 4, 5, 5, 5]`, total `12 ≤ 24`) where `{0}` covers itself and `{5}` with `4 < 6`. -/
theorem coversDisjoint_strict_gt_witness :
    let δ : Fin 6 → ℕ := ![2, 2, 2, 2, 2, 2]
    let c : Fin 6 → ℕ := ![4, 4, 4, 5, 5, 5]
    (∀ i : Fin 6, c i = 4 ∨ c i = 4 + 1) ∧
      (Finset.univ.filter (fun i : Fin 6 ↦ c i = 4 + 1)).card ≤ 3 ∧ (∀ i : Fin 6, δ i ≤ c i) ∧
      (∀ i j : Fin 6, i ≤ j → δ j ≤ δ i) ∧ (∀ i j : Fin 6, i ≤ j → δ i = δ j → c i ≤ c j) ∧
      (∑ i : Fin 6, δ i ≤ 6 * 4) ∧ CoversDisjoint 2 2 4 δ c {0} {5} ∧
      ∑ i ∈ ({0} : Finset (Fin 6)), δ i + ∑ j ∈ ({5} : Finset (Fin 6)), δ j = 4 ∧
      ∑ i ∈ ({0} : Finset (Fin 6)), rhoSeq 2 2 4 δ c i = 6 ∧
      ∑ i ∈ ({0} : Finset (Fin 6)), δ i + ∑ j ∈ ({5} : Finset (Fin 6)), δ j <
        ∑ i ∈ ({0} : Finset (Fin 6)), rhoSeq 2 2 4 δ c i ∧
      ∑ i ∈ ({0} : Finset (Fin 6)), δ i + ∑ j ∈ ({5} : Finset (Fin 6)), δ j ≠
        ∑ i ∈ ({0} : Finset (Fin 6)), rhoSeq 2 2 4 δ c i := by
  dsimp only
  simp only [coversDisjoint_iff, rhoSeq_def, rhoZero_def, rhoStep_def, perBlockBound_def]
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ⟨by decide, by decide⟩,
    by decide, by decide, by decide, by decide⟩

/-- Partitioning reduction: if `U ⊆ {i | i.val ≤ k_A - ω_A}` covers itself together with
`V = {i | k_A - ω_A < i.val}` and every remaining index in `{i | i.val ≤ k_A - ω_A} \ U` covers
itself, then `∑ i, δ i ≤ ∑_{i.val ≤ k_A - ω_A} rhoSeq ω_A ω_B k_B δ c i`. -/
theorem sum_delta_le_sum_rhoSeq_of_coversDisjoint {k_A ω_A ω_B k_B : ℕ}
    (δ c : Fin k_A → ℕ) (U V : Finset (Fin k_A))
    (hU : U ⊆ Finset.univ.filter (fun i : Fin k_A ↦ i.val ≤ k_A - ω_A))
    (hV : V = Finset.univ.filter (fun i : Fin k_A ↦ k_A - ω_A < i.val))
    (hUV : CoversDisjoint ω_A ω_B k_B δ c U V)
    (hrest : ∀ i ∈ (Finset.univ.filter (fun i : Fin k_A ↦ i.val ≤ k_A - ω_A)) \ U,
      CoversItself ω_A ω_B k_B δ c i) :
    ∑ i : Fin k_A, δ i ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin k_A ↦ i.val ≤ k_A - ω_A),
        rhoSeq ω_A ω_B k_B δ c i := by
  set W := Finset.univ.filter (fun i : Fin k_A ↦ i.val ≤ k_A - ω_A)
  have h_split_univ : ∑ i ∈ W, δ i + ∑ j ∈ V, δ j = ∑ i : Fin k_A, δ i := by
    rw [hV]
    simpa only [W, not_le] using
      Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k_A ↦ i.val ≤ k_A - ω_A) δ
  have h_split_W_delta : ∑ i ∈ W \ U, δ i + ∑ i ∈ U, δ i = ∑ i ∈ W, δ i := Finset.sum_sdiff hU
  have h_split_W_rho :
      ∑ i ∈ W \ U, rhoSeq ω_A ω_B k_B δ c i + ∑ i ∈ U, rhoSeq ω_A ω_B k_B δ c i =
        ∑ i ∈ W, rhoSeq ω_A ω_B k_B δ c i := Finset.sum_sdiff hU
  have h_rest_sum : ∑ i ∈ W \ U, δ i ≤ ∑ i ∈ W \ U, rhoSeq ω_A ω_B k_B δ c i :=
    Finset.sum_le_sum hrest
  have h_UV_sum := hUV.2
  omega

/-! ### Covering Claims -/

/-- Every active rearranged class `i.val ≤ k_A - ω_A` with `δ i ≤ k_B` covers itself (`1 ≤ ω_A`,
`2 ≤ ω_B`). -/
theorem claim_cover_itself {k_A ω_A ω_B k_B : ℕ}
    (hω_A : 1 ≤ ω_A) (hω_B : 2 ≤ ω_B) (δ c : Fin k_A → ℕ) {i : Fin k_A}
    (hi : i.val ≤ k_A - ω_A) (hδ : δ i ≤ k_B) : CoversItself ω_A ω_B k_B δ c i := by
  rw [coversItself_iff, rhoSeq_eq_ite_mul_perBlockBound ω_A ω_B k_B δ c hi]
  have hpb : δ i ≤ perBlockBound ω_B k_B (δ i) (c i) := le_perBlockBound_of_le hω_B hδ
  have hcoef : 1 ≤ (if i.val = 0 then ω_A else 1) := by split_ifs <;> omega
  simpa only [one_mul] using Nat.mul_le_mul hcoef hpb

/-- At index `i.val = 0`, the initial class covers itself for all `δ i ≤ k_B + 1` when `2 ≤ ω_A`
and `2 ≤ ω_B ≤ k_B`. -/
theorem claim_cover_itself_zero {k_A ω_A ω_B k_B : ℕ}
    (hω_A : 2 ≤ ω_A) (hω_B : 2 ≤ ω_B) (hω_k : ω_B ≤ k_B)
    (δ c : Fin k_A → ℕ) {i : Fin k_A} (hi : i.val = 0) (hδ : δ i ≤ k_B + 1) :
    CoversItself ω_A ω_B k_B δ c i := by
  by_cases hle : δ i ≤ k_B
  · exact claim_cover_itself (by omega) hω_B δ c (by omega) hle
  · rw [coversItself_iff, rhoSeq_zero ω_A ω_B k_B δ c hi, rhoZero_def]
    have hpb : perBlockBound ω_B k_B (δ i) (c i) = k_B := by
      rw [perBlockBound_def]; split_ifs <;> omega
    rw [hpb]; have := Nat.mul_le_mul_right k_B hω_A; omega

/-- At any positive active index `0 < i.val ≤ k_A - ω_A` with `δ i = k_B + 1` (`2 ≤ ω_B < k_B`),
`rhoSeq` equals `k_B`, so `CoversItself ω_A ω_B k_B δ c i` fails. -/
theorem not_coversItself_of_pos_of_eq_succ {k_A ω_A ω_B k_B : ℕ}
    (hω_B : 2 ≤ ω_B) (hω_k : ω_B < k_B) (δ c : Fin k_A → ℕ) {i : Fin k_A}
    (hi_pos : 0 < i.val) (hi_le : i.val ≤ k_A - ω_A) (hδ : δ i = k_B + 1) :
    ¬ CoversItself ω_A ω_B k_B δ c i := by
  rw [coversItself_iff, rhoSeq_of_pos_of_le ω_A ω_B k_B δ c hi_pos hi_le, rhoStep_def,
    perBlockBound_eq_of_ge hω_B hω_k (by omega), hδ]
  omega

/-- Rearranged witness on `(k_A, k_B, s, ω_A, ω_B) = (6, 4, 3, 2, 2)` (`δ = (5, 5, 4, 4, 3, 3)`,
`c = (5, 5, 4, 4, 4, 5)`) with `rhoSeq 2 2 4 δ c 1 = 4 < 5 = δ 1` while `∑ δ ≤ ∑_{i ≤ 4} rhoSeq`. -/
theorem claim_cover_counterexample_n27 :
    let δ : Fin 6 → ℕ := fun i ↦ if i.val ≤ 1 then 5 else if i.val ≤ 3 then 4 else 3
    let c : Fin 6 → ℕ := fun i ↦ if i.val ≤ 1 ∨ i.val = 5 then 5 else 4
    (∀ i : Fin 6, c i = 4 ∨ c i = 4 + 1) ∧
      (Finset.univ.filter (fun i : Fin 6 ↦ c i = 4 + 1)).card ≤ 3 ∧ (∀ i : Fin 6, δ i ≤ c i) ∧
      (∀ i j : Fin 6, i ≤ j → δ j ≤ δ i) ∧ (∀ i j : Fin 6, i ≤ j → δ i = δ j → c i ≤ c j) ∧
      (∑ i : Fin 6, δ i = 6 * 4) ∧ ((1 : Fin 6).val ≤ 6 - 2) ∧ rhoSeq 2 2 4 δ c 1 = 4 ∧
      δ 1 = 5 ∧ ¬ CoversItself 2 2 4 δ c 1 ∧
      (∑ i : Fin 6, δ i ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin 6 ↦ i.val ≤ 6 - 2), rhoSeq 2 2 4 δ c i) := by
  dsimp only
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by simp only [rhoSeq_def, rhoZero_def, rhoStep_def, perBlockBound_def]; decide,
    by decide, ?_,
    by simp only [rhoSeq_def, rhoZero_def, rhoStep_def, perBlockBound_def]; decide⟩
  exact not_coversItself_of_pos_of_eq_succ (ω_A := 2) (ω_B := 2) (k_B := 4) (by decide) (by decide)
    (fun i : Fin 6 ↦ if i.val ≤ 1 then 5 else if i.val ≤ 3 then 4 else 3)
    (fun i : Fin 6 ↦ if i.val ≤ 1 ∨ i.val = 5 then 5 else 4) (i := (1 : Fin 6))
    (by decide) (by decide) rfl

private theorem sum_rhoSeq_erase_eq_mul {k_A ω_A ω_B k_B : ℕ}
    (δ c : Fin k_A → ℕ) (S : Finset (Fin k_A))
    (hS_sub : S ⊆ Finset.univ.filter (fun i : Fin k_A ↦ i.val ≤ k_A - ω_A))
    {i0 : Fin k_A} (hi0 : i0.val = 0) (h0 : i0 ∈ S)
    (hpb : ∀ i ∈ S.erase i0, perBlockBound ω_B k_B (δ i) (c i) = k_B) :
    ∑ i ∈ S.erase i0, rhoSeq ω_A ω_B k_B δ c i = (S.card - 1) * k_B := by
  trans ∑ _ ∈ S.erase i0, k_B
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_mem := Finset.mem_erase.mp hi
    have hi_pos : 0 < i.val :=
      Nat.pos_of_ne_zero fun hval ↦ hi_mem.1 (Fin.ext (hval.trans hi0.symm))
    have hi_le : i.val ≤ k_A - ω_A := (Finset.mem_filter.mp (hS_sub hi_mem.2)).2
    rw [rhoSeq_of_pos_of_le ω_A ω_B k_B δ c hi_pos hi_le, rhoStep_def, hpb i hi]
  · rw [Finset.sum_const, Finset.card_erase_of_mem h0]; rfl

/-- Exact excess identity for any active subset `U ⊆ {i | i.val ≤ k_A - ω_A}` containing an element
`i0` with `i0.val = 0` on which `δ i = k_B + 1`:
`∑ i ∈ U, rhoSeq ω_A ω_B k_B δ c i + U.card = ∑ i ∈ U, δ i + (ω_A - 1) * k_B`. -/
theorem sum_rhoSeq_add_card_of_eq_succ {k_A ω_A ω_B k_B : ℕ}
    (hω_A : 1 ≤ ω_A) (hω_B : 2 ≤ ω_B) (hω_k : ω_B < k_B)
    (δ c : Fin k_A → ℕ) (U : Finset (Fin k_A))
    (hU_sub : U ⊆ Finset.univ.filter (fun i : Fin k_A ↦ i.val ≤ k_A - ω_A))
    {i0 : Fin k_A} (hi0 : i0.val = 0) (h0 : i0 ∈ U) (hδ_U : ∀ i ∈ U, δ i = k_B + 1) :
    ∑ i ∈ U, rhoSeq ω_A ω_B k_B δ c i + U.card = ∑ i ∈ U, δ i + (ω_A - 1) * k_B := by
  have h_rho_i0 : rhoSeq ω_A ω_B k_B δ c i0 = ω_A * k_B := by
    rw [rhoSeq_zero ω_A ω_B k_B δ c hi0, rhoZero_def,
      perBlockBound_eq_of_ge hω_B hω_k (by have := hδ_U i0 h0; omega)]
  have h_rho_erase : ∑ i ∈ U.erase i0, rhoSeq ω_A ω_B k_B δ c i = (U.card - 1) * k_B :=
    sum_rhoSeq_erase_eq_mul δ c U hU_sub hi0 h0 fun i hi ↦
      perBlockBound_eq_of_ge hω_B hω_k (by have := hδ_U i (Finset.mem_of_mem_erase hi); omega)
  have h_sum_rho : ∑ i ∈ U, rhoSeq ω_A ω_B k_B δ c i = (U.card - 1) * k_B + ω_A * k_B := by
    rw [← Finset.sum_erase_add _ _ h0, h_rho_erase, h_rho_i0]
  have h_sum_delta : ∑ i ∈ U, δ i = U.card * (k_B + 1) := by
    rw [Finset.sum_congr rfl (g := fun _ ↦ k_B + 1) fun i hi ↦ hδ_U i hi, Finset.sum_const]
    rfl
  have h1 : (U.card - 1) * k_B + k_B = U.card * k_B := by
    rw [← Nat.add_one_mul, Nat.sub_add_cancel (Finset.one_le_card.mpr ⟨i0, h0⟩)]
  have h2 : (ω_A - 1) * k_B + k_B = ω_A * k_B := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hω_A]
  have h3 : U.card * (k_B + 1) = U.card * k_B + U.card := Nat.mul_succ _ _
  omega

/-- Non-negativity of the excess budget `(ω_A - 1) * k_B - α`: whenever `2 ≤ ω_B ≤ ω_A`,
`ω_B < k_B`, and `α ≤ ω_A * ω_B - 1`, one has `α ≤ (ω_A - 1) * k_B`. -/
theorem claim_excess_nonneg {ω_A ω_B k_B α : ℕ}
    (hω_B : 2 ≤ ω_B) (hω_AB : ω_B ≤ ω_A) (hω_k : ω_B < k_B) (hα : α ≤ ω_A * ω_B - 1) :
    α ≤ (ω_A - 1) * k_B := by
  set b := ω_B - 2; set a := ω_A - ω_B; set d := k_B - ω_B - 1
  have h_ineq : (a + b + 2) * (b + 2) ≤ (a + b + 1) * (d + b + 3) + 1 := by nlinarith
  have h_lhs : ω_A * ω_B = (a + b + 2) * (b + 2) := by
    rw [show ω_A = a + b + 2 by omega, show ω_B = b + 2 by omega]
  have h_rhs : (ω_A - 1) * k_B = (a + b + 1) * (d + b + 3) := by
    rw [show ω_A - 1 = a + b + 1 by omega, show k_B = d + b + 3 by omega]
  omega

/-- Sharpness of `ω_B ≤ ω_A` in Claim 4 (`claim_excess_nonneg`): on valid parameters
`(k_A, k_B, s, ω_A, ω_B, α) = (8, 5, 7, 2, 4, 7)` where `ω_A < ω_B`, `α ≤ ω_A * ω_B - 1` holds yet
`(ω_A - 1) * k_B = 5 < 7 = α`. -/
theorem not_claim_excess_nonneg_of_lt :
    let k_A := 8; let k_B := 5; let s := 7; let ω_A := 2; let ω_B := 4; let α := 7
    k_B ≤ k_A ∧ s ≤ k_A ∧ 1 < ω_A ∧ ω_A < k_A ∧ 1 < ω_B ∧ ω_B < k_B ∧ s < ω_A * ω_B ∧
      α ≤ ω_A * ω_B - 1 ∧ ω_A < ω_B ∧ ¬ (α ≤ (ω_A - 1) * k_B) := by
  decide

private lemma coversDisjoint_of_sum_V_le {k_A ω_A ω_B k_B α : ℕ}
    (hω_A : 1 ≤ ω_A) (hω_A_le : ω_A ≤ k_A) (hω_B : 2 ≤ ω_B) (hω_k : ω_B < k_B)
    (hα_pos : 1 ≤ α) (hα_le : α ≤ k_A - ω_A + 1) (hα_budget : α ≤ (ω_A - 1) * k_B)
    (δ c : Fin k_A → ℕ) (hδ_α : ∀ i : Fin k_A, i.val < α → δ i = k_B + 1)
    (hsum_V : ∑ j ∈ Finset.univ.filter (fun i : Fin k_A ↦ k_A - ω_A < i.val), δ j ≤
      (ω_A - 1) * k_B - α) :
    CoversDisjoint ω_A ω_B k_B δ c
      (Finset.univ.filter (fun i : Fin k_A ↦ i.val < α))
      (Finset.univ.filter (fun i : Fin k_A ↦ k_A - ω_A < i.val)) := by
  have hk_A_pos : 0 < k_A := by omega
  set U := Finset.univ.filter (fun i : Fin k_A ↦ i.val < α)
  set V := Finset.univ.filter (fun i : Fin k_A ↦ k_A - ω_A < i.val)
  have hU_sub : U ⊆ Finset.univ.filter (fun i : Fin k_A ↦ i.val ≤ k_A - ω_A) := by
    intro i hi; simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega
  have h_disj : Disjoint U V := by rw [Finset.disjoint_filter]; intro _ _ _ _; omega
  have h0 : (⟨0, hk_A_pos⟩ : Fin k_A) ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα_pos⟩
  have hδ_U : ∀ i ∈ U, δ i = k_B + 1 := fun i hi ↦ hδ_α i (Finset.mem_filter.mp hi).2
  have h_id := sum_rhoSeq_add_card_of_eq_succ hω_A hω_B hω_k δ c U hU_sub rfl h0 hδ_U
  rw [card_filter_val_lt k_A α (by omega)] at h_id
  have hV_le : ∑ j ∈ V, δ j ≤ (ω_A - 1) * k_B - α := hsum_V
  exact ⟨h_disj, by omega⟩

/-- Excess-budget covering theorem: if `2 ≤ ω_B ≤ ω_A ≤ k_A`, `ω_B < k_B`,
`1 ≤ α ≤ ω_A * ω_B - 1`, `α ≤ k_A - ω_A + 1`, `δ i = k_B + 1` for `i.val < α`, and the tail sum
over `k_A - ω_A < i.val` is at most `(ω_A - 1) * k_B - α`, then `{i | i.val < α}` covers itself
and `{i | k_A - ω_A < i.val}`. -/
theorem claim_excess_cover {k_A ω_A ω_B k_B α : ℕ}
    (hω_A_le : ω_A ≤ k_A) (hω_B : 2 ≤ ω_B) (hω_AB : ω_B ≤ ω_A) (hω_k : ω_B < k_B)
    (hα_pos : 1 ≤ α) (hα_ω : α ≤ ω_A * ω_B - 1) (hα_le : α ≤ k_A - ω_A + 1)
    (δ c : Fin k_A → ℕ) (hδ_α : ∀ i : Fin k_A, i.val < α → δ i = k_B + 1)
    (hsum_V : ∑ j ∈ Finset.univ.filter (fun i : Fin k_A ↦ k_A - ω_A < i.val), δ j ≤
      (ω_A - 1) * k_B - α) :
    CoversDisjoint ω_A ω_B k_B δ c
      (Finset.univ.filter (fun i : Fin k_A ↦ i.val < α))
      (Finset.univ.filter (fun i : Fin k_A ↦ k_A - ω_A < i.val)) :=
  coversDisjoint_of_sum_V_le (by omega) hω_A_le hω_B hω_k hα_pos hα_le
    (claim_excess_nonneg hω_B hω_AB hω_k hα_ω) δ c hδ_α hsum_V

/-- Saturation identity: when `perBlockBound ω_B k_B (δ i) (c i) = k_B` for all
`i.val ≤ k_A - ω_A`, the active sum of `rhoSeq` equals `k_A * k_B`. -/
theorem sum_rhoSeq_eq_mul_of_perBlockBound_eq {k_A ω_A ω_B k_B : ℕ}
    (hω_A : 1 ≤ ω_A) (hω_A_le : ω_A ≤ k_A) (δ c : Fin k_A → ℕ)
    (hpb : ∀ i : Fin k_A, i.val ≤ k_A - ω_A → perBlockBound ω_B k_B (δ i) (c i) = k_B) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin k_A ↦ i.val ≤ k_A - ω_A),
      rhoSeq ω_A ω_B k_B δ c i = k_A * k_B := by
  have hk_A_pos : 0 < k_A := by omega
  set W := Finset.univ.filter (fun i : Fin k_A ↦ i.val ≤ k_A - ω_A)
  set i0 : Fin k_A := ⟨0, hk_A_pos⟩
  have hi0 : i0 ∈ W := by simp [W, i0]
  have h_rho_i0 : rhoSeq ω_A ω_B k_B δ c i0 = ω_A * k_B := by
    rw [rhoSeq_zero ω_A ω_B k_B δ c rfl, rhoZero_def, hpb i0 (by simp [i0])]
  have h_rho_erase : ∑ i ∈ W.erase i0, rhoSeq ω_A ω_B k_B δ c i = (k_A - ω_A) * k_B := by
    rw [sum_rhoSeq_erase_eq_mul δ c W (Finset.Subset.refl W) rfl hi0
      (fun i hi ↦ hpb i (Finset.mem_filter.mp (Finset.mem_of_mem_erase hi)).2),
      card_filter_val_le k_A (k_A - ω_A) (by omega), Nat.add_sub_cancel]
  rw [← Finset.sum_erase_add _ _ hi0, h_rho_erase, h_rho_i0, ← Nat.add_mul,
    Nat.sub_add_cancel hω_A_le]

/-- Saturation identity when `k_B - ω_B + 2 ≤ δ i` for every `i.val ≤ k_A - ω_A`: the active sum
of `rhoSeq` equals `k_A * k_B`. -/
theorem sum_rhoSeq_eq_mul_of_ge {k_A ω_A ω_B k_B : ℕ}
    (hω_A : 1 ≤ ω_A) (hω_A_le : ω_A ≤ k_A) (hω_B : 2 ≤ ω_B) (hω_k : ω_B < k_B)
    (δ c : Fin k_A → ℕ)
    (hδ_ge : ∀ i : Fin k_A, i.val ≤ k_A - ω_A → k_B - ω_B + 2 ≤ δ i) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin k_A ↦ i.val ≤ k_A - ω_A),
      rhoSeq ω_A ω_B k_B δ c i = k_A * k_B :=
  sum_rhoSeq_eq_mul_of_perBlockBound_eq hω_A hω_A_le δ c fun i hi ↦
    perBlockBound_eq_of_ge hω_B hω_k (hδ_ge i hi)

/-- Unconditional excess-budget covering and total-sum bound: without assuming
`α ≤ k_A - ω_A + 1`, the capped prefix `{i | i.val < min α (k_A - ω_A + 1)}` covers itself and
`{i | k_A - ω_A < i.val}`, and `∑ i, δ i ≤ ∑_{i.val ≤ k_A - ω_A} rhoSeq ω_A ω_B k_B δ c i`. -/
theorem claim_excess_eq6 {k_A ω_A ω_B k_B α : ℕ}
    (hω_A_le : ω_A ≤ k_A) (hω_B : 2 ≤ ω_B) (hω_AB : ω_B ≤ ω_A) (hω_k : ω_B < k_B)
    (hα_pos : 1 ≤ α) (hα_ω : α ≤ ω_A * ω_B - 1) (δ c : Fin k_A → ℕ)
    (hδ_α : ∀ i : Fin k_A, i.val < α → δ i = k_B + 1)
    (hδ_rest : ∀ i : Fin k_A, α ≤ i.val → i.val ≤ k_A - ω_A → δ i ≤ k_B)
    (hsum_V : ∑ j ∈ Finset.univ.filter (fun i : Fin k_A ↦ k_A - ω_A < i.val), δ j ≤
      (ω_A - 1) * k_B - α) :
    CoversDisjoint ω_A ω_B k_B δ c
        (Finset.univ.filter (fun i : Fin k_A ↦ i.val < min α (k_A - ω_A + 1)))
        (Finset.univ.filter (fun i : Fin k_A ↦ k_A - ω_A < i.val)) ∧
      ∑ i : Fin k_A, δ i ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin k_A ↦ i.val ≤ k_A - ω_A),
          rhoSeq ω_A ω_B k_B δ c i := by
  have hcov : CoversDisjoint ω_A ω_B k_B δ c
      (Finset.univ.filter (fun i : Fin k_A ↦ i.val < min α (k_A - ω_A + 1)))
      (Finset.univ.filter (fun i : Fin k_A ↦ k_A - ω_A < i.val)) := by
    by_cases hα_le : α ≤ k_A - ω_A + 1
    · simpa only [Nat.min_eq_left hα_le] using
        claim_excess_cover hω_A_le hω_B hω_AB hω_k hα_pos hα_ω hα_le δ c hδ_α hsum_V
    · have hmin : min α (k_A - ω_A + 1) = k_A - ω_A + 1 := Nat.min_eq_right (by omega)
      have hfilt : Finset.univ.filter (fun i : Fin k_A ↦ i.val < min α (k_A - ω_A + 1)) =
          Finset.univ.filter (fun i : Fin k_A ↦ i.val ≤ k_A - ω_A) := by
        ext i; simp only [hmin, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hfilt]; refine ⟨by rw [Finset.disjoint_filter]; intro _ _ _ _; omega, ?_⟩
      have hW_rho := sum_rhoSeq_eq_mul_of_ge (by omega) hω_A_le hω_B hω_k δ c fun i hi ↦ by
        have := hδ_α i (by omega); omega
      have hW_δ : ∑ i ∈ Finset.univ.filter (fun i : Fin k_A ↦ i.val ≤ k_A - ω_A), δ i =
          (k_A - ω_A + 1) * k_B + (k_A - ω_A + 1) := by
        rw [Finset.sum_congr rfl (g := fun _ ↦ k_B + 1) fun i hi ↦
          hδ_α i (by have := (Finset.mem_filter.mp hi).2; omega),
          Finset.sum_const, card_filter_val_le k_A (k_A - ω_A) (by omega)]
        exact Nat.mul_succ _ _
      have hmul : (k_A - ω_A + 1) * k_B + (ω_A - 1) * k_B = k_A * k_B := by
        rw [← Nat.add_mul, show k_A - ω_A + 1 + (ω_A - 1) = k_A by omega]
      have hbud := claim_excess_nonneg hω_B hω_AB hω_k hα_ω
      omega
  refine ⟨hcov, sum_delta_le_sum_rhoSeq_of_coversDisjoint δ c _ _ (fun i hi ↦ ?_) rfl hcov
    fun i hi ↦ ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega
  · simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    exact claim_cover_itself (by omega) hω_B δ c hi.1 (hδ_rest i (by omega) hi.1)

/-- Difference-covering theorem when no active class drops below `k_B`: if `δ i = k_B + 1` for
`i.val < α`, `δ i = k_B` for `α ≤ i.val ≤ k_A - ω_A`, and `∑ i, δ i ≤ k_A * k_B`, then
`{i | i.val < α}` covers itself and `{i | k_A - ω_A < i.val}` when `α ≤ k_A - ω_A + 1`. -/
theorem claim_difference_cover_a {k_A ω_A ω_B k_B α : ℕ}
    (hω_A : 1 ≤ ω_A) (hω_A_le : ω_A ≤ k_A) (hω_B : 2 ≤ ω_B) (hω_k : ω_B < k_B)
    (hα_pos : 1 ≤ α) (hα_le : α ≤ k_A - ω_A + 1)
    (δ c : Fin k_A → ℕ)
    (hδ_α : ∀ i : Fin k_A, i.val < α → δ i = k_B + 1)
    (hδ_mid : ∀ i : Fin k_A, α ≤ i.val → i.val ≤ k_A - ω_A → δ i = k_B)
    (hsum_le : ∑ i : Fin k_A, δ i ≤ k_A * k_B) :
    CoversDisjoint ω_A ω_B k_B δ c
      (Finset.univ.filter (fun i : Fin k_A ↦ i.val < α))
      (Finset.univ.filter (fun i : Fin k_A ↦ k_A - ω_A < i.val)) := by
  set W := Finset.univ.filter (fun i : Fin k_A ↦ i.val ≤ k_A - ω_A)
  set U := Finset.univ.filter (fun i : Fin k_A ↦ i.val < α)
  set V := Finset.univ.filter (fun i : Fin k_A ↦ k_A - ω_A < i.val)
  have hU_sub : U ⊆ W := by
    intro i hi; simp only [U, W, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega
  have h_split_univ : ∑ i ∈ W, δ i + ∑ j ∈ V, δ j = ∑ i : Fin k_A, δ i := by
    simpa only [W, V, not_le] using
      Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k_A ↦ i.val ≤ k_A - ω_A) δ
  have h_split_W : ∑ i ∈ W \ U, δ i + ∑ i ∈ U, δ i = ∑ i ∈ W, δ i := Finset.sum_sdiff hU_sub
  have hU_card : U.card = α := card_filter_val_lt k_A α (by omega)
  have hW_card : W.card = k_A - ω_A + 1 := card_filter_val_le k_A (k_A - ω_A) (by omega)
  have h_sum_U : ∑ i ∈ U, δ i = α * k_B + α := by
    rw [Finset.sum_congr rfl (g := fun _ ↦ k_B + 1) fun i hi ↦
      hδ_α i (Finset.mem_filter.mp hi).2, Finset.sum_const, hU_card]
    exact Nat.mul_succ α k_B
  have h_sum_sdiff : ∑ i ∈ W \ U, δ i = (k_A - ω_A + 1 - α) * k_B := by
    have hsdiff_card : (W \ U).card = k_A - ω_A + 1 - α := by
      have := Finset.card_sdiff_add_card_eq_card hU_sub; omega
    trans ∑ _ ∈ W \ U, k_B
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp only [W, U, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
      exact hδ_mid i hi.2 hi.1
    · rw [Finset.sum_const, hsdiff_card]; rfl
  have h_total_W :
      (k_A - ω_A + 1 - α) * k_B + α * k_B + (ω_A - 1) * k_B = k_A * k_B := by
    rw [← Nat.add_mul, ← Nat.add_mul, show k_A - ω_A + 1 - α + α + (ω_A - 1) = k_A by omega]
  exact coversDisjoint_of_sum_V_le hω_A hω_A_le hω_B hω_k hα_pos hα_le (by omega) δ c hδ_α
    (by change ∑ j ∈ V, δ j ≤ (ω_A - 1) * k_B - α; omega)

/-- Unconditional difference-covering and total-sum bound when no active class drops below `k_B`
(without `α ≤ k_A - ω_A + 1`). -/
theorem claim_difference_cover_a_eq6 {k_A ω_A ω_B k_B α : ℕ}
    (hω_A : 1 ≤ ω_A) (hω_A_le : ω_A ≤ k_A) (hω_B : 2 ≤ ω_B) (hω_k : ω_B < k_B)
    (hα_pos : 1 ≤ α) (δ c : Fin k_A → ℕ)
    (hδ_α : ∀ i : Fin k_A, i.val < α → δ i = k_B + 1)
    (hδ_mid : ∀ i : Fin k_A, α ≤ i.val → i.val ≤ k_A - ω_A → δ i = k_B)
    (hsum_le : ∑ i : Fin k_A, δ i ≤ k_A * k_B) :
    CoversDisjoint ω_A ω_B k_B δ c
        (Finset.univ.filter (fun i : Fin k_A ↦ i.val < min α (k_A - ω_A + 1)))
        (Finset.univ.filter (fun i : Fin k_A ↦ k_A - ω_A < i.val)) ∧
      ∑ i : Fin k_A, δ i ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin k_A ↦ i.val ≤ k_A - ω_A),
          rhoSeq ω_A ω_B k_B δ c i := by
  have h_all_ge : ∀ i : Fin k_A, i.val ≤ k_A - ω_A → k_B - ω_B + 2 ≤ δ i := fun i hi ↦ by
    by_cases hlt : i.val < α
    · have := hδ_α i hlt; omega
    · have := hδ_mid i (by omega) hi; omega
  have hW_rho := sum_rhoSeq_eq_mul_of_ge hω_A hω_A_le hω_B hω_k δ c h_all_ge
  refine ⟨?_, hW_rho ▸ hsum_le⟩
  by_cases hα_le : α ≤ k_A - ω_A + 1
  · simpa only [Nat.min_eq_left hα_le] using
      claim_difference_cover_a hω_A hω_A_le hω_B hω_k hα_pos hα_le δ c hδ_α hδ_mid hsum_le
  · have hfilt : Finset.univ.filter (fun i : Fin k_A ↦ i.val < min α (k_A - ω_A + 1)) =
        Finset.univ.filter (fun i : Fin k_A ↦ i.val ≤ k_A - ω_A) := by
      ext i; simp only [Nat.min_eq_right (by omega : k_A - ω_A + 1 ≤ α),
        Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hfilt]; refine ⟨by rw [Finset.disjoint_filter]; intro _ _ _ _; omega, ?_⟩
    have hsplit : ∑ i ∈ Finset.univ.filter (fun i : Fin k_A ↦ i.val ≤ k_A - ω_A), δ i +
        ∑ j ∈ Finset.univ.filter (fun i : Fin k_A ↦ k_A - ω_A < i.val), δ j = ∑ i, δ i := by
      simpa only [not_le] using
        Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k_A ↦ i.val ≤ k_A - ω_A) δ
    omega

/-- Whenever `k_A - ω_A + 1 < α ≤ k_A`, `{i | i.val < α}` overlaps `{i | k_A - ω_A < i.val}` at
`k_A - ω_A + 1` and therefore fails `CoversDisjoint`. -/
theorem not_coversDisjoint_of_gt {k_A ω_A ω_B k_B α : ℕ}
    (hgt : k_A - ω_A + 1 < α) (hα_k : α ≤ k_A) (δ c : Fin k_A → ℕ) :
    ¬ CoversDisjoint ω_A ω_B k_B δ c
      (Finset.univ.filter (fun i : Fin k_A ↦ i.val < α))
      (Finset.univ.filter (fun i : Fin k_A ↦ k_A - ω_A < i.val)) := by
  rintro ⟨hdisj, _⟩
  exact Finset.disjoint_left.mp hdisj
    (Finset.mem_filter.mpr ⟨Finset.mem_univ (⟨k_A - ω_A + 1, by omega⟩ : Fin k_A), hgt⟩)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_self _⟩)

/-- Concrete witness on `(k_A, k_B, s, ω_A, ω_B) = (6, 5, 5, 4, 2)` (`δ = ![6, 6, 6, 6, 5, 0]`,
`c = ![6, 6, 6, 6, 6, 5]`, `α = 4 > 3 = k_A - ω_A + 1`, `κ = 5 > 2 = k_A - ω_A`) satisfying all
rearranged-class invariants and both excess-budget and difference-covering hypotheses, while
`{i | i.val < 4}` fails `CoversDisjoint` with `{i | 2 < i.val}` (`30 < 35`). -/
theorem claim_excess_difference_counterexample_n35 :
    let δ : Fin 6 → ℕ := ![6, 6, 6, 6, 5, 0]
    let c : Fin 6 → ℕ := ![6, 6, 6, 6, 6, 5]
    let U₄ := Finset.univ.filter (fun i : Fin 6 ↦ i.val < 4)
    let V := Finset.univ.filter (fun i : Fin 6 ↦ 6 - 4 < i.val)
    (∀ i : Fin 6, c i = 5 ∨ c i = 5 + 1) ∧
      (Finset.univ.filter (fun i : Fin 6 ↦ c i = 5 + 1)).card ≤ 5 ∧ (∀ i : Fin 6, δ i ≤ c i) ∧
      (∀ i j : Fin 6, i ≤ j → δ j ≤ δ i) ∧ (∀ i j : Fin 6, i ≤ j → δ i = δ j → c i ≤ c j) ∧
      (∑ i : Fin 6, δ i = 29) ∧ (∑ i : Fin 6, δ i ≤ 6 * 5) ∧
      (∀ i : Fin 6, i.val < 4 → δ i = 5 + 1) ∧
      (∑ j ∈ V, δ j ≤ (4 - 1) * 5 - 4) ∧
      (∀ i : Fin 6, i.val < 5 → ¬ (δ i ≤ 5 - 1)) ∧ (δ 5 ≤ 5 - 1) ∧
      (∑ i ∈ U₄, rhoSeq 4 2 5 δ c i = 30) ∧ (∑ i ∈ U₄, δ i + ∑ j ∈ V, δ j = 35) ∧
      ¬ CoversDisjoint 4 2 5 δ c U₄ V ∧
      (∑ i : Fin 6, δ i ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin 6 ↦ i.val ≤ 6 - 4), rhoSeq 4 2 5 δ c i) := by
  dsimp only
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide,
    by simp only [rhoSeq_def, rhoZero_def, rhoStep_def, perBlockBound_def]; decide,
    by decide, ?_,
    by simp only [rhoSeq_def, rhoZero_def, rhoStep_def, perBlockBound_def]; decide⟩
  exact not_coversDisjoint_of_gt (by decide) (by decide) _ _

/-- Difference-covering theorem when active classes remain in the saturation range
`k_B - ω_B + 2 ≤ δ i`: for `1 ≤ α ≤ κ ≤ k_A - ω_A`, if `δ i = k_B + 1` on `i.val < α`,
`δ i = k_B` on `α ≤ i.val < κ`, `k_B - ω_B + 2 ≤ δ i` on `κ ≤ i.val ≤ k_A - ω_A`, and
`∑ i, δ i ≤ k_A * k_B`, then `{i | i.val < α} ∪ {i | κ ≤ i.val ≤ k_A - ω_A}` covers itself and
`{i | k_A - ω_A < i.val}`. -/
theorem claim_difference_cover_b_coversDisjoint {k_A ω_A ω_B k_B α κ : ℕ}
    (hω_A : 1 ≤ ω_A) (hω_A_le : ω_A ≤ k_A) (hω_B : 2 ≤ ω_B) (hω_k : ω_B < k_B)
    (hα_pos : 1 ≤ α) (hα_κ : α ≤ κ) (hκ_le : κ ≤ k_A - ω_A)
    (δ c : Fin k_A → ℕ)
    (hδ_α : ∀ i : Fin k_A, i.val < α → δ i = k_B + 1)
    (hδ_mid : ∀ i : Fin k_A, α ≤ i.val → i.val < κ → δ i = k_B)
    (hδ_ge : ∀ i : Fin k_A, κ ≤ i.val → i.val ≤ k_A - ω_A → k_B - ω_B + 2 ≤ δ i)
    (hsum_le : ∑ i : Fin k_A, δ i ≤ k_A * k_B) :
    CoversDisjoint ω_A ω_B k_B δ c
      (Finset.univ.filter (fun i : Fin k_A ↦ i.val < α) ∪
        Finset.univ.filter (fun i : Fin k_A ↦ κ ≤ i.val ∧ i.val ≤ k_A - ω_A))
      (Finset.univ.filter (fun i : Fin k_A ↦ k_A - ω_A < i.val)) := by
  set W := Finset.univ.filter (fun i : Fin k_A ↦ i.val ≤ k_A - ω_A)
  set U := Finset.univ.filter (fun i : Fin k_A ↦ i.val < α) ∪
    Finset.univ.filter (fun i : Fin k_A ↦ κ ≤ i.val ∧ i.val ≤ k_A - ω_A)
  set V := Finset.univ.filter (fun i : Fin k_A ↦ k_A - ω_A < i.val)
  have hU_sub : U ⊆ W := by
    intro i hi
    simp only [U, W, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    omega
  have h_disj : Disjoint U V := by
    rw [Finset.disjoint_left]; intro i hiU hiV
    have hiW := hU_sub hiU
    simp only [W, V, Finset.mem_filter, Finset.mem_univ, true_and] at hiW hiV; omega
  have h_split_univ : ∑ i ∈ W, δ i + ∑ j ∈ V, δ j = ∑ i : Fin k_A, δ i := by
    simpa only [W, V, not_le] using
      Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k_A ↦ i.val ≤ k_A - ω_A) δ
  have h_split_W_delta : ∑ i ∈ W \ U, δ i + ∑ i ∈ U, δ i = ∑ i ∈ W, δ i := Finset.sum_sdiff hU_sub
  have h_split_W_rho :
      ∑ i ∈ W \ U, rhoSeq ω_A ω_B k_B δ c i + ∑ i ∈ U, rhoSeq ω_A ω_B k_B δ c i =
        ∑ i ∈ W, rhoSeq ω_A ω_B k_B δ c i := Finset.sum_sdiff hU_sub
  have h_all_ge : ∀ i : Fin k_A, i.val ≤ k_A - ω_A → k_B - ω_B + 2 ≤ δ i := by
    intro i hi
    by_cases h1 : i.val < α
    · have := hδ_α i h1; omega
    · by_cases h2 : i.val < κ
      · have := hδ_mid i (by omega) h2; omega
      · exact hδ_ge i (by omega) hi
  have h_W_rho : ∑ i ∈ W, rhoSeq ω_A ω_B k_B δ c i = k_A * k_B :=
    sum_rhoSeq_eq_mul_of_ge hω_A hω_A_le hω_B hω_k δ c h_all_ge
  have h_sdiff_eq : ∑ i ∈ W \ U, rhoSeq ω_A ω_B k_B δ c i = ∑ i ∈ W \ U, δ i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [W, U, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, not_or, not_lt, not_and] at hi
    have hi_κ : i.val < κ := Nat.lt_of_not_ge fun h_ge ↦ hi.2.2 h_ge hi.1
    rw [rhoSeq_of_pos_of_le ω_A ω_B k_B δ c (by omega) hi.1, rhoStep_def,
      perBlockBound_eq_of_ge hω_B hω_k (h_all_ge i hi.1), hδ_mid i hi.2.1 hi_κ]
  exact ⟨h_disj, by omega⟩

/-- Direct unknown-count bound under active saturation: if `k_B - ω_B + 2 ≤ δ i` for every
`i.val ≤ k_A - ω_A` and `∑ i, δ i ≤ k_A * k_B`, then
`∑ i, δ i ≤ ∑_{i.val ≤ k_A - ω_A} rhoSeq ω_A ω_B k_B δ c i`. -/
theorem claim_difference_cover_b {k_A ω_A ω_B k_B : ℕ}
    (hω_A : 1 ≤ ω_A) (hω_A_le : ω_A ≤ k_A) (hω_B : 2 ≤ ω_B) (hω_k : ω_B < k_B)
    (δ c : Fin k_A → ℕ)
    (hδ_ge : ∀ i : Fin k_A, i.val ≤ k_A - ω_A → k_B - ω_B + 2 ≤ δ i)
    (hsum_le : ∑ i : Fin k_A, δ i ≤ k_A * k_B) :
    ∑ i : Fin k_A, δ i ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin k_A ↦ i.val ≤ k_A - ω_A),
        rhoSeq ω_A ω_B k_B δ c i := by
  rw [sum_rhoSeq_eq_mul_of_ge hω_A hω_A_le hω_B hω_k δ c hδ_ge]
  exact hsum_le

/-! ### Canonical `α` and `κ` Thresholds -/

/-- Canonical count `α` of classes `i` achieving `δ i = k_B + 1` (`appendix_new.tex`, line 79). -/
def alphaPrefixCount {k_A : ℕ} (k_B : ℕ) (δ : Fin k_A → ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin k_A ↦ δ i = k_B + 1).card

/-- Definitional expansion of `alphaPrefixCount`. -/
theorem alphaPrefixCount_def {k_A : ℕ} (k_B : ℕ) (δ : Fin k_A → ℕ) :
    alphaPrefixCount k_B δ = (Finset.univ.filter fun i : Fin k_A ↦ δ i = k_B + 1).card := by rfl

/-- Canonical index `κ` defined as the number of classes satisfying `k_B ≤ δ i`, equaling the
minimum index `i` where `δ i ≤ k_B - 1` when `δ` is antitone (`appendix_new.tex`, line 105). -/
def kappaThreshold {k_A : ℕ} (k_B : ℕ) (δ : Fin k_A → ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin k_A ↦ k_B ≤ δ i).card

/-- Definitional expansion of `kappaThreshold`. -/
theorem kappaThreshold_def {k_A : ℕ} (k_B : ℕ) (δ : Fin k_A → ℕ) :
    kappaThreshold k_B δ = (Finset.univ.filter fun i : Fin k_A ↦ k_B ≤ δ i).card := by rfl

private lemma mem_iff_val_lt_card_of_lower {k_A : ℕ} (S : Finset (Fin k_A))
    (hlower : ∀ i j : Fin k_A, i ≤ j → j ∈ S → i ∈ S) (i : Fin k_A) :
    i ∈ S ↔ i.val < S.card := by
  constructor
  · intro hi
    have hsub : Finset.univ.filter (fun j : Fin k_A ↦ j.val ≤ i.val) ⊆ S := by
      intro j hj
      exact hlower j i (Finset.mem_filter.mp hj).2 hi
    have hcard := Finset.card_le_card hsub
    rw [card_filter_val_le k_A i.val i.isLt] at hcard
    omega
  · intro hi
    by_contra hnot
    have hsub : S ⊆ Finset.univ.filter (fun j : Fin k_A ↦ j.val < i.val) := by
      intro j hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra hle
      exact hnot (hlower i j (Nat.le_of_not_lt hle) hj)
    have hcard := Finset.card_le_card hsub
    rw [card_filter_val_lt k_A i.val (Nat.le_of_lt i.isLt)] at hcard
    omega

/-- When `δ` is antitone and bounded above by `k_B + 1`, `i.val < alphaPrefixCount k_B δ` holds if
and only if `δ i = k_B + 1`. -/
theorem lt_alphaPrefixCount_iff_eq_succ {k_A k_B : ℕ} {δ : Fin k_A → ℕ}
    (hδ_anti : ∀ i j : Fin k_A, i ≤ j → δ j ≤ δ i) (hδ_ub : ∀ i : Fin k_A, δ i ≤ k_B + 1)
    (i : Fin k_A) :
    i.val < alphaPrefixCount k_B δ ↔ δ i = k_B + 1 := by
  have h := mem_iff_val_lt_card_of_lower (Finset.univ.filter fun j : Fin k_A ↦ δ j = k_B + 1)
    (fun a b hab hb ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      have := hδ_anti a b hab; have := hδ_ub a; omega) i
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and, alphaPrefixCount_def] using h.symm

/-- When `δ` is antitone, `i.val < kappaThreshold k_B δ` holds if and only if `k_B ≤ δ i`. -/
theorem lt_kappaThreshold_iff_le {k_A k_B : ℕ} {δ : Fin k_A → ℕ}
    (hδ_anti : ∀ i j : Fin k_A, i ≤ j → δ j ≤ δ i) (i : Fin k_A) :
    i.val < kappaThreshold k_B δ ↔ k_B ≤ δ i := by
  have h := mem_iff_val_lt_card_of_lower (Finset.univ.filter fun j : Fin k_A ↦ k_B ≤ δ j)
    (fun a b hab hb ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      exact le_trans hb (hδ_anti a b hab)) i
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and, kappaThreshold_def] using h.symm

/-- `alphaPrefixCount k_B δ ≤ kappaThreshold k_B δ`. -/
theorem alphaPrefixCount_le_kappaThreshold {k_A k_B : ℕ} (δ : Fin k_A → ℕ) :
    alphaPrefixCount k_B δ ≤ kappaThreshold k_B δ := by
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  omega

/-- Claim 5(a) formulated directly with canonical `α := alphaPrefixCount`
and `κ := kappaThreshold`: when `κ > k_A - ω_A` and `α ≤ k_A - ω_A + 1`, `{i | i.val < α}` covers
itself and `{i | k_A - ω_A < i.val}`. -/
theorem claim_difference_cover_a_of_kappa {k_A ω_A ω_B k_B : ℕ}
    (hω_A : 1 ≤ ω_A) (hω_A_le : ω_A ≤ k_A) (hω_B : 2 ≤ ω_B) (hω_k : ω_B < k_B)
    {δ c : Fin k_A → ℕ} (hδ_anti : ∀ i j : Fin k_A, i ≤ j → δ j ≤ δ i)
    (hδ_ub : ∀ i : Fin k_A, δ i ≤ k_B + 1)
    (hα_pos : 1 ≤ alphaPrefixCount k_B δ) (hα_le : alphaPrefixCount k_B δ ≤ k_A - ω_A + 1)
    (hκ_gt : k_A - ω_A < kappaThreshold k_B δ) (hsum_le : ∑ i : Fin k_A, δ i ≤ k_A * k_B) :
    CoversDisjoint ω_A ω_B k_B δ c
      (Finset.univ.filter (fun i : Fin k_A ↦ i.val < alphaPrefixCount k_B δ))
      (Finset.univ.filter (fun i : Fin k_A ↦ k_A - ω_A < i.val)) := by
  refine claim_difference_cover_a hω_A hω_A_le hω_B hω_k hα_pos hα_le δ c
    (fun i hi ↦ (lt_alphaPrefixCount_iff_eq_succ hδ_anti hδ_ub i).mp hi)
    (fun i hiα hiW ↦ ?_) hsum_le
  have hge : k_B ≤ δ i := (lt_kappaThreshold_iff_le hδ_anti i).mp (by omega)
  have hne : δ i ≠ k_B + 1 := fun heq ↦ by
    have := (lt_alphaPrefixCount_iff_eq_succ hδ_anti hδ_ub i).mpr heq; omega
  have := hδ_ub i
  omega

/-- Unconditional Claim 5(a) with canonical `α := alphaPrefixCount` and
`κ := kappaThreshold`, capping the prefix set to `min α (k_A - ω_A + 1)`. -/
theorem claim_difference_cover_a_eq6_of_kappa {k_A ω_A ω_B k_B : ℕ}
    (hω_A : 1 ≤ ω_A) (hω_A_le : ω_A ≤ k_A) (hω_B : 2 ≤ ω_B) (hω_k : ω_B < k_B)
    {δ c : Fin k_A → ℕ} (hδ_anti : ∀ i j : Fin k_A, i ≤ j → δ j ≤ δ i)
    (hδ_ub : ∀ i : Fin k_A, δ i ≤ k_B + 1)
    (hα_pos : 1 ≤ alphaPrefixCount k_B δ) (hκ_gt : k_A - ω_A < kappaThreshold k_B δ)
    (hsum_le : ∑ i : Fin k_A, δ i ≤ k_A * k_B) :
    CoversDisjoint ω_A ω_B k_B δ c
        (Finset.univ.filter
          (fun i : Fin k_A ↦ i.val < min (alphaPrefixCount k_B δ) (k_A - ω_A + 1)))
        (Finset.univ.filter (fun i : Fin k_A ↦ k_A - ω_A < i.val)) ∧
      ∑ i : Fin k_A, δ i ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin k_A ↦ i.val ≤ k_A - ω_A),
          rhoSeq ω_A ω_B k_B δ c i := by
  refine claim_difference_cover_a_eq6 hω_A hω_A_le hω_B hω_k hα_pos δ c
    (fun i hi ↦ (lt_alphaPrefixCount_iff_eq_succ hδ_anti hδ_ub i).mp hi)
    (fun i hiα hiW ↦ ?_) hsum_le
  have hge : k_B ≤ δ i := (lt_kappaThreshold_iff_le hδ_anti i).mp (by omega)
  have hne : δ i ≠ k_B + 1 := fun heq ↦ by
    have := (lt_alphaPrefixCount_iff_eq_succ hδ_anti hδ_ub i).mpr heq; omega
  have := hδ_ub i
  omega

/-- Claim 5(b) directly from canonical `α := alphaPrefixCount` and
`κ := kappaThreshold`, handling both `ω_B = 2` (or `k_A - ω_A < κ`, reducing to Claim 5(a)) and
`3 ≤ ω_B` with `κ ≤ k_A - ω_A`. -/
theorem claim_difference_cover_b_of_kappa {k_A ω_A ω_B k_B : ℕ}
    (hω_A : 1 ≤ ω_A) (hω_A_le : ω_A ≤ k_A) (hω_B : 2 ≤ ω_B) (hω_k : ω_B < k_B)
    {δ c : Fin k_A → ℕ} (hδ_anti : ∀ i j : Fin k_A, i ≤ j → δ j ≤ δ i)
    (hδ_ub : ∀ i : Fin k_A, δ i ≤ k_B + 1)
    (hα_pos : 1 ≤ alphaPrefixCount k_B δ)
    (hδ_ge : ∀ i : Fin k_A, i.val ≤ k_A - ω_A → k_B - ω_B + 2 ≤ δ i)
    (hsum_le : ∑ i : Fin k_A, δ i ≤ k_A * k_B) :
    let κ := kappaThreshold k_B δ
    (ω_B = 2 → k_A - ω_A < κ) ∧
    (κ ≤ k_A - ω_A → CoversDisjoint ω_A ω_B k_B δ c
      (Finset.univ.filter (fun i : Fin k_A ↦ i.val < alphaPrefixCount k_B δ) ∪
        Finset.univ.filter (fun i : Fin k_A ↦ κ ≤ i.val ∧ i.val ≤ k_A - ω_A))
      (Finset.univ.filter (fun i : Fin k_A ↦ k_A - ω_A < i.val))) ∧
    ∑ i : Fin k_A, δ i ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin k_A ↦ i.val ≤ k_A - ω_A),
        rhoSeq ω_A ω_B k_B δ c i := by
  let κ := kappaThreshold k_B δ
  have hω2 : ω_B = 2 → k_A - ω_A < κ := by
    intro h2
    have hlt : k_A - ω_A < k_A := by omega
    have hlast : k_B ≤ δ ⟨k_A - ω_A, hlt⟩ := by
      have := hδ_ge ⟨k_A - ω_A, hlt⟩ le_rfl
      omega
    exact (lt_kappaThreshold_iff_le hδ_anti ⟨k_A - ω_A, hlt⟩).mpr hlast
  refine ⟨hω2, fun hκ_le ↦ ?_, claim_difference_cover_b hω_A hω_A_le hω_B hω_k δ c hδ_ge hsum_le⟩
  refine claim_difference_cover_b_coversDisjoint hω_A hω_A_le hω_B hω_k hα_pos
    (alphaPrefixCount_le_kappaThreshold δ) hκ_le δ c
    (fun i hi ↦ (lt_alphaPrefixCount_iff_eq_succ hδ_anti hδ_ub i).mp hi)
    (fun i hiα hiκ ↦ ?_) (fun i _ hiW ↦ hδ_ge i hiW) hsum_le
  have hge : k_B ≤ δ i := (lt_kappaThreshold_iff_le hδ_anti i).mp hiκ
  have hne : δ i ≠ k_B + 1 := fun heq ↦ by
    have := (lt_alphaPrefixCount_iff_eq_succ hδ_anti hδ_ub i).mpr heq; omega
  have := hδ_ub i
  omega

end Papers.arxiv_2301_12685
