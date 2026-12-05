module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Resch, Chen Yuan, Yihan Zhang,
   "Tight Bounds on List-Decodable and List-Recoverable Zero-Rate Codes", arXiv:2309.01800 (v1),
   https://arxiv.org/abs/2309.01800. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_01800.Defs
public import Papers.arxiv_2309_01800.SimplexDefs
public import Papers.arxiv_2309_01800.CodeConstruction
public import Mathlib.Analysis.Convex.Function

import Papers.arxiv_2309_01800.ListDecRadius
import Papers.arxiv_2309_01800.ListRecRadius
import Papers.arxiv_2309_01800.ListDecSchur
import Papers.arxiv_2309_01800.ListRecConcavity
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexamples for Source Statement Discrepancies

Formal counterexamples on concrete codes and distributions verifying the four source statement
discrepancies recorded in `README.md#formalization-notes` for `arXiv:2309.01800v1`:

1. `erratum_thm_concave` (Theorem 11, `list-dec-function-props.tex:308-313`):
   a 3-word repetition code in `[4]^3` with `radCodeH C ≤ 2/3` and `1/4 < 2/3 < 3/4` has expected
   `avgRad (uniformDist 3)` equal to `10/27 > 208/729 = fLD (Pqp 4 (2/3)) (uniformDist 3)`.
2. `erratum_prop_lrschur_convex_concave` and `erratum_prop_lrschur_convex_jensen`
   (Proposition 21, `list-rec-function-property.tex:130`): for `q = 3, ℓ = 2, L = 3`,
   `p ↦ fLR 2 (Pqlp 3 2 p) (uniformDist 3) = p^2 * (1 - p) / 2` is not concave on `[0, 1]`.
3. `erratum_thm_lrconcave` (Theorem 22, `list-rec-function-property.tex:135-140`):
   a 5-word code in `[5]^7` with `radCodeLR C 2 ≤ 4/7` and `2/5 < 4/7 < 3/5` has expected
   `avgRadLR (uniformDist 3)` equal to `128/875 > 50/343 = fLR 2 (Pqlp 5 2 (4/7)) (uniformDist 3)`.
4. `erratum_constrConst_zero_of_le`, `erratum_listRecoverable_card_lt_of_le`, and
   `erratum_informal_lb_false_at_L_le_ell` (Theorem 26,
   `list-dec-constr.tex:33-49`, and Theorem 2, `intro.tex:46-48`): omitting
   `L > ℓ` leaves `constrConst 3 2 2 = 0`, `pStarLR 3 2 2 = 0`, and forces every
   `(p, 2, 2)`-list-recoverable code over `Fin 3` (`0 ≤ p`) to have cardinality at most `1`.

## Source correspondence

- `list-dec-function-props.tex`: Theorem 11.
- `list-rec-function-property.tex`: Proposition 21, Theorem 22.
- `list-dec-constr.tex`: Theorem 26.
- `intro.tex`: Theorem 2.
-/

public section

open Finset Function

namespace Papers.arxiv_2309_01800

section ClosedFormThree

private lemma sum_fin3_eq_sum_abc {α : Type*} (g : α → α → α → ℝ) [Fintype α] :
    (∑ x : Fin 3 → α, g (x 0) (x 1) (x 2)) =
      ∑ a : α, ∑ b : α, ∑ c : α, g a b c := by
  let e : (Fin 3 → α) ≃ α × α × α :=
    { toFun := fun x ↦ (x 0, x 1, x 2)
      invFun := fun t ↦ ![t.1, t.2.1, t.2.2]
      left_inv := fun x ↦ funext fun i ↦ by fin_cases i <;> rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  rw [Fintype.sum_equiv e (fun x ↦ g (x 0) (x 1) (x 2))
    (fun t : α × α × α ↦ g t.1 t.2.1 t.2.2) (fun _ ↦ rfl)]
  simp_rw [Fintype.sum_prod_type]

private lemma prod_fin3_apply {q : ℕ} (P : Fin q → ℝ) (x : Fin 3 → Fin q) :
    (∏ i : Fin 3, P (x i)) = P (x 0) * P (x 1) * P (x 2) := by
  rw [Fin.prod_univ_three]

private lemma plur_fin3_eq {q : ℕ} (hq : 0 < q) (x : Fin 3 → Fin q) :
    (plur x : ℝ) =
      1 + (if x 0 = x 1 then (1 : ℝ) else 0) + (if x 0 = x 2 then 1 else 0) +
        (if x 1 = x 2 then 1 else 0) - (if x 0 = x 1 ∧ x 1 = x 2 then 1 else 0) := by
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  have hcount : ∀ a : Fin q,
      (Finset.univ.filter fun i : Fin 3 ↦ x i = a).card =
        (if x 0 = a then 1 else 0) + (if x 1 = a then 1 else 0) +
          (if x 2 = a then 1 else 0) := fun a ↦ by
    rw [Finset.card_filter, Fin.sum_univ_three]
  have hcount_le : ∀ a : Fin q,
      (Finset.univ.filter fun i : Fin 3 ↦ x i = a).card ≤
        1 + (if x 0 = x 1 then 1 else 0) + (if x 0 = x 2 then 1 else 0) +
          (if x 1 = x 2 then 1 else 0) - (if x 0 = x 1 ∧ x 1 = x 2 then 1 else 0) := fun a ↦ by
    rw [hcount a]
    by_cases h0a : x 0 = a <;> by_cases h1a : x 1 = a <;> by_cases h2a : x 2 = a <;>
      by_cases h01 : x 0 = x 1 <;> by_cases h02 : x 0 = x 2 <;> by_cases h12 : x 1 = x 2 <;>
      simp_all
  have hplur_nat : plur x =
      1 + (if x 0 = x 1 then 1 else 0) + (if x 0 = x 2 then 1 else 0) +
        (if x 1 = x 2 then 1 else 0) - (if x 0 = x 1 ∧ x 1 = x 2 then 1 else 0) := by
    refine le_antisymm (by rw [plur_def]; exact Finset.sup_le fun a _ ↦ hcount_le a) ?_
    let witness : Fin q := if x 1 = x 2 then x 1 else x 0
    rw [plur_def]
    refine le_trans ?_ (Finset.le_sup (f := fun a : Fin q ↦
      (Finset.univ.filter fun i : Fin 3 ↦ x i = a).card) (Finset.mem_univ witness))
    rw [hcount witness]; dsimp only [witness]
    by_cases h01 : x 0 = x 1 <;> by_cases h02 : x 0 = x 2 <;> by_cases h12 : x 1 = x 2 <;>
      simp_all; omega
  have hsub : (if x 0 = x 1 ∧ x 1 = x 2 then 1 else 0) ≤
      1 + (if x 0 = x 1 then 1 else 0) + (if x 0 = x 2 then 1 else 0) +
        (if x 1 = x 2 then 1 else 0) := by
    split_ifs <;> omega
  rw [hplur_nat, Nat.cast_sub hsub]
  push_cast
  ring

private lemma plurL_two_fin3_eq {q : ℕ} (hq : 2 ≤ q) (x : Fin 3 → Fin q) :
    (plurL 2 x : ℝ) =
      2 + (if x 0 = x 1 then (1 : ℝ) else 0) + (if x 0 = x 2 then 1 else 0) +
        (if x 1 = x 2 then 1 else 0) - 2 * (if x 0 = x 1 ∧ x 1 = x 2 then 1 else 0) := by
  have exists_pair_mem : ∀ u v : Fin q, ∃ A : LSet q 2, u ∈ A.1 ∧ v ∈ A.1 := fun u v ↦ by
    by_cases huv : u = v
    · have hq1 : 1 < (Finset.univ : Finset (Fin q)).card := by
        rw [Finset.card_univ, Fintype.card_fin]; omega
      obtain ⟨w, -, hw⟩ := Finset.exists_mem_ne hq1 u
      refine ⟨⟨{u, w}, Finset.card_pair hw.symm⟩, Finset.mem_insert_self _ _, ?_⟩
      rw [← huv]; exact Finset.mem_insert_self _ _
    · exact ⟨⟨{u, v}, Finset.card_pair huv⟩, Finset.mem_insert_self _ _,
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  have hcount : ∀ A : LSet q 2,
      (Finset.univ.filter fun i : Fin 3 ↦ x i ∈ A.1).card =
        (if x 0 ∈ A.1 then 1 else 0) + (if x 1 ∈ A.1 then 1 else 0) +
          (if x 2 ∈ A.1 then 1 else 0) := fun A ↦ by
    rw [Finset.card_filter, Fin.sum_univ_three]
  have hplur_nat : plurL 2 x =
      if x 0 ≠ x 1 ∧ x 0 ≠ x 2 ∧ x 1 ≠ x 2 then 2 else 3 := by
    split_ifs with hdist
    · obtain ⟨A₀, hA0, hA1⟩ := exists_pair_mem (x 0) (x 1)
      refine le_antisymm (by
        rw [plurL_def, Finset.sup_le_iff]; intro A _; rw [hcount A]
        by_contra! hgt
        have hx0 : x 0 ∈ A.1 := by by_contra h; split_ifs at hgt <;> omega
        have hx1 : x 1 ∈ A.1 := by by_contra h; split_ifs at hgt <;> omega
        have hx2 : x 2 ∈ A.1 := by by_contra h; split_ifs at hgt; omega
        have hsub : ({x 0, x 1, x 2} : Finset (Fin q)) ⊆ A.1 := fun z hz ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> assumption
        have hcard3 : ({x 0, x 1, x 2} : Finset (Fin q)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hdist.1, hdist.2.1]),
            Finset.card_pair hdist.2.2]
        have := (hcard3 ▸ Finset.card_le_card hsub).trans_eq A.2; omega) ?_
      rw [plurL_def]
      refine le_trans ?_ (Finset.le_sup (f := fun B : LSet q 2 ↦
        (Finset.univ.filter fun i : Fin 3 ↦ x i ∈ B.1).card) (Finset.mem_univ A₀))
      rw [hcount A₀]; simp only [hA0, hA1, ↓reduceIte]; omega
    · refine le_antisymm (plurL_le x) ?_
      have hexA : ∃ A : LSet q 2, x 0 ∈ A.1 ∧ x 1 ∈ A.1 ∧ x 2 ∈ A.1 := by
        rcases Classical.em (x 0 = x 1) with h01 | h01
        · obtain ⟨A, hA0, hA2⟩ := exists_pair_mem (x 0) (x 2)
          exact ⟨A, hA0, h01 ▸ hA0, hA2⟩
        · rcases Classical.em (x 0 = x 2) with h02 | h02
          · obtain ⟨A, hA0, hA1⟩ := exists_pair_mem (x 0) (x 1)
            exact ⟨A, hA0, hA1, h02 ▸ hA0⟩
          · have h12 : x 1 = x 2 := by by_contra h12; exact hdist ⟨h01, h02, h12⟩
            obtain ⟨A, hA0, hA1⟩ := exists_pair_mem (x 0) (x 1)
            exact ⟨A, hA0, hA1, h12 ▸ hA1⟩
      obtain ⟨A, hA0, hA1, hA2⟩ := hexA
      rw [plurL_def]
      refine le_trans ?_ (Finset.le_sup (f := fun B : LSet q 2 ↦
        (Finset.univ.filter fun i : Fin 3 ↦ x i ∈ B.1).card) (Finset.mem_univ A))
      rw [hcount A]; simp [hA0, hA1, hA2]
  rw [hplur_nat]
  by_cases h01 : x 0 = x 1 <;> by_cases h02 : x 0 = x 2 <;> by_cases h12 : x 1 = x 2 <;>
    simp_all <;> norm_num

private lemma sum_abc_eq_moments {q : ℕ} (P : Fin q → ℝ) (hsum : ∑ a : Fin q, P a = 1) :
    let S2 := ∑ a : Fin q, P a ^ 2
    let S3 := ∑ a : Fin q, P a ^ 3
    (∑ a : Fin q, ∑ b : Fin q, ∑ c : Fin q, P a * P b * P c *
        (if a = b then (1 : ℝ) else 0)) = S2 ∧
    (∑ a : Fin q, ∑ b : Fin q, ∑ c : Fin q, P a * P b * P c *
        (if a = c then (1 : ℝ) else 0)) = S2 ∧
    (∑ a : Fin q, ∑ b : Fin q, ∑ c : Fin q, P a * P b * P c *
        (if b = c then (1 : ℝ) else 0)) = S2 ∧
    (∑ a : Fin q, ∑ b : Fin q, ∑ c : Fin q, P a * P b * P c *
        (if a = b ∧ b = c then (1 : ℝ) else 0)) = S3 ∧
    (∑ a : Fin q, ∑ b : Fin q, ∑ c : Fin q, P a * P b * P c) = 1 := by
  have h1 : (∑ a : Fin q, ∑ b : Fin q, ∑ c : Fin q, P a * P b * P c) = 1 := by
    have ha : ∀ a b : Fin q, (∑ c : Fin q, P a * P b * P c) = P a * P b := fun a b ↦ by
      rw [← Finset.mul_sum, hsum, mul_one]
    have hb : ∀ a : Fin q, (∑ b : Fin q, P a * P b) = P a := fun a ↦ by
      rw [← Finset.mul_sum, hsum, mul_one]
    simp_rw [ha, hb, hsum]
  have hab : (∑ a : Fin q, ∑ b : Fin q, ∑ c : Fin q, P a * P b * P c *
      (if a = b then (1 : ℝ) else 0)) = ∑ a : Fin q, P a ^ 2 := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single a]
    · simp only [↓reduceIte, mul_one]
      rw [← Finset.mul_sum, hsum]; ring
    · intro b _ hba; simp [hba.symm]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have hac : (∑ a : Fin q, ∑ b : Fin q, ∑ c : Fin q, P a * P b * P c *
      (if a = c then (1 : ℝ) else 0)) = ∑ a : Fin q, P a ^ 2 := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    calc ∑ b : Fin q, ∑ c : Fin q, P a * P b * P c * (if a = c then (1 : ℝ) else 0)
        = ∑ b : Fin q, (P b * P a ^ 2) := Finset.sum_congr rfl fun b _ ↦ by
            rw [Finset.sum_eq_single a]
            · simp only [↓reduceIte, mul_one]; ring
            · intro c _ hca; simp [hca.symm]
            · intro ha; exact absurd (Finset.mem_univ a) ha
      _ = (∑ b : Fin q, P b) * P a ^ 2 := (Finset.sum_mul _ _ _).symm
      _ = P a ^ 2 := by rw [hsum, one_mul]
  have hbc : (∑ a : Fin q, ∑ b : Fin q, ∑ c : Fin q, P a * P b * P c *
      (if b = c then (1 : ℝ) else 0)) = ∑ b : Fin q, P b ^ 2 := by
    calc ∑ a : Fin q, ∑ b : Fin q, ∑ c : Fin q, P a * P b * P c * (if b = c then (1 : ℝ) else 0)
        = ∑ a : Fin q, (P a * ∑ b : Fin q, P b ^ 2) := Finset.sum_congr rfl fun a _ ↦ by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [Finset.sum_eq_single b]
            · simp only [↓reduceIte, mul_one]; ring
            · intro c _ hcb; simp [hcb.symm]
            · intro hb; exact absurd (Finset.mem_univ b) hb
      _ = (∑ a : Fin q, P a) * ∑ b : Fin q, P b ^ 2 := (Finset.sum_mul _ _ _).symm
      _ = ∑ b : Fin q, P b ^ 2 := by rw [hsum, one_mul]
  have habc : (∑ a : Fin q, ∑ b : Fin q, ∑ c : Fin q, P a * P b * P c *
      (if a = b ∧ b = c then (1 : ℝ) else 0)) = ∑ a : Fin q, P a ^ 3 := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single a]
      · simp only [and_self, ↓reduceIte, mul_one]; ring
      · intro c _ hca; simp [hca.symm]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    · intro b _ hba
      exact Finset.sum_eq_zero fun c _ ↦ by simp [hba.symm]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  exact ⟨hab, hac, hbc, habc, h1⟩

private lemma fLD_three_eq {q : ℕ} (hq : 0 < q) {P : Fin q → ℝ}
    (hP : P ∈ Optimization.piStdSimplex (Fin q)) :
    fLD P (uniformDist 3) =
      1 - (3 : ℝ)⁻¹ * (1 + 3 * (∑ a : Fin q, P a ^ 2) - ∑ a : Fin q, P a ^ 3) := by
  have hsum : ∑ a : Fin q, P a = 1 := (Optimization.mem_piStdSimplex_iff.mp hP).sum_eq_one
  rw [fLD_uniformDist_eq hq (by decide : 0 < 3) P]
  congr 2
  have hpt : ∀ x : Fin 3 → Fin q,
      (∏ i : Fin 3, P (x i)) * (plur x : ℝ) =
        P (x 0) * P (x 1) * P (x 2) +
        P (x 0) * P (x 1) * P (x 2) * (if x 0 = x 1 then (1 : ℝ) else 0) +
        P (x 0) * P (x 1) * P (x 2) * (if x 0 = x 2 then (1 : ℝ) else 0) +
        P (x 0) * P (x 1) * P (x 2) * (if x 1 = x 2 then (1 : ℝ) else 0) -
        P (x 0) * P (x 1) * P (x 2) * (if x 0 = x 1 ∧ x 1 = x 2 then (1 : ℝ) else 0) := by
    intro x; rw [prod_fin3_apply P x, plur_fin3_eq hq x]; ring
  simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [sum_fin3_eq_sum_abc (fun a b c ↦ P a * P b * P c),
    sum_fin3_eq_sum_abc (fun a b c ↦ P a * P b * P c * (if a = b then (1 : ℝ) else 0)),
    sum_fin3_eq_sum_abc (fun a b c ↦ P a * P b * P c * (if a = c then (1 : ℝ) else 0)),
    sum_fin3_eq_sum_abc (fun a b c ↦ P a * P b * P c * (if b = c then (1 : ℝ) else 0)),
    sum_fin3_eq_sum_abc (fun a b c ↦ P a * P b * P c * (if a = b ∧ b = c then (1 : ℝ) else 0))]
  obtain ⟨hab, hac, hbc, habc, h1⟩ := sum_abc_eq_moments P hsum
  rw [h1, hab, hac, hbc, habc]; ring

private lemma fLR_two_three_eq {q : ℕ} (hq : 2 ≤ q) {P : Fin q → ℝ}
    (hP : P ∈ Optimization.piStdSimplex (Fin q)) :
    fLR 2 P (uniformDist 3) =
      (1 / 3 : ℝ) - (∑ a : Fin q, P a ^ 2) + (2 / 3 : ℝ) * (∑ a : Fin q, P a ^ 3) := by
  have hsum : ∑ a : Fin q, P a = 1 := (Optimization.mem_piStdSimplex_iff.mp hP).sum_eq_one
  rw [fLR_uniformDist_eq hq (by decide : 0 < 3) P]
  have hpt : ∀ x : Fin 3 → Fin q,
      (∏ i : Fin 3, P (x i)) * (plurL 2 x : ℝ) =
        2 * (P (x 0) * P (x 1) * P (x 2)) +
        P (x 0) * P (x 1) * P (x 2) * (if x 0 = x 1 then (1 : ℝ) else 0) +
        P (x 0) * P (x 1) * P (x 2) * (if x 0 = x 2 then (1 : ℝ) else 0) +
        P (x 0) * P (x 1) * P (x 2) * (if x 1 = x 2 then (1 : ℝ) else 0) -
        2 * (P (x 0) * P (x 1) * P (x 2) * (if x 0 = x 1 ∧ x 1 = x 2 then (1 : ℝ) else 0)) := by
    intro x; rw [prod_fin3_apply P x, plurL_two_fin3_eq hq x]; ring
  simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_fin3_eq_sum_abc (fun a b c ↦ P a * P b * P c),
    sum_fin3_eq_sum_abc (fun a b c ↦ P a * P b * P c * (if a = b then (1 : ℝ) else 0)),
    sum_fin3_eq_sum_abc (fun a b c ↦ P a * P b * P c * (if a = c then (1 : ℝ) else 0)),
    sum_fin3_eq_sum_abc (fun a b c ↦ P a * P b * P c * (if b = c then (1 : ℝ) else 0)),
    sum_fin3_eq_sum_abc (fun a b c ↦ P a * P b * P c * (if a = b ∧ b = c then (1 : ℝ) else 0))]
  obtain ⟨hab, hac, hbc, habc, h1⟩ := sum_abc_eq_moments P hsum
  rw [h1, hab, hac, hbc, habc]; ring

end ClosedFormThree

section ExpectationFormulas

private lemma expect_avgRad_eq_sum_fLD {q n L : ℕ} (hq : 0 < q) (hn : 0 < n)
    (C : Finset (Fin n → Fin q)) (hC : C.Nonempty) {ω : Fin L → ℝ}
    (hω : ω ∈ Optimization.piStdSimplex (Fin L)) :
    (C.card : ℝ)⁻¹ ^ L * ∑ c : Fin L → C, avgRad ω (phiVec ∘ (fun i ↦ (c i).1)) =
      (n : ℝ)⁻¹ * ∑ j : Fin n,
        fLD (fun a : Fin q ↦ (C.card : ℝ)⁻¹ * ((C.filter fun w ↦ w j = a).card : ℝ)) ω := by
  classical
  have : Nonempty ↥C := hC.to_subtype
  have hCpos : (0 : ℝ) < C.card := Nat.cast_pos.mpr hC.card_pos
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let P : Fin n → Fin q → ℝ := fun j a ↦
    (C.card : ℝ)⁻¹ * ((C.filter fun w : Fin n → Fin q ↦ w j = a).card : ℝ)
  have hcol : ∀ j : Fin n,
      (C.card : ℝ)⁻¹ ^ L * ∑ c : Fin L → C, maxOmega ω (fun i ↦ (c i).1 j) =
        ∑ u : Fin L → Fin q, (∏ r : Fin L, P j (u r)) * maxOmega ω u := fun j ↦ by
    rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin L → C))
      (fun c r ↦ (c r).1 j) (fun c ↦ maxOmega ω (fun r ↦ (c r).1 j)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_congr rfl (fun c hc ↦ by rw [(Finset.mem_filter.mp hc).2]),
      Finset.sum_const, nsmul_eq_mul, ← mul_assoc]; congr 1
    let e : {c : Fin L → C // (fun r ↦ (c r).1 j) = u} ≃
        ∀ r : Fin L, {w : Fin n → Fin q // w ∈ C.filter fun w' ↦ w' j = u r} :=
      { toFun := fun c r ↦ ⟨(c.1 r).1, Finset.mem_filter.mpr ⟨(c.1 r).2, congrFun c.2 r⟩⟩
        invFun := fun f ↦ ⟨fun r ↦ ⟨(f r).1, (Finset.mem_filter.mp (f r).2).1⟩,
          funext fun r ↦ (Finset.mem_filter.mp (f r).2).2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    have hcard :
        ((Finset.univ.filter fun c : Fin L → C ↦ (fun r ↦ (c r).1 j) = u).card : ℝ) =
          ∏ r : Fin L, ((C.filter fun w : Fin n → Fin q ↦ w j = u r).card : ℝ) := by
      exact_mod_cast (by
        rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_pi]
        exact Finset.prod_congr rfl fun r _ ↦ Fintype.card_coe (C.filter fun w' ↦ w' j = u r))
    rw [hcard, show (C.card : ℝ)⁻¹ ^ L = ∏ _r : Fin L, (C.card : ℝ)⁻¹ by simp,
      ← Finset.prod_mul_distrib]
  dsimp only [P] at hcol
  calc (C.card : ℝ)⁻¹ ^ L * ∑ c : Fin L → C, avgRad ω (phiVec ∘ (fun i ↦ (c i).1))
      = (C.card : ℝ)⁻¹ ^ L * ((C.card : ℝ) ^ L -
          (n : ℝ)⁻¹ * ∑ j : Fin n, ∑ c : Fin L → C, maxOmega ω (fun i ↦ (c i).1 j)) := by
          rw [Finset.sum_congr rfl fun c _ ↦ avgRad_eq_sum_sub_maxOmega hq hn hω _,
            Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            Fintype.card_coe, nsmul_eq_mul, mul_one, Nat.cast_pow,
            Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    _ = 1 - (n : ℝ)⁻¹ * ∑ j : Fin n,
          ((C.card : ℝ)⁻¹ ^ L * ∑ c : Fin L → C, maxOmega ω (fun i ↦ (c i).1 j)) := by
          rw [mul_sub, inv_pow, inv_mul_cancel₀ (pow_ne_zero L hCpos.ne')]
          refine congrArg (1 - ·) ?_; rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = _ := by
          simp_rw [hcol, fLD_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_one, mul_sub, inv_mul_cancel₀ hnpos.ne']

private lemma expect_avgRadLR_eq_sum_fLR {q n ℓ L : ℕ} (hℓ : 1 ≤ ℓ) (hℓq : ℓ ≤ q) (hn : 0 < n)
    (C : Finset (Fin n → Fin q)) (hC : C.Nonempty) {ω : Fin L → ℝ}
    (hω : ω ∈ Optimization.piStdSimplex (Fin L)) :
    (C.card : ℝ)⁻¹ ^ L * ∑ c : Fin L → C, avgRadLR ω (phiLRVec ℓ ∘ (fun i ↦ (c i).1)) =
      (n : ℝ)⁻¹ * ∑ j : Fin n,
        fLR ℓ (fun a : Fin q ↦ (C.card : ℝ)⁻¹ * ((C.filter fun w ↦ w j = a).card : ℝ)) ω := by
  classical
  have : Nonempty ↥C := hC.to_subtype
  have hCpos : (0 : ℝ) < C.card := Nat.cast_pos.mpr hC.card_pos
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let P : Fin n → Fin q → ℝ := fun j a ↦
    (C.card : ℝ)⁻¹ * ((C.filter fun w : Fin n → Fin q ↦ w j = a).card : ℝ)
  have hcol : ∀ j : Fin n,
      (C.card : ℝ)⁻¹ ^ L * ∑ c : Fin L → C, maxOmegaLR ℓ ω (fun i ↦ (c i).1 j) =
        ∑ u : Fin L → Fin q, (∏ r : Fin L, P j (u r)) * maxOmegaLR ℓ ω u := fun j ↦ by
    rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin L → C))
      (fun c r ↦ (c r).1 j) (fun c ↦ maxOmegaLR ℓ ω (fun r ↦ (c r).1 j)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_congr rfl (fun c hc ↦ by rw [(Finset.mem_filter.mp hc).2]),
      Finset.sum_const, nsmul_eq_mul, ← mul_assoc]; congr 1
    let e : {c : Fin L → C // (fun r ↦ (c r).1 j) = u} ≃
        ∀ r : Fin L, {w : Fin n → Fin q // w ∈ C.filter fun w' ↦ w' j = u r} :=
      { toFun := fun c r ↦ ⟨(c.1 r).1, Finset.mem_filter.mpr ⟨(c.1 r).2, congrFun c.2 r⟩⟩
        invFun := fun f ↦ ⟨fun r ↦ ⟨(f r).1, (Finset.mem_filter.mp (f r).2).1⟩,
          funext fun r ↦ (Finset.mem_filter.mp (f r).2).2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    have hcard :
        ((Finset.univ.filter fun c : Fin L → C ↦ (fun r ↦ (c r).1 j) = u).card : ℝ) =
          ∏ r : Fin L, ((C.filter fun w : Fin n → Fin q ↦ w j = u r).card : ℝ) := by
      exact_mod_cast (by
        rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_pi]
        exact Finset.prod_congr rfl fun r _ ↦ Fintype.card_coe (C.filter fun w' ↦ w' j = u r))
    rw [hcard, show (C.card : ℝ)⁻¹ ^ L = ∏ _r : Fin L, (C.card : ℝ)⁻¹ by simp,
      ← Finset.prod_mul_distrib]
  dsimp only [P] at hcol
  calc (C.card : ℝ)⁻¹ ^ L * ∑ c : Fin L → C, avgRadLR ω (phiLRVec ℓ ∘ (fun i ↦ (c i).1))
      = (C.card : ℝ)⁻¹ ^ L * ((C.card : ℝ) ^ L -
          (n : ℝ)⁻¹ * ∑ j : Fin n, ∑ c : Fin L → C, maxOmegaLR ℓ ω (fun i ↦ (c i).1 j)) := by
          rw [Finset.sum_congr rfl fun c _ ↦ avgRadLR_eq_sum_sub_maxOmegaLR hℓ hℓq hn hω _,
            Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            Fintype.card_coe, nsmul_eq_mul, mul_one, Nat.cast_pow,
            Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    _ = 1 - (n : ℝ)⁻¹ * ∑ j : Fin n,
          ((C.card : ℝ)⁻¹ ^ L * ∑ c : Fin L → C, maxOmegaLR ℓ ω (fun i ↦ (c i).1 j)) := by
          rw [mul_sub, inv_pow, inv_mul_cancel₀ (pow_ne_zero L hCpos.ne')]
          refine congrArg (1 - ·) ?_; rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = _ := by
          simp_rw [hcol, fLR_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_one, mul_sub, inv_mul_cancel₀ hnpos.ne']

end ExpectationFormulas

/-! ### 1. Counterexample for `\label{thm:concave}` (`list-dec-function-props.tex:308-313`) -/

section ErratumThmConcave

private def errataCode1 : Finset (Fin 3 → Fin 4) :=
  {fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 2}

private lemma errataCode1_card : errataCode1.card = 3 := by
  decide

private lemma errataCode1_radCodeH_le : radCodeH errataCode1 ≤ (2 / 3 : ℝ) := by
  refine radCodeH_le_of_center (by decide : 0 < 3) (by norm_num) (fun j : Fin 3 ↦ ⟨j.1, by omega⟩)
    fun c hc ↦ ?_
  have hham : hammingDist c (fun j : Fin 3 ↦ ⟨j.1, by omega⟩) = 2 := by
    simp only [errataCode1, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl <;> decide
  rw [hham]; norm_num

/-- Counterexample for `\label{thm:concave}` (`list-dec-function-props.tex:308-313`):
over `[4]^3` with `L = 3`, `p = 2/3 ∈ (1/4, 3/4)`, and `ω = uniformDist 3`, the 3-word repetition
code `C = {000, 111, 222}` has `radCodeH C ≤ 2/3` and expected `avgRad (uniformDist 3)` equal to
`10/27 > 208/729 = fLD (Pqp 4 (2/3)) (uniformDist 3)`. -/
theorem erratum_thm_concave :
    ∃ (q L n : ℕ) (C : Finset (Fin n → Fin q)) (ω : Fin L → ℝ) (p : ℝ),
      3 ≤ q ∧ 2 ≤ L ∧ 0 < n ∧ L ≤ C.card ∧
      ω ∈ Optimization.piStdSimplex (Fin L) ∧
      1 / (q : ℝ) < p ∧ p < 1 - 1 / (q : ℝ) ∧
      radCodeH C ≤ p ∧
      fLD (Pqp q p) (uniformDist L) <
        (C.card : ℝ)⁻¹ ^ L * ∑ c : Fin L → C, avgRad ω (phiVec ∘ (fun i ↦ (c i).1)) := by
  refine ⟨4, 3, 3, errataCode1, uniformDist 3, 2 / 3, by decide, by decide, by decide,
    by rw [errataCode1_card], uniformDist_mem_stdSimplex (by decide), by norm_num, by norm_num,
    errataCode1_radCodeH_le, ?_⟩
  have hfilt1 : ∀ (j : Fin 3) (a : Fin 4),
      (errataCode1.filter fun w ↦ w j = a).card = if a.1 < 3 then 1 else 0 := by decide
  have hcol : ∀ j : Fin 3,
      (fun a : Fin 4 ↦ (errataCode1.card : ℝ)⁻¹ *
        ((errataCode1.filter fun w ↦ w j = a).card : ℝ)) =
        fun a : Fin 4 ↦ if a.1 < 3 then (1 / 3 : ℝ) else 0 := fun j ↦ by
    ext a; rw [errataCode1_card, hfilt1 j a]
    fin_cases a <;> norm_num
  have hcol_prob : ∀ j : Fin 3,
      (fun a : Fin 4 ↦ if a.1 < 3 then (1 / 3 : ℝ) else 0) ∈ Optimization.piStdSimplex (Fin 4) :=
    fun _ ↦ by
      rw [Optimization.mem_piStdSimplex_iff, ProbabilityTheory.isProbDist_iff]
      refine ⟨fun a ↦ by split_ifs <;> norm_num, ?_⟩
      rw [Fin.sum_univ_four]; norm_num
  have hLHS :
      (errataCode1.card : ℝ)⁻¹ ^ 3 *
          ∑ c : Fin 3 → errataCode1, avgRad (uniformDist 3) (phiVec ∘ (fun i ↦ (c i).1)) =
        (10 / 27 : ℝ) := by
    rw [expect_avgRad_eq_sum_fLD (by decide) (by decide) errataCode1
      (Finset.card_pos.mp (by rw [errataCode1_card]; decide))
      (uniformDist_mem_stdSimplex (by decide))]
    have hf : ∀ j : Fin 3,
        fLD (fun a : Fin 4 ↦ (errataCode1.card : ℝ)⁻¹ *
          ((errataCode1.filter fun w ↦ w j = a).card : ℝ)) (uniformDist 3) = (10 / 27 : ℝ) :=
      fun j ↦ by
        rw [hcol j, fLD_three_eq (by decide) (hcol_prob j), Fin.sum_univ_four, Fin.sum_univ_four]
        norm_num
    rw [Finset.sum_congr rfl fun j _ ↦ hf j, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  have hRHS : fLD (Pqp 4 (2 / 3)) (uniformDist 3) = (208 / 729 : ℝ) := by
    rw [fLD_three_eq (by decide) (isProbDist_Pqp (by decide) (by norm_num) (by norm_num)),
      Fin.sum_univ_four, Fin.sum_univ_four]
    norm_num [Pqp_apply]
  rw [hLHS, hRHS]; norm_num

end ErratumThmConcave

/-!
### 2. Counterexample for `\label{prop:lrschur_convex}` (`list-rec-function-property.tex:130`)
-/

section ErratumPropLRSchurConvex

private lemma fLR_Pqlp_3_2_3 (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    fLR 2 (Pqlp 3 2 p) (uniformDist 3) = (1 / 2 : ℝ) * p ^ 2 * (1 - p) := by
  rw [fLR_two_three_eq (by decide) (isProbDist_Pqlp (by decide) (by decide) hp0 hp1),
    Fin.sum_univ_three, Fin.sum_univ_three]
  norm_num [Pqlp_apply]; ring

/-- Counterexample for `\label{prop:lrschur_convex}` (`list-rec-function-property.tex:130`):
for `q = 3, ℓ = 2, L = 3` (`q > ℓ ≥ 2` and `L > ℓ`), `p ↦ fLR 2 (Pqlp 3 2 p) (uniformDist 3)` is
not concave on `[0, 1]`. -/
theorem erratum_prop_lrschur_convex_concave :
    ¬ ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun p ↦ fLR 2 (Pqlp 3 2 p) (uniformDist 3)) := by
  intro hconc
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 / 3 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hineq := hconc.2 h0 h1 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have hv0 : fLR 2 (Pqlp 3 2 0) (uniformDist 3) = 0 := by
    rw [fLR_Pqlp_3_2_3 0 le_rfl zero_le_one]; norm_num
  have hv1 : fLR 2 (Pqlp 3 2 (1 / 3)) (uniformDist 3) = 1 / 27 := by
    rw [fLR_Pqlp_3_2_3 (1 / 3) (by norm_num) (by norm_num)]; norm_num
  have hvm : fLR 2 (Pqlp 3 2 ((1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * (1 / 3 : ℝ))) (uniformDist 3) =
      5 / 432 := by
    have hmid : (1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * (1 / 3 : ℝ) = 1 / 6 := by norm_num
    rw [hmid, fLR_Pqlp_3_2_3 (1 / 6) (by norm_num) (by norm_num)]; norm_num
  simp only [smul_eq_mul, hv0, hv1] at hineq
  linarith [hvm]

/-- Explicit `n = 2` Jensen violation of `\label{prop:lrschur_convex}` (`q = 3, ℓ = 2, L = 3`)
for `p₀ = 0, p₁ = 1/3 ∈ [0, 1]`. -/
theorem erratum_prop_lrschur_convex_jensen :
    ∃ (q ℓ L n : ℕ) (p : Fin n → ℝ),
      ℓ < q ∧ 2 ≤ ℓ ∧ ℓ < L ∧ 0 < n ∧ (∀ i, p i ∈ Set.Icc (0 : ℝ) 1) ∧
      fLR ℓ (Pqlp q ℓ ((n : ℝ)⁻¹ * ∑ i : Fin n, p i)) (uniformDist L) <
        (n : ℝ)⁻¹ * ∑ i : Fin n, fLR ℓ (Pqlp q ℓ (p i)) (uniformDist L) := by
  refine ⟨3, 2, 3, 2, ![0, 1 / 3], by decide, by decide, by decide, by decide, ?_, ?_⟩
  · intro i
    fin_cases i
    · simp [Set.mem_Icc]
    · simp [Set.mem_Icc]; norm_num
  · rw [Fin.sum_univ_two, Fin.sum_univ_two]
    have hp0 : (![0, (1 / 3 : ℝ)] 0) = 0 := rfl
    have hp1 : (![0, (1 / 3 : ℝ)] 1) = 1 / 3 := rfl
    rw [hp0, hp1]
    have havg : ((2 : ℕ) : ℝ)⁻¹ * (0 + 1 / 3) = 1 / 6 := by norm_num
    rw [havg, fLR_Pqlp_3_2_3 (1 / 6) (by norm_num) (by norm_num),
      fLR_Pqlp_3_2_3 0 le_rfl zero_le_one, fLR_Pqlp_3_2_3 (1 / 3) (by norm_num) (by norm_num)]
    norm_num

end ErratumPropLRSchurConvex

/-! ### 3. Counterexample for `\label{thm:lrconcave}` (`list-rec-function-property.tex:135-140`) -/

section ErratumThmLRConcave

private def errataWord2 : Fin 5 → Fin 7 → Fin 5
  | 0 => ![0, 0, 0, 2, 2, 2, 2]
  | 1 => ![0, 0, 2, 0, 3, 3, 3]
  | 2 => ![1, 1, 3, 3, 0, 4, 4]
  | 3 => ![2, 2, 4, 1, 1, 0, 0]
  | 4 => ![3, 3, 1, 4, 4, 1, 1]

private def errataCode2 : Finset (Fin 7 → Fin 5) :=
  Finset.univ.image errataWord2

private lemma errataWord2_injective : Function.Injective errataWord2 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | (exfalso; have h := congrFun hij 0; have h5 := congrFun hij 5; simp [errataWord2] at h h5)

private lemma errataCode2_card : errataCode2.card = 5 := by
  rw [errataCode2, Finset.card_image_of_injective Finset.univ errataWord2_injective,
    Finset.card_univ, Fintype.card_fin]

private lemma errataCode2_radCodeLR_le : radCodeLR errataCode2 2 ≤ (4 / 7 : ℝ) := by
  let A₀₁ : LSet 5 2 := ⟨{0, 1}, by decide⟩
  refine radCodeLR_le_of_center (by decide : 0 < 7) (by norm_num) (fun _ ↦ A₀₁) fun c hc ↦ ?_
  obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hc
  have hdist : distLR (errataWord2 r) (fun _ ↦ A₀₁) ≤ 4 := by
    rw [distLR_def, Finset.card_filter, Fin.sum_univ_seven]
    fin_cases r <;> decide
  have : (distLR (errataWord2 r) (fun _ ↦ A₀₁) : ℝ) ≤ 4 := by exact_mod_cast hdist
  linarith

/-- Counterexample for `\label{thm:lrconcave}` (`list-rec-function-property.tex:135-140`):
over `[5]^7` with `ℓ = 2`, `L = 3`, `p = 4/7 ∈ (2/5, 3/5)`, and `ω = uniformDist 3`, the 5-word
code `errataCode2` has `radCodeLR C 2 ≤ 4/7` and expected `avgRadLR (uniformDist 3)` equal to
`128/875 > 50/343 = fLR 2 (Pqlp 5 2 (4/7)) (uniformDist 3)`. -/
theorem erratum_thm_lrconcave :
    ∃ (q ℓ L n : ℕ) (C : Finset (Fin n → Fin q)) (ω : Fin L → ℝ) (p : ℝ),
      ℓ < q ∧ 2 ≤ ℓ ∧ ℓ < L ∧ 0 < n ∧ L ≤ C.card ∧
      ω ∈ Optimization.piStdSimplex (Fin L) ∧
      (ℓ : ℝ) / (q : ℝ) < p ∧ p < 1 - (ℓ : ℝ) / (q : ℝ) ∧
      radCodeLR C ℓ ≤ p ∧
      fLR ℓ (Pqlp q ℓ p) (uniformDist L) <
        (C.card : ℝ)⁻¹ ^ L * ∑ c : Fin L → C, avgRadLR ω (phiLRVec ℓ ∘ (fun i ↦ (c i).1)) := by
  refine ⟨5, 2, 3, 7, errataCode2, uniformDist 3, 4 / 7, by decide, by decide, by decide, by decide,
    by rw [errataCode2_card]; decide, uniformDist_mem_stdSimplex (by decide),
    by norm_num, by norm_num, errataCode2_radCodeLR_le, ?_⟩
  let P_biased : Fin 5 → ℝ := ![2 / 5, 1 / 5, 1 / 5, 1 / 5, 0]
  let P_unif : Fin 5 → ℝ := fun _ ↦ 1 / 5
  have hP_biased_prob : P_biased ∈ Optimization.piStdSimplex (Fin 5) := by
    rw [Optimization.mem_piStdSimplex_iff, ProbabilityTheory.isProbDist_iff]
    refine ⟨fun a ↦ by fin_cases a <;> norm_num [P_biased], ?_⟩
    rw [Fin.sum_univ_five]; norm_num [P_biased]
  have hP_unif_prob : P_unif ∈ Optimization.piStdSimplex (Fin 5) := by
    rw [Optimization.mem_piStdSimplex_iff, ProbabilityTheory.isProbDist_iff]
    refine ⟨fun _ ↦ by norm_num [P_unif], ?_⟩
    rw [Fin.sum_univ_five]; norm_num [P_unif]
  have hfilt : ∀ (j : Fin 7) (a : Fin 5),
      (errataCode2.filter fun w ↦ w j = a).card =
        (Finset.univ.filter fun r : Fin 5 ↦ errataWord2 r j = a).card := fun j a ↦ by
    have himg : errataCode2.filter (fun w ↦ w j = a) =
        (Finset.univ.filter fun r : Fin 5 ↦ errataWord2 r j = a).image errataWord2 := by
      ext w
      simp only [errataCode2, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨⟨r, heq⟩, hw⟩ ↦ ⟨r, heq.symm ▸ hw, heq⟩,
        fun ⟨r, hr, heq⟩ ↦ ⟨⟨r, heq⟩, heq ▸ hr⟩⟩
    rw [himg, Finset.card_image_of_injective _ errataWord2_injective]
  have hc_tab : ∀ (j : Fin 7) (a : Fin 5),
      (Finset.univ.filter fun r : Fin 5 ↦ errataWord2 r j = a).card =
        if j.1 < 2 then (if a = 0 then 2 else if a.1 < 4 then 1 else 0) else 1 := by
    decide
  have hcol01 : ∀ j : Fin 7, j.1 < 2 →
      (fun a : Fin 5 ↦ (errataCode2.card : ℝ)⁻¹ *
        ((errataCode2.filter fun w ↦ w j = a).card : ℝ)) = P_biased := fun j hj ↦ by
    ext a; rw [errataCode2_card, hfilt j a, hc_tab j a]
    simp only [hj, ↓reduceIte]
    fin_cases a <;> norm_num [P_biased]
  have hcol26 : ∀ j : Fin 7, 2 ≤ j.1 →
      (fun a : Fin 5 ↦ (errataCode2.card : ℝ)⁻¹ *
        ((errataCode2.filter fun w ↦ w j = a).card : ℝ)) = P_unif := fun j hj ↦ by
    ext a; rw [errataCode2_card, hfilt j a, hc_tab j a]
    have hnot : ¬ j.1 < 2 := by omega
    simp only [hnot, ↓reduceIte]
    norm_num [P_unif]
  have hf_biased : fLR 2 P_biased (uniformDist 3) = (14 / 125 : ℝ) := by
    rw [fLR_two_three_eq (by decide) hP_biased_prob, Fin.sum_univ_five, Fin.sum_univ_five]
    norm_num [P_biased]
  have hf_unif : fLR 2 P_unif (uniformDist 3) = (20 / 125 : ℝ) := by
    rw [fLR_two_three_eq (by decide) hP_unif_prob, Fin.sum_univ_five, Fin.sum_univ_five]
    norm_num [P_unif]
  have hLHS :
      (errataCode2.card : ℝ)⁻¹ ^ 3 *
          ∑ c : Fin 3 → errataCode2, avgRadLR (uniformDist 3) (phiLRVec 2 ∘ (fun i ↦ (c i).1)) =
        (128 / 875 : ℝ) := by
    rw [expect_avgRadLR_eq_sum_fLR (by decide) (by decide) (by decide) errataCode2
      (Finset.card_pos.mp (by rw [errataCode2_card]; decide))
      (uniformDist_mem_stdSimplex (by decide))]
    have hj_val : ∀ j : Fin 7,
        fLR 2 (fun a : Fin 5 ↦ (errataCode2.card : ℝ)⁻¹ *
          ((errataCode2.filter fun w ↦ w j = a).card : ℝ)) (uniformDist 3) =
          if j.1 < 2 then (14 / 125 : ℝ) else (20 / 125 : ℝ) := fun j ↦ by
      by_cases hj : j.1 < 2
      · rw [hcol01 j hj, hf_biased]; simp only [hj, ↓reduceIte]
      · rw [hcol26 j (Nat.not_lt.mp hj), hf_unif]; simp only [hj, ↓reduceIte]
    rw [Finset.sum_congr rfl fun j _ ↦ hj_val j, Fin.sum_univ_seven]
    norm_num
  have hRHS : fLR 2 (Pqlp 5 2 (4 / 7)) (uniformDist 3) = (50 / 343 : ℝ) := by
    rw [fLR_two_three_eq (by decide) (isProbDist_Pqlp (by decide) (by decide)
      (by norm_num) (by norm_num)), Fin.sum_univ_five, Fin.sum_univ_five]
    norm_num [Pqlp_apply]
  rw [hLHS, hRHS]; norm_num

end ErratumThmLRConcave

/-!
### 4. Counterexamples for Omitting `L > ℓ`
-/

section ErratumMissingLLtL

private lemma plurL_eq_length_of_le {q ℓ L : ℕ} (hLℓ : L ≤ ℓ) (hℓq : ℓ ≤ q)
    (u : Fin L → Fin q) : plurL ℓ u = L := by
  classical
  have himg_le : (Finset.univ.image u).card ≤ ℓ :=
    (Finset.card_image_le.trans (by simp)).trans hLℓ
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_superset_card_eq himg_le (by simpa using hℓq)
  let A : LSet q ℓ := ⟨T, hTcard⟩
  refine le_antisymm (plurL_le u) ?_
  have hfilt : (Finset.univ.filter fun i : Fin L ↦ u i ∈ A.1) = Finset.univ :=
    Finset.filter_eq_self.mpr fun i _ ↦ hTS (Finset.mem_image_of_mem u (Finset.mem_univ i))
  rw [plurL_def]
  exact (le_of_eq (by simp [hfilt])).trans (Finset.le_sup (f := fun B : LSet q ℓ ↦
    (Finset.univ.filter fun i : Fin L ↦ u i ∈ B.1).card) (Finset.mem_univ A))

/-- At `q = 3, ℓ = 2, L = 2` (which satisfies `q ≥ 3, 1 ≤ ℓ < q, L ≥ 2` without `ℓ < L`),
both `constrConst 3 2 2` and `pStarLR 3 2 2` vanish, refuting `c_{q,ℓ,L} > 0` in
`\label{thm:list-dec-qary-postplotkin-constr}` (`list-dec-constr.tex:33-49`). -/
theorem erratum_constrConst_zero_of_le :
    constrConst 3 2 2 = 0 ∧ pStarLR 3 2 2 = 0 := by
  have hplur : ∀ u : Fin 2 → Fin 3, plurL 2 u = 2 :=
    fun u ↦ plurL_eq_length_of_le le_rfl (by decide) u
  have sum_fin2 : ∀ g : (Fin 2 → Fin 3) → ℝ,
      (∑ u : Fin 2 → Fin 3, g u) = ∑ a : Fin 3, ∑ b : Fin 3, g ![a, b] := fun g ↦ by
    let e : (Fin 2 → Fin 3) ≃ Fin 3 × Fin 3 :=
      { toFun := fun u ↦ (u 0, u 1)
        invFun := fun t ↦ ![t.1, t.2]
        left_inv := fun u ↦ funext fun i ↦ by fin_cases i <;> rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [Fintype.sum_equiv e g (fun t : Fin 3 × Fin 3 ↦ g ![t.1, t.2])
      (fun u ↦ congrArg g (e.left_inv u).symm), Fintype.sum_prod_type]
  have hch_nat : ∀ a b : Fin 3,
      (∑ c : Fin 3, Nat.choose (Finset.univ.filter fun r : Fin 2 ↦ ![a, b] r = c).card 2) =
        if a = b then 1 else 0 := by
    decide
  have hch : ∀ a b : Fin 3,
      (∑ c : Fin 3, (Nat.choose (Finset.univ.filter fun r : Fin 2 ↦ ![a, b] r = c).card 2 : ℝ)) =
        if a = b then (1 : ℝ) else 0 := fun a b ↦ by
    have h := congrArg (Nat.cast (R := ℝ)) (hch_nat a b)
    push_cast at h
    exact h
  constructor
  · rw [constrConst_def]
    simp_rw [hplur]
    rw [sum_fin2 (fun u ↦ ((2 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) *
      ((∑ a : Fin 3, (Nat.choose (Finset.univ.filter fun r : Fin 2 ↦ u r = a).card 2 : ℝ)) -
        (Nat.choose 2 2 : ℝ) / ((3 : ℕ) : ℝ)))]
    simp_rw [hch, Fin.sum_univ_three]
    norm_num
  · rw [pStarLR_def]
    simp_rw [hplur]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul]
    norm_num

/-- Whenever `L ≤ ℓ ≤ q`, any `(p, ℓ, L)`-list-recoverable code over `Fin q` has cardinality
strictly less than `L` (in particular, `≤ 1` at `q = 3, ℓ = 2, L = 2`), refuting both
`\label{thm:list-dec-qary-postplotkin-constr}` (`|C| = q * m` with `m ≥ 1`) and
`\label{thm:informal-lb}` (`|C| ≥ Ω_{q,ℓ,L}(1/ε)`) when `L ≤ ℓ`. -/
theorem erratum_listRecoverable_card_lt_of_le {q n ℓ L : ℕ} (hLℓ : L ≤ ℓ)
    (hℓq : ℓ ≤ q) {C : Finset (Fin n → Fin q)} {p : ℝ}
    (hLR : IsListRecoverable C p ℓ L) : C.card < L := by
  by_contra! hge
  obtain ⟨T, hTC, hTcard⟩ := Finset.exists_subset_card_eq hge
  have hY_ex : ∀ j : Fin n, ∃ A : LSet q ℓ, ∀ c ∈ T, c j ∈ A.1 := fun j ↦ by
    have himg : (T.image fun c ↦ c j).card ≤ ℓ :=
      (Finset.card_image_le.trans_eq hTcard).trans hLℓ
    obtain ⟨A, hAS, hAcard⟩ := Finset.exists_superset_card_eq himg (by simpa using hℓq)
    exact ⟨⟨A, hAcard⟩, fun c hc ↦ hAS (Finset.mem_image_of_mem _ hc)⟩
  choose Y hY using hY_ex
  have hsub : T ⊆ C ∩ listRecBall Y ⌊(n : ℝ) * p⌋₊ := fun c hc ↦ by
    refine Finset.mem_inter.mpr ⟨hTC hc, mem_listRecBall.mpr ?_⟩
    have h0 : distLR c Y = 0 := by
      rw [distLR_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun j _ ↦ not_not.mpr (hY j c hc)
    rw [h0]; exact Nat.zero_le _
  have hlt := (Finset.card_le_card hsub).trans_lt ((isListRecoverable_iff.mp hLR) Y)
  omega

/-- Direct negation of `\label{thm:informal-lb}` (`intro.tex:46-48`) at `q = 3, ℓ = 2, L = 2`
(where `q ≥ 3`, `1 ≤ ℓ < q`, `L ≥ 2` all hold, omitting `L > ℓ`): no constant `c_lb > 0`
admits `(pStarLR 3 2 2 + ε, 2, 2)`-list-recoverable codes of size at least `c_lb / ε` even when
restricted to `0 < ε < 1` (so `p = pStarLR 3 2 2 + ε ∈ (0, 1)`). -/
theorem erratum_informal_lb_false_at_L_le_ell :
    ¬ ∃ c_lb : ℝ, 0 < c_lb ∧ ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ (n : ℕ) (C : Finset (Fin n → Fin 3)),
        IsListRecoverable C (pStarLR 3 2 2 + ε) 2 2 ∧ c_lb / ε ≤ (C.card : ℝ) := by
  rintro ⟨c_lb, hc_pos, hspec⟩
  let eps : ℝ := min (c_lb / 2) (1 / 2)
  have heps_pos : 0 < eps := lt_min (by positivity) (by norm_num)
  have heps_lt : eps < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have heps_le : eps ≤ c_lb / 2 := min_le_left _ _
  obtain ⟨n, C, hLR, hcard⟩ := hspec eps heps_pos heps_lt
  have hlt2 : C.card < 2 := erratum_listRecoverable_card_lt_of_le le_rfl (by decide) hLR
  have hle1 : (C.card : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp hlt2
  have htwo : (2 : ℝ) ≤ c_lb / eps := by
    rw [le_div_iff₀ heps_pos]
    linarith
  linarith

end ErratumMissingLLtL

end Papers.arxiv_2309_01800
