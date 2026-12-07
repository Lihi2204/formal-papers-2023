module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Iyer, Anup Rao, "XOR Lemmas for
   Communication via Marginal Information", arXiv:2312.03076v3, https://arxiv.org/abs/2312.03076v3.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03076.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Smoothing Definitions and Majority-Decoding Chernoff Bound

Shared definitions and majority-block Chernoff bound for Section 7.1 (`sim-analysis-2.tex:215-260`)
of Iyer and Rao, *XOR Lemmas for Communication via Marginal Information* (arXiv:2312.03076):

* `IsBetaSmooth`: $\beta$-smoothness of a bit-by-bit protocol distribution.
* `majorityBool`, `biasedBlockWeight`: odd-length majority decoding and $\beta$-biased block weight.
* `majority_error_le`: $\Pr_{r \sim s_a}[\mathrm{maj}(r) \neq a] \le \exp(-4 \beta^2 K)$.
-/

public section

namespace Papers.arxiv_2312_03076

open Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal

section SmoothingDefs

/-- **Definition (`sim-analysis-2.tex:218-220`)**:
A protocol distribution `p` with `C` messages satisfying `M j = Bool` for all `j > 1` is
`β`-smooth if for all `i > 1` and `(x, y, m) ∈ p.support`,
`|p(m_i | x, y, m_{<i}) - 1/2| ≤ β`. -/
@[expose] def IsBetaSmooth {X Y : Type*}
    {C : ℕ} {M : Fin (C + 1) → Type}
    (p : PMF (X × Y × Transcript M)) (β : ℝ) : Prop :=
  (∀ j : Fin (C + 1), 1 < j.val → M j = Bool) ∧
  ∀ (x : X) (y : Y) (m : Transcript M) (i : Fin (C + 1)),
    1 < i.val → (x, y, m) ∈ p.support →
    |condMsgGivenXY p i x y m - (1 / 2 : ℝ)| ≤ β

/-- Majority decoding of a block of `2 * K + 1` bits: returns `true` iff strictly more than `K`
bits are `true` (equivalently `∑ j, boolSign (r j) ≤ 0` when `true` has sign `-1`). -/
@[expose] def majorityBool {K : ℕ} (r : Fin (2 * K + 1) → Bool) : Bool :=
  decide (K < (Finset.univ.filter fun j => r j = true).card)

/-- `s_a(r)` (`sim-analysis-2.tex:232`): product of `2 * K + 1` independent bits biased by `β`
toward `a`. -/
@[expose] noncomputable def biasedBlockWeight {K : ℕ} (β : ℝ) (a : Bool)
    (r : Fin (2 * K + 1) → Bool) : ℝ :=
  ∏ j : Fin (2 * K + 1), ((1 / 2 : ℝ) + boolSign (xor a (r j)) * β)

theorem biasedBlockWeight_nonneg {K : ℕ} {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1 / 4)
    (a : Bool) (r : Fin (2 * K + 1) → Bool) :
    0 ≤ biasedBlockWeight β a r := by
  refine Finset.prod_nonneg fun j _ => ?_
  cases xor a (r j) <;> simp [boolSign_eq_ite] <;> linarith

theorem biasedBlockWeight_pos {K : ℕ} {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1 / 4)
    (a : Bool) (r : Fin (2 * K + 1) → Bool) :
    0 < biasedBlockWeight β a r := by
  refine Finset.prod_pos fun j _ => ?_
  cases xor a (r j) <;> simp [boolSign_eq_ite] <;> linarith

theorem sum_biasedBlockWeight {K : ℕ} (β : ℝ) (a : Bool) :
    ∑ r : Fin (2 * K + 1) → Bool, biasedBlockWeight β a r = 1 := by
  unfold biasedBlockWeight
  rw [← Fintype.prod_sum (fun (_ : Fin (2 * K + 1)) (b : Bool) =>
    (1 / 2 : ℝ) + boolSign (xor a b) * β)]
  refine Finset.prod_eq_one fun j _ => ?_
  rw [Fintype.sum_bool]
  cases a <;> simp [boolSign_eq_ite] <;> ring

/-- Elementary Bhattacharyya / Chernoff bound for odd majority decoding (`sim-analysis-2.tex:257`):
for `0 < β ≤ 1/4` and `r ~ s_a` on `2 * K + 1` bits,
`Pr[majorityBool r ≠ a] ≤ (1 - 4 * β ^ 2) ^ K ≤ exp (-4 * β ^ 2 * K)`. -/
theorem majority_error_le {K : ℕ} {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 4) (a : Bool) :
    (∑ r : Fin (2 * K + 1) → Bool,
      if majorityBool r ≠ a then biasedBlockWeight β a r else 0) ≤
    Real.exp (-4 * β ^ 2 * (K : ℝ)) := by
  classical
  have hterm : ∀ r : Fin (2 * K + 1) → Bool, majorityBool r ≠ a →
      biasedBlockWeight β a r ≤ ((1 / 4 : ℝ) - β ^ 2) ^ K * (1 / 2 : ℝ) := by
    intro r hbad
    set nEq := (Finset.univ.filter fun j : Fin (2 * K + 1) => r j = a).card
    set nNe := (Finset.univ.filter fun j : Fin (2 * K + 1) => r j ≠ a).card
    have hsum_n : nEq + nNe = 2 * K + 1 := by
      have hdisj : Disjoint (Finset.univ.filter fun j : Fin (2 * K + 1) => r j = a)
          (Finset.univ.filter fun j : Fin (2 * K + 1) => r j ≠ a) := by
        rw [Finset.disjoint_filter]; intro j _ h1 h2; exact h2 h1
      have hunion : (Finset.univ.filter fun j : Fin (2 * K + 1) => r j = a) ∪
          (Finset.univ.filter fun j : Fin (2 * K + 1) => r j ≠ a) = Finset.univ := by
        ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact em _
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    have hnEq_le : nEq ≤ K := by
      unfold majorityBool at hbad
      cases a
      · simp only [ne_eq, decide_eq_false_iff_not, not_lt] at hbad
        have hne_gt : K < (Finset.univ.filter fun j => r j = true).card := by
          by_contra hc; simp [hc] at hbad
        have h1 : (Finset.univ.filter fun j : Fin (2 * K + 1) => r j = true) =
            (Finset.univ.filter fun j : Fin (2 * K + 1) => r j ≠ false) := by
          ext j; cases r j <;> simp
        rw [h1] at hne_gt; omega
      · have h1 : ¬ (K < (Finset.univ.filter fun j => r j = true).card) := by
          intro hc; simp [hc] at hbad
        omega
    have hw_eq : biasedBlockWeight β a r =
        (1 / 2 + β) ^ nEq * (1 / 2 - β) ^ nNe := by
      unfold biasedBlockWeight
      have hdisj : Disjoint (Finset.univ.filter fun j : Fin (2 * K + 1) => r j = a)
          (Finset.univ.filter fun j : Fin (2 * K + 1) => r j ≠ a) := by
        rw [Finset.disjoint_filter]; intro j _ h1 h2; exact h2 h1
      have hunion : (Finset.univ.filter fun j : Fin (2 * K + 1) => r j = a) ∪
          (Finset.univ.filter fun j : Fin (2 * K + 1) => r j ≠ a) = Finset.univ := by
        ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact em _
      rw [← hunion, Finset.prod_union hdisj]
      congr 1
      · calc
          ∏ j ∈ Finset.univ.filter (fun j => r j = a), ((1 / 2 : ℝ) + boolSign (xor a (r j)) * β)
            = ∏ _j ∈ Finset.univ.filter (fun j => r j = a), (1 / 2 + β) := by
              refine Finset.prod_congr rfl fun j hj => ?_
              have heq := (Finset.mem_filter.mp hj).2
              rw [heq, Bool.xor_self, boolSign_false, one_mul]
          _ = (1 / 2 + β) ^ nEq := by rw [Finset.prod_const]
      · calc
          ∏ j ∈ Finset.univ.filter (fun j => r j ≠ a), ((1 / 2 : ℝ) + boolSign (xor a (r j)) * β)
            = ∏ _j ∈ Finset.univ.filter (fun j => r j ≠ a), (1 / 2 - β) := by
              refine Finset.prod_congr rfl fun j hj => ?_
              have hne := (Finset.mem_filter.mp hj).2
              have hxor : xor a (r j) = true := by cases a <;> cases h : r j <;> simp_all
              rw [hxor, boolSign_true]; ring
          _ = (1 / 2 - β) ^ nNe := by rw [Finset.prod_const]
    rw [hw_eq]
    have hdiff : nNe = nEq + (nNe - nEq) := by omega
    have hrem : 2 * (K - nEq) + 1 = nNe - nEq := by omega
    have hsplit : (1 / 2 + β) ^ nEq * (1 / 2 - β) ^ nNe =
        ((1 / 4 : ℝ) - β ^ 2) ^ nEq * (1 / 2 - β) ^ (2 * (K - nEq) + 1) := by
      conv_lhs => rw [hdiff, pow_add, ← mul_assoc, ← mul_pow]
      rw [hrem]; ring_nf
    rw [hsplit]
    have hstep1 : (1 / 2 - β) ^ (2 * (K - nEq) + 1) =
        ((1 / 2 - β) ^ 2) ^ (K - nEq) * (1 / 2 - β) := by
      rw [pow_succ, pow_mul]
    rw [hstep1]
    have hsq : (1 / 2 - β) ^ 2 ≤ (1 / 4 : ℝ) - β ^ 2 := by nlinarith
    have hpow : ((1 / 2 - β) ^ 2) ^ (K - nEq) ≤ ((1 / 4 : ℝ) - β ^ 2) ^ (K - nEq) :=
      pow_le_pow_left₀ (sq_nonneg _) hsq _
    have hprod_le : ((1 / 4 : ℝ) - β ^ 2) ^ nEq * (((1 / 2 - β) ^ 2) ^ (K - nEq) * (1 / 2 - β)) ≤
        ((1 / 4 : ℝ) - β ^ 2) ^ nEq * (((1 / 4 : ℝ) - β ^ 2) ^ (K - nEq) * (1 / 2 : ℝ)) := by
      have h1 : 0 ≤ ((1 / 4 : ℝ) - β ^ 2) ^ nEq := by
        refine pow_nonneg (by nlinarith) _
      have h2 : ((1 / 2 - β) ^ 2) ^ (K - nEq) * (1 / 2 - β) ≤
          ((1 / 4 : ℝ) - β ^ 2) ^ (K - nEq) * (1 / 2 : ℝ) :=
        mul_le_mul hpow (by linarith) (by linarith) (pow_nonneg (by nlinarith) _)
      exact mul_le_mul_of_nonneg_left h2 h1
    refine hprod_le.trans_eq ?_
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hnEq_le]
  calc
    (∑ r : Fin (2 * K + 1) → Bool, if majorityBool r ≠ a then biasedBlockWeight β a r else 0)
      ≤ ∑ r : Fin (2 * K + 1) → Bool, ((1 / 4 : ℝ) - β ^ 2) ^ K * (1 / 2 : ℝ) := by
        refine Finset.sum_le_sum fun r _ => ?_
        split_ifs with hbad
        · exact hterm r hbad
        · exact mul_nonneg (pow_nonneg (by nlinarith) _) (by norm_num)
    _ = ((2 : ℝ) ^ (2 * K + 1)) * (((1 / 4 : ℝ) - β ^ 2) ^ K * (1 / 2 : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul]; push_cast; rfl
    _ = (1 - 4 * β ^ 2) ^ K := by
        rw [pow_succ, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
        have : (4 : ℝ) ^ K * 2 * (((1 / 4 : ℝ) - β ^ 2) ^ K * (1 / 2 : ℝ)) =
            (4 * ((1 / 4 : ℝ) - β ^ 2)) ^ K := by rw [mul_pow]; ring
        rw [this]; ring_nf
    _ ≤ Real.exp (-4 * β ^ 2 * (K : ℝ)) := by
        have h1 : 1 - 4 * β ^ 2 ≤ Real.exp (-4 * β ^ 2) := by
          have := Real.add_one_le_exp (-4 * β ^ 2); linarith
        calc
          (1 - 4 * β ^ 2) ^ K ≤ (Real.exp (-4 * β ^ 2)) ^ K :=
            pow_le_pow_left₀ (by nlinarith) h1 K
          _ = Real.exp (-4 * β ^ 2 * (K : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf

end SmoothingDefs

theorem biasedBlockWeight_eq {K : ℕ} (β : ℝ) (a : Bool) (r : Fin (2 * K + 1) → Bool) :
    biasedBlockWeight β a r =
      ∏ j : Fin (2 * K + 1), ((1 / 2 : ℝ) + boolSign (xor a (r j)) * β) := rfl

end Papers.arxiv_2312_03076
