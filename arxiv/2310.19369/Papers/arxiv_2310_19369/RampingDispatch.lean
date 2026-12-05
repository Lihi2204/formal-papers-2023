module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Cardona-Vasquez, Thomas Klatzer, and
   Sonja Wogrin, "Enhancing Time Series Aggregation For Power System Optimization Models:
   Incorporating Network and Ramping Constraints", arXiv:2310.19369 (v1),
   https://arxiv.org/abs/2310.19369v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ramping-Constrained Economic Dispatch LP `(4a)–(4e)` and Weak Duality

Formalization of the single-bus ramping-constrained Economic Dispatch linear program `(4a)–(4e)`
from Section III-B of David Cardona-Vasquez,
Thomas Klatzer, and Sonja Wogrin, *Enhancing Time Series Aggregation For Power System Optimization
Models: Incorporating Network and Ramping Constraints* (`arXiv:2310.19369v1`), including
block-restricted duality-gap identities, weak LP duality, and complementary slackness.

## Main declarations

- `Papers.arxiv_2310_19369.rmpInDual`, `Papers.arxiv_2310_19369.rmpOutDual`,
  `Papers.arxiv_2310_19369.sum_rmpInDual_sub_rmpOutDual`,
  `Papers.arxiv_2310_19369.sum_if_succ_sub_castSucc_eq`,
  `Papers.arxiv_2310_19369.sum_finset_rmpDualDiff_eq`,
  `Papers.arxiv_2310_19369.rmpFinset_gap_eq`.
- `Papers.arxiv_2310_19369.rmpFullObj`, `Papers.arxiv_2310_19369.IsRmpFullFeasible`,
  `Papers.arxiv_2310_19369.IsRmpFullOptimal`, `Papers.arxiv_2310_19369.rmpDualObj`,
  `Papers.arxiv_2310_19369.IsRmpDualFeasible`, `Papers.arxiv_2310_19369.IsRmpDualOptimal`.
- `Papers.arxiv_2310_19369.rmpFullObj_sub_rmpDualObj_eq`,
  `Papers.arxiv_2310_19369.rmp_weak_duality`,
  `Papers.arxiv_2310_19369.rmp_complementary_slackness_iff`,
  `Papers.arxiv_2310_19369.isRmpFullOptimal_of_duality_eq`,
  `Papers.arxiv_2310_19369.isRmpDualOptimal_of_duality_eq`,
  `Papers.arxiv_2310_19369.isRmpFullOptimal_of_complementary_slackness`,
  `Papers.arxiv_2310_19369.isRmpDualOptimal_of_complementary_slackness`.

## Source correspondence

- `bare_jrnl.tex`, Section III-B (`\label{ssec:ramping}`, lines 767–785): formulation
  `(4a)–(4e)` over `Fin (N + 1)` periods and
  `Fin N` consecutive transitions, with explicit nonnegativity `0 ≤ nsp`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_19369

/-! ### 1. Ramping Dual Indexing and Block-Restricted Gap Identity -/

section RmpDualIndexing

/-- Incoming ramping dual multiplier at period `k : Fin (N + 1)` from transition `k - 1 → k`. -/
def rmpInDual {N : ℕ} (mu : Fin N → ℝ) (k : Fin (N + 1)) : ℝ :=
  if h : 0 < k.val then mu ⟨k.val - 1, by omega⟩ else 0

lemma rmpInDual_def {N : ℕ} (mu : Fin N → ℝ) (k : Fin (N + 1)) :
    rmpInDual mu k = if h : 0 < k.val then mu ⟨k.val - 1, by omega⟩ else 0 := rfl

@[simp, grind =] lemma rmpInDual_zero {N : ℕ} (mu : Fin N → ℝ) : rmpInDual mu 0 = 0 := by
  simp [rmpInDual_def]

@[simp, grind =] lemma rmpInDual_succ {N : ℕ} (mu : Fin N → ℝ) (j : Fin N) :
    rmpInDual mu j.succ = mu j := by simp [rmpInDual_def]

/-- Outgoing ramping dual multiplier at period `k : Fin (N + 1)` to transition `k → k + 1`. -/
def rmpOutDual {N : ℕ} (mu : Fin N → ℝ) (k : Fin (N + 1)) : ℝ :=
  if h : k.val < N then mu ⟨k.val, h⟩ else 0

lemma rmpOutDual_def {N : ℕ} (mu : Fin N → ℝ) (k : Fin (N + 1)) :
    rmpOutDual mu k = if h : k.val < N then mu ⟨k.val, h⟩ else 0 := rfl

@[simp, grind =] lemma rmpOutDual_castSucc {N : ℕ} (mu : Fin N → ℝ) (j : Fin N) :
    rmpOutDual mu j.castSucc = mu j := by simp [rmpOutDual_def]

@[simp, grind =] lemma rmpOutDual_last {N : ℕ} (mu : Fin N → ℝ) :
    rmpOutDual mu (Fin.last N) = 0 := by simp [rmpOutDual_def]

/-- Telescoping sum of net ramping dual multipliers across the entire horizon vanishes. -/
theorem sum_rmpInDual_sub_rmpOutDual {N : ℕ} (mu : Fin N → ℝ) :
    ∑ k : Fin (N + 1), (rmpInDual mu k - rmpOutDual mu k) = 0 := by
  have h1 : ∑ k : Fin (N + 1), rmpInDual mu k = ∑ j : Fin N, mu j := by rw [Fin.sum_univ_succ]; simp
  have h2 : ∑ k : Fin (N + 1), rmpOutDual mu k = ∑ j : Fin N, mu j := by
    rw [Fin.sum_univ_castSucc]; simp
  rw [Finset.sum_sub_distrib, h1, h2, sub_self]

/-- Difference between incoming and outgoing indicator sums at `k` equals
`rmpInDual v k - rmpOutDual v k`. -/
theorem sum_if_succ_sub_castSucc_eq {N : ℕ} (k : Fin (N + 1)) (v : Fin N → ℝ) :
    (∑ j : Fin N, (if k = j.succ then v j else 0) -
      ∑ j : Fin N, (if k = j.castSucc then v j else 0)) = rmpInDual v k - rmpOutDual v k := by
  have hIn : (∑ j : Fin N, if k = j.succ then v j else 0) = rmpInDual v k := by
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j₀, rfl⟩
    · rw [rmpInDual_zero]; exact Finset.sum_eq_zero fun j _ ↦
        ite_eq_right_iff.2 fun h ↦ absurd h.symm (Fin.succ_ne_zero j)
    · rw [rmpInDual_succ, Finset.sum_eq_single j₀ (fun j _ hj ↦ ite_eq_right_iff.2 fun h ↦
        absurd (Fin.succ_inj.mp h).symm hj) (by simp)]; simp
  have hOut : (∑ j : Fin N, if k = j.castSucc then v j else 0) = rmpOutDual v k := by
    by_cases hkN : k.val < N
    · rw [show k = Fin.castSucc ⟨k.val, hkN⟩ from by ext; simp, rmpOutDual_castSucc,
        Finset.sum_eq_single ⟨k.val, hkN⟩ (fun j _ hj ↦ ite_eq_right_iff.2 fun h ↦
          absurd (Fin.castSucc_inj.mp h).symm hj) (by simp)]; simp
    · rw [show k = Fin.last N from Fin.ext (by simp; omega), rmpOutDual_last]
      exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.2 fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
  rw [hIn, hOut]

private lemma sum2_mul_eq_zero_iff {α β : Type*} [Fintype α] [Fintype β] {f g : α → β → ℝ}
    (hf : ∀ a b, 0 ≤ f a b) (hg : ∀ a b, 0 ≤ g a b) :
    (∑ a, ∑ b, f a b * g a b = 0) ↔ ∀ a b, f a b * g a b = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
    Finset.sum_nonneg fun b _ ↦ mul_nonneg (hf a b) (hg a b)]
  exact forall_congr' fun a ↦ by
    simpa only [Finset.mem_univ, forall_true_left] using Finset.sum_eq_zero_iff_of_nonneg
      (s := (Finset.univ : Finset β)) fun b _ ↦ mul_nonneg (hf a b) (hg a b)

private lemma add7_eq_zero_iff {a1 a2 a3 a4 a5 a6 a7 : ℝ} (h1 : 0 ≤ a1) (h2 : 0 ≤ a2)
    (h3 : 0 ≤ a3) (h4 : 0 ≤ a4) (h5 : 0 ≤ a5) (h6 : 0 ≤ a6) (h7 : 0 ≤ a7) :
    a1 + a2 + a3 + a4 + a5 + a6 + a7 = 0 ↔
      a1 = 0 ∧ a2 = 0 ∧ a3 = 0 ∧ a4 = 0 ∧ a5 = 0 ∧ a6 = 0 ∧ a7 = 0 := by
  rw [add_eq_zero_iff_of_nonneg (by linarith) h7, add_eq_zero_iff_of_nonneg (by linarith) h6,
    add_eq_zero_iff_of_nonneg (by linarith) h5, add_eq_zero_iff_of_nonneg (by linarith) h4,
    add_eq_zero_iff_of_nonneg (by linarith) h3, add_eq_zero_iff_of_nonneg h1 h2]
  simp only [and_assoc]

/-- Telescoping block identity for net incoming/outgoing ramping duals over `s`. -/
theorem sum_finset_rmpDualDiff_eq {N : ℕ} (s : Finset (Fin (N + 1))) (mu : Fin N → ℝ)
    (x : Fin (N + 1) → ℝ) (hbnd : ∀ j : Fin N, (j.castSucc ∈ s ↔ j.succ ∈ s) ∨ mu j = 0) :
    ∑ k ∈ s, (rmpInDual mu k - rmpOutDual mu k) * x k =
      ∑ j : Fin N with j.castSucc ∈ s ∧ j.succ ∈ s, mu j * (x j.succ - x j.castSucc) := by
  have h1 : ∑ k ∈ s, rmpInDual mu k * x k =
      ∑ j : Fin N with j.castSucc ∈ s ∧ j.succ ∈ s, mu j * x j.succ := by
    rw [show ∑ k ∈ s, rmpInDual mu k * x k = ∑ k, if k ∈ s then rmpInDual mu k * x k else 0 from
      by rw [← Finset.sum_filter]; simp, Fin.sum_univ_succ]
    simp only [rmpInDual_zero, zero_mul, ite_self, zero_add]
    simp_rw [show ∀ j : Fin N, (if j.succ ∈ s then rmpInDual mu j.succ * x j.succ else 0) =
      if j.castSucc ∈ s ∧ j.succ ∈ s then mu j * x j.succ else 0 from fun j ↦ by
        rcases hbnd j with hiff | h0 <;> [simp [hiff]; simp [h0]], ← Finset.sum_filter]
  have h2 : ∑ k ∈ s, rmpOutDual mu k * x k =
      ∑ j : Fin N with j.castSucc ∈ s ∧ j.succ ∈ s, mu j * x j.castSucc := by
    rw [show ∑ k ∈ s, rmpOutDual mu k * x k = ∑ k, if k ∈ s then rmpOutDual mu k * x k else 0 from
      by rw [← Finset.sum_filter]; simp, Fin.sum_univ_castSucc]
    simp only [rmpOutDual_last, zero_mul, ite_self, add_zero]
    simp_rw [show ∀ j : Fin N, (if j.castSucc ∈ s then rmpOutDual mu j.castSucc * x j.castSucc
        else 0) = if j.castSucc ∈ s ∧ j.succ ∈ s then mu j * x j.castSucc else 0 from fun j ↦ by
      rcases hbnd j with hiff | h0 <;> [simp [hiff]; simp [h0]], ← Finset.sum_filter]
  simp_rw [sub_mul, Finset.sum_sub_distrib, h1, h2, ← Finset.sum_sub_distrib, ← mul_sub]

/-- Exact block-restricted primal-dual gap identity on `s : Finset (Fin (N + 1))` when boundary
ramping duals across `s` vanish. -/
theorem rmpFinset_gap_eq {N : ℕ} {W Th : Type*} [Fintype W] [Fintype Th]
    (s : Finset (Fin (N + 1))) {vcW : W → ℝ} {vcT : Th → ℝ} {vcNsp : ℝ}
    {pMinW : W → ℝ} {pMaxW : W → Fin (N + 1) → ℝ} {pMinT : Th → ℝ} {pMaxT : Th → Fin (N + 1) → ℝ}
    {D : Fin (N + 1) → ℝ} {ru rd : Th → ℝ} {pW : W → Fin (N + 1) → ℝ}
    {pT : Th → Fin (N + 1) → ℝ} {nsp mc : Fin (N + 1) → ℝ} {muUp muDn : Th → Fin N → ℝ}
    {nuLoW nuHiW : W → Fin (N + 1) → ℝ} {nuLoT nuHiT : Th → Fin (N + 1) → ℝ}
    (hbal : ∀ k ∈ s, (∑ w, pW w k) + (∑ t, pT t k) + nsp k = D k)
    (hstatW : ∀ w k, mc k = vcW w - nuLoW w k + nuHiW w k)
    (hstatT : ∀ t k, mc k = vcT t + (rmpInDual (muUp t) k - rmpOutDual (muUp t) k) -
      (rmpInDual (muDn t) k - rmpOutDual (muDn t) k) - nuLoT t k + nuHiT t k)
    (hbnd : ∀ t (j : Fin N), (j.castSucc ∈ s ↔ j.succ ∈ s) ∨ (muUp t j = 0 ∧ muDn t j = 0)) :
    ((∑ w, ∑ k ∈ s, vcW w * pW w k) + (∑ t, ∑ k ∈ s, vcT t * pT t k) + ∑ k ∈ s, vcNsp * nsp k) -
      ((∑ k ∈ s, mc k * D k) - (∑ t, ∑ j with j.castSucc ∈ s ∧ j.succ ∈ s, muUp t j * ru t) -
        (∑ t, ∑ j with j.castSucc ∈ s ∧ j.succ ∈ s, muDn t j * rd t) +
        (∑ w, ∑ k ∈ s, nuLoW w k * pMinW w) - (∑ w, ∑ k ∈ s, nuHiW w k * pMaxW w k) +
        (∑ t, ∑ k ∈ s, nuLoT t k * pMinT t) - (∑ t, ∑ k ∈ s, nuHiT t k * pMaxT t k)) =
    (∑ k ∈ s, (vcNsp - mc k) * nsp k) + (∑ w, ∑ k ∈ s, nuLoW w k * (pW w k - pMinW w)) +
    (∑ w, ∑ k ∈ s, nuHiW w k * (pMaxW w k - pW w k)) +
    (∑ t, ∑ k ∈ s, nuLoT t k * (pT t k - pMinT t)) +
    (∑ t, ∑ k ∈ s, nuHiT t k * (pMaxT t k - pT t k)) +
    (∑ t, ∑ j with j.castSucc ∈ s ∧ j.succ ∈ s,
      muUp t j * (ru t - (pT t j.succ - pT t j.castSucc))) +
    (∑ t, ∑ j with j.castSucc ∈ s ∧ j.succ ∈ s,
      muDn t j * (rd t - (pT t j.castSucc - pT t j.succ))) := by
  have hDsum : ∑ k ∈ s, mc k * D k = (∑ w, ∑ k ∈ s, mc k * pW w k) +
      (∑ t, ∑ k ∈ s, mc k * pT t k) + ∑ k ∈ s, mc k * nsp k := by
    calc ∑ k ∈ s, mc k * D k = ∑ k ∈ s, mc k * ((∑ w, pW w k) + (∑ t, pT t k) + nsp k) :=
          Finset.sum_congr rfl fun k hk ↦ by rw [hbal k hk]
      _ = _ := by
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        rw [Finset.sum_comm (f := fun k w ↦ mc k * pW w k),
          Finset.sum_comm (f := fun k t ↦ mc k * pT t k)]
  have hW : ∑ w, ∑ k ∈ s, (vcW w - mc k) * pW w k =
      (∑ w, ∑ k ∈ s, nuLoW w k * pW w k) - ∑ w, ∑ k ∈ s, nuHiW w k * pW w k := by
    simp_rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun k _ ↦ by rw [hstatW w k]; ring
  have hU : ∑ t, ∑ j with j.castSucc ∈ s ∧ j.succ ∈ s,
        muUp t j * (pT t j.succ - pT t j.castSucc) =
      ∑ t, ∑ k ∈ s, (rmpInDual (muUp t) k - rmpOutDual (muUp t) k) * pT t k :=
    Finset.sum_congr rfl fun t _ ↦
      (sum_finset_rmpDualDiff_eq s (muUp t) (pT t) fun j ↦ (hbnd t j).imp id And.left).symm
  have hD : -(∑ t, ∑ j with j.castSucc ∈ s ∧ j.succ ∈ s,
        muDn t j * (pT t j.castSucc - pT t j.succ)) =
      ∑ t, ∑ k ∈ s, (rmpInDual (muDn t) k - rmpOutDual (muDn t) k) * pT t k := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← (sum_finset_rmpDualDiff_eq s (muDn t) (pT t)
      fun j ↦ (hbnd t j).imp id And.right).symm, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hT : ∑ t, ∑ k ∈ s, (vcT t - mc k) * pT t k =
      -(∑ t, ∑ j with j.castSucc ∈ s ∧ j.succ ∈ s, muUp t j * (pT t j.succ - pT t j.castSucc)) -
      (∑ t, ∑ j with j.castSucc ∈ s ∧ j.succ ∈ s, muDn t j * (pT t j.castSucc - pT t j.succ)) +
      (∑ t, ∑ k ∈ s, nuLoT t k * pT t k) - (∑ t, ∑ k ∈ s, nuHiT t k * pT t k) := by
    rw [show -(∑ t, ∑ j with j.castSucc ∈ s ∧ j.succ ∈ s,
          muUp t j * (pT t j.succ - pT t j.castSucc)) -
        (∑ t, ∑ j with j.castSucc ∈ s ∧ j.succ ∈ s,
          muDn t j * (pT t j.castSucc - pT t j.succ)) =
        (∑ t, ∑ k ∈ s, (rmpInDual (muDn t) k - rmpOutDual (muDn t) k) * pT t k) -
        ∑ t, ∑ k ∈ s, (rmpInDual (muUp t) k - rmpOutDual (muUp t) k) * pT t k from by linarith]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun k _ ↦ by rw [hstatT t k]; ring
  rw [hDsum, show ((∑ w, ∑ k ∈ s, vcW w * pW w k) + (∑ t, ∑ k ∈ s, vcT t * pT t k) +
        ∑ k ∈ s, vcNsp * nsp k) -
      (((∑ w, ∑ k ∈ s, mc k * pW w k) + (∑ t, ∑ k ∈ s, mc k * pT t k) + ∑ k ∈ s, mc k * nsp k) -
        (∑ t, ∑ j with j.castSucc ∈ s ∧ j.succ ∈ s, muUp t j * ru t) -
        (∑ t, ∑ j with j.castSucc ∈ s ∧ j.succ ∈ s, muDn t j * rd t) +
        (∑ w, ∑ k ∈ s, nuLoW w k * pMinW w) - (∑ w, ∑ k ∈ s, nuHiW w k * pMaxW w k) +
        (∑ t, ∑ k ∈ s, nuLoT t k * pMinT t) - (∑ t, ∑ k ∈ s, nuHiT t k * pMaxT t k)) =
      (∑ k ∈ s, (vcNsp - mc k) * nsp k) + (∑ w, ∑ k ∈ s, (vcW w - mc k) * pW w k) +
      (∑ t, ∑ k ∈ s, (vcT t - mc k) * pT t k) +
      (∑ t, ∑ j with j.castSucc ∈ s ∧ j.succ ∈ s, muUp t j * ru t) +
      (∑ t, ∑ j with j.castSucc ∈ s ∧ j.succ ∈ s, muDn t j * rd t) -
      (∑ w, ∑ k ∈ s, nuLoW w k * pMinW w) + (∑ w, ∑ k ∈ s, nuHiW w k * pMaxW w k) -
      (∑ t, ∑ k ∈ s, nuLoT t k * pMinT t) + (∑ t, ∑ k ∈ s, nuHiT t k * pMaxT t k) from by
    simp only [sub_mul, Finset.sum_sub_distrib]; abel, hW, hT]
  simp only [mul_sub, Finset.sum_sub_distrib]; abel

end RmpDualIndexing

/-! ### 2. Single-Bus Ramping ED `(4a)–(4e)` Definitions and Weak Duality -/

section RmpFormulation

variable {N : ℕ} {W Th : Type*} [Fintype W] [Fintype Th]

section RmpDefs
variable (vcW : W → ℝ) (vcT : Th → ℝ) (vcNsp : ℝ) (pMinW : W → ℝ)
  (pMaxW : W → Fin (N + 1) → ℝ) (pMinT : Th → ℝ) (pMaxT : Th → Fin (N + 1) → ℝ)
  (D : Fin (N + 1) → ℝ) (ru rd : Th → ℝ) (pW : W → Fin (N + 1) → ℝ) (pT : Th → Fin (N + 1) → ℝ)
  (nsp mc : Fin (N + 1) → ℝ) (muUp muDn : Th → Fin N → ℝ)
  (nuLoW nuHiW : W → Fin (N + 1) → ℝ) (nuLoT nuHiT : Th → Fin (N + 1) → ℝ)

/-- Primal objective `(4a)` of the ramping-constrained economic dispatch LP `(4)`. -/
def rmpFullObj : ℝ :=
  (∑ w, ∑ k, vcW w * pW w k) + (∑ t, ∑ k, vcT t * pT t k) + ∑ k, vcNsp * nsp k

lemma rmpFullObj_def : rmpFullObj vcW vcT vcNsp pW pT nsp =
    (∑ w, ∑ k, vcW w * pW w k) + (∑ t, ∑ k, vcT t * pT t k) + ∑ k, vcNsp * nsp k := rfl

@[simp, grind =] lemma rmpFullObj_apply : rmpFullObj vcW vcT vcNsp pW pT nsp =
    (∑ w, ∑ k, vcW w * pW w k) + (∑ t, ∑ k, vcT t * pT t k) + ∑ k, vcNsp * nsp k := rfl

/-- Primal feasibility `(4b)–(4e)` of the ramping-constrained economic dispatch LP `(4)`. -/
def IsRmpFullFeasible : Prop :=
  (∀ k, (∑ w, pW w k) + (∑ t, pT t k) + nsp k = D k) ∧
  (∀ t (j : Fin N), pT t j.succ - pT t j.castSucc ≤ ru t) ∧
  (∀ t (j : Fin N), pT t j.castSucc - pT t j.succ ≤ rd t) ∧
  (∀ w k, pMinW w ≤ pW w k ∧ pW w k ≤ pMaxW w k) ∧
  (∀ t k, pMinT t ≤ pT t k ∧ pT t k ≤ pMaxT t k) ∧ (∀ k, 0 ≤ nsp k)

@[simp, grind =] lemma isRmpFullFeasible_iff :
    IsRmpFullFeasible pMinW pMaxW pMinT pMaxT D ru rd pW pT nsp ↔
      (∀ k, (∑ w, pW w k) + (∑ t, pT t k) + nsp k = D k) ∧
      (∀ t (j : Fin N), pT t j.succ - pT t j.castSucc ≤ ru t) ∧
      (∀ t (j : Fin N), pT t j.castSucc - pT t j.succ ≤ rd t) ∧
      (∀ w k, pMinW w ≤ pW w k ∧ pW w k ≤ pMaxW w k) ∧
      (∀ t k, pMinT t ≤ pT t k ∧ pT t k ≤ pMaxT t k) ∧ (∀ k, 0 ≤ nsp k) := .rfl

/-- Primal optimality for the ramping-constrained economic dispatch LP `(4)`. -/
def IsRmpFullOptimal : Prop :=
  IsRmpFullFeasible pMinW pMaxW pMinT pMaxT D ru rd pW pT nsp ∧
    ∀ pW' pT' nsp', IsRmpFullFeasible pMinW pMaxW pMinT pMaxT D ru rd pW' pT' nsp' →
      rmpFullObj vcW vcT vcNsp pW pT nsp ≤ rmpFullObj vcW vcT vcNsp pW' pT' nsp'

@[simp, grind =] lemma isRmpFullOptimal_iff :
    IsRmpFullOptimal vcW vcT vcNsp pMinW pMaxW pMinT pMaxT D ru rd pW pT nsp ↔
      IsRmpFullFeasible pMinW pMaxW pMinT pMaxT D ru rd pW pT nsp ∧
        ∀ pW' pT' nsp', IsRmpFullFeasible pMinW pMaxW pMinT pMaxT D ru rd pW' pT' nsp' →
          rmpFullObj vcW vcT vcNsp pW pT nsp ≤ rmpFullObj vcW vcT vcNsp pW' pT' nsp' := .rfl

/-- Dual objective of the ramping-constrained economic dispatch LP `(4)`. -/
def rmpDualObj : ℝ :=
  (∑ k, mc k * D k) - (∑ t, ∑ j, muUp t j * ru t) - (∑ t, ∑ j, muDn t j * rd t) +
    (∑ w, ∑ k, nuLoW w k * pMinW w) - (∑ w, ∑ k, nuHiW w k * pMaxW w k) +
    (∑ t, ∑ k, nuLoT t k * pMinT t) - (∑ t, ∑ k, nuHiT t k * pMaxT t k)

lemma rmpDualObj_def : rmpDualObj pMinW pMaxW pMinT pMaxT D ru rd mc muUp muDn nuLoW nuHiW
    nuLoT nuHiT = (∑ k, mc k * D k) - (∑ t, ∑ j, muUp t j * ru t) - (∑ t, ∑ j, muDn t j * rd t) +
      (∑ w, ∑ k, nuLoW w k * pMinW w) - (∑ w, ∑ k, nuHiW w k * pMaxW w k) +
      (∑ t, ∑ k, nuLoT t k * pMinT t) - (∑ t, ∑ k, nuHiT t k * pMaxT t k) := rfl

@[simp, grind =] lemma rmpDualObj_apply : rmpDualObj pMinW pMaxW pMinT pMaxT D ru rd mc muUp
    muDn nuLoW nuHiW nuLoT nuHiT = (∑ k, mc k * D k) - (∑ t, ∑ j, muUp t j * ru t) -
      (∑ t, ∑ j, muDn t j * rd t) + (∑ w, ∑ k, nuLoW w k * pMinW w) -
      (∑ w, ∑ k, nuHiW w k * pMaxW w k) + (∑ t, ∑ k, nuLoT t k * pMinT t) -
      (∑ t, ∑ k, nuHiT t k * pMaxT t k) := rfl

/-- Dual feasibility (KKT stationarity and dual multiplier nonnegativity) for `(4)`. -/
def IsRmpDualFeasible : Prop :=
  (∀ k, mc k ≤ vcNsp) ∧ (∀ w k, mc k = vcW w - nuLoW w k + nuHiW w k) ∧
  (∀ t k, mc k = vcT t + (rmpInDual (muUp t) k - rmpOutDual (muUp t) k) -
    (rmpInDual (muDn t) k - rmpOutDual (muDn t) k) - nuLoT t k + nuHiT t k) ∧
  (∀ t j, 0 ≤ muUp t j) ∧ (∀ t j, 0 ≤ muDn t j) ∧ (∀ w k, 0 ≤ nuLoW w k) ∧
  (∀ w k, 0 ≤ nuHiW w k) ∧ (∀ t k, 0 ≤ nuLoT t k) ∧ (∀ t k, 0 ≤ nuHiT t k)

omit [Fintype W] [Fintype Th] in
@[simp, grind =] lemma isRmpDualFeasible_iff : IsRmpDualFeasible vcW vcT vcNsp mc muUp muDn
    nuLoW nuHiW nuLoT nuHiT ↔ (∀ k, mc k ≤ vcNsp) ∧ (∀ w k, mc k = vcW w - nuLoW w k + nuHiW w k) ∧
      (∀ t k, mc k = vcT t + (rmpInDual (muUp t) k - rmpOutDual (muUp t) k) -
        (rmpInDual (muDn t) k - rmpOutDual (muDn t) k) - nuLoT t k + nuHiT t k) ∧
      (∀ t j, 0 ≤ muUp t j) ∧ (∀ t j, 0 ≤ muDn t j) ∧ (∀ w k, 0 ≤ nuLoW w k) ∧
      (∀ w k, 0 ≤ nuHiW w k) ∧ (∀ t k, 0 ≤ nuLoT t k) ∧ (∀ t k, 0 ≤ nuHiT t k) := .rfl

/-- Dual optimality for the ramping-constrained economic dispatch LP `(4)`. -/
def IsRmpDualOptimal : Prop :=
  IsRmpDualFeasible vcW vcT vcNsp mc muUp muDn nuLoW nuHiW nuLoT nuHiT ∧
    ∀ mc' muUp' muDn' nuLoW' nuHiW' nuLoT' nuHiT',
      IsRmpDualFeasible vcW vcT vcNsp mc' muUp' muDn' nuLoW' nuHiW' nuLoT' nuHiT' →
        rmpDualObj pMinW pMaxW pMinT pMaxT D ru rd mc' muUp' muDn' nuLoW' nuHiW' nuLoT' nuHiT' ≤
        rmpDualObj pMinW pMaxW pMinT pMaxT D ru rd mc muUp muDn nuLoW nuHiW nuLoT nuHiT

@[simp, grind =] lemma isRmpDualOptimal_iff : IsRmpDualOptimal vcW vcT vcNsp pMinW pMaxW pMinT
    pMaxT D ru rd mc muUp muDn nuLoW nuHiW nuLoT nuHiT ↔
    IsRmpDualFeasible vcW vcT vcNsp mc muUp muDn nuLoW nuHiW nuLoT nuHiT ∧
      ∀ mc' muUp' muDn' nuLoW' nuHiW' nuLoT' nuHiT',
        IsRmpDualFeasible vcW vcT vcNsp mc' muUp' muDn' nuLoW' nuHiW' nuLoT' nuHiT' →
          rmpDualObj pMinW pMaxW pMinT pMaxT D ru rd mc' muUp' muDn' nuLoW' nuHiW' nuLoT' nuHiT' ≤
          rmpDualObj pMinW pMaxW pMinT pMaxT D ru rd mc muUp muDn nuLoW nuHiW nuLoT nuHiT := .rfl

end RmpDefs

section RmpDuality

variable {vcW : W → ℝ} {vcT : Th → ℝ} {vcNsp : ℝ}
  {pMinW : W → ℝ} {pMaxW : W → Fin (N + 1) → ℝ} {pMinT : Th → ℝ} {pMaxT : Th → Fin (N + 1) → ℝ}
  {D : Fin (N + 1) → ℝ} {ru rd : Th → ℝ}
  {pW : W → Fin (N + 1) → ℝ} {pT : Th → Fin (N + 1) → ℝ} {nsp mc : Fin (N + 1) → ℝ}
  {muUp muDn : Th → Fin N → ℝ} {nuLoW nuHiW : W → Fin (N + 1) → ℝ}
  {nuLoT nuHiT : Th → Fin (N + 1) → ℝ}

/-- Exact duality-gap identity for the ramping-constrained economic dispatch LP `(4)`. -/
theorem rmpFullObj_sub_rmpDualObj_eq
    (hbal : ∀ k, (∑ w, pW w k) + (∑ t, pT t k) + nsp k = D k)
    (hstatW : ∀ w k, mc k = vcW w - nuLoW w k + nuHiW w k)
    (hstatT : ∀ t k, mc k = vcT t + (rmpInDual (muUp t) k - rmpOutDual (muUp t) k) -
      (rmpInDual (muDn t) k - rmpOutDual (muDn t) k) - nuLoT t k + nuHiT t k) :
    rmpFullObj vcW vcT vcNsp pW pT nsp -
      rmpDualObj pMinW pMaxW pMinT pMaxT D ru rd mc muUp muDn nuLoW nuHiW nuLoT nuHiT =
      (∑ k, (vcNsp - mc k) * nsp k) + (∑ w, ∑ k, nuLoW w k * (pW w k - pMinW w)) +
      (∑ w, ∑ k, nuHiW w k * (pMaxW w k - pW w k)) + (∑ t, ∑ k, nuLoT t k * (pT t k - pMinT t)) +
      (∑ t, ∑ k, nuHiT t k * (pMaxT t k - pT t k)) +
      (∑ t, ∑ j : Fin N, muUp t j * (ru t - (pT t j.succ - pT t j.castSucc))) +
      (∑ t, ∑ j : Fin N, muDn t j * (rd t - (pT t j.castSucc - pT t j.succ))) := by
  simpa [rmpFullObj_apply, rmpDualObj_apply] using
    rmpFinset_gap_eq Finset.univ (fun k _ ↦ hbal k) hstatW hstatT (fun _ _ ↦ Or.inl (by simp))

private lemma rmpGap_nonneg_terms
    (hp : IsRmpFullFeasible pMinW pMaxW pMinT pMaxT D ru rd pW pT nsp)
    (hd : IsRmpDualFeasible vcW vcT vcNsp mc muUp muDn nuLoW nuHiW nuLoT nuHiT) :
    (0 ≤ ∑ k, (vcNsp - mc k) * nsp k) ∧ (0 ≤ ∑ w, ∑ k, nuLoW w k * (pW w k - pMinW w)) ∧
    (0 ≤ ∑ w, ∑ k, nuHiW w k * (pMaxW w k - pW w k)) ∧
    (0 ≤ ∑ t, ∑ k, nuLoT t k * (pT t k - pMinT t)) ∧
    (0 ≤ ∑ t, ∑ k, nuHiT t k * (pMaxT t k - pT t k)) ∧
    (0 ≤ ∑ t, ∑ j : Fin N, muUp t j * (ru t - (pT t j.succ - pT t j.castSucc))) ∧
    (0 ≤ ∑ t, ∑ j : Fin N, muDn t j * (rd t - (pT t j.castSucc - pT t j.succ))) := by
  rw [isRmpFullFeasible_iff] at hp; rw [isRmpDualFeasible_iff] at hd
  exact ⟨Finset.sum_nonneg fun k _ ↦ mul_nonneg (sub_nonneg.mpr (hd.1 k)) (hp.2.2.2.2.2 k),
    Finset.sum_nonneg fun w _ ↦ Finset.sum_nonneg fun k _ ↦
      mul_nonneg (hd.2.2.2.2.2.1 w k) (sub_nonneg.mpr (hp.2.2.2.1 w k).1),
    Finset.sum_nonneg fun w _ ↦ Finset.sum_nonneg fun k _ ↦
      mul_nonneg (hd.2.2.2.2.2.2.1 w k) (sub_nonneg.mpr (hp.2.2.2.1 w k).2),
    Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun k _ ↦
      mul_nonneg (hd.2.2.2.2.2.2.2.1 t k) (sub_nonneg.mpr (hp.2.2.2.2.1 t k).1),
    Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun k _ ↦
      mul_nonneg (hd.2.2.2.2.2.2.2.2 t k) (sub_nonneg.mpr (hp.2.2.2.2.1 t k).2),
    Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hd.2.2.2.1 t j) (sub_nonneg.mpr (hp.2.1 t j)),
    Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hd.2.2.2.2.1 t j) (sub_nonneg.mpr (hp.2.2.1 t j))⟩

/-- **Weak LP duality** for the ramping-constrained economic dispatch LP `(4)`. -/
theorem rmp_weak_duality (hp : IsRmpFullFeasible pMinW pMaxW pMinT pMaxT D ru rd pW pT nsp)
    (hd : IsRmpDualFeasible vcW vcT vcNsp mc muUp muDn nuLoW nuHiW nuLoT nuHiT) :
    rmpDualObj pMinW pMaxW pMinT pMaxT D ru rd mc muUp muDn nuLoW nuHiW nuLoT nuHiT ≤
      rmpFullObj vcW vcT vcNsp pW pT nsp := by
  have h := rmpGap_nonneg_terms hp hd
  rw [isRmpFullFeasible_iff] at hp; rw [isRmpDualFeasible_iff] at hd
  rw [← sub_nonneg, rmpFullObj_sub_rmpDualObj_eq hp.1 hd.2.1 hd.2.2.1]; linarith

/-- **Complementary slackness** characterization of zero duality gap for `(4)`. -/
theorem rmp_complementary_slackness_iff
    (hp : IsRmpFullFeasible pMinW pMaxW pMinT pMaxT D ru rd pW pT nsp)
    (hd : IsRmpDualFeasible vcW vcT vcNsp mc muUp muDn nuLoW nuHiW nuLoT nuHiT) :
    rmpFullObj vcW vcT vcNsp pW pT nsp =
      rmpDualObj pMinW pMaxW pMinT pMaxT D ru rd mc muUp muDn nuLoW nuHiW nuLoT nuHiT ↔
      (∀ k, (vcNsp - mc k) * nsp k = 0) ∧ (∀ w k, nuLoW w k * (pW w k - pMinW w) = 0) ∧
      (∀ w k, nuHiW w k * (pMaxW w k - pW w k) = 0) ∧ (∀ t k, nuLoT t k * (pT t k - pMinT t) = 0) ∧
      (∀ t k, nuHiT t k * (pMaxT t k - pT t k) = 0) ∧
      (∀ t (j : Fin N), muUp t j * (ru t - (pT t j.succ - pT t j.castSucc)) = 0) ∧
      (∀ t (j : Fin N), muDn t j * (rd t - (pT t j.castSucc - pT t j.succ)) = 0) := by
  have h := rmpGap_nonneg_terms hp hd
  rw [isRmpFullFeasible_iff] at hp; rw [isRmpDualFeasible_iff] at hd
  rw [← sub_eq_zero, rmpFullObj_sub_rmpDualObj_eq hp.1 hd.2.1 hd.2.2.1,
    add7_eq_zero_iff h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2,
    Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      mul_nonneg (sub_nonneg.mpr (hd.1 k)) (hp.2.2.2.2.2 k),
    sum2_mul_eq_zero_iff hd.2.2.2.2.2.1 fun w k ↦ sub_nonneg.mpr (hp.2.2.2.1 w k).1,
    sum2_mul_eq_zero_iff hd.2.2.2.2.2.2.1 fun w k ↦ sub_nonneg.mpr (hp.2.2.2.1 w k).2,
    sum2_mul_eq_zero_iff hd.2.2.2.2.2.2.2.1 fun t k ↦ sub_nonneg.mpr (hp.2.2.2.2.1 t k).1,
    sum2_mul_eq_zero_iff hd.2.2.2.2.2.2.2.2 fun t k ↦ sub_nonneg.mpr (hp.2.2.2.2.1 t k).2,
    sum2_mul_eq_zero_iff hd.2.2.2.1 fun t j ↦ sub_nonneg.mpr (hp.2.1 t j),
    sum2_mul_eq_zero_iff hd.2.2.2.2.1 fun t j ↦ sub_nonneg.mpr (hp.2.2.1 t j)]; simp

/-- Zero duality gap certifies primal optimality for `(4)`. -/
theorem isRmpFullOptimal_of_duality_eq
    (hp : IsRmpFullFeasible pMinW pMaxW pMinT pMaxT D ru rd pW pT nsp)
    (hd : IsRmpDualFeasible vcW vcT vcNsp mc muUp muDn nuLoW nuHiW nuLoT nuHiT)
    (heq : rmpFullObj vcW vcT vcNsp pW pT nsp =
      rmpDualObj pMinW pMaxW pMinT pMaxT D ru rd mc muUp muDn nuLoW nuHiW nuLoT nuHiT) :
    IsRmpFullOptimal vcW vcT vcNsp pMinW pMaxW pMinT pMaxT D ru rd pW pT nsp :=
  ⟨hp, fun _ _ _ hp' ↦ heq.trans_le (rmp_weak_duality hp' hd)⟩

/-- Zero duality gap certifies dual optimality for `(4)`. -/
theorem isRmpDualOptimal_of_duality_eq
    (hp : IsRmpFullFeasible pMinW pMaxW pMinT pMaxT D ru rd pW pT nsp)
    (hd : IsRmpDualFeasible vcW vcT vcNsp mc muUp muDn nuLoW nuHiW nuLoT nuHiT)
    (heq : rmpFullObj vcW vcT vcNsp pW pT nsp =
      rmpDualObj pMinW pMaxW pMinT pMaxT D ru rd mc muUp muDn nuLoW nuHiW nuLoT nuHiT) :
    IsRmpDualOptimal vcW vcT vcNsp pMinW pMaxW pMinT pMaxT D ru rd
      mc muUp muDn nuLoW nuHiW nuLoT nuHiT :=
  ⟨hd, fun _ _ _ _ _ _ _ hd' ↦ (rmp_weak_duality hp hd').trans_eq heq⟩

/-- Complementary slackness certifies primal optimality for `(4)`. -/
theorem isRmpFullOptimal_of_complementary_slackness
    (hp : IsRmpFullFeasible pMinW pMaxW pMinT pMaxT D ru rd pW pT nsp)
    (hd : IsRmpDualFeasible vcW vcT vcNsp mc muUp muDn nuLoW nuHiW nuLoT nuHiT)
    (hcs : (∀ k, (vcNsp - mc k) * nsp k = 0) ∧ (∀ w k, nuLoW w k * (pW w k - pMinW w) = 0) ∧
      (∀ w k, nuHiW w k * (pMaxW w k - pW w k) = 0) ∧ (∀ t k, nuLoT t k * (pT t k - pMinT t) = 0) ∧
      (∀ t k, nuHiT t k * (pMaxT t k - pT t k) = 0) ∧
      (∀ t (j : Fin N), muUp t j * (ru t - (pT t j.succ - pT t j.castSucc)) = 0) ∧
      (∀ t (j : Fin N), muDn t j * (rd t - (pT t j.castSucc - pT t j.succ)) = 0)) :
    IsRmpFullOptimal vcW vcT vcNsp pMinW pMaxW pMinT pMaxT D ru rd pW pT nsp :=
  isRmpFullOptimal_of_duality_eq hp hd ((rmp_complementary_slackness_iff hp hd).mpr hcs)

/-- Complementary slackness certifies dual optimality for `(4)`. -/
theorem isRmpDualOptimal_of_complementary_slackness
    (hp : IsRmpFullFeasible pMinW pMaxW pMinT pMaxT D ru rd pW pT nsp)
    (hd : IsRmpDualFeasible vcW vcT vcNsp mc muUp muDn nuLoW nuHiW nuLoT nuHiT)
    (hcs : (∀ k, (vcNsp - mc k) * nsp k = 0) ∧ (∀ w k, nuLoW w k * (pW w k - pMinW w) = 0) ∧
      (∀ w k, nuHiW w k * (pMaxW w k - pW w k) = 0) ∧ (∀ t k, nuLoT t k * (pT t k - pMinT t) = 0) ∧
      (∀ t k, nuHiT t k * (pMaxT t k - pT t k) = 0) ∧
      (∀ t (j : Fin N), muUp t j * (ru t - (pT t j.succ - pT t j.castSucc)) = 0) ∧
      (∀ t (j : Fin N), muDn t j * (rd t - (pT t j.castSucc - pT t j.succ)) = 0)) :
    IsRmpDualOptimal vcW vcT vcNsp pMinW pMaxW pMinT pMaxT D ru rd
      mc muUp muDn nuLoW nuHiW nuLoT nuHiT :=
  isRmpDualOptimal_of_duality_eq hp hd ((rmp_complementary_slackness_iff hp hd).mpr hcs)

end RmpDuality
end RmpFormulation

end Papers.arxiv_2310_19369
