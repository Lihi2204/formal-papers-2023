module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junyuan Huang, Xueqing Chen, Zhiqi Chen,
   Ming Ding, "On a conjecture of transposed Poisson $n$-Lie algebras", arXiv:2312.04010,
   https://arxiv.org/abs/2312.04010v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_04010.FilippovLift

import Mathlib.Tactic.FinCases

/-!
# Main Lifting Theorem and Conjecture 1.1 (Sections 1 & 3 of arXiv:2312.04010v1)

Formalization of Conjecture 1.1 and Theorem 3.4 of Junyuan
Huang, Xueqing Chen, Zhiqi Chen, and Ming Ding, *On a conjecture of transposed Poisson $n$-Lie
algebras* (`arXiv:2312.04010v1`):

* Strong transposed Poisson `(m + 3)`-Lie lifting
  (`thm3_5_wronskian_isStrongTransposedPoissonNLie`, `thm3_5_wronskian_isTransposedPoissonNLie`).
* Canonical open-conjecture predicate `AlternatingMap.TransposedPoissonNLieConjecture`
  (`conj1_1_statement`), its resolution under the strong condition (`conj1_1_of_strong`), and
  the unconditional `n = 2` binary case (`conj1_1_arity_two`).

## Main declarations

* `Papers.arxiv_2312_04010.thm3_5_wronskian_isStrongTransposedPoissonNLie`
* `Papers.arxiv_2312_04010.thm3_5_wronskian_isTransposedPoissonNLie`
* `Papers.arxiv_2312_04010.conj1_1_statement`
* `Papers.arxiv_2312_04010.conj1_1_of_strong`
* `Papers.arxiv_2312_04010.conj1_1_arity_two`

## Source correspondence

From `main.tex` (`arXiv:2312.04010v1`, lines 218--229 & 820--912):
* `\label{con}` (Conjecture 1.1): `conj1_1_statement`, `conj1_1_of_strong`, `conj1_1_arity_two`.
* `\label{main}` (Theorem 3.4): `thm3_5_wronskian_isStrongTransposedPoissonNLie`,
  `thm3_5_wronskian_isTransposedPoissonNLie`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_04010

section Helpers

private lemma removeNth_zero_cons {L : Type*} {k : ℕ} (a : L) (v : Fin k → L) :
    (0 : Fin (k + 1)).removeNth (Fin.cons a v : Fin (k + 1) → L) = v := by
  ext i; simp [Fin.removeNth_apply]

private lemma removeNth_succ_cons {L : Type*} {k : ℕ} (i : Fin (k + 1)) (a : L)
    (v : Fin (k + 1) → L) :
    i.succ.removeNth (Fin.cons a v : Fin (k + 2) → L) =
      (Fin.cons a (i.removeNth v) : Fin (k + 1) → L) := by
  ext r
  cases r using Fin.cases with
  | zero => rfl
  | succ r' => simp [Fin.removeNth_apply]

private lemma removeNth_removeNth_castSucc_succ {L : Type*} {n : ℕ} (v : Fin (n + 2) → L)
    {p q : Fin (n + 1)} (hpq : p ≤ q) :
    p.removeNth (q.succ.removeNth v) = q.removeNth (p.castSucc.removeNth v) := by
  rw [Fin.removeNth_removeNth_eq_swap]
  have hp1 : p.predAbove q.succ = q := by simp [Fin.predAbove, hpq]
  have hp2 : q.succ.succAbove p = p.castSucc :=
    Fin.succAbove_of_castSucc_lt q.succ p (Fin.castSucc_lt_succ_iff.mpr hpq)
  rw [hp1, hp2]

private lemma sum_eq_add_sum_ite_ne {L : Type*} [AddCommGroup L] {n : ℕ}
    (j : Fin n) (f : Fin n → L) :
    ∑ i : Fin n, f i = f j + ∑ i : Fin n, if i = j then 0 else f i := by
  have h1 := (Finset.add_sum_erase Finset.univ f (Finset.mem_univ j)).symm
  have h2 := (Finset.add_sum_erase Finset.univ (fun i ↦ if i = j then 0 else f i)
    (Finset.mem_univ j)).symm
  rw [ite_eq_left rfl, zero_add] at h2
  rw [h1, h2]
  congr 1
  exact Finset.sum_congr rfl fun i hi ↦ (ite_eq_right (Finset.ne_of_mem_erase hi)).symm

private lemma sum_ite_ne_eq_sum_succAbove {L : Type*} [AddCommGroup L] {n : ℕ}
    (j : Fin (n + 1)) (f : Fin (n + 1) → L) :
    (∑ i : Fin (n + 1), if i = j then 0 else f i) = ∑ k : Fin n, f (j.succAbove k) := by
  have hsplit : ∑ i : Fin (n + 1), f i = f j + ∑ k : Fin n, f (j.succAbove k) :=
    Fin.sum_univ_succAbove f j
  rw [sum_eq_add_sum_ite_ne j f] at hsplit
  exact add_left_cancel hsplit

end Helpers

section MainTheorems

variable {K L : Type*} [Field K] [CharZero K] [NonUnitalCommRing L] [Module K L]
  [IsScalarTower K L L] [SMulCommClass K L L]

private lemma wronskianLift_transposedLeibniz {m : ℕ} {μ : L [⋀^Fin (m + 2)]→ₗ[K] L}
    (hμ : μ.IsTransposedPoissonNLie) {D : L →ₗ[K] L} (hD_mul : D.IsMulDerivation)
    (h : L) (x : Fin (m + 3) → L) :
    (m + 3 : ℕ) • (h * μ.wronskianLift D x) =
      ∑ j : Fin (m + 3), μ.wronskianLift D (Function.update x j (h * x j)) := by
  have hterm : ∀ j : Fin (m + 3),
      μ.wronskianLift D (Function.update x j (h * x j)) =
        (-1 : ℤ) ^ (j : ℕ) • (h * D (x j) * μ (j.removeNth x)) +
        (-1 : ℤ) ^ (j : ℕ) • (D h * (x j * μ (j.removeNth x))) +
        ∑ i : Fin (m + 3), if i = j then 0 else
          (-1 : ℤ) ^ (i : ℕ) • (D (x i) * μ (i.removeNth (Function.update x j (h * x j)))) := by
    intro j
    rw [AlternatingMap.wronskianLift_apply, ← Finset.add_sum_erase Finset.univ _
      (Finset.mem_univ j)]
    have hj_rem : j.removeNth (Function.update x j (h * x j)) = j.removeNth x := by
      ext r; simp [Fin.removeNth_apply, Fin.succAbove_ne]
    have hdiag : (-1 : ℤ) ^ (j : ℕ) •
        (D (Function.update x j (h * x j) j) *
          μ (j.removeNth (Function.update x j (h * x j)))) =
        (-1 : ℤ) ^ (j : ℕ) • (h * D (x j) * μ (j.removeNth x)) +
        (-1 : ℤ) ^ (j : ℕ) • (D h * (x j * μ (j.removeNth x))) := by
      rw [Function.update_self, hj_rem, hD_mul h (x j), add_mul, smul_add,
        mul_assoc (x j) (D h) (μ (j.removeNth x)),
        mul_left_comm (x j) (D h) (μ (j.removeNth x))]
    have hoff : (∑ i ∈ Finset.univ.erase j, (-1 : ℤ) ^ (i : ℕ) •
        (D (Function.update x j (h * x j) i) *
          μ (i.removeNth (Function.update x j (h * x j))))) =
        ∑ i : Fin (m + 3), if i = j then 0 else
          (-1 : ℤ) ^ (i : ℕ) •
            (D (x i) * μ (i.removeNth (Function.update x j (h * x j)))) := by
      rw [← Finset.add_sum_erase Finset.univ (fun i ↦ if i = j then (0 : L) else _)
        (Finset.mem_univ j), ite_eq_left rfl, zero_add]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hij : i ≠ j := Finset.ne_of_mem_erase hi
      rw [ite_eq_right hij, Function.update_of_ne hij]
    rw [hdiag, hoff, add_assoc]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hA1 : (∑ j : Fin (m + 3), (-1 : ℤ) ^ (j : ℕ) • (h * D (x j) * μ (j.removeNth x))) =
      h * μ.wronskianLift D x := by
    rw [AlternatingMap.wronskianLift_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_smul_comm, mul_assoc]
  have hA2 : (∑ j : Fin (m + 3), (-1 : ℤ) ^ (j : ℕ) • (D h * (x j * μ (j.removeNth x)))) = 0 := by
    have hsum : (∑ j : Fin (m + 3), (-1 : ℤ) ^ (j : ℕ) • (D h * (x j * μ (j.removeNth x)))) =
        D h * ∑ j : Fin (m + 3), (-1 : ℤ) ^ (j : ℕ) • (x j * μ (j.removeNth x)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ (mul_smul_comm _ _ _).symm
    rw [hsum, thm2_4_identity_np1 hμ x, mul_zero]
  have hB : (∑ j : Fin (m + 3), ∑ i : Fin (m + 3), if i = j then 0 else
      (-1 : ℤ) ^ (i : ℕ) • (D (x i) * μ (i.removeNth (Function.update x j (h * x j))))) =
      (m + 2 : ℕ) • (h * μ.wronskianLift D x) := by
    rw [Finset.sum_comm]
    have hinner : ∀ i : Fin (m + 3), (∑ j : Fin (m + 3), if i = j then 0 else
        (-1 : ℤ) ^ (i : ℕ) • (D (x i) * μ (i.removeNth (Function.update x j (h * x j))))) =
        (m + 2 : ℕ) • ((-1 : ℤ) ^ (i : ℕ) • (h * (D (x i) * μ (i.removeNth x)))) := by
      intro i
      have hcomm : (∑ j : Fin (m + 3), if i = j then 0 else
          (-1 : ℤ) ^ (i : ℕ) • (D (x i) * μ (i.removeNth (Function.update x j (h * x j))))) =
          ∑ j : Fin (m + 3), if j = i then 0 else
            (-1 : ℤ) ^ (i : ℕ) • (D (x i) * μ (i.removeNth (Function.update x j (h * x j)))) := by
        refine Finset.sum_congr rfl fun j _ ↦ by simp [eq_comm]
      rw [hcomm, sum_ite_ne_eq_sum_succAbove i]
      calc
        ∑ r : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) •
            (D (x i) * μ (i.removeNth (Function.update x (i.succAbove r)
              (h * x (i.succAbove r)))))
            = (-1 : ℤ) ^ (i : ℕ) • (D (x i) * ∑ r : Fin (m + 2),
                μ (Function.update (i.removeNth x) r (h * (i.removeNth x) r))) := by
              rw [Finset.mul_sum, Finset.smul_sum]
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              have hrem :
                  i.removeNth (Function.update x (i.succAbove r) (h * x (i.succAbove r))) =
                    Function.update (i.removeNth x) r (h * i.removeNth x r) := by
                ext s
                simp [Fin.removeNth_apply, Function.update_apply]
              rw [hrem]
        _ = (-1 : ℤ) ^ (i : ℕ) • (D (x i) * ((m + 2 : ℕ) • (h * μ (i.removeNth x)))) := by
              rw [← hμ.transposedLeibniz h (i.removeNth x)]
        _ = (m + 2 : ℕ) • ((-1 : ℤ) ^ (i : ℕ) • (h * (D (x i) * μ (i.removeNth x)))) := by
              rw [mul_smul_comm, smul_comm, mul_left_comm (D (x i)) h]
    simp_rw [hinner, ← Finset.smul_sum, AlternatingMap.wronskianLift_apply, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ (mul_smul_comm _ _ _).symm
  have hadd : (m + 3 : ℕ) • (h * μ.wronskianLift D x) =
      (m + 2 : ℕ) • (h * μ.wronskianLift D x) + h * μ.wronskianLift D x :=
    succ_nsmul (h * μ.wronskianLift D x) (m + 2)
  rw [hA1, hA2, add_zero, hB, hadd, add_comm]

private lemma wronskianLift_strong {m : ℕ} {μ : L [⋀^Fin (m + 2)]→ₗ[K] L}
    (hμ : IsStrongTransposedPoissonNLie μ) {D : L →ₗ[K] L} (hD_mul : D.IsMulDerivation)
    (h y₁ y₂ : L) (x : Fin (m + 2) → L) :
    y₁ * μ.wronskianLift D (Fin.cons (h * y₂) x) -
      y₂ * μ.wronskianLift D (Fin.cons (h * y₁) x) +
      ∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) •
        (h * x i * μ.wronskianLift D (Fin.cons y₁ (Fin.cons y₂ (i.removeNth x)))) = 0 := by
  have h1 : y₁ * μ.wronskianLift D (Fin.cons (h * y₂) x) =
      y₁ * (y₂ * (D h * μ x)) + y₁ * (h * (D y₂ * μ x)) +
        ∑ i : Fin (m + 2), (-1 : ℤ) ^ ((i : ℕ) + 1) •
          (y₁ * (D (x i) * μ (Fin.cons (h * y₂) (i.removeNth x)))) := by
    rw [AlternatingMap.wronskianLift_cons, hD_mul h y₂, add_mul, mul_add, mul_add,
      Finset.mul_sum, add_comm (y₁ * (h * D y₂ * μ x))]
    simp only [mul_smul_comm, mul_assoc]
  have h2 : y₂ * μ.wronskianLift D (Fin.cons (h * y₁) x) =
      y₁ * (y₂ * (D h * μ x)) + y₂ * (h * (D y₁ * μ x)) +
        ∑ i : Fin (m + 2), (-1 : ℤ) ^ ((i : ℕ) + 1) •
          (y₂ * (D (x i) * μ (Fin.cons (h * y₁) (i.removeNth x)))) := by
    rw [AlternatingMap.wronskianLift_cons, hD_mul h y₁, add_mul, mul_add, mul_add,
      Finset.mul_sum, add_comm (y₂ * (h * D y₁ * μ x))]
    have hy12 : y₂ * (y₁ * D h * μ x) = y₁ * (y₂ * (D h * μ x)) := by
      rw [mul_assoc y₁ (D h) (μ x), mul_left_comm y₂ y₁ (D h * μ x)]
    rw [hy12]
    simp only [mul_smul_comm, mul_assoc]
  have h3 : (∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) •
        (h * x i * μ.wronskianLift D (Fin.cons y₁ (Fin.cons y₂ (i.removeNth x))))) =
      (∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) •
        (h * D y₁ * (x i * μ (Fin.cons y₂ (i.removeNth x))))) +
      (∑ i : Fin (m + 2), (-1 : ℤ) ^ ((i : ℕ) + 1) •
        (h * D y₂ * (x i * μ (Fin.cons y₁ (i.removeNth x))))) +
      ∑ i : Fin (m + 2), ∑ j : Fin (m + 1), (-1 : ℤ) ^ ((i : ℕ) + (j : ℕ)) •
        (h * x i * (D ((i.removeNth x) j) *
          μ (Fin.cons y₁ (Fin.cons y₂ (j.removeNth (i.removeNth x)))))) := by
    have hterm : ∀ i : Fin (m + 2),
        (-1 : ℤ) ^ (i : ℕ) •
          (h * x i * μ.wronskianLift D (Fin.cons y₁ (Fin.cons y₂ (i.removeNth x)))) =
        (-1 : ℤ) ^ (i : ℕ) • (h * D y₁ * (x i * μ (Fin.cons y₂ (i.removeNth x)))) +
        (-1 : ℤ) ^ ((i : ℕ) + 1) • (h * D y₂ * (x i * μ (Fin.cons y₁ (i.removeNth x)))) +
        ∑ j : Fin (m + 1), (-1 : ℤ) ^ ((i : ℕ) + (j : ℕ)) •
          (h * x i * (D ((i.removeNth x) j) *
            μ (Fin.cons y₁ (Fin.cons y₂ (j.removeNth (i.removeNth x)))))) := by
      intro i
      rw [AlternatingMap.wronskianLift_cons]
      simp only [mul_add, smul_add, Finset.mul_sum, Finset.smul_sum]
      have hsucc : (∑ x_1 : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) • (h * x i *
            ((-1 : ℤ) ^ ((x_1 : ℕ) + 1) •
              (D ((Fin.cons y₂ (i.removeNth x) : Fin (m + 2) → L) x_1) *
                μ (Fin.cons y₁ (x_1.removeNth
                  (Fin.cons y₂ (i.removeNth x) : Fin (m + 2) → L))))))) =
          (-1 : ℤ) ^ ((i : ℕ) + 1) • (h * D y₂ * (x i * μ (Fin.cons y₁ (i.removeNth x)))) +
          ∑ j : Fin (m + 1), (-1 : ℤ) ^ ((i : ℕ) + (j : ℕ)) •
            (h * x i * (D (i.removeNth x j) *
              μ (Fin.cons y₁ (Fin.cons y₂ (j.removeNth (i.removeNth x)))))) := by
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, Fin.cons_zero, Fin.val_succ, Fin.cons_succ]
        have hrem0 : (0 : Fin (m + 2)).removeNth
            (Fin.cons y₂ (i.removeNth x) : Fin (m + 2) → L) = i.removeNth x :=
          removeNth_zero_cons y₂ (i.removeNth x)
        have hrem_succ : ∀ j : Fin (m + 1),
            j.succ.removeNth (Fin.cons y₂ (i.removeNth x) : Fin (m + 2) → L) =
              Fin.cons y₂ (j.removeNth (i.removeNth x)) :=
          fun j ↦ removeNth_succ_cons j y₂ (i.removeNth x)
        rw [hrem0]
        simp_rw [hrem_succ]
        congr 1
        · have hs1 : (-1 : ℤ) ^ ((0 : ℕ) + 1) = -1 := rfl
          rw [hs1, neg_one_smul, mul_neg, smul_neg, pow_succ, mul_neg, mul_one, neg_smul,
            mul_assoc h (x i), mul_left_comm (x i) (D y₂), ← mul_assoc h (D y₂)]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [mul_smul_comm, smul_smul, ← pow_add]
          have hex : (i : ℕ) + ((j : ℕ) + 1 + 1) = (i : ℕ) + (j : ℕ) + 2 := by ring
          rw [hex, pow_add]; simp
      have hfst : (-1 : ℤ) ^ (i : ℕ) • (h * x i * (D y₁ * μ (Fin.cons y₂ (i.removeNth x)))) =
          (-1 : ℤ) ^ (i : ℕ) • (h * D y₁ * (x i * μ (Fin.cons y₂ (i.removeNth x)))) := by
        rw [mul_assoc h (x i), mul_left_comm (x i) (D y₁), ← mul_assoc h (D y₁)]
      rw [hsucc, hfst, ← add_assoc]
    simp_rw [hterm, Finset.sum_add_distrib]
  have hA1 : -(y₂ * (h * (D y₁ * μ x))) +
      ∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) •
        (h * D y₁ * (x i * μ (Fin.cons y₂ (i.removeNth x)))) = 0 := by
    have hnp1 := thm2_4_identity_np1 hμ.isTransposedPoissonNLie (Fin.cons y₂ x)
    rw [Fin.sum_univ_succ] at hnp1
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.cons_zero, removeNth_zero_cons,
      Fin.val_succ, Fin.cons_succ, removeNth_succ_cons] at hnp1
    have hneg : (∑ i : Fin (m + 2), (-1 : ℤ) ^ ((i : ℕ) + 1) •
        (x i * μ (Fin.cons y₂ (i.removeNth x)))) =
        -(∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) • (x i * μ (Fin.cons y₂ (i.removeNth x)))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [pow_succ, mul_neg, mul_one, neg_smul]
    rw [hneg] at hnp1
    have heq : ∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) •
        (x i * μ (Fin.cons y₂ (i.removeNth x))) = y₂ * μ x := by
      have h' := eq_neg_of_add_eq_zero_left hnp1
      simpa only [neg_neg] using h'.symm
    have hsum : (∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) •
        (h * D y₁ * (x i * μ (Fin.cons y₂ (i.removeNth x))))) =
        h * D y₁ * (y₂ * μ x) := by
      have hpull : (∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) •
          (h * D y₁ * (x i * μ (Fin.cons y₂ (i.removeNth x))))) =
          h * D y₁ * ∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) •
            (x i * μ (Fin.cons y₂ (i.removeNth x))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ (mul_smul_comm _ _ _).symm
      rw [hpull, heq]
    rw [hsum]
    have hl : -(y₂ * (h * (D y₁ * μ x))) + h * D y₁ * (y₂ * μ x) = 0 := by
      rw [mul_left_comm y₂ h (D y₁ * μ x), mul_assoc h (D y₁) (y₂ * μ x),
        mul_left_comm (D y₁) y₂ (μ x), ← mul_assoc h y₂ (D y₁ * μ x), neg_add_cancel]
    exact hl
  have hA2 : y₁ * (h * (D y₂ * μ x)) +
      ∑ i : Fin (m + 2), (-1 : ℤ) ^ ((i : ℕ) + 1) •
        (h * D y₂ * (x i * μ (Fin.cons y₁ (i.removeNth x)))) = 0 := by
    have hnp1 := thm2_4_identity_np1 hμ.isTransposedPoissonNLie (Fin.cons y₁ x)
    rw [Fin.sum_univ_succ] at hnp1
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.cons_zero, removeNth_zero_cons,
      Fin.val_succ, Fin.cons_succ, removeNth_succ_cons] at hnp1
    have hscaled := congrArg (h * D y₂ * ·) hnp1
    rw [mul_zero, mul_add, Finset.mul_sum] at hscaled
    simp only [mul_smul_comm, mul_assoc] at hscaled
    simpa only [mul_left_comm y₁ h, mul_left_comm (D y₂) y₁, mul_assoc] using hscaled
  have hB :
      (∑ i : Fin (m + 2), (-1 : ℤ) ^ ((i : ℕ) + 1) •
        (y₁ * (D (x i) * μ (Fin.cons (h * y₂) (i.removeNth x))))) -
      (∑ i : Fin (m + 2), (-1 : ℤ) ^ ((i : ℕ) + 1) •
        (y₂ * (D (x i) * μ (Fin.cons (h * y₁) (i.removeNth x))))) +
      (∑ i : Fin (m + 2), ∑ j : Fin (m + 1), (-1 : ℤ) ^ ((i : ℕ) + (j : ℕ)) •
        (h * x i * (D ((i.removeNth x) j) *
          μ (Fin.cons y₁ (Fin.cons y₂ (j.removeNth (i.removeNth x))))))) = 0 := by
    have hT3 :
        (∑ i : Fin (m + 2), ∑ j : Fin (m + 1), (-1 : ℤ) ^ ((i : ℕ) + (j : ℕ)) •
          (h * x i * (D ((i.removeNth x) j) *
            μ (Fin.cons y₁ (Fin.cons y₂ (j.removeNth (i.removeNth x))))))) =
        ∑ k : Fin (m + 2), (-1 : ℤ) ^ ((k : ℕ) + 1) • (D (x k) * ∑ r : Fin (m + 1),
          (-1 : ℤ) ^ (r : ℕ) • (h * (k.removeNth x) r *
            μ (Fin.cons y₁ (Fin.cons y₂ (r.removeNth (k.removeNth x)))))) := by
      simp_rw [Finset.mul_sum, Finset.smul_sum]
      rw [Fin.sum_sum_eq_sum_triangle_add, Fin.sum_sum_eq_sum_triangle_add]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q hq ↦ ?_
      have hpq : p ≤ q := Finset.mem_Ici.mp hq
      have hs1 : (p.castSucc.removeNth x) q = x q.succ := by
        simp [Fin.removeNth_apply, Fin.succAbove_of_le_castSucc p.castSucc q
          (Fin.castSucc_le_castSucc_iff.mpr hpq)]
      have hs2 : (q.succ.removeNth x) p = x p.castSucc := by
        simp [Fin.removeNth_apply, Fin.succAbove_of_castSucc_lt q.succ p
          (Fin.castSucc_lt_succ_iff.mpr hpq)]
      have hrem : p.removeNth (q.succ.removeNth x) = q.removeNth (p.castSucc.removeNth x) :=
        removeNth_removeNth_castSucc_succ x hpq
      rw [hs1, hs2, hrem]
      simp only [mul_smul_comm, smul_smul, Fin.val_castSucc, Fin.val_succ, ← pow_add]
      have hpb : (-1 : ℤ) ^ ((q : ℕ) + 1 + (p : ℕ)) =
          (-1 : ℤ) ^ ((p : ℕ) + 1 + (q : ℕ)) := by ring_nf
      have hpc : (-1 : ℤ) ^ ((q : ℕ) + 1 + 1 + (p : ℕ)) =
          (-1 : ℤ) ^ ((p : ℕ) + (q : ℕ)) := by
        have : (q : ℕ) + 1 + 1 + (p : ℕ) = (p : ℕ) + (q : ℕ) + 2 := by ring
        rw [this, pow_add]; simp
      rw [hpb, hpc, mul_left_comm (D (x p.castSucc)), mul_left_comm (D (x q.succ)), add_comm]
    rw [hT3, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hstr := hμ.strong h y₁ y₂ (k.removeNth x)
    have hscaled := congrArg (fun u ↦ (-1 : ℤ) ^ ((k : ℕ) + 1) • (D (x k) * u)) hstr
    rw [mul_zero, smul_zero, mul_add, mul_sub, smul_add, smul_sub,
      mul_left_comm (D (x k)) y₁, mul_left_comm (D (x k)) y₂] at hscaled
    exact hscaled
  have htotal :
      y₁ * μ.wronskianLift D (Fin.cons (h * y₂) x) -
        y₂ * μ.wronskianLift D (Fin.cons (h * y₁) x) +
        ∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) •
          (h * x i * μ.wronskianLift D (Fin.cons y₁ (Fin.cons y₂ (i.removeNth x)))) =
      (-(y₂ * (h * (D y₁ * μ x))) +
        ∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) •
          (h * D y₁ * (x i * μ (Fin.cons y₂ (i.removeNth x))))) +
      (y₁ * (h * (D y₂ * μ x)) +
        ∑ i : Fin (m + 2), (-1 : ℤ) ^ ((i : ℕ) + 1) •
          (h * D y₂ * (x i * μ (Fin.cons y₁ (i.removeNth x))))) +
      ((∑ i : Fin (m + 2), (-1 : ℤ) ^ ((i : ℕ) + 1) •
          (y₁ * (D (x i) * μ (Fin.cons (h * y₂) (i.removeNth x))))) -
        (∑ i : Fin (m + 2), (-1 : ℤ) ^ ((i : ℕ) + 1) •
          (y₂ * (D (x i) * μ (Fin.cons (h * y₁) (i.removeNth x))))) +
        ∑ i : Fin (m + 2), ∑ j : Fin (m + 1), (-1 : ℤ) ^ ((i : ℕ) + (j : ℕ)) •
          (h * x i * (D ((i.removeNth x) j) *
            μ (Fin.cons y₁ (Fin.cons y₂ (j.removeNth (i.removeNth x))))))) := by
    rw [h1, h2, h3]; abel
  rw [htotal, hA1, hA2, hB, add_zero, add_zero]

/-- Strong transposed Poisson lifting: for any strong transposed Poisson `(m + 2)`-Lie
algebra `(L, *, μ)` over a characteristic-zero field `K` and any common derivation `D` of
`(L, *)` and `(L, μ)`, the Wronskian lift `(L, *, μ.wronskianLift D)` is a strong transposed
Poisson `(m + 3)`-Lie algebra. -/
theorem thm3_5_wronskian_isStrongTransposedPoissonNLie {m : ℕ}
    {μ : L [⋀^Fin (m + 2)]→ₗ[K] L} (hμ : IsStrongTransposedPoissonNLie μ) {D : L →ₗ[K] L}
    (hD_mul : D.IsMulDerivation) (hD_lie : μ.IsNLieDerivation D) :
    IsStrongTransposedPoissonNLie (μ.wronskianLift D) :=
  ⟨⟨thm3_4_wronskian_isNLieBracket hμ hD_mul hD_lie,
    fun h x ↦ wronskianLift_transposedLeibniz hμ.isTransposedPoissonNLie hD_mul h x⟩,
    fun h y₁ y₂ x ↦ wronskianLift_strong hμ hD_mul h y₁ y₂ x⟩

/-- Transposed Poisson `(m + 3)`-Lie lifting: for any strong transposed Poisson `(m + 2)`-Lie
algebra `(L, *, μ)` over a characteristic-zero field `K` and any common derivation `D` of
`(L, *)` and `(L, μ)`, the Wronskian lift `μ.wronskianLift D` is a transposed Poisson
`(m + 3)`-Lie bracket. -/
theorem thm3_5_wronskian_isTransposedPoissonNLie {m : ℕ}
    {μ : L [⋀^Fin (m + 2)]→ₗ[K] L} (hμ : IsStrongTransposedPoissonNLie μ) {D : L →ₗ[K] L}
    (hD_mul : D.IsMulDerivation) (hD_lie : μ.IsNLieDerivation D) :
    (μ.wronskianLift D).IsTransposedPoissonNLie :=
  (thm3_5_wronskian_isStrongTransposedPoissonNLie hμ hD_mul hD_lie).isTransposedPoissonNLie

/-- Unconditional `n = 2` Wronskian lifting: over a characteristic-zero field `K`, the Wronskian
lift of any transposed Poisson `2`-Lie algebra along a common derivation is a strong transposed
Poisson `3`-Lie algebra. -/
theorem conj1_1_arity_two {μ : L [⋀^Fin 2]→ₗ[K] L} (hμ : μ.IsTransposedPoissonNLie)
    {D : L →ₗ[K] L} (hD_mul : D.IsMulDerivation) (hD_lie : μ.IsNLieDerivation D) :
    IsStrongTransposedPoissonNLie (μ.wronskianLift D) :=
  thm3_5_wronskian_isStrongTransposedPoissonNLie (remark2_5_binary_isStrong hμ).1 hD_mul hD_lie

end MainTheorems

section ConjectureSection

universe u v

/-- Explicit universal formulation of `AlternatingMap.TransposedPoissonNLieConjecture` (the
Bai--Bai--Guo--Wu lifting conjecture): over any field `K` of characteristic `0`, any commutative
associative `K`-algebra `L`, any transposed Poisson `(m + 2)`-Lie algebra `(L, *, μ)`, and any
common derivation `D` of `(L, *)` and `(L, μ)`, lifting `μ` by `D` yields a transposed Poisson
`(m + 3)`-Lie algebra `(L, *, μ.wronskianLift D)`. -/
theorem conj1_1_statement :
    AlternatingMap.TransposedPoissonNLieConjecture.{u, v} ↔
      ∀ (K : Type u) (L : Type v) [Field K] [CharZero K] [NonUnitalCommRing L]
        [Module K L] [IsScalarTower K L L] [SMulCommClass K L L]
        (m : ℕ) (μ : L [⋀^Fin (m + 2)]→ₗ[K] L) (D : L →ₗ[K] L),
        μ.IsTransposedPoissonNLie → D.IsMulDerivation → μ.IsNLieDerivation D →
          (μ.wronskianLift D).IsTransposedPoissonNLie :=
  AlternatingMap.transposedPoissonNLieConjecture_iff

/-- Conditional resolution of the Bai--Bai--Guo--Wu lifting conjecture: assuming every transposed
Poisson `(m + 2)`-Lie bracket satisfies `IsStrongTransposedPoissonNLie`, the Wronskian lift
conjecture `AlternatingMap.TransposedPoissonNLieConjecture` holds. -/
theorem conj1_1_of_strong
    (hStrong : ∀ (K : Type u) (L : Type v) [Field K] [CharZero K] [NonUnitalCommRing L]
      [Module K L] [IsScalarTower K L L] [SMulCommClass K L L]
      (m : ℕ) (μ : L [⋀^Fin (m + 2)]→ₗ[K] L),
      μ.IsTransposedPoissonNLie → IsStrongTransposedPoissonNLie μ) :
    AlternatingMap.TransposedPoissonNLieConjecture.{u, v} := by
  intro K L _ _ _ _ _ _ m μ D hμ hD_mul hD_lie
  exact thm3_5_wronskian_isTransposedPoissonNLie (D := D) (hStrong K L m μ hμ) hD_mul hD_lie

end ConjectureSection

end Papers.arxiv_2312_04010
