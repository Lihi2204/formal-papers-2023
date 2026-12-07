module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fridolin Melong, Mahouton Norbert
   Hounkonnou, "Multi-parameter Fermi-Dirac and Bose-Einstein Stochastic Distributions",
   arXiv:2305.18194 (v1), https://arxiv.org/abs/2305.18194. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_18194.Defs
public import Papers.arxiv_2305_18194.HypergeometricSums
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Refutations of Section 2 and Eq. (1052) Identities

This module provides formal standard-Lean-axioms disproofs (`theorem refute_*`) of the false
identities in Section 2 and Section 4.1 (`main.tex:1052`) of `arXiv:2305.18194v1`.

Every disproof retains **all** standing Section 1--4 hypotheses (`RpqCoupledSystem`: `RpqSystem`
with $0 < q < p \le 1$, analyticity, Laurent convergence, $\mathcal{R}(1, 1) = 0$, and positivity
$\mathcal{R}(p^n, q^n) > 0$ for $n \ge 1$, together with characteristic scales $\tau_1, \tau_2 > 0$
coupled to $\mathcal{R}$ via $[n]_{\mathcal{R}(p,q)} = [n]_{\tau_1,\tau_2}$) and all local
hypotheses stated in the paper, showing that the compiled formulas fail even on the paper's own
canonical `charalambidesRpqSystem` and `jsRpqSystem` witnesses.

## Formal Disproofs

- `refute_prop_2_1_hs1`, `refute_prop_2_1_hs1_js`: refutations of Proposition 2.1 Eq. (4)
  (`main.tex:270-275`), both in general `RpqCoupledSystem` and specifically in the strict $p < 1$
  Jagannathan--Srinivasa system `jsRpqSystem`.
- `refute_prop_2_1_hs2`: refutation of Proposition 2.1 Eq. (6) (`main.tex:276-280`).
- `refute_thm_2_2_hsa`, `refute_thm_2_2_hsa_js`: refutations of Theorem 2.2 Eq. (8)
  (`main.tex:283-288`) under the paper's normalization $\sum_{j=1}^\nu m_j = k$, both in general
  `RpqCoupledSystem` and specifically in `jsRpqSystem`.
- `refute_thm_2_2_hsb`: refutation of Theorem 2.2 Eq. (11) (`main.tex:289-294`).
- `refute_remark_2_3_a_hs1`, `refute_remark_2_3_a_hs2`, `refute_remark_2_3_a_hsa`,
  `refute_remark_2_3_a_hsb`: refutations of Remark 2.3(a) (`main.tex:333-350`).
- `refute_cauchy_l1052`: refutation of the Section 4.1 Cauchy identity (`main.tex:1052`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2305_18194

private lemma sum_finOne_fun {m : ℕ} {α : Type*} [AddCommMonoid α]
    (f : (Fin 1 → Fin m) → α) :
    (∑ r : Fin 1 → Fin m, f r) = ∑ a : Fin m, f (fun _ ↦ a) := by
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin m)) _ _ fun r ↦ ?_
  congr 1
  ext i
  have hi : i = 0 := Fin.eq_zero i
  subst hi
  rfl

private lemma sum_finTwo_fun {m : ℕ} {α : Type*} [AddCommMonoid α]
    (f : (Fin 2 → Fin m) → α) :
    (∑ r : Fin 2 → Fin m, f r) =
      ∑ a : Fin m, ∑ b : Fin m, f ![a, b] := by
  rw [← (Fin.consEquiv (fun _ : Fin 2 ↦ Fin m)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← (Equiv.funUnique (Fin 1) (Fin m)).symm.sum_comp]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  congr 1
  ext i
  fin_cases i <;> rfl

private lemma sum_finTwo_two {α : Type*} [AddCommMonoid α]
    (f : (Fin 2 → Fin 2) → α) :
    (∑ r : Fin 2 → Fin 2, f r) =
      f ![0, 0] + f ![0, 1] + (f ![1, 0] + f ![1, 1]) := by
  rw [sum_finTwo_fun, Fin.sum_univ_two]
  simp only [Fin.sum_univ_two]

private lemma sum_finTwo_three {α : Type*} [AddCommMonoid α]
    (f : (Fin 2 → Fin 3) → α) :
    (∑ r : Fin 2 → Fin 3, f r) =
      (f ![0, 0] + f ![0, 1] + f ![0, 2]) +
        (f ![1, 0] + f ![1, 1] + f ![1, 2]) +
        (f ![2, 0] + f ![2, 1] + f ![2, 2]) := by
  rw [sum_finTwo_fun, Fin.sum_univ_three]
  simp only [Fin.sum_univ_three]

private lemma pqBinom_eval_1_0 (p q : ℝ) : QCalculus.pqBinom p q 1 0 = 1 :=
  QCalculus.pqBinom_zero_right p q 1

private lemma pqBinom_eval_1_1 (p q : ℝ) : QCalculus.pqBinom p q 1 1 = 1 :=
  QCalculus.pqBinom_self p q 1

private lemma pqBinom_eval_2_1 (p q : ℝ) : QCalculus.pqBinom p q 2 1 = p + q := by
  rw [QCalculus.pqBinom_succ_succ, Nat.sub_zero, pow_one, QCalculus.pqBinom_self,
    QCalculus.pqBinom_zero_right]
  ring

private lemma pqBinom_eval_2_2 (p q : ℝ) : QCalculus.pqBinom p q 2 2 = 1 :=
  QCalculus.pqBinom_self p q 2

private lemma pqBinom_eval_3_1 (p q : ℝ) :
    QCalculus.pqBinom p q 3 1 = p ^ 2 + q * (p + q) := by
  rw [QCalculus.pqBinom_succ_succ', Nat.sub_zero, QCalculus.pqBinom_zero_right, mul_one, pow_one,
    pqBinom_eval_2_1, add_comm]

private lemma pqBinom_eval_3_2 (p q : ℝ) :
    QCalculus.pqBinom p q 3 2 = p * (p + q) + q ^ 2 := by
  rw [QCalculus.pqBinom_succ_succ', show (2 : ℕ) - 1 = 1 from rfl, pow_one, pqBinom_eval_2_1,
    QCalculus.pqBinom_self, mul_one, add_comm]

/-- **Formal disproof of Proposition 2.1 Eq. (4)** (`main.tex:270-275`,
`arXiv:2305.18194v1`): for Charalambides' $p = 1, q = 1/2$ system (`charalambidesRpqSystem`)
with $k = 2$ and $n = 2 \le k + 1$, the compiled sum over all $r \in \{0, 1\}^2$ with
$\sum r_j \le 2$ equals $15/4$, whereas $\binom{3}{2}_{\mathcal{R}(1, 1/2)} = 7/4$. -/
theorem refute_prop_2_1_hs1 :
    ¬ (∀ (S : RpqCoupledSystem) (k n : ℕ), 1 ≤ k → 1 ≤ n → n ≤ k + 1 →
      ∑ r : Fin k → Fin 2 with binarySum r ≤ n,
        S.τ₁ ^ (-((weightedAscSum (fun j ↦ (r j : ℕ)) : ℤ) - ((n.choose 2 : ℕ) : ℤ))) *
          S.τ₂ ^ ((weightedAscSum (fun j ↦ (r j : ℕ)) : ℤ) - ((n.choose 2 : ℕ) : ℤ)) =
      rpqBinom S.toRpqSystem (k + 1) n) := by
  intro h
  let S := charalambidesRpqSystem (1 / 2) (by norm_num) (by norm_num)
  have h1 := h S 2 2 (by decide) (by decide) (by decide)
  have hτ₁ : S.τ₁ = 1 := by simp [S]
  have hτ₂ : S.τ₂ = 1 / 2 := by simp [S]
  have hrhs : rpqBinom S.toRpqSystem 3 2 = 7 / 4 := by
    rw [show S = jsRpqSystem 1 (1 / 2) (by norm_num) (by norm_num) le_rfl from
      charalambidesRpqSystem_eq _ _ _, rpqBinom_jsRpqSystem, pqBinom_eval_3_2]
    norm_num
  have hlhs :
      (∑ r : Fin 2 → Fin 2 with binarySum r ≤ 2,
        S.τ₁ ^ (-((weightedAscSum (fun j ↦ (r j : ℕ)) : ℤ) - ((Nat.choose 2 2 : ℕ) : ℤ))) *
          S.τ₂ ^ ((weightedAscSum (fun j ↦ (r j : ℕ)) : ℤ) - ((Nat.choose 2 2 : ℕ) : ℤ))) =
      15 / 4 := by
    rw [hτ₁, hτ₂]
    simp only [one_zpow, one_mul, Nat.choose_self, Nat.cast_one]
    rw [Finset.sum_filter, sum_finTwo_two]
    simp only [binarySum_def, weightedAscSum_def]
    norm_num [Fin.sum_univ_two, zpow_neg]
  rw [hlhs, hrhs] at h1
  norm_num at h1

/-- **Strict $p < 1$ Jagannathan--Srinivasa disproof of Proposition 2.1 Eq. (4)**
(`main.tex:270-275`): on `jsRpqSystem (2/3) (1/3)` ($0 < q < p < 1$) at $k = 1, n = 1$, the
compiled formula gives $(2/3)^0 (1/3)^0 + (2/3)^{-1} (1/3)^1 = 3/2 \ne 1 = \binom{2}{1}_{2/3, 1/3}$
because it uses $\tau_1^{-\sum j r_j}$ without the required $\tau_1^{n(k + 1 - n)}$ factor. -/
theorem refute_prop_2_1_hs1_js :
    ¬ (∀ (p q : ℝ) (hq : 0 < q) (hqp : q < p) (hp1 : p < 1) (k n : ℕ),
      1 ≤ k → 1 ≤ n → n ≤ k + 1 →
      let S := jsRpqSystem p q hq hqp hp1.le
      ∑ r : Fin k → Fin 2 with binarySum r ≤ n,
        S.τ₁ ^ (-((weightedAscSum (fun j ↦ (r j : ℕ)) : ℤ) - ((n.choose 2 : ℕ) : ℤ))) *
          S.τ₂ ^ ((weightedAscSum (fun j ↦ (r j : ℕ)) : ℤ) - ((n.choose 2 : ℕ) : ℤ)) =
      rpqBinom S.toRpqSystem (k + 1) n) := by
  intro h
  have h1 := h (2 / 3) (1 / 3) (by norm_num) (by norm_num) (by norm_num) 1 1
    (by decide) (by decide) (by decide)
  dsimp only at h1
  let S := jsRpqSystem (2 / 3) (1 / 3) (by norm_num) (by norm_num) (by norm_num)
  have hτ₁ : S.τ₁ = 2 / 3 := by simp [S]
  have hτ₂ : S.τ₂ = 1 / 3 := by simp [S]
  have hrhs : rpqBinom S.toRpqSystem 2 1 = 1 := by
    rw [rpqBinom_jsRpqSystem, pqBinom_eval_2_1]
    norm_num
  have hlhs :
      (∑ r : Fin 1 → Fin 2 with binarySum r ≤ 1,
        S.τ₁ ^ (-((weightedAscSum (fun j ↦ (r j : ℕ)) : ℤ) - ((Nat.choose 1 2 : ℕ) : ℤ))) *
          S.τ₂ ^ ((weightedAscSum (fun j ↦ (r j : ℕ)) : ℤ) - ((Nat.choose 1 2 : ℕ) : ℤ))) =
      3 / 2 := by
    rw [hτ₁, hτ₂, Finset.sum_filter, sum_finOne_fun, Fin.sum_univ_two]
    simp only [binarySum_def, weightedAscSum_def]
    norm_num [zpow_neg]
  change (∑ r : Fin 1 → Fin 2 with binarySum r ≤ 1,
      S.τ₁ ^ (-((weightedAscSum (fun j ↦ (r j : ℕ)) : ℤ) - ((Nat.choose 1 2 : ℕ) : ℤ))) *
        S.τ₂ ^ ((weightedAscSum (fun j ↦ (r j : ℕ)) : ℤ) - ((Nat.choose 1 2 : ℕ) : ℤ))) =
    rpqBinom S.toRpqSystem 2 1 at h1
  rw [hlhs, hrhs] at h1
  norm_num at h1

/-- **Formal disproof of Proposition 2.1 Eq. (6)** (`main.tex:276-280`,
`arXiv:2305.18194v1`): on `jsRpqSystem (2/3) (1/3)` ($0 < q < p < 1$) at $k = 1, n = 1$, the
compiled formula gives $3/2 \ne 1 = \binom{2}{1}_{2/3, 1/3}$ because it omits $\tau_1^{k n}$. -/
theorem refute_prop_2_1_hs2 :
    ¬ (∀ (S : RpqCoupledSystem) (k n : ℕ), S.p < 1 → 1 ≤ k → 1 ≤ n →
      ∑ r : Fin k → Fin (n + 1) with (∑ j : Fin k, (r j : ℕ)) ≤ n,
        S.τ₁ ^ (-(weightedAscSum (fun j ↦ (r j : ℕ)) : ℤ)) *
          S.τ₂ ^ (weightedAscSum (fun j ↦ (r j : ℕ)) : ℤ) =
      rpqBinom S.toRpqSystem (k + n) n) := by
  intro h
  let S := jsRpqSystem (2 / 3) (1 / 3) (by norm_num) (by norm_num) (by norm_num)
  have h1 := h S 1 1 (by norm_num [S]) (by decide) (by decide)
  have hτ₁ : S.τ₁ = 2 / 3 := by simp [S]
  have hτ₂ : S.τ₂ = 1 / 3 := by simp [S]
  have hrhs : rpqBinom S.toRpqSystem 2 1 = 1 := by
    rw [rpqBinom_jsRpqSystem, pqBinom_eval_2_1]
    norm_num
  have hlhs :
      (∑ r : Fin 1 → Fin 2 with (∑ j : Fin 1, (r j : ℕ)) ≤ 1,
        S.τ₁ ^ (-(weightedAscSum (fun j ↦ (r j : ℕ)) : ℤ)) *
          S.τ₂ ^ (weightedAscSum (fun j ↦ (r j : ℕ)) : ℤ)) =
      3 / 2 := by
    rw [hτ₁, hτ₂, Finset.sum_filter, sum_finOne_fun, Fin.sum_univ_two]
    simp only [weightedAscSum_def]
    norm_num [zpow_neg]
  rw [hlhs, hrhs] at h1
  norm_num at h1

/-- **Formal disproof of Theorem 2.2 Eq. (8)** (`main.tex:283-288`, `arXiv:2305.18194v1`):
under the paper's normalization $\sum_{j=1}^\nu m_j = k$ (`main.tex:309-310, 522, 600`), even
for `charalambidesRpqSystem (1/2)` ($p = 1, q = 1/2$) with $\nu = 2$, $m = (1, 1)$, $k = 2$,
and $n = 2$, the compiled inequality constraint $\sum r_j \le n$ gives $11/4$ whereas
$\binom{3}{2}_{\mathcal{R}(1, 1/2)} = 7/4$. -/
theorem refute_thm_2_2_hsa :
    ¬ (∀ (S : RpqCoupledSystem) (ν k n : ℕ) (m : Fin ν → ℕ),
      1 ≤ ν → 1 ≤ n → (∀ j : Fin ν, 1 ≤ m j) → (∑ j : Fin ν, m j) = k → n ≤ k + 1 →
      rpqBinom S.toRpqSystem (k + 1) n =
        ∑ r : Fin ν → Fin (n + 1) with
            (∀ j : Fin ν, (r j : ℕ) ≤ m j) ∧ (∑ j : Fin ν, (r j : ℕ)) ≤ n,
          (S.τ₁ ^ (∑ j : Fin ν,
              ((n : ℤ) - (prefixSum (fun i ↦ (r i : ℕ)) j : ℤ)) *
                ((m j : ℤ) - (r j : ℕ))) /
            S.τ₂ ^ (∑ j : Fin ν,
              ((prefixSum m j : ℤ) + n - prefixSum (fun i ↦ (r i : ℕ)) j - k - 1) *
                (r j : ℕ))) *
          ∏ j : Fin ν, rpqBinom S.toRpqSystem (m j) (r j : ℕ)) := by
  intro h
  let S := charalambidesRpqSystem (1 / 2) (by norm_num) (by norm_num)
  let m : Fin 2 → ℕ := ![1, 1]
  have h1 := h S 2 2 2 m (by decide) (by decide)
    (fun j ↦ by fin_cases j <;> decide) (by decide) (by decide)
  have hτ₁ : S.τ₁ = 1 := by simp [S]
  have hτ₂ : S.τ₂ = 1 / 2 := by simp [S]
  have hlhs : rpqBinom S.toRpqSystem 3 2 = 7 / 4 := by
    rw [show S = jsRpqSystem 1 (1 / 2) (by norm_num) (by norm_num) le_rfl from
      charalambidesRpqSystem_eq _ _ _, rpqBinom_jsRpqSystem, pqBinom_eval_3_2]
    norm_num
  have hbinom : ∀ a b : ℕ, rpqBinom S.toRpqSystem a b = QCalculus.pqBinom 1 (1 / 2) a b :=
    fun a b ↦ by
      rw [show S = jsRpqSystem 1 (1 / 2) (by norm_num) (by norm_num) le_rfl from
        charalambidesRpqSystem_eq _ _ _]
      exact rpqBinom_jsRpqSystem 1 (1 / 2) _ _ _ a b
  rw [hlhs, hτ₁, hτ₂] at h1
  simp only [hbinom, one_zpow, one_div] at h1
  rw [Finset.sum_filter, sum_finTwo_three] at h1
  simp only [prefixSum_def] at h1
  norm_num [m, Fin.sum_univ_two, Fin.prod_univ_two, zpow_neg] at h1

/-- **Strict $p < 1$ Jagannathan--Srinivasa disproof of Theorem 2.2 Eq. (8)**
(`main.tex:283-288`): under $\sum_{j=1}^\nu m_j = k$, on `jsRpqSystem (2/3) (1/3)` at
$\nu = 2, m = (1, 1), k = 2, n = 2$, the compiled formula evaluates to
$79/81 \ne 7/9 = \binom{3}{2}_{2/3, 1/3}$. -/
theorem refute_thm_2_2_hsa_js :
    ¬ (∀ (p q : ℝ) (hq : 0 < q) (hqp : q < p) (hp1 : p < 1)
      (ν k n : ℕ) (m : Fin ν → ℕ),
      1 ≤ ν → 1 ≤ n → (∀ j : Fin ν, 1 ≤ m j) → (∑ j : Fin ν, m j) = k → n ≤ k + 1 →
      let S := jsRpqSystem p q hq hqp hp1.le
      rpqBinom S.toRpqSystem (k + 1) n =
        ∑ r : Fin ν → Fin (n + 1) with
            (∀ j : Fin ν, (r j : ℕ) ≤ m j) ∧ (∑ j : Fin ν, (r j : ℕ)) ≤ n,
          (S.τ₁ ^ (∑ j : Fin ν,
              ((n : ℤ) - (prefixSum (fun i ↦ (r i : ℕ)) j : ℤ)) *
                ((m j : ℤ) - (r j : ℕ))) /
            S.τ₂ ^ (∑ j : Fin ν,
              ((prefixSum m j : ℤ) + n - prefixSum (fun i ↦ (r i : ℕ)) j - k - 1) *
                (r j : ℕ))) *
          ∏ j : Fin ν, rpqBinom S.toRpqSystem (m j) (r j : ℕ)) := by
  intro h
  let m : Fin 2 → ℕ := ![1, 1]
  have h1 := h (2 / 3) (1 / 3) (by norm_num) (by norm_num) (by norm_num) 2 2 2 m
    (by decide) (by decide) (fun j ↦ by fin_cases j <;> decide) (by decide) (by decide)
  dsimp only at h1
  let S := jsRpqSystem (2 / 3) (1 / 3) (by norm_num) (by norm_num) (by norm_num)
  have hτ₁ : S.τ₁ = 2 / 3 := by simp [S]
  have hτ₂ : S.τ₂ = 1 / 3 := by simp [S]
  have hlhs : rpqBinom S.toRpqSystem 3 2 = 7 / 9 := by
    rw [rpqBinom_jsRpqSystem, pqBinom_eval_3_2]; norm_num
  have hbinom : ∀ a b : ℕ, rpqBinom S.toRpqSystem a b = QCalculus.pqBinom (2 / 3) (1 / 3) a b :=
    fun a b ↦ rpqBinom_jsRpqSystem (2 / 3) (1 / 3) _ _ _ a b
  change rpqBinom S.toRpqSystem 3 2 =
      ∑ r : Fin 2 → Fin 3 with
          (∀ j : Fin 2, (r j : ℕ) ≤ m j) ∧ (∑ j : Fin 2, (r j : ℕ)) ≤ 2,
        (S.τ₁ ^ (∑ j : Fin 2,
            ((2 : ℤ) - (prefixSum (fun i ↦ (r i : ℕ)) j : ℤ)) *
              ((m j : ℤ) - (r j : ℕ))) /
          S.τ₂ ^ (∑ j : Fin 2,
            ((prefixSum m j : ℤ) + 2 - prefixSum (fun i ↦ (r i : ℕ)) j - 2 - 1) *
              (r j : ℕ))) *
        ∏ j : Fin 2, rpqBinom S.toRpqSystem (m j) (r j : ℕ) at h1
  rw [hlhs, hτ₁, hτ₂] at h1
  simp only [hbinom] at h1
  rw [Finset.sum_filter, sum_finTwo_three] at h1
  simp only [prefixSum_def] at h1
  norm_num [m, Fin.sum_univ_two, Fin.prod_univ_two, zpow_neg] at h1

/-- **Formal disproof of Theorem 2.2 Eq. (11)** (`main.tex:289-294`,
`arXiv:2305.18194v1`): on `jsRpqSystem (2/3) (1/3)` ($0 < q < p < 1$) with
$\nu = 2, m = (1, 1), k = 2, n = 1$, the compiled exponent $(n - s_j)(m_j - 1) = 0$ yields
$13/9 \ne 7/9 = \binom{3}{1}_{2/3, 1/3}$. -/
theorem refute_thm_2_2_hsb :
    ¬ (∀ (S : RpqCoupledSystem) (ν k n : ℕ) (m : Fin ν → ℕ),
      S.p < 1 → 1 ≤ ν → 1 ≤ n → (∀ j : Fin ν, 1 ≤ m j) → (∑ j : Fin ν, m j) = k →
      rpqBinom S.toRpqSystem (k + n) n =
        ∑ r : Fin ν → Fin (n + 1) with (∑ j : Fin ν, (r j : ℕ)) ≤ n,
          (S.τ₁ ^ (∑ j : Fin ν,
              ((n : ℤ) - (prefixSum (fun i ↦ (r i : ℕ)) j : ℤ)) * ((m j : ℤ) - 1)) /
            S.τ₂ ^ (∑ j : Fin ν,
              ((prefixSum m j : ℤ) - k - 1) * (r j : ℕ))) *
          ∏ j : Fin ν, rpqBinom S.toRpqSystem (m j + (r j : ℕ) - 1) (r j : ℕ)) := by
  intro h
  let S := jsRpqSystem (2 / 3) (1 / 3) (by norm_num) (by norm_num) (by norm_num)
  let m : Fin 2 → ℕ := ![1, 1]
  have h1 := h S 2 2 1 m (by norm_num [S]) (by decide) (by decide)
    (fun j ↦ by fin_cases j <;> decide) (by decide)
  have hτ₁ : S.τ₁ = 2 / 3 := by simp [S]
  have hτ₂ : S.τ₂ = 1 / 3 := by simp [S]
  have hlhs : rpqBinom S.toRpqSystem 3 1 = 7 / 9 := by
    rw [rpqBinom_jsRpqSystem, pqBinom_eval_3_1]; norm_num
  have hbinom : ∀ a b : ℕ, rpqBinom S.toRpqSystem a b = QCalculus.pqBinom (2 / 3) (1 / 3) a b :=
    fun a b ↦ rpqBinom_jsRpqSystem (2 / 3) (1 / 3) _ _ _ a b
  rw [hlhs, hτ₁, hτ₂] at h1
  simp only [hbinom] at h1
  rw [Finset.sum_filter, sum_finTwo_two] at h1
  simp only [prefixSum_def] at h1
  norm_num [m, Fin.sum_univ_two, Fin.prod_univ_two, zpow_neg] at h1

/-- **Formal disproof of Remark 2.3(a) Eq. (335)** (`main.tex:333-337`):
$(p, q)$-specialization of Eq. (4) fails at $p = 2/3, q = 1/3, k = 1, n = 1$ ($3/2 \ne 1$). -/
theorem refute_remark_2_3_a_hs1 :
    ¬ (∀ (p q : ℝ), 0 < q → q < p → p < 1 → ∀ k n : ℕ, 1 ≤ k → 1 ≤ n → n ≤ k + 1 →
      ∑ r : Fin k → Fin 2 with binarySum r ≤ n,
        p ^ (-((weightedAscSum (fun j ↦ (r j : ℕ)) : ℤ) - ((n.choose 2 : ℕ) : ℤ))) *
          q ^ ((weightedAscSum (fun j ↦ (r j : ℕ)) : ℤ) - ((n.choose 2 : ℕ) : ℤ)) =
      QCalculus.pqBinom p q (k + 1) n) := by
  intro h
  have h1 := h (2 / 3) (1 / 3) (by norm_num) (by norm_num) (by norm_num) 1 1
    (by decide) (by decide) (by decide)
  rw [Finset.sum_filter, sum_finOne_fun, Fin.sum_univ_two, show 1 + 1 = 2 from rfl,
    pqBinom_eval_2_1] at h1
  simp only [binarySum_def, weightedAscSum_def] at h1
  norm_num [zpow_neg] at h1

/-- **Formal disproof of Remark 2.3(a) Eq. (339)** (`main.tex:338-341`):
$(p, q)$-specialization of Eq. (6) fails at $p = 2/3, q = 1/3, k = 1, n = 1$ ($3/2 \ne 1$). -/
theorem refute_remark_2_3_a_hs2 :
    ¬ (∀ (p q : ℝ), 0 < q → q < p → p < 1 → ∀ k n : ℕ, 1 ≤ k → 1 ≤ n →
      ∑ r : Fin k → Fin (n + 1) with (∑ j : Fin k, (r j : ℕ)) ≤ n,
        p ^ (-(weightedAscSum (fun j ↦ (r j : ℕ)) : ℤ)) *
          q ^ (weightedAscSum (fun j ↦ (r j : ℕ)) : ℤ) =
      QCalculus.pqBinom p q (k + n) n) := by
  intro h
  have h1 := h (2 / 3) (1 / 3) (by norm_num) (by norm_num) (by norm_num) 1 1 (by decide) (by decide)
  have hrhs : QCalculus.pqBinom (2 / 3 : ℝ) (1 / 3 : ℝ) (1 + 1) 1 = 1 := by
    change QCalculus.pqBinom (2 / 3 : ℝ) (1 / 3 : ℝ) 2 1 = 1
    rw [pqBinom_eval_2_1]; norm_num
  rw [Finset.sum_filter, sum_finOne_fun, Fin.sum_univ_two, hrhs] at h1
  simp only [weightedAscSum_def] at h1
  norm_num [zpow_neg] at h1

/-- **Formal disproof of Remark 2.3(a) Eq. (343)** (`main.tex:342-345`):
$(p, q)$-specialization of Eq. (8) under $\sum_{j=1}^\nu m_j = k$ fails at
$p = 2/3, q = 1/3, \nu = 2, m = (1, 1), k = 2, n = 2$ ($7/9 \ne 79/81$). -/
theorem refute_remark_2_3_a_hsa :
    ¬ (∀ (p q : ℝ), 0 < q → q < p → p < 1 →
      ∀ (ν k n : ℕ) (m : Fin ν → ℕ),
        1 ≤ ν → 1 ≤ n → (∀ j : Fin ν, 1 ≤ m j) → (∑ j : Fin ν, m j) = k → n ≤ k + 1 →
        QCalculus.pqBinom p q (k + 1) n =
          ∑ r : Fin ν → Fin (n + 1) with
              (∀ j : Fin ν, (r j : ℕ) ≤ m j) ∧ (∑ j : Fin ν, (r j : ℕ)) ≤ n,
            p ^ (∑ j : Fin ν,
                ((n : ℤ) - (prefixSum (fun i ↦ (r i : ℕ)) j : ℤ)) *
                  ((m j : ℤ) - (r j : ℕ))) *
              q ^ (∑ j : Fin ν,
                ((k : ℤ) - prefixSum m j - n + prefixSum (fun i ↦ (r i : ℕ)) j + 1) *
                  (r j : ℕ)) *
              ∏ j : Fin ν, QCalculus.pqBinom p q (m j) (r j : ℕ)) := by
  intro h
  let m : Fin 2 → ℕ := ![1, 1]
  have h1 := h (2 / 3) (1 / 3) (by norm_num) (by norm_num) (by norm_num) 2 2 2 m
    (by decide) (by decide) (fun j ↦ by fin_cases j <;> decide) (by decide) (by decide)
  have hlhs : QCalculus.pqBinom (2 / 3 : ℝ) (1 / 3 : ℝ) (2 + 1) 2 = 7 / 9 := by
    change QCalculus.pqBinom (2 / 3 : ℝ) (1 / 3 : ℝ) 3 2 = 7 / 9
    rw [pqBinom_eval_3_2]; norm_num
  rw [hlhs, Finset.sum_filter, sum_finTwo_three] at h1
  simp only [prefixSum_def] at h1
  norm_num [m, Fin.sum_univ_two, Fin.prod_univ_two, zpow_neg] at h1

/-- **Formal disproof of Remark 2.3(a) Eq. (347)** (`main.tex:346-350`):
$(p, q)$-specialization of Eq. (11) fails at $p = 2/3, q = 1/3, \nu = 2, m = (1, 1), k = 2,
n = 1$ ($7/9 \ne 13/9$). -/
theorem refute_remark_2_3_a_hsb :
    ¬ (∀ (p q : ℝ), 0 < q → q < p → p < 1 →
      ∀ (ν k n : ℕ) (m : Fin ν → ℕ),
        1 ≤ ν → 1 ≤ n → (∀ j : Fin ν, 1 ≤ m j) → (∑ j : Fin ν, m j) = k →
        QCalculus.pqBinom p q (k + n) n =
          ∑ r : Fin ν → Fin (n + 1) with (∑ j : Fin ν, (r j : ℕ)) ≤ n,
            p ^ (∑ j : Fin ν,
                ((n : ℤ) - (prefixSum (fun i ↦ (r i : ℕ)) j : ℤ)) * ((m j : ℤ) - 1)) *
              q ^ (∑ j : Fin ν, ((k : ℤ) - prefixSum m j + 1) * (r j : ℕ)) *
              ∏ j : Fin ν, QCalculus.pqBinom p q (m j + (r j : ℕ) - 1) (r j : ℕ)) := by
  intro h
  let m : Fin 2 → ℕ := ![1, 1]
  have h1 := h (2 / 3) (1 / 3) (by norm_num) (by norm_num) (by norm_num) 2 2 1 m
    (by decide) (by decide) (fun j ↦ by fin_cases j <;> decide) (by decide)
  have hlhs : QCalculus.pqBinom (2 / 3 : ℝ) (1 / 3 : ℝ) (2 + 1) 1 = 7 / 9 := by
    change QCalculus.pqBinom (2 / 3 : ℝ) (1 / 3 : ℝ) 3 1 = 7 / 9
    rw [pqBinom_eval_3_1]; norm_num
  rw [hlhs, Finset.sum_filter, sum_finTwo_two] at h1
  simp only [prefixSum_def] at h1
  norm_num [m, Fin.sum_univ_two, Fin.prod_univ_two, zpow_neg] at h1

/-- **Formal disproof of the Section 4.1 Cauchy identity** (`main.tex:1052`,
`arXiv:2305.18194v1`): on `jsRpqSystem (2/3) (1/3)` ($0 < q < p < 1$) at $k = 2, m = 1, n = 1$,
the compiled formula evaluates to $3/2 \ne 7/9 = \binom{3}{1}_{2/3, 1/3}$. -/
theorem refute_cauchy_l1052 :
    ¬ (∀ (S : RpqCoupledSystem) (k m n : ℕ), S.p < 1 → 1 ≤ k → 1 ≤ m → 1 ≤ n → m + 1 ≤ k →
      ∑ r ∈ Finset.range (n + 1),
        S.τ₁ ^ (((m : ℤ) - k) * r) * S.τ₂ ^ (((k : ℤ) - m) * r) *
          rpqBinom S.toRpqSystem (m + r) r *
          rpqBinom S.toRpqSystem (k - m + n - r - 1) (n - r) =
      rpqBinom S.toRpqSystem (k + n) n) := by
  intro h
  let S := jsRpqSystem (2 / 3) (1 / 3) (by norm_num) (by norm_num) (by norm_num)
  have h1 := h S 2 1 1 (by norm_num [S]) (by decide) (by decide) (by decide) (by decide)
  have hτ₁ : S.τ₁ = 2 / 3 := by simp [S]
  have hτ₂ : S.τ₂ = 1 / 3 := by simp [S]
  have hbinom : ∀ a b : ℕ, rpqBinom S.toRpqSystem a b = QCalculus.pqBinom (2 / 3) (1 / 3) a b :=
    fun a b ↦ rpqBinom_jsRpqSystem (2 / 3) (1 / 3) _ _ _ a b
  simp only [hτ₁, hτ₂, hbinom] at h1
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h1
  simp only [Nat.add_sub_cancel, Nat.sub_zero, Nat.sub_self, QCalculus.pqBinom_zero_right] at h1
  rw [pqBinom_eval_2_1, pqBinom_eval_3_1] at h1
  norm_num [zpow_neg] at h1

end Papers.arxiv_2305_18194
