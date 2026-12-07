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
public import Papers.arxiv_2305_18194.FermiDiracModel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Refutations of Section 3 ($\mathcal{R}(p, q)$-Fermi--Dirac Model)

This module provides formal standard-Lean-axioms disproofs (`theorem refute_*`) of the false
identities and distributional claims in Section 3 (`main.tex:402-804`) of `arXiv:2305.18194v1`.

Every disproof retains **all** standing Section 1--4 hypotheses (`RpqCoupledSystem`: `RpqSystem`
with $0 < q < p \le 1$, analyticity, Laurent convergence, $\mathcal{R}(1, 1) = 0$, and positivity
$\mathcal{R}(p^n, q^n) > 0$ for $n \ge 1$, together with characteristic scales $\tau_1, \tau_2 > 0$
coupled to $\mathcal{R}$ via $[n]_{\mathcal{R}(p,q)} = [n]_{\tau_1,\tau_2}$) together with all local
hypotheses stated in Section 3 (and even adds strict $p < 1$, interior index constraints, and
nonvanishing denominators), showing that the compiled formulas fail on the canonical
`charalambidesRpqSystem` and `jsRpqSystem` witnesses.

## Formal Disproofs

- `refute_thm_3_1`, `refute_thm_3_1_js`: refutations of Theorem 3.1 Eq. (14)
  (`main.tex:402-409`), both in general `RpqCoupledSystem` and specifically in the strict $p < 1$
  Jagannathan--Srinivasa system `jsRpqSystem`.
- `refute_thm_3_2`: refutation of Theorem 3.2 (`main.tex:427-430`), disproving equality between
  the true conditional `PMF.filter` / `PMF.map` probability of `bernoulliProdPMF` and
  Eq. (14) even for configurations inside the sharp band $n - 1 \le \sum x_j \le n$.
- `refute_thm_3_3_i`, `refute_thm_3_3_ii`: refutations of Theorem 3.3(i)--(ii)
  (`main.tex:470-485`).
- `refute_thm_3_4_i`, `refute_thm_3_4_ii`, `refute_thm_3_4_iii`: refutations of
  Theorem 3.4(i)--(iii) (`main.tex:528-549`).
- `refute_thm_3_5_mean`, `refute_thm_3_5_var`, `refute_thm_3_5_weighted_snd`,
  `refute_thm_3_5_cov`: refutations of all four moment identities in Theorem 3.5
  (`main.tex:626-647`) against the actual bivariate moments of `pqFermiDiracPMF` at both $(p, q)$
  and $(p^{-1}, q^{-1})$ (and both `QCalculus.pqInt` and `rpqFixedDualNumber`).
- `refute_sec_3_2_b_pmf`, `refute_sec_3_2_b_mean`: refutations of the Jagannathan--Srinivasa
  specializations in Section 3.2(b) (`main.tex:737-804`).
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

private lemma fin_cons_vec2 (a b c : Fin 2) : Fin.cons a ![b, c] = ![a, b, c] := by
  ext i
  fin_cases i <;> rfl

private lemma sum_finThree_two {α : Type*} [AddCommMonoid α]
    (f : (Fin 3 → Fin 2) → α) :
    (∑ r : Fin 3 → Fin 2, f r) =
      (f ![0, 0, 0] + f ![0, 0, 1] + (f ![0, 1, 0] + f ![0, 1, 1])) +
        (f ![1, 0, 0] + f ![1, 0, 1] + (f ![1, 1, 0] + f ![1, 1, 1])) := by
  rw [← (Fin.consEquiv (fun _ : Fin 3 ↦ Fin 2)).sum_comp, Fintype.sum_prod_type,
    Fin.sum_univ_two]
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, sum_finTwo_two, fin_cons_vec2]

private lemma pqBinom_eval_2_1 (p q : ℝ) : QCalculus.pqBinom p q 2 1 = p + q := by
  rw [QCalculus.pqBinom_succ_succ, Nat.sub_zero, pow_one, QCalculus.pqBinom_self,
    QCalculus.pqBinom_zero_right]
  ring

private lemma pqBinom_eval_3_1 (p q : ℝ) : QCalculus.pqBinom p q 3 1 = p ^ 2 + q * (p + q) := by
  rw [QCalculus.pqBinom_succ_succ', Nat.sub_zero, QCalculus.pqBinom_zero_right, mul_one, pow_one,
    pqBinom_eval_2_1, add_comm]

private lemma pqBinom_eval_3_2 (p q : ℝ) : QCalculus.pqBinom p q 3 2 = p * (p + q) + q ^ 2 := by
  rw [QCalculus.pqBinom_succ_succ', show (2 : ℕ) - 1 = 1 from rfl, pow_one, pqBinom_eval_2_1,
    QCalculus.pqBinom_self, mul_one, add_comm]

private lemma pqBinom_eval_4_1 (p q : ℝ) :
    QCalculus.pqBinom p q 4 1 = p ^ 3 + q * (p ^ 2 + q * (p + q)) := by
  rw [QCalculus.pqBinom_succ_succ', Nat.sub_zero, QCalculus.pqBinom_zero_right, mul_one, pow_one,
    pqBinom_eval_3_1, add_comm]

private lemma pqBinom_eval_4_2 (p q : ℝ) :
    QCalculus.pqBinom p q 4 2 =
      p ^ 2 * (p ^ 2 + q * (p + q)) + q ^ 2 * (p * (p + q) + q ^ 2) := by
  rw [QCalculus.pqBinom_succ_succ', show (3 : ℕ) - 1 = 2 from rfl, pqBinom_eval_3_1,
    pqBinom_eval_3_2, add_comm]

private lemma pqInt_eval_js (m : ℕ) :
    QCalculus.pqInt (2 / 3 : ℝ) (1 / 3 : ℝ) m =
      ((2 / 3 : ℝ) ^ m - (1 / 3 : ℝ) ^ m) / (2 / 3 - 1 / 3) :=
  QCalculus.pqInt_eq_sub_div (by norm_num) m

private lemma pqInt_eval_js_inv (m : ℕ) :
    QCalculus.pqInt (2 / 3 : ℝ)⁻¹ (1 / 3 : ℝ)⁻¹ m =
      ((2 / 3 : ℝ)⁻¹ ^ m - (1 / 3 : ℝ)⁻¹ ^ m) / ((2 / 3 : ℝ)⁻¹ - (1 / 3 : ℝ)⁻¹) :=
  QCalculus.pqInt_eq_sub_div (by norm_num) m

private lemma pqInt_eval_js_inv_norm (m : ℕ) :
    QCalculus.pqInt (3 / 2 : ℝ) (3 : ℝ) m =
      ((3 / 2 : ℝ) ^ m - (3 : ℝ) ^ m) / (3 / 2 - 3) :=
  QCalculus.pqInt_eq_sub_div (by norm_num) m

private noncomputable def jsWitness : RpqCoupledSystem :=
  jsRpqSystem (2 / 3) (1 / 3) (by norm_num) (by norm_num) (by norm_num)

private lemma jsWitness_p : jsWitness.p = 2 / 3 := by simp [jsWitness]
private lemma jsWitness_q : jsWitness.q = 1 / 3 := by simp [jsWitness]
private lemma jsWitness_τ₁ : jsWitness.τ₁ = 2 / 3 := by simp [jsWitness]
private lemma jsWitness_τ₂ : jsWitness.τ₂ = 1 / 3 := by simp [jsWitness]

private lemma jsWitness_p_lt_one : jsWitness.p < 1 := by
  rw [jsWitness_p]
  norm_num

private lemma jsWitness_rpqBinom (a b : ℕ) :
    rpqBinom jsWitness.toRpqSystem a b = QCalculus.pqBinom (2 / 3) (1 / 3) a b :=
  rpqBinom_jsRpqSystem (2 / 3) (1 / 3) _ _ _ a b

private lemma jsWitness_rpqFixedDualNumber (m : ℕ) :
    rpqFixedDualNumber jsWitness.toRpqSystem m =
      ((2 / 3 : ℝ)⁻¹ ^ m - (1 / 3 : ℝ)⁻¹ ^ m) / (2 / 3 - 1 / 3) :=
  rpqFixedDualNumber_jsRpqSystem (2 / 3) (1 / 3) _ _ _ m

private lemma jsWitness_rpqFixedDualNumber_3_ne :
    rpqFixedDualNumber jsWitness.toRpqSystem 3 ≠ 0 := by
  rw [jsWitness_rpqFixedDualNumber]
  norm_num

private lemma jsWitness_rpqFixedDualNumber_4_ne :
    rpqFixedDualNumber jsWitness.toRpqSystem 4 ≠ 0 := by
  rw [jsWitness_rpqFixedDualNumber]
  norm_num

private lemma pmfVar_eq_expect_sq_sub {α : Type*} [Fintype α] (μ : PMF α) (f : α → ℝ) :
    (∑ x : α, (μ x).toReal * (f x - ∑ y : α, (μ y).toReal * f y) ^ 2) =
      (∑ x : α, (μ x).toReal * f x ^ 2) - (∑ x : α, (μ x).toReal * f x) ^ 2 := by
  set m := ∑ x : α, (μ x).toReal * f x
  have hsum1 : ∑ x : α, (μ x).toReal = 1 := by
    simpa using (PMF.isProbDist_toProbDist μ).sum_eq_one
  calc
    (∑ x : α, (μ x).toReal * (f x - m) ^ 2)
      = ∑ x : α, ((μ x).toReal * f x ^ 2 - 2 * m * ((μ x).toReal * f x) +
          m ^ 2 * (μ x).toReal) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          ring
    _ = (∑ x : α, (μ x).toReal * f x ^ 2) - 2 * m * (∑ x : α, (μ x).toReal * f x) +
          m ^ 2 * (∑ x : α, (μ x).toReal) := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = (∑ x : α, (μ x).toReal * f x ^ 2) - m ^ 2 := by
          rw [hsum1]
          dsimp only [m]
          ring

private lemma pmfCov_eq_expect_mul_sub {α : Type*} [Fintype α] (μ : PMF α) (f g : α → ℝ) :
    (∑ x : α, (μ x).toReal *
        ((f x - ∑ y : α, (μ y).toReal * f y) *
          (g x - ∑ y : α, (μ y).toReal * g y))) =
      (∑ x : α, (μ x).toReal * (f x * g x)) -
        (∑ x : α, (μ x).toReal * f x) * (∑ x : α, (μ x).toReal * g x) := by
  set mf := ∑ x : α, (μ x).toReal * f x
  set mg := ∑ x : α, (μ x).toReal * g x
  have hsum1 : ∑ x : α, (μ x).toReal = 1 := by
    simpa using (PMF.isProbDist_toProbDist μ).sum_eq_one
  calc
    (∑ x : α, (μ x).toReal * ((f x - mf) * (g x - mg)))
      = ∑ x : α, ((μ x).toReal * (f x * g x) - mg * ((μ x).toReal * f x) -
          mf * ((μ x).toReal * g x) + mf * mg * (μ x).toReal) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          ring
    _ = (∑ x : α, (μ x).toReal * (f x * g x)) - mg * (∑ x : α, (μ x).toReal * f x) -
          mf * (∑ x : α, (μ x).toReal * g x) + mf * mg * (∑ x : α, (μ x).toReal) := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = (∑ x : α, (μ x).toReal * (f x * g x)) - mf * mg := by
          rw [hsum1]
          dsimp only [mf, mg]
          ring

/-- **Formal disproof of Theorem 3.1 Eq. (14)** (`main.tex:402-409`,
`arXiv:2305.18194v1`): for Charalambides' $p = 1, q = 1/2$ system (`charalambidesRpqSystem`)
with $k = 2, n = 2$, the compiled mass function summed over
$\{x \in \{0,1\}^2 \mid \sum x_j \le 2\}$ equals $15/7 \ne 1$ because it sums outside the sharp
band $n - 1 \le \sum x_j \le n$ and uses $\tau_1^{kn}$ in place of $\tau_1^{n(k + 1 - n)}$. -/
theorem refute_thm_3_1 :
    ¬ (∀ (S : RpqCoupledSystem) (k n : ℕ), 1 ≤ k → 1 ≤ n → n ≤ k + 1 →
      ∑ x : Fin k → Fin 2 with binarySum x ≤ n,
        S.τ₁ ^ (-((weightedDescSum (fun j ↦ (x j : ℕ)) : ℤ) -
            ((n.choose 2 : ℕ) : ℤ) - (k : ℤ) * n)) *
          S.τ₂ ^ ((weightedDescSum (fun j ↦ (x j : ℕ)) : ℤ) - ((n.choose 2 : ℕ) : ℤ)) /
          rpqBinom S.toRpqSystem (k + 1) n = 1) := by
  intro h
  let S := charalambidesRpqSystem (1 / 2) (by norm_num) (by norm_num)
  have h1 := h S 2 2 (by decide) (by decide) (by decide)
  have hτ₁ : S.τ₁ = 1 := by simp [S]
  have hτ₂ : S.τ₂ = 1 / 2 := by simp [S]
  have hbin : rpqBinom S.toRpqSystem 3 2 = 7 / 4 := by
    rw [show S = jsRpqSystem 1 (1 / 2) (by norm_num) (by norm_num) le_rfl from
      charalambidesRpqSystem_eq _ _ _, rpqBinom_jsRpqSystem, pqBinom_eval_3_2]
    norm_num
  rw [hτ₁, hτ₂, hbin, Finset.sum_filter, sum_finTwo_two] at h1
  simp only [one_zpow, one_mul, binarySum_def, weightedDescSum_def] at h1
  norm_num [Fin.sum_univ_two, zpow_neg] at h1

/-- **Strict $p < 1$ Jagannathan--Srinivasa disproof of Theorem 3.1 Eq. (14)**
(`main.tex:402-409`, `arXiv:2305.18194v1`): on `jsRpqSystem (2/3) (1/3)` ($0 < q < p < 1$) at
$k = 2, n = 2$, the compiled mass function sums to $20/21 \ne 1$. -/
theorem refute_thm_3_1_js :
    ¬ (∀ (p q : ℝ) (hq : 0 < q) (hqp : q < p) (hp1 : p < 1) (k n : ℕ),
      1 ≤ k → 1 ≤ n → n ≤ k + 1 →
      let S := jsRpqSystem p q hq hqp hp1.le
      ∑ x : Fin k → Fin 2 with binarySum x ≤ n,
        S.τ₁ ^ (-((weightedDescSum (fun j ↦ (x j : ℕ)) : ℤ) -
            ((n.choose 2 : ℕ) : ℤ) - (k : ℤ) * n)) *
          S.τ₂ ^ ((weightedDescSum (fun j ↦ (x j : ℕ)) : ℤ) - ((n.choose 2 : ℕ) : ℤ)) /
          rpqBinom S.toRpqSystem (k + 1) n = 1) := by
  intro h
  have h1 := h (2 / 3) (1 / 3) (by norm_num) (by norm_num) (by norm_num) 2 2
    (by decide) (by decide) (by decide)
  dsimp only at h1
  let S := jsRpqSystem (2 / 3) (1 / 3) (by norm_num) (by norm_num) (by norm_num)
  have hτ₁ : S.τ₁ = 2 / 3 := by simp [S]
  have hτ₂ : S.τ₂ = 1 / 3 := by simp [S]
  have hbin : rpqBinom S.toRpqSystem 3 2 = 7 / 9 := by
    rw [rpqBinom_jsRpqSystem, pqBinom_eval_3_2]
    norm_num
  change (∑ x : Fin 2 → Fin 2 with binarySum x ≤ 2,
      S.τ₁ ^ (-((weightedDescSum (fun j ↦ (x j : ℕ)) : ℤ) -
          ((Nat.choose 2 2 : ℕ) : ℤ) - (2 : ℤ) * 2)) *
        S.τ₂ ^ ((weightedDescSum (fun j ↦ (x j : ℕ)) : ℤ) - ((Nat.choose 2 2 : ℕ) : ℤ)) /
        rpqBinom S.toRpqSystem 3 2) = 1 at h1
  rw [hτ₁, hτ₂, hbin, Finset.sum_filter, sum_finTwo_two] at h1
  simp only [binarySum_def, weightedDescSum_def] at h1
  norm_num [Fin.sum_univ_two, zpow_neg] at h1

/-- **Formal disproof of Theorem 3.2** (`main.tex:427-430, 448, 464`,
`arXiv:2305.18194v1`): on `jsRpqSystem (2/3) (1/3)` ($0 < q < p < 1$) with $\theta = 1, k = 2,
n = 1$, and $x = (0, 0)$ (inside the valid band $n - 1 \le \sum x_j \le n$), the true
conditional `PMF.filter` / `PMF.map` probability of `bernoulliProdPMF` equals $1/7$, whereas
Eq. (14) evaluates to $4/7$. -/
theorem refute_thm_3_2 :
    ¬ (∀ (S : RpqCoupledSystem) (θ : ℝ) (hθ : 0 < θ) (k n : ℕ), n ≤ k + 1 →
      S.p < 1 → 1 ≤ k → 1 ≤ n →
      ∀ (hex : ∃ z ∈ {z : Fin (k + 1) → Fin 2 | binarySum z = n},
          z ∈ (bernoulliProdPMF k S.hτ₁_pos S.hτ₂_pos hθ).support)
        (x : Fin k → Fin 2), n - 1 ≤ binarySum x → binarySum x ≤ n →
        ((((bernoulliProdPMF k S.hτ₁_pos S.hτ₂_pos hθ).filter
          {z | binarySum z = n} hex).map Fin.init) x).toReal =
          S.τ₁ ^ (-((weightedDescSum (fun j ↦ (x j : ℕ)) : ℤ) -
              ((n.choose 2 : ℕ) : ℤ) - (k : ℤ) * n)) *
            S.τ₂ ^ ((weightedDescSum (fun j ↦ (x j : ℕ)) : ℤ) - ((n.choose 2 : ℕ) : ℤ)) /
            rpqBinom S.toRpqSystem (k + 1) n) := by
  intro h
  let S := jsRpqSystem (2 / 3) (1 / 3) (by norm_num) (by norm_num) (by norm_num)
  have hex : ∃ z ∈ {z : Fin (2 + 1) → Fin 2 | binarySum z = 1},
      z ∈ (bernoulliProdPMF 2 S.hτ₁_pos S.hτ₂_pos one_pos).support :=
    ⟨![1, 0, 0], by simp [binarySum_def, Fin.sum_univ_three],
      mem_support_bernoulliProdPMF 2 S.hτ₁_pos S.hτ₂_pos one_pos ![1, 0, 0]⟩
  have h1 := h S 1 one_pos 2 1 (by decide) (by norm_num [S]) (by decide) (by decide) hex
    ![0, 0] (by simp [binarySum_def]) (by simp [binarySum_def])
  have hτ₁ : S.τ₁ = 2 / 3 := by simp [S]
  have hτ₂ : S.τ₂ = 1 / 3 := by simp [S]
  have hlhs_eq :
      ((((bernoulliProdPMF 2 S.hτ₁_pos S.hτ₂_pos one_pos).filter
        {z | binarySum z = 1} hex).map Fin.init) ![0, 0]).toReal = 1 / 7 := by
    have hfilt := pq_bernoulli_filter_map_eq_fermiDirac S.hτ₁_pos S.hτ₂_pos one_pos
      (by decide : 1 ≤ 2 + 1) hex
    change ((((bernoulliProdPMF 2 S.hτ₁_pos S.hτ₂_pos one_pos).filter
      {z | binarySum z = 1} hex).map Fin.init) ![0, 0]).toReal = 1 / 7
    rw [hfilt, toReal_pqFermiDiracPMF_apply, pqFermiDiracWeight_def, hτ₁, hτ₂]
    have hbin : binarySum (![0, 0] : Fin 2 → Fin 2) = 0 := by simp [binarySum_def]
    have hwt : weightedDescSum (fun j : Fin 2 ↦ ((![0, 0] : Fin 2 → Fin 2) j : ℕ)) = 0 := by
      simp [weightedDescSum_def]
    rw [hbin, hwt, pqBinom_eval_3_1]
    norm_num
  have hbin : rpqBinom S.toRpqSystem 3 1 = 7 / 9 := by
    rw [rpqBinom_jsRpqSystem, pqBinom_eval_3_1]
    norm_num
  rw [hlhs_eq, hτ₁, hτ₂, hbin] at h1
  simp only [weightedDescSum_def] at h1
  norm_num [Fin.sum_univ_two, zpow_neg] at h1

/-- **Formal disproof of Theorem 3.3(i) Eq. (19)** (`main.tex:474-478`,
`arXiv:2305.18194v1`): on `jsRpqSystem (2/3) (1/3)` ($0 < q < p < 1$) with $k = 2, r = 1,
n = 1$, the compiled marginal formula fails to sum to $1$ ($5/7 \ne 1$) and disagrees at
$x = (0)$ with the exact $(X_1)$ marginal of `pqFermiDiracPMF` at both $(p, q)$ ($6/7 \ne 4/7$)
and $(p^{-1}, q^{-1})$ ($3/7 \ne 4/7$). -/
theorem refute_thm_3_3_i :
    ¬ (∀ (S : RpqCoupledSystem) (k r n : ℕ), 1 ≤ r → ∀ (hrk : r < k), 1 ≤ n →
      ∀ (hnk : n ≤ k + 1), S.p < 1 →
      let Φ₁ : (Fin r → Fin 2) → ℝ := fun x ↦
        S.τ₁ ^ (-∑ j : Fin r,
            ((k : ℤ) - (j.1 + 1) - n + binarySum x + 1) * (x j : ℕ) +
            ((binarySum x).choose 2 : ℤ) + (k : ℤ) * n) *
          S.τ₂ ^ (∑ j : Fin r,
            ((k : ℤ) - (j.1 + 1) - n + binarySum x + 1) * (x j : ℕ) -
            ((binarySum x).choose 2 : ℤ))
      let rhs : (Fin r → Fin 2) → ℝ := fun x ↦
        Φ₁ x * rpqBinom S.toRpqSystem (k - r + 1) (n - binarySum x) /
          rpqBinom S.toRpqSystem (k + 1) n
      (∑ x : Fin r → Fin 2 with binarySum x ≤ n, rhs x = 1) ∨
      (∀ x : Fin r → Fin 2, binarySum x ≤ n →
        (((pqFermiDiracPMF S.hp_pos S.hq_pos.le hnk).map
          (fun z j ↦ z (Fin.castLE hrk.le j))) x).toReal = rhs x) ∨
      (∀ x : Fin r → Fin 2, binarySum x ≤ n →
        (((pqFermiDiracPMF (inv_pos.mpr S.hp_pos) (inv_pos.mpr S.hq_pos).le hnk).map
          (fun z j ↦ z (Fin.castLE hrk.le j))) x).toReal = rhs x)) := by
  intro h
  have h1 := h jsWitness 2 1 1 (by decide) (by decide) (by decide) (by decide) jsWitness_p_lt_one
  have hp0 : ∀ (z : Fin 2 → Fin 2) (h12 : 1 ≤ 2),
      ((![0] : Fin 1 → Fin 2) = fun j ↦ z (Fin.castLE h12 j)) ↔ z 0 = 0 := fun z _ ↦
    ⟨fun hz ↦ (congrFun hz 0).symm, fun hz ↦ by funext j; fin_cases j; simpa using hz.symm⟩
  rcases h1 with hsum | hdir | hdual
  · dsimp only at hsum
    rw [jsWitness_τ₁, jsWitness_τ₂, Finset.sum_filter, sum_finOne_fun, Fin.sum_univ_two] at hsum
    simp only [jsWitness_rpqBinom, binarySum_def, Fin.sum_univ_one] at hsum
    norm_num [pqBinom_eval_2_1, pqBinom_eval_3_1, pqInt_eval_js, zpow_neg] at hsum
  · have h0 := hdir ![0] (by simp [binarySum_def])
    dsimp only at h0
    rw [jsWitness_τ₁, jsWitness_τ₂, jsWitness_rpqBinom, jsWitness_rpqBinom, PMF.map_apply,
      tsum_eq_sum (s := Finset.univ) (fun _ hmem ↦ absurd (Finset.mem_univ _) hmem),
      ENNReal.toReal_sum (fun _ _ ↦ by split_ifs <;> simp [PMF.apply_ne_top])] at h0
    simp_rw [apply_ite ENNReal.toReal, ENNReal.toReal_zero] at h0
    rw [sum_finTwo_two] at h0
    simp only [hp0, toReal_pqFermiDiracPMF_apply, pqFermiDiracWeight_def, jsWitness_p,
      jsWitness_q, binarySum_def, weightedDescSum_def, Fin.sum_univ_one] at h0
    norm_num [Fin.sum_univ_two, pqBinom_eval_2_1, pqBinom_eval_3_1, pqInt_eval_js] at h0
  · have h0 := hdual ![0] (by simp [binarySum_def])
    dsimp only at h0
    rw [jsWitness_τ₁, jsWitness_τ₂, jsWitness_rpqBinom, jsWitness_rpqBinom, PMF.map_apply,
      tsum_eq_sum (s := Finset.univ) (fun _ hmem ↦ absurd (Finset.mem_univ _) hmem),
      ENNReal.toReal_sum (fun _ _ ↦ by split_ifs <;> simp [PMF.apply_ne_top])] at h0
    simp_rw [apply_ite ENNReal.toReal, ENNReal.toReal_zero] at h0
    rw [sum_finTwo_two] at h0
    simp only [hp0, toReal_pqFermiDiracPMF_apply, pqFermiDiracWeight_def, jsWitness_p,
      jsWitness_q, binarySum_def, weightedDescSum_def, Fin.sum_univ_one] at h0
    norm_num [Fin.sum_univ_two, pqBinom_eval_2_1, pqBinom_eval_3_1, pqInt_eval_js,
      pqInt_eval_js_inv, pqInt_eval_js_inv_norm] at h0

/-- **Formal disproof of Theorem 3.3(ii)** (`main.tex:479-484`,
`arXiv:2305.18194v1`): on `jsRpqSystem (2/3) (1/3)` ($0 < q < p < 1$) with $k = 3, r = 1,
m = 2, n = 1$, conditioned on $X_1 = 0$, the compiled conditional formula sums to $4/9 \ne 1$ and
at $x_2 = 0$ disagrees with the exact conditional probability under `pqFermiDiracPMF` at both
$(p, q)$ ($6/7 \ne 8/21$) and $(p^{-1}, q^{-1})$ ($3/7 \ne 8/21$). -/
theorem refute_thm_3_3_ii :
    ¬ (∀ (S : RpqCoupledSystem) (k r m n : ℕ) (hr : 1 ≤ r) (hrm : r < m) (hmk : m ≤ k)
      (hn : 1 ≤ n) (hnk : n ≤ k + 1), S.p < 1 →
      ∀ (xPrefix : Fin r → Fin 2),
        binarySum xPrefix ≤ n → n - 1 ≤ binarySum xPrefix + (k - r) →
        let prefProj : (Fin k → Fin 2) → (Fin r → Fin 2) :=
          fun z j ↦ z (Fin.castLE (hrm.le.trans hmk) j)
        let midProj : (Fin k → Fin 2) → (Fin (m - r) → Fin 2) :=
          fun z j ↦ z ⟨r + j.1, by omega⟩
        let Φ₂ : (Fin (m - r) → Fin 2) → ℝ := fun xMid ↦
          let yr : ℕ := binarySum xPrefix
          let ym : ℕ := yr + binarySum xMid
          S.τ₁ ^ (-∑ j : Fin (m - r),
              ((k : ℤ) - (r + j.1 + 1) - n + yr + 1) * (xMid j : ℕ) +
              ((binarySum xMid).choose 2 : ℤ) + (k : ℤ) * n) *
            S.τ₂ ^ (∑ j : Fin (m - r),
              ((k : ℤ) - (r + j.1 + 1) - n + ym + 1) * (xMid j : ℕ) -
              ((binarySum xMid).choose 2 : ℤ))
        let rhs : (Fin (m - r) → Fin 2) → ℝ := fun xMid ↦
          Φ₂ xMid * rpqBinom S.toRpqSystem (k - m + 1)
              (n - (binarySum xPrefix + binarySum xMid)) /
            rpqBinom S.toRpqSystem (k - r + 1) (n - binarySum xPrefix)
        (∑ xMid : Fin (m - r) → Fin 2 with binarySum xMid ≤ n - binarySum xPrefix,
          rhs xMid = 1) ∨
        (∀ xMid : Fin (m - r) → Fin 2, binarySum xMid ≤ n - binarySum xPrefix →
          let μ := pqFermiDiracPMF S.hp_pos S.hq_pos.le hnk
          (∑ z : Fin k → Fin 2 with prefProj z = xPrefix ∧ midProj z = xMid, (μ z).toReal) /
            (∑ z : Fin k → Fin 2 with prefProj z = xPrefix, (μ z).toReal) = rhs xMid) ∨
        (∀ xMid : Fin (m - r) → Fin 2, binarySum xMid ≤ n - binarySum xPrefix →
          let μ := pqFermiDiracPMF (inv_pos.mpr S.hp_pos) (inv_pos.mpr S.hq_pos).le hnk
          (∑ z : Fin k → Fin 2 with prefProj z = xPrefix ∧ midProj z = xMid, (μ z).toReal) /
            (∑ z : Fin k → Fin 2 with prefProj z = xPrefix, (μ z).toReal) = rhs xMid)) := by
  intro h
  have h1 := h jsWitness 3 1 2 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    jsWitness_p_lt_one ![0] (by simp [binarySum_def]) (by simp [binarySum_def])
  have h_p00 : ∀ z : Fin 3 → Fin 2,
      (fun j : Fin 1 ↦ z (Fin.castLE (by omega) j)) = ![0] ↔ z 0 = 0 := fun z ↦
    ⟨fun hz ↦ congrFun hz 0, fun hz ↦ by funext j; fin_cases j; exact hz⟩
  have h_m00 : ∀ z : Fin 3 → Fin 2,
      (fun j : Fin (2 - 1) ↦ z ⟨1 + j.1, by omega⟩) = ![0] ↔ z 1 = 0 := fun z ↦
    ⟨fun hz ↦ congrFun hz 0, fun hz ↦ by funext j; fin_cases j; exact hz⟩
  rcases h1 with hsum | hdir | hdual
  · dsimp only at hsum
    rw [jsWitness_τ₁, jsWitness_τ₂, Finset.sum_filter, sum_finOne_fun, Fin.sum_univ_two] at hsum
    simp only [jsWitness_rpqBinom, binarySum_def, Fin.sum_univ_one] at hsum
    norm_num [pqBinom_eval_2_1, pqBinom_eval_3_1, pqInt_eval_js, zpow_neg] at hsum
  · have h0 := hdir ![0] (by simp [binarySum_def])
    dsimp only at h0
    rw [jsWitness_τ₁, jsWitness_τ₂, jsWitness_rpqBinom, jsWitness_rpqBinom] at h0
    simp only [Finset.sum_filter, h_p00, h_m00, sum_finThree_two, toReal_pqFermiDiracPMF_apply,
      pqFermiDiracWeight_def, jsWitness_p, jsWitness_q, binarySum_def, weightedDescSum_def,
      Fin.sum_univ_one] at h0
    norm_num [Fin.sum_univ_three, pqBinom_eval_2_1, pqBinom_eval_3_1, pqBinom_eval_4_1,
      pqInt_eval_js] at h0
  · have h0 := hdual ![0] (by simp [binarySum_def])
    dsimp only at h0
    rw [jsWitness_τ₁, jsWitness_τ₂, jsWitness_rpqBinom, jsWitness_rpqBinom] at h0
    simp only [Finset.sum_filter, h_p00, h_m00, sum_finThree_two, toReal_pqFermiDiracPMF_apply,
      pqFermiDiracWeight_def, jsWitness_p, jsWitness_q, binarySum_def, weightedDescSum_def,
      Fin.sum_univ_one] at h0
    norm_num [Fin.sum_univ_three, pqBinom_eval_2_1, pqBinom_eval_3_1, pqBinom_eval_4_1,
      pqInt_eval_js, pqInt_eval_js_inv, pqInt_eval_js_inv_norm] at h0

/-- **Formal disproof of Theorem 3.4(i)** (`main.tex:533-536`,
`arXiv:2305.18194v1`): on `jsRpqSystem (2/3) (1/3)` ($0 < q < p < 1$) with $r = 2, k = 2,
n = 1$, and $m = (1, 1)$, the compiled mass function sums to $75/28 \ne 1$ and disagrees at
$y = (0, 0)$ with the block-sum pushforward of `pqFermiDiracPMF` at both $(p, q)$
($4/7 \ne 27/14$) and $(p^{-1}, q^{-1})$ ($1/7 \ne 27/14$). -/
theorem refute_thm_3_4_i :
    ¬ (∀ (S : RpqCoupledSystem) (r k n : ℕ) (hnk : n ≤ k + 1) (m : Fin r → ℕ),
      S.p < 1 → 1 ≤ r → 1 ≤ n → (∀ j : Fin r, 1 ≤ m j) → (∑ j : Fin r, m j) = k →
      let blockStart : Fin r → ℕ := fun j ↦ ∑ i : Fin r, if i < j then m i else 0
      let blockSum : (Fin k → Fin 2) → Fin r → ℕ := fun x j ↦
        ∑ i : Fin k, if blockStart j ≤ i.1 ∧ i.1 < blockStart j + m j then (x i : ℕ) else 0
      let rhs : (Fin r → Fin (n + 1)) → ℝ := fun y ↦
        S.τ₁ ^ (∑ j : Fin r,
            ((n : ℤ) - prefixSum (fun i ↦ (y i : ℕ)) j - prefixSum m j) *
              ((m j : ℤ) - (y j : ℕ))) *
          S.τ₂ ^ (∑ j : Fin r,
            ((k : ℤ) - prefixSum m j - n + prefixSum (fun i ↦ (y i : ℕ)) j + 1) *
              (y j : ℕ)) *
          (∏ j : Fin r, rpqBinom S.toRpqSystem (m j) (y j : ℕ)) /
          rpqBinom S.toRpqSystem (k + 1) n
      (∑ y : Fin r → Fin (n + 1) with
          (∀ j : Fin r, (y j : ℕ) ≤ m j) ∧ (∑ j : Fin r, (y j : ℕ)) ≤ n, rhs y = 1) ∨
      (∀ y : Fin r → Fin (n + 1),
        (∀ j : Fin r, (y j : ℕ) ≤ m j) → (∑ j : Fin r, (y j : ℕ)) ≤ n →
        let μ := pqFermiDiracPMF S.hp_pos S.hq_pos.le hnk
        (∑ x : Fin k → Fin 2 with ∀ j : Fin r, blockSum x j = (y j : ℕ), (μ x).toReal) = rhs y) ∨
      (∀ y : Fin r → Fin (n + 1),
        (∀ j : Fin r, (y j : ℕ) ≤ m j) → (∑ j : Fin r, (y j : ℕ)) ≤ n →
        let μ := pqFermiDiracPMF (inv_pos.mpr S.hp_pos) (inv_pos.mpr S.hq_pos).le hnk
        (∑ x : Fin k → Fin 2 with ∀ j : Fin r, blockSum x j = (y j : ℕ),
          (μ x).toReal) = rhs y)) := by
  intro h
  let m : Fin 2 → ℕ := ![1, 1]
  have h1 := h jsWitness 2 2 1 (by decide) m jsWitness_p_lt_one (by decide) (by decide)
    (fun j ↦ by fin_cases j <;> decide) (by decide)
  rcases h1 with hsum | hdir | hdual
  · dsimp only at hsum
    rw [jsWitness_τ₁, jsWitness_τ₂, Finset.sum_filter, sum_finTwo_two] at hsum
    simp only [jsWitness_rpqBinom, prefixSum_def] at hsum
    norm_num [m, Fin.sum_univ_two, Fin.prod_univ_two, pqBinom_eval_3_1, pqInt_eval_js,
      zpow_neg] at hsum
  · have h0 := hdir ![0, 0] (fun j ↦ by fin_cases j <;> decide) (by decide)
    dsimp only at h0
    rw [jsWitness_τ₁, jsWitness_τ₂] at h0
    simp only [Finset.sum_filter] at h0
    simp_rw [sum_finTwo_two] at h0
    simp only [jsWitness_rpqBinom, toReal_pqFermiDiracPMF_apply, pqFermiDiracWeight_def,
      jsWitness_p, jsWitness_q, Fin.forall_fin_two, prefixSum_def, Fin.sum_univ_two,
      Fin.prod_univ_two, binarySum_def, weightedDescSum_def] at h0
    norm_num [m, pqBinom_eval_3_1, pqInt_eval_js, zpow_neg] at h0
  · have h0 := hdual ![0, 0] (fun j ↦ by fin_cases j <;> decide) (by decide)
    dsimp only at h0
    rw [jsWitness_τ₁, jsWitness_τ₂] at h0
    simp only [Finset.sum_filter] at h0
    simp_rw [sum_finTwo_two] at h0
    simp only [jsWitness_rpqBinom, toReal_pqFermiDiracPMF_apply, pqFermiDiracWeight_def,
      jsWitness_p, jsWitness_q, Fin.forall_fin_two, prefixSum_def, Fin.sum_univ_two,
      Fin.prod_univ_two, binarySum_def, weightedDescSum_def] at h0
    norm_num [m, pqBinom_eval_3_1, pqInt_eval_js, pqInt_eval_js_inv, pqInt_eval_js_inv_norm,
      zpow_neg] at h0

/-- **Formal disproof of Theorem 3.4(ii) Eq. (29)** (`main.tex:538-541`,
`arXiv:2305.18194v1`): on `jsRpqSystem (2/3) (1/3)` ($0 < q < p < 1$) with $r = 2, \nu = 1,
k = 2, n = 1, m = (1, 1)$ (even after replacing the index typo $\prod_{j=1}^r$ by
$\prod_{j=1}^\nu$), the compiled formula sums to $10/7 \ne 1$ and evaluates at $y = (0)$ to
$9/7 > 1$, disagreeing with both $(p, q)$ ($6/7$) and $(p^{-1}, q^{-1})$ ($3/7$). -/
theorem refute_thm_3_4_ii :
    ¬ (∀ (S : RpqCoupledSystem) (r ν k n : ℕ), 1 ≤ ν → ∀ (hνr : ν < r) (hnk : n ≤ k + 1)
      (m : Fin r → ℕ), S.p < 1 → 1 ≤ n → (∀ j : Fin r, 1 ≤ m j) → (∑ j : Fin r, m j) = k →
      let blockStart : Fin r → ℕ := fun j ↦ ∑ i : Fin r, if i < j then m i else 0
      let blockSum : (Fin k → Fin 2) → Fin r → ℕ := fun x j ↦
        ∑ i : Fin k, if blockStart j ≤ i.1 ∧ i.1 < blockStart j + m j then (x i : ℕ) else 0
      let rhs : (Fin ν → Fin (n + 1)) → ℝ := fun y ↦
        (S.τ₁ ^ (∑ j : Fin ν,
            ((n : ℤ) - prefixSum (fun i ↦ (y i : ℕ)) j -
                prefixSum m (Fin.castLE hνr.le j)) *
              ((m (Fin.castLE hνr.le j) : ℤ) - (y j : ℕ))) /
          S.τ₂ ^ (∑ j : Fin ν,
            ((prefixSum m (Fin.castLE hνr.le j) : ℤ) - n +
                prefixSum (fun i ↦ (y i : ℕ)) j - k - 1) * (y j : ℕ))) *
          (∏ j : Fin ν, rpqBinom S.toRpqSystem (m (Fin.castLE hνr.le j)) (y j : ℕ)) *
          rpqBinom S.toRpqSystem (k - (∑ j : Fin ν, m (Fin.castLE hνr.le j)) + 1)
            (n - (∑ j : Fin ν, (y j : ℕ))) / rpqBinom S.toRpqSystem (k + 1) n
      (∑ y : Fin ν → Fin (n + 1) with
          (∀ j : Fin ν, (y j : ℕ) ≤ m (Fin.castLE hνr.le j)) ∧
          (∑ j : Fin ν, (y j : ℕ)) ≤ n, rhs y = 1) ∨
      (∀ y : Fin ν → Fin (n + 1),
        (∀ j : Fin ν, (y j : ℕ) ≤ m (Fin.castLE hνr.le j)) →
        (∑ j : Fin ν, (y j : ℕ)) ≤ n →
        let μ := pqFermiDiracPMF S.hp_pos S.hq_pos.le hnk
        (∑ x : Fin k → Fin 2 with ∀ j : Fin ν, blockSum x (Fin.castLE hνr.le j) = (y j : ℕ),
          (μ x).toReal) = rhs y) ∨
      (∀ y : Fin ν → Fin (n + 1),
        (∀ j : Fin ν, (y j : ℕ) ≤ m (Fin.castLE hνr.le j)) →
        (∑ j : Fin ν, (y j : ℕ)) ≤ n →
        let μ := pqFermiDiracPMF (inv_pos.mpr S.hp_pos) (inv_pos.mpr S.hq_pos).le hnk
        (∑ x : Fin k → Fin 2 with ∀ j : Fin ν, blockSum x (Fin.castLE hνr.le j) = (y j : ℕ),
          (μ x).toReal) = rhs y)) := by
  intro h
  let m : Fin 2 → ℕ := ![1, 1]
  have h1 := h jsWitness 2 1 2 1 (by decide) (by decide) (by decide) m jsWitness_p_lt_one
    (by decide) (fun j ↦ by fin_cases j <;> decide) (by decide)
  rcases h1 with hsum | hdir | hdual
  · dsimp only at hsum
    rw [jsWitness_τ₁, jsWitness_τ₂, Finset.sum_filter, sum_finOne_fun, Fin.sum_univ_two] at hsum
    simp only [jsWitness_rpqBinom, prefixSum_def, Fin.sum_univ_one, Fin.prod_univ_one] at hsum
    norm_num [m, Fin.sum_univ_two, pqBinom_eval_2_1, pqBinom_eval_3_1, pqInt_eval_js,
      zpow_neg] at hsum
  · have h0 := hdir ![0] (fun j ↦ by fin_cases j; decide) (by decide)
    dsimp only at h0
    rw [jsWitness_τ₁, jsWitness_τ₂] at h0
    simp only [Finset.sum_filter] at h0
    simp_rw [sum_finTwo_two] at h0
    simp only [jsWitness_rpqBinom, toReal_pqFermiDiracPMF_apply, pqFermiDiracWeight_def,
      jsWitness_p, jsWitness_q, Fin.forall_fin_one, prefixSum_def, Fin.sum_univ_one,
      Fin.prod_univ_one, binarySum_def, weightedDescSum_def] at h0
    norm_num [m, Fin.sum_univ_two, pqBinom_eval_2_1, pqBinom_eval_3_1, pqInt_eval_js] at h0
  · have h0 := hdual ![0] (fun j ↦ by fin_cases j; decide) (by decide)
    dsimp only at h0
    rw [jsWitness_τ₁, jsWitness_τ₂] at h0
    simp only [Finset.sum_filter] at h0
    simp_rw [sum_finTwo_two] at h0
    simp only [jsWitness_rpqBinom, toReal_pqFermiDiracPMF_apply, pqFermiDiracWeight_def,
      jsWitness_p, jsWitness_q, Fin.forall_fin_one, prefixSum_def, Fin.sum_univ_one,
      Fin.prod_univ_one, binarySum_def, weightedDescSum_def] at h0
    norm_num [m, Fin.sum_univ_two, pqBinom_eval_2_1, pqBinom_eval_3_1, pqInt_eval_js,
      pqInt_eval_js_inv, pqInt_eval_js_inv_norm] at h0

/-- **Formal disproof of Theorem 3.4(iii)** (`main.tex:542-548`,
`arXiv:2305.18194v1`): on `jsRpqSystem (2/3) (1/3)` ($0 < q < p < 1$) with $r = 3, \nu = 1,
l = 2$ (the paper's block index $k$), $K = 3, n = 1, m = (1, 1, 1)$, conditioned on $Y_1 = 0$,
the compiled conditional formula sums to $45/14 \ne 1$ and evaluates at $Y_2 = 0$ to
$27/14 > 1$, disagreeing with both $(p, q)$ ($6/7$) and $(p^{-1}, q^{-1})$ ($3/7$). -/
theorem refute_thm_3_4_iii :
    ¬ (∀ (S : RpqCoupledSystem) (r ν l k n : ℕ) (hν : 1 ≤ ν) (hνl : ν < l) (hlr : l ≤ r)
      (hnk : n ≤ k + 1) (m : Fin r → ℕ),
      S.p < 1 → 1 ≤ n → (∀ j : Fin r, 1 ≤ m j) → (∑ j : Fin r, m j) = k →
      ∀ (yPref : Fin ν → ℕ),
        (∀ j : Fin ν, yPref j ≤ m (Fin.castLE (hνl.le.trans hlr) j)) →
        (∑ j : Fin ν, yPref j) ≤ n →
        n - 1 ≤ (∑ j : Fin ν, yPref j) +
          (k - ∑ j : Fin ν, m (Fin.castLE (hνl.le.trans hlr) j)) →
        let blockStart : Fin r → ℕ := fun j ↦ ∑ i : Fin r, if i < j then m i else 0
        let blockSum : (Fin k → Fin 2) → Fin r → ℕ := fun x j ↦
          ∑ i : Fin k, if blockStart j ≤ i.1 ∧ i.1 < blockStart j + m j then (x i : ℕ) else 0
        let sOf : ℕ → ℕ := fun t ↦ ∑ i : Fin r, if i.1 ≤ t then m i else 0
        let zOf : (Fin (l - ν) → Fin (n + 1)) → ℕ → ℕ := fun yTail t ↦
          (∑ i : Fin ν, if i.1 ≤ t then yPref i else 0) +
            ∑ i : Fin (l - ν), if ν + i.1 ≤ t then (yTail i : ℕ) else 0
        let rhs : (Fin (l - ν) → Fin (n + 1)) → ℝ := fun yTail ↦
          (S.τ₁ ^ (∑ j : Fin (l - ν),
              ((n : ℤ) - zOf yTail (ν + j.1) - sOf (ν + j.1)) *
                ((m ⟨ν + j.1, by omega⟩ : ℤ) - (yTail j : ℕ))) *
            S.τ₂ ^ (∑ j : Fin ν,
              ((k : ℤ) - sOf j.1 + n - zOf yTail j.1 + 1) * yPref j)) *
            (∏ j : Fin (l - ν), rpqBinom S.toRpqSystem (m ⟨ν + j.1, by omega⟩) (yTail j : ℕ)) *
            rpqBinom S.toRpqSystem (k - sOf (l - 1) + 1) (n - zOf yTail (l - 1)) /
            rpqBinom S.toRpqSystem (k - sOf (ν - 1) + 1) (n - zOf yTail (ν - 1))
        (∑ yTail : Fin (l - ν) → Fin (n + 1) with
            (∀ j : Fin (l - ν), (yTail j : ℕ) ≤ m ⟨ν + j.1, by omega⟩) ∧
            (∑ j : Fin (l - ν), (yTail j : ℕ)) ≤ n - (∑ j : Fin ν, yPref j),
          rhs yTail = 1) ∨
        (∀ yTail : Fin (l - ν) → Fin (n + 1),
          (∀ j : Fin (l - ν), (yTail j : ℕ) ≤ m ⟨ν + j.1, by omega⟩) →
          (∑ j : Fin (l - ν), (yTail j : ℕ)) ≤ n - (∑ j : Fin ν, yPref j) →
          let μ := pqFermiDiracPMF S.hp_pos S.hq_pos.le hnk
          (∑ x : Fin k → Fin 2 with
              (∀ j : Fin ν, blockSum x (Fin.castLE (hνl.le.trans hlr) j) = yPref j) ∧
              (∀ j : Fin (l - ν), blockSum x ⟨ν + j.1, by omega⟩ = (yTail j : ℕ)),
            (μ x).toReal) /
            (∑ x : Fin k → Fin 2 with
              ∀ j : Fin ν, blockSum x (Fin.castLE (hνl.le.trans hlr) j) = yPref j,
              (μ x).toReal) = rhs yTail) ∨
        (∀ yTail : Fin (l - ν) → Fin (n + 1),
          (∀ j : Fin (l - ν), (yTail j : ℕ) ≤ m ⟨ν + j.1, by omega⟩) →
          (∑ j : Fin (l - ν), (yTail j : ℕ)) ≤ n - (∑ j : Fin ν, yPref j) →
          let μ := pqFermiDiracPMF (inv_pos.mpr S.hp_pos) (inv_pos.mpr S.hq_pos).le hnk
          (∑ x : Fin k → Fin 2 with
              (∀ j : Fin ν, blockSum x (Fin.castLE (hνl.le.trans hlr) j) = yPref j) ∧
              (∀ j : Fin (l - ν), blockSum x ⟨ν + j.1, by omega⟩ = (yTail j : ℕ)),
            (μ x).toReal) /
            (∑ x : Fin k → Fin 2 with
              ∀ j : Fin ν, blockSum x (Fin.castLE (hνl.le.trans hlr) j) = yPref j,
              (μ x).toReal) = rhs yTail)) := by
  intro h
  let m : Fin 3 → ℕ := ![1, 1, 1]
  have h1 := h jsWitness 3 1 2 3 1 (by decide) (by decide) (by decide) (by decide) m
    jsWitness_p_lt_one (by decide) (fun j ↦ by fin_cases j <;> decide) (by decide) ![0]
    (fun j ↦ by fin_cases j; decide) (by decide) (by decide)
  have hs0 : (∑ i : Fin 3, if i.1 ≤ 0 then m i else 0) = 1 := by decide
  have hs1 : (∑ i : Fin 3, if i.1 ≤ 1 then m i else 0) = 2 := by decide
  have hz0 : (∑ i : Fin 1, if i.1 ≤ 0 then (![0] : Fin 1 → ℕ) i else 0) = 0 := rfl
  have hz1 : (∑ i : Fin 1, if i.1 ≤ 1 then (![0] : Fin 1 → ℕ) i else 0) = 0 := rfl
  rcases h1 with hsum | hdir | hdual
  · dsimp only at hsum
    rw [jsWitness_τ₁, jsWitness_τ₂, Finset.sum_filter, sum_finOne_fun, Fin.sum_univ_two] at hsum
    simp only [jsWitness_rpqBinom, Fin.sum_univ_one, Nat.sub_self,
      show (2 : ℕ) - 1 = 1 from rfl, hs0, hs1, hz0, hz1] at hsum
    norm_num [m, Fin.sum_univ_three, pqBinom_eval_2_1, pqBinom_eval_3_1, pqInt_eval_js,
      zpow_neg] at hsum
  · have h0 := hdir ![0] (fun j ↦ by fin_cases j; decide) (by decide)
    dsimp only at h0
    rw [jsWitness_τ₁, jsWitness_τ₂] at h0
    simp only [Finset.sum_filter] at h0
    simp_rw [sum_finThree_two] at h0
    simp only [jsWitness_rpqBinom, toReal_pqFermiDiracPMF_apply, pqFermiDiracWeight_def,
      jsWitness_p, jsWitness_q, Fin.forall_fin_one, Fin.sum_univ_one, Nat.sub_self,
      show (2 : ℕ) - 1 = 1 from rfl, hs0, hs1, hz0, hz1, binarySum_def,
      weightedDescSum_def] at h0
    norm_num [m, Fin.sum_univ_three, pqBinom_eval_2_1, pqBinom_eval_3_1, pqBinom_eval_4_1,
      pqInt_eval_js, zpow_neg] at h0
  · have h0 := hdual ![0] (fun j ↦ by fin_cases j; decide) (by decide)
    dsimp only at h0
    rw [jsWitness_τ₁, jsWitness_τ₂] at h0
    simp only [Finset.sum_filter] at h0
    simp_rw [sum_finThree_two] at h0
    simp only [jsWitness_rpqBinom, toReal_pqFermiDiracPMF_apply, pqFermiDiracWeight_def,
      jsWitness_p, jsWitness_q, Fin.forall_fin_one, Fin.sum_univ_one, Nat.sub_self,
      show (2 : ℕ) - 1 = 1 from rfl, hs0, hs1, hz0, hz1, binarySum_def,
      weightedDescSum_def] at h0
    norm_num [m, Fin.sum_univ_three, pqBinom_eval_2_1, pqBinom_eval_3_1, pqBinom_eval_4_1,
      pqInt_eval_js, pqInt_eval_js_inv, pqInt_eval_js_inv_norm, zpow_neg] at h0

/-- **Formal disproof of Theorem 3.5 mean Eq. (38)** (`main.tex:628-631`,
`arXiv:2305.18194v1`): on `jsRpqSystem (2/3) (1/3)` ($0 < q < p < 1$) at $k = 3, n = 2$,
for $i_1 = 1$, the true expectation $\mathbb{E}([X_1]^{i_1})$ disagrees with the compiled
formula ($256/32805$) under both `pqFermiDiracPMF` at $(p, q)$ ($1/5$ for `QCalculus.pqInt`,
$-9/10$ for `rpqFixedDualNumber`) and at $(p^{-1}, q^{-1})$ ($4/5$ for `QCalculus.pqInt`, $-18/5$
for `rpqFixedDualNumber`). -/
theorem refute_thm_3_5_mean :
    ¬ (∀ (S : RpqCoupledSystem) (k n i₁ : ℕ) (hnk : n ≤ k + 1),
      S.p < 1 → (_hk : 3 ≤ k) → 2 ≤ n → n ≤ k → 1 ≤ i₁ →
      rpqFixedDualNumber S.toRpqSystem (k + 1) ≠ 0 →
      let μ₁ := pqFermiDiracPMF S.hp_pos S.hq_pos.le hnk
      let μ₂ := pqFermiDiracPMF (inv_pos.mpr S.hp_pos) (inv_pos.mpr S.hq_pos).le hnk
      let rhs₁ :=
        S.τ₁ ^ (k * n) * QCalculus.pqInt S.p⁻¹ S.q⁻¹ n / QCalculus.pqInt S.p⁻¹ S.q⁻¹ (k + 1)
      let rhs₂ :=
        S.τ₁ ^ (k * n) * rpqFixedDualNumber S.toRpqSystem n /
          rpqFixedDualNumber S.toRpqSystem (k + 1)
      (∑ x : Fin k → Fin 2,
          (μ₁ x).toReal * QCalculus.pqInt S.p⁻¹ S.q⁻¹ (x ⟨0, by omega⟩ : ℕ) ^ i₁ = rhs₁) ∨
      (∑ x : Fin k → Fin 2,
          (μ₁ x).toReal * rpqFixedDualNumber S.toRpqSystem (x ⟨0, by omega⟩ : ℕ) ^ i₁ = rhs₂) ∨
      (∑ x : Fin k → Fin 2,
          (μ₂ x).toReal * QCalculus.pqInt S.p⁻¹ S.q⁻¹ (x ⟨0, by omega⟩ : ℕ) ^ i₁ = rhs₁) ∨
      (∑ x : Fin k → Fin 2,
          (μ₂ x).toReal *
            rpqFixedDualNumber S.toRpqSystem (x ⟨0, by omega⟩ : ℕ) ^ i₁ = rhs₂)) := by
  intro h
  have h1 := h jsWitness 3 2 1 (by decide) jsWitness_p_lt_one (by decide) (by decide) (by decide)
    (by decide) jsWitness_rpqFixedDualNumber_4_ne
  rcases h1 with h1a | h1b | h2a | h2b
  · simp only [jsWitness_p, jsWitness_q, jsWitness_τ₁, sum_finThree_two,
      toReal_pqFermiDiracPMF_apply, pqFermiDiracWeight_def, binarySum_def, weightedDescSum_def,
      pow_one, pqInt_eval_js_inv] at h1a
    norm_num [Fin.sum_univ_three, pqBinom_eval_4_2] at h1a
  · simp only [jsWitness_rpqFixedDualNumber, jsWitness_p, jsWitness_q, jsWitness_τ₁,
      sum_finThree_two, toReal_pqFermiDiracPMF_apply, pqFermiDiracWeight_def, binarySum_def,
      weightedDescSum_def, pow_one] at h1b
    norm_num [Fin.sum_univ_three, pqBinom_eval_4_2] at h1b
  · simp only [jsWitness_p, jsWitness_q, jsWitness_τ₁, sum_finThree_two,
      toReal_pqFermiDiracPMF_apply, pqFermiDiracWeight_def, binarySum_def, weightedDescSum_def,
      pow_one, pqInt_eval_js_inv] at h2a
    norm_num [Fin.sum_univ_three, pqBinom_eval_4_2] at h2a
  · simp only [jsWitness_rpqFixedDualNumber, jsWitness_p, jsWitness_q, jsWitness_τ₁,
      sum_finThree_two, toReal_pqFermiDiracPMF_apply, pqFermiDiracWeight_def, binarySum_def,
      weightedDescSum_def, pow_one] at h2b
    norm_num [Fin.sum_univ_three, pqBinom_eval_4_2] at h2b

/-- **Formal disproof of Theorem 3.5 variance Eq. (39)** (`main.tex:633-638`,
`arXiv:2305.18194v1`): on `jsRpqSystem (2/3) (1/3)` at $k = 3, n = 2$, the true variance
$\mathrm{Var}([X_1])$ disagrees with $(256/32805)(1 - 256/32805)$ under both `pqFermiDiracPMF`
at $(p, q)$ ($4/25$ for `QCalculus.pqInt`, $81/25$ for `rpqFixedDualNumber`) and at
$(p^{-1}, q^{-1})$ ($4/25$ for `QCalculus.pqInt`, $81/25$ for `rpqFixedDualNumber`). -/
theorem refute_thm_3_5_var :
    ¬ (∀ (S : RpqCoupledSystem) (k n : ℕ) (hnk : n ≤ k + 1),
      S.p < 1 → (_hk : 3 ≤ k) → 2 ≤ n → n ≤ k → rpqFixedDualNumber S.toRpqSystem (k + 1) ≠ 0 →
      let μ₁ := pqFermiDiracPMF S.hp_pos S.hq_pos.le hnk
      let μ₂ := pqFermiDiracPMF (inv_pos.mpr S.hp_pos) (inv_pos.mpr S.hq_pos).le hnk
      let f₁ : (Fin k → Fin 2) → ℝ := fun x ↦ QCalculus.pqInt S.p⁻¹ S.q⁻¹ (x ⟨0, by omega⟩ : ℕ)
      let f₂ : (Fin k → Fin 2) → ℝ := fun x ↦ rpqFixedDualNumber S.toRpqSystem (x ⟨0, by omega⟩ : ℕ)
      let m₁ := S.τ₁ ^ (k * n) * QCalculus.pqInt S.p⁻¹ S.q⁻¹ n / QCalculus.pqInt S.p⁻¹ S.q⁻¹ (k + 1)
      let m₂ :=
        S.τ₁ ^ (k * n) * rpqFixedDualNumber S.toRpqSystem n /
          rpqFixedDualNumber S.toRpqSystem (k + 1)
      (∑ x : Fin k → Fin 2,
          (μ₁ x).toReal * (f₁ x - ∑ y : Fin k → Fin 2, (μ₁ y).toReal * f₁ y) ^ 2 =
        m₁ * (1 - m₁)) ∨
      (∑ x : Fin k → Fin 2,
          (μ₁ x).toReal * (f₂ x - ∑ y : Fin k → Fin 2, (μ₁ y).toReal * f₂ y) ^ 2 =
        m₂ * (1 - m₂)) ∨
      (∑ x : Fin k → Fin 2,
          (μ₂ x).toReal * (f₁ x - ∑ y : Fin k → Fin 2, (μ₂ y).toReal * f₁ y) ^ 2 =
        m₁ * (1 - m₁)) ∨
      (∑ x : Fin k → Fin 2,
          (μ₂ x).toReal * (f₂ x - ∑ y : Fin k → Fin 2, (μ₂ y).toReal * f₂ y) ^ 2 =
        m₂ * (1 - m₂))) := by
  intro h
  have h1 := h jsWitness 3 2 (by decide) jsWitness_p_lt_one (by decide) (by decide) (by decide)
    jsWitness_rpqFixedDualNumber_4_ne
  rcases h1 with h1a | h1b | h2a | h2b
  · dsimp only at h1a
    rw [pmfVar_eq_expect_sq_sub] at h1a
    simp only [jsWitness_p, jsWitness_q, jsWitness_τ₁, sum_finThree_two,
      toReal_pqFermiDiracPMF_apply, pqFermiDiracWeight_def, binarySum_def, weightedDescSum_def,
      pqInt_eval_js_inv] at h1a
    norm_num [Fin.sum_univ_three, pqBinom_eval_4_2] at h1a
  · dsimp only at h1b
    rw [pmfVar_eq_expect_sq_sub] at h1b
    simp only [jsWitness_rpqFixedDualNumber, jsWitness_p, jsWitness_q, jsWitness_τ₁,
      sum_finThree_two, toReal_pqFermiDiracPMF_apply, pqFermiDiracWeight_def, binarySum_def,
      weightedDescSum_def] at h1b
    norm_num [Fin.sum_univ_three, pqBinom_eval_4_2] at h1b
  · dsimp only at h2a
    rw [pmfVar_eq_expect_sq_sub] at h2a
    simp only [jsWitness_p, jsWitness_q, jsWitness_τ₁, sum_finThree_two,
      toReal_pqFermiDiracPMF_apply, pqFermiDiracWeight_def, binarySum_def, weightedDescSum_def,
      pqInt_eval_js_inv] at h2a
    norm_num [Fin.sum_univ_three, pqBinom_eval_4_2] at h2a
  · dsimp only at h2b
    rw [pmfVar_eq_expect_sq_sub] at h2b
    simp only [jsWitness_rpqFixedDualNumber, jsWitness_p, jsWitness_q, jsWitness_τ₁,
      sum_finThree_two, toReal_pqFermiDiracPMF_apply, pqFermiDiracWeight_def, binarySum_def,
      weightedDescSum_def] at h2b
    norm_num [Fin.sum_univ_three, pqBinom_eval_4_2] at h2b

/-- **Formal disproof of Theorem 3.5 weighted second moment** (`main.tex:639-641`,
`arXiv:2305.18194v1`): on `jsRpqSystem (2/3) (1/3)` at $k = 3, n = 2, i_2 = 1$, the true
expectation $\mathbb{E}(\tau_2^{-X_1} [X_2]^{i_2})$ disagrees with the compiled formula
($64/1215$) under both `pqFermiDiracPMF` at $(p, q)$ ($3/7$ for `QCalculus.pqInt`, $-27/14$ for
`rpqFixedDualNumber`) and at $(p^{-1}, q^{-1})$ ($54/35$ for `QCalculus.pqInt`, $-243/35$ for
`rpqFixedDualNumber`). -/
theorem refute_thm_3_5_weighted_snd :
    ¬ (∀ (S : RpqCoupledSystem) (k n i₂ : ℕ) (hnk : n ≤ k + 1),
      S.p < 1 → (_hk : 3 ≤ k) → 2 ≤ n → n ≤ k → 1 ≤ i₂ →
      rpqFixedDualNumber S.toRpqSystem (k + 1) ≠ 0 →
      let μ₁ := pqFermiDiracPMF S.hp_pos S.hq_pos.le hnk
      let μ₂ := pqFermiDiracPMF (inv_pos.mpr S.hp_pos) (inv_pos.mpr S.hq_pos).le hnk
      let rhs₁ := S.τ₂⁻¹ * QCalculus.pqInt S.p⁻¹ S.q⁻¹ n /
        (S.τ₁ ^ ((n : ℤ) * (1 - k)) * QCalculus.pqInt S.p⁻¹ S.q⁻¹ (k + 1))
      let rhs₂ := S.τ₂⁻¹ * rpqFixedDualNumber S.toRpqSystem n /
        (S.τ₁ ^ ((n : ℤ) * (1 - k)) * rpqFixedDualNumber S.toRpqSystem (k + 1))
      (∑ x : Fin k → Fin 2,
          (μ₁ x).toReal * (S.τ₂ ^ (-(x ⟨0, by omega⟩ : ℤ)) *
            QCalculus.pqInt S.p⁻¹ S.q⁻¹ (x ⟨1, by omega⟩ : ℕ) ^ i₂) = rhs₁) ∨
      (∑ x : Fin k → Fin 2,
          (μ₁ x).toReal * (S.τ₂ ^ (-(x ⟨0, by omega⟩ : ℤ)) *
            rpqFixedDualNumber S.toRpqSystem (x ⟨1, by omega⟩ : ℕ) ^ i₂) = rhs₂) ∨
      (∑ x : Fin k → Fin 2,
          (μ₂ x).toReal * (S.τ₂ ^ (-(x ⟨0, by omega⟩ : ℤ)) *
            QCalculus.pqInt S.p⁻¹ S.q⁻¹ (x ⟨1, by omega⟩ : ℕ) ^ i₂) = rhs₁) ∨
      (∑ x : Fin k → Fin 2,
          (μ₂ x).toReal * (S.τ₂ ^ (-(x ⟨0, by omega⟩ : ℤ)) *
            rpqFixedDualNumber S.toRpqSystem (x ⟨1, by omega⟩ : ℕ) ^ i₂) = rhs₂)) := by
  intro h
  have h1 := h jsWitness 3 2 1 (by decide) jsWitness_p_lt_one (by decide) (by decide) (by decide)
    (by decide) jsWitness_rpqFixedDualNumber_4_ne
  rcases h1 with h1a | h1b | h2a | h2b
  · simp only [jsWitness_p, jsWitness_q, jsWitness_τ₁, jsWitness_τ₂, sum_finThree_two,
      toReal_pqFermiDiracPMF_apply, pqFermiDiracWeight_def, binarySum_def, weightedDescSum_def,
      pow_one, pqInt_eval_js_inv] at h1a
    norm_num [Fin.sum_univ_three, pqBinom_eval_4_2, zpow_neg] at h1a
  · simp only [jsWitness_rpqFixedDualNumber, jsWitness_p, jsWitness_q, jsWitness_τ₁, jsWitness_τ₂,
      sum_finThree_two, toReal_pqFermiDiracPMF_apply, pqFermiDiracWeight_def, binarySum_def,
      weightedDescSum_def, pow_one] at h1b
    norm_num [Fin.sum_univ_three, pqBinom_eval_4_2, zpow_neg] at h1b
  · simp only [jsWitness_p, jsWitness_q, jsWitness_τ₁, jsWitness_τ₂, sum_finThree_two,
      toReal_pqFermiDiracPMF_apply, pqFermiDiracWeight_def, binarySum_def, weightedDescSum_def,
      pow_one, pqInt_eval_js_inv] at h2a
    norm_num [Fin.sum_univ_three, pqBinom_eval_4_2, zpow_neg] at h2a
  · simp only [jsWitness_rpqFixedDualNumber, jsWitness_p, jsWitness_q, jsWitness_τ₁, jsWitness_τ₂,
      sum_finThree_two, toReal_pqFermiDiracPMF_apply, pqFermiDiracWeight_def, binarySum_def,
      weightedDescSum_def, pow_one] at h2b
    norm_num [Fin.sum_univ_three, pqBinom_eval_4_2, zpow_neg] at h2b

/-- **Formal disproof of Theorem 3.5 covariance** (`main.tex:643-646`, `arXiv:2305.18194v1`):
on `jsRpqSystem (2/3) (1/3)` at $k = 3, n = 2$, the true covariance
$\mathrm{Cov}([X_1], \tau_2^{-X_1} [X_2])$ disagrees with the compiled formula
($-11008/3444525$) under both `pqFermiDiracPMF` at $(p, q)$ ($0$) and at $(p^{-1}, q^{-1})$
($24/175$ for `QCalculus.pqInt`, $486/175$ for `rpqFixedDualNumber`). -/
theorem refute_thm_3_5_cov :
    ¬ (∀ (S : RpqCoupledSystem) (k n : ℕ) (hnk : n ≤ k + 1),
      S.p < 1 → (_hk : 3 ≤ k) → 2 ≤ n → n ≤ k →
      rpqFixedDualNumber S.toRpqSystem k ≠ 0 →
      rpqFixedDualNumber S.toRpqSystem (k + 1) ≠ 0 →
      let μ₁ := pqFermiDiracPMF S.hp_pos S.hq_pos.le hnk
      let μ₂ := pqFermiDiracPMF (inv_pos.mpr S.hp_pos) (inv_pos.mpr S.hq_pos).le hnk
      let f₁ : (Fin k → Fin 2) → ℝ := fun x ↦ QCalculus.pqInt S.p⁻¹ S.q⁻¹ (x ⟨0, by omega⟩ : ℕ)
      let g₁ : (Fin k → Fin 2) → ℝ := fun x ↦
        S.τ₂ ^ (-(x ⟨0, by omega⟩ : ℤ)) * QCalculus.pqInt S.p⁻¹ S.q⁻¹ (x ⟨1, by omega⟩ : ℕ)
      let f₂ : (Fin k → Fin 2) → ℝ := fun x ↦ rpqFixedDualNumber S.toRpqSystem (x ⟨0, by omega⟩ : ℕ)
      let g₂ : (Fin k → Fin 2) → ℝ := fun x ↦
        S.τ₂ ^ (-(x ⟨0, by omega⟩ : ℤ)) * rpqFixedDualNumber S.toRpqSystem (x ⟨1, by omega⟩ : ℕ)
      let Δ₁ :=
        S.τ₁ ^ n * QCalculus.pqInt S.p⁻¹ S.q⁻¹ (n - 1) * QCalculus.pqInt S.p⁻¹ S.q⁻¹ (k + 1) -
        QCalculus.pqInt S.p⁻¹ S.q⁻¹ n * QCalculus.pqInt S.p⁻¹ S.q⁻¹ k
      let Δ₂ :=
        S.τ₁ ^ n * rpqFixedDualNumber S.toRpqSystem (n - 1) *
            rpqFixedDualNumber S.toRpqSystem (k + 1) -
          rpqFixedDualNumber S.toRpqSystem n * rpqFixedDualNumber S.toRpqSystem k
      let rhs₁ := S.τ₂⁻¹ * QCalculus.pqInt S.p⁻¹ S.q⁻¹ n /
        (S.τ₁ ^ ((n : ℤ) * (1 - k)) * QCalculus.pqInt S.p⁻¹ S.q⁻¹ (k + 1) ^ 2) *
        (Δ₁ / QCalculus.pqInt S.p⁻¹ S.q⁻¹ k)
      let rhs₂ := S.τ₂⁻¹ * rpqFixedDualNumber S.toRpqSystem n /
        (S.τ₁ ^ ((n : ℤ) * (1 - k)) * rpqFixedDualNumber S.toRpqSystem (k + 1) ^ 2) *
        (Δ₂ / rpqFixedDualNumber S.toRpqSystem k)
      (∑ x : Fin k → Fin 2, (μ₁ x).toReal *
          ((f₁ x - ∑ y : Fin k → Fin 2, (μ₁ y).toReal * f₁ y) *
            (g₁ x - ∑ y : Fin k → Fin 2, (μ₁ y).toReal * g₁ y)) = rhs₁) ∨
      (∑ x : Fin k → Fin 2, (μ₁ x).toReal *
          ((f₂ x - ∑ y : Fin k → Fin 2, (μ₁ y).toReal * f₂ y) *
            (g₂ x - ∑ y : Fin k → Fin 2, (μ₁ y).toReal * g₂ y)) = rhs₂) ∨
      (∑ x : Fin k → Fin 2, (μ₂ x).toReal *
          ((f₁ x - ∑ y : Fin k → Fin 2, (μ₂ y).toReal * f₁ y) *
            (g₁ x - ∑ y : Fin k → Fin 2, (μ₂ y).toReal * g₁ y)) = rhs₁) ∨
      (∑ x : Fin k → Fin 2, (μ₂ x).toReal *
          ((f₂ x - ∑ y : Fin k → Fin 2, (μ₂ y).toReal * f₂ y) *
            (g₂ x - ∑ y : Fin k → Fin 2, (μ₂ y).toReal * g₂ y)) = rhs₂)) := by
  intro h
  have h1 := h jsWitness 3 2 (by decide) jsWitness_p_lt_one (by decide) (by decide) (by decide)
    jsWitness_rpqFixedDualNumber_3_ne jsWitness_rpqFixedDualNumber_4_ne
  rcases h1 with h1a | h1b | h2a | h2b
  · dsimp only at h1a
    rw [pmfCov_eq_expect_mul_sub] at h1a
    simp only [jsWitness_p, jsWitness_q, jsWitness_τ₁, jsWitness_τ₂, sum_finThree_two,
      toReal_pqFermiDiracPMF_apply, pqFermiDiracWeight_def, binarySum_def, weightedDescSum_def,
      pqInt_eval_js_inv] at h1a
    norm_num [Fin.sum_univ_three, pqBinom_eval_4_2, zpow_neg] at h1a
  · dsimp only at h1b
    rw [pmfCov_eq_expect_mul_sub] at h1b
    simp only [jsWitness_rpqFixedDualNumber, jsWitness_p, jsWitness_q, jsWitness_τ₁, jsWitness_τ₂,
      sum_finThree_two, toReal_pqFermiDiracPMF_apply, pqFermiDiracWeight_def, binarySum_def,
      weightedDescSum_def] at h1b
    norm_num [Fin.sum_univ_three, pqBinom_eval_4_2, zpow_neg] at h1b
  · dsimp only at h2a
    rw [pmfCov_eq_expect_mul_sub] at h2a
    simp only [jsWitness_p, jsWitness_q, jsWitness_τ₁, jsWitness_τ₂, sum_finThree_two,
      toReal_pqFermiDiracPMF_apply, pqFermiDiracWeight_def, binarySum_def, weightedDescSum_def,
      pqInt_eval_js_inv] at h2a
    norm_num [Fin.sum_univ_three, pqBinom_eval_4_2, zpow_neg] at h2a
  · dsimp only at h2b
    rw [pmfCov_eq_expect_mul_sub] at h2b
    simp only [jsWitness_rpqFixedDualNumber, jsWitness_p, jsWitness_q, jsWitness_τ₁, jsWitness_τ₂,
      sum_finThree_two, toReal_pqFermiDiracPMF_apply, pqFermiDiracWeight_def, binarySum_def,
      weightedDescSum_def] at h2b
    norm_num [Fin.sum_univ_three, pqBinom_eval_4_2, zpow_neg] at h2b

/-- **Formal disproof of Section 3.2(b) PMF** (`main.tex:737-742`,
`arXiv:2305.18194v1`): for the Jagannathan--Srinivasa parameters $p = 2/3, q = 1/3$ with
$k = 2, n = 2$, the compiled $(p, q)$-Fermi--Dirac mass function sums to $20/21 \ne 1$. -/
theorem refute_sec_3_2_b_pmf :
    ¬ (∀ (p q : ℝ), 0 < q → q < p → p < 1 → ∀ k n : ℕ, 1 ≤ k → 1 ≤ n → n ≤ k + 1 →
      ∑ x : Fin k → Fin 2 with binarySum x ≤ n,
        p ^ (-((weightedDescSum (fun j ↦ (x j : ℕ)) : ℤ) -
            ((n.choose 2 : ℕ) : ℤ) - (k : ℤ) * n)) *
          q ^ ((weightedDescSum (fun j ↦ (x j : ℕ)) : ℤ) - ((n.choose 2 : ℕ) : ℤ)) /
          QCalculus.pqBinom p q (k + 1) n = 1) := by
  intro h
  have h1 := h (2 / 3) (1 / 3) (by norm_num) (by norm_num) (by norm_num) 2 2
    (by decide) (by decide) (by decide)
  rw [Finset.sum_filter, sum_finTwo_two, show 2 + 1 = 3 from rfl, pqBinom_eval_3_2] at h1
  simp only [binarySum_def, weightedDescSum_def] at h1
  norm_num [Fin.sum_univ_two, zpow_neg] at h1

/-- **Formal disproof of Section 3.2(b) mean** (`main.tex:787-789`, `arXiv:2305.18194v1`):
for $p = 2/3, q = 1/3$ at $k = 3, n = 2$, and $i_1 = 1$, the true expectation
$\mathbb{E}([X_1]_{p^{-1}, q^{-1}}^{i_1})$ disagrees with the compiled formula ($256/32805$)
under both `pqFermiDiracPMF` at $(p, q)$ ($1/5$) and at $(p^{-1}, q^{-1})$ ($4/5$). -/
theorem refute_sec_3_2_b_mean :
    ¬ (∀ (p q : ℝ) (hp : 0 < p) (hq : 0 < q), q < p → p < 1 →
      ∀ (k n i₁ : ℕ) (hnk : n ≤ k + 1) (_hk : 3 ≤ k), 2 ≤ n → n ≤ k → 1 ≤ i₁ →
      let μ₁ := pqFermiDiracPMF hp hq.le hnk
      let μ₂ := pqFermiDiracPMF (inv_pos.mpr hp) (inv_pos.mpr hq).le hnk
      let rhs := p ^ (k * n) * QCalculus.pqInt p⁻¹ q⁻¹ n / QCalculus.pqInt p⁻¹ q⁻¹ (k + 1)
      (∑ x : Fin k → Fin 2,
          (μ₁ x).toReal * QCalculus.pqInt p⁻¹ q⁻¹ (x ⟨0, by omega⟩ : ℕ) ^ i₁ = rhs) ∨
      (∑ x : Fin k → Fin 2,
          (μ₂ x).toReal * QCalculus.pqInt p⁻¹ q⁻¹ (x ⟨0, by omega⟩ : ℕ) ^ i₁ = rhs)) := by
  intro h
  rcases h (2 / 3) (1 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      3 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) with h1 | h2
  · simp only [sum_finThree_two, toReal_pqFermiDiracPMF_apply, pqFermiDiracWeight_def,
      binarySum_def, weightedDescSum_def, pow_one, pqInt_eval_js_inv] at h1
    norm_num [Fin.sum_univ_three, pqBinom_eval_4_2] at h1
  · simp only [sum_finThree_two, toReal_pqFermiDiracPMF_apply, pqFermiDiracWeight_def,
      binarySum_def, weightedDescSum_def, pow_one, pqInt_eval_js_inv] at h2
    norm_num [Fin.sum_univ_three, pqBinom_eval_4_2] at h2

end Papers.arxiv_2305_18194
