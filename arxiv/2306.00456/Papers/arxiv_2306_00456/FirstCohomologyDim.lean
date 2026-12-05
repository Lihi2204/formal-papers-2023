module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Connes, Caterina Consani,
   "Riemann-Roch for the ring $\mathbb Z$", arXiv:2306.00456, https://arxiv.org/abs/2306.00456,
   DOI: https://doi.org/10.5802/crmath.543. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.MeasureTheory.Group.AddCircle
public import Papers.arxiv_2306_00456.ZeroCohomologyDim

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dimension of $H^1_{\mathbb{S}}(D)$ over $\mathbb{S}$ and Base-$(-2)$ Circle Generators

Formalizes Section 4 (`\eqref{bdefn}`, `\eqref{dimh1}`) of
Connes and Consani, *Riemann--Roch for the ring $\mathbb{Z}$* (`arXiv:2306.00456`, lines 307--338):

- **Integer sequence $j(n)$ (`\eqref{bdefn}`)**:
  $j(n) = \frac{1}{3}(-2)^n - \frac{1}{2}(-1)^n + \frac{1}{6}$, satisfying the recurrence
  $j(n + 2) = j(n) + (-2)^n$.
- **Lemma 4.1**: for $G(n) = \{(-2)^j \mid 0 \le j < n\}$, the subset-sum map
  $\sigma(Z) = \sum_{x \in Z} x$ restricts to a bijection
  $\mathcal{P}(G(n)) \xrightarrow{\sim} \Delta(n) := [j(k), j(k) + 2^n - 1]$, where
  $k = k(n) = 2\lfloor n/2 \rfloor + 1$.
- **Proposition 4.2 (`\label{caseh1}`, `\eqref{dimh1}`)**: for $\lambda > 0$ and the metric
  tolerant $\mathbb{S}$-module $U(1)_\lambda = (\mathbb{R}/\mathbb{Z}, d)_\lambda$,
  $$\dim_{\mathbb{S}} U(1)_\lambda = \begin{cases}
    m & \text{if } 2^{-m-1} \le \lambda < 2^{-m}\ (m \ge 1), \\
    0 & \text{if } \lambda \ge \frac{1}{2},
  \end{cases}$$
  realized for $m \ge 1$ by the base-$(-2)$ generating family
  $F(m) = \{(-2)^{-1}, \dots, (-2)^{-m}\} \subset U(1)$.
- **Adelic $H^1_{\mathbb{S}}(D)$ identification**: via strong approximation on
  $\mathbb{A}_{\mathbb{Q}} / (\mathbb{Q} + \mathcal{O}_{\mathbb{A}}(D)) \cong U(1)$ (`RRZ.tex`
  line 323), proves $\dim_{\mathbb{S}} H^1_{\mathbb{S}}(D) = \dim_{\mathbb{S}} U(1)_{e^{\deg D}}$.

## Main declarations
- `Papers.arxiv_2306_00456.unitCircleSModule`.
- `Papers.arxiv_2306_00456.negTwoSeq`, `Papers.arxiv_2306_00456.negTwoSeq_rat`,
  `Papers.arxiv_2306_00456.negTwoSeq_real`, `Papers.arxiv_2306_00456.negTwoLower`,
  `Papers.arxiv_2306_00456.negTwoDelta`, `Papers.arxiv_2306_00456.negTwoSum`,
  `Papers.arxiv_2306_00456.negTwoEquivDelta`, `Papers.arxiv_2306_00456.negTwoGenFinset`,
  `Papers.arxiv_2306_00456.negTwoSubsetSum_bijOn`,
  `Papers.arxiv_2306_00456.negTwo_presentation`,
  `Papers.arxiv_2306_00456.existsUnique_negTwoFinset_sum`.
- `Papers.arxiv_2306_00456.negTwoCircleGen`,
  `Papers.arxiv_2306_00456.negTwoCircleGenFamily`,
  `Papers.arxiv_2306_00456.isSGeneratingFamily_negTwoCircleGenFamily`,
  `Papers.arxiv_2306_00456.sDim_unitCircleSModule_of_half_le`,
  `Papers.arxiv_2306_00456.sDim_unitCircleSModule_of_dyadic_bounds`,
  `Papers.arxiv_2306_00456.sDim_unitCircleSModule_of_dyadic_bounds'`,
  `Papers.arxiv_2306_00456.sDim_unitCircleSModule`,
  `Papers.arxiv_2306_00456.sDim_unitCircleSModule_exp_of_lt_neg_log_two`.
- `Papers.arxiv_2306_00456.adeleToUnitCircle`,
  `Papers.arxiv_2306_00456.adeleToUnitCircle_eq_of_sub_mem_finiteAdeleBall`,
  `Papers.arxiv_2306_00456.adeleToUnitCircle_eq_zero_iff`,
  `Papers.arxiv_2306_00456.mem_ratAddAdeleBox_iff`,
  `Papers.arxiv_2306_00456.H1SSpace`, `Papers.arxiv_2306_00456.H1SSpace_rel_iff`,
  `Papers.arxiv_2306_00456.sDim_H1SSpace_eq_unitCircle`,
  `Papers.arxiv_2306_00456.sDim_H1SSpace_ne_top`.

## Source correspondence
From `RRZ.tex` Section 1 (line 176) and Section 4 (lines 307--338):
- Section 1 footnote 2 (line 176): `negTwo_presentation`, `existsUnique_negTwoFinset_sum`.
- Equation `\eqref{bdefn}` (lines 308--315): `negTwoSeq`, `negTwoSeq_rat`.
- Lemma 4.1 (`\label{sequenceb}`, lines 316--322): `negTwoEquivDelta`, `negTwoSubsetSum_bijOn`.
- Proposition 4.2 (`\label{caseh1}`, `\eqref{dimh1}`, lines 324--338): `unitCircleSModule`,
  `negTwoCircleGenFamily`, `sDim_unitCircleSModule_of_half_le`,
  `sDim_unitCircleSModule_of_dyadic_bounds`, `sDim_unitCircleSModule_of_dyadic_bounds'`,
  `sDim_unitCircleSModule`, `adeleToUnitCircle_eq_of_sub_mem_finiteAdeleBall`,
  `adeleToUnitCircle_eq_zero_iff`, `mem_ratAddAdeleBox_iff`, `H1SSpace_rel_iff`,
  `sDim_H1SSpace_eq_unitCircle`, `sDim_H1SSpace_ne_top`.
-/

@[expose] public section

namespace Papers.arxiv_2306_00456

open CategoryTheory IsDedekindDomain NumberField

universe u

/-! ### Section 1: Metric Tolerant $\mathbb{S}$-Modules -/

section MetricTolerance

/-- The metric tolerant $\mathbb{S}$-module $U(1)_\lambda = (\mathbb{R}/\mathbb{Z}, d)_\lambda$
for $\lambda \ge 0$ (`\label{caseh1}`, `RRZ.tex` line 325). -/
noncomputable abbrev unitCircleSModule (r : ℝ) (hr : 0 ≤ r) : GammaTolerance.{0} :=
  metricTolerantModule (A := UnitAddCircle) r hr

lemma unitCircleSModule_def (r : ℝ) (hr : 0 ≤ r) :
    unitCircleSModule r hr = metricTolerantModule (A := UnitAddCircle) r hr := rfl

lemma unitCircleSModule_toSModule (r : ℝ) (hr : 0 ≤ r) :
    (unitCircleSModule r hr).toSModule = emSModule UnitAddCircle := rfl

lemma unitCircleSModule_rel_one_iff (r : ℝ) (hr : 0 ≤ r)
    (x y : (unitCircleSModule r hr).obj 1) :
    (unitCircleSModule r hr).Rel 1 x y ↔ dist (x 0) (y 0) ≤ r :=
  metricTolerantModule_rel_one_iff UnitAddCircle r hr x y

lemma unitCircleSModule_isPartialSum_iff (r : ℝ) (hr : 0 ≤ r) {k : ℕ}
    (x : Fin k → (unitCircleSModule r hr).obj 1) (s : (unitCircleSModule r hr).obj 1) :
    (unitCircleSModule r hr).IsPartialSum x s ↔ s 0 = ∑ j : Fin k, x j 0 :=
  emSModule_isPartialSum_iff (A := UnitAddCircle) x s

end MetricTolerance

/-! ### Section 2: Sequence $j(n)$ and Base-$(-2)$ Subset-Sum Bijection (Lemma 4.1) -/

section BaseNegTwo

/-- The integer sequence $j(n) = \frac{1}{3}(-2)^n - \frac{1}{2}(-1)^n + \frac{1}{6}$
(`\eqref{bdefn}`), defined recursively by $j(0) = j(1) = 0$ and $j(n + 2) = j(n) + (-2)^n$. -/
def negTwoSeq : ℕ → ℤ
  | 0 => 0
  | 1 => 0
  | n + 2 => negTwoSeq n + (-2 : ℤ) ^ n

@[simp, grind =] lemma negTwoSeq_zero : negTwoSeq 0 = 0 := rfl
@[simp, grind =] lemma negTwoSeq_one : negTwoSeq 1 = 0 := rfl
@[simp, grind =] lemma negTwoSeq_succ_succ (n : ℕ) :
    negTwoSeq (n + 2) = negTwoSeq n + (-2 : ℤ) ^ n := rfl

/-- Exact integer identity $6 j(n) = 2(-2)^n - 3(-1)^n + 1$. -/
theorem six_mul_negTwoSeq (n : ℕ) :
    6 * negTwoSeq n = 2 * (-2 : ℤ) ^ n - 3 * (-1 : ℤ) ^ n + 1 := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num
  | one => norm_num
  | more n ih _ =>
    rw [negTwoSeq_succ_succ, mul_add, ih, pow_add, pow_add]
    ring

/-- **Equation `\eqref{bdefn}`** in $\mathbb{Q}$:
$j(n) = \frac{1}{3}(-2)^n - \frac{1}{2}(-1)^n + \frac{1}{6}$. -/
theorem negTwoSeq_rat (n : ℕ) :
    (negTwoSeq n : ℚ) = (1 / 3 : ℚ) * (-2 : ℚ) ^ n - (1 / 2 : ℚ) * (-1 : ℚ) ^ n + 1 / 6 := by
  have h6 : (6 : ℚ) * (negTwoSeq n : ℚ) =
      2 * (-2 : ℚ) ^ n - 3 * (-1 : ℚ) ^ n + 1 := by
    exact_mod_cast six_mul_negTwoSeq n
  linarith

/-- **Equation `\eqref{bdefn}`** in $\mathbb{R}$:
$j(n) = \frac{1}{3}(-2)^n - \frac{1}{2}(-1)^n + \frac{1}{6}$. -/
theorem negTwoSeq_real (n : ℕ) :
    (negTwoSeq n : ℝ) = (1 / 3 : ℝ) * (-2 : ℝ) ^ n - (1 / 2 : ℝ) * (-1 : ℝ) ^ n + 1 / 6 := by
  have h6 : (6 : ℝ) * (negTwoSeq n : ℝ) =
      2 * (-2 : ℝ) ^ n - 3 * (-1 : ℝ) ^ n + 1 := by
    exact_mod_cast six_mul_negTwoSeq n
  linarith

/-- Lower endpoint $j(k(n))$ of the interval $\Delta(n)$ in Lemma 4.1, where
$k(n) = 2\lfloor n/2 \rfloor + 1$. -/
def negTwoLower (n : ℕ) : ℤ := negTwoSeq (2 * (n / 2) + 1)

lemma negTwoLower_def (n : ℕ) : negTwoLower n = negTwoSeq (2 * (n / 2) + 1) := rfl

lemma negTwoLower_even (m : ℕ) : negTwoLower (2 * m) = negTwoSeq (2 * m + 1) := by
  simp [negTwoLower]

lemma negTwoLower_odd (m : ℕ) : negTwoLower (2 * m + 1) = negTwoSeq (2 * m + 1) := by
  have hdiv : (2 * m + 1) / 2 = m := by omega
  simp [negTwoLower, hdiv]

/-- The integer interval $\Delta(n) = [j(k(n)), j(k(n)) + 2^n - 1]$. -/
def negTwoDelta (n : ℕ) : Set ℤ :=
  Set.Icc (negTwoLower n) (negTwoLower n + (2 : ℤ) ^ n - 1)

lemma negTwoDelta_def (n : ℕ) :
    negTwoDelta n = Set.Icc (negTwoLower n) (negTwoLower n + (2 : ℤ) ^ n - 1) := rfl

@[simp, grind =] lemma mem_negTwoDelta_iff (n : ℕ) (q : ℤ) :
    q ∈ negTwoDelta n ↔ negTwoLower n ≤ q ∧ q ≤ negTwoLower n + (2 : ℤ) ^ n - 1 := Iff.rfl

/-- Base-$(-2)$ sum $\sum_{i=0}^{n-1} \alpha_i (-2)^i$ for
$\alpha : \mathrm{Fin}\,n \to \mathrm{Bool}$. -/
def negTwoSum (n : ℕ) (α : Fin n → Bool) : ℤ :=
  ∑ i : Fin n, if α i then (-2 : ℤ) ^ (i : ℕ) else 0

lemma negTwoSum_def (n : ℕ) (α : Fin n → Bool) :
    negTwoSum n α = ∑ i : Fin n, if α i then (-2 : ℤ) ^ (i : ℕ) else 0 := rfl

@[simp, grind =] lemma negTwoSum_zero (α : Fin 0 → Bool) : negTwoSum 0 α = 0 := by
  simp [negTwoSum]

lemma negTwoSum_snoc (n : ℕ) (α : Fin (n + 1) → Bool) :
    negTwoSum (n + 1) α =
      negTwoSum n (fun i : Fin n ↦ α i.castSucc) +
        if α (Fin.last n) then (-2 : ℤ) ^ n else 0 := by
  rw [negTwoSum_def, Fin.sum_univ_castSucc, negTwoSum_def]
  rfl

/-- Every base-$(-2)$ sum of length $n$ lies in $\Delta(n) = [j(k(n)), j(k(n)) + 2^n - 1]$. -/
theorem negTwoSum_mem_negTwoDelta (n : ℕ) (α : Fin n → Bool) :
    negTwoSum n α ∈ negTwoDelta n := by
  induction n with
  | zero =>
    simp [negTwoDelta, negTwoLower]
  | succ n ih =>
    rw [negTwoSum_snoc, mem_negTwoDelta_iff]
    obtain ⟨hlow, hhigh⟩ := (mem_negTwoDelta_iff n _).mp (ih fun i ↦ α i.castSucc)
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · replace hm : n = 2 * m := by omega
      subst hm
      have hpow_pos : (-2 : ℤ) ^ (2 * m) = (2 : ℤ) ^ (2 * m) := by
        rw [pow_mul, pow_mul]; norm_num
      have h2pow : (2 : ℤ) ^ (2 * m + 1) = (2 : ℤ) ^ (2 * m) + (2 : ℤ) ^ (2 * m) := by
        rw [pow_succ]; ring
      have hnonneg : (0 : ℤ) ≤ (2 : ℤ) ^ (2 * m) := by positivity
      have hL0 : negTwoLower (2 * m) = negTwoSeq (2 * m + 1) := negTwoLower_even m
      have hL1 : negTwoLower (2 * m + 1) = negTwoSeq (2 * m + 1) := negTwoLower_odd m
      rw [hL0] at hlow hhigh
      rw [hL1, hpow_pos, h2pow]
      cases α (Fin.last (2 * m)) <;> simp only [↓reduceIte, Bool.false_eq_true, add_zero] <;>
        omega
    · subst hm
      have hpow_neg : (-2 : ℤ) ^ (2 * m + 1) = -((2 : ℤ) ^ (2 * m + 1)) := by
        rw [pow_succ, pow_succ, pow_mul, pow_mul]; norm_num
      have h2pow : (2 : ℤ) ^ (2 * m + 1 + 1) = (2 : ℤ) ^ (2 * m + 1) + (2 : ℤ) ^ (2 * m + 1) := by
        rw [pow_succ]; ring
      have hc_eq : (2 : ℤ) ^ (2 * m + 1) = (2 : ℤ) ^ (2 * m) + (2 : ℤ) ^ (2 * m) := by
        rw [pow_succ]; ring
      have hnonneg : (0 : ℤ) ≤ (2 : ℤ) ^ (2 * m + 1) := by positivity
      have hL0 : negTwoLower (2 * m + 1) = negTwoSeq (2 * m + 1) := negTwoLower_odd m
      have hL1 : negTwoLower (2 * m + 1 + 1) = negTwoSeq (2 * m + 1) - (2 : ℤ) ^ (2 * m + 1) := by
        rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, negTwoLower_even (m + 1),
          show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, negTwoSeq_succ_succ, hpow_neg]
        ring
      rw [hL0] at hlow hhigh
      rw [hL1, hpow_neg, h2pow]
      rw [hc_eq] at hhigh h2pow
      clear hL0 hL1 hc_eq
      cases α (Fin.last (2 * m + 1)) <;>
        simp only [↓reduceIte, Bool.false_eq_true, add_zero] <;>
        omega

/-- Injectivity of `negTwoSum n`: distinct $\{0, 1\}$-tuples of length $n$ produce distinct
base-$(-2)$ integers. -/
theorem negTwoSum_injective (n : ℕ) : Function.Injective (negTwoSum n) := by
  induction n with
  | zero =>
    intro α β _
    funext i; exact Fin.elim0 i
  | succ n ih =>
    intro α β h
    rw [negTwoSum_snoc, negTwoSum_snoc] at h
    have hmemα := (mem_negTwoDelta_iff n _).mp (negTwoSum_mem_negTwoDelta n fun i ↦ α i.castSucc)
    have hmemβ := (mem_negTwoDelta_iff n _).mp (negTwoSum_mem_negTwoDelta n fun i ↦ β i.castSucc)
    have hlast : α (Fin.last n) = β (Fin.last n) := by
      rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
      · replace hm : n = 2 * m := by omega
        subst hm
        have hpow_pos : (-2 : ℤ) ^ (2 * m) = (2 : ℤ) ^ (2 * m) := by
          rw [pow_mul, pow_mul]; norm_num
        rw [hpow_pos] at h
        cases hα : α (Fin.last (2 * m)) <;> cases hβ : β (Fin.last (2 * m)) <;>
          simp_all <;> linarith
      · subst hm
        have hpow_neg : (-2 : ℤ) ^ (2 * m + 1) = -((2 : ℤ) ^ (2 * m + 1)) := by
          rw [pow_succ, pow_succ, pow_mul, pow_mul]; norm_num
        rw [hpow_neg] at h
        cases hα : α (Fin.last (2 * m + 1)) <;> cases hβ : β (Fin.last (2 * m + 1)) <;>
          simp_all <;> linarith
    have hinit_eq : (fun i : Fin n ↦ α i.castSucc) = (fun i : Fin n ↦ β i.castSucc) := by
      apply ih
      rw [hlast] at h
      linarith
    funext i
    refine Fin.lastCases hlast (fun j ↦ congrFun hinit_eq j) i

/-- Surjectivity of `negTwoSum n` onto $\Delta(n) = [j(k(n)), j(k(n)) + 2^n - 1]$. -/
theorem exists_negTwoSum_eq_of_mem_negTwoDelta (n : ℕ) {q : ℤ} (hq : q ∈ negTwoDelta n) :
    ∃ α : Fin n → Bool, negTwoSum n α = q := by
  induction n generalizing q with
  | zero =>
    simp only [negTwoDelta, negTwoLower, Nat.zero_div, mul_zero, zero_add, negTwoSeq_one,
      pow_zero] at hq
    rw [show (1 : ℤ) - 1 = 0 by norm_num, Set.Icc_self, Set.mem_singleton_iff] at hq
    subst hq
    exact ⟨Fin.elim0, by simp⟩
  | succ n ih =>
    rw [mem_negTwoDelta_iff] at hq
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · replace hm : n = 2 * m := by omega
      subst hm
      have hpow_pos : (-2 : ℤ) ^ (2 * m) = (2 : ℤ) ^ (2 * m) := by
        rw [pow_mul, pow_mul]; norm_num
      have h2pow : (2 : ℤ) ^ (2 * m + 1) = (2 : ℤ) ^ (2 * m) + (2 : ℤ) ^ (2 * m) := by
        rw [pow_succ]; ring
      have hL0 : negTwoLower (2 * m) = negTwoSeq (2 * m + 1) := negTwoLower_even m
      have hL1 : negTwoLower (2 * m + 1) = negTwoSeq (2 * m + 1) := negTwoLower_odd m
      rw [hL1] at hq
      by_cases hq_le : q ≤ negTwoSeq (2 * m + 1) + (2 : ℤ) ^ (2 * m) - 1
      · obtain ⟨α₀, hα₀⟩ := ih (q := q) ⟨by rw [hL0]; exact hq.1, by rw [hL0]; exact hq_le⟩
        refine ⟨Fin.snoc α₀ false, ?_⟩
        rw [negTwoSum_snoc]
        simp [Fin.snoc_castSucc, Fin.snoc_last, hα₀]
      · push Not at hq_le
        obtain ⟨α₀, hα₀⟩ := ih (q := q - (2 : ℤ) ^ (2 * m))
          ⟨by rw [hL0]; linarith, by rw [hL0]; linarith [hq.2, h2pow]⟩
        refine ⟨Fin.snoc α₀ true, ?_⟩
        rw [negTwoSum_snoc]
        simp [Fin.snoc_castSucc, Fin.snoc_last, hα₀, hpow_pos]
    · subst hm
      have hpow_neg : (-2 : ℤ) ^ (2 * m + 1) = -((2 : ℤ) ^ (2 * m + 1)) := by
        rw [pow_succ, pow_succ, pow_mul, pow_mul]; norm_num
      have h2pow : (2 : ℤ) ^ (2 * m + 1 + 1) = (2 : ℤ) ^ (2 * m + 1) + (2 : ℤ) ^ (2 * m + 1) := by
        rw [pow_succ]; ring
      have hL0 : negTwoLower (2 * m + 1) = negTwoSeq (2 * m + 1) := negTwoLower_odd m
      have hL1 : negTwoLower (2 * m + 1 + 1) = negTwoSeq (2 * m + 1) - (2 : ℤ) ^ (2 * m + 1) := by
        rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, negTwoLower_even (m + 1),
          show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, negTwoSeq_succ_succ, hpow_neg]
        ring
      rw [hL1] at hq
      by_cases hq_lt : q ≤ negTwoSeq (2 * m + 1) - 1
      · obtain ⟨α₀, hα₀⟩ := ih (q := q + (2 : ℤ) ^ (2 * m + 1))
          ⟨by rw [hL0]; linarith [hq.1, h2pow], by rw [hL0]; linarith⟩
        refine ⟨Fin.snoc α₀ true, ?_⟩
        rw [negTwoSum_snoc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, ↓reduceIte, hα₀, hpow_neg]
        ring
      · push Not at hq_lt
        obtain ⟨α₀, hα₀⟩ := ih (q := q)
          ⟨by rw [hL0]; linarith, by rw [hL0]; linarith [hq.2, h2pow]⟩
        refine ⟨Fin.snoc α₀ false, ?_⟩
        rw [negTwoSum_snoc]
        simp [Fin.snoc_castSucc, Fin.snoc_last, hα₀]

/-- **Lemma 4.1 (`\label{sequenceb}`, equivalence form)**: explicit bijection
$(\mathrm{Fin}\,n \to \mathrm{Bool}) \simeq \Delta(n) = [j(k(n)), j(k(n)) + 2^n - 1]$. -/
noncomputable def negTwoEquivDelta (n : ℕ) : (Fin n → Bool) ≃ negTwoDelta n :=
  Equiv.ofBijective
    (fun α ↦ ⟨negTwoSum n α, negTwoSum_mem_negTwoDelta n α⟩)
    ⟨fun _ _ h ↦ negTwoSum_injective n (congrArg Subtype.val h),
     fun q ↦ let ⟨α, hα⟩ := exists_negTwoSum_eq_of_mem_negTwoDelta n q.2; ⟨α, Subtype.ext hα⟩⟩

/-- The generating set $G(n) = \{(-2)^j \mid 0 \le j < n\} \subset \mathbb{Z}$. -/
def negTwoGenFinset (n : ℕ) : Finset ℤ :=
  (Finset.range n).image (fun j : ℕ ↦ (-2 : ℤ) ^ j)

lemma negTwoGenFinset_def (n : ℕ) :
    negTwoGenFinset n = (Finset.range n).image (fun j : ℕ ↦ (-2 : ℤ) ^ j) := rfl

private lemma negTwoPow_injective : Function.Injective (fun j : ℕ ↦ (-2 : ℤ) ^ j) := by
  intro i j hij
  have habs := congrArg Int.natAbs hij
  simp only [Int.natAbs_pow, Int.reduceAbs] at habs
  exact Nat.pow_right_injective (by norm_num : 1 < 2) habs

/-- **Lemma 4.1 (`\label{sequenceb}`, subset form)**: for $G(n) = \{(-2)^j \mid 0 \le j < n\}$,
the subset-sum map $\sigma(Z) = \sum_{x \in Z} x$ is a bijection from $\mathcal{P}(G(n))$ onto
$\Delta(n) = [j(k(n)), j(k(n)) + 2^n - 1]$. -/
theorem negTwoSubsetSum_bijOn (n : ℕ) :
    Set.BijOn (fun Z : Finset ℤ ↦ ∑ x ∈ Z, x)
      ((negTwoGenFinset n).powerset : Set (Finset ℤ))
      (negTwoDelta n) := by
  classical
  let powFn : Fin n → ℤ := fun i : Fin n ↦ (-2 : ℤ) ^ (i : ℕ)
  have hpowFn_inj : Function.Injective powFn := fun i j hij ↦
    Fin.ext (negTwoPow_injective hij)
  let toZ : (Fin n → Bool) → Finset ℤ := fun α ↦
    (Finset.univ.filter (fun i : Fin n ↦ α i = true)).image powFn
  have htoZ_mem : ∀ α : Fin n → Bool, toZ α ∈ (negTwoGenFinset n).powerset := fun α ↦ by
    rw [Finset.mem_powerset]
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨i.1, Finset.mem_range.mpr i.2, rfl⟩
  have htoZ_sum : ∀ α : Fin n → Bool, (∑ x ∈ toZ α, x) = negTwoSum n α := fun α ↦ by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ hpowFn_inj h), negTwoSum_def, Finset.sum_filter]
  have htoZ_surj : ∀ Z ∈ (negTwoGenFinset n).powerset, ∃ α : Fin n → Bool, toZ α = Z := by
    intro Z hZ
    rw [Finset.mem_powerset] at hZ
    let α : Fin n → Bool := fun i ↦ decide (powFn i ∈ Z)
    refine ⟨α, ?_⟩
    ext x; constructor
    · intro hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      simpa [α] using (Finset.mem_filter.mp hi).2
    · intro hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (hZ hx)
      rw [Finset.mem_range] at hj
      refine Finset.mem_image.mpr ⟨⟨j, hj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      simpa [α, powFn] using hx
  refine ⟨fun Z hZ ↦ ?_, fun Z₁ hZ₁ Z₂ hZ₂ hsum ↦ ?_, fun q hq ↦ ?_⟩
  · obtain ⟨α, rfl⟩ := htoZ_surj Z hZ
    dsimp only
    rw [htoZ_sum]
    exact negTwoSum_mem_negTwoDelta n α
  · obtain ⟨α₁, rfl⟩ := htoZ_surj Z₁ hZ₁
    obtain ⟨α₂, rfl⟩ := htoZ_surj Z₂ hZ₂
    dsimp only at hsum
    rw [htoZ_sum, htoZ_sum] at hsum
    rw [negTwoSum_injective n hsum]
  · obtain ⟨α, hα⟩ := exists_negTwoSum_eq_of_mem_negTwoDelta n hq
    exact ⟨toZ α, htoZ_mem α, (htoZ_sum α).trans hα⟩

/-- Base-$(-2)$ presentation $1 + 1 = (-2) + (-2)^2$ (`RRZ.tex` Section 1, footnote 2, line 176).
-/
theorem negTwo_presentation : (1 : ℤ) + 1 = (-2 : ℤ) + (-2 : ℤ) ^ 2 := by
  norm_num

private lemma four_pow_ge_four_mul (m : ℕ) : (2 : ℤ) ^ (2 * (m + 1)) ≥ 4 * (m + 1 : ℤ) := by
  induction m with
  | zero => norm_num
  | succ k ih =>
    have hmul : (2 : ℤ) ^ (2 * (k + 1 + 1)) = 4 * (2 : ℤ) ^ (2 * (k + 1)) := by
      rw [show 2 * (k + 1 + 1) = 2 * (k + 1) + 2 by omega, pow_add]
      norm_num
      ring
    rw [hmul]
    push_cast at ih ⊢
    linarith

private lemma exists_mem_negTwoDelta_even (q : ℤ) :
    ∃ m : ℕ, q ∈ negTwoDelta (2 * m) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, q.natAbs ≤ m := ⟨q.natAbs, le_rfl⟩
  refine ⟨m + 1, ?_⟩
  rw [mem_negTwoDelta_iff]
  have hlow_eq : 6 * negTwoLower (2 * (m + 1)) = -4 * (2 : ℤ) ^ (2 * (m + 1)) + 4 := by
    have h6 : 6 * negTwoLower (2 * (m + 1)) = 2 * (-2 : ℤ) ^ (2 * (m + 1) + 1) + 4 := by
      rw [negTwoLower_even, six_mul_negTwoSeq, pow_succ (n := 2 * (m + 1)) (-1 : ℤ)]
      norm_num
      ring
    have hpow : (-2 : ℤ) ^ (2 * (m + 1) + 1) = -2 * (2 : ℤ) ^ (2 * (m + 1)) := by
      rw [pow_succ, pow_mul, pow_mul]
      norm_num
      ring
    linarith
  have hpow_ge := four_pow_ge_four_mul m
  have hm0 : (0 : ℤ) ≤ m := Int.natCast_nonneg m
  have hq_abs : -(m : ℤ) ≤ q ∧ q ≤ m := by omega
  constructor <;> linarith

/-- Every integer $q \in \mathbb{Z}$ is uniquely a finite sum $\sum_{i \in S} (-2)^i$ for a finite
subset $S \subset \mathbb{N}$ (`RRZ.tex` Section 1, footnote 2, line 176). -/
theorem existsUnique_negTwoFinset_sum (q : ℤ) :
    ∃! S : Finset ℕ, (∑ i ∈ S, (-2 : ℤ) ^ i) = q := by
  classical
  obtain ⟨m, hm⟩ := exists_mem_negTwoDelta_even q
  obtain ⟨α, hα⟩ := exists_negTwoSum_eq_of_mem_negTwoDelta (2 * m) hm
  let S₀ : Finset ℕ := (Finset.univ.filter (fun i : Fin (2 * m) ↦ α i = true)).map
    ⟨Fin.val, Fin.val_injective⟩
  have hS₀_sum : (∑ i ∈ S₀, (-2 : ℤ) ^ i) = q := by
    rw [Finset.sum_map, Function.Embedding.coeFn_mk, Finset.sum_filter, ← negTwoSum_def, hα]
  refine ⟨S₀, hS₀_sum, fun S hS ↦ ?_⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 2 * m ≤ N ∧ ∀ i ∈ S, i < N := by
    refine ⟨max (2 * m) (S.sup id + 1), le_max_left _ _, fun i hi ↦ ?_⟩
    exact lt_of_le_of_lt (Finset.le_sup (f := id) hi) (lt_of_lt_of_le (Nat.lt_succ_self _)
      (le_max_right _ _))
  let β₁ : Fin N → Bool := fun i ↦ decide (i.1 ∈ S)
  let β₂ : Fin N → Bool := fun i ↦ decide (i.1 ∈ S₀)
  have hβ₁_sum : negTwoSum N β₁ = q := by
    rw [negTwoSum_def, ← Finset.sum_filter, ← hS]
    refine Finset.sum_bij (fun (i : Fin N) _ ↦ (i : ℕ))
      (fun i hi ↦ by simpa [β₁] using (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun i hi ↦ ⟨⟨i, hN.2 i hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [β₁, hi]⟩,
        rfl⟩)
      (fun _ _ ↦ rfl)
  have hβ₂_sum : negTwoSum N β₂ = q := by
    rw [negTwoSum_def, ← Finset.sum_filter, ← hS₀_sum]
    refine Finset.sum_bij (fun (i : Fin N) _ ↦ (i : ℕ))
      (fun i hi ↦ by simpa [β₂] using (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun i hi ↦ ?_)
      (fun _ _ ↦ rfl)
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
    exact ⟨⟨j.1, lt_of_lt_of_le j.2 hN.1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [β₂] using hi⟩, rfl⟩
  have hβ_eq : β₁ = β₂ := negTwoSum_injective N (hβ₁_sum.trans hβ₂_sum.symm)
  ext i
  by_cases hi : i < N
  · have hcongr := congrArg (· = true) (congrFun hβ_eq ⟨i, hi⟩)
    simpa [β₁, β₂] using hcongr
  · have hiS : i ∉ S := fun h ↦ hi (hN.2 i h)
    have hiS₀ : i ∉ S₀ := fun h ↦ by
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp h
      exact hi (lt_of_lt_of_le j.2 hN.1)
    exact iff_of_false hiS hiS₀

end BaseNegTwo

/-! ### Section 3: $\mathbb{S}$-Dimension of $U(1)_\lambda$ (Proposition 4.2) -/

section UnitCircleDim

private lemma one_le_card_mul_two_mul_of_closedBall_cover {r : ℝ} (hr : 0 ≤ r)
    {S : Finset UnitAddCircle} (hcov : ∀ u : UnitAddCircle, ∃ s ∈ S, dist u s ≤ r) :
    (1 : ℝ) ≤ (S.card : ℝ) * (2 * r) := by
  have huniv_sub : (Set.univ : Set UnitAddCircle) ⊆ ⋃ s ∈ S, Metric.closedBall s r := by
    intro u _
    obtain ⟨s, hsS, hdist⟩ := hcov u
    exact Set.mem_biUnion hsS (Metric.mem_closedBall.mpr hdist)
  have hmeas_le : MeasureTheory.volume (Set.univ : Set UnitAddCircle) ≤
      ∑ s ∈ S, MeasureTheory.volume (Metric.closedBall s r) :=
    (MeasureTheory.measure_mono huniv_sub).trans (MeasureTheory.measure_biUnion_finset_le _ _)
  rw [AddCircle.measure_univ (1 : ℝ), ENNReal.ofReal_one] at hmeas_le
  have hball_le : ∀ s ∈ S,
      MeasureTheory.volume (Metric.closedBall s r) ≤ ENNReal.ofReal (2 * r) := fun s _ ↦ by
    rw [AddCircle.volume_closedBall (1 : ℝ) r]
    exact ENNReal.ofReal_le_ofReal (min_le_right 1 (2 * r))
  have hsum_le : (∑ s ∈ S, MeasureTheory.volume (Metric.closedBall s r)) ≤
      (S.card : ENNReal) * ENNReal.ofReal (2 * r) := by
    calc (∑ s ∈ S, MeasureTheory.volume (Metric.closedBall s r))
        ≤ ∑ _ ∈ S, ENNReal.ofReal (2 * r) := Finset.sum_le_sum hball_le
      _ = (S.card : ENNReal) * ENNReal.ofReal (2 * r) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have h1_le : (1 : ENNReal) ≤ ENNReal.ofReal ((S.card : ℝ) * (2 * r)) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    exact hmeas_le.trans hsum_le
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg _) (by linarith))).mp
    (by simpa using h1_le)

/-- The $j$-th base-$(-2)$ circle generator $(-2)^{-(j+1)} \in \mathbb{R}/\mathbb{Z}$
(`RRZ.tex` line 331: $F(m) = \{(-2)^{-j} \mid 1 \le j \le m\}$). -/
noncomputable def negTwoCircleGen (j : ℕ) : UnitAddCircle :=
  ((((-2 : ℝ) ^ (-(j + 1 : ℤ))) : ℝ) : UnitAddCircle)

lemma negTwoCircleGen_def (j : ℕ) :
    negTwoCircleGen j = ((((-2 : ℝ) ^ (-(j + 1 : ℤ))) : ℝ) : UnitAddCircle) := rfl

/-- The base-$(-2)$ generating family $F(m) : \mathrm{Fin}\,m \to U(1)_\lambda(1_+)$ of length $m$.
-/
noncomputable def negTwoCircleGenFamily (r : ℝ) (hr : 0 ≤ r) (m : ℕ) :
    Fin m → (unitCircleSModule r hr).obj 1 :=
  fun j (_ : Fin 1) ↦ negTwoCircleGen j.1

private lemma abs_negTwo_pow_sub_ne_zero {a b : ℕ} (hba : b < a) :
    (-2 : ℤ) ^ a - (-2 : ℤ) ^ b ≠ 0 := by
  intro heq
  have h1 : (-2 : ℤ) ^ a = (-2 : ℤ) ^ b := sub_eq_zero.mp heq
  exact absurd (negTwoPow_injective h1) (by omega)

private lemma abs_negTwo_pow_sub_lt_two_pow {a b m : ℕ} (hba : b < a) (ham : a < m) :
    |(-2 : ℤ) ^ a - (-2 : ℤ) ^ b| < (2 : ℤ) ^ m := by
  have habs_a : |(-2 : ℤ) ^ a| = (2 : ℤ) ^ a := by
    rw [abs_pow, show |(-2 : ℤ)| = 2 by norm_num]
  have habs_b : |(-2 : ℤ) ^ b| = (2 : ℤ) ^ b := by
    rw [abs_pow, show |(-2 : ℤ)| = 2 by norm_num]
  have hpa : (2 : ℤ) ^ a ≤ (2 : ℤ) ^ (m - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hpb : (2 : ℤ) ^ b ≤ (2 : ℤ) ^ (m - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hm2 : (2 : ℤ) ^ m = 2 * (2 : ℤ) ^ (m - 1) := by
    have hm1 : m - 1 + 1 = m := by omega
    conv_lhs => rw [← hm1, pow_succ, mul_comm]
  calc |(-2 : ℤ) ^ a - (-2 : ℤ) ^ b|
      ≤ |(-2 : ℤ) ^ a| + |(-2 : ℤ) ^ b| := abs_sub _ _
    _ = (2 : ℤ) ^ a + (2 : ℤ) ^ b := by rw [habs_a, habs_b]
    _ < (2 : ℤ) ^ m := by
        have hlt : (2 : ℤ) ^ b < (2 : ℤ) ^ a := pow_lt_pow_right₀ (by norm_num) hba
        omega

/-- Any two distinct generators in $F(m)$ lie at circle distance at least $2^{-m}$. -/
theorem dist_negTwoCircleGen_ge {m j₁ j₂ : ℕ} (hj₁ : j₁ < m) (hj₂ : j₂ < m) (hne : j₁ ≠ j₂) :
    (2 : ℝ) ^ (-(m : ℤ)) ≤ dist (negTwoCircleGen j₁) (negTwoCircleGen j₂) := by
  suffices h : ∀ {a b : ℕ}, a < b → b < m →
      (2 : ℝ) ^ (-(m : ℤ)) ≤ dist (negTwoCircleGen a) (negTwoCircleGen b) by
    rcases Nat.lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · exact h hlt hj₂
    · exact absurd rfl hne
    · rw [dist_comm]; exact h hgt hj₁
  intro a b hab hbm
  let t : ℝ := (-2 : ℝ) ^ (-(a + 1 : ℤ)) - (-2 : ℝ) ^ (-(b + 1 : ℤ))
  have hcoe : dist (negTwoCircleGen a) (negTwoCircleGen b) = ‖(t : UnitAddCircle)‖ := by
    rw [dist_eq_norm, negTwoCircleGen_def, negTwoCircleGen_def, ← AddCircle.coe_sub]
  simp only [hcoe, AddCircle.norm_eq' (1 : ℝ) zero_lt_one, inv_one, one_mul]
  let k : ℤ := round t
  have hk_ne : (-2 : ℤ) ^ m * k ≠ (-2 : ℤ) ^ (m - 1 - a) - (-2 : ℤ) ^ (m - 1 - b) := by
    intro heq
    have hdvd : (2 : ℤ) ^ m ∣ (-2 : ℤ) ^ (m - 1 - a) - (-2 : ℤ) ^ (m - 1 - b) := by
      have hpow_abs : (-2 : ℤ) ^ m = (-1 : ℤ) ^ m * (2 : ℤ) ^ m := by
        rw [← mul_pow]; norm_num
      exact ⟨(-1 : ℤ) ^ m * k, by rw [← heq, hpow_abs]; ring⟩
    have hpos : (0 : ℤ) < |(-2 : ℤ) ^ (m - 1 - a) - (-2 : ℤ) ^ (m - 1 - b)| :=
      abs_pos.mpr (abs_negTwo_pow_sub_ne_zero (a := m - 1 - a) (b := m - 1 - b) (by omega))
    have hdvd_abs : (2 : ℤ) ^ m ∣ |(-2 : ℤ) ^ (m - 1 - a) - (-2 : ℤ) ^ (m - 1 - b)| := by
      cases abs_choice ((-2 : ℤ) ^ (m - 1 - a) - (-2 : ℤ) ^ (m - 1 - b)) with
      | inl h => rw [h]; exact hdvd
      | inr h => rw [h]; exact dvd_neg.mpr hdvd
    have hle := Int.le_of_dvd hpos hdvd_abs
    have hlt := abs_negTwo_pow_sub_lt_two_pow (a := m - 1 - a) (b := m - 1 - b) (m := m)
      (by omega) (by omega)
    omega
  have hint_eq : (-2 : ℝ) ^ (m : ℤ) * (t - k) =
      (((-2 : ℤ) ^ (m - 1 - a) - (-2 : ℤ) ^ (m - 1 - b) - (-2 : ℤ) ^ m * k : ℤ) : ℝ) := by
    dsimp only [t]
    rw [mul_sub, mul_sub, ← zpow_add₀ (by norm_num : (-2 : ℝ) ≠ 0),
      ← zpow_add₀ (by norm_num : (-2 : ℝ) ≠ 0)]
    have he₁ : (m : ℤ) + -(a + 1 : ℤ) = ((m - 1 - a : ℕ) : ℤ) := by omega
    have he₂ : (m : ℤ) + -(b + 1 : ℤ) = ((m - 1 - b : ℕ) : ℤ) := by omega
    rw [he₁, he₂, zpow_natCast, zpow_natCast, zpow_natCast]
    push_cast; ring
  have hge1 : (1 : ℝ) ≤ |(-2 : ℝ) ^ (m : ℤ) * (t - k)| := by
    rw [hint_eq, ← Int.cast_abs]
    have hne0 : (-2 : ℤ) ^ (m - 1 - a) - (-2 : ℤ) ^ (m - 1 - b) - (-2 : ℤ) ^ m * k ≠ 0 :=
      sub_ne_zero.mpr (Ne.symm hk_ne)
    have habs1 : (1 : ℤ) ≤ |(-2 : ℤ) ^ (m - 1 - a) - (-2 : ℤ) ^ (m - 1 - b) - (-2 : ℤ) ^ m * k| :=
      Int.one_le_abs hne0
    exact_mod_cast habs1
  rw [abs_mul, abs_zpow, show |(-2 : ℝ)| = 2 by norm_num] at hge1
  rw [zpow_neg, inv_le_iff_one_le_mul₀ (by positivity)]
  have hcomm : |t - (k : ℝ)| * (2 : ℝ) ^ (m : ℤ) = (2 : ℝ) ^ (m : ℤ) * |t - (k : ℝ)| := mul_comm _ _
  linarith

private lemma norm_unitAddCircle_coe_le_abs (t : ℝ) : ‖(t : UnitAddCircle)‖ ≤ |t| := by
  simp only [AddCircle.norm_eq' (1 : ℝ) zero_lt_one, inv_one, one_mul]
  by_cases ht : |t| < 1 / 2
  · have hrt : round t = 0 := round_eq_zero_iff.mpr
      ⟨by linarith [(abs_lt.mp ht).1], by linarith [(abs_lt.mp ht).2]⟩
    simp [hrt]
  · push Not at ht
    exact (abs_sub_round t).trans ht

private lemma dist_unitAddCircle_coe_le_abs (a b : ℝ) :
    dist (a : UnitAddCircle) (b : UnitAddCircle) ≤ |a - b| := by
  rw [dist_eq_norm, ← AddCircle.coe_sub]
  exact norm_unitAddCircle_coe_le_abs (a - b)

private lemma negTwoCircleSum_eq_coe_mul_negTwoSum (m : ℕ) (β : Fin m → Bool) :
    (∑ j : Fin m, if β (Fin.rev j) then negTwoCircleGen j.1 else 0) =
      (((-2 : ℝ) ^ (-(m : ℤ)) * (negTwoSum m β : ℝ)) : UnitAddCircle) := by
  have hsum_rev : (negTwoSum m β : ℝ) =
      ∑ j : Fin m, if β (Fin.rev j) then (((-2 : ℤ) ^ (Fin.rev j).1 : ℤ) : ℝ) else 0 := by
    rw [negTwoSum_def, Int.cast_sum]
    refine (Fintype.sum_bijective Fin.rev Fin.rev_bijective _ _ fun j ↦ ?_).symm
    cases β (Fin.rev j) <;> simp
  have hmul : (-2 : ℝ) ^ (-(m : ℤ)) * (negTwoSum m β : ℝ) =
      ∑ j : Fin m, if β (Fin.rev j) then (-2 : ℝ) ^ (-(j.1 + 1 : ℤ)) else 0 := by
    rw [hsum_rev, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    cases β (Fin.rev j)
    · simp
    · simp only [↓reduceIte, Int.cast_pow, Int.cast_neg, Int.cast_ofNat]
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (-2 : ℝ) ≠ 0), Fin.val_rev]
      congr 1
      omega
  rw [hmul, QuotientAddGroup.mk_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  cases β (Fin.rev j) <;> simp [negTwoCircleGen_def]

/-- Base-$(-2)$ circle approximation (`RRZ.tex` lines 332--338): for $m \ge 1$, every point of
$U(1)$ lies within distance $2^{-m-1}$ of a $\{0, 1\}$-sum of
$F(m) = \{(-2)^{-1}, \dots, (-2)^{-m}\}$. -/
theorem exists_negTwoCircleSum_dist_le {m : ℕ} (hm : 1 ≤ m) (y : UnitAddCircle) :
    ∃ α : Fin m → Bool,
      dist y (∑ j : Fin m, if α j then negTwoCircleGen j.1 else 0) ≤ (2 : ℝ) ^ (-(m : ℤ) - 1) := by
  let L : ℝ := min ((-2 : ℝ) ^ (-(m : ℤ)) * (negTwoLower m : ℝ))
    ((-2 : ℝ) ^ (-(m : ℤ)) * ((negTwoLower m : ℝ) + (2 : ℝ) ^ m))
  let x : ℝ := (AddCircle.equivIco (1 : ℝ) L y).1
  have hx_coe : (x : UnitAddCircle) = y := AddCircle.coe_equivIco
  have hx_mem : x ∈ Set.Ico L (L + 1) := (AddCircle.equivIco (1 : ℝ) L y).2
  let u : ℝ := (-2 : ℝ) ^ (m : ℤ) * x
  have hu_bounds : (negTwoLower m : ℝ) ≤ u ∧ u ≤ (negTwoLower m : ℝ) + (2 : ℝ) ^ m := by
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hpow_val : (-2 : ℝ) ^ ((k + k : ℕ) : ℤ) = (2 : ℝ) ^ (k + k) := by
        rw [zpow_natCast, show k + k = 2 * k by omega, pow_mul, pow_mul]; norm_num
      have hpow_pos : (0 : ℝ) < (-2 : ℝ) ^ ((k + k : ℕ) : ℤ) := by
        rw [hpow_val]; positivity
      have hinv_pos : (0 : ℝ) < (-2 : ℝ) ^ (-((k + k : ℕ) : ℤ)) := by
        rw [zpow_neg, hpow_val]; positivity
      have hL_eq :
          L = (-2 : ℝ) ^ (-((k + k : ℕ) : ℤ)) * (negTwoLower (k + k) : ℝ) := by
        apply min_eq_left
        have h2nn : (0 : ℝ) ≤ (2 : ℝ) ^ (k + k) := by positivity
        exact mul_le_mul_of_nonneg_left (by linarith) hinv_pos.le
      have hprod : (-2 : ℝ) ^ ((k + k : ℕ) : ℤ) * L = (negTwoLower (k + k) : ℝ) := by
        rw [hL_eq, ← mul_assoc, ← zpow_add₀ (by norm_num : (-2 : ℝ) ≠ 0), add_neg_cancel,
          zpow_zero, one_mul]
      have h1 : (-2 : ℝ) ^ ((k + k : ℕ) : ℤ) * L ≤ u :=
        mul_le_mul_of_nonneg_left hx_mem.1 hpow_pos.le
      have h2 : u ≤ (-2 : ℝ) ^ ((k + k : ℕ) : ℤ) * (L + 1) :=
        mul_le_mul_of_nonneg_left hx_mem.2.le hpow_pos.le
      rw [hprod] at h1
      rw [mul_add, mul_one, hprod, hpow_val] at h2
      exact ⟨h1, h2⟩
    · have hpow_val : (-2 : ℝ) ^ ((2 * k + 1 : ℕ) : ℤ) = -((2 : ℝ) ^ (2 * k + 1)) := by
        rw [zpow_natCast, pow_succ, pow_succ, pow_mul, pow_mul]; norm_num
      have hpow_neg : (-2 : ℝ) ^ ((2 * k + 1 : ℕ) : ℤ) < 0 := by
        rw [hpow_val]; linarith [show (0 : ℝ) < (2 : ℝ) ^ (2 * k + 1) by positivity]
      have hinv_neg : (-2 : ℝ) ^ (-((2 * k + 1 : ℕ) : ℤ)) < 0 := by
        rw [zpow_neg, hpow_val, inv_neg, neg_lt_zero]; positivity
      have hL_eq : L = (-2 : ℝ) ^ (-((2 * k + 1 : ℕ) : ℤ)) *
          ((negTwoLower (2 * k + 1) : ℝ) + (2 : ℝ) ^ (2 * k + 1)) := by
        apply min_eq_right
        have h2nn : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * k + 1) := by positivity
        exact mul_le_mul_of_nonpos_left (by linarith) hinv_neg.le
      have hprod : (-2 : ℝ) ^ ((2 * k + 1 : ℕ) : ℤ) * L =
          (negTwoLower (2 * k + 1) : ℝ) + (2 : ℝ) ^ (2 * k + 1) := by
        rw [hL_eq, ← mul_assoc, ← zpow_add₀ (by norm_num : (-2 : ℝ) ≠ 0), add_neg_cancel,
          zpow_zero, one_mul]
      have h1 : (-2 : ℝ) ^ ((2 * k + 1 : ℕ) : ℤ) * (L + 1) ≤ u :=
        mul_le_mul_of_nonpos_left hx_mem.2.le hpow_neg.le
      have h2 : u ≤ (-2 : ℝ) ^ ((2 * k + 1 : ℕ) : ℤ) * L :=
        mul_le_mul_of_nonpos_left hx_mem.1 hpow_neg.le
      rw [mul_add, mul_one, hprod, hpow_val] at h1
      rw [hprod] at h2
      exact ⟨by linarith, h2⟩
  let q : ℤ := round u
  have hround_u : |u - (q : ℝ)| ≤ 1 / 2 := abs_sub_round u
  have hq_low : negTwoLower m ≤ q := by
    have hlt : ((negTwoLower m - 1 : ℤ) : ℝ) < (q : ℝ) := by
      push_cast; linarith [(abs_le.mp hround_u).2, hu_bounds.1]
    have hltZ := Int.cast_lt.mp hlt
    omega
  have hq_high : q ≤ negTwoLower m + (2 : ℤ) ^ m := by
    have hlt : (q : ℝ) < ((negTwoLower m + (2 : ℤ) ^ m + 1 : ℤ) : ℝ) := by
      push_cast; linarith [(abs_le.mp hround_u).1, hu_bounds.2]
    have hltZ := Int.cast_lt.mp hlt
    omega
  have hbeta : ∃ β : Fin m → Bool,
      (((-2 : ℝ) ^ (-(m : ℤ)) * (negTwoSum m β : ℝ)) : UnitAddCircle) =
        (((-2 : ℝ) ^ (-(m : ℤ)) * (q : ℝ)) : UnitAddCircle) := by
    by_cases hq_top : q = negTwoLower m + (2 : ℤ) ^ m
    · have hlow_mem : negTwoLower m ∈ negTwoDelta m := by
        rw [mem_negTwoDelta_iff]
        have hpow1 : (1 : ℤ) ≤ (2 : ℤ) ^ m := one_le_pow₀ (by norm_num)
        omega
      obtain ⟨β, hβ⟩ := exists_negTwoSum_eq_of_mem_negTwoDelta m hlow_mem
      refine ⟨β, ?_⟩
      rw [hβ, hq_top, Int.cast_add, Int.cast_pow, Int.cast_ofNat, mul_add]
      have hstep : (-2 : ℝ) ^ (-(m : ℤ)) * (2 : ℝ) ^ m = ((((-1 : ℤ) ^ m : ℤ) : ℝ)) := by
        have h2 : (2 : ℝ) ^ m = (-1 : ℝ) ^ m * (-2 : ℝ) ^ (m : ℤ) := by
          rw [zpow_natCast, ← mul_pow]; norm_num
        rw [h2, mul_left_comm, ← zpow_add₀ (by norm_num : (-2 : ℝ) ≠ 0), neg_add_cancel,
          zpow_zero, mul_one]
        push_cast; ring
      have hzero : ((((-1 : ℤ) ^ m : ℤ) : ℝ) : UnitAddCircle) = 0 :=
        (QuotientAddGroup.eq_zero_iff ((((-1 : ℤ) ^ m : ℤ) : ℝ))).mpr ⟨(-1 : ℤ) ^ m, by simp⟩
      rw [hstep, AddCircle.coe_add, hzero, add_zero]
    · have hq_mem : q ∈ negTwoDelta m := by
        rw [mem_negTwoDelta_iff]
        omega
      obtain ⟨β, hβ⟩ := exists_negTwoSum_eq_of_mem_negTwoDelta m hq_mem
      exact ⟨β, by rw [hβ]⟩
  obtain ⟨β, hβ_eq⟩ := hbeta
  refine ⟨fun j ↦ β (Fin.rev j), ?_⟩
  rw [negTwoCircleSum_eq_coe_mul_negTwoSum, hβ_eq, ← hx_coe]
  refine (dist_unitAddCircle_coe_le_abs x ((-2 : ℝ) ^ (-(m : ℤ)) * (q : ℝ))).trans ?_
  have hdiff : x - (-2 : ℝ) ^ (-(m : ℤ)) * (q : ℝ) =
      (-2 : ℝ) ^ (-(m : ℤ)) * (u - (q : ℝ)) := by
    dsimp only [u]
    rw [mul_sub, ← mul_assoc, ← zpow_add₀ (by norm_num : (-2 : ℝ) ≠ 0), neg_add_cancel,
      zpow_zero, one_mul]
  rw [hdiff, abs_mul, abs_zpow, show |(-2 : ℝ)| = 2 by norm_num]
  have h2_pos : (0 : ℝ) ≤ (2 : ℝ) ^ (-(m : ℤ)) := by positivity
  calc (2 : ℝ) ^ (-(m : ℤ)) * |u - (q : ℝ)|
      ≤ (2 : ℝ) ^ (-(m : ℤ)) * (1 / 2) := mul_le_mul_of_nonneg_left hround_u h2_pos
    _ = (2 : ℝ) ^ (-(m : ℤ) - 1) := by
        rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℤ) by norm_num,
          ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        ring_nf

/-- For $2^{-m-1} \le \lambda < 2^{-m}$ ($m \ge 1$), the base-$(-2)$ family
$F(m) = \{(-2)^{-1}, \dots, (-2)^{-m}\}$ is an $\mathbb{S}$-generating family of $U(1)_\lambda$
(`RRZ.tex` line 331). -/
theorem isSGeneratingFamily_negTwoCircleGenFamily {r : ℝ} (hr : 0 ≤ r) {m : ℕ} (hm : 1 ≤ m)
    (hlow : (2 : ℝ) ^ (-(m : ℤ) - 1) ≤ r) (hhigh : r < (2 : ℝ) ^ (-(m : ℤ))) :
    IsSGeneratingFamily (unitCircleSModule r hr) (negTwoCircleGenFamily r hr m) := by
  refine ⟨fun i j hij hrel ↦ ?_, fun x ↦ ?_⟩
  · rw [unitCircleSModule_rel_one_iff] at hrel
    have hdist := dist_negTwoCircleGen_ge i.2 j.2 (Fin.val_ne_of_ne hij)
    have hrel' : dist (negTwoCircleGen i.1) (negTwoCircleGen j.1) ≤ r := hrel
    linarith
  · obtain ⟨α, hdist⟩ := exists_negTwoCircleSum_dist_le hm (x 0)
    let y : (unitCircleSModule r hr).obj 1 :=
      fun _ ↦ ∑ j : Fin m, if α j then negTwoCircleGen j.1 else 0
    refine ⟨α, y, ?_, ?_⟩
    · rw [unitCircleSModule_isPartialSum_iff]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      cases α j <;> rfl
    · rw [unitCircleSModule_rel_one_iff r hr x y]
      exact hdist.trans hlow

/-- **Proposition 4.2(i) (`\label{caseh1}`, `\eqref{dimh1}`)**: when $\lambda \ge \frac{1}{2}$,
$\dim_{\mathbb{S}} U(1)_\lambda = 0$. -/
theorem sDim_unitCircleSModule_of_half_le {r : ℝ} (hr : 0 ≤ r) (hr_half : 1 / 2 ≤ r) :
    sDim (unitCircleSModule r hr) = 0 := by
  rw [sDim_zero_iff]
  intro x
  rw [unitCircleSModule_rel_one_iff]
  have hzero : ((unitCircleSModule r hr).zero 1 : Fin 1 → UnitAddCircle) 0 = 0 := rfl
  rw [hzero, dist_zero_right]
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (x 0)
  simp only [← ht, AddCircle.norm_eq' (1 : ℝ) zero_lt_one, inv_one, one_mul]
  exact (abs_sub_round t).trans hr_half

/-- **Proposition 4.2(ii) (`\label{caseh1}`, `\eqref{dimh1}`)**: when
$2^{-m-1} \le \lambda < 2^{-m}$ with $m \ge 1$, $\dim_{\mathbb{S}} U(1)_\lambda = m$. -/
theorem sDim_unitCircleSModule_of_dyadic_bounds {r : ℝ} (hr : 0 ≤ r) {m : ℕ} (hm : 1 ≤ m)
    (hlow : (2 : ℝ) ^ (-(m : ℤ) - 1) ≤ r) (hhigh : r < (2 : ℝ) ^ (-(m : ℤ))) :
    sDim (unitCircleSModule r hr) = m := by
  classical
  refine le_antisymm
    (sDim_le_of_isSGeneratingFamily (isSGeneratingFamily_negTwoCircleGenFamily hr hm hlow hhigh)) ?_
  rw [le_sDim_iff]
  intro k hk
  rw [hasSGeneratingDim_iff_finset] at hk
  obtain ⟨F, rfl, _, hcov⟩ := hk
  let S : Finset UnitAddCircle := F.powerset.image (fun Z ↦ ∑ b ∈ Z, b 0)
  have hScard : S.card ≤ 2 ^ F.card :=
    (Finset.card_image_le).trans (by rw [Finset.card_powerset])
  have hS_cov : ∀ u : UnitAddCircle, ∃ s ∈ S, dist u s ≤ r := by
    intro u
    let ux : (unitCircleSModule r hr).obj 1 := fun _ ↦ u
    obtain ⟨e, α, y, hsum, hrel⟩ := hcov ux
    rw [unitCircleSModule_rel_one_iff r hr ux y] at hrel
    rw [unitCircleSModule_isPartialSum_iff] at hsum
    let Z : Finset ((unitCircleSModule r hr).obj 1) :=
      (Finset.univ.filter (fun b : F ↦ α b = true)).map (Function.Embedding.subtype _)
    have hZ_sub : Z ⊆ F := by
      intro x hx
      obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp hx
      exact b.2
    have hy_sumZ : y 0 = ∑ b ∈ Z, b 0 := by
      rw [hsum, Finset.sum_map, Function.Embedding.coe_subtype, Finset.sum_filter,
        ← Fintype.sum_equiv e
          (fun i ↦ (if α (e i) = true then (e i).1 else (unitCircleSModule r hr).zero 1) 0)
          (fun b : F ↦ if α b = true then b.1 0 else 0)
          (fun i ↦ by cases α (e i) <;> rfl)]
    refine ⟨y 0,
      Finset.mem_image.mpr ⟨Z, Finset.mem_powerset.mpr hZ_sub, hy_sumZ.symm⟩, hrel⟩
  have hvol := one_le_card_mul_two_mul_of_closedBall_cover hr hS_cov
  have hScard_R : (S.card : ℝ) ≤ (2 : ℝ) ^ F.card := by exact_mod_cast hScard
  have h2r : 2 * r < (2 : ℝ) ^ (-(m : ℤ) + 1) := by
    calc 2 * r < 2 * (2 : ℝ) ^ (-(m : ℤ)) := mul_lt_mul_of_pos_left hhigh (by norm_num)
      _ = (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (-(m : ℤ)) := by norm_num
      _ = (2 : ℝ) ^ (-(m : ℤ) + 1) := by
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring_nf
  have hlt : (1 : ℝ) < (2 : ℝ) ^ ((F.card : ℤ) - m + 1) := by
    calc (1 : ℝ) ≤ (S.card : ℝ) * (2 * r) := hvol
      _ ≤ (2 : ℝ) ^ F.card * (2 * r) := mul_le_mul_of_nonneg_right hScard_R (by positivity)
      _ < (2 : ℝ) ^ F.card * (2 : ℝ) ^ (-(m : ℤ) + 1) :=
          mul_lt_mul_of_pos_left h2r (by positivity)
      _ = (2 : ℝ) ^ ((F.card : ℤ) - m + 1) := by
          rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          ring_nf
  have hexp_pos : (0 : ℤ) < (F.card : ℤ) - m + 1 := by
    by_contra hle0
    push Not at hle0
    have hpow_le1 : (2 : ℝ) ^ ((F.card : ℤ) - m + 1) ≤ (2 : ℝ) ^ (0 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) hle0
    rw [zpow_zero] at hpow_le1
    linarith
  exact_mod_cast (show m ≤ F.card by omega)

/-- **Proposition 4.2 (`\label{caseh1}`, `\eqref{dimh1}`, unified dyadic form)**: for every
$m \in \mathbb{N}$ and $2^{-m-1} \le \lambda < 2^{-m}$, $\dim_{\mathbb{S}} U(1)_\lambda = m$. -/
theorem sDim_unitCircleSModule_of_dyadic_bounds' {r : ℝ} (hr : 0 ≤ r) {m : ℕ}
    (hlow : (2 : ℝ) ^ (-(m : ℤ) - 1) ≤ r) (hhigh : r < (2 : ℝ) ^ (-(m : ℤ))) :
    sDim (unitCircleSModule r hr) = m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hr_half : 1 / 2 ≤ r := by simpa using hlow
    simpa using sDim_unitCircleSModule_of_half_le hr hr_half
  · exact sDim_unitCircleSModule_of_dyadic_bounds hr hm hlow hhigh

/-- **Proposition 4.2 (`\label{caseh1}`, `\eqref{dimh1}`, closed formula)**: for every
$\lambda > 0$,
$$\dim_{\mathbb{S}} U(1)_\lambda = \begin{cases}
  0 & \text{if } \lambda \ge \frac{1}{2}, \\
  \lceil -\log_2 \lambda \rceil - 1 & \text{if } 0 < \lambda < \frac{1}{2}.
\end{cases}$$ -/
theorem sDim_unitCircleSModule {r : ℝ} (hr : 0 < r) :
    sDim (unitCircleSModule r hr.le) =
      if 1 / 2 ≤ r then 0 else ((((-⌊Real.logb 2 r⌋).toNat - 1 : ℕ) : ENat)) := by
  by_cases hr_half : 1 / 2 ≤ r
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hr_half h]
    exact sDim_unitCircleSModule_of_half_le hr.le hr_half
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr_half]
    push Not at hr_half
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogb_lt : Real.logb 2 r < -1 := by
      rw [Real.logb, div_lt_iff₀ hlog2]
      have hlogr : Real.log r < Real.log (1 / 2) := Real.log_lt_log hr hr_half
      have hlog_half : Real.log (1 / 2) = -Real.log 2 := by
        rw [one_div, Real.log_inv]
      linarith
    have hfl_lt : ⌊Real.logb 2 r⌋ ≤ -2 := by
      have h1 : ⌊Real.logb 2 r⌋ < -1 := Int.floor_lt.mpr (by exact_mod_cast hlogb_lt)
      omega
    have htoNat_eq : ((-⌊Real.logb 2 r⌋).toNat : ℤ) = -⌊Real.logb 2 r⌋ :=
      Int.toNat_of_nonneg (by omega)
    set m : ℕ := (-⌊Real.logb 2 r⌋).toNat - 1
    have hm1 : 1 ≤ m := by omega
    have hm_cast : (m : ℤ) = -⌊Real.logb 2 r⌋ - 1 := by omega
    have hfl_bounds : (-((m : ℝ) + 1)) ≤ Real.logb 2 r ∧ Real.logb 2 r < -(m : ℝ) := by
      have hfl1 := Int.floor_le (Real.logb 2 r)
      have hfl2 := Int.lt_floor_add_one (Real.logb 2 r)
      have hfl_eq : (⌊Real.logb 2 r⌋ : ℝ) = -((m : ℝ) + 1) := by
        have hZ : ⌊Real.logb 2 r⌋ = -((m : ℤ) + 1) := by omega
        exact_mod_cast hZ
      rw [hfl_eq] at hfl1 hfl2
      exact ⟨by linarith, by linarith⟩
    have hr_eq : r = (2 : ℝ) ^ (Real.logb 2 r) :=
      (Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hr).symm
    have hlow : (2 : ℝ) ^ (-(m : ℤ) - 1) ≤ r := by
      rw [hr_eq, ← Real.rpow_intCast (2 : ℝ)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ?_
      push_cast
      linarith [hfl_bounds.1]
    have hhigh : r < (2 : ℝ) ^ (-(m : ℤ)) := by
      rw [hr_eq, ← Real.rpow_intCast (2 : ℝ)]
      refine Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) ?_
      push_cast
      exact hfl_bounds.2
    exact sDim_unitCircleSModule_of_dyadic_bounds hr.le hm1 hlow hhigh

/-- Exponential specialization of Proposition 4.2 (`RRZ.tex` line 350): for $d < -\log 2$,
$\dim_{\mathbb{S}} U(1)_{e^d} = -1 - \lfloor d / \log 2 \rfloor$. -/
theorem sDim_unitCircleSModule_exp_of_lt_neg_log_two {d : ℝ} (hd : d < -Real.log 2) :
    sDim (unitCircleSModule (Real.exp d) (Real.exp_pos d).le) =
      ((((-⌊d / Real.log 2⌋ - 1).toNat : ℕ) : ENat)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hexp_lt : Real.exp d < 1 / 2 := by
    calc Real.exp d < Real.exp (-Real.log 2) := Real.exp_lt_exp.mpr hd
      _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  have hlogb_eq : Real.logb 2 (Real.exp d) = d / Real.log 2 := by
    rw [Real.logb, Real.log_exp]
  rw [sDim_unitCircleSModule (Real.exp_pos d),
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hexp_lt), hlogb_eq]
  congr 1
  have hdiv_lt : d / Real.log 2 < -1 := (div_lt_iff₀ hlog2).mpr (by linarith)
  have hfl_lt : ⌊d / Real.log 2⌋ ≤ -2 := by
    have h1 : ⌊d / Real.log 2⌋ < -1 := Int.floor_lt.mpr (by exact_mod_cast hdiv_lt)
    omega
  have ha : ((-⌊d / Real.log 2⌋).toNat : ℤ) = -⌊d / Real.log 2⌋ :=
    Int.toNat_of_nonneg (by omega)
  have hb : ((-⌊d / Real.log 2⌋ - 1).toNat : ℤ) = -⌊d / Real.log 2⌋ - 1 :=
    Int.toNat_of_nonneg (by omega)
  omega

end UnitCircleDim

/-! ### Section 4: Adelic Quotient
$\mathbb{A}_{\mathbb{Q}} / (\mathbb{Q} + \mathcal{O}_{\mathbb{A}}(D)) \cong U(1)$ and
$H^1_{\mathbb{S}}(D)$ -/

section AdelicFirstCohomology

/-- Canonical ring isomorphism identifying the archimedean completion $\mathbb{Q}_\infty$ with
$\mathbb{R}$. -/
noncomputable def ratInfToReal : Rat.infinitePlace.Completion ≃+* ℝ :=
  InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace

lemma exists_rat_sub_mem_finiteAdeleBall (D : NumberField.ArakelovDivisor ℚ)
    (af : FiniteAdeleRing (𝓞 ℚ) ℚ) :
    ∃ x : ℚ, af - algebraMap ℚ (FiniteAdeleRing (𝓞 ℚ) ℚ) x ∈ finiteAdeleBall D := by
  obtain ⟨x₀, hx₀⟩ := FiniteAdeleRing.exists_forall_sub_algebraMap_mem_adicCompletionIntegers
    (af * algebraMap ℚ (FiniteAdeleRing (𝓞 ℚ) ℚ) (ratScale D)⁻¹)
  refine ⟨x₀ * ratScale D, fun p ↦ ?_⟩
  rw [valuation_le_exp_finPart_iff_mul_inv_mem_integers]
  have hsub : (af - algebraMap ℚ (FiniteAdeleRing (𝓞 ℚ) ℚ) (x₀ * ratScale D)) p *
      algebraMap ℚ (p.adicCompletion ℚ) (ratScale D)⁻¹ =
      (af * algebraMap ℚ (FiniteAdeleRing (𝓞 ℚ) ℚ) (ratScale D)⁻¹) p -
        algebraMap ℚ (p.adicCompletion ℚ) x₀ := by
    rw [FiniteAdeleRing.sub_apply, sub_mul, FiniteAdeleRing.mul_apply]
    change af p * algebraMap ℚ (p.adicCompletion ℚ) (ratScale D)⁻¹ -
        algebraMap ℚ (p.adicCompletion ℚ) (x₀ * ratScale D) *
          algebraMap ℚ (p.adicCompletion ℚ) (ratScale D)⁻¹ =
      af p * algebraMap ℚ (p.adicCompletion ℚ) (ratScale D)⁻¹ -
        algebraMap ℚ (p.adicCompletion ℚ) x₀
    rw [map_mul, mul_assoc, ← map_mul, mul_inv_cancel₀ (ratScale_ne_zero D), map_one, mul_one]
  rw [hsub]
  exact hx₀ p

/-- Chosen rational approximation $x \in \mathbb{Q}$ to a finite adele
$a_f \in \mathbb{A}_{f,\mathbb{Q}}$ such that $a_f - x$ lies in the finite adelic $D$-ball
(strong approximation for $\mathbb{Q}$). -/
noncomputable def chooseRatApprox (D : NumberField.ArakelovDivisor ℚ)
    (af : FiniteAdeleRing (𝓞 ℚ) ℚ) : ℚ :=
  Classical.choose (exists_rat_sub_mem_finiteAdeleBall D af)

private lemma chooseRatApprox_spec (D : NumberField.ArakelovDivisor ℚ)
    (af : FiniteAdeleRing (𝓞 ℚ) ℚ) :
    af - algebraMap ℚ (FiniteAdeleRing (𝓞 ℚ) ℚ) (chooseRatApprox D af) ∈ finiteAdeleBall D :=
  Classical.choose_spec (exists_rat_sub_mem_finiteAdeleBall D af)

private lemma add_mem_finiteAdeleBall {D : NumberField.ArakelovDivisor ℚ}
    {a b : FiniteAdeleRing (𝓞 ℚ) ℚ} (ha : a ∈ finiteAdeleBall D) (hb : b ∈ finiteAdeleBall D) :
    a + b ∈ finiteAdeleBall D := fun p ↦ by
  rw [FiniteAdeleRing.add_apply]
  exact (Valuation.map_add_le_max' _ _ _).trans (max_le (ha p) (hb p))

private lemma neg_mem_finiteAdeleBall {D : NumberField.ArakelovDivisor ℚ}
    {a : FiniteAdeleRing (𝓞 ℚ) ℚ} (ha : a ∈ finiteAdeleBall D) :
    -a ∈ finiteAdeleBall D := fun p ↦ by
  change Valued.v (-(a p)) ≤ WithZero.exp (D.finPart p)
  rw [Valuation.map_neg]
  exact ha p

private lemma sub_mem_finiteAdeleBall {D : NumberField.ArakelovDivisor ℚ}
    {a b : FiniteAdeleRing (𝓞 ℚ) ℚ} (ha : a ∈ finiteAdeleBall D) (hb : b ∈ finiteAdeleBall D) :
    a - b ∈ finiteAdeleBall D := by
  rw [sub_eq_add_neg]
  exact add_mem_finiteAdeleBall ha (neg_mem_finiteAdeleBall hb)

private lemma int_coe_div_ratScale_mem_zmultiples (D : NumberField.ArakelovDivisor ℚ)
    {q : ℚ} (hq : algebraMap ℚ (FiniteAdeleRing (𝓞 ℚ) ℚ) q ∈ finiteAdeleBall D) :
    ((q : ℝ) / (ratScale D : ℝ) : UnitAddCircle) = 0 := by
  obtain ⟨n, rfl⟩ := (algebraMap_mem_finiteAdeleBall_iff D q).mp hq
  rw [Rat.cast_mul, Rat.cast_intCast,
    mul_div_cancel_right₀ _ (Rat.cast_ne_zero.mpr (ratScale_ne_zero D))]
  exact (QuotientAddGroup.eq_zero_iff (n : ℝ)).mpr ⟨n, by simp⟩

/-- Strong-approximation quotient homomorphism
$\pi_D : \mathbb{A}_{\mathbb{Q}} \twoheadrightarrow \mathbb{A}_{\mathbb{Q}} /
(\mathbb{Q} + \mathcal{O}_{\mathbb{A}}(D)) \cong U(1)$ (`RRZ.tex` line 323). -/
noncomputable def adeleToUnitCircle (D : NumberField.ArakelovDivisor ℚ) :
    NumberField.AdeleRing (𝓞 ℚ) ℚ →+ UnitAddCircle where
  toFun a :=
    (((ratInfToReal (a.1 Rat.infinitePlace) - (chooseRatApprox D a.2 : ℝ)) /
      (ratScale D : ℝ)) : UnitAddCircle)
  map_zero' := by
    have h0 : algebraMap ℚ (FiniteAdeleRing (𝓞 ℚ) ℚ) (chooseRatApprox D 0) ∈
        finiteAdeleBall D := by
      have hspec := chooseRatApprox_spec D 0
      rw [zero_sub] at hspec
      simpa using neg_mem_finiteAdeleBall hspec
    rw [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, map_zero, zero_sub, neg_div,
      AddCircle.coe_neg, int_coe_div_ratScale_mem_zmultiples D h0, neg_zero]
  map_add' a b := by
    have hdiff_ball : algebraMap ℚ (FiniteAdeleRing (𝓞 ℚ) ℚ)
        (chooseRatApprox D a.2 + chooseRatApprox D b.2 - chooseRatApprox D (a.2 + b.2)) ∈
        finiteAdeleBall D := by
      have h1 := sub_mem_finiteAdeleBall (chooseRatApprox_spec D (a.2 + b.2))
        (add_mem_finiteAdeleBall (chooseRatApprox_spec D a.2) (chooseRatApprox_spec D b.2))
      have heq :
          (a.2 + b.2 - algebraMap ℚ (FiniteAdeleRing (𝓞 ℚ) ℚ) (chooseRatApprox D (a.2 + b.2))) -
          ((a.2 - algebraMap ℚ (FiniteAdeleRing (𝓞 ℚ) ℚ) (chooseRatApprox D a.2)) +
            (b.2 - algebraMap ℚ (FiniteAdeleRing (𝓞 ℚ) ℚ) (chooseRatApprox D b.2))) =
          algebraMap ℚ (FiniteAdeleRing (𝓞 ℚ) ℚ)
            (chooseRatApprox D a.2 + chooseRatApprox D b.2 - chooseRatApprox D (a.2 + b.2)) := by
        rw [map_sub, map_add]; ring
      rwa [heq] at h1
    have hlin : (ratInfToReal ((a + b).1 Rat.infinitePlace) -
        (chooseRatApprox D (a + b).2 : ℝ)) / (ratScale D : ℝ) =
        ((ratInfToReal (a.1 Rat.infinitePlace) - (chooseRatApprox D a.2 : ℝ)) /
          (ratScale D : ℝ)) +
        ((ratInfToReal (b.1 Rat.infinitePlace) - (chooseRatApprox D b.2 : ℝ)) /
          (ratScale D : ℝ)) +
        (((chooseRatApprox D a.2 + chooseRatApprox D b.2 -
          chooseRatApprox D (a.2 + b.2) : ℚ) : ℝ) / (ratScale D : ℝ)) := by
      change (ratInfToReal (a.1 Rat.infinitePlace + b.1 Rat.infinitePlace) -
          (chooseRatApprox D (a.2 + b.2) : ℝ)) / (ratScale D : ℝ) = _
      rw [map_add, Rat.cast_sub, Rat.cast_add]
      ring
    rw [hlin, AddCircle.coe_add, AddCircle.coe_add,
      int_coe_div_ratScale_mem_zmultiples D hdiff_ball, add_zero]

/-- Surjectivity of $\pi_D : \mathbb{A}_{\mathbb{Q}} \twoheadrightarrow U(1)$. -/
theorem adeleToUnitCircle_surjective (D : NumberField.ArakelovDivisor ℚ) :
    Function.Surjective (adeleToUnitCircle D) := by
  intro u
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective u
  let a : NumberField.AdeleRing (𝓞 ℚ) ℚ :=
    (fun w ↦ if h : w = Rat.infinitePlace then
      h ▸ ratInfToReal.symm (t * (ratScale D : ℝ)) else 0, 0)
  have h0 : algebraMap ℚ (FiniteAdeleRing (𝓞 ℚ) ℚ) (chooseRatApprox D 0) ∈
      finiteAdeleBall D := by
    have hspec := chooseRatApprox_spec D 0
    rw [zero_sub] at hspec
    simpa using neg_mem_finiteAdeleBall hspec
  refine ⟨a, ?_⟩
  have h1 : a.1 Rat.infinitePlace = ratInfToReal.symm (t * (ratScale D : ℝ)) := by
    simp [a]
  change (((ratInfToReal (a.1 Rat.infinitePlace) -
      (chooseRatApprox D 0 : ℝ)) / (ratScale D : ℝ)) : UnitAddCircle) = (t : UnitAddCircle)
  rw [h1, RingEquiv.apply_symm_apply, sub_div,
    mul_div_cancel_right₀ _ (Rat.cast_ne_zero.mpr (ratScale_ne_zero D)),
    AddCircle.coe_sub, int_coe_div_ratScale_mem_zmultiples D h0, sub_zero]

/-- Choice-independence of $\pi_D : \mathbb{A}_{\mathbb{Q}} \to U(1)$: for any rational
approximation $x \in \mathbb{Q}$ with $a_f - x \in \widehat{\mathcal{O}}(D)$,
$\pi_D(a) = \frac{a_\infty - x}{r_D} \bmod \mathbb{Z}$. -/
theorem adeleToUnitCircle_eq_of_sub_mem_finiteAdeleBall
    (D : NumberField.ArakelovDivisor ℚ) (a : NumberField.AdeleRing (𝓞 ℚ) ℚ) {x : ℚ}
    (hx : a.2 - algebraMap ℚ (FiniteAdeleRing (𝓞 ℚ) ℚ) x ∈ finiteAdeleBall D) :
    adeleToUnitCircle D a =
      (((ratInfToReal (a.1 Rat.infinitePlace) - (x : ℝ)) / (ratScale D : ℝ)) : UnitAddCircle) := by
  have hdiff_ball : algebraMap ℚ (FiniteAdeleRing (𝓞 ℚ) ℚ) (x - chooseRatApprox D a.2) ∈
      finiteAdeleBall D := by
    have hsub := sub_mem_finiteAdeleBall (chooseRatApprox_spec D a.2) hx
    have heq : (a.2 - algebraMap ℚ (FiniteAdeleRing (𝓞 ℚ) ℚ) (chooseRatApprox D a.2)) -
        (a.2 - algebraMap ℚ (FiniteAdeleRing (𝓞 ℚ) ℚ) x) =
        algebraMap ℚ (FiniteAdeleRing (𝓞 ℚ) ℚ) (x - chooseRatApprox D a.2) := by
      rw [map_sub]
      ring
    rwa [heq] at hsub
  have hlin : (ratInfToReal (a.1 Rat.infinitePlace) - (chooseRatApprox D a.2 : ℝ)) /
      (ratScale D : ℝ) =
      ((ratInfToReal (a.1 Rat.infinitePlace) - (x : ℝ)) / (ratScale D : ℝ)) +
        (((x - chooseRatApprox D a.2 : ℚ) : ℝ) / (ratScale D : ℝ)) := by
    rw [Rat.cast_sub]
    ring
  change (((ratInfToReal (a.1 Rat.infinitePlace) - (chooseRatApprox D a.2 : ℝ)) /
    (ratScale D : ℝ)) : UnitAddCircle) = _
  rw [hlin, AddCircle.coe_add, int_coe_div_ratScale_mem_zmultiples D hdiff_ball, add_zero]

/-- Kernel characterization of $\pi_D : \mathbb{A}_{\mathbb{Q}} \twoheadrightarrow U(1)$:
$\pi_D(a) = 0$ if and only if $a \in \mathbb{Q} + (\{0\} \times \widehat{\mathcal{O}}(D))$. -/
theorem adeleToUnitCircle_eq_zero_iff
    (D : NumberField.ArakelovDivisor ℚ) (a : NumberField.AdeleRing (𝓞 ℚ) ℚ) :
    adeleToUnitCircle D a = 0 ↔
      ∃ q : ℚ, a.1 Rat.infinitePlace = algebraMap ℚ Rat.infinitePlace.Completion q ∧
        a.2 - algebraMap ℚ (FiniteAdeleRing (𝓞 ℚ) ℚ) q ∈ finiteAdeleBall D := by
  constructor
  · intro hzero
    let x₀ : ℚ := chooseRatApprox D a.2
    have hx₀ : a.2 - algebraMap ℚ (FiniteAdeleRing (𝓞 ℚ) ℚ) x₀ ∈ finiteAdeleBall D :=
      chooseRatApprox_spec D a.2
    have hcoe : (((ratInfToReal (a.1 Rat.infinitePlace) - (x₀ : ℝ)) /
        (ratScale D : ℝ)) : UnitAddCircle) = 0 := hzero
    obtain ⟨n, hn⟩ := (QuotientAddGroup.eq_zero_iff _).mp hcoe
    let q : ℚ := x₀ + (n : ℚ) * ratScale D
    refine ⟨q, ?_, ?_⟩
    · have hreal : ratInfToReal (a.1 Rat.infinitePlace) = (q : ℝ) := by
        have hdiv : (ratInfToReal (a.1 Rat.infinitePlace) - (x₀ : ℝ)) / (ratScale D : ℝ) =
            (n : ℝ) := by
          simpa using hn.symm
        have hr_ne : (ratScale D : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr (ratScale_ne_zero D)
        have hsub : ratInfToReal (a.1 Rat.infinitePlace) - (x₀ : ℝ) =
            (n : ℝ) * (ratScale D : ℝ) := (div_eq_iff hr_ne).mp hdiv
        dsimp only [q]
        push_cast
        linarith
      apply ratInfToReal.injective
      rw [hreal, eq_ratCast (algebraMap ℚ Rat.infinitePlace.Completion) q, map_ratCast]
    · have hfin_q : algebraMap ℚ (FiniteAdeleRing (𝓞 ℚ) ℚ) ((n : ℚ) * ratScale D) ∈
          finiteAdeleBall D :=
        (algebraMap_mem_finiteAdeleBall_iff D _).mpr ⟨n, rfl⟩
      have heq : a.2 - algebraMap ℚ (FiniteAdeleRing (𝓞 ℚ) ℚ) q =
          (a.2 - algebraMap ℚ (FiniteAdeleRing (𝓞 ℚ) ℚ) x₀) -
            algebraMap ℚ (FiniteAdeleRing (𝓞 ℚ) ℚ) ((n : ℚ) * ratScale D) := by
        dsimp only [q]
        rw [map_add]
        ring
      rw [heq]
      exact sub_mem_finiteAdeleBall hx₀ hfin_q
  · rintro ⟨q, hinf, hfin⟩
    rw [adeleToUnitCircle_eq_of_sub_mem_finiteAdeleBall D a hfin, hinf,
      eq_ratCast (algebraMap ℚ Rat.infinitePlace.Completion) q, map_ratCast, sub_self, zero_div,
      AddCircle.coe_zero]

private lemma norm_ratInfToReal (z : Rat.infinitePlace.Completion) :
    |ratInfToReal z| = ‖z‖ := by
  have hiso :
      Isometry (InfinitePlace.Completion.extensionEmbeddingOfIsReal Rat.isReal_infinitePlace) :=
    InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal Rat.isReal_infinitePlace
  have hdist := hiso.dist_eq z 0
  rw [map_zero, dist_zero_right, dist_zero_right, Real.norm_eq_abs] at hdist
  simpa [ratInfToReal] using hdist

/-- Quotient-ball characterization of $\mathbb{A}_{\mathbb{Q}} / (\mathbb{Q} +
\mathcal{O}_{\mathbb{A}}(D)) \cong U(1)$ (`RRZ.tex` line 323): an adele
$a \in \mathbb{A}_{\mathbb{Q}}$ lies in $\mathbb{Q} + \mathcal{O}_{\mathbb{A}}(D)$ if and only if
$d_{U(1)}(\pi_D(a), 0) \le e^{\deg D}$. -/
theorem mem_ratAddAdeleBox_iff (D : NumberField.ArakelovDivisor ℚ)
    (a : NumberField.AdeleRing (𝓞 ℚ) ℚ) :
    (∃ q : ℚ, a - algebraMap ℚ (NumberField.AdeleRing (𝓞 ℚ) ℚ) q ∈ adeleBox D) ↔
      dist (adeleToUnitCircle D a) 0 ≤ Real.exp D.degree := by
  let x₀ : ℚ := chooseRatApprox D a.2
  have hx₀ : a.2 - algebraMap ℚ (FiniteAdeleRing (𝓞 ℚ) ℚ) x₀ ∈ finiteAdeleBall D :=
    chooseRatApprox_spec D a.2
  let y : ℝ := (ratInfToReal (a.1 Rat.infinitePlace) - (x₀ : ℝ)) / (ratScale D : ℝ)
  have hr_pos : 0 < (ratScale D : ℝ) := Rat.cast_pos.mpr (ratScale_pos D)
  have hdist_eq : dist (adeleToUnitCircle D a) 0 = ‖(y : UnitAddCircle)‖ := by
    rw [dist_zero_right]
    rfl
  have hex_iff : (∃ q : ℚ, a - algebraMap ℚ (NumberField.AdeleRing (𝓞 ℚ) ℚ) q ∈ adeleBox D) ↔
      ∃ n : ℤ, |y + (n : ℝ)| ≤ Real.exp D.degree := by
    constructor
    · rintro ⟨q, hq⟩
      rw [mem_adeleBox_iff] at hq
      have hfin : algebraMap ℚ (FiniteAdeleRing (𝓞 ℚ) ℚ) (x₀ - q) ∈ finiteAdeleBall D := by
        have hsub := sub_mem_finiteAdeleBall hq.1 hx₀
        have heq : (a - algebraMap ℚ (NumberField.AdeleRing (𝓞 ℚ) ℚ) q).2 -
            (a.2 - algebraMap ℚ (FiniteAdeleRing (𝓞 ℚ) ℚ) x₀) =
            algebraMap ℚ (FiniteAdeleRing (𝓞 ℚ) ℚ) (x₀ - q) := by
          change (a.2 - algebraMap ℚ (FiniteAdeleRing (𝓞 ℚ) ℚ) q) -
              (a.2 - algebraMap ℚ (FiniteAdeleRing (𝓞 ℚ) ℚ) x₀) = _
          rw [map_sub]; ring
        rwa [heq] at hsub
      obtain ⟨n, hn⟩ := (algebraMap_mem_finiteAdeleBall_iff D (x₀ - q)).mp hfin
      refine ⟨n, ?_⟩
      have harch := hq.2 Rat.infinitePlace
      have hinf_eq : ratInfToReal ((a - algebraMap ℚ (NumberField.AdeleRing (𝓞 ℚ) ℚ) q).1
          Rat.infinitePlace) = (y + (n : ℝ)) * (ratScale D : ℝ) := by
        have hq_eq : (q : ℝ) = (x₀ : ℝ) - (n : ℝ) * (ratScale D : ℝ) := by
          have hq' : q = x₀ - (n : ℚ) * ratScale D := by linarith
          exact_mod_cast hq'
        change ratInfToReal (a.1 Rat.infinitePlace -
            (algebraMap ℚ (NumberField.AdeleRing (𝓞 ℚ) ℚ) q).1 Rat.infinitePlace) = _
        have hmapq : (algebraMap ℚ (NumberField.AdeleRing (𝓞 ℚ) ℚ) q).1 Rat.infinitePlace =
            (q : Rat.infinitePlace.Completion) :=
          map_ratCast (algebraMap ℚ Rat.infinitePlace.Completion) q
        rw [hmapq, map_sub, map_ratCast, hq_eq]
        dsimp only [y]
        field_simp [hr_pos.ne']
        ring
      rw [← norm_ratInfToReal, hinf_eq, abs_mul, abs_of_pos hr_pos] at harch
      have hmul : |y + (n : ℝ)| * (ratScale D : ℝ) ≤ Real.exp D.degree * (ratScale D : ℝ) := by
        calc |y + (n : ℝ)| * (ratScale D : ℝ)
            = |y + (n : ℝ)| * (ratScale D : ℝ) * Real.exp (-D.infPart Rat.infinitePlace) *
                Real.exp (D.infPart Rat.infinitePlace) := by
              rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
          _ ≤ 1 * Real.exp (D.infPart Rat.infinitePlace) :=
              mul_le_mul_of_nonneg_right harch (Real.exp_nonneg _)
          _ = Real.exp D.degree * (ratScale D : ℝ) := by
              rw [one_mul, exp_infPart_rat_eq_ratScale_mul_exp_degree, mul_comm]
      exact le_of_mul_le_mul_right hmul hr_pos
    · rintro ⟨n, hn⟩
      let q : ℚ := x₀ - (n : ℚ) * ratScale D
      refine ⟨q, ?_⟩
      rw [mem_adeleBox_iff]
      refine ⟨?_, fun w ↦ ?_⟩
      · have hfin_q : algebraMap ℚ (FiniteAdeleRing (𝓞 ℚ) ℚ) ((n : ℚ) * ratScale D) ∈
            finiteAdeleBall D :=
          (algebraMap_mem_finiteAdeleBall_iff D _).mpr ⟨n, rfl⟩
        have heq : (a - algebraMap ℚ (NumberField.AdeleRing (𝓞 ℚ) ℚ) q).2 =
            (a.2 - algebraMap ℚ (FiniteAdeleRing (𝓞 ℚ) ℚ) x₀) +
              algebraMap ℚ (FiniteAdeleRing (𝓞 ℚ) ℚ) ((n : ℚ) * ratScale D) := by
          change a.2 - algebraMap ℚ (FiniteAdeleRing (𝓞 ℚ) ℚ) (x₀ - (n : ℚ) * ratScale D) = _
          rw [map_sub]; ring
        rw [heq]
        exact add_mem_finiteAdeleBall hx₀ hfin_q
      · rw [Subsingleton.elim w Rat.infinitePlace]
        have hinf_eq : ratInfToReal ((a - algebraMap ℚ (NumberField.AdeleRing (𝓞 ℚ) ℚ) q).1
            Rat.infinitePlace) = (y + (n : ℝ)) * (ratScale D : ℝ) := by
          change ratInfToReal (a.1 Rat.infinitePlace -
              (algebraMap ℚ (NumberField.AdeleRing (𝓞 ℚ) ℚ) q).1 Rat.infinitePlace) = _
          have hmapq : (algebraMap ℚ (NumberField.AdeleRing (𝓞 ℚ) ℚ) q).1 Rat.infinitePlace =
              (q : Rat.infinitePlace.Completion) :=
            map_ratCast (algebraMap ℚ Rat.infinitePlace.Completion) q
          rw [hmapq, map_sub, map_ratCast]
          dsimp only [q, y]
          push_cast
          field_simp [hr_pos.ne']
          ring
        rw [← norm_ratInfToReal, hinf_eq, abs_mul, abs_of_pos hr_pos]
        calc |y + (n : ℝ)| * (ratScale D : ℝ) * Real.exp (-D.infPart Rat.infinitePlace)
            ≤ Real.exp D.degree * (ratScale D : ℝ) * Real.exp (-D.infPart Rat.infinitePlace) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn hr_pos.le)
                (Real.exp_nonneg _)
          _ = ((ratScale D : ℝ) * Real.exp D.degree) * Real.exp (-D.infPart Rat.infinitePlace) := by
              ring
          _ = Real.exp (D.infPart Rat.infinitePlace) * Real.exp (-D.infPart Rat.infinitePlace) := by
              rw [← exp_infPart_rat_eq_ratScale_mul_exp_degree]
          _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [hex_iff, hdist_eq]
  constructor
  · rintro ⟨n, hn⟩
    have hcoe_eq : (y : UnitAddCircle) = ((y + (n : ℝ) : ℝ) : UnitAddCircle) := by
      have hn0 : ((n : ℝ) : UnitAddCircle) = 0 :=
        (QuotientAddGroup.eq_zero_iff (n : ℝ)).mpr ⟨n, by simp⟩
      rw [AddCircle.coe_add, hn0, add_zero]
    rw [hcoe_eq]
    exact (norm_unitAddCircle_coe_le_abs (y + (n : ℝ))).trans hn
  · intro hdist
    refine ⟨-round y, ?_⟩
    rw [AddCircle.norm_eq' (1 : ℝ) zero_lt_one, inv_one, one_mul] at hdist
    push_cast
    simpa [sub_eq_add_neg] using hdist

/-- Adelic first cohomology tolerant $\mathbb{S}$-module $H^1_{\mathbb{S}}(D)$, defined as the
pullback along $\pi_D : \mathbb{A}_{\mathbb{Q}} \twoheadrightarrow U(1)$ of
$U(1)_{e^{\deg D}}$ (`RRZ.tex` line 323). -/
noncomputable def H1SSpace (D : NumberField.ArakelovDivisor ℚ) : GammaTolerance.{0} :=
  pullbackGammaTolerance
    (unitCircleSModule (Real.exp D.degree) (Real.exp_pos D.degree).le)
    (emMap (adeleToUnitCircle D))

lemma H1SSpace_def (D : NumberField.ArakelovDivisor ℚ) :
    H1SSpace D =
      pullbackGammaTolerance
        (unitCircleSModule (Real.exp D.degree) (Real.exp_pos D.degree).le)
        (emMap (adeleToUnitCircle D)) := rfl

/-- Tolerance relation on $H^1_{\mathbb{S}}(D)(k_+)$ expressed directly in terms of
$\mathbb{Q} + \mathcal{O}_{\mathbb{A}}(D) \subset \mathbb{A}_{\mathbb{Q}}$ (`RRZ.tex` line 323):
$x \sim_k y$ if and only if for every subset $Z \subseteq k_+$,
$\sum_{j \in Z} (x_j - y_j) \in \mathbb{Q} + \mathcal{O}_{\mathbb{A}}(D)$. -/
theorem H1SSpace_rel_iff (D : NumberField.ArakelovDivisor ℚ) {k : ℕ} (x y : (H1SSpace D).obj k) :
    (H1SSpace D).Rel k x y ↔
      ∀ Z : Finset (Fin k),
        ∃ q : ℚ, (∑ j ∈ Z, (x j - y j)) - algebraMap ℚ (NumberField.AdeleRing (𝓞 ℚ) ℚ) q ∈
          adeleBox D := by
  change IsSubsetSumIn (Metric.closedBall (0 : UnitAddCircle) (Real.exp D.degree))
      (fun j : Fin k ↦ adeleToUnitCircle D (x j) - adeleToUnitCircle D (y j)) ↔ _
  rw [isSubsetSumIn_iff]
  refine forall_congr' fun Z ↦ ?_
  have hsum : (∑ j ∈ Z, (adeleToUnitCircle D (x j) - adeleToUnitCircle D (y j))) =
      adeleToUnitCircle D (∑ j ∈ Z, (x j - y j)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_sub]
  rw [hsum, Metric.mem_closedBall, mem_ratAddAdeleBox_iff]

/-- Reduction of $\dim_{\mathbb{S}} H^1_{\mathbb{S}}(D)$ to
$\dim_{\mathbb{S}} U(1)_{e^{\deg D}}$ (`RRZ.tex` line 323). -/
theorem sDim_H1SSpace_eq_unitCircle (D : NumberField.ArakelovDivisor ℚ) :
    sDim (H1SSpace D) =
      sDim (unitCircleSModule (Real.exp D.degree) (Real.exp_pos D.degree).le) := by
  refine sDim_pullback_em
    (unitCircleSModule (Real.exp D.degree) (Real.exp_pos D.degree).le)
    (Iso.refl _) (emMap (adeleToUnitCircle D)) fun y ↦ ?_
  obtain ⟨a, ha⟩ := adeleToUnitCircle_surjective D (y 0)
  refine ⟨fun _ ↦ a, funext fun r ↦ ?_⟩
  rw [Subsingleton.elim r 0]
  exact ha

/-- Finiteness of $\dim_{\mathbb{S}} H^1_{\mathbb{S}}(D)$ for every Arakelov divisor $D$ on
$\overline{\mathrm{Spec}\,\mathbb{Z}}$. -/
theorem sDim_H1SSpace_ne_top (D : NumberField.ArakelovDivisor ℚ) : sDim (H1SSpace D) ≠ ⊤ := by
  rw [sDim_H1SSpace_eq_unitCircle, sDim_unitCircleSModule (Real.exp_pos D.degree)]
  split_ifs
  · exact ENat.natCast_ne_top 0
  · exact ENat.natCast_ne_top _

end AdelicFirstCohomology

/-! ### Section 5: Non-Vacuity Witnesses -/

section Witnesses

/-- Non-vacuity witness: $\dim_{\mathbb{S}} U(1)_{1/2} = 0$. -/
theorem sDim_unitCircleSModule_half :
    sDim (unitCircleSModule (1 / 2) (by norm_num)) = 0 :=
  sDim_unitCircleSModule_of_half_le (by norm_num) le_rfl

/-- Non-vacuity witness: $\dim_{\mathbb{S}} U(1)_{1/4} = 1$, generated by $\{(-2)^{-1}\}$. -/
theorem sDim_unitCircleSModule_quarter :
    sDim (unitCircleSModule (1 / 4) (by norm_num)) = 1 := by
  have hlow : (2 : ℝ) ^ (-(1 : ℤ) - 1) ≤ (1 / 4 : ℝ) := by norm_num
  have hhigh : (1 / 4 : ℝ) < (2 : ℝ) ^ (-(1 : ℤ)) := by norm_num
  exact sDim_unitCircleSModule_of_dyadic_bounds (by norm_num) le_rfl hlow hhigh

/-- Non-vacuity witness: $\dim_{\mathbb{S}} H^1_{\mathbb{S}}(0) = 0$. -/
theorem sDim_H1SSpace_zero : sDim (H1SSpace 0) = 0 := by
  rw [sDim_H1SSpace_eq_unitCircle]
  exact sDim_unitCircleSModule_of_half_le (Real.exp_pos _).le (by simp; norm_num)

end Witnesses

end Papers.arxiv_2306_00456
