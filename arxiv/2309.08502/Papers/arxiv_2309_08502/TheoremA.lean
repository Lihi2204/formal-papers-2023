module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jitender Singh, Sanjeev Kumar,
   "Irreducibility via location of zeros", arXiv:2309.08502, https://arxiv.org/abs/2309.08502.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Polynomial.RootLocation

import TauCeti.Analysis.Polynomial.Irreducible

/-!
# Root Location and Irreducibility of $z^m - z^{m-1} - \dots - z - 1$

This module formalizes under standard Lean axioms the root-location proof of irreducibility in
$\mathbb{Z}[X]$ for the polynomial family
$$
f_m(z) = z^m - z^{m-1} - \dots - z - 1 \qquad (m \ge 2)
$$
from Section 1 of Singh and Kumar (`arXiv:2309.08502v1`).

Using the telescoping identity $(z - 1) f_m(z) = z^{m+1} - 2 z^m + 1$, the strict Bernoulli
inequality, and $2 m \le 2^m$, we show $f_m(2 - 2^{-(m-1)}) < 0 < f_m(2) = 1$, locating a real
zero $\zeta \in (2 - 2^{-(m-1)}, 2)$. Factoring $f_m(z) = (z - \zeta) g_m(z)$ over $\mathbb{R}[X]$
with explicit positive-coefficient quotient
$$
g_m(z) = z^{m-1} + \sum_{k=0}^{m-2} \left(\sum_{r=1}^{k+1} \zeta^{-r}\right) z^k,
$$
we compute the Eneström–Kakeya / Aziz–Mohammad upper ratio bound of $g_m$, prove that it is
strictly less than $1$ for $\zeta \in (2 - 2^{-(m-1)}, 2)$, deduce that $f_m$ has a unique complex
zero (counted with multiplicity) outside the open unit disk, and conclude irreducibility of $f_m$
in $\mathbb{Z}[X]$ via `Polynomial.Monic.irreducible_of_card_outer_roots_eq_one`.

## Main declarations

- `Papers.«arxiv-2309.08502».millerPoly`: the integer polynomial
  $z^m - \sum_{i=0}^{m-1} z^i \in \mathbb{Z}[X]$, together with coefficient, degree, monicity,
  evaluation, and telescoping identities.
- `Papers.«arxiv-2309.08502».aeval_millerPoly_two_sub_inv_pow_lt_zero`,
  `Papers.«arxiv-2309.08502».exists_real_root_millerPoly_mem_Ioo`: sign estimate at
  $2 - 2^{-(m-1)}$ and existence of a real zero $\zeta \in (2 - 2^{-(m-1)}, 2)$ for $m \ge 2$.
- `Papers.«arxiv-2309.08502».millerQuotient`,
  `Papers.«arxiv-2309.08502».map_millerPoly_eq_X_sub_C_mul_millerQuotient`: explicit real quotient
  polynomial $g_m(z)$ and exact factorization $f_m(z) = (z - \zeta) g_m(z)$.
- `Papers.«arxiv-2309.08502».enestromUpper_millerQuotient_eq_max`,
  `Papers.«arxiv-2309.08502».enestromUpper_millerQuotient_lt_one`,
  `Papers.«arxiv-2309.08502».norm_lt_one_of_aeval_millerQuotient_eq_zero`: Aziz–Mohammad /
  Eneström–Kakeya ratio bound confining all complex zeros of $g_m$ to the open unit disk.
- `Papers.«arxiv-2309.08502».card_outer_roots_millerPoly_eq_one`,
  `Papers.«arxiv-2309.08502».existsUnique_real_root_millerPoly_mem_Ioo`,
  `Papers.«arxiv-2309.08502».irreducible_millerPoly`: unique outer complex zero, unique real zero
  in $(2 - 2^{-(m-1)}, 2)$, and irreducibility of $f_m$ in $\mathbb{Z}[X]$ for $m \ge 2$.

## Source correspondence

- `arXiv:2309.08502v1` (`JSSK2023v4.tex`, Section 1, lines 104–133, Theorem A and its proof):
  `millerPoly`, `aeval_millerPoly_two_sub_inv_pow_lt_zero`,
  `exists_real_root_millerPoly_mem_Ioo`, `millerQuotient`,
  `map_millerPoly_eq_X_sub_C_mul_millerQuotient`, `enestromUpper_millerQuotient_eq_max`,
  `enestromUpper_millerQuotient_lt_one`, `norm_lt_one_of_aeval_millerQuotient_eq_zero`,
  `card_outer_roots_millerPoly_eq_one`, `existsUnique_real_root_millerPoly_mem_Ioo`,
  `irreducible_millerPoly`.
-/

public section

open Polynomial

namespace Papers.arxiv_2309_08502

/-! ### Algebraic structure of $z^m - z^{m-1} - \dots - z - 1$ -/

/-- The integer polynomial $z^m - z^{m-1} - \dots - z - 1 = z^m - \sum_{i=0}^{m-1} z^i$. -/
@[nolint defsWithUnderscore]
noncomputable def millerPoly (m : ℕ) : ℤ[X] :=
  X ^ m - ∑ i ∈ Finset.range m, X ^ i

/-- Definitional unfolding of `millerPoly`. -/
theorem millerPoly_def (m : ℕ) :
    millerPoly m = X ^ m - ∑ i ∈ Finset.range m, X ^ i := by
  rfl

private lemma coeff_sum_range_X_pow {R : Type*} [Semiring R] (m i : ℕ) :
    (∑ k ∈ Finset.range m, (X : R[X]) ^ k).coeff i = if i < m then 1 else 0 := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, coeff_add, ih, coeff_X_pow]
    split_ifs <;> first | omega | simp

/-- Coefficient formula for `millerPoly m` at any degree index `i`. -/
@[simp, grind =]
theorem coeff_millerPoly (m i : ℕ) :
    (millerPoly m).coeff i = if i = m then 1 else if i < m then -1 else 0 := by
  rw [millerPoly_def, coeff_sub, coeff_X_pow, coeff_sum_range_X_pow]
  split_ifs <;> omega

/-- The $m$-th coefficient of `millerPoly m` is $1$. -/
theorem coeff_millerPoly_self (m : ℕ) : (millerPoly m).coeff m = 1 := by simp

/-- For $i < m$, the $i$-th coefficient of `millerPoly m` is $-1$. -/
theorem coeff_millerPoly_of_lt {m i : ℕ} (hi : i < m) : (millerPoly m).coeff i = -1 := by
  simp [hi, hi.ne]

/-- Above degree $m$, every coefficient of `millerPoly m` vanishes. -/
theorem coeff_millerPoly_of_gt {m i : ℕ} (hi : m < i) : (millerPoly m).coeff i = 0 := by
  simp [hi.ne', show ¬ i < m by omega]

/-- For $1 \le m$, `millerPoly m` has degree $m$. -/
theorem natDegree_millerPoly {m : ℕ} (hm : 1 ≤ m) : (millerPoly m).natDegree = m := by
  rw [millerPoly_def]
  have hlt : (∑ i ∈ Finset.range m, (X : ℤ[X]) ^ i).natDegree < ((X : ℤ[X]) ^ m).natDegree := by
    rw [natDegree_X_pow]
    refine (natDegree_sum_le (Finset.range m) fun i ↦ (X : ℤ[X]) ^ i).trans_lt ?_
    refine (Finset.sup_le fun i hi ↦ ?_).trans_lt (show m - 1 < m by omega)
    simp only [Function.comp_apply, natDegree_X_pow]
    have := Finset.mem_range.mp hi
    omega
  rw [natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_X_pow]

/-- For $1 \le m$, `millerPoly m` is monic. -/
theorem monic_millerPoly {m : ℕ} (hm : 1 ≤ m) : (millerPoly m).Monic := by
  rw [Monic, leadingCoeff, natDegree_millerPoly hm, coeff_millerPoly_self]

/-- Telescoping identity $(X - 1)(X^m - \sum_{i=0}^{m-1} X^i) = X^{m+1} - 2 X^m + 1$. -/
theorem X_sub_one_mul_millerPoly (m : ℕ) :
    (X - 1) * millerPoly m = X ^ (m + 1) - 2 * X ^ m + 1 := by
  induction m with
  | zero => simp [millerPoly_def]; ring
  | succ n ih =>
    have hstep : millerPoly (n + 1) = millerPoly n + X ^ (n + 1) - 2 * X ^ n := by
      rw [millerPoly_def, millerPoly_def, Finset.sum_range_succ]; ring
    calc
      (X - 1) * millerPoly (n + 1)
          = (X - 1) * millerPoly n + (X - 1) * (X ^ (n + 1) - 2 * X ^ n) := by rw [hstep]; ring
      _ = X ^ (n + 1 + 1) - 2 * X ^ (n + 1) + 1 := by rw [ih]; ring

/-- For $1 \le m$, `millerPoly m` evaluates to $-1$ at $0$. -/
@[simp]
theorem eval_zero_millerPoly {m : ℕ} (hm : 1 ≤ m) : (millerPoly m).eval 0 = -1 := by
  rw [← coeff_zero_eq_eval_zero, coeff_millerPoly_of_lt hm]

/-- At $z = 2$, `millerPoly m` evaluates to $1$ for every $m \in \mathbb{N}$. -/
@[simp]
theorem eval_two_millerPoly (m : ℕ) : (millerPoly m).eval 2 = 1 := by
  have h := congrArg (Polynomial.eval 2) (X_sub_one_mul_millerPoly m)
  simp only [eval_mul, eval_sub, eval_add, eval_pow, eval_X, eval_one, eval_ofNat] at h
  have hpow : (2 : ℤ) ^ (m + 1) = 2 * (2 : ℤ) ^ m := by ring
  linarith

/-! ### Real zero in $(2 - 2^{-(m-1)}, 2)$ via Bernoulli's inequality -/

private lemma strict_bernoulli_neg {t : ℝ} (ht1 : -1 < t) (ht0 : t ≠ 0) {m : ℕ} (hm : 2 ≤ m) :
    1 + (m : ℝ) * t < (1 + t) ^ m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  induction k with
  | zero =>
    have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero ht0
    push_cast; nlinarith
  | succ n ih =>
    have h1t : 0 < 1 + t := by linarith
    have hmul : (1 + ((n + 2 : ℕ) : ℝ) * t) * (1 + t) < (1 + t) ^ (n + 2) * (1 + t) :=
      mul_lt_mul_of_pos_right (ih (by omega)) h1t
    have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero ht0
    have hn2 : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
    rw [pow_succ]
    push_cast at hmul hn2 ⊢
    nlinarith

private lemma two_mul_le_two_pow (m : ℕ) : 2 * m ≤ 2 ^ m := by
  induction m with
  | zero => simp
  | succ n ih =>
    rcases n with _ | n
    · simp
    · have := Nat.one_le_two_pow (n := n)
      calc
        2 * (n + 2) = 2 * (n + 1) + 2 := by ring
        _ ≤ 2 ^ (n + 1) + 2 ^ (n + 1) := by omega
        _ = 2 ^ (n + 2) := by ring

/-- At $x = 2 - 2^{-(m-1)}$ ($m \ge 2$), the polynomial `millerPoly m` takes a strictly negative
real value. -/
theorem aeval_millerPoly_two_sub_inv_pow_lt_zero {m : ℕ} (hm : 2 ≤ m) :
    Polynomial.aeval (2 - (1 : ℝ) / 2 ^ (m - 1)) (millerPoly m) < 0 := by
  set x : ℝ := 2 - (1 : ℝ) / 2 ^ (m - 1)
  have htel := congrArg (Polynomial.aeval x) (X_sub_one_mul_millerPoly m)
  simp only [map_mul, map_sub, map_add, map_pow, aeval_X, map_one, map_ofNat] at htel
  have hpow_m : (2 : ℝ) ^ m = (2 : ℝ) ^ (m - 1) * 2 := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
  have hx_eq : x = 2 * (1 - (1 : ℝ) / 2 ^ m) := by
    have hne : (2 : ℝ) ^ (m - 1) ≠ 0 := by positivity
    rw [hpow_m]; dsimp [x]; field_simp
  have hprod_eq : (x - 1) * Polynomial.aeval x (millerPoly m) =
      1 - 2 * (1 - (1 : ℝ) / 2 ^ m) ^ m := by
    have hne : (2 : ℝ) ^ (m - 1) ≠ 0 := by positivity
    have hx_sub : x - 2 = -(1 : ℝ) / 2 ^ (m - 1) := by dsimp [x]; ring
    have hrhs : x ^ (m + 1) - 2 * x ^ m + 1 = x ^ m * (x - 2) + 1 := by ring
    rw [htel, hrhs, hx_sub, hx_eq, mul_pow, hpow_m]
    field_simp; ring
  have ht1 : -1 < -(1 : ℝ) / 2 ^ m := by
    have h2m : (1 : ℝ) < (2 : ℝ) ^ m := one_lt_pow₀ (by norm_num) (by omega)
    rw [neg_div, neg_lt_neg_iff]
    exact (div_lt_one (by positivity)).mpr h2m
  have ht0 : -(1 : ℝ) / 2 ^ m ≠ 0 :=
    div_ne_zero (by norm_num) (by positivity)
  have hbern : 1 - (m : ℝ) / 2 ^ m < (1 - (1 : ℝ) / 2 ^ m) ^ m := by
    calc
      1 - (m : ℝ) / 2 ^ m = 1 + (m : ℝ) * (-(1 : ℝ) / 2 ^ m) := by ring
      _ < (1 + -(1 : ℝ) / 2 ^ m) ^ m := strict_bernoulli_neg ht1 ht0 hm
      _ = (1 - (1 : ℝ) / 2 ^ m) ^ m := by ring_nf
  have hdiv_le : (2 * (m : ℝ)) / (2 : ℝ) ^ m ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast two_mul_le_two_pow m
  have hprod_lt : (x - 1) * Polynomial.aeval x (millerPoly m) < 0 := by
    rw [hprod_eq]
    have h2 : 1 - 2 * (1 - (m : ℝ) / 2 ^ m) = -1 + (2 * (m : ℝ)) / (2 : ℝ) ^ m := by ring
    linarith
  have hx1_pos : 0 < x - 1 := by
    have h2m1 : (1 : ℝ) < (2 : ℝ) ^ (m - 1) := one_lt_pow₀ (by norm_num) (by omega)
    have hinv_lt : (1 : ℝ) / 2 ^ (m - 1) < 1 := (div_lt_one (by positivity)).mpr h2m1
    dsimp [x]; linarith
  by_contra! hge
  linarith [mul_nonneg hx1_pos.le hge]

/-- For every $m \ge 2$, `millerPoly m` has a real zero $\zeta$ satisfying
$2 - 2^{-(m-1)} < \zeta < 2$. -/
theorem exists_real_root_millerPoly_mem_Ioo {m : ℕ} (hm : 2 ≤ m) :
    ∃ ζ : ℝ, 2 - (1 : ℝ) / 2 ^ (m - 1) < ζ ∧ ζ < 2 ∧
      Polynomial.aeval ζ (millerPoly m) = 0 := by
  set a : ℝ := 2 - (1 : ℝ) / 2 ^ (m - 1)
  have ha_lt_two : a < 2 := by
    have hpos : (0 : ℝ) < (1 : ℝ) / 2 ^ (m - 1) := by positivity
    dsimp [a]; linarith
  let F : ℝ → ℝ := fun x ↦ ((millerPoly m).map (algebraMap ℤ ℝ)).eval x
  have hF_eq : ∀ x : ℝ, F x = Polynomial.aeval x (millerPoly m) := fun x ↦
    eval_map_algebraMap (millerPoly m) x
  have hcont : ContinuousOn F (Set.Icc a 2) :=
    ((millerPoly m).map (algebraMap ℤ ℝ)).continuous.continuousOn
  have hFa : F a < 0 := by rw [hF_eq]; exact aeval_millerPoly_two_sub_inv_pow_lt_zero hm
  have hF2 : F 2 = 1 := by
    rw [hF_eq]
    have htel := congrArg (Polynomial.aeval (2 : ℝ)) (X_sub_one_mul_millerPoly m)
    simp only [map_mul, map_sub, map_add, map_pow, aeval_X, map_one, map_ofNat] at htel
    have hpow : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by ring
    linarith
  obtain ⟨ζ, ⟨haζ, hζ2⟩, hFζ⟩ :=
    intermediate_value_Icc ha_lt_two.le hcont ⟨hFa.le, by linarith⟩
  refine ⟨ζ, lt_of_le_of_ne haζ fun h ↦ by linarith [h ▸ hFζ],
    lt_of_le_of_ne hζ2 fun h ↦ by linarith [h ▸ hFζ], by rwa [← hF_eq]⟩

/-! ### Quotient polynomial and Aziz–Mohammad / Eneström–Kakeya root enclosure -/

/-- The degree-$(m - 1)$ quotient polynomial
$g_m(z) = z^{m-1} + \sum_{k=0}^{m-2} (\sum_{r=1}^{k+1} \zeta^{-r}) z^k \in \mathbb{R}[X]$
associated with a nonzero root $\zeta$ of `millerPoly m`. -/
@[nolint defsWithUnderscore]
noncomputable def millerQuotient (m : ℕ) (ζ : ℝ) : ℝ[X] :=
  X ^ (m - 1) +
    ∑ k ∈ Finset.range (m - 1), C (∑ r ∈ Finset.Icc 1 (k + 1), (1 / ζ) ^ r) * X ^ k

/-- Definitional unfolding of `millerQuotient`. -/
theorem millerQuotient_def (m : ℕ) (ζ : ℝ) :
    millerQuotient m ζ =
      X ^ (m - 1) +
        ∑ k ∈ Finset.range (m - 1), C (∑ r ∈ Finset.Icc 1 (k + 1), (1 / ζ) ^ r) * X ^ k := by
  rfl

private lemma coeff_sum_range_quotient (n : ℕ) (ζ : ℝ) (k : ℕ) :
    (∑ j ∈ Finset.range n, C (∑ r ∈ Finset.Icc 1 (j + 1), (1 / ζ) ^ r) * X ^ j).coeff k =
      if k < n then ∑ r ∈ Finset.Icc 1 (k + 1), (1 / ζ) ^ r else 0 := by
  induction n with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, coeff_add, ih, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    split_ifs <;> first | omega | (subst_vars; ring)

/-- Coefficient formula for `millerQuotient m ζ` at any degree index `k`. -/
@[simp, grind =]
theorem coeff_millerQuotient (m : ℕ) (ζ : ℝ) (k : ℕ) :
    (millerQuotient m ζ).coeff k =
      if k = m - 1 then 1
      else if k < m - 1 then ∑ r ∈ Finset.Icc 1 (k + 1), (1 / ζ) ^ r
      else 0 := by
  rw [millerQuotient_def, coeff_add, coeff_X_pow, coeff_sum_range_quotient]
  split_ifs <;> first | omega | ring

/-- For every $m \in \mathbb{N}$ and $\zeta \in \mathbb{R}$, `millerQuotient m ζ` has degree
$m - 1$. -/
theorem natDegree_millerQuotient (m : ℕ) (ζ : ℝ) :
    (millerQuotient m ζ).natDegree = m - 1 := by
  refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.mpr ?_) (by simp)
  intro k hk
  simp [hk.ne', show ¬ k < m - 1 by omega]

/-- `millerQuotient m ζ` is monic for every $m \in \mathbb{N}$ and $\zeta \in \mathbb{R}$. -/
theorem monic_millerQuotient (m : ℕ) (ζ : ℝ) : (millerQuotient m ζ).Monic := by
  rw [Monic, leadingCoeff, natDegree_millerQuotient]; simp

private lemma mul_sum_Icc_inv_pow {ζ : ℝ} (hζ : ζ ≠ 0) (k : ℕ) :
    ζ * ∑ r ∈ Finset.Icc 1 (k + 1), (1 / ζ) ^ r =
      1 + ∑ r ∈ Finset.Icc 1 k, (1 / ζ) ^ r := by
  induction k with
  | zero =>
    simp only [Finset.Icc_self, Finset.sum_singleton, pow_one,
      Finset.Icc_eq_empty (show ¬ 1 ≤ 0 by omega), Finset.sum_empty, add_zero]
    exact mul_one_div_cancel hζ
  | succ n ih =>
    have hcancel : ζ * ((1 / ζ) ^ (n + 1) * (1 / ζ)) = (1 / ζ) ^ (n + 1) := by
      calc
        ζ * ((1 / ζ) ^ (n + 1) * (1 / ζ)) = (ζ * (1 / ζ)) * (1 / ζ) ^ (n + 1) := by ring
        _ = (1 / ζ) ^ (n + 1) := by rw [mul_one_div_cancel hζ, one_mul]
    rw [show n + 1 + 1 = (n + 1) + 1 from rfl, Finset.sum_Icc_succ_top (by omega),
      mul_add, ih, pow_succ, hcancel, Finset.sum_Icc_succ_top (by omega)]
    ring

private lemma pow_mul_sum_Icc_inv_pow {ζ : ℝ} (hζ : ζ ≠ 0) (m : ℕ) :
    ζ ^ m * ∑ r ∈ Finset.Icc 1 m, (1 / ζ) ^ r = ∑ i ∈ Finset.range m, ζ ^ i := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_assoc, mul_sum_Icc_inv_pow hζ n, mul_add, mul_one, ih,
      Finset.sum_range_succ]
    ring

private lemma sum_Icc_inv_pow_eq_one {m : ℕ} {ζ : ℝ} (hζ : ζ ≠ 0)
    (hroot : Polynomial.aeval ζ (millerPoly m) = 0) :
    ∑ r ∈ Finset.Icc 1 m, (1 / ζ) ^ r = 1 := by
  have haeval : ζ ^ m - ∑ i ∈ Finset.range m, ζ ^ i = 0 := by
    simpa [millerPoly_def, map_sub, map_pow, map_sum] using hroot
  apply mul_left_cancel₀ (pow_ne_zero m hζ)
  rw [pow_mul_sum_Icc_inv_pow hζ m, mul_one]
  linarith

/-- For $m \ge 2$ and any nonzero real zero $\zeta$ of `millerPoly m`, the real polynomial
`millerPoly m` factors as $(X - C \zeta) \cdot \mathrm{millerQuotient}\, m\, \zeta$. -/
theorem map_millerPoly_eq_X_sub_C_mul_millerQuotient {m : ℕ} (hm : 2 ≤ m) {ζ : ℝ}
    (hζ : ζ ≠ 0) (hroot : Polynomial.aeval ζ (millerPoly m) = 0) :
    (millerPoly m).map (algebraMap ℤ ℝ) = (X - C ζ) * millerQuotient m ζ := by
  ext i
  rcases i with _ | j
  · rw [coeff_map, sub_mul, coeff_sub, coeff_X_mul_zero, coeff_C_mul,
      coeff_millerPoly_of_lt (by omega), map_neg, map_one, coeff_millerQuotient]
    simp only [show (0 : ℕ) ≠ m - 1 by omega, show 0 < m - 1 by omega, ↓reduceIte, zero_sub,
      Finset.Icc_self, Finset.sum_singleton, pow_one]
    rw [mul_one_div_cancel hζ]
  · rw [coeff_map, sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul]
    rcases lt_trichotomy (j + 1) m with hjlt | hjeq | hjgt
    · rw [coeff_millerPoly_of_lt hjlt, map_neg, map_one]
      rcases lt_or_eq_of_le (show j + 1 ≤ m - 1 by omega) with hjlt' | hjeq'
      · simp only [coeff_millerQuotient, show j ≠ m - 1 by omega, show j < m - 1 by omega,
          hjlt'.ne, hjlt', ↓reduceIte]
        linarith [mul_sum_Icc_inv_pow hζ (j + 1)]
      · simp only [coeff_millerQuotient, show j ≠ m - 1 by omega, show j < m - 1 by omega,
          hjeq', ↓reduceIte, mul_one]
        have hmul := mul_sum_Icc_inv_pow hζ (m - 1)
        rw [show m - 1 + 1 = m by omega, sum_Icc_inv_pow_eq_one hζ hroot, mul_one] at hmul
        linarith
    · rw [hjeq, coeff_millerPoly_self, map_one]
      simp [coeff_millerQuotient, show j = m - 1 by omega, show m ≠ m - 1 by omega,
        show ¬ m < m - 1 by omega]
    · rw [coeff_millerPoly_of_gt hjgt, map_zero]
      simp [coeff_millerQuotient, show j ≠ m - 1 by omega, show ¬ j < m - 1 by omega,
        show j + 1 ≠ m - 1 by omega, show ¬ j + 1 < m - 1 by omega]

private lemma sub_one_mul_sum_Icc_inv_pow {ζ : ℝ} (hζ : ζ ≠ 0) (n : ℕ) :
    (ζ - 1) * ∑ r ∈ Finset.Icc 1 n, (1 / ζ) ^ r = 1 - 1 / ζ ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 k), mul_add, ih]
    have hk : ζ * (1 / ζ) ^ (k + 1) = 1 / ζ ^ k := by
      calc
        ζ * (1 / ζ) ^ (k + 1) = (ζ * (1 / ζ)) * (1 / ζ) ^ k := by rw [pow_succ]; ring
        _ = 1 / ζ ^ k := by rw [mul_one_div_cancel hζ, one_mul, one_div_pow]
    linarith [one_div_pow ζ (k + 1)]

private lemma coeff_millerQuotient_pos {m : ℕ} {ζ : ℝ} (hζ : 0 < ζ) {k : ℕ}
    (hk : k ≤ m - 1) : 0 < (millerQuotient m ζ).coeff k := by
  rw [coeff_millerQuotient]
  rcases eq_or_lt_of_le hk with rfl | hklt
  · simp
  · simp only [hklt.ne, hklt, ↓reduceIte]
    exact Finset.sum_pos (fun r _ ↦ pow_pos (one_div_pos.mpr hζ) r)
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩

private lemma coeff_div_millerQuotient_of_lt {m : ℕ} {ζ : ℝ} (hζ : 1 < ζ) {k : ℕ}
    (hk : k + 1 < m - 1) :
    (millerQuotient m ζ).coeff k / (millerQuotient m ζ).coeff (k + 1) =
      1 - (ζ - 1) / (ζ ^ (k + 2) - 1) := by
  have hζ0 : 0 < ζ := by linarith
  have hζne : ζ ≠ 0 := hζ0.ne'
  have hsub_ne : ζ - 1 ≠ 0 := by linarith
  have hpow_gt : 1 < ζ ^ (k + 2) := one_lt_pow₀ hζ (by omega)
  have hpow_sub_ne : ζ ^ (k + 2) - 1 ≠ 0 := by linarith
  have hk_eq : (millerQuotient m ζ).coeff k = (1 - 1 / ζ ^ (k + 1)) / (ζ - 1) := by
    have hcoeff : (millerQuotient m ζ).coeff k = ∑ r ∈ Finset.Icc 1 (k + 1), (1 / ζ) ^ r := by
      simp [coeff_millerQuotient, show k ≠ m - 1 by omega, show k < m - 1 by omega]
    rw [hcoeff, eq_div_iff hsub_ne]
    simpa [mul_comm] using sub_one_mul_sum_Icc_inv_pow hζne (k + 1)
  have hk1_eq : (millerQuotient m ζ).coeff (k + 1) = (1 - 1 / ζ ^ (k + 2)) / (ζ - 1) := by
    have hcoeff : (millerQuotient m ζ).coeff (k + 1) =
        ∑ r ∈ Finset.Icc 1 (k + 2), (1 / ζ) ^ r := by
      simp [coeff_millerQuotient, hk.ne, hk]
    rw [hcoeff, eq_div_iff hsub_ne]
    simpa [mul_comm] using sub_one_mul_sum_Icc_inv_pow hζne (k + 2)
  have hpos_succ : 0 < (millerQuotient m ζ).coeff (k + 1) :=
    coeff_millerQuotient_pos hζ0 hk.le
  rw [div_eq_iff hpos_succ.ne', hk_eq, hk1_eq]
  have hpow1 : ζ ^ (k + 1) ≠ 0 := pow_ne_zero _ hζne
  have hpow2 : ζ ^ (k + 2) ≠ 0 := pow_ne_zero _ hζne
  have hpow_step : ζ ^ (k + 2) = ζ ^ (k + 1) * ζ := by rw [pow_succ]
  field_simp
  rw [hpow_step]; ring

private lemma coeff_div_millerQuotient_pred {m : ℕ} (hm : 2 ≤ m) {ζ : ℝ} (hζ : 1 < ζ) :
    (millerQuotient m ζ).coeff (m - 2) / (millerQuotient m ζ).coeff (m - 1) =
      1 / (ζ - 1) * (1 - 1 / ζ ^ (m - 1)) := by
  have hζne : ζ ≠ 0 := by linarith
  have hsub_ne : ζ - 1 ≠ 0 := by linarith
  have hnum : (millerQuotient m ζ).coeff (m - 2) =
      ∑ r ∈ Finset.Icc 1 (m - 1), (1 / ζ) ^ r := by
    simp [coeff_millerQuotient, show m - 2 ≠ m - 1 by omega, show m - 2 < m - 1 by omega,
      show m - 2 + 1 = m - 1 by omega]
  have hden : (millerQuotient m ζ).coeff (m - 1) = 1 := by simp [coeff_millerQuotient]
  rw [hnum, hden, div_one]
  apply mul_left_cancel₀ hsub_ne
  rw [sub_one_mul_sum_Icc_inv_pow hζne (m - 1)]
  field_simp

/-- Closed-form Aziz–Mohammad / Eneström–Kakeya upper ratio bound for `millerQuotient m ζ`
when $m \ge 2$ and $\zeta > 1$. -/
theorem enestromUpper_millerQuotient_eq_max {m : ℕ} (hm : 2 ≤ m) {ζ : ℝ} (hζ : 1 < ζ) :
    enestromUpper (m - 1) (millerQuotient m ζ) =
      max (1 - (ζ - 1) / (ζ ^ (m - 1) - 1))
        (1 / (ζ - 1) * (1 - 1 / ζ ^ (m - 1))) := by
  have hm1 : 1 ≤ m - 1 := by omega
  apply le_antisymm
  · rw [enestromUpper_le_iff hm1]
    intro k hk
    rcases lt_or_eq_of_le (show k + 1 ≤ m - 1 by omega) with hklt | hkeq
    · rw [coeff_div_millerQuotient_of_lt hζ hklt]
      refine le_trans ?_ (le_max_left _ _)
      have hpow_pos : 0 < ζ ^ (k + 2) - 1 := by
        have := one_lt_pow₀ hζ (show k + 2 ≠ 0 by omega)
        linarith
      have hpow_le : ζ ^ (k + 2) - 1 ≤ ζ ^ (m - 1) - 1 := by
        have := pow_le_pow_right₀ hζ.le (show k + 2 ≤ m - 1 by omega)
        linarith
      have hdiv_le : (ζ - 1) / (ζ ^ (m - 1) - 1) ≤ (ζ - 1) / (ζ ^ (k + 2) - 1) :=
        div_le_div_of_nonneg_left (by linarith) hpow_pos hpow_le
      linarith
    · have hk_eq : k = m - 2 := by omega
      rw [hk_eq, show m - 2 + 1 = m - 1 by omega, coeff_div_millerQuotient_pred hm hζ]
      exact le_max_right _ _
  · refine max_le ?_ ?_
    · rcases eq_or_lt_of_le hm with rfl | hm3
      · have hsub_ne : ζ - 1 ≠ 0 := by linarith
        rw [show 1 - (ζ - 1) / (ζ ^ (2 - 1) - 1) = 0 by simp [div_self hsub_ne]]
        exact (enestromUpper_pos hm1 fun k hk ↦
          coeff_millerQuotient_pos (by linarith) hk).le
      · have hle := div_le_enestromUpper (show m - 3 < m - 1 by omega) (millerQuotient m ζ)
        rwa [coeff_div_millerQuotient_of_lt hζ (show m - 3 + 1 < m - 1 by omega),
          show m - 3 + 2 = m - 1 by omega] at hle
    · have hle := div_le_enestromUpper (show m - 2 < m - 1 by omega) (millerQuotient m ζ)
      rwa [show m - 2 + 1 = m - 1 by omega, coeff_div_millerQuotient_pred hm hζ] at hle

/-- Whenever $m \ge 2$ and $2 - 2^{-(m-1)} < \zeta < 2$, the Eneström–Kakeya upper ratio bound
`enestromUpper (m - 1) (millerQuotient m ζ)` is strictly less than $1$. -/
theorem enestromUpper_millerQuotient_lt_one {m : ℕ} (hm : 2 ≤ m) {ζ : ℝ}
    (hζ_gt : 2 - (1 : ℝ) / 2 ^ (m - 1) < ζ) (hζ_lt : ζ < 2) :
    enestromUpper (m - 1) (millerQuotient m ζ) < 1 := by
  have h2m1 : (1 : ℝ) < (2 : ℝ) ^ (m - 1) := one_lt_pow₀ (by norm_num) (by omega)
  have hinv_lt_one : (1 : ℝ) / 2 ^ (m - 1) < 1 := (div_lt_one (by positivity)).mpr h2m1
  have hζ1 : 1 < ζ := by linarith
  rw [enestromUpper_millerQuotient_eq_max hm hζ1]
  refine max_lt ?_ ?_
  · have hpow_gt : 1 < ζ ^ (m - 1) := one_lt_pow₀ hζ1 (by omega)
    have hdiv_pos : 0 < (ζ - 1) / (ζ ^ (m - 1) - 1) := div_pos (by linarith) (by linarith)
    linarith
  · have hsub_gt : 1 - (1 : ℝ) / 2 ^ (m - 1) < ζ - 1 := by linarith
    have hsub_pos : 0 < 1 - (1 : ℝ) / 2 ^ (m - 1) := by linarith
    have hpow_lt : ζ ^ (m - 1) < (2 : ℝ) ^ (m - 1) :=
      pow_lt_pow_left₀ hζ_lt (by linarith) (by omega)
    have hpow_ζ_pos : 0 < ζ ^ (m - 1) := pow_pos (by linarith) _
    have hinv_pow_lt : (1 : ℝ) / 2 ^ (m - 1) < 1 / ζ ^ (m - 1) :=
      one_div_lt_one_div_of_lt hpow_ζ_pos hpow_lt
    have hnum_pos : 0 < 1 - 1 / ζ ^ (m - 1) := by
      have : 1 / ζ ^ (m - 1) < 1 := (div_lt_one hpow_ζ_pos).mpr (one_lt_pow₀ hζ1 (by omega))
      linarith
    have hrec_lt : 1 / (ζ - 1) < 1 / (1 - (1 : ℝ) / 2 ^ (m - 1)) :=
      one_div_lt_one_div_of_lt hsub_pos hsub_gt
    calc
      1 / (ζ - 1) * (1 - 1 / ζ ^ (m - 1))
          < 1 / (1 - (1 : ℝ) / 2 ^ (m - 1)) * (1 - (1 : ℝ) / 2 ^ (m - 1)) :=
            mul_lt_mul'' hrec_lt (by linarith) (by positivity) hnum_pos.le
      _ = 1 := one_div_mul_cancel hsub_pos.ne'

/-- For $m \ge 2$ and $2 - 2^{-(m-1)} < \zeta < 2$, every complex zero $\theta \in \mathbb{C}$
of `millerQuotient m ζ` satisfies $\|\theta\| < 1$. -/
theorem norm_lt_one_of_aeval_millerQuotient_eq_zero {m : ℕ} (hm : 2 ≤ m) {ζ : ℝ}
    (hζ_gt : 2 - (1 : ℝ) / 2 ^ (m - 1) < ζ) (hζ_lt : ζ < 2) {θ : ℂ}
    (hθ : Polynomial.aeval θ (millerQuotient m ζ) = 0) :
    ‖θ‖ < 1 := by
  have h2m1 : (1 : ℝ) < (2 : ℝ) ^ (m - 1) := one_lt_pow₀ (by norm_num) (by omega)
  have hinv_lt_one : (1 : ℝ) / 2 ^ (m - 1) < 1 := (div_lt_one (by positivity)).mpr h2m1
  have hdeg : ∀ k > m - 1, (millerQuotient m ζ).coeff k = 0 := fun k hk ↦ by
    simp [coeff_millerQuotient, hk.ne', show ¬ k < m - 1 by omega]
  have hpos : ∀ k ≤ m - 1, 0 < (millerQuotient m ζ).coeff k :=
    fun _ hk ↦ coeff_millerQuotient_pos (by linarith) hk
  exact (norm_le_enestromUpper (by omega) hdeg hpos hθ).trans_lt
    (enestromUpper_millerQuotient_lt_one hm hζ_gt hζ_lt)

/-- For $m \ge 2$, the polynomial `millerPoly m` has exactly one complex zero (counted with
multiplicity) of norm at least $1$. -/
theorem card_outer_roots_millerPoly_eq_one {m : ℕ} (hm : 2 ≤ m) :
    (((millerPoly m).map (Int.castRingHom ℂ)).roots.filter fun z ↦ 1 ≤ ‖z‖).card = 1 := by
  classical
  obtain ⟨ζ, hζ_gt, hζ_lt, hζ_root⟩ := exists_real_root_millerPoly_mem_Ioo hm
  have h2m1 : (1 : ℝ) < (2 : ℝ) ^ (m - 1) := one_lt_pow₀ (by norm_num) (by omega)
  have hinv_lt_one : (1 : ℝ) / 2 ^ (m - 1) < 1 := (div_lt_one (by positivity)).mpr h2m1
  have hζ1 : 1 < ζ := by linarith
  have hmap_real := map_millerPoly_eq_X_sub_C_mul_millerQuotient hm (by linarith) hζ_root
  let G : ℂ[X] := (millerQuotient m ζ).map (algebraMap ℝ ℂ)
  have hG_monic : G.Monic := (monic_millerQuotient m ζ).map (algebraMap ℝ ℂ)
  have hhom : (algebraMap ℝ ℂ).comp (algebraMap ℤ ℝ) = Int.castRingHom ℂ :=
    RingHom.ext_int _ _
  have hmap_complex : (millerPoly m).map (Int.castRingHom ℂ) = (X - C (ζ : ℂ)) * G := by
    have h := congrArg (Polynomial.map (algebraMap ℝ ℂ)) hmap_real
    rwa [Polynomial.map_map, hhom, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C] at h
  rw [hmap_complex, roots_mul (mul_ne_zero (monic_X_sub_C _).ne_zero hG_monic.ne_zero),
    roots_X_sub_C, Multiset.filter_add, Multiset.card_add]
  have hζ_norm : 1 ≤ ‖(ζ : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact hζ1.le
  have hfilter_G : (G.roots.filter fun z ↦ 1 ≤ ‖z‖) = 0 := by
    rw [Multiset.filter_eq_nil]
    intro θ hθ hnorm
    have hroot_G : G.IsRoot θ := (mem_roots hG_monic.ne_zero).mp hθ
    have haeval_θ : Polynomial.aeval θ (millerQuotient m ζ) = 0 := by rwa [aeval_def, ← eval_map]
    exact (norm_lt_one_of_aeval_millerQuotient_eq_zero hm hζ_gt hζ_lt haeval_θ).not_ge hnorm
  rw [hfilter_G, Multiset.card_zero, add_zero, Multiset.filter_singleton]
  split_ifs
  rfl

private lemma aeval_complex_ofReal (p : ℝ[X]) (x : ℝ) :
    Polynomial.aeval (x : ℂ) p = ((p.eval x : ℝ) : ℂ) := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg => simp [hf, hg]
  | monomial n a => simp

/-- For $m \ge 2$, `millerPoly m` has a unique real zero in the open interval
$(2 - 2^{-(m-1)}, 2)$. -/
theorem existsUnique_real_root_millerPoly_mem_Ioo {m : ℕ} (hm : 2 ≤ m) :
    ∃! ζ : ℝ, 2 - (1 : ℝ) / 2 ^ (m - 1) < ζ ∧ ζ < 2 ∧
      Polynomial.aeval ζ (millerPoly m) = 0 := by
  obtain ⟨ζ, hζ_gt, hζ_lt, hζ_root⟩ := exists_real_root_millerPoly_mem_Ioo hm
  refine ⟨ζ, ⟨hζ_gt, hζ_lt, hζ_root⟩, ?_⟩
  rintro ζ' ⟨hζ'_gt, _, hζ'_root⟩
  have h2m1 : (1 : ℝ) < (2 : ℝ) ^ (m - 1) := one_lt_pow₀ (by norm_num) (by omega)
  have hinv_lt_one : (1 : ℝ) / 2 ^ (m - 1) < 1 := (div_lt_one (by positivity)).mpr h2m1
  have hfac := congrArg (Polynomial.eval ζ')
    (map_millerPoly_eq_X_sub_C_mul_millerQuotient hm (by linarith) hζ_root)
  rw [eval_map_algebraMap, hζ'_root, eval_mul, eval_sub, eval_X, eval_C] at hfac
  rcases mul_eq_zero.mp hfac.symm with hsub | hquot
  · linarith
  · have haeval_ζ' : Polynomial.aeval (ζ' : ℂ) (millerQuotient m ζ) = 0 := by
      rw [aeval_complex_ofReal, hquot, Complex.ofReal_zero]
    have hlt := norm_lt_one_of_aeval_millerQuotient_eq_zero hm hζ_gt hζ_lt haeval_ζ'
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)] at hlt
    linarith

/-! ### Irreducibility over $\mathbb{Z}$ -/

/-- For every natural number $m \ge 2$, the polynomial
$z^m - z^{m-1} - \dots - z - 1 \in \mathbb{Z}[X]$ is irreducible over $\mathbb{Z}$. -/
theorem irreducible_millerPoly {m : ℕ} (hm : 2 ≤ m) :
    Irreducible (millerPoly m) := by
  refine (monic_millerPoly (by omega)).irreducible_of_card_outer_roots_eq_one ?_
    (card_outer_roots_millerPoly_eq_one hm)
  rw [coeff_millerPoly_of_lt (by omega)]
  decide

end Papers.arxiv_2309_08502

end
