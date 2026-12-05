module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mike Day, "Generalising the Fast Reciprocal Square Root Algorithm", arXiv:2307.15600 (v1),
https://arxiv.org/abs/2307.15600v1. Original paper copyright (c) 2023 Mike Day, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytic Auxiliary Functions and $\zeta$-Monotonicity (`arXiv:2307.15600v1`)

Defines the analytic auxiliary functions $\zeta_{r,k}(c)$, $\widehat{\zeta}_{r,k}(t)$,
$\eta(\theta)$, $\lambda$, $\phi(k)$, $t_0(k)$, $\bar{r}(k)$, and $t_1(k)$, proves their basic
identities, and establishes Appendix A (monotonicity of $(1 + h/k)^k$ and $\zeta_{r,k}(c)$ in $k$)
from Mike Day, *Generalising the Fast Reciprocal Square Root Algorithm* (`arXiv:2307.15600v1`).

## Main declarations

- `Papers.arxiv_2307_15600.zeta`, `Papers.arxiv_2307_15600.zetaHat`,
  `Papers.arxiv_2307_15600.eta`, `Papers.arxiv_2307_15600.lambdaConst`,
  `Papers.arxiv_2307_15600.phi`, `Papers.arxiv_2307_15600.t0`,
  `Papers.arxiv_2307_15600.rBar`, `Papers.arxiv_2307_15600.t1`: core analytic auxiliary
  functions with defining and special-value lemmas.
- `Papers.arxiv_2307_15600.zeta_eq_two_zpow_mul_zetaHat_pow`,
  `Papers.arxiv_2307_15600.zetaHat_pos`, `Papers.arxiv_2307_15600.zetaHat_zero`,
  `Papers.arxiv_2307_15600.zetaHat_one`, `Papers.arxiv_2307_15600.zetaHat_linear`,
  `Papers.arxiv_2307_15600.rBar_add_t1`: normalization, endpoint, and affine-linearity relations.
- `Papers.arxiv_2307_15600.one_add_div_pow_strictMono`,
  `Papers.arxiv_2307_15600.one_add_div_pow_mono`, `Papers.arxiv_2307_15600.zeta_mono_k`,
  `Papers.arxiv_2307_15600.zeta_strictMono_k`: monotonicity in $k$ (Appendix A).

## Source correspondence

- `finding_extrema.tex`: `\eqref{eq:zeta}`, `\eqref{eq:zeta_hat(0)}`, `\eqref{eq:zeta_hat(1)}`,
  `\eqref{eq:t0}`, `\eqref{eq:phi}`, `\eqref{eq:r_bar-t1}`.
- `minimising_rho.tex`: `\eqref{eq:lambda}`.
- `appendices.tex`: Appendix A.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2307_15600

@[expose] public section

/-! ### Core Auxiliary Functions -/

/-- Candidate extremum value function $\zeta_{r,k}(c) = 2^{\lfloor c \rfloor - r}
(1 + (r + \{c\}) / k)^k$. -/
noncomputable def zeta (r k : ℕ) (c : ℝ) : ℝ :=
  (2 : ℝ) ^ (⌊c⌋ - (r : ℤ)) * (1 + ((r : ℝ) + Int.fract c) / (k : ℝ)) ^ k

/-- Normalized linear auxiliary function $\widehat{\zeta}_{r,k}(t) = 2^{-r/k} (1 + (r + t) / k)$. -/
noncomputable def zetaHat (r k : ℕ) (t : ℝ) : ℝ :=
  (2 : ℝ) ^ (-((r : ℝ) / (k : ℝ))) * (1 + ((r : ℝ) + t) / (k : ℝ))

/-- Auxiliary function $\eta(\theta) = 2^{-\theta} (1 + \theta)$. -/
noncomputable def eta (θ : ℝ) : ℝ :=
  (2 : ℝ) ^ (-θ) * (1 + θ)

/-- The constant $\lambda = 1 / \ln 2 - 1$, where $\eta$ attains its maximum. -/
noncomputable def lambdaConst : ℝ :=
  1 / Real.log 2 - 1

/-- The auxiliary function $\phi(k) = (2^{1/k} - 1)^{-1} - k + 1$ for $k \neq 0$, extended
continuously from the right by $\phi(0) = 1$. -/
noncomputable def phi (k : ℝ) : ℝ :=
  if k = 0 then 1 else 1 / ((2 : ℝ) ^ (1 / k) - 1) - k + 1

/-- The switching threshold $t_0(k) = (k - 1) / (2^{1 - 1/k} - 1) - k$ for $k \notin \{0, 1\}$,
extended continuously by $t_0(0) = 1$ and $t_0(1) = 1 / \ln 2 - 1$. -/
noncomputable def t0 (k : ℝ) : ℝ :=
  if k = 0 then 1
  else if k = 1 then 1 / Real.log 2 - 1
  else (k - 1) / ((2 : ℝ) ^ (1 - 1 / k) - 1) - k

/-- The integer part $\bar{r}(k) = \lfloor \phi(k) \rfloor_+$, identifying the maximizer of
$\eta(r / k)$ over $0 \le r < k$ for $k \ge 2$. -/
noncomputable def rBar (k : ℕ) : ℕ :=
  ⌊phi (k : ℝ)⌋₊

/-- The fractional switching threshold $t_1(k) = \phi(k) - \bar{r}(k)$. -/
noncomputable def t1 (k : ℕ) : ℝ :=
  phi (k : ℝ) - (rBar k : ℝ)

/-- Defining equation for `zeta`. -/
theorem zeta_def (r k : ℕ) (c : ℝ) :
    zeta r k c = (2 : ℝ) ^ (⌊c⌋ - (r : ℤ)) * (1 + ((r : ℝ) + Int.fract c) / (k : ℝ)) ^ k := rfl

/-- Defining equation for `zetaHat`. -/
theorem zetaHat_def (r k : ℕ) (t : ℝ) :
    zetaHat r k t = (2 : ℝ) ^ (-((r : ℝ) / (k : ℝ))) * (1 + ((r : ℝ) + t) / (k : ℝ)) := rfl

/-- Defining equation for `eta`. -/
theorem eta_def (θ : ℝ) : eta θ = (2 : ℝ) ^ (-θ) * (1 + θ) := rfl

/-- Defining equation for `lambdaConst`. -/
theorem lambdaConst_def : lambdaConst = 1 / Real.log 2 - 1 := rfl

/-- Defining equation for `phi`. -/
theorem phi_def (k : ℝ) :
    phi k = if k = 0 then 1 else 1 / ((2 : ℝ) ^ (1 / k) - 1) - k + 1 := rfl

/-- Defining equation for `t0`. -/
theorem t0_def (k : ℝ) :
    t0 k = if k = 0 then 1 else if k = 1 then 1 / Real.log 2 - 1
      else (k - 1) / ((2 : ℝ) ^ (1 - 1 / k) - 1) - k := rfl

/-- Defining equation for `rBar`. -/
theorem rBar_def (k : ℕ) : rBar k = ⌊phi (k : ℝ)⌋₊ := rfl

/-- Defining equation for `t1`. -/
theorem t1_def (k : ℕ) : t1 k = phi (k : ℝ) - (rBar k : ℝ) := rfl

@[simp, grind =] theorem phi_zero : phi 0 = 1 := by simp [phi_def]

@[simp, grind =] theorem phi_one : phi 1 = 1 := by norm_num [phi_def]

@[simp, grind =]
theorem phi_two : phi 2 = Real.sqrt 2 := by
  have h2 : (2 : ℝ) ^ ((1 : ℝ) / 2) = Real.sqrt 2 := by rw [Real.sqrt_eq_rpow, one_div]
  have hne : Real.sqrt 2 - 1 ≠ 0 := by
    have hgt : (1 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    linarith
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  rw [phi_def, ite_eq_right_iff.mpr (fun h ↦ absurd h h2ne), h2]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp [hne]; nlinarith

/-- Closed-form expression for $\phi(k)$ at $k \ne 0$. -/
theorem phi_of_ne_zero {k : ℝ} (hk : k ≠ 0) :
    phi k = 1 / ((2 : ℝ) ^ (1 / k) - 1) - k + 1 := by simp [phi_def, hk]

@[simp, grind =] theorem t0_zero : t0 0 = 1 := by simp [t0_def]

@[simp, grind =] theorem t0_one : t0 1 = 1 / Real.log 2 - 1 := by simp [t0_def]

@[simp, grind =]
theorem t0_two : t0 2 = Real.sqrt 2 - 1 := by
  have h2 : (2 : ℝ) ^ ((1 : ℝ) - 1 / 2) = Real.sqrt 2 := by rw [Real.sqrt_eq_rpow]; norm_num
  have hne : Real.sqrt 2 - 1 ≠ 0 := by
    have hgt : (1 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    linarith
  have h2ne0 : (2 : ℝ) ≠ 0 := by norm_num
  have h2ne1 : (2 : ℝ) ≠ 1 := by norm_num
  rw [t0_def, ite_eq_right_iff.mpr (fun h ↦ absurd h h2ne0),
    ite_eq_right_iff.mpr (fun h ↦ absurd h h2ne1), h2]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp [hne]; nlinarith

/-- Closed-form expression for $t_0(k)$ at $k \notin \{0, 1\}$. -/
theorem t0_of_ne_zero_of_ne_one {k : ℝ} (hk0 : k ≠ 0) (hk1 : k ≠ 1) :
    t0 k = (k - 1) / ((2 : ℝ) ^ (1 - 1 / k) - 1) - k := by simp [t0_def, hk0, hk1]

/-- Relationship $\zeta_{r,k}(c) = 2^{\lfloor c \rfloor} (\widehat{\zeta}_{r,k}(\{c\}))^k$
for $k > 0$. -/
theorem zeta_eq_two_zpow_mul_zetaHat_pow {r k : ℕ} (hk : 0 < k) (c : ℝ) :
    zeta r k c = (2 : ℝ) ^ (⌊c⌋ : ℤ) * (zetaHat r k (Int.fract c)) ^ k := by
  rw [zeta_def, zetaHat_def, mul_pow, ← mul_assoc]
  congr 1
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [← Real.rpow_natCast ((2 : ℝ) ^ (-((r : ℝ) / (k : ℝ)))),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hexp : -((r : ℝ) / (k : ℝ)) * (k : ℝ) = -(r : ℝ) := by
    field_simp [hk_ne]
  rw [hexp, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast,
    ← zpow_natCast (2 : ℝ) r, ← zpow_neg, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
    sub_eq_add_neg]

/-- Positivity of $\widehat{\zeta}_{r,k}(t)$ for $k > 0$ and $t \ge 0$. -/
theorem zetaHat_pos {r k : ℕ} (hk : 0 < k) {t : ℝ} (ht : 0 ≤ t) : 0 < zetaHat r k t := by
  rw [zetaHat_def]
  have h1 : (0 : ℝ) < (2 : ℝ) ^ (-((r : ℝ) / (k : ℝ))) := Real.rpow_pos_of_pos (by norm_num) _
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have h2 : (0 : ℝ) < 1 + ((r : ℝ) + t) / (k : ℝ) := by
    have : (0 : ℝ) ≤ ((r : ℝ) + t) / (k : ℝ) := by positivity
    linarith
  exact mul_pos h1 h2

/-- Endpoint identity $\widehat{\zeta}_{r,k}(0) = \eta(r / k)$. -/
@[simp, grind =]
theorem zetaHat_zero (r k : ℕ) : zetaHat r k 0 = eta ((r : ℝ) / (k : ℝ)) := by
  simp [zetaHat_def, eta_def]

/-- Endpoint identity $\widehat{\zeta}_{r,k}(1) = 2^{1/k} \eta((r + 1) / k)$ for $k > 0$. -/
theorem zetaHat_one {r k : ℕ} (hk : 0 < k) :
    zetaHat r k 1 = (2 : ℝ) ^ (1 / (k : ℝ)) * eta (((r + 1 : ℕ) : ℝ) / (k : ℝ)) := by
  rw [zetaHat_def, eta_def, ← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  push_cast
  congr 1
  · congr 1
    field_simp [hk_ne]
    ring

/-- Linearity of $\widehat{\zeta}_{r,k}(t)$ as an affine combination of its values at $0$ and $1$.
-/
theorem zetaHat_linear (r k : ℕ) (t : ℝ) :
    zetaHat r k t = (1 - t) * zetaHat r k 0 + t * zetaHat r k 1 := by
  simp only [zetaHat_def]
  ring

/-- Additive decomposition $\bar{r}(k) + t_1(k) = \phi(k)$. -/
@[simp, grind =]
theorem rBar_add_t1 (k : ℕ) : (rBar k : ℝ) + t1 k = phi (k : ℝ) := by
  rw [t1_def]
  ring

/-! ### Appendix A: Monotonicity of $(1 + h / k)^k$ and $\zeta_{r,k}(c)$ in $k$ -/

private lemma choose_mul_div_pow_eq (h : ℝ) {k i : ℕ} (hk : 0 < k) (hi : i ≤ k) :
    (k.choose i : ℝ) * (h / (k : ℝ)) ^ i =
      h ^ i / (i.factorial : ℝ) * ∏ j ∈ Finset.range i, (1 - (j : ℝ) / (k : ℝ)) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hfact_ne : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hdesc : (k.descFactorial i : ℝ) = (k.choose i : ℝ) * (i.factorial : ℝ) := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose k i).trans (mul_comm _ _)
  have hprod : ∏ j ∈ Finset.range i, ((k : ℝ) - (j : ℝ)) = (k.descFactorial i : ℝ) := by
    clear h hdesc hfact_ne
    induction i with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, ih (Nat.le_of_succ_le hi), Nat.descFactorial_succ]
      have hm : m ≤ k := Nat.le_of_succ_le hi
      push_cast [Nat.cast_sub hm]
      ring
  have hprod_div :
      ∏ j ∈ Finset.range i, (1 - (j : ℝ) / (k : ℝ)) =
        (k.descFactorial i : ℝ) / (k : ℝ) ^ i := by
    rw [← hprod]
    have hpow : (k : ℝ) ^ i = ∏ _j ∈ Finset.range i, (k : ℝ) := by
      simp
    rw [hpow, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    field_simp [hk_ne]
  rw [hprod_div, hdesc, div_pow]
  field_simp [hk_ne, hfact_ne]

/-- Strict monotonicity of $k \mapsto (1 + h / k)^k$ for $h > 0$ and positive integers $k$. -/
theorem one_add_div_pow_strictMono {h : ℝ} (hh : 0 < h) {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (h12 : k₁ < k₂) :
    (1 + h / (k₁ : ℝ)) ^ k₁ < (1 + h / (k₂ : ℝ)) ^ k₂ := by
  have hk₂ : 0 < k₂ := lt_trans hk₁ h12
  rw [add_comm (1 : ℝ), add_pow, add_comm (1 : ℝ), add_pow]
  simp only [one_pow, mul_one]
  have hsub : Finset.range (k₁ + 1) ⊆ Finset.range (k₂ + 1) :=
    Finset.range_mono (Nat.succ_le_succ h12.le)
  have hle_term : ∀ i ∈ Finset.range (k₁ + 1),
      (h / (k₁ : ℝ)) ^ i * (k₁.choose i : ℝ) ≤ (h / (k₂ : ℝ)) ^ i * (k₂.choose i : ℝ) := by
    intro i hi
    have hi1 : i ≤ k₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hi2 : i ≤ k₂ := hi1.trans h12.le
    rw [mul_comm, choose_mul_div_pow_eq h hk₁ hi1,
      mul_comm ((h / (k₂ : ℝ)) ^ i), choose_mul_div_pow_eq h hk₂ hi2]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine Finset.prod_le_prod₀ (fun j hj ↦ ?_) (fun j _ ↦ ?_)
    · have hj1 : j < k₁ := lt_of_lt_of_le (Finset.mem_range.mp hj) hi1
      have hjk : (j : ℝ) / (k₁ : ℝ) ≤ 1 := by
        rw [div_le_one (Nat.cast_pos.mpr hk₁)]
        exact_mod_cast hj1.le
      linarith
    · have hk12 : (k₁ : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast h12.le
      have hdiv : (j : ℝ) / (k₂ : ℝ) ≤ (j : ℝ) / (k₁ : ℝ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg j) (Nat.cast_pos.mpr hk₁) hk12
      linarith
  have hsum_le :
      ∑ i ∈ Finset.range (k₁ + 1), (h / (k₁ : ℝ)) ^ i * (k₁.choose i : ℝ) ≤
        ∑ i ∈ Finset.range (k₁ + 1), (h / (k₂ : ℝ)) ^ i * (k₂.choose i : ℝ) :=
    Finset.sum_le_sum hle_term
  have hmem_k2 : k₂ ∈ Finset.range (k₂ + 1) \ Finset.range (k₁ + 1) := by
    simp only [Finset.mem_sdiff, Finset.mem_range]
    omega
  have hdiff_pos :
      0 < ∑ i ∈ Finset.range (k₂ + 1) \ Finset.range (k₁ + 1),
        (h / (k₂ : ℝ)) ^ i * (k₂.choose i : ℝ) := by
    refine Finset.sum_pos' (fun i _ ↦ by positivity) ⟨k₂, hmem_k2, ?_⟩
    have hch : (k₂.choose k₂ : ℝ) = 1 := by simp
    rw [hch, mul_one]
    positivity
  have hsplit := Finset.sum_sdiff hsub
    (f := fun i ↦ (h / (k₂ : ℝ)) ^ i * (k₂.choose i : ℝ))
  linarith

/-- Weak monotonicity of $k \mapsto (1 + h / k)^k$ for $h \ge 0$ and positive integers $k$. -/
theorem one_add_div_pow_mono {h : ℝ} (hh : 0 ≤ h) {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (h12 : k₁ ≤ k₂) :
    (1 + h / (k₁ : ℝ)) ^ k₁ ≤ (1 + h / (k₂ : ℝ)) ^ k₂ := by
  rcases eq_or_lt_of_le hh with rfl | hh_pos
  · simp
  · rcases eq_or_lt_of_le h12 with rfl | h12_lt
    · exact le_rfl
    · exact (one_add_div_pow_strictMono hh_pos hk₁ h12_lt).le

/-- Weak monotonicity of $\zeta_{r,k}(c)$ with respect to $k \ge 1$. -/
theorem zeta_mono_k {r k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (h12 : k₁ ≤ k₂) (c : ℝ) :
    zeta r k₁ c ≤ zeta r k₂ c := by
  rw [zeta_def, zeta_def]
  have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ (⌊c⌋ - (r : ℤ)) := by positivity
  have hh : 0 ≤ (r : ℝ) + Int.fract c := add_nonneg (Nat.cast_nonneg r) (Int.fract_nonneg c)
  exact mul_le_mul_of_nonneg_left (one_add_div_pow_mono hh hk₁ h12) h2pos

/-- Strict monotonicity of $\zeta_{r,k}(c)$ with respect to $k \ge 1$ when $r + \{c\} > 0$. -/
theorem zeta_strictMono_k {r k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (h12 : k₁ < k₂) (c : ℝ)
    (hrt : 0 < (r : ℝ) + Int.fract c) : zeta r k₁ c < zeta r k₂ c := by
  rw [zeta_def, zeta_def]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (⌊c⌋ - (r : ℤ)) := by positivity
  exact mul_lt_mul_of_pos_left (one_add_div_pow_strictMono hrt hk₁ h12) h2pos

end

end Papers.arxiv_2307_15600
