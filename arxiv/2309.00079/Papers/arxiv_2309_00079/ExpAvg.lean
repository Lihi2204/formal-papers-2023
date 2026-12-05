module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matias D. Cattaneo, Jason M. Klusowski,
   Boris Shigida, "On the Implicit Bias of Adam", arXiv:2309.00079 (v4),
   https://arxiv.org/abs/2309.00079. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Exponential Moving Averaging Operators and Geometric Moment Bounds

This module formalizes the unnormalized and normalized exponential moving averaging operators
`rawExpAvg` and `expAvg` ($\mathrm{AV}_\gamma^n$), uniform bounds, exponential growth estimates,
and geometric polynomial moment bounds $\sum_{k=0}^n k^m \rho^k$ ($m = 0, 1, 2, 3, 4$) for
*On the Implicit Bias of Adam* (`arXiv:2309.00079v4`) by Matias D. Cattaneo,
Jason M. Klusowski, and Boris Shigida.

## Main declarations

* `Papers.«arxiv-2309.00079».rawExpAvg`, `expAvg`: Unnormalized and normalized exponential moving
  averaging operators.
* `Papers.«arxiv-2309.00079».rawExpAvg_succ`, `rawExpAvg_const`, `expAvg_const`, `expAvg_zero`:
  Recurrences and special evaluations.
* `Papers.«arxiv-2309.00079».abs_rawExpAvg_le`, `abs_expAvg_le`: Uniform bounds.
* `Papers.«arxiv-2309.00079».sum_geom_le`, `sum_mul_geom_le`, `sum_sq_mul_geom_le`,
  `sum_cube_mul_geom_le`, `sum_fourth_mul_geom_le`: Geometric polynomial moment bounds.
* `Papers.«arxiv-2309.00079».rawExpAvg_sub_le`, `expAvg_sub_le`, `rawExpAvg_exp_le`,
  `expAvg_exp_le`: Lag and exponential-sequence bounds.

## Source correspondence

* `main.tex`, Section 3 (exponential averaging operator $\mathrm{AV}_\gamma^n$)
* `main.tex`, Appendices B & D (exponentially weighted error bounds)
* `main.tex`, Appendix G (geometric series moment bounds)
-/

public section

namespace Papers.arxiv_2309_00079

open Set
open scoped BigOperators

/-- Unnormalized exponential moving average
$\sum_{k=0}^n \gamma^{n-k} (1 - \gamma) a_k$. -/
noncomputable def rawExpAvg (γ : ℝ) (n : ℕ) (a : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), γ ^ (n - k) * (1 - γ) * a k

/-- Definitional unfolding of `rawExpAvg`. -/
lemma rawExpAvg_def (γ : ℝ) (n : ℕ) (a : ℕ → ℝ) :
    rawExpAvg γ n a = ∑ k ∈ Finset.range (n + 1), γ ^ (n - k) * (1 - γ) * a k := by rfl

/-- Normalized exponential averaging operator
$\mathrm{AV}_\gamma^n[a_{\cdot}] =
\frac{1}{1 - \gamma^{n+1}} \sum_{k=0}^n \gamma^{n-k} (1 - \gamma) a_k$ (`main.tex:210`). -/
noncomputable def expAvg (γ : ℝ) (n : ℕ) (a : ℕ → ℝ) : ℝ :=
  (1 / (1 - γ ^ (n + 1))) * rawExpAvg γ n a

/-- Definitional unfolding of `expAvg`. -/
lemma expAvg_def (γ : ℝ) (n : ℕ) (a : ℕ → ℝ) :
    expAvg γ n a = (1 / (1 - γ ^ (n + 1))) * rawExpAvg γ n a := by rfl

@[simp]
lemma rawExpAvg_zero (γ : ℝ) (a : ℕ → ℝ) :
    rawExpAvg γ 0 a = (1 - γ) * a 0 := by
  simp [rawExpAvg]

/-- Exact normalized exponential average at decay parameter $\gamma = 0$. -/
@[simp]
lemma expAvg_zero (n : ℕ) (a : ℕ → ℝ) : expAvg 0 n a = a n := by
  unfold expAvg rawExpAvg
  rw [zero_pow (Nat.succ_ne_zero n), sub_zero, one_div_one, one_mul, Finset.sum_eq_single n]
  · simp
  · intro k hk hne
    rw [zero_pow (Nat.sub_ne_zero_of_lt (lt_of_le_of_ne
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hne)), zero_mul, zero_mul]
  · exact fun hmem ↦ False.elim (hmem (Finset.mem_range.mpr (Nat.lt_succ_self n)))

/-- One-step recurrence for the unnormalized exponential moving average. -/
lemma rawExpAvg_succ (γ : ℝ) (n : ℕ) (a : ℕ → ℝ) :
    rawExpAvg γ (n + 1) a = γ * rawExpAvg γ n a + (1 - γ) * a (n + 1) := by
  unfold rawExpAvg
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsub : n + 1 - k = (n - k) + 1 := Nat.succ_sub hle
  rw [hsub, pow_succ']
  ring

/-- Closed form of the unnormalized exponential moving average on a constant sequence. -/
lemma rawExpAvg_const (γ : ℝ) (n : ℕ) (c : ℝ) :
    rawExpAvg γ n (fun _ ↦ c) = (1 - γ ^ (n + 1)) * c := by
  induction n with
  | zero =>
    simp [rawExpAvg]
  | succ n ih =>
    rw [rawExpAvg_succ, ih]
    ring

/-- The normalized exponential average of a constant sequence is that constant. -/
lemma expAvg_const {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1) (n : ℕ) (c : ℝ) :
    expAvg γ n (fun _ ↦ c) = c := by
  have hpow : γ ^ (n + 1) < 1 := pow_lt_one₀ hγ.1.le hγ.2 (Nat.succ_ne_zero n)
  have hne : 1 - γ ^ (n + 1) ≠ 0 := sub_ne_zero.mpr hpow.ne'
  unfold expAvg
  rw [rawExpAvg_const]
  field_simp [hne]

/-- The unnormalized weights $\sum_{k=0}^n \gamma^{n-k}(1-\gamma) = 1 - \gamma^{n+1} \le 1$
for $\gamma \in (0, 1)$. -/
lemma rawExpAvg_one_le_one {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1) (n : ℕ) :
    rawExpAvg γ n (fun _ ↦ 1) ≤ 1 := by
  rw [rawExpAvg_const, mul_one]
  have hpow : 0 ≤ γ ^ (n + 1) := pow_nonneg hγ.1.le (n + 1)
  linarith

/-- Nonnegativity of `rawExpAvg` on squared sequences for $\gamma \in (0, 1)$. -/
lemma rawExpAvg_sq_nonneg {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) (n : ℕ) (a : ℕ → ℝ) :
    0 ≤ rawExpAvg ρ n (fun k ↦ (a k) ^ 2) :=
  Finset.sum_nonneg fun _k _ ↦
    mul_nonneg (mul_nonneg (pow_nonneg hρ.1.le _) (sub_nonneg.mpr hρ.2.le)) (sq_nonneg _)

/-- Nonnegativity of `expAvg` on squared sequences for $\gamma \in (0, 1)$. -/
lemma expAvg_sq_nonneg {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) (n : ℕ) (a : ℕ → ℝ) :
    0 ≤ expAvg ρ n (fun k ↦ (a k) ^ 2) :=
  mul_nonneg (one_div_nonneg.mpr
    (sub_pos.mpr (pow_lt_one₀ hρ.1.le hρ.2 (Nat.succ_ne_zero n))).le)
    (rawExpAvg_sq_nonneg hρ n a)

/-- Uniform absolute bound for `rawExpAvg`. -/
lemma abs_rawExpAvg_le {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1) (n : ℕ)
    {a : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B) (ha : ∀ k ≤ n, |a k| ≤ B) :
    |rawExpAvg γ n a| ≤ B := by
  unfold rawExpAvg
  calc
    |∑ k ∈ Finset.range (n + 1), γ ^ (n - k) * (1 - γ) * a k|
      ≤ ∑ k ∈ Finset.range (n + 1), |γ ^ (n - k) * (1 - γ) * a k| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range (n + 1), γ ^ (n - k) * (1 - γ) * B := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hpos : 0 ≤ γ ^ (n - k) * (1 - γ) :=
          mul_nonneg (pow_nonneg hγ.1.le _) (sub_nonneg.mpr hγ.2.le)
        rw [abs_mul, abs_of_nonneg hpos]
        exact mul_le_mul_of_nonneg_left
          (ha k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) hpos
    _ = rawExpAvg γ n (fun _ ↦ B) := rfl
    _ = (1 - γ ^ (n + 1)) * B := rawExpAvg_const γ n B
    _ ≤ 1 * B := by
        refine mul_le_mul_of_nonneg_right ?_ hB
        have : 0 ≤ γ ^ (n + 1) := pow_nonneg hγ.1.le _
        linarith
    _ = B := one_mul B

/-- Uniform absolute bound for `expAvg`. -/
lemma abs_expAvg_le {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1) (n : ℕ)
    {a : ℕ → ℝ} {B : ℝ} (ha : ∀ k ≤ n, |a k| ≤ B) :
    |expAvg γ n a| ≤ B := by
  have hpow : γ ^ (n + 1) < 1 := pow_lt_one₀ hγ.1.le hγ.2 (Nat.succ_ne_zero n)
  have hden : 0 < 1 - γ ^ (n + 1) := sub_pos.mpr hpow
  unfold expAvg
  rw [abs_mul, abs_of_pos (one_div_pos.mpr hden)]
  calc
    1 / (1 - γ ^ (n + 1)) * |rawExpAvg γ n a|
      ≤ 1 / (1 - γ ^ (n + 1)) *
          ∑ k ∈ Finset.range (n + 1), γ ^ (n - k) * (1 - γ) * B := by
        refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr hden.le)
        calc
          |rawExpAvg γ n a|
            ≤ ∑ k ∈ Finset.range (n + 1), |γ ^ (n - k) * (1 - γ) * a k| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k ∈ Finset.range (n + 1), γ ^ (n - k) * (1 - γ) * B := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              have hpos : 0 ≤ γ ^ (n - k) * (1 - γ) :=
                mul_nonneg (pow_nonneg hγ.1.le _) (sub_nonneg.mpr hγ.2.le)
              rw [abs_mul, abs_of_nonneg hpos]
              exact mul_le_mul_of_nonneg_left
                (ha k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) hpos
    _ = 1 / (1 - γ ^ (n + 1)) * ((1 - γ ^ (n + 1)) * B) := by
        rw [← rawExpAvg_const γ n B]; rfl
    _ = B := by field_simp [hden.ne']

/-- Index reversal $\sum_{k=0}^n \gamma^{n-k} f(n - k) = \sum_{k=0}^n \gamma^k f(k)$. -/
private lemma sum_range_reflect_sub {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    (∑ k ∈ Finset.range (n + 1), f (n - k)) = ∑ k ∈ Finset.range (n + 1), f k :=
  Finset.sum_range_reflect f (n + 1)

/-- Abel telescoping inequality for power-series moments $\sum_{k=0}^n k^d \rho^k$
with $\rho \in (0, 1)$ and $d \ge 1$. -/
private lemma one_sub_mul_sum_pow_mul_geom_le {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (n d : ℕ) (hd : 1 ≤ d) :
    (1 - ρ) * (∑ k ∈ Finset.range (n + 1), (k : ℝ) ^ d * ρ ^ k) ≤
      ρ * ∑ k ∈ Finset.range (n + 1), (((k + 1 : ℕ) : ℝ) ^ d - (k : ℝ) ^ d) * ρ ^ k := by
  have htel := Finset.sum_range_sub (fun k : ℕ ↦ (k : ℝ) ^ d * ρ ^ k) (n + 1)
  have hzero : ((0 : ℕ) : ℝ) ^ d = 0 := by
    rw [Nat.cast_zero]
    exact zero_pow (Nat.one_le_iff_ne_zero.mp hd)
  have hnonneg : 0 ≤ ((n + 1 : ℕ) : ℝ) ^ d * ρ ^ (n + 1) :=
    mul_nonneg (pow_nonneg (Nat.cast_nonneg _) d) (pow_nonneg hρ.1.le _)
  have hid : (1 - ρ) * (∑ k ∈ Finset.range (n + 1), (k : ℝ) ^ d * ρ ^ k) +
      ∑ k ∈ Finset.range (n + 1),
        (((k + 1 : ℕ) : ℝ) ^ d * ρ ^ (k + 1) - (k : ℝ) ^ d * ρ ^ k) =
      ρ * ∑ k ∈ Finset.range (n + 1), (((k + 1 : ℕ) : ℝ) ^ d - (k : ℝ) ^ d) * ρ ^ k := by
    rw [sub_mul, one_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_succ']
    ring
  linarith

/-- Zeroth geometric series bound:
$\sum_{k=0}^n \rho^k \le \frac{1}{1 - \rho}$ for $\rho \in (0, 1)$. -/
lemma sum_geom_le {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), ρ ^ k) ≤ 1 / (1 - ρ) := by
  have h1 : 0 < 1 - ρ := sub_pos.mpr hρ.2
  have h2 := rawExpAvg_one_le_one hρ n
  unfold rawExpAvg at h2
  have h3 : (∑ k ∈ Finset.range (n + 1), ρ ^ (n - k) * (1 - ρ) * 1) =
      (1 - ρ) * ∑ k ∈ Finset.range (n + 1), ρ ^ k := by
    rw [sum_range_reflect_sub n (fun k ↦ ρ ^ k * (1 - ρ) * 1), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [h3] at h2
  rwa [le_div_iff₀' h1]

/-- First geometric moment bound (`main.tex`, Appendix G):
$\sum_{k=0}^n k \rho^k \le \frac{\rho}{(1 - \rho)^2}$ for $\rho \in (0, 1)$. -/
lemma sum_mul_geom_le {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (k : ℝ) * ρ ^ k) ≤ ρ / (1 - ρ) ^ 2 := by
  have h1 : 0 < 1 - ρ := sub_pos.mpr hρ.2
  have hstep := one_sub_mul_sum_pow_mul_geom_le hρ n 1 le_rfl
  have hsimp : (∑ k ∈ Finset.range (n + 1), (((k + 1 : ℕ) : ℝ) ^ 1 - (k : ℝ) ^ 1) * ρ ^ k) =
      ∑ k ∈ Finset.range (n + 1), ρ ^ k := by
    refine Finset.sum_congr rfl fun k _ ↦ by push_cast; ring
  have hpow1 : (∑ k ∈ Finset.range (n + 1), (k : ℝ) ^ 1 * ρ ^ k) =
      ∑ k ∈ Finset.range (n + 1), (k : ℝ) * ρ ^ k := by
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsimp, hpow1] at hstep
  have h0 := sum_geom_le hρ n
  rw [le_div_iff₀' (sq_pos_of_pos h1)]
  have hm : (1 - ρ) * ((1 - ρ) * ∑ k ∈ Finset.range (n + 1), (k : ℝ) * ρ ^ k) ≤
      (1 - ρ) * (ρ * (1 / (1 - ρ))) := by
    refine mul_le_mul_of_nonneg_left ?_ h1.le
    exact hstep.trans (mul_le_mul_of_nonneg_left h0 hρ.1.le)
  calc
    (1 - ρ) ^ 2 * ∑ k ∈ Finset.range (n + 1), (k : ℝ) * ρ ^ k
      = (1 - ρ) * ((1 - ρ) * ∑ k ∈ Finset.range (n + 1), (k : ℝ) * ρ ^ k) := by ring
    _ ≤ (1 - ρ) * (ρ * (1 / (1 - ρ))) := hm
    _ = ρ := by field_simp [h1.ne']

/-- Second geometric moment bound (`main.tex`, Appendix G):
$\sum_{k=0}^n k^2 \rho^k \le \frac{\rho (1 + \rho)}{(1 - \rho)^3}$ for $\rho \in (0, 1)$. -/
lemma sum_sq_mul_geom_le {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (k : ℝ) ^ 2 * ρ ^ k) ≤ ρ * (1 + ρ) / (1 - ρ) ^ 3 := by
  have h1 : 0 < 1 - ρ := sub_pos.mpr hρ.2
  have hstep := one_sub_mul_sum_pow_mul_geom_le hρ n 2 (by decide)
  have hsimp : (∑ k ∈ Finset.range (n + 1), (((k + 1 : ℕ) : ℝ) ^ 2 - (k : ℝ) ^ 2) * ρ ^ k) =
      2 * (∑ k ∈ Finset.range (n + 1), (k : ℝ) * ρ ^ k) +
      ∑ k ∈ Finset.range (n + 1), ρ ^ k := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by push_cast; ring
  rw [hsimp] at hstep
  have h0 := sum_geom_le hρ n
  have hm1 := sum_mul_geom_le hρ n
  rw [le_div_iff₀' (pow_pos h1 3)]
  have hcomb : (1 - ρ) * (∑ k ∈ Finset.range (n + 1), (k : ℝ) ^ 2 * ρ ^ k) ≤
      ρ * (2 * (ρ / (1 - ρ) ^ 2) + 1 / (1 - ρ)) :=
    hstep.trans (mul_le_mul_of_nonneg_left (by linarith) hρ.1.le)
  have hm : (1 - ρ) ^ 2 * ((1 - ρ) * ∑ k ∈ Finset.range (n + 1), (k : ℝ) ^ 2 * ρ ^ k) ≤
      (1 - ρ) ^ 2 * (ρ * (2 * (ρ / (1 - ρ) ^ 2) + 1 / (1 - ρ))) :=
    mul_le_mul_of_nonneg_left hcomb (sq_nonneg _)
  calc
    (1 - ρ) ^ 3 * ∑ k ∈ Finset.range (n + 1), (k : ℝ) ^ 2 * ρ ^ k
      = (1 - ρ) ^ 2 * ((1 - ρ) * ∑ k ∈ Finset.range (n + 1), (k : ℝ) ^ 2 * ρ ^ k) := by ring
    _ ≤ (1 - ρ) ^ 2 * (ρ * (2 * (ρ / (1 - ρ) ^ 2) + 1 / (1 - ρ))) := hm
    _ = ρ * (1 + ρ) := by field_simp [h1.ne']; ring

/-- Third geometric moment bound (`main.tex`, Appendix G):
$\sum_{k=0}^n k^3 \rho^k \le \frac{\rho (1 + 4\rho + \rho^2)}{(1 - \rho)^4}$
for $\rho \in (0, 1)$. -/
lemma sum_cube_mul_geom_le {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (k : ℝ) ^ 3 * ρ ^ k) ≤
      ρ * (1 + 4 * ρ + ρ ^ 2) / (1 - ρ) ^ 4 := by
  have h1 : 0 < 1 - ρ := sub_pos.mpr hρ.2
  have hstep := one_sub_mul_sum_pow_mul_geom_le hρ n 3 (by decide)
  have hsimp : (∑ k ∈ Finset.range (n + 1), (((k + 1 : ℕ) : ℝ) ^ 3 - (k : ℝ) ^ 3) * ρ ^ k) =
      3 * (∑ k ∈ Finset.range (n + 1), (k : ℝ) ^ 2 * ρ ^ k) +
      3 * (∑ k ∈ Finset.range (n + 1), (k : ℝ) * ρ ^ k) +
      ∑ k ∈ Finset.range (n + 1), ρ ^ k := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by push_cast; ring
  rw [hsimp] at hstep
  have h0 := sum_geom_le hρ n
  have hm1 := sum_mul_geom_le hρ n
  have hm2 := sum_sq_mul_geom_le hρ n
  rw [le_div_iff₀' (pow_pos h1 4)]
  have hcomb : (1 - ρ) * (∑ k ∈ Finset.range (n + 1), (k : ℝ) ^ 3 * ρ ^ k) ≤
      ρ * (3 * (ρ * (1 + ρ) / (1 - ρ) ^ 3) + 3 * (ρ / (1 - ρ) ^ 2) + 1 / (1 - ρ)) :=
    hstep.trans (mul_le_mul_of_nonneg_left (by linarith) hρ.1.le)
  have hm : (1 - ρ) ^ 3 * ((1 - ρ) * ∑ k ∈ Finset.range (n + 1), (k : ℝ) ^ 3 * ρ ^ k) ≤
      (1 - ρ) ^ 3 *
        (ρ * (3 * (ρ * (1 + ρ) / (1 - ρ) ^ 3) + 3 * (ρ / (1 - ρ) ^ 2) + 1 / (1 - ρ))) :=
    mul_le_mul_of_nonneg_left hcomb (pow_nonneg h1.le 3)
  calc
    (1 - ρ) ^ 4 * ∑ k ∈ Finset.range (n + 1), (k : ℝ) ^ 3 * ρ ^ k
      = (1 - ρ) ^ 3 * ((1 - ρ) * ∑ k ∈ Finset.range (n + 1), (k : ℝ) ^ 3 * ρ ^ k) := by ring
    _ ≤ (1 - ρ) ^ 3 *
          (ρ * (3 * (ρ * (1 + ρ) / (1 - ρ) ^ 3) + 3 * (ρ / (1 - ρ) ^ 2) + 1 / (1 - ρ))) := hm
    _ = ρ * (1 + 4 * ρ + ρ ^ 2) := by field_simp [h1.ne']; ring

/-- Fourth geometric moment bound (`main.tex`, Appendix G):
$\sum_{k=0}^n k^4 \rho^k \le \frac{\rho (1 + 11\rho + 11\rho^2 + \rho^3)}{(1 - \rho)^5}$
for $\rho \in (0, 1)$. -/
lemma sum_fourth_mul_geom_le {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (k : ℝ) ^ 4 * ρ ^ k) ≤
      ρ * (1 + 11 * ρ + 11 * ρ ^ 2 + ρ ^ 3) / (1 - ρ) ^ 5 := by
  have h1 : 0 < 1 - ρ := sub_pos.mpr hρ.2
  have hstep := one_sub_mul_sum_pow_mul_geom_le hρ n 4 (by decide)
  have hsimp : (∑ k ∈ Finset.range (n + 1), (((k + 1 : ℕ) : ℝ) ^ 4 - (k : ℝ) ^ 4) * ρ ^ k) =
      4 * (∑ k ∈ Finset.range (n + 1), (k : ℝ) ^ 3 * ρ ^ k) +
      6 * (∑ k ∈ Finset.range (n + 1), (k : ℝ) ^ 2 * ρ ^ k) +
      4 * (∑ k ∈ Finset.range (n + 1), (k : ℝ) * ρ ^ k) +
      ∑ k ∈ Finset.range (n + 1), ρ ^ k := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by push_cast; ring
  rw [hsimp] at hstep
  have h0 := sum_geom_le hρ n
  have hm1 := sum_mul_geom_le hρ n
  have hm2 := sum_sq_mul_geom_le hρ n
  have hm3 := sum_cube_mul_geom_le hρ n
  rw [le_div_iff₀' (pow_pos h1 5)]
  have hcomb : (1 - ρ) * (∑ k ∈ Finset.range (n + 1), (k : ℝ) ^ 4 * ρ ^ k) ≤
      ρ * (4 * (ρ * (1 + 4 * ρ + ρ ^ 2) / (1 - ρ) ^ 4) +
        6 * (ρ * (1 + ρ) / (1 - ρ) ^ 3) + 4 * (ρ / (1 - ρ) ^ 2) + 1 / (1 - ρ)) :=
    hstep.trans (mul_le_mul_of_nonneg_left (by linarith) hρ.1.le)
  have hm : (1 - ρ) ^ 4 * ((1 - ρ) * ∑ k ∈ Finset.range (n + 1), (k : ℝ) ^ 4 * ρ ^ k) ≤
      (1 - ρ) ^ 4 *
        (ρ * (4 * (ρ * (1 + 4 * ρ + ρ ^ 2) / (1 - ρ) ^ 4) +
          6 * (ρ * (1 + ρ) / (1 - ρ) ^ 3) + 4 * (ρ / (1 - ρ) ^ 2) + 1 / (1 - ρ))) :=
    mul_le_mul_of_nonneg_left hcomb (pow_nonneg h1.le 4)
  calc
    (1 - ρ) ^ 5 * ∑ k ∈ Finset.range (n + 1), (k : ℝ) ^ 4 * ρ ^ k
      = (1 - ρ) ^ 4 * ((1 - ρ) * ∑ k ∈ Finset.range (n + 1), (k : ℝ) ^ 4 * ρ ^ k) := by ring
    _ ≤ (1 - ρ) ^ 4 *
          (ρ * (4 * (ρ * (1 + 4 * ρ + ρ ^ 2) / (1 - ρ) ^ 4) +
            6 * (ρ * (1 + ρ) / (1 - ρ) ^ 3) + 4 * (ρ / (1 - ρ) ^ 2) + 1 / (1 - ρ))) := hm
    _ = ρ * (1 + 11 * ρ + 11 * ρ ^ 2 + ρ ^ 3) := by field_simp [h1.ne']; ring

/-- Weighted lag bound $(1 - \rho) \sum_{k=0}^n \rho^{n-k} (n - k) \le \frac{\rho}{1 - \rho}$. -/
lemma rawExpAvg_sub_le {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) (n : ℕ) :
    rawExpAvg ρ n (fun k ↦ ((n - k : ℕ) : ℝ)) ≤ ρ / (1 - ρ) := by
  have h1 : 0 < 1 - ρ := sub_pos.mpr hρ.2
  have href : rawExpAvg ρ n (fun k ↦ ((n - k : ℕ) : ℝ)) =
      (1 - ρ) * ∑ k ∈ Finset.range (n + 1), (k : ℝ) * ρ ^ k := by
    unfold rawExpAvg
    rw [sum_range_reflect_sub n (fun k ↦ ρ ^ k * (1 - ρ) * (k : ℝ)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [href]
  calc
    (1 - ρ) * ∑ k ∈ Finset.range (n + 1), (k : ℝ) * ρ ^ k
      ≤ (1 - ρ) * (ρ / (1 - ρ) ^ 2) :=
        mul_le_mul_of_nonneg_left (sum_mul_geom_le hρ n) h1.le
    _ = ρ / (1 - ρ) := by field_simp [h1.ne']

private lemma one_sub_sq_mul_sum_mul_geom_eq (γ : ℝ) (n : ℕ) :
    (1 - γ) ^ 2 * ∑ k ∈ Finset.range (n + 1), (k : ℝ) * γ ^ k =
      γ * (1 - γ ^ (n + 1)) - ((n + 1 : ℕ) : ℝ) * γ ^ (n + 1) * (1 - γ) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; rw [pow_succ']; ring

/-- Weighted lag bound for normalized exponential averaging with $\gamma \in [0, 1)$. -/
lemma expAvg_sub_le {γ : ℝ} (hγ : γ ∈ Ico (0 : ℝ) 1) (n : ℕ) :
    expAvg γ n (fun k ↦ ((n - k : ℕ) : ℝ)) ≤ γ / (1 - γ) := by
  have h1 : 0 < 1 - γ := sub_pos.mpr hγ.2
  have hden : 0 < 1 - γ ^ (n + 1) := sub_pos.mpr (pow_lt_one₀ hγ.1 hγ.2 (Nat.succ_ne_zero n))
  have href : rawExpAvg γ n (fun k ↦ ((n - k : ℕ) : ℝ)) =
      (1 - γ) * ∑ k ∈ Finset.range (n + 1), (k : ℝ) * γ ^ k := by
    unfold rawExpAvg
    rw [sum_range_reflect_sub n (fun k ↦ γ ^ k * (1 - γ) * (k : ℝ)), Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hid := one_sub_sq_mul_sum_mul_geom_eq γ n
  have hnonneg : 0 ≤ ((n + 1 : ℕ) : ℝ) * γ ^ (n + 1) * (1 - γ) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hγ.1 _)) h1.le
  unfold expAvg; rw [href, one_div, inv_mul_eq_div, div_le_div_iff₀ hden h1]; linarith

/-- Exponentially growing geometric average bound (`main.tex`, Appendices B & D):
for $\gamma \in (0, 1)$ and $c \ge 0$,
$\sum_{k=0}^n \gamma^{n-k} (1 - \gamma) e^{c k} \le (1 - \gamma^{n+1}) e^{c n} \le e^{c n}$. -/
lemma rawExpAvg_exp_le {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1) {c : ℝ} (hc : 0 ≤ c) (n : ℕ) :
    rawExpAvg γ n (fun k ↦ Real.exp (c * (k : ℝ))) ≤
      (1 - γ ^ (n + 1)) * Real.exp (c * (n : ℝ)) := by
  unfold rawExpAvg
  calc
    ∑ k ∈ Finset.range (n + 1), γ ^ (n - k) * (1 - γ) * Real.exp (c * (k : ℝ))
      ≤ ∑ k ∈ Finset.range (n + 1), γ ^ (n - k) * (1 - γ) * Real.exp (c * (n : ℝ)) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hpos : 0 ≤ γ ^ (n - k) * (1 - γ) :=
          mul_nonneg (pow_nonneg hγ.1.le _) (sub_nonneg.mpr hγ.2.le)
        have hkn : (k : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hkn hc)) hpos
    _ = rawExpAvg γ n (fun _ ↦ Real.exp (c * (n : ℝ))) := rfl
    _ = (1 - γ ^ (n + 1)) * Real.exp (c * (n : ℝ)) :=
        rawExpAvg_const γ n (Real.exp (c * (n : ℝ)))

/-- Normalized exponential average bound on $e^{c k}$ (`main.tex`, Appendix D):
$\mathrm{AV}_\gamma^n[e^{c \cdot}] \le e^{c n}$. -/
lemma expAvg_exp_le {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1) {c : ℝ} (hc : 0 ≤ c) (n : ℕ) :
    expAvg γ n (fun k ↦ Real.exp (c * (k : ℝ))) ≤ Real.exp (c * (n : ℝ)) := by
  have hpow : γ ^ (n + 1) < 1 := pow_lt_one₀ hγ.1.le hγ.2 (Nat.succ_ne_zero n)
  have hden : 0 < 1 - γ ^ (n + 1) := sub_pos.mpr hpow
  unfold expAvg
  calc
    1 / (1 - γ ^ (n + 1)) * rawExpAvg γ n (fun k ↦ Real.exp (c * (k : ℝ)))
      ≤ 1 / (1 - γ ^ (n + 1)) * ((1 - γ ^ (n + 1)) * Real.exp (c * (n : ℝ))) :=
        mul_le_mul_of_nonneg_left (rawExpAvg_exp_le hγ hc n) (one_div_nonneg.mpr hden.le)
    _ = Real.exp (c * (n : ℝ)) := by field_simp [hden.ne']

end Papers.arxiv_2309_00079
