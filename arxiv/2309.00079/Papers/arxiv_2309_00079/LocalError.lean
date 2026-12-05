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

public import Papers.arxiv_2309_00079.CalculusBounds
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Local Truncation Error Analysis for RMSProp and Adam

This module formalizes the monotone exponential-average lag bounds, explicit local error
constants, step-by-step gradient-difference expansions along modified ODE trajectories, and
$O(h^3)$ local truncation error theorems for all four adaptive optimization algorithms
(RMSProp and Adam, with $\varepsilon$ outside and inside the square root) in
*On the Implicit Bias of Adam* (`arXiv:2309.00079v4`) by Matias D. Cattaneo,
Jason M. Klusowski, and Boris Shigida.

## Main declarations

* `Papers.«arxiv-2309.00079».genAvg_monotone_lag_le`, `genAvg_lag_le`, `genAvg_lag_sq_le`:
  Monotone weighted lag bounds for normalized and unnormalized exponential averages.
* `Papers.«arxiv-2309.00079».constFirstOrderDiff`, `constSecondOrderDiff`,
  `constNumSecondOrderDiff`, `constParamDerFirstOrder`, `constFrDerHBound`,
  `constLocalErrorRaw`, `constLocalError`: Explicit uniform local error constants.
* `Papers.«arxiv-2309.00079».gen_grad_e_to_nth_point_n_k`, `lem_grad_e_to_nth_point_n_k`,
  `gen_c1_c2_n_l_1_bound`, `lem_c1_c2_n_l_1_bound`, `gen_grad_e_to_nth_point`,
  `lem_grad_e_to_nth_point`, `gen_grad_e_squared_first_order`, `lem_grad_e_squared_first_order`,
  `gen_grad_e_squared_second_order`, `lem_grad_e_squared_second_order`, `gen_num_second_order`,
  `gen_roots_in_denominators_first_order`, `lem_roots_in_denominators_first_order`:
  Trajectory gradient-difference and inverse-root perturbation bounds.
* `Papers.«arxiv-2309.00079».gen_local_error_bound`, `rmsprop_outside_local_error_bound`,
  `rmsprop_inside_local_error_bound`, `adam_outside_local_error_bound`,
  `adam_inside_local_error_bound`: $O(h^3)$ local error bounds for all four algorithms.

## Source correspondence

* `main.tex`, Appendix B, Theorem B.3 (`th:local-error-bound`, RMSProp with $\varepsilon$ outside)
* `main.tex`, Appendix C, Theorem C.3 (`th:mod-rmsprop-local-error-bound`, RMSProp with
  $\varepsilon$ inside)
* `main.tex`, Appendix D, Theorem D.3 (`th:adam-local-error-bound`, Adam with $\varepsilon$ outside)
* `main.tex`, Appendix E, Theorem E.3 (`th:adam-inside-local-error-bound`, Adam with
  $\varepsilon$ inside)
* `main.tex`, Appendix G, Lemmas G.1–G.5 (`sec:proof-of-local-error-bound`)

## Formalization notes

The second-order squared-gradient expansion uses the exact algebraic identity
$a^2 - b^2 - 2 b K h = 2 b (a - b - K h) + (a - b)^2$, avoiding both the dropped $K^2 h^2$ term
and any restriction $h < 1$, so the local error bounds hold uniformly for all $h \in (0, T]$.
-/

public section

namespace Papers.arxiv_2309_00079

open Set Filter
open scoped BigOperators Topology

/-! ### 1. Monotone Weighted Lag Bounds for `genAvg` -/

private lemma one_sub_mul_geom_sum (γ : ℝ) (m : ℕ) :
    (1 - γ) * ∑ k ∈ Finset.range (m + 1), γ ^ k = 1 - γ ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ']; ring

private lemma rawExpAvg_reflect_eq (γ : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    rawExpAvg γ n (fun k ↦ f (n - k)) = (1 - γ) * ∑ k ∈ Finset.range (n + 1), f k * γ ^ k := by
  rw [rawExpAvg_def]
  have hcongr : (∑ k ∈ Finset.range (n + 1), γ ^ (n - k) * (1 - γ) * f (n - k)) =
      ∑ k ∈ Finset.range (n + 1), γ ^ k * (1 - γ) * f k := by
    simpa [Nat.succ_sub_succ_eq_sub] using
      Finset.sum_range_reflect (fun k ↦ γ ^ k * (1 - γ) * f k) (n + 1)
  rw [hcongr, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma monotone_weighted_ratio_le {γ : ℝ} (hγ : 0 ≤ γ) {f : ℕ → ℝ}
    (hf_mono : Monotone f) (n d : ℕ) :
    (∑ k ∈ Finset.range (n + 1), f k * γ ^ k) * (∑ k ∈ Finset.range (n + d + 1), γ ^ k) ≤
      (∑ k ∈ Finset.range (n + d + 1), f k * γ ^ k) * (∑ k ∈ Finset.range (n + 1), γ ^ k) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep : (∑ k ∈ Finset.range (n + 1), f k * γ ^ k) ≤
        f (n + d + 1) * ∑ k ∈ Finset.range (n + 1), γ ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      exact mul_le_mul_of_nonneg_right (hf_mono (by omega)) (pow_nonneg hγ k)
    have hmul := mul_le_mul_of_nonneg_right hstep (pow_nonneg hγ (n + d + 1))
    have hadd : n + (d + 1) + 1 = (n + d + 1) + 1 := by omega
    rw [hadd, Finset.sum_range_succ (fun k ↦ γ ^ k) (n + d + 1),
      Finset.sum_range_succ (fun k ↦ f k * γ ^ k) (n + d + 1), mul_add, add_mul]
    linarith

/-- Uniform bound for exponential averages of monotone nonnegative lag functions: if $f$ is
monotone and nonnegative and $(1 - \gamma) \sum_{k=0}^N f(k) \gamma^k \le B$ for all $N$, then
both the normalized and unnormalized exponential averages of $k \mapsto f(n - k)$ are bounded
by $B$. -/
lemma genAvg_monotone_lag_le (normR : Bool) {γ : ℝ} (hγ : γ ∈ Ico (0 : ℝ) 1) (n : ℕ)
    {f : ℕ → ℝ} (hf_mono : Monotone f) (hf_nn : ∀ k, 0 ≤ f k) {B : ℝ}
    (hB : ∀ N : ℕ, (1 - γ) * ∑ k ∈ Finset.range (N + 1), f k * γ ^ k ≤ B) :
    genAvg normR γ n (fun k ↦ f (n - k)) ≤ B := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ.2
  have hB0 : 0 ≤ B := by
    have h0 : (1 - γ) * f 0 ≤ B := by simpa using hB 0
    exact (mul_nonneg h1γ.le (hf_nn 0)).trans h0
  have hden_pos : 0 < 1 - γ ^ (n + 1) :=
    sub_pos.mpr (pow_lt_one₀ hγ.1 hγ.2 (Nat.succ_ne_zero n))
  have hraw : (1 - γ) * ∑ k ∈ Finset.range (n + 1), f k * γ ^ k ≤ B * (1 - γ ^ (n + 1)) := by
    have hbound : ∀ d : ℕ,
        ((1 - γ) * ∑ k ∈ Finset.range (n + 1), f k * γ ^ k) * (1 - γ ^ (n + d + 1)) ≤
          B * (1 - γ ^ (n + 1)) := fun d ↦ by
      have hmul := mul_le_mul_of_nonneg_left (monotone_weighted_ratio_le hγ.1 hf_mono n d)
        (sq_nonneg (1 - γ))
      have hlhs : (1 - γ) ^ 2 * ((∑ k ∈ Finset.range (n + 1), f k * γ ^ k) *
            ∑ k ∈ Finset.range (n + d + 1), γ ^ k) =
          ((1 - γ) * ∑ k ∈ Finset.range (n + 1), f k * γ ^ k) * (1 - γ ^ (n + d + 1)) := by
        rw [← one_sub_mul_geom_sum γ (n + d)]; ring
      have hrhs : (1 - γ) ^ 2 * ((∑ k ∈ Finset.range (n + d + 1), f k * γ ^ k) *
            ∑ k ∈ Finset.range (n + 1), γ ^ k) =
          ((1 - γ) * ∑ k ∈ Finset.range (n + d + 1), f k * γ ^ k) * (1 - γ ^ (n + 1)) := by
        rw [← one_sub_mul_geom_sum γ n]; ring
      rw [hlhs, hrhs] at hmul
      exact hmul.trans (mul_le_mul_of_nonneg_right (hB (n + d)) hden_pos.le)
    have htend0 : Tendsto (fun d : ℕ ↦ γ ^ (n + d + 1)) atTop (𝓝 0) := by
      have heq : (fun d : ℕ ↦ γ ^ (n + d + 1)) = fun d : ℕ ↦ γ ^ (n + 1) * γ ^ d :=
        funext fun d ↦ by rw [← pow_add]; congr 1; omega
      rw [heq]
      simpa [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hγ.1 hγ.2).const_mul (γ ^ (n + 1))
    have htend := (tendsto_const_nhds (x := (1 : ℝ)).sub htend0).const_mul
      ((1 - γ) * ∑ k ∈ Finset.range (n + 1), f k * γ ^ k)
    simpa [sub_zero, mul_one] using le_of_tendsto htend (Filter.Eventually.of_forall hbound)
  cases normR
  · rw [genAvg_false, rawExpAvg_reflect_eq]
    have hle1 : 1 - γ ^ (n + 1) ≤ 1 := by linarith [pow_nonneg hγ.1 (n + 1)]
    exact hraw.trans (by simpa [mul_one] using mul_le_mul_of_nonneg_left hle1 hB0)
  · rw [genAvg_true, expAvg_def, rawExpAvg_reflect_eq, one_div, inv_mul_eq_div,
      div_le_iff₀ hden_pos]
    exact hraw

/-- First-order weighted lag bound for `genAvg`:
$\mathrm{genAvg}(\text{normR}, \gamma, n, k \mapsto n - k) \le \frac{\gamma}{1 - \gamma}$. -/
lemma genAvg_lag_le (normR : Bool) {γ : ℝ} (hγ : γ ∈ Ico (0 : ℝ) 1) (n : ℕ) :
    genAvg normR γ n (fun k ↦ ((n - k : ℕ) : ℝ)) ≤ γ / (1 - γ) := by
  refine genAvg_monotone_lag_le normR hγ n Nat.mono_cast (fun k ↦ Nat.cast_nonneg k) fun N ↦ ?_
  rcases eq_or_lt_of_le hγ.1 with rfl | hγ_pos
  · have hsum : ∑ k ∈ Finset.range (N + 1), (k : ℝ) * (0 : ℝ) ^ k = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by cases k <;> simp
    rw [hsum, mul_zero]; simp
  · have h1γ : 0 < 1 - γ := sub_pos.mpr hγ.2
    exact (mul_le_mul_of_nonneg_left (sum_mul_geom_le ⟨hγ_pos, hγ.2⟩ N) h1γ.le).trans
      (le_of_eq (by field_simp [h1γ.ne']))

/-- Second-order weighted lag bound for `genAvg`:
$\mathrm{genAvg}(\text{normR}, \gamma, n, k \mapsto (n - k)^2) \le
\frac{\gamma (1 + \gamma)}{(1 - \gamma)^2}$. -/
lemma genAvg_lag_sq_le (normR : Bool) {γ : ℝ} (hγ : γ ∈ Ico (0 : ℝ) 1) (n : ℕ) :
    genAvg normR γ n (fun k ↦ ((n - k : ℕ) : ℝ) ^ 2) ≤ γ * (1 + γ) / (1 - γ) ^ 2 := by
  refine genAvg_monotone_lag_le normR hγ n
    (fun a b hab ↦ pow_le_pow_left₀ (Nat.cast_nonneg a) (Nat.mono_cast hab) 2)
    (fun k ↦ sq_nonneg _) fun N ↦ ?_
  rcases eq_or_lt_of_le hγ.1 with rfl | hγ_pos
  · have hsum : ∑ k ∈ Finset.range (N + 1), (k : ℝ) ^ 2 * (0 : ℝ) ^ k = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by cases k <;> simp
    rw [hsum, mul_zero]; simp
  · have h1γ : 0 < 1 - γ := sub_pos.mpr hγ.2
    exact (mul_le_mul_of_nonneg_left (sum_sq_mul_geom_le ⟨hγ_pos, hγ.2⟩ N) h1γ.le).trans
      (le_of_eq (by field_simp [h1γ.ne']))

private lemma genAvg_sub (normR : Bool) (γ : ℝ) (n : ℕ) (a b : ℕ → ℝ) :
    genAvg normR γ n a - genAvg normR γ n b = genAvg normR γ n (fun k ↦ a k - b k) := by
  simp_rw [genAvg_eq_sum, ← Finset.sum_sub_distrib, ← mul_sub]

private lemma genAvg_add (normR : Bool) (γ : ℝ) (n : ℕ) (a b : ℕ → ℝ) :
    genAvg normR γ n a + genAvg normR γ n b = genAvg normR γ n (fun k ↦ a k + b k) := by
  simp_rw [genAvg_eq_sum, ← Finset.sum_add_distrib, ← mul_add]

private lemma genAvg_const_mul (normR : Bool) (γ : ℝ) (n : ℕ) (c : ℝ) (a : ℕ → ℝ) :
    c * genAvg normR γ n a = genAvg normR γ n (fun k ↦ c * a k) := by
  simp_rw [genAvg_eq_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma abs_genAvg_le_genAvg (normR : Bool) {γ : ℝ} (hγ : γ ∈ Ico (0 : ℝ) 1) (n : ℕ)
    {a b : ℕ → ℝ} (hab : ∀ k ≤ n, |a k| ≤ b k) : |genAvg normR γ n a| ≤ genAvg normR γ n b := by
  simp_rw [genAvg_eq_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
  have hw := avgWeight_nonneg (norm := normR) hγ n k
  rw [abs_mul, abs_of_nonneg hw]
  exact mul_le_mul_of_nonneg_left (hab k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) hw

/-! ### 2. Explicit Local Error Constants -/

/-- Uniform first-order constant for the squared-gradient average discrepancy along the modified
ODE trajectory. -/
noncomputable def constFirstOrderDiff (p : ℕ) (M₁ M₂ ρ D₁ : ℝ) : ℝ :=
  2 * M₁ * constC7 p M₂ D₁ * (ρ / (1 - ρ))

/-- Definitional unfolding of `constFirstOrderDiff`. -/
lemma constFirstOrderDiff_def (p : ℕ) (M₁ M₂ ρ D₁ : ℝ) :
    constFirstOrderDiff p M₁ M₂ ρ D₁ = 2 * M₁ * constC7 p M₂ D₁ * (ρ / (1 - ρ)) := by rfl

/-- Nonnegativity of `constFirstOrderDiff`. -/
lemma constFirstOrderDiff_nonneg (p : ℕ) {M₁ M₂ ρ D₁ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hρ : ρ ∈ Ico (0 : ℝ) 1) (hD₁ : 0 ≤ D₁) : 0 ≤ constFirstOrderDiff p M₁ M₂ ρ D₁ := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ.2; have hρ0 : 0 ≤ ρ := hρ.1
  rw [constFirstOrderDiff_def, constC7_def]; positivity

/-- Uniform second-order constant for the squared-gradient average remainder along the modified
ODE trajectory. Uses the exact identity $a^2 - b^2 - 2 b K h = 2 b (a - b - K h) + (a - b)^2$
and therefore holds uniformly for all $h \in (0, T]$ without any smallness restriction on $h$. -/
noncomputable def constSecondOrderDiff (p : ℕ) (M₁ M₂ M₃ R ε β ρ D₁ D₂ : ℝ) : ℝ :=
  M₁ * (constC19 p M₂ M₃ D₁ D₂ + 2 * adamConstC8 p M₁ M₂ R ε β ρ) * (ρ / (1 - ρ)) +
    (M₁ * constC13 p M₁ M₂ M₃ R ε D₁ + constC7 p M₂ D₁ ^ 2) * (ρ * (1 + ρ) / (1 - ρ) ^ 2)

/-- Definitional unfolding of `constSecondOrderDiff`. -/
lemma constSecondOrderDiff_def (p : ℕ) (M₁ M₂ M₃ R ε β ρ D₁ D₂ : ℝ) :
    constSecondOrderDiff p M₁ M₂ M₃ R ε β ρ D₁ D₂ =
      M₁ * (constC19 p M₂ M₃ D₁ D₂ + 2 * adamConstC8 p M₁ M₂ R ε β ρ) * (ρ / (1 - ρ)) +
        (M₁ * constC13 p M₁ M₂ M₃ R ε D₁ + constC7 p M₂ D₁ ^ 2) *
          (ρ * (1 + ρ) / (1 - ρ) ^ 2) := by rfl

/-- Nonnegativity of `constSecondOrderDiff`. -/
lemma constSecondOrderDiff_nonneg (p : ℕ) {M₁ M₂ M₃ R ε β ρ D₁ D₂ : ℝ} (hM₁ : 0 ≤ M₁)
    (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃) (hR : 0 < R) (hε : 0 ≤ ε) (hβ : β ∈ Ico (0 : ℝ) 1)
    (hρ : ρ ∈ Ico (0 : ℝ) 1) (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) :
    0 ≤ constSecondOrderDiff p M₁ M₂ M₃ R ε β ρ D₁ D₂ := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ.2; have h1β : 0 < 1 - β := sub_pos.mpr hβ.2
  have h1pβ : 0 < 1 + β := by linarith [hβ.1]
  have hρ0 : 0 ≤ ρ := hρ.1; have h1pρ : 0 < 1 + ρ := by linarith
  have hRε : 0 < R + ε := by linarith
  simp only [constSecondOrderDiff_def, constC19_def, adamConstC8_def, constC5_def, constC6_def,
    constC13_def, constC12_def, constC11_def, constC7_def]; positivity

/-- Uniform second-order constant for the first-moment numerator remainder along the modified ODE
trajectory. Vanishes identically when $\beta = 0$. -/
noncomputable def constNumSecondOrderDiff (p : ℕ) (M₁ M₂ M₃ R ε β ρ D₁ D₂ : ℝ) : ℝ :=
  (constC19 p M₂ M₃ D₁ D₂ / 2 + adamConstC8 p M₁ M₂ R ε β ρ) * (β / (1 - β)) +
    (constC13 p M₁ M₂ M₃ R ε D₁ / 2) * (β * (1 + β) / (1 - β) ^ 2)

/-- Definitional unfolding of `constNumSecondOrderDiff`. -/
lemma constNumSecondOrderDiff_def (p : ℕ) (M₁ M₂ M₃ R ε β ρ D₁ D₂ : ℝ) :
    constNumSecondOrderDiff p M₁ M₂ M₃ R ε β ρ D₁ D₂ =
      (constC19 p M₂ M₃ D₁ D₂ / 2 + adamConstC8 p M₁ M₂ R ε β ρ) * (β / (1 - β)) +
        (constC13 p M₁ M₂ M₃ R ε D₁ / 2) * (β * (1 + β) / (1 - β) ^ 2) := by rfl

/-- At $\beta = 0$, the numerator second-order constant vanishes identically. -/
@[simp] lemma constNumSecondOrderDiff_zero (p : ℕ) (M₁ M₂ M₃ R ε ρ D₁ D₂ : ℝ) :
    constNumSecondOrderDiff p M₁ M₂ M₃ R ε 0 ρ D₁ D₂ = 0 := by simp [constNumSecondOrderDiff_def]

/-- Nonnegativity of `constNumSecondOrderDiff`. -/
lemma constNumSecondOrderDiff_nonneg (p : ℕ) {M₁ M₂ M₃ R ε β ρ D₁ D₂ : ℝ} (hM₁ : 0 ≤ M₁)
    (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃) (hR : 0 < R) (hε : 0 ≤ ε) (hβ : β ∈ Ico (0 : ℝ) 1)
    (hρ : ρ ∈ Ico (0 : ℝ) 1) (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) :
    0 ≤ constNumSecondOrderDiff p M₁ M₂ M₃ R ε β ρ D₁ D₂ := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ.2; have h1β : 0 < 1 - β := sub_pos.mpr hβ.2
  have hβ0 : 0 ≤ β := hβ.1; have h1pβ : 0 < 1 + β := by linarith
  have hρ0 : 0 ≤ ρ := hρ.1; have hRε : 0 < R + ε := by linarith
  simp only [constNumSecondOrderDiff_def, constC19_def, adamConstC8_def, constC5_def, constC6_def,
    constC13_def, constC12_def, constC11_def]; positivity

/-- Uniform coefficient of $h$ in the coordinatewise residual between the modified ODE vector
field and $-M_j^{(n)} / (R_j^{(n)} + \varepsilon)$. -/
noncomputable def constParamDerFirstOrder (p : ℕ) (M₁ M₂ R ε β ρ : ℝ) : ℝ :=
  (M₁ * (2 * constC5 p M₁ M₂ R ε ρ + constC6 p M₁ M₂ R ε)) / (2 * (R + ε) ^ 2 * R) +
    ((1 + β) / (1 - β)) * ((p : ℝ) * M₁ * M₂) / (2 * (R + ε) ^ 2)

/-- Definitional unfolding of `constParamDerFirstOrder`. -/
lemma constParamDerFirstOrder_def (p : ℕ) (M₁ M₂ R ε β ρ : ℝ) :
    constParamDerFirstOrder p M₁ M₂ R ε β ρ =
      (M₁ * (2 * constC5 p M₁ M₂ R ε ρ + constC6 p M₁ M₂ R ε)) / (2 * (R + ε) ^ 2 * R) +
        ((1 + β) / (1 - β)) * ((p : ℝ) * M₁ * M₂) / (2 * (R + ε) ^ 2) := by rfl

/-- Nonnegativity of `constParamDerFirstOrder`. -/
lemma constParamDerFirstOrder_nonneg (p : ℕ) {M₁ M₂ R ε β ρ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hR : 0 < R) (hε : 0 ≤ ε) (hβ : β ∈ Ico (0 : ℝ) 1) (hρ : ρ ∈ Ico (0 : ℝ) 1) :
    0 ≤ constParamDerFirstOrder p M₁ M₂ R ε β ρ := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ.2; have h1β : 0 < 1 - β := sub_pos.mpr hβ.2
  have h1pβ : 0 < 1 + β := by linarith [hβ.1]
  have hρ0 : 0 ≤ ρ := hρ.1; have hRε : 0 < R + ε := by linarith
  simp only [constParamDerFirstOrder_def, constC5_def, constC6_def]; positivity

/-- Uniform coefficient of $h$ in the directional derivative perturbation of the main quotient
$M_j^{(n)} / (R_j^{(n)} + \varepsilon)$. -/
noncomputable def constFrDerHBound (p : ℕ) (M₁ M₂ R ε β ρ : ℝ) : ℝ :=
  ((p : ℝ) * M₂ / (R + ε) + M₁ ^ 2 * M₂ * (p : ℝ) / ((R + ε) ^ 2 * R)) *
    constParamDerFirstOrder p M₁ M₂ R ε β ρ

/-- Definitional unfolding of `constFrDerHBound`. -/
lemma constFrDerHBound_def (p : ℕ) (M₁ M₂ R ε β ρ : ℝ) :
    constFrDerHBound p M₁ M₂ R ε β ρ =
      ((p : ℝ) * M₂ / (R + ε) + M₁ ^ 2 * M₂ * (p : ℝ) / ((R + ε) ^ 2 * R)) *
        constParamDerFirstOrder p M₁ M₂ R ε β ρ := by rfl

/-- Nonnegativity of `constFrDerHBound`. -/
lemma constFrDerHBound_nonneg (p : ℕ) {M₁ M₂ R ε β ρ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hR : 0 < R) (hε : 0 ≤ ε) (hβ : β ∈ Ico (0 : ℝ) 1) (hρ : ρ ∈ Ico (0 : ℝ) 1) :
    0 ≤ constFrDerHBound p M₁ M₂ R ε β ρ := by
  have hRε : 0 < R + ε := by linarith
  have hp := constParamDerFirstOrder_nonneg p hM₁ hM₂ hR hε hβ hρ
  rw [constFrDerHBound_def]; positivity

/-- Unclamped $O(h^3)$ local truncation error constant assembled from the third-order Taylor
remainder, directional-derivative residual, and denominator/numerator perturbation bounds. -/
noncomputable def constLocalErrorRaw (p : ℕ) (M₁ M₂ M₃ M₄ R ε β ρ T : ℝ) : ℝ :=
  let D₁ := adamConstD1 p M₁ M₂ R ε β ρ T
  let D₂ := adamConstD2 p M₁ M₂ M₃ R ε β ρ T
  let D₃ := adamConstD3 p M₁ M₂ M₃ M₄ R ε β ρ T
  D₃ / 6 +
    (constC17 p M₁ M₂ M₃ R ε ρ D₁ + adamConstC18 p M₁ M₂ M₃ R ε β D₁ +
      constFrDerHBound p M₁ M₂ R ε β ρ) / 2 +
    M₁ * (constFirstOrderDiff p M₁ M₂ ρ D₁ ^ 2 +
      R ^ 2 * constSecondOrderDiff p M₁ M₂ M₃ R ε β ρ D₁ D₂) / (2 * R ^ 3 * (R + ε) ^ 2) +
    constNumSecondOrderDiff p M₁ M₂ M₃ R ε β ρ D₁ D₂ / (R + ε) +
    adamConstL p M₁ M₂ R ε β * constFirstOrderDiff p M₁ M₂ ρ D₁ / (2 * R * (R + ε) ^ 2)

/-- Definitional unfolding of `constLocalErrorRaw`. -/
lemma constLocalErrorRaw_def (p : ℕ) (M₁ M₂ M₃ M₄ R ε β ρ T : ℝ) :
    constLocalErrorRaw p M₁ M₂ M₃ M₄ R ε β ρ T =
      let D₁ := adamConstD1 p M₁ M₂ R ε β ρ T
      let D₂ := adamConstD2 p M₁ M₂ M₃ R ε β ρ T
      let D₃ := adamConstD3 p M₁ M₂ M₃ M₄ R ε β ρ T
      D₃ / 6 +
        (constC17 p M₁ M₂ M₃ R ε ρ D₁ + adamConstC18 p M₁ M₂ M₃ R ε β D₁ +
          constFrDerHBound p M₁ M₂ R ε β ρ) / 2 +
        M₁ * (constFirstOrderDiff p M₁ M₂ ρ D₁ ^ 2 +
          R ^ 2 * constSecondOrderDiff p M₁ M₂ M₃ R ε β ρ D₁ D₂) / (2 * R ^ 3 * (R + ε) ^ 2) +
        constNumSecondOrderDiff p M₁ M₂ M₃ R ε β ρ D₁ D₂ / (R + ε) +
        adamConstL p M₁ M₂ R ε β * constFirstOrderDiff p M₁ M₂ ρ D₁ /
          (2 * R * (R + ε) ^ 2) := by rfl

/-- Nonnegativity of `constLocalErrorRaw`. -/
lemma constLocalErrorRaw_nonneg (p : ℕ) {M₁ M₂ M₃ M₄ R ε β ρ T : ℝ} (hM₁ : 0 < M₁)
    (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃) (hM₄ : 0 ≤ M₄) (hR : 0 < R) (hε : 0 ≤ ε)
    (hβ : β ∈ Ico (0 : ℝ) 1) (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hT : 0 ≤ T) :
    0 ≤ constLocalErrorRaw p M₁ M₂ M₃ M₄ R ε β ρ T := by
  have hD₁ := (adamConstD1_pos p hM₁ hM₂ hR hε hβ hρ hT).le
  have hD₂ := adamConstD2_nonneg p hM₁ hM₂ hM₃ hR hε hβ hρ hT
  have hD₃ := adamConstD3_nonneg p hM₁ hM₂ hM₃ hM₄ hR hε hβ hρ hT
  have hρIco : ρ ∈ Ico (0 : ℝ) 1 := ⟨hρ.1.le, hρ.2⟩
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ.2; have h1β : 0 < 1 - β := sub_pos.mpr hβ.2
  have h1pβ : 0 < 1 + β := by linarith [hβ.1]
  have hβ0 : 0 ≤ β := hβ.1; have hρ0 : 0 ≤ ρ := hρ.1.le; have hRε : 0 < R + ε := by linarith
  have hC17 : 0 ≤ constC17 p M₁ M₂ M₃ R ε ρ (adamConstD1 p M₁ M₂ R ε β ρ T) := by
    simp only [constC17_def, constC5_def, constC6_def, constC10_def, constC14_def, constC13_def,
      constC12_def, constC11_def, constC15_def, constC16_def]; positivity
  have hC18 : 0 ≤ adamConstC18 p M₁ M₂ M₃ R ε β (adamConstD1 p M₁ M₂ R ε β ρ T) := by
    simp only [adamConstC18_def, constC18_def, constC11_def]; positivity
  have hFr := constFrDerHBound_nonneg p hM₁.le hM₂ hR hε hβ hρIco
  have hF1 := constFirstOrderDiff_nonneg p hM₁.le hM₂ hρIco hD₁
  have hF2 := constSecondOrderDiff_nonneg p hM₁.le hM₂ hM₃ hR hε hβ hρIco hD₁ hD₂
  have hFN := constNumSecondOrderDiff_nonneg p hM₁.le hM₂ hM₃ hR hε hβ hρIco hD₁ hD₂
  have hL : 0 ≤ adamConstL p M₁ M₂ R ε β := by rw [adamConstL_def, constC9_def]; positivity
  rw [constLocalErrorRaw_def]; dsimp only; positivity

/-- Explicit positive local error constant $\max(\mathrm{constLocalErrorRaw}, 1) \ge 1$. -/
noncomputable def constLocalError (p : ℕ) (M₁ M₂ M₃ M₄ R ε β ρ T : ℝ) : ℝ :=
  max (constLocalErrorRaw p M₁ M₂ M₃ M₄ R ε β ρ T) 1

/-- Definitional unfolding of `constLocalError`. -/
lemma constLocalError_def (p : ℕ) (M₁ M₂ M₃ M₄ R ε β ρ T : ℝ) :
    constLocalError p M₁ M₂ M₃ M₄ R ε β ρ T =
      max (constLocalErrorRaw p M₁ M₂ M₃ M₄ R ε β ρ T) 1 := by rfl

/-- `constLocalError` is always at least $1$. -/
lemma one_le_constLocalError (p : ℕ) (M₁ M₂ M₃ M₄ R ε β ρ T : ℝ) :
    1 ≤ constLocalError p M₁ M₂ M₃ M₄ R ε β ρ T := le_max_right _ _

/-- Strict positivity of `constLocalError`. -/
lemma constLocalError_pos (p : ℕ) (M₁ M₂ M₃ M₄ R ε β ρ T : ℝ) :
    0 < constLocalError p M₁ M₂ M₃ M₄ R ε β ρ T :=
  lt_of_lt_of_le zero_lt_one (one_le_constLocalError p M₁ M₂ M₃ M₄ R ε β ρ T)

/-- `constLocalError` dominates `constLocalErrorRaw`. -/
lemma constLocalErrorRaw_le_constLocalError (p : ℕ) (M₁ M₂ M₃ M₄ R ε β ρ T : ℝ) :
    constLocalErrorRaw p M₁ M₂ M₃ M₄ R ε β ρ T ≤ constLocalError p M₁ M₂ M₃ M₄ R ε β ρ T :=
  le_max_left _ _

/-! ### 3. Unified Trajectory Gradient-Difference and Denominator Perturbation Bounds -/

private lemma abs_sub_grid_le_of_hasC1On {g : ℝ → ℝ} {h B : ℝ} (hh : 0 < h)
    {k n : ℕ} (hkn : k ≤ n)
    (hc1 : ∀ m < n, HasC1On (Icc ((m : ℝ) * h) (((m + 1 : ℕ) : ℝ) * h)) g B) :
    |g ((k : ℝ) * h) - g ((n : ℝ) * h)| ≤ B * ((n - k : ℕ) : ℝ) * h := by
  induction hkn with
  | refl => simp
  | @step m hkm ih =>
    rcases (hasC1On_iff _ _ _).mp (hc1 m (Nat.lt_succ_self m)) with ⟨g', hd, hb⟩
    have hmvt := abs_sub_le_of_hasDerivWithinAt_le
      (by push_cast; nlinarith : (m : ℝ) * h ≤ _) hd hb
    rw [show ((m + 1 : ℕ) : ℝ) * h - (m : ℝ) * h = h by push_cast; ring, abs_sub_comm] at hmvt
    have hsub : ((m + 1 - k : ℕ) : ℝ) = ((m - k : ℕ) : ℝ) + 1 := by
      rw [Nat.succ_sub hkm]; push_cast; ring
    have ih' := ih fun r hr ↦ hc1 r (Nat.lt_succ_of_lt hr)
    exact (abs_sub_le _ _ _).trans ((add_le_add ih' hmvt).trans (le_of_eq (by rw [hsub]; ring)))

private lemma sum_Ico_sub_succ (f : ℕ → ℝ) {k n : ℕ} (hkn : k ≤ n) :
    ∑ l ∈ Finset.Ico k n, (f l - f (l + 1)) = f k - f n := by
  induction hkn with
  | refl => simp
  | @step m hkm ih => rw [Finset.sum_Ico_succ_top hkm, ih]; ring

private lemma sum_Ico_sub_one_eq {k n : ℕ} (hkn : k ≤ n) :
    ∑ l ∈ Finset.Ico k n, ((n - l - 1 : ℕ) : ℝ) =
      ((n - k : ℕ) : ℝ) * (((n - k : ℕ) : ℝ) - 1) / 2 := by
  induction hkn with
  | refl => simp
  | @step m hkm ih =>
    rw [Finset.sum_Ico_succ_top hkm, show ((m + 1 - m - 1 : ℕ) : ℝ) = 0 by simp, add_zero]
    have hcongr : ∑ l ∈ Finset.Ico k m, ((m + 1 - l - 1 : ℕ) : ℝ) =
        ∑ l ∈ Finset.Ico k m, (((m - l - 1 : ℕ) : ℝ) + 1) :=
      Finset.sum_congr rfl fun l hl ↦ by
        have hlm := (Finset.mem_Ico.mp hl).2
        rw [show m + 1 - l - 1 = (m - l - 1) + 1 by omega]; push_cast; ring
    rw [hcongr, Finset.sum_add_distrib, ih]
    simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
    rw [show ((m + 1 - k : ℕ) : ℝ) = ((m - k : ℕ) : ℝ) + 1 by
      rw [Nat.succ_sub hkm]; push_cast; ring]
    ring

/-- Unified first-order gradient shift bound between grid times $k h$ and $n h$ along the
modified ODE trajectory. -/
lemma gen_grad_e_to_nth_point_n_k {p : ℕ} {E : ℕ → ParamSpace p → ℝ}
    {R_fn M_fn P_fn PBar_fn L_fn LBar_fn : ℕ → Fin p → ParamSpace p → ℝ}
    {MDeriv_fn RDeriv_fn MainQuotDeriv_fn : ℕ → Fin p → ParamSpace p → ParamSpace p → ℝ}
    {ODE_fn : ℕ → ParamSpace p → ParamSpace p}
    {M₁ M₂ M₃ M₄ R ε_out β ρ T h D₁ D₂ D₃ : ℝ} {N : ℕ} {θ_tilde : ℝ → ParamSpace p} (hh : 0 < h)
    (hS : StepCalculusSummary E R_fn M_fn P_fn PBar_fn L_fn LBar_fn MDeriv_fn RDeriv_fn
      MainQuotDeriv_fn ODE_fn M₁ M₂ M₃ M₄ R ε_out β ρ T h D₁ D₂ D₃ N θ_tilde)
    {k n : ℕ} (hkn : k ≤ n) (hn : n ≤ N) (j : Fin p) :
    |partial1 (E k) j (θ_tilde ((k : ℝ) * h)) - partial1 (E k) j (θ_tilde ((n : ℝ) * h))| ≤
      constC7 p M₂ D₁ * ((n - k : ℕ) : ℝ) * h :=
  abs_sub_grid_le_of_hasC1On (g := fun τ ↦ partial1 (E k) j (θ_tilde τ)) hh hkn
    fun m hm ↦ (hasC1On_iff _ _ _).mpr ⟨_,
      fun t ht ↦ (hS.partial1_deriv m (by omega) k (by omega) j t ht).1,
      fun t ht ↦ (hS.partial1_deriv m (by omega) k (by omega) j t ht).2⟩

/-- First-order gradient shift bound between grid times $k h$ and $n h$ for RMSProp with
$\varepsilon$ outside the square root. -/
lemma lem_grad_e_to_nth_point_n_k {p : ℕ} {E : ℕ → ParamSpace p → ℝ}
    {ρ ε T h M₁ M₂ M₃ M₄ R : ℝ} {θ₀ : ParamSpace p} {θ_tilde : ℝ → ParamSpace p}
    (hAss : RMSPropOutsideAssumptions E ρ ε T h M₁ M₂ M₃ M₄ R θ_tilde)
    (hODE : IsRMSPropOutsideODESolutionOn E ρ ε h (Nat.floor (T / h)) θ₀ θ_tilde)
    {k n : ℕ} (hkn : k ≤ n) (hn : n ≤ Nat.floor (T / h)) (j : Fin p) :
    |partial1 (E k) j (θ_tilde ((k : ℝ) * h)) - partial1 (E k) j (θ_tilde ((n : ℝ) * h))| ≤
      constC7 p M₂ (constD1 p M₁ M₂ R ε ρ T) * ((n - k : ℕ) : ℝ) * h :=
  gen_grad_e_to_nth_point_n_k hAss.hh.1 (rmspropOutside_stepCalculusSummary hAss hODE) hkn hn j

/-- Unified single-step second-order expansion of
$\nabla_j E_k(\tilde{\theta}(l h)) - \nabla_j E_k(\tilde{\theta}((l + 1) h))$ around the grid
point $\tilde{\theta}(n h)$. -/
lemma gen_c1_c2_n_l_1_bound {p : ℕ} {E : ℕ → ParamSpace p → ℝ}
    {R_fn M_fn P_fn PBar_fn L_fn LBar_fn : ℕ → Fin p → ParamSpace p → ℝ}
    {MDeriv_fn RDeriv_fn MainQuotDeriv_fn : ℕ → Fin p → ParamSpace p → ParamSpace p → ℝ}
    {ODE_fn : ℕ → ParamSpace p → ParamSpace p}
    {M₁ M₂ M₃ M₄ R ε_out β ρ T h D₁ D₂ D₃ : ℝ} {N : ℕ} {θ_tilde : ℝ → ParamSpace p} (hh : 0 < h)
    (hS : StepCalculusSummary E R_fn M_fn P_fn PBar_fn L_fn LBar_fn MDeriv_fn RDeriv_fn
      MainQuotDeriv_fn ODE_fn M₁ M₂ M₃ M₄ R ε_out β ρ T h D₁ D₂ D₃ N θ_tilde)
    (k : ℕ) (hk : k ≤ N) {l n : ℕ} (hln : l < n) (hn : n ≤ N) (j : Fin p) :
    |partial1 (E k) j (θ_tilde ((l : ℝ) * h)) -
      partial1 (E k) j (θ_tilde (((l + 1 : ℕ) : ℝ) * h)) -
      h * ∑ i : Fin p, partial2 (E k) i j (θ_tilde ((n : ℝ) * h)) *
        (M_fn l i (θ_tilde ((n : ℝ) * h)) / (R_fn l i (θ_tilde ((n : ℝ) * h)) + ε_out))| ≤
      (constC19 p M₂ M₃ D₁ D₂ / 2 + adamConstC8 p M₁ M₂ R ε_out β ρ +
        ((n - l - 1 : ℕ) : ℝ) * constC13 p M₁ M₂ M₃ R ε_out D₁) * h ^ 2 := by
  let a : ℝ := (l : ℝ) * h; let b : ℝ := ((l + 1 : ℕ) : ℝ) * h
  have hab : a ≤ b := by dsimp [a, b]; push_cast; nlinarith
  have hba : b - a = h := by dsimp [a, b]; push_cast; ring
  have hlN : l ≤ N := by omega
  let g : ℝ → ℝ := fun τ ↦ partial1 (E k) j (θ_tilde τ)
  let g' : ℝ → ℝ := fun τ ↦ ∑ i : Fin p, partial2 (E k) i j (θ_tilde τ) *
    (ODE_fn l (θ_tilde τ)).ofLp i
  let I : ℝ → ℝ := fun τ ↦ ∑ i : Fin p, partial2 (E k) i j (θ_tilde τ) *
    (M_fn l i (θ_tilde τ) / (R_fn l i (θ_tilde τ) + ε_out))
  rcases (hasC1On_iff _ _ _).mp (hS.partial1_d2 l hlN k hk j) with ⟨g'', hdg', hbg''⟩
  have htay : |g a - g b + g' b * h| ≤ (constC19 p M₂ M₃ D₁ D₂ / 2) * h ^ 2 := by
    simpa [hba] using
      taylor2_left_bound hab (fun t ht ↦ (hS.partial1_deriv l hlN k hk j t ht).1) hdg' hbg''
  have hres : |g' b + I b| ≤ adamConstC8 p M₁ M₂ R ε_out β ρ * h := by
    have hsum : g' b + I b = ∑ i : Fin p, partial2 (E k) i j (θ_tilde b) *
        ((ODE_fn l (θ_tilde b)).ofLp i +
          M_fn l i (θ_tilde b) / (R_fn l i (θ_tilde b) + ε_out)) := by
      dsimp [g', I]; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum]; exact hS.sol_der_first_order k l hk hlN j b (right_mem_Icc.mpr hab)
  have hshift : |I b - I ((n : ℝ) * h)| ≤
      constC13 p M₁ M₂ M₃ R ε_out D₁ * ((n - l - 1 : ℕ) : ℝ) * h := by
    simpa [b, show n - (l + 1) = n - l - 1 by omega] using
      abs_sub_grid_le_of_hasC1On (g := I) hh (Nat.succ_le_of_lt hln)
        fun m hm ↦ hS.inner_deriv m (by omega) k hk l hlN j
  have hsplit : g a - g b - h * I ((n : ℝ) * h) =
      (g a - g b + g' b * h) - h * (g' b + I b) + h * (I b - I ((n : ℝ) * h)) := by ring
  change |g a - g b - h * I ((n : ℝ) * h)| ≤ _
  rw [hsplit]
  have ht1 : |g a - g b + g' b * h - h * (g' b + I b) + h * (I b - I ((n : ℝ) * h))| ≤
      |g a - g b + g' b * h| + |h * (g' b + I b)| + |h * (I b - I ((n : ℝ) * h))| := by
    have ha1 := abs_add_le (g a - g b + g' b * h - h * (g' b + I b)) (h * (I b - I ((n : ℝ) * h)))
    have ha2 := abs_sub (g a - g b + g' b * h) (h * (g' b + I b))
    linarith
  have ht2 : |h * (g' b + I b)| ≤ adamConstC8 p M₁ M₂ R ε_out β ρ * h ^ 2 := by
    rw [abs_mul, abs_of_pos hh]
    exact (mul_le_mul_of_nonneg_left hres hh.le).trans (le_of_eq (by ring))
  have ht3 : |h * (I b - I ((n : ℝ) * h))| ≤
      ((n - l - 1 : ℕ) : ℝ) * constC13 p M₁ M₂ M₃ R ε_out D₁ * h ^ 2 := by
    rw [abs_mul, abs_of_pos hh]
    exact (mul_le_mul_of_nonneg_left hshift hh.le).trans (le_of_eq (by ring))
  linarith

/-- Single-step second-order gradient shift expansion for RMSProp with $\varepsilon$ outside the
square root. -/
lemma lem_c1_c2_n_l_1_bound {p : ℕ} {E : ℕ → ParamSpace p → ℝ}
    {ρ ε T h M₁ M₂ M₃ M₄ R : ℝ} {θ₀ : ParamSpace p} {θ_tilde : ℝ → ParamSpace p}
    (hAss : RMSPropOutsideAssumptions E ρ ε T h M₁ M₂ M₃ M₄ R θ_tilde)
    (hODE : IsRMSPropOutsideODESolutionOn E ρ ε h (Nat.floor (T / h)) θ₀ θ_tilde)
    (k : ℕ) (hk : k ≤ Nat.floor (T / h)) {l n : ℕ} (hln : l < n) (hn : n ≤ Nat.floor (T / h))
    (j : Fin p) :
    |partial1 (E k) j (θ_tilde ((l : ℝ) * h)) -
      partial1 (E k) j (θ_tilde (((l + 1 : ℕ) : ℝ) * h)) -
      h * ∑ i : Fin p, partial2 (E k) i j (θ_tilde ((n : ℝ) * h)) *
        (partial1 (E l) i (θ_tilde ((n : ℝ) * h)) /
          (rmspropOutsideR E ρ l i (θ_tilde ((n : ℝ) * h)) + ε))| ≤
      (constC19 p M₂ M₃ (constD1 p M₁ M₂ R ε ρ T) (constD2 p M₁ M₂ M₃ R ε ρ T) / 2 +
        constC8 p M₁ M₂ R ε ρ +
        ((n - l - 1 : ℕ) : ℝ) * constC13 p M₁ M₂ M₃ R ε (constD1 p M₁ M₂ R ε ρ T)) * h ^ 2 := by
  simpa [adamConstC8_zero] using
    gen_c1_c2_n_l_1_bound hAss.hh.1 (rmspropOutside_stepCalculusSummary hAss hODE) k hk hln hn j

/-- Unified multi-step second-order expansion of
$\nabla_j E_k(\tilde{\theta}(k h)) - \nabla_j E_k(\tilde{\theta}(n h))$ for $k \le n$. -/
lemma gen_grad_e_to_nth_point {p : ℕ} {E : ℕ → ParamSpace p → ℝ}
    {R_fn M_fn P_fn PBar_fn L_fn LBar_fn : ℕ → Fin p → ParamSpace p → ℝ}
    {MDeriv_fn RDeriv_fn MainQuotDeriv_fn : ℕ → Fin p → ParamSpace p → ParamSpace p → ℝ}
    {ODE_fn : ℕ → ParamSpace p → ParamSpace p}
    {M₁ M₂ M₃ M₄ R ε_out β ρ T h D₁ D₂ D₃ : ℝ} {N : ℕ} {θ_tilde : ℝ → ParamSpace p} (hh : 0 < h)
    (hS : StepCalculusSummary E R_fn M_fn P_fn PBar_fn L_fn LBar_fn MDeriv_fn RDeriv_fn
      MainQuotDeriv_fn ODE_fn M₁ M₂ M₃ M₄ R ε_out β ρ T h D₁ D₂ D₃ N θ_tilde)
    {k n : ℕ} (hkn : k ≤ n) (hn : n ≤ N) (j : Fin p) :
    |partial1 (E k) j (θ_tilde ((k : ℝ) * h)) - partial1 (E k) j (θ_tilde ((n : ℝ) * h)) -
      h * ∑ i : Fin p, partial2 (E k) i j (θ_tilde ((n : ℝ) * h)) *
        ∑ l ∈ Finset.Ico k n,
          M_fn l i (θ_tilde ((n : ℝ) * h)) / (R_fn l i (θ_tilde ((n : ℝ) * h)) + ε_out)| ≤
      (((n - k : ℕ) : ℝ) * (constC19 p M₂ M₃ D₁ D₂ / 2 + adamConstC8 p M₁ M₂ R ε_out β ρ) +
        ((n - k : ℕ) : ℝ) * (((n - k : ℕ) : ℝ) - 1) / 2 *
          constC13 p M₁ M₂ M₃ R ε_out D₁) * h ^ 2 := by
  have htel : partial1 (E k) j (θ_tilde ((k : ℝ) * h)) -
        partial1 (E k) j (θ_tilde ((n : ℝ) * h)) -
        h * ∑ i : Fin p, partial2 (E k) i j (θ_tilde ((n : ℝ) * h)) *
          ∑ l ∈ Finset.Ico k n,
            M_fn l i (θ_tilde ((n : ℝ) * h)) / (R_fn l i (θ_tilde ((n : ℝ) * h)) + ε_out) =
      ∑ l ∈ Finset.Ico k n,
        (partial1 (E k) j (θ_tilde ((l : ℝ) * h)) -
          partial1 (E k) j (θ_tilde (((l + 1 : ℕ) : ℝ) * h)) -
          h * ∑ i : Fin p, partial2 (E k) i j (θ_tilde ((n : ℝ) * h)) *
            (M_fn l i (θ_tilde ((n : ℝ) * h)) / (R_fn l i (θ_tilde ((n : ℝ) * h)) + ε_out))) := by
    rw [Finset.sum_sub_distrib,
      sum_Ico_sub_succ (fun l ↦ partial1 (E k) j (θ_tilde ((l : ℝ) * h))) hkn]
    congr 1; rw [← Finset.mul_sum]; congr 1; simp_rw [Finset.mul_sum]; exact Finset.sum_comm
  rw [htel]
  calc |∑ l ∈ Finset.Ico k n, _| ≤ ∑ l ∈ Finset.Ico k n, |_| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l ∈ Finset.Ico k n, (constC19 p M₂ M₃ D₁ D₂ / 2 + adamConstC8 p M₁ M₂ R ε_out β ρ +
          ((n - l - 1 : ℕ) : ℝ) * constC13 p M₁ M₂ M₃ R ε_out D₁) * h ^ 2 :=
        Finset.sum_le_sum fun l hl ↦
          gen_c1_c2_n_l_1_bound hh hS k (hkn.trans hn) (Finset.mem_Ico.mp hl).2 hn j
    _ = _ := by
        rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.sum_mul, sum_Ico_sub_one_eq hkn]
        simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]

/-- Multi-step second-order gradient expansion between grid times $k h$ and $n h$ for RMSProp
with $\varepsilon$ outside the square root. -/
lemma lem_grad_e_to_nth_point {p : ℕ} {E : ℕ → ParamSpace p → ℝ}
    {ρ ε T h M₁ M₂ M₃ M₄ R : ℝ} {θ₀ : ParamSpace p} {θ_tilde : ℝ → ParamSpace p}
    (hAss : RMSPropOutsideAssumptions E ρ ε T h M₁ M₂ M₃ M₄ R θ_tilde)
    (hODE : IsRMSPropOutsideODESolutionOn E ρ ε h (Nat.floor (T / h)) θ₀ θ_tilde)
    {k n : ℕ} (hkn : k ≤ n) (hn : n ≤ Nat.floor (T / h)) (j : Fin p) :
    |partial1 (E k) j (θ_tilde ((k : ℝ) * h)) - partial1 (E k) j (θ_tilde ((n : ℝ) * h)) -
      h * ∑ i : Fin p, partial2 (E k) i j (θ_tilde ((n : ℝ) * h)) *
        ∑ l ∈ Finset.Ico k n,
          partial1 (E l) i (θ_tilde ((n : ℝ) * h)) /
            (rmspropOutsideR E ρ l i (θ_tilde ((n : ℝ) * h)) + ε)| ≤
      (((n - k : ℕ) : ℝ) *
          (constC19 p M₂ M₃ (constD1 p M₁ M₂ R ε ρ T) (constD2 p M₁ M₂ M₃ R ε ρ T) / 2 +
            constC8 p M₁ M₂ R ε ρ) +
        ((n - k : ℕ) : ℝ) * (((n - k : ℕ) : ℝ) - 1) / 2 *
          constC13 p M₁ M₂ M₃ R ε (constD1 p M₁ M₂ R ε ρ T)) * h ^ 2 := by
  simpa [adamConstC8_zero] using
    gen_grad_e_to_nth_point hAss.hh.1 (rmspropOutside_stepCalculusSummary hAss hODE) hkn hn j

/-- Unified first-order discrepancy bound between exponentially averaged squared trajectory
gradients and squared gradients frozen at $\tilde{\theta}(n h)$. -/
lemma gen_grad_e_squared_first_order {p : ℕ} {E : ℕ → ParamSpace p → ℝ} {normR : Bool}
    {R_fn M_fn P_fn PBar_fn L_fn LBar_fn : ℕ → Fin p → ParamSpace p → ℝ}
    {MDeriv_fn RDeriv_fn MainQuotDeriv_fn : ℕ → Fin p → ParamSpace p → ParamSpace p → ℝ}
    {ODE_fn : ℕ → ParamSpace p → ParamSpace p}
    {M₁ M₂ M₃ M₄ R ε_out β ρ T h D₁ D₂ D₃ : ℝ} {N : ℕ} {θ_tilde : ℝ → ParamSpace p}
    (hs : HasBoundedFourDerivatives E M₁ M₂ M₃ M₄) (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hh : 0 < h)
    (hD₁ : 0 ≤ D₁)
    (hS : StepCalculusSummary E R_fn M_fn P_fn PBar_fn L_fn LBar_fn MDeriv_fn RDeriv_fn
      MainQuotDeriv_fn ODE_fn M₁ M₂ M₃ M₄ R ε_out β ρ T h D₁ D₂ D₃ N θ_tilde)
    (n : ℕ) (hn : n ≤ N) (j : Fin p) :
    |genAvg normR ρ n (fun k ↦ (partial1 (E k) j (θ_tilde ((k : ℝ) * h))) ^ 2) -
      genAvg normR ρ n (fun k ↦ (partial1 (E k) j (θ_tilde ((n : ℝ) * h))) ^ 2)| ≤
      constFirstOrderDiff p M₁ M₂ ρ D₁ * h := by
  have hM₁ := hs.m1_pos.le; have hM₂ := hs.m2_pos.le
  have hC : 0 ≤ 2 * M₁ * constC7 p M₂ D₁ * h := by rw [constC7_def]; positivity
  rw [genAvg_sub]
  have havg := abs_genAvg_lag_le normR ⟨hρ.1.le, hρ.2⟩ n hC
    (a := fun k ↦ (partial1 (E k) j (θ_tilde ((k : ℝ) * h))) ^ 2 -
      (partial1 (E k) j (θ_tilde ((n : ℝ) * h))) ^ 2) fun k hkn ↦ by
    rw [show (partial1 (E k) j (θ_tilde ((k : ℝ) * h))) ^ 2 -
        (partial1 (E k) j (θ_tilde ((n : ℝ) * h))) ^ 2 =
        (partial1 (E k) j (θ_tilde ((k : ℝ) * h)) + partial1 (E k) j (θ_tilde ((n : ℝ) * h))) *
        (partial1 (E k) j (θ_tilde ((k : ℝ) * h)) - partial1 (E k) j (θ_tilde ((n : ℝ) * h))) by
        ring, abs_mul]
    have hsum : |partial1 (E k) j (θ_tilde ((k : ℝ) * h)) +
        partial1 (E k) j (θ_tilde ((n : ℝ) * h))| ≤ 2 * M₁ :=
      (abs_add_le _ _).trans ((add_le_add (hs.bound_partial1 k j _)
        (hs.bound_partial1 k j _)).trans (le_of_eq (by ring)))
    exact (mul_le_mul hsum (gen_grad_e_to_nth_point_n_k hh hS hkn hn j) (abs_nonneg _)
      (by positivity)).trans (le_of_eq (by ring))
  exact havg.trans (le_of_eq (by rw [constFirstOrderDiff_def]; ring))

/-- First-order squared-gradient average discrepancy bound for RMSProp with $\varepsilon$ outside
the square root. -/
lemma lem_grad_e_squared_first_order {p : ℕ} {E : ℕ → ParamSpace p → ℝ}
    {ρ ε T h M₁ M₂ M₃ M₄ R : ℝ} {θ₀ : ParamSpace p} {θ_tilde : ℝ → ParamSpace p}
    (hAss : RMSPropOutsideAssumptions E ρ ε T h M₁ M₂ M₃ M₄ R θ_tilde)
    (hODE : IsRMSPropOutsideODESolutionOn E ρ ε h (Nat.floor (T / h)) θ₀ θ_tilde)
    (n : ℕ) (hn : n ≤ Nat.floor (T / h)) (j : Fin p) :
    |rawExpAvg ρ n (fun k ↦ (partial1 (E k) j (θ_tilde ((k : ℝ) * h))) ^ 2) -
      rawExpAvg ρ n (fun k ↦ (partial1 (E k) j (θ_tilde ((n : ℝ) * h))) ^ 2)| ≤
      constFirstOrderDiff p M₁ M₂ ρ (constD1 p M₁ M₂ R ε ρ T) * h := by
  have hD₁ := (constD1_pos p hAss.smooth.m1_pos hAss.smooth.m2_pos.le hAss.hR hAss.hε.le
    hAss.hρ hAss.hT.le).le
  simpa [genAvg_false] using gen_grad_e_squared_first_order (normR := false) hAss.smooth hAss.hρ
    hAss.hh.1 hD₁ (rmspropOutside_stepCalculusSummary hAss hODE) n hn j

/-- Unified second-order squared-gradient average expansion subtracting $2 h P_j^{(n)}$. -/
lemma gen_grad_e_squared_second_order {p : ℕ} {E : ℕ → ParamSpace p → ℝ} {normR : Bool}
    {M₁ M₂ M₃ M₄ R ε_in ε_out β ρ T h D₁ D₂ D₃ : ℝ} {N : ℕ} {θ_tilde : ℝ → ParamSpace p}
    (hs : HasBoundedFourDerivatives E M₁ M₂ M₃ M₄) (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (hR : 0 < R) (hε_out : 0 ≤ ε_out) (hh : 0 < h) (hD₁ : 0 ≤ D₁)
    (hS : StepCalculusSummary E (genR E normR ρ ε_in) (genM E β)
      (genP E normR β ρ ε_in ε_out) (genPBar E normR β ρ ε_in ε_out)
      (genL E normR β ρ ε_in ε_out) (genLBar E normR β ρ ε_in ε_out)
      (genMDeriv E β) (genRDeriv E normR ρ ε_in) (genMainQuotDeriv E normR β ρ ε_in ε_out)
      (genODEVec E normR β ρ ε_in ε_out h) M₁ M₂ M₃ M₄ R ε_out β ρ T h D₁ D₂ D₃ N θ_tilde)
    (n : ℕ) (hn : n ≤ N) (j : Fin p) :
    |genAvg normR ρ n (fun k ↦ (partial1 (E k) j (θ_tilde ((k : ℝ) * h))) ^ 2) -
      genAvg normR ρ n (fun k ↦ (partial1 (E k) j (θ_tilde ((n : ℝ) * h))) ^ 2) -
      2 * h * genP E normR β ρ ε_in ε_out n j (θ_tilde ((n : ℝ) * h))| ≤
      constSecondOrderDiff p M₁ M₂ M₃ R ε_out β ρ D₁ D₂ * h ^ 2 := by
  have hM₁ := hs.m1_pos.le; have hM₂ := hs.m2_pos.le; have hM₃ := hs.m3_pos.le
  have hRε : 0 < R + ε_out := by linarith
  have hC13 : 0 ≤ constC13 p M₁ M₂ M₃ R ε_out D₁ := by
    rw [constC13_def, constC12_def, constC11_def]; positivity
  let a (k : ℕ) : ℝ := partial1 (E k) j (θ_tilde ((k : ℝ) * h))
  let b (k : ℕ) : ℝ := partial1 (E k) j (θ_tilde ((n : ℝ) * h))
  let K (k : ℕ) : ℝ := ∑ i : Fin p, partial2 (E k) i j (θ_tilde ((n : ℝ) * h)) *
    ∑ l ∈ Finset.Ico k n, genM E β l i (θ_tilde ((n : ℝ) * h)) /
      (genR E normR ρ ε_in l i (θ_tilde ((n : ℝ) * h)) + ε_out)
  have hlhs : genAvg normR ρ n (fun k ↦ (a k) ^ 2) - genAvg normR ρ n (fun k ↦ (b k) ^ 2) -
        2 * h * genP E normR β ρ ε_in ε_out n j (θ_tilde ((n : ℝ) * h)) =
      genAvg normR ρ n (fun k ↦ 2 * b k * (a k - b k - h * K k) + (a k - b k) ^ 2) := by
    rw [genP_def, genAvg_const_mul, genAvg_sub, genAvg_sub]
    exact congrArg (genAvg normR ρ n) (funext fun k ↦ by dsimp only [a, b, K]; ring)
  change |genAvg normR ρ n (fun k ↦ (a k) ^ 2) - genAvg normR ρ n (fun k ↦ (b k) ^ 2) -
    2 * h * genP E normR β ρ ε_in ε_out n j (θ_tilde ((n : ℝ) * h))| ≤ _
  rw [hlhs]
  let A₁ : ℝ := M₁ * (constC19 p M₂ M₃ D₁ D₂ + 2 * adamConstC8 p M₁ M₂ R ε_out β ρ) * h ^ 2
  let A₂ : ℝ := (M₁ * constC13 p M₁ M₂ M₃ R ε_out D₁ + constC7 p M₂ D₁ ^ 2) * h ^ 2
  have hpoint : ∀ k ≤ n, |2 * b k * (a k - b k - h * K k) + (a k - b k) ^ 2| ≤
      A₁ * ((n - k : ℕ) : ℝ) + A₂ * ((n - k : ℕ) : ℝ) ^ 2 := fun k hkn ↦ by
    set d : ℝ := ((n - k : ℕ) : ℝ)
    have hd : 0 ≤ d := Nat.cast_nonneg _; have hd2 : d * (d - 1) ≤ d ^ 2 := by nlinarith
    have h1 := gen_grad_e_to_nth_point hh hS hkn hn j
    have h2 := gen_grad_e_to_nth_point_n_k hh hS hkn hn j
    have ht1 : |2 * b k * (a k - b k - h * K k)| ≤
        M₁ * (constC19 p M₂ M₃ D₁ D₂ + 2 * adamConstC8 p M₁ M₂ R ε_out β ρ) * h ^ 2 * d +
        M₁ * constC13 p M₁ M₂ M₃ R ε_out D₁ * h ^ 2 * d ^ 2 := by
      have hb : |2 * b k| ≤ 2 * M₁ := by
        rw [abs_mul, abs_of_pos two_pos]
        exact mul_le_mul_of_nonneg_left (hs.bound_partial1 k j _) two_pos.le
      have hmul : |2 * b k * (a k - b k - h * K k)| ≤
          2 * M₁ * ((d * (constC19 p M₂ M₃ D₁ D₂ / 2 + adamConstC8 p M₁ M₂ R ε_out β ρ) +
            d * (d - 1) / 2 * constC13 p M₁ M₂ M₃ R ε_out D₁) * h ^ 2) := by
        rw [abs_mul]; exact mul_le_mul hb h1 (abs_nonneg _) (by positivity)
      have hsub : (M₁ * constC13 p M₁ M₂ M₃ R ε_out D₁ * h ^ 2) * (d * (d - 1)) ≤
          M₁ * constC13 p M₁ M₂ M₃ R ε_out D₁ * h ^ 2 * d ^ 2 :=
        mul_le_mul_of_nonneg_left hd2 (by positivity)
      dsimp only [d] at hmul hsub ⊢; linarith
    have ht2 : |(a k - b k) ^ 2| ≤ constC7 p M₂ D₁ ^ 2 * h ^ 2 * d ^ 2 := by
      rw [abs_sq, ← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) h2 2).trans_eq (by dsimp only [d]; ring)
    exact (abs_add_le _ _).trans (by dsimp only [A₁, A₂]; linarith)
  have hA₁ : 0 ≤ A₁ := by
    have hC19 : 0 ≤ constC19 p M₂ M₃ D₁ D₂ := by
      rcases (hasC1On_iff _ _ _).mp (hS.partial1_d2 0 (Nat.zero_le N) 0 (Nat.zero_le N) j) with
        ⟨f', _, hf'⟩
      exact (abs_nonneg _).trans (hf' 0 (by simp [hh.le]))
    have hC8 : 0 ≤ adamConstC8 p M₁ M₂ R ε_out β ρ :=
      nonneg_of_mul_nonneg_left ((abs_nonneg _).trans
        (hS.sol_der_first_order 0 0 (Nat.zero_le N) (Nat.zero_le N) j 0 (by simp [hh.le]))) hh
    dsimp only [A₁]; positivity
  have hA₂ : 0 ≤ A₂ := by dsimp only [A₂]; positivity
  calc |genAvg normR ρ n _|
      ≤ genAvg normR ρ n (fun k ↦ A₁ * ((n - k : ℕ) : ℝ) + A₂ * ((n - k : ℕ) : ℝ) ^ 2) :=
        abs_genAvg_le_genAvg normR ⟨hρ.1.le, hρ.2⟩ n hpoint
    _ = A₁ * genAvg normR ρ n (fun k ↦ ((n - k : ℕ) : ℝ)) +
        A₂ * genAvg normR ρ n (fun k ↦ ((n - k : ℕ) : ℝ) ^ 2) := by
        rw [← genAvg_add, genAvg_const_mul, genAvg_const_mul]
    _ ≤ A₁ * (ρ / (1 - ρ)) + A₂ * (ρ * (1 + ρ) / (1 - ρ) ^ 2) := add_le_add
        (mul_le_mul_of_nonneg_left (genAvg_lag_le normR ⟨hρ.1.le, hρ.2⟩ n) hA₁)
        (mul_le_mul_of_nonneg_left (genAvg_lag_sq_le normR ⟨hρ.1.le, hρ.2⟩ n) hA₂)
    _ = constSecondOrderDiff p M₁ M₂ M₃ R ε_out β ρ D₁ D₂ * h ^ 2 := by
        dsimp only [A₁, A₂]; rw [constSecondOrderDiff_def]; ring

private lemma rmspropOutside_genSummary {p : ℕ} {E : ℕ → ParamSpace p → ℝ}
    {ρ ε T h M₁ M₂ M₃ M₄ R : ℝ} {θ₀ : ParamSpace p} {θ_tilde : ℝ → ParamSpace p}
    (hAss : RMSPropOutsideAssumptions E ρ ε T h M₁ M₂ M₃ M₄ R θ_tilde)
    (hODE : IsRMSPropOutsideODESolutionOn E ρ ε h (Nat.floor (T / h)) θ₀ θ_tilde) :
    StepCalculusSummary E (genR E false ρ 0) (genM E 0)
      (genP E false 0 ρ 0 ε) (genPBar E false 0 ρ 0 ε)
      (genL E false 0 ρ 0 ε) (genLBar E false 0 ρ 0 ε)
      (genMDeriv E 0) (genRDeriv E false ρ 0) (genMainQuotDeriv E false 0 ρ 0 ε)
      (genODEVec E false 0 ρ 0 ε h) M₁ M₂ M₃ M₄ R ε 0 ρ T h
      (adamConstD1 p M₁ M₂ R ε 0 ρ T) (adamConstD2 p M₁ M₂ M₃ R ε 0 ρ T)
      (adamConstD3 p M₁ M₂ M₃ M₄ R ε 0 ρ T) (Nat.floor (T / h)) θ_tilde := by
  have hS := rmspropOutside_stepCalculusSummary hAss hODE
  have hr : rmspropOutsideR E ρ = genR E false ρ 0 :=
    funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ (genR_ro _ _ _ _ _).symm
  rw [hr, show (fun n j θ ↦ partial1 (E n) j θ) = genM E 0 from
      funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ (genM_zero _ _ _ _).symm,
    show rmspropOutsideP E ρ ε = genP E false 0 ρ 0 ε from
      funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ (genP_ro _ _ _ _ _ _).symm,
    show rmspropOutsidePBar E ρ ε = genPBar E false 0 ρ 0 ε from
      funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ (genPBar_ro _ _ _ _ _ _).symm,
    show (fun _ _ _ ↦ (0 : ℝ)) = genL E false 0 ρ 0 ε from
      funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ (genL_zero _ _ _ _ _ _ _ _).symm,
    show (fun n j θ ↦ ∑ i : Fin p, partial2 (E n) i j θ *
        (partial1 (E n) i θ / (genR E false ρ 0 n i θ + ε))) = genLBar E false 0 ρ 0 ε from
      funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ (genLBar_zero _ _ _ _ _ _ _ _).symm,
    show (fun n j θ (v : ParamSpace p) ↦ ∑ i : Fin p, partial2 (E n) i j θ * v.ofLp i) =
        genMDeriv E 0 from
      funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ by
        rw [genMDeriv_def, expAvg_zero],
    show rmspropOutsideODEVec E ρ ε h = genODEVec E false 0 ρ 0 ε h from
      funext fun _ ↦ funext fun _ ↦ (genODEVec_ro _ _ _ _ _ _).symm,
    ← adamConstD1_zero, constD2_def, constD3_def] at hS
  exact hS

/-- Second-order squared-gradient average expansion for RMSProp with $\varepsilon$ outside the
square root. -/
lemma lem_grad_e_squared_second_order {p : ℕ} {E : ℕ → ParamSpace p → ℝ}
    {ρ ε T h M₁ M₂ M₃ M₄ R : ℝ} {θ₀ : ParamSpace p} {θ_tilde : ℝ → ParamSpace p}
    (hAss : RMSPropOutsideAssumptions E ρ ε T h M₁ M₂ M₃ M₄ R θ_tilde)
    (hODE : IsRMSPropOutsideODESolutionOn E ρ ε h (Nat.floor (T / h)) θ₀ θ_tilde)
    (n : ℕ) (hn : n ≤ Nat.floor (T / h)) (j : Fin p) :
    |rawExpAvg ρ n (fun k ↦ (partial1 (E k) j (θ_tilde ((k : ℝ) * h))) ^ 2) -
      rawExpAvg ρ n (fun k ↦ (partial1 (E k) j (θ_tilde ((n : ℝ) * h))) ^ 2) -
      2 * h * rmspropOutsideP E ρ ε n j (θ_tilde ((n : ℝ) * h))| ≤
      constSecondOrderDiff p M₁ M₂ M₃ R ε 0 ρ (constD1 p M₁ M₂ R ε ρ T)
        (constD2 p M₁ M₂ M₃ R ε ρ T) * h ^ 2 := by
  have hD₁ := (adamConstD1_pos p hAss.smooth.m1_pos hAss.smooth.m2_pos.le hAss.hR hAss.hε.le
    ⟨le_rfl, zero_lt_one⟩ hAss.hρ hAss.hT.le).le
  simpa [genAvg_false, genP_ro, adamConstD1_zero, constD2_def] using
    gen_grad_e_squared_second_order hAss.smooth hAss.hρ hAss.hR hAss.hε.le hAss.hh.1 hD₁
      (rmspropOutside_genSummary hAss hODE) n hn j

/-- Unified second-order expansion for the exponentially averaged gradient numerator
$\mathrm{AV}_\beta^n[\nabla_j E_{\cdot}(\tilde{\theta}(\cdot h))]$ around
$M_j^{(n)}(\tilde{\theta}(n h)) + h L_j^{(n)}(\tilde{\theta}(n h))$. -/
lemma gen_num_second_order {p : ℕ} {E : ℕ → ParamSpace p → ℝ} {normR : Bool}
    {M₁ M₂ M₃ M₄ R ε_in ε_out β ρ T h D₁ D₂ D₃ : ℝ} {N : ℕ} {θ_tilde : ℝ → ParamSpace p}
    (hs : HasBoundedFourDerivatives E M₁ M₂ M₃ M₄) (hβ : β ∈ Ico (0 : ℝ) 1)
    (hR : 0 < R) (hε_out : 0 ≤ ε_out) (hh : 0 < h) (hD₁ : 0 ≤ D₁)
    (hS : StepCalculusSummary E (genR E normR ρ ε_in) (genM E β)
      (genP E normR β ρ ε_in ε_out) (genPBar E normR β ρ ε_in ε_out)
      (genL E normR β ρ ε_in ε_out) (genLBar E normR β ρ ε_in ε_out)
      (genMDeriv E β) (genRDeriv E normR ρ ε_in) (genMainQuotDeriv E normR β ρ ε_in ε_out)
      (genODEVec E normR β ρ ε_in ε_out h) M₁ M₂ M₃ M₄ R ε_out β ρ T h D₁ D₂ D₃ N θ_tilde)
    (n : ℕ) (hn : n ≤ N) (j : Fin p) :
    |expAvg β n (fun k ↦ partial1 (E k) j (θ_tilde ((k : ℝ) * h))) -
      genM E β n j (θ_tilde ((n : ℝ) * h)) -
      h * genL E normR β ρ ε_in ε_out n j (θ_tilde ((n : ℝ) * h))| ≤
      constNumSecondOrderDiff p M₁ M₂ M₃ R ε_out β ρ D₁ D₂ * h ^ 2 := by
  have hM₁ := hs.m1_pos.le; have hM₂ := hs.m2_pos.le; have hM₃ := hs.m3_pos.le
  have hRε : 0 < R + ε_out := by linarith
  have hC13 : 0 ≤ constC13 p M₁ M₂ M₃ R ε_out D₁ := by
    rw [constC13_def, constC12_def, constC11_def]; positivity
  have hC19 : 0 ≤ constC19 p M₂ M₃ D₁ D₂ := by
    rcases (hasC1On_iff _ _ _).mp (hS.partial1_d2 0 (Nat.zero_le N) 0 (Nat.zero_le N) j) with
      ⟨f', _, hf'⟩
    exact (abs_nonneg _).trans (hf' 0 (by simp [hh.le]))
  have hC8 : 0 ≤ adamConstC8 p M₁ M₂ R ε_out β ρ :=
    nonneg_of_mul_nonneg_left ((abs_nonneg _).trans
      (hS.sol_der_first_order 0 0 (Nat.zero_le N) (Nat.zero_le N) j 0 (by simp [hh.le]))) hh
  let A₁ : ℝ := (constC19 p M₂ M₃ D₁ D₂ / 2 + adamConstC8 p M₁ M₂ R ε_out β ρ) * h ^ 2
  let A₂ : ℝ := (constC13 p M₁ M₂ M₃ R ε_out D₁ / 2) * h ^ 2
  have hA₁ : 0 ≤ A₁ := by dsimp only [A₁]; positivity
  have hA₂ : 0 ≤ A₂ := by dsimp only [A₂]; positivity
  have hlhs : expAvg β n (fun k ↦ partial1 (E k) j (θ_tilde ((k : ℝ) * h))) -
        genM E β n j (θ_tilde ((n : ℝ) * h)) -
        h * genL E normR β ρ ε_in ε_out n j (θ_tilde ((n : ℝ) * h)) =
      genAvg true β n (fun k ↦
        partial1 (E k) j (θ_tilde ((k : ℝ) * h)) - partial1 (E k) j (θ_tilde ((n : ℝ) * h)) -
        h * ∑ i : Fin p, partial2 (E k) i j (θ_tilde ((n : ℝ) * h)) *
          ∑ l ∈ Finset.Ico k n, genM E β l i (θ_tilde ((n : ℝ) * h)) /
            (genR E normR ρ ε_in l i (θ_tilde ((n : ℝ) * h)) + ε_out)) := by
    rw [genM_def, genL_def, ← genAvg_true β, ← genAvg_true β, ← genAvg_true β,
      genAvg_const_mul, genAvg_sub, genAvg_sub]
  rw [hlhs]
  have hpoint : ∀ k ≤ n, |partial1 (E k) j (θ_tilde ((k : ℝ) * h)) -
      partial1 (E k) j (θ_tilde ((n : ℝ) * h)) -
      h * ∑ i : Fin p, partial2 (E k) i j (θ_tilde ((n : ℝ) * h)) *
        ∑ l ∈ Finset.Ico k n, genM E β l i (θ_tilde ((n : ℝ) * h)) /
          (genR E normR ρ ε_in l i (θ_tilde ((n : ℝ) * h)) + ε_out)| ≤
      A₁ * ((n - k : ℕ) : ℝ) + A₂ * ((n - k : ℕ) : ℝ) ^ 2 := fun k hkn ↦ by
    set d : ℝ := ((n - k : ℕ) : ℝ)
    have hd : 0 ≤ d := Nat.cast_nonneg _; have hd2 : d * (d - 1) ≤ d ^ 2 := by nlinarith
    refine (gen_grad_e_to_nth_point hh hS hkn hn j).trans ?_
    have hsub := mul_le_mul_of_nonneg_left hd2 hA₂
    dsimp only [A₁, A₂, d] at hsub ⊢; linarith
  calc |genAvg true β n _|
      ≤ genAvg true β n (fun k ↦ A₁ * ((n - k : ℕ) : ℝ) + A₂ * ((n - k : ℕ) : ℝ) ^ 2) :=
        abs_genAvg_le_genAvg true hβ n hpoint
    _ = A₁ * genAvg true β n (fun k ↦ ((n - k : ℕ) : ℝ)) +
        A₂ * genAvg true β n (fun k ↦ ((n - k : ℕ) : ℝ) ^ 2) := by
        rw [← genAvg_add, genAvg_const_mul, genAvg_const_mul]
    _ ≤ A₁ * (β / (1 - β)) + A₂ * (β * (1 + β) / (1 - β) ^ 2) := add_le_add
        (mul_le_mul_of_nonneg_left (genAvg_lag_le true hβ n) hA₁)
        (mul_le_mul_of_nonneg_left (genAvg_lag_sq_le true hβ n) hA₂)
    _ = constNumSecondOrderDiff p M₁ M₂ M₃ R ε_out β ρ D₁ D₂ * h ^ 2 := by
        dsimp only [A₁, A₂]; rw [constNumSecondOrderDiff_def]; ring

private lemma inv_sqrt_add_sub_le {R ε a b : ℝ} (hR : 0 < R) (hε : 0 ≤ ε)
    (ha : R ^ 2 ≤ a) (hb : R ^ 2 ≤ b) :
    |(Real.sqrt a + ε)⁻¹ - (Real.sqrt b + ε)⁻¹| ≤ |a - b| / (2 * R * (R + ε) ^ 2) := by
  have ha0 : 0 ≤ a := (sq_nonneg R).trans ha; have hb0 : 0 ≤ b := (sq_nonneg R).trans hb
  have hsa : R ≤ Real.sqrt a := Real.le_sqrt_of_sq_le ha
  have hsb : R ≤ Real.sqrt b := Real.le_sqrt_of_sq_le hb
  have hda : 0 < Real.sqrt a + ε := by linarith
  have hdb : 0 < Real.sqrt b + ε := by linarith
  have hsum_pos : 0 < Real.sqrt a + Real.sqrt b := by linarith
  have hRε : 0 < R + ε := by linarith
  have hid : (Real.sqrt a + ε)⁻¹ - (Real.sqrt b + ε)⁻¹ =
      -(a - b) / ((Real.sqrt a + ε) * (Real.sqrt b + ε) * (Real.sqrt a + Real.sqrt b)) := by
    field_simp [hda.ne', hdb.ne', hsum_pos.ne']
    set u := Real.sqrt a; set v := Real.sqrt b
    have hu : a = u ^ 2 := (Real.sq_sqrt ha0).symm
    have hv : b = v ^ 2 := (Real.sq_sqrt hb0).symm
    rw [hu, hv]; ring
  rw [hid, abs_div, abs_neg, abs_of_pos (mul_pos (mul_pos hda hdb) hsum_pos)]
  have hden : 2 * R * (R + ε) ^ 2 ≤
      (Real.sqrt a + ε) * (Real.sqrt b + ε) * (Real.sqrt a + Real.sqrt b) := by
    have h1 : (R + ε) ^ 2 ≤ (Real.sqrt a + ε) * (Real.sqrt b + ε) := by
      rw [sq]; exact mul_le_mul (by linarith) (by linarith) hRε.le hda.le
    have h2 := mul_le_mul h1 (by linarith : 2 * R ≤ Real.sqrt a + Real.sqrt b)
      (by positivity) (by positivity)
    linarith
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hden

private lemma inv_sqrt_add_second_order_le {R ε a b c : ℝ} (hR : 0 < R) (hε : 0 ≤ ε)
    (ha : R ^ 2 ≤ a) (hb : R ^ 2 ≤ b) :
    |(Real.sqrt a + ε)⁻¹ - (Real.sqrt b + ε)⁻¹ +
      c / (2 * (Real.sqrt b + ε) ^ 2 * Real.sqrt b)| ≤
      (a - b) ^ 2 / (2 * R ^ 3 * (R + ε) ^ 2) + |a - b - c| / (2 * R * (R + ε) ^ 2) := by
  have ha0 : 0 ≤ a := (sq_nonneg R).trans ha; have hb0 : 0 ≤ b := (sq_nonneg R).trans hb
  have hsa : R ≤ Real.sqrt a := Real.le_sqrt_of_sq_le ha
  have hsb : R ≤ Real.sqrt b := Real.le_sqrt_of_sq_le hb
  have hsb_pos : 0 < Real.sqrt b := hR.trans_le hsb
  have hda : 0 < Real.sqrt a + ε := by linarith
  have hdb : 0 < Real.sqrt b + ε := by linarith
  have hsum_pos : 0 < Real.sqrt a + Real.sqrt b := by linarith
  have hRε : 0 < R + ε := by linarith
  rw [show (Real.sqrt a + ε)⁻¹ - (Real.sqrt b + ε)⁻¹ +
        c / (2 * (Real.sqrt b + ε) ^ 2 * Real.sqrt b) =
      ((Real.sqrt a + ε)⁻¹ - (Real.sqrt b + ε)⁻¹ +
        (a - b) / (2 * (Real.sqrt b + ε) ^ 2 * Real.sqrt b)) -
      (a - b - c) / (2 * (Real.sqrt b + ε) ^ 2 * Real.sqrt b) by ring]
  have hid : (Real.sqrt a + ε)⁻¹ - (Real.sqrt b + ε)⁻¹ +
        (a - b) / (2 * (Real.sqrt b + ε) ^ 2 * Real.sqrt b) =
      ((a - b) ^ 2 / (2 * Real.sqrt b * (Real.sqrt b + ε) * (Real.sqrt a + ε) *
          (Real.sqrt a + Real.sqrt b))) *
        ((Real.sqrt b + ε)⁻¹ + (Real.sqrt a + Real.sqrt b)⁻¹) := by
    field_simp [hda.ne', hdb.ne', hsb_pos.ne', hsum_pos.ne']
    set u := Real.sqrt a; set v := Real.sqrt b
    have hu : a = u ^ 2 := (Real.sq_sqrt ha0).symm
    have hv : b = v ^ 2 := (Real.sq_sqrt hb0).symm
    rw [hu, hv]; ring
  have ht1 : |(Real.sqrt a + ε)⁻¹ - (Real.sqrt b + ε)⁻¹ +
      (a - b) / (2 * (Real.sqrt b + ε) ^ 2 * Real.sqrt b)| ≤
      (a - b) ^ 2 / (2 * R ^ 3 * (R + ε) ^ 2) := by
    rw [hid, abs_of_nonneg (by positivity)]
    have hden : 4 * R ^ 2 * (R + ε) ^ 2 ≤
        2 * Real.sqrt b * (Real.sqrt b + ε) * (Real.sqrt a + ε) *
          (Real.sqrt a + Real.sqrt b) := by
      have h1 : 2 * R * (R + ε) ≤ 2 * Real.sqrt b * (Real.sqrt b + ε) := by nlinarith
      have h2 : (R + ε) * (2 * R) ≤ (Real.sqrt a + ε) * (Real.sqrt a + Real.sqrt b) := by
        nlinarith
      linarith [mul_le_mul h1 h2 (by positivity) (by positivity)]
    have hfac : (Real.sqrt b + ε)⁻¹ + (Real.sqrt a + Real.sqrt b)⁻¹ ≤ 2 / R := by
      have hi1 : (Real.sqrt b + ε)⁻¹ ≤ R⁻¹ := inv_anti₀ hR (by linarith)
      have hi2 : (Real.sqrt a + Real.sqrt b)⁻¹ ≤ (2 * R)⁻¹ :=
        inv_anti₀ (by positivity) (by linarith)
      have h32 : R⁻¹ + (2 * R)⁻¹ ≤ 2 / R := by
        rw [div_eq_mul_inv, show R⁻¹ + (2 * R)⁻¹ = (3 / 2) * R⁻¹ by field_simp [hR.ne']; ring]
        exact mul_le_mul_of_nonneg_right (by norm_num) (inv_pos.mpr hR).le
      linarith
    exact (mul_le_mul (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden) hfac
      (by positivity) (by positivity)).trans (le_of_eq (by field_simp [hR.ne', hRε.ne']; ring))
  have ht2 : |(a - b - c) / (2 * (Real.sqrt b + ε) ^ 2 * Real.sqrt b)| ≤
      |a - b - c| / (2 * R * (R + ε) ^ 2) := by
    rw [abs_div, abs_of_pos (mul_pos (mul_pos two_pos (sq_pos_of_pos hdb)) hsb_pos)]
    have hden : 2 * R * (R + ε) ^ 2 ≤ 2 * (Real.sqrt b + ε) ^ 2 * Real.sqrt b := by
      have hsq : (R + ε) ^ 2 ≤ (Real.sqrt b + ε) ^ 2 := by nlinarith
      nlinarith
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hden
  exact (abs_sub _ _).trans (add_le_add ht1 ht2)

private lemma grid_mem_horizon {h : ℝ} (hh : 0 < h) {n N : ℕ} (hn : n ≤ N) :
    (n : ℝ) * h ∈ Icc (0 : ℝ) (((N + 1 : ℕ) : ℝ) * h) :=
  ⟨by positivity, by
    have hle : (n : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ_of_le hn
    nlinarith⟩

/-- Unified inverse-root perturbation bound comparing the trajectory denominator against the
frozen denominator $R_j^{(n)}(\tilde{\theta}(n h)) + \varepsilon_{\mathrm{out}}$ up to
$O(h^2)$. -/
lemma gen_roots_in_denominators_first_order {p : ℕ} {E : ℕ → ParamSpace p → ℝ} {normR : Bool}
    {M₁ M₂ M₃ M₄ R ε_in ε_out β ρ T h D₁ D₂ D₃ : ℝ} {N : ℕ} {θ_tilde : ℝ → ParamSpace p}
    (hs : HasBoundedFourDerivatives E M₁ M₂ M₃ M₄) (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (hR : 0 < R) (hε_out : 0 ≤ ε_out) (hh : 0 < h) (hD₁ : 0 ≤ D₁)
    (hr : ∀ l ≤ N, ∀ i : Fin p, ∀ t ∈ Icc (0 : ℝ) (((N + 1 : ℕ) : ℝ) * h),
      R ≤ genR E normR ρ ε_in l i (θ_tilde t))
    (htraj : ∀ m ≤ N, ∀ i : Fin p, R ^ 2 ≤
      genAvg normR ρ m (fun k ↦ (partial1 (E k) i (θ_tilde ((k : ℝ) * h))) ^ 2) + ε_in)
    (hS : StepCalculusSummary E (genR E normR ρ ε_in) (genM E β)
      (genP E normR β ρ ε_in ε_out) (genPBar E normR β ρ ε_in ε_out)
      (genL E normR β ρ ε_in ε_out) (genLBar E normR β ρ ε_in ε_out)
      (genMDeriv E β) (genRDeriv E normR ρ ε_in) (genMainQuotDeriv E normR β ρ ε_in ε_out)
      (genODEVec E normR β ρ ε_in ε_out h) M₁ M₂ M₃ M₄ R ε_out β ρ T h D₁ D₂ D₃ N θ_tilde)
    (n : ℕ) (hn : n ≤ N) (j : Fin p) :
    |(Real.sqrt (genAvg normR ρ n (fun k ↦ (partial1 (E k) j (θ_tilde ((k : ℝ) * h))) ^ 2) +
          ε_in) + ε_out)⁻¹ -
      (genR E normR ρ ε_in n j (θ_tilde ((n : ℝ) * h)) + ε_out)⁻¹ +
      (h * genP E normR β ρ ε_in ε_out n j (θ_tilde ((n : ℝ) * h))) /
        ((genR E normR ρ ε_in n j (θ_tilde ((n : ℝ) * h)) + ε_out) ^ 2 *
          genR E normR ρ ε_in n j (θ_tilde ((n : ℝ) * h)))| ≤
      ((constFirstOrderDiff p M₁ M₂ ρ D₁ ^ 2 +
        R ^ 2 * constSecondOrderDiff p M₁ M₂ M₃ R ε_out β ρ D₁ D₂) /
        (2 * R ^ 3 * (R + ε_out) ^ 2)) * h ^ 2 := by
  let a : ℝ := genAvg normR ρ n (fun k ↦ (partial1 (E k) j (θ_tilde ((k : ℝ) * h))) ^ 2) + ε_in
  let b : ℝ := genAvg normR ρ n (fun k ↦ (partial1 (E k) j (θ_tilde ((n : ℝ) * h))) ^ 2) + ε_in
  let c : ℝ := 2 * h * genP E normR β ρ ε_in ε_out n j (θ_tilde ((n : ℝ) * h))
  have hb_sqrt : Real.sqrt b = genR E normR ρ ε_in n j (θ_tilde ((n : ℝ) * h)) := by rw [genR_def]
  have hb_ge : R ^ 2 ≤ b := by
    have hrb := hr n hn j ((n : ℝ) * h) (grid_mem_horizon hh hn); rw [← hb_sqrt] at hrb
    have hb_nn : 0 ≤ b := by
      by_contra hneg; linarith [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hneg)]
    have hsq := pow_le_pow_left₀ hR.le hrb 2; rwa [Real.sq_sqrt hb_nn] at hsq
  have hsc := inv_sqrt_add_second_order_le hR hε_out (htraj n hn j) hb_ge (c := c)
  rw [hb_sqrt, show c / (2 * (genR E normR ρ ε_in n j (θ_tilde ((n : ℝ) * h)) + ε_out) ^ 2 *
        genR E normR ρ ε_in n j (θ_tilde ((n : ℝ) * h))) =
      (h * genP E normR β ρ ε_in ε_out n j (θ_tilde ((n : ℝ) * h))) /
        ((genR E normR ρ ε_in n j (θ_tilde ((n : ℝ) * h)) + ε_out) ^ 2 *
          genR E normR ρ ε_in n j (θ_tilde ((n : ℝ) * h))) by
      dsimp only [c]; simp only [div_eq_mul_inv, mul_inv]; ring] at hsc
  have h1sq : (a - b) ^ 2 ≤ (constFirstOrderDiff p M₁ M₂ ρ D₁ * h) ^ 2 := by
    rw [← sq_abs, show a - b =
        genAvg normR ρ n (fun k ↦ (partial1 (E k) j (θ_tilde ((k : ℝ) * h))) ^ 2) -
        genAvg normR ρ n (fun k ↦ (partial1 (E k) j (θ_tilde ((n : ℝ) * h))) ^ 2) by
      dsimp only [a, b]; ring]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (gen_grad_e_squared_first_order hs hρ hh hD₁ hS n hn j) 2
  have h2' : |a - b - c| ≤ constSecondOrderDiff p M₁ M₂ M₃ R ε_out β ρ D₁ D₂ * h ^ 2 := by
    rw [show a - b - c =
        genAvg normR ρ n (fun k ↦ (partial1 (E k) j (θ_tilde ((k : ℝ) * h))) ^ 2) -
        genAvg normR ρ n (fun k ↦ (partial1 (E k) j (θ_tilde ((n : ℝ) * h))) ^ 2) -
        2 * h * genP E normR β ρ ε_in ε_out n j (θ_tilde ((n : ℝ) * h)) by
      dsimp only [a, b, c]; ring]
    exact gen_grad_e_squared_second_order hs hρ hR hε_out hh hD₁ hS n hn j
  have hRε : 0 < R + ε_out := by linarith
  exact hsc.trans ((add_le_add (div_le_div_of_nonneg_right h1sq (by positivity))
    (div_le_div_of_nonneg_right h2' (by positivity))).trans
    (le_of_eq (by field_simp [hR.ne', hRε.ne'])))

/-- Inverse-root denominator perturbation bound for RMSProp with $\varepsilon$ outside the square
root. -/
lemma lem_roots_in_denominators_first_order {p : ℕ} {E : ℕ → ParamSpace p → ℝ}
    {ρ ε T h M₁ M₂ M₃ M₄ R : ℝ} {θ₀ : ParamSpace p} {θ_tilde : ℝ → ParamSpace p}
    (hAss : RMSPropOutsideAssumptions E ρ ε T h M₁ M₂ M₃ M₄ R θ_tilde)
    (hODE : IsRMSPropOutsideODESolutionOn E ρ ε h (Nat.floor (T / h)) θ₀ θ_tilde)
    (n : ℕ) (hn : n ≤ Nat.floor (T / h)) (j : Fin p) :
    |(Real.sqrt (rawExpAvg ρ n fun k ↦ (partial1 (E k) j (θ_tilde ((k : ℝ) * h))) ^ 2) + ε)⁻¹ -
      (rmspropOutsideR E ρ n j (θ_tilde ((n : ℝ) * h)) + ε)⁻¹ +
      (h * rmspropOutsideP E ρ ε n j (θ_tilde ((n : ℝ) * h))) /
        ((rmspropOutsideR E ρ n j (θ_tilde ((n : ℝ) * h)) + ε) ^ 2 *
          rmspropOutsideR E ρ n j (θ_tilde ((n : ℝ) * h)))| ≤
      ((constFirstOrderDiff p M₁ M₂ ρ (constD1 p M₁ M₂ R ε ρ T) ^ 2 +
        R ^ 2 * constSecondOrderDiff p M₁ M₂ M₃ R ε 0 ρ (constD1 p M₁ M₂ R ε ρ T)
          (constD2 p M₁ M₂ M₃ R ε ρ T)) / (2 * R ^ 3 * (R + ε) ^ 2)) * h ^ 2 := by
  have hD₁ := (adamConstD1_pos p hAss.smooth.m1_pos hAss.smooth.m2_pos.le hAss.hR hAss.hε.le
    ⟨le_rfl, zero_lt_one⟩ hAss.hρ hAss.hT.le).le
  simpa [genAvg_false, genR_ro, genP_ro, add_zero, adamConstD1_zero, constD2_def] using
    gen_roots_in_denominators_first_order hAss.smooth hAss.hρ hAss.hR hAss.hε.le hAss.hh.1 hD₁
      (fun m hm i t ht ↦ by simpa [genR_ro] using hAss.r_lower m hm i t ht)
      (fun m hm i ↦ by simpa [genAvg_false, add_zero] using hAss.traj_sq_lower m hm i)
      (rmspropOutside_genSummary hAss hODE) n hn j

/-! ### 4. Unified Local Truncation Error Bound and Four Algorithm Specializations -/

private lemma genMainQuotDeriv_sub_eval {p : ℕ} (E : ℕ → ParamSpace p → ℝ) (normR : Bool)
    (β ρ ε_in ε_out : ℝ) (n : ℕ) (j : Fin p) (θ v : ParamSpace p) :
    let v₀ : ParamSpace p := WithLp.toLp 2 fun i : Fin p ↦
      -genM E β n i θ / (genR E normR ρ ε_in n i θ + ε_out)
    genMainQuotDeriv E normR β ρ ε_in ε_out n j θ v -
      (genM E β n j θ * genPBar E normR β ρ ε_in ε_out n j θ /
          ((genR E normR ρ ε_in n j θ + ε_out) ^ 2 * genR E normR ρ ε_in n j θ) -
        genLBar E normR β ρ ε_in ε_out n j θ / (genR E normR ρ ε_in n j θ + ε_out)) =
      genMainQuotDeriv E normR β ρ ε_in ε_out n j θ (v - v₀) := by
  intro v₀
  have hM0 : genMDeriv E β n j θ v₀ = -genLBar E normR β ρ ε_in ε_out n j θ := by
    rw [genMDeriv_def, genLBar_def, ← genAvg_true β, ← genAvg_true β, ← neg_one_mul,
      genAvg_const_mul]
    refine congrArg (genAvg true β n) (funext fun k ↦ ?_)
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    change partial2 (E k) i j θ * (-genM E β n i θ / (genR E normR ρ ε_in n i θ + ε_out)) = _
    ring
  have hR0 : genRDeriv E normR ρ ε_in n j θ v₀ =
      -(genR E normR ρ ε_in n j θ)⁻¹ * genPBar E normR β ρ ε_in ε_out n j θ := by
    rw [genRDeriv_def, genPBar_def, neg_mul, ← mul_neg]
    congr 1; rw [← neg_one_mul, genAvg_const_mul]
    refine congrArg (genAvg normR ρ n) (funext fun k ↦ ?_)
    rw [show -1 * (partial1 (E k) j θ * ∑ i : Fin p, partial2 (E k) i j θ *
        (genM E β n i θ / (genR E normR ρ ε_in n i θ + ε_out))) =
        partial1 (E k) j θ * (-1 * ∑ i : Fin p, partial2 (E k) i j θ *
        (genM E β n i θ / (genR E normR ρ ε_in n i θ + ε_out))) by ring]
    congr 1; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change partial2 (E k) i j θ * (-genM E β n i θ / (genR E normR ρ ε_in n i θ + ε_out)) = _
    ring
  have hMsub : genMDeriv E β n j θ v - genMDeriv E β n j θ v₀ = genMDeriv E β n j θ (v - v₀) := by
    rw [genMDeriv_def, genMDeriv_def, genMDeriv_def, ← genAvg_true β, ← genAvg_true β,
      ← genAvg_true β, genAvg_sub]
    refine congrArg (genAvg true β n) (funext fun k ↦ ?_)
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_sub]
  have hRsub : genRDeriv E normR ρ ε_in n j θ v - genRDeriv E normR ρ ε_in n j θ v₀ =
      genRDeriv E normR ρ ε_in n j θ (v - v₀) := by
    rw [genRDeriv_def, genRDeriv_def, genRDeriv_def, ← mul_sub, genAvg_sub]
    congr 1; refine congrArg (genAvg normR ρ n) (funext fun k ↦ ?_)
    rw [← mul_sub, ← Finset.sum_sub_distrib]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_sub]
  rw [genMainQuotDeriv_def, genMainQuotDeriv_def, ← hMsub, ← hRsub, hM0, hR0]
  simp only [div_eq_mul_inv, mul_inv]; ring

private lemma abs_genMainQuotDeriv_le {p : ℕ} {E : ℕ → ParamSpace p → ℝ} {normR : Bool}
    {β ρ ε_in ε_out M₁ M₂ M₃ M₄ R W : ℝ}
    (hs : HasBoundedFourDerivatives E M₁ M₂ M₃ M₄) (hβ : β ∈ Ico (0 : ℝ) 1)
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hR : 0 < R) (hε_out : 0 ≤ ε_out) (hW : 0 ≤ W)
    (n : ℕ) (j : Fin p) (θ w : ParamSpace p)
    (hrj : R ≤ genR E normR ρ ε_in n j θ) (hw : ∀ i : Fin p, |w.ofLp i| ≤ W) :
    |genMainQuotDeriv E normR β ρ ε_in ε_out n j θ w| ≤
      ((p : ℝ) * M₂ / (R + ε_out) + M₁ ^ 2 * M₂ * (p : ℝ) / ((R + ε_out) ^ 2 * R)) * W := by
  have hM₁ := hs.m1_pos.le; have hM₂ := hs.m2_pos.le; have hRε : 0 < R + ε_out := by linarith
  have hrj_pos : 0 < genR E normR ρ ε_in n j θ := hR.trans_le hrj
  have hrε_le : R + ε_out ≤ genR E normR ρ ε_in n j θ + ε_out := by linarith
  have hinner : ∀ k : ℕ, |∑ i : Fin p, partial2 (E k) i j θ * w.ofLp i| ≤ (p : ℝ) * M₂ * W := by
    intro k
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ ↦ M₂ * W) fun i _ ↦ ?_).trans_eq (by simp [mul_assoc])
    rw [abs_mul]; exact mul_le_mul (hs.bound_partial2 k i j θ) (hw i) (abs_nonneg _) hM₂
  have hMd : |genMDeriv E β n j θ w| ≤ (p : ℝ) * M₂ * W := by
    rw [genMDeriv_def, ← genAvg_true β]
    exact abs_genAvg_le true hβ n (B := (p : ℝ) * M₂ * W) (by positivity) fun k _ ↦ hinner k
  have hRd : |genRDeriv E normR ρ ε_in n j θ w| ≤ M₁ * (p : ℝ) * M₂ * W / R := by
    rw [genRDeriv_def, abs_mul, abs_of_pos (inv_pos.mpr hrj_pos)]
    have havg := abs_genAvg_le normR ⟨hρ.1.le, hρ.2⟩ n (B := M₁ * ((p : ℝ) * M₂ * W))
      (by positivity)
      (a := fun k ↦ partial1 (E k) j θ * ∑ i : Fin p, partial2 (E k) i j θ * w.ofLp i)
      fun k _ ↦ by
        rw [abs_mul]; exact mul_le_mul (hs.bound_partial1 k j θ) (hinner k) (abs_nonneg _) hM₁
    exact (mul_le_mul (inv_anti₀ hR hrj) havg (abs_nonneg _) (inv_pos.mpr hR).le).trans
      (le_of_eq (by ring))
  have ht1 : |genMDeriv E β n j θ w / (genR E normR ρ ε_in n j θ + ε_out)| ≤
      ((p : ℝ) * M₂ / (R + ε_out)) * W := by
    rw [abs_div, abs_of_pos (hRε.trans_le hrε_le)]
    exact (div_le_div₀ (by positivity) hMd hRε hrε_le).trans (le_of_eq (by ring))
  have ht2 : |genM E β n j θ * genRDeriv E normR ρ ε_in n j θ w /
      (genR E normR ρ ε_in n j θ + ε_out) ^ 2| ≤
      (M₁ ^ 2 * M₂ * (p : ℝ) / ((R + ε_out) ^ 2 * R)) * W := by
    rw [abs_div, abs_mul, abs_of_pos (sq_pos_of_pos (hRε.trans_le hrε_le))]
    have hnum := mul_le_mul (gen_abs_M_le hs hβ n j θ) hRd (abs_nonneg _) hM₁
    have hsq : (R + ε_out) ^ 2 ≤ (genR E normR ρ ε_in n j θ + ε_out) ^ 2 := by nlinarith
    exact (div_le_div₀ (by positivity) hnum (sq_pos_of_pos hRε) hsq).trans
      (le_of_eq (by field_simp [hR.ne', hRε.ne']))
  rw [genMainQuotDeriv_def]
  exact (abs_sub _ _).trans ((add_le_add ht1 ht2).trans (le_of_eq (by ring)))

/-- Unified $O(h^3)$ local truncation error bound along a piecewise modified ODE solution,
covering both RMSProp and Adam with $\varepsilon$ outside or inside the square root. -/
lemma gen_local_error_bound {p : ℕ} {E : ℕ → ParamSpace p → ℝ} {normR : Bool}
    {β ρ ε_in ε_out T h M₁ M₂ M₃ M₄ R : ℝ} {N : ℕ} {θ_tilde : ℝ → ParamSpace p}
    (hs : HasBoundedFourDerivatives E M₁ M₂ M₃ M₄) (hβ : β ∈ Ico (0 : ℝ) 1)
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hε_out : 0 ≤ ε_out) (hT : 0 < T) (hh : h ∈ Ioc (0 : ℝ) T)
    (hR : 0 < R)
    (hr : ∀ l ≤ N, ∀ i : Fin p, ∀ t ∈ Icc (0 : ℝ) (((N + 1 : ℕ) : ℝ) * h),
      R ≤ genR E normR ρ ε_in l i (θ_tilde t))
    (htraj : ∀ m ≤ N, ∀ i : Fin p, R ^ 2 ≤
      genAvg normR ρ m (fun k ↦ (partial1 (E k) i (θ_tilde ((k : ℝ) * h))) ^ 2) + ε_in)
    (hODE : ∀ m ≤ N, ∀ t ∈ Icc ((m : ℝ) * h) (((m + 1 : ℕ) : ℝ) * h),
      HasDerivWithinAt θ_tilde (genODEVec E normR β ρ ε_in ε_out h m (θ_tilde t))
        (Icc ((m : ℝ) * h) (((m + 1 : ℕ) : ℝ) * h)) t)
    (hS : StepCalculusSummary E (genR E normR ρ ε_in) (genM E β)
      (genP E normR β ρ ε_in ε_out) (genPBar E normR β ρ ε_in ε_out)
      (genL E normR β ρ ε_in ε_out) (genLBar E normR β ρ ε_in ε_out)
      (genMDeriv E β) (genRDeriv E normR ρ ε_in) (genMainQuotDeriv E normR β ρ ε_in ε_out)
      (genODEVec E normR β ρ ε_in ε_out h) M₁ M₂ M₃ M₄ R ε_out β ρ T h
      (adamConstD1 p M₁ M₂ R ε_out β ρ T) (adamConstD2 p M₁ M₂ M₃ R ε_out β ρ T)
      (adamConstD3 p M₁ M₂ M₃ M₄ R ε_out β ρ T) N θ_tilde)
    (n : ℕ) (hn : n ≤ N) (j : Fin p) :
    |(θ_tilde (((n + 1 : ℕ) : ℝ) * h)).ofLp j - (θ_tilde ((n : ℝ) * h)).ofLp j +
      h * (expAvg β n (fun k ↦ partial1 (E k) j (θ_tilde ((k : ℝ) * h))) /
        (Real.sqrt (genAvg normR ρ n
          (fun k ↦ (partial1 (E k) j (θ_tilde ((k : ℝ) * h))) ^ 2) + ε_in) + ε_out))| ≤
      constLocalError p M₁ M₂ M₃ M₄ R ε_out β ρ T * h ^ 3 := by
  have hM₁ := hs.m1_pos.le; have hM₂ := hs.m2_pos.le; have hRε : 0 < R + ε_out := by linarith
  have hh0 : 0 < h := hh.1
  have hD₁ := (adamConstD1_pos p hs.m1_pos hM₂ hR hε_out hβ hρ hT.le).le
  set D₁ := adamConstD1 p M₁ M₂ R ε_out β ρ T
  set D₂ := adamConstD2 p M₁ M₂ M₃ R ε_out β ρ T
  set D₃ := adamConstD3 p M₁ M₂ M₃ M₄ R ε_out β ρ T
  set a : ℝ := (n : ℝ) * h; set b : ℝ := ((n + 1 : ℕ) : ℝ) * h
  have hab : a ≤ b := by dsimp only [a, b]; push_cast; nlinarith
  have hba : b - a = h := by dsimp only [a, b]; push_cast; ring
  have htn : a ∈ Icc (0 : ℝ) (((N + 1 : ℕ) : ℝ) * h) := grid_mem_horizon hh0 hn
  set θn : ParamSpace p := θ_tilde a
  set Mn := genM E β n j θn; set Rn := genR E normR ρ ε_in n j θn
  set Pn := genP E normR β ρ ε_in ε_out n j θn; set PBn := genPBar E normR β ρ ε_in ε_out n j θn
  set Ln := genL E normR β ρ ε_in ε_out n j θn; set LBn := genLBar E normR β ρ ε_in ε_out n j θn
  rcases hS.ode_d2_d3 n hn j with ⟨g'', g''', hdg', hdg'', _hg2, hg3, hg2_close⟩
  have hstepA : |(θ_tilde b).ofLp j - (θ_tilde a).ofLp j -
      (genODEVec E normR β ρ ε_in ε_out h n θn).ofLp j * h +
      (h ^ 2 / 2) * genMainQuotDeriv E normR β ρ ε_in ε_out n j θn
        (genODEVec E normR β ρ ε_in ε_out h n θn)| ≤
      (D₃ / 6 + (constC17 p M₁ M₂ M₃ R ε_out ρ D₁ + adamConstC18 p M₁ M₂ M₃ R ε_out β D₁) / 2) *
        h ^ 3 := by
    have htay := taylor3_right_bound hab (fun t ht ↦ hasDerivWithinAt_coord (hODE n hn t ht) j)
      hdg' hdg'' hg3
    rw [hba] at htay
    have hsplit : (θ_tilde b).ofLp j - (θ_tilde a).ofLp j -
          (genODEVec E normR β ρ ε_in ε_out h n θn).ofLp j * h +
          (h ^ 2 / 2) * genMainQuotDeriv E normR β ρ ε_in ε_out n j θn
            (genODEVec E normR β ρ ε_in ε_out h n θn) =
        ((θ_tilde b).ofLp j - (θ_tilde a).ofLp j -
          (genODEVec E normR β ρ ε_in ε_out h n θn).ofLp j * h - (g'' a / 2) * h ^ 2) +
        (h ^ 2 / 2) * (g'' a + genMainQuotDeriv E normR β ρ ε_in ε_out n j θn
          (genODEVec E normR β ρ ε_in ε_out h n θn)) := by ring
    rw [hsplit]
    have h2 : |(h ^ 2 / 2) * (g'' a + genMainQuotDeriv E normR β ρ ε_in ε_out n j θn
        (genODEVec E normR β ρ ε_in ε_out h n θn))| ≤
        ((constC17 p M₁ M₂ M₃ R ε_out ρ D₁ +
          adamConstC18 p M₁ M₂ M₃ R ε_out β D₁) / 2) * h ^ 3 := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < h ^ 2 / 2)]
      exact (mul_le_mul_of_nonneg_left (hg2_close a (left_mem_Icc.mpr hab))
        (by positivity)).trans (le_of_eq (by ring))
    exact (abs_add_le _ _).trans ((add_le_add htay h2).trans (le_of_eq (by ring)))
  have hstepB : |genMainQuotDeriv E normR β ρ ε_in ε_out n j θn
        (genODEVec E normR β ρ ε_in ε_out h n θn) -
      (Mn * PBn / ((Rn + ε_out) ^ 2 * Rn) - LBn / (Rn + ε_out))| ≤
      constFrDerHBound p M₁ M₂ R ε_out β ρ * h := by
    rw [genMainQuotDeriv_sub_eval]
    have hW : 0 ≤ h * constParamDerFirstOrder p M₁ M₂ R ε_out β ρ :=
      mul_nonneg hh0.le (constParamDerFirstOrder_nonneg p hM₁ hM₂ hR hε_out hβ ⟨hρ.1.le, hρ.2⟩)
    have hw : ∀ i : Fin p, |(genODEVec E normR β ρ ε_in ε_out h n θn -
          WithLp.toLp 2 (fun i ↦
            -genM E β n i θn / (genR E normR ρ ε_in n i θn + ε_out))).ofLp i| ≤
        h * constParamDerFirstOrder p M₁ M₂ R ε_out β ρ := fun i ↦ by
      rw [show (genODEVec E normR β ρ ε_in ε_out h n θn - WithLp.toLp 2
          (fun i ↦ -genM E β n i θn / (genR E normR ρ ε_in n i θn + ε_out))).ofLp i =
          (genODEVec E normR β ρ ε_in ε_out h n θn).ofLp i +
          genM E β n i θn / (genR E normR ρ ε_in n i θn + ε_out) by
            simp [sub_eq_add_neg, neg_div],
        constParamDerFirstOrder_def]
      exact hS.ode_residual n hn i a (left_mem_Icc.mpr hab)
    exact (abs_genMainQuotDeriv_le hs hβ hρ hR hε_out hW n j θn _ (hr n hn j a htn) hw).trans
      (le_of_eq (by rw [constFrDerHBound_def]; ring))
  have hstepC : |(θ_tilde b).ofLp j - (θ_tilde a).ofLp j + h * Mn / (Rn + ε_out) -
      h ^ 2 * (Mn * Pn) / ((Rn + ε_out) ^ 2 * Rn) + h ^ 2 * Ln / (Rn + ε_out)| ≤
      (D₃ / 6 + (constC17 p M₁ M₂ M₃ R ε_out ρ D₁ + adamConstC18 p M₁ M₂ M₃ R ε_out β D₁ +
        constFrDerHBound p M₁ M₂ R ε_out β ρ) / 2) * h ^ 3 := by
    have hcancel : (θ_tilde b).ofLp j - (θ_tilde a).ofLp j + h * Mn / (Rn + ε_out) -
          h ^ 2 * (Mn * Pn) / ((Rn + ε_out) ^ 2 * Rn) + h ^ 2 * Ln / (Rn + ε_out) =
        ((θ_tilde b).ofLp j - (θ_tilde a).ofLp j -
          (genODEVec E normR β ρ ε_in ε_out h n θn).ofLp j * h +
          (h ^ 2 / 2) * genMainQuotDeriv E normR β ρ ε_in ε_out n j θn
            (genODEVec E normR β ρ ε_in ε_out h n θn)) -
        (h ^ 2 / 2) * (genMainQuotDeriv E normR β ρ ε_in ε_out n j θn
            (genODEVec E normR β ρ ε_in ε_out h n θn) -
          (Mn * PBn / ((Rn + ε_out) ^ 2 * Rn) - LBn / (Rn + ε_out))) := by
      rw [genODEVec_ofLp_apply]; dsimp only [Mn, Rn, Pn, PBn, Ln, LBn]
      simp only [div_eq_mul_inv, mul_inv]; ring
    rw [hcancel]
    have h2 : |(h ^ 2 / 2) * (genMainQuotDeriv E normR β ρ ε_in ε_out n j θn
        (genODEVec E normR β ρ ε_in ε_out h n θn) -
      (Mn * PBn / ((Rn + ε_out) ^ 2 * Rn) - LBn / (Rn + ε_out)))| ≤
        (constFrDerHBound p M₁ M₂ R ε_out β ρ / 2) * h ^ 3 := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < h ^ 2 / 2)]
      exact (mul_le_mul_of_nonneg_left hstepB (by positivity)).trans (le_of_eq (by ring))
    exact (abs_sub _ _).trans ((add_le_add hstepA h2).trans (le_of_eq (by ring)))
  set M_traj := expAvg β n (fun k ↦ partial1 (E k) j (θ_tilde ((k : ℝ) * h)))
  set A_traj := genAvg normR ρ n (fun k ↦ (partial1 (E k) j (θ_tilde ((k : ℝ) * h))) ^ 2) + ε_in
  set D_traj := (Real.sqrt A_traj + ε_out)⁻¹; set Dn := (Rn + ε_out)⁻¹
  have hD_traj_le : |D_traj| ≤ (R + ε_out)⁻¹ := by
    have hsa : R ≤ Real.sqrt A_traj := Real.le_sqrt_of_sq_le (htraj n hn j)
    rw [abs_of_pos (inv_pos.mpr (by linarith))]; exact inv_anti₀ hRε (by linarith)
  have hDiff_decomp : (θ_tilde b).ofLp j - (θ_tilde a).ofLp j +
        h * (M_traj / (Real.sqrt A_traj + ε_out)) =
      ((θ_tilde b).ofLp j - (θ_tilde a).ofLp j + h * Mn / (Rn + ε_out) -
        h ^ 2 * (Mn * Pn) / ((Rn + ε_out) ^ 2 * Rn) + h ^ 2 * Ln / (Rn + ε_out)) +
      (h * Mn * (D_traj - Dn + (h * Pn) / ((Rn + ε_out) ^ 2 * Rn)) +
        h * (M_traj - Mn - h * Ln) * D_traj + h ^ 2 * Ln * (D_traj - Dn)) := by
    dsimp only [D_traj, Dn]; rw [div_eq_mul_inv]; ring
  have hD_term1 : |h * Mn * (D_traj - Dn + (h * Pn) / ((Rn + ε_out) ^ 2 * Rn))| ≤
      (M₁ * (constFirstOrderDiff p M₁ M₂ ρ D₁ ^ 2 +
        R ^ 2 * constSecondOrderDiff p M₁ M₂ M₃ R ε_out β ρ D₁ D₂) /
        (2 * R ^ 3 * (R + ε_out) ^ 2)) * h ^ 3 := by
    have hroot :=
      gen_roots_in_denominators_first_order hs hρ hR hε_out hh0 hD₁ hr htraj hS n hn j
    have hMn : |h * Mn| ≤ h * M₁ := by
      rw [abs_mul, abs_of_pos hh0]
      exact mul_le_mul_of_nonneg_left (gen_abs_M_le hs hβ n j θn) hh0.le
    rw [abs_mul]
    exact (mul_le_mul hMn hroot (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
  have hD_term2 : |h * (M_traj - Mn - h * Ln) * D_traj| ≤
      (constNumSecondOrderDiff p M₁ M₂ M₃ R ε_out β ρ D₁ D₂ / (R + ε_out)) * h ^ 3 := by
    have hnum := gen_num_second_order hs hβ hR hε_out hh0 hD₁ hS n hn j
    have hN0 : 0 ≤ constNumSecondOrderDiff p M₁ M₂ M₃ R ε_out β ρ D₁ D₂ * h ^ 2 :=
      (abs_nonneg _).trans hnum
    rw [abs_mul, abs_mul, abs_of_pos hh0]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hnum hh0.le) hD_traj_le (abs_nonneg _)
      (by positivity)).trans (le_of_eq (by ring))
  have hD_term3 : |h ^ 2 * Ln * (D_traj - Dn)| ≤
      (adamConstL p M₁ M₂ R ε_out β * constFirstOrderDiff p M₁ M₂ ρ D₁ /
        (2 * R * (R + ε_out) ^ 2)) * h ^ 3 := by
    have hLn : |Ln| ≤ adamConstL p M₁ M₂ R ε_out β :=
      gen_abs_L_le hs hβ hR hε_out n j θn fun l hl i ↦ hr l (hl.trans hn) i a htn
    let B_n : ℝ := genAvg normR ρ n (fun k ↦ (partial1 (E k) j θn) ^ 2) + ε_in
    have hBn_sqrt : Real.sqrt B_n = Rn := by dsimp only [Rn, B_n]; rw [genR_def]
    have hBn_ge : R ^ 2 ≤ B_n := by
      have hrb : R ≤ Rn := hr n hn j a htn; rw [← hBn_sqrt] at hrb
      have hnn : 0 ≤ B_n := by
        by_contra hneg; linarith [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hneg)]
      have hsq := pow_le_pow_left₀ hR.le hrb 2; rwa [Real.sq_sqrt hnn] at hsq
    have hDsub : |D_traj - Dn| ≤
        constFirstOrderDiff p M₁ M₂ ρ D₁ * h / (2 * R * (R + ε_out) ^ 2) := by
      have hsc := inv_sqrt_add_sub_le hR hε_out (htraj n hn j) hBn_ge
      rw [hBn_sqrt] at hsc
      refine hsc.trans (div_le_div_of_nonneg_right ?_ (by positivity))
      rw [show A_traj - B_n =
          genAvg normR ρ n (fun k ↦ (partial1 (E k) j (θ_tilde ((k : ℝ) * h))) ^ 2) -
          genAvg normR ρ n (fun k ↦ (partial1 (E k) j θn) ^ 2) by dsimp only [A_traj, B_n]; ring]
      exact gen_grad_e_squared_first_order hs hρ hh0 hD₁ hS n hn j
    have hL_nn : 0 ≤ adamConstL p M₁ M₂ R ε_out β := (abs_nonneg _).trans hLn
    rw [abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos hh0)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hLn (sq_nonneg h)) hDsub (abs_nonneg _)
      (by positivity)).trans (le_of_eq (by ring))
  have hraw_le : |(θ_tilde b).ofLp j - (θ_tilde a).ofLp j +
      h * (M_traj / (Real.sqrt A_traj + ε_out))| ≤
      constLocalErrorRaw p M₁ M₂ M₃ M₄ R ε_out β ρ T * h ^ 3 := by
    rw [hDiff_decomp]
    have h1 := abs_add_le
      ((θ_tilde b).ofLp j - (θ_tilde a).ofLp j + h * Mn / (Rn + ε_out) -
        h ^ 2 * (Mn * Pn) / ((Rn + ε_out) ^ 2 * Rn) + h ^ 2 * Ln / (Rn + ε_out))
      (h * Mn * (D_traj - Dn + (h * Pn) / ((Rn + ε_out) ^ 2 * Rn)) +
        h * (M_traj - Mn - h * Ln) * D_traj + h ^ 2 * Ln * (D_traj - Dn))
    have h2 := abs_add_le
      (h * Mn * (D_traj - Dn + (h * Pn) / ((Rn + ε_out) ^ 2 * Rn)) +
        h * (M_traj - Mn - h * Ln) * D_traj)
      (h ^ 2 * Ln * (D_traj - Dn))
    have h3 := abs_add_le
      (h * Mn * (D_traj - Dn + (h * Pn) / ((Rn + ε_out) ^ 2 * Rn)))
      (h * (M_traj - Mn - h * Ln) * D_traj)
    rw [constLocalErrorRaw_def]; dsimp only [D₁, D₂, D₃] at hstepC hD_term1 hD_term2 hD_term3 ⊢
    linarith
  exact hraw_le.trans (mul_le_mul_of_nonneg_right
    (constLocalErrorRaw_le_constLocalError p M₁ M₂ M₃ M₄ R ε_out β ρ T) (pow_nonneg hh0.le 3))

/-- Local truncation error bound of order $O(h^3)$ for RMSProp with $\varepsilon$ outside the
square root. -/
theorem rmsprop_outside_local_error_bound {p : ℕ} {E : ℕ → ParamSpace p → ℝ}
    {ρ ε T h M₁ M₂ M₃ M₄ R : ℝ} {θ₀ : ParamSpace p} {θ_tilde : ℝ → ParamSpace p}
    (hAss : RMSPropOutsideAssumptions E ρ ε T h M₁ M₂ M₃ M₄ R θ_tilde)
    (hODE : IsRMSPropOutsideODESolutionOn E ρ ε h (Nat.floor (T / h)) θ₀ θ_tilde)
    (n : ℕ) (hn : n ≤ Nat.floor (T / h)) (j : Fin p) :
    |(θ_tilde (((n + 1 : ℕ) : ℝ) * h)).ofLp j - (θ_tilde ((n : ℝ) * h)).ofLp j +
      h * (partial1 (E n) j (θ_tilde ((n : ℝ) * h)) /
        (Real.sqrt (rawExpAvg ρ n fun k ↦ (partial1 (E k) j (θ_tilde ((k : ℝ) * h))) ^ 2) +
          ε))| ≤ constLocalError p M₁ M₂ M₃ M₄ R ε 0 ρ T * h ^ 3 := by
  simpa [genAvg_false, expAvg_zero, add_zero] using
    gen_local_error_bound hAss.smooth ⟨le_rfl, zero_lt_one⟩ hAss.hρ hAss.hε.le hAss.hT hAss.hh
      hAss.hR (fun m hm i t ht ↦ by simpa [genR_ro] using hAss.r_lower m hm i t ht)
      (fun m hm i ↦ by simpa [genAvg_false, add_zero] using hAss.traj_sq_lower m hm i)
      (fun m hm t ht ↦ by simpa [genODEVec_ro] using hODE.step_ode m hm t ht)
      (rmspropOutside_genSummary hAss hODE) n hn j

/-- Local truncation error bound of order $O(h^3)$ for RMSProp with $\varepsilon$ inside the
square root. -/
theorem rmsprop_inside_local_error_bound {p : ℕ} {E : ℕ → ParamSpace p → ℝ}
    {ρ ε T h M₁ M₂ M₃ M₄ : ℝ} {θ₀ : ParamSpace p} {θ_tilde : ℝ → ParamSpace p}
    (hAss : RMSPropInsideAssumptions E ρ ε T h M₁ M₂ M₃ M₄)
    (hODE : IsRMSPropInsideODESolution E ρ ε h θ₀ θ_tilde) (n : ℕ) (j : Fin p) :
    |(θ_tilde (((n + 1 : ℕ) : ℝ) * h)).ofLp j - (θ_tilde ((n : ℝ) * h)).ofLp j +
      h * (partial1 (E n) j (θ_tilde ((n : ℝ) * h)) /
        Real.sqrt (rawExpAvg ρ n (fun k ↦ (partial1 (E k) j (θ_tilde ((k : ℝ) * h))) ^ 2) +
          ε))| ≤ constLocalError p M₁ M₂ M₃ M₄ (Real.sqrt ε) 0 0 ρ T * h ^ 3 := by
  have hS := rmspropInside_stepCalculusSummary n hAss hODE
  have hr : rmspropInsideR E ρ ε = genR E false ρ ε :=
    funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ (genR_ri _ _ _ _ _ _).symm
  rw [hr, show (fun n j θ ↦ partial1 (E n) j θ) = genM E 0 from
      funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ (genM_zero _ _ _ _).symm,
    show rmspropInsideP E ρ ε = genP E false 0 ρ ε 0 from
      funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ (genP_ri _ _ _ _ _ _).symm,
    show rmspropInsidePBar E ρ ε = genPBar E false 0 ρ ε 0 from
      funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ (genPBar_ri _ _ _ _ _ _).symm,
    show (fun _ _ _ ↦ (0 : ℝ)) = genL E false 0 ρ ε 0 from
      funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ (genL_zero _ _ _ _ _ _ _ _).symm,
    show (fun n j θ ↦ ∑ i : Fin p, partial2 (E n) i j θ *
        (partial1 (E n) i θ / genR E false ρ ε n i θ)) = genLBar E false 0 ρ ε 0 from
      funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ by rw [genLBar_zero]; simp only [add_zero],
    show (fun n j θ (v : ParamSpace p) ↦ ∑ i : Fin p, partial2 (E n) i j θ * v.ofLp i) =
        genMDeriv E 0 from
      funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ by
        rw [genMDeriv_def, expAvg_zero],
    show rmspropInsideODEVec E ρ ε h = genODEVec E false 0 ρ ε 0 h from
      funext fun _ ↦ funext fun _ ↦ (genODEVec_ri _ _ _ _ _ _).symm,
    ← adamConstD1_zero, constD2_def, constD3_def] at hS
  simpa [genAvg_false, expAvg_zero, add_zero] using
    gen_local_error_bound hAss.smooth ⟨le_rfl, zero_lt_one⟩ hAss.hρ le_rfl hAss.hT hAss.hh
      (Real.sqrt_pos.mpr hAss.hε)
      (fun m _ i t _ ↦ by simpa [genR_ri] using hAss.r_lower m i (θ_tilde t))
      (fun m _ i ↦ by simpa [genAvg_false] using hAss.traj_sq_lower θ_tilde m i)
      (fun m _ t ht ↦ by simpa [genODEVec_ri] using hODE.step_ode m t ht) hS n le_rfl j

/-- Local truncation error bound of order $O(h^3)$ for Adam with $\varepsilon$ outside the square
root. -/
theorem adam_outside_local_error_bound {p : ℕ} {E : ℕ → ParamSpace p → ℝ}
    {β ρ ε T h M₁ M₂ M₃ M₄ R : ℝ} {θ₀ : ParamSpace p} {θ_tilde : ℝ → ParamSpace p}
    (hAss : AdamOutsideAssumptions E β ρ ε T h M₁ M₂ M₃ M₄ R θ_tilde)
    (hODE : IsAdamOutsideODESolutionOn E β ρ ε h (Nat.floor (T / h)) θ₀ θ_tilde)
    (n : ℕ) (hn : n ≤ Nat.floor (T / h)) (j : Fin p) :
    |(θ_tilde (((n + 1 : ℕ) : ℝ) * h)).ofLp j - (θ_tilde ((n : ℝ) * h)).ofLp j +
      h * (expAvg β n (fun k ↦ partial1 (E k) j (θ_tilde ((k : ℝ) * h))) /
        (Real.sqrt (expAvg ρ n fun k ↦ (partial1 (E k) j (θ_tilde ((k : ℝ) * h))) ^ 2) +
          ε))| ≤ constLocalError p M₁ M₂ M₃ M₄ R ε β ρ T * h ^ 3 := by
  have hS := adamOutside_stepCalculusSummary hAss hODE
  rw [show adamOutsideR E ρ = genR E true ρ 0 from
      funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ (genR_ao _ _ _ _ _).symm,
    show adamM E β = genM E β from
      funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ (genM_adam _ _ _ _ _).symm,
    show adamOutsideP E β ρ ε = genP E true β ρ 0 ε from
      funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ (genP_ao _ _ _ _ _ _ _).symm,
    show adamOutsidePBar E β ρ ε = genPBar E true β ρ 0 ε from
      funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ (genPBar_ao _ _ _ _ _ _ _).symm,
    show adamOutsideL E β ρ ε = genL E true β ρ 0 ε from
      funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ (genL_ao _ _ _ _ _ _ _).symm,
    show adamOutsideLBar E β ρ ε = genLBar E true β ρ 0 ε from
      funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ (genLBar_ao _ _ _ _ _ _ _).symm,
    show adamOutsideODEVec E β ρ ε h = genODEVec E true β ρ 0 ε h from
      funext fun _ ↦ funext fun _ ↦ (genODEVec_ao _ _ _ _ _ _ _).symm] at hS
  simpa [genAvg_true, add_zero] using
    gen_local_error_bound hAss.smooth ⟨hAss.hβ.1.le, hAss.hβ.2⟩ hAss.hρ hAss.hε.le hAss.hT hAss.hh
      hAss.hR (fun m hm i t ht ↦ by simpa [genR_ao] using hAss.r_lower m hm i t ht)
      (fun m hm i ↦ by simpa [genAvg_true, add_zero] using hAss.traj_sq_lower m hm i)
      (fun m hm t ht ↦ by simpa [genODEVec_ao] using hODE.step_ode m hm t ht) hS n hn j

/-- Local truncation error bound of order $O(h^3)$ for Adam with $\varepsilon$ inside the square
root. -/
theorem adam_inside_local_error_bound {p : ℕ} {E : ℕ → ParamSpace p → ℝ}
    {β ρ ε T h M₁ M₂ M₃ M₄ : ℝ} {θ₀ : ParamSpace p} {θ_tilde : ℝ → ParamSpace p}
    (hAss : AdamInsideAssumptions E β ρ ε T h M₁ M₂ M₃ M₄)
    (hODE : IsAdamInsideODESolution E β ρ ε h θ₀ θ_tilde) (n : ℕ) (j : Fin p) :
    |(θ_tilde (((n + 1 : ℕ) : ℝ) * h)).ofLp j - (θ_tilde ((n : ℝ) * h)).ofLp j +
      h * (expAvg β n (fun k ↦ partial1 (E k) j (θ_tilde ((k : ℝ) * h))) /
        Real.sqrt (expAvg ρ n (fun k ↦ (partial1 (E k) j (θ_tilde ((k : ℝ) * h))) ^ 2) +
          ε))| ≤ constLocalError p M₁ M₂ M₃ M₄ (Real.sqrt ε) 0 β ρ T * h ^ 3 := by
  have hS := adamInside_stepCalculusSummary n hAss hODE
  rw [show adamInsideR E ρ ε = genR E true ρ ε from
      funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ (genR_ai _ _ _ _ _ _).symm,
    show adamM E β = genM E β from
      funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ (genM_adam _ _ _ _ _).symm,
    show adamInsideP E β ρ ε = genP E true β ρ ε 0 from
      funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ (genP_ai _ _ _ _ _ _ _).symm,
    show adamInsidePBar E β ρ ε = genPBar E true β ρ ε 0 from
      funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ (genPBar_ai _ _ _ _ _ _ _).symm,
    show adamInsideL E β ρ ε = genL E true β ρ ε 0 from
      funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ (genL_ai _ _ _ _ _ _ _).symm,
    show adamInsideLBar E β ρ ε = genLBar E true β ρ ε 0 from
      funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ (genLBar_ai _ _ _ _ _ _ _).symm,
    show adamInsideODEVec E β ρ ε h = genODEVec E true β ρ ε 0 h from
      funext fun _ ↦ funext fun _ ↦ (genODEVec_ai _ _ _ _ _ _ _).symm] at hS
  simpa [genAvg_true, add_zero] using
    gen_local_error_bound hAss.smooth ⟨hAss.hβ.1.le, hAss.hβ.2⟩ hAss.hρ le_rfl hAss.hT hAss.hh
      (Real.sqrt_pos.mpr hAss.hε)
      (fun m _ i t _ ↦ by simpa [genR_ai] using hAss.r_lower m i (θ_tilde t))
      (fun m _ i ↦ by simpa [genAvg_true] using hAss.traj_sq_lower θ_tilde m i)
      (fun m _ t ht ↦ by simpa [genODEVec_ai] using hODE.step_ode m t ht) hS n le_rfl j

end Papers.arxiv_2309_00079
