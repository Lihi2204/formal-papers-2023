module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mikhail Karapetyants and Szilárd Csaba László, "A Nesterov type algorithm with double Tikhonov
regularization: fast convergence of the function values and strong convergence to the minimal norm
solution", arXiv:2308.05056 (v1, 2023-08-09), https://arxiv.org/abs/2308.05056. Original paper
copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity

/-!
# Double Tikhonov Regularized Inertial Algorithm: Parameters, Recurrences, and Lyapunov Algebra

Core definitions, parameter conditions, algorithm recurrences, discrete Lyapunov auxiliary
sequences, exact algebraic identities, and asymptotic parameter lemmas for the Nesterov-type
algorithm with double Tikhonov regularization (`mksl-final.tex`).

## Main declarations

- **Parameter conditions `(S)`, `(Q)`, `(B)`, `(C)` (`Papers.arxiv_2308_05056`)**:
  `SatisfiesStepCondition`, `satisfiesStepCondition_def`, `satisfiesStepCondition_iff`,
  `exists_step_and_pos_indices`, `exists_pos_one_sub_mul_of_step`,
  `SatisfiesQCondition`, `satisfiesQCondition_def`, `satisfiesQCondition_iff`,
  `q_pos_of_Q`, `two_mul_le_q_of_Q`, `two_mul_lt_q_of_Q`, `lt_q_of_Q`,
  `half_le_one_sub_div_q_of_Q`,
  `inertialParam`, `inertialParam_def`, `inertialParam_zero`, `inertialParam_eq_of_ne_zero`,
  `inertialParam_nonneg`, `inertialParam_lt_one`,
  `tikhonovParamC`, `tikhonovParamC_def`, `tikhonovParamC_zero`, `tikhonovParamC_one`,
  `tikhonovParamC_eq_of_ne_zero`.
- **Algorithm recurrences `(tdiscgen)` / `(tdiscgen1)` (`Papers.arxiv_2308_05056`)**:
  `doubleTikhonovStep`, `doubleTikhonovStep_def`,
  `doubleTikhonovPair`, `doubleTikhonovPair_zero`, `doubleTikhonovPair_succ`,
  `doubleTikhonovX`, `doubleTikhonovX_def`, `doubleTikhonovX_zero`, `doubleTikhonovX_one`,
  `doubleTikhonovPair_fst`, `doubleTikhonovPair_snd`, `doubleTikhonovX_succ_succ`,
  `doubleTikhonovY`, `doubleTikhonovY_def`, `doubleTikhonovY_zero`, `doubleTikhonovY_succ`,
  `doubleTikhonovY_eq_of_ge_one`, `doubleTikhonovX_succ_eq_of_ge_one`,
  `doubleTikhonovX_succ_eq_tikhonovGrad`.
- **Lyapunov sequences and algebraic identities (`Papers.arxiv_2308_05056`)**:
  `lyapunovP`, `lyapunovP_def`, `lyapunovP_add_q`, `lyapunovP_nonneg`, `lyapunovP_sub_ge`,
  `lyapunovPi`, `lyapunovPi_def`, `lyapunovPi_pos`, `lyapunovPi_mul_factor`,
  `lyapunovPi_sub_prev`, `lyapunovPi_strictMonoOn`, `lyapunovPi_le_two_pow`,
  `lyapunovEta`, `lyapunovEta_def`, `lyapunovEta_eq_linComb`, `lyapunovEta_succ`,
  `doubleTikhonov_lyapunovEta_succ`, `sub_inner_grad_lyapunovEta_eq`, `inner_grad_lyapunovEta_le`.
- **Asymptotic parameter lemmas (`Papers.arxiv_2308_05056`)**:
  `monotoneOn_q_of_sq_mul_eps`, `tendsto_q_atTop_of_sq_mul_eps`, `tendsto_q_mul_sqrt_eps_atTop`,
  `q_succ_sub_le_of_Q`, `tendsto_q_succ_div_one`, `tendsto_q_div_prev_one`,
  `tendsto_inertialParam_one`, `tendsto_eps_ratio_one`, `tendsto_tikhonovParamC_div_sqrt_eps`.

## Source correspondence

From `mksl-final.tex` (arXiv:2308.05056):
- Section 1 (`lines 146–175`): Algorithm `\eqref{tdiscgen}`, `(Q)`, `(B)`, `(C)`.
- Section 2 (`lines 278–286`): Equivalent Tikhonov-gradient form `\eqref{tdiscgen1}`.
- Section 3 (`lines 298–310`, `348–440`, `493–502`): Conditions `(S)` and `(Q)`,
  auxiliary sequences $p_k$, $\eta_k$, $\pi_k$, identities `\eqref{cckek}` and `\eqref{righttelso}`,
  and asymptotic behavior of $q_k$, $b_{k-1}$, and $c_k / \sqrt{\varepsilon_k}$.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2308_05056

/-! ### Parameter Conditions `(S)`, `(Q)`, `(B)`, `(C)` -/

section ParameterConditions

/-- Stepsize condition `(S)`: $s > 0$ and $0 < L + \varepsilon_k$, $s \le 1 / (L + \varepsilon_k)$
for all $k \ge k_0$. -/
def SatisfiesStepCondition (L s : ℝ) (ε : ℕ → ℝ) (k₀ : ℕ) : Prop :=
  0 < s ∧ ∀ k ≥ k₀, 0 < L + ε k ∧ s ≤ 1 / (L + ε k)

theorem satisfiesStepCondition_def (L s : ℝ) (ε : ℕ → ℝ) (k₀ : ℕ) :
    SatisfiesStepCondition L s ε k₀ = (0 < s ∧ ∀ k ≥ k₀, 0 < L + ε k ∧ s ≤ 1 / (L + ε k)) := rfl

@[simp, grind =]
theorem satisfiesStepCondition_iff {L s : ℝ} {ε : ℕ → ℝ} {k₀ : ℕ} :
    SatisfiesStepCondition L s ε k₀ ↔ 0 < s ∧ ∀ k ≥ k₀, 0 < L + ε k ∧ s ≤ 1 / (L + ε k) :=
  Iff.rfl

/-- Existence of an index $k_0 \ge 1$ satisfying condition `(S)` and $1 - s \varepsilon_k > 0$
for all $k \ge k_0$, whenever $L \ge 0$, $s > 0$, $L s < 1$, and $(\varepsilon_k)$ is positive,
nonincreasing on $[1, \infty)$, and tends to $0$. -/
theorem exists_step_and_pos_indices {L s : ℝ} {ε : ℕ → ℝ} (hL : 0 ≤ L) (hs : 0 < s)
    (hLs : L * s < 1) (hε_anti : AntitoneOn ε (Set.Ici 1)) (hε_pos : ∀ k ≥ 1, 0 < ε k)
    (hε_tend : Tendsto ε atTop (𝓝 0)) :
    ∃ k₀ ≥ 1, SatisfiesStepCondition L s ε k₀ ∧ ∀ k ≥ k₀, 0 < 1 - s * ε k := by
  have hδ : 0 < (1 - L * s) / s := div_pos (sub_pos.mpr hLs) hs
  have hev : ∀ᶠ k in atTop, ε k < (1 - L * s) / s :=
    hε_tend.eventually (gt_mem_nhds hδ)
  rcases eventually_atTop.mp hev with ⟨N, hN⟩
  refine ⟨max N 1, le_max_right N 1, ⟨hs, ?_⟩, ?_⟩
  · intro k hk
    have hk1 : 1 ≤ k := le_trans (le_max_right N 1) hk
    have hk₀1 : 1 ≤ max N 1 := le_max_right N 1
    have hεk_pos : 0 < ε k := hε_pos k hk1
    have hLε_pos : 0 < L + ε k := add_pos_of_nonneg_of_pos hL hεk_pos
    have hεk_le : ε k ≤ ε (max N 1) := hε_anti hk₀1 hk1 hk
    have hεk_lt : ε k < (1 - L * s) / s :=
      lt_of_le_of_lt hεk_le (hN (max N 1) (le_max_left N 1))
    have hsε : s * ε k < 1 - L * s := by
      have := mul_lt_mul_of_pos_left hεk_lt hs
      rwa [mul_div_cancel₀ _ hs.ne'] at this
    refine ⟨hLε_pos, (le_div_iff₀ hLε_pos).mpr ?_⟩
    nlinarith
  · intro k hk
    have hk1 : 1 ≤ k := le_trans (le_max_right N 1) hk
    have hk₀1 : 1 ≤ max N 1 := le_max_right N 1
    have hεk_le : ε k ≤ ε (max N 1) := hε_anti hk₀1 hk1 hk
    have hεk_lt : ε k < (1 - L * s) / s :=
      lt_of_le_of_lt hεk_le (hN (max N 1) (le_max_left N 1))
    have hsε : s * ε k < 1 - L * s := by
      have := mul_lt_mul_of_pos_left hεk_lt hs
      rwa [mul_div_cancel₀ _ hs.ne'] at this
    have hLs_nonneg : 0 ≤ L * s := mul_nonneg hL hs.le
    linarith

/-- Given `(S)` at $k_0$ and $\varepsilon_k \to 0$, there exists $k_1 \ge k_0$ such that
$1 - s \varepsilon_k > 0$ for all $k \ge k_1$. -/
theorem exists_pos_one_sub_mul_of_step {L s : ℝ} {ε : ℕ → ℝ} {k₀ : ℕ}
    (hS : SatisfiesStepCondition L s ε k₀) (hε_tend : Tendsto ε atTop (𝓝 0)) :
    ∃ k₁ ≥ k₀, ∀ k ≥ k₁, 0 < 1 - s * ε k := by
  have hs : 0 < s := hS.1
  have hev : ∀ᶠ k in atTop, ε k < 1 / s := hε_tend.eventually (gt_mem_nhds (one_div_pos.mpr hs))
  rcases eventually_atTop.mp hev with ⟨N, hN⟩
  refine ⟨max N k₀, le_max_right N k₀, fun k hk ↦ ?_⟩
  have hkN : N ≤ k := le_trans (le_max_left N k₀) hk
  have hsε : s * ε k < 1 := by
    have := mul_lt_mul_of_pos_left (hN k hkN) hs
    rwa [mul_one_div_cancel hs.ne'] at this
  linarith

/-- Growth and lower-bound condition `(Q)` on $(q_k)$ starting at $k_2$:
$(1 - s \varepsilon_{k+1})^2 q_{k+1}^2 - (1 - s \varepsilon_k)^2 q_k^2 - 2 s q_{k+1}
+ s (1 - s \varepsilon_k)^2 q_k \le 0$ and $2s / (1 - s \varepsilon_k)^2 \le q_k$
for all $k \ge k_2$. -/
def SatisfiesQCondition (s : ℝ) (ε q : ℕ → ℝ) (k₂ : ℕ) : Prop :=
  ∀ k ≥ k₂,
    (1 - s * ε (k + 1)) ^ 2 * q (k + 1) ^ 2 - (1 - s * ε k) ^ 2 * q k ^ 2 -
      2 * s * q (k + 1) + s * (1 - s * ε k) ^ 2 * q k ≤ 0 ∧
    2 * s / (1 - s * ε k) ^ 2 ≤ q k

theorem satisfiesQCondition_def (s : ℝ) (ε q : ℕ → ℝ) (k₂ : ℕ) :
    SatisfiesQCondition s ε q k₂ =
      (∀ k ≥ k₂,
        (1 - s * ε (k + 1)) ^ 2 * q (k + 1) ^ 2 - (1 - s * ε k) ^ 2 * q k ^ 2 -
          2 * s * q (k + 1) + s * (1 - s * ε k) ^ 2 * q k ≤ 0 ∧
        2 * s / (1 - s * ε k) ^ 2 ≤ q k) := rfl

@[simp, grind =]
theorem satisfiesQCondition_iff {s : ℝ} {ε q : ℕ → ℝ} {k₂ : ℕ} :
    SatisfiesQCondition s ε q k₂ ↔
      ∀ k ≥ k₂,
        (1 - s * ε (k + 1)) ^ 2 * q (k + 1) ^ 2 - (1 - s * ε k) ^ 2 * q k ^ 2 -
          2 * s * q (k + 1) + s * (1 - s * ε k) ^ 2 * q k ≤ 0 ∧
        2 * s / (1 - s * ε k) ^ 2 ≤ q k :=
  Iff.rfl

/-- From `(Q)` at $k \ge k_2$ with $s > 0$ and $1 - s \varepsilon_k > 0$, we have $q_k > 0$. -/
theorem q_pos_of_Q {s : ℝ} {ε q : ℕ → ℝ} {k₂ k : ℕ} (hs : 0 < s)
    (hQ : SatisfiesQCondition s ε q k₂) (hk : k₂ ≤ k) (h1 : 0 < 1 - s * ε k) :
    0 < q k := by
  have hq : 2 * s / (1 - s * ε k) ^ 2 ≤ q k := (hQ k hk).2
  have hden : 0 < (1 - s * ε k) ^ 2 := sq_pos_of_pos h1
  exact lt_of_lt_of_le (div_pos (by linarith) hden) hq

/-- From `(Q)` at $k \ge k_2$ with $s > 0$, $1 - s \varepsilon_k > 0$, and $\varepsilon_k > 0$,
we have $2s < q_k$. -/
theorem two_mul_lt_q_of_Q {s : ℝ} {ε q : ℕ → ℝ} {k₂ k : ℕ} (hs : 0 < s)
    (hQ : SatisfiesQCondition s ε q k₂) (hk : k₂ ≤ k) (h1 : 0 < 1 - s * ε k)
    (hε : 0 < ε k) : 2 * s < q k := by
  have hlt1 : 1 - s * ε k < 1 := by nlinarith
  have hsq_lt : (1 - s * ε k) ^ 2 < 1 := by nlinarith
  have hsq_pos : 0 < (1 - s * ε k) ^ 2 := sq_pos_of_pos h1
  have hdiv : 2 * s < 2 * s / (1 - s * ε k) ^ 2 := by
    rw [lt_div_iff₀ hsq_pos]
    nlinarith
  exact lt_of_lt_of_le hdiv (hQ k hk).2

/-- From `(Q)` at $k \ge k_2$ with $s > 0$, $1 - s \varepsilon_k > 0$, and $\varepsilon_k > 0$,
we have $2s \le q_k$. -/
theorem two_mul_le_q_of_Q {s : ℝ} {ε q : ℕ → ℝ} {k₂ k : ℕ} (hs : 0 < s)
    (hQ : SatisfiesQCondition s ε q k₂) (hk : k₂ ≤ k) (h1 : 0 < 1 - s * ε k)
    (hε : 0 < ε k) : 2 * s ≤ q k :=
  (two_mul_lt_q_of_Q hs hQ hk h1 hε).le

/-- From `(Q)` at $k \ge k_2$ with $s > 0$ and $1 - s \varepsilon_k > 0$ and $\varepsilon_k > 0$,
we have $s < q_k$. -/
theorem lt_q_of_Q {s : ℝ} {ε q : ℕ → ℝ} {k₂ k : ℕ} (hs : 0 < s)
    (hQ : SatisfiesQCondition s ε q k₂) (hk : k₂ ≤ k) (h1 : 0 < 1 - s * ε k)
    (hε : 0 < ε k) : s < q k := by
  linarith [two_mul_lt_q_of_Q hs hQ hk h1 hε]

/-- From `(Q)` at $k \ge k_2$ with $s > 0$, $1 - s \varepsilon_k > 0$, and $\varepsilon_k > 0$,
we have $1 / 2 \le 1 - s / q_k$. -/
theorem half_le_one_sub_div_q_of_Q {s : ℝ} {ε q : ℕ → ℝ} {k₂ k : ℕ} (hs : 0 < s)
    (hQ : SatisfiesQCondition s ε q k₂) (hk : k₂ ≤ k) (h1 : 0 < 1 - s * ε k)
    (hε : 0 < ε k) : 1 / 2 ≤ 1 - s / q k := by
  have h2s : 2 * s ≤ q k := two_mul_le_q_of_Q hs hQ hk h1 hε
  have hq : 0 < q k := lt_of_lt_of_le (by linarith) h2s
  have hdiv : s / q k ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hq zero_lt_two]
    linarith
  linarith

/-- Inertial parameter $b_n$ (condition `(B)`), where $b_{k-1} = \mathrm{inertialParam}\ s\
\varepsilon\ q\ (k - 1)$ for $k \ge 1$. -/
noncomputable def inertialParam (s : ℝ) (ε q : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n = 0 ∨ (1 - s * ε n) * (1 - s * ε (n + 1)) * q n * q (n + 1) = 0 then 0
  else ((q n - s) * ((1 - s * ε n) ^ 2 * q n - 2 * s)) /
    ((1 - s * ε n) * (1 - s * ε (n + 1)) * q n * q (n + 1))

theorem inertialParam_def (s : ℝ) (ε q : ℕ → ℝ) (n : ℕ) :
    inertialParam s ε q n =
      if n = 0 ∨ (1 - s * ε n) * (1 - s * ε (n + 1)) * q n * q (n + 1) = 0 then 0
      else ((q n - s) * ((1 - s * ε n) ^ 2 * q n - 2 * s)) /
        ((1 - s * ε n) * (1 - s * ε (n + 1)) * q n * q (n + 1)) := rfl

@[simp]
theorem inertialParam_zero (s : ℝ) (ε q : ℕ → ℝ) : inertialParam s ε q 0 = 0 := by
  simp [inertialParam_def]

/-- Explicit quotient formula for `inertialParam` when $n \ge 1$ and the denominator is nonzero. -/
theorem inertialParam_eq_of_ne_zero {s : ℝ} {ε q : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hden : (1 - s * ε n) * (1 - s * ε (n + 1)) * q n * q (n + 1) ≠ 0) :
    inertialParam s ε q n =
      ((q n - s) * ((1 - s * ε n) ^ 2 * q n - 2 * s)) /
        ((1 - s * ε n) * (1 - s * ε (n + 1)) * q n * q (n + 1)) := by
  have hn0 : n ≠ 0 := by omega
  rw [inertialParam_def]
  split_ifs with h
  · exact (not_or.mpr ⟨hn0, hden⟩ h).elim
  · rfl

/-- Nonnegativity of `inertialParam` under condition `(Q)` and positive denominators. -/
theorem inertialParam_nonneg {s : ℝ} {ε q : ℕ → ℝ} {k₂ n : ℕ} (hs : 0 < s)
    (hQ : SatisfiesQCondition s ε q k₂) (hn : k₂ ≤ n) (h1n : 0 < 1 - s * ε n)
    (h1n1 : 0 < 1 - s * ε (n + 1)) (hεn : 0 < ε n) (hqn1 : 0 < q (n + 1)) :
    0 ≤ inertialParam s ε q n := by
  by_cases h0 : n = 0 ∨ (1 - s * ε n) * (1 - s * ε (n + 1)) * q n * q (n + 1) = 0
  · rw [inertialParam_def]
    simp only [h0, ↓reduceIte, le_refl]
  · rw [inertialParam_def]
    simp only [h0, ↓reduceIte]
    have hqn : 2 * s ≤ q n := two_mul_le_q_of_Q hs hQ hn h1n hεn
    have hq_pos : 0 < q n := lt_of_lt_of_le (by linarith) hqn
    have hQ2 : 2 * s / (1 - s * ε n) ^ 2 ≤ q n := (hQ n hn).2
    have hnum1 : 0 ≤ q n - s := by linarith
    have hnum2 : 0 ≤ (1 - s * ε n) ^ 2 * q n - 2 * s := by
      have := (div_le_iff₀ (sq_pos_of_pos h1n)).mp hQ2
      linarith
    have hden : 0 < (1 - s * ε n) * (1 - s * ε (n + 1)) * q n * q (n + 1) := by positivity
    exact div_nonneg (mul_nonneg hnum1 hnum2) hden.le

/-- Strict upper bound `inertialParam s ε q n < 1` when $n \ge 1$, $s > 0$, $(Q)$ holds at $n$,
$(\varepsilon)$ is nonincreasing at $n$, and $(q)$ is nondecreasing at $n$. -/
theorem inertialParam_lt_one {s : ℝ} {ε q : ℕ → ℝ} {k₂ n : ℕ} (hs : 0 < s)
    (hn1 : 1 ≤ n) (hQ : SatisfiesQCondition s ε q k₂) (hn : k₂ ≤ n) (h1n : 0 < 1 - s * ε n)
    (h1n1 : 0 < 1 - s * ε (n + 1)) (hεn : 0 < ε n) (hε_anti : ε (n + 1) ≤ ε n)
    (hq_mono : q n ≤ q (n + 1)) :
    inertialParam s ε q n < 1 := by
  have hqn : 2 * s ≤ q n := two_mul_le_q_of_Q hs hQ hn h1n hεn
  have hqn_pos : 0 < q n := lt_of_lt_of_le (by linarith) hqn
  have hqn1_pos : 0 < q (n + 1) := lt_of_lt_of_le hqn_pos hq_mono
  have hden_pos : 0 < (1 - s * ε n) * (1 - s * ε (n + 1)) * q n * q (n + 1) := by positivity
  rw [inertialParam_eq_of_ne_zero hn1 hden_pos.ne', div_lt_one hden_pos]
  have h1_le : 1 - s * ε n ≤ 1 - s * ε (n + 1) := by nlinarith
  have hfac1 : q n - s < q n := by linarith
  have hfac2 : (1 - s * ε n) ^ 2 * q n - 2 * s < (1 - s * ε n) ^ 2 * q n := by linarith
  have hQ2 : 2 * s / (1 - s * ε n) ^ 2 ≤ q n := (hQ n hn).2
  have hnum2_nonneg : 0 ≤ (1 - s * ε n) ^ 2 * q n - 2 * s := by
    have := (div_le_iff₀ (sq_pos_of_pos h1n)).mp hQ2
    linarith
  have hprod_lt :
      (q n - s) * ((1 - s * ε n) ^ 2 * q n - 2 * s) < q n * ((1 - s * ε n) ^ 2 * q n) :=
    calc
      (q n - s) * ((1 - s * ε n) ^ 2 * q n - 2 * s)
          ≤ q n * ((1 - s * ε n) ^ 2 * q n - 2 * s) :=
        mul_le_mul_of_nonneg_right hfac1.le hnum2_nonneg
      _ < q n * ((1 - s * ε n) ^ 2 * q n) := mul_lt_mul_of_pos_left hfac2 hqn_pos
  have hden_ge :
      q n * ((1 - s * ε n) ^ 2 * q n) ≤
        (1 - s * ε n) * (1 - s * ε (n + 1)) * q n * q (n + 1) := by
    have hA : (1 - s * ε n) * q n ≤ (1 - s * ε (n + 1)) * q (n + 1) :=
      mul_le_mul h1_le hq_mono hqn_pos.le h1n1.le
    have hB : 0 ≤ (1 - s * ε n) * q n := mul_nonneg h1n.le hqn_pos.le
    calc
      q n * ((1 - s * ε n) ^ 2 * q n)
          = ((1 - s * ε n) * q n) * ((1 - s * ε n) * q n) := by ring
      _ ≤ ((1 - s * ε n) * q n) * ((1 - s * ε (n + 1)) * q (n + 1)) :=
          mul_le_mul_of_nonneg_left hA hB
      _ = (1 - s * ε n) * (1 - s * ε (n + 1)) * q n * q (n + 1) := by ring
  exact lt_of_lt_of_le hprod_lt hden_ge

/-- Tikhonov regularization parameter $c_k$ (condition `(C)`). -/
noncomputable def tikhonovParamC (s : ℝ) (ε q : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k ≤ 1 ∨ (1 - s * ε (k - 1)) * (1 - s * ε k) * q (k - 1) * q k = 0 then 0
  else (2 * s) / ((1 - s * ε (k - 1)) * (1 - s * ε k) ^ 2 * q k) *
    (s / q (k - 1) - s ^ 2 * ε k / q (k - 1) - s * (ε (k - 1) - ε k))

theorem tikhonovParamC_def (s : ℝ) (ε q : ℕ → ℝ) (k : ℕ) :
    tikhonovParamC s ε q k =
      if k ≤ 1 ∨ (1 - s * ε (k - 1)) * (1 - s * ε k) * q (k - 1) * q k = 0 then 0
      else (2 * s) / ((1 - s * ε (k - 1)) * (1 - s * ε k) ^ 2 * q k) *
        (s / q (k - 1) - s ^ 2 * ε k / q (k - 1) - s * (ε (k - 1) - ε k)) := rfl

@[simp]
theorem tikhonovParamC_zero (s : ℝ) (ε q : ℕ → ℝ) : tikhonovParamC s ε q 0 = 0 := by
  simp [tikhonovParamC_def]

@[simp]
theorem tikhonovParamC_one (s : ℝ) (ε q : ℕ → ℝ) : tikhonovParamC s ε q 1 = 0 := by
  simp [tikhonovParamC_def]

/-- Explicit formula for `tikhonovParamC` when $k \ge 2$ and the non-degeneracy product is
nonzero. -/
theorem tikhonovParamC_eq_of_ne_zero {s : ℝ} {ε q : ℕ → ℝ} {k : ℕ} (hk : 2 ≤ k)
    (hden : (1 - s * ε (k - 1)) * (1 - s * ε k) * q (k - 1) * q k ≠ 0) :
    tikhonovParamC s ε q k =
      (2 * s) / ((1 - s * ε (k - 1)) * (1 - s * ε k) ^ 2 * q k) *
        (s / q (k - 1) - s ^ 2 * ε k / q (k - 1) - s * (ε (k - 1) - ε k)) := by
  have hk_not_le : ¬ k ≤ 1 := by omega
  rw [tikhonovParamC_def]
  split_ifs with h
  · exact (not_or.mpr ⟨hk_not_le, hden⟩ h).elim
  · rfl

end ParameterConditions

/-! ### Double Tikhonov Algorithm Recurrence `(tdiscgen)` / `(tdiscgen1)` -/

section Algorithm

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- Single transition step advancing `(x k, x (k + 1))` to `(x (k + 1), x (k + 2))` using
`y (k + 1) = x (k + 1) + b k • (x (k + 1) - x k) - c (k + 1) • x (k + 1)`. -/
def doubleTikhonovStep (g : H → H) (s : ℝ) (b c ε : ℕ → ℝ) (k : ℕ) (p : H × H) : H × H :=
  let y := p.2 + b k • (p.2 - p.1) - c (k + 1) • p.2
  (p.2, y - s • g y - (s * ε (k + 1)) • y)

theorem doubleTikhonovStep_def (g : H → H) (s : ℝ) (b c ε : ℕ → ℝ) (k : ℕ) (p : H × H) :
    doubleTikhonovStep g s b c ε k p =
      let y := p.2 + b k • (p.2 - p.1) - c (k + 1) • p.2
      (p.2, y - s • g y - (s * ε (k + 1)) • y) := rfl

/-- Pair recursion producing `(x k, x (k + 1))` from initial points `x₀, x₁ : H`. -/
def doubleTikhonovPair (g : H → H) (s : ℝ) (b c ε : ℕ → ℝ) (x₀ x₁ : H) : ℕ → H × H
  | 0 => (x₀, x₁)
  | n + 1 => doubleTikhonovStep g s b c ε n (doubleTikhonovPair g s b c ε x₀ x₁ n)

@[simp]
theorem doubleTikhonovPair_zero (g : H → H) (s : ℝ) (b c ε : ℕ → ℝ) (x₀ x₁ : H) :
    doubleTikhonovPair g s b c ε x₀ x₁ 0 = (x₀, x₁) := rfl

/-- Step recurrence for `doubleTikhonovPair` at index `n + 1`. -/
theorem doubleTikhonovPair_succ (g : H → H) (s : ℝ) (b c ε : ℕ → ℝ) (x₀ x₁ : H) (n : ℕ) :
    doubleTikhonovPair g s b c ε x₀ x₁ (n + 1) =
      doubleTikhonovStep g s b c ε n (doubleTikhonovPair g s b c ε x₀ x₁ n) := rfl

/-- Primary iterate sequence `(x_k)` generated by algorithm `(tdiscgen)`. -/
def doubleTikhonovX (g : H → H) (s : ℝ) (b c ε : ℕ → ℝ) (x₀ x₁ : H) (k : ℕ) : H :=
  (doubleTikhonovPair g s b c ε x₀ x₁ k).1

theorem doubleTikhonovX_def (g : H → H) (s : ℝ) (b c ε : ℕ → ℝ) (x₀ x₁ : H) (k : ℕ) :
    doubleTikhonovX g s b c ε x₀ x₁ k = (doubleTikhonovPair g s b c ε x₀ x₁ k).1 := rfl

/-- Extrapolated iterate sequence `(y_k)` generated by algorithm `(tdiscgen)`. -/
def doubleTikhonovY (g : H → H) (s : ℝ) (b c ε : ℕ → ℝ) (x₀ x₁ : H) (k : ℕ) : H :=
  match k with
  | 0 => x₀
  | n + 1 =>
    let p := doubleTikhonovPair g s b c ε x₀ x₁ n
    p.2 + b n • (p.2 - p.1) - c (n + 1) • p.2

theorem doubleTikhonovY_def (g : H → H) (s : ℝ) (b c ε : ℕ → ℝ) (x₀ x₁ : H) (k : ℕ) :
    doubleTikhonovY g s b c ε x₀ x₁ k =
      match k with
      | 0 => x₀
      | n + 1 =>
        let p := doubleTikhonovPair g s b c ε x₀ x₁ n
        p.2 + b n • (p.2 - p.1) - c (n + 1) • p.2 := rfl

@[simp]
theorem doubleTikhonovX_zero (g : H → H) (s : ℝ) (b c ε : ℕ → ℝ) (x₀ x₁ : H) :
    doubleTikhonovX g s b c ε x₀ x₁ 0 = x₀ := rfl

@[simp]
theorem doubleTikhonovX_one (g : H → H) (s : ℝ) (b c ε : ℕ → ℝ) (x₀ x₁ : H) :
    doubleTikhonovX g s b c ε x₀ x₁ 1 = x₁ := rfl

@[simp]
theorem doubleTikhonovY_zero (g : H → H) (s : ℝ) (b c ε : ℕ → ℝ) (x₀ x₁ : H) :
    doubleTikhonovY g s b c ε x₀ x₁ 0 = x₀ := rfl

/-- The first component of `doubleTikhonovPair` at index `n` is `doubleTikhonovX` at `n`. -/
theorem doubleTikhonovPair_fst (g : H → H) (s : ℝ) (b c ε : ℕ → ℝ) (x₀ x₁ : H) (n : ℕ) :
    (doubleTikhonovPair g s b c ε x₀ x₁ n).1 = doubleTikhonovX g s b c ε x₀ x₁ n := rfl

/-- The second component of `doubleTikhonovPair` at index `n` is `doubleTikhonovX` at `n + 1`. -/
theorem doubleTikhonovPair_snd (g : H → H) (s : ℝ) (b c ε : ℕ → ℝ) (x₀ x₁ : H) (n : ℕ) :
    (doubleTikhonovPair g s b c ε x₀ x₁ n).2 = doubleTikhonovX g s b c ε x₀ x₁ (n + 1) := by
  rw [doubleTikhonovX_def, doubleTikhonovPair_succ, doubleTikhonovStep_def]

/-- Recurrence for `y (n + 1)` in terms of `x (n + 1)` and `x n`. -/
theorem doubleTikhonovY_succ (g : H → H) (s : ℝ) (b c ε : ℕ → ℝ) (x₀ x₁ : H) (n : ℕ) :
    doubleTikhonovY g s b c ε x₀ x₁ (n + 1) =
      doubleTikhonovX g s b c ε x₀ x₁ (n + 1) +
        b n • (doubleTikhonovX g s b c ε x₀ x₁ (n + 1) - doubleTikhonovX g s b c ε x₀ x₁ n) -
        c (n + 1) • doubleTikhonovX g s b c ε x₀ x₁ (n + 1) := by
  rw [doubleTikhonovY_def]
  dsimp only
  rw [doubleTikhonovPair_fst, doubleTikhonovPair_snd]

/-- Recurrence for `x (n + 2)` in terms of `y (n + 1)`. -/
theorem doubleTikhonovX_succ_succ (g : H → H) (s : ℝ) (b c ε : ℕ → ℝ) (x₀ x₁ : H) (n : ℕ) :
    doubleTikhonovX g s b c ε x₀ x₁ (n + 2) =
      doubleTikhonovY g s b c ε x₀ x₁ (n + 1) -
        s • g (doubleTikhonovY g s b c ε x₀ x₁ (n + 1)) -
        (s * ε (n + 1)) • doubleTikhonovY g s b c ε x₀ x₁ (n + 1) := by
  rw [← doubleTikhonovPair_snd, doubleTikhonovPair_succ, doubleTikhonovStep_def]
  dsimp only
  rw [doubleTikhonovPair_fst, doubleTikhonovPair_snd, ← doubleTikhonovY_succ]

/-- First equation of `(tdiscgen)` for all `k ≥ 1`:
$y_k = x_k + b_{k-1} (x_k - x_{k-1}) - c_k x_k$. -/
theorem doubleTikhonovY_eq_of_ge_one (g : H → H) (s : ℝ) (b c ε : ℕ → ℝ) (x₀ x₁ : H) {k : ℕ}
    (hk : 1 ≤ k) :
    doubleTikhonovY g s b c ε x₀ x₁ k =
      doubleTikhonovX g s b c ε x₀ x₁ k +
        b (k - 1) • (doubleTikhonovX g s b c ε x₀ x₁ k -
          doubleTikhonovX g s b c ε x₀ x₁ (k - 1)) -
        c k • doubleTikhonovX g s b c ε x₀ x₁ k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  exact doubleTikhonovY_succ g s b c ε x₀ x₁ n

/-- Second equation of `(tdiscgen)` for all `k ≥ 1`:
$x_{k+1} = y_k - s g(y_k) - s \varepsilon_k y_k$. -/
theorem doubleTikhonovX_succ_eq_of_ge_one (g : H → H) (s : ℝ) (b c ε : ℕ → ℝ) (x₀ x₁ : H)
    {k : ℕ} (hk : 1 ≤ k) :
    doubleTikhonovX g s b c ε x₀ x₁ (k + 1) =
      doubleTikhonovY g s b c ε x₀ x₁ k -
        s • g (doubleTikhonovY g s b c ε x₀ x₁ k) -
        (s * ε k) • doubleTikhonovY g s b c ε x₀ x₁ k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  exact doubleTikhonovX_succ_succ g s b c ε x₀ x₁ n

/-- Equivalent Tikhonov-gradient update `(tdiscgen1)` for all `k ≥ 1`:
$x_{k+1} = y_k - s (g(y_k) + \varepsilon_k y_k)$. -/
theorem doubleTikhonovX_succ_eq_tikhonovGrad (g : H → H) (s : ℝ) (b c ε : ℕ → ℝ) (x₀ x₁ : H)
    {k : ℕ} (hk : 1 ≤ k) :
    doubleTikhonovX g s b c ε x₀ x₁ (k + 1) =
      doubleTikhonovY g s b c ε x₀ x₁ k -
        s • (g (doubleTikhonovY g s b c ε x₀ x₁ k) +
          ε k • doubleTikhonovY g s b c ε x₀ x₁ k) := by
  rw [doubleTikhonovX_succ_eq_of_ge_one g s b c ε x₀ x₁ hk, smul_add, smul_smul, sub_sub]

end Algorithm

/-! ### Lyapunov Auxiliary Sequences `p_k`, `π_k`, `η_k` and Algebraic Identities -/

section LyapunovScalars

/-- Lyapunov weight sequence $p_k := (1 - s \varepsilon_k)^2 q_k^2 / (2 s) - q_k$. -/
noncomputable def lyapunovP (s : ℝ) (ε q : ℕ → ℝ) (k : ℕ) : ℝ :=
  (1 - s * ε k) ^ 2 * q k ^ 2 / (2 * s) - q k

theorem lyapunovP_def (s : ℝ) (ε q : ℕ → ℝ) (k : ℕ) :
    lyapunovP s ε q k = (1 - s * ε k) ^ 2 * q k ^ 2 / (2 * s) - q k := rfl

/-- Sum $p_k + q_k = (1 - s \varepsilon_k)^2 q_k^2 / (2 s)$. -/
theorem lyapunovP_add_q (s : ℝ) (ε q : ℕ → ℝ) (k : ℕ) :
    lyapunovP s ε q k + q k = (1 - s * ε k) ^ 2 * q k ^ 2 / (2 * s) := by
  rw [lyapunovP_def]; ring

/-- Nonnegativity $0 \le p_k$ under `(Q)` when $s > 0$ and $1 - s \varepsilon_k > 0$. -/
theorem lyapunovP_nonneg {s : ℝ} {ε q : ℕ → ℝ} {k₂ k : ℕ} (hs : 0 < s)
    (hQ : SatisfiesQCondition s ε q k₂) (hk : k₂ ≤ k) (h1 : 0 < 1 - s * ε k) :
    0 ≤ lyapunovP s ε q k := by
  rw [lyapunovP_def]
  have hq : 0 < q k := q_pos_of_Q hs hQ hk h1
  have hQ2 : 2 * s ≤ (1 - s * ε k) ^ 2 * q k := by
    linarith [(div_le_iff₀ (sq_pos_of_pos h1)).mp (hQ k hk).2]
  have hfac : 0 ≤ q k * ((1 - s * ε k) ^ 2 * q k - 2 * s) :=
    mul_nonneg hq.le (sub_nonneg.mpr hQ2)
  have h2s : 0 < 2 * s := by linarith
  have heq :
      (1 - s * ε k) ^ 2 * q k ^ 2 / (2 * s) - q k =
        q k * ((1 - s * ε k) ^ 2 * q k - 2 * s) / (2 * s) := by
    field_simp
  rw [heq]
  exact div_nonneg hfac h2s.le

/-- Key Lyapunov weight difference inequality from `(Q)` at $k \ge k_2 + 1$:
$(p_{k-1} + q_{k-1}) (s / q_{k-1}) \le p_{k-1} + q_{k-1} - p_k$. -/
theorem lyapunovP_sub_ge {s : ℝ} {ε q : ℕ → ℝ} {k₂ k : ℕ} (hs : 0 < s)
    (hQ : SatisfiesQCondition s ε q k₂) (hk : k₂ + 1 ≤ k) :
    (lyapunovP s ε q (k - 1) + q (k - 1)) * (s / q (k - 1)) ≤
      lyapunovP s ε q (k - 1) + q (k - 1) - lyapunovP s ε q k := by
  have hm : k₂ ≤ k - 1 := by omega
  have hkm : (k - 1) + 1 = k := by omega
  have hQ1 :
      (1 - s * ε k) ^ 2 * q k ^ 2 - (1 - s * ε (k - 1)) ^ 2 * q (k - 1) ^ 2 -
        2 * s * q k + s * (1 - s * ε (k - 1)) ^ 2 * q (k - 1) ≤ 0 := by
    simpa [hkm] using (hQ (k - 1) hm).1
  rw [lyapunovP_add_q, lyapunovP_def, ← sub_nonneg]
  have h2s : 0 < 2 * s := by linarith
  have hrewrite :
      (1 - s * ε (k - 1)) ^ 2 * q (k - 1) ^ 2 / (2 * s) -
          ((1 - s * ε k) ^ 2 * q k ^ 2 / (2 * s) - q k) -
          (1 - s * ε (k - 1)) ^ 2 * q (k - 1) ^ 2 / (2 * s) * (s / q (k - 1)) =
        (-((1 - s * ε k) ^ 2 * q k ^ 2 - (1 - s * ε (k - 1)) ^ 2 * q (k - 1) ^ 2 -
            2 * s * q k + s * (1 - s * ε (k - 1)) ^ 2 * q (k - 1))) / (2 * s) := by
    field_simp [hs.ne']
    ring
  rw [hrewrite]
  exact div_nonneg (neg_nonneg.mpr hQ1) h2s.le

/-- Integrating factor $\pi_k := \left(\prod_{i = \bar{k}}^{k} (1 - s / q_{i-1})\right)^{-1}$. -/
noncomputable def lyapunovPi (s : ℝ) (q : ℕ → ℝ) (kbar k : ℕ) : ℝ :=
  (∏ i ∈ Finset.Icc kbar k, (1 - s / q (i - 1)))⁻¹

theorem lyapunovPi_def (s : ℝ) (q : ℕ → ℝ) (kbar k : ℕ) :
    lyapunovPi s q kbar k = (∏ i ∈ Finset.Icc kbar k, (1 - s / q (i - 1)))⁻¹ := rfl

private theorem factor_ge_half_of_two_mul_le {s r : ℝ} (hs : 0 < s) (hr : 2 * s ≤ r) :
    1 / 2 ≤ 1 - s / r := by
  have hr_pos : 0 < r := lt_of_lt_of_le (by linarith) hr
  have hdiv : s / r ≤ 1 / 2 := (div_le_div_iff₀ hr_pos zero_lt_two).mpr (by linarith)
  linarith

/-- Positivity of $\pi_k$ for all $k$ when $s > 0$ and $2 s \le q_{i-1}$ for $i \ge \bar{k}$. -/
theorem lyapunovPi_pos {s : ℝ} {q : ℕ → ℝ} {kbar : ℕ} (hs : 0 < s)
    (hq : ∀ i ≥ kbar, 2 * s ≤ q (i - 1)) (k : ℕ) :
    0 < lyapunovPi s q kbar k := by
  rw [lyapunovPi_def, inv_pos]
  refine Finset.prod_pos fun i hi ↦ ?_
  have hi_ge : kbar ≤ i := (Finset.mem_Icc.mp hi).1
  linarith [factor_ge_half_of_two_mul_le hs (hq i hi_ge)]

/-- Multiplicative step identity $\pi_{k+1} (1 - s / q_k) = \pi_k$ for $k \ge \bar{k}$. -/
theorem lyapunovPi_mul_factor {s : ℝ} {q : ℕ → ℝ} {kbar : ℕ} (hs : 0 < s)
    (hq : ∀ i ≥ kbar, 2 * s ≤ q (i - 1)) {k : ℕ} (hk : kbar ≤ k) :
    lyapunovPi s q kbar (k + 1) * (1 - s / q k) = lyapunovPi s q kbar k := by
  have hfac_pos : 0 < 1 - s / q k := by
    have hq_ge : 2 * s ≤ q k := by simpa using hq (k + 1) (by omega)
    linarith [factor_ge_half_of_two_mul_le hs hq_ge]
  have hIcc : Finset.Icc kbar (k + 1) = insert (k + 1) (Finset.Icc kbar k) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : k + 1 ∉ Finset.Icc kbar k := by
    simp only [Finset.mem_Icc]
    omega
  rw [lyapunovPi_def, lyapunovPi_def, hIcc, Finset.prod_insert hnot]
  have hk_sub : (k + 1) - 1 = k := by omega
  rw [hk_sub, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hfac_pos.ne', mul_one]

/-- Difference identity $\pi_k - \pi_{k-1} = (s / q_{k-1}) \pi_k$ for $k > \bar{k}$. -/
theorem lyapunovPi_sub_prev {s : ℝ} {q : ℕ → ℝ} {kbar : ℕ} (hs : 0 < s)
    (hq : ∀ i ≥ kbar, 2 * s ≤ q (i - 1)) {k : ℕ} (hk : kbar < k) :
    lyapunovPi s q kbar k - lyapunovPi s q kbar (k - 1) =
      (s / q (k - 1)) * lyapunovPi s q kbar k := by
  have hkm : kbar ≤ k - 1 := by omega
  have hmul := lyapunovPi_mul_factor hs hq hkm
  have hsucc : (k - 1) + 1 = k := by omega
  rw [hsucc] at hmul
  rw [← hmul]
  ring

/-- Strict monotonicity of $\pi_k$ on $[ \bar{k}, \infty )$. -/
theorem lyapunovPi_strictMonoOn {s : ℝ} {q : ℕ → ℝ} {kbar : ℕ} (hs : 0 < s)
    (hq : ∀ i ≥ kbar, 2 * s ≤ q (i - 1)) :
    StrictMonoOn (lyapunovPi s q kbar) (Set.Ici kbar) := by
  have hstep : ∀ m ≥ kbar, lyapunovPi s q kbar m < lyapunovPi s q kbar (m + 1) := by
    intro m hm
    have hdiff := lyapunovPi_sub_prev hs hq (by omega : kbar < m + 1)
    have hqm_ge : 2 * s ≤ q m := by simpa using hq (m + 1) (by omega)
    have hqm_pos : 0 < q m := lt_of_lt_of_le (by linarith) hqm_ge
    have hpi_pos : 0 < lyapunovPi s q kbar (m + 1) := lyapunovPi_pos hs hq (m + 1)
    have hpos : 0 < (s / q m) * lyapunovPi s q kbar (m + 1) :=
      mul_pos (div_pos hs hqm_pos) hpi_pos
    simpa using sub_pos.mp (hdiff.symm ▸ hpos)
  intro a ha b _hb hab
  have ha_ge : kbar ≤ a := ha
  refine Nat.le_induction (hstep a ha_ge) ?_ b hab
  intro m hm ihm
  exact lt_trans ihm (hstep m (le_trans ha_ge (Nat.le_of_succ_le hm)))

/-- Exponential upper bound $\pi_k \le 2^{k - \bar{k} + 1}$ for all $k \ge \bar{k}$. -/
theorem lyapunovPi_le_two_pow {s : ℝ} {q : ℕ → ℝ} {kbar : ℕ} (hs : 0 < s)
    (hq : ∀ i ≥ kbar, 2 * s ≤ q (i - 1)) {k : ℕ} (hk : kbar ≤ k) :
    lyapunovPi s q kbar k ≤ 2 ^ (k - kbar + 1) := by
  rw [lyapunovPi_def]
  have hprod_ge : (1 / 2 : ℝ) ^ (k - kbar + 1) ≤ ∏ i ∈ Finset.Icc kbar k, (1 - s / q (i - 1)) := by
    have hcard : (Finset.Icc kbar k).card = k - kbar + 1 := by
      rw [Nat.card_Icc]
      omega
    rw [← hcard]
    have hgen :
        ∀ S : Finset ℕ, (∀ i ∈ S, (1 / 2 : ℝ) ≤ 1 - s / q (i - 1)) →
          (1 / 2 : ℝ) ^ S.card ≤ ∏ i ∈ S, (1 - s / q (i - 1)) := by
      intro S
      classical
      refine Finset.induction_on S (by simp) fun a T ha ih hT ↦ ?_
      rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, pow_succ']
      have ha_ge : (1 / 2 : ℝ) ≤ 1 - s / q (a - 1) := hT a (Finset.mem_insert_self a T)
      have hT_ge : (1 / 2 : ℝ) ^ T.card ≤ ∏ i ∈ T, (1 - s / q (i - 1)) :=
        ih fun i hi ↦ hT i (Finset.mem_insert_of_mem hi)
      exact mul_le_mul ha_ge hT_ge (by positivity) (by linarith)
    exact hgen (Finset.Icc kbar k) fun i hi ↦
      factor_ge_half_of_two_mul_le hs (hq i (Finset.mem_Icc.mp hi).1)
  have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (k - kbar + 1) := by positivity
  have hinv := inv_anti₀ hpow_pos hprod_ge
  have hinv_pow : ((1 / 2 : ℝ) ^ (k - kbar + 1))⁻¹ = (2 : ℝ) ^ (k - kbar + 1) := by
    rw [one_div, inv_pow, inv_inv]
  rwa [hinv_pow] at hinv

end LyapunovScalars

section LyapunovVectorAlgebra

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- Auxiliary Lyapunov vector sequence
$\eta_k := \frac{(p_k + q_k) y_k - p_k x_k}{(1 - s / q_{k-1})(1 - s \varepsilon_k) q_k}$. -/
noncomputable def lyapunovEta (s : ℝ) (ε q : ℕ → ℝ) (x y : ℕ → H) (k : ℕ) : H :=
  ((1 - s / q (k - 1)) * (1 - s * ε k) * q k)⁻¹ •
    ((lyapunovP s ε q k + q k) • y k - lyapunovP s ε q k • x k)

theorem lyapunovEta_def (s : ℝ) (ε q : ℕ → ℝ) (x y : ℕ → H) (k : ℕ) :
    lyapunovEta s ε q x y k =
      ((1 - s / q (k - 1)) * (1 - s * ε k) * q k)⁻¹ •
        ((lyapunovP s ε q k + q k) • y k - lyapunovP s ε q k • x k) := rfl

/-- Linear-combination expansion of $\eta_k$ in terms of $y_k$ and $x_k$. -/
theorem lyapunovEta_eq_linComb {s : ℝ} {ε q : ℕ → ℝ} {x y : ℕ → H} {k : ℕ}
    (hs : s ≠ 0) (hqprev : 1 - s / q (k - 1) ≠ 0) (hεk : 1 - s * ε k ≠ 0) (hqk : q k ≠ 0) :
    lyapunovEta s ε q x y k =
      ((1 - s * ε k) * q k / (2 * s * (1 - s / q (k - 1)))) • y k -
        ((1 - s * ε k) * q k / (2 * s * (1 - s / q (k - 1))) -
          1 / ((1 - s / q (k - 1)) * (1 - s * ε k))) • x k := by
  rw [lyapunovEta_def, smul_sub, smul_smul, smul_smul, lyapunovP_add_q, lyapunovP_def]
  have cy :
      ((1 - s / q (k - 1)) * (1 - s * ε k) * q k)⁻¹ * ((1 - s * ε k) ^ 2 * q k ^ 2 / (2 * s)) =
        (1 - s * ε k) * q k / (2 * s * (1 - s / q (k - 1))) := by
    field_simp
  have cx :
      ((1 - s / q (k - 1)) * (1 - s * ε k) * q k)⁻¹ *
          ((1 - s * ε k) ^ 2 * q k ^ 2 / (2 * s) - q k) =
        (1 - s * ε k) * q k / (2 * s * (1 - s / q (k - 1))) -
          1 / ((1 - s / q (k - 1)) * (1 - s * ε k)) := by
    field_simp
  rw [cy, cx]

/-- Exact Lyapunov vector transition identity `(cckek)`:
$\eta_{k+1} = (1 - s / q_{k-1}) \eta_k - \frac{(1 - s \varepsilon_k) q_k}{2} \mathrm{grad}_k$. -/
theorem lyapunovEta_succ {s : ℝ} {ε q : ℕ → ℝ} {x y : ℕ → H} {k : ℕ} {grad_k : H}
    (hs : 0 < s) (hk : 1 ≤ k) (hεk : 0 < 1 - s * ε k) (hεk1 : 0 < 1 - s * ε (k + 1))
    (hqprev : s < q (k - 1)) (hqk : s < q k) (hqk1 : s < q (k + 1))
    (hy : y (k + 1) = x (k + 1) + inertialParam s ε q k • (x (k + 1) - x k) -
      tikhonovParamC s ε q (k + 1) • x (k + 1))
    (hx : x (k + 1) = y k - s • grad_k) :
    lyapunovEta s ε q x y (k + 1) =
      (1 - s / q (k - 1)) • lyapunovEta s ε q x y k -
        ((1 - s * ε k) * q k / 2) • grad_k := by
  have hqprev_pos : 0 < q (k - 1) := lt_trans hs hqprev
  have hqk_pos : 0 < q k := lt_trans hs hqk
  have hqk1_pos : 0 < q (k + 1) := lt_trans hs hqk1
  have hqprev1_ne : 1 - s / q (k - 1) ≠ 0 := by
    have : 1 - s / q (k - 1) = (q (k - 1) - s) / q (k - 1) := by
      field_simp [hqprev_pos.ne']
    rw [this]
    exact (div_pos (sub_pos.mpr hqprev) hqprev_pos).ne'
  have hqk1_ne : 1 - s / q k ≠ 0 := by
    have : 1 - s / q k = (q k - s) / q k := by
      field_simp [hqk_pos.ne']
    rw [this]
    exact (div_pos (sub_pos.mpr hqk) hqk_pos).ne'
  have hden_ne : (1 - s * ε k) * (1 - s * ε (k + 1)) * q k * q (k + 1) ≠ 0 := by positivity
  have hb :
      inertialParam s ε q k =
        ((q k - s) * ((1 - s * ε k) ^ 2 * q k - 2 * s)) /
          ((1 - s * ε k) * (1 - s * ε (k + 1)) * q k * q (k + 1)) :=
    inertialParam_eq_of_ne_zero hk hden_ne
  have hc :
      tikhonovParamC s ε q (k + 1) =
        (2 * s) / ((1 - s * ε k) * (1 - s * ε (k + 1)) ^ 2 * q (k + 1)) *
          (s / q k - s ^ 2 * ε (k + 1) / q k - s * (ε k - ε (k + 1))) := by
    simpa [Nat.add_sub_cancel] using tikhonovParamC_eq_of_ne_zero (by omega : 2 ≤ k + 1)
      (by simpa [Nat.add_sub_cancel] using hden_ne)
  have hηk :
      lyapunovEta s ε q x y k =
        ((1 - s * ε k) * q k / (2 * s * (1 - s / q (k - 1)))) • y k -
          ((1 - s * ε k) * q k / (2 * s * (1 - s / q (k - 1))) -
            1 / ((1 - s / q (k - 1)) * (1 - s * ε k))) • x k :=
    lyapunovEta_eq_linComb hs.ne' hqprev1_ne hεk.ne' hqk_pos.ne'
  have hηk1 :
      lyapunovEta s ε q x y (k + 1) =
        ((1 - s * ε (k + 1)) * q (k + 1) / (2 * s * (1 - s / q k))) • y (k + 1) -
          ((1 - s * ε (k + 1)) * q (k + 1) / (2 * s * (1 - s / q k)) -
            1 / ((1 - s / q k) * (1 - s * ε (k + 1)))) • x (k + 1) := by
    simpa [Nat.add_sub_cancel] using
      lyapunovEta_eq_linComb (k := k + 1) hs.ne'
        (by simpa [Nat.add_sub_cancel] using hqk1_ne) hεk1.ne' hqk1_pos.ne'
  let b := inertialParam s ε q k
  let c := tikhonovParamC s ε q (k + 1)
  let α₁ := (1 - s * ε (k + 1)) * q (k + 1) / (2 * s * (1 - s / q k))
  let β₁ := α₁ - 1 / ((1 - s / q k) * (1 - s * ε (k + 1)))
  have hy_lin : y (k + 1) = (1 + b - c) • y k - b • x k - (s * (1 + b - c)) • grad_k := by
    rw [hy, hx]
    module
  have hlhs :
      lyapunovEta s ε q x y (k + 1) =
        (α₁ * (1 + b - c) - β₁) • y k - (α₁ * b) • x k -
          (s * (α₁ * (1 + b - c) - β₁)) • grad_k := by
    rw [hηk1]
    change α₁ • y (k + 1) - β₁ • x (k + 1) = _
    rw [hy_lin, hx]
    module
  have hrhs :
      (1 - s / q (k - 1)) • lyapunovEta s ε q x y k - ((1 - s * ε k) * q k / 2) • grad_k =
        ((1 - s * ε k) * q k / (2 * s)) • y k -
          ((1 - s * ε k) * q k / (2 * s) - 1 / (1 - s * ε k)) • x k -
          ((1 - s * ε k) * q k / 2) • grad_k := by
    rw [hηk, smul_sub, smul_smul, smul_smul]
    have cy :
        (1 - s / q (k - 1)) * ((1 - s * ε k) * q k / (2 * s * (1 - s / q (k - 1)))) =
          (1 - s * ε k) * q k / (2 * s) := by
      field_simp [hqprev1_ne]
    have cx :
        (1 - s / q (k - 1)) *
            ((1 - s * ε k) * q k / (2 * s * (1 - s / q (k - 1))) -
              1 / ((1 - s / q (k - 1)) * (1 - s * ε k))) =
          (1 - s * ε k) * q k / (2 * s) - 1 / (1 - s * ε k) := by
      field_simp [hqprev1_ne, hεk.ne']
    rw [cy, cx]
  have hcy : α₁ * (1 + b - c) - β₁ = (1 - s * ε k) * q k / (2 * s) := by
    dsimp only [α₁, β₁, b, c]
    rw [hb, hc]
    field_simp [hs.ne', hεk.ne', hεk1.ne', hqk_pos.ne', hqk1_pos.ne', hqk1_ne]
    ring
  have hcx : α₁ * b = (1 - s * ε k) * q k / (2 * s) - 1 / (1 - s * ε k) := by
    dsimp only [α₁, b]
    rw [hb]
    field_simp [hs.ne', hεk.ne', hεk1.ne', hqk_pos.ne', hqk1_pos.ne', hqk1_ne]
  have hcgrad : s * (α₁ * (1 + b - c) - β₁) = (1 - s * ε k) * q k / 2 := by
    rw [hcy]
    field_simp [hs.ne']
  rw [hlhs, hrhs, hcgrad, hcy, hcx]

/-- Specialization of `lyapunovEta_succ` to the iterates of `doubleTikhonovX` /
`doubleTikhonovY` with parameters `inertialParam` and `tikhonovParamC`. -/
theorem doubleTikhonov_lyapunovEta_succ (g : H → H) {s : ℝ} {ε q : ℕ → ℝ} (x₀ x₁ : H) {k : ℕ}
    (hs : 0 < s) (hk : 1 ≤ k) (hεk : 0 < 1 - s * ε k) (hεk1 : 0 < 1 - s * ε (k + 1))
    (hqprev : s < q (k - 1)) (hqk : s < q k) (hqk1 : s < q (k + 1)) :
    lyapunovEta s ε q
        (doubleTikhonovX g s (inertialParam s ε q) (tikhonovParamC s ε q) ε x₀ x₁)
        (doubleTikhonovY g s (inertialParam s ε q) (tikhonovParamC s ε q) ε x₀ x₁) (k + 1) =
      (1 - s / q (k - 1)) • lyapunovEta s ε q
          (doubleTikhonovX g s (inertialParam s ε q) (tikhonovParamC s ε q) ε x₀ x₁)
          (doubleTikhonovY g s (inertialParam s ε q) (tikhonovParamC s ε q) ε x₀ x₁) k -
        ((1 - s * ε k) * q k / 2) •
          (g (doubleTikhonovY g s (inertialParam s ε q) (tikhonovParamC s ε q) ε x₀ x₁ k) +
            ε k • doubleTikhonovY g s (inertialParam s ε q) (tikhonovParamC s ε q) ε x₀ x₁ k) := by
  refine lyapunovEta_succ hs hk hεk hεk1 hqprev hqk hqk1 ?_ ?_
  · simpa [Nat.add_sub_cancel] using
      doubleTikhonovY_eq_of_ge_one g s (inertialParam s ε q) (tikhonovParamC s ε q) ε x₀ x₁
        (k := k + 1) (by omega)
  · exact doubleTikhonovX_succ_eq_tikhonovGrad g s (inertialParam s ε q) (tikhonovParamC s ε q)
      ε x₀ x₁ hk

end LyapunovVectorAlgebra

section LyapunovInnerProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Exact quadratic identity behind `(righttelso)`:
the difference between the norm-square bound and the inner-product expression equals
$(1 - s / q_{k-1})(s / q_{k-1}) \|\eta_k\|^2$. -/
theorem sub_inner_grad_lyapunovEta_eq {s : ℝ} {ε q : ℕ → ℝ} {x y : ℕ → H} {k : ℕ}
    {grad_k η_next : H} (xStar : H) (hs : s ≠ 0) (hqprev1 : 1 - s / q (k - 1) ≠ 0)
    (hεk : 1 - s * ε k ≠ 0) (hqk : q k ≠ 0)
    (hη : η_next =
      (1 - s / q (k - 1)) • lyapunovEta s ε q x y k - ((1 - s * ε k) * q k / 2) • grad_k) :
    ((1 - s / q (k - 1)) * ‖lyapunovEta s ε q x y k - xStar‖ ^ 2 -
        ‖η_next - xStar‖ ^ 2 + (s / q (k - 1)) * ‖xStar‖ ^ 2) -
      ⟪grad_k, (lyapunovP s ε q k + q k) • y k - lyapunovP s ε q k • x k +
        ((s * ε k - 1) * q k) • xStar - (s / 2 * (lyapunovP s ε q k + q k)) • grad_k⟫_ℝ =
      (1 - s / q (k - 1)) * (s / q (k - 1)) * ‖lyapunovEta s ε q x y k‖ ^ 2 := by
  let α : ℝ := 1 - s / q (k - 1)
  let A : ℝ := (1 - s * ε k) * q k
  let η : H := lyapunovEta s ε q x y k
  have hαA_ne : α * A ≠ 0 := mul_ne_zero hqprev1 (mul_ne_zero hεk hqk)
  have hpy : (lyapunovP s ε q k + q k) • y k - lyapunovP s ε q k • x k = (α * A) • η := by
    dsimp only [η]
    rw [lyapunovEta_def, smul_smul]
    have hmul :
        (α * A) * ((1 - s / q (k - 1)) * (1 - s * ε k) * q k)⁻¹ = 1 := by
      dsimp only [α, A]
      field_simp [hqprev1, hεk, hqk]
    rw [hmul, one_smul]
  have hp2 : s / 2 * (lyapunovP s ε q k + q k) = A ^ 2 / 4 := by
    rw [lyapunovP_add_q]
    dsimp only [A]
    field_simp
    ring
  have hxs : (s * ε k - 1) * q k = -A := by
    dsimp only [A]
    ring
  have hLHS :
      ⟪grad_k, (lyapunovP s ε q k + q k) • y k - lyapunovP s ε q k • x k +
          ((s * ε k - 1) * q k) • xStar - (s / 2 * (lyapunovP s ε q k + q k)) • grad_k⟫_ℝ =
        α * A * ⟪grad_k, η⟫_ℝ - A * ⟪grad_k, xStar⟫_ℝ - (A ^ 2 / 4) * ‖grad_k‖ ^ 2 := by
    rw [hpy, hp2, hxs, neg_smul, ← sub_eq_add_neg]
    rw [inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq]
  have hnorm1 :
      ‖η - xStar‖ ^ 2 = ‖η‖ ^ 2 - 2 * ⟪η, xStar⟫_ℝ + ‖xStar‖ ^ 2 := norm_sub_sq_real η xStar
  have hη_next' : η_next - xStar = (α • η - xStar) - (A / 2) • grad_k := by
    rw [hη]
    change α • η - (A / 2) • grad_k - xStar = α • η - xStar - (A / 2) • grad_k
    abel
  have hnorm2 :
      ‖η_next - xStar‖ ^ 2 =
        α ^ 2 * ‖η‖ ^ 2 - 2 * α * ⟪η, xStar⟫_ℝ + ‖xStar‖ ^ 2 -
          α * A * ⟪η, grad_k⟫_ℝ + A * ⟪xStar, grad_k⟫_ℝ + (A ^ 2 / 4) * ‖grad_k‖ ^ 2 := by
    rw [hη_next', norm_sub_sq_real, norm_sub_sq_real]
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [inner_smul_left, inner_sub_left, inner_smul_left, inner_smul_right, inner_smul_right]
    simp only [conj_trivial]
    ring
  have hcomm1 : ⟪η, grad_k⟫_ℝ = ⟪grad_k, η⟫_ℝ := real_inner_comm grad_k η
  have hcomm2 : ⟪xStar, grad_k⟫_ℝ = ⟪grad_k, xStar⟫_ℝ := real_inner_comm grad_k xStar
  rw [hLHS]
  change (α * ‖η - xStar‖ ^ 2 - ‖η_next - xStar‖ ^ 2 + (s / q (k - 1)) * ‖xStar‖ ^ 2) - _ =
    α * (s / q (k - 1)) * ‖η‖ ^ 2
  rw [hnorm1, hnorm2, hcomm1, hcomm2]
  have h_alpha : α + s / q (k - 1) = 1 := by
    dsimp only [α]
    ring
  nlinarith

/-- Inequality `(righttelso)` for the inner product against $\mathrm{grad}_k$:
for every $x^* \in H$,
$\langle \mathrm{grad}_k, (p_k + q_k) y_k - p_k x_k + (s \varepsilon_k - 1) q_k x^*
- \frac{s}{2}(p_k + q_k)\mathrm{grad}_k \rangle
\le (1 - s / q_{k-1})\|\eta_k - x^*\|^2 - \|\eta_{\mathrm{next}} - x^*\|^2
+ \frac{s}{q_{k-1}}\|x^*\|^2$. -/
theorem inner_grad_lyapunovEta_le {s : ℝ} {ε q : ℕ → ℝ} {x y : ℕ → H} {k : ℕ}
    {grad_k η_next : H} (xStar : H) (hs : 0 < s) (hqprev : s < q (k - 1))
    (hεk : 0 < 1 - s * ε k) (hqk : 0 < q k)
    (hη : η_next =
      (1 - s / q (k - 1)) • lyapunovEta s ε q x y k - ((1 - s * ε k) * q k / 2) • grad_k) :
    ⟪grad_k, (lyapunovP s ε q k + q k) • y k - lyapunovP s ε q k • x k +
        ((s * ε k - 1) * q k) • xStar - (s / 2 * (lyapunovP s ε q k + q k)) • grad_k⟫_ℝ ≤
      (1 - s / q (k - 1)) * ‖lyapunovEta s ε q x y k - xStar‖ ^ 2 -
        ‖η_next - xStar‖ ^ 2 + (s / q (k - 1)) * ‖xStar‖ ^ 2 := by
  have hqprev_pos : 0 < q (k - 1) := lt_trans hs hqprev
  have h1_pos : 0 < 1 - s / q (k - 1) := by
    have : 1 - s / q (k - 1) = (q (k - 1) - s) / q (k - 1) := by
      field_simp [hqprev_pos.ne']
    rw [this]
    exact div_pos (sub_pos.mpr hqprev) hqprev_pos
  have heq := sub_inner_grad_lyapunovEta_eq xStar hs.ne' h1_pos.ne' hεk.ne' hqk.ne' hη
  have hrhs_nonneg :
      0 ≤ (1 - s / q (k - 1)) * (s / q (k - 1)) * ‖lyapunovEta s ε q x y k‖ ^ 2 := by
    positivity
  rw [← sub_nonneg, heq]
  exact hrhs_nonneg

end LyapunovInnerProduct

/-! ### Asymptotic Parameter Lemmas -/

section Asymptotics

/-- If $k \mapsto q_k^2 \varepsilon_k$ is monotone on $[N, \infty)$, $(\varepsilon_k)$ is antitone
on $[N, \infty)$ with $\varepsilon_k > 0$, and $q_k \ge 0$ for $k \ge N$, then $(q_k)$ is monotone
on $[N, \infty)$. -/
theorem monotoneOn_q_of_sq_mul_eps {ε q : ℕ → ℝ} {N : ℕ}
    (hm : MonotoneOn (fun k ↦ q k ^ 2 * ε k) (Set.Ici N))
    (hε_anti : AntitoneOn ε (Set.Ici N)) (hε_pos : ∀ k ≥ N, 0 < ε k)
    (hq_nonneg : ∀ k ≥ N, 0 ≤ q k) :
    MonotoneOn q (Set.Ici N) := by
  intro i hi j hj hij
  have hiN : N ≤ i := hi
  have hjN : N ≤ j := hj
  have hprod : q i ^ 2 * ε i ≤ q j ^ 2 * ε j := hm hi hj hij
  have hε_le : ε j ≤ ε i := hε_anti hi hj hij
  have hεj_pos : 0 < ε j := hε_pos j hjN
  have hsq_le : q i ^ 2 * ε j ≤ q j ^ 2 * ε j :=
    le_trans (mul_le_mul_of_nonneg_left hε_le (sq_nonneg (q i))) hprod
  have hq_sq : q i ^ 2 ≤ q j ^ 2 := le_of_mul_le_mul_right hsq_le hεj_pos
  exact (sq_le_sq₀ (hq_nonneg i hiN) (hq_nonneg j hjN)).mp hq_sq

/-- If $q_k^2 \varepsilon_k \to +\infty$, $\varepsilon_k \to 0$, and $q_k \ge 0$ eventually,
then $q_k \to +\infty$. -/
theorem tendsto_q_atTop_of_sq_mul_eps {ε q : ℕ → ℝ}
    (hqε : Tendsto (fun k ↦ q k ^ 2 * ε k) atTop atTop)
    (hε : Tendsto ε atTop (𝓝 0)) (hq_nonneg : ∀ᶠ k in atTop, 0 ≤ q k) :
    Tendsto q atTop atTop := by
  rw [tendsto_atTop_atTop] at hqε ⊢
  intro M
  let M₁ : ℝ := max M 0
  have hM₁ : 0 ≤ M₁ := le_max_right M 0
  have hev_eps : ∀ᶠ k in atTop, ε k < 1 := hε.eventually (gt_mem_nhds zero_lt_one)
  rcases eventually_atTop.mp (hev_eps.and hq_nonneg) with ⟨N₁, hN₁⟩
  rcases hqε (M₁ ^ 2) with ⟨N₂, hN₂⟩
  refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
  have hk1 : N₁ ≤ k := le_trans (le_max_left N₁ N₂) hk
  have hk2 : N₂ ≤ k := le_trans (le_max_right N₁ N₂) hk
  have hε_lt : ε k < 1 := (hN₁ k hk1).1
  have hqk_nonneg : 0 ≤ q k := (hN₁ k hk1).2
  have hprod : M₁ ^ 2 ≤ q k ^ 2 * ε k := hN₂ k hk2
  have hsq : M₁ ^ 2 ≤ q k ^ 2 :=
    le_trans hprod (mul_le_of_le_one_right (sq_nonneg (q k)) hε_lt.le)
  exact le_trans (le_max_left M 0) ((sq_le_sq₀ hM₁ hqk_nonneg).mp hsq)

/-- If $q_k^2 \varepsilon_k \to +\infty$ and $q_k \ge 0$ eventually, then
$q_k \sqrt{\varepsilon_k} \to +\infty$. -/
theorem tendsto_q_mul_sqrt_eps_atTop {ε q : ℕ → ℝ}
    (hqε : Tendsto (fun k ↦ q k ^ 2 * ε k) atTop atTop)
    (hq_nonneg : ∀ᶠ k in atTop, 0 ≤ q k) :
    Tendsto (fun k ↦ q k * Real.sqrt (ε k)) atTop atTop := by
  have hsqrt : Tendsto (fun k ↦ Real.sqrt (q k ^ 2 * ε k)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hqε
  refine hsqrt.congr' ?_
  filter_upwards [hq_nonneg] with k hqk
  rw [Real.sqrt_mul (sq_nonneg (q k)), Real.sqrt_sq hqk]

/-- Difference upper bound $q_{k+1} - q_k \le 2s / (1 - s \varepsilon_{k+1})^2$ from `(Q)`. -/
theorem q_succ_sub_le_of_Q {s : ℝ} {ε q : ℕ → ℝ} {k₂ k : ℕ} (hs : 0 < s)
    (hQ : SatisfiesQCondition s ε q k₂) (hk : k₂ ≤ k) (hq_pos : 0 < q k)
    (hq_mono : q k ≤ q (k + 1)) (h1 : 0 < 1 - s * ε k) (hε_mono : ε (k + 1) ≤ ε k) :
    q (k + 1) - q k ≤ 2 * s / (1 - s * ε (k + 1)) ^ 2 := by
  have hQ1 :
      (1 - s * ε (k + 1)) ^ 2 * q (k + 1) ^ 2 - (1 - s * ε k) ^ 2 * q k ^ 2 -
        2 * s * q (k + 1) + s * (1 - s * ε k) ^ 2 * q k ≤ 0 := (hQ k hk).1
  have hA_le_B : 1 - s * ε k ≤ 1 - s * ε (k + 1) := by nlinarith
  have hB_pos : 0 < 1 - s * ε (k + 1) := lt_of_lt_of_le h1 hA_le_B
  have hA_sq_le_B_sq : (1 - s * ε k) ^ 2 ≤ (1 - s * ε (k + 1)) ^ 2 := by nlinarith
  have hB_sq_pos : 0 < (1 - s * ε (k + 1)) ^ 2 := sq_pos_of_pos hB_pos
  have hqk1_pos : 0 < q (k + 1) := lt_of_lt_of_le hq_pos hq_mono
  have hdrop : 0 ≤ s * (1 - s * ε k) ^ 2 * q k := by positivity
  have hdiff_nonneg : 0 ≤ q (k + 1) - q k := sub_nonneg.mpr hq_mono
  have hsum_ge : q (k + 1) ≤ q (k + 1) + q k := le_add_of_nonneg_right hq_pos.le
  have h1_ineq :
      (1 - s * ε (k + 1)) ^ 2 * q (k + 1) * (q (k + 1) - q k) ≤
        (1 - s * ε (k + 1)) ^ 2 * (q (k + 1) ^ 2 - q k ^ 2) := by
    have : q (k + 1) ^ 2 - q k ^ 2 = (q (k + 1) + q k) * (q (k + 1) - q k) := by ring
    rw [this, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsum_ge hB_sq_pos.le) hdiff_nonneg
  have h2_ineq :
      (1 - s * ε (k + 1)) ^ 2 * (q (k + 1) ^ 2 - q k ^ 2) ≤ 2 * s * q (k + 1) := by
    have hq_sq : (1 - s * ε k) ^ 2 * q k ^ 2 ≤ (1 - s * ε (k + 1)) ^ 2 * q k ^ 2 :=
      mul_le_mul_of_nonneg_right hA_sq_le_B_sq (sq_nonneg (q k))
    linarith
  have h3_ineq :
      (1 - s * ε (k + 1)) ^ 2 * q (k + 1) * (q (k + 1) - q k) ≤ 2 * s * q (k + 1) :=
    le_trans h1_ineq h2_ineq
  rw [le_div_iff₀ hB_sq_pos]
  have hmul :
      q (k + 1) * ((q (k + 1) - q k) * (1 - s * ε (k + 1)) ^ 2) ≤ q (k + 1) * (2 * s) := by
    linarith
  exact le_of_mul_le_mul_left hmul hqk1_pos

/-- Convergence $q_{k+1} / q_k \to 1$ under `(Q)`, eventual monotonicity of $(q_k)$,
eventual anti-monotonicity of $(\varepsilon_k)$, $q_k \to +\infty$, and $\varepsilon_k \to 0$. -/
theorem tendsto_q_succ_div_one {s : ℝ} {ε q : ℕ → ℝ} {k₂ : ℕ} (hs : 0 < s)
    (hQ : SatisfiesQCondition s ε q k₂) (hq_mono : ∀ᶠ k in atTop, q k ≤ q (k + 1))
    (hε_anti : ∀ᶠ k in atTop, ε (k + 1) ≤ ε k) (hq_tend : Tendsto q atTop atTop)
    (hε_tend : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun k ↦ q (k + 1) / q k) atTop (𝓝 1) := by
  have hev_q_pos : ∀ᶠ k in atTop, 0 < q k := hq_tend.eventually_gt_atTop 0
  have hev_k2 : ∀ᶠ k in atTop, k₂ ≤ k := eventually_ge_atTop k₂
  have hev_one_sub : ∀ᶠ k in atTop, 0 < 1 - s * ε k := by
    have h1 : Tendsto (fun k ↦ 1 - s * ε k) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hε_tend)
    exact h1.eventually (lt_mem_nhds zero_lt_one)
  have hbound :
      Tendsto (fun k ↦ 1 + (2 * s / (1 - s * ε (k + 1)) ^ 2) / q k) atTop (𝓝 1) := by
    have hε1 : Tendsto (fun k ↦ ε (k + 1)) atTop (𝓝 0) :=
      hε_tend.comp (tendsto_add_atTop_nat 1)
    have hnum : Tendsto (fun k ↦ 2 * s / (1 - s * ε (k + 1)) ^ 2) atTop (𝓝 (2 * s)) := by
      have hden : Tendsto (fun k ↦ (1 - s * ε (k + 1)) ^ 2) atTop (𝓝 ((1 - s * 0) ^ 2)) :=
        ((tendsto_const_nhds.sub (tendsto_const_nhds.mul hε1)).pow 2)
      have hinv_den : Tendsto (fun k ↦ ((1 - s * ε (k + 1)) ^ 2)⁻¹) atTop (𝓝 1) := by
        simpa using hden.inv₀ (by norm_num)
      simpa [div_eq_mul_inv] using tendsto_const_nhds.mul hinv_den
    have hinv : Tendsto (fun k ↦ (q k)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hq_tend
    have hmul : Tendsto (fun k ↦ (2 * s / (1 - s * ε (k + 1)) ^ 2) * (q k)⁻¹) atTop (𝓝 0) := by
      simpa using hnum.mul hinv
    have hadd :
        Tendsto (fun k ↦ 1 + (2 * s / (1 - s * ε (k + 1)) ^ 2) / q k) atTop (𝓝 (1 + 0)) := by
      simpa [div_eq_mul_inv] using tendsto_const_nhds.add hmul
    simpa using hadd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound ?_ ?_
  · filter_upwards [hq_mono, hev_q_pos] with k hqm hqp
    exact (one_le_div hqp).mpr hqm
  · filter_upwards [hev_k2, hev_q_pos, hq_mono, hev_one_sub, hε_anti] with
      k hk2 hqp hqm h1s hεa
    have hdiff := q_succ_sub_le_of_Q hs hQ hk2 hqp hqm h1s hεa
    have hdiv := div_le_div_of_nonneg_right hdiff hqp.le
    have hsplit : q (k + 1) / q k = 1 + (q (k + 1) - q k) / q k := by
      field_simp [hqp.ne']
      ring
    linarith

/-- Convergence $q_{k-1} / q_k \to 1$ under the hypotheses of `tendsto_q_succ_div_one`. -/
theorem tendsto_q_div_prev_one {s : ℝ} {ε q : ℕ → ℝ} {k₂ : ℕ} (hs : 0 < s)
    (hQ : SatisfiesQCondition s ε q k₂) (hq_mono : ∀ᶠ k in atTop, q k ≤ q (k + 1))
    (hε_anti : ∀ᶠ k in atTop, ε (k + 1) ≤ ε k) (hq_tend : Tendsto q atTop atTop)
    (hε_tend : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun k ↦ q (k - 1) / q k) atTop (𝓝 1) := by
  have hsucc : Tendsto (fun k ↦ q (k + 1) / q k) atTop (𝓝 1) :=
    tendsto_q_succ_div_one hs hQ hq_mono hε_anti hq_tend hε_tend
  have hsub1 : Tendsto (fun k : ℕ ↦ k - 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨N + 1, fun k hk ↦ by omega⟩
  have hinv : Tendsto (fun k ↦ (q ((k - 1) + 1) / q (k - 1))⁻¹) atTop (𝓝 (1⁻¹ : ℝ)) :=
    (hsucc.comp hsub1).inv₀ one_ne_zero
  rw [inv_one] at hinv
  have hev_ge : ∀ᶠ k in atTop, 1 ≤ k := eventually_ge_atTop 1
  have hev_q_pos : ∀ᶠ k in atTop, 0 < q k := hq_tend.eventually_gt_atTop 0
  have hev_qp_pos : ∀ᶠ k in atTop, 0 < q (k - 1) := hsub1.eventually hev_q_pos
  refine hinv.congr' ?_
  filter_upwards [hev_ge, hev_q_pos, hev_qp_pos] with k hk1 hqk hqkp
  have hk_eq : (k - 1) + 1 = k := by omega
  rw [hk_eq, inv_div]

/-- Convergence of the inertial parameter `inertialParam s ε q n → 1` as `n → ∞`. -/
theorem tendsto_inertialParam_one (s : ℝ) {ε q : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hq : Tendsto q atTop atTop) (hq_ratio : Tendsto (fun k ↦ q (k + 1) / q k) atTop (𝓝 1)) :
    Tendsto (inertialParam s ε q) atTop (𝓝 1) := by
  have hev_n : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
  have hev_q0 : ∀ᶠ n in atTop, q n ≠ 0 :=
    (hq.eventually_gt_atTop 0).mono fun _ h ↦ h.ne'
  have hev_q1 : ∀ᶠ n in atTop, q (n + 1) ≠ 0 :=
    (tendsto_add_atTop_nat 1).eventually hev_q0
  have hev_eps0 : ∀ᶠ n in atTop, 1 - s * ε n ≠ 0 := by
    have h1 : Tendsto (fun n ↦ 1 - s * ε n) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hε)
    exact (h1.eventually (lt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.ne'
  have hev_eps1 : ∀ᶠ n in atTop, 1 - s * ε (n + 1) ≠ 0 :=
    (tendsto_add_atTop_nat 1).eventually hev_eps0
  have h_inv_q : Tendsto (fun n ↦ (q n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hq
  have h1 : Tendsto (fun n ↦ 1 - s / q n) atTop (𝓝 1) := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds.sub (tendsto_const_nhds.mul h_inv_q)
  have h_one_sub : Tendsto (fun n ↦ 1 - s * ε n) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hε)
  have h_one_sub1 : Tendsto (fun n ↦ 1 - s * ε (n + 1)) atTop (𝓝 1) :=
    h_one_sub.comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun n ↦ (1 - s * ε n) ^ 2 - 2 * s / q n) atTop (𝓝 1) := by
    have h2a := h_one_sub.pow 2
    have h2b : Tendsto (fun n ↦ 2 * s / q n) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using tendsto_const_nhds.mul h_inv_q
    simpa using h2a.sub h2b
  have hnum : Tendsto (fun n ↦ (1 - s / q n) * ((1 - s * ε n) ^ 2 - 2 * s / q n)) atTop (𝓝 1) := by
    simpa using h1.mul h2
  have hden :
      Tendsto (fun n ↦ (1 - s * ε n) * (1 - s * ε (n + 1)) * (q (n + 1) / q n)) atTop (𝓝 1) := by
    simpa using (h_one_sub.mul h_one_sub1).mul hq_ratio
  have hquot :
      Tendsto
        (fun n ↦ ((1 - s / q n) * ((1 - s * ε n) ^ 2 - 2 * s / q n)) /
          ((1 - s * ε n) * (1 - s * ε (n + 1)) * (q (n + 1) / q n)))
        atTop (𝓝 1) := by
    simpa [div_eq_mul_inv] using hnum.mul (hden.inv₀ one_ne_zero)
  refine hquot.congr' ?_
  filter_upwards [hev_n, hev_q0, hev_q1, hev_eps0, hev_eps1] with n hn hqn hqn1 hε0 hε1
  have hden_ne : (1 - s * ε n) * (1 - s * ε (n + 1)) * q n * q (n + 1) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hε0 hε1) hqn) hqn1
  rw [inertialParam_eq_of_ne_zero hn hden_ne]
  field_simp [hqn, hqn1, hε0, hε1]

/-- Ratio convergence $\varepsilon_{k+1} / \varepsilon_k \to 1$ from $q_k \to +\infty$ and
$q_k (\varepsilon_k - \varepsilon_{k+1}) / \varepsilon_k \to 0$. -/
theorem tendsto_eps_ratio_one {ε q : ℕ → ℝ} (hq : Tendsto q atTop atTop)
    (hε_ne : ∀ᶠ k in atTop, ε k ≠ 0)
    (h_diff : Tendsto (fun k ↦ q k * (ε k - ε (k + 1)) / ε k) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ε (k + 1) / ε k) atTop (𝓝 1) := by
  have hev_q_ne : ∀ᶠ k in atTop, q k ≠ 0 :=
    (hq.eventually_gt_atTop 0).mono fun _ h ↦ h.ne'
  have hinv_q : Tendsto (fun k ↦ (q k)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hq
  have hrel : Tendsto (fun k ↦ (ε k - ε (k + 1)) / ε k) atTop (𝓝 0) := by
    have hmul : Tendsto (fun k ↦ (q k)⁻¹ * (q k * (ε k - ε (k + 1)) / ε k)) atTop (𝓝 0) := by
      simpa using hinv_q.mul h_diff
    refine hmul.congr' ?_
    filter_upwards [hev_q_ne] with k hqk
    field_simp [hqk]
  have hlim : Tendsto (fun k ↦ 1 - (ε k - ε (k + 1)) / ε k) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hrel
  refine hlim.congr' ?_
  filter_upwards [hε_ne] with k hεk
  field_simp [hεk]
  ring

/-- Convergence $c_k / \sqrt{\varepsilon_k} \to 0$ as $k \to \infty$. -/
theorem tendsto_tikhonovParamC_div_sqrt_eps (s : ℝ) {ε q : ℕ → ℝ}
    (hε_tend : Tendsto ε atTop (𝓝 0)) (hε_pos : ∀ᶠ k in atTop, 0 < ε k)
    (hq_nonneg : ∀ᶠ k in atTop, 0 ≤ q k)
    (hqε_tend : Tendsto (fun k ↦ q k ^ 2 * ε k) atTop atTop)
    (h_diff : Tendsto (fun k ↦ q k * (ε k - ε (k + 1)) / ε k) atTop (𝓝 0)) :
    Tendsto (fun k ↦ tikhonovParamC s ε q k / Real.sqrt (ε k)) atTop (𝓝 0) := by
  have hq_tend : Tendsto q atTop atTop :=
    tendsto_q_atTop_of_sq_mul_eps hqε_tend hε_tend hq_nonneg
  have hq_sqrt_tend : Tendsto (fun k ↦ q k * Real.sqrt (ε k)) atTop atTop :=
    tendsto_q_mul_sqrt_eps_atTop hqε_tend hq_nonneg
  have hε_ne : ∀ᶠ k in atTop, ε k ≠ 0 := hε_pos.mono fun _ h ↦ h.ne'
  have hε_ratio : Tendsto (fun k ↦ ε (k + 1) / ε k) atTop (𝓝 1) :=
    tendsto_eps_ratio_one hq_tend hε_ne h_diff
  have hsub1 : Tendsto (fun k : ℕ ↦ k - 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨N + 1, fun k hk ↦ by omega⟩
  have hev_k2 : ∀ᶠ k : ℕ in atTop, 2 ≤ k := eventually_ge_atTop 2
  have hev_εk : ∀ᶠ k in atTop, 0 < ε k := hε_pos
  have hev_εp : ∀ᶠ k in atTop, 0 < ε (k - 1) := hsub1.eventually hε_pos
  have hev_qk : ∀ᶠ k in atTop, 0 < q k := hq_tend.eventually_gt_atTop 0
  have hev_qp : ∀ᶠ k in atTop, 0 < q (k - 1) := hsub1.eventually hev_qk
  have hev_1k : ∀ᶠ k in atTop, 1 - s * ε k ≠ 0 := by
    have h1 : Tendsto (fun k ↦ 1 - s * ε k) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hε_tend)
    exact (h1.eventually (lt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.ne'
  have hev_1p : ∀ᶠ k in atTop, 1 - s * ε (k - 1) ≠ 0 := hsub1.eventually hev_1k
  have hpref :
      Tendsto (fun k ↦ (2 * s) / ((1 - s * ε (k - 1)) * (1 - s * ε k) ^ 2))
        atTop (𝓝 (2 * s)) := by
    have h1k : Tendsto (fun k ↦ 1 - s * ε k) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hε_tend)
    have h1p : Tendsto (fun k ↦ 1 - s * ε (k - 1)) atTop (𝓝 1) := h1k.comp hsub1
    have hinv_den : Tendsto (fun k ↦ ((1 - s * ε (k - 1)) * (1 - s * ε k) ^ 2)⁻¹) atTop (𝓝 1) := by
      simpa using (h1p.mul (h1k.pow 2)).inv₀ (by norm_num : (1 : ℝ) * 1 ^ 2 ≠ 0)
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul hinv_den
  have hinv_qp : Tendsto (fun k ↦ (q (k - 1))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (hq_tend.comp hsub1)
  have hinv_qk : Tendsto (fun k ↦ (q k)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hq_tend
  have hinv_qsqrt : Tendsto (fun k ↦ (q k * Real.sqrt (ε k))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hq_sqrt_tend
  have ht1 : Tendsto (fun k ↦ s / (q (k - 1) * (q k * Real.sqrt (ε k)))) atTop (𝓝 0) := by
    have hmul := (hinv_qp.mul hinv_qsqrt).const_mul s
    simp only [mul_zero] at hmul
    exact hmul.congr fun k ↦ by rw [mul_inv, div_eq_mul_inv, mul_inv]; ring
  have hsqrt_eps : Tendsto (fun k ↦ Real.sqrt (ε k)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hε_tend
  have ht2 : Tendsto (fun k ↦ s ^ 2 * Real.sqrt (ε k) / (q (k - 1) * q k)) atTop (𝓝 0) := by
    have hmul := (hsqrt_eps.const_mul (s ^ 2)).mul (hinv_qp.mul hinv_qk)
    simp only [mul_zero] at hmul
    exact hmul.congr fun k ↦ by rw [div_eq_mul_inv, mul_inv]
  have h_diff_prev :
      Tendsto (fun k ↦ q (k - 1) * (ε (k - 1) - ε k) / ε (k - 1)) atTop (𝓝 0) := by
    have := h_diff.comp hsub1
    refine this.congr' ?_
    filter_upwards [hev_k2] with k hk2
    dsimp only [Function.comp_def]
    have hkm : (k - 1) + 1 = k := by omega
    rw [hkm]
  have h_eps_inv_ratio : Tendsto (fun k ↦ ε (k - 1) / ε k) atTop (𝓝 1) := by
    have hinv := (hε_ratio.comp hsub1).inv₀ one_ne_zero
    rw [inv_one] at hinv
    refine hinv.congr' ?_
    filter_upwards [hev_k2, hev_εk, hev_εp] with k hk2 hεk hεp
    dsimp only [Function.comp_def]
    have hkm : (k - 1) + 1 = k := by omega
    rw [hkm, inv_div]
  have ht3 :
      Tendsto
        (fun k ↦
          s * ((q (k - 1) * (ε (k - 1) - ε k) / ε (k - 1)) * (ε (k - 1) / ε k) *
            Real.sqrt (ε k) / (q (k - 1) * q k)))
        atTop (𝓝 0) := by
    have hmul :=
      (((h_diff_prev.mul h_eps_inv_ratio).mul hsqrt_eps).mul (hinv_qp.mul hinv_qk)).const_mul s
    simp only [mul_zero] at hmul
    exact hmul.congr fun k ↦ by simp only [div_eq_mul_inv, mul_inv]
  have hfull :
      Tendsto
        (fun k ↦
          (2 * s) / ((1 - s * ε (k - 1)) * (1 - s * ε k) ^ 2) *
            (s / (q (k - 1) * (q k * Real.sqrt (ε k))) -
              s ^ 2 * Real.sqrt (ε k) / (q (k - 1) * q k) -
              s * ((q (k - 1) * (ε (k - 1) - ε k) / ε (k - 1)) * (ε (k - 1) / ε k) *
                Real.sqrt (ε k) / (q (k - 1) * q k))))
        atTop (𝓝 0) := by
    simpa using hpref.mul ((ht1.sub ht2).sub ht3)
  refine hfull.congr' ?_
  filter_upwards [hev_k2, hev_εk, hev_εp, hev_qk, hev_qp, hev_1k, hev_1p] with
    k hk2 hεk hεp hqk hqp h1k h1p
  have hden_ne : (1 - s * ε (k - 1)) * (1 - s * ε k) * q (k - 1) * q k ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero h1p h1k) hqp.ne') hqk.ne'
  rw [tikhonovParamC_eq_of_ne_zero hk2 hden_ne]
  have hsqrt_pos : 0 < Real.sqrt (ε k) := Real.sqrt_pos.mpr hεk
  have hsq_sqrt : Real.sqrt (ε k) ^ 2 = ε k := Real.sq_sqrt hεk.le
  field_simp [h1p, h1k, hqk.ne', hqp.ne', hεk.ne', hεp.ne', hsqrt_pos.ne']
  rw [hsq_sqrt]
  ring

end Asymptotics

end Papers.arxiv_2308_05056
