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

public import PaperLib.Analysis.QCalculus.Basic
public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# $\mathcal{R}(p, q)$-Calculus, $(p, q)$-Numbers, and Quantum Algebra Realizations

This module formalizes the Section 1 foundations of arXiv:2305.18194v1:

1. **General $\mathcal{R}(p, q)$-systems (`RpqSystem`)**: bundling parameters $0 < q < p \le 1$,
   base scales $\tau_1, \tau_2 > 0$, a complex Laurent series
   $\mathcal{R}(u, v) = \sum_{s, t \ge -l} r_{s,t} u^s v^t$ converging and analytic on a
   punctured bidisk containing $(1, 1)$ and $(p^n, q^n)$ for $n \ge 1$, with
   $\mathcal{R}(p^n, q^n) > 0$ ($n \ge 1$) and $\mathcal{R}(1, 1) = 0$.
2. **$\mathcal{R}(p, q)$-numbers, factorials, and binomial coefficients**: `rpqNumber`,
   `rpqFactorial`, `rpqBinom`, and falling factorial `rpqDescFactorial`, plus the explicit
   $(p, q)$-numbers `pqNumber`, `pqFactorial`, `pqBinom`, `pqDescFactorial` and their bridges to
   `QAnalogue.qInt`, `QAnalogue.qFactorial`, and `qBinom` at $q' = q / p$.
3. **Canonical algebra witnesses and joint non-vacuity**: Jagannathan--Srinivasa (`jsRpqSystem`),
   Charalambides $q$-limit (`charalambidesRpqSystem`), Chakrabarti--Jagannathan (`cjRpqSystem`),
   generalized $q$-Quesne (`quesneRpqSystem`), and `nonvacuity_standing_hypotheses`.
4. **Quantum algebra $\mathcal{A}_{\mathcal{R}(p,q)}$ realization on $\mathbb{C}[X]$**:
   operators `opA`, `opAdag`, `opN` satisfying the deformed commutation relations of Section 1.

## Main declarations

- `Papers.«arxiv-2305.18194».RpqSystem`: canonical bundled $\mathcal{R}(p, q)$-deformation data.
- `Papers.«arxiv-2305.18194».rpqNumber`, `Papers.«arxiv-2305.18194».rpqFactorial`,
  `Papers.«arxiv-2305.18194».rpqBinom`, `Papers.«arxiv-2305.18194».rpqDescFactorial`:
  $\mathcal{R}(p, q)$-deformed arithmetic operations.
- `Papers.«arxiv-2305.18194».pqNumber`, `Papers.«arxiv-2305.18194».pqFactorial`,
  `Papers.«arxiv-2305.18194».pqBinom`: $(p, q)$-numbers, factorials, and binomial coefficients
  bridged to `QAnalogue.qInt`, `QAnalogue.qFactorial`, and `qBinom`.
- `Papers.«arxiv-2305.18194».jsRpqSystem`, `Papers.«arxiv-2305.18194».charalambidesRpqSystem`,
  `Papers.«arxiv-2305.18194».cjRpqSystem`, `Papers.«arxiv-2305.18194».quesneRpqSystem`:
  concrete canonical instances.
- `Papers.«arxiv-2305.18194».nonvacuity_standing_hypotheses`: joint inhabitation of Section 1--4
  standing assumptions on a genuine non-degenerate system.
- `Papers.«arxiv-2305.18194».opA`, `Papers.«arxiv-2305.18194».opAdag`,
  `Papers.«arxiv-2305.18194».opN`, `Papers.«arxiv-2305.18194».opA_comp_opAdag`,
  `Papers.«arxiv-2305.18194».opAdag_comp_opA`, `Papers.«arxiv-2305.18194».comm_opN_opA`,
  `Papers.«arxiv-2305.18194».comm_opN_opAdag`: polynomial realization of
  $\mathcal{A}_{\mathcal{R}(p,q)}$.

## Source correspondence

- `main.tex` (`arXiv:2305.18194v1`, Section 1):
  - Eq. `\eqref{r10}` (`main.tex:193-208`): `RpqSystem`.
  - Eq. `\eqref{rpqnumbers}` (`main.tex:210-212`): `rpqNumber`.
  - Factorial & binomial definitions (`main.tex:215-227`): `rpqFactorial`, `rpqBinom`.
  - Eq. `\eqref{algN1}` & realization (`main.tex:242-252`): `opA`, `opAdag`, `opN`, and
    commutation theorems.
  - Remark 2.3 / Section 3.2 / Section 4.2 specializations: `jsRpqSystem`,
    `charalambidesRpqSystem`, `cjRpqSystem`, `quesneRpqSystem`.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2305_18194

section RpqSystemDef

/-- A canonical $\mathcal{R}(p, q)$-deformation system as introduced in Section 1 of
`arXiv:2305.18194v1`, bundling real parameters $0 < q < p \le 1$, characteristic base scales
$\tau_1, \tau_2 > 0$, a Laurent series $\mathcal{R}(u, v) = \sum_{s, t \ge -l} r_{s,t} u^s v^t$
analytic and convergent on a punctured bidisk containing $(1, 1)$ and $(p^n, q^n)$ for all
$n \ge 1$, positivity $\mathcal{R}(p^n, q^n) \in (0, \infty)$ for $n \ge 1$, and
$\mathcal{R}(1, 1) = 0$. -/
structure RpqSystem where
  /-- Upper deformation parameter $p$. -/
  p : ℝ
  /-- Lower deformation parameter $q$. -/
  q : ℝ
  /-- Strict positivity of $q$. -/
  hq_pos : 0 < q
  /-- Ordering $q < p$. -/
  hq_lt_p : q < p
  /-- Upper bound $p \le 1$. -/
  hp_le_one : p ≤ 1
  /-- First characteristic base scale $\tau_1 > 0$. -/
  τ₁ : ℝ
  /-- Second characteristic base scale $\tau_2 > 0$. -/
  τ₂ : ℝ
  /-- Strict positivity of $\tau_1$. -/
  hτ₁_pos : 0 < τ₁
  /-- Strict positivity of $\tau_2$. -/
  hτ₂_pos : 0 < τ₂
  /-- Laurent singularity bound $l \in \mathbb{N}$. -/
  laurentOrder : ℕ
  /-- Complex Laurent coefficients $r_{s, t}$. -/
  coeff : ℤ → ℤ → ℂ
  /-- Bidisk convergence radius $R_1 > 1$. -/
  rad₁ : ℝ
  /-- Bidisk convergence radius $R_2 > 1$. -/
  rad₂ : ℝ
  /-- Bidisk contains $1$ in the first coordinate. -/
  one_lt_rad₁ : 1 < rad₁
  /-- Bidisk contains $1$ in the second coordinate. -/
  one_lt_rad₂ : 1 < rad₂
  /-- Analytic function $\mathcal{R} : \mathbb{C} \times \mathbb{C} \to \mathbb{C}$. -/
  R : ℂ × ℂ → ℂ
  /-- Analyticity of $\mathcal{R}$ on the punctured bidisk $\mathbb{D}_R^\times$. -/
  analyticOn :
    AnalyticOnNhd ℂ R
      {w : ℂ × ℂ | w.1 ≠ 0 ∧ ‖w.1‖ < rad₁ ∧ w.2 ≠ 0 ∧ ‖w.2‖ < rad₂}
  /-- Laurent series convergence on the punctured bidisk $\mathbb{D}_R^\times$. -/
  hasSum_laurent :
    ∀ u v : ℂ, u ≠ 0 → ‖u‖ < rad₁ → v ≠ 0 → ‖v‖ < rad₂ →
      HasSum
        (fun st : ℤ × ℤ ↦
          if -(laurentOrder : ℤ) ≤ st.1 ∧ -(laurentOrder : ℤ) ≤ st.2 then
            coeff st.1 st.2 * u ^ st.1 * v ^ st.2
          else 0)
        (R (u, v))
  /-- Vanishing condition $\mathcal{R}(1, 1) = 0$. -/
  R_one_one : R (1, 1) = 0
  /-- Real-valuedness of $\mathcal{R}(p^n, q^n)$ for all $n \ge 1$. -/
  R_pow_im : ∀ n : ℕ, 1 ≤ n → (R ((p : ℂ) ^ n, (q : ℂ) ^ n)).im = 0
  /-- Strict positivity of $\mathrm{Re} \mathcal{R}(p^n, q^n)$ for all $n \ge 1$. -/
  R_pow_pos : ∀ n : ℕ, 1 ≤ n → 0 < (R ((p : ℂ) ^ n, (q : ℂ) ^ n)).re
  /-- Characteristic-scale coupling linking $\mathrm{Re}\mathcal{R}(p^n, q^n)$ to the
  $(\tau_1, \tau_2)$-deformed integer $[n]_{\tau_1, \tau_2} = \sum_{j=0}^{n-1} \tau_1^{n-1-j}
  \tau_2^j$. -/
  R_pow_eq_pqNumber :
    ∀ n : ℕ, (R ((p : ℂ) ^ n, (q : ℂ) ^ n)).re = ∑ j ∈ Finset.range n, τ₁ ^ (n - 1 - j) * τ₂ ^ j

/-- Strict positivity of `S.p` for any `S : RpqSystem`. -/
lemma RpqSystem.hp_pos (S : RpqSystem) : 0 < S.p :=
  S.hq_pos.trans S.hq_lt_p

/-- Strict upper bound `S.q < 1` for any `S : RpqSystem`. -/
lemma RpqSystem.hq_lt_one (S : RpqSystem) : S.q < 1 :=
  S.hq_lt_p.trans_le S.hp_le_one

/-- Distinctness `S.p ≠ S.q` for any `S : RpqSystem`. -/
lemma RpqSystem.p_ne_q (S : RpqSystem) : S.p ≠ S.q :=
  S.hq_lt_p.ne'

/-- The $\mathcal{R}(p, q)$-number $[n]_{\mathcal{R}(p,q)} = \mathrm{Re}\mathcal{R}(p^n, q^n)$
for $n \in \mathbb{N}$ (with $[0]_{\mathcal{R}(p,q)} = \mathrm{Re}\mathcal{R}(1,1) = 0$). -/
noncomputable def rpqNumber (S : RpqSystem) (n : ℕ) : ℝ :=
  (S.R ((S.p : ℂ) ^ n, (S.q : ℂ) ^ n)).re

/-- Unfolding formula for `rpqNumber`. -/
lemma rpqNumber_def (S : RpqSystem) (n : ℕ) :
    rpqNumber S n = (S.R ((S.p : ℂ) ^ n, (S.q : ℂ) ^ n)).re :=
  rfl

@[simp]
lemma rpqNumber_zero (S : RpqSystem) : rpqNumber S 0 = 0 := by
  simp [rpqNumber_def, S.R_one_one]

/-- Positivity of $[n]_{\mathcal{R}(p,q)}$ for $n \ge 1$. -/
lemma rpqNumber_pos (S : RpqSystem) {n : ℕ} (hn : 1 ≤ n) : 0 < rpqNumber S n :=
  S.R_pow_pos n hn

/-- Nonvanishing of $[n]_{\mathcal{R}(p,q)}$ for $n \ge 1$. -/
lemma rpqNumber_ne_zero (S : RpqSystem) {n : ℕ} (hn : 1 ≤ n) : rpqNumber S n ≠ 0 :=
  (rpqNumber_pos S hn).ne'

/-- Complex $\mathcal{R}(p, q)$-number matching $\mathcal{R}(p^n, q^n)$ in $\mathbb{C}$. -/
lemma complex_rpqNumber_eq (S : RpqSystem) (n : ℕ) :
    S.R ((S.p : ℂ) ^ n, (S.q : ℂ) ^ n) = (rpqNumber S n : ℂ) := by
  cases n with
  | zero => simp [S.R_one_one]
  | succ n =>
    apply Complex.ext
    · rfl
    · simp [S.R_pow_im (n + 1) (Nat.succ_pos n)]

/-- The $\mathcal{R}(p, q)$-factorial $[n]!_{\mathcal{R}(p,q)}$, defined as $1$ for $n = 0$ and
$\prod_{j=1}^n [j]_{\mathcal{R}(p,q)}$ for $n \ge 1$. -/
noncomputable def rpqFactorial (S : RpqSystem) : ℕ → ℝ
  | 0 => 1
  | n + 1 => rpqFactorial S n * rpqNumber S (n + 1)

/-- Product formula for `rpqFactorial`. -/
lemma rpqFactorial_def (S : RpqSystem) :
    ∀ n, rpqFactorial S n = ∏ j ∈ Finset.Icc 1 n, rpqNumber S j
  | 0 => by simp [rpqFactorial]
  | n + 1 => by
    rw [rpqFactorial, rpqFactorial_def S n, Finset.prod_Icc_succ_top (Nat.succ_pos n)]

@[simp]
lemma rpqFactorial_zero (S : RpqSystem) : rpqFactorial S 0 = 1 :=
  rfl

lemma rpqFactorial_succ (S : RpqSystem) (n : ℕ) :
    rpqFactorial S (n + 1) = rpqFactorial S n * rpqNumber S (n + 1) :=
  rfl

/-- Positivity of $[n]!_{\mathcal{R}(p,q)}$ for all $n \in \mathbb{N}$. -/
lemma rpqFactorial_pos (S : RpqSystem) (n : ℕ) : 0 < rpqFactorial S n := by
  induction n with
  | zero => simp
  | succ n ih => exact mul_pos ih (rpqNumber_pos S (Nat.succ_pos n))

/-- Nonvanishing of $[n]!_{\mathcal{R}(p,q)}$ for all $n \in \mathbb{N}$. -/
lemma rpqFactorial_ne_zero (S : RpqSystem) (n : ℕ) : rpqFactorial S n ≠ 0 :=
  (rpqFactorial_pos S n).ne'

/-- The $\mathcal{R}(p, q)$-binomial coefficient $\binom{m}{n}_{\mathcal{R}(p,q)}$, defined as
$[m]!_{\mathcal{R}(p,q)} / ([n]!_{\mathcal{R}(p,q)} [m - n]!_{\mathcal{R}(p,q)})$ for $n \le m$
and $0$ for $m < n$. -/
noncomputable def rpqBinom (S : RpqSystem) (m n : ℕ) : ℝ :=
  if n ≤ m then rpqFactorial S m / (rpqFactorial S n * rpqFactorial S (m - n)) else 0

/-- Unfolding formula for `rpqBinom`. -/
lemma rpqBinom_def (S : RpqSystem) (m n : ℕ) :
    rpqBinom S m n =
      if n ≤ m then rpqFactorial S m / (rpqFactorial S n * rpqFactorial S (m - n)) else 0 :=
  rfl

/-- Formula for `rpqBinom S m n` when $n \le m$. -/
lemma rpqBinom_of_le (S : RpqSystem) {m n : ℕ} (h : n ≤ m) :
    rpqBinom S m n = rpqFactorial S m / (rpqFactorial S n * rpqFactorial S (m - n)) :=
  ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot

/-- Above-diagonal vanishing of `rpqBinom`. -/
lemma rpqBinom_eq_zero_of_lt (S : RpqSystem) {m n : ℕ} (h : m < n) : rpqBinom S m n = 0 :=
  ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr h)

@[simp]
lemma rpqBinom_zero_right (S : RpqSystem) (m : ℕ) : rpqBinom S m 0 = 1 := by
  rw [rpqBinom_of_le S (Nat.zero_le m), rpqFactorial_zero, one_mul, Nat.sub_zero,
    div_self (rpqFactorial_ne_zero S m)]

@[simp]
lemma rpqBinom_self (S : RpqSystem) (m : ℕ) : rpqBinom S m m = 1 := by
  rw [rpqBinom_of_le S le_rfl, Nat.sub_self, rpqFactorial_zero, mul_one,
    div_self (rpqFactorial_ne_zero S m)]

/-- Positivity of $\binom{m}{n}_{\mathcal{R}(p,q)}$ for $n \le m$. -/
lemma rpqBinom_pos (S : RpqSystem) {m n : ℕ} (h : n ≤ m) : 0 < rpqBinom S m n := by
  rw [rpqBinom_of_le S h]
  exact div_pos (rpqFactorial_pos S m)
    (mul_pos (rpqFactorial_pos S n) (rpqFactorial_pos S (m - n)))

/-- Nonvanishing of $\binom{m}{n}_{\mathcal{R}(p,q)}$ for $n \le m$. -/
lemma rpqBinom_ne_zero (S : RpqSystem) {m n : ℕ} (h : n ≤ m) : rpqBinom S m n ≠ 0 :=
  (rpqBinom_pos S h).ne'

/-- Symmetry $\binom{m}{m - n}_{\mathcal{R}(p,q)} = \binom{m}{n}_{\mathcal{R}(p,q)}$ for
$n \le m$. -/
lemma rpqBinom_symm (S : RpqSystem) {m n : ℕ} (h : n ≤ m) :
    rpqBinom S m (m - n) = rpqBinom S m n := by
  rw [rpqBinom_of_le S (Nat.sub_le m n), rpqBinom_of_le S h, Nat.sub_sub_self h, mul_comm]

/-- Ratio identity $\binom{k+1}{n}_{\mathcal{R}(p,q)} = \frac{[k+1]}{[n]} \binom{k}{n-1}$ for
$1 \le n \le k + 1$ (used in Section 3.1 of the paper). -/
lemma rpqBinom_succ_succ_ratio (S : RpqSystem) {k n : ℕ} (hn : 1 ≤ n) (hnk : n ≤ k + 1) :
    rpqBinom S (k + 1) n = (rpqNumber S (k + 1) / rpqNumber S n) * rpqBinom S k (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel]
  have hmk : m ≤ k := Nat.le_of_succ_le_succ hnk
  rw [rpqBinom_of_le S hnk, rpqBinom_of_le S hmk, Nat.succ_sub_succ_eq_sub,
    rpqFactorial_succ S k, rpqFactorial_succ S m]
  have h1 : rpqFactorial S m ≠ 0 := rpqFactorial_ne_zero S m
  have h2 : rpqNumber S (m + 1) ≠ 0 := rpqNumber_ne_zero S (Nat.succ_pos m)
  have h3 : rpqFactorial S (k - m) ≠ 0 := rpqFactorial_ne_zero S (k - m)
  field_simp

/-- The falling $\mathcal{R}(p, q)$-factorial $[x]_{i, \mathcal{R}(p,q)} = \prod_{j=0}^{i-1}
[x - j]_{\mathcal{R}(p,q)}$ (evaluated to $0$ if $x < i$). -/
noncomputable def rpqDescFactorial (S : RpqSystem) (x i : ℕ) : ℝ :=
  ∏ j ∈ Finset.range i, rpqNumber S (x - j)

/-- Unfolding formula for `rpqDescFactorial`. -/
lemma rpqDescFactorial_def (S : RpqSystem) (x i : ℕ) :
    rpqDescFactorial S x i = ∏ j ∈ Finset.range i, rpqNumber S (x - j) :=
  rfl

@[simp]
lemma rpqDescFactorial_zero (S : RpqSystem) (x : ℕ) : rpqDescFactorial S x 0 = 1 := by
  simp [rpqDescFactorial]

lemma rpqDescFactorial_one (S : RpqSystem) (x : ℕ) : rpqDescFactorial S x 1 = rpqNumber S x := by
  simp [rpqDescFactorial]

/-- Vanishing of $[x]_{i, \mathcal{R}(p,q)}$ when $x < i$. -/
lemma rpqDescFactorial_eq_zero_of_lt (S : RpqSystem) {x i : ℕ} (h : x < i) :
    rpqDescFactorial S x i = 0 := by
  rw [rpqDescFactorial_def]
  exact Finset.prod_eq_zero (Finset.mem_range.mpr h) (by simp)

/-- Bridge identity $[x]_{i, \mathcal{R}(p,q)} = [i]!_{\mathcal{R}(p,q)}
\binom{x}{x - i}_{\mathcal{R}(p,q)}$ for $i \le x$. -/
lemma rpqDescFactorial_eq_factorial_mul_binom (S : RpqSystem) {x i : ℕ} (h : i ≤ x) :
    rpqDescFactorial S x i = rpqFactorial S i * rpqBinom S x (x - i) := by
  induction i generalizing x with
  | zero => simp
  | succ i ih =>
    have hix : i ≤ x := Nat.le_of_succ_le h
    rw [rpqDescFactorial_def, Finset.prod_range_succ, ← rpqDescFactorial_def, ih hix,
      rpqFactorial_succ S i]
    rw [rpqBinom_of_le S (Nat.sub_le x i), rpqBinom_of_le S (Nat.sub_le x (i + 1)),
      Nat.sub_sub_self hix, Nat.sub_sub_self h]
    have hsub : x - i = (x - (i + 1)) + 1 := by omega
    rw [hsub, rpqFactorial_succ S (x - (i + 1)), rpqFactorial_succ S i]
    have hfi : rpqFactorial S i ≠ 0 := rpqFactorial_ne_zero S i
    have hfn : rpqFactorial S (x - (i + 1)) ≠ 0 := rpqFactorial_ne_zero S (x - (i + 1))
    have hnum : rpqNumber S (x - (i + 1) + 1) ≠ 0 := rpqNumber_ne_zero S (by omega)
    have hi1 : rpqNumber S (i + 1) ≠ 0 := rpqNumber_ne_zero S (Nat.succ_pos i)
    field_simp

/-- Fixed-$\mathcal{R}$ dual number $[n]_{\mathcal{R}(p^{-1}, q^{-1})} =
\mathrm{Re}\mathcal{R}(p^{-n}, q^{-n})$ obtained by evaluating $\mathcal{R}$ directly
at $(p^{-n}, q^{-n})$. -/
noncomputable def rpqFixedDualNumber (S : RpqSystem) (n : ℕ) : ℝ :=
  (S.R ((S.p : ℂ) ^ (-(n : ℤ)), (S.q : ℂ) ^ (-(n : ℤ)))).re

/-- Fixed-$\mathcal{R}$ dual factorial $[n]!_{\mathcal{R}(p^{-1}, q^{-1})}$. -/
noncomputable def rpqFixedDualFactorial (S : RpqSystem) : ℕ → ℝ
  | 0 => 1
  | n + 1 => rpqFixedDualFactorial S n * rpqFixedDualNumber S (n + 1)

/-- Fixed-$\mathcal{R}$ dual binomial coefficient $\binom{m}{n}_{\mathcal{R}(p^{-1}, q^{-1})}$. -/
noncomputable def rpqFixedDualBinom (S : RpqSystem) (m n : ℕ) : ℝ :=
  if n ≤ m then
    rpqFixedDualFactorial S m / (rpqFixedDualFactorial S n * rpqFixedDualFactorial S (m - n))
  else 0

end RpqSystemDef

section PqNumbersAndBridges

/-- The twin-basic $(p, q)$-number $[n]_{p, q} = \sum_{j=0}^{n-1} p^{n-1-j} q^j$ (polynomial form
agreeing with $(p^n - q^n)/(p - q)$ whenever $p \ne q$). -/
def pqNumber (p q : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, p ^ (n - 1 - j) * q ^ j

lemma pqNumber_def (p q : ℝ) (n : ℕ) :
    pqNumber p q n = ∑ j ∈ Finset.range n, p ^ (n - 1 - j) * q ^ j :=
  rfl

/-- For any `S : RpqSystem`, the $\mathcal{R}(p, q)$-number $[n]_{\mathcal{R}(p,q)}$ equals
`pqNumber S.τ₁ S.τ₂ n`. -/
lemma rpqNumber_eq_pqNumber (S : RpqSystem) (n : ℕ) :
    rpqNumber S n = pqNumber S.τ₁ S.τ₂ n :=
  S.R_pow_eq_pqNumber n

@[simp]
lemma pqNumber_zero (p q : ℝ) : pqNumber p q 0 = 0 := by
  simp [pqNumber]

@[simp]
lemma pqNumber_one (p q : ℝ) : pqNumber p q 1 = 1 := by
  simp [pqNumber]

/-- Step recurrence $[n+1]_{p,q} = p^n + q [n]_{p,q}$. -/
lemma pqNumber_succ (p q : ℝ) (n : ℕ) :
    pqNumber p q (n + 1) = p ^ n + q * pqNumber p q n := by
  rw [pqNumber, Finset.sum_range_succ', Nat.sub_zero, pow_zero, mul_one, add_comm]
  congr 1
  rw [pqNumber, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_lt : j < n := Finset.mem_range.mp hj
  have hsub : n + 1 - 1 - (j + 1) = n - 1 - j := by omega
  rw [hsub, pow_succ', mul_left_comm]

/-- Alternate step recurrence $[n+1]_{p,q} = p [n]_{p,q} + q^n$. -/
lemma pqNumber_succ' (p q : ℝ) (n : ℕ) :
    pqNumber p q (n + 1) = p * pqNumber p q n + q ^ n := by
  rw [pqNumber, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
  congr 1
  rw [pqNumber, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_lt : j < n := Finset.mem_range.mp hj
  have hsub : n - j = (n - 1 - j) + 1 := by omega
  rw [hsub, pow_succ', mul_assoc]

/-- Difference identity $(p - q)[n]_{p, q} = p^n - q^n$. -/
lemma sub_mul_pqNumber (p q : ℝ) (n : ℕ) :
    (p - q) * pqNumber p q n = p ^ n - q ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pqNumber_succ, mul_add, ← mul_assoc, mul_comm (p - q) q, mul_assoc, ih]
    ring

/-- Quotient form $[n]_{p,q} = (p^n - q^n)/(p - q)$ when $p \ne q$. -/
lemma pqNumber_eq_div {p q : ℝ} (hpq : p ≠ q) (n : ℕ) :
    pqNumber p q n = (p ^ n - q ^ n) / (p - q) :=
  eq_div_of_mul_eq (sub_ne_zero.mpr hpq) (by rw [mul_comm, sub_mul_pqNumber])

/-- Bridge to PaperLib `QAnalogue.qInt`: $[n]_{p,q} = p^{n-1} [n]_{q/p}$ for $p \ne 0$ and
$n \ge 1$. -/
lemma pqNumber_eq_pow_mul_qInt {p : ℝ} (hp : p ≠ 0) (q : ℝ) :
    ∀ n : ℕ, 1 ≤ n → pqNumber p q n = p ^ (n - 1) * QAnalogue.qInt (q / p) n
  | 0, h => absurd h (by omega)
  | 1, _ => by simp [QAnalogue.qInt_one_right]
  | n + 2, _ => by
    have ih := pqNumber_eq_pow_mul_qInt hp q (n + 1) (Nat.succ_pos n)
    rw [pqNumber_succ, ih, Nat.add_sub_cancel, show n + 2 - 1 = n + 1 from rfl,
      QAnalogue.qInt_succ' (q / p) (n + 1)]
    calc
      p ^ (n + 1) + q * (p ^ n * QAnalogue.qInt (q / p) (n + 1))
        = p ^ n * (p + q * QAnalogue.qInt (q / p) (n + 1)) := by rw [pow_succ]; ring
      _ = p ^ n * (p * (1 + (q / p) * QAnalogue.qInt (q / p) (n + 1))) := by
          congr 1; field_simp [hp]
      _ = p ^ (n + 1) * (1 + (q / p) * QAnalogue.qInt (q / p) (n + 1)) := by
          rw [pow_succ]; ring

/-- Specialization at $p = 1$: $[n]_{1, q} = [n]_q$. -/
@[simp]
lemma pqNumber_one_left (q : ℝ) (n : ℕ) : pqNumber 1 q n = QAnalogue.qInt q n := by
  simp [pqNumber, QAnalogue.qInt_def]

/-- Positivity of $[n]_{p,q}$ for $0 < p$, $0 \le q$, and $n \ge 1$. -/
lemma pqNumber_pos {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) {n : ℕ} (hn : 1 ≤ n) :
    0 < pqNumber p q n := by
  rw [pqNumber_eq_pow_mul_qInt hp.ne' q n hn]
  exact mul_pos (pow_pos hp _) (QCalculus.qInt_pos (div_nonneg hq hp.le) hn)

/-- Inversion scaling $[n]_{p^{-1}, q^{-1}} = (p q)^{-(n-1)} [n]_{p,q}$ for $p \ne 0$ and
$q \ne 0$. -/
lemma pqNumber_inv {p q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) (n : ℕ) :
    pqNumber p⁻¹ q⁻¹ n = (p * q)⁻¹ ^ (n - 1) * pqNumber p q n := by
  rw [pqNumber_def, pqNumber_def, Finset.mul_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_lt : j < n := Finset.mem_range.mp hj
  have hj_le : j ≤ n - 1 := Nat.le_pred_of_lt hj_lt
  have hsum : (n - 1 - j) + j = n - 1 := Nat.sub_add_cancel hj_le
  have hsub2 : n - 1 - (n - 1 - j) = j := by omega
  have hsub3 : (n - 1 - j + j - j) = n - 1 - j := Nat.add_sub_cancel _ _
  rw [hsub2, ← hsum, hsub3, mul_inv, mul_pow, pow_add, pow_add]
  have hp1 : p⁻¹ ^ (n - 1 - j) * p ^ (n - 1 - j) = 1 := by
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hp)]
  have hq1 : q⁻¹ ^ j * q ^ j = 1 := by
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hq)]
  calc
    p⁻¹ ^ j * q⁻¹ ^ (n - 1 - j)
      = (1 * p⁻¹ ^ j) * (q⁻¹ ^ (n - 1 - j) * 1) := by ring
    _ = ((p⁻¹ ^ (n - 1 - j) * p ^ (n - 1 - j)) * p⁻¹ ^ j) *
          (q⁻¹ ^ (n - 1 - j) * (q⁻¹ ^ j * q ^ j)) := by rw [hp1, hq1]
    _ = p⁻¹ ^ (n - 1 - j) * p⁻¹ ^ j * (q⁻¹ ^ (n - 1 - j) * q⁻¹ ^ j) *
          (p ^ (n - 1 - j) * q ^ j) := by ring

/-- The $(p, q)$-factorial $[n]!_{p,q} = \prod_{j=1}^n [j]_{p,q}$. -/
def pqFactorial (p q : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => pqFactorial p q n * pqNumber p q (n + 1)

@[simp]
lemma pqFactorial_zero (p q : ℝ) : pqFactorial p q 0 = 1 :=
  rfl

lemma pqFactorial_succ (p q : ℝ) (n : ℕ) :
    pqFactorial p q (n + 1) = pqFactorial p q n * pqNumber p q (n + 1) :=
  rfl

/-- Bridge to PaperLib `QAnalogue.qFactorial`: $[n]!_{p, q} = p^{\binom{n}{2}} [n]_{q/p}!$
for $p \ne 0$. -/
lemma pqFactorial_eq_pow_mul_qFactorial {p : ℝ} (hp : p ≠ 0) (q : ℝ) :
    ∀ n : ℕ, pqFactorial p q n = p ^ (n.choose 2) * QAnalogue.qFactorial (q / p) n
  | 0 => by simp
  | n + 1 => by
    rw [pqFactorial_succ, pqFactorial_eq_pow_mul_qFactorial hp q n,
      pqNumber_eq_pow_mul_qInt hp q (n + 1) (Nat.succ_pos n), QAnalogue.qFactorial_succ,
      Nat.add_sub_cancel, Nat.choose_succ_succ, Nat.choose_one_right, pow_add]
    ring

@[simp]
lemma pqFactorial_one_left (q : ℝ) (n : ℕ) : pqFactorial 1 q n = QAnalogue.qFactorial q n := by
  simpa using pqFactorial_eq_pow_mul_qFactorial one_ne_zero q n

/-- Positivity of $[n]!_{p,q}$ for $0 < p$ and $0 \le q$. -/
lemma pqFactorial_pos {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (n : ℕ) : 0 < pqFactorial p q n := by
  induction n with
  | zero => simp
  | succ n ih => exact mul_pos ih (pqNumber_pos hp hq (Nat.succ_pos n))

/-- Inversion scaling $[n]!_{p^{-1}, q^{-1}} = (p q)^{-\binom{n}{2}} [n]!_{p, q}$. -/
lemma pqFactorial_inv {p q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) :
    ∀ n : ℕ, pqFactorial p⁻¹ q⁻¹ n = (p * q)⁻¹ ^ (n.choose 2) * pqFactorial p q n
  | 0 => by simp
  | n + 1 => by
    rw [pqFactorial_succ, pqFactorial_inv hp hq n, pqNumber_inv hp hq (n + 1),
      Nat.add_sub_cancel, pqFactorial_succ, Nat.choose_succ_succ, Nat.choose_one_right, pow_add]
    ring

/-- The $(p, q)$-binomial coefficient $\binom{m}{n}_{p, q}$, defined over $\mathbb{R}$ by the
$(p, q)$-Pascal recurrence so it agrees with $[m]!_{p,q}/([n]!_{p,q}[m-n]!_{p,q})$ wherever
denominators are nonzero and equals $0$ for $m < n$. -/
def pqBinom (p q : ℝ) : ℕ → ℕ → ℝ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | m + 1, n + 1 => p ^ (m - n) * pqBinom p q m n + q ^ (n + 1) * pqBinom p q m (n + 1)

@[simp]
lemma pqBinom_zero_right (p q : ℝ) (m : ℕ) : pqBinom p q m 0 = 1 := by
  cases m <;> rfl

@[simp]
lemma pqBinom_zero_left_succ (p q : ℝ) (n : ℕ) : pqBinom p q 0 (n + 1) = 0 :=
  rfl

lemma pqBinom_succ_succ (p q : ℝ) (m n : ℕ) :
    pqBinom p q (m + 1) (n + 1) =
      p ^ (m - n) * pqBinom p q m n + q ^ (n + 1) * pqBinom p q m (n + 1) :=
  rfl

/-- Above-diagonal vanishing $\binom{m}{n}_{p, q} = 0$ for $m < n$. -/
lemma pqBinom_eq_zero_of_lt (p q : ℝ) {m n : ℕ} (h : m < n) : pqBinom p q m n = 0 := by
  induction m generalizing n with
  | zero =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h)
    rfl
  | succ m ih =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt h))
    have hmn : m < n := Nat.lt_of_succ_lt_succ h
    rw [pqBinom_succ_succ, ih hmn, ih (Nat.lt_succ_of_lt hmn), mul_zero, mul_zero, add_zero]

@[simp]
lemma pqBinom_self (p q : ℝ) (m : ℕ) : pqBinom p q m m = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pqBinom_succ_succ, Nat.sub_self, pow_zero, one_mul,
      pqBinom_eq_zero_of_lt p q (Nat.lt_succ_self m), mul_zero, add_zero, ih]

/-- Bridge to PaperLib `qBinom` (and `QAnalogue.qBinom`):
$\binom{m}{n}_{p, q} = p^{n(m - n)} \binom{m}{n}_{q/p}$ for $p \ne 0$. -/
lemma pqBinom_eq_pow_mul_qBinom {p : ℝ} (hp : p ≠ 0) (q : ℝ) :
    ∀ m n : ℕ, pqBinom p q m n = p ^ (n * (m - n)) * qBinom (q / p) m n
  | m, 0 => by simp
  | 0, n + 1 => by simp
  | m + 1, n + 1 => by
    have ih1 := pqBinom_eq_pow_mul_qBinom hp q m n
    have ih2 := pqBinom_eq_pow_mul_qBinom hp q m (n + 1)
    rw [pqBinom_succ_succ, ih1, ih2, qBinom_succ_succ]
    rcases lt_or_ge m n with hlt | hle
    · rw [qBinom_eq_zero_of_lt (q / p) hlt, qBinom_eq_zero_of_lt (q / p) (Nat.lt_succ_of_lt hlt)]
      simp
    · rcases eq_or_lt_of_le hle with rfl | hlt
      · simp [qBinom_eq_zero_of_lt (q / p) (Nat.lt_succ_self _), qBinom_self]
      · have hs : m + 1 - (n + 1) = m - n := Nat.succ_sub_succ_eq_sub m n
        have h1 : (n + 1) * (m - n) = (m - n) + n * (m - n) := by
          rw [Nat.succ_mul, add_comm]
        have h2 : (n + 1) * (m - n) = (n + 1) + (n + 1) * (m - (n + 1)) := by
          have hstep : m - n = 1 + (m - (n + 1)) := by omega
          conv_lhs => rw [hstep, mul_add, mul_one]
        have hq : q ^ (n + 1) = p ^ (n + 1) * (q / p) ^ (n + 1) := by
          rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero _ hp)]
        rw [hs]
        calc
          p ^ (m - n) * (p ^ (n * (m - n)) * qBinom (q / p) m n) +
              q ^ (n + 1) * (p ^ ((n + 1) * (m - (n + 1))) * qBinom (q / p) m (n + 1))
            = p ^ ((m - n) + n * (m - n)) * qBinom (q / p) m n +
                p ^ ((n + 1) + (n + 1) * (m - (n + 1))) *
                  ((q / p) ^ (n + 1) * qBinom (q / p) m (n + 1)) := by
                rw [hq, pow_add, pow_add]; ring
          _ = p ^ ((n + 1) * (m - n)) *
                ((q / p) ^ (n + 1) * qBinom (q / p) m (n + 1) + qBinom (q / p) m n) := by
                rw [← h1, ← h2]; ring

/-- Bridge between `qBinom q m n` and `QAnalogue.qBinom q m n`. -/
lemma qBinom_eq_qAnalogue_qBinom (q : ℝ) :
    ∀ m n : ℕ, qBinom q m n = QAnalogue.qBinom q m n
  | _, 0 => by simp
  | 0, _ + 1 => by simp
  | m + 1, n + 1 => by
    rw [qBinom_succ_succ, QAnalogue.qBinom_succ_succ, qBinom_eq_qAnalogue_qBinom q m (n + 1),
      qBinom_eq_qAnalogue_qBinom q m n]

private lemma choose_two_decomp {m n : ℕ} (h : n ≤ m) :
    m.choose 2 = n * (m - n) + n.choose 2 + (m - n).choose 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hnm : n ≤ m := Nat.le_of_succ_le h
    have hm_sub : m - n = (m - (n + 1)) + 1 := by omega
    have hstep1 : (m - n).choose 2 = (m - (n + 1)).choose 2 + (m - (n + 1)) := by
      rw [hm_sub, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    have hstep2 : (n + 1).choose 2 = n.choose 2 + n := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    have ih' := ih hnm
    have hmul : (n + 1) * (m - (n + 1)) + n = n * (m - n) + (m - (n + 1)) := by
      rw [hm_sub]; ring
    omega

/-- Factorial ratio formula $\binom{m}{n}_{p, q} [n]!_{p,q} [m - n]!_{p,q} = [m]!_{p,q}$ for
$n \le m$ and $p \ne 0$. -/
lemma pqBinom_mul_pqFactorial {p : ℝ} (hp : p ≠ 0) (q : ℝ) {m n : ℕ} (h : n ≤ m) :
    pqBinom p q m n * (pqFactorial p q n * pqFactorial p q (m - n)) = pqFactorial p q m := by
  rw [pqBinom_eq_pow_mul_qBinom hp q m n, pqFactorial_eq_pow_mul_qFactorial hp q n,
    pqFactorial_eq_pow_mul_qFactorial hp q (m - n), pqFactorial_eq_pow_mul_qFactorial hp q m,
    qBinom_eq_qAnalogue_qBinom]
  have hqfac := QAnalogue.qBinom_mul_qFactorial (q / p) h
  have hcho : m.choose 2 = n * (m - n) + n.choose 2 + (m - n).choose 2 := choose_two_decomp h
  calc
    p ^ (n * (m - n)) * QAnalogue.qBinom (q / p) m n *
        (p ^ (n.choose 2) * QAnalogue.qFactorial (q / p) n *
          (p ^ ((m - n).choose 2) * QAnalogue.qFactorial (q / p) (m - n)))
      = (p ^ (n * (m - n)) * p ^ (n.choose 2) * p ^ ((m - n).choose 2)) *
          (QAnalogue.qBinom (q / p) m n *
            (QAnalogue.qFactorial (q / p) n * QAnalogue.qFactorial (q / p) (m - n))) := by ring
    _ = p ^ (n * (m - n) + n.choose 2 + (m - n).choose 2) * QAnalogue.qFactorial (q / p) m := by
        rw [hqfac, pow_add, pow_add]
    _ = p ^ (m.choose 2) * QAnalogue.qFactorial (q / p) m := by rw [hcho]

/-- Quotient formula $\binom{m}{n}_{p, q} = \frac{[m]!_{p,q}}{[n]!_{p,q} [m - n]!_{p,q}}$
for $0 < p$, $0 \le q$, and $n \le m$. -/
lemma pqBinom_eq_factorial_div {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) {m n : ℕ} (h : n ≤ m) :
    pqBinom p q m n = pqFactorial p q m / (pqFactorial p q n * pqFactorial p q (m - n)) := by
  exact eq_div_of_mul_eq
    (mul_ne_zero (pqFactorial_pos hp hq n).ne' (pqFactorial_pos hp hq (m - n)).ne')
    (pqBinom_mul_pqFactorial hp.ne' q h)

/-- Reflection symmetry $\binom{m}{m - n}_{p, q} = \binom{m}{n}_{p, q}$ for $n \le m$ and
$0 < p$, $0 \le q$. -/
lemma pqBinom_symm {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) {m n : ℕ} (h : n ≤ m) :
    pqBinom p q m (m - n) = pqBinom p q m n := by
  rw [pqBinom_eq_factorial_div hp hq (Nat.sub_le m n), pqBinom_eq_factorial_div hp hq h,
    Nat.sub_sub_self h, mul_comm]

/-- Positivity of $\binom{m}{n}_{p, q}$ for $0 < p$, $0 \le q$, and $n \le m$. -/
lemma pqBinom_pos {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) {m n : ℕ} (h : n ≤ m) :
    0 < pqBinom p q m n := by
  rw [pqBinom_eq_factorial_div hp hq h]
  exact div_pos (pqFactorial_pos hp hq m)
    (mul_pos (pqFactorial_pos hp hq n) (pqFactorial_pos hp hq (m - n)))

/-- Inversion identity (Eqs. (460), (655), (876) of `arXiv:2305.18194v1`):
$(p q)^{-n(m - n)} \binom{m}{n}_{p, q} = \binom{m}{n}_{p^{-1}, q^{-1}}$ for $0 < p, q$ and
$n \le m$. -/
theorem pqBinom_inv {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {m n : ℕ} (h : n ≤ m) :
    (p * q)⁻¹ ^ (n * (m - n)) * pqBinom p q m n = pqBinom p⁻¹ q⁻¹ m n := by
  rw [pqBinom_eq_factorial_div (inv_pos.mpr hp) (inv_pos.mpr hq).le h,
    pqBinom_eq_factorial_div hp hq.le h,
    pqFactorial_inv hp.ne' hq.ne' m, pqFactorial_inv hp.ne' hq.ne' n,
    pqFactorial_inv hp.ne' hq.ne' (m - n)]
  have hcho : m.choose 2 = n * (m - n) + n.choose 2 + (m - n).choose 2 := choose_two_decomp h
  rw [hcho, pow_add, pow_add]
  have hpq : (p * q)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero hp.ne' hq.ne')
  have hfn : pqFactorial p q n ≠ 0 := (pqFactorial_pos hp hq.le n).ne'
  have hfm : pqFactorial p q (m - n) ≠ 0 := (pqFactorial_pos hp hq.le (m - n)).ne'
  field_simp

/-- Falling $(p, q)$-factorial $[x]_{i, p, q} = \prod_{j=0}^{i-1} [x - j]_{p, q}$. -/
def pqDescFactorial (p q : ℝ) (x i : ℕ) : ℝ :=
  ∏ j ∈ Finset.range i, pqNumber p q (x - j)

@[simp]
lemma pqDescFactorial_zero (p q : ℝ) (x : ℕ) : pqDescFactorial p q x 0 = 1 := by
  simp [pqDescFactorial]

lemma pqDescFactorial_one (p q : ℝ) (x : ℕ) : pqDescFactorial p q x 1 = pqNumber p q x := by
  simp [pqDescFactorial]

lemma pqDescFactorial_two (p q : ℝ) (x : ℕ) :
    pqDescFactorial p q x 2 = pqNumber p q x * pqNumber p q (x - 1) := by
  simp [pqDescFactorial, Finset.prod_range_succ]

end PqNumbersAndBridges

section ConcreteSystems

/-- Helper proving Laurent series convergence of `(u - v) / c` on all of `ℂ × ℂ`. -/
private lemma hasSum_linear_laurent (c : ℂ) (u v : ℂ) :
    HasSum
      (fun st : ℤ × ℤ ↦
        if (0 : ℤ) ≤ st.1 ∧ (0 : ℤ) ≤ st.2 then
          (if st = (1, 0) then c⁻¹ else if st = (0, 1) then -c⁻¹ else 0) * u ^ st.1 * v ^ st.2
        else 0)
      ((u - v) / c) := by
  let S : Finset (ℤ × ℤ) := {(1, 0), (0, 1)}
  have hsum :
      (∑ st ∈ S,
        if (0 : ℤ) ≤ st.1 ∧ (0 : ℤ) ≤ st.2 then
          (if st = (1, 0) then c⁻¹ else if st = (0, 1) then -c⁻¹ else 0) * u ^ st.1 * v ^ st.2
        else 0) = (u - v) / c := by
    have hne : ((1 : ℤ), (0 : ℤ)) ∉ ({((0 : ℤ), (1 : ℤ))} : Finset (ℤ × ℤ)) := by decide
    simp only [S, Finset.sum_insert hne, Finset.sum_singleton]
    norm_num
    ring
  rw [← hsum]
  refine hasSum_sum_of_ne_finset_zero fun st hst ↦ ?_
  have h1 : st ≠ (1, 0) := fun h ↦ hst (by simp [S, h])
  have h2 : st ≠ (0, 1) := fun h ↦ hst (by simp [S, h])
  split_ifs <;> simp_all

/-- The **Jagannathan--Srinivasa** $(p, q)$-deformation system (Remark 2.3(a), Section 3.2(b),
Section 4.2 of `arXiv:2305.18194v1`), given by
$\mathcal{R}(u, v) = (u - v) / (p - q)$ with $\tau_1 = p$ and $\tau_2 = q$. -/
noncomputable def jsRpqSystem (p q : ℝ) (hq_pos : 0 < q) (hq_lt_p : q < p) (hp_le : p ≤ 1) :
    RpqSystem where
  p := p
  q := q
  hq_pos := hq_pos
  hq_lt_p := hq_lt_p
  hp_le_one := hp_le
  τ₁ := p
  τ₂ := q
  hτ₁_pos := hq_pos.trans hq_lt_p
  hτ₂_pos := hq_pos
  laurentOrder := 0
  coeff s t :=
    if (s, t) = (1, 0) then ((p : ℂ) - q)⁻¹
    else if (s, t) = (0, 1) then -((p : ℂ) - q)⁻¹
    else 0
  rad₁ := 2
  rad₂ := 2
  one_lt_rad₁ := one_lt_two
  one_lt_rad₂ := one_lt_two
  R w := (w.1 - w.2) / ((p : ℂ) - q)
  analyticOn := (analyticOnNhd_fst.sub analyticOnNhd_snd).div_const
  hasSum_laurent u v _ _ _ _ := by
    simpa only [Nat.cast_zero, neg_zero] using hasSum_linear_laurent ((p : ℂ) - q) u v
  R_one_one := by simp
  R_pow_im n _ := by
    have hpq : ((p : ℂ) - q) = ((p - q : ℝ) : ℂ) := by push_cast; rfl
    have hnum : ((p : ℂ) ^ n - (q : ℂ) ^ n) = ((p ^ n - q ^ n : ℝ) : ℂ) := by push_cast; rfl
    rw [hnum, hpq, ← Complex.ofReal_div, Complex.ofReal_im]
  R_pow_pos n hn := by
    have hpq : ((p : ℂ) - q) = ((p - q : ℝ) : ℂ) := by push_cast; rfl
    have hnum : ((p : ℂ) ^ n - (q : ℂ) ^ n) = ((p ^ n - q ^ n : ℝ) : ℂ) := by push_cast; rfl
    rw [hnum, hpq, ← Complex.ofReal_div, Complex.ofReal_re]
    exact div_pos (sub_pos.mpr (pow_lt_pow_left₀ hq_lt_p hq_pos.le (Nat.pos_iff_ne_zero.mp hn)))
      (sub_pos.mpr hq_lt_p)
  R_pow_eq_pqNumber n := by
    have hpq : ((p : ℂ) - q) = ((p - q : ℝ) : ℂ) := by push_cast; rfl
    have hnum : ((p : ℂ) ^ n - (q : ℂ) ^ n) = ((p ^ n - q ^ n : ℝ) : ℂ) := by push_cast; rfl
    rw [hnum, hpq, ← Complex.ofReal_div, Complex.ofReal_re, ← pqNumber_eq_div hq_lt_p.ne',
      pqNumber_def]

@[simp]
lemma jsRpqSystem_p (p q : ℝ) (hq_pos : 0 < q) (hq_lt_p : q < p) (hp_le : p ≤ 1) :
    (jsRpqSystem p q hq_pos hq_lt_p hp_le).p = p :=
  rfl

@[simp]
lemma jsRpqSystem_q (p q : ℝ) (hq_pos : 0 < q) (hq_lt_p : q < p) (hp_le : p ≤ 1) :
    (jsRpqSystem p q hq_pos hq_lt_p hp_le).q = q :=
  rfl

@[simp]
lemma jsRpqSystem_tau1 (p q : ℝ) (hq_pos : 0 < q) (hq_lt_p : q < p) (hp_le : p ≤ 1) :
    (jsRpqSystem p q hq_pos hq_lt_p hp_le).τ₁ = p :=
  rfl

@[simp]
lemma jsRpqSystem_tau2 (p q : ℝ) (hq_pos : 0 < q) (hq_lt_p : q < p) (hp_le : p ≤ 1) :
    (jsRpqSystem p q hq_pos hq_lt_p hp_le).τ₂ = q :=
  rfl

/-- Agreement between `rpqNumber (jsRpqSystem ...)` and `pqNumber p q`. -/
lemma rpqNumber_jsRpqSystem (p q : ℝ) (hq_pos : 0 < q) (hq_lt_p : q < p) (hp_le : p ≤ 1)
    (n : ℕ) :
    rpqNumber (jsRpqSystem p q hq_pos hq_lt_p hp_le) n = pqNumber p q n := by
  rw [rpqNumber_def]
  change (((p : ℂ) ^ n - (q : ℂ) ^ n) / ((p : ℂ) - q)).re = pqNumber p q n
  have hcast : (((p : ℂ) ^ n - (q : ℂ) ^ n) / ((p : ℂ) - q)) =
      (((p ^ n - q ^ n) / (p - q) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast, Complex.ofReal_re, pqNumber_eq_div hq_lt_p.ne']

/-- Agreement between `rpqFactorial (jsRpqSystem ...)` and `pqFactorial p q`. -/
lemma rpqFactorial_jsRpqSystem (p q : ℝ) (hq_pos : 0 < q) (hq_lt_p : q < p) (hp_le : p ≤ 1) :
    ∀ n : ℕ, rpqFactorial (jsRpqSystem p q hq_pos hq_lt_p hp_le) n = pqFactorial p q n
  | 0 => rfl
  | n + 1 => by
    rw [rpqFactorial_succ, rpqFactorial_jsRpqSystem p q hq_pos hq_lt_p hp_le n,
      rpqNumber_jsRpqSystem, pqFactorial_succ]

/-- Agreement between `rpqBinom (jsRpqSystem ...)` and `pqBinom p q`. -/
lemma rpqBinom_jsRpqSystem (p q : ℝ) (hq_pos : 0 < q) (hq_lt_p : q < p) (hp_le : p ≤ 1)
    (m n : ℕ) :
    rpqBinom (jsRpqSystem p q hq_pos hq_lt_p hp_le) m n = pqBinom p q m n := by
  rcases le_or_gt n m with hle | hlt
  · rw [rpqBinom_of_le _ hle, rpqFactorial_jsRpqSystem, rpqFactorial_jsRpqSystem,
      rpqFactorial_jsRpqSystem, pqBinom_eq_factorial_div (hq_pos.trans hq_lt_p) hq_pos.le hle]
  · rw [rpqBinom_eq_zero_of_lt _ hlt, pqBinom_eq_zero_of_lt p q hlt]

/-- Agreement between `rpqDescFactorial (jsRpqSystem ...)` and `pqDescFactorial p q`. -/
lemma rpqDescFactorial_jsRpqSystem (p q : ℝ) (hq_pos : 0 < q) (hq_lt_p : q < p) (hp_le : p ≤ 1)
    (x i : ℕ) :
    rpqDescFactorial (jsRpqSystem p q hq_pos hq_lt_p hp_le) x i = pqDescFactorial p q x i := by
  simp only [rpqDescFactorial, pqDescFactorial, rpqNumber_jsRpqSystem]

/-- The **Charalambides** $q$-deformation system ($p = 1$, $0 < q < 1$,
$\mathcal{R}(u, v) = (u - v)/(1 - q)$, $\tau_1 = 1$, $\tau_2 = q$). -/
noncomputable def charalambidesRpqSystem (q : ℝ) (hq_pos : 0 < q) (hq_lt_one : q < 1) :
    RpqSystem :=
  jsRpqSystem 1 q hq_pos hq_lt_one le_rfl

/-- The **Chakrabarti--Jagannathan** $(p, q)$-deformation system (Section 3.2(c) of
`arXiv:2305.18194v1`): $\mathcal{R}(u, v) = \frac{1 - u v}{(p^{-1} - q) u}$, with
$\tau_1 = p^{-1}$, $\tau_2 = q$ and $0 < q < p < 1$ (so $p^{-1} > 1 > q$ and
$\mathcal{R}(p^n, q^n) = \frac{p^{-n} - q^n}{p^{-1} - q} > 0$). -/
noncomputable def cjRpqSystem (p q : ℝ) (hq_pos : 0 < q) (hq_lt_p : q < p) (hp_lt : p < 1) :
    RpqSystem where
  p := p
  q := q
  hq_pos := hq_pos
  hq_lt_p := hq_lt_p
  hp_le_one := hp_lt.le
  τ₁ := p⁻¹
  τ₂ := q
  hτ₁_pos := inv_pos.mpr (hq_pos.trans hq_lt_p)
  hτ₂_pos := hq_pos
  laurentOrder := 1
  coeff s t :=
    if (s, t) = (-1, 0) then ((p⁻¹ - q : ℝ) : ℂ)⁻¹
    else if (s, t) = (0, 1) then -((p⁻¹ - q : ℝ) : ℂ)⁻¹
    else 0
  rad₁ := 2
  rad₂ := 2
  one_lt_rad₁ := one_lt_two
  one_lt_rad₂ := one_lt_two
  R w := (1 - w.1 * w.2) / (((p⁻¹ - q : ℝ) : ℂ) * w.1)
  analyticOn := by
    have hden :
        AnalyticOnNhd ℂ (fun w : ℂ × ℂ ↦ (((p⁻¹ - q : ℝ) : ℂ) * w.1))
          {w : ℂ × ℂ | w.1 ≠ 0 ∧ ‖w.1‖ < 2 ∧ w.2 ≠ 0 ∧ ‖w.2‖ < 2} :=
      analyticOnNhd_const.mul analyticOnNhd_fst
    have hnum :
        AnalyticOnNhd ℂ (fun w : ℂ × ℂ ↦ (1 : ℂ) - w.1 * w.2)
          {w : ℂ × ℂ | w.1 ≠ 0 ∧ ‖w.1‖ < 2 ∧ w.2 ≠ 0 ∧ ‖w.2‖ < 2} :=
      analyticOnNhd_const.sub (analyticOnNhd_fst.mul analyticOnNhd_snd)
    refine hnum.div hden fun w hw ↦ ?_
    have hp_pos : 0 < p := hq_pos.trans hq_lt_p
    have h1 : 1 < p⁻¹ := (one_lt_inv₀ hp_pos).mpr hp_lt
    have hne : p⁻¹ - q ≠ 0 := by linarith [hq_lt_p.trans hp_lt]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hne) hw.1
  hasSum_laurent u v hu _ _ _ := by
    let c : ℂ := ((p⁻¹ - q : ℝ) : ℂ)
    let S : Finset (ℤ × ℤ) := {(-1, 0), (0, 1)}
    have hsum :
        (∑ st ∈ S,
          if (-(1 : ℕ) : ℤ) ≤ st.1 ∧ (-(1 : ℕ) : ℤ) ≤ st.2 then
            (if st = (-1, 0) then c⁻¹ else if st = (0, 1) then -c⁻¹ else 0) *
              u ^ st.1 * v ^ st.2
          else 0) = (1 - u * v) / (c * u) := by
      have hne : ((-1 : ℤ), (0 : ℤ)) ∉ ({((0 : ℤ), (1 : ℤ))} : Finset (ℤ × ℤ)) := by decide
      simp only [S, Finset.sum_insert hne, Finset.sum_singleton]
      norm_num
      have hc : c ≠ 0 := by
        have hp_pos : 0 < p := hq_pos.trans hq_lt_p
        have h1 : 1 < p⁻¹ := (one_lt_inv₀ hp_pos).mpr hp_lt
        exact Complex.ofReal_ne_zero.mpr (by linarith [hq_lt_p.trans hp_lt])
      field_simp [hc, hu]
      ring
    rw [← hsum]
    refine hasSum_sum_of_ne_finset_zero fun st hst ↦ ?_
    have h1 : st ≠ (-1, 0) := fun h ↦ hst (by simp [S, h])
    have h2 : st ≠ (0, 1) := fun h ↦ hst (by simp [S, h])
    split_ifs <;> simp_all
  R_one_one := by simp
  R_pow_im n _ := by
    have hcast :
        (1 - (p : ℂ) ^ n * (q : ℂ) ^ n) / (((p⁻¹ - q : ℝ) : ℂ) * (p : ℂ) ^ n) =
          (((1 - p ^ n * q ^ n) / ((p⁻¹ - q) * p ^ n) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.ofReal_im]
  R_pow_pos n hn := by
    have hcast :
        (1 - (p : ℂ) ^ n * (q : ℂ) ^ n) / (((p⁻¹ - q : ℝ) : ℂ) * (p : ℂ) ^ n) =
          (((1 - p ^ n * q ^ n) / ((p⁻¹ - q) * p ^ n) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.ofReal_re]
    have hp_pos : 0 < p := hq_pos.trans hq_lt_p
    have h1 : 1 < p⁻¹ := (one_lt_inv₀ hp_pos).mpr hp_lt
    have hq_lt1 : q < 1 := hq_lt_p.trans hp_lt
    have hden_pos : 0 < (p⁻¹ - q) * p ^ n :=
      mul_pos (by linarith) (pow_pos hp_pos n)
    have hpn_lt1 : p ^ n < 1 := pow_lt_one₀ hp_pos.le hp_lt (Nat.pos_iff_ne_zero.mp hn)
    have hqn_lt1 : q ^ n < 1 := pow_lt_one₀ hq_pos.le hq_lt1 (Nat.pos_iff_ne_zero.mp hn)
    have hpq_lt1 : p ^ n * q ^ n < 1 := by
      have hpnn : 0 ≤ p ^ n := pow_nonneg hp_pos.le n
      nlinarith
    exact div_pos (sub_pos.mpr hpq_lt1) hden_pos
  R_pow_eq_pqNumber n := by
    have hcast :
        (1 - (p : ℂ) ^ n * (q : ℂ) ^ n) / (((p⁻¹ - q : ℝ) : ℂ) * (p : ℂ) ^ n) =
          (((1 - p ^ n * q ^ n) / ((p⁻¹ - q) * p ^ n) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.ofReal_re]
    have hp_pos : 0 < p := hq_pos.trans hq_lt_p
    have h1 : 1 < p⁻¹ := (one_lt_inv₀ hp_pos).mpr hp_lt
    have hne : p⁻¹ ≠ q := by linarith [hq_lt_p.trans hp_lt]
    rw [← pqNumber_def, pqNumber_eq_div hne]
    have hpn : p ^ n ≠ 0 := pow_ne_zero n hp_pos.ne'
    have hsub : p⁻¹ - q ≠ 0 := sub_ne_zero.mpr hne
    rw [inv_pow]
    field_simp [hpn, hsub]

/-- The **generalized $q$-Quesne** deformation system (Section 3.2(d) of `arXiv:2305.18194v1`):
$\mathcal{R}(u, v) = \frac{1 - u v}{(q^{-1} - p) v}$, with $\tau_1 = p$, $\tau_2 = q^{-1}$ and
$0 < q < p < 1$ (so $\mathcal{R}(p^n, q^n) = \frac{p^n - q^{-n}}{p - q^{-1}} =
\frac{1 - p^n q^n}{(q^{-1} - p) q^n} > 0$; note the source typo `(xy-1)/(q^{-1}-p)y` is negated). -/
noncomputable def quesneRpqSystem (p q : ℝ) (hq_pos : 0 < q) (hq_lt_p : q < p) (hp_lt : p < 1) :
    RpqSystem where
  p := p
  q := q
  hq_pos := hq_pos
  hq_lt_p := hq_lt_p
  hp_le_one := hp_lt.le
  τ₁ := p
  τ₂ := q⁻¹
  hτ₁_pos := hq_pos.trans hq_lt_p
  hτ₂_pos := inv_pos.mpr hq_pos
  laurentOrder := 1
  coeff s t :=
    if (s, t) = (0, -1) then ((q⁻¹ - p : ℝ) : ℂ)⁻¹
    else if (s, t) = (1, 0) then -((q⁻¹ - p : ℝ) : ℂ)⁻¹
    else 0
  rad₁ := 2
  rad₂ := 2
  one_lt_rad₁ := one_lt_two
  one_lt_rad₂ := one_lt_two
  R w := (1 - w.1 * w.2) / (((q⁻¹ - p : ℝ) : ℂ) * w.2)
  analyticOn := by
    have hden :
        AnalyticOnNhd ℂ (fun w : ℂ × ℂ ↦ (((q⁻¹ - p : ℝ) : ℂ) * w.2))
          {w : ℂ × ℂ | w.1 ≠ 0 ∧ ‖w.1‖ < 2 ∧ w.2 ≠ 0 ∧ ‖w.2‖ < 2} :=
      analyticOnNhd_const.mul analyticOnNhd_snd
    have hnum :
        AnalyticOnNhd ℂ (fun w : ℂ × ℂ ↦ (1 : ℂ) - w.1 * w.2)
          {w : ℂ × ℂ | w.1 ≠ 0 ∧ ‖w.1‖ < 2 ∧ w.2 ≠ 0 ∧ ‖w.2‖ < 2} :=
      analyticOnNhd_const.sub (analyticOnNhd_fst.mul analyticOnNhd_snd)
    refine hnum.div hden fun w hw ↦ ?_
    have hq_lt1 : q < 1 := hq_lt_p.trans hp_lt
    have h1 : 1 < q⁻¹ := (one_lt_inv₀ hq_pos).mpr hq_lt1
    have hne : q⁻¹ - p ≠ 0 := by linarith
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hne) hw.2.2.1
  hasSum_laurent u v _ _ hv _ := by
    let c : ℂ := ((q⁻¹ - p : ℝ) : ℂ)
    let S : Finset (ℤ × ℤ) := {(0, -1), (1, 0)}
    have hsum :
        (∑ st ∈ S,
          if (-(1 : ℕ) : ℤ) ≤ st.1 ∧ (-(1 : ℕ) : ℤ) ≤ st.2 then
            (if st = (0, -1) then c⁻¹ else if st = (1, 0) then -c⁻¹ else 0) *
              u ^ st.1 * v ^ st.2
          else 0) = (1 - u * v) / (c * v) := by
      have hne : ((0 : ℤ), (-1 : ℤ)) ∉ ({((1 : ℤ), (0 : ℤ))} : Finset (ℤ × ℤ)) := by decide
      simp only [S, Finset.sum_insert hne, Finset.sum_singleton]
      norm_num
      have hc : c ≠ 0 := by
        have hq_lt1 : q < 1 := hq_lt_p.trans hp_lt
        have h1 : 1 < q⁻¹ := (one_lt_inv₀ hq_pos).mpr hq_lt1
        exact Complex.ofReal_ne_zero.mpr (by linarith)
      field_simp [hc, hv]
      ring
    rw [← hsum]
    refine hasSum_sum_of_ne_finset_zero fun st hst ↦ ?_
    have h1 : st ≠ (0, -1) := fun h ↦ hst (by simp [S, h])
    have h2 : st ≠ (1, 0) := fun h ↦ hst (by simp [S, h])
    split_ifs <;> simp_all
  R_one_one := by simp
  R_pow_im n _ := by
    have hcast :
        (1 - (p : ℂ) ^ n * (q : ℂ) ^ n) / (((q⁻¹ - p : ℝ) : ℂ) * (q : ℂ) ^ n) =
          (((1 - p ^ n * q ^ n) / ((q⁻¹ - p) * q ^ n) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.ofReal_im]
  R_pow_pos n hn := by
    have hcast :
        (1 - (p : ℂ) ^ n * (q : ℂ) ^ n) / (((q⁻¹ - p : ℝ) : ℂ) * (q : ℂ) ^ n) =
          (((1 - p ^ n * q ^ n) / ((q⁻¹ - p) * q ^ n) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.ofReal_re]
    have hp_pos : 0 < p := hq_pos.trans hq_lt_p
    have hq_lt1 : q < 1 := hq_lt_p.trans hp_lt
    have h1 : 1 < q⁻¹ := (one_lt_inv₀ hq_pos).mpr hq_lt1
    have hpn_lt1 : p ^ n < 1 := pow_lt_one₀ hp_pos.le hp_lt (Nat.pos_iff_ne_zero.mp hn)
    have hqn_lt1 : q ^ n < 1 := pow_lt_one₀ hq_pos.le hq_lt1 (Nat.pos_iff_ne_zero.mp hn)
    have hpq_lt1 : p ^ n * q ^ n < 1 := by
      have hpnn : 0 ≤ p ^ n := pow_nonneg hp_pos.le n
      nlinarith
    have hnum_pos : 0 < 1 - p ^ n * q ^ n := sub_pos.mpr hpq_lt1
    have hden_pos : 0 < (q⁻¹ - p) * q ^ n := mul_pos (by linarith) (pow_pos hq_pos n)
    exact div_pos hnum_pos hden_pos
  R_pow_eq_pqNumber n := by
    have hcast :
        (1 - (p : ℂ) ^ n * (q : ℂ) ^ n) / (((q⁻¹ - p : ℝ) : ℂ) * (q : ℂ) ^ n) =
          (((1 - p ^ n * q ^ n) / ((q⁻¹ - p) * q ^ n) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.ofReal_re]
    have hq_lt1 : q < 1 := hq_lt_p.trans hp_lt
    have h1 : 1 < q⁻¹ := (one_lt_inv₀ hq_pos).mpr hq_lt1
    have hne : p ≠ q⁻¹ := by linarith
    rw [← pqNumber_def, pqNumber_eq_div hne]
    have hqn : q ^ n ≠ 0 := pow_ne_zero n hq_pos.ne'
    have hsub1 : q⁻¹ - p ≠ 0 := by linarith
    have hsub2 : p - q⁻¹ ≠ 0 := sub_ne_zero.mpr hne
    rw [inv_pow]
    field_simp [hqn, hsub1, hsub2]
    rw [← neg_div_neg_eq]
    congr 1 <;> ring

/-- **Public non-vacuity theorem for Section 1--4 standing hypotheses**: there exists a genuine
`RpqSystem` with strict ordering `0 < q < p < 1`, non-degenerate indices `k = 3, n = 2`,
non-trivial $(p,q)$-numbers, and positive $(p,q)$-binomial coefficients satisfying all Section 1
analyticity, Laurent-convergence, vanishing, and positivity axioms simultaneously. -/
theorem nonvacuity_standing_hypotheses :
    ∃ S : RpqSystem, S.p < 1 ∧ 0 < S.q ∧ S.q < S.p ∧ S.τ₁ ≠ S.τ₂ ∧
      S.R (1, 1) = 0 ∧ 0 < rpqNumber S 1 ∧ 0 < rpqNumber S 2 ∧ 0 < rpqBinom S 3 2 := by
  let S := jsRpqSystem (2 / 3) (1 / 3) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨S, by norm_num [S], by norm_num [S], by norm_num [S], by norm_num [S], S.R_one_one,
    rpqNumber_pos S le_rfl, rpqNumber_pos S (by omega), rpqBinom_pos S (by omega)⟩

end ConcreteSystems

section QuantumAlgebraRealization

/-- Coefficient-wise linear operator on `Polynomial ℂ` scaling `X^n` by `f n`. -/
noncomputable def diagPolyOp (f : ℕ → ℂ) : Polynomial ℂ →ₗ[ℂ] Polynomial ℂ where
  toFun P := P.sum fun n a ↦ Polynomial.monomial n (a * f n)
  map_add' P Q := by
    classical
    simp only [Polynomial.sum_def]
    have hP : (∑ n ∈ P.support, Polynomial.monomial n (P.coeff n * f n)) =
        ∑ n ∈ P.support ∪ Q.support, Polynomial.monomial n (P.coeff n * f n) :=
      Finset.sum_subset Finset.subset_union_left
        fun n _ hn ↦ by rw [Polynomial.notMem_support_iff.mp hn, zero_mul, map_zero]
    have hQ : (∑ n ∈ Q.support, Polynomial.monomial n (Q.coeff n * f n)) =
        ∑ n ∈ P.support ∪ Q.support, Polynomial.monomial n (Q.coeff n * f n) :=
      Finset.sum_subset Finset.subset_union_right
        fun n _ hn ↦ by rw [Polynomial.notMem_support_iff.mp hn, zero_mul, map_zero]
    have hPQ : (∑ n ∈ (P + Q).support, Polynomial.monomial n ((P + Q).coeff n * f n)) =
        ∑ n ∈ P.support ∪ Q.support, Polynomial.monomial n ((P + Q).coeff n * f n) :=
      Finset.sum_subset (Polynomial.support_add)
        fun n _ hn ↦ by rw [Polynomial.notMem_support_iff.mp hn, zero_mul, map_zero]
    rw [hP, hQ, hPQ, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Polynomial.coeff_add, add_mul, map_add]
  map_smul' c P := by
    classical
    simp only [Polynomial.sum_def, RingHom.id_apply, Finset.smul_sum]
    have hsub : (c • P).support ⊆ P.support := fun n hn ↦ by
      rw [Polynomial.mem_support_iff] at hn ⊢
      intro h0
      exact hn (by simp [h0])
    have hcP : (∑ n ∈ (c • P).support, Polynomial.monomial n ((c • P).coeff n * f n)) =
        ∑ n ∈ P.support, Polynomial.monomial n ((c • P).coeff n * f n) :=
      Finset.sum_subset hsub fun n _ hn ↦ by
        simp only [Polynomial.notMem_support_iff] at hn
        rw [hn, zero_mul, map_zero]
    rw [hcP]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, mul_assoc, ← smul_eq_mul,
      ← Polynomial.smul_monomial]

lemma diagPolyOp_monomial (f : ℕ → ℂ) (n : ℕ) (a : ℂ) :
    diagPolyOp f (Polynomial.monomial n a) = Polynomial.monomial n (a * f n) := by
  classical
  by_cases ha : a = 0
  · subst ha; simp [diagPolyOp]
  · simp [diagPolyOp, Polynomial.sum_def, Polynomial.support_monomial n ha]

/-- The $\mathcal{R}(p, q)$-annihilation operator $A = \partial_{\mathcal{R}(p,q)}$ on
$\mathbb{C}[X]$, mapping $a X^n \mapsto a [n]_{\mathcal{R}(p,q)} X^{n-1}$ (and $1 \mapsto 0$
since $[0]_{\mathcal{R}(p,q)} = \mathcal{R}(1,1) = 0$). -/
noncomputable def opA (S : RpqSystem) : Polynomial ℂ →ₗ[ℂ] Polynomial ℂ where
  toFun P := P.sum fun n a ↦ Polynomial.monomial (n - 1) (a * (rpqNumber S n : ℂ))
  map_add' P Q := by
    classical
    simp only [Polynomial.sum_def]
    have hP : (∑ n ∈ P.support, Polynomial.monomial (n - 1) (P.coeff n * (rpqNumber S n : ℂ))) =
        ∑ n ∈ P.support ∪ Q.support,
          Polynomial.monomial (n - 1) (P.coeff n * (rpqNumber S n : ℂ)) :=
      Finset.sum_subset Finset.subset_union_left
        fun n _ hn ↦ by rw [Polynomial.notMem_support_iff.mp hn, zero_mul, map_zero]
    have hQ : (∑ n ∈ Q.support, Polynomial.monomial (n - 1) (Q.coeff n * (rpqNumber S n : ℂ))) =
        ∑ n ∈ P.support ∪ Q.support,
          Polynomial.monomial (n - 1) (Q.coeff n * (rpqNumber S n : ℂ)) :=
      Finset.sum_subset Finset.subset_union_right
        fun n _ hn ↦ by rw [Polynomial.notMem_support_iff.mp hn, zero_mul, map_zero]
    have hPQ :
        (∑ n ∈ (P + Q).support,
          Polynomial.monomial (n - 1) ((P + Q).coeff n * (rpqNumber S n : ℂ))) =
        ∑ n ∈ P.support ∪ Q.support,
          Polynomial.monomial (n - 1) ((P + Q).coeff n * (rpqNumber S n : ℂ)) :=
      Finset.sum_subset (Polynomial.support_add)
        fun n _ hn ↦ by rw [Polynomial.notMem_support_iff.mp hn, zero_mul, map_zero]
    rw [hP, hQ, hPQ, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Polynomial.coeff_add, add_mul, map_add]
  map_smul' c P := by
    classical
    simp only [Polynomial.sum_def, RingHom.id_apply, Finset.smul_sum]
    have hsub : (c • P).support ⊆ P.support := fun n hn ↦ by
      rw [Polynomial.mem_support_iff] at hn ⊢
      intro h0
      exact hn (by simp [h0])
    have hcP :
        (∑ n ∈ (c • P).support,
          Polynomial.monomial (n - 1) ((c • P).coeff n * (rpqNumber S n : ℂ))) =
        ∑ n ∈ P.support,
          Polynomial.monomial (n - 1) ((c • P).coeff n * (rpqNumber S n : ℂ)) :=
      Finset.sum_subset hsub fun n _ hn ↦ by
        simp only [Polynomial.notMem_support_iff] at hn
        rw [hn, zero_mul, map_zero]
    rw [hcP]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, mul_assoc, ← smul_eq_mul,
      ← Polynomial.smul_monomial]

/-- The creation operator $A^\dagger = X \cdot (-)$ on $\mathbb{C}[X]$. -/
noncomputable def opAdag : Polynomial ℂ →ₗ[ℂ] Polynomial ℂ :=
  LinearMap.mulLeft ℂ Polynomial.X

/-- The number operator $N = X \partial_X$ on $\mathbb{C}[X]$. -/
noncomputable def opN : Polynomial ℂ →ₗ[ℂ] Polynomial ℂ :=
  (LinearMap.mulLeft ℂ Polynomial.X).comp Polynomial.derivative

/-- Diagonal operator $[N]_{\mathcal{R}(p,q)}$ acting on $X^n$ as
$[n]_{\mathcal{R}(p,q)} X^n$. -/
noncomputable def rpqOpN (S : RpqSystem) : Polynomial ℂ →ₗ[ℂ] Polynomial ℂ :=
  diagPolyOp (fun n ↦ (rpqNumber S n : ℂ))

/-- Shifted diagonal operator $[N + 1]_{\mathcal{R}(p,q)}$ acting on $X^n$ as
$[n + 1]_{\mathcal{R}(p,q)} X^n$. -/
noncomputable def rpqOpNSucc (S : RpqSystem) : Polynomial ℂ →ₗ[ℂ] Polynomial ℂ :=
  diagPolyOp (fun n ↦ (rpqNumber S (n + 1) : ℂ))

lemma opA_monomial (S : RpqSystem) (n : ℕ) (a : ℂ) :
    opA S (Polynomial.monomial n a) = Polynomial.monomial (n - 1) (a * (rpqNumber S n : ℂ)) := by
  classical
  by_cases ha : a = 0
  · subst ha; simp [opA]
  · simp [opA, Polynomial.sum_def, Polynomial.support_monomial n ha]

lemma opAdag_monomial (n : ℕ) (a : ℂ) :
    opAdag (Polynomial.monomial n a) = Polynomial.monomial (n + 1) a := by
  simp [opAdag, Polynomial.X_mul_monomial]

lemma opN_monomial (n : ℕ) (a : ℂ) :
    opN (Polynomial.monomial n a) = Polynomial.monomial n (a * (n : ℂ)) := by
  cases n with
  | zero => simp [opN]
  | succ n =>
    simp [opN, Polynomial.X_mul_monomial]

private lemma linearMap_eq_of_monomial {f g : Polynomial ℂ →ₗ[ℂ] Polynomial ℂ}
    (h : ∀ n a, f (Polynomial.monomial n a) = g (Polynomial.monomial n a)) : f = g := by
  apply LinearMap.ext
  intro P
  rw [← Polynomial.sum_monomial_eq P, Polynomial.sum_def, map_sum, map_sum]
  exact Finset.sum_congr rfl fun n _ ↦ h n (P.coeff n)

/-- Quantum algebra relation $A A^\dagger = [N + 1]_{\mathcal{R}(p,q)}$ (Eq. `\eqref{algN1}` of
`arXiv:2305.18194v1`). -/
theorem opA_comp_opAdag (S : RpqSystem) : (opA S).comp opAdag = rpqOpNSucc S := by
  refine linearMap_eq_of_monomial fun n a ↦ ?_
  simp [LinearMap.comp_apply, opAdag_monomial, opA_monomial, rpqOpNSucc, diagPolyOp_monomial]

/-- Quantum algebra relation $A^\dagger A = [N]_{\mathcal{R}(p,q)}$ (Eq. `\eqref{algN1}` of
`arXiv:2305.18194v1`). -/
theorem opAdag_comp_opA (S : RpqSystem) : opAdag.comp (opA S) = rpqOpN S := by
  refine linearMap_eq_of_monomial fun n a ↦ ?_
  cases n with
  | zero =>
    simp only [LinearMap.comp_apply, opA_monomial, Nat.zero_sub, rpqNumber_zero,
      Complex.ofReal_zero, mul_zero, map_zero, rpqOpN, diagPolyOp_monomial]
  | succ n =>
    simp [LinearMap.comp_apply, opA_monomial, opAdag_monomial, rpqOpN, diagPolyOp_monomial]

/-- Quantum algebra commutator $[N, A] = -A$ (Eq. `\eqref{algN1}` of `arXiv:2305.18194v1`). -/
theorem comm_opN_opA (S : RpqSystem) : opN.comp (opA S) - (opA S).comp opN = -(opA S) := by
  refine linearMap_eq_of_monomial fun n a ↦ ?_
  cases n with
  | zero =>
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, opA_monomial, Nat.zero_sub,
      rpqNumber_zero, Complex.ofReal_zero, mul_zero, map_zero, opN_monomial, Nat.cast_zero,
      sub_zero, LinearMap.neg_apply, neg_zero]
  | succ n =>
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply, opA_monomial,
      opN_monomial, Nat.add_sub_cancel]
    rw [← Polynomial.monomial_neg, ← Polynomial.monomial_sub]
    congr 1
    push_cast
    ring

/-- Quantum algebra commutator $[N, A^\dagger] = A^\dagger$ (Eq. `\eqref{algN1}` of
`arXiv:2305.18194v1`). -/
theorem comm_opN_opAdag : opN.comp opAdag - opAdag.comp opN = opAdag := by
  refine linearMap_eq_of_monomial fun n a ↦ ?_
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, opAdag_monomial, opN_monomial]
  rw [← Polynomial.monomial_sub]
  congr 1
  push_cast
  ring

end QuantumAlgebraRealization

end Papers.arxiv_2305_18194
